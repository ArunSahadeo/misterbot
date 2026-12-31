import ast
import inspect
import irc.client
import irc.connection
import ssl
import textwrap
from datetime import datetime, timedelta
import logging
import socket
import re
import requests
from bs4 import BeautifulSoup
from user_agent import generate_user_agent
import tempfile
import os
import time
from urllib.parse import urlparse, quote, quote_plus, urljoin
import yfinance as yf
from multiprocessing import Process, Queue
from playwright.sync_api import sync_playwright, TimeoutError
from playwright._impl._errors import Error as PlaywrightError
from playwright_stealth.stealth import Stealth
import math
import sys
import json
import random
import traceback
from lxml import etree, html
from helpers.SECCorporateRosterParser import SECCorporateRosterParser

# Configure logging
logging.basicConfig(level=logging.DEBUG, format='%(asctime)s - %(levelname)s - %(message)s')
logger = logging.getLogger(__name__)
IRC_MAX_LENGTH = 450  # Safe byte threshold for standard IRC line length
current_command = ""
_original_privmsg = irc.client.ServerConnection.privmsg

def _global_safe_privmsg(self, target, message):
  """Global hook replacing ServerConnection.privmsg to catch long messages."""
  try:
    encoded_msg = message.encode("utf-8")
    if len(encoded_msg) > IRC_MAX_LENGTH and current_command not in [".t"]:
      raise irc.client.MessageTooLong(
          f"Outgoing message to {target} exceeds limit ({len(encoded_msg)}"
          " bytes)."
      )

    # Call the original method if within safe limits
    _original_privmsg(self, target, message)

  except irc.client.MessageTooLong as e:
    # Log the error details along with the exact raw message content
    logger.error(
        f"MessageTooLong Error: {e}\n"
        f"--- Raw Message Start ---\n"
        f"{message}\n"
        f"--- Raw Message End ---\n"
        f"Stats: {len(message)} characters | {len(encoded_msg)} bytes"
    )
    # Graceful fallback message to the channel/user
    _original_privmsg(
        self,
        target,
        "[Error: Generated response was too long to transmit in a single line.]",
    )

  except Exception as e:
    logger.error(
        f"Unexpected error while sending message to {target}: {e}",
        exc_info=True,
    )

# Apply the global monkey-patch
irc.client.ServerConnection.privmsg = _global_safe_privmsg

class ClosestScopeURLVisitor(ast.NodeVisitor):
    def __init__(self):
        self.extracted_uris = []
        self.current_url = None

    def _resolve_joined_str(self, joined_str_node):
        parts = []
        for value in joined_str_node.values:
            if isinstance(value, ast.Constant) and isinstance(value.value, str):
                parts.append(value.value)
            elif isinstance(value, ast.FormattedValue):
                parts.append("{...}")
        return "".join(parts)

    def visit_Assign(self, node):
        if len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            var_name = node.targets[0].id

            if 'url' in var_name.lower():
                if isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
                    self.current_url = node.value.value
                elif isinstance(node.value, ast.JoinedStr):
                    self.current_url = self._resolve_joined_str(node.value)

        self.generic_visit(node)

    def visit_Call(self, node):
        if isinstance(node.func, ast.Attribute) and node.func.attr == 'get':
            if node.args:
                first_arg = node.args[0]

                if isinstance(first_arg, ast.Name):
                    var_name = first_arg.id

                    if 'url' in var_name.lower() and self.current_url is not None:
                        self.extracted_uris.append(self.current_url)

        self.generic_visit(node)

class IRCBot(irc.client.SimpleIRCClient):
    def __init__(self, config):
        """Initialize the bot with configuration, including SASL and SSL."""
        super().__init__()
        self.server = config['server']
        self.port = config['port']
        self.nickname = config['nickname']
        self.sasl_username = config['sasl_username']
        self.sasl_password = config['sasl_password']
        self.channels = config['channels']
        self.admins = config['admins']
        self.owner_email = config['owner_email']
        self.capedge_session_token = config['keys']['capedge_session_token']

        self.segment_mappings = {
            "ai": ["software—infrastructure", "software—application", "information-technology-services", "semiconductors", "internet-content-information", "credit-services"],
            "semis": ["semiconductors", "semiconductor-equipment-materials"],
            "cloud": ["software—infrastructure"]
        }

        self._channel = None
        self._target_user = None
        self.current_command = None
        self._x_post_cache = {}
        self.nickserv_requests = {}
        self.custom_error_commands = []
        self.command_handlers = {
            '!time': self.handle_time,
            '!convert': self.handle_conversion,
            '!seen': self.handle_last_seen,
            '!quote': self.handle_stock_quote,
            '.q': self.handle_stock_quote,
            '.pureplays': self.fetch_pure_play_stocks,
            '.holdings': self.fetch_top_holdings,
            '.stmts': self.fetch_three_statements,
            '.ministers': self.fetch_finance_ministers,
            '.w': self.fetch_wikipedia_description,
            '.news': self.handle_stock_news,
            '.reports': self.fetch_latest_reports,
            '.calendar': self.fetch_earnings_calendar,
            '.metals': self.handle_metals_prices,
            '.sector': self.handle_sector_company_listings,
            '.trends': self.handle_sector_news,
            '.rates': self.handle_base_rates,
            '.t': self.handle_stock_info,
            '.market': self.handle_market_prices,
            '.markets': self.handle_market_prices,
            '.bond': self.handle_bond_prices,
            '.bonds': self.handle_bond_prices,
            '.yield': self.handle_bond_prices,
            '.yields': self.handle_bond_prices,
            '.oil': self.handle_oil_prices,
            '.currency': self.handle_currency_prices,
            '.crypto': self.handle_crypto_prices,
            '.c': self.handle_crypto_prices,
            '.futures': self.handle_futures_prices,
            '.mgmt': self.get_mgmt,
            '.div': self.handle_dividend,
            '.compare': self.handle_compare,
            '.perf': self.handle_performance,
            '.analyst': self.handle_analyst,
            '.earn': self.handle_earnings,
            '.ta': self.handle_technicals,
            '.insider': self.handle_insider,
            '.short': self.handle_short_interest,
            '.filings': self.handle_filings,
            '.yieldcurve': self.handle_yield_curve,
            '.yc': self.handle_yield_curve,
            '.expense': self.handle_fund_expense,
            '.convert': self.handle_currency_convert,
            '.help': self.display_help_prompt
        }
        # Flag to track SASL success

        self.preload_sec_ticker_map()
        SECCorporateRosterParser.logger = logger

    def to_snake_case(self, text):
        return re.sub(r'[^a-z0-9]+', '_', text.lower()).strip('_')

    def preload_sec_ticker_map(self):
        global TICKER_TO_CIK_CACHE

        headers = {
            "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})"
        }

        map_url = "https://www.sec.gov/files/company_tickers.json"

        try:
            response = requests.get(map_url, headers=headers)

            if response.status_code == 200:
                ticker_map = response.json()

                TICKER_TO_CIK_CACHE = {
                    item["ticker"].upper(): str(item["cik_str"]).zfill(10)
                    for item in ticker_map.values()
                }

                print(f"Successfully cached {len(TICKER_TO_CIK_CACHE)} SEC tickers.")
        except Exception as e:
            print(f"Failed to preload SEC map: {e}")

    def get_cik_from_ticker(self, ticker):
        return TICKER_TO_CIK_CACHE.get(ticker.upper().strip())

    def fetch_sec_company_facts(self, ticker):
        headers = {
            "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})"
        }

        cik = self.get_cik_from_ticker(ticker)

        if cik is None:
            return f"Error: ticker '{ticker.upper()}' not found in SEC registry."

        facts_url = f"https://data.sec.gov/api/xbrl/companyfacts/cik{cik}.json"
        facts_response = requests.get(facts_url, headers=headers)

        if facts_response.status_code == 200:
            return facts_response.json()
        else:
            return f"SEC facts endpoint returned error code: {facts_response.status_code}"

    def fetch_sec_company_submissions(self, ticker):
        headers = {
            "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})"
        }

        cik = self.get_cik_from_ticker(ticker)

        if cik is None:
            return f"Error: ticker '{ticker.upper()}' not found in SEC registry."

        submissions_url = f"https://data.sec.gov/submissions/CIK{cik}.json"
        submissions_response = requests.get(submissions_url, headers=headers)

        if submissions_response.status_code == 200:
            return submissions_response.json()
        else:
            return f"SEC submissions endpoint returned error code: {submissions_response.status_code}"

    def extract_http_method_uris(self, source_code: str, using_yf: bool):
        if using_yf:
            return []

        tree = ast.parse(source_code)
        visitor = ClosestScopeURLVisitor()
        visitor.visit(tree)
        return visitor.extracted_uris

    def format_number(self, n):
        if n is None:
            return "N/A"
        suffixes = ['', 'K', 'M', 'B', 'T']
        magnitude = 0
        while abs(n) >= 1000:
            magnitude += 1
            n /= 1000.0
        return '{:.1f}{}'.format(n, suffixes[magnitude])

    def extract_metadata(self, docx_file):
        import docx

        doc = docx.Document(docx_file)  # Create a Document object from the Word document file.
        core_properties = doc.core_properties  # Get the core properties of the document.
        metadata = {}  # Initialize an empty dictionary to store metadata
        # Extract core properties
        for prop in dir(core_properties):  # Iterate over all properties of the core_properties object.
            if prop.startswith('__'):  # Skip properties starting with double underscores (e.g., __elenent). Not needed
                continue
            value = getattr(core_properties, prop)  # Get the value of the property.
            if callable(value):  # Skip callable properties (methods).
                continue
            if prop == 'created' or prop == 'modified' or prop == 'last_printed':  # Check for datetime properties.
                if value:
                    value = value.strftime('%Y-%m-%d %H:%M:%S')  # Convert datetime to string format.
                else:
                    value = None
            metadata[prop] = value  # Store the property and its value in the metadata dictionary.
        # Extract custom properties (if available).
        try:
            custom_properties = core_properties.custom_properties  # Get the custom properties (if available).
            if custom_properties:  # Check if custom properties exist.
                metadata['custom_properties'] = {}  # Initialize a dictionary to store custom properties.
                for prop in custom_properties:  # Iterate over custom properties.
                    metadata['custom_properties'][prop.name] = prop.value  # Store the custom property name and value.
        except AttributeError:
            # Custom properties not available in this version.
            pass  # Skip custom properties extraction if the attribute is not available.
        return metadata  # Return the metadata dictionary.

    def on_all_raw_messages(self, connection, event):
        raw_message = event.arguments[0]

        if raw_message.startswith('PING '):
            ping_arg = re.sub(r"^PING ", "", raw_message)
            #pong_response = f":{ping_arg}" if not ping_arg.startswith(":") else ping_arg
            pong_response = ping_arg
            connection.pong(pong_response)
            logger.debug(f"Received PING {ping_arg}, sent PONG {pong_response}, as a raw message.")

    def on_connect(self, connection, event):
        """Called when bot connects to the server."""
        logger.debug("Connected to server")

    def on_welcome(self, connection, event):
        """Called when bot is fully connected and welcomed."""
        logger.info("Received welcome message")
        self.sasl_authenticated = True
        for channel in self.channels:
            connection.join(channel)
            logger.info(f"Joined channel {channel}")

    def on_ping(self, connection, event):
        ping_arg = event.arguments[0]
        #pong_response = f":{ping_arg}" if not ping_arg.startswith(":") else ping_arg
        pong_response = ping_arg
        connection.pong(pong_response)
        logger.debug(f"Received PING {ping_arg}, sent PONG {pong_response}")

    def on_disconnect(self, connection, event):
        """Called when bot disconnects."""
        logger.error("Disconnected from server")
        self.sasl_authenticated = False
        main()

    def on_sasl_authenticated(self, connection, event):
        """Called when SASL authentication succeeds."""
        logger.info("SASL authentication successful")
        self.sasl_authenticated = True

    def on_sasl_failed(self, connection, event):
        """Called when SASL authentication fails."""
        logger.error("SASL authentication failed, attempting manual NickServ IDENTIFY")
        connection.privmsg("NickServ", f"IDENTIFY {self.sasl_username} {self.sasl_password}")

    def on_privnotice(self, connection, event):
        source = event.source.nick.lower()
        message = event.arguments[0]

        if source == "nickserv":
            match = re.search(r"User seen\s+:\s+(.+)", message)

            if match:
                last_seen_info = match.group(1)
                last_seen_info = last_seen_info.replace("(", "").replace(")", "")

                for user, (requester, _) in self.nickserv_requests.items():
                    if user == self._target_user:
                        connection.privmsg(self._channel,
                            f"{requester}: {user} was last seen {last_seen_info}")

                        break

    def on_pubmsg(self, connection, event):
        """Handle public channel messages."""
        message = event.arguments[0]
        pattern = r"(?<!!)(?P<url>https?://[^\s]+)"
        urls = re.findall(pattern, message)
        sender = event.source.nick
        channel = event.target

        if len(urls) == 1 and sender == self.nickname and message[-1] == ')':
            urls = []

        if message.startswith('!'):
            command = message.split()[0]
            if command in self.command_handlers:
                try:
                    self.command_handlers[command](connection, sender, message, channel)
                except Exception as e:
                    logger.error(f"Error handling command {command} in {channel} from on_pubmsg: {e}")
                    connection.privmsg(channel, f"Error processing command {command}: {e}")
        elif re.match('^\.[a-z]{1,}', message):
            command = message.split()[0]
            if command in self.command_handlers:
                try:
                    self.current_command = command
                    global current_command
                    current_command = command
                    self.command_handlers[command](connection, sender, message, channel)
                except Exception as e:
                    if command not in self.custom_error_commands:
                        logger.error(f"Error handling command {command} in {channel} from on_pubmsg: {e}")
                        str_traceback = traceback.format_exc()
                        logger.error(f"Traceback: {str_traceback}")
                        connection.privmsg(channel, f"Error processing command {command}: {e}")
            else:
                connection.privmsg(channel, f"{command} has not been implemented yet. To view a list of available commands, type .help.")
        elif len(urls) > 0:
            for url in urls:
                logger.debug(f"The URL to be queried: {url}")
                self.output_link(url, connection, channel)

    def human_like_interaction(self, page):
        page.mouse.move(100, 100)
        time.sleep(random.uniform(0.5, 1.5))
        page.mouse.move(200, 300)
        time.sleep(random.uniform(0.5, 1.5))
        page.evaluate("window.scrollBy(0, window.innerHeight / 2)")
        time.sleep(random.uniform(1, 2))

    def run_playwright(self, url, queue):
        """Run Playwright in a separate process to fetch page metadata."""

        if self.current_command == ".reports":
            user_agent = f"IRCInvestmentBot/1.0 ({self.owner_email})"
        else:
            user_agent = (
                "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
                "AppleWebKit/537.36 (KHTML, like Gecko) "
                "Chrome/140.0.0.0 Safari/537.36"
            )

        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                context = browser.new_context(
                    user_agent=user_agent,
                    locale="en-GB",
                    viewport={"width": 1280, "height": math.floor(random.random() * 100)},
                    java_script_enabled=True,
                    color_scheme="light",
                    timezone_id="Europe/Paris",
                )
                page = context.new_page()
                stealth_manager = Stealth()
                stealth_manager.apply_stealth_sync(page)
                tempdir = tempfile.gettempdir()
                is_document = False

                try:
                    response = page.goto(url, wait_until="networkidle", timeout=10000)
                except PlaywrightError:
                    response = page.request.get(url, timeout=10000)
                    is_document = True

                if not is_document:
                    self.human_like_interaction(page)
                    page.reload()

                content_type = response.headers.get("content-type", "")
                basename = os.path.basename(url)
                message = ""

                if "application/pdf" in content_type:
                    content_bytes = response.body()
                    with open(os.path.join(tempdir, basename), "wb") as f:
                        f.write(content_bytes)
                        title = os.popen(f"pdfinfo {f.name} | grep 'Title:'").read()
                        title = re.sub(r"Title:\s+", "", title)
                        f.close()
                        os.unlink(f.name)
                        if title == '':
                            title = basename
                        title = title.replace("\r", "").replace("\n", "")
                        message = f"[ {title} ]"
                elif content_type in ["application/vnd.openxmlformats-officedocument.wordprocessingml.document", "application/msword"]:
                    content_bytes = response.body()
                    with open(os.path.join(tempdir, os.path.basename(url)), "wb") as f:
                        f.write(content_bytes)
                        metadata = self.extract_metadata(f.name)
                        title = metadata.get('title', '')
                        author = metadata.get('author', '')
                        created = metadata.get('created', '')
                        last_modified = metadata.get('last_modified', '')
                        last_modified_by = metadata.get('last_modified_by', '')
                        f.close()
                        os.unlink(f.name)
                        if title == '':
                            title = basename
                        title = title.replace("\r", "").replace("\n", "")
                        message = f"[ Title: {title} ] [ Author: {author} ] [ Created: {created} ] [ Last Modified: {last_modified} ] [ Last Modified By: {last_modified_by} ]"

                page_title = page.title()

                if len(page_title) < 1:
                    page_title = "Title Not Found"

                default_title = ""
                actual_url = page.url
                logger.debug(f"The URL: {actual_url}")

                if "https://www.google.com/url?q=" in actual_url:
                    actual_url = re.sub(r'^https:\/\/www\.google\.com\/url\?q=', '', actual_url)
                    response = page.goto(actual_url, wait_until="networkidle", timeout=10000)
                    actual_url = page.url
                    page_title = page.title()

                if "consent.yahoo.com" in actual_url:
                    try:
                        page.wait_for_selector("//button[contains(@class,'accept-all')]", timeout=15000)
                        logger.debug("✅ Found Yahoo popup accept cookies button")
                        accept_all_button = page.locator("//button[contains(@class,'accept-all')]")

                        with page.expect_navigation(wait_until="domcontentloaded", timeout=30000):
                            page.evaluate('''accept_all_button => {
                                accept_all_button.click()
                            }''', accept_all_button.element_handle())
                    
                        logger.debug("✅ Clicked Yahoo popup accept cookies button")
                        title = page.title()
                        message = f"[ {title} ]"
                    except TimeoutError:
                        logger.debug("Timeout waiting for Yahoo page to redirect.")

                if "bsky." in url:
                    try:
                        page.wait_for_selector("div[data-testid*=\"postThreadItem-by-\"]", timeout=15000)
                        logger.debug("✅ Found main Bluesky post")
                        meta = page.query_selector('meta[property="og:title"]')
                        title = meta.get_attribute("content") if meta else None
                        meta2 = page.query_selector('meta[property="og:description"]')
                        description = meta2.get_attribute("content") if meta2 else None
                        if title:
                            logger.debug("✅ Found Bluesky post author")
                            title = title.replace("\r", "").replace("\n", "")
                            if description:
                                logger.debug("✅ Found Bluesky post content")
                                description = description.replace("\r", "").replace("\n", "")
                                message = f"[ {title}: {description} ]"
                                logger.debug(f"The byte count of the string: {len(message.encode('utf-8'))}")

                                if len(message.encode('utf-8')) >= 495:
                                    message = message[:447] + '...'
                                    logger.debug(f"The byte count of the string: {len(message.encode('utf-8'))}")
                            else:
                                description = "Check the Bluesky post for any attached media."
                                message = f"[ {title}: {description} ]"
                    except TimeoutError:
                        logger.debug("Timeout waiting for Bluesky post content.")

                if re.match(r'^(?:https:\/\/)?archive\.', url):
                    default_title = re.sub(r'^https:\/\/', '', url)
                    default_title = re.sub(r'\/$', '', default_title)
                    try:
                        page.wait_for_function(
                            f"document.title !== '{default_title}'",
                            timeout=15000
                        )
                        page_title = page.title()
                    except TimeoutError:
                        logger.debug("Timeout waiting for archive.* title to change.")

                if "ft.com" in url and "Subscribe to read" in page_title:
                    try:
                        page.wait_for_selector("blockquote", timeout=15000)
                        logger.debug("✅ Found main blockquote")
                        blockquote = page.query_selector('blockquote')
                        title = blockquote.inner_text() if blockquote else "Subscribe to read"
                        message = f"[ {title} ]"
                    except TimeoutError:
                        logger.debug("Timeout waiting for FT blockquote.")

                if "youtube.com" in url:
                    actual_url = f"https://mattw.io/youtube-metadata/?url={quote_plus(url)}&submit=true"
                    logger.debug(f"The proxy URL for the YouTube video: {actual_url}")
                    response = page.goto(actual_url, wait_until="networkidle", timeout=10000)

                    try:
                        page.wait_for_selector("#snippet > pre", timeout=15000)
                        logger.debug("✅ Found YouTube Data API snippet for video")
                        snippet = page.query_selector('#snippet > pre')
                        logger.debug("✅ Querying JSON payload from YouTube Data API")
                        video_title = snippet.evaluate('el => JSON.parse(el.innerText.replaceAll("\\n", ""))["title"]')
                        channel_name = snippet.evaluate('el => JSON.parse(el.innerText.replaceAll("\\n", ""))["channelTitle"]')

                        if video_title and channel_name:
                            title = f"{video_title} - {channel_name} - YouTube"
                        else:
                            title = "YouTube Title Not Found"

                        message = f"[ {title} ]"
                    except TimeoutError:
                        logger.debug("Timeout waiting for YouTube channel / video name.")

                if "instagram.com" in url:
                    try:
                        page.wait_for_selector("img", timeout=15000)
                        logger.debug("✅ Found image")
                        img = page.query_selector('img')
                        description = img.get_attribute("alt") if img else None
                        author = page.query_selector('//div[text()="Follow"]/../preceding-sibling::*[1]')
                        title = "Instagram"
                        if author:
                            author = author.inner_text()
                        message = f"[ {author}: {description} ]"
                    except TimeoutError:
                        logger.debug("Timeout waiting for Instagram content.")

                if "reddit.com" in actual_url:
                    actual_url = actual_url.replace("https://www.reddit.com", "https://redlib.catsarch.com")
                    response = page.goto(actual_url, wait_until="networkidle", timeout=10000)
                    actual_url = page.url
                    post_type = "post"

                    if "/comment/" in actual_url:
                        post_type = "comment"

                    if post_type == "post":
                        page.wait_for_selector(".post.highlighted .post_title", timeout=15000)
                        logger.debug("✅ Found Reddit post title")
                        post_title = page.query_selector(".post.highlighted .post_title")
                        flair = page.query_selector(".post.highlighted .post_title > .post_flair")

                        if flair:
                            message = post_title.evaluate(
                                "el => el.querySelector('.post_flair').nextSibling.textContent.trim()"
                            )
                        else:
                            message = post_title.evaluate("el => el.innerText.trim()")

                        message = message.strip()

                        if len(message.encode('utf-8')) >= 495:
                            message = "[ " + message[:443] + '...' + " ]"
                        else:
                            message = "[ " + message + " ]"
                    else:
                        page.wait_for_selector(".comment_body.highlighted", timeout=15000)
                        logger.debug("✅ Found Reddit comment")
                        comment = page.query_selector(".comment_body.highlighted")
                        message = comment.inner_text().strip()

                        if len(message.encode('utf-8')) >= 495:
                            message = message[:447] + '...'

                if "https://adpemploymentreport.com" in url and self.current_command == ".reports":
                    try:
                        page.wait_for_selector('h2.title', timeout=15000)
                        logger.debug("✅ Found ADP summary title")
                        title = page.query_selector('h2.title')
                        message = title.inner_text().strip()

                        if message[-1] != ".":
                            message += "."
                    except TimeoutError:
                        logger.debug("Timeout waiting for ADP report.")
                        message = "Unable to fetch ADP report due to error."

                if "https://fred.stlouisfed.org/release/tables?rid=199" in url and self.current_command == ".reports":
                    try:
                        page.wait_for_selector('tr[data-tt-id="243577"]', timeout=15000)
                        logger.debug("✅ Found S&P Cotality Case-Shiller US National index")
                        target_row = page.query_selector('tr[data-tt-id="243577"]')
                        result = target_row.evaluate(
                        """
                        (row) => {
                            const indexName =
                                row.querySelector("th a")
                                    ?.textContent
                                    ?.trim() ?? null;

                            const valueCells = Array.from(
                                row.querySelectorAll(":scope > td")
                            ).slice(1);  // Skip the checkbox cell.

                            const values = valueCells.map(
                                (cell) => cell.textContent.trim()
                            );

                            return {
                                index_name: indexName,
                                period: values[0] ?? null,
                                value: values[1] ?? null,
                                preceding_period: values[2] ?? null,
                                year_ago_from_period: values[3] ?? null
                            };
                        }
                        """
                        )

                        for key in (
                            "value",
                            "preceding_period",
                            "year_ago_from_period"
                        ):
                            if result[key] is not None:
                                result[key] = float(result[key].replace(",", ""))

                        if result is not None:
                            message = f"{result['index_name']}: {result['period']}: {result['value']}"
                        else:
                            message = "Unable to find data for S&P Home Price Index report."
                    except TimeoutError:
                        logger.debug("Timeout waiting for S&P Home Price Index report.")
                        message = "Unable to fetch S&P Home Price Index report due to error."

                if "https://fred.stlouisfed.org/release/tables?rid=180&eid=258888" in url and self.current_command == ".reports":
                    try:
                        page.wait_for_selector('tr[data-tt-parent-id="258888"]:first-child', timeout=15000)
                        logger.debug("✅ Found Unemployment Claims table")
                        target_row = page.query_selector('tr[data-tt-parent-id="258888"]:first-child')
                        result = target_row.evaluate(
                        r"""
                        (row) => {
                            const indexName =
                                row.querySelector("th a")
                                    ?.textContent
                                    ?.trim() ?? null;

                            const valueCells = Array.from(
                                row.querySelectorAll(":scope > td")
                            ).slice(1);  // Skip the checkbox cell.

                            const values = valueCells.map(
                                (cell) => cell.textContent.replace(/\s+/g, "")
                            );

                            return {
                                index_name: indexName,
                                period: values[0] ?? null,
                                value: values[1] ?? null,
                                preceding_period: values[2] ?? null,
                                year_ago_from_period: values[3] ?? null
                            };
                        }
                        """
                        )

                        for key in (
                            "value",
                            "preceding_period",
                            "year_ago_from_period"
                        ):
                            if result[key] is not None:
                                result[key] = re.sub(r"Number$", "", result[key])
                                result[key] = int(result[key].replace(",", ""))

                        if result is not None:
                            message = f"{result['index_name']}: {result['period']}: {result['value']}"
                        else:
                            message = "Unable to find latest weekly initial jobless claims."
                    except TimeoutError:
                        logger.debug("Timeout waiting for Unemployment Claims report.")
                        message = "Unable to fetch Unemployment Claims report due to error."

                if len(message) < 1:
                    message = f"[ {page_title} ]"

                try:
                    page.screenshot(path="screenshot.png", full_page=True, timeout=10000)
                except:
                    pass

                try:
                    content = page.content()

                    with open('./html.txt', 'w') as html_file:
                        print(content, file=html_file)
                        html_file.close()
                except:
                    pass

                browser.close()
                queue.put(message)
        except Exception as e:
            logger.error(f"Playwright process failed for {url}: {e}")
            queue.put(f"Error processing {url}: Please contact the administrator.")

    _X_HOSTS = {
        "x.com",
        "www.x.com",
        "mobile.x.com",
        "twitter.com",
        "www.twitter.com",
        "mobile.twitter.com",
        "fixupx.com",
        "www.fixupx.com",
        "fxtwitter.com",
        "www.fxtwitter.com",
        "vxtwitter.com",
        "www.vxtwitter.com",
        "fixvx.com",
        "www.fixvx.com",
        "xcancel.com",
        "www.xcancel.com",
    }

    @classmethod
    def _x_status_id(cls, url):
        """Return the numeric post ID from an X/Twitter status URL, if any."""
        try:
            parsed = urlparse(url)
        except (TypeError, ValueError):
            return None

        if parsed.hostname is None or parsed.hostname.lower() not in cls._X_HOSTS:
            return None

        match = re.match(
            r"^/(?:[^/]+/status|i/(?:web/)?status)/(\d+)(?:[/?#.,)\]}].*)?$",
            parsed.path,
        )
        return match.group(1) if match else None

    @staticmethod
    def _clean_x_text(text):
        return re.sub(r"\s+", " ", str(text or "")).strip()

    @staticmethod
    def _truncate_irc_message(message, limit=IRC_MAX_LENGTH):
        """Truncate a bracketed IRC message by bytes, ending it with ... ]."""
        if len(message.encode("utf-8")) <= limit:
            return message

        suffix = "... ]"
        budget = max(0, limit - len(suffix.encode("utf-8")))
        truncated = message.encode("utf-8")[:budget].decode("utf-8", "ignore")
        return truncated.rstrip() + suffix

    @classmethod
    def _format_x_message(cls, author_name, screen_name, text):
        author_name = cls._clean_x_text(author_name)
        screen_name = cls._clean_x_text(screen_name).lstrip("@")
        text = cls._clean_x_text(text)

        if author_name and screen_name and author_name.lower() != screen_name.lower():
            author = f"{author_name} (@{screen_name})"
        elif screen_name:
            author = f"@{screen_name}"
        else:
            author = author_name or "X"

        if not text:
            text = "Check the X post for any attached media."

        return cls._truncate_irc_message(f"[ {author}: {text} ]")

    def _fetch_x_post_message(self, url):
        """
        Fetch a public X post without requesting or rendering x.com itself.

        X's documented oEmbed endpoint is tried first. FxEmbed and vxTwitter
        are read-only fallbacks if oEmbed is unavailable. Results are cached
        briefly so repeated links in the channel do not cause repeated calls.
        """
        status_id = self._x_status_id(url)
        if status_id is None:
            return None

        cache = getattr(self, "_x_post_cache", None)
        if cache is None:
            cache = self._x_post_cache = {}

        now = time.time()
        cached = cache.get(status_id)
        if cached and cached[0] > now:
            return cached[1]

        headers = {
            "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
            "Accept": "application/json",
        }
        message = None

        # 1. Official X oEmbed: no account or API key is required.
        try:
            response = requests.get(
                "https://publish.x.com/oembed",
                headers=headers,
                params={
                    "url": f"https://x.com/i/status/{status_id}",
                    "omit_script": "true",
                    "dnt": "true",
                },
                timeout=(3, 10),
            )
            if response.status_code == 200:
                payload = response.json()
                soup = BeautifulSoup(payload.get("html", ""), "html.parser")
                for line_break in soup.find_all("br"):
                    line_break.replace_with("\n")
                paragraph = soup.find("p")
                text = paragraph.get_text("", strip=False) if paragraph else ""
                author_url = payload.get("author_url", "")
                screen_name = urlparse(author_url).path.strip("/").split("/")[0]
                message = self._format_x_message(
                    payload.get("author_name", ""),
                    screen_name,
                    text,
                )
            else:
                logger.debug(
                    "X oEmbed returned HTTP %s for status %s",
                    response.status_code,
                    status_id,
                )
        except (requests.RequestException, ValueError) as e:
            logger.debug("X oEmbed failed for status %s: %s", status_id, e)

        # 2. FxEmbed's public JSON API.
        if message is None:
            try:
                response = requests.get(
                    f"https://api.fxtwitter.com/2/status/{status_id}",
                    headers=headers,
                    timeout=(3, 10),
                )
                if response.status_code == 200:
                    payload = response.json()
                    status = payload.get("status") or {}
                    if payload.get("code", 200) == 200 and status:
                        author = status.get("author") or {}
                        text = status.get("text", "")
                        quote = status.get("quote") or {}
                        if quote.get("text"):
                            quote_author = quote.get("author") or {}
                            quote_handle = quote_author.get("screen_name", "")
                            quote_label = f"@{quote_handle}" if quote_handle else "quoted post"
                            text = f"{text} [Quoting {quote_label}: {quote['text']}]"
                        message = self._format_x_message(
                            author.get("name", ""),
                            author.get("screen_name", ""),
                            text,
                        )
                else:
                    logger.debug(
                        "FxEmbed returned HTTP %s for status %s",
                        response.status_code,
                        status_id,
                    )
            except (requests.RequestException, ValueError) as e:
                logger.debug("FxEmbed failed for status %s: %s", status_id, e)

        # 3. vxTwitter's public JSON API.
        if message is None:
            try:
                response = requests.get(
                    f"https://api.vxtwitter.com/i/status/{status_id}",
                    headers=headers,
                    timeout=(3, 10),
                )
                if response.status_code == 200:
                    payload = response.json()
                    if payload.get("tweetID") or payload.get("text") or payload.get("hasMedia"):
                        message = self._format_x_message(
                            payload.get("user_name", ""),
                            payload.get("user_screen_name", ""),
                            payload.get("text", ""),
                        )
                else:
                    logger.debug(
                        "vxTwitter returned HTTP %s for status %s",
                        response.status_code,
                        status_id,
                    )
            except (requests.RequestException, ValueError) as e:
                logger.debug("vxTwitter failed for status %s: %s", status_id, e)

        # Cache successes for an hour and failures for five minutes. This
        # keeps repeated pastes of the same link from hammering any endpoint.
        cache[status_id] = (now + (3600 if message else 300), message)
        return message

    def output_link(self, url, connection, channel):
        """Handle URL processing in a separate process using Playwright."""
        domain = (urlparse(url).hostname or "").lower()
        domain = re.sub(r"^www\.", "", domain)
        logger.debug(f"The domain: {domain}")

        # Never send X/Twitter URLs to the direct HTML fetch or Playwright
        # path below. Status posts are read through oEmbed/API endpoints;
        # other X pages are left as the link already posted in the channel.
        if domain in self._X_HOSTS or f"www.{domain}" in self._X_HOSTS:
            if self._x_status_id(url) is not None:
                message = self._fetch_x_post_message(url)
                connection.privmsg(
                    channel,
                    message or "[ X post unavailable or private. ]",
                )
            return

        message = ""

        if domain in ["sec.gov"]:
            headers = {
                'User-Agent': f'IRCInvestmentBot/1.0 ({self.owner_email})'
            }

            try:
                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    title = soup.find("title").text
                    message = f"[ {title} ]"
            except Exception as e:
                logger.debug(f"Exception fetching SEC link: {str(e)}")
                return

        if 'linkedin.com/posts/' in url:
            try:
                response = requests.get(url)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    message = soup.select_one("article .attributed-text-segment-list__container p").text

                    import unicodedata

                    message = unicodedata.normalize("NFKC", message)
                    message = re.sub(r"\s+", " ", message)
                    message = message.strip()

                    if len(message.encode('utf-8')) >= 495:
                        message = message[:447] + '...'
            except Exception as e:
                logger.debug(f"Exception fetching LinkedIn post: {str(e)}")
                return

        if len(message) < 1:
            actual_url = f"https://news.google.com/rss/search?q={url}"
            headers = {
                "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                "Accept": "application/rss+xml, application/xml, text/xml, */*"
            }

            try:
                response = requests.get(actual_url, headers=headers, timeout=15)

                if response.status_code == 200:
                    rss_feed = response.text
                    logger.debug(f"Successfully queried Google News RSS feed for {domain}.")

                    with open('./rss.txt', 'w') as rss_file:
                        print(rss_feed, file=rss_file)
                        rss_file.close()
                        logger.debug(f"Successfully queried Google News RSS feed for {domain} into a text file.")

                    try:
                        soup = BeautifulSoup(rss_feed, features="xml")
                        item = soup.find("item")

                        if item is not None:
                            title = item.find("title")

                            if title is not None:
                                title = title.contents[0]

                                if title != "Google News":
                                    message = f"[ {title} ]"
                            else:
                                logger.debug(f"Title does not exist in Google News RSS feed for {domain}.")
                        else:
                            logger.debug(f"Item does not exist in Google News RSS feed for {domain}.")
                    except Exception as e:
                        logger.debug(f"Exception parsing RSS feed from Google News for {domain}: {str(e)})")
            except Exception as e:
                logger.debug(f"Exception fetching Google News RSS link for {domain}: {str(e)}")
                return

        if len(message) > 0:
            logger.debug(f"Queried {url} directly, so not using Playwright.")
            connection.privmsg(channel, f"{message}")
            return

        queue = Queue()
        process = Process(target=self.run_playwright, args=(url, queue))
        process.start()
        process.join(60)  # Wait up to 60 seconds for the process to complete
        if process.is_alive():
            process.terminate()
            logger.debug(f"Timeout processing URL {url} from command {self.current_command}")
            connection.privmsg(channel, f"Timeout processing {url}")
            return
        message = queue.get()
        message = message.replace("\n", "")

        try:
            connection.privmsg(channel, f"{message}")
        except irc.client.MessageTooLong as e:
            logger.debug(f"Message too long: {str(e)}")
            connection.privmsg(channel, f"Message too long: {str(e)}")

    def handle_time(self, connection, sender, message, channel):
        """Handle !time command."""
        current_time = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
        connection.privmsg(channel, f"Current time: {current_time}")

    def handle_last_seen(self, connection, sender, message, channel):
        """Handle !seen command."""
        target = re.sub(r"^!seen ", "", message)
        target = re.sub(r"^ ", "", target)
        self.nickserv_requests[target.lower()] = (sender, time.time())
        self._channel = channel
        self._target_user = target.lower()
        connection.privmsg("NickServ", f"INFO {target}")

    def handle_bond_prices(self, connection, sender, message, channel):
        """Handle .bond / .bonds / .yield / .yields command."""

        bond_indices = [
            {
                'index': 'US1Y',
                'name': '1Y'
            },
            {
                'index': 'US2Y',
                'name': '2Y',
            },
            {
                'index': 'US5Y',
                'name': '5Y'
            },
            {
                'index': 'US10Y',
                'name': '10Y',
            },
            {
                'index': 'US30Y',
                'name': '30Y'
            }
        ]

        message = ""

        for bond in bond_indices:
            url = f"https://www.cnbc.com/quotes/{quote(bond['index'])}"

            try:
                headers = {
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    price = soup.select('h3.Summary-title + ul > li.Summary-stat:nth-child(5) > span.Summary-value')
                    bond_yield = soup.select('.QuoteStrip-lastPrice')
                    price_at_previous_close = soup.select('h3.Summary-title + ul > li.Summary-stat:nth-child(8) > span.Summary-value')

                    if len(price) < 1 or len(price_at_previous_close) < 1 or len(bond_yield) < 1:
                        continue

                    price = str(price[0].text).strip()
                    bond_yield = str(bond_yield[0].text).strip()
                    price_at_previous_close = str(price_at_previous_close[0].text).strip()

                    try:
                        current_price = float(price)
                        previous_price = float(price_at_previous_close)

                        difference = ((current_price - previous_price) / previous_price) * 100
                        difference = math.floor(difference * 10 ** 4) / 10 ** 4
                        relative_change = (str(difference) + '%')

                        if relative_change.startswith('.'):
                            relative_change = '+0' + relative_change
                    except:
                        pass

                    relative_change_format_start = ""
                    relative_change_format_end = ""

                    if '-' in relative_change:
                        relative_change_format_start = "\x034"
                        relative_change_format_end = "\x0F"
                    else:
                        relative_change_format_start = "\x033"
                        relative_change_format_end = "\x0F"
                    
                    if len(message) < 1:
                        message += f"{bond['name']}: {price} (Price) {bond_yield} (Yield) {relative_change_format_start}{relative_change}{relative_change_format_end} (Price Change)"
                    else:
                        message += f" {bond['name']}: {price} (Price) {bond_yield} (Yield) {relative_change_format_start}{relative_change}{relative_change_format_end} (Price Change)"
                else:
                    logger.debug(f"Couldn't fetch bond data for {bond['name']}")
            except Exception as e:
                logger.debug(f"Exception querying bond maturity {bond['name']} from {url}")
            
        connection.privmsg(channel, message)

    def handle_oil_prices(self, connection, sender, message, channel):
        """Handle .oil command."""

        oil_indices = [
            {
                'index': 'WTI Crude Oil',
                'name': 'WTI Crude'
            },
            {
                'index': 'Brent Crude Oil',
                'name': 'ICE Brent Crude',
            },
            {
                'index': 'Natural Gas',
                'name': 'Nat Gas'
            },
            {
                'index': 'RBOB Gasoline',
                'name': 'RBOB Gas',
            },
        ]

        message = ""

        for oil_index in oil_indices:
            url = f"https://markets.ft.com/data/commodities/tearsheet/summary?c={quote_plus(oil_index['index'])}"

            try:
                headers = {
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    price = soup.select('.mod-tearsheet-overview__quote__bar > li:first-child .mod-ui-data-list__value')
                    relative_change = soup.select('.mod-tearsheet-overview__quote__bar > li:nth-child(2) .mod-ui-data-list__value')

                    if len(price) < 1 or len(relative_change) < 1:
                        continue

                    price = str(price[0].text).strip()
                    relative_change = str(relative_change[0].text).split('/')[1].strip()

                    relative_change_format_start = ""
                    relative_change_format_end = ""

                    if '-' in relative_change:
                        relative_change_format_start = "\x034"
                        relative_change_format_end = "\x0F"
                    else:
                        relative_change_format_start = "\x033"
                        relative_change_format_end = "\x0F"
                    
                    if len(message) < 1:
                        message += f"{oil_index['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
                    else:
                        message += f" {oil_index['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
                else:
                    logger.debug(f"Couldn't fetch oil data for {oil_index['name']}")
            except Exception as e:
                logger.debug(f"Exception querying oil index {oil_index['name']} from {url}")
            
        connection.privmsg(channel, message)

    def handle_currency_prices(self, connection, sender, message, channel):
        """Handle .currency command."""

        currencies = [
            {
                'index': 'GBP=',
                'name': 'GBPUSD'
            },
            {
                'index': 'JPY=X',
                'name': 'USDJPY',
            },
            {
                'index': 'EUR=X',
                'name': 'EURUSD'
            },
            {
                'index': 'CNY=',
                'name': 'USDCNY',
            },
            {
                'index': 'CAD=',
                'name': 'USDCAD',
            },
            {
                'index': 'MXN=',
                'name': 'USDMXN',
            },
            {
                'index': '@GC.1',
                'name': 'GOLD',
            },
            {
                'index': 'BTC.CB=',
                'name': 'BTC-USD',
            },
        ]

        message = ""

        for currency in currencies:
            url = f"https://www.cnbc.com/quotes/{quote(currency['index'])}"

            try:
                headers = {
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    price = soup.select('.QuoteStrip-lastPrice')
                    relative_change = soup.select('.QuoteStrip-lastPriceStripContainer > *:last-child > *:last-child')

                    if len(price) < 1 or len(relative_change) < 1:
                        continue

                    price = str(price[0].text).strip()
                    relative_change = str(relative_change[0].text).strip().replace('(', '').replace(')', '')

                    relative_change_format_start = ""
                    relative_change_format_end = ""

                    if '-' in relative_change:
                        relative_change_format_start = "\x034"
                        relative_change_format_end = "\x0F"
                    else:
                        relative_change_format_start = "\x033"
                        relative_change_format_end = "\x0F"
                    
                    if len(message) < 1:
                        message += f"{currency['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
                    else:
                        message += f" {currency['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
                else:
                    logger.debug(f"Couldn't fetch currency pair for {currency['name']}")
            except Exception as e:
                logger.debug(f"Exception querying currency pair {currency['name']} from {url}")
            
        connection.privmsg(channel, message)

    def handle_crypto_prices(self, connection, sender, message, channel):
        """Handle .crypto command."""

        ticker = re.sub(r"^\.(crypto|c) ", "", message)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        if ticker == '.c' or ticker == '.crypto' or len(ticker.strip()) < 1:
            connection.privmsg(channel, 'Please enter a cryptocurrency ticker.')
            return

        message = ""
        url = "https://coinmarketcap.com/"

        try:
            headers = {
                'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
            }

            response = requests.get(url, headers=headers)

            if response.status_code == 200:
                tree = html.fromstring(response.text)
                price = tree.xpath(f"//p[contains(@class, 'coin-item-symbol') and text() = '{ticker.upper()}']/ancestor::td/following-sibling::td[1]")[0]
                name = tree.xpath(f"//p[contains(@class, 'coin-item-symbol') and text() = '{ticker.upper()}']/parent::div/preceding-sibling::p/text()")[0]
                one_hour_percent_change = tree.xpath(f"//p[contains(@class, 'coin-item-symbol') and text() = '{ticker.upper()}']/ancestor::td/following-sibling::td[2]")[0]
                one_hour_percent_change_element = etree.tostring(one_hour_percent_change)
                one_hour_percent_change_element = one_hour_percent_change_element.decode('ascii')
                price_element = etree.tostring(price)
                price_element = price_element.decode('ascii')
                price_element = re.sub('<[^<]+?>', '', price_element)
                price = price_element

                absolute_change_format_start = ""
                absolute_change_format_end = ""
                absolute_change_symbol = '+'

                if 'icon-Caret-down' in one_hour_percent_change_element:
                    absolute_change_symbol = '-'
                    absolute_change_format_start = "\x034"
                    absolute_change_format_end = "\x0F"
                else:
                    absolute_change_format_start = "\x033"
                    absolute_change_format_end = "\x0F"

                one_hour_percent_change_element = re.sub('<[^<]+?>', '', one_hour_percent_change_element)
                one_hour_percent_change = one_hour_percent_change_element

                message = f"{ticker.upper()}: {name} | {price} | {absolute_change_format_start}{absolute_change_symbol}{one_hour_percent_change}{absolute_change_format_end} (1hr absolute change)"
            else:
                logger.debug(f"Status code {response.status_code} returned")
        except Exception as e:
            logger.debug(f"Couldn't fetch coin data for {ticker}: {str(e)}")

        if len(message) < 1:
            message = f"Unable to find cryptocurrency with ticker {ticker}."

        connection.privmsg(channel, message)

    def get_mgmt(self, connection, sender, message, channel):
        """Handle .mgmt command."""
        ticker = re.sub(r"^\.mgmt ", "", message)
        ticker = re.sub(r"^ ", "", ticker)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        if ticker.strip() == ".mgmt" or len(ticker.strip()) < 1:
            connection.privmsg(channel, "Please enter a ticker.")
            return

        sec_corporate_roster_parser = SECCorporateRosterParser(ticker=ticker, user_agent_email=self.owner_email, capedge_session_token=self.capedge_session_token)
        final_roster = sec_corporate_roster_parser.run_pipeline()
        execs = []
        directors = []

        if len(final_roster["executives"]) > 0:
            execs = [f"{name} ({title})" for name, title in final_roster["executives"].items()]

        message = f"Executives: {', '.join(execs)}" if len(execs) > 0 else f"No executives found for {ticker.upper()}."

        if len(final_roster["directors"]) > 0:
            directors = [f"{name} ({title})" for name, title in final_roster["directors"].items()]

        message_2 = f"Board: {', '.join(directors)}" if len(directors) > 0 else f"No board directors found for {ticker.upper()}."
        connection.privmsg(channel, message)
        connection.privmsg(channel, message_2)

    def display_help_prompt(self, connection, sender, message, channel):
        requested_command = re.sub(r"^\.help ", "", message)
        requested_command = re.sub(r"^ ", "", requested_command)

        if requested_command != '.help':
            if requested_command in list(self.command_handlers.keys()):
                source_code = inspect.getsource(self.command_handlers[requested_command])
                source_code = textwrap.dedent(source_code)
                using_yf = 'yf.' in source_code
                extracted_uris = self.extract_http_method_uris(source_code, using_yf)

                if len(extracted_uris) > 0:
                    message = f"The following URIs are invoked: {', '.join(extracted_uris)}"
                elif using_yf:
                    message = f"The requested command is using the Yahoo Finance API."
                else:
                    message = 'No URIs are invoked.'

                    if ".reports" in requested_command:
                        message_2 = "You can pass a report to the command to return only that report, e.g. .reports Jobs Report, or alternatively just pass .reports by itself to return all reports listed above."
                        tree = ast.parse(source_code)

                        for node in ast.walk(tree):
                            if isinstance(node, ast.Assign) and isinstance(node.value, (ast.List)):
                                try:
                                    reports = ast.literal_eval(node.value)

                                    if len(reports) < 1:
                                        continue

                                    names = [d["name"] for d in reports if isinstance(d, dict) and d.get("name")]

                                    if len(names) < 1:
                                        continue

                                    urls = [d["url"] for d in reports if isinstance(d, dict) and d.get("url")]
                                    domains = [urlparse(url).hostname for url in urls]
                                    message = "Available reports: " + ", ".join(names) + "."
                                    message_2 = "Report URLs: " + ", ".join(domains) + "."
                                    message_3 = "You can pass a single report name to .reports, like .reports Jobs Report, to retrieve the data from that report only, or pass .reports to return data from all listed reports."
                                except ValueError:
                                    continue

                            if isinstance(node, ast.Assign) and isinstance(node.value, (ast.Dict)):
                                try:
                                    aliases = ast.literal_eval(node.value)

                                    if len(aliases) < 1:
                                        continue

                                    alias_names = ( [ f"{key} => {value}" for key, value in aliases.items() if key and value ] if isinstance(aliases, dict) else [] )

                                    if len(alias_names) < 1:
                                        continue

                                    message_4 = message_3
                                    message_3 = message_2
                                    message_2 = "Report aliases: " + ", ".join(alias_names) + "."
                                except ValueError:
                                    continue
            else:
                message = f'{requested_command} does not exist. Make sure it is prefixed with a dot (.).'
        else:
            pattern = re.compile('^\.')
            ported_commands = [ command for command in list(self.command_handlers.keys()) if pattern.match(command) and command != '.help' ]
            message = 'Commands: ' + " ".join(ported_commands)
            message_2 = 'You can pass any of these commands as arguments to .help to see which URLs they invoke'

        connection.privmsg(channel, message)

        if 'message_2' in locals():
            connection.privmsg(channel, message_2)

        if 'message_3' in locals():
            connection.privmsg(channel, message_3)

    def handle_futures_prices(self, connection, sender, message, channel):
        """Handle .futures command."""

        futures = [
            {
                'index': 'ES=F',
                'name': 'S&P 500'
            },
            {
                'index': 'NQ=F',
                'name': 'Nasdaq 100'
            },
            {
                'index': 'YM=F',
                'name': 'Mini-Dow'
            },
            {
                'index': 'RTY=F',
                'name': 'Russell 2000'
            },
        ]

        message = ""

        for future in futures:
            stock = yf.Ticker(future['index'])
            data = stock.info
            price = data.get("currentPrice")

            if price is None:
                price = data.get("regularMarketPrice")

            previous_price = data.get("regularMarketPreviousClose", 0.0)
            relative_change = ((price / previous_price) - 1.0) * 100.0

            relative_change_percent_symbol = ''
            relative_change_format_start = ''
            relative_change_format_end = ''

            if relative_change > 0:
                relative_change_percent_symbol = '+'
                relative_change_format_start = "\x033"
                relative_change_format_end = "\x0F"
            elif relative_change < 0:
                relative_change_format_start = "\x034"
                relative_change_format_end = "\x0F"

            relative_change = round(relative_change, 2)
            decimal_places = re.sub(r"\-?[0-9]{1,}\.", "", str(relative_change))

            if len(decimal_places) < 2:
                relative_change = str(relative_change) + '0'

            if len(message) < 1:
                message += f"{future['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
            else:
                message += f" {future['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
        connection.privmsg(channel, message)

    def handle_market_prices(self, connection, sender, message, channel):
        """Handle .market / .markets command."""

        market_indices = [
            {
                'index': '.DJI',
                'name': 'Dow Jones'
            },
            {
                'index': '.SPX',
                'name': 'S&P 500',
            },
            {
                'index': '.RUT',
                'name': 'Russell 2000',
            },
            {
                'index': '.IXIC',
                'name': 'NASDAQ Composite'
            },
            {
                'index': '.VIX',
                'name': 'VIX'
            }
        ]

        message = ""

        for market_index in market_indices:
            url = f"https://www.cnbc.com/quotes/{market_index['index']}"

            try:
                headers = {
                    'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    price = soup.select('.QuoteStrip-lastPrice')
                    relative_change = soup.select('.QuoteStrip-lastPriceStripContainer > span:last-child > span:last-child')

                    if len(price) < 1 or len(relative_change) < 1:
                        continue

                    price = str(price[0].text).strip()
                    relative_change = str(relative_change[0].text).strip()
                    relative_change = re.sub(r'[()]', '', relative_change)
                    relative_change_format_start = ''
                    relative_change_format_end = ''

                    if '+' in relative_change:
                        relative_change_format_start = "\x033"
                        relative_change_format_end = "\x0F"
                    else:
                        relative_change_format_start = "\x034"
                        relative_change_format_end = "\x0F"
                    
                    if len(message) < 1:
                        message += f"{market_index['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
                    else:
                        message += f" {market_index['name']}: {price} {relative_change_format_start}{relative_change}{relative_change_format_end}"
            except Exception as e:
                logger.debug(f"Exception querying market index {market_index['name']} from {url}")
            
        connection.privmsg(channel, message)

    def handle_sector_news(self, connection, sender, message, channel):
        """Handle .trends command."""

        valid_sectors = [
            'basic-materials',
            'communication-services',
            'consumer-cyclical',
            'consumer-defensive',
            'energy',
            'financial-services',
            'healthcare',
            'industrials',
            'real-estate',
            'technology',
            'utilities'
        ]

        sector_string = re.sub(r"^.trends ", "", message)
        region = 'US'

        if sector_string == '.sector':
            connection.privmsg(channel, 'Please enter a valid sector (e.g. consumer-cyclical, basic-materials) or a valid industry (e.g. specialty-chemicals, advertising-agencies). For a full list of permitted values, see https://ranaroussi.github.io/yfinance/reference/api/yfinance.Sector.html. If there is an ampersand in a value, e.g. Oil & Gas E&P, pass oil-gas-e-p instead. You can pass a second parameter, an ISO 3166-1 alpha-2 country code, to restrict results by country.')
            return

        if ' ' in sector_string:
            sector_string = sector_string.split()
            region = sector_string[1]
            sector_string = sector_string[0]

        if sector_string in valid_sectors:
            sector = yf.Sector(sector_string, region=region)
        else:
            sector = yf.Industry(sector_string, region=region)

        sector_companies = sector.top_companies
        news_items = []

        for symbol, row in sector_companies.iterrows():
            if len(news_items) > 4:
                break

            name = row.get("name") or row.get("shortName") or "N/A"
            name = " ".join(str(name).split())

            try:
                headers = {
                        'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                url = f"https://finviz.com/quote.ashx?t={symbol}"
                response = requests.get(url, headers=headers)

                if response.status_code == 404:
                    url = ""
                    stock = yf.Ticker(symbol)
                    data = stock.info

                    if len(data) < 2:
                        continue

                    news = stock.get_news(count=1, tab="all")

                    if len(news) < 1:
                        logger.debug(f"We could not find any news items for symbol {symbol} on Yahoo Finance for {self.current_command}.")
                        continue

                    for index, news_item in enumerate(news):
                        news_url = news_item['content']['canonicalUrl']['url']
                        news_title = news_item['content']['title']

                        news_item_dict = {
                            'link': news_url,
                            'title': news_title
                        }

                        news_items.append(news_item_dict)

                if response.status_code == 200:
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    for index, news_item in zip(range(1), soup.select('#news-table > tr')):
                        news_item_dict = {
                            'link': news_item.find('a').get('href'),
                            'title': news_item.find('a').text
                        }

                        if news_item_dict['link'].startswith('/'):
                            news_item_dict['link'] = 'https://finviz.com' + news_item_dict['link']

                        news_items.append(news_item_dict)
                elif response.status_code != 200 and len(news_items) < 1:
                    continue
            except Exception as e:
                continue

        if len(news_items) < 1:
            connection.privmsg(channel, f"Unable to find news items for sector / industry: {sector_string}")
            return

        for news_item in news_items:
            connection.privmsg(channel, f"{news_item['link'].strip()} ({news_item['title'].strip()})")

    def fetch_pure_play_stocks(self, connection, sender, message, channel):
        """Handle .pureplays command."""

        segment = re.sub(r"^.pureplays ", "", message)
        segment = re.sub(r"^.pureplays", "", segment)
        segment = segment.strip()
        valid_segments = ", ".join(sorted(self.segment_mappings.keys()))

        if len(segment) < 1:
            connection.privmsg(channel, "Please enter a segment.")
            connection.privmsg(channel, f"Valid segments are: {valid_segments}.")
            return

        try:
            industries = self.segment_mappings[segment]
        except KeyError as e:
            connection.privmsg(channel, f"{segment} is not a valid segment.")
            connection.privmsg(channel, f"Valid segments are: {valid_segments}.")
            return

        # ------------------------------------------------------------------
        # Pure-play filtering.
        #
        # The industries mapped to a segment are only a candidate pool: e.g.
        # "ai" pulls in software, IT services, semiconductors, internet and
        # credit-services companies, most of which are not AI pure plays.
        # Each candidate is therefore scored against its Yahoo Finance
        # longBusinessSummary.  A company is kept only if:
        #
        #   * segment terms are prominent, especially in the opening of the
        #     summary, where Yahoo describes the company's main business; and
        #   * the opening does not describe a different primary business
        #     (cybersecurity, payments, CRM, consulting, social media, ...)
        #     or a diversified portfolio of unrelated businesses.
        #
        # This is a heuristic, not a revenue-segment audit: Yahoo summaries
        # do not give a reliable segment revenue split for every company.
        # ------------------------------------------------------------------
        from concurrent.futures import ThreadPoolExecutor, as_completed

        segment_key = segment.strip().lower()
        pure_play_profiles = {
            "ai": {
                "min_score": 7,
                "strong": [
                    r"artificial intelligence",
                    r"data and artificial intelligence",
                    r"artificial intelligence platform",
                    r"generative ai",
                    r"\bai infrastructure\b",
                    r"\bai platform\b",
                    r"\bai solutions\b",
                    r"\bai models?\b",
                    r"\bai company\b",
                    r"\bai factory\b",
                    r"\bai industry\b",
                    r"\bai cloud\b",
                    r"gpu clusters?",
                    r"accelerated compute",
                    r"machine learning",
                    r"large language model",
                    r"\bagentic\b",
                    r"\bai accelerators?\b",
                    r"\bai compute\b",
                    r"\bai agents?\b",
                    r"ai-powered",
                    r"intelligence-powered",
                    r"ai-driven",
                    r"ai-enabled",
                ],
                # A different primary business in the opening description.
                "veto": [
                    r"cybersecurity",
                    r"cloud security",
                    r"identity partner",
                    r"customer relationship management",
                    r"digital media segment",
                    r"consulting and managed services",
                    r"professional services company",
                    r"business process management",
                    r"customer experience",
                    r"payments? (?:technology|processing|company)",
                    r"social commerce",
                    r"web browsers",
                    r"travel and expense",
                    r"business communication",
                    r"marketing automation",
                    r"b2c crm|combines marketing",
                    r"human capital",
                    r"payroll",
                    r"commerce technology",
                    r"audio streaming",
                    r"semiconductor company",
                    r"operates as a semiconductor",
                    r"lending platform",
                    r"animation streaming",
                    r"research and advisory",
                    r"outsourced digital services",
                    r"technology services in",
                    r"information technology services",
                    r"integrated solutions and services",
                    r"various products and platforms",
                    r"connect and share",
                    r"digital workflows",
                    r"software supply chain",
                    r"cloud-based data platform",
                    r"hyperconverged infrastructure",
                    r"services and solutions for government",
                    r"digital asset mining",
                    r"computational, ai-driven software",
                    r"research and development company focuses on wireless",
                    r"video communications",
                    r"data security",
                    r"vulnerability management",
                    r"silicon timing",
                    r"technical, engineering, and mission",
                    r"observability",
                    r"electronic signature",
                    r"low-code",
                    r"data protection solutions",
                ],
            },
            "cloud": {
                "min_score": 7,
                "strong": [
                    r"cloud services provider",
                    r"cloud infrastructure",
                    r"cloud platform",
                    r"cloud computing",
                    r"cloud-based .*platform",
                    r"multi-cloud",
                    r"multicloud",
                    r"hybrid cloud",
                    r"infrastructure-as-a-service",
                    r"platform-as-a-service",
                    r"cloud storage",
                    r"cloud database",
                    r"database-as-a-service",
                    r"cloud security company",
                    r"cloud-delivered",
                    r"cloud native",
                    r"cloud-native",
                    r"cloud content management",
                    r"\bcloud\b",
                ],
                "veto": [
                    r"portfolio of technology solutions",
                    r"enterprise information technology frameworks",
                    r"commerce and financial",
                    r"domain name registry",
                    r"websites \+ marketing",
                    r"e-commerce enabled",
                    r"customer engagement platform",
                    r"payment",
                    r"point-of-sale|restaurant",
                    r"identity partner",
                    r"identity security",
                    r"cybersecurity",
                    r"network security",
                    r"it security",
                    r"cyber exposure",
                    r"vulnerability management",
                    r"software development lifecycle",
                    r"robotic process automation",
                    r"communications, entertainment",
                    r"digital asset",
                    r"bitcoin",
                    r"electronic design automation",
                    r"semiconductor",
                    r"data security solutions",
                    r"marketing automation|consumer intelligence",
                    r"content collaboration platform",
                ],
            },
            "semis": {
                "min_score": 6,
                "strong": [
                    r"semiconductor",
                    r"integrated circuits?",
                    r"\bsilicon\b",
                    r"wafer",
                    r"fabless",
                    r"foundry",
                    r"photomask",
                    r"\bchips?\b",
                    r"system-on-a-chip",
                    r"field programmable",
                    r"memory and storage products",
                    r"\bgpus?\b",
                    r"graphics processing",
                    r"accelerated computing",
                    r"spintronic",
                    r"radio frequency",
                    r"connectivity solutions",
                ],
                # In a semiconductor industry, but not a semiconductor
                # pure play (lasers, infrastructure software, robotics...).
                "veto": [
                    r"fiber lasers",
                    r"infrastructure software",
                    r"bitcoin",
                    r"digital asset",
                    r"robotics segment|robotics products",
                    r"auto/electric vehicle",
                ],
            },
        }
        profile = pure_play_profiles.get(
            segment_key,
            {
                "min_score": 7,
                "strong": [re.escape(segment_key.replace("-", " "))],
                "veto": [],
            },
        )

        def pure_play_score(summary, candidate_industries):
            """Return (score, veto_hits) for one longBusinessSummary."""
            text = " ".join(str(summary or "").lower().split())
            if not text:
                return 0, ["no longBusinessSummary"]

            # Yahoo puts the main business first; terms buried later are
            # usually a feature, a customer industry or a side segment.
            opening = text[:450]
            score = 0
            for pattern in profile["strong"]:
                whole_hits = len(re.findall(pattern, text))
                if not whole_hits:
                    continue
                if re.search(pattern, opening):
                    score += 4
                # Presence anywhere, plus a little for repeated use, so a
                # summary that keeps returning to the segment outranks one
                # that mentions it once in passing.
                score += 2 + min(whole_hits - 1, 2)

            # The mapped industries are themselves exact for semis, unlike
            # the broad industries mapped to ai/cloud.
            if segment_key == "semis" and any(
                industry.startswith("semiconductor")
                for industry in candidate_industries
            ):
                score += 4

            veto_hits = [
                pattern
                for pattern in profile["veto"]
                if re.search(pattern, opening)
            ]
            return score, veto_hits

        # Collect the candidate pool first, de-duplicated across industries,
        # so each company's summary is fetched only once per command.
        candidates = {}
        for industry in industries:
            # Yahoo industry keys use a plain hyphen, e.g.
            # "software-infrastructure"; the mappings use an em dash.
            industry_key = (
                str(industry)
                .replace("\u2014", "-")
                .replace("\u2013", "-")
                .strip()
                .lower()
            )
            logger.debug(
                f"From {self.current_command} / {segment} (Segment): "
                f"{industry_key} (Industry)"
            )
            sector_companies = None
            for attempt in range(3):
                try:
                    sector_companies = yf.Industry(industry_key).top_companies
                except Exception as e:
                    logger.debug(
                        f"Unable to fetch industry {industry_key} for "
                        f"{self.current_command}: {e}"
                    )
                    sector_companies = None
                if sector_companies is not None and len(sector_companies) > 0:
                    break
                # Yahoo intermittently returns nothing (e.g. rate
                # limiting); a short pause usually clears it.
                if attempt < 2:
                    time.sleep(1 + attempt)

            if sector_companies is None or len(sector_companies) < 1:
                logger.debug(
                    f"No companies for industry {industry_key} for "
                    f"segment {segment}."
                )
                continue

            for symbol, row in sector_companies.iterrows():
                symbol = str(symbol).strip()
                if not symbol:
                    continue
                name = row.get("name") or row.get("shortName") or ""
                name = " ".join(str(name).split())
                if name.lower() == "nan":
                    name = ""
                candidate = candidates.setdefault(
                    symbol,
                    {
                        "symbol": symbol,
                        "name": name,
                        "industries": [],
                        "order": len(candidates),
                    },
                )
                if not candidate["name"] and name:
                    candidate["name"] = name
                if industry_key not in candidate["industries"]:
                    candidate["industries"].append(industry_key)

        if not candidates:
            connection.privmsg(
                channel,
                f"Yahoo Finance returned no companies for segment {segment}; please try again.",
            )
            return

        # Fetch longBusinessSummary values concurrently and cache them on
        # the bot, as .pureplays would otherwise refetch hundreds of
        # company profiles on every invocation.
        summary_cache = getattr(self, "_pure_play_summary_cache", None)
        if summary_cache is None:
            summary_cache = {}
            self._pure_play_summary_cache = summary_cache

        def fetch_summary(symbol):
            for attempt in range(2):
                try:
                    info = yf.Ticker(symbol).info or {}
                except Exception as e:
                    logger.debug(
                        f"Unable to fetch Yahoo Finance info for {symbol} "
                        f"for {self.current_command}: {e}"
                    )
                    info = {}
                summary = info.get("longBusinessSummary") or ""
                if summary:
                    name = info.get("longName") or info.get("shortName") or ""
                    return symbol, summary, str(name)
                if attempt < 1:
                    time.sleep(1)
            return symbol, "", ""

        uncached = [symbol for symbol in candidates if symbol not in summary_cache]
        if uncached:
            with ThreadPoolExecutor(max_workers=4) as executor:
                futures = [
                    executor.submit(fetch_summary, symbol)
                    for symbol in uncached
                ]
                for future in as_completed(futures):
                    symbol, summary, name = future.result()
                    # Do not cache failures, or a transient Yahoo error
                    # would filter the company out until the bot restarts.
                    if summary:
                        summary_cache[symbol] = (summary, name)

        pure_plays = []
        for candidate in candidates.values():
            summary, info_name = summary_cache.get(
                candidate["symbol"], ("", "")
            )
            if not candidate["name"] and info_name:
                candidate["name"] = " ".join(info_name.split())
            score, veto_hits = pure_play_score(
                summary, candidate["industries"]
            )
            candidate["score"] = score
            if score >= profile["min_score"] and not veto_hits:
                pure_plays.append(candidate)
            else:
                logger.debug(
                    f"Filtered out {candidate['symbol']} from "
                    f"{segment} pure plays: score={score}, "
                    f"veto={veto_hits}"
                )

        if not pure_plays:
            connection.privmsg(
                channel,
                f"No {segment} pure plays found in the mapped industries.",
            )
            return

        # Keep Yahoo's top-companies order (largest first) rather than
        # reordering by score, which would put obscure names first.
        pure_plays.sort(key=lambda c: c["order"])

        formatted_lines = [
            f"{candidate['symbol']} ({candidate['name'] or 'N/A'})"
            for candidate in pure_plays
        ]

        connection.privmsg(
            channel,
            f"Pure plays ({segment}): {len(formatted_lines)} companies",
        )

        # Pack entries into IRC-safe lines: at most 10 per line, and never
        # over the bot's byte limit (truncating with ... if one entry
        # alone would not fit).
        current_line = []
        for entry in formatted_lines:
            if len(entry.encode("utf-8")) > IRC_MAX_LENGTH - 3:
                entry = entry[: IRC_MAX_LENGTH - 3].rstrip() + "..."
            trial = " | ".join(current_line + [entry])
            if current_line and (
                len(current_line) >= 10
                or len(trial.encode("utf-8")) > IRC_MAX_LENGTH
            ):
                connection.privmsg(channel, " | ".join(current_line))
                current_line = [entry]
            else:
                current_line.append(entry)
        if current_line:
            connection.privmsg(channel, " | ".join(current_line))

    def handle_sector_company_listings(self, connection, sender, message, channel):
        """Handle .sector command."""

        valid_sectors = [
            'basic-materials',
            'communication-services',
            'consumer-cyclical',
            'consumer-defensive',
            'energy',
            'financial-services',
            'healthcare',
            'industrials',
            'real-estate',
            'technology',
            'utilities'
        ]

        sector_string = re.sub(r"^.sector ", "", message)
        region = 'US'

        if sector_string == '.sector':
            connection.privmsg(channel, 'Please enter a valid sector (e.g. consumer-cyclical, basic-materials) or a valid industry (e.g. specialty-chemicals, advertising-agencies). For a full list of permitted values, see https://ranaroussi.github.io/yfinance/reference/api/yfinance.Sector.html. If there is an ampersand in a value, e.g. Oil & Gas E&P, pass oil-gas-e-p instead. You can pass a second parameter, an ISO 3166-1 alpha-2 country code, to restrict results by country.')
            return

        if ' ' in sector_string:
            sector_string = sector_string.split()
            region = sector_string[1]
            sector_string = sector_string[0]
 
        if sector_string in valid_sectors:
            sector = yf.Sector(sector_string, region=region)
        else:
            sector = yf.Industry(sector_string, region=region)

        sector_companies = sector.top_companies

        formatted_lines = []

        for symbol, row in sector_companies.iterrows():
            name = row.get("name") or row.get("shortName") or "N/A"
            name = " ".join(str(name).split())
            formatted_lines.append(f"{symbol} ({name})")

        message = " | ".join(formatted_lines[:10])

        if len(message) < 1:
            message = f"No tickers found for {sector_string}"

        formatted_lines = formatted_lines[10:]
        message_2 = ''
        message_3 = ''
        message_4 = ''
        message_5 = ''
        message_6 = ''
        message_7 = ''
        message_8 = ''
        message_9 = ''
        message_10 = ''

        if len(formatted_lines) > 0:
            message_2 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_3 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_4 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_5 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_6 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_7 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_8 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_9 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]

        if len(formatted_lines) > 0:
            message_10 = " | ".join(formatted_lines[:10])
            formatted_lines = formatted_lines[10:]
        
        connection.privmsg(channel, message)

        if len('message_2') > 0:
            connection.privmsg(channel, message_2)

        if len('message_3') > 0:
            connection.privmsg(channel, message_3)

        if len('message_4') > 0:
            connection.privmsg(channel, message_4)

        if len('message_5') > 0:
            connection.privmsg(channel, message_5)

        if len('message_6') > 0:
            connection.privmsg(channel, message_6)

        if len('message_7') > 0:
            connection.privmsg(channel, message_7)

        if len('message_8') > 0:
            connection.privmsg(channel, message_8)

        if len('message_9') > 0:
            connection.privmsg(channel, message_9)

        if len('message_10') > 0:
            connection.privmsg(channel, message_10)

    def fetch_top_holdings(self, connection, sender, message, channel):
        """Handle .holdings command."""

        ticker = re.sub(r"^\.holdings ", "", message)
        ticker = re.sub(r"^ ", "", ticker)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        if ticker == "":
            connection.privmsg(channel, f"Please enter a valid ticker, e.g. $MSFT, MSFT, $msft, msft")
            return

        stock = yf.Ticker(ticker)

        if len(stock.info) < 2:
            connection.privmsg(channel, f"Ticker does not exist.")
            return

        data = stock.funds_data

        if data is None:
            connection.privmsg(channel, f"{ticker} is not a fund.")
            return

        try:
            if data.top_holdings is None:
                connection.privmsg(channel, f"Cannot find top holdings for {ticker}.")
                return
        except yf.exceptions.YFDataException as e:
            if "No Fund data found" in str(e):
                connection.privmsg(channel, f"{ticker} is not a fund.")
                return

        holdings = data.top_holdings
        message = "Top holdings: " + ", ".join(holdings.reset_index().apply(lambda r: f"{r['Symbol']} ({r['Name']}) {r['Holding Percent']*100:.1f}%", axis=1))
        connection.privmsg(channel, message)

    def handle_stock_news(self, connection, sender, message, channel):
        """Handle .news command."""

        ticker = re.sub(r"^\.news ", "", message)
        ticker = re.sub(r"^ ", "", ticker)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        news_items = []

        if ticker == '.news':
            try:
                tickers = []
                url = "https://finviz.com/news?v=3"
                headers = {
                        'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                response = requests.get(url, headers=headers)

                if response.status_code == 200:
                    logger.debug("Fetching all news items...")
                    content = response.text

                    soup = BeautifulSoup(content, "html.parser")

                    for index, news_item in zip(range(10), soup.select('#news table > tr')):
                        if len(news_items) == 5:
                            break

                        news_item_ticker = news_item.select_one('a[data-boxover-ticker]').get('data-boxover-ticker')

                        if news_item_ticker in tickers:
                            continue

                        tickers.append(news_item_ticker)

                        news_item_dict = {
                            'link': news_item.select_one('a.nn-tab-link').get('href'),
                            'title': news_item.select_one('a.nn-tab-link').text
                        }

                        if news_item_dict['link'].startswith('/'):
                            news_item_dict['link'] = 'https://finviz.com' + news_item_dict['link']

                        news_items.append(news_item_dict)
                else:
                    logger.debug(f"The status code for all news: {response.status_code}")
            except Exception as e:
                logger.debug(f"The error handling all news fetch: {str(e)}")

        logger.debug(f"The news item count: {len(news_items)}")
        logger.debug(f"The news ticker: {ticker}")

        if len(news_items) == 0 and ticker != '.news':
            try:
                headers = {
                        'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/117.0.0.0 Safari/537.36'
                }

                url = f"https://finviz.com/quote.ashx?t={ticker}"
                response = requests.get(url, headers=headers)
                logger.debug(f"The status code from {url}: {response.status_code}")

                if response.status_code == 404:
                    logger.debug(f"Checking for {ticker} news on YF...")
                    url = ""
                    stock = yf.Ticker(ticker)
                    data = stock.info
                    logger.debug(f"The YF data for news ticker {ticker}: {str(data)}")

                    if len(data) < 2:
                        connection.privmsg(channel, f"Securities / commodities ticker does not exist on either Finviz or Yahoo Finance.")
                        return

                    logger.debug(f"Preparing to lookup news on YF for {ticker}")
                    news = stock.get_news(count=10, tab="all")
                    logger.debug(f"The length of news items from YF: {len(news)}")

                    if len(news) < 1:
                        connection.privmsg(channel, f"We could not find any news items for symbol {ticker} on Yahoo Finance.")
                        return

                    for index, news_item in enumerate(news):
                        if len(news_items) == 5:
                            break

                        news_url = news_item['content']['canonicalUrl']['url']
                        news_title = news_item['content']['title']

                        news_item_dict = {
                            'link': news_url,
                            'title': news_title
                        }

                        news_items.append(news_item_dict)

                if response.status_code == 200:
                    logger.debug(f"Checking for {ticker} news on Finviz, which returned 200.")
                    content = response.text
                    soup = BeautifulSoup(content, "html.parser")
                    for index, news_item in zip(range(5), soup.select('#news-table > tr')):
                        news_item_dict = {
                            'link': news_item.find('a').get('href'),
                            'title': news_item.find('a').text
                        }

                        if news_item_dict['link'].startswith('/'):
                            news_item_dict['link'] = 'https://finviz.com' + news_item_dict['link']

                        news_items.append(news_item_dict)
                elif response.status_code != 200 and len(news_items) < 1:
                    logger.debug(f"Finviz returned {response.status_code} for {ticker}.")
                    connection.privmsg(channel, f"We could not find any news items for symbol {ticker} on Yahoo Finance.")
                    return [f"Error: {response.status_code} from Finviz"]
            except Exception as e:
                if "YAHOO! FINANCE IS CURRENTLY DOWN" in str(e):
                    logger.debug(f"Unable to return news from Yahoo Finance as currently down, and cannot find news for {ticker} on Finviz either.")
                    connection.privmsg(channel, f"Unable to return news from Yahoo Finance as currently down, and cannot find news for {ticker} on Finviz either.")
                else:
                    logger.debug(f"Finviz news request for {ticker} returned: {str(e)}.")
                    connection.privmsg(channel, f"Unable to find news for {ticker} due to critical error.")

                return [f"Exception fetching news: {str(e)}"]

        if len(news_items) < 1:
            if ticker == '.news':
                connection.privmsg(channel, f"No news items found.")
            else:
                connection.privmsg(channel, f"No news items found for {ticker}.")

            return [f"No news items for {ticker}."]

        for news_item in news_items:
            connection.privmsg(channel, f"{news_item['link'].strip()} ({news_item['title'].strip()})")

    def fetch_wikipedia_description(self, connection, sender, message, channel):
        """Handle .w command."""

        slug = re.sub(r"^\.w", "", message)
        slug = re.sub(" ", "", slug)

        if slug == "":
            connection.privmsg(channel, f"Please enter a valid Wikipedia URL slug.")
            return

        # Wikipedia requires a custom User-Agent identifying your application/contact
        headers = {
            'User-Agent': f'IRCInvestmentBot/1.0 ({self.owner_email})'
        }

        url = f"https://en.wikipedia.org/wiki/{slug}"
        response = requests.get(url, headers=headers)

        if response.status_code == 200:
            try:
                tree = html.fromstring(response.text)
                desc = tree.xpath(f"//*[@id=\"mw-content-text\"]//p[@id][not(self::node()[@class=\"mw-empty-elt\"])]")[0]
                desc_element = etree.tostring(desc)
                desc_element = desc_element.decode('ascii')
                desc_element = re.sub('<[^<]+?>', '', desc_element)
                message = desc_element.strip()
            except Exception as e:
                message = "Could not fetch Wikipedia description."
        else:
            message = f"Could not fetch Wikipedia description due to {response.status_code} error."

        connection.privmsg(channel, message)

    def fetch_earnings_calendar(self, connection, sender, message, channel):
        """Handle .calendar command by scraping Yahoo Finance earnings calendar."""
        now = datetime.now()
        dates_to_check = [
            ("this week", now),
            #("next week", now + timedelta(days=7))
        ]

        headers = {
            'User-Agent': generate_user_agent(),
            'Accept-Language': 'en-US,en;q=0.9',
        }

        for label, reference_date in dates_to_check:
            # Calculate Monday of the targeted week
            monday = reference_date - timedelta(days=reference_date.weekday())
            date_str = monday.strftime("%Y-%m-%d")

            url = f"https://finance.yahoo.com/calendar/earnings?day={date_str}"
            calendar_items = []

            try:
                response = requests.get(url, headers=headers, timeout=10)
                if response.status_code == 200:
                    soup = BeautifulSoup(response.text, "html.parser")
                    current_year = datetime.now().year
                    # Locate earnings table rows
                    rows = soup.select("table tbody tr")

                    for row in rows[:15]:  # Limit rows per week to avoid spamming channel
                        cols = [col.text.strip() for col in row.find_all("td")]
                        if len(cols) >= 3:
                            symbol = cols[0]
                            company = cols[1]
                            call_schedule = cols[3] if len(cols) > 2 else "N/A"
                            event_date_str = soup.select_one("[data-testid=\"cal-info\"] > p").get_text()
                            event_date_str = event_date_str.replace("Earnings On ", "")
                            full_event_date_str = f"{event_date_str} {current_year}"
                            event_date = datetime.strptime(full_event_date_str, "%a, %b %d %Y")
                            event_date = event_date.strftime("%d/%m/%Y")
 
                            # Standardize output entry
                            calendar_items.append(f"{symbol} ({company} - {event_date} ({call_schedule}))")

                if calendar_items:
                    formatted_events = ", ".join(calendar_items)
                    # Enforce byte limit safety for IRC messages
                    if len(formatted_events.encode('utf-8')) > 400:
                        formatted_events = formatted_events[:397] + "..."
                    message_text = f"Earnings {label} (starting {date_str}): {formatted_events}"
                else:
                    message_text = f"Earnings {label} (starting {date_str}): No major earnings releases found."

            except Exception as e:
                logger.error(f"Error scraping earnings calendar for {date_str}: {e}")
                message_text = f"Earnings {label}: Error fetching data."

            connection.privmsg(channel, message_text)

        message = "Acronyms used: TNS (Time Not Specified); DNS (Date Not Specified); BMO (Before Market Open); AMC (After Market Close); TAS (Transfer Agent System)."
        connection.privmsg(channel, message)

    def handle_base_rates(self, connection, sender, message, channel):
        """Handle .rates command."""

        headers = {
            "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
            "Accept": "application/html, */*"
        }

        url = "https://www.global-rates.com/en/interest-rates/central-banks/"
        message = ""
        response = requests.get(url, headers=headers, timeout=10)

        if response.status_code == 200:
            html_content = response.text

            with open('./rates.txt', 'w') as html_file:
                print(html_content, file=html_file)
                html_file.close()
                logger.debug(f"Successfully queried base rates into a text file.")

            try:
                tree = html.fromstring(html_content)

                countries = [
                    'United States',
                    'United Kingdom',
                    'Europe'
                ]

                for index, country in enumerate(countries):
                    is_last = index == len(countries) - 1
                    base_rate = tree.xpath(f"//table//td[normalize-space() = '{country}']/following-sibling::td[1]")[0]
                    base_rate_element = etree.tostring(base_rate)
                    base_rate_element = base_rate_element.decode('ascii')
                    base_rate_element = re.sub('<[^<]+?>', '', base_rate_element)
                    base_rate = base_rate_element.strip()
                    base_rate = base_rate.replace("%", "").replace(" ", "")
                    message += f"{country}: {base_rate}%"

                    if not is_last:
                        message += " "
            except Exception as e:
                logger.debug(f"The exception for .rates: {str(e)}")

                if len(message) < 1:
                    message = f"Unable to extract base rates. Please try again later."

        connection.privmsg(channel, message)

        rates_meeting_calendar_urls = [
            "https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm",
            "https://www.bankofengland.co.uk/monetary-policy/upcoming-mpc-dates",
            "https://www.ecb.europa.eu/press/govcdec/mopo/"
        ]

        # FOMC, MPC, Governing Council

        for url in rates_meeting_calendar_urls:
            if "federalreserve.gov" in url:
                committee = "FOMC"
                bank = "Federal Reserve"
            elif "bankofengland.co.uk" in url:
                committee = "MPC"
                bank = "Bank of England"
            else:
                committee = "Governing Council"
                bank = "European Central Bank"

            message = f"{committee}: "
            response = requests.get(url, headers=headers, timeout=10)

            if response.status_code == 200:
                html_content = response.text

                # Federal Reserve
                if committee == "FOMC":
                    soup = BeautifulSoup(html_content, "html.parser")
                    latest_meeting_link = soup.select_one("div#article > :nth-child(1 of div.panel.panel-default) :nth-last-child(1 of .row.fomc-meeting) > :nth-child(3 of div) > :nth-child(2 of a)")
                    link = latest_meeting_link.get("href") if latest_meeting_link else None

                    if link:
                        if link[:1] == "/":
                            link = urljoin(url, link)

                        decision = self.extract_rates_meeting_decision(link, headers, bank)
                        message += f"{decision}."
                    else:
                        message += "Could not extract the minutes for the latest rates meeting."
                # Bank of England
                elif committee == "MPC":
                    soup = BeautifulSoup(html_content, "html.parser")
                    latest_meeting_link = soup.select_one("main#main-content > :nth-child(1 of section.page-section) table > tbody > :nth-last-child(1 of tr) a")
                    link = latest_meeting_link.get("href") if latest_meeting_link else None

                    if link:
                        if link[:1] == "/":
                            link = urljoin(url, link)

                        decision = self.extract_rates_meeting_decision(link, headers, bank)
                        message += f"{decision}."
                    else:
                        message += "Could not extract the minutes for the latest rates meeting."
                # European Central Bank
                else:
                    soup = BeautifulSoup(html_content, "html.parser")
                    first_snippet = soup.find("dl", id="lazyload-container")["data-snippets"].split(",")[0]
                    snippet_url = f"{url}/{first_snippet.lstrip('../')}"
                    r = requests.get(snippet_url, headers=headers, timeout=15)
                    snippet_soup = BeautifulSoup(r.text, "html.parser")
                    dt = snippet_soup.find("dt")
                    dd = snippet_soup.find("dd")
                    link = dd.select_one(".title a")
                    link = link.get("href") if link else None

                    if link:
                        if link[:1] == "/":
                            link = urljoin(url, link)

                        decision = self.extract_rates_meeting_decision(link, headers, bank)
                        message += f"{decision}."
                    else:
                        message += "Could not extract the minutes for the latest rates meeting."

            else:
                message += "Could not fetch the rates meeting calendar."

            connection.privmsg(channel, message)

    def extract_rates_meeting_decision(self, url, headers, bank):
        response = requests.get(url, headers=headers, timeout=10)
        message = ""

        if response.status_code == 200:
            html_content = response.text
            soup = BeautifulSoup(html_content, "html.parser")

            if bank == "Federal Reserve":
                decision = soup.select_one("div#article > :nth-child(3) > :nth-child(2 of p)")
                message = decision.get_text()
            elif bank == "Bank of England":
                decision = soup.select_one("h2:not(.cookie-title)")
                message = decision.get_text()
            elif bank == "European Central Bank":
                decision = soup.select_one("main > .section > :nth-child(2 of p)")
                decision = decision.get_text()
                decision = decision.split(". ")[0] + "."
                message = decision
        else:
            message = f"Unable to return decision for latest rates meeting due to {request.status_code} error code."

        return message

    def fetch_latest_reports(self, connection, sender, message, channel):
        """Handle .reports command."""

        report_name = re.sub(r"^\.reports ", "", message)
        report_name = re.sub("^ ", "", report_name)
        report_name = re.sub(r"^\.reports", "", report_name)
        output_help_message = True

        reports = [
            {
                'name': 'Jobs Report',
                'url': 'https://www.bls.gov/feed/empsit.rss'
            },
            {
                'name': 'ADP National Employment Report',
                'url': 'https://adpemploymentreport.com'
            },
            {
                'name': 'CPI',
                'url': 'https://www.bls.gov/feed/bls_latest.rss'
            },
            {
                'name': 'PPI',
                'url': 'https://www.bls.gov/feed/ppi.rss'
            },
            {
                'name': 'PMI (Manufacturing)',
                'url': 'https://tradingeconomics.com/united-states/manufacturing-pmi'
            },
            {
                'name': 'PMI (Services)',
                'url': 'https://tradingeconomics.com/united-states/non-manufacturing-pmi'
            },
            {
                'name': 'Business Inventories',
                'url': 'https://www.census.gov/mtis/current/index.html'
            },
            {
                'name': 'PCE',
                'url': 'https://tradingeconomics.com/united-states/pce-price-index-annual-change'
            },
            {
                'name': 'Unemployment Claims',
                'url': 'https://fred.stlouisfed.org/release/tables?rid=180&eid=258888'
            },
            {
                'name': 'Housing',
                'url': 'https://www.census.gov/construction/nrc/current/index.html'
            },
            {
                'name': 'S&P Case-Shiller Home Price Index',
                'url': 'https://fred.stlouisfed.org/release/tables?rid=199&eid=243576#snid=243577'
            },
            {
                'name': 'University of Michigan Consumer Sentiment Index',
                'url': 'https://www.sca.isr.umich.edu/'
            },
            {
                'name': 'GDP',
                'url': 'https://www.bea.gov/data/gdp/gross-domestic-product'
            },
            {
                'name': 'Durable Goods Orders',
                'url': 'https://www.census.gov/manufacturing/m3/adv/current/index.html'
            }
        ]

        report_aliases = {
            "Jobless Claims": "Unemployment Claims",
            "Case-Shiller Index": "S&P Case-Shiller Home Price Index",
            "Case-Shiller": "S&P Case-Shiller Home Price Index"
        }

        if report_name != "":
            try:
                report_name = report_aliases[report_name]
            except KeyError:
                pass

            filtered_reports = [report for report in reports if report['name'] == report_name]
            report_names = [report['name'] for report in reports]

            if len(filtered_reports) < 1:
                message = f"Unable to locate that report. Available reports: {'; '.join(report_names)}. If you don't enter a report, all will be returned."
                connection.privmsg(channel, message)
                return

            reports = filtered_reports
            output_help_message = False

        for report in reports:
            name = report['name']
            url = report['url']
            message = f"{name}: Unable to find the latest data. Please try again later."
            message_2 = ""

            if name in ['Jobs Report', 'PPI']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/rss+xml, application/xml, text/xml, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    rss_feed = response.text

                    try:
                        soup = BeautifulSoup(rss_feed, features="xml")
                        entry = soup.find("entry")
                        title = entry.find("title")
                        message = f"{name}: {title.text}"
                    except Exception:
                        message = f"{name}: Unable to extract data. Please try again later."
            elif name in ['ADP National Employment Report', 'Unemployment Claims', 'S&P Case-Shiller Home Price Index']:
                queue = Queue()
                process = Process(target=self.run_playwright, args=(url, queue))
                process.start()
                process.join(60)  # Wait up to 60 seconds for the process to complete

                if process.is_alive():
                    process.terminate()
                    logger.debug(f"Timeout processing URL {url} from command {self.current_command}")
                    message = f"{name}: Timeout processing {url}"
                else:
                    message = queue.get()
                    message = message.replace("\n", "")
                    message = f"{name}: {message}"
            elif name in ['CPI']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/rss+xml, application/xml, text/xml, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    rss_feed = response.text

                    try:
                        soup = BeautifulSoup(rss_feed, features="xml")
                        first_item_desc = soup.select_one("channel item description")
                        html_content = first_item_desc.get_text()
                        inner_soup = BeautifulSoup(html_content, "html.parser")
                        target_tag = inner_soup.select_one("p strong")
                        extracted_text = target_tag.get_text(strip=True)
                        message = f"{name}: {extracted_text}"
                    except Exception:
                        message = f"{name}: Unable to extract data. Please try again later."
            elif 'PMI' in name or name in ['PCE']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/html, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    content = response.text

                    try:
                        soup = BeautifulSoup(content, "html.parser")
                        summary = soup.select_one("h2#description").text

                        if "PCE" not in name:
                            summary = summary.split(". ")[0]
                        elif "PCE" in name:
                            summary = re.sub(" source: .+$", "", summary)

                        message = f"{name}: {summary}"
                    except Exception:
                        message = f"{name}: Unable to extract data. Please try again later."
            elif name in ['University of Michigan Consumer Sentiment Index']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/html, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    content = response.text

                    try:
                        soup = BeautifulSoup(content, "html.parser")
                        title = soup.select_one("h1").text
                        month_current = soup.select_one("table#front_table tr:nth-child(1) > td.em").text.strip()
                        month_prev = soup.select_one("table#front_table tr:nth-child(1) > td.em + td").text.strip()

                        for elem in soup.select("table#front_table tr:nth-child(n+3) > td.em"):
                            previous_sibling = elem.find_previous_sibling()
                            category_title = previous_sibling.text.strip()
                            value = elem.text.strip()
                            next_sibling = elem.find_next_sibling()
                            prev_value = next_sibling.text.strip()
                            summary = f"{category_title}: {value} in {month_current} (from {prev_value} in {month_prev})"
                            connection.privmsg(channel, f"{name} ({title}): {summary}")

                        return
                    except Exception:
                        message = f"{name} ({title}): Unable to extract data. Please try again later."
            elif name in ['Housing']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/html, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    try:
                        tree = html.fromstring(response.text)
                        entries = tree.xpath(f"//div[contains(@class, 'richtext')]/strong")
                        statements = {}

                        for entry in entries:
                            title = etree.tostring(entry)
                            title = title.decode('ascii')
                            title = re.sub('<[^<]+?>', '', title)
                            statement = entry.xpath("normalize-space(following-sibling::text()[1])")
                            statement = statement.split('.')[0].split('of ')[1]
                            statements[title] = int(statement.replace(',', ''))

                        summary = "; ".join(f"{k}: {v}" for k, v in statements.items())
                        message = f"{name}: {summary}. Check {url} for more details."
                    except Exception as e:
                        message = f"{name}: Unable to extract data. Please try again later."
                        logger.debug(f"The exception from {name}: {str(e)}")
            elif name in ['Durable Goods Orders', 'Business Inventories']:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/html, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    content = response.text

                    try:
                        soup = BeautifulSoup(content, "html.parser")
                        summary = soup.select_one('div[class="richtext"]').text

                        if name in ['Business Inventories']:
                            summary = re.sub(r"\n{2,}", "\n", summary)
                            summary = re.sub(r"^\n", "", summary)
                            summary = summary.split("\n")
                            iterator = iter(summary)

                            for heading in iterator:
                                heading = heading.strip()

                                if heading == "###" or len(heading) < 1:
                                    break

                                description = next(iterator, "").strip()
                                message = f"{heading}: {description}"
                                connection.privmsg(channel, message)

                            message = ""
                        else:
                            summary = re.sub("\n", "", summary)
                            summary = summary.strip()
                            summary = re.split(r'(?<!U\.S)\.\s+', summary)[0] + "."
                            message = f"{name}: {summary}"
                    except Exception:
                        message = f"{name}: Unable to extract data. Please try again later."
            elif 'GDP' in name:
                headers = {
                    "User-Agent": f"IRCInvestmentBot/1.0 ({self.owner_email})",
                    "Accept": "application/html, */*"
                }

                response = requests.get(url, headers=headers, timeout=10)

                if response.status_code == 200:
                    content = response.text

                    try:
                        soup = BeautifulSoup(content, "html.parser")
                        summary = soup.select_one('.card-news-release p').text
                        summary = re.split(r'(?<!U\.S)\.\s+', summary)[0]
                        summary += "."
                        summary = re.sub("\n", "", summary)
                        summary = summary.strip()
                        message = f"{name}: {summary}"
                    except Exception:
                        message = f"{name}: Unable to extract data. Please try again later."

            if "Unemployment Claims" in name:
                message_2 = f"Refer to {url} for more information."

            if len(message.encode('utf-8')) > 451:
                message = message[:448]

            if len(message) > 0:
                connection.privmsg(channel, message)

            if len(message_2) > 0:
                connection.privmsg(channel, message_2)

        if output_help_message:
            message_suffix = "You can pass any of the report names to this command in the future to return only those specific reports."
        else:
            message_suffix = "Pass the command by itself in future to return all reports."

        message = f"All reports processed. {message_suffix}"
        connection.privmsg(channel, message)

    def _stmt_val(self, df, row, col=0):
        """One cell from a yfinance statement DataFrame, or None.

        yfinance 1.8 returns CamelCase labels with no spaces
        (TotalRevenue, CashAndCashEquivalents), older versions / docs
        use spaced labels ("Total Revenue"). Match on the label with
        spaces/punctuation stripped, so both forms work.
        """
        try:
            if df is None or df.shape[1] <= col:
                return None
            want = re.sub(r"[^a-z0-9]", "", row.lower())
            for idx in df.index:
                if re.sub(r"[^a-z0-9]", "", str(idx).lower()) == want:
                    v = df.loc[idx].iloc[col]
                    if v is None:
                        return None
                    v = float(v)
                    return v if v == v else None  # NaN check
            return None
        except Exception:
            return None

    def _stmt_pct(self, new, old):
        if new is None or old is None or old == 0:
            return None
        return (new - old) / abs(old) * 100.0

    def _pct_str(self, pct):
        if pct is None:
            return "n/a"
        try:
            if pct != pct:  # NaN
                return "n/a"
        except Exception:
            return "n/a"
        return f"{pct:+.1f}%"

    def fetch_three_statements(self, connection, sender, message, channel):
        """Handle .stmts command — one IRC line per statement, annual, YoY."""

        ticker = re.sub(r"^\.stmts", "", message).strip().upper()
        ticker = re.sub(r"^\$", "", ticker)

        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .stmts MSFT")
            return

        try:
            stock = yf.Ticker(ticker)
            # Annual for all three, so the periods line up and YoY is meaningful.
            income = stock.get_income_stmt(freq="yearly")
            balance = stock.get_balance_sheet(freq="yearly")
            cashflow = stock.get_cashflow(freq="yearly")
        except Exception as e:
            logger.error(f".stmts failed for {ticker}: {e}")
            connection.privmsg(channel, f"{ticker}: could not fetch statements.")
            return

        if income is None or income.shape[1] == 0:
            connection.privmsg(channel, f"Ticker does not exist, or no statements for {ticker}.")
            return

        latest = income.columns[0]
        year = latest.strftime("%Y")
        f = self.format_number

        # --- Income statement: latest year vs prior year ---
        rev = self._stmt_val(income, "Total Revenue")
        rev_py = self._stmt_val(income, "Total Revenue", 1)
        gross = self._stmt_val(income, "Gross Profit")
        op_inc = self._stmt_val(income, "Operating Income")
        net = self._stmt_val(income, "Net Income")
        net_py = self._stmt_val(income, "Net Income", 1)
        gross_m = f"{gross / rev * 100:.1f}%" if gross is not None and rev else "n/a"
        net_m = f"{net / rev * 100:.1f}%" if net is not None and rev else "n/a"
        connection.privmsg(channel,
            f"{ticker} Income FY{year} | Rev {f(rev)} ({self._pct_str(self._stmt_pct(rev, rev_py))}) | "
            f"Gross {f(gross)} ({gross_m}) | OpInc {f(op_inc)} | Net {f(net)} ({net_m}, {self._pct_str(self._stmt_pct(net, net_py))})")

        # --- Balance sheet: same fiscal year-end as the income statement ---
        if balance is not None and balance.shape[1] > 0:
            cash = self._stmt_val(balance, "Cash And Cash Equivalents")
            assets = self._stmt_val(balance, "Total Assets")
            debt = self._stmt_val(balance, "Total Debt")
            equity = self._stmt_val(balance, "Stockholders Equity")
            curr_a = self._stmt_val(balance, "Current Assets")
            curr_l = self._stmt_val(balance, "Current Liabilities")
            de = f"{debt / equity:.2f}x" if debt is not None and equity else "n/a"
            cr = f"{curr_a / curr_l:.2f}x" if curr_a is not None and curr_l else "n/a"
            connection.privmsg(channel,
                f"{ticker} Balance {latest.strftime('%Y-%m-%d')} | Cash {f(cash)} | Assets {f(assets)} | "
                f"Debt {f(debt)} | Equity {f(equity)} | D/E {de} | Current {cr}")
        else:
            connection.privmsg(channel, f"{ticker} Balance: no balance sheet data.")

        # --- Cash flow statement: operating, capex, free cash flow ---
        if cashflow is not None and cashflow.shape[1] > 0:
            ocf = self._stmt_val(cashflow, "Operating Cash Flow")
            ocf_py = self._stmt_val(cashflow, "Operating Cash Flow", 1)
            capex = self._stmt_val(cashflow, "Capital Expenditure")  # negative in yfinance
            fcf = (ocf + capex) if ocf is not None and capex is not None else None
            fcf_m = f"{fcf / rev * 100:.1f}%" if fcf is not None and rev else "n/a"
            connection.privmsg(channel,
                f"{ticker} CashFlow FY{year} | OCF {f(ocf)} ({self._pct_str(self._stmt_pct(ocf, ocf_py))}) | "
                f"CapEx {f(abs(capex)) if capex is not None else 'n/a'} | FCF {f(fcf)} ({fcf_m} of rev)")
        else:
            connection.privmsg(channel, f"{ticker} CashFlow: no cash flow data.")


    # --- New commands, added 2026-12-04 ---
    # All yfinance-only, except .filings (SEC submissions API, already used
    # by fetch_sec_company_submissions) and .convert (yfinance FX tickers).
    # Every handler sends at most a few short lines, under the 450-byte IRC limit.

    def _clean_ticker(self, message, command):
        """One ticker from a command, e.g. '.div $MSFT' -> 'MSFT'."""
        ticker = re.sub(rf"^{re.escape(command)}", "", message).strip().upper()
        ticker = re.sub(r"^\$", "", ticker)
        return ticker.split()[0] if ticker else ""

    def _info(self, ticker):
        """yf info dict, or None if the ticker does not exist."""
        try:
            data = yf.Ticker(ticker).info
        except Exception:
            return None
        return data if data and len(data) > 1 else None

    def _price(self, data):
        price = data.get("currentPrice")
        return price if price is not None else data.get("regularMarketPrice")

    def handle_dividend(self, connection, sender, message, channel):
        """Handle .div command — dividend yield, rate, ex-date, payout."""
        ticker = self._clean_ticker(message, ".div")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .div MSFT")
            return
        data = self._info(ticker)
        if data is None:
            connection.privmsg(channel, "Ticker does not exist.")
            return
        # dividendYield from yfinance is already in percent (0.84 = 0.84%)
        dy = data.get("dividendYield")
        if dy is None:
            trailing = data.get("trailingAnnualDividendYield")
            dy = trailing * 100.0 if trailing is not None else None
        rate = data.get("dividendRate")
        ex = data.get("exDividendDate")
        ex_str = "n/a"
        if ex:
            try:
                ex_str = datetime.utcfromtimestamp(ex).strftime("%Y-%m-%d")
            except Exception:
                pass
        payout = data.get("payoutRatio")
        five_y = data.get("fiveYearAvgDividendYield")
        if not dy and rate is None:
            connection.privmsg(channel, f"{ticker}: pays no dividend.")
            return
        dy_str = f"{dy:.2f}%" if dy is not None else "n/a"
        rate_str = f"${rate:.2f}/yr" if rate is not None else "n/a"
        payout_str = f"{payout * 100:.1f}%" if payout is not None else "n/a"
        five_str = f"{five_y:.2f}%" if five_y is not None else "n/a"
        connection.privmsg(channel,
            f"{ticker} Div | Yield {dy_str} | Rate {rate_str} | Ex-div {ex_str} | Payout {payout_str} | 5y avg {five_str}")

    def handle_compare(self, connection, sender, message, channel):
        """Handle .compare command — up to 4 tickers, one line each."""
        args = re.sub(r"^\.compare", "", message).strip().upper()
        tickers = [re.sub(r"^\$", "", t) for t in args.split()[:4]]
        if not tickers:
            connection.privmsg(channel, "Please enter tickers, e.g. .compare AAPL MSFT NVDA")
            return
        for ticker in tickers:
            data = self._info(ticker)
            if data is None:
                connection.privmsg(channel, f"{ticker}: ticker does not exist.")
                continue
            price = self._price(data)
            prev = data.get("regularMarketPreviousClose")
            chg = self._stmt_pct(price, prev)
            pe = data.get("forwardPE") or data.get("trailingPE")
            pe_str = f"{pe:.1f}" if pe is not None else "n/a"
            dy = data.get("dividendYield")
            dy_str = f"{dy:.2f}%" if dy is not None else "n/a"
            connection.privmsg(channel,
                f"{ticker}: ${price:.2f} ({self._pct_str(chg)}) | P/E {pe_str} | "
                f"MCap {self.format_number(data.get('marketCap'))} | Div {dy_str}")

    def handle_performance(self, connection, sender, message, channel):
        """Handle .perf command — 1d/1w/1m/3m/1y returns and 52-week range."""
        ticker = self._clean_ticker(message, ".perf")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .perf MSFT")
            return
        try:
            hist = yf.Ticker(ticker).history(period="1y")
        except Exception:
            connection.privmsg(channel, f"{ticker}: could not fetch price history.")
            return
        if hist is None or len(hist) < 2:
            connection.privmsg(channel, f"{ticker}: no price history.")
            return
        close = hist["Close"]
        last = float(close.iloc[-1])
        def ret(days):
            # If history is shorter than the window, use the earliest close available.
            idx = max(0, len(close) - 1 - days)
            return self._stmt_pct(last, float(close.iloc[idx]))
        hi = float(close.max())
        lo = float(close.min())
        connection.privmsg(channel,
            f"{ticker} Perf | 1d {self._pct_str(self._stmt_pct(last, float(close.iloc[-2])))} | "
            f"1w {self._pct_str(ret(5))} | 1m {self._pct_str(ret(21))} | "
            f"3m {self._pct_str(ret(63))} | 1y {self._pct_str(ret(252))} | "
            f"52w {lo:.2f}-{hi:.2f} ({self._pct_str(self._stmt_pct(last, hi))} from high)")

    def handle_analyst(self, connection, sender, message, channel):
        """Handle .analyst command — consensus rating and price target."""
        ticker = self._clean_ticker(message, ".analyst")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .analyst MSFT")
            return
        data = self._info(ticker)
        if data is None:
            connection.privmsg(channel, "Ticker does not exist.")
            return
        rec = (data.get("recommendationKey") or "n/a").replace("_", " ")
        mean = data.get("recommendationMean")
        n = data.get("numberOfAnalystOpinions")
        target = data.get("targetMeanPrice")
        price = self._price(data)
        upside = self._stmt_pct(target, price)
        parts = [f"{ticker} Analyst | {rec}"]
        if mean is not None and n is not None:
            parts[0] += f" ({mean:.2f}, {n} analysts)"
        if target is not None:
            parts.append(f"Target ${target:.2f} ({self._pct_str(upside)})")
        else:
            parts.append("Target n/a")
        if data.get("targetLowPrice") is not None and data.get("targetHighPrice") is not None:
            parts.append(f"Range ${data.get('targetLowPrice'):.2f}-${data.get('targetHighPrice'):.2f}")
        connection.privmsg(channel, " | ".join(parts))

    def handle_earnings(self, connection, sender, message, channel):
        """Handle .earn command — next earnings date and last surprise."""
        ticker = self._clean_ticker(message, ".earn")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .earn MSFT")
            return
        try:
            dates = yf.Ticker(ticker).get_earnings_dates(limit=4)
        except Exception:
            connection.privmsg(channel, f"{ticker}: could not fetch earnings dates.")
            return
        if dates is None or len(dates) == 0:
            connection.privmsg(channel, f"{ticker}: no earnings dates found.")
            return
        next_row = dates.iloc[0]
        next_date = str(next_row.name.date()) if hasattr(next_row.name, "date") else str(next_row.name)
        est = next_row.get("EPS Estimate")
        est_str = f"est EPS ${est:.2f}" if est is not None and est == est else ""
        last = None
        for _, row in dates.iterrows():
            reported = row.get("Reported EPS")
            if reported is not None and reported == reported:
                last = row
                break
        if last is None:
            connection.privmsg(channel, f"{ticker} Earnings | Next {next_date} {est_str}")
            return
        last_date = str(last.name.date()) if hasattr(last.name, "date") else str(last.name)
        surprise = last.get("Surprise(%)")
        surprise_str = f"{surprise:+.1f}%" if surprise is not None and surprise == surprise else "n/a"
        connection.privmsg(channel,
            f"{ticker} Earnings | Next {next_date} {est_str} | Last {last_date}: "
            f"reported ${last.get('Reported EPS'):.2f} vs est ${last.get('EPS Estimate'):.2f} ({surprise_str})")

    def handle_technicals(self, connection, sender, message, channel):
        """Handle .ta command — RSI(14), 50/200-day averages, beta."""
        ticker = self._clean_ticker(message, ".ta")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .ta MSFT")
            return
        try:
            hist = yf.Ticker(ticker).history(period="1y")
        except Exception:
            connection.privmsg(channel, f"{ticker}: could not fetch price history.")
            return
        if hist is None or len(hist) < 200:
            connection.privmsg(channel, f"{ticker}: not enough price history (need 200 days).")
            return
        close = hist["Close"]
        last = float(close.iloc[-1])
        sma50 = float(close.tail(50).mean())
        sma200 = float(close.tail(200).mean())
        delta = close.diff()
        gain = delta.clip(lower=0).ewm(alpha=1 / 14, adjust=False).mean()
        loss = (-delta.clip(upper=0)).ewm(alpha=1 / 14, adjust=False).mean()
        rs = gain.iloc[-1] / loss.iloc[-1] if loss.iloc[-1] else None
        rsi = 100 - (100 / (1 + rs)) if rs is not None else None
        rsi_str = f"{rsi:.0f}" if rsi is not None else "n/a"
        data = self._info(ticker)
        beta = data.get("beta") if data else None
        beta_str = f"{beta:.2f}" if beta is not None else "n/a"
        connection.privmsg(channel,
            f"{ticker} TA | Price ${last:.2f} | RSI(14) {rsi_str} | "
            f"SMA50 ${sma50:.2f} ({'above' if last > sma50 else 'below'}) | "
            f"SMA200 ${sma200:.2f} ({'above' if last > sma200 else 'below'}) | Beta {beta_str}")

    def handle_insider(self, connection, sender, message, channel):
        """Handle .insider command — most recent insider transactions."""
        ticker = self._clean_ticker(message, ".insider")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .insider MSFT")
            return
        try:
            txns = yf.Ticker(ticker).insider_transactions
        except Exception:
            connection.privmsg(channel, f"{ticker}: could not fetch insider transactions.")
            return
        if txns is None or len(txns) == 0:
            connection.privmsg(channel, f"{ticker}: no recent insider transactions.")
            return
        for _, row in txns.head(3).iterrows():
            text = str(row.get("Text") or "").strip()
            action = text.split(" at price")[0] if text else "Transaction"
            name = str(row.get("Insider") or "n/a").title()
            date = row.get("Start Date")
            date_str = str(date.date()) if hasattr(date, "date") else str(date)
            shares = row.get("Shares")
            value = row.get("Value")
            msg = f"{ticker} Insider {date_str} | {name} ({row.get('Position') or 'n/a'}) | {action}"
            if shares is not None:
                msg += f" {int(shares):,} shares"
            if value:
                msg += f" (${self.format_number(value)})"
            connection.privmsg(channel, msg)

    def handle_short_interest(self, connection, sender, message, channel):
        """Handle .short command — short interest, float, days to cover."""
        ticker = self._clean_ticker(message, ".short")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .short MSFT")
            return
        data = self._info(ticker)
        if data is None:
            connection.privmsg(channel, "Ticker does not exist.")
            return
        short = data.get("sharesShort")
        pct_float = data.get("shortPercentOfFloat")
        ratio = data.get("shortRatio")
        pct_str = f"{pct_float * 100:.2f}% of float" if pct_float is not None else "% of float n/a"
        ratio_str = f"{ratio:.1f}" if ratio is not None else "n/a"
        connection.privmsg(channel,
            f"{ticker} Short | Shares short {self.format_number(short)} | {pct_str} | Days to cover {ratio_str}")

    def handle_filings(self, connection, sender, message, channel):
        """Handle .filings command — latest 10-K / 10-Q / 8-K from the SEC."""
        ticker = self._clean_ticker(message, ".filings")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .filings MSFT")
            return
        try:
            data = self.fetch_sec_company_submissions(ticker)
        except Exception as e:
            connection.privmsg(channel, f"{ticker}: could not fetch SEC filings: {e}")
            return
        if isinstance(data, str):
            connection.privmsg(channel, data)
            return
        recent = data.get("filings", {}).get("recent", {})
        forms = recent.get("form", [])
        dates = recent.get("filingDate", [])
        wanted = ("10-K", "10-Q", "8-K", "S-1", "20-F")
        found = []
        for form, date in zip(forms, dates):
            if form in wanted:
                found.append(f"{date} {form}")
            if len(found) >= 5:
                break
        if not found:
            connection.privmsg(channel, f"{ticker}: no recent 10-K / 10-Q / 8-K filings.")
            return
        connection.privmsg(channel, f"{ticker} Filings | " + " | ".join(found))

    def handle_yield_curve(self, connection, sender, message, channel):
        """Handle .yieldcurve / .yc command — US Treasury yields."""
        yields = {}
        for symbol, label in [("^IRX", "13W"), ("^FVX", "5Y"), ("^TNX", "10Y"), ("^TYX", "30Y")]:
            try:
                data = yf.Ticker(symbol).info
                price = data.get("regularMarketPrice") or data.get("currentPrice")
                if price is not None:
                    yields[label] = float(price)
            except Exception:
                continue
        if not yields:
            connection.privmsg(channel, "Could not fetch Treasury yields.")
            return
        parts = [f"{label} {yields[label]:.2f}%" for label in ("13W", "5Y", "10Y", "30Y") if label in yields]
        if "5Y" in yields and "10Y" in yields:
            parts.append(f"5s10s {yields['10Y'] - yields['5Y']:+.2f}pp")
        if "10Y" in yields and "30Y" in yields:
            parts.append(f"10s30s {yields['30Y'] - yields['10Y']:+.2f}pp")
        connection.privmsg(channel, "US Yield Curve | " + " | ".join(parts))

    def handle_fund_expense(self, connection, sender, message, channel):
        """Handle .expense command — fund expense ratio vs category average."""
        ticker = self._clean_ticker(message, ".expense")
        if not ticker:
            connection.privmsg(channel, "Please enter a valid ticker, e.g. .expense SPY")
            return
        try:
            data = yf.Ticker(ticker).funds_data
            ops = data.fund_operations
        except Exception as e:
            connection.privmsg(channel, f"{ticker}: could not fetch fund data: {e}")
            return
        if ops is None or "Annual Report Expense Ratio" not in ops.index:
            connection.privmsg(channel, f"{ticker}: no expense ratio found (not a fund?).")
            return
        row = ops.loc["Annual Report Expense Ratio"]
        exp = row.get(ticker) if ticker in row else None
        cat = row.get("Category Average")
        turnover = None
        if "Annual Holdings Turnover" in ops.index:
            turnover = ops.loc["Annual Holdings Turnover"].get(ticker)
        exp_str = f"{exp * 100:.2f}%" if exp is not None else "n/a"
        msg = f"{ticker} Expense | {exp_str}"
        if cat is not None:
            msg += f" vs category {cat * 100:.2f}%"
        if turnover is not None:
            msg += f" | Turnover {turnover * 100:.1f}%"
        connection.privmsg(channel, msg)

    def handle_currency_convert(self, connection, sender, message, channel):
        """Handle .convert command — convert an amount, e.g. .convert 100 GBP USD."""
        parts = re.sub(r"^\.convert", "", message).strip().upper().split()
        if len(parts) != 3:
            connection.privmsg(channel, "Usage: .convert <amount> <from> <to>, e.g. .convert 100 GBP USD")
            return
        try:
            amount = float(parts[0])
        except ValueError:
            connection.privmsg(channel, "Usage: .convert <amount> <from> <to>, e.g. .convert 100 GBP USD")
            return
        src, dst = parts[1], parts[2]
        if src == dst:
            connection.privmsg(channel, f"{amount:g} {src} = {amount:g} {dst}")
            return
        try:
            data = yf.Ticker(f"{src}{dst}=X").info
            rate = data.get("regularMarketPrice") or data.get("currentPrice")
        except Exception:
            rate = None
        if rate is None:
            connection.privmsg(channel, f"Could not fetch {src}/{dst} rate.")
            return
        connection.privmsg(channel, f"{amount:g} {src} = {amount * rate:,.2f} {dst} (rate {rate:.4f})")

    def fetch_finance_ministers(self, connection, sender, message, channel):
        """Handle .ministers command."""

        # Wikipedia requires a custom User-Agent identifying your application/contact
        headers = {
            'User-Agent': f'IRCInvestmentBot/1.0 ({self.owner_email})'
        }

        countries = []
        message_2 = ""

        url = f"https://en.wikipedia.org/wiki/G7"
        response = requests.get(url, headers=headers)

        if response.status_code == 200:
            try:
                tree = html.fromstring(response.text)
                rows = tree.xpath(
                    "//caption[normalize-space() = 'Leaders of G7 members']"
                    "/following-sibling::tbody/tr[td]"
                )

                for row in rows:
                    country = {
                        "name": row.xpath("normalize-space(th)"),
                        "finance_minister": row.xpath("normalize-space(td[4])"),
                        "central_bank_governor": row.xpath("normalize-space(td[6])")
                    }

                    if len(country["name"].strip()) < 1:
                        continue

                    if country["name"] == "European Union":
                        country["name"] = "EU"
                    elif country["name"] == "United States":
                        country["name"] = "USA"
                    elif country["name"] == "United Kingdom":
                        country["name"] = "UK"

                    countries.append(country)
            except Exception as e:
                logger.debug("Could not fetch finance ministers.")
        else:
            logger.debug(f"Could not fetch finance ministers due to {response.status_code} error.")

        if len(countries) > 0:
            message = "G7: " + ", ".join(f"{c['name']} (FM: {c['finance_minister']}, CB: {c['central_bank_governor']})" for c in countries)

        url = f"https://en.wikipedia.org/wiki/International_Monetary_Fund"
        response = requests.get(url, headers=headers)

        if response.status_code == 200:
            try:
                tree = html.fromstring(response.text)
                imf_director = tree.xpath(
                    "//section[@aria-labelledby='List_of_Managing_Directors']/table/tbody/tr[last()]/td[3]//text()"
                )
                message_2 = f"IMF Managing Director: {imf_director[0]}"
            except Exception as e:
                logger.debug("Could not fetch IMF managing director.")
        else:
            logger.debug(f"Could not fetch IMF managing director due to {response.status_code} error.")

        url = f"https://en.wikipedia.org/wiki/World_Bank_Group"
        response = requests.get(url, headers=headers)

        if response.status_code == 200:
            try:
                tree = html.fromstring(response.text)
                world_bank_chief_economist = tree.xpath(
                    "//section[@aria-labelledby='Chief_economists']/table/tbody/tr[last()]/td[1]//text()"
                )

                if len(message_2) > 0:
                    message_2 += ", "

                message_2 += f"World Bank Chief Economist: {world_bank_chief_economist[0]}"
            except Exception as e:
                logger.debug("Could not fetch World Bank chief economist.")
        else:
            logger.debug(f"Could not fetch World Bank chief economist due to {response.status_code} error.")

        if len(message) < 1:
            message = "Unable to find the following: G7 finance ministers and central bank governors, IMF managing director, World Bank chief economist."

        connection.privmsg(channel, message)

        if len(message_2) > 0:
            connection.privmsg(channel, message_2)

    def handle_stock_quote(self, connection, sender, message, channel):
        """Handle !quote / .q command."""

        ticker = re.sub(r"^!quote ", "", message)
        ticker = re.sub(r"^\.q", "", ticker)
        ticker = re.sub(" ", "", ticker)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        if ticker == "":
            connection.privmsg(channel, f"Please enter a valid ticker, e.g. $MSFT, MSFT, $msft, msft")
            return

        stock = yf.Ticker(ticker)
        data = stock.info

        if len(data) < 2:
            connection.privmsg(channel, f"Ticker does not exist.")
            return

        price = data.get("currentPrice")

        if price is None:
            price = data.get("regularMarketPrice")

        if price is None:
            logger.debug(f"Supposedly unavailable ticker data: {str(data)}")
            connection.privmsg(channel, f"Data not available for ticker: {ticker}.")
            return

        previous_price = data.get("regularMarketPreviousClose", 0.0)

        if previous_price == 0:
            relative_change = None
        else:
            relative_change = ((price / previous_price) - 1.0) * 100.0

        absolute_change = price - previous_price
        volume = data.get("volume", None)
        market_cap = data.get("marketCap", None)
        stock_name = data.get("longName", "N/A")

        if stock_name == "N/A":
            stock_name = data.get("displayName", "N/A")

        fifty_two_week_range = data.get("fiftyTwoWeekRange", "N/A")
        dividend = data.get("dividendYield", None)
        pe_ratio = data.get("forwardPE", None)
        industry = data.get("industry", "N/A")
        sector = data.get("sector", "N/A")
        exchange = data.get("fullExchangeName", "N/A")
        long_summary = data.get("longBusinessSummary", "N/A")
        year_founded = "N/A"
        fund_inception_date = data.get("fundInceptionDate", None)

        if industry == "N/A":
            industry = data.get("category", "N/A")

        if sector == "N/A":
            sector = data.get("legalType", "N/A")

        if "was founded " in long_summary or "was established " or "was incorporated ":
            year_founded_text = re.sub(r".*?(?:founded|incorporated|established) (?:in|on) (\d+).+?$", r"\1", long_summary)

            if year_founded_text != long_summary and year_founded_text.isdigit():
                year_founded = int(year_founded_text)

        if not isinstance(year_founded, int) and fund_inception_date:
            year_founded = int(datetime.utcfromtimestamp(fund_inception_date).strftime('%Y'))

        after_hours_change_percent = data.get("postMarketChangePercent", 0.0)

        if after_hours_change_percent is None:
            after_hours_change_percent = data.get("preMarketChangePercent", 0.0)

        after_hours_change_percent_symbol = ''
        after_hours_change_format_start = ''
        after_hours_change_format_end = ''

        if after_hours_change_percent > 0:
            after_hours_change_percent_symbol = '+'
            after_hours_change_format_start = "\x033"
            after_hours_change_format_end = "\x0F"
        elif after_hours_change_percent < 0:
            after_hours_change_format_start = "\x034"
            after_hours_change_format_end = "\x0F"

        absolute_change_symbol = ''
        absolute_change_format_start = ''
        absolute_change_format_end = ''

        if absolute_change > 0:
            absolute_change_symbol = '+'
            absolute_change_format_start = "\x033"
            absolute_change_format_end = "\x0F"
        elif absolute_change < 0:
            absolute_change_symbol = '-'
            absolute_change_format_start = "\x034"
            absolute_change_format_end = "\x0F"

        relative_change_percent_symbol = ''
        relative_change_format_start = ''
        relative_change_format_end = ''

        if relative_change is None:
            relative_change_percent_symbol = ""
            relative_change_format_start = ""
            relative_change_format_end = ""
        elif relative_change > 0:
            relative_change_percent_symbol = '+'
            relative_change_format_start = "\x033"
            relative_change_format_end = "\x0F"
        elif relative_change < 0:
            relative_change_format_start = "\x034"
            relative_change_format_end = "\x0F"

        if relative_change is not None:
            relative_change = str(format(relative_change, '.2f')) + '%'
        else:
            relative_change = 'N/A'

        fcf = data.get("freeCashflow", 0)
        ebitda = data.get("ebitda", 0)
        trailing_eps = data.get("trailingEps", 0.0)
        forward_eps = data.get("forwardEps", 0.0)
        hist = stock.history(period="max")
        ath_high = hist["High"].max()
        ath_date = hist["High"].idxmax()

        message = f"{ticker}: {format(price, '.2f')} {absolute_change_format_start}{absolute_change_symbol}{format(absolute_change, '.2f')}{absolute_change_format_end} {relative_change_format_start}{relative_change_percent_symbol}{relative_change}{relative_change_format_end} AH: {after_hours_change_format_start}{after_hours_change_percent_symbol}{format(after_hours_change_percent, '.2f')}%{after_hours_change_format_end} | {stock_name} (Industry: {industry}) (Sector: {sector}) (Exchange: {exchange}) | Div: {dividend} | P/E: {pe_ratio} | MCap: {self.format_number(market_cap)} | 52WR: {fifty_two_week_range} | V: {volume} | FCF: {self.format_number(fcf)} | Trailing EPS: {trailing_eps} | Forward EPS: {forward_eps} | EBITDA: {self.format_number(ebitda)} | Year Founded: {year_founded}"

        if 'N/A' in industry and 'N/A' in sector:
            logger.debug(f"Supposedly unavailable ticker data: {str(data)}")

        connection.privmsg(channel, message)
        connection.privmsg(channel, f"ATH (intraday High): {ath_high:.2f} on {ath_date.strftime('%Y-%m-%d')}")

        data = stock.funds_data

        if data is None:
            return

        try:
            if data.top_holdings is None:
                return
        except yf.exceptions.YFDataException as e:
            if "No Fund data found" in str(e):
                return

        message = "Expenses: " + ", ".join(data.fund_operations.loc[['Annual Report Expense Ratio']].reset_index().apply(lambda r: f"{r['Attributes']}: {r[ticker.upper()]*100:.1f}% ({ticker.upper()}) {r['Category Average']*100:.1f}% (Category Average)", axis=1))
        connection.privmsg(channel, message)

    def handle_metals_prices(self, connection, sender, message, channel):
        """Handle .metals command."""

        message = ""

        metals = [
            {
                'index': 'GC=F',
                'name': 'Gold'
            },
            {
                'index': 'SI=F',
                'name': 'Silver',
            },
            {
                'index': 'HG=F',
                'name': 'Copper'
            },
            {
                'index': 'PL=F',
                'name': 'Platinum',
            },
            {
                'index': 'PA=F',
                'name': 'Palladium'
            },
            {
                'index': 'ALI=F',
                'name': 'Aluminium'
            }
        ]

        for metal in metals:
            ticker = metal['index']
            metal = metal['name']
            stock = yf.Ticker(ticker)
            data = stock.info

            if len(data) < 2:
                logger.debug(f"Couldn't find data for metal {metal}")
                continue

            price = data.get("currentPrice")

            if price is None:
                price = data.get("regularMarketPrice")

            if price is None:
                logger.debug(f"Supposedly unavailable data for {metal}: {str(data)}")
                continue

            previous_price = data.get("regularMarketPreviousClose", 0.0)

            if previous_price == 0:
                relative_change = None
            else:
                relative_change = ((price / previous_price) - 1.0) * 100.0

            absolute_change = price - previous_price

            if absolute_change > 0:
                absolute_change_symbol = '+'
                absolute_change_format_start = "\x033"
                absolute_change_format_end = "\x0F"
            elif absolute_change < 0:
                absolute_change_symbol = '-'
                absolute_change_format_start = "\x034"
                absolute_change_format_end = "\x0F"

            relative_change_percent_symbol = ''
            relative_change_format_start = ''
            relative_change_format_end = ''

            if relative_change is None:
                relative_change_percent_symbol = ""
                relative_change_format_start = ""
                relative_change_format_end = ""
            elif relative_change > 0:
                relative_change_percent_symbol = '+'
                relative_change_format_start = "\x033"
                relative_change_format_end = "\x0F"
            elif relative_change < 0:
                relative_change_format_start = "\x034"
                relative_change_format_end = "\x0F"

            if relative_change is not None:
                relative_change = str(format(relative_change, '.2f')) + '%'
            else:
                relative_change = 'N/A'

            if len(message) > 0:
                message += " | "

            message += f"{metal} ({ticker}): {format(price, '.2f')} {absolute_change_format_start}{absolute_change_symbol}{format(absolute_change, '.2f')}{absolute_change_format_end} {relative_change_format_start}{relative_change_percent_symbol}{relative_change}{relative_change_format_end}"

        connection.privmsg(channel, message)

    def handle_stock_info(self, connection, sender, message, channel):
        """Handle .t command."""

        ticker = re.sub(r"^\.t", "", message)
        ticker = re.sub(" ", "", ticker)

        if re.match("^\$", ticker):
            ticker = re.sub(r"^\$", "", ticker)

        if ticker == "":
            connection.privmsg(channel, f"Please enter a valid ticker, e.g. $MSFT, MSFT, $msft, msft")
            return

        stock = yf.Ticker(ticker)

        data = stock.info

        if len(data) < 2:
            connection.privmsg(channel, f"Ticker does not exist.")
            return

        summary = data.get("longBusinessSummary", "")

        message = summary.strip()
        message_2 = ''
        message_3 = ''
        message_4 = ''
        message_5 = ''

        if len(message.encode('utf-8')) > 451:
            message_2 = message[450:]
            message_2 = message_2.strip()

            if re.match(r"[-\. ,]", message[-1]) and not re.match(r"[,]", message_2[0]):
                message = message[:450] + '-'
            else:
                message = message[:450]

        if len(message_2.encode('utf-8')) > 451:
            message_3 = message_2[450:]
            message_3 = message_3.strip()

            if re.match(r"[-\. !,]", message_2[-1]) and not re.match(r"[,]", message_3[0]):
                message_2 = message_2[:450] + '-'
            else:
                message_2 = message_2[:450]

        if len(message_3.encode('utf-8')) > 451:
            message_4 = message_3[450:]
            message_4 = message_4.strip()

            if re.match(r"[-\. !],", message_3[-1]) and not re.match(r"[,]", message_4[0]):
                message_3 = message_3[:450] + '-'
            else:
                message_3 = message_3[:450]

        if len(message_4.encode('utf-8')) > 451:
            message_5 = message_4[450:]
            message_5 = message_5.strip()

            if re.match(r"[-\. ,]", message_4[-1]) and not re.match(r"[,]", message_5[0]):
                message_4 = message_4[:450] + '-'
            else:
                message_4 = message_4[:450]

        if len(message) < 1:
            message = f"No summary found for ticker {ticker.upper()}"

        connection.privmsg(channel, message)

        if len('message_2') > 0:
            connection.privmsg(channel, message_2)

        if len('message_3') > 0:
            connection.privmsg(channel, message_3)

        if len('message_4') > 0:
            connection.privmsg(channel, message_4)

        if len('message_5') > 0:
            connection.privmsg(channel, message_5)

    def handle_conversion(self, connection, sender, message, channel):
        """Handle !convert command."""
        currencies = re.sub(r"^!convert ", "", message)
        currencies = re.sub(r"^ ", "", currencies)
        currencies = currencies.split(" ")
        first_currency_pair = currencies[0]
        second_currency_pair = currencies[1]
        access_key = "84e55ee9fe7710f6c1ee7eff" # exchangerate-api.com
        api_base = f"https://v6.exchangerate-api.com/v6/{access_key}/latest/{first_currency_pair}"

        try:
            response = requests.get(api_base)

            if response.status_code == 200:
                data = response.json()

                if data['result'] == 'success':
                    exchange_rate = data['conversion_rates'][second_currency_pair]
                    connection.privmsg(channel, f"The exchange rate for {first_currency_pair} to {second_currency_pair} is {exchange_rate}")
                else:
                    connection.privmsg(channel, f"Unable to convert {first_currency_pair} to {second_currency_pair}")
            else:
                connection.privmsg(channel, f"Error: {response.status_code}")
        except Exception as e:
            logger.debug(f"Exception fetching exchange rates: {str(e)}")

    def add_command(self, command, handler):
        """Add a new command handler."""
        self.command_handlers[command] = handler
        logger.info(f"Added command: {command}")

    def create_ssl_wrapper(self):
        """Create a callable SSL wrapper for the connection."""
        ssl_context = ssl.create_default_context()
        # Configure SSL context (e.g., verify server certificate)
        ssl_context.check_hostname = True
        ssl_context.verify_mode = ssl.CERT_REQUIRED

        def ssl_wrapper(sock):
            return ssl_context.wrap_socket(sock, server_hostname=self.server)
        return ssl_wrapper

    def connect(self):
        """Connect to the IRC server with SASL and SSL."""
        try:
            # Connect with SSL and SASL
            self.connection.connect(
                server=self.server,
                port=self.port,
                nickname=self.nickname,
                password=self.sasl_password,
                username=self.sasl_username,
                ircname=self.nickname,
                connect_factory=irc.connection.Factory(wrapper=self.create_ssl_wrapper()),
                sasl_login=self.sasl_username,
            )
            logger.info(f"Attempting connection to {self.server}:{self.port}")
        except socket.gaierror as e:
            logger.error(f"Connection failed: DNS resolution error - {e}")
            raise
        except ssl.SSLError as e:
            logger.error(f"Connection failed: SSL error - {e}")
            raise
        except Exception as e:
            logger.error(f"Connection failed: {e}")
            raise

def main():
    # Configuration

    config_file_path = os.path.join(os.getcwd(), 'config.json')

    if not os.path.exists(config_file_path):
        print(f"Please ensure {config_file_path} exists")
        sys.exit(1)

    config_file = open(config_file_path)
    config = json.load(config_file)

    # Create and start the bot
    try:
        print("Starting bot")  # Debug to confirm script start
        bot = IRCBot(config)
        bot.connect()
        bot.start()
    except KeyboardInterrupt:
        logger.info("Bot disconnected")
    except Exception as e:
        logger.error(f"Bot crashed: {e}")

if __name__ == "__main__":
    main()
