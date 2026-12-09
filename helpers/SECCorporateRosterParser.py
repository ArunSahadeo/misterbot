import json
import os
import re

import requests
from bs4 import BeautifulSoup
from bs4.element import Comment


class SECCorporateRosterParser:
    logger = None

    # Allows names such as "Harvey C. Jones", "Jen-Hsun Huang" and
    # "Donald F. Robertson Jr." in Item 5.02 appointment/departure text.
    NAME_PATTERN = (
        r"[A-Z][a-z]+(?:-[A-Z][a-z]+)?"
        r"(?:\s+(?:[A-Z]\.|[A-Z][a-z]+))?"
        r"\s+[A-Z][a-z]+(?:-[A-Z][a-z]+)?"
        r"(?:\s+(?:Jr\.|Sr\.|II|III|IV))?"
    )

    DIRECTOR_ROLE_RANK = {
        "Director": 1,
        "Lead Independent Director": 2,
        "Board Chair": 3,
    }

    def _log(self, level, message, *args):
        """Log via the logger injected by misterbot, if one has been set."""
        if self.logger is not None:
            getattr(self.logger, level)(message, *args)

    def __init__(self, ticker, user_agent_email, capedge_session_token):
        """
        Initializes the pipeline for a specific company ticker.
        The user_agent_email is mandatory to prevent the SEC from blocking requests.
        """
        self.ticker = ticker.upper()

        self.headers = {
            "User-Agent": f"IRCInvestmentBot/2.0 ({user_agent_email})"
        }
        self.cik = None
        self.company_name = None
        self.recent_filings = None
        self.capedge_session_token = capedge_session_token
        self._proxy_director_count = 0

        self.TITLE_MAP = {
            # CEO patterns
            r"^(?!.*?\bformer\b).*\b(ceo|chief executive officer|chief executive|md|managing director)\b": "CEO",
            # CFO patterns
            r"^(?!.*?\bformer\b).*\b(cfo|chief financial officer|chief financial)\b": "CFO",
            # Lead Independent Director (before the generic chair pattern)
            r"^(?!.*?\bformer\b).*\b(lead independent director|lead director)\b": "Lead Independent Director",
            # Board Chair / COB patterns.  A vice/deputy chair or a committee
            # chair is not chair of the whole board.
            (
                r"^(?!.*?\bformer\b)"
                r"(?!.*\b(?:vice|deputy)[-\s]+(?:chair|chairman|chairwoman|chairperson)\b)"
                r"(?!.*\bcommittee\s+(?:chair|chairman|chairwoman|chairperson)\b)"
                r"(?!.*\b(?:chair|chairman|chairwoman|chairperson)\s+of\s+(?:the\s+)?"
                r"(?:audit|compensation|nominating|governance|finance|risk)\s+committee\b)"
                r".*\b(cob|chairman|chairwoman|chairperson|board chair|"
                r"chair of (?:the )?board|chair)\b"
            ): "Board Chair",
            # President / COO patterns.  "Vice President" is not the company
            # President, and a divisional/functional president is not COO.
            (
                r"^(?!.*?\bformer\b).*\b(coo|chief operating officer|"
                r"(?<!vice\s)(?<!vice-)president"
                r"(?!\s*(?:,|of|for)\s*(?:global|international|regional|division|"
                r"business|sales|marketing)))\b"
            ): "President / COO",
        }

        self.TITLE_KEYWORDS = [
            "Partner",
            "Senior",
            "Former",
            "Group",
            "CFO",
            "CEO",
            "COB",
            "Chair",
            "Chairman",
            "Chairwoman",
            "Chairperson",
            "Lead",
            "Executive",
            "Co-founder",
            "Founder",
            "Operating",
            "Director",
            "President",
            "Managing",
            "Vice",
            "Chief",
            "EVP",
            "SVP",
            "Advisor",
            "Retired",
            "Professor",
        ]

        # Build a case-insensitive regex pattern anchored on word boundaries
        self.TITLE_PIVOT_PATTERN = re.compile(
            r"\b(" + "|".join(self.TITLE_KEYWORDS) + r")\b", re.IGNORECASE
        )

        # The ultimate structured tracking roster for your IRC Bot output
        self.roster = {
            "company": "Unknown",
            "executives": {},    # Schema: {"Executive Name": "Corporate Title"}
            "directors": {}  # Schema: {"Director Name": "Board Title"}
        }

    def tag_visible(self, element):
        parent_name = element.parent.name if element.parent else None
        if parent_name in ['style', 'script', 'head', 'title', 'meta', '[document]'] or isinstance(element, Comment):
            return False

        return True

    def _role_from_title(self, raw_title, wanted_roles):
        """Return the first TITLE_MAP role in wanted_roles matching a title."""
        if not raw_title:
            return None
        for pattern, mapped_title in self.TITLE_MAP.items():
            if mapped_title in wanted_roles and re.search(pattern, raw_title, re.IGNORECASE):
                return mapped_title
        return None

    def _company_core_name(self):
        """Company name without legal suffix, e.g. MICROSOFT CORP -> MICROSOFT."""
        if not self.company_name:
            return ""
        core = re.sub(
            r"\b(?:corporation|corp|incorporated|inc|limited|ltd|llc|company|co)\b\.?",
            "",
            self.company_name,
            flags=re.IGNORECASE,
        )
        return " ".join(core.replace(",", " ").split()).strip()

    def _is_company_qualifier(self, qualifier):
        qualifier = " ".join(str(qualifier or "").split()).strip(" .")
        if not qualifier:
            return True
        lowered = qualifier.lower()
        if lowered in {"the company", "company", "the registrant", "registrant"}:
            return True
        core = self._company_core_name().lower()
        if not core:
            return False
        # "Microsoft" / "Microsoft Corporation" is the company itself;
        # "Microsoft Commercial Business" is a division, not the company.
        return lowered in {
            core,
            f"{core} corporation",
            f"{core} corp",
            f"{core} inc",
            f"{core} incorporated",
            f"{core} limited",
            f"{core} ltd",
        }

    def _executive_role_from_title(self, raw_title):
        raw_title = " ".join(str(raw_title or "").replace("\xa0", " ").split())
        role = self._role_from_title(raw_title, {"CEO", "CFO", "President / COO"})
        if not role or not raw_title:
            return role

        if role == "CEO":
            qualifier_match = re.search(
                r"\b(?:ceo|chief executive officer)\b\s*(?:,|of|for)\s+([^,;]+)",
                raw_title,
                re.IGNORECASE,
            )
            if qualifier_match:
                qualifier = qualifier_match.group(1).strip(" .")
                qualifier = re.sub(r"\s+\d{4}\b.*$", "", qualifier).strip()
                if qualifier.lower().startswith("and "):
                    return "CEO"
                if qualifier and not self._is_company_qualifier(qualifier):
                    return f"CEO ({qualifier})"
                return "CEO"

            # Preserve qualifiers such as "CEO, Square Wave Ventures" in the
            # same way normalize_title() historically did.
            match = re.match(r"(?i)CEO\s+(?!and\b)([^/]+)$", raw_title.strip())
            if match:
                qualifier = match.group(1).strip(" .,")
                qualifier = re.sub(r"\s+\d{4}\b.*$", "", qualifier).strip()
                if qualifier and not self._is_company_qualifier(qualifier):
                    return f"CEO ({qualifier})"
            return "CEO"

        if role == "President / COO":
            if re.search(r"\bvice[-\s]+chair\b", raw_title, re.IGNORECASE) and re.search(
                r"\bpresident\b", raw_title, re.IGNORECASE
            ):
                return "Vice Chair / President"

            qualifier_match = re.search(
                r"\bpresident\b\s*(?:,|of|for)\s+([^,;]+)",
                raw_title,
                re.IGNORECASE,
            )
            if qualifier_match:
                qualifier = qualifier_match.group(1).strip(" .")
                qualifier = re.sub(r"\s+\d{4}\b.*$", "", qualifier).strip()
                if re.search(r"chief operating officer", qualifier, re.I):
                    return "President / COO"
                if qualifier.lower() in {"secretary", "director", "treasurer"}:
                    return role
                if qualifier and not self._is_company_qualifier(qualifier):
                    return f"President ({qualifier})"
            return role

        return role

    def _board_role_from_title(self, raw_title):
        role = self._role_from_title(
            raw_title, {"Board Chair", "Lead Independent Director"}
        )
        if role:
            return role
        if raw_title and re.search(r"\bdirector\b", raw_title, re.IGNORECASE):
            return "Director"
        return None

    @staticmethod
    def _clean_person_name(name):
        name = " ".join(
            str(name or "").replace("\xa0", " ").replace("\u200b", "").replace("\ufeff", "").split()
        )
        name = name.strip(" ,;:-")
        # Guard against merged occupation text such as "John Collison Co-"
        # from "John Collison Co-founder, President, and Director, Stripe".
        name = re.sub(r"\s+Co-?$", "", name).strip(" ,;:-")
        name = name.rstrip(" (")
        return name

    @classmethod
    def _person_key(cls, name):
        """Canonical key ignoring middle names/initials and case.

        This treats "Mark A. L. Mason"/"Mark Mason", "Teri L. List"/
        "Teri List", "John David Rainey"/"John D. Rainey" and
        "Catherine MacGregor"/"Catherine Macgregor" as the same person.
        """
        cleaned = cls._clean_person_name(name).lower()
        cleaned = re.sub(r"[^a-z\s'-]", " ", cleaned)
        tokens = [token.strip("'-") for token in cleaned.split() if token.strip("'-")]
        tokens = [t for t in tokens if t not in {"jr", "sr", "ii", "iii", "iv"}]
        nicknames = {
            "vlad": "vladimir", "bob": "robert", "rob": "robert",
            "bill": "william", "will": "william", "jim": "james",
            "joe": "joseph", "mike": "michael", "dave": "david",
            "steve": "steven", "chris": "christopher", "dan": "daniel",
            "tom": "thomas", "rick": "richard", "larry": "lawrence",
            "sandy": "sandra", "cathy": "catherine", "kate": "catherine",
            "liz": "elizabeth", "maggie": "margaret", "sue": "susan",
            "deb": "deborah", "alex": "alexander", "ben": "benjamin",
            "sam": "samuel", "nick": "nicholas", "tony": "anthony",
            "andy": "andrew", "josh": "joshua", "matt": "matthew",
            "jeff": "jeffrey", "greg": "gregory", "tim": "timothy",
            "phil": "philip", "ed": "edward", "ted": "edward",
            "jack": "john", "harry": "henry", "charlie": "charles",
            "chuck": "charles", "fred": "frederick",
        }
        if tokens:
            tokens[0] = nicknames.get(tokens[0], tokens[0])
        if len(tokens) >= 2:
            return (tokens[0], tokens[-1])
        return tuple(tokens)

    @classmethod
    def _existing_person_name(cls, people, name):
        key = cls._person_key(name)
        for existing_name in people:
            if cls._person_key(existing_name) == key:
                return existing_name
        return None

    @classmethod
    def _set_director_role(cls, directors, name, role):
        """Set a director role without downgrading a more specific one.

        This prevents a generic CapEdge "Director" record from overwriting
        "Board Chair" or "Lead Independent Director" learned from SEC filings,
        and merges name variants instead of listing the same person twice.
        """
        name = cls._clean_person_name(name)
        if not name or not role:
            return
        existing_name = cls._existing_person_name(directors, name)
        if existing_name is None:
            directors[name] = role
            return
        existing_role = directors[existing_name]
        if cls.DIRECTOR_ROLE_RANK.get(role, 0) >= cls.DIRECTOR_ROLE_RANK.get(
            existing_role, 0
        ):
            directors[existing_name] = role

    def parse_item_502_text(self, html: str) -> dict:
        soup = BeautifulSoup(html, "html.parser")
        texts = soup.find_all(string=True)
        visible_texts = filter(self.tag_visible, texts)
        raw_text = " ".join(re.sub(r"\s+", " ", t).strip() for t in visible_texts)
        clean_text = re.sub(r"\s+", " ", raw_text).strip()

        item_502_match = re.search(r"\bItem\s+5\.02\b", clean_text, re.IGNORECASE)

        if not item_502_match:
            return {
                "executives": dict(self.roster.get("executives", {})),
                "directors": dict(self.roster.get("directors", {})),
            }

        raw_text = clean_text[item_502_match.start():]
        end_match = re.search(
            r"\b(?:SIGNATURES|Item\s+9\.01)\b", raw_text, re.IGNORECASE
        )
        if end_match:
            raw_text = raw_text[:end_match.start()].strip()

        # Copy existing baseline roster
        executives = dict(self.roster.get("executives", {}))
        directors = dict(self.roster.get("directors", {}))

        invalid_name_terms = {
            "departure", "officer", "item", "board", "form", "amendment",
            "original", "apple", "inc", "signatures", "company", "registrant"
        }

        # Roles where only one person can hold the title at a time
        SINGLETON_ROLES = {"CEO", "CFO", "President / COO", "Board Chair", "Lead Independent Director"}

        def is_valid_person_name(candidate: str) -> bool:
            if not candidate or len(candidate.split()) < 2:
                return False
            words = [word.strip(".,").lower() for word in candidate.split()]
            if any(term in words for term in invalid_name_terms):
                return False
            return bool(re.fullmatch(self.NAME_PATTERN, candidate))

        def assign_role_and_replace_predecessor(name: str, new_role: str, target_dict: dict):
            """Assign a singleton role, handling the previous holder.

            A previous board chair/lead director normally remains a director,
            so downgrade that person instead of deleting them.  A previous
            CEO/CFO/President is removed from the executive roster.
            """
            if new_role in SINGLETON_ROLES:
                predecessors = [person for person, role in target_dict.items() if role == new_role and person != name]
                for prev_person in predecessors:
                    if target_dict is directors:
                        target_dict[prev_person] = "Director"
                    else:
                        del target_dict[prev_person]
            if target_dict is directors:
                self._set_director_role(target_dict, name, new_role)
            else:
                target_dict[name] = new_role

        departure_pattern = re.compile(
            rf"\b({self.NAME_PATTERN})\b[^.]*?"
            r"(?i:transition\s+from|step(?:ped)?\s+down\s+as|resign(?:ed)?\s+as|"
            r"retir(?:ed|ing)\s+as|depart\s+from|removed\s+as)\b[^.]*?"
            r"(?i:role\s+as|as)\s+([A-Z][A-Za-z\s'/&-]+?)"
            r"(?=\s*(?:(?i:to)|\.|,|(?i:effective)\b))"
        )

        for match in departure_pattern.finditer(raw_text):
            name = match.group(1).strip()
            departed_title = match.group(2).strip()
            if not is_valid_person_name(name):
                continue

            departed_board_role = self._board_role_from_title(departed_title)
            departed_executive_role = self._executive_role_from_title(departed_title)

            if departed_board_role in {"Board Chair", "Lead Independent Director"}:
                if name in directors:
                    directors[name] = "Director"
            elif departed_board_role == "Director":
                directors.pop(name, None)

            if departed_executive_role:
                executives.pop(name, None)

        # Capture the whole combined title ("President and Chief Executive
        # Officer", "Chair of the Board", "CEO and director") and classify
        # its executive and board components separately below.
        title_capture = r"([A-Z][A-Za-z\s'/&’()“”-]+?)"
        title_end = (
            r"(?=\s*(?:\.|,|(?i:effective)\b|(?i:on)\s+(?:\d|the\b)))"
        )
        role_patterns = [
            rf"(?i:appointed)\s+({self.NAME_PATTERN})\b[^.]*?(?i:as)\s+{title_capture}{title_end}",
            rf"\b({self.NAME_PATTERN})\b[^.]*?(?i:transition(?:ed|ing)?\s+from)\b[^.]*?(?i:to)\s+{title_capture}{title_end}",
            rf"\b({self.NAME_PATTERN})\b[^.]*?(?i:serve)\s+(?i:as)\s+{title_capture}{title_end}",
            rf"\b({self.NAME_PATTERN})\b[^.]*?(?i:become)\s+{title_capture}{title_end}",
        ]

        for pattern in role_patterns:
            for match in re.finditer(pattern, raw_text):
                name = match.group(1).strip()
                raw_title = match.group(2).strip()

                name = re.sub(r"^(and|is|disclose|filed|to)\s+", "", name, flags=re.IGNORECASE).strip()
                raw_title = re.sub(
                    r"\s+of\s+(?:the\s+)?(?:company|registrant)\b.*$",
                    "",
                    raw_title,
                    flags=re.IGNORECASE,
                ).strip()

                if not is_valid_person_name(name):
                    continue

                executive_role = self._executive_role_from_title(raw_title)
                board_role = self._board_role_from_title(raw_title)

                if not executive_role and not board_role:
                    continue

                # A person can be both an executive and a director/chair;
                # do not delete one role merely because the other was found.
                if executive_role:
                    assign_role_and_replace_predecessor(
                        name, executive_role, executives
                    )
                if board_role:
                    assign_role_and_replace_predecessor(name, board_role, directors)

        if "member of the board" in raw_text.lower():
            for name in list(executives.keys()):
                if name in raw_text:
                    self._set_director_role(directors, name, "Director")

        return {"executives": executives, "directors": directors}

    def fetch_cik_and_metadata(self):
        mapping_url = "https://www.sec.gov/files/company_tickers.json"
        map_response = requests.get(mapping_url, headers=self.headers, timeout=30)
        
        if map_response.status_code != 200:
            raise Exception(f"Failed to pull ticker map. SEC code: {map_response.status_code}")
            
        ticker_data = map_response.json()
        
        for company_index in ticker_data.values():
            if company_index["ticker"] == self.ticker:
                self.cik = str(company_index["cik_str"]).zfill(10)
                self.company_name = company_index["title"]
                self.roster["company"] = self.company_name
                break
                
        if not self.cik:
            raise Exception(f"Ticker '{self.ticker}' not found in SEC database.")

        submissions_url = f"https://data.sec.gov/submissions/CIK{self.cik}.json"
        sub_response = requests.get(submissions_url, headers=self.headers, timeout=30)
        
        if sub_response.status_code != 200:
            raise Exception(f"Failed to pull submission data for CIK {self.cik}")
            
        submissions_payload = sub_response.json()
        self.recent_filings = submissions_payload["filings"]["recent"]

    def find_target_filings(self):
        target_records = {"proxy": None, "updates": []}
        proxy_index = None
        
        for i, form in enumerate(self.recent_filings["form"]):
            if form == "DEF 14A":
                target_records["proxy"] = {
                    "accession": self.recent_filings["accessionNumber"][i],
                    "primary_doc": self.recent_filings["primaryDocument"][i]
                }
                proxy_index = i
                break
                
        if proxy_index is not None:
            for i in range(0, proxy_index):
                if self.recent_filings["form"][i] == "8-K":
                    triggered_items = str(self.recent_filings["items"][i])
                    if "5.02" in triggered_items:
                        target_records["updates"].append({
                            "accession": self.recent_filings["accessionNumber"][i],
                            "primary_doc": self.recent_filings["primaryDocument"][i]
                        })
                        
        return target_records

    def download_submission(self, record, download_html: bool = True):
        accession_number = record["accession"]
        primary_document = record["primary_doc"]
        unpadded_cik = str(int(self.cik))
        stripped_accession = accession_number.replace("-", "")

        if not download_html:
            primary_document = f"{accession_number}.txt"
        
        submission_url = f"https://www.sec.gov/Archives/edgar/data/{unpadded_cik}/{stripped_accession}/{primary_document}"
        self._log("info", f"Downloading {submission_url} ...")
        
        response = requests.get(submission_url, headers=self.headers, timeout=30)
        if response.status_code == 200:
            return response.text
        else:
            self._log("warning", f"Warning: unable to fetch document {accession_number}. Code: {response.status_code}")
            return None

    def normalize_title(self, raw_title: str) -> str | None:
        if not raw_title:
            return None

        for pattern, mapped_title in self.TITLE_MAP.items():
            if re.search(pattern, raw_title, re.IGNORECASE):
                if mapped_title == "CEO":
                    return self._executive_role_from_title(raw_title)
                return mapped_title

        return None

    def _row_name_title(self, tr):
        """Name/title from table cells when get_text() has no line breaks.

        Some proxies (HOOD, GOOG) put "Vladimir Tenev Chief Executive
        Officer" in one cell with no separator, or name and occupation in
        adjacent cells.  The newline-based parsing then yields no title.
        """
        cells = [
            c.get_text(" ", strip=True).replace("\xa0", " ").replace("\u200b", "").replace("\ufeff", "").strip()
            for c in tr.find_all(["td", "th"], recursive=False)
        ]
        cells = [c for c in cells if c]
        if not cells:
            return ("", "")
        first = cells[0]
        # Adjacent-cell layout: "Larry Page" | "Co-Founder" | "53" ...
        if len(cells) >= 2 and not self.TITLE_PIVOT_PATTERN.search(first):
            tokens = first.split()
            if 2 <= len(tokens) <= 5 and all(
                re.fullmatch(r"[A-Z][A-Za-z'’.-]*", t) for t in tokens
            ):
                title = cells[1]
                if title == "(Chair)" and len(cells) >= 3:
                    title = "Chair of the Board, " + cells[2]
                return (first, title)
        # Merged-cell layout: split at the first title keyword.
        return self.split_merged_name_and_title(first)

    def extract_company_officers(self, html):
        response = {
            "company": self.company_name,
            "executives": {},
            "directors": {}
        }

        soup = BeautifulSoup(html, "html.parser")
        target_row = soup.find(
                lambda tag: tag.name == "tr" and "Principal Position" in tag.get_text()
        )
        
        if target_row:
            self._log("info", f"Found executive compensation table for {self.ticker}")

            following_trs = target_row.find_next_siblings("tr")
            self._log("info", f"The executive compensation table count: {len(following_trs)}")

            for tr in following_trs:
                company_officer_text = tr.get_text()
                if re.search(
                    r"\b(?:director compensation|pay versus performance|"
                    r"security ownership|audit committee report)\b",
                    company_officer_text,
                    re.IGNORECASE,
                ):
                    break
                clean_text = os.linesep.join(
                    [s for s in company_officer_text.splitlines() if s.strip(" \u200b\ufeff")]
                )
                name = clean_text.partition('\n')[0]
                title = clean_text.partition('\n')[2]

                if name:
                    name = re.sub(r'^\s+', '', name)
                    name = re.sub(r'\s+$', '', name)

                    if len(re.split(r'\s{3}', name)) > 1:
                        title = re.split(r'\s{3}', name)[1]
                        name = re.split(r'\s{3}', name)[0]

                if not title or re.search(r"[a-z][A-Z]|\d", name or ""):
                    row_name, row_title = self._row_name_title(tr)
                    if row_title:
                        name, title = row_name, row_title

                mapped_title = self._executive_role_from_title(title)

                if name and mapped_title:
                    name = self._clean_person_name(name)
                    if self._existing_person_name(response["executives"], name):
                        continue
                    if (
                        mapped_title in {"CEO", "CFO", "President / COO"}
                        and mapped_title in response["executives"].values()
                    ):
                        continue
                    response["executives"][name] = mapped_title

                    # The Principal Position column is this company's own
                    # title, so "Chairman and Chief Executive Officer"
                    # (e.g. Vladimir Tenev at Robinhood) also identifies
                    # the board chair even if the board-nominees table
                    # parse misses that row.
                    board_role = self._board_role_from_title(title)
                    if board_role in {"Board Chair", "Lead Independent Director"}:
                        self._set_director_role(
                            response["directors"], name, board_role
                        )

        if len(response["executives"]) > 0:
            self._log("info", f"The executives thus far: {str(response['executives'])}")

        target_row = soup.find(
                lambda tag: tag.name == "tr" and "Occupation" in tag.get_text()
        ) or soup.find(
                lambda tag: tag.name == "tr"
                and {"Name", "Age", "Independent"} <= set(
                    tag.get_text(" ", strip=True).split()
                )
        )

        if target_row:
            self._log("info", f"Found board nominees table for {self.ticker}")
            following_trs = target_row.find_next_siblings("tr")
            self._log("info", f"The board nominees table count: {len(following_trs)}")

            for tr in following_trs:
                director_text = tr.get_text()
                if re.search(
                    r"\b(?:director compensation|executive compensation|"
                    r"pay versus performance|security ownership|"
                    r"audit committee report|proposal\s+[2-9]\b|"
                    r"proxy statement\s+summary)",
                    director_text,
                    re.IGNORECASE,
                ):
                    break

                clean_text = os.linesep.join(
                    [s for s in director_text.splitlines() if s.strip(" \u200b\ufeff")]
                )
                name = clean_text.partition('\n')[0]
                title = clean_text.partition('\n')[2]

                if name:
                    name = re.sub(r'^\s+', '', name)
                    name = re.sub(r'\s+$', '', name)
                    
                    if len(re.split(r'\s{3}', name)) > 1:
                        title = re.split(r'\s{3}', name)[1]
                        name = re.split(r'\s{3}', name)[0]
                    elif ',' in name:
                        name, title = self.split_merged_name_and_title(name)

                if title:
                    title_lines = [line.strip() for line in title.splitlines() if line.strip()]
                    new_title = title_lines[0] if title_lines else ""

                    if new_title.endswith(",") and len(title_lines) > 1:
                        new_title = new_title.rstrip(",") + " " + title_lines[1]

                    title = new_title
                else:
                    title = ""

                if title == "" or re.search(r"[a-z][A-Z]|\d|\(\s*$", name or ""):
                    row_name, row_title = self._row_name_title(tr)
                    if row_title:
                        name, title = row_name, row_title

                if title == "":
                    continue

                # The Occupation column often gives an external job.  Only
                # treat a chair title as this company's board chair when it
                # explicitly says board chair/chair of the board, or names
                # this company; "Chairman, Some Other Company" is not enough.
                board_role = self._board_role_from_title(title)
                explicit_board_role = bool(re.search(
                    r"\b(?:board chair|chair(?:man|woman|person)? of (?:the )?board|"
                    r"lead independent director|lead director)\b|\(chair\)",
                    title,
                    re.IGNORECASE,
                ))
                chair_of_this_company = False
                core_name = self._company_core_name()
                if core_name:
                    chair_of_this_company = bool(re.search(
                        rf"\b(?:chairman|chairwoman|chairperson|chair|cob)\b.*?"
                        rf"\b{re.escape(core_name)}\b",
                        title,
                        re.IGNORECASE,
                    ))

                if board_role in {"Board Chair", "Lead Independent Director"} and (
                    explicit_board_role or chair_of_this_company
                ):
                    role = board_role
                else:
                    role = "Director"

                if not re.search(r"[a-zA-Z]", name or ""):
                    name = None

                if name and role:
                    name = self._clean_person_name(name)
                    self._set_director_role(response["directors"], name, role)

        # Name / Age / Position(s) tables (e.g. Palantir) have neither a
        # "Principal Position" nor an "Occupation" header.
        for header in soup.find_all("tr"):
            header_cells = [
                c.get_text(" ", strip=True).replace("\xa0", " ")
                for c in header.find_all(["td", "th"], recursive=False)
            ]
            header_cells = [c for c in header_cells if c]
            if header_cells[:3] != ["Name", "Age", "Position(s)"]:
                continue
            is_board_table = "Director Since" in header_cells
            for tr in header.find_next_siblings("tr"):
                cells = [
                    c.get_text(" ", strip=True).replace("\xa0", " ").replace("\u200b", "")
                    for c in tr.find_all(["td", "th"], recursive=False)
                ]
                cells = [c for c in cells if c]
                if len(cells) < 3 or not cells[1].isdigit():
                    if cells and cells[0] not in {"Directors", "Executive Officers"}:
                        break
                    continue
                name = self._clean_person_name(re.sub(r"\s*\(\d+\)", "", cells[0]))
                position = cells[2]
                executive_role = self._executive_role_from_title(position)
                if executive_role and not self._existing_person_name(
                    response["executives"], name
                ):
                    if executive_role not in response["executives"].values() or executive_role.startswith("CEO ("):
                        response["executives"][name] = executive_role
                board_role = self._board_role_from_title(position)
                if is_board_table or board_role:
                    self._set_director_role(
                        response["directors"], name, board_role or "Director"
                    )

        # Name / Titles in YYYY tables (e.g. Rocket Companies).
        for header in soup.find_all("tr"):
            header_cells = [
                c.get_text(" ", strip=True).replace("\xa0", " ")
                for c in header.find_all(["td", "th"], recursive=False)
            ]
            header_cells = [c for c in header_cells if c]
            if len(header_cells) < 2 or header_cells[0] != "Name" or not header_cells[1].startswith("Titles"):
                continue
            for tr in header.find_next_siblings("tr"):
                cells = [
                    c.get_text(" ", strip=True).replace("\xa0", " ").replace("\u200b", "")
                    for c in tr.find_all(["td", "th"], recursive=False)
                ]
                cells = [c for c in cells if c]
                if len(cells) < 2:
                    break
                name = self._clean_person_name(re.sub(r"\s*\(\d+\)", "", cells[0]))
                executive_role = self._executive_role_from_title(cells[1])
                if executive_role and not self._existing_person_name(
                    response["executives"], name
                ):
                    if executive_role not in response["executives"].values() or executive_role.startswith("CEO ("):
                        response["executives"][name] = executive_role
                board_role = self._board_role_from_title(cells[1])
                if board_role in {"Board Chair", "Lead Independent Director"}:
                    self._set_director_role(response["directors"], name, board_role)

        # Last resort for board chair: signature/letter rows such as
        # "John L. Hennessy Chair of the Board of Directors" or a nominee
        # row "John L. Hennessy (Chair) Former President ...".
        if "Board Chair" not in response["directors"].values():
            for tr in soup.find_all("tr"):
                text = tr.get_text(" ", strip=True).replace("\xa0", " ")
                match = re.search(
                    r"([A-Z][A-Za-z'’.-]+(?:\s+(?:[A-Z]\.\s*)?[A-Z][A-Za-z'’.-]+){1,3})"
                    r"\s+(?:\(Chair\)|(?:Founder and )?Chairman of the Board|Chair of the Board)\b",
                    text,
                )
                if match:
                    candidate = self._clean_person_name(match.group(1))
                    candidate = re.sub(
                        r"^(?:Chief|Executive|Officer|President)\s+",
                        "",
                        candidate,
                    )
                    candidate = re.sub(
                        r"^(?:Chief|Executive|Officer|President)\s+",
                        "",
                        candidate,
                    )
                    if candidate.lower() not in {"letter from", "chair of"}:
                        self._set_director_role(
                            response["directors"], candidate, "Board Chair"
                        )
                        break

        if len(response["directors"]) > 0:
            self._log("info", f"The directors thus far: {str(response['directors'])}")

        return response

    def split_merged_name_and_title(self, merged_str: str) -> tuple[str, str]:
        if not merged_str:
            return ("", "")

        clean_str = merged_str.replace("\xa0", " ").strip()
        match = self.TITLE_PIVOT_PATTERN.search(clean_str)

        if match:
            pivot_idx = match.start()
            name = clean_str[:pivot_idx].strip()
            title = clean_str[pivot_idx:].strip()
            return (name, title)

        return (clean_str, "")

    @staticmethod
    def _extract_capedge_table_json(html_content):
        """Extract currentTableDefaultData without a fragile nested-brace regex."""
        marker = '"currentTableDefaultData"'
        marker_index = html_content.find(marker)
        if marker_index != -1:
            brace_index = html_content.find("{", marker_index + len(marker))
            if brace_index != -1:
                try:
                    data_json, _ = json.JSONDecoder().raw_decode(
                        html_content[brace_index:]
                    )
                    if isinstance(data_json, dict):
                        return data_json
                except json.JSONDecodeError:
                    pass

        match = re.search(
            r'"currentTableDefaultData"\s*:\s*(\{.*?\})\s*,\s*"trendsChartsDefaultData"',
            html_content,
        )
        if match:
            try:
                return json.loads(match.group(1))
            except json.JSONDecodeError:
                return None
        return None

    def fetch_and_parse_capedge(self, url: str, cookie_val: str):
        """Merge CapEdge insider records into the existing roster.

        CapEdge is useful for discovering insiders, but its role field may
        say only "Director" for someone who is actually board chair.  It is
        therefore treated as gap-filling data: it can add people and upgrade
        a generic director role, but it must not downgrade a more specific
        role already learned from SEC filings, nor replace a known CEO/CFO/
        President with a different CapEdge record.
        """
        from playwright.sync_api import sync_playwright

        cookie_val = cookie_val or ""
        if "=" in cookie_val:
            parts = cookie_val.split("=", 1)
            cookie_name = parts[0].strip()
            cookie_value = parts[1].strip()
        else:
            cookie_name = "__Secure-next-auth.session-token"
            cookie_value = cookie_val.strip()

        html_content = None
        try:
            with sync_playwright() as p:
                browser = p.chromium.launch(headless=True)
                try:
                    context = browser.new_context(
                        user_agent="Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/121.0.0.0 Safari/537.36"
                    )

                    if cookie_value:
                        context.add_cookies([{
                            "name": cookie_name,
                            "value": cookie_value,
                            "domain": "capedge.com",
                            "path": "/",
                            "secure": True,
                            "httpOnly": True
                        }])

                    page = context.new_page()
                    self._log("info", "[Playwright] Connecting to %s...", url)
                    page.goto(url, wait_until="networkidle", timeout=30000)
                    page.wait_for_timeout(2000)
                    html_content = page.content()
                finally:
                    browser.close()
        except Exception as e:
            # Do not terminate the IRC bot because CapEdge was unavailable.
            self._log("error", "Error navigating with Playwright: %s", e)
            return (
                dict(self.roster.get("executives", {})),
                dict(self.roster.get("directors", {})),
                [],
            )

        executives = dict(self.roster.get("executives", {}))
        directors = dict(self.roster.get("directors", {}))
        # If the proxy supplied a plausible full board roster, CapEdge must
        # not add extra directors: its insider list can contain former
        # directors and name variants (e.g. MSFT: John Wendell Thompson,
        # Carlos A. Rodriguez, Reid Hoffman, Mark Mason/Teri List
        # duplicates).  It may still upgrade an existing director to Board
        # Chair.  But if proxy board parsing failed or was partial -- NVDA
        # can end up with only Harvey C. Jones from an 8-K -- CapEdge must
        # be allowed to supply the rest of the board.
        sec_board_is_complete = self._proxy_director_count >= 5
        all_records = []

        def process_capedge_entry(name, raw_title):
            name = self._clean_person_name(name)
            raw_title = " ".join(str(raw_title or "").replace("\xa0", " ").split())
            if not name:
                return

            all_records.append({"name": name, "title": raw_title})

            board_role = self._board_role_from_title(raw_title)
            if board_role and (
                not sec_board_is_complete
                or self._existing_person_name(directors, name)
                or (
                    board_role in {"Board Chair", "Lead Independent Director"}
                    and self._existing_person_name(executives, name)
                )
            ):
                self._set_director_role(directors, name, board_role)

            executive_role = self._executive_role_from_title(raw_title)
            if executive_role and not self._existing_person_name(executives, name):
                # Gap-fill only: do not let CapEdge replace a singleton
                # executive already established from SEC filings.
                if executive_role not in executives.values():
                    executives[name] = executive_role

        data_json = self._extract_capedge_table_json(html_content or "")
        if data_json:
            for item in data_json.get("data", []) or []:
                owner = item.get("owner", {}) or {}
                process_capedge_entry(owner.get("name"), owner.get("title"))
        else:
            soup = BeautifulSoup(html_content or "", "html.parser")
            table = soup.find("table", {"data-test": "insider-current:DataTable"})

            if table and table.find("tbody"):
                for row in table.find("tbody").find_all("tr"):
                    cols = row.find_all("td")
                    if len(cols) >= 2:
                        process_capedge_entry(
                            cols[0].get_text(strip=True),
                            cols[1].get_text(strip=True),
                        )

        self.roster["executives"] = executives
        self.roster["directors"] = directors
        return executives, directors, all_records

    def get_capedge_insider_url(self, identifier: str) -> str:
        from curl_cffi import requests as c_requests

        clean_id = identifier.strip().upper()
        if clean_id.isdigit():
            numeric_cik = str(int(clean_id))
            return f"https://capedge.com/company/{numeric_cik}/insider-holdings"

        search_url = f"https://capedge.com/api/search?q={clean_id}"
        headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

        try:
            response = c_requests.get(search_url, headers=headers, impersonate="chrome120", timeout=10)
            if response.status_code == 200:
                results = response.json()
                for item in results.get("companies", []):
                    if item.get("ticker") == clean_id or item.get("symbol") == clean_id:
                        cik = item.get("cik") or item.get("id")
                        if cik:
                            return f"https://capedge.com/company/{str(int(cik))}/insider-holdings"
        except Exception as e:
            self._log("error", f"Error resolving ticker via CapEdge API: {e}")

        self._log("warning", f"Warning: Could not dynamically resolve '{identifier}' via API. Falling back to direct formatting.")
        return f"https://capedge.com/company/{clean_id}/insider-holdings"

    def parse_proxy_baseline_text(self, proxy_html_text):
        extracted_data = self.extract_company_officers(proxy_html_text)

        self.roster["company"] = extracted_data.get("company", self.company_name or "Unknown")
        self.roster["executives"] = extracted_data.get("executives", {})
        self.roster["directors"] = extracted_data.get("directors", {})
        self._proxy_director_count = len(self.roster["directors"])

    def apply_8k_delta_changes(self, html_update_text):
        self._log("info", f"[{self.ticker}] Submitting 8-K text delta payload...")

        try:
            updated_data = self.parse_item_502_text(html_update_text)

            self.roster["executives"] = updated_data.get("executives", self.roster["executives"])
            self.roster["directors"] = updated_data.get("directors", self.roster["directors"])
            
            self._log("info", f"[{self.ticker}] 8-K delta state updates applied successfully.")
            
        except Exception as e:
            self._log("warning", f"Warning: Failed to process 8-K update delta: {str(e)}")

    def run_pipeline(self):
        self._log("info", f"Starting tracking pipeline for {self.ticker}...")
        self.fetch_cik_and_metadata()
        targets = self.find_target_filings()

        if targets["proxy"]:
            self._log("info",
                f"Fetching baseline proxy document: {targets['proxy']['accession']}"
            )
            proxy_submission_html = self.download_submission(targets["proxy"])

            if proxy_submission_html:
                self._log("info", f"Found SEC DEF 14A filing for {self.ticker}")
                self.parse_proxy_baseline_text(proxy_submission_html)
        else:
            self._log("warning",
                "Could not isolate a baseline Proxy filing (DEF 14A); "
                "continuing with 8-K/CapEdge data."
            )

        self._log("info",
            f"Evaluating {len(targets['updates'])} mid-year 8-K amendments..."
        )
        # find_target_filings() collects newest first; apply oldest first so
        # later Item 5.02 changes win.
        for update in reversed(targets["updates"]):
            self._log("info", f" -> Downloading amendment {update['accession']}...")
            update_text = self.download_submission(update)
            if update_text:
                self.apply_8k_delta_changes(update_text)

        # CapEdge fills gaps in the SEC-derived roster.  Because
        # fetch_and_parse_capedge() merges by role specificity, a CapEdge
        # "Director" record cannot downgrade a board chair learned from an
        # 8-K (for example, Harvey C. Jones at NVIDIA).
        if self.capedge_session_token:
            try:
                capedge_insider_url = self.get_capedge_insider_url(self.cik)
                self.fetch_and_parse_capedge(
                    capedge_insider_url, self.capedge_session_token
                )
            except Exception as e:
                self._log("warning", "CapEdge gap-fill failed: %s", e)

        self._log("info", "Pipeline Complete!")
        return self.roster
