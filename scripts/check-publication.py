"""Check Verso's published book against the links in its rendered table of contents."""

from collections import defaultdict
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urldefrag, urljoin, urlsplit
from xml.etree import ElementTree

OUTPUT = Path("book/_out/html-multi")
BASE = "https://tp-lean-ko.joonion.com/"
BOOK = "Lean 4로 배우는 정리 증명"


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.path = path
        self.fields = defaultdict(list)
        self.chapters = set()
        self.in_title = False
        self.in_head = False
        self.toc_depth = 0
        self.raw = path.read_text(encoding="utf-8")
        self.feed(self.raw)
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "html":
            self.fields["lang"].append(attrs.get("lang"))
        if tag == "head":
            self.in_head = True
        if self.in_head:
            if tag == "title":
                self.in_title = True
                self.fields["title"].append("")
            elif tag == "meta":
                key = attrs.get("name") or attrs.get("property")
                self.fields[key].append(attrs.get("content"))
            elif tag == "link" and "canonical" in attrs.get("rel", "").split():
                self.fields["canonical"].append(attrs.get("href"))
        if tag == "ol" and (self.toc_depth or "section-toc" in attrs.get("class", "").split()):
            self.toc_depth += 1
        if self.toc_depth and tag == "a":
            self.chapters.add(urldefrag(urljoin(BASE, attrs["href"])).url)

    def handle_endtag(self, tag):
        if tag == "title":
            self.in_title = False
        if tag == "head":
            self.in_head = False
        if tag == "ol" and self.toc_depth:
            self.toc_depth -= 1

    def handle_data(self, data):
        if self.in_title:
            self.fields["title"][-1] += data

    def check(self, condition, message):
        if not condition:
            raise ValueError(f"{self.path}: {message}")


def main():
    home = Page(OUTPUT / "index.html")
    urls = home.chapters | {BASE}
    sitemap = ElementTree.parse(OUTPUT / "sitemap.xml")
    locations = [loc.text for loc in sitemap.findall(".//{http://www.sitemaps.org/schemas/sitemap/0.9}loc")]
    home.check(home.chapters and sorted(locations) == sorted(urls), "sitemap differs from table of contents")
    robots = (OUTPUT / "robots.txt").read_text().splitlines()
    home.check(f"Sitemap: {BASE}sitemap.xml" in robots, "missing sitemap in robots.txt")

    titles, descriptions = set(), set()
    for url in sorted(urls):
        home.check(url.startswith(BASE) and url.endswith("/"), f"unexpected book URL {url}")
        path = urlsplit(url).path.lstrip("/")
        page = Page(OUTPUT / path / "index.html") if path else home
        f = page.fields
        for key, value in [("lang", "ko"), ("og:locale", "ko_KR"), ("og:site_name", BOOK),
                           ("canonical", url), ("og:url", url)]:
            page.check(f[key] == [value], f"expected one {key} with value {value}")
        for key, seen in [("title", titles), ("description", descriptions)]:
            values = f[key]
            page.check(len(values) == 1 and values[0] and values[0].strip(), f"missing or duplicate {key}")
            value = values[0]
            page.check(value not in seen and f["og:" + key] == values, f"invalid or repeated {key}")
            seen.add(value)
        title = f["title"][0]
        page.check(title.endswith(" | " + BOOK) if path else title == BOOK, "invalid document title")
        page.check(not f["robots"], "unexpected robots directive on book page")
        page.check(page.raw.count("GTM-MLPJL5VL") == 1 and "plausible.io" not in page.raw,
                   "unexpected analytics configuration")

    for name in ["find/index.html", "search/index.html", "404.html"]:
        page = Page(OUTPUT / name)
        page.check(page.fields["robots"] == ["noindex"], "missing noindex")
    print(f"Verified search metadata and analytics markup for {len(urls)} book pages")


if __name__ == "__main__":
    main()
