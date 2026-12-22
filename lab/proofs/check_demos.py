"""Offline browser checks for the two scalar demos. Requires Playwright and Chromium."""
from math import gcd
from pathlib import Path
from urllib.parse import unquote, urlsplit

from playwright.sync_api import sync_playwright

LAB = Path(__file__).resolve().parents[1]


def open_demo(page, name):
    page.goto((LAB / name).as_uri())
    for href in page.locator("a").evaluate_all("links => links.map(a => a.href)"):
        url = urlsplit(href)
        if url.scheme == "file":
            assert Path(unquote(url.path)).is_file(), href


def check_widths(page):
    open_demo(page, "widths.html")
    assert page.input_value("#modulus") == "7"
    page.click("summary")
    assert page.locator("#modulus option").count() == 50
    for p in range(3, 102, 2):
        page.select_option("#modulus", str(p))
        # Count prime-order subgroups directly from the orders of characters.
        orders = [p // gcd(j, p) for j in range(1, p)]
        f, g, h = (orders.count(l) // (l - 1) for l in (3, 5, 7))
        m = len(orders) // 2
        lower = 1 + 4*m - (m + 2*f + g)//3
        upper = 1 + 4*m - f - g - h
        pure = 1 + 4*m - f
        assert tuple(map(int, page.locator("dd").all_text_contents())) == (lower, upper, pure), p
        assert lower <= upper <= pure
        assert ("exact" in page.inner_text("#status").lower()) == (p in (3, 5, 7)), p
        assert page.locator("#diagram [data-pair]").count() == m
        savings = page.locator("#cycles li > span:last-child").all_text_contents()
        assert savings.count("1 saved") == f + g + h, p
        assert page.evaluate("document.body.scrollWidth <= innerWidth"), p
        assert page.is_disabled("#prev") == (p == 3)
        assert page.is_disabled("#next") == (p == 101)
    page.select_option("#modulus", "7")
    page.click("#step")
    assert page.input_value("#pair") == "2"
    page.click("#next")
    assert page.input_value("#modulus") == "9"
    assert "15" in page.inner_text("#range") and "16" in page.inner_text("#range")
    page.get_by_role("button", name="23", exact=True).click()
    assert page.inner_text("#lower") == "42" and "41" in page.inner_text("#comparison")


def check_sign(page):
    open_demo(page, "demo.html")
    page.locator("#a button").first.click()
    assert "(+1)" in page.inner_text("#signValue")
    before = page.inner_text("#output")
    page.click("#flip")
    assert "(−1)" in page.inner_text("#signValue")
    assert page.inner_text("#output") == before
    assert "0.800 and 0.800" in page.locator("#units .amps").first.get_attribute("aria-label")
    assert "25 / 25" in page.inner_text("#score")
    page.locator("#a button").nth(1).click()
    assert "(+1)" in page.inner_text("#signValue")
    page.locator("#units input").first.uncheck()
    assert page.inner_text("#score").startswith("0 / 25")
    page.click("#flip")
    assert not page.locator("#units input").first.is_checked()
    page.click("#reset")
    assert "25 / 25" in page.inner_text("#score")
    page.click("#flip")
    page.click("#pure")
    assert page.is_hidden("#signTest") and "25 / 25" in page.inner_text("#score")
    page.click("#mixed")
    assert page.get_attribute("#flip", "aria-pressed") == "false"
    assert page.evaluate("document.body.scrollWidth <= innerWidth")


if __name__ == "__main__":
    with sync_playwright() as pw:
        browser = pw.chromium.launch()
        for width, theme in ((1280, "light"), (390, "dark"), (320, "light")):
            page = browser.new_page(viewport={"width": width, "height": 840},
                                    color_scheme=theme, offline=True)
            errors = []
            page.on("pageerror", lambda error: errors.append(str(error)))
            check_widths(page)
            check_sign(page)
            assert not errors, errors
            print(f"{width}px {theme} passed. All 50 odd moduli and both circuits checked.")
            page.close()
        browser.close()
