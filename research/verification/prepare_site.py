"""Prepare a relocatable static site locally. No hosting credentials or network."""

import argparse
import re
from html import escape
from pathlib import Path

from distribution import HERE, TOUR
from markdown_it import MarkdownIt
from prepare_release import DOWNLOAD, VERSION, prepare


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"review the article insertion point {old!r}")
    return text.replace(old, new)


def article_page(article: str, size: int, fork: str | None) -> str:
    """Preserve the standalone article in the ZIP and add web navigation here."""
    summary = (
        "Can an inference compiler check a proof before keeping an optimization? "
        "Try five interactive examples from Mojo and MAX."
    )
    metadata = f"""<meta name="author" content="Attilio Castano">
<meta name="description" content="{summary}">
<meta property="og:type" content="article">
<meta property="og:title" content="Exploring native formal verification in Mojo and MAX">
<meta property="og:description" content="{summary}">"""
    text = once(article, "<style>", metadata + "\n<style>")
    text = once(
        text,
        "The controls illustrate recorded outcomes.",
        'The controls illustrate recorded outcomes. <a href="source.html">Browse the Mojo source</a>.',
    )
    text = once(
        text,
        "From the unpacked",
        f"The {size} KiB replay ZIP uses recorded graph projections "
        f'(<a href="{DOWNLOAD}.sha256" download>download checksum</a>). '
        "From the unpacked",
    )
    text = once(
        text,
        '    <a href="first_proof.mojo">Read the first proof</a>',
        f'    <a href="{DOWNLOAD}" download>Download ZIP · {VERSION}</a>\n'
        '    <a href="source.html">Browse source</a>',
    )
    if fork:
        text = once(
            text,
            '    <a href="source.html">Browse source</a>',
            '    <a href="source.html">Browse source</a>\n'
            f'    <a href="{escape(fork)}">View fork on GitHub</a>',
        )
    return web_links(text)


def web_links(text: str) -> str:
    for file, page in {
        "showcase.html": "index.html",
        "APPENDIX.md": "appendix.html",
        "README.md": "guide.html",
        "first_proof.mojo": "first_proof.html",
        "demo.mojo": "demo.html",
    }.items():
        text = text.replace(f'href="{file}', f'href="{page}')
    return text


def render(output: Path, fork: str | None = None) -> None:
    if fork and not re.fullmatch(
        r"https://github\.com/[\w-]+/[\w.-]+/tree/[0-9a-f]{40}/research", fork
    ):
        raise ValueError(
            "expected a GitHub research URL pinned to a full commit"
        )
    prepare(output)
    site = output / "site"
    tour = output / "native-max"
    article = (tour / "showcase.html").read_text(encoding="utf-8")
    size = round((site / DOWNLOAD).stat().st_size / 1024)
    (site / ".nojekyll").touch()
    (site / "index.html").write_text(
        article_page(article, size, fork), encoding="utf-8"
    )
    style = article.split("<style>", 1)[1].split("</style>", 1)[0]
    (site / "reader.css").write_text(
        style + "\n" + (HERE / "reader.css").read_text(encoding="utf-8"),
        encoding="utf-8",
    )

    def page(name: str, title: str, body: str) -> None:
        text = f"""<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light dark">
<meta name="referrer" content="no-referrer">
<title>{escape(title)} · Mojo and MAX</title>
<link rel="stylesheet" href="reader.css">
</head><body id="top">
<header><nav class="bar" aria-label="Research">
<a href="index.html">← Article</a><a href="guide.html">Replay</a>
<a href="source.html">Source</a><a href="{DOWNLOAD}" download>ZIP ↓</a>
</nav></header>
<main><div class="byline">Mojo and MAX · {VERSION}</div>
{body}</main>
<footer><span>Attilio Castano · Independent research</span>
<a href="#top">Back to top ↑</a></footer></body></html>
"""
        (site / name).write_text(text, encoding="utf-8")

    markdown = MarkdownIt("commonmark", {"html": False}).enable("table")
    for file, name, title in (
        ("README.md", "guide.html", "Replay guide"),
        ("APPENDIX.md", "appendix.html", "Mathematical appendix"),
    ):
        html = markdown.render((tour / file).read_text(encoding="utf-8"))
        page(name, title, web_links(html))

    catalog = [
        "<h1>Mojo source</h1>",
        '<p>Start with <a href="first_proof.html">the first proof</a>, '
        'follow it into <a href="kernel.html">the checker</a>, or open '
        '<a href="demo.html">the four experiments</a>.</p>',
        '<p class="fine">These are the 54 Mojo files in the replay ZIP, '
        "grouped by their location in the research tree. The download "
        "puts them together in <code>native-max/</code>.</p>",
    ]
    if fork:
        catalog.append(
            f'<p><a href="{escape(fork)}">Full research tree on GitHub</a></p>'
        )
    groups: dict[Path, set[str]] = {}
    for directory, modules in TOUR:
        groups.setdefault(directory, set()).update(modules.split())
    for directory, modules in groups.items():
        label = directory.relative_to(HERE.parent).as_posix()
        catalog.append(
            f'<h2 class="folder">{escape(label)}/</h2><ul class="files">'
        )
        for module in sorted(modules):
            file = f"{module}.mojo"
            code = (tour / file).read_text(encoding="utf-8")
            page(
                f"{module}.html",
                file,
                f'<h1 class="filename">{file}</h1><p class="fine">{escape(label)}/</p>'
                f'<pre class="listing"><code>{escape(code)}</code></pre>',
            )
            catalog.append(f'<li><a href="{module}.html">{file}</a></li>')
        catalog.append("</ul>")
    catalog.append('<p><a href="release.json">Release fingerprints</a></p>')
    page("source.html", "Mojo source", "\n".join(catalog))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, required=True, help="new local directory"
    )
    parser.add_argument(
        "--fork", help="optional commit-pinned GitHub URL ending in /research"
    )
    args = parser.parse_args()
    render(args.out, args.fork)
    print(args.out / "site" / "index.html")
