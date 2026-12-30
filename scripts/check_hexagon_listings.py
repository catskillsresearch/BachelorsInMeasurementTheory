#!/usr/bin/env python3
"""Check that Hexagon Lean listings keep the Lean source verbatim.

For every lstlisting in the Hexagon tex this script checks that

  * the listing equals the Lean file named by the preceding source link,
    verbatim, including Unicode; a long module may be split into consecutive
    chunks identified by "(lines A--B)";
  * every non-ASCII character in every listing has a literate mapping in the
    leanbox style, so pdfLaTeX prints it.

Usage: python3 scripts/check_hexagon_listings.py [path/to/tex | zip]
Default: BachelorsInMeasurementTheory-hexagon.zip at the repo root.
"""
from __future__ import annotations

import re
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MAIN = "BachelorsInMeasurementTheory.tex"

LISTING_RE = re.compile(
    r"\\begin\{lstlisting\}(?:\[[^\]]*\])?\n(.*?)\n\\end\{lstlisting\}",
    re.S,
)
URL_RE = re.compile(r"blob/main/([^}\s#\\]+)(?:\\#L(\d+)-L(\d+))?")


def lines_of(text: str) -> list[str]:
    ls = text.split("\n")
    if ls and ls[-1] == "":
        ls = ls[:-1]
    return ls


def literate_chars(tex: str) -> set[str]:
    start = tex.find("\\lstdefinestyle{leanbox}")
    end = tex.find("\\lstset{style=leanbox}", start)
    if start < 0 or end < 0:
        sys.exit("leanbox style not found in tex")
    chars: set[str] = set()
    for key in re.findall(r"\{([^{}]+)\}\{\{", tex[start:end]):
        chars.update(key)
    return chars


def load_tex(arg: str | None) -> str:
    path = Path(arg) if arg else ROOT / "BachelorsInMeasurementTheory-hexagon.zip"
    if path.suffix == ".zip":
        with zipfile.ZipFile(path) as archive:
            return archive.read(MAIN).decode("utf-8")
    return path.read_text(encoding="utf-8")


def main() -> int:
    tex = load_tex(sys.argv[1] if len(sys.argv) > 1 else None)
    errors: list[str] = []
    listings = list(LISTING_RE.finditer(tex))
    if not listings:
        sys.exit("no lstlisting environments found")

    checked = 0
    for i, match in enumerate(listings, 1):
        body = match.group(1)
        prefix = tex[max(0, match.start() - 800) : match.start()]
        urls = list(URL_RE.finditer(prefix))
        if not urls:
            errors.append(f"listing {i}: no source link before the listing")
            continue
        rel = urls[-1].group(1)
        src_path = ROOT / rel
        if not src_path.is_file():
            errors.append(f"listing {i}: missing source {rel}")
            continue
        src_lines = lines_of(src_path.read_text(encoding="utf-8").rstrip("\n"))
        first = int(urls[-1].group(2)) if urls[-1].group(2) else 1
        last = int(urls[-1].group(3)) if urls[-1].group(3) else len(src_lines)
        expected = src_lines[first - 1 : last]
        got = lines_of(body)
        if got != expected:
            # Show the first differing line.
            detail = ""
            for n, (a, b) in enumerate(zip(got, expected), 1):
                if a != b:
                    detail = f" line {n}: listing {a!r} source {b!r}"
                    break
            if not detail:
                detail = f" listing has {len(got)} lines, source slice has {len(expected)}"
            errors.append(f"listing {i}: {rel} is not verbatim.{detail}")
        else:
            checked += 1

    allowed = literate_chars(tex)
    unmapped: dict[str, int] = {}
    for match in listings:
        for ch in match.group(1):
            if ord(ch) > 127 and ch not in allowed:
                unmapped[ch] = unmapped.get(ch, 0) + 1
    if unmapped:
        errors.append(
            "unmapped non-ASCII characters in listings: "
            + ", ".join(f"{c!r} U+{ord(c):04X} x{n}" for c, n in sorted(unmapped.items()))
        )
    nonascii = sorted({ch for m in listings for ch in m.group(1) if ord(ch) > 127})
    print(f"listings: {len(listings)}; verbatim matches: {checked}")
    print(f"non-ASCII characters in listings ({len(nonascii)}): {''.join(nonascii)}")
    if errors:
        for err in errors:
            print("ERROR:", err)
        return 1
    print("OK: every listing matches its Lean source verbatim, and every non-ASCII character has a literate mapping")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
