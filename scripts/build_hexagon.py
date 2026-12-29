#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package BachelorsInMeasurementTheory-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (no subdirectories, at most 99 files, no file over 4 MiB) and times out
on slow builds.  Starting from the generated BachelorsInMeasurementTheory.tex
(run scripts/build_tex.sh first), this script

  * inlines every \\lstinputlisting{lean-listings/...} (honouring firstline/lastline)
    as a lstlisting environment with the same options, so the listing files do not
    count against the file limit and the Lean code is still printed;
  * rewrites figures/... paths to flat filenames beside the main .tex;
  * writes hexagon/BachelorsInMeasurementTheory.tex next to the figures and
    references.bib, and zips that directory flat to
    BachelorsInMeasurementTheory-hexagon.zip.

The source paper ScottMeasurement1964.pdf and the Markdown barrels under report/
are not part of this package.

Usage: python3 scripts/build_hexagon.py
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "BachelorsInMeasurementTheory.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "BachelorsInMeasurementTheory.tex"
ZIP = ROOT / "BachelorsInMeasurementTheory-hexagon.zip"
MAX_FILES = 99
MAX_BYTES = 4 * 1024 * 1024

LST_RE = re.compile(
    r"\\lstinputlisting(?:\[([^\]]*)\])?\{(lean-listings/[^}]+)\}"
)
FIG_RE = re.compile(
    r"(\\includegraphics(?:\[[^\]]*\])?\{)(figures/[^}]+)\}"
)


def inline_listing(match: re.Match[str]) -> str:
    opts = [o.strip() for o in (match.group(1) or "").split(",") if o.strip()]
    first, last = 1, None
    keep: list[str] = []
    for opt in opts:
        key, _, value = opt.partition("=")
        if key.strip() == "firstline":
            first = int(value)
        elif key.strip() == "lastline":
            last = int(value)
        else:
            keep.append(opt)
    rel = match.group(2)
    path = ROOT / rel
    if not path.is_file():
        sys.exit(f"missing listing: {rel}")
    lines = path.read_text(encoding="utf-8").split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    chunk = lines[first - 1 : last]
    body = "\n".join(chunk)
    if "\\end{lstlisting}" in body:
        sys.exit(f"{rel} contains \\end{{lstlisting}}; cannot inline")
    option = ",".join(keep)
    opener = f"\\begin{{lstlisting}}[{option}]" if option else "\\begin{lstlisting}"
    return opener + "\n" + body + "\n\\end{lstlisting}"


def flat_name(rel: str, used: dict[str, str]) -> str:
    """Return a unique flat filename for a figures/... path."""
    base = Path(rel).name
    if base not in used:
        used[base] = rel
        return base
    if used[base] == rel:
        return base
    stem = Path(rel).stem
    suffix = Path(rel).suffix
    parent = Path(rel).parent.name
    candidate = f"{parent}-{stem}{suffix}"
    n = 2
    while candidate in used and used[candidate] != rel:
        candidate = f"{parent}-{stem}-{n}{suffix}"
        n += 1
    used[candidate] = rel
    return candidate


def ensure_tex() -> None:
    if TEX.is_file() and (ROOT / "lean-listings").is_dir() and (ROOT / "figures").is_dir():
        return
    print("generated TeX missing; running scripts/build_tex.sh", file=sys.stderr)
    subprocess.run(["bash", "scripts/build_tex.sh"], cwd=ROOT, check=True)


def main() -> int:
    ensure_tex()
    if not TEX.is_file():
        sys.exit("BachelorsInMeasurementTheory.tex not found; run scripts/build_tex.sh first")
    tex = TEX.read_text(encoding="utf-8")
    tex, n_lst = LST_RE.subn(inline_listing, tex)

    used: dict[str, str] = {}
    copies: list[tuple[Path, str]] = []

    def fig(match: re.Match[str]) -> str:
        rel = match.group(2)
        name = flat_name(rel, used)
        src = ROOT / rel
        if not src.is_file():
            sys.exit(f"missing figure: {rel}")
        copies.append((src, name))
        return match.group(1) + name + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)
    for bad in (
        "lean-listings/",
        "figures/",
        "\\lstinputlisting",
        "\\input{",
        "\\include{",
    ):
        if bad in tex:
            sys.exit(f"unresolved external reference left in tex: {bad}")

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    (OUT_DIR / MAIN).write_text(tex, encoding="utf-8")
    seen: set[str] = set()
    for src, name in copies:
        if name in seen:
            continue
        seen.add(name)
        shutil.copy2(src, OUT_DIR / name)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    if any(p.is_dir() for p in OUT_DIR.iterdir()):
        sys.exit("hexagon staging directory is not flat")
    if len(files) > MAX_FILES:
        sys.exit(f"{len(files)} files exceeds Hexagon's limit of {MAX_FILES}")
    for path in files:
        if path.stat().st_size > MAX_BYTES:
            sys.exit(f"{path.name} is larger than 4 MiB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as archive:
        for path in files:
            archive.write(path, path.name)
    largest = max(files, key=lambda p: p.stat().st_size)
    print(f"inlined {n_lst} listings, flattened {n_fig} figure references ({len(seen)} files)")
    print(
        f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, {len(files)} files, "
        f"largest {largest.name} {largest.stat().st_size} bytes)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
