#!/usr/bin/env python3
"""Repository checks run by CI.

  check.py sources      module format and absence of `sorry` in tracked Lean files
  check.py log FILE     fail on Lean warnings in a build log
"""
import re
import subprocess
import sys

CHALLENGE = "BachelorsInMeasurementTheoryComparator/Challenge.lean"


def strip(src):
    """Blank out comments and string literals, keeping newlines."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if depth:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" "); i += 1
                if i < n:
                    out.append("\n" if src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


SORRY = re.compile(r"(?<![\w.'])(?:sorry|admit|sorryAx)(?![\w'!?])")


def sources():
    errs = []
    files = subprocess.run(["git", "ls-files", "*.lean"], check=True,
                           capture_output=True, text=True).stdout.split()
    for f in files:
        src = open(f, encoding="utf-8").read()
        if not re.match(r"module\b", src):
            errs.append(f"{f}: file must start with `module`")
        lines = strip(src).splitlines()
        for k, line in enumerate(lines, 1):
            if f != CHALLENGE and SORRY.search(line):
                errs.append(f"{f}:{k}: `sorry` is not allowed")
    return errs


def log(path):
    errs = []
    for line in open(path, encoding="utf-8", errors="replace"):
        m = re.match(r"\s*warning: (.*)", line)
        if not m:
            continue
        msg = m.group(1)
        # Palomar Challenge theorems intentionally use `sorry`.
        if msg.startswith(CHALLENGE + ":") and "declaration uses `sorry`" in msg:
            continue
        errs.append(line.rstrip())
    return errs


if __name__ == "__main__":
    errs = sources() if sys.argv[1] == "sources" else log(sys.argv[2])
    for e in errs:
        print(e)
    sys.exit(1 if errs else 0)
