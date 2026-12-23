"""Static and optional `#print axioms` audit for the standalone Caro–Yuster proof."""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

FORBIDDEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
)

STANDARD_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)


def strip_lean_comments_and_strings(source: str) -> str:
    """Remove Lean line comments, nested block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == '"':
            in_string = True
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def collect_lean_files(lean_root: Path) -> list[Path]:
    """Find both the standalone proof and explicit statement checks."""
    return sorted(lean_root.rglob("*.lean"))


def audit_source_files(lean_root: Path) -> list[str]:
    """Check all Lean library files for forbidden tokens outside comments."""
    files = collect_lean_files(lean_root)
    if not files:
        return [f"No Lean source files found under {lean_root}"]

    violations: list[str] = []
    for path in files:
        text = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(text)
        for label, pattern in FORBIDDEN_PATTERNS:
            for match in pattern.finditer(cleaned):
                line_no = cleaned.count("\n", 0, match.start()) + 1
                violations.append(
                    f"{path.relative_to(lean_root)}:{line_no}: forbidden '{label}'"
                )
    return violations


def audit_axioms_log(log_path: Path) -> list[str]:
    """Verify `#print axioms` output lines contain only standard Lean axioms."""
    violations: list[str] = []
    text = log_path.read_text(encoding="utf-8")
    for line_no, line in enumerate(text.splitlines(), start=1):
        match = re.search(
            r"(?:^|\s)'?([A-Za-z0-9_.']+)'?\s+depends on axioms:\s*\[([^\]]*)\]\s*$",
            line,
        )
        if not match:
            continue
        decl, raw_axioms = match.groups()
        axioms = [a.strip() for a in raw_axioms.split(",") if a.strip()]
        unexpected = [a for a in axioms if a not in STANDARD_AXIOMS]
        if unexpected:
            violations.append(
                f"{log_path}:{line_no}: {decl} uses non-standard axioms {unexpected}"
            )
    return violations


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--lean-root",
        type=Path,
        default=Path(__file__).resolve().parents[1],
        help="Path to the lean/ directory (defaults to parent of scripts/).",
    )
    parser.add_argument(
        "--axioms-log",
        type=Path,
        default=None,
        help="Optional build log containing `#print axioms` output to verify.",
    )
    args = parser.parse_args(argv)

    violations = audit_source_files(args.lean_root)
    if args.axioms_log is not None:
        violations.extend(audit_axioms_log(args.axioms_log))

    if violations:
        for item in violations:
            print(f"FAIL: {item}", file=sys.stderr)
        return 1

    checked_count = len(collect_lean_files(args.lean_root))
    print(f"OK: Audited {checked_count} Lean file(s); 0 forbidden axioms or placeholders.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
