#!/usr/bin/env python3
"""Fail on any axiom beyond propext, Classical.choice, Quot.sound in a build log's `#print axioms`.

usage: python3 scripts/c1/check_axioms.py BUILD_LOG AUDIT_LEAN
       python3 scripts/c1/check_axioms.py --self-test
Every `#print axioms` line of AUDIT_LEAN must have produced a report in BUILD_LOG under exactly that name (a missing
report is a failure, never a pass), and every reported axiom must be one of the three. A name reported more than once
carries the axioms of all its reports: a clean report does not cancel an earlier one. So AUDIT_LEAN writes full names; one
that Lean prints longer (an open namespace) is a missing report here.
"""
import re
import sys

OK = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'((?:«[^»\n]*»|[^\s\[\]«])+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def judge(log: str, audit: str) -> tuple[list[str], int]:
    """(the lines to print, the exit code)."""
    want = re.findall(r"^#print axioms\s+(\S+)", audit, re.M)
    seen: dict[str, set[str]] = {}
    for name, axs in REPORT.findall(log):
        seen.setdefault(name, set()).update(a.strip() for a in axs.split(",") if a.strip())
    bad = ["%s depends on %s" % (n, sorted(axs - OK)) for n, axs in seen.items() if axs - OK]
    missing = [n for n in want if n not in seen]
    return (["AXIOM REFUSED: " + b for b in bad] + ["NO AXIOM REPORT for " + m for m in missing]
            + ["check_axioms: %d #print axioms in the audit file, %d reports in the log, %d refused, %d missing"
               % (len(want), len(seen), len(bad), len(missing))]), 1 if bad or missing or not want else 0


def self_test() -> int:
    one, two = "#print axioms A.foo\n", "#print axioms A.foo\n#print axioms A.bar'\n"
    clean, dirty = "info: 'A.foo' depends on axioms: [propext,\n Quot.sound]\n", "info: 'A.foo' depends on axioms: [propext, sorryAx]\n"
    none = "info: 'A.foo' does not depend on any axioms\n"
    fails = 0
    for label, log, audit, rc, needle in (
            ("a clean report passes", clean, one, 0, "1 reports in the log, 0 refused, 0 missing"),
            ("... and so does one with no axiom", none, one, 0, "0 refused, 0 missing"),
            ("sorryAx is refused", dirty, one, 1, "AXIOM REFUSED: A.foo depends on ['sorryAx']"),
            ("... also when a clean report of the same name follows", dirty + clean, one, 1, "AXIOM REFUSED: A.foo"),
            ("... or one with no axiom", dirty + none, one, 1, "AXIOM REFUSED: A.foo"),
            ("... or comes before it", clean + dirty, one, 1, "AXIOM REFUSED: A.foo"),
            ("... and under a name that the audit file does not ask for", clean + dirty.replace("A.foo", "A.other"), one, 1, "A.other"),
            ("... and under a quoted name with a space or a bracket in it", clean + dirty.replace("A.foo", "A.«x [y]»"), one, 1, "A.«x [y]»"),
            ("the compiler's axiom is refused", clean.replace("propext", "Lean.trustCompiler"), one, 1, "Lean.trustCompiler"),
            ("a name with no report is missing", "", one, 1, "NO AXIOM REPORT for A.foo"),
            ("... and the report of a longer name does not stand for it", clean.replace("A.foo", "B.A.foo"), one, 1, "NO AXIOM REPORT for A.foo"),
            ("a name that ends in a prime is read", clean + clean.replace("A.foo", "A.bar'"), two, 0, "2 reports in the log"),
            ("an audit file that asks for nothing is refused", clean, "", 1, "0 #print axioms")):
        lines, got = judge(log, audit)
        ok = got == rc and needle in "\n".join(lines)
        fails += not ok
        print("  %s %s%s" % ("ok " if ok else "BAD", label, "" if ok else " (rc %d, want %d: %r)" % (got, rc, lines)))
    print("check_axioms self-test: %s" % ("OK" if not fails else "%d FAILED" % fails))
    return 1 if fails else 0


def main(argv: list[str]) -> int:
    if argv == ["--self-test"]:
        return self_test()
    if len(argv) != 2 or argv[0].startswith("-"):
        print(__doc__, file=sys.stderr)
        return 2
    lines, rc = judge(open(argv[0], encoding="utf-8", errors="replace").read(), open(argv[1], encoding="utf-8").read())
    print("\n".join(lines))
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
