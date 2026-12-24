"""conerows.py <head-theorems.tsv>: the rows of Salt.Certs whose theorem has a hypothesis and no use, declared or not."""
import csv, sys
rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8"), delimiter="\t", quoting=csv.QUOTE_NONE))
decl = {}
for ln in open("scripts/vacuity/DECLARED-UNUSED.tsv", encoding="utf-8"):
    p = ln.rstrip("\n").split("\t")
    if len(p) == 4 and p[0] != "theorem" and not ln.startswith("#"):
        decl[p[0]] = p[1]
certs = [r for r in rows if r["module"].startswith("Salt.Certs")]
print(f"CONE theorems={len(rows)} certs={len(certs)} declared={len(decl)}")
assert certs, "no certificate row: a void census"
for r in certs:
    if r["class"] in ("H", "SUB", "STR") and r["uses"] == "0":
        want = decl.get(r["name"])
        word = "UNDECLARED" if want is None else "declared" if want == r["tyHash"] else "HASH-MOVED"
        print("CONE", word, r["name"], r["class"], r["tyHash"])
