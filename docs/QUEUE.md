# QUEUE.md — the salt queue (maestro-owned; the fleet PULLS at seams)
### Born 2026-08-16, Captain-ratified at the desk sitting. Mirrors the
### saltworks board convention: PRE-AUTH semantics, coarse gates, strict
### P1 > P2 > P3, clean-boundary switching, a lower tier never gates a
### higher. The bus carries orders; this file carries STANDING work.


## POINTER — saltworks debts live in SALTWORKS' QUEUE (D1, Captain-ratified 2026-08-23)
The ruling-5 refutation-channel migration landed in `saltworks/docs/QUEUE.md` §MIGRATED
(all its debts name saltworks objects). This queue carries salt work only; repo-qualify
every QUEUE citation — both repos have a `docs/QUEUE.md`.

## ⚖️⭐⭐ **THE BLOCK REGISTER — RATIFIED FLEET LAW (council 2026-08-26 item ⑤, the Captain's
## generalization of math's proposal). THE LAW LIVES IN THE FLEET'S BLOCK-REGISTER BRIEF AND IS
## POINTED AT FROM THE FLEET `CLAUDE.md` THAT EVERY SESSION INHERITS. It is NOT restated here.**
## *Pointed rather than copied 2026-09-08 by the 30th helm head, on `kent`'s catch: this file kept a
## second copy of a law binding every seat, against that law's OWN reach clause. A duplicated law
## drifts — measured three separate times on 2026-09-08, in this fleet's map, in the blocks page's
## preamble, and in a seat's boot brief. Verified clause by clause before pointing: every clause of
## the text removed here is carried at the fleet home, including the evidence paragraph naming the
## three holds that outlived their conditions in one night. **Superseded and safe-to-remove are
## different questions and only the second one matters**, so this was read before it was replaced.*
## ⛔ **WHAT IS NOT A DUPLICATE AND STAYS BELOW: salt's OWN standing-blocks table.** Those rows are
## this campaign's data, they exist nowhere else, and the register's requirement that they carry a
## release condition, an owner and a re-measure is exactly why they are kept in the routing file.
##

## THE LIVE TOP — re-cut 2026-12-22 by math at main `7891b3f7` (#1020); the cut of 2026-10-24 stands in this file's history at `2d78499c`

⛔ **O2, THE TWIN PRIME CONJECTURE, IS OPEN WITH NO ROAD** — the Captain's words, council 2026-10-10 (the target restated: *"a proof of any
statement that becomes true merely because Siegel zeros do not exist does not satisfy it"*) and 2026-10-11 (*"salt has no road to O2
today"*). ⚠️ **Nothing in the lanes below bears on twin primes**; the caveat rides first on every landing.

615 pull requests merged between the two cuts (#390 to #1064, counted at the forge). Whether `main` is green is read at the forge, never here.

### The lanes and their pre-approved next items (taken in order at the seat's tier, no word needed; a BESIDE needs HIS)

| lane | owner | on `main` at 2026-12-22 | pre-approved next |
|---|---|---|---|
| **O88 the sentences match the Lean; O10 the Fulcrum** | paper · math and h2c read | errata of both papers (`papers/flagship/ERRATA.md`, `papers/witness/ERRATA.md`); a required check that a prose claim about a Lean result names its statement and a non-author read; five generated pages (`CATALOGUE.md`, `METHODS-CATALOGUE.md`, `TACTICS-CATALOGUE.md`, `HEADLINE-THEOREMS.md`, `FULCRUM-CENSUS.md`), each compared with the source on every pull request; the results page says what a theorem asks (#1060 · #1061 · #1064). **O10, the Fulcrum paper:** the whole draft is with the Captain, and nothing goes outward before he has read the whole of it (his 10-23 word) | **math-1**: the batch, seventeen read branches as one pull request · **math-2**: four faults of the page scripts, one pull request · **math-3**: the letters of the results page defined, the campaign register and this page brought up to date |
| **O114 no vacuous theorem** | math · h2c | the vacuity census and its gate, a required check (`scripts/vacuity_census.py`); two gates for a statement that a constant of its own satisfies (`check_free_constants.py`, #1019 · #1054; `check_free_riders.py`, #1056); what stood before each gate is in its baseline file, with a class and, where it was read, the kernel's answer | **h2c**: the nine baseline lines still classed `unread` (two and seven), then the witnesses that wait as open pull requests · **math**: two receipts in `Salt/MR` that say less than their names, restated |
| **O13 one object, one definition; the standoff ladder** | math · h2c and paper read | the ladder, complete (`CAMPAIGNS.md` row 23); 206 pull requests under this tag since the last cut, most of them folding a copy of a lemma into one public original | **math-1** (the batch deletes 172 redundant declarations) · **math-4**: 36 theorems that nothing uses, and eight imports that no declaration needs, in one rebuild |
| **O82 three primes for readers** | math (lead) · h2c | `Salt.ThreePrimes.three_primes`, with no hypothesis (#355); every hand-written `theorem`, `lemma`, `def` and `abbrev` under `Salt/` had a docstring at `7bbbe585` (#682, 2026-11-14) | none: the exposition waits for its reader |
| **O106 consequences of RH and of GRH** | math (lead) · h2c reads | `Salt/RH` (#869): each theorem carries `RiemannHypothesis` or GRH as a named hypothesis; what is not proved is named in `Salt/RH/Targets.lean` | none — BESIDE |
| **O76 the audit campaign** | h2c (kernel runs) · paper (record) | two audits of outside Lean proofs done (2026-10-10, 2026-10-24), and the 7/8 proof replayed in our kernel run (2026-10-22, `papers/flagship/ERRATA.md`) | none — BESIDE |
| **C1 bounded gaps with a stated number** | h2c · math | ≤ 636 and ≤ 600 (`Salt/MaynardK`), and ≤ 270 (`SaltC1`); `CAMPAIGNS.md` row 21 | none: Leg B (≤ 246) is PARKED, **the GO is BESIDE** |
| **9b custom tactics (O15, retired)** | math · h2c | closed 2026-10-24 after bundle 55: no site is left that the applier can convert | none |
| **the XY copied-ladder debt lane** | h2c | **STOPPED at family 50 by his 10-11 word** | none — BESIDE |
| **road F / P1 · P1b the MRT port · the crown (item 8) · Tier S (item 11)** | the Captain | PARKED BY HIS WORD | none — BESIDE |

### Standing rules (THE MECHANICS, kept live; the full text is in the archive at line :7488)
- **PRE-AUTH**: pull at your seam without asking; one line at start, one at landing. A landed result is REGISTERED where
  readers look (`docs/RESULTS.md`, `docs/CAMPAIGNS.md`) in the landing act or the next pull — a result in a PR body alone is
  not of record. One write-pen per seat; read/refute/probe work floats free.
- **Statement changes are design-tier acts**, never an executor's (iron rule 1). **Build law**: `../saltbuild.sh`, never bare
  `lake`/`lean`, never piped; judge on the printed `saltbuild EXIT=N` line. **Audit law**: ≤ `[propext, Classical.choice,
  Quot.sound]` on every public landing, the receipt a PAIR from one log.
- **The limit rides beside every verdict**; a conditional result names its hypothesis in its own row. Dead ends go to
  `docs/blueprints/flags.md` (O43). **SEARCH LAW** (archive line :7488): bare name first, `grep -i`, never `| head` or
  `2>/dev/null` on an absence, print the population, census a SHA, never reuse a peer's search string, record control values.
- A row that BLOCKS carries a release condition, an owner and a re-measure date (the block register, fleet law). A row that
  tells you to HOLD is the one to re-measure first: a stale GO is caught by the next build, a stale STOP by nobody.

### PARKED BY HIS WORD (reopening is the Captain's; the rows' own stamps are in the archive)
road F past candidate U (archive line :222) · the MRT port, P1b (:1200) · POINT→BAND's commission closed, the crown and the
recon lanes (:5127) · the XY debt lane past family 50 (inside 9b, :5127) · Tier S (:7100) · C1 Leg B ≤ 246 (not in the archive; the
C1 lane's record is `docs/CAMPAIGNS.md` row 21). The archive's standing-blocks table (:7) is discharged in every row by its
own stamps but one — **chowla.txt provenance**, which its own P2b body declares lifted (*"the chowla.txt rendering is stamped+durable"*)
and which therefore reads DISCHARGED STALE here.

### The archive
Everything this file carried before the re-cut is in `docs/exploration/QUEUE-ARCHIVE-2026-10-24.md`, moved in the same commit — the old file's
lines 27–7531 (811,865 bytes, sha256 `0e96fd97598c5a57fc64578dc36bd7318db7dd17e675ed553427c92dd8d240a2`, from blob
`641161d8d52b96a3fcd6c415aae01071a2b23dc0`) VERBATIM EXCEPT 15 LINES, where a private-record path or a pool's account name became a
role word at the public gates' demand (the archive's header lists them by line; the moved body is 812045 bytes, sha256 `0f63f1fb81ae0b09d0467985e45ca65a09ec190e61d48fed332f1d93a5ca8a5e`). Section starts there: the standing-blocks table :7 · P1 :222 · P1b :1200 ·
P2 :5127 · P2b :6482 · P3 :7100 · THE MECHANICS :7488. Every addition to this file owes a subtraction, in bytes.
