/-!
# A plant for salt #991 (do not merge)

A theorem with a hypothesis and no use anywhere. The vacuity gate's Tier B refuses a new theorem of this
shape, so on this pull request the gate returns RED, and the always-reporting check must fail and say why.
-/

theorem plant991_unusedHyp (n : Nat) (h : n = n + 1) : False := by omega
