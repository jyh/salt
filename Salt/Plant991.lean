/-!
# A plant for salt #991 (do not merge)

A theorem with a hypothesis and no use anywhere. The vacuity gate's Tier B refuses a new theorem of this
shape, so on this pull request the gate returns RED, and the always-reporting check must fail and say why.
-/

-- A conclusion of `False` is a refutation (REF) and never a theorem row, so the plant concludes something else,
-- in the shape of the census's own `vacPlant_orphan`.
theorem plant991_orphan (x : Nat) (h : x < 0) : x = 5 := absurd h (Nat.not_lt_zero x)
