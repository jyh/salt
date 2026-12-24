import Salt.Certs.PrimesInProgressions
import Salt.Certs.All
open Lean in
run_cmd do
  let env ← getEnv
  for n in [`Salt.Certs.cert_gaps_le_twelve_of_level, `Salt.Certs.cert_gaps_le_twelve,
            `Salt.Certs.cert_bounded_gaps_of_half, `Salt.Certs.cert_dichotomy] do
    match env.find? n with
    | some ci => logInfo m!"HASH\t{n}\t{ci.type.hash}"
    | none => logInfo m!"HASH\t{n}\tMISSING"
