import Salt.Certs.ChowlaSingleScale
import Salt.Certs.SignTransfer
#print axioms Salt.Certs.cert_log_chowla_windows
#print axioms Salt.Certs.cert_log_chowla_along_sequence
#print axioms Salt.Certs.cert_log_chowla_rated_iff
#print axioms Salt.Certs.cert_log_chowla_rated
#print axioms Lean.reduceBool
-- the left side of the equivalence is the landed statement, word for word: the application type-checks
example (A₀ : ℝ) := (Salt.Certs.cert_log_chowla_rated_iff A₀).mp (Salt.MR.logChowla2_v7_rated A₀)
#print axioms Salt.Certs.cert_sign_function_iff
#print axioms Salt.Certs.cert_sign_transfer
#print axioms Salt.Certs.cert_sign_transfer_liouville
#print axioms Salt.Certs.cert_sign_transfer_strict
