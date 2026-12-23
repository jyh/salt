import Salt
/-!
Row 729 (O90): how much of Salt's own vocabulary a reader must open before a headline statement says anything.
For a theorem: the Salt definitions, structures, classes and inductive types named by its TYPE, then those named by their types and
bodies, level by level. Never through a proof: a theorem met on the way is not entered (a `Prop`-valued argument inside a term).
Auxiliary declarations (matchers, projections, constructors, recursors, instance names that Lean made) are walked through and counted as
the thing they belong to; an instance is walked through and not counted. Core's and mathlib's vocabulary is not counted.
-/
open Lean

namespace SaltVocab

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`Salt).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- What a constant counts as: a constructor, recursor or projection counts as its type. -/
def owner (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | some (.recInfo r) => r.getMajorInduct
  | _ => match env.getProjectionFnInfo? n with
    | some p => match env.find? p.ctorName with
      | some (.ctorInfo c) => c.induct
      | _ => n
    | none => n

/-- Not a reader's word: made by the elaborator, or an instance (walked through, never counted), or a part of one (`inst….beq`). -/
def aux (env : Environment) (n : Name) : Bool :=
  let u := privateToUserName n
  u.isAnonymous || u.isInternal || u.isInternalDetail || isAuxRecursor env n || isNoConfusion env n ||
    Meta.isInstanceCore env n || Meta.isInstanceCore env n.getPrefix

/-- The constants that the meaning of `n` names; empty for a theorem. -/
def next (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++
      i.ctors.toArray.flatMap fun c => (env.find? c).elim #[] fun ci => ci.type.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants
  | some (.axiomInfo a) => a.type.getUsedConstants
  | _ => #[]

def isThm (env : Environment) (n : Name) : Bool := (env.find? n).any fun c => c matches .thmInfo _

/-- `(definition, level)` in the order met; an auxiliary declaration is opened at the level of what named it. -/
def walk (env : Environment) (start : Array Name) : Array (Name × Nat) := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array (Name × Nat) := #[]
  let mut todo : List (Name × Nat) := (start.map fun n => (n, 1)).toList
  let mut later : List (Name × Nat) := []
  for _ in [0:2000000] do
    match todo with
    | [] => if later.isEmpty then break
            todo := later.reverse; later := []
    | (m, l) :: rest =>
      todo := rest
      let n := owner env m
      if seen.contains n || !ours env n || isThm env n then continue
      seen := seen.insert n
      if aux env n then todo := ((next env n).map fun k => (k, l)).toList ++ todo
      else
        out := out.push (n, l)
        later := ((next env n).map fun k => (k, l + 1)).toList ++ later
  return out

def names : Array String := #[
  "Salt.N6.N6_2",
  "Salt.M5BigO.N5_3",
  "Salt.BrunLower.twin_almost_prime",
  "Salt.HardyLittlewood.twinCounting_upper_order",
  "Salt.HardyLittlewood.twinCounting_upper_sharp",
  "Salt.Chen.chen_headline",
  "Salt.Goldbach.chen_goldbach",
  "Salt.Chen.no_readable_certificate",
  "Salt.ThreePrimes.three_primes",
  "Salt.Maynard.bounded_gaps_from_eh_complete",
  "Salt.Twelve.gaps_le_twelve",
  "Salt.BV.bounded_gaps_of_siegelWalfisz",
  "Salt.SW.siegelWalfisz_holds",
  "Salt.SW.hasLevel_half",
  "Salt.SW.bounded_gaps_unconditional",
  "Salt.MaynardK.gaps_le_636",
  "Salt.MaynardK.gaps_le_600",
  "Salt.SW.zeta_zero_free_region",
  "Salt.SW.zero_free_region_all",
  "Salt.ExpSum.zeta_growth_strip",
  "Salt.SW.LFunction_zero_count_near_one",
  "Salt.Vk.zeta_zero_free_region_littlewood",
  "Salt.Vk.zeta_zero_free_region_pow",
  "Salt.MR.zeta_lower_all_t",
  "Salt.Vmvt.vmvt",
  "Salt.SW.dh_repulsion_ordered",
  "Salt.Fulcrum.not_fulcrum_implies_noSiegelZeros",
  "Salt.Fulcrum.fulcrum_dichotomy",
  "Salt.HB.hb_l2c_master_unconditional",
  "Salt.HB.neutrality_rate",
  "Salt.HB.dh_repulsion_tall_at",
  "Salt.HB.heathBrownDichotomy_of_N7",
  "Salt.TwinBar.twin_bar",
  "Salt.TwinBar.no_twin_weight",
  "Salt.TwinBar.M₂_squeeze",
  "Salt.TwinBar.twinB_min_implies_twins",
  "Salt.TwinBar.wall_or_door",
  "Salt.TwinBar.least_k_theorem",
  "Salt.SW.mmuRate_holds",
  "Salt.TwinBar.parity_wall_unconditional",
  "Salt.TwinBar.parity_wall_unconditional_local",
  "Salt.TwinBar.no_parity_beating_certificate_unconditional",
  "Salt.TwinBar.Sep.wall_of_indistinguishable",
  "Salt.Parity.TPC_implies_Z",
  "Salt.Parity.sufficient_true_not_parityInv",
  "Salt.Parity.Z_implies_TPC",
  "Salt.TwinBar.parity_wall_corr_stable",
  "Salt.Entropy.Chowla.twinDetecting'_imp",
  "Salt.Entropy.Chowla.blind_iff_const_fails_unguarded",
  "Salt.Entropy.Chowla.blind_iff_const",
  "Salt.Entropy.Chowla.pin_iff_detecting",
  "Salt.Entropy.Chowla.liouville_pinned",
  "Salt.MR.mvHilbertUniform_holds",
  "Salt.MR.lambda_nonpret",
  "Salt.Entropy.Chowla.log_chowla_two_budget_head",
  "Salt.Entropy.Chowla.log_chowla_two_door_only",
  "Salt.MR.halasz_ball_decay",
  "Salt.MR.thm_a2'",
  "Salt.MR.mmuChiRate_holds_gated",
  "Salt.Entropy.Chowla.towerDropSumFlat_ge_log_ratio",
  "Salt.Entropy.Chowla.towerDropSumFlat_le_log_ratio_mul",
  "Salt.Entropy.Chowla.towerFlat_width_ge",
  "Salt.Entropy.Chowla.towerFlat_width_le",
  "Salt.MR.logChowla2_witnessed_scale_flat_L_v2",
  "Salt.Entropy.Chowla.towerShape_width_ge",
  "Salt.MR.logChowla2_ineffective",
  "Salt.MR.logChowla2_ineffective_v2",
  "Salt.MR.logChowla2_ineffective_v3",
  "Salt.MR.logChowla2_ineffective_v4",
  "Salt.MR.logChowla2_ineffective_v5",
  "Salt.MR.cofkR_cofactorSupply_L_gk",
  "Salt.MR.logChowla2_ineffective_v6",
  "Salt.MR.cofkL_bulk_false_at_socket",
  "Salt.MR.logChowla2_ineffective_v6_T0arm",
  "Salt.MR.logChowla2_ineffective_v6_csarm",
  "Salt.MR.logChowla2_ineffective_v7",
  "Salt.MR.logChowla2_ineffective_v7_g0",
  "Salt.MR.logChowla2_v7_rated",
  "Salt.Entropy.Chowla.spine_eps_constant_floor",
  "Salt.MR.mrtUniformityXi_holds_flat",
  "Salt.MR.logChowla2_epsFamily_flatDoor_floor_holds",
  "Salt.LS.analytic_LS",
  "Salt.LS.arithmetic_LS",
  "Salt.LS.char_LS",
  "Salt.LS.bdh",
  "Salt.LS.vaughan",
  "Salt.Chen.linear_sieve_upper_chain",
  "Salt.Chen.linear_sieve_lower_chain",
  "Salt.Mertens.mertens_second_sharp",
  "Salt.Weil.norm_kloosterman_le_two_sqrt",
  "Salt.HB.fl_dim4_lower",
  "Salt.HB.hbSieve_fl_sandwich",
  "Salt.SW.siegelWalfisz_of_standoff",
  "Salt.ThreePrimes.three_primes_of_standoff",
  "Salt.MaynardK.gaps_le_636_of_standoff",
  "Salt.MaynardK.gaps_le_600_of_standoff",
  "Salt.Chen.chen_headline_of_standoff",
  "Salt.Goldbach.chen_goldbach_of_standoff",
  "Salt.Fulcrum.chen_omega_prod_le_three_of_standoff",
  "Salt.Fulcrum.chen_omega_prod_le_three_of_sevenEighths",
  "Salt.MR.logChowla2_epsFamily_flatDoor_floor_of_standoff",
  "Salt.TwinBar.noSiegelZeros_of_sevenEighths",
  "Salt.TwinBar.noSiegelZerosAt_of_sevenEighths",
  "Salt.TwinBar.three_primes_of_sevenEighths",
  "Salt.TwinBar.gaps_le_636_of_sevenEighths",
  "Salt.TwinBar.gaps_le_600_of_sevenEighths",
  "Salt.TwinBar.chen_headline_of_sevenEighths",
  "Salt.TwinBar.chen_goldbach_of_sevenEighths",
  "Salt.MR.logChowla2_epsFamily_flatDoor_floor_of_sevenEighths",
  "Salt.SW.bounded_gaps_of_standoff",
  "Salt.TwinBar.bounded_gaps_of_sevenEighths",
  "Salt.Entropy.Chowla.log_chowla_two_budget_head_of_standoff",
  "Salt.Entropy.Chowla.log_chowla_two_door_only_of_standoff",
  "Salt.Entropy.Chowla.spine_eps_constant_floor_of_standoff",
  "Salt.Entropy.Chowla.log_chowla_two_budget_head_of_sevenEighths",
  "Salt.Entropy.Chowla.log_chowla_two_door_only_of_sevenEighths",
  "Salt.Entropy.Chowla.spine_eps_constant_floor_of_sevenEighths",
  "Salt.MR.logChowla2_ineffective_v6_csarm_of_standoff",
  "Salt.MR.logChowla2_ineffective_v7_of_standoff",
  "Salt.MR.logChowla2_ineffective_v7_g0_of_standoff",
  "Salt.MR.logChowla2_v7_rated_of_standoff",
  "Salt.MR.logChowla2_ineffective_v6_csarm_of_sevenEighths",
  "Salt.MR.logChowla2_ineffective_v7_of_sevenEighths",
  "Salt.MR.logChowla2_ineffective_v7_g0_of_sevenEighths",
  "Salt.MR.logChowla2_v7_rated_of_sevenEighths",
  "Salt.MR.logChowla2_witnessed_scale_flat_L_v2_of_standoff",
  "Salt.MR.logChowla2_ineffective_v6_of_standoff",
  "Salt.MR.logChowla2_ineffective_v6_T0arm_of_standoff",
  "Salt.MR.logChowla2_witnessed_scale_flat_L_v2_of_sevenEighths",
  "Salt.MR.logChowla2_ineffective_v6_of_sevenEighths",
  "Salt.MR.logChowla2_ineffective_v6_T0arm_of_sevenEighths",
  "Salt.MR.mrtUniformityXi_holds_flat_of_standoff",
  "Salt.MR.mrtUniformityXi_holds_flat_of_sevenEighths"]

def run : CoreM Unit := do
  let env ← getEnv
  let mut missing := 0
  let mut share : NameMap Nat := {}
  for s in names do
    let n := s.toName
    let some c := env.find? n | IO.println s!"MISSING\t{s}"; missing := missing + 1; continue
    let w := walk env c.type.getUsedConstants
    for (d, _) in w do share := share.insert d (share.getD d 0 + 1)
    let direct := (w.filter fun p => p.2 == 1).size
    let deep := w.foldl (fun m p => max m p.2) 0
    let kind := if isThm env n then "thm" else "def"
    IO.println s!"ROW\t{s}\t{kind}\t{w.size}\t{direct}\t{deep}\t{" ".intercalate (w.map fun p => s!"{p.1}@{p.2}").toList}"
  for (d, k) in share.toList do
    let doc := (← findDocString? env d).isSome
    let kind := match env.find? d with
      | some (.inductInfo _) => if isStructure env d then "structure" else "inductive"
      | some (.defnInfo _) => "def"
      | _ => "other"
    let mod := match env.getModuleIdxFor? d with | some i => toString env.header.moduleNames[i.toNat]! | none => "?"
    IO.println s!"DEF\t{d}\t{k}\t{kind}\t{if doc then "doc" else "NODOC"}\t{mod}"
  IO.println s!"SUM\tnames {names.size}\tmissing {missing}\tdefinitions met {share.toList.length}"
  -- controls, written before the first run: the first by eye has no Salt definition, the second was opened by hand (Salt/BV/Defs.lean)
  for s in [`Salt.SW.dh_repulsion_tall, `Salt.SW.siegelWalfisz_holds, `Salt.SW.siegel_theorem, `Salt.no_such_name] do
    match env.find? s with
    | none => IO.println s!"CONTROL\t{s}\tnot found"
    | some c => let w := walk env c.type.getUsedConstants
                IO.println s!"CONTROL\t{s}\t{w.size}\t{w.toList}"

end SaltVocab

#eval SaltVocab.run
