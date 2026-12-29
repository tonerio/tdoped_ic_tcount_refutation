/- Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0. -/
module

import all Solution
import all TDopedIC
import all TDopedIC.Boxes
import all TDopedIC.Circuit
import all TDopedIC.Compress
import all TDopedIC.Defs
import all TDopedIC.Exact
import all TDopedIC.FiniteBudget
import all TDopedIC.Isometry
import all TDopedIC.Propagation
import all TDopedIC.Rate
import all TDopedIC.Small
import all TDopedIC.Symplectic
import all TDopedIC.Threshold
meta import Lean

#print axioms TDopedIC.not_two_n_t_gates_necessary
#print axioms TDopedIC.exists_ic_circuit_37_73
#print axioms TDopedIC.exists_ic_circuit_52_100
#print axioms TDopedIC.exists_ic_circuit_109_200
#print axioms TDopedIC.exists_ic_circuit_of_recBound_eq_zero
#print axioms TDopedIC.asymptotic_t_count_upper_bound
#print axioms TDopedIC.infinitely_many_counterexamples
#print axioms TDopedIC.recBound_volume
#print axioms TDopedIC.recBound_capacity
#print axioms TDopedIC.recBound_rate
#print axioms TDopedIC.recBound_budget_iff
#print axioms TDopedIC.first_recBound_violation
#print axioms TDopedIC.Small.circuit_ic
#print axioms TDopedIC.Small.witness_spec
#print axioms TDopedIC.Small.smallCircuit_spec
#print axioms TDopedIC.exists_ic_circuit_37_73_single_register
#print axioms TDopedIC.Propagation.tracks
#print axioms TDopedIC.labels_of_span
#print axioms TDopedIC.isotropic_of_labels
#print axioms TDopedIC.exists_f2_cover_of_cover
#print axioms TDopedIC.achievable_iff_cover
#print axioms TDopedIC.achievable_iff_labels
#print axioms TDopedIC.achievable_iff_selected
#print axioms TDopedIC.normalize_ic
#print axioms TDopedIC.Achievable.volume
#print axioms TDopedIC.minimumT_achievable
#print axioms TDopedIC.exact_t_count
#print axioms TDopedIC.minimumT_subadditive
#print axioms TDopedIC.all_large_refutations
#print axioms TDopedIC.firstBreak_spec
#print axioms TDopedIC.firstBreak_dichotomy
#print axioms TDopedIC.tendsto_minimumT
#print axioms TDopedIC.optimalRate_iff
#print axioms TDopedIC.Boxes.occupancy
#print axioms TDopedIC.Boxes.incidence
#print axioms TDopedIC.Achievable.capacity
#print axioms TDopedIC.Achievable.rate
#print axioms TDopedIC.optimalRate_eq
#print axioms TDopedIC.tendsto_minimumT_exact
#print axioms TDopedIC.sharp_t_budget
#print axioms TDopedIC.first_three
#print axioms TDopedIC.achievable_of_reserve
#print axioms TDopedIC.minimumT_sandwich
#print axioms TDopedIC.ic_109_199
#print axioms TDopedIC.ic_200_356
#print axioms TDopedIC.ic_1000_1728

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules : Array Name := #[
    `Solution,
    `TDopedIC,
    `TDopedIC.Boxes,
    `TDopedIC.Circuit,
    `TDopedIC.Compress,
    `TDopedIC.Defs,
    `TDopedIC.Exact,
    `TDopedIC.FiniteBudget,
    `TDopedIC.Isometry,
    `TDopedIC.Propagation,
    `TDopedIC.Rate,
    `TDopedIC.Small,
    `TDopedIC.Symplectic,
    `TDopedIC.Threshold]
  let mut audited : Nat := 0
  for m in modules do
    unless env.header.imports.any (fun i => i.module == m && i.importAll) do
      throwError "missing full import for {m}"
    let mut found := false
    for name in env.header.moduleNames, data in env.header.moduleData do
      unless name == m do continue
      found := true
      unless data.constNames.size == data.constants.size do throwError "bad inventory in {m}"
      for c in data.constNames, info in data.constants do
        unless c == info.name && env.find? c == some info do
          throwError "declaration mismatch for {c} in {m}"
        let tag := if info.isUnsafe || info.isPartial then "compiler" else
          if info matches .thmInfo _ then "thm" else "decl"
        IO.println s!"ROOT {m} {tag} {c}"
        let used ← collectAxioms c
        let extra := used.filter fun ax => !permitted.contains ax
        unless extra.isEmpty do
          throwError "{c} in {m} depends on {extra} outside {permitted}"
        audited := audited + 1
    unless found do throwError "module {m} not found"
  if audited == 0 then throwError "empty audit"
  logInfo m!"Checked {audited} declarations in {modules.size} modules against {permitted}"
