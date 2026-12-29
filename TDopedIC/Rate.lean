/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Boxes
public import Mathlib.Analysis.Subadditive

/-! # The sharp asymptotic T count for arbitrary single-setting IC circuits -/

@[expose] public section
namespace TDopedIC
open Filter Topology

lemma cost_subadditive : Subadditive (fun n => (minimumT n : ℝ)) := by
  intro a b
  change (minimumT (a+b) : ℝ) ≤ (minimumT a : ℝ) + (minimumT b : ℝ)
  exact_mod_cast minimumT_subadditive a b

noncomputable def optimalRate := cost_subadditive.lim

private lemma cost_bdd : BddBelow (Set.range fun n : ℕ => (minimumT n : ℝ) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (by positivity) (by positivity)

theorem tendsto_minimumT :
    Tendsto (fun n : ℕ => (minimumT n : ℝ) / n) atTop (𝓝 optimalRate) :=
  cost_subadditive.tendsto_lim cost_bdd

theorem rate_le_cost {n : ℕ} (hn : 0 < n) : optimalRate ≤ (minimumT n : ℝ) / n :=
  cost_subadditive.lim_le_div cost_bdd hn.ne'

/-- Sharp strict linear budgets for all sufficiently large data sizes. -/
theorem optimalRate_iff (c : ℝ) : optimalRate < c ↔
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t : ℕ, Achievable n t ∧ (t : ℝ) < c*n := by
  constructor
  · intro hc
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_minimumT.eventually (gt_mem_nhds hc))
    refine ⟨N+1,fun n hn => ⟨minimumT n,minimumT_achievable n,?_⟩⟩
    have hp : 0 < n := by omega
    exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp (hN n (by omega))
  · rintro ⟨N,hN⟩
    obtain ⟨t,ht,hc⟩ := hN (N+1) (by omega)
    refine (rate_le_cost (Nat.succ_pos N)).trans_lt ((div_lt_iff₀ (by positivity)).mpr ?_)
    exact lt_of_le_of_lt (by exact_mod_cast exact_t_count.mp ht) hc

/-- The incidence lower bound matches the upper bound from averaging. -/
theorem optimalRate_eq : optimalRate = Real.log 2 / Real.log (3/2) := by
  symm
  apply le_antisymm
  · apply ge_of_tendsto tendsto_minimumT
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr (minimumT_achievable n).rate
  · by_contra! h
    obtain ⟨c,hc,hc'⟩ := exists_between h
    obtain ⟨N,hN⟩ := asymptotic_recBound_zero c hc
    apply hc'.not_ge
    apply le_of_lt
    apply (optimalRate_iff c).mpr
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨t,ht,hc,hz⟩ := hN n hn
    exact ⟨t,(cover_of_recBound_eq_zero n t ht hz).achievable,hc⟩

/-- The true optimum in the original circuit model converges to the sharp constant. -/
theorem tendsto_minimumT_exact :
    Tendsto (fun n : ℕ => (minimumT n : ℝ) / n) atTop (𝓝 (Real.log 2 / Real.log (3/2))) :=
  optimalRate_eq ▸ tendsto_minimumT

/-- The sharp asymptotic dichotomy, stated without the finite minimizer. -/
theorem sharp_t_budget (c : ℝ) : Real.log 2 / Real.log (3/2) < c ↔
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (m t : ℕ) (L : List (Gate (n+m))),
      WellFormed L ∧ tCount L = t ∧ IsInformationallyComplete n m L ∧ (t : ℝ) < c*n := by
  rw [← optimalRate_eq, optimalRate_iff]
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨t,⟨m,L,hw,ht,hi⟩,hc⟩ := hN n hn
    exact ⟨m,t,L,hw,ht,hi,hc⟩
  · rintro ⟨N,hN⟩
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨m,t,L,hw,ht,hi,hc⟩ := hN n hn
    exact ⟨t,⟨m,L,hw,ht,hi⟩,hc⟩

/-- The first three minima also follow directly from the new capacity bound. -/
theorem first_three (n : ℕ) (hn : n ≤ 3) : minimumT n = 2*n := by
  refine le_antisymm (minimumT_le_two n) ?_
  by_contra! h
  have hv := ((minimumT_achievable n).mono (u := 2*n-1) (by omega)).capacity
  interval_cases n
  · omega
  all_goals norm_num at hv

end TDopedIC
