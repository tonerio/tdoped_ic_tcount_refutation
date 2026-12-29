/-
Copyright 2026 Tonerio Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import TDopedIC
public import TDopedIC.Threshold

/-!
# Certified solution theorems

Circuit existence, refutation and the exact first success of the averaging recurrence.
-/

@[expose] public section

namespace TDopedIC

private def recBoundIter (t k : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s =>
    recBoundIter t (k + 1) n ((s * s + (2 ^ (t - k) - 2) * s) / (4 * (4 ^ (t - k) - 1)))

private lemma recBound_eq_iter (t k n : ℕ) :
    recBound t (k + n) = recBoundIter t k n (recBound t k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm k n 1, ih (k + 1)]
    rfl

private lemma recBound_73_36 : recBound 73 36 = 0 := by
  rw [show (36 : ℕ) = 0 + 36 by rfl, recBound_eq_iter]; rfl

private lemma recBound_100_48 : recBound 100 48 = 0 := by
  rw [show (48 : ℕ) = 0 + 48 by rfl, recBound_eq_iter]; rfl

private lemma recBound_200_45 : recBound 200 45 = 2085924839758964548726421370594840821822279250945320840792854445534162278500773529851591342142 := by
  rw [show (45 : ℕ) = 0 + 45 by rfl, recBound_eq_iter]; rfl

private lemma recBound_200_91 : recBound 200 91 = 0 := by
  rw [show (91 : ℕ) = 45 + 46 by rfl, recBound_eq_iter, recBound_200_45]; rfl

/-- A single frontier test per T count suffices. If an earlier cut were zero,
every later cut would be zero too. The finite check reduces in the kernel. -/
private lemma frontier_nonzero (t : ℕ) (ht : 0 < t) (hu : t < 73) :
    recBound t ((t - 1) / 2) ≠ 0 := by
  rw [← Nat.zero_add ((t - 1) / 2), recBound_eq_iter]
  interval_cases t <;> decide +kernel

/-- Coordinatewise minimum among *recurrence-certified* violations of `t ≥ 2n`. -/
theorem first_recBound_violation :
    (37 ≤ (73 : ℕ) ∧ 73 < 2 * (37 : ℕ) ∧ recBound 73 (73 - 37) = 0) ∧
    ∀ n t : ℕ, n ≤ t → t < 2 * n → recBound t (t - n) = 0 → 37 ≤ n ∧ 73 ≤ t := by
  refine ⟨⟨by decide, by decide, recBound_73_36⟩, ?_⟩
  intro n t hn ht hz
  by_cases h : t < 73
  · exact (frontier_nonzero t (by omega) h
      (recBound_eq_zero_of_le t _ _ hz (by omega))).elim
  · omega

/-- General deterministic criterion: whenever `recBound t (t - n) = 0`, there is an
informationally complete well-formed Clifford+T circuit on `n + 2 * t` qubits with
`t` T gates. -/
theorem exists_ic_circuit_of_recBound_eq_zero (n t : ℕ) (hn : n ≤ t)
    (hrec : recBound t (t - n) = 0) :
    ∃ L : List (Gate (n + 2 * t)),
      WellFormed L ∧ tCount L = t ∧ IsInformationallyComplete n (2 * t) L :=
  exists_ic_circuit_of_recBound_eq_zero_impl n t hn hrec

/-- Smallest counterexample from the symplectic averaging recursion:
`n = 37` data qubits, `m = 146` ancillas, `t = 73 < 2 * 37` T gates. -/
theorem exists_ic_circuit_37_73 :
    ∃ L : List (Gate (37 + 2 * 73)),
      WellFormed L ∧ tCount L = 73 ∧ IsInformationallyComplete 37 (2 * 73) L :=
  exists_ic_circuit_of_recBound_eq_zero 37 73 (by decide) recBound_73_36

/-- Explicit circuit at `n = 52`, `t = 100` (`t / n = 100 / 52 < 1.924`). -/
theorem exists_ic_circuit_52_100 :
    ∃ L : List (Gate (52 + 2 * 100)),
      WellFormed L ∧ tCount L = 100 ∧ IsInformationallyComplete 52 (2 * 100) L :=
  exists_ic_circuit_of_recBound_eq_zero 52 100 (by decide) recBound_100_48

/-- Explicit circuit at `n = 109`, `t = 200` (`t / n = 200 / 109 < 1.835`). -/
theorem exists_ic_circuit_109_200 :
    ∃ L : List (Gate (109 + 2 * 200)),
      WellFormed L ∧ tCount L = 200 ∧ IsInformationallyComplete 109 (2 * 200) L :=
  exists_ic_circuit_of_recBound_eq_zero 109 200 (by decide) recBound_200_91

/-- Disproof of Conjecture 2 of Lo Monaco et al. (arXiv:2510.00157v2):
`2n` T gates are not necessary for single-setting informational completeness. -/
theorem not_two_n_t_gates_necessary : ¬ TwoNTGatesNecessary := by
  intro hGoal
  obtain ⟨L, hwf, ht, hIC⟩ := exists_ic_circuit_37_73
  exact hGoal 37 (by decide) (2 * 73) L hwf (by omega) hIC

/-- Asymptotic upper bound: for every `c > 1 / log_2(3/2) ≈ 1.709511`, every
sufficiently large `n` admits an informationally complete Clifford+T circuit with
fewer than `c * n` T gates. -/
theorem asymptotic_t_count_upper_bound (c : ℝ) (hc : Real.log 2 / Real.log (3 / 2) < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (m t : ℕ) (L : List (Gate (n + m))),
        WellFormed L ∧ tCount L = t ∧ (t : ℝ) < c * n ∧
        IsInformationallyComplete n m L := by
  obtain ⟨N, hN⟩ := asymptotic_recBound_zero c hc
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨t, hnt, htc, hrec⟩ := hN n hn
  obtain ⟨L, hwf, ht, hIC⟩ := exists_ic_circuit_of_recBound_eq_zero n t hnt hrec
  exact ⟨2 * t, t, L, hwf, ht, htc, hIC⟩

/-- Infinitely many qubit counts `n >= 1` possess informationally complete `t`-doped POVMs
with `t < 2n` T gates. -/
theorem infinitely_many_counterexamples :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ ∃ (m : ℕ) (L : List (Gate (n + m))),
      WellFormed L ∧ tCount L < 2 * n ∧ IsInformationallyComplete n m L} := by
  have hlt2 : Real.log 2 / Real.log (3 / 2) < (2 : ℝ) := by
    have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog32_pos]
    have hpow : (2 : ℝ) < ((3 : ℝ) / 2) ^ (2 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by norm_num) hpow
    rw [Real.log_pow] at hlog
    simpa [mul_comm] using hlog
  obtain ⟨N, hN⟩ := asymptotic_t_count_upper_bound 2 hlt2
  apply Set.infinite_of_forall_exists_gt
  intro B
  let n := max N (B + 1)
  obtain ⟨m, t, L, hwf, ht, htc, hIC⟩ := hN n (le_max_left _ _)
  have ht_lt : t < 2 * n := by
    have : (t : ℝ) < ((2 * n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨n, ⟨by omega, m, L, hwf, by omega, hIC⟩, by omega⟩

private lemma at_budget {n t : ℕ} (hn : n ≤ t)
    (h : recBoundIter t 0 (t-n) (4^t - 3^t) = 0) :
    WellFormed (Small.witness n t) ∧ tCount (Small.witness n t) = t ∧
      IsInformationallyComplete n t (Small.witness n t) := by
  apply Small.witness_spec hn
  rw [← Nat.zero_add (t-n), recBound_eq_iter]
  exact h

/-- One fewer T gate at 109 inputs, with a single register of 199 ancillas. -/
theorem ic_109_199 : WellFormed (Small.witness 109 199) ∧ tCount (Small.witness 109 199) = 199 ∧
    IsInformationallyComplete 109 199 (Small.witness 109 199) :=
  at_budget (by decide) (by decide +kernel)

/-- A finite ratio of 1.78. -/
theorem ic_200_356 : WellFormed (Small.witness 200 356) ∧ tCount (Small.witness 200 356) = 356 ∧
    IsInformationallyComplete 200 356 (Small.witness 200 356) :=
  at_budget (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
/-- A finite ratio of 1.728. Only the integer recurrence is evaluated here. -/
theorem ic_1000_1728 : WellFormed (Small.witness 1000 1728) ∧
    tCount (Small.witness 1000 1728) = 1728 ∧
    IsInformationallyComplete 1000 1728 (Small.witness 1000 1728) :=
  at_budget (by decide) (by decide +kernel)

end TDopedIC
