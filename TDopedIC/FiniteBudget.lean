/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Rate

/-! # Explicit logarithmic overhead above the universal lower bound -/

@[expose] public section
namespace TDopedIC

/-- An integer sufficient test with a logarithmic reserve above capacity. -/
theorem achievable_of_reserve {n t : ℕ} (ht : 40 ≤ t)
    (h : 2 ^ (t+n+Nat.log 2 (2*t)+9) ≤ 3 ^ t) : Achievable n t := by
  let L := Nat.log 2 (4^t / 3^t)
  have hp : 0 < 3 ^ t := by positivity
  have hq : 0 < 4^t / 3^t := (Nat.div_pos (Nat.pow_le_pow_left (by decide) _) hp)
  have hL : 2^L * 3^t ≤ 4^t := (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 2 hq.ne')
  have hc : 2^(L + (t+n+Nat.log 2 (2*t)+9)) ≤ 2^(2*t) := by
    rw [pow_add, pow_mul]
    exact (Nat.mul_le_mul_left _ h).trans hL
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc
  obtain ⟨_, hz⟩ := recBound_vanish_explicit t ht
  apply HasCover.achievable
  apply cover_of_recBound_eq_zero n t (by omega)
  exact recBound_eq_zero_of_le _ _ _ hz (by unfold L at he; omega)

/-- For every `n ≥ 40`, the sharp linear lower bound misses the true cost
by at most an explicit logarithmic term and the rounding of one gate. -/
theorem minimumT_sandwich (n : ℕ) (hn : 40 ≤ n) :
    Real.log 2 / Real.log (3/2) * n ≤ (minimumT n : ℝ) ∧
    minimumT n ≤ ⌈Real.log 2 / Real.log (3/2) * (n + (Nat.log 2 (4*n) : ℝ) + 9)⌉₊ := by
  refine ⟨(minimumT_achievable n).rate, ?_⟩
  let t := ⌈Real.log 2 / Real.log (3/2) * (n + (Nat.log 2 (4*n) : ℝ) + 9)⌉₊
  change minimumT n ≤ t
  by_cases ht : 2*n ≤ t
  · exact (minimumT_le_two n).trans ht
  have hc : Real.log 2 / Real.log (3/2) * (n + (Nat.log 2 (4*n) : ℝ) + 9) ≤ (t : ℝ) :=
    Nat.le_ceil _
  have hp : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hr : 1 ≤ Real.log 2 / Real.log (3/2) := by
    rw [le_div_iff₀ hp, one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hnt : n ≤ t := by
    have h1 := mul_le_mul_of_nonneg_right hr
      (by positivity : 0 ≤ (n : ℝ) + (Nat.log 2 (4*n) : ℝ) + 9)
    have : (n : ℝ) ≤ (t : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) (Nat.log 2 (4*n)))]
    exact_mod_cast this
  apply exact_t_count.mp
  apply achievable_of_reserve (by omega)
  have hl : (Nat.log 2 (2*t) : ℝ) ≤ (Nat.log 2 (4*n) : ℝ) := by
    exact_mod_cast Nat.log_mono_right (b := 2) (show 2*t ≤ 4*n by omega)
  have hw : (2 : ℝ) ^ (t+n+Nat.log 2 (2*t)+9) ≤ 3 ^ t := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [div_mul_eq_mul_div, div_le_iff₀ hp, Real.log_div (by norm_num) (by norm_num)] at hc
    push_cast
    linarith [mul_le_mul_of_nonneg_left hl (Real.log_pos (by norm_num : (1:ℝ) < 2)).le]
  exact_mod_cast hw

end TDopedIC
