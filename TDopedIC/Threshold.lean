/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Symplectic

/-!
# The exact finite and asymptotic thresholds of the averaging certificate

These converses concern the integer recurrence, not all measurement circuits.
The key point is that flooring does not spoil the factor two bound on growth
of the *fraction* covered. We use parity before estimating the rounding error.
-/

@[expose] public section
namespace TDopedIC

private lemma rounded_step (s a b : ℕ) (hs : 4 ≤ s) (ha : s ^ 2 = 4 * a) :
    2 * b ≤ 4 * a + 4 * ((b * b + (s - 2) * b) / (4 * (4 * a - 1))) := by
  have ha' : 1 ≤ a := by nlinarith
  let d := 4 * (4 * a - 1)
  let x := b * b + (s - 2) * b
  have hd : 0 < d := by unfold d; omega
  have hr : x < (x / d + 1) * d := Nat.lt_mul_div_succ x hd |>.trans_eq (mul_comm _ _)
  change 2 * b ≤ 4 * a + 4 * (x / d)
  by_contra hh
  have hb : 4 * a + 4 * (x / d) + 2 ≤ 2 * b := by omega
  have hm := Nat.mul_le_mul_right (4 * a - 1) hb
  have h1 : s - 2 + 2 = s := by omega
  have h2 : 4 * a - 1 + 1 = 4 * a := by omega
  have hsq := sq_nonneg (2 * (b : ℤ) - 8 * a + s)
  have hsq' : 16 * a * b ≤ 2 * b ^ 2 + 32 * a ^ 2 + 2 * b * s + 2 * a - 8 * a * s := by
    zify [show 8 * a * s ≤ 2 * b ^ 2 + 32 * a ^ 2 + 2 * b * s + 2 * a by
      nlinarith [show s ≤ 4 * a by nlinarith]]
    zify at ha
    nlinarith
  have hm' : (4 * a + 4 * (x / d) + 2) * (4 * a - 1) ≤ 2 * b * (4 * a - 1) := hm
  have hx : x + 2 * b = b * b + s * b := by unfold x; nlinarith
  have hd' : d + 4 = 16 * a := by unfold d; omega
  have he : 16 * a * b + 8 * a * s ≤ 2 * b ^ 2 + 32 * a ^ 2 + 2 * b * s + 2 * a := by
    have : 8 * a * s ≤ 2 * b ^ 2 + 32 * a ^ 2 + 2 * b * s + 2 * a := by
      nlinarith [show s ≤ 4 * a by nlinarith]
    omega
  nlinarith [congrArg (fun y => y * (x / d)) hd', congrArg (fun y => y * b) h2,
    congrArg (fun y => y * a) h2, congrArg (fun y => y * (x / d)) h2]

/-- After `k` cuts, the covered volume allowed by the estimate, multiplied by
`2^k`, cannot exceed the original number of good words. -/
theorem recBound_volume (t k : ℕ) (hk : k < t) :
    2 ^ k * 4 ^ (t - k) ≤ 3 ^ t + 2 ^ k * recBound t k := by
  induction k with
  | zero => simp only [recBound, pow_zero, one_mul, Nat.sub_zero]; omega
  | succ k ih =>
    specialize ih (by omega)
    have ht : t - k = t - (k + 1) + 1 := by omega
    have hs : 4 ≤ 2 ^ (t - k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ t - k)
    have ha : (2 ^ (t - k)) ^ 2 = 4 * 4 ^ (t - (k + 1)) := by
      rw [← pow_mul, mul_comm (t - k), pow_mul, ht, pow_succ, mul_comm]; rfl
    have hp : 4 ^ (t - k) = 4 * 4 ^ (t - (k + 1)) := by rw [ht, pow_succ, mul_comm]
    have h := rounded_step _ _ (recBound t k) hs ha
    rw [← hp] at h
    have h' : 2 * recBound t k ≤ 4 ^ (t - k) + 4 * recBound t (k + 1) := h
    rw [hp] at h' ih
    rw [pow_succ]
    linarith [Nat.mul_le_mul_left (2 ^ k) h']

/-- An exact integer necessary condition for this particular certificate. -/
theorem recBound_capacity {n t : ℕ} (hn : 0 < n) (h : n ≤ t)
    (hz : recBound t (t - n) = 0) : 2 ^ (t + n) ≤ 3 ^ t := by
  have hv := recBound_volume t (t - n) (by omega)
  rw [hz, mul_zero, add_zero, show t - (t - n) = n by omega] at hv
  rw [show t + n = t - n + 2 * n by omega, pow_add, pow_mul]
  exact hv

/-- Matching converse to `asymptotic_recBound_zero`, with no asymptotic slack. -/
theorem recBound_rate {n t : ℕ} (hn : 0 < n) (h : n ≤ t)
    (hz : recBound t (t - n) = 0) :
    Real.log 2 / Real.log (3 / 2) * n ≤ (t : ℝ) := by
  have hc : (2 : ℝ) ^ (t + n) ≤ 3 ^ t := by exact_mod_cast recBound_capacity hn h hz
  have hl := Real.log_le_log (by positivity) hc
  rw [Real.log_pow, Real.log_pow, Nat.cast_add] at hl
  have hp : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, div_le_iff₀ hp, Real.log_div (by norm_num) (by norm_num)]
  linarith

/-- The open ray of achievable strict linear budgets for the recursion. -/
theorem recBound_budget_iff (c : ℝ) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t : ℕ, n ≤ t ∧ (t : ℝ) < c * n ∧ recBound t (t - n) = 0) ↔
    Real.log 2 / Real.log (3 / 2) < c := by
  refine ⟨?_, asymptotic_recBound_zero c⟩
  rintro ⟨N, hN⟩
  obtain ⟨t, ht, hct, hz⟩ := hN (N + 1) (by omega)
  exact lt_of_mul_lt_mul_right ((recBound_rate (by omega) ht hz).trans_lt hct) (by positivity)

end TDopedIC
