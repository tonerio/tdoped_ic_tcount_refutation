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

public import TDopedIC.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

/-!
# Symplectic averaging, S-gate normal form, and asymptotic threshold

Parts 1-3 of the refutation:
1. Symplectic averaging over `F_2^{2t}` yields an isotropic subspace of dimension `d`
   whose orthogonal complement is covered by `{I, X, Y}^t` up to at most `recBound t d`
   uncovered cosets.
2. Single-qubit `S`-gate normal form ensures injectivity of the `Z`-projection `piZ`.
3. Matrix extraction produces `U : Matrix (Fin n) (Fin t) (ZMod 2)` and symmetric
   `M : Matrix (Fin t) (Fin t) (ZMod 2)` satisfying the binary covering property
   whenever `recBound t (t - n) = 0`.
4. Asymptotic analysis of `recBound` establishes the sharp threshold
   `1 / log_2(3/2) = Real.log 2 / Real.log (3 / 2)`.
-/

@[expose] public section

namespace TDopedIC

open scoped BigOperators Matrix

abbrev Vec (t : ℕ) := (Fin t → ZMod 2) × (Fin t → ZMod 2)

def symp {t : ℕ} (a b : Vec t) : ZMod 2 :=
  ∑ i : Fin t, (a.1 i * b.2 i + a.2 i * b.1 i)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma symp_self {t : ℕ} (a : Vec t) : symp a a = 0 := by
  unfold symp
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm (a.2 i) (a.1 i)]
  exact zmod2_add_self _

lemma symp_comm {t : ℕ} (a b : Vec t) : symp a b = symp b a := by
  unfold symp
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma symp_add_left {t : ℕ} (a b c : Vec t) : symp (a + b) c = symp a c + symp b c := by
  unfold symp
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

lemma symp_add_right {t : ℕ} (a b c : Vec t) : symp a (b + c) = symp a b + symp a c := by
  rw [symp_comm, symp_add_left, symp_comm b, symp_comm c]

lemma symp_smul_left {t : ℕ} (r : ZMod 2) (a b : Vec t) : symp (r • a) b = r * symp a b := by
  unfold symp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

lemma symp_smul_right {t : ℕ} (r : ZMod 2) (a b : Vec t) : symp a (r • b) = r * symp a b := by
  rw [symp_comm, symp_smul_left, symp_comm]

lemma symp_zero_left {t : ℕ} (b : Vec t) : symp 0 b = 0 := by
  simp [symp]

lemma symp_zero_right {t : ℕ} (a : Vec t) : symp a 0 = 0 := by
  simp [symp]

lemma symp_nondeg_univ {t : ℕ} (x : Vec t) (h : ∀ y : Vec t, symp x y = 0) : x = 0 := by
  ext i
  · have h1 := h (0, Pi.single i 1)
    simp only [symp, Pi.zero_apply, mul_zero, add_zero] at h1
    have h2 : ∑ j : Fin t, x.1 j * Pi.single (M := fun _ => ZMod 2) i 1 j = x.1 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2] at h1
    exact h1
  · have h1 := h (Pi.single i 1, 0)
    simp only [symp, Pi.zero_apply, mul_zero, zero_add] at h1
    have h2 : ∑ j : Fin t, x.2 j * Pi.single (M := fun _ => ZMod 2) i 1 j = x.2 i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [h2] at h1
    exact h1

def IsGood {t : ℕ} (v : Vec t) : Prop :=
  ∀ i : Fin t, v.2 i = 1 → v.1 i = 1

instance {t : ℕ} (v : Vec t) : Decidable (IsGood v) := by
  unfold IsGood
  infer_instance

lemma card_vec (t : ℕ) : Fintype.card (Vec t) = 4 ^ t := by
  simp only [Vec, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : (2 : ℕ) ^ t * 2 ^ t = 4 ^ t := by
    rw [← mul_pow]; norm_num
  exact h4

lemma card_good (t : ℕ) : (Finset.univ.filter (IsGood (t := t))).card = 3 ^ t := by
  let S1 := {p : ZMod 2 × ZMod 2 // p.2 = 1 → p.1 = 1}
  have hS1 : Fintype.card S1 = 3 := by decide
  let e : {v : Vec t // IsGood v} ≃ (Fin t → S1) :=
    { toFun := fun v i => ⟨(v.1.1 i, v.1.2 i), v.2 i⟩
      invFun := fun f => ⟨(fun i => (f i).1.1, fun i => (f i).1.2), fun i => (f i).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simp [hS1]

lemma card_bad (t : ℕ) : (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card = 4 ^ t - 3 ^ t := by
  have hsum : (Finset.univ.filter (IsGood (t := t))).card +
      (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card = Fintype.card (Vec t) := by
    calc (Finset.univ.filter (IsGood (t := t))).card +
          (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card
        = ∑ v : Vec t, ((if IsGood v then 1 else 0) + (if ¬ IsGood v then 1 else 0)) := by
          simp only [Finset.card_filter, ← Finset.sum_add_distrib]
      _ = ∑ _v : Vec t, 1 := Finset.sum_congr rfl (fun v _ => by by_cases hv : IsGood v <;> simp [hv])
      _ = Fintype.card (Vec t) := by simp
  rw [card_good, card_vec] at hsum
  omega

def zSign (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma zSign_zero : zSign 0 = 1 := rfl
lemma zSign_one : zSign 1 = -1 := rfl

lemma zSign_add (a b : ZMod 2) : zSign (a + b) = zSign a * zSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

lemma two_mul_ite_eq_zero (a : ZMod 2) :
    (2 : ℤ) * (if a = 0 then 1 else 0) = 1 + zSign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

lemma int_cauchy_schwarz {α : Type*} (S : Finset α) (f : α → ℤ) :
    (∑ u ∈ S, f u) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ u ∈ S, ∑ v ∈ S, (f u - f v) ^ 2 =
      2 * ((S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2) - 2 * (∑ u ∈ S, f u) ^ 2 := by
    have h1 : ∀ u v : α, (f u - f v) ^ 2 = (f u) ^ 2 - 2 * (f u * f v) + (f v) ^ 2 := by
      intro u v; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ u ∈ S, ∑ v ∈ S, 2 * (f u * f v) = 2 * (∑ u ∈ S, f u) ^ 2 := by
      rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hfirst : ∑ u ∈ S, (S.card : ℤ) * (f u) ^ 2 = (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hcross, hfirst]
    ring
  linarith

section ClassicalSymp

open scoped Classical

lemma sum_zSign_symp {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0) (x : H) :
    ∑ z : H, zSign (symp z.1 x.1) = if x = 0 then (Fintype.card H : ℤ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [symp_zero_right, zSign_zero]
  · have hne : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
    have hex : ∃ z0 ∈ H, symp z0 x.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (hnd x.1 x.2 (fun y hy => by rw [symp_comm]; exact hall y hy))
    rcases hex with ⟨z0, hz0H, hz0ne⟩
    have hz01 : symp z0 x.1 = 1 :=
      (zmod2_eq_zero_or_one (symp z0 x.1)).resolve_left hz0ne
    let z0' : H := ⟨z0, hz0H⟩
    have hshift : ∑ z : H, zSign (symp z.1 x.1) = ∑ z : H, zSign (symp (z + z0').1 x.1) := by
      exact (Equiv.sum_comp (Equiv.addRight z0') (fun z : H => zSign (symp z.1 x.1))).symm
    have hneg : ∑ z : H, zSign (symp (z + z0').1 x.1) = - ∑ z : H, zSign (symp z.1 x.1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      change zSign (symp (z.1 + z0) x.1) = -zSign (symp z.1 x.1)
      rw [symp_add_left, zSign_add, hz01, zSign_one]
      ring
    linarith

lemma quad_symp_bound {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hcard : Fintype.card H = 4 ^ m) (S : Finset H) :
    ∑ u ∈ S, ∑ w ∈ S, zSign (symp u.1 w.1) ≤ (2 ^ m : ℤ) * (S.card : ℤ) := by
  let f : H → ℤ := fun z => ∑ w ∈ S, zSign (symp z.1 w.1)
  let Q : ℤ := ∑ u ∈ S, f u
  have hQ_sq : Q ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 :=
    int_cauchy_schwarz S f
  have hsum_le : ∑ u ∈ S, (f u) ^ 2 ≤ ∑ z : H, (f z) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    intro _ _ _; positivity
  have hparseval : ∑ z : H, (f z) ^ 2 = (Fintype.card H : ℤ) * (S.card : ℤ) := by
    calc ∑ z : H, (f z) ^ 2
        = ∑ z : H, ∑ w1 ∈ S, ∑ w2 ∈ S, zSign (symp z.1 (w1 + w2).1) := by
          apply Finset.sum_congr rfl
          intro z _
          simp only [f, pow_two, Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w1 _
          apply Finset.sum_congr rfl
          intro w2 _
          rw [← zSign_add, ← symp_add_right, add_comm w2.1 w1.1]
          rfl
      _ = ∑ w1 ∈ S, ∑ w2 ∈ S, ∑ z : H, zSign (symp z.1 (w1 + w2).1) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro w1 _
          rw [Finset.sum_comm]
      _ = ∑ w1 ∈ S, ∑ w2 ∈ S, (if w1 + w2 = 0 then (Fintype.card H : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro w1 _
          apply Finset.sum_congr rfl
          intro w2 _
          exact sum_zSign_symp H hnd (w1 + w2)
      _ = ∑ w1 ∈ S, (Fintype.card H : ℤ) := by
          apply Finset.sum_congr rfl
          intro w1 hw1
          have huniq : ∀ w2 : H, w1 + w2 = 0 ↔ w2 = w1 := by
            intro w2
            have h1 : w1 + w1 = 0 := by
              apply Subtype.ext
              ext i
              · exact zmod2_add_self (w1.1.1 i)
              · exact zmod2_add_self (w1.1.2 i)
            constructor
            · intro h
              have : w1 + w2 = w1 + w1 := by rw [h, h1]
              exact add_left_cancel this
            · intro h
              rw [h]; exact h1
          simp only [huniq]
          rw [Finset.sum_ite_eq' S w1]
          simp [hw1]
      _ = (Fintype.card H : ℤ) * (S.card : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hQ_sq2 : Q ^ 2 ≤ ((2 ^ m : ℤ) * (S.card : ℤ)) ^ 2 := by
    have h4m : (Fintype.card H : ℤ) = (2 ^ m : ℤ) ^ 2 := by
      rw [hcard]; push_cast; rw [show (4 : ℤ) ^ m = ((2 : ℤ) ^ 2) ^ m by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
    have hS0 : (0 : ℤ) ≤ S.card := Nat.cast_nonneg _
    calc Q ^ 2
        ≤ (S.card : ℤ) * ∑ u ∈ S, (f u) ^ 2 := hQ_sq
      _ ≤ (S.card : ℤ) * ∑ z : H, (f z) ^ 2 := mul_le_mul_of_nonneg_left hsum_le hS0
      _ = (S.card : ℤ) * ((Fintype.card H : ℤ) * (S.card : ℤ)) := by rw [hparseval]
      _ = ((2 ^ m : ℤ) * (S.card : ℤ)) ^ 2 := by rw [h4m]; ring
  have hnonneg : (0 : ℤ) ≤ (2 ^ m : ℤ) * (S.card : ℤ) := by positivity
  nlinarith

/-- Explicit symplectic orthogonal complement of a hyperbolic pair `(v, w)` inside `H`. -/
def sympSub {t : ℕ} (H : Submodule (ZMod 2) (Vec t)) (v w : Vec t) :
    Submodule (ZMod 2) (Vec t) where
  carrier := {u | u ∈ H ∧ symp u v = 0 ∧ symp u w = 0}
  add_mem' := by
    rintro a b ⟨haH, hav, haw⟩ ⟨hbH, hbv, hbw⟩
    exact ⟨H.add_mem haH hbH, by rw [symp_add_left, hav, hbv, add_zero],
           by rw [symp_add_left, haw, hbw, add_zero]⟩
  zero_mem' := ⟨H.zero_mem, symp_zero_left v, symp_zero_left w⟩
  smul_mem' := by
    rintro r a ⟨haH, hav, haw⟩
    exact ⟨H.smul_mem r haH, by rw [symp_smul_left, hav, mul_zero],
           by rw [symp_smul_left, haw, mul_zero]⟩

lemma sympSub_card_and_nondeg {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card H = 4 ^ m)
    (v w : H) (hvw : symp v.1 w.1 = 1) :
    let H' := sympSub H v.1 w.1
    Fintype.card H' = 4 ^ (m - 1) ∧
    (∀ x ∈ H', (∀ y ∈ H', symp x y = 0) → x = 0) ∧
    (∀ u ∈ H, symp u v.1 = 0 → ∃ u' ∈ H', ∃ a : ZMod 2, u = u' + a • v.1) := by
  intro H'
  have hwv : symp w.1 v.1 = 1 := by rw [symp_comm]; exact hvw
  let toH' : H → H' := fun u =>
    ⟨u.1 + symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1, by
      refine ⟨H.add_mem (H.add_mem u.2 (H.smul_mem _ v.2)) (H.smul_mem _ w.2), ?_, ?_⟩
      · rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
            symp_self, hwv, mul_zero, add_zero, mul_one]
        exact zmod2_add_self _
      · rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
            symp_self, hvw, mul_zero, add_zero, mul_one]
        exact zmod2_add_self _⟩
  let e : H ≃ H' × (ZMod 2 × ZMod 2) :=
    { toFun := fun u => (toH' u, (symp u.1 w.1, symp u.1 v.1))
      invFun := fun p => ⟨p.1.1 + p.2.1 • v.1 + p.2.2 • w.1,
        H.add_mem (H.add_mem p.1.2.1 (H.smul_mem _ v.2)) (H.smul_mem _ w.2)⟩
      left_inv := fun u => by
        apply Subtype.ext
        change u.1 + symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1 +
          symp u.1 w.1 • v.1 + symp u.1 v.1 • w.1 = u.1
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · have h1 := zmod2_add_self (symp u.1 w.1 * v.1.1 i)
          have h2 := zmod2_add_self (symp u.1 v.1 * w.1.1 i)
          calc u.1.1 i + symp u.1 w.1 * v.1.1 i + symp u.1 v.1 * w.1.1 i +
              symp u.1 w.1 * v.1.1 i + symp u.1 v.1 * w.1.1 i
              = u.1.1 i + (symp u.1 w.1 * v.1.1 i + symp u.1 w.1 * v.1.1 i) +
                (symp u.1 v.1 * w.1.1 i + symp u.1 v.1 * w.1.1 i) := by ring
            _ = u.1.1 i := by rw [h1, h2, add_zero, add_zero]
        · have h1 := zmod2_add_self (symp u.1 w.1 * v.1.2 i)
          have h2 := zmod2_add_self (symp u.1 v.1 * w.1.2 i)
          calc u.1.2 i + symp u.1 w.1 * v.1.2 i + symp u.1 v.1 * w.1.2 i +
              symp u.1 w.1 * v.1.2 i + symp u.1 v.1 * w.1.2 i
              = u.1.2 i + (symp u.1 w.1 * v.1.2 i + symp u.1 w.1 * v.1.2 i) +
                (symp u.1 v.1 * w.1.2 i + symp u.1 v.1 * w.1.2 i) := by ring
            _ = u.1.2 i := by rw [h1, h2, add_zero, add_zero]
      right_inv := fun ⟨⟨u', hu'H, hu'v, hu'w⟩, a, b⟩ => by
        have hsw : symp (u' + a • v.1 + b • w.1) w.1 = a := by
          rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
              hu'w, hvw, symp_self, mul_one, mul_zero, zero_add, add_zero]
        have hsv : symp (u' + a • v.1 + b • w.1) v.1 = b := by
          rw [symp_add_left, symp_add_left, symp_smul_left, symp_smul_left,
              hu'v, hwv, symp_self, mul_one, mul_zero, zero_add, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change u' + a • v.1 + b • w.1 +
            symp (u' + a • v.1 + b • w.1) w.1 • v.1 +
            symp (u' + a • v.1 + b • w.1) v.1 • w.1 = u'
          rw [hsw, hsv]
          ext i <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          · have h1 := zmod2_add_self (a * v.1.1 i)
            have h2 := zmod2_add_self (b * w.1.1 i)
            calc u'.1 i + a * v.1.1 i + b * w.1.1 i + a * v.1.1 i + b * w.1.1 i
                = u'.1 i + (a * v.1.1 i + a * v.1.1 i) + (b * w.1.1 i + b * w.1.1 i) := by ring
              _ = u'.1 i := by rw [h1, h2, add_zero, add_zero]
          · have h1 := zmod2_add_self (a * v.1.2 i)
            have h2 := zmod2_add_self (b * w.1.2 i)
            calc u'.2 i + a * v.1.2 i + b * w.1.2 i + a * v.1.2 i + b * w.1.2 i
                = u'.2 i + (a * v.1.2 i + a * v.1.2 i) + (b * w.1.2 i + b * w.1.2 i) := by ring
              _ = u'.2 i := by rw [h1, h2, add_zero, add_zero]
        · exact Prod.ext hsw hsv }
  refine ⟨?_, ?_, ?_⟩
  · have hc := Fintype.card_congr e
    rw [hcard, Fintype.card_prod, Fintype.card_prod, ZMod.card] at hc
    have h4 : 4 ^ m = 4 ^ (m - 1) * 4 := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    omega
  · intro x hxH' hxo
    apply hnd x hxH'.1
    intro y hyH
    have hy_eq : y = (toH' ⟨y, hyH⟩).1 + symp y w.1 • v.1 + symp y v.1 • w.1 := by
      have := e.left_inv ⟨y, hyH⟩
      exact (congrArg Subtype.val this).symm
    rw [hy_eq, symp_add_right, symp_add_right, symp_smul_right, symp_smul_right,
        hxo _ (toH' ⟨y, hyH⟩).2, hxH'.2.1, hxH'.2.2]
    simp
  · intro u huH huv
    refine ⟨(toH' ⟨u, huH⟩).1, (toH' ⟨u, huH⟩).2, symp u w.1, ?_⟩
    have hu_eq : u = (toH' ⟨u, huH⟩).1 + symp u w.1 • v.1 + symp u v.1 • w.1 := by
      have := e.left_inv ⟨u, huH⟩
      exact (congrArg Subtype.val this).symm
    rw [huv, zero_smul, add_zero] at hu_eq
    exact hu_eq

lemma symp_averaging_step {t : ℕ} (H : Submodule (ZMod 2) (Vec t))
    (hnd : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0)
    (m : ℕ) (hm : 1 ≤ m) (hcard : Fintype.card H = 4 ^ m) (S : Finset H) :
    ∃ v : H, v ≠ 0 ∧ ∃ w : H, symp v.1 w.1 = 1 ∧
      let H' := sympSub H v.1 w.1
      let S' : Finset H' := Finset.univ.filter (fun u =>
        (⟨u.1, u.2.1⟩ : H) ∈ S ∧ (⟨u.1 + v.1, H.add_mem u.2.1 v.2⟩ : H) ∈ S)
      4 * (4 ^ m - 1) * S'.card ≤ S.card * S.card + (2 ^ m - 2) * S.card := by
  let T : H → Finset H := fun v => S.filter (fun u => u + v ∈ S ∧ symp u.1 v.1 = 0)
  have hsum_all : (2 : ℤ) * ∑ v : H, ((T v).card : ℤ) =
      (S.card : ℤ) ^ 2 + ∑ u ∈ S, ∑ w ∈ S, zSign (symp u.1 w.1) := by
    have h1 : ∑ v : H, ((T v).card : ℤ) =
        ∑ u ∈ S, ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
      calc ∑ v : H, ((T v).card : ℤ)
          = ∑ v : H, ∑ u ∈ S, (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro v _
            rw [Finset.card_filter]; push_cast; rfl
        _ = ∑ u ∈ S, ∑ v : H, (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ u ∈ S, ∑ w : H, (if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            have hcomp := Equiv.sum_comp (Equiv.addLeft u) (fun w : H =>
              if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0)
            rw [← hcomp]
            apply Finset.sum_congr rfl
            intro v _
            have huv : u + (u + v) = v := by
              apply Subtype.ext
              ext i
              · change u.1.1 i + (u.1.1 i + v.1.1 i) = v.1.1 i
                rw [← add_assoc, zmod2_add_self, zero_add]
              · change u.1.2 i + (u.1.2 i + v.1.2 i) = v.1.2 i
                rw [← add_assoc, zmod2_add_self, zero_add]
            change (if u + v ∈ S ∧ symp u.1 v.1 = 0 then (1 : ℤ) else 0) =
              if u + v ∈ S ∧ symp u.1 (u + (u + v)).1 = 0 then 1 else 0
            rw [huv]
        _ = ∑ u ∈ S, ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
            apply Finset.sum_congr rfl
            intro u _
            have hfilt : Finset.univ.filter (fun w : H => w ∈ S) = S := by
              ext w; simp
            calc ∑ w : H, (if w ∈ S ∧ symp u.1 (u + w).1 = 0 then (1 : ℤ) else 0)
                = ∑ w : H, (if w ∈ S then (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) else 0) := by
                  apply Finset.sum_congr rfl
                  intro w _
                  have hsw : symp u.1 (u + w).1 = symp u.1 w.1 := by
                    change symp u.1 (u.1 + w.1) = symp u.1 w.1
                    rw [symp_add_right, symp_self, zero_add]
                  rw [hsw]
                  split_ifs <;> simp_all
              _ = ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) := by
                  rw [← Finset.sum_filter, hfilt]
    rw [h1, Finset.mul_sum]
    have h2 : ∑ u ∈ S, (2 : ℤ) * ∑ w ∈ S, (if symp u.1 w.1 = 0 then (1 : ℤ) else 0) =
        ∑ u ∈ S, ∑ w ∈ S, (1 + zSign (symp u.1 w.1)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      exact two_mul_ite_eq_zero _
    rw [h2]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  have hT0 : (T 0).card = S.card := by
    have : T 0 = S := by
      ext u; simp [T, symp_zero_right]
    rw [this]
  have hsum_ne0 : (2 : ℤ) * ∑ v ∈ (Finset.univ.erase (0 : H)), ((T v).card : ℤ) ≤
      (S.card : ℤ) ^ 2 + ((2 ^ m : ℤ) - 2) * (S.card : ℤ) := by
    have hsplit : ∑ v : H, ((T v).card : ℤ) =
        ((T 0).card : ℤ) + ∑ v ∈ Finset.univ.erase (0 : H), ((T v).card : ℤ) :=
      (Finset.add_sum_erase Finset.univ (fun v : H => ((T v).card : ℤ)) (Finset.mem_univ 0)).symm
    have hQ := quad_symp_bound H hnd m hcard S
    linarith [hsum_all, hsplit, hT0, hQ]
  have hcard_ne0 : (Finset.univ.erase (0 : H)).card = 4 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
  have h4m_gt1 : 1 < 4 ^ m := by
    calc 1 < 4 ^ 1 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hne : (Finset.univ.erase (0 : H)).Nonempty := by
    rw [← Finset.card_pos, hcard_ne0]; omega
  obtain ⟨v, hv_mem, hv_min⟩ :=
    Finset.exists_min_image (Finset.univ.erase (0 : H)) (fun v : H => (T v).card) hne
  have hv_ne : v ≠ 0 := Finset.ne_of_mem_erase hv_mem
  have hv_bound : (2 : ℤ) * ((4 ^ m - 1 : ℕ) : ℤ) * ((T v).card : ℤ) ≤
      (S.card : ℤ) ^ 2 + ((2 ^ m : ℤ) - 2) * (S.card : ℤ) := by
    have hle : ((Finset.univ.erase (0 : H)).card : ℤ) * ((T v).card : ℤ) ≤
        ∑ x ∈ Finset.univ.erase (0 : H), ((T x).card : ℤ) := by
      calc ((Finset.univ.erase (0 : H)).card : ℤ) * ((T v).card : ℤ)
          = ∑ _x ∈ Finset.univ.erase (0 : H), ((T v).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Finset.univ.erase (0 : H), ((T x).card : ℤ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact_mod_cast hv_min x hx
    rw [hcard_ne0] at hle
    linarith
  have hex_w : ∃ w : H, symp v.1 w.1 = 1 := by
    by_contra hall
    push Not at hall
    have hv0 : v.1 = 0 := hnd v.1 v.2 (fun y hy =>
      (zmod2_eq_zero_or_one (symp v.1 y)).resolve_right (hall ⟨y, hy⟩))
    exact hv_ne (Subtype.ext hv0)
  rcases hex_w with ⟨w, hvw⟩
  refine ⟨v, hv_ne, w, hvw, ?_⟩
  intro H' S'
  have hTv_card : (T v).card = 2 * S'.card := by
    let toTv : {p : H' // p ∈ S'} × ZMod 2 → {u : H // u ∈ T v} := fun ⟨⟨u', hu'S'⟩, a⟩ =>
      ⟨⟨u'.1 + a • v.1, H.add_mem u'.2.1 (H.smul_mem a v.2)⟩, by
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hu'S'
        simp only [T, Finset.mem_filter]
        refine ⟨?_, ?_, ?_⟩
        · rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simpa using hu'S'.1
          · simpa using hu'S'.2
        · rcases zmod2_eq_zero_or_one a with rfl | rfl
          · convert hu'S'.2 using 1
            apply Subtype.ext
            simp
          · have h2v : u'.1 + (1 : ZMod 2) • v.1 + v.1 = u'.1 := by
              ext i
              · change u'.1.1 i + (1 : ZMod 2) * v.1.1 i + v.1.1 i = u'.1.1 i
                rw [one_mul, add_assoc, zmod2_add_self, add_zero]
              · change u'.1.2 i + (1 : ZMod 2) * v.1.2 i + v.1.2 i = u'.1.2 i
                rw [one_mul, add_assoc, zmod2_add_self, add_zero]
            have hsubeq : (⟨u'.1 + (1 : ZMod 2) • v.1, H.add_mem u'.2.1 (H.smul_mem 1 v.2)⟩ : H) + v =
                ⟨u'.1, u'.2.1⟩ := Subtype.ext h2v
            rw [hsubeq]
            exact hu'S'.1
        · rw [symp_add_left, symp_smul_left, u'.2.2.1, symp_self, mul_zero, add_zero]⟩
    have hbij : Function.Bijective toTv := by
      have hsub := sympSub_card_and_nondeg H hnd m hm hcard v w hvw
      constructor
      · rintro ⟨⟨u1, hu1⟩, a1⟩ ⟨⟨u2, hu2⟩, a2⟩ heq
        have hval : u1.1 + a1 • v.1 = u2.1 + a2 • v.1 := congrArg (fun z => z.1.1) heq
        have ha : a1 = a2 := by
          have hw1 : symp (u1.1 + a1 • v.1) w.1 = a1 := by
            rw [symp_add_left, symp_smul_left, u1.2.2.2, hvw, zero_add, mul_one]
          have hw2 : symp (u2.1 + a2 • v.1) w.1 = a2 := by
            rw [symp_add_left, symp_smul_left, u2.2.2.2, hvw, zero_add, mul_one]
          rw [← hw1, hval, hw2]
        subst ha
        have hu : u1 = u2 := Subtype.ext (add_right_cancel hval)
        subst hu
        rfl
      · rintro ⟨u, huTv⟩
        simp only [T, Finset.mem_filter] at huTv
        obtain ⟨u', hu'H', a, hu_eq⟩ := hsub.2.2 u.1 u.2 huTv.2.2
        have hu'S' : (⟨u', hu'H'⟩ : H') ∈ S' := by
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simp only [zero_smul, add_zero] at hu_eq
            have h1 : (⟨u', hu'H'.1⟩ : H) = u := Subtype.ext hu_eq.symm
            have h2 : (⟨u' + v.1, H.add_mem hu'H'.1 v.2⟩ : H) = u + v := by
              apply Subtype.ext; change u' + v.1 = u.1 + v.1; rw [hu_eq]
            rw [h1, h2]; exact ⟨huTv.1, huTv.2.1⟩
          · simp only [one_smul] at hu_eq
            have h1 : (⟨u' + v.1, H.add_mem hu'H'.1 v.2⟩ : H) = u := Subtype.ext hu_eq.symm
            have h2v : u.1 + v.1 = u' := by
              rw [hu_eq]
              ext i
              · change u'.1 i + v.1.1 i + v.1.1 i = u'.1 i
                rw [add_assoc, zmod2_add_self, add_zero]
              · change u'.2 i + v.1.2 i + v.1.2 i = u'.2 i
                rw [add_assoc, zmod2_add_self, add_zero]
            have h2 : (⟨u', hu'H'.1⟩ : H) = u + v := Subtype.ext h2v.symm
            rw [h1, h2]; exact ⟨huTv.2.1, huTv.1⟩
        refine ⟨⟨⟨⟨u', hu'H'⟩, hu'S'⟩, a⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        exact hu_eq.symm
    have hc := Fintype.card_of_bijective hbij
    simp only [Fintype.card_prod, Fintype.card_coe, ZMod.card] at hc
    omega
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hbound_int : ((4 * (4 ^ m - 1) * S'.card : ℕ) : ℤ) ≤
      ((S.card * S.card + (2 ^ m - 2) * S.card : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub h2m]
    have hTv_z : ((T v).card : ℤ) = 2 * (S'.card : ℤ) := by exact_mod_cast hTv_card
    nlinarith [hv_bound, hTv_z]
  exact_mod_cast hbound_int

lemma exists_covering_isotropic (t d : ℕ) (hd : d ≤ t) :
    ∃ (L H : Submodule (ZMod 2) (Vec t)),
      Module.finrank (ZMod 2) L = d ∧
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
      Fintype.card H = 4 ^ (t - d) ∧
      (∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0) ∧
      (∀ x ∈ L, ∀ y ∈ H, symp x y = 0) ∧
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, ∃ h ∈ H, z = l + h) ∧
      (Finset.univ.filter (fun u : H => ∀ l ∈ L, ¬ IsGood (u.1 + l))).card ≤ recBound t d := by
  induction d with
  | zero =>
    refine ⟨⊥, ⊤, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; rw [Submodule.mem_bot] at hx; subst hx; intro y _; exact symp_zero_left y
    · rw [Nat.sub_zero, Fintype.card_congr (Submodule.topEquiv (R := ZMod 2) (M := Vec t)).toEquiv,
          card_vec]
    · intro x _ h; exact symp_nondeg_univ x (fun y => h y Submodule.mem_top)
    · intro x hx; rw [Submodule.mem_bot] at hx; subst hx; intro y _; exact symp_zero_left y
    · intro z _; exact ⟨0, Submodule.zero_mem _, z, Submodule.mem_top, (zero_add z).symm⟩
    · have hcard_filt :
          (Finset.univ.filter (fun u : (⊤ : Submodule (ZMod 2) (Vec t)) =>
            ∀ l ∈ (⊥ : Submodule (ZMod 2) (Vec t)), ¬ IsGood (u.1 + l))).card =
          (Finset.univ.filter (fun v : Vec t => ¬ IsGood v)).card := by
        apply Finset.card_bij (fun (u : (⊤ : Submodule (ZMod 2) (Vec t))) _ => u.1)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have := hu 0 (Submodule.zero_mem _)
          simpa using this
        · intro u1 _ u2 _ h; exact Subtype.ext h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨⟨v, Submodule.mem_top⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro l hl; rw [Submodule.mem_bot] at hl; subst hl; simpa using hv
      rw [hcard_filt, card_bad]
      rfl
  | succ k ih =>
    obtain ⟨L, H, hLrank, hLiso, hHcard, hHnd, hLH, hdecomp, hSbound⟩ := ih (Nat.le_of_succ_le hd)
    have hm : 1 ≤ t - k := by omega
    let S : Finset H := Finset.univ.filter (fun u : H => ∀ l ∈ L, ¬ IsGood (u.1 + l))
    obtain ⟨v, hv_ne, w, hvw, hstep⟩ := symp_averaging_step H hHnd (t - k) hm hHcard S
    let L' : Submodule (ZMod 2) (Vec t) := L ⊔ Submodule.span (ZMod 2) {v.1}
    let H' : Submodule (ZMod 2) (Vec t) := sympSub H v.1 w.1
    have hsub := sympSub_card_and_nondeg H hHnd (t - k) hm hHcard v w hvw
    have hv_not_L : v.1 ∉ L := by
      intro hvL
      have := hLH v.1 hvL w.1 w.2
      rw [hvw] at this
      exact one_ne_zero this
    have hL'_mem : ∀ x, x ∈ L' ↔ ∃ l ∈ L, ∃ a : ZMod 2, x = l + a • v.1 := by
      intro x
      simp only [L', Submodule.mem_sup, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨l, hl, _, ⟨a, rfl⟩, rfl⟩; exact ⟨l, hl, a, rfl⟩
      · rintro ⟨l, hl, a, rfl⟩; exact ⟨l, hl, a • v.1, ⟨a, rfl⟩, rfl⟩
    have hL'_rank : Module.finrank (ZMod 2) L' = k + 1 := by
      have hdisj : Disjoint L (Submodule.span (ZMod 2) {v.1}) := by
        rw [Submodule.disjoint_def]
        intro x hxL hxS
        rw [Submodule.mem_span_singleton] at hxS
        rcases hxS with ⟨a, rfl⟩
        rcases zmod2_eq_zero_or_one a with rfl | rfl
        · simp
        · rw [one_smul] at hxL; exact absurd hxL hv_not_L
      have hspan_rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v.1}) = 1 :=
        finrank_span_singleton (fun h => hv_ne (Subtype.ext h))
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span (ZMod 2) {v.1})
      rw [hdisj.eq_bot, finrank_bot, add_zero, hLrank, hspan_rank] at hadd
      exact hadd
    refine ⟨L', H', hL'_rank, ?_, ?_, hsub.2.1, ?_, ?_, ?_⟩
    · intro x hx y hy
      rcases (hL'_mem x).mp hx with ⟨l1, hl1, a1, rfl⟩
      rcases (hL'_mem y).mp hy with ⟨l2, hl2, a2, rfl⟩
      rw [symp_add_left, symp_add_right, symp_add_right, symp_smul_left, symp_smul_left,
          symp_smul_right, symp_smul_right, hLiso l1 hl1 l2 hl2, hLH l1 hl1 v.1 v.2,
          symp_comm v.1 l2, hLH l2 hl2 v.1 v.2, symp_self]
      simp
    · rw [show t - (k + 1) = t - k - 1 by omega]
      exact hsub.1
    · intro x hx y hy
      rcases (hL'_mem x).mp hx with ⟨l, hl, a, rfl⟩
      rw [symp_add_left, symp_smul_left, hLH l hl y hy.1, symp_comm v.1 y, hy.2.1]
      simp
    · intro z hz
      have hzL : ∀ l ∈ L, symp z l = 0 := fun l hl => hz l (Submodule.mem_sup_left hl)
      obtain ⟨l, hl, h, hhH, rfl⟩ := hdecomp z hzL
      have hhv : symp h v.1 = 0 := by
        have hvL' : v.1 ∈ L' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have h0 := hz v.1 hvL'
        rw [symp_add_left, hLH l hl v.1 v.2, zero_add] at h0
        exact h0
      obtain ⟨h', hh'H', a, hh_eq⟩ := hsub.2.2 h hhH hhv
      refine ⟨l + a • v.1, (hL'_mem _).mpr ⟨l, hl, a, rfl⟩, h', hh'H', ?_⟩
      rw [hh_eq]
      abel
    · let S' : Finset H' := Finset.univ.filter (fun u : H' =>
        (⟨u.1, u.2.1⟩ : H) ∈ S ∧ (⟨u.1 + v.1, H.add_mem u.2.1 v.2⟩ : H) ∈ S)
      have hS'_eq : Finset.univ.filter (fun u : H' => ∀ l' ∈ L', ¬ IsGood (u.1 + l')) = S' := by
        ext u
        simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hall
          refine ⟨fun l hl => hall l (Submodule.mem_sup_left hl), fun l hl => ?_⟩
          have h1 : l + v.1 ∈ L' :=
            (hL'_mem _).mpr ⟨l, hl, 1, by rw [one_smul]⟩
          have heq : u.1 + v.1 + l = u.1 + (l + v.1) := by abel
          rw [heq]
          exact hall (l + v.1) h1
        · rintro ⟨h0, h1⟩ l' hl'
          rcases (hL'_mem l').mp hl' with ⟨l, hl, a, rfl⟩
          rcases zmod2_eq_zero_or_one a with rfl | rfl
          · simpa using h0 l hl
          · have heq : u.1 + (l + (1 : ZMod 2) • v.1) = u.1 + v.1 + l := by
              rw [one_smul]; abel
            rw [heq]
            exact h1 l hl
      rw [hS'_eq]
      have hden_pos : 0 < 4 * (4 ^ (t - k) - 1) := by
        have h4 : 1 < 4 ^ (t - k) := by
          calc 1 < 4 ^ 1 := by norm_num
            _ ≤ 4 ^ (t - k) := Nat.pow_le_pow_right (by norm_num) hm
        omega
      have hdiv : S'.card ≤
          (S.card * S.card + (2 ^ (t - k) - 2) * S.card) / (4 * (4 ^ (t - k) - 1)) := by
        exact (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hstep)
      have hmono : (S.card * S.card + (2 ^ (t - k) - 2) * S.card) / (4 * (4 ^ (t - k) - 1)) ≤
          recBound t (k + 1) := by
        simp only [recBound]
        apply Nat.div_le_div_right
        exact Nat.add_le_add (Nat.mul_le_mul hSbound hSbound) (Nat.mul_le_mul_left _ hSbound)
      exact le_trans hdiv hmono

/-!
### Part 2: Single-Qubit S-Gate Full-Z-Rank Normal Form
-/

def sGateEquiv {t : ℕ} (j : Fin t) : Vec t ≃ₗ[ZMod 2] Vec t where
  toFun v := (v.1, Function.update v.2 j (v.2 j + v.1 j))
  invFun v := (v.1, Function.update v.2 j (v.2 j + v.1 j))
  map_add' a b := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp; ring
      · simp [hi]
  map_smul' r a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp; ring
      · simp [hi]
  left_inv a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp [add_assoc, zmod2_add_self]
      · simp [hi]
  right_inv a := by
    ext i
    · rfl
    · by_cases hi : i = j
      · subst hi; simp [add_assoc, zmod2_add_self]
      · simp [hi]

lemma sGateEquiv_invol {t : ℕ} (j : Fin t) (a : Vec t) :
    sGateEquiv j (sGateEquiv j a) = a := (sGateEquiv j).left_inv a

lemma sGateEquiv_symp {t : ℕ} (j : Fin t) (a b : Vec t) :
    symp (sGateEquiv j a) (sGateEquiv j b) = symp a b := by
  unfold symp sGateEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = j
  · subst hi
    simp only [Function.update_self]
    have h2 : a.1 i * b.1 i + a.1 i * b.1 i = 0 := zmod2_add_self _
    calc a.1 i * (b.2 i + b.1 i) + (a.2 i + a.1 i) * b.1 i
        = a.1 i * b.2 i + a.2 i * b.1 i + (a.1 i * b.1 i + a.1 i * b.1 i) := by ring
      _ = a.1 i * b.2 i + a.2 i * b.1 i := by rw [h2, add_zero]
  · simp [hi]

lemma sGateEquiv_isGood {t : ℕ} (j : Fin t) (a : Vec t) :
    IsGood (sGateEquiv j a) ↔ IsGood a := by
  unfold IsGood sGateEquiv
  simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro h i hi
    have hi' := h i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at hi'
      rcases zmod2_eq_zero_or_one (a.1 i) with hx | hx
      · rw [hx, add_zero] at hi'
        rw [hx]
        exact hi' hi
      · exact hx
    · simp only [Function.update_of_ne hij] at hi'
      exact hi' hi
  · intro h i hi
    have hi' := h i
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self] at hi
      rcases zmod2_eq_zero_or_one (a.1 i) with hx | hx
      · rw [hx, add_zero] at hi
        exact hi' hi
      · exact hx
    · simp only [Function.update_of_ne hij] at hi
      exact hi' hi

def piZ (t : ℕ) : Vec t →ₗ[ZMod 2] (Fin t → ZMod 2) := LinearMap.snd (ZMod 2) _ _

lemma exists_full_z_rank_covering {t d : ℕ}
    (L0 : Submodule (ZMod 2) (Vec t))
    (hrank0 : Module.finrank (ZMod 2) L0 = d)
    (hiso0 : ∀ x ∈ L0, ∀ y ∈ L0, symp x y = 0)
    (hcov0 : ∀ z : Vec t, (∀ x ∈ L0, symp z x = 0) → ∃ l ∈ L0, IsGood (z + l)) :
    ∃ L : Submodule (ZMod 2) (Vec t),
      Module.finrank (ZMod 2) L = d ∧
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l)) ∧
      (∀ x ∈ L, x.2 = 0 → x = 0) := by
  suffices h : ∀ gap : ℕ, ∀ L : Submodule (ZMod 2) (Vec t),
      Module.finrank (ZMod 2) L = d →
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) →
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l)) →
      d - Module.finrank (ZMod 2) (L.map (piZ t)) ≤ gap →
      ∃ L' : Submodule (ZMod 2) (Vec t),
        Module.finrank (ZMod 2) L' = d ∧
        (∀ x ∈ L', ∀ y ∈ L', symp x y = 0) ∧
        (∀ z : Vec t, (∀ x ∈ L', symp z x = 0) → ∃ l ∈ L', IsGood (z + l)) ∧
        (∀ x ∈ L', x.2 = 0 → x = 0) by
    exact h d L0 hrank0 hiso0 hcov0 (Nat.sub_le d _)
  intro gap
  induction gap with
  | zero =>
    intro L hrank hiso hcov hgap
    refine ⟨L, hrank, hiso, hcov, ?_⟩
    have hle : Module.finrank (ZMod 2) (L.map (piZ t)) ≤ d := by
      rw [← hrank]
      exact Submodule.finrank_map_le (piZ t) L
    have heq : Module.finrank (ZMod 2) (L.map (piZ t)) = Module.finrank (ZMod 2) L := by omega
    have hinj : LinearMap.ker ((piZ t).domRestrict L) = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ((piZ t).domRestrict L)
      have hrange : LinearMap.range ((piZ t).domRestrict L) = L.map (piZ t) := by
        ext y; simp [Submodule.mem_map]
      rw [hrange, heq] at hrn
      have hk0 : Module.finrank (ZMod 2) (LinearMap.ker ((piZ t).domRestrict L)) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hk0
    intro x hxL hx2
    have hmem : (⟨x, hxL⟩ : L) ∈ LinearMap.ker ((piZ t).domRestrict L) := by
      simp [LinearMap.mem_ker, piZ, hx2]
    rw [hinj, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  | succ g ih =>
    intro L hrank hiso hcov hgap
    by_cases hinj : ∀ x ∈ L, x.2 = 0 → x = 0
    · exact ⟨L, hrank, hiso, hcov, hinj⟩
    · push Not at hinj
      rcases hinj with ⟨x0, hx0L, hx0z, hx0ne⟩
      have hx01ne : x0.1 ≠ 0 := fun h1 => hx0ne (Prod.ext h1 hx0z)
      have hexj : ∃ j : Fin t, x0.1 j = 1 := by
        by_contra hall
        push Not at hall
        apply hx01ne
        ext j
        exact (zmod2_eq_zero_or_one (x0.1 j)).resolve_right (hall j)
      rcases hexj with ⟨j, hx0j⟩
      let L1 : Submodule (ZMod 2) (Vec t) := L.map (sGateEquiv j).toLinearMap
      have hL1_rank : Module.finrank (ZMod 2) L1 = d := by
        rw [← hrank]
        exact LinearEquiv.finrank_map_eq (sGateEquiv j) L
      have hL1_iso : ∀ x ∈ L1, ∀ y ∈ L1, symp x y = 0 := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact (sGateEquiv_symp j a b).trans (hiso a ha b hb)
      have hL1_cov : ∀ z : Vec t, (∀ x ∈ L1, symp z x = 0) → ∃ l ∈ L1, IsGood (z + l) := by
        intro z hz
        have hz' : ∀ a ∈ L, symp (sGateEquiv j z) a = 0 := by
          intro a ha
          have h1 := hz (sGateEquiv j a) ⟨a, ha, rfl⟩
          rw [← sGateEquiv_symp j (sGateEquiv j z) a, sGateEquiv_invol]
          exact h1
        obtain ⟨a, haL, hgood⟩ := hcov (sGateEquiv j z) hz'
        refine ⟨sGateEquiv j a, ⟨a, haL, rfl⟩, ?_⟩
        rw [← sGateEquiv_isGood j (z + sGateEquiv j a), map_add, sGateEquiv_invol]
        exact hgood
      have hsub : L.map (piZ t) ≤ L1.map (piZ t) := by
        rintro z ⟨a, haL, rfl⟩
        have h1 : sGateEquiv j a ∈ L1 := ⟨a, haL, rfl⟩
        have h2 : a.1 j • sGateEquiv j x0 ∈ L1 := L1.smul_mem (a.1 j) ⟨x0, hx0L, rfl⟩
        refine ⟨sGateEquiv j a + a.1 j • sGateEquiv j x0, L1.add_mem h1 h2, ?_⟩
        ext i
        change (Function.update a.2 j (a.2 j + a.1 j) i) +
          a.1 j * (Function.update x0.2 j (x0.2 j + x0.1 j) i) = a.2 i
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self, hx0z, Pi.zero_apply, zero_add, hx0j, mul_one]
          rw [add_assoc, zmod2_add_self, add_zero]
        · simp [hij, hx0z]
      have hej_in : Pi.single (M := fun _ => ZMod 2) j 1 ∈ L1.map (piZ t) := by
        refine ⟨sGateEquiv j x0, ⟨x0, hx0L, rfl⟩, ?_⟩
        ext i
        change Function.update x0.2 j (x0.2 j + x0.1 j) i = Pi.single (M := fun _ => ZMod 2) j 1 i
        by_cases hij : i = j
        · subst hij; simp [hx0z, hx0j]
        · simp [hij, hx0z]
      have hej_notin : Pi.single (M := fun _ => ZMod 2) j 1 ∉ L.map (piZ t) := by
        rintro ⟨a, haL, ha2⟩
        have h0 := hiso x0 hx0L a haL
        unfold symp at h0
        simp only [hx0z, Pi.zero_apply, zero_mul, add_zero] at h0
        change a.2 = Pi.single (M := fun _ => ZMod 2) j 1 at ha2
        rw [ha2] at h0
        have hsum : ∑ i : Fin t, x0.1 i * Pi.single (M := fun _ => ZMod 2) j 1 i = x0.1 j := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hsum, hx0j] at h0
        exact one_ne_zero h0
      have hlt : L.map (piZ t) < L1.map (piZ t) :=
        lt_of_le_of_ne hsub (fun heq => hej_notin (heq ▸ hej_in))
      have hrank_lt : Module.finrank (ZMod 2) (L.map (piZ t)) <
          Module.finrank (ZMod 2) (L1.map (piZ t)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      exact ih L1 hL1_rank hL1_iso hL1_cov (by omega)

/-!
### Part 3: Extraction of `(U, M)` from any isotropic cover
-/

def HasCover (n t : ℕ) : Prop := n ≤ t ∧
  ∃ L : Submodule (ZMod 2) (Vec t), Module.finrank (ZMod 2) L = t - n ∧
    (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
    (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l))

theorem cover_of_recBound_eq_zero (n t : ℕ) (hn : n ≤ t)
    (hrec : recBound t (t - n) = 0) : HasCover n t := by
  obtain ⟨L0, H0, hL0rank, hL0iso, _, _, _, hL0decomp, hS0⟩ :=
    exists_covering_isotropic t (t - n) (Nat.sub_le t n)
  rw [hrec, Nat.le_zero, Finset.card_eq_zero] at hS0
  have hL0cov : ∀ z : Vec t, (∀ x ∈ L0, symp z x = 0) → ∃ l ∈ L0, IsGood (z + l) := by
    intro z hz
    obtain ⟨l0, hl0, h, hhH0, rfl⟩ := hL0decomp z hz
    have hnot : (⟨h, hhH0⟩ : H0) ∉ Finset.univ.filter (fun u : H0 => ∀ l ∈ L0, ¬ IsGood (u.1 + l)) := by
      rw [hS0]; exact Finset.notMem_empty _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hnot
    rcases hnot with ⟨l1, hl1, hgood⟩
    refine ⟨l0 + l1, L0.add_mem hl0 hl1, ?_⟩
    have heq : l0 + h + (l0 + l1) = h + l1 := by
      ext i
      · change l0.1 i + h.1 i + (l0.1 i + l1.1 i) = h.1 i + l1.1 i
        calc l0.1 i + h.1 i + (l0.1 i + l1.1 i)
            = (l0.1 i + l0.1 i) + (h.1 i + l1.1 i) := by ring
          _ = h.1 i + l1.1 i := by rw [zmod2_add_self, zero_add]
      · change l0.2 i + h.2 i + (l0.2 i + l1.2 i) = h.2 i + l1.2 i
        calc l0.2 i + h.2 i + (l0.2 i + l1.2 i)
            = (l0.2 i + l0.2 i) + (h.2 i + l1.2 i) := by ring
          _ = h.2 i + l1.2 i := by rw [zmod2_add_self, zero_add]
    rw [heq]
    exact hgood
  exact ⟨hn, L0, hL0rank, hL0iso, hL0cov⟩

theorem exists_f2_cover_of_cover {n t : ℕ} (h : HasCover n t) :
    ∃ (U : Matrix (Fin n) (Fin t) (ZMod 2)) (M : Matrix (Fin t) (Fin t) (ZMod 2)),
      M.IsSymm ∧
      ∀ qX qZ : Fin n → ZMod 2, ∃ e : Fin t → ZMod 2,
        U.mulVec e = qX ∧
        ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1 := by
  obtain ⟨hn, L0, hL0rank, hL0iso, hL0cov⟩ := h
  obtain ⟨L, hLrank, hLiso, hLcov, hLinj⟩ :=
    exists_full_z_rank_covering L0 hL0rank hL0iso hL0cov
  let K : Submodule (ZMod 2) (Fin t → ZMod 2) := L.map (piZ t)
  have hpiZ_inj : Function.Injective ((piZ t).domRestrict L) := by
    intro a b hab
    have hdiff : (a - b).1.2 = 0 := by
      have : a.1.2 = b.1.2 := hab
      ext i; simp [this]
    have h0 := hLinj (a - b).1 (a - b).2 hdiff
    exact sub_eq_zero.mp (Subtype.ext h0)
  have hKrank : Module.finrank (ZMod 2) K = t - n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ((piZ t).domRestrict L)
    have hker0 : LinearMap.ker ((piZ t).domRestrict L) = ⊥ :=
      LinearMap.ker_eq_bot.mpr hpiZ_inj
    have hrange : LinearMap.range ((piZ t).domRestrict L) = K := by
      ext y; simp [K, Submodule.mem_map]
    rw [hrange, hker0, finrank_bot, add_zero, hLrank] at hrn
    exact hrn
  let dotMap : (Fin t → ZMod 2) →ₗ[ZMod 2] (K →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun y =>
        { toFun := fun e => dotProduct y e.1
          map_add' := fun e1 e2 => dotProduct_add y e1.1 e2.1
          map_smul' := fun r e => by simp [dotProduct_smul] }
      map_add' := fun y1 y2 => by ext e; exact add_dotProduct y1 y2 e.1
      map_smul' := fun r y => by ext e; simp [smul_dotProduct] }
  let K_orth : Submodule (ZMod 2) (Fin t → ZMod 2) := LinearMap.ker dotMap
  have hdot_surj : Function.Surjective dotMap := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := K) φ
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext ⟨e, heK⟩
    change ∑ i : Fin t, ψ (Pi.single i 1) * e i = φ ⟨e, heK⟩
    have he_exp : e = ∑ i : Fin t, e i • Pi.single (M := fun _ => ZMod 2) i 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hψe : ψ e = φ ⟨e, heK⟩ := LinearMap.congr_fun hψ ⟨e, heK⟩
    rw [← hψe]
    conv_rhs => rw [he_exp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hKorth_rank : Module.finrank (ZMod 2) K_orth = n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker dotMap
    rw [LinearMap.range_eq_top.mpr hdot_surj, finrank_top] at hrn
    have hdual : Module.finrank (ZMod 2) (K →ₗ[ZMod 2] ZMod 2) = t - n := by
      let bK := (Module.finBasis (ZMod 2) K).reindex (finCongr hKrank)
      have heq := LinearEquiv.finrank_eq (bK.constr (ZMod 2) (M' := ZMod 2))
      rw [← heq]; simp
    have hdom : Module.finrank (ZMod 2) (Fin t → ZMod 2) = t := by simp
    rw [hdual, hdom] at hrn
    change (t - n) + Module.finrank (ZMod 2) K_orth = t at hrn
    omega
  let bU : Module.Basis (Fin n) (ZMod 2) K_orth :=
    (Module.finBasis (ZMod 2) K_orth).reindex (finCongr hKorth_rank)
  let U : Matrix (Fin n) (Fin t) (ZMod 2) := fun r j => (bU r).1 j
  have hU_surj : Function.Surjective U.mulVec := by
    intro q
    let φ : K_orth →ₗ[ZMod 2] ZMod 2 := bU.constr (ZMod 2) q
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (p := K_orth) φ
    refine ⟨fun i => ψ (Pi.single i 1), ?_⟩
    ext r
    change ∑ i : Fin t, (bU r).1 i * ψ (Pi.single i 1) = q r
    have hbr_exp : (bU r).1 = ∑ i : Fin t, (bU r).1 i • Pi.single (M := fun _ => ZMod 2) i 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have h1 : ψ (bU r).1 = q r := by
      have := LinearMap.congr_fun hψ (bU r)
      simpa [φ] using this
    rw [← h1]
    conv_rhs => rw [hbr_exp]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  have hK_le_ker : K ≤ LinearMap.ker U.mulVecLin := by
    intro e heK
    rw [LinearMap.mem_ker]
    ext r
    change dotProduct (bU r).1 e = 0
    exact LinearMap.congr_fun (bU r).2 ⟨e, heK⟩
  have hU_ker : ∀ e : Fin t → ZMod 2, U.mulVec e = 0 ↔ e ∈ K := by
    have hker_rank : Module.finrank (ZMod 2) (LinearMap.ker U.mulVecLin) = t - n := by
      have hrn := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
      have hrg : LinearMap.range U.mulVecLin = ⊤ :=
        LinearMap.range_eq_top.mpr hU_surj
      rw [hrg, finrank_top] at hrn
      have h1 : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
      have h2 : Module.finrank (ZMod 2) (Fin t → ZMod 2) = t := by simp
      omega
    have hker_eq : K = LinearMap.ker U.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hK_le_ker (by rw [hKrank, hker_rank])
    intro e
    rw [hker_eq]
    rfl
  let piZL : L ≃ₗ[ZMod 2] K :=
    LinearEquiv.ofBijective ((piZ t).submoduleMap L)
      ⟨fun a b hab => hpiZ_inj (congrArg Subtype.val hab),
       fun ⟨y, x, hxL, hxy⟩ => ⟨⟨x, hxL⟩, Subtype.ext hxy⟩⟩
  let f : K →ₗ[ZMod 2] (Fin t → ZMod 2) :=
    (LinearMap.fst (ZMod 2) (Fin t → ZMod 2) (Fin t → ZMod 2)).comp
      (L.subtype.comp piZL.symm.toLinearMap)
  have hf_mem : ∀ e : K, (f e, e.1) ∈ L := by
    intro e
    have hval : (piZL.symm e).1.2 = e.1 := congrArg Subtype.val (piZL.apply_symm_apply e)
    have hpair : (f e, e.1) = (piZL.symm e).1 := by
      apply Prod.ext
      · rfl
      · exact hval.symm
    rw [hpair]
    exact (piZL.symm e).2
  have hf_symm : ∀ e1 e2 : K, dotProduct (f e1) e2.1 = dotProduct (f e2) e1.1 := by
    intro e1 e2
    have h0 := hLiso (f e1, e1.1) (hf_mem e1) (f e2, e2.1) (hf_mem e2)
    unfold symp at h0
    have hsum : dotProduct (f e1) e2.1 + dotProduct (f e2) e1.1 = 0 := by
      simp only [dotProduct]
      rw [← Finset.sum_add_distrib]
      convert h0 using 2 with i
      ring
    calc dotProduct (f e1) e2.1
        = dotProduct (f e1) e2.1 + (dotProduct (f e2) e1.1 + dotProduct (f e2) e1.1) := by
          rw [zmod2_add_self, add_zero]
      _ = (dotProduct (f e1) e2.1 + dotProduct (f e2) e1.1) + dotProduct (f e2) e1.1 := by ring
      _ = dotProduct (f e2) e1.1 := by rw [hsum, zero_add]
  obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
  let pK : (Fin t → ZMod 2) →ₗ[ZMod 2] K := Submodule.projectionOnto K C hKC
  have hpK_mem : ∀ x ∈ K, (pK x).1 = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hKC ⟨x, hx⟩)
  let β : (Fin t → ZMod 2) → (Fin t → ZMod 2) → ZMod 2 :=
    fun x y => dotProduct (f (pK x)) y + dotProduct (f (pK y)) (x - (pK x).1)
  have hβ_symm : ∀ x y, β x y = β y x := by
    intro x y
    simp only [β]
    have h1 : dotProduct (f (pK x)) y =
        dotProduct (f (pK x)) (pK y).1 + dotProduct (f (pK x)) (y - (pK y).1) := by
      rw [← dotProduct_add]
      exact congrArg (dotProduct (f (pK x))) (add_sub_cancel (pK y).1 y).symm
    have h2 : dotProduct (f (pK y)) x =
        dotProduct (f (pK y)) (pK x).1 + dotProduct (f (pK y)) (x - (pK x).1) := by
      rw [← dotProduct_add]
      exact congrArg (dotProduct (f (pK y))) (add_sub_cancel (pK x).1 x).symm
    rw [h1, h2, hf_symm (pK x) (pK y)]
    ring
  have hβ_add_right : ∀ x y1 y2, β x (y1 + y2) = β x y1 + β x y2 := by
    intro x y1 y2
    simp only [β, map_add, dotProduct_add, add_dotProduct]
    ring
  have hβ_smul_right : ∀ x (r : ZMod 2) y, β x (r • y) = r * β x y := by
    intro x r y
    simp only [β, map_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hβ_K : ∀ e : K, ∀ y, β e.1 y = dotProduct (f e) y := by
    intro e y
    simp only [β]
    have hp : pK e.1 = e := Subtype.ext (hpK_mem e.1 e.2)
    rw [hp, sub_self, dotProduct_zero, add_zero]
  let M : Matrix (Fin t) (Fin t) (ZMod 2) := fun p q => β (Pi.single p 1) (Pi.single q 1)
  have hM_symm : M.IsSymm := by
    ext p q
    exact hβ_symm (Pi.single q 1) (Pi.single p 1)
  have hM_mulVec_K : ∀ e : K, M.mulVec e.1 = f e := by
    intro e
    ext p
    have he_exp : e.1 = ∑ q : Fin t, e.1 q • Pi.single (M := fun _ => ZMod 2) q 1 := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hβ_sum : ∀ s : Finset (Fin t), ∀ g : Fin t → (Fin t → ZMod 2),
        β (Pi.single p 1) (∑ q ∈ s, g q) = ∑ q ∈ s, β (Pi.single p 1) (g q) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, β, map_zero, dotProduct_zero, zero_dotProduct, add_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hβ_add_right, ih, Finset.sum_insert ha]
    calc (M.mulVec e.1) p
        = ∑ q : Fin t, β (Pi.single p 1) (Pi.single q 1) * e.1 q := rfl
      _ = ∑ q : Fin t, β (Pi.single p 1) (e.1 q • Pi.single q 1) := by
          apply Finset.sum_congr rfl
          intro q _; rw [hβ_smul_right, mul_comm]
      _ = β (Pi.single p 1) e.1 := by
          rw [← hβ_sum]
          exact congrArg (β (Pi.single p 1)) he_exp.symm
      _ = β e.1 (Pi.single p 1) := hβ_symm _ _
      _ = dotProduct (f e) (Pi.single p 1) := hβ_K e _
      _ = f e p := by
          simp only [dotProduct]
          rw [Finset.sum_eq_single p]
          · simp
          · intro j _ hjp; simp [Pi.single_eq_of_ne hjp]
          · intro hp; exact absurd (Finset.mem_univ p) hp
  refine ⟨U, M, hM_symm, ?_⟩
  intro qX qZ
  obtain ⟨e0, he0⟩ := hU_surj qX
  let u : Vec t := (Uᵀ.mulVec qZ + M.mulVec e0, e0)
  have hu_perp : ∀ x ∈ L, symp u x = 0 := by
    intro x hxL
    have hx2K : x.2 ∈ K := ⟨x, hxL, rfl⟩
    have hx_eq : x = (M.mulVec x.2, x.2) := by
      have hmem := hf_mem ⟨x.2, hx2K⟩
      have hdiff : (x - (f ⟨x.2, hx2K⟩, x.2)).2 = 0 := by simp
      have h0 := hLinj (x - (f ⟨x.2, hx2K⟩, x.2)) (L.sub_mem hxL hmem) hdiff
      have hx1 : x = (f ⟨x.2, hx2K⟩, x.2) := sub_eq_zero.mp h0
      rw [hM_mulVec_K ⟨x.2, hx2K⟩]
      exact hx1
    rw [hx_eq]
    unfold symp
    have hdot1 : dotProduct (Uᵀ.mulVec qZ) x.2 = 0 := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, (hU_ker x.2).mpr hx2K,
          zero_dotProduct]
    have hdot2 : dotProduct (M.mulVec e0) x.2 = dotProduct e0 (M.mulVec x.2) := by
      calc dotProduct (M.mulVec e0) x.2
          = dotProduct x.2 (M.mulVec e0) := dotProduct_comm _ _
        _ = dotProduct (x.2 ᵥ* M) e0 := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (Mᵀ.mulVec x.2) e0 := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (M.mulVec x.2) e0 := by rw [hM_symm.eq]
        _ = dotProduct e0 (M.mulVec x.2) := dotProduct_comm _ _
    have hcalc : ∑ i : Fin t, ((Uᵀ.mulVec qZ + M.mulVec e0) i * x.2 i + e0 i * (M.mulVec x.2) i) =
        dotProduct (Uᵀ.mulVec qZ) x.2 + (dotProduct (M.mulVec e0) x.2 + dotProduct e0 (M.mulVec x.2)) := by
      simp only [dotProduct, Pi.add_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _; ring
    rw [hcalc, hdot1, hdot2, zmod2_add_self, add_zero]
  obtain ⟨l, hlL, hgood⟩ := hLcov u hu_perp
  have hl2K : l.2 ∈ K := ⟨l, hlL, rfl⟩
  have hl1 : l.1 = M.mulVec l.2 := by
    have hmem := hf_mem ⟨l.2, hl2K⟩
    have hdiff : (l - (f ⟨l.2, hl2K⟩, l.2)).2 = 0 := by simp
    have h0 := hLinj (l - (f ⟨l.2, hl2K⟩, l.2)) (L.sub_mem hlL hmem) hdiff
    have hl_eq : l = (f ⟨l.2, hl2K⟩, l.2) := sub_eq_zero.mp h0
    rw [hM_mulVec_K ⟨l.2, hl2K⟩]
    conv_lhs => rw [hl_eq]
  refine ⟨e0 + l.2, ?_, ?_⟩
  · rw [Matrix.mulVec_add, he0, (hU_ker l.2).mpr hl2K, add_zero]
  · intro j hj
    have hgoodj := hgood j
    simp only [u, Prod.fst_add, Prod.snd_add, hl1] at hgoodj
    have hlin : Uᵀ.mulVec qZ + M.mulVec (e0 + l.2) = Uᵀ.mulVec qZ + M.mulVec e0 + M.mulVec l.2 := by
      rw [Matrix.mulVec_add, add_assoc]
    rw [hlin]
    exact hgoodj hj

theorem exists_f2_cover_of_recBound_eq_zero (n t : ℕ) (hn : n ≤ t)
    (hrec : recBound t (t - n) = 0) :
    ∃ (U : Matrix (Fin n) (Fin t) (ZMod 2)) (M : Matrix (Fin t) (Fin t) (ZMod 2)),
      M.IsSymm ∧
      ∀ qX qZ : Fin n → ZMod 2, ∃ e : Fin t → ZMod 2,
        U.mulVec e = qX ∧
        ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1 :=
  exists_f2_cover_of_cover (cover_of_recBound_eq_zero n t hn hrec)

end ClassicalSymp

section AsymptoticBound

lemma recBound_zero_step (t k : ℕ) (h : recBound t k = 0) :
    recBound t (k + 1) = 0 := by
  simp [recBound, h]

lemma recBound_eq_zero_of_le (t k1 k2 : ℕ) (h1 : recBound t k1 = 0) (hle : k1 ≤ k2) :
    recBound t k2 = 0 := by
  induction hle with
  | refl => exact h1
  | @step m _ ih => exact recBound_zero_step t m ih

lemma recBound_kill_of_lt_two_pow (t k : ℕ) (hk : k < t)
    (hlt : recBound t k < 2 ^ (t - k)) :
    recBound t (k + 1) = 0 := by
  set m := t - k
  have hm : 1 ≤ m := by omega
  set s := recBound t k
  change (s * s + (2 ^ m - 2) * s) / (4 * (4 ^ m - 1)) = 0
  apply Nat.div_eq_of_lt
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h4m : (2 ^ m) * (2 ^ m) = 4 ^ m := by
    rw [← Nat.pow_add, ← two_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul, mul_comm]
  have hs1 : s + 1 ≤ 2 ^ m := hlt
  have hnum1 : s * s ≤ (2 ^ m - 1) * (2 ^ m - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hnum2 : (2 ^ m - 2) * s ≤ (2 ^ m - 2) * (2 ^ m - 1) := Nat.mul_le_mul_left _ (by omega)
  zify [h2m, show 1 ≤ 4 ^ m from Nat.one_le_pow _ _ (by norm_num),
        show 1 ≤ 2 ^ m by omega] at hnum1 hnum2 h4m ⊢
  nlinarith

noncomputable def qVal (t k : ℕ) : ℝ :=
  (recBound t k : ℝ) / ((4 : ℝ) ^ (t - k))

lemma qVal_nonneg (t k : ℕ) : 0 ≤ qVal t k := by
  unfold qVal
  positivity

lemma qVal_step (t k : ℕ) (hk : k < t) (hq : qVal t k ≤ 1) :
    qVal t (k + 1) ≤ (qVal t k) ^ 2 + 2 / ((2 : ℝ) ^ (t - k)) := by
  set m := t - k
  have hm : 1 ≤ m := by omega
  have hm1 : t - (k + 1) = m - 1 := by omega
  set s := recBound t k
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h4m1_pos : (0 : ℝ) < (4 : ℝ) ^ m - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hdiv_le : (recBound t (k + 1) : ℝ) ≤
      ((s : ℝ) * (s : ℝ) + ((2 : ℝ) ^ m - 2) * (s : ℝ)) / (4 * ((4 : ℝ) ^ m - 1)) := by
    have hnat : recBound t (k + 1) * (4 * (4 ^ m - 1)) ≤ s * s + (2 ^ m - 2) * s :=
      Nat.div_mul_le_self _ _
    have h2m_ge : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have h4m_ge : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hreal : (recBound t (k + 1) : ℝ) * (4 * ((4 : ℝ) ^ m - 1)) ≤
        (s : ℝ) * (s : ℝ) + ((2 : ℝ) ^ m - 2) * (s : ℝ) := by
      exact_mod_cast hnat
    rw [le_div_iff₀ (by linarith)]
    exact hreal
  have h4split : (4 : ℝ) ^ (m - 1) * 4 = (4 : ℝ) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have hq_next : qVal t (k + 1) ≤
      ((4 : ℝ) ^ m * (qVal t k) ^ 2 + ((2 : ℝ) ^ m - 2) * qVal t k) / ((4 : ℝ) ^ m - 1) := by
    unfold qVal
    rw [hm1]
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (m - 1) := by positivity
    calc (recBound t (k + 1) : ℝ) / (4 : ℝ) ^ (m - 1)
        ≤ (((s : ℝ) * (s : ℝ) + ((2 : ℝ) ^ m - 2) * (s : ℝ)) / (4 * ((4 : ℝ) ^ m - 1))) /
            (4 : ℝ) ^ (m - 1) := div_le_div_of_nonneg_right hdiv_le hpow_pos.le
      _ = ((4 : ℝ) ^ m * ((s : ℝ) / (4 : ℝ) ^ m) ^ 2 +
            ((2 : ℝ) ^ m - 2) * ((s : ℝ) / (4 : ℝ) ^ m)) / ((4 : ℝ) ^ m - 1) := by
          field_simp [h4m_pos.ne', h4m1_pos.ne', hpow_pos.ne']
          rw [← h4split]
          ring
  refine hq_next.trans ?_
  rw [div_le_iff₀ h4m1_pos]
  have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have h4eq : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have hq0 : 0 ≤ qVal t k := qVal_nonneg t k
  have hinv_le : 2 / (2 : ℝ) ^ m ≤ 1 := by
    rw [div_le_one h2m_pos]; exact h2m_ge2
  have hprod : (4 : ℝ) ^ m * (2 / (2 : ℝ) ^ m) = 2 * (2 : ℝ) ^ m := by
    rw [h4eq]; field_simp [h2m_pos.ne']
  nlinarith

lemma qVal_phase1 (t k1 : ℕ) (ht : 12 ≤ t) (hk1 : k1 ≤ t)
    (hgam : (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t ≤ 1 / 2) :
    ∀ k ≤ k1,
      qVal t k ≤ 1 - ((2 : ℝ) ^ k * ((3 : ℝ) / 4) ^ t -
        ((2 : ℝ) ^ k * ((3 : ℝ) / 4) ^ t) ^ 2 - (k : ℝ) * (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t) ∧
      qVal t k ≤ 1 := by
  have h8t : 8 * (t : ℝ) ≤ ((3 : ℝ) / 2) ^ t := by
    clear hk1 hgam
    induction ht with
    | refl => norm_num
    | @step m hm ih =>
      push_cast
      rw [pow_succ]
      have hm' : 12 ≤ m := hm
      have hmR : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
      nlinarith
  intro k hk
  induction k with
  | zero =>
    have hq0 : qVal t 0 = 1 - ((3 : ℝ) / 4) ^ t := by
      unfold qVal
      simp only [Nat.sub_zero, recBound]
      have h34 : 3 ^ t ≤ 4 ^ t := Nat.pow_le_pow_left (by norm_num) t
      have hcast : ((4 ^ t - 3 ^ t : ℕ) : ℝ) = (4 : ℝ) ^ t - (3 : ℝ) ^ t := by
        rw [Nat.cast_sub h34]; push_cast; rfl
      rw [hcast, sub_div, div_self (by positivity), div_pow]
    rw [hq0]
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_div, sub_zero]
    constructor
    · nlinarith [sq_nonneg (((3 : ℝ) / 4) ^ t)]
    · linarith [show (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ t by positivity]
  | succ k ih =>
    have hk_le : k ≤ k1 := Nat.le_of_succ_le hk
    have hk_lt_t : k < t := by omega
    obtain ⟨ih_q, ih_le1⟩ := ih hk_le
    set γ := (2 : ℝ) ^ k * ((3 : ℝ) / 4) ^ t
    set e := (k : ℝ) * (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t
    set y := γ - γ ^ 2 - e
    have hγ_le_half : γ ≤ 1 / 2 := by
      calc γ = (2 : ℝ) ^ k * ((3 : ℝ) / 4) ^ t := rfl
        _ ≤ (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t := by
            apply mul_le_mul_of_nonneg_right
            · exact pow_le_pow_right₀ (by norm_num) hk_le
            · positivity
        _ ≤ 1 / 2 := hgam
    have hγ_pos : 0 < γ := by positivity
    have he_le : e ≤ γ / 4 := by
      have hk_le_t : (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show k ≤ t by omega)
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have h34_eq : ((3 : ℝ) / 4) ^ t = ((3 : ℝ) / 2) ^ t / (2 : ℝ) ^ t := by
        rw [← div_pow]; norm_num
      show (k : ℝ) * (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t ≤
        ((2 : ℝ) ^ k * ((3 : ℝ) / 4) ^ t) / 4
      rw [h34_eq, pow_succ]
      have h8k : 8 * (k : ℝ) ≤ ((3 : ℝ) / 2) ^ t := by linarith
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ t := by positivity
      rw [← mul_div_assoc, div_div, div_le_div_iff₀ h2t_pos (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h8k hpos]
    have hy_nonneg : 0 ≤ y := by nlinarith
    have hy_le_γ : y ≤ γ := by
      have he_nonneg : 0 ≤ e := by positivity
      nlinarith
    have hstep := qVal_step t k hk_lt_t ih_le1
    have h2err : 2 / (2 : ℝ) ^ (t - k) = (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t := by
      have hsplit : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - k) * (2 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit, pow_succ]
      field_simp [show (2 : ℝ) ^ (t - k) ≠ 0 by positivity, show (2 : ℝ) ^ k ≠ 0 by positivity]
    have hp_ge : 1 - qVal t k ≥ y := by linarith
    have hp_le1 : 1 - qVal t k ≤ 1 := by linarith [qVal_nonneg t k]
    have hmono : (qVal t k) ^ 2 ≤ (1 - y) ^ 2 := by
      have h1 : 0 ≤ qVal t k := qVal_nonneg t k
      have h2 : qVal t k ≤ 1 - y := by linarith
      nlinarith
    have hq_next : qVal t (k + 1) ≤ (1 - y) ^ 2 + (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t := by
      linarith [hstep, h2err, hmono]
    have hgam_next : (2 : ℝ) ^ (k + 1) * ((3 : ℝ) / 4) ^ t = 2 * γ := by
      rw [pow_succ]; ring
    have he_next : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1) / (2 : ℝ) ^ t =
        2 * e + 2 * ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t) := by
      push_cast
      rw [pow_succ (2 : ℝ) (k + 1)]
      ring
    have hmain : qVal t (k + 1) ≤ 1 - (2 * γ - (2 * γ) ^ 2 -
        (2 * e + 2 * ((2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t))) := by
      have hy2_le : y ^ 2 ≤ γ ^ 2 := by nlinarith
      have h2k1_nonneg : 0 ≤ (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ t := by positivity
      nlinarith
    have hq_le1 : qVal t (k + 1) ≤ 1 := by
      have hgam_succ_le : 2 * γ ≤ 1 / 2 := by
        rw [← hgam_next]
        calc (2 : ℝ) ^ (k + 1) * ((3 : ℝ) / 4) ^ t
            ≤ (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t := by
              apply mul_le_mul_of_nonneg_right
              · exact pow_le_pow_right₀ (by norm_num) hk
              · positivity
          _ ≤ 1 / 2 := hgam
      have he_succ_le : ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1 + 1) / (2 : ℝ) ^ t ≤ (2 * γ) / 4 := by
        have hk1_le_t : ((k + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show k + 1 ≤ t by omega)
        have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
        have h34_eq : ((3 : ℝ) / 4) ^ t = ((3 : ℝ) / 2) ^ t / (2 : ℝ) ^ t := by
          rw [← div_pow]; norm_num
        rw [← hgam_next, h34_eq, pow_succ (2 : ℝ) (k + 1)]
        have h8k1 : 8 * ((k + 1 : ℕ) : ℝ) ≤ ((3 : ℝ) / 2) ^ t := by linarith
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ t := by positivity
        rw [← mul_div_assoc, div_div, div_le_div_iff₀ h2t_pos (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_right h8k1 hpos]
      rw [he_next] at he_succ_le
      nlinarith
    refine ⟨?_, hq_le1⟩
    rw [hgam_next, he_next]
    exact hmain

lemma qVal_transition_step (t k : ℕ) (hk : k + 8 ≤ t) (a b : ℝ)
    (ha : qVal t k ≤ a) (ha1 : a ≤ 1) (hab : a ^ 2 + 1 / 128 ≤ b) :
    qVal t (k + 1) ≤ b := by
  have hstep := qVal_step t k (by omega) (ha.trans ha1)
  have h2m : (256 : ℝ) ≤ (2 : ℝ) ^ (t - k) := by
    calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
      _ ≤ (2 : ℝ) ^ (t - k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have herr : 2 / (2 : ℝ) ^ (t - k) ≤ 1 / 128 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq0 := qVal_nonneg t k
  have hsq : (qVal t k) ^ 2 ≤ a ^ 2 := by nlinarith
  linarith

lemma qVal_transition_seven (t k1 : ℕ) (hk : k1 + 14 ≤ t) (hq : qVal t k1 ≤ 15 / 16) :
    qVal t (k1 + 7) ≤ 1 / 4 := by
  have h1 : qVal t (k1 + 1) ≤ 9 / 10 :=
    qVal_transition_step t k1 (by omega) (15 / 16) (9 / 10) hq (by norm_num) (by norm_num)
  have h2 : qVal t (k1 + 2) ≤ 5 / 6 :=
    qVal_transition_step t (k1 + 1) (by omega) (9 / 10) (5 / 6) h1 (by norm_num) (by norm_num)
  have h3 : qVal t (k1 + 3) ≤ 3 / 4 :=
    qVal_transition_step t (k1 + 2) (by omega) (5 / 6) (3 / 4) h2 (by norm_num) (by norm_num)
  have h4 : qVal t (k1 + 4) ≤ 3 / 5 :=
    qVal_transition_step t (k1 + 3) (by omega) (3 / 4) (3 / 5) h3 (by norm_num) (by norm_num)
  have h5 : qVal t (k1 + 5) ≤ 1 / 2 :=
    qVal_transition_step t (k1 + 4) (by omega) (3 / 5) (1 / 2) h4 (by norm_num) (by norm_num)
  have h6 : qVal t (k1 + 6) ≤ 1 / 3 :=
    qVal_transition_step t (k1 + 5) (by omega) (1 / 2) (1 / 3) h5 (by norm_num) (by norm_num)
  exact qVal_transition_step t (k1 + 6) (by omega) (1 / 3) (1 / 4) h6 (by norm_num) (by norm_num)

lemma qVal_squaring_step (t k : ℕ) (hk : k < t) (hge : 2 ^ (t - k) ≤ recBound t k) :
    qVal t (k + 1) ≤ (8 / 3 : ℝ) * (qVal t k) ^ 2 := by
  set m := t - k
  have hm : 1 ≤ m := by omega
  have hm1 : t - (k + 1) = m - 1 := by omega
  set s := recBound t k
  have h4m_pos : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
  have h4m1_pos : (0 : ℝ) < (4 : ℝ) ^ m - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  have hnat : recBound t (k + 1) * (4 * (4 ^ m - 1)) ≤ s * s + (2 ^ m - 2) * s :=
    Nat.div_mul_le_self _ _
  have hle_2s2 : s * s + (2 ^ m - 2) * s ≤ 2 * (s * s) := by
    have h1 : (2 ^ m - 2) * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hreal : (recBound t (k + 1) : ℝ) * (4 * ((4 : ℝ) ^ m - 1)) ≤ 2 * ((s : ℝ) * (s : ℝ)) := by
    have hcomb : recBound t (k + 1) * (4 * (4 ^ m - 1)) ≤ 2 * (s * s) := hnat.trans hle_2s2
    have h4m_ge : 1 ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast hcomb
  have h4split : (4 : ℝ) ^ (m - 1) * 4 = (4 : ℝ) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  have h34 : 3 * (4 : ℝ) ^ m ≤ 4 * ((4 : ℝ) ^ m - 1) := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    linarith
  unfold qVal
  rw [hm1]
  have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ (m - 1) := by positivity
  rw [div_le_iff₀ hpow_pos]
  have h1 : (recBound t (k + 1) : ℝ) ≤ (2 * (s : ℝ) ^ 2) / (4 * ((4 : ℝ) ^ m - 1)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h2 : (2 * (s : ℝ) ^ 2) / (4 * ((4 : ℝ) ^ m - 1)) ≤
      (2 * (s : ℝ) ^ 2) / (3 * (4 : ℝ) ^ m) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h34
  have h3 : (2 * (s : ℝ) ^ 2) / (3 * (4 : ℝ) ^ m) =
      (8 / 3 : ℝ) * ((s : ℝ) / (4 : ℝ) ^ m) ^ 2 * (4 : ℝ) ^ (m - 1) := by
    field_simp [h4m_pos.ne']
    rw [← h4split]
    ring
  linarith

lemma qVal_phase2 (t ka : ℕ) (hqa : qVal t ka ≤ 1 / 4) :
    ∀ j : ℕ, ka + j ≤ t →
      recBound t (ka + j) = 0 ∨
      recBound t (ka + j) < 2 ^ (t - (ka + j)) ∨
      qVal t (ka + j) ≤ (3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 ^ j) := by
  intro j
  induction j with
  | zero =>
    intro _
    right; right
    simpa [pow_zero, pow_one] using (show qVal t ka ≤ (3 / 8 : ℝ) * ((2 : ℝ) / 3) by linarith)
  | succ j ih =>
    intro hj
    rcases ih (by omega) with h0 | hlt | hq
    · left
      rw [show ka + (j + 1) = (ka + j) + 1 by omega]
      exact recBound_zero_step t (ka + j) h0
    · left
      rw [show ka + (j + 1) = (ka + j) + 1 by omega]
      exact recBound_kill_of_lt_two_pow t (ka + j) (by omega) hlt
    · by_cases hlt' : recBound t (ka + j) < 2 ^ (t - (ka + j))
      · left
        rw [show ka + (j + 1) = (ka + j) + 1 by omega]
        exact recBound_kill_of_lt_two_pow t (ka + j) (by omega) hlt'
      · right; right
        rw [show ka + (j + 1) = (ka + j) + 1 by omega]
        have hstep := qVal_squaring_step t (ka + j) (by omega) (Nat.not_lt.mp hlt')
        have hq0 := qVal_nonneg t (ka + j)
        have hsq : (qVal t (ka + j)) ^ 2 ≤ ((3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 ^ j)) ^ 2 := by
          nlinarith
        calc qVal t ((ka + j) + 1)
            ≤ (8 / 3 : ℝ) * (qVal t (ka + j)) ^ 2 := hstep
          _ ≤ (8 / 3 : ℝ) * ((3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 ^ j)) ^ 2 := by linarith
          _ = (3 / 8 : ℝ) * (((2 : ℝ) / 3) ^ (2 ^ j)) ^ 2 := by ring
          _ = (3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 ^ (j + 1)) := by
              rw [← pow_mul, pow_succ]

lemma recBound_vanish_explicit (t : ℕ) (ht : 40 ≤ t) :
    let L := Nat.log 2 (4 ^ t / 3 ^ t)
    let k1 := L - 1
    let r := Nat.log 2 (2 * t) + 1
    k1 + r + 8 ≤ t ∧ recBound t (k1 + r + 8) = 0 := by
  intro L k1 r
  have h3t_pos : 0 < 3 ^ t := Nat.pow_pos (by norm_num)
  have h4_le_div : 4 ≤ 4 ^ t / 3 ^ t := by
    rw [Nat.le_div_iff_mul_le h3t_pos]
    have hbase : 4 * 3 ^ 5 ≤ 4 ^ 5 := by norm_num
    have hpow : 3 ^ (t - 5) ≤ 4 ^ (t - 5) := Nat.pow_le_pow_left (by norm_num) _
    calc 4 * 3 ^ t = (4 * 3 ^ 5) * 3 ^ (t - 5) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 4 ^ 5 * 4 ^ (t - 5) := Nat.mul_le_mul hbase hpow
      _ = 4 ^ t := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hL_ge2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) h4_le_div
  have hk1_succ : k1 + 1 = L := Nat.sub_add_cancel (by omega)
  have hpowL_le : 2 ^ L ≤ 4 ^ t / 3 ^ t := Nat.pow_log_le_self 2 (by omega)
  have hdiv_lt : 4 ^ t / 3 ^ t < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hmul_le : 2 ^ (k1 + 1) * 3 ^ t ≤ 4 ^ t := by
    rw [hk1_succ]
    exact (Nat.le_div_iff_mul_le h3t_pos).mp hpowL_le
  have hlt_mul : 4 ^ t < 2 ^ (k1 + 2) * 3 ^ t := by
    have hdiv_le : 4 ^ t / 3 ^ t + 1 ≤ 2 ^ (L + 1) := hdiv_lt
    have h1 : 4 ^ t < (4 ^ t / 3 ^ t + 1) * 3 ^ t := by
      have := Nat.lt_div_mul_add (a := 4 ^ t) h3t_pos
      linarith
    calc 4 ^ t < (4 ^ t / 3 ^ t + 1) * 3 ^ t := h1
      _ ≤ 2 ^ (L + 1) * 3 ^ t := Nat.mul_le_mul_right _ hdiv_le
      _ = 2 ^ (k1 + 2) * 3 ^ t := by rw [← hk1_succ]
  have h2r_le : 2 ^ r ≤ 4 * t := by
    have h1 : 2 ^ (Nat.log 2 (2 * t)) ≤ 2 * t := Nat.pow_log_le_self 2 (by omega)
    show 2 ^ (Nat.log 2 (2 * t) + 1) ≤ 4 * t
    rw [pow_succ]
    omega
  have hr15 : 2 ^ (r + 15) * 2 ^ t ≤ 3 ^ t := by
    have hbase : 4 * 2 ^ 15 * 40 * 2 ^ 40 ≤ 3 ^ 40 := by norm_num
    have hmul4 : 2 ^ (r + 15) ≤ 4 * 2 ^ 15 * t := by
      rw [pow_add]
      calc 2 ^ r * 2 ^ 15 ≤ (4 * t) * 2 ^ 15 := Nat.mul_le_mul_right _ h2r_le
        _ = 4 * 2 ^ 15 * t := by ring
    have hind : ∀ m ≥ 40, 4 * 2 ^ 15 * m * 2 ^ m ≤ 3 ^ m := by
      intro m hm
      induction hm with
      | refl => exact hbase
      | @step m hm ih =>
        have hm' : 40 ≤ m := hm
        have hstep1 : 2 * (m + 1) ≤ 3 * m := by omega
        calc 4 * 2 ^ 15 * (m + 1) * 2 ^ (m + 1)
            = 4 * 2 ^ 15 * (2 * (m + 1)) * 2 ^ m := by rw [pow_succ]; ring
          _ ≤ 4 * 2 ^ 15 * (3 * m) * 2 ^ m := by
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul_left _ hstep1
          _ = 3 * (4 * 2 ^ 15 * m * 2 ^ m) := by ring
          _ ≤ 3 * 3 ^ m := Nat.mul_le_mul_left 3 ih
          _ = 3 ^ (m + 1) := by rw [pow_succ, mul_comm]
    calc 2 ^ (r + 15) * 2 ^ t ≤ (4 * 2 ^ 15 * t) * 2 ^ t := Nat.mul_le_mul_right _ hmul4
      _ ≤ 3 ^ t := hind t ht
  have hk1_r_bound : k1 + r + 16 ≤ t := by
    have hpow_le : 2 ^ (k1 + 1 + (r + 15) + t) ≤ 2 ^ (2 * t) := by
      calc 2 ^ (k1 + 1 + (r + 15) + t)
          = 2 ^ (k1 + 1) * (2 ^ (r + 15) * 2 ^ t) := by rw [pow_add, pow_add, mul_assoc]
        _ ≤ 2 ^ (k1 + 1) * 3 ^ t := Nat.mul_le_mul_left _ hr15
        _ ≤ 4 ^ t := hmul_le
        _ = 2 ^ (2 * t) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
    omega
  refine ⟨by omega, ?_⟩
  have hgam_le : (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t ≤ 1 / 2 := by
    have hreal : (2 : ℝ) ^ (k1 + 1) * (3 : ℝ) ^ t ≤ (4 : ℝ) ^ t := by exact_mod_cast hmul_le
    rw [pow_succ] at hreal
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgam_ge : 1 / 4 < (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t := by
    have hreal : (4 : ℝ) ^ t < (2 : ℝ) ^ (k1 + 2) * (3 : ℝ) ^ t := by exact_mod_cast hlt_mul
    rw [div_pow]
    rw [mul_div_assoc', div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hpow2 : (2 : ℝ) ^ (k1 + 2) = 4 * (2 : ℝ) ^ k1 := by rw [pow_add]; norm_num; ring
    rw [hpow2] at hreal
    linarith
  have hph1 := (qVal_phase1 t k1 (by omega) (by omega) hgam_le k1 le_rfl).1
  have h8t : 8 * (t : ℝ) ≤ ((3 : ℝ) / 2) ^ t := by
    have haux : ∀ m : ℕ, 12 ≤ m → 8 * (m : ℝ) ≤ ((3 : ℝ) / 2) ^ m := by
      intro m hm
      induction hm with
      | refl => norm_num
      | @step m hm ih =>
        push_cast; rw [pow_succ]
        have hm' : 12 ≤ m := hm
        have hmR : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'
        nlinarith
    exact haux t (by omega)
  have he1_le : (k1 : ℝ) * (2 : ℝ) ^ (k1 + 1) / (2 : ℝ) ^ t ≤
      ((2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t) / 4 := by
    have hk1_le_t : (k1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show k1 ≤ t by omega)
    have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have h34_eq : ((3 : ℝ) / 4) ^ t = ((3 : ℝ) / 2) ^ t / (2 : ℝ) ^ t := by
      rw [← div_pow]; norm_num
    rw [h34_eq, pow_succ]
    have h8k1 : 8 * (k1 : ℝ) ≤ ((3 : ℝ) / 2) ^ t := by linarith
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ k1 * (2 : ℝ) ^ t := by positivity
    rw [← mul_div_assoc, div_div, div_le_div_iff₀ h2t_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h8k1 hpos]
  have hq_k1 : qVal t k1 ≤ 15 / 16 := by
    set γ := (2 : ℝ) ^ k1 * ((3 : ℝ) / 4) ^ t
    nlinarith
  have hq_ka : qVal t (k1 + 7) ≤ 1 / 4 := qVal_transition_seven t k1 (by omega) hq_k1
  have hph2 := qVal_phase2 t (k1 + 7) hq_ka r (by omega)
  have h2r_gt : 2 * t < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num) (2 * t)
  rcases hph2 with h0 | hlt | hq_r
  · rw [show k1 + r + 8 = (k1 + 7 + r) + 1 by omega]
    exact recBound_zero_step t (k1 + 7 + r) h0
  · rw [show k1 + r + 8 = (k1 + 7 + r) + 1 by omega]
    exact recBound_kill_of_lt_two_pow t (k1 + 7 + r) (by omega) hlt
  · have hlt_final : recBound t (k1 + 7 + r) < 2 ^ (t - (k1 + 7 + r)) := by
      by_contra hge
      have hge' : 2 ^ (t - (k1 + 7 + r)) ≤ recBound t (k1 + 7 + r) := Nat.not_lt.mp hge
      set m := t - (k1 + 7 + r)
      have hq_lb : (1 / 2 : ℝ) ^ t ≤ qVal t (k1 + 7 + r) := by
        unfold qVal
        have h1 : (2 : ℝ) ^ m ≤ (recBound t (k1 + 7 + r) : ℝ) := by exact_mod_cast hge'
        have h4eq : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hinv : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        calc (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ m := hinv
          _ = (2 : ℝ) ^ m / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
              rw [div_pow, one_pow]; field_simp [h2m_pos.ne']
          _ = (2 : ℝ) ^ m / (4 : ℝ) ^ m := by rw [h4eq]
          _ ≤ (recBound t (k1 + 7 + r) : ℝ) / (4 : ℝ) ^ m :=
              div_le_div_of_nonneg_right h1 (by positivity)
      have hq_ub : qVal t (k1 + 7 + r) < (1 / 2 : ℝ) ^ t := by
        calc qVal t (k1 + 7 + r)
            ≤ (3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 ^ r) := hq_r
          _ ≤ (3 / 8 : ℝ) * ((2 : ℝ) / 3) ^ (2 * t) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = (3 / 8 : ℝ) * ((4 : ℝ) / 9) ^ t := by
              rw [pow_mul]; norm_num
          _ ≤ (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact pow_le_pow_left₀ (by norm_num) (by norm_num) t
          _ < (1 / 2 : ℝ) ^ t := by
              have : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
              linarith
      linarith
    rw [show k1 + r + 8 = (k1 + 7 + r) + 1 by omega]
    exact recBound_kill_of_lt_two_pow t (k1 + 7 + r) (by omega) hlt_final

lemma nat_sq_le_two_pow (q : ℕ) (hq : 4 ≤ q) : q * q ≤ 2 ^ q := by
  induction hq with
  | refl => norm_num
  | @step m hm ih =>
    have hm' : 4 ≤ m := hm
    have h1 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
    calc (m + 1) * (m + 1) ≤ 2 * (m * m) := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

lemma log_linear_bound (a : ℕ) (ha : 1 ≤ a) :
    ∃ T0 : ℕ, ∀ t : ℕ, T0 ≤ t → Nat.log 2 (2 * t) + 10 ≤ t / a := by
  let Q0 := max 4 (2048 * a + 2)
  refine ⟨a * (Q0 + 10), fun t ht => ?_⟩
  set q := t / a
  have hq_ge : Q0 + 10 ≤ q := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    linarith
  have hq_ge10 : 10 ≤ q := by omega
  have hq_m9 : 4 ≤ q - 9 := by omega
  have hlt_pow : 2 * t < 2 ^ (q - 9) := by
    have ht_lt : t < a * (q + 1) := by
      have := Nat.lt_div_mul_add (a := t) (show 0 < a by omega)
      have hmul : a * (q + 1) = t / a * a + a := by dsimp only [q]; ring
      omega
    have h2t : 2 * t < 2 * a * (q + 1) := by nlinarith
    have hq_sq : (q - 9) * (q - 9) ≤ 2 ^ (q - 9) := nat_sq_le_two_pow (q - 9) hq_m9
    have hqm9_big : 2048 * a + 2 ≤ q - 9 := by
      have : 2048 * a + 2 ≤ Q0 := le_max_right _ _
      omega
    have h1 : 2 * a * (q + 1) ≤ (q - 9) * (q - 9) := by
      have hq1 : q + 1 ≤ 2 * (q - 9) := by omega
      have h2a : 2 * a * 2 ≤ q - 9 := by omega
      calc 2 * a * (q + 1) ≤ 2 * a * (2 * (q - 9)) := Nat.mul_le_mul_left _ hq1
        _ = (2 * a * 2) * (q - 9) := by ring
        _ ≤ (q - 9) * (q - 9) := Nat.mul_le_mul_right _ h2a
    omega
  have ht_pos : 0 < t := by
    have h1 : 1 ≤ a * (Q0 + 10) := Nat.mul_pos ha (by omega)
    omega
  have hlog_lt : Nat.log 2 (2 * t) < q - 9 :=
    (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hlt_pow
  omega

theorem asymptotic_recBound_zero (c : ℝ) (hc : Real.log 2 / Real.log (3 / 2) < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ t : ℕ, n ≤ t ∧ (t : ℝ) < c * n ∧ recBound t (t - n) = 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set α := Real.log (3 / 2) / Real.log 2
  have hα_pos : 0 < α := div_pos hlog32_pos hlog2_pos
  have hα_lt1 : α < 1 := by
    rw [div_lt_one hlog2_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hinvα : α⁻¹ = Real.log 2 / Real.log (3 / 2) := inv_div _ _
  set c1 := (α⁻¹ + c) / 2
  have hc1_gt : α⁻¹ < c1 := by dsimp only [c1]; linarith [hinvα, hc]
  have hc1_lt : c1 < c := by dsimp only [c1]; linarith [hinvα, hc]
  have hc1_gt1 : 1 < c1 := by
    have : 1 < α⁻¹ := (one_lt_inv₀ hα_pos).mpr hα_lt1
    linarith
  have hgap_pos : 0 < c1 * α - 1 := by
    have : 1 < c1 * α := by
      have h1 : α⁻¹ * α < c1 * α := mul_lt_mul_of_pos_right hc1_gt hα_pos
      rwa [inv_mul_cancel₀ hα_pos.ne'] at h1
    linarith
  obtain ⟨a, ha_gt⟩ := exists_nat_gt (c1 / (c1 * α - 1))
  have ha1 : 1 ≤ a := by
    have hpos : 0 < c1 / (c1 * α - 1) := div_pos (by linarith) hgap_pos
    have : (0 : ℝ) < (a : ℝ) := hpos.trans ha_gt
    exact_mod_cast (show 0 < a by exact_mod_cast this)
  have hca_ge : 1 ≤ c1 * (α - 1 / (a : ℝ)) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    have h1 : c1 < (a : ℝ) * (c1 * α - 1) := (div_lt_iff₀ hgap_pos).mp ha_gt
    have h2 : c1 / (a : ℝ) < c1 * α - 1 := (div_lt_iff₀ ha_pos).mpr (by linarith)
    linarith [show c1 * (α - 1 / (a : ℝ)) = c1 * α - c1 / (a : ℝ) by ring]
  obtain ⟨T0, hT0⟩ := log_linear_bound a ha1
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (c - c1))
  let N := max (max N1 1) (max T0 40)
  refine ⟨N, fun n hn => ?_⟩
  have hn_pos : 1 ≤ n := by omega
  have hn_ge_N1 : N1 ≤ n := by omega
  have hn_ge_T0 : T0 ≤ n := by omega
  have hn_ge_40 : 40 ≤ n := by omega
  let t : ℕ := Nat.floor (c1 * (n : ℝ)) + 1
  have ht_gt : c1 * (n : ℝ) < (t : ℝ) := by
    push_cast [t]
    exact Nat.lt_floor_add_one _
  have ht_le : (t : ℝ) ≤ c1 * (n : ℝ) + 1 := by
    push_cast [t]
    linarith [Nat.floor_le (show 0 ≤ c1 * (n : ℝ) by positivity)]
  have hn_le_t : n ≤ t := by
    have : (n : ℝ) < (t : ℝ) := by
      calc (n : ℝ) = 1 * (n : ℝ) := by ring
        _ < c1 * (n : ℝ) := mul_lt_mul_of_pos_right hc1_gt1 (by exact_mod_cast hn_pos)
        _ < (t : ℝ) := ht_gt
    exact Nat.le_of_lt (by exact_mod_cast this)
  have ht_lt_cn : (t : ℝ) < c * (n : ℝ) := by
    have h1 : 1 / (c - c1) < (n : ℝ) := hN1.trans_le (by exact_mod_cast hn_ge_N1)
    have h2 : 1 < (n : ℝ) * (c - c1) := (div_lt_iff₀ (show 0 < c - c1 by linarith)).mp h1
    linarith
  have ht_ge_40 : 40 ≤ t := le_trans hn_ge_40 hn_le_t
  have ht_ge_T0 : T0 ≤ t := le_trans hn_ge_T0 hn_le_t
  obtain ⟨hbound, hvanish⟩ := recBound_vanish_explicit t ht_ge_40
  set L := Nat.log 2 (4 ^ t / 3 ^ t)
  set k1 := L - 1
  set r := Nat.log 2 (2 * t) + 1
  have h3t_pos : 0 < 3 ^ t := Nat.pow_pos (by norm_num)
  have h4_le_div : 4 ≤ 4 ^ t / 3 ^ t := by
    rw [Nat.le_div_iff_mul_le h3t_pos]
    have hbase : 4 * 3 ^ 5 ≤ 4 ^ 5 := by norm_num
    have hpow : 3 ^ (t - 5) ≤ 4 ^ (t - 5) := Nat.pow_le_pow_left (by norm_num) _
    calc 4 * 3 ^ t = (4 * 3 ^ 5) * 3 ^ (t - 5) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]
      _ ≤ 4 ^ 5 * 4 ^ (t - 5) := Nat.mul_le_mul hbase hpow
      _ = 4 ^ t := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hL_ge2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) h4_le_div
  have hk1_succ : k1 + 1 = L := Nat.sub_add_cancel (by omega)
  have hmul_le : 2 ^ (k1 + 1) * 3 ^ t ≤ 4 ^ t := by
    rw [hk1_succ]
    exact (Nat.le_div_iff_mul_le h3t_pos).mp (Nat.pow_log_le_self 2 (by omega))
  have h32_le : ((3 : ℝ) / 2) ^ t ≤ (2 : ℝ) ^ (t - (k1 + 1)) := by
    have hk1_le : k1 + 1 ≤ t := by omega
    have hreal : (2 : ℝ) ^ (k1 + 1) * (3 : ℝ) ^ t ≤ (4 : ℝ) ^ t := by exact_mod_cast hmul_le
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h4eq : (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
    have hsplit : (2 : ℝ) ^ t = (2 : ℝ) ^ (t - (k1 + 1)) * (2 : ℝ) ^ (k1 + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hk1_le]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k1 + 1) := by positivity
    have h4s : (4 : ℝ) ^ t = (2 : ℝ) ^ (k1 + 1) * ((2 : ℝ) ^ (t - (k1 + 1)) * (2 : ℝ) ^ t) := by
      calc (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := h4eq
        _ = ((2 : ℝ) ^ (t - (k1 + 1)) * (2 : ℝ) ^ (k1 + 1)) * (2 : ℝ) ^ t := by rw [← hsplit]
        _ = (2 : ℝ) ^ (k1 + 1) * ((2 : ℝ) ^ (t - (k1 + 1)) * (2 : ℝ) ^ t) := by ring
    rw [h4s] at hreal
    have hcancel := le_of_mul_le_mul_left hreal h2pos
    linarith
  have ht_sub_k1 : (t : ℝ) * α ≤ ((t - (k1 + 1) : ℕ) : ℝ) := by
    have hlog := Real.log_le_log (by positivity) h32_le
    rw [Real.log_pow, Real.log_pow] at hlog
    show (t : ℝ) * (Real.log (3 / 2) / Real.log 2) ≤ _
    rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
    exact hlog
  have hr_le : (r + 8 : ℝ) ≤ (t : ℝ) / (a : ℝ) := by
    have h1 := hT0 t ht_ge_T0
    have h2 : r + 8 ≤ t / a := by omega
    have h3 : (r + 8) * a ≤ t := (Nat.le_div_iff_mul_le (by omega)).mp h2
    have h4 : ((r + 8 : ℕ) : ℝ) * (a : ℝ) ≤ (t : ℝ) := by exact_mod_cast h3
    rw [le_div_iff₀ (by exact_mod_cast ha1)]
    push_cast at h4 ⊢
    linarith
  have hk_le_tn : k1 + r + 8 ≤ t - n := by
    have h1 : (n : ℝ) ≤ (t : ℝ) * (α - 1 / (a : ℝ)) := by
      have hα_sub_pos : 0 < α - 1 / (a : ℝ) := by
        have : 0 < c1 * (α - 1 / (a : ℝ)) := by linarith
        nlinarith
      calc (n : ℝ) = 1 * (n : ℝ) := by ring
        _ ≤ c1 * (α - 1 / (a : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hca_ge (by positivity)
        _ = (c1 * (n : ℝ)) * (α - 1 / (a : ℝ)) := by ring
        _ ≤ (t : ℝ) * (α - 1 / (a : ℝ)) :=
            mul_le_mul_of_nonneg_right ht_gt.le hα_sub_pos.le
    have h2 : (n : ℝ) + ((r + 8 : ℕ) : ℝ) ≤ ((t - (k1 + 1) : ℕ) : ℝ) := by
      have hdiv : (t : ℝ) * (α - 1 / (a : ℝ)) = (t : ℝ) * α - (t : ℝ) / (a : ℝ) := by ring
      push_cast at hr_le ⊢
      linarith
    have h3 : n + (r + 8) ≤ t - (k1 + 1) := by exact_mod_cast h2
    omega
  exact ⟨t, hn_le_t, ht_lt_cn, recBound_eq_zero_of_le t (k1 + r + 8) (t - n) hvanish hk_le_tn⟩

end AsymptoticBound

end TDopedIC
