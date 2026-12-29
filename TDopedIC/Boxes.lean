/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Exact

/-!
# A sharp universal rate by double counting two-symbol boxes

Delete one of the three good letters independently at each physical site.
A good word belongs to exactly `2^t` of the resulting `3^t` boxes. The
logical labels in any one box are an affine isotropic set: after translation
by one of them, every local pairing vanishes. There are at most `2^n` such
labels. No independence of the physical symbols is needed.
-/

@[expose] public section
namespace TDopedIC
namespace Boxes

abbrev Letter := {p : ZMod 2 × ZMod 2 // p.2 = 1 → p.1 = 1}

lemma letters : Fintype.card Letter = 3 := by decide

/-- Three letters left in a two-symbol box have pairwise orthogonal differences. -/
private lemma local_zero : ∀ a b c d : Letter, a ≠ d → b ≠ d → c ≠ d →
    (a.val.1 + c.val.1) * (b.val.2 + c.val.2) +
    (a.val.2 + c.val.2) * (b.val.1 + c.val.1) = 0 := by
  intro a b c d ha hb hc
  have h : a = b ∨ a = c ∨ b = c := by
    by_contra! hn
    have hle := Finset.card_le_univ ({a,b,c,d} : Finset Letter)
    simp [hn.1, hn.2.1, hn.2.2, ha, hb, hc, letters] at hle
  rcases h with rfl|rfl|rfl
  · rw [mul_comm (a.val.2 + c.val.2), zmod2_add_self]
  · simp [zmod2_add_self]
  · simp [zmod2_add_self]

variable {n t : ℕ}

def inside (u v : Fin t → Letter) : Prop := ∀ i, v i ≠ u i

instance (u v : Fin t → Letter) : Decidable (inside u v) := by unfold inside; infer_instance

/-- Number of deletion patterns compatible with one fixed good word. -/
lemma multiplicity (v : Fin t → Letter) :
    (Finset.univ.filter (fun u => inside u v)).card = 2^t := by
  let A (i : Fin t) := Finset.univ.erase (v i)
  have he : Finset.univ.filter (fun u => inside u v) = Fintype.piFinset A := by
    ext u
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp [inside, A, ne_comm]
  have hc (i : Fin t) : (A i).card = 2 := by
    rw [show A i = Finset.univ.erase (v i) by rfl, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, letters]
  rw [he, Fintype.card_piFinset]
  simp [hc]

/-- A pairwise orthogonal set is contained in a Lagrangian-sized set.
Here we use the character bound directly, without choosing a basis. -/
lemma affine_bound (S : Finset (Vec n)) (a : Vec n)
    (h : ∀ x ∈ S, ∀ y ∈ S, symp (x+a) (y+a) = 0) : S.card ≤ 2^n := by
  classical
  let H : Submodule (ZMod 2) (Vec n) := ⊤
  let tr (x : Vec n) : H := ⟨x+a, Submodule.mem_top⟩
  have hi : Function.Injective tr := fun _ _ he => add_right_cancel (congrArg Subtype.val he)
  have hn : ∀ x ∈ H, (∀ y ∈ H, symp x y = 0) → x = 0 := by
    intro x _ hx
    exact symp_nondeg_univ x (fun y => hx y Submodule.mem_top)
  have hc : Fintype.card H = 4^n := by
    let e : H ≃ Vec n := ⟨Subtype.val,fun x => ⟨x,Submodule.mem_top⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Fintype.card_congr e).trans (card_vec n)
  have hb := quad_symp_bound H hn n hc (S.image tr)
  have ho (x : H) (hx : x ∈ S.image tr) (y : H) (hy : y ∈ S.image tr) :
      zSign (symp x.val y.val) = 1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    exact (congrArg zSign (h u hu v hv)).trans zSign_zero
  have he : (∑ x ∈ S.image tr, ∑ y ∈ S.image tr, zSign (symp x.val y.val)) =
      ∑ _x ∈ S.image tr, ∑ _y ∈ S.image tr, (1 : ℤ) :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (ho x hx)
  rw [he] at hb
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_image_of_injective _ hi] at hb
  by_cases hs : S.card = 0
  · simp [hs]
  have hpos : (0 : ℤ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero hs
  exact_mod_cast (le_of_mul_le_mul_right hb hpos)

/-- Each deletion pattern retains at most `2^n` logical labels. -/
lemma occupancy (f : Vec n → Vec t) (hg : ∀ x, IsGood (f x))
    (hp : ∀ x y, symp (f x) (f y) = symp x y) (u : Fin t → Letter) :
    (Finset.univ.filter (fun x => inside u
      (fun i => ⟨((f x).1 i,(f x).2 i),hg x i⟩))).card ≤ 2^n := by
  let w (x : Vec n) (i : Fin t) : Letter := ⟨((f x).1 i,(f x).2 i),hg x i⟩
  let S := Finset.univ.filter fun x => inside u (w x)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  apply affine_bound S a
  intro x hx y hy
  have he : symp (f x + f a) (f y + f a) = symp (x+a) (y+a) := by
    simp only [symp_add_left, symp_add_right, hp]
  rw [← he]
  exact Finset.sum_eq_zero fun i _ => local_zero (w x i) (w y i) (w a i) (u i)
    ((Finset.mem_filter.mp hx).2 i) ((Finset.mem_filter.mp hy).2 i) ((Finset.mem_filter.mp ha).2 i)

theorem incidence (h : Labelable n t) : 4^n * 2^t ≤ 3^t * 2^n := by
  obtain ⟨f,hg,hp⟩ := h
  let w (x : Vec n) (i : Fin t) : Letter := ⟨((f x).1 i,(f x).2 i),hg x i⟩
  calc
    _ = ∑ _x : Vec n, 2^t := by rw [Finset.sum_const, Finset.card_univ, card_vec, smul_eq_mul]
    _ = ∑ x : Vec n, (Finset.univ.filter fun u => inside u (w x)).card :=
      Finset.sum_congr rfl fun x _ => (multiplicity (w x)).symm
    _ = ∑ u : Fin t → Letter, (Finset.univ.filter fun x => inside u (w x)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _u : Fin t → Letter, 2^n := Finset.sum_le_sum fun u _ => occupancy f hg hp u
    _ = _ := by simp [letters]

end Boxes

/-- Universal, not conditional on the recurrence or on any circuit template. -/
theorem Achievable.capacity {n t : ℕ} (h : Achievable n t) : 2^(t+n) ≤ 3^t := by
  apply le_of_mul_le_mul_right _ (show 0 < 2^n by positivity)
  rw [pow_add, mul_assoc, ← mul_pow, mul_comm]
  exact Boxes.incidence h.labels

theorem Achievable.rate {n t : ℕ} (h : Achievable n t) :
    Real.log 2 / Real.log (3/2) * n ≤ (t : ℝ) := by
  have hc : (2 : ℝ) ^ (t+n) ≤ 3^t := by exact_mod_cast h.capacity
  have hl := Real.log_le_log (by positivity) hc
  rw [Real.log_pow, Real.log_pow, Nat.cast_add] at hl
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.log_pos (by norm_num)),
    Real.log_div (by norm_num) (by norm_num)]
  linarith

end TDopedIC
