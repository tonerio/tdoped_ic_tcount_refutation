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

public import TDopedIC.Small
public import Mathlib.Tactic

/-!
# Isotropic covers from pairing-preserving labels

Extend the graph of the labels to a self-orthogonal subspace of the logical
and physical registers. The physical vectors over logical zero form the
orthogonal complement of the physical projection.
-/

namespace TDopedIC

open Module

/-- In characteristic two, orthogonality for the sum form means equality
of the logical and physical pairings. Extend the graph as a set first,
so that the construction requires no linearity of the labels. -/
private theorem extend_label_graph {n t : ℕ} (f : Vec n → Vec t)
    (hp : ∀ a b, symp (f a) (f b) = symp a b) :
    ∃ W : Submodule (ZMod 2) (Vec n × Vec t), (∀ a, (a, f a) ∈ W) ∧
      ∀ u, u ∈ W ↔ ∀ v ∈ W, symp u.1 v.1 = symp u.2 v.2 := by
  let C : Set (Set (Vec n × Vec t)) := {S | (∀ a, (a, f a) ∈ S) ∧
    ∀ u ∈ S, ∀ v ∈ S, symp u.1 v.1 = symp u.2 v.2}
  have hC : C.Nonempty := by
    refine ⟨Set.range (fun a => (a, f a)), fun a => ⟨a, rfl⟩, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact (hp a b).symm
  obtain ⟨S, hmax⟩ := C.toFinite.exists_maximal hC
  obtain ⟨hgraph, hiso⟩ := hmax.prop
  have hS (u : Vec n × Vec t) : u ∈ S ↔ ∀ v ∈ S, symp u.1 v.1 = symp u.2 v.2 := by
    refine ⟨hiso u, fun hu => ?_⟩
    have hinsert : insert u S ∈ C := by
      refine ⟨fun a => Set.mem_insert_of_mem _ (hgraph a), ?_⟩
      simp only [Set.forall_mem_insert]
      refine ⟨⟨by rw [symp_self, symp_self], hu⟩, fun v hv => ⟨?_, hiso v hv⟩⟩
      rw [symp_comm, hu v hv, symp_comm]
    exact hmax.le_of_ge hinsert (Set.subset_insert u S) (Set.mem_insert u S)
  -- Being the full orthogonal complement of itself makes S a submodule.
  let W : Submodule (ZMod 2) (Vec n × Vec t) :=
    { carrier := S
      zero_mem' := (hS 0).mpr fun v _ => (symp_zero_left v.1).trans (symp_zero_left v.2).symm
      add_mem' := fun {u w} hu hw => (hS (u + w)).mpr fun v hv => by
        simp only [Prod.fst_add, Prod.snd_add, symp_add_left, hiso u hu v hv, hiso w hw v hv]
      smul_mem' := fun r u hu => (hS (r • u)).mpr fun v hv => by
        simp only [Prod.smul_fst, Prod.smul_snd, symp_smul_left, hiso u hu v hv] }
  exact ⟨W, hgraph, hS⟩

private theorem finrank_vec (t : ℕ) : finrank (ZMod 2) (Vec t) = 2 * t := by
  simp only [Vec, finrank_prod, finrank_pi, Fintype.card_fin, two_mul]

/-- Identify a symplectic orthogonal complement with the dual annihilator.
This gives both the dimension sum and the double complement property. -/
private theorem symp_duality {t : ℕ} (P L : Submodule (ZMod 2) (Vec t))
    (hL : ∀ x, x ∈ L ↔ ∀ y ∈ P, symp x y = 0) :
    finrank (ZMod 2) P + finrank (ZMod 2) L = 2 * t ∧
    ∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → z ∈ P := by
  let B : LinearMap.BilinForm (ZMod 2) (Vec t) :=
    LinearMap.mk₂ (ZMod 2) symp symp_add_left symp_smul_left symp_add_right symp_smul_right
  have hB : B.Nondegenerate :=
    ⟨symp_nondeg_univ, fun x h => symp_nondeg_univ x fun y => (symp_comm x y).trans (h y)⟩
  let e := B.toDual hB
  have hmap : L.map e.toLinearMap = P.dualAnnihilator := by
    apply SetLike.ext
    intro φ
    obtain ⟨x, rfl⟩ := e.surjective φ
    rw [Submodule.mem_map_equiv, e.symm_apply_apply, hL, Submodule.mem_dualAnnihilator]
    rfl
  constructor
  · rw [← e.finrank_map_eq L, hmap, Subspace.finrank_add_finrank_dualAnnihilator_eq, finrank_vec]
  · intro z hz
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P), ← hmap,
      Submodule.mem_dualCoannihilator]
    rintro _ ⟨x, hx, rfl⟩
    exact (symp_comm x z).trans (hz x hx)

public section

/-- Pairing-preserving good labels yield an isotropic subspace whose
cosets in its orthogonal complement all have good representatives. -/
theorem isotropic_of_labels {n t : ℕ} (f : Vec n → Vec t) (hg : ∀ a, IsGood (f a))
    (hp : ∀ a b, symp (f a) (f b) = symp a b) :
    n ≤ t ∧ ∃ L : Submodule (ZMod 2) (Vec t), Module.finrank (ZMod 2) L = t - n ∧
      (∀ x ∈ L, ∀ y ∈ L, symp x y = 0) ∧
      (∀ z : Vec t, (∀ x ∈ L, symp z x = 0) → ∃ l ∈ L, IsGood (z + l)) := by
  obtain ⟨W, hgraph, hW⟩ := extend_label_graph f hp
  let p := (LinearMap.fst (ZMod 2) (Vec n) (Vec t)).domRestrict W
  let q := (LinearMap.snd (ZMod 2) (Vec n) (Vec t)).domRestrict W
  have hp_top : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.mpr fun a => ⟨⟨(a, f a), hgraph a⟩, rfl⟩
  have hq : Function.Injective q := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    refine Prod.ext ?_ hw
    apply symp_nondeg_univ
    intro a
    have h : symp w.val.1 a = symp (q w) (f a) := (hW w).mp w.property _ (hgraph a)
    rw [h, hw, symp_zero_left]
  let L := (LinearMap.ker p).map q
  have hL (x : Vec t) : x ∈ L ↔ (0, x) ∈ W := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      change w.val.1 = 0 at hw
      rw [← hw]
      exact w.property
    · exact fun hx => ⟨⟨(0, x), hx⟩, rfl, rfl⟩
  have horth (x : Vec t) : x ∈ L ↔ ∀ y ∈ LinearMap.range q, symp x y = 0 := by
    rw [hL, hW]
    constructor
    · rintro hx _ ⟨w, rfl⟩
      exact (hx w w.property).symm.trans (symp_zero_left _)
    · intro hx w hw
      exact (symp_zero_left _).trans (hx _ ⟨⟨w, hw⟩, rfl⟩).symm
  obtain ⟨hsum, hperp⟩ := symp_duality (LinearMap.range q) L horth
  -- The two dimension identities are dim W + dim L = 2t and dim W = 2n + dim L.
  rw [LinearMap.finrank_range_of_inj hq] at hsum
  have hker : finrank (ZMod 2) (LinearMap.ker p) = finrank (ZMod 2) L :=
    (Submodule.equivMapOfInjective q hq (LinearMap.ker p)).finrank_eq
  have hrank := LinearMap.finrank_range_add_finrank_ker p
  rw [hp_top, finrank_top, finrank_vec, hker] at hrank
  refine ⟨by omega, L, by omega, ?_, ?_⟩
  · intro x hx y hy
    exact (horth x).mp hx y ⟨⟨(0, y), (hL y).mp hy⟩, rfl⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := hperp z hz
    -- Subtract the lift of z from the graph point with the same logical label.
    let u : W := ⟨(p w, f (p w)), hgraph _⟩
    refine ⟨q (u - w), ⟨u - w, ?_, rfl⟩, ?_⟩
    · change p (u - w) = 0
      rw [map_sub]
      exact sub_self (p w)
    · rw [map_sub, add_sub_cancel]
      exact hg (p w)

end

end TDopedIC
