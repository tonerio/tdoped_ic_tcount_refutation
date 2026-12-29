module

public import TDopedIC.Small
public import Mathlib.Tactic

/-!
# Pauli labels forced by informational completeness

Restrict the input and output indices to zero ancillas. Surviving Paulis
retain their symplectic pairings, and their distinct data labels must
index a spanning family of matrices on the data register.
-/

namespace TDopedIC

open scoped Matrix

variable {n m : ℕ}

private def ket (m : ℕ) (s : Basis n) : Basis (n + m) :=
  fun k => if h : k.val < n then s ⟨k.val, h⟩ else false

private def block (n m : ℕ) :
    Matrix (Basis (n + m)) (Basis (n + m)) ℂ →ₗ[ℂ] Matrix (Basis n) (Basis n) ℂ where
  toFun A := A.submatrix (ket m) (ket m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma block_apply (A : Matrix (Basis (n + m)) (Basis (n + m)) ℂ) (a b : Basis n) :
    block n m A a b = A (ket m a) (ket m b) := rfl

private lemma block_outcome (L : List (Gate (n + m))) (b : Basis (n + m)) :
    block n m ((circuitMatrix L)ᴴ * Matrix.single b b (1 : ℂ) * circuitMatrix L) =
      povmElement n m L b := by
  ext a c
  rw [block_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, povmElement]
  rfl

private def dataLabel (n m : ℕ) (r : Basis (n + m) × Basis (n + m)) : Basis n × Basis n :=
  (fun i => r.1 (Fin.castAdd m i), fun i => r.2 (Fin.castAdd m i))

private def bits {k : ℕ} (r : Basis k × Basis k) : Vec k :=
  (fun i => b2z (r.1 i), fun i => b2z (r.2 i))

private lemma block_pauli (r : Basis (n + m) × Basis (n + m)) :
    block n m (pauliXZ r.1 r.2) =
      if ∀ j : Fin m, r.1 (Fin.natAdd n j) = false then
        pauliXZ (dataLabel n m r).1 (dataLabel n m r).2
      else 0 := by
  have heq (a b : Basis n) :
      ket m a = bXor (ket m b) r.1 ↔
        a = bXor b (dataLabel n m r).1 ∧ ∀ j : Fin m, r.1 (Fin.natAdd n j) = false := by
    simp [funext_iff, Fin.forall_fin_add, ket, bXor, dataLabel]
  have hchar (b : Basis n) : zChar r.2 (ket m b) = zChar (dataLabel n m r).2 b := by
    unfold zChar
    rw [Fin.prod_univ_add]
    simp [ket, dataLabel, bSign]
    rfl
  split <;> rename_i h <;> ext a b <;> simp [block_apply, pauliXZ, heq, h, hchar]

private lemma symp_dataLabel (r s : Basis (n + m) × Basis (n + m))
    (hr : ∀ j : Fin m, r.1 (Fin.natAdd n j) = false)
    (hs : ∀ j : Fin m, s.1 (Fin.natAdd n j) = false) :
    symp (bits r) (bits s) = symp (bits (dataLabel n m r)) (bits (dataLabel n m s)) := by
  unfold symp
  rw [Fin.sum_univ_add]
  conv_lhs => rhs; simp [bits, hr, hs, b2z]
  exact add_zero _

private lemma all_labels (A : Set (Basis n × Basis n))
    (h : Submodule.span ℂ (Set.range fun r : A => pauliXZ r.1.1 r.1.2) = ⊤) :
    ∀ r, r ∈ A := by
  classical
  have hc := finrank_range_le_card (R := ℂ) (fun r : A => pauliXZ r.1.1 r.1.2)
  rw [Set.finrank, h, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one,
    ← Fintype.card_prod] at hc
  intro r
  by_contra hr
  exact (Fintype.card_subtype_lt (p := fun a => a ∈ A) hr).not_ge hc

/-- A spanning family before ancilla projection supplies a good label
for every data Pauli, preserving all symplectic pairings. -/
public theorem labels_of_span {n m t : ℕ} (L : List (Gate (n + m)))
    (hic : IsInformationallyComplete n m L)
    (S : Set ((Basis (n + m) × Basis (n + m)) × Vec t))
    (hg : ∀ p ∈ S, IsGood p.2)
    (hp : ∀ p ∈ S, ∀ q ∈ S, symp p.2 q.2 =
      symp (fun i => b2z (p.1.1 i), fun i => b2z (p.1.2 i))
        (fun i => b2z (q.1.1 i), fun i => b2z (q.1.2 i)))
    (hs : ∀ b : Basis (n + m),
      (circuitMatrix L)ᴴ * Matrix.single b b (1 : ℂ) * circuitMatrix L ∈
        Submodule.span ℂ ((fun p : (Basis (n + m) × Basis (n + m)) × Vec t =>
          pauliXZ p.1.1 p.1.2) '' S)) :
    ∃ f : Vec n → Vec t, (∀ a, IsGood (f a)) ∧ (∀ a b, symp (f a) (f b) = symp a b) := by
  let A : Set (Basis n × Basis n) :=
    {r | ∃ p ∈ S, (∀ j : Fin m, p.1.1 (Fin.natAdd n j) = false) ∧ dataLabel n m p.1 = r}
  have hall : ∀ r, r ∈ A := by
    apply all_labels
    unfold IsInformationallyComplete at hic
    rw [eq_top_iff, ← hic, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    rw [← block_outcome]
    have hb := Submodule.mem_map_of_mem (f := block n m) (hs b)
    rw [Submodule.map_span] at hb
    refine Submodule.span_le.mpr ?_ hb
    rintro _ ⟨_, ⟨p, hpS, rfl⟩, rfl⟩
    rw [block_pauli p.1]
    split
    · rename_i hx
      exact Submodule.subset_span ⟨⟨dataLabel n m p.1, p, hpS, hx, rfl⟩, rfl⟩
    · exact Submodule.zero_mem _
  have lift (a : Vec n) : ∃ p ∈ S,
      (∀ j : Fin m, p.1.1 (Fin.natAdd n j) = false) ∧ bits (dataLabel n m p.1) = a := by
    obtain ⟨p, hpS, hx, hr⟩ := hall (fun i => z2b (a.1 i), fun i => z2b (a.2 i))
    exact ⟨p, hpS, hx, by simp [hr, bits, b2z_z2b]⟩
  choose p hpS hx hr using lift
  refine ⟨fun a => (p a).2, fun a => hg _ (hpS a), ?_⟩
  intro a b
  exact (hp _ (hpS a) _ (hpS b)).trans
    ((symp_dataLabel _ _ (hx a) (hx b)).trans (congrArg₂ symp (hr a) (hr b)))

end TDopedIC
