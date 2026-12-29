/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Small
public import Mathlib.Tactic

/-!
# Necessary Pauli labels by backward propagation

For each T gate store two bits: the X bit at its pivot, and whether we
chose the branch that toggles Z. The second bit can only be set when the
first bit is set. The new local pairing records exactly the change of
commutation sign. The construction does not assume any special circuit form.
-/

@[expose] public section
namespace TDopedIC.Propagation
open Matrix
variable {N t : ℕ}

abbrev Word (N : ℕ) := Basis N × Basis N
abbrev Tagged (N t : ℕ) := Word N × Vec t
abbrev Mat (N : ℕ) := Matrix (Basis N) (Basis N) ℂ

def label (p : Word N) : Vec N := (fun i => b2z (p.1 i), fun i => b2z (p.2 i))

def P (p : Word N) : Mat N := pauliXZ p.1 p.2

def space (S : Set (Tagged N t)) := Submodule.span ℂ ((fun p => P p.1) '' S)

structure Tracks (L : List (Gate N)) (S : Set (Tagged N t)) : Prop where
  good : ∀ p ∈ S, IsGood p.2
  pair : ∀ p ∈ S, ∀ q ∈ S, symp p.2 q.2 = symp (label p.1) (label q.1)
  spans : ∀ b : Basis N, (circuitMatrix L)ᴴ * Matrix.single b b (1 : ℂ) * circuitMatrix L ∈ space S

lemma mem {S : Set (Tagged N t)} {p : Tagged N t} (hp : p ∈ S) : P p.1 ∈ space S :=
  Submodule.subset_span ⟨p, hp, rfl⟩

private lemma propagate {L : List (Gate N)} {S : Set (Tagged N t)} {g : Gate N}
    (h : Tracks L S) (T : Submodule ℂ (Mat N))
    (step : ∀ p ∈ S, (gateMatrix g)ᴴ * P p.1 * gateMatrix g ∈ T) (b : Basis N) :
    (circuitMatrix (g :: L))ᴴ * Matrix.single b b (1 : ℂ) * circuitMatrix (g :: L) ∈ T := by
  have go (A : Mat N) (ha : A ∈ space S) : (gateMatrix g)ᴴ * A * gateMatrix g ∈ T := by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨p,hp,rfl⟩ := hx; exact step p hp
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, add_mul]; exact T.add_mem hx hy
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact T.smul_mem _ hx
  simpa only [circuitMatrix_cons, Matrix.conjTranspose_mul, Matrix.mul_assoc] using go _ (h.spans b)

private lemma start : ∃ S : Set (Tagged N 0), Tracks ([] : List (Gate N)) S := by
  let S : Set (Tagged N 0) := {p | p.1.1 = fun _ => false}
  refine ⟨S, fun _ _ i => Fin.elim0 i, ?_, ?_⟩
  · intro p hp q hq
    change p.1.1 = _ at hp
    change q.1.1 = _ at hq
    simp [symp, label, hp, hq, b2z]
  · intro b
    let diagOnly (A : Mat N) : Mat N := fun i j => if i = j then A i j else 0
    have hdiag (A : Mat N) (hA : A ∈ Submodule.span ℂ (Set.range (P (N := N)))) :
        diagOnly A ∈ space S := by
      induction hA using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨⟨a,z⟩,rfl⟩ := hx
        by_cases h : a = fun _ => false
        · subst a
          have he : diagOnly (P ((fun _ => false),z)) = P ((fun _ => false),z) := by
            ext i j
            by_cases h : i = j <;> simp [diagOnly, P, pauliXZ, bXor_false_right, h]
          rw [he]
          exact mem (p := (((fun _ => false),z),0)) rfl
        · have he : diagOnly (P (a,z)) = 0 := by
            ext i j
            have hn : j ≠ bXor j a := by
              intro he
              apply h
              funext k
              have ht := congrFun he k
              unfold bXor at ht
              cases hj : j k <;> cases ha : a k <;> simp [hj, ha] at ht ⊢
            by_cases hij : i = j <;> simp [diagOnly, P, pauliXZ, hij, hn]
          rw [he]; exact (space S).zero_mem
      | zero => simp [show diagOnly (0 : Mat N) = 0 by ext; simp [diagOnly]]
      | add x y _ _ hx hy =>
        rw [show diagOnly (x+y) = diagOnly x + diagOnly y by
          ext i j; rw [Matrix.add_apply]; by_cases h : i = j <;> simp [diagOnly, h]]
        exact (space S).add_mem hx hy
      | smul a x _ hx =>
        rw [show diagOnly (a • x) = a • diagOnly x by
          ext i j; rw [Matrix.smul_apply]; by_cases h : i = j <;> simp [diagOnly, h]]
        exact (space S).smul_mem _ hx
    have hs : Submodule.span ℂ (Set.range (P (N := N))) = ⊤ := pauliXZ_span_top N
    have he : diagOnly (Matrix.single b b (1 : ℂ)) = Matrix.single b b (1 : ℂ) := by
      ext i j
      by_cases hij : i = j
      · simp [diagOnly, hij]
      · simp only [diagOnly, Matrix.single_apply, ite_eq_right hij]
        split_ifs <;> first | rfl | grind
    rw [circuitMatrix_nil, Matrix.conjTranspose_one, one_mul, mul_one, ← he]
    exact hdiag _ (by rw [hs]; trivial)

private lemma clifford {L : List (Gate N)} {S : Set (Tagged N t)} (h : Tracks L S)
    (g : Gate N) (f : Word N → Word N)
    (pair : ∀ p q, symp (label (f p)) (label (f q)) = symp (label p) (label q))
    (conj : ∀ p, ∃ c : ℂ, (gateMatrix g)ᴴ * P p * gateMatrix g = c • P (f p)) :
    ∃ T : Set (Tagged N t), Tracks (g :: L) T := by
  let lift (p : Tagged N t) : Tagged N t := (f p.1,p.2)
  refine ⟨lift '' S, ?_, ?_, propagate h _ ?_⟩
  · rintro _ ⟨p,hp,rfl⟩; exact h.good p hp
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    exact (h.pair p hp q hq).trans (pair _ _).symm
  · intro p hp
    obtain ⟨c,hc⟩ := conj p.1
    rw [hc]
    exact Submodule.smul_mem _ _ (mem (p := lift p) ⟨p,hp,rfl⟩)

private lemma h_step {L : List (Gate N)} {S : Set (Tagged N t)} (h : Tracks L S) (i : Fin N) :
    ∃ T : Set (Tagged N t), Tracks (.H i :: L) T := by
  refine clifford h _ (fun p => (Function.update p.1 i (p.2 i), Function.update p.2 i (p.1 i)))
    ?_ (fun p => ⟨_, gateMatrix_H_conj_pauliXZ _ _ _⟩)
  intro p q
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i <;> simp [label, hj, add_comm]

private lemma s_step {L : List (Gate N)} {S : Set (Tagged N t)} (h : Tracks L S) (i : Fin N) :
    ∃ T : Set (Tagged N t), Tracks (.S i :: L) T := by
  refine clifford h _ (fun p => (p.1, Function.update p.2 i (xor (p.2 i) (p.1 i))))
    ?_ (fun p => ⟨_, gateMatrix_S_conj_pauliXZ _ _ _⟩)
  intro p q
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [label, Function.update_self]
    cases p.1 i <;> cases p.2 i <;> cases q.1 i <;> cases q.2 i <;> decide
  · simp [label, hj]

private def flip (c t : Fin N) (x : Basis N) := Function.update x t (xor (x t) (x c))

private lemma flip_char (c t : Fin N) (z x : Basis N) :
    zChar z (flip c t x) = zChar (flip t c z) x := by
  rw [flip, flip, zChar_update_right, zChar_update_left]
  cases z t <;> cases z c <;> cases x t <;> cases x c <;> rfl

private lemma cx_step {L : List (Gate N)} {S : Set (Tagged N t)} (h : Tracks L S)
    (c d : Fin N) (hne : c ≠ d) : ∃ T : Set (Tagged N t), Tracks (.CNOT c d :: L) T := by
  refine clifford h _ (fun p => (flip c d p.1, flip d c p.2)) ?_ ?_
  · intro p q
    have hf (x z : Basis N) : zChar (flip d c z) (flip c d x) = zChar z x := by
      rw [flip_char c d, show flip d c (flip d c z) = z from cnotFun_invol d c hne.symm z]
    have he := congrArg₂ (· * ·) (hf q.1 p.2) (hf p.1 q.2)
    rw [sympSign_eq_bSign_sum, sympSign_eq_bSign_sum] at he
    have hinj : Function.Injective (fun r : ZMod 2 => bSign (z2b r)) := by
      intro a b hab
      rcases zmod2_eq_zero_or_one a with rfl|rfl <;> rcases zmod2_eq_zero_or_one b with rfl|rfl <;>
        first | rfl | norm_num [bSign_z2b] at hab
    exact hinj he
  · intro p
    refine ⟨1, ?_⟩
    rw [one_smul, gateMatrix_CNOT_conjTranspose c d hne]
    have hf (x y : Basis N) : flip c d (bXor x y) = bXor (flip c d x) (flip c d y) := by
      funext j
      by_cases hj : j = d
      · subst j
        simp only [flip, bXor, Function.update_self]
        cases x d <;> cases y d <;> cases x c <;> cases y c <;> rfl
      · simp [flip, bXor, hj]
    ext x y
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (flip c d y)]
    case h₀ => intro j _ hj; simp [gateMatrix, show j ≠ Function.update y d (xor (y d) (y c)) from hj]
    case h₁ => simp
    rw [show gateMatrix (.CNOT c d) (flip c d y) y = 1 by simp [gateMatrix, flip],
        mul_one, Matrix.mul_apply]
    simp only [gateMatrix, ite_mul, one_mul, zero_mul]
    change (∑ j, if x = flip c d j then pauliXZ p.1 p.2 j (flip c d y) else 0) = _
    rw [Finset.sum_eq_single (flip c d x)]
    · rw [show flip c d (flip c d x) = x from cnotFun_invol c d hne x, ite_eq_left_iff.mpr (by simp)]
      have hi : Function.Injective (flip c d) := Function.LeftInverse.injective
        (show Function.LeftInverse (flip c d) (flip c d) from cnotFun_invol c d hne)
      simp only [P, pauliXZ, flip_char]
      have hiff : flip c d x = bXor (flip c d y) p.1 ↔ x = bXor y (flip c d p.1) := by
        rw [← hi.eq_iff (a := flip c d x), hf,
          show flip c d (flip c d x) = x from cnotFun_invol c d hne x,
          show flip c d (flip c d y) = y from cnotFun_invol c d hne y]
      simp only [hiff]
    · intro j _ hj
      rw [ite_eq_right_iff.mpr]
      intro he
      exact False.elim (hj (by rw [he]; exact (cnotFun_invol c d hne j).symm))
    · simp

private def toggle (i : Fin N) (p : Word N) (v : Bool) : Word N :=
  (p.1, if v then bXor (bSingle i) p.2 else p.2)

private def record (i : Fin N) (p : Tagged N t) (v : Bool) : Tagged N (t+1) :=
  (toggle i p.1 v, Fin.cons (b2z (p.1.1 i)) p.2.1, Fin.cons (b2z v) p.2.2)

private lemma toggle_pair (i : Fin N) (p q : Word N) (v w : Bool) :
    symp (label (toggle i p v)) (label (toggle i q w)) =
      (b2z (p.1 i) * b2z w + b2z v * b2z (q.1 i)) + symp (label p) (label q) := by
  let term (a b : Word N) (j : Fin N) := b2z (a.1 j) * b2z (b.2 j) + b2z (a.2 j) * b2z (b.1 j)
  have h (j : Fin N) : term (toggle i p v) (toggle i q w) j =
      (if j = i then b2z (p.1 i) * b2z w + b2z v * b2z (q.1 i) else 0) + term p q j := by
    by_cases hj : j = i
    · subst j
      cases v <;> cases w <;> simp [term, toggle, bXor, bSingle]
        <;> cases p.1 i <;> cases p.2 i <;> cases q.1 i <;> cases q.2 i <;> decide
    · cases v <;> cases w <;> simp [term, toggle, bXor, bSingle, hj]
  change (∑ j, term (toggle i p v) (toggle i q w) j) = _ + ∑ j, term p q j
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

private lemma t_step {L : List (Gate N)} {S : Set (Tagged N t)} (h : Tracks L S) (i : Fin N) :
    ∃ T : Set (Tagged N (t+1)), Tracks (.T i :: L) T := by
  let T : Set (Tagged N (t+1)) := {r | ∃ p ∈ S, ∃ v : Bool, (v = true → p.1.1 i = true) ∧
    record i p v = r}
  refine ⟨T, ?_, ?_, propagate h _ ?_⟩
  · rintro _ ⟨p, hp, v, hv, rfl⟩ j
    cases j using Fin.cases with
    | zero => cases v <;> simp_all [record, b2z]
    | succ j => simpa [record] using h.good p hp j
  · rintro _ ⟨p,hp,v,_,rfl⟩ _ ⟨q,hq,w,_,rfl⟩
    change symp _ _ = symp (label (toggle i p.1 v)) (label (toggle i q.1 w))
    rw [toggle_pair, ← h.pair p hp q hq]
    simp only [record, symp, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  · intro p hp
    have hm : P p.1 ∈ space T := mem (p := record i p false) ⟨p,hp,false,by simp,rfl⟩
    have hc := pauliTGadget_conj _ _ (P p.1) (gateMatrix_T_decomp i)
      (zPow_conjTranspose _) (zPow_mul_self _)
    have hcomm : P p.1 * zPow (bSingle i) = bSign (p.1.1 i) • (zPow (bSingle i) * P p.1) := by
      rw [P, ← pauliXZ_zero_left, pauliXZ_comm_rel, zChar_false_right, one_mul, zChar_single_left]
    cases hx : p.1.1 i with
    | false =>
      rw [hx, show bSign false = 1 from rfl, one_smul] at hcomm
      rw [hc.1 hcomm]; exact hm
    | true =>
      rw [hx, show bSign true = -1 from rfl, neg_one_smul] at hcomm
      rw [hc.2 hcomm]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ hm) (Submodule.smul_mem _ _ ?_)
      rw [P, ← pauliXZ_zero_left, pauliXZ_mul, bXor_false_left]
      exact Submodule.smul_mem _ _ (mem (p := record i p true) ⟨p,hp,true,fun _ => hx,rfl⟩)

/-- A simultaneous system of Pauli lifts for all measurement outcomes. -/
theorem tracks (L : List (Gate N)) (hw : WellFormed L) :
    ∃ S : Set (Tagged N (tCount L)), Tracks L S := by
  induction L with
  | nil => exact start
  | cons g L ih =>
    obtain ⟨S,h⟩ := ih (fun c d hm => hw c d (List.mem_cons_of_mem _ hm))
    cases g with
    | H i => exact h_step h i
    | S i => exact s_step h i
    | CNOT c d => exact cx_step h c d (hw c d (by simp))
    | T i => exact t_step h i

end TDopedIC.Propagation
