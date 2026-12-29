/-
Copyright 2026 Tonerio Research (@tonerio). Licensed under Apache-2.0.
-/
module

public import TDopedIC.Propagation
public import TDopedIC.Compress
public import TDopedIC.Isometry
public import TDopedIC.Threshold

/-!
# A finite necessary and sufficient T-count test

The quantifier over arbitrary numbers of ancillas and arbitrary circuit
lengths can be replaced by a finite binary matrix search. This criterion
is exact, unlike the sufficient averaging recurrence.
-/

@[expose] public section
namespace TDopedIC

/-- A measurement at exactly the specified number of T gates. -/
def Achievable (n t : ℕ) : Prop := ∃ (m : ℕ) (L : List (Gate (n + m))),
  WellFormed L ∧ tCount L = t ∧ IsInformationallyComplete n m L

/-- A pairing-preserving map into good labels. No linearity is assumed. -/
def Labelable (n t : ℕ) : Prop := ∃ f : Vec n → Vec t,
  (∀ a, IsGood (f a)) ∧ (∀ a b, symp (f a) (f b) = symp a b)

variable {n t : ℕ}

theorem Achievable.labels (h : Achievable n t) : Labelable n t := by
  obtain ⟨m,L,hw,rfl,hi⟩ := h
  obtain ⟨S,hs⟩ := Propagation.tracks L hw
  exact labels_of_span L hi S hs.good hs.pair hs.spans

theorem Labelable.cover (h : Labelable n t) : HasCover n t := by
  obtain ⟨f,hg,hp⟩ := h
  exact isotropic_of_labels f hg hp

/-- Exact normal form, with a deterministic finite selector. -/
theorem HasCover.selected (h : HasCover n t) : Small.Covers (Small.firstPair n t) := by
  obtain ⟨U,M,hm,hc⟩ := exists_f2_cover_of_cover h
  exact of_decide_eq_true (((Small.matrices n t).prod (Small.matrices t t)).ok
    (fun p => decide (Small.Covers p)) ⟨(U,M), decide_eq_true (show Small.Covers (U,M) from
      ⟨hm.eq,hc⟩)⟩)

theorem selected_spec (h : Small.Covers (Small.firstPair n t)) :
    WellFormed (Small.witness n t) ∧ tCount (Small.witness n t) = t ∧
      IsInformationallyComplete n t (Small.witness n t) := by
  obtain ⟨hw,ht⟩ := Small.circuit_wf_tCount (Small.firstPair n t).1 (Small.firstPair n t).2
  exact ⟨hw,ht,Small.circuit_ic _ _ h.1 h.2⟩

theorem HasCover.achievable (h : HasCover n t) : Achievable n t :=
  ⟨t, Small.witness n t, selected_spec h.selected⟩

theorem achievable_iff_cover : Achievable n t ↔ HasCover n t :=
  ⟨fun h => h.labels.cover, HasCover.achievable⟩

theorem achievable_iff_labels : Achievable n t ↔ Labelable n t :=
  ⟨Achievable.labels, fun h => h.cover.achievable⟩

theorem achievable_iff_selected : Achievable n t ↔ Small.Covers (Small.firstPair n t) :=
  ⟨fun h => h.labels.cover.selected, fun h => ⟨t, _, selected_spec h⟩⟩

/-- An IC circuit can always be replaced at the same T count by one using `t` ancillas. -/
theorem normalize_ic {m : ℕ} (L : List (Gate (n+m))) (hw : WellFormed L)
    (hi : IsInformationallyComplete n m L) :
    WellFormed (Small.witness n (tCount L)) ∧ tCount (Small.witness n (tCount L)) = tCount L ∧
      IsInformationallyComplete n (tCount L) (Small.witness n (tCount L)) :=
  selected_spec (achievable_iff_selected.mp ⟨m,L,hw,rfl,hi⟩)

/-- The universal support-counting bound, without a normal-form hypothesis. -/
theorem Achievable.volume (h : Achievable n t) : 4 ^ n ≤ 3 ^ t := by
  obtain ⟨f,hg,hp⟩ := h.labels
  have hinj : Function.Injective f := by
    intro a b he
    have hz : a + b = 0 := by
      apply symp_nondeg_univ
      intro c
      rw [symp_add_left, ← hp, ← hp b, he, zmod2_add_self]
    have hb : b + b = 0 := by ext i <;> exact zmod2_add_self _
    exact add_right_cancel (hz.trans hb.symm)
  have hc := Finset.card_le_card (s := Finset.univ.image f)
      (t := Finset.univ.filter (IsGood (t := t))) (by
    rintro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg _⟩)
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_vec, card_good] at hc

private def join {a b : ℕ} (x : Vec a) (y : Vec b) : Vec (a+b) :=
  (Fin.append x.1 y.1, Fin.append x.2 y.2)

private lemma join_good {a b : ℕ} {x : Vec a} {y : Vec b} (hx : IsGood x) (hy : IsGood y) :
    IsGood (join x y) := by
  intro i
  cases i using Fin.addCases with
  | left j => simpa [join] using hx j
  | right j => simpa [join] using hy j

private lemma join_pair {a b : ℕ} (x x' : Vec a) (y y' : Vec b) :
    symp (join x y) (join x' y') = symp x x' + symp y y' := by
  simp [join, symp, Fin.sum_univ_add]

private def left {a b : ℕ} (x : Vec (a+b)) : Vec a :=
  (fun i => x.1 (Fin.castAdd b i), fun i => x.2 (Fin.castAdd b i))

private def right {a b : ℕ} (x : Vec (a+b)) : Vec b :=
  (fun i => x.1 (Fin.natAdd a i), fun i => x.2 (Fin.natAdd a i))

/-- Independent IC measurements compose additively. -/
theorem Achievable.add {a b c d : ℕ} (h : Achievable a c) (h' : Achievable b d) :
    Achievable (a+b) (c+d) := by
  obtain ⟨f,hg,hp⟩ := h.labels
  obtain ⟨g,kg,kp⟩ := h'.labels
  apply achievable_iff_labels.mpr
  refine ⟨fun x => join (f (left x)) (g (right x)), fun _ => join_good (hg _) (kg _), ?_⟩
  intro x y
  rw [join_pair, hp, kp]
  simp only [left, right, symp, Fin.sum_univ_add]

/-- Appending unused good coordinates makes the set of T counts upward closed. -/
theorem Achievable.mono {u : ℕ} (h : Achievable n t) (hu : t ≤ u) : Achievable n u := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨f,hg,hp⟩ := h.labels
  apply achievable_iff_labels.mpr
  refine ⟨fun x => join (f x) (0 : Vec d), fun _ => join_good (hg _) (by simp [IsGood]), ?_⟩
  intro x y
  rw [join_pair, hp, symp_self, add_zero]

private def oneBit (a b : ZMod 2) : Vec 2 :=
  (![if a = 1 ∨ b = 1 then 1 else 0, b], ![b, a * b])

private lemma oneBit_good : ∀ a b, IsGood (oneBit a b) := by decide +kernel

private lemma oneBit_pair : ∀ a b c d : ZMod 2,
    symp (oneBit a b) (oneBit c d) = a*d+b*c := by decide +kernel

theorem achievable_two (n : ℕ) : Achievable n (2*n) := by
  induction n with
  | zero =>
    apply achievable_iff_labels.mpr
    exact ⟨fun _ => 0, fun _ i => Fin.elim0 i, fun _ _ => by simp [symp]⟩
  | succ n ih =>
    have h : Achievable 1 2 := by
      apply achievable_iff_labels.mpr
      exact ⟨fun x => oneBit (x.1 0) (x.2 0), fun _ => oneBit_good _ _, fun x y => by
        rw [oneBit_pair]; simp [symp]⟩
    rw [Nat.mul_succ]
    exact ih.add h

/-- The finite exact decision test. -/
def passes (n t : ℕ) : Bool := decide (Small.Covers (Small.firstPair n t))

lemma passes_iff : passes n t = true ↔ Achievable n t := by
  rw [passes, decide_eq_true_eq, achievable_iff_selected]

def candidates (n : ℕ) : Finset ℕ := (Finset.range (2*n+1)).filter (fun i => passes n i = true)

lemma candidates_nonempty (n : ℕ) : (candidates n).Nonempty :=
  ⟨2*n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),passes_iff.mpr (achievable_two n)⟩⟩

/-- An exact numerical threshold by bounded minimization, not a recurrence proxy. -/
def minimumT (n : ℕ) := (candidates n).min' (candidates_nonempty n)

theorem minimumT_achievable (n : ℕ) : Achievable n (minimumT n) := by
  have h : minimumT n ∈ candidates n := Finset.min'_mem _ _
  exact passes_iff.mp (Finset.mem_filter.mp h).2

theorem minimumT_le_two (n : ℕ) : minimumT n ≤ 2*n := by
  have h : minimumT n ∈ candidates n := Finset.min'_mem _ _
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)

/-- A sharp corrected T-count criterion with no restriction on the ancilla budget. -/
theorem exact_t_count : Achievable n t ↔ minimumT n ≤ t := by
  refine ⟨fun h => ?_, (minimumT_achievable n).mono⟩
  by_cases ht : t ≤ 2*n
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),passes_iff.mpr h⟩)
  · exact (minimumT_le_two n).trans (by omega)

theorem minimumT_subadditive (a b : ℕ) : minimumT (a+b) ≤ minimumT a + minimumT b :=
  exact_t_count.mp ((minimumT_achievable a).add (minimumT_achievable b))

theorem all_large_refutations (n : ℕ) (hn : 37 ≤ n) : minimumT n < 2*n := by
  have h : minimumT 37 ≤ 73 := exact_t_count.mp ⟨73, Small.smallCircuit, Small.smallCircuit_spec⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  have := minimumT_subadditive 37 d
  have := minimumT_le_two d
  omega

/-- Restricting the logical labels to a coordinate subspace costs no new gates. -/
theorem minimumT_mono : Monotone minimumT := by
  intro a b hab
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨f,hg,hp⟩ := (minimumT_achievable (a+d)).labels
  apply exact_t_count.mp
  apply achievable_iff_labels.mpr
  refine ⟨fun x => f (join x (0 : Vec d)), fun _ => hg _, fun x y => ?_⟩
  rw [hp, join_pair, symp_self, add_zero]

/-- The first violation is a bounded calculation; this definition does not
claim that its numerical value has been evaluated. -/
def breaks : Finset ℕ := (Finset.range 38).filter fun i => minimumT i < 2*i

lemma breaks_nonempty : breaks.Nonempty :=
  ⟨37, Finset.mem_filter.mpr ⟨by decide, all_large_refutations 37 le_rfl⟩⟩

def firstBreak : ℕ := breaks.min' breaks_nonempty

theorem firstBreak_spec : firstBreak ≤ 37 ∧ minimumT firstBreak < 2*firstBreak ∧
    ∀ n, n < firstBreak → minimumT n = 2*n := by
  have h : firstBreak ∈ breaks := Finset.min'_mem _ _
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
  have hu := Finset.mem_range.mp h1
  refine ⟨by omega,h2,fun n hn => le_antisymm (minimumT_le_two _) ?_⟩
  by_contra! hlt
  have hb : n ∈ breaks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hlt⟩
  exact hn.not_ge (Finset.min'_le _ _ hb)

/-- The first saving is one or two gates, and savings persist at every larger size. -/
theorem firstBreak_dichotomy (n : ℕ) :
    (minimumT n < 2*n ↔ firstBreak ≤ n) ∧
    (minimumT firstBreak + 1 = 2*firstBreak ∨ minimumT firstBreak + 2 = 2*firstBreak) := by
  obtain ⟨_,h,hl⟩ := firstBreak_spec
  generalize firstBreak = k at h hl ⊢
  constructor
  · constructor
    · exact fun hn => le_of_not_gt fun h' => hn.ne (hl n h')
    · intro hn
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
      have := minimumT_subadditive k d
      have := minimumT_le_two d
      omega
  · have := minimumT_mono (Nat.sub_le k 1)
    have := hl (k-1) (by omega)
    omega

end TDopedIC
