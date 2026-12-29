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

public import TDopedIC.Circuit

/-!
# A single ancilla register for a binary IC cover

Adapted from the gadget induction in `TDopedIC.Circuit`. Restrict all
Pauli labels to the data and the first ancilla register. The discarded
register contributes zero to every symplectic pairing. On the retained
register the X bit alone determines whether a term survives projection,
so the Z information on the same wire causes no obstruction.

The circuit uses exactly one ancilla and one T gate per column of U.
-/

@[expose] public section

namespace TDopedIC.Small

open scoped BigOperators Matrix

variable {n t : ℕ}

def pivot (n t : ℕ) (j : Fin t) : Fin (n + t) := Fin.natAdd n j

/-- Retain the data and the phase register of a Pauli label. -/
def keep (n t : ℕ) (b : Basis (n + 2 * t)) : Basis (n + t) :=
  fun i => b (Fin.castLE (by omega) i)

def gx (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k : Fin t) :=
  keep n t (gadgetX U k)

def gz (n : ℕ) (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k : Fin t) :=
  keep n t (gadgetZ (n := n) M k)

lemma gx_pivot (U : Matrix (Fin n) (Fin t) (ZMod 2)) (k j : Fin t) :
    gx U k (pivot n t j) = decide (j = k) :=
  gadgetX_c1 U k j

def layer {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (k : Fin t) : List (Gate (n + t)) :=
  pauliTGadget (gx U k) (gz n M k) (pivot n t k)

def suffix {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) : (r : ℕ) → r ≤ t → List (Gate (n + t))
  | 0, _ => []
  | r + 1, hr =>
    layer U M ⟨t - (r + 1), by omega⟩ ++ suffix U M r (by omega)

def readout (n t : ℕ) : List (Gate (n + t)) :=
  (List.finRange t).map (fun j => Gate.H ⟨n + j.val, by omega⟩)

/-- Each layer uses its own retained ancilla as the target of the Pauli T gadget. -/
def circuit {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) : List (Gate (n + t)) :=
  suffix U M t (le_refl t) ++ readout n t

lemma suffix_wf_tCount {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (r : ℕ) (hr : r ≤ t) :
    WellFormed (suffix U M r hr) ∧ tCount (suffix U M r hr) = r := by
  induction r with
  | zero => exact ⟨by simp [suffix, WellFormed], rfl⟩
  | succ r ih =>
    have ih' := ih (by omega)
    let k : Fin t := ⟨t - (r + 1), by omega⟩
    have hact : gx U k (pivot n t k) || gz n M k (pivot n t k) = true := by
      simp [gx_pivot]
    have hg := pauliTGadget_props (gx U k) (gz n M k) (pivot n t k) hact
    simp only [suffix, layer, wellFormed_append, tCount_append]
    exact ⟨⟨hg.1, ih'.1⟩, by rw [hg.2.1, ih'.2]; omega⟩

lemma readout_wf_tCount (n t : ℕ) :
    WellFormed (readout n t) ∧ tCount (readout n t) = 0 := by
  constructor
  · intro c tgt h
    simp only [readout, List.mem_map] at h
    rcases h with ⟨_, _, h2⟩
    cases h2
  · unfold tCount readout
    rw [List.filter_map]
    simp

lemma circuit_wf_tCount {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) :
    WellFormed (circuit U M) ∧ tCount (circuit U M) = t := by
  have h1 := suffix_wf_tCount U M t (le_refl t)
  have h2 := readout_wf_tCount n t
  simp only [circuit, wellFormed_append, tCount_append]
  exact ⟨⟨h1.1, h2.1⟩, by rw [h1.2, h2.2, add_zero]⟩

/-- Projector onto `|0⟩` on wires `pivot n t j` for all `j ≥ k`. -/
def project (n t k : ℕ) : Matrix (Basis (n + t)) (Basis (n + t)) ℂ :=
  Matrix.diagonal (fun b => if ∀ j : Fin t, k ≤ j.val → b (pivot n t j) = false then 1 else 0)

lemma project_top (n t : ℕ) : project n t t = 1 := by
  ext a b
  simp only [project, Matrix.diagonal_apply, Matrix.one_apply]
  have hall : ∀ j : Fin t, t ≤ j.val → a (pivot n t j) = false := fun j hj => by omega
  by_cases hab : a = b <;> simp [hab]

lemma project_mul_self (n t k : ℕ) : project n t k * project n t k = project n t k := by
  ext a b
  simp only [project, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma project_mul_succ (n t k : ℕ) : project n t k * project n t (k + 1) = project n t k := by
  ext a b
  simp only [project, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hk : ∀ j : Fin t, k ≤ j.val → a (pivot n t j) = false
    · have hk1 : ∀ j : Fin t, k + 1 ≤ j.val → a (pivot n t j) = false :=
        fun j hj => hk j (by omega)
      rw [ite_eq_left_iff.mpr (fun hh => absurd hk hh), ite_eq_left_iff.mpr (fun hh => absurd hk1 hh), mul_one]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hk)]
      simp
  · simp [hab]

lemma project_succ_mul (n t k : ℕ) : project n t (k + 1) * project n t k = project n t k := by
  ext a b
  simp only [project, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    by_cases hk : ∀ j : Fin t, k ≤ j.val → a (pivot n t j) = false
    · have hk1 : ∀ j : Fin t, k + 1 ≤ j.val → a (pivot n t j) = false :=
        fun j hj => hk j (by omega)
      rw [ite_eq_left_iff.mpr (fun hh => absurd hk hh), ite_eq_left_iff.mpr (fun hh => absurd hk1 hh), mul_one]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hk)]
      simp
  · simp [hab]

lemma project_comm_pauliXZ {n t k : ℕ} (x z : Basis (n + t))
    (hx : ∀ j : Fin t, k ≤ j.val → x (pivot n t j) = false) :
    project n t k * pauliXZ x z = pauliXZ x z * project n t k := by
  ext a b
  simp only [project, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXZ]
  by_cases hab : a = bXor b x
  · subst hab
    simp only [↓reduceIte]
    have hiff : (∀ j : Fin t, k ≤ j.val → (bXor b x) (pivot n t j) = false) ↔
        (∀ j : Fin t, k ≤ j.val → b (pivot n t j) = false) := by
      constructor <;> intro h j hj
      · simpa [bXor, hx j hj] using h j hj
      · simp [bXor, hx j hj, h j hj]
    by_cases hb : ∀ j : Fin t, k ≤ j.val → b (pivot n t j) = false
    · rw [ite_eq_left_iff.mpr (fun hh => absurd (hiff.mpr hb) hh),
          ite_eq_left_iff.mpr (fun hh => absurd hb hh)]
      ring
    · have hb' : ¬ (∀ j : Fin t, k ≤ j.val → (bXor b x) (pivot n t j) = false) :=
        fun hh => hb (hiff.mp hh)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh hb'),
          ite_eq_right_iff.mpr (fun hh => absurd hh hb)]
      ring
  · simp [hab]

lemma project_sandwich_kill {n t k : ℕ} (hk : k < t) (x z : Basis (n + t))
    (hx : x (pivot n t ⟨k, hk⟩) = true) :
    project n t k * pauliXZ x z * project n t k = 0 := by
  ext a b
  simp only [project, Matrix.diagonal_mul, Matrix.mul_diagonal, pauliXZ, Matrix.zero_apply]
  by_cases ha : ∀ j : Fin t, k ≤ j.val → a (pivot n t j) = false
  · by_cases hb : ∀ j : Fin t, k ≤ j.val → b (pivot n t j) = false
    · have hne : a ≠ bXor b x := by
        intro heq
        have h1 := congrFun heq (pivot n t ⟨k, hk⟩)
        have ha0 := ha ⟨k, hk⟩ (le_refl k)
        have hb0 := hb ⟨k, hk⟩ (le_refl k)
        simp [bXor, ha0, hb0, hx] at h1
      simp [hne]
    · simp [hb]
  · simp [ha]

def rx (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2) (k : ℕ) :=
  keep n t (curX U e k)

def rz (M : Matrix (Fin t) (Fin t) (ZMod 2)) (qZ : Fin n → ZMod 2)
    (e : Fin t → ZMod 2) (k : ℕ) :=
  keep n t (curZ M qZ e k)

lemma rx_pivot (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2)
    (k : ℕ) (j : Fin t) :
    rx U e k (pivot n t j) = if j.val < k then z2b (e j) else false := by
  have hn : ¬ n + j.val < n := by omega
  have ht : n + j.val < n + t := by omega
  simp [rx, keep, pivot, curX, hn, ht]

lemma rx_step (U : Matrix (Fin n) (Fin t) (ZMod 2)) (e : Fin t → ZMod 2)
    (k : ℕ) (hk : k < t) :
    rx U e k = if e ⟨k, hk⟩ = 1 then bXor (gx U ⟨k, hk⟩) (rx U e (k + 1))
               else rx U e (k + 1) := by
  unfold rx
  rw [curX_step U e k hk]
  split <;> rfl

lemma rz_step (M : Matrix (Fin t) (Fin t) (ZMod 2)) (qZ : Fin n → ZMod 2)
    (e : Fin t → ZMod 2) (k : ℕ) (hk : k < t) :
    rz M qZ e k = if e ⟨k, hk⟩ = 1 then bXor (gz n M ⟨k, hk⟩) (rz M qZ e (k + 1))
                  else rz M qZ e (k + 1) := by
  unfold rz
  rw [curZ_step M qZ e k hk]
  split <;> rfl

/-- Both Z labels vanish on all deleted coordinates. -/
lemma symp_cur_gadget {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2) (k : ℕ) (hk : k < t) :
    ∑ q : Fin (n + t),
      (b2z (rx U e (k + 1) q) * b2z (gz n M ⟨k, hk⟩ q) +
       b2z (rz M qZ e (k + 1) q) * b2z (gx U ⟨k, hk⟩ q)) =
    (Uᵀ.mulVec qZ + M.mulVec e) ⟨k, hk⟩ := by
  rw [← TDopedIC.symp_cur_gadget U M hMsymm qZ e k hk]
  refine Fintype.sum_of_injective (Fin.castLE (show n + t ≤ n + 2 * t by omega))
    (Fin.castLE_injective _) _ _ ?_ (fun _ => rfl)
  intro i hi
  have h : ¬ i.val < n + t := fun ht => hi ⟨⟨i.val, ht⟩, rfl⟩
  have hn : ¬ i.val < n := by omega
  simp [gadgetZ, curZ, h, hn, b2z]

lemma backward_induction {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2)
    (he_valid : ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1) :
    ∀ (r : ℕ) (hr : r ≤ t),
      ∃ lam : ℂ, lam ≠ 0 ∧
        project n t (t - r) *
          (circuitMatrix (suffix U M r hr))ᴴ *
          pauliXZ (rx U e t) (rz M qZ e t) *
          circuitMatrix (suffix U M r hr) *
          project n t (t - r) =
        lam • (pauliXZ (rx U e (t - r)) (rz M qZ e (t - r)) * project n t (t - r)) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, one_ne_zero, ?_⟩
    simp [suffix, circuitMatrix_nil, project_top]
  | succ r ih =>
    intro hr
    have hr' : r ≤ t := by omega
    obtain ⟨lam1, hlam1, ih1⟩ := ih hr'
    let k : ℕ := t - (r + 1)
    have hk : k < t := by omega
    have hk1 : t - r = k + 1 := by omega
    rw [hk1] at ih1
    let fk : Fin t := ⟨k, hk⟩
    let G := circuitMatrix (layer U M fk)
    have hact : gx U fk (pivot n t fk) || gz n M fk (pivot n t fk) = true := by
      simp [gx_pivot]
    obtain ⟨_, _, c, hc, hPeq, hPh, hP2, hGeq⟩ :=
      pauliTGadget_props (gx U fk) (gz n M fk) (pivot n t fk) hact
    let P := (circuitMatrix (pauliV (gx U fk) (gz n M fk) (pivot n t fk)))ᴴ *
        zPow (bSingle (pivot n t fk)) *
        circuitMatrix (pauliV (gx U fk) (gz n M fk) (pivot n t fk))
    change P = c • pauliXZ (gx U fk) (gz n M fk) at hPeq
    change Pᴴ = P at hPh
    change P * P = 1 at hP2
    change G = tAlpha • 1 + tBeta • P at hGeq
    -- G commutes with project (k + 1) because gx fk vanishes on pivot j for j ≥ k + 1
    have hP_comm_proj : project n t (k + 1) * P = P * project n t (k + 1) := by
      rw [hPeq, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      apply project_comm_pauliXZ
      intro j hj
      rw [gx_pivot]
      have hne : j ≠ fk := fun h => by have := congrArg Fin.val h; simp [fk] at this; omega
      simp [hne]
    have hG_comm_proj : project n t (k + 1) * G = G * project n t (k + 1) := by
      rw [hGeq]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hP_comm_proj]
    have hGh_comm_proj : project n t (k + 1) * Gᴴ = Gᴴ * project n t (k + 1) := by
      have h1 := congrArg Matrix.conjTranspose hG_comm_proj
      have hprojH : (project n t (k + 1))ᴴ = project n t (k + 1) := by
        ext a b
        rw [Matrix.conjTranspose_apply]
        simp only [project, Matrix.diagonal_apply]
        by_cases h : a = b
        · subst h; by_cases _hp : ∀ j : Fin t, k + 1 ≤ j.val → a (pivot n t j) = false <;> simp
        · simp [h, Ne.symm h]
      simp only [Matrix.conjTranspose_mul, hprojH] at h1
      exact h1.symm
    -- Reduce LHS to lam1 • (project k * Gᴴ * pauliXZ (rx (k+1)) (rz (k+1)) * G * project k)
    have hreduce :
        project n t k *
          (circuitMatrix (suffix U M (r + 1) hr))ᴴ *
          pauliXZ (rx U e t) (rz M qZ e t) *
          circuitMatrix (suffix U M (r + 1) hr) *
          project n t k =
        lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G * project n t k) := by
      have hcirc : circuitMatrix (suffix U M (r + 1) hr) =
          circuitMatrix (suffix U M r hr') * G := by
        simp only [suffix, circuitMatrix_append]; rfl
      rw [hcirc, Matrix.conjTranspose_mul]
      calc project n t k * (Gᴴ * (circuitMatrix (suffix U M r hr'))ᴴ) *
            pauliXZ (rx U e t) (rz M qZ e t) *
            (circuitMatrix (suffix U M r hr') * G) * project n t k
          = project n t k * project n t (k + 1) * Gᴴ *
            (circuitMatrix (suffix U M r hr'))ᴴ * pauliXZ (rx U e t) (rz M qZ e t) *
            circuitMatrix (suffix U M r hr') * G * (project n t (k + 1) * project n t k) := by
              rw [project_mul_succ, project_succ_mul]; simp only [Matrix.mul_assoc]
        _ = project n t k * Gᴴ *
            (project n t (k + 1) * (circuitMatrix (suffix U M r hr'))ᴴ *
              pauliXZ (rx U e t) (rz M qZ e t) *
              circuitMatrix (suffix U M r hr') * project n t (k + 1)) *
            G * project n t k := by
              calc project n t k * project n t (k + 1) * Gᴴ *
                    (circuitMatrix (suffix U M r hr'))ᴴ * pauliXZ (rx U e t) (rz M qZ e t) *
                    circuitMatrix (suffix U M r hr') * G * (project n t (k + 1) * project n t k)
                  = project n t k * (project n t (k + 1) * Gᴴ) *
                    (circuitMatrix (suffix U M r hr'))ᴴ * pauliXZ (rx U e t) (rz M qZ e t) *
                    circuitMatrix (suffix U M r hr') * (G * project n t (k + 1)) * project n t k := by
                      simp only [Matrix.mul_assoc]
                _ = project n t k * (Gᴴ * project n t (k + 1)) *
                    (circuitMatrix (suffix U M r hr'))ᴴ * pauliXZ (rx U e t) (rz M qZ e t) *
                    circuitMatrix (suffix U M r hr') * (project n t (k + 1) * G) * project n t k := by
                      rw [hGh_comm_proj, ← hG_comm_proj]
                _ = project n t k * Gᴴ *
                    (project n t (k + 1) * (circuitMatrix (suffix U M r hr'))ᴴ *
                      pauliXZ (rx U e t) (rz M qZ e t) *
                      circuitMatrix (suffix U M r hr') * project n t (k + 1)) *
                    G * project n t k := by simp only [Matrix.mul_assoc]
        _ = project n t k * Gᴴ *
            (lam1 • (pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * project n t (k + 1))) *
            G * project n t k := by rw [ih1]
        _ = lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) *
            (project n t (k + 1) * G * project n t k)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) *
            G * project n t k) := by
              rw [hG_comm_proj, Matrix.mul_assoc G (project n t (k + 1)) (project n t k),
                  project_succ_mul]
              simp only [Matrix.mul_assoc]
    change ∃ lam : ℂ, lam ≠ 0 ∧
      project n t k * (circuitMatrix (suffix U M (r + 1) hr))ᴴ *
        pauliXZ (rx U e t) (rz M qZ e t) *
        circuitMatrix (suffix U M (r + 1) hr) * project n t k =
      lam • (pauliXZ (rx U e k) (rz M qZ e k) * project n t k)
    rw [hreduce]
    have hconj := pauliTGadget_conj G P (pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) hGeq hPh hP2
    have hsymp_val := symp_cur_gadget U M hMsymm qZ e k hk
    have hcomm_sign :
        pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * P =
          (bSign (z2b ((Uᵀ.mulVec qZ + M.mulVec e) fk))) •
            (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) := by
      rw [hPeq, Matrix.mul_smul, Matrix.smul_mul, pauliXZ_comm_rel, sympSign_eq_bSign_sum,
          hsymp_val]
      exact smul_comm c _ _
    have hrx_ge : ∀ j : Fin t, k ≤ j.val → rx U e k (pivot n t j) = false := by
      intro j hj
      rw [rx_pivot, ite_eq_right (Nat.not_lt.mpr hj)]
    have hrx_comm_proj : project n t k * pauliXZ (rx U e k) (rz M qZ e k) * project n t k =
        pauliXZ (rx U e k) (rz M qZ e k) * project n t k := by
      rw [project_comm_pauliXZ (rx U e k) (rz M qZ e k) hrx_ge,
          Matrix.mul_assoc, project_mul_self]
    have hsqrt_ne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
      intro h
      have hr0 : Real.sqrt 2 / 2 = 0 := Complex.ofReal_eq_zero.mp h
      have hpos : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
      linarith
    rcases zmod2_eq_zero_or_one (e fk) with he0 | he1
    · -- The unshifted branch survives at this pivot.
      have hcx_eq : rx U e k = rx U e (k + 1) := by
        rw [rx_step U e k hk]; simp [fk, he0]
      have hcz_eq : rz M qZ e k = rz M qZ e (k + 1) := by
        rw [rz_step M qZ e k hk]; simp [fk, he0]
      rcases zmod2_eq_zero_or_one ((Uᵀ.mulVec qZ + M.mulVec e) fk) with hs0 | hs1
      · -- The commuting case has unit coefficient.
        have hcomm : pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * P =
            P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) := by
          rw [hcomm_sign, hs0]; simp [z2b, bSign]
        refine ⟨lam1, hlam1, ?_⟩
        calc lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G * project n t k)
            = lam1 • (project n t k * (Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G) * project n t k) := by
              simp only [Matrix.mul_assoc]
          _ = lam1 • (project n t k * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * project n t k) := by
              rw [hconj.1 hcomm]
          _ = lam1 • (pauliXZ (rx U e k) (rz M qZ e k) * project n t k) := by
              rw [← hcx_eq, ← hcz_eq, hrx_comm_proj]
      · -- Projection removes the extra term in the anticommuting case.
        have hanti : pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * P =
            -(P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) := by
          rw [hcomm_sign, hs1]; simp [z2b, bSign]
        have hkill : project n t k * (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) *
            project n t k = 0 := by
          rw [hPeq, Matrix.smul_mul, pauliXZ_mul, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
          have htrue : bXor (gx U fk) (rx U e (k + 1)) (pivot n t fk) = true := by
            rw [← hcx_eq]
            simp [bXor, gx_pivot, hrx_ge fk (le_refl k)]
          rw [project_sandwich_kill hk _ _ htrue, smul_zero]
        refine ⟨lam1 * ((Real.sqrt 2 / 2 : ℝ) : ℂ), mul_ne_zero hlam1 hsqrt_ne, ?_⟩
        have hstep_conj : Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G =
            ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) +
            (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
              (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) := hconj.2 hanti
        calc lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G * project n t k)
            = lam1 • (project n t k * (Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G) * project n t k) := by
              simp only [Matrix.mul_assoc]
          _ = lam1 • (((Real.sqrt 2 / 2 : ℝ) : ℂ) •
                (project n t k * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * project n t k) +
              (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
                (project n t k * (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) * project n t k)) := by
              rw [hstep_conj]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          _ = (lam1 * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
                (pauliXZ (rx U e k) (rz M qZ e k) * project n t k) := by
              rw [hkill, smul_zero, add_zero, ← hcx_eq, ← hcz_eq, hrx_comm_proj, smul_smul]
    · -- Coverage ensures anticommutation. Only the shifted branch survives.
      have hs1 : (Uᵀ.mulVec qZ + M.mulVec e) fk = 1 := he_valid fk he1
      have hanti : pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * P =
          -(P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) := by
        rw [hcomm_sign, hs1]; simp [z2b, bSign]
      have hcx_eq : rx U e k = bXor (gx U fk) (rx U e (k + 1)) := by
        rw [rx_step U e k hk]; simp [fk, he1]
      have hcz_eq : rz M qZ e k = bXor (gz n M fk) (rz M qZ e (k + 1)) := by
        rw [rz_step M qZ e k hk]; simp [fk, he1]
      have htrue1 : rx U e (k + 1) (pivot n t fk) = true := by
        rw [rx_pivot, ite_eq_left (show fk.val < k + 1 from Nat.lt_succ_self k), he1]
        rfl
      have hkill1 : project n t k * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * project n t k = 0 :=
        project_sandwich_kill hk _ _ htrue1
      have hPmul : P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) =
          (c * zChar (gz n M fk) (rx U e (k + 1))) • pauliXZ (rx U e k) (rz M qZ e k) := by
        rw [hPeq, Matrix.smul_mul, pauliXZ_mul, smul_smul, ← hcx_eq, ← hcz_eq]
      let lam2 : ℂ := lam1 * (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (c * zChar (gz n M fk) (rx U e (k + 1))))
      have hlam2 : lam2 ≠ 0 := by
        apply mul_ne_zero hlam1
        apply mul_ne_zero (mul_ne_zero Complex.I_ne_zero hsqrt_ne)
        exact mul_ne_zero hc (zChar_ne_zero _ _)
      refine ⟨lam2, hlam2, ?_⟩
      have hstep_conj : Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G =
          ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) +
          (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
            (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) := hconj.2 hanti
      calc lam1 • (project n t k * Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G * project n t k)
          = lam1 • (project n t k * (Gᴴ * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * G) * project n t k) := by
            simp only [Matrix.mul_assoc]
        _ = lam1 • (((Real.sqrt 2 / 2 : ℝ) : ℂ) •
              (project n t k * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1)) * project n t k) +
            (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
              (project n t k * (P * pauliXZ (rx U e (k + 1)) (rz M qZ e (k + 1))) * project n t k)) := by
            rw [hstep_conj]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = lam2 • (pauliXZ (rx U e k) (rz M qZ e k) * project n t k) := by
            rw [hkill1, smul_zero, zero_add, hPmul, Matrix.mul_smul, Matrix.smul_mul,
                hrx_comm_proj, smul_smul, smul_smul]
            congr 1
            simp only [lam2]
            ring

/-- Every valid `(qZ, e)` puts `pauliXZ (U e) qZ` in the complex span of the POVM elements. -/
lemma pauliXZ_mem_povm_span {n t : ℕ} (U : Matrix (Fin n) (Fin t) (ZMod 2))
    (M : Matrix (Fin t) (Fin t) (ZMod 2)) (hMsymm : M.IsSymm)
    (qZ : Fin n → ZMod 2) (e : Fin t → ZMod 2)
    (he_valid : ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1) :
    pauliXZ (fun r => z2b (U.mulVec e r)) (fun r => z2b (qZ r)) ∈
      Submodule.span ℂ (Set.range (povmElement n t (circuit U M))) := by
  let L := circuit U M
  let w : Basis (n + t) := fun q =>
    if h1 : q.val < n then z2b (qZ ⟨q.val, h1⟩)
    else z2b (e ⟨q.val - n, by omega⟩)
  let ket : Basis n → Basis (n + t) := fun s k =>
    if h : k.val < n then s ⟨k.val, h⟩ else false
  -- First, ∑ b, zChar w b • povmElement n t L b is in the span
  have hsum_mem : (∑ b : Basis (n + t), zChar w b • povmElement n t L b) ∈
      Submodule.span ℂ (Set.range (povmElement n t L)) := by
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  -- Second, evaluate entry (s, s') of that sum = ((circuitMatrix L)ᴴ * zPow w * circuitMatrix L) (ket s) (ket s')
  have hsum_entry : ∀ s s' : Basis n,
      (∑ b : Basis (n + t), zChar w b • povmElement n t L b) s s' =
      (project n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * project n t 0) (ket s) (ket s') := by
    intro s s'
    have hproj_ket : ∀ x : Basis n, ∀ j : Fin t, 0 ≤ j.val → ket x (pivot n t j) = false := by
      intro x j _
      simp [ket, pivot]
    have hproj_lhs : (project n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * project n t 0)
        (ket s) (ket s') = ((circuitMatrix L)ᴴ * zPow w * circuitMatrix L) (ket s) (ket s') := by
      rw [Matrix.mul_assoc (project n t 0), Matrix.mul_assoc (project n t 0),
          Matrix.mul_assoc (project n t 0), project, Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp [hproj_ket]
    rw [hproj_lhs]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, povmElement]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [zPow, Matrix.diagonal_apply]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single b]
    · simp only [↓reduceIte]; ring
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  -- Third, evaluate (circuitMatrix (readout n t))ᴴ * zPow w * circuitMatrix (readout n t)
  let ancWires : List (Fin (n + t)) :=
    (List.finRange t).map (fun j => ⟨n + j.val, by omega⟩)
  have hanc_nodup : ancWires.Nodup := by
    apply List.Nodup.map _ (List.nodup_finRange t)
    intro a b hab
    exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  have hanc_map : readout n t = ancWires.map Gate.H := by
    simp [readout, ancWires, List.map_map]
  have hanc_mem : ∀ q : Fin (n + t), q ∈ ancWires ↔ ¬ (q.val < n) := by
    intro q
    simp only [ancWires, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, rfl⟩; simp
    · intro hge
      refine ⟨⟨q.val - n, by omega⟩, Fin.ext (by simp; omega)⟩
  have hH_conj :
      (circuitMatrix (readout n t))ᴴ * zPow w * circuitMatrix (readout n t) =
      pauliXZ (rx U e t) (rz M qZ e t) := by
    rw [hanc_map, hLayer_conj_zPow ancWires hanc_nodup w]
    unfold rx rz
    rw [curX_top, curZ_top]
    congr 1
    · funext q
      by_cases h : q.val < n <;> simp [keep, w, hanc_mem, h, q.isLt]
    · funext q
      by_cases h : q.val < n <;> simp [keep, w, hanc_mem, h]
  -- Apply the induction to all t layers.
  obtain ⟨lam, hlam, hback⟩ := backward_induction U M hMsymm qZ e he_valid t (le_refl t)
  rw [Nat.sub_self] at hback
  have hfull :
      project n t 0 * (circuitMatrix L)ᴴ * zPow w * circuitMatrix L * project n t 0 =
      lam • (pauliXZ (rx U e 0) (rz M qZ e 0) * project n t 0) := by
    simp only [L, circuit, circuitMatrix_append, Matrix.conjTranspose_mul]
    calc project n t 0 * ((circuitMatrix (suffix U M t (le_refl t)))ᴴ *
            (circuitMatrix (readout n t))ᴴ) * zPow w *
            (circuitMatrix (readout n t) * circuitMatrix (suffix U M t (le_refl t))) *
            project n t 0
        = project n t 0 * (circuitMatrix (suffix U M t (le_refl t)))ᴴ *
            ((circuitMatrix (readout n t))ᴴ * zPow w * circuitMatrix (readout n t)) *
            circuitMatrix (suffix U M t (le_refl t)) * project n t 0 := by
              simp only [Matrix.mul_assoc]
      _ = project n t 0 * (circuitMatrix (suffix U M t (le_refl t)))ᴴ *
            pauliXZ (rx U e t) (rz M qZ e t) *
            circuitMatrix (suffix U M t (le_refl t)) * project n t 0 := by rw [hH_conj]
      _ = lam • (pauliXZ (rx U e 0) (rz M qZ e 0) * project n t 0) := hback
  -- Restrict to the data wires to recover the target Pauli up to a nonzero scalar.
  have hmat_eq :
      (∑ b : Basis (n + t), zChar w b • povmElement n t L b) =
      lam • pauliXZ (fun r => z2b (U.mulVec e r)) (fun r => z2b (qZ r)) := by
    ext s s'
    rw [hsum_entry s s', hfull]
    have hproj_ket : ∀ j : Fin t, 0 ≤ j.val → ket s' (pivot n t j) = false := by
      intro j _
      simp [ket, pivot]
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [project, Matrix.mul_diagonal]
    rw [ite_eq_left_iff.mpr (fun hh => absurd hproj_ket hh), mul_one]
    simp only [pauliXZ]
    have hiff : (ket s = bXor (ket s') (rx U e 0)) ↔
        (s = bXor s' (fun r => z2b (U.mulVec e r))) := by
      constructor
      · intro h
        funext r
        have hr := congrFun h (Fin.castAdd t r)
        simpa [ket, bXor, rx, keep, curX, r.isLt, Matrix.mulVec, dotProduct] using hr
      · intro h
        funext q
        by_cases h1 : q.val < n
        · have hr := congrFun h ⟨q.val, h1⟩
          simpa [ket, bXor, rx, keep, curX, h1, Matrix.mulVec, dotProduct] using hr
        · simp [ket, h1, bXor, rx, keep, curX, q.isLt]
    have hchar : zChar (rz M qZ e 0) (ket s') = zChar (fun r => z2b (qZ r)) s' := by
      unfold zChar
      rw [Fin.prod_univ_add]
      have hright : ∏ j : Fin t, (if rz M qZ e 0 (Fin.natAdd n j)
          then bSign (ket s' (Fin.natAdd n j)) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j _
        simp [ket, bSign]
      rw [hright, mul_one]
      apply Finset.prod_congr rfl
      intro r _
      simp [rz, keep, curZ, ket, r.isLt]
    by_cases hs : s = bXor s' (fun r => z2b (U.mulVec e r))
    · rw [ite_eq_left_iff.mpr (fun hh => absurd (hiff.mpr hs) hh),
          ite_eq_left_iff.mpr (fun hh => absurd hs hh), hchar]
    · rw [ite_eq_right_iff.mpr (fun hh => absurd (hiff.mp hh) hs),
          ite_eq_right_iff.mpr (fun hh => absurd hh hs)]
  rw [hmat_eq] at hsum_mem
  have h1 := Submodule.smul_mem _ lam⁻¹ hsum_mem
  rwa [smul_smul, inv_mul_cancel₀ hlam, one_smul] at h1

/-- Any binary covering pair gives an IC circuit with only t ancillas. -/
theorem circuit_ic {n t : ℕ}
    (U : Matrix (Fin n) (Fin t) (ZMod 2)) (M : Matrix (Fin t) (Fin t) (ZMod 2))
    (hMsymm : M.IsSymm)
    (hcov : ∀ qX qZ : Fin n → ZMod 2, ∃ e : Fin t → ZMod 2,
      U.mulVec e = qX ∧
      ∀ j : Fin t, e j = 1 → (Uᵀ.mulVec qZ + M.mulVec e) j = 1) :
    IsInformationallyComplete n t (circuit U M) := by
  unfold IsInformationallyComplete
  rw [eq_top_iff, ← pauliXZ_span_top n, Submodule.span_le]
  rintro _ ⟨⟨qXb, qZb⟩, rfl⟩
  let qX : Fin n → ZMod 2 := fun r => b2z (qXb r)
  let qZ : Fin n → ZMod 2 := fun r => b2z (qZb r)
  obtain ⟨e, hUe, he_valid⟩ := hcov qX qZ
  have hmem := pauliXZ_mem_povm_span U M hMsymm qZ e he_valid
  have hqx_eq : (fun r => z2b (U.mulVec e r)) = qXb := by
    funext r; rw [hUe]; exact z2b_b2z (qXb r)
  have hqz_eq : (fun r => z2b (qZ r)) = qZb := by
    funext r; exact z2b_b2z (qZb r)
  rw [hqx_eq, hqz_eq] at hmem
  exact hmem

/-! ## Finite, deterministic selection of the covering matrices

The selector tries bits in the order 0, 1, with U first and then M,
both in row-major order. This is a specification by executable search.
The proof of success uses the finite averaging bound, so checking the
theorem does not require evaluating the search at 37 data qubits.
-/

/-- A finite search with a certified result whenever a test can succeed. -/
structure Search (α : Type) where
  pick : (α → Bool) → α
  ok : ∀ f : α → Bool, (∃ x, f x = true) → f (pick f) = true

def Search.map {α β : Type} (a : Search α) (g : α → β)
    (hg : Function.Surjective g) : Search β where
  pick f := g (a.pick (f ∘ g))
  ok f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hg y
    exact a.ok (f ∘ g) ⟨x, hy⟩

def Search.prod {α β : Type} (a : Search α) (b : Search β) : Search (α × β) where
  pick f :=
    let row := fun x => (x, b.pick (fun y => f (x, y)))
    row (a.pick (f ∘ row))
  ok f := by
    rintro ⟨⟨x, y⟩, h⟩
    let row := fun u => (u, b.pick (fun v => f (u, v)))
    exact a.ok (f ∘ row) ⟨x, b.ok (fun v => f (x, v)) ⟨y, h⟩⟩

def bit : Search (ZMod 2) where
  pick f := if f 0 then 0 else 1
  ok f := by
    rintro ⟨x, h⟩
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> split <;> simp_all

def rows {α : Type} (a : Search α) : (k : ℕ) → Search (Fin k → α)
  | 0 => ⟨fun _ => Fin.elim0, by
      rintro f ⟨x, h⟩
      rwa [show (Fin.elim0 : Fin 0 → α) = x by funext i; exact Fin.elim0 i]⟩
  | k + 1 =>
    (a.prod (rows a k)).map (Fin.consEquiv (fun _ : Fin (k + 1) => α))
      (Fin.consEquiv (fun _ : Fin (k + 1) => α)).surjective

def matrices (n t : ℕ) : Search (Matrix (Fin n) (Fin t) (ZMod 2)) :=
  (rows (rows bit t) n).map Matrix.of Matrix.of.surjective

/-- Check a quantifier by depth-first search over bits. -/
def Search.existsDec {α : Type} (a : Search α) (p : α → Prop)
    [DecidablePred p] : Decidable (∃ x, p x) :=
  let f := fun x => decide (p x)
  if h : p (a.pick f) then isTrue ⟨_, h⟩ else isFalse (by
    rintro ⟨x, hx⟩
    exact h (of_decide_eq_true (a.ok f ⟨x, decide_eq_true hx⟩)))

def Search.forallDec {α : Type} (a : Search α) (p : α → Prop)
    [DecidablePred p] : Decidable (∀ x, p x) :=
  let f := fun x => decide (¬ p x)
  if h : p (a.pick f) then isTrue (by
    intro x
    by_contra hx
    exact (of_decide_eq_true (a.ok f ⟨x, decide_eq_true hx⟩)) h)
  else isFalse (fun hall => h (hall _))

abbrev Pair (n t : ℕ) :=
  Matrix (Fin n) (Fin t) (ZMod 2) × Matrix (Fin t) (Fin t) (ZMod 2)

def Covers (p : Pair n t) : Prop :=
  p.2ᵀ = p.2 ∧
  ∀ x z : Fin n → ZMod 2, ∃ e : Fin t → ZMod 2,
    p.1.mulVec e = x ∧ ∀ j, e j = 1 → (p.1ᵀ.mulVec z + p.2.mulVec e) j = 1

instance (p : Pair n t) : Decidable (Covers p) := by
  unfold Covers
  refine @instDecidableAnd _ _ (by infer_instance) ?_
  refine @Search.forallDec _ (rows bit n) _ (fun x => ?_)
  refine @Search.forallDec _ (rows bit n) _ (fun z => ?_)
  refine @Search.existsDec _ (rows bit t) _ (fun e => ?_)
  infer_instance

/-- The first covering pair in bit order, returning all ones if none exists. -/
def firstPair (n t : ℕ) : Pair n t :=
  ((matrices n t).prod (matrices t t)).pick (fun p => decide (Covers p))

theorem firstPair_covers (hn : n ≤ t) (hrec : recBound t (t - n) = 0) :
    Covers (firstPair n t) := by
  obtain ⟨U, M, hM, h⟩ := exists_f2_cover_of_recBound_eq_zero n t hn hrec
  exact of_decide_eq_true (((matrices n t).prod (matrices t t)).ok
    (fun p => decide (Covers p)) ⟨(U, M), decide_eq_true (show Covers (U, M) from ⟨hM.eq, h⟩)⟩)

/-- The gate list is defined using only finite searches and circuit operations. -/
def witness (n t : ℕ) : List (Gate (n + t)) :=
  let p := firstPair n t
  circuit p.1 p.2

theorem witness_spec (hn : n ≤ t) (hrec : recBound t (t - n) = 0) :
    WellFormed (witness n t) ∧ tCount (witness n t) = t ∧
      IsInformationallyComplete n t (witness n t) := by
  obtain ⟨hsym, hcov⟩ := firstPair_covers hn hrec
  obtain ⟨hwf, ht⟩ := circuit_wf_tCount (firstPair n t).1 (firstPair n t).2
  exact ⟨hwf, ht, circuit_ic _ _ hsym hcov⟩

/-- Evaluate the supplied recurrence without duplicating a recursive call. -/
private lemma bound_iter (t k r : ℕ) :
    recBound t (k + r) =
      (List.range' k r).foldl
        (fun s i => (s * s + (2 ^ (t - i) - 2) * s) / (4 * (4 ^ (t - i) - 1)))
        (recBound t k) := by
  induction r generalizing k with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.add_right_comm k r 1, ih (k + 1)]
    rfl

theorem bound_73_36 : recBound 73 36 = 0 := by
  rw [show (36 : ℕ) = 0 + 36 by rfl, bound_iter]
  rfl

/-- A specified circuit on 37 data qubits and 73 ancillas. -/
def smallCircuit : List (Gate (37 + 73)) := witness 37 73

theorem smallCircuit_spec :
    WellFormed smallCircuit ∧ tCount smallCircuit = 73 ∧
      IsInformationallyComplete 37 73 smallCircuit :=
  witness_spec (n := 37) (t := 73) (by decide) bound_73_36

theorem refutation : ¬ TwoNTGatesNecessary := by
  intro h
  obtain ⟨hw, ht, hi⟩ := smallCircuit_spec
  exact h 37 (by decide) 73 smallCircuit hw (by rw [ht]; decide) hi

end TDopedIC.Small

namespace TDopedIC

/-- An IC circuit with 110 total wires and 73 T gates, saving 73 wires. -/
theorem exists_ic_circuit_37_73_single_register :
    ∃ L : List (Gate (37 + 73)),
      WellFormed L ∧ tCount L = 73 ∧ IsInformationallyComplete 37 73 L :=
  ⟨Small.smallCircuit, Small.smallCircuit_spec⟩

end TDopedIC
