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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Fintype.Pi

/-!
# Definitions for t-doped Clifford+T informational completeness

Self-contained definitions of Clifford+T circuits, effective computational-basis POVMs
with stabilizer ancillas in `|0>^m`, informational completeness, the `2n` T-gate
necessity conjecture of Lo Monaco et al. (arXiv:2510.00157v2, Conjecture 2), and the
integer symplectic averaging recurrence `recBound`.
-/

@[expose] public section

namespace TDopedIC

open Matrix

/-- Generators of Clifford+T circuits on `N` qubits (`H`, `S`, `T` on one wire,
`CNOT` with control and target). -/
inductive Gate (N : ℕ)
  | H (i : Fin N)
  | S (i : Fin N)
  | T (i : Fin N)
  | CNOT (c t : Fin N)

/-- Computational basis states of `N` qubits. -/
abbrev Basis (N : ℕ) := Fin N → Bool

/-- Matrix of a single gate in the computational basis (`x` is the row, `y` the column). -/
noncomputable def gateMatrix {N : ℕ} : Gate N → Matrix (Basis N) (Basis N) ℂ
  | .H i => fun x y =>
      if (∀ j, j ≠ i → x j = y j) then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x i = true ∧ y i = true then -1 else 1)
      else 0
  | .S i => fun x y => if x = y then (if x i = true then Complex.I else 1) else 0
  | .T i => fun x y =>
      if x = y then (if x i = true then Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) else 1) else 0
  | .CNOT c t => fun x y => if x = Function.update y t (xor (y t) (y c)) then 1 else 0

/-- Number of `T` gates in a circuit. -/
def tCount {N : ℕ} (L : List (Gate N)) : ℕ :=
  (L.filter fun g => match g with | .T _ => true | _ => false).length

/-- A circuit is well formed if every `CNOT` acts on distinct control and target wires. -/
def WellFormed {N : ℕ} (L : List (Gate N)) : Prop :=
  ∀ c t, Gate.CNOT c t ∈ L → c ≠ t

/-- Unitary matrix of a circuit: gates are applied in list order, head first. -/
noncomputable def circuitMatrix {N : ℕ} (L : List (Gate N)) : Matrix (Basis N) (Basis N) ℂ :=
  L.foldl (fun M g => gateMatrix g * M) 1

/-- Effective POVM element of computational-basis outcome `b` on `n` data qubits with
`m` ancilla qubits initialized in `|0>^m`. -/
noncomputable def povmElement (n m : ℕ) (L : List (Gate (n + m))) (b : Basis (n + m)) :
    Matrix (Basis n) (Basis n) ℂ :=
  fun s s' =>
    let ket : Basis n → Basis (n + m) := fun s k =>
      if h : k.val < n then s ⟨k.val, h⟩ else false
    star (circuitMatrix L b (ket s)) * circuitMatrix L b (ket s')

/-- The effective POVM is informationally complete when its elements span all operators
on the `n`-qubit state space. -/
def IsInformationallyComplete (n m : ℕ) (L : List (Gate (n + m))) : Prop :=
  Submodule.span ℂ (Set.range (povmElement n m L)) = ⊤

/-- Necessity half of Conjecture 2 of Lo Monaco et al. (arXiv:2510.00157v2):
no `t`-doped POVM with `t < 2n` T gates is informationally complete. -/
def TwoNTGatesNecessary : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, ∀ L : List (Gate (n + m)),
    WellFormed L → tCount L < 2 * n → ¬ IsInformationallyComplete n m L

/-- Deterministic integer upper bound on the number of uncovered cosets after `k` steps
of symplectic averaging in `F_2^{2t}`. -/
def recBound (t : ℕ) : ℕ → ℕ
  | 0 => 4 ^ t - 3 ^ t
  | k + 1 =>
    let s := recBound t k
    (s * s + (2 ^ (t - k) - 2) * s) / (4 * (4 ^ (t - k) - 1))

end TDopedIC
