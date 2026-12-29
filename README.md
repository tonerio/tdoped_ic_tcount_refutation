# Exact finite T-count criterion for informationally complete measurements

Tonerio Research ([@tonerio](https://github.com/tonerio)) · Apache-2.0 · Lean 4.36.0

A single-setting measurement on `n` input qubits appends ancillas initialized in |0>, applies a well-formed Clifford+T circuit, then measures in the computational basis. Write `τ(n)` for the minimum T count for which the resulting POVM spans the full operator space. Conjecture 2 of Lo Monaco et al. ([arXiv:2510.00157](https://arxiv.org/abs/2510.00157)) predicted `τ(n) = 2n`.

**The conjecture fails, and the sharp asymptotic cost is**

$$\lim_{n\to\infty}\frac{\tau(n)}{n}=\frac{\log 2}{\log(3/2)}=1.709511\ldots.$$

Every informationally complete circuit satisfies `2^(n+t) ≤ 3^t`. The new lower bound counts the logical labels in two-symbol boxes and matches the upper rate from symplectic averaging. More precisely `τ(n) = n log(2)/log(3/2) + O(log n)` with explicit finite bounds in `minimumT_sandwich`. Lean verifies both directions. A circuit definition with 37 inputs, **73 ancillas**, and **73 T gates** uses 110 wires in all. Every `n ≥ 37` saves at least one T gate. Further certificates include `(109,199)`, `(200,356)` and `(1000,1728)`. The circuits are specified by a proved finite selector, not by expanded gate dumps.

## What is exact?

* `TDopedIC.exact_t_count`: a measurement exists at exactly `t` gates if and only if `minimumT n ≤ t`. The threshold is a bounded search on binary matrices, not a minimization over circuits. `achievable_iff_cover` proves that the isotropic covering condition is **necessary and sufficient**, even if the original circuit uses arbitrarily many ancillas. `normalize_ic` reduces the auxiliary register to `t` qubits.
* `first_recBound_violation`: `(37,73)` is the coordinatewise first violation certified by the averaging recurrence. `recBound_budget_iff` proves its precise asymptotic rate `log(2)/log(3/2)`.
* `firstBreak_dichotomy`: the actual violating input sizes form a terminal interval. At its first point the saving is one or two gates. **The numerical first point is not known here.** A separate exhaustive obstruction through seven inputs and the Lean construction put it between 8 and 37 inclusive.
* `Achievable.capacity`, `tendsto_minimumT_exact` and `sharp_t_budget`: the universal lower bound and matching limit apply to all well-formed circuits in the model, not just to the averaging construction. This does not imply that rounding the linear lower bound up gives the exact finite cost.

[REPORT.md](REPORT.md) explains the equivalence, the computational obstruction and its scope. Start with `TDopedIC/Boxes.lean`, `TDopedIC/Exact.lean` and `TDopedIC/Rate.lean` for the new public theorems, `TDopedIC/Small.lean` for the circuit and `Solution.lean` for the original refutation and recurrence threshold ([OpenProblems #893](https://github.com/BoundlessResearch/OpenProblems/pull/893)).

## Six-kernel contract

The [verification contract](KERNELS.md) pins the complete logical export across six independent checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, and `con-ron`). All six checkers must accept it and reject the unchanged proof of `TDopedIC.sharp_t_budget` when its conclusion is negated. Run `python3 verify_v6.py --self-test` for the offline seal and failure-mode tests. A full run checks the kernels themselves.

## Reproduce

Use elan, Python 3.9 or later, and a C++17 compiler (`CXX` defaults to `c++`). With the pinned dependencies available:

```sh
python3 verify_v6.py --jobs 4
```

On a fresh checkout `lake exe cache get` can populate the mathlib cache. The verifier builds with warnings as errors, audits every project declaration including private ones, runs `leanchecker` for each module, and repeats the independent searches. The umbrella module uses `--fresh` to replay its complete import closure; allow additional time and memory for this check. `--integrity-only` compares the file inventory without running proofs. The seal is a reproducibility receipt, not a signature.

Copyright 2026 Tonerio Research. See [LICENSE](LICENSE).
