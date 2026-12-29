# Proof verification contract

Tonerio Research (@tonerio) · Apache-2.0

## What is checked

`python3 verify_v6.py --jobs 4` runs the build, axiom audit, six positive and six negative checks, per-module replay and the independent computations. It requires the Lean 4.36.0 distribution with all bundled checkers. The reference platform is Linux x86-64. No hosted proof service is used.

`Audit.lean` imports all 14 project modules, including private declarations, and checks 908 module entries. The inventory has **900 distinct logical roots including 724 theorems**. The 46 named results printed for readers are not the limit of the export. The eight nonlogical entries are compiler-generated implementations: one constructor-index implementation and seven partial recursion helpers. Their exact names are pinned. The logical recursors, theorems and definitions are present. The executable implementations are not proof terms and are not submitted as mathematical definitions.

The checker runs `leanexport` on all logical roots and their dependency closure. The exact inventory digest, allowed axioms, Lean revision, target names and both NDJSON digests are pinned in `scripts/contract.json`. An export with a missing proof, unapproved axiom, partial definition or unsafe dependency is rejected. `VERIFIED_SEAL.json` binds the source files, this contract, six distinct binary hashes, verdicts, module replays and independent computation digests. Neither a checksum nor a toolchain version is a digital signature.

| Checker | Mode |
|---|---|
| Lean default | `leanchecker --from-export` |
| Lean paranoid | `leanchecker-paranoid --from-export` |
| lean4lean | `lean4lean --import` |
| nanoda | `nanoda_bin` with axiom violations fatal |
| con-leche | `con-leche --verified` |
| con-ron | `con-ron --verified` |

The six executables are resolved from the selected toolchain, not from configurable checker commands. Their formats and implementations are not assumed to have identical declaration counters. In particular, the two Lean executables use the same acceptance message. The program checks their distinct identities, not just that message.

## Reversed polarity

The last declaration is `TDopedIC.sharp_t_budget`. In a second stream its proposition `P` is changed to `Not P`, leaving its name, universe parameters, proof value and all preceding declarations unchanged. The script reuses an existing expression for `Not P` if available. Otherwise it interns one application before the final declaration. The mutation is checked structurally and the two stream hashes must differ.

Each checker must accept the positive stream and reject the negative one for a type error. Failure to launch, signal termination, timeout, parser errors, unsupported definitions and generic nonzero exit codes do not count. The checker-specific diagnostics distinguish declaration type mismatches from nanoda's definitional-equality assertion in the type checker (exit 101). The latter does not print a theorem name, so the fixed input pair and its single change matter. The other five reports must name the target. A pretty-printer fallback is not by itself a verdict.

## Offline tests

`python3 verify_v6.py --self-test` checks the seal and rejects 32 altered receipts and 24 invalid checker diagnostics. `--integrity-only` checks the file inventory and receipt without these negative tests. Neither option is a fresh proof replay. Only `--record` can write a new seal and it runs the full contract first. A replay can report different tool binary digests on another platform, but may not substitute checkers, change the exported proof or waive negative controls.

The proof checkers validate Lean declarations. They do not convert the numerical or combinatorial programs in `scripts/` into kernel proofs. See [REPORT.md](REPORT.md) for the scope of those computations.
