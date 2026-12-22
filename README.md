# Phase Retrieval and Pure-State Informational Completeness with 27 Vectors in 3-Qubit `ℂ⁸` (Lean 4)

Author: Skyler Niedzielski ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone pure-Mathlib Lean 4 (`v4.36.0`) package, 2026-12-22.

> **AI disclosure.** The Lean proofs, certificate replay engine, and verification scaffolding in this package were developed with AI assistance under the author's direction. Every proof in `Palomar/Solution.lean` and all 34 modules under `PhaseRetrieval27C8/*` is checked from scratch by the Lean 4 kernel (`#print axioms` reports strictly Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound` — zero `sorry` in proof-bearing files, zero `native_decide`, default `maxHeartbeats` and `maxRecDepth`, zero custom axioms). `Palomar/Challenge.lean` is the Palomar statement file containing three deliberate `sorry` placeholders checked against `Palomar/Solution.lean`.

## Main Formalized Theorems (`Palomar/Challenge.lean` statements; proved in `Palomar/Solution.lean`)

1. **`phase_retrieval_27_vectors_C8`**: the explicit 27-vector Gaussian-integer conjugate-Vandermonde frame `vec27C8 : Fin 27 → ℂ⁸` (`15` real integer nodes `{-7..7}` and `12` rotated-ray nodes `(1 + 5i) s` for `s ∈ {-7,-6,-5,-4,-3,-2,-1,1,3,4,5,6}`) determines every vector in `ℂ⁸` from its `27` phaseless magnitudes `|⟨v_r, x⟩|²` up to a global unit-modulus phase.
2. **`exists_phase_retrievable_frame_27_C8`**: proves the upper bound $m_{\mathbb{C}}(8) \le 27 = 4 \cdot 8 - 5 < 28 = 4d - 4$ in 3-qubit Hilbert space `ℂ⁸`.
3. **`pure_state_ic_27_C8`**: the `27` rank-one projectors of `vec27C8` are pure-state informationally complete in `ℂ⁸` (uniquely determining every pure state `|x⟩⟨x|`).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
