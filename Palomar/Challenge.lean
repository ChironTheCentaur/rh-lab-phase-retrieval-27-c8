/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Challenge: Phase Retrieval and Pure-State Informational Completeness with 27 Vectors in 3-Qubit `ℂ⁸`

Three self-contained Mathlib-only target theorems establishing the upper bound
`m_ℂ(8) ≤ 27 = 4 · 8 - 5 < 28 = 4d - 4` in 3-qubit Hilbert space `ℂ⁸` via an explicit 27-vector
Gaussian-integer conjugate-Vandermonde frame:

1. `PhaseRetrieval27C8Challenge.phase_retrieval_27_vectors_C8`:
   the explicit 27-vector frame `vec27C8 : Fin 27 → ℂ⁸` is phase-retrievable.
2. `PhaseRetrieval27C8Challenge.exists_phase_retrievable_frame_27_C8`:
   there exists a 27-vector phase-retrievable frame in `ℂ⁸` (`27 < 4d - 4 = 28`).
3. `PhaseRetrieval27C8Challenge.pure_state_ic_27_C8`:
   the 27 rank-one projectors of `vec27C8` are pure-state informationally complete in `ℂ⁸`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8Challenge

abbrev C8 := Fin 8 → ℂ

abbrev Mat8 := Fin 8 → Fin 8 → ℂ

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑ conj(u j) * v j` on `ℂ⁸`. -/
def hinner8 (u v : C8) : ℂ := ∑ j : Fin 8, star (u j) * v j

/-- Phaseless squared-magnitude measurement map `x ↦ (|⟨Φ r, x⟩|²)`. -/
noncomputable def phaseMeas8 {m : ℕ} (Φ : Fin m → C8) (x : C8) : Fin m → ℝ :=
  fun r => ‖hinner8 (Φ r) x‖ ^ 2

/-- A frame `Φ : Fin m → ℂ⁸` is phase-retrievable if equal phaseless measurements determine
every vector up to a global unit-modulus phase `θ ∈ ℂ` (`‖θ‖ = 1`). -/
def IsPhaseRetrievable8 {m : ℕ} (Φ : Fin m → C8) : Prop :=
  ∀ x y : C8, phaseMeas8 Φ x = phaseMeas8 Φ y → ∃ θ : ℂ, ‖θ‖ = 1 ∧ y = fun j => θ * x j

/-- Rank-one Hermitian outer product `|x⟩⟨x| = x x*` on `ℂ⁸`. -/
def outer8 (x : C8) : Mat8 := fun j k => x j * star (x k)

/-- Pure-state informationally complete (IC) rank-one measurement property in `ℂ⁸`: equal
Born-rule probabilities `|⟨Φ r, x⟩|²` uniquely determine the pure state `|x⟩⟨x|`. -/
def IsPureStateIC8 {m : ℕ} (Φ : Fin m → C8) : Prop :=
  ∀ x y : C8, phaseMeas8 Φ x = phaseMeas8 Φ y → outer8 x = outer8 y

/-- Conjugate Vandermonde vector `vand8 z = (1, z̄, z̄², …, z̄⁷) ∈ ℂ⁸`. -/
def vand8 (z : ℂ) : C8 := fun j => star z ^ (j : ℕ)

/-- The `27` explicit Gaussian-integer nodes in `ℂ`:
`15` real integers `{-7..7}` and `12` rotated nodes `(1 + 5i) s` for
`s ∈ {-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 5, 6}`. -/
def pts27C8 : Fin 27 → ℂ :=
  ![(-7 : ℂ), -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7,
    (1 + 5 * Complex.I) * (-7), (1 + 5 * Complex.I) * (-6),
    (1 + 5 * Complex.I) * (-5), (1 + 5 * Complex.I) * (-4),
    (1 + 5 * Complex.I) * (-3), (1 + 5 * Complex.I) * (-2),
    (1 + 5 * Complex.I) * (-1), (1 + 5 * Complex.I) * 1,
    (1 + 5 * Complex.I) * 3, (1 + 5 * Complex.I) * 4,
    (1 + 5 * Complex.I) * 5, (1 + 5 * Complex.I) * 6]

/-- The explicit `27`-vector phase-retrievable frame in `ℂ⁸`. -/
def vec27C8 : Fin 27 → C8 := fun r => vand8 (pts27C8 r)

/-- **Explicit 27-Vector Phase Retrieval in 3-Qubit `ℂ⁸` (`27 < 4 · 8 - 4 = 28`):**
the Gaussian-integer conjugate-Vandermonde frame `vec27C8` determines every vector in `ℂ⁸`
from its `27` phaseless magnitudes `|⟨v_r, x⟩|²` up to a global unit-modulus phase. -/
theorem phase_retrieval_27_vectors_C8 : IsPhaseRetrievable8 vec27C8 := by
  sorry

/-- **Existence Theorem (`m_ℂ(8) ≤ 27 < 28 = 4 · 8 - 4`):**
there exists a phase-retrievable frame of `27` vectors in `ℂ⁸`. -/
theorem exists_phase_retrievable_frame_27_C8 : ∃ Φ : Fin 27 → C8, IsPhaseRetrievable8 Φ := by
  sorry

/-- **3-Qubit Quantum Pure-State Informational Completeness (`27` Rank-One Measurements in `ℂ⁸`):**
the `27` rank-one measurements of `vec27C8` uniquely determine every pure state `|x⟩⟨x|` in `ℂ⁸`. -/
theorem pure_state_ic_27_C8 : IsPureStateIC8 vec27C8 := by
  sorry

end PhaseRetrieval27C8Challenge
