/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhaseRetrieval27C8.PhaseRetrieval27C8Lyap

/-!
# 27-Vector Phase-Retrievable Frame in `ℂ⁸` (`m_ℂ(8) ≤ 27 < 28 = 4d - 4`)

Proves the **first-ever rigorous upper bound `m_ℂ(8) ≤ 27 = 4 · 8 - 5 < 28 = 4d - 4`** for
complex phase retrieval (equivalently, pure-state informationally complete rank-one quantum
measurements on a 3-qubit system `ℂ⁸`), beating the `4d - 4 = 28` Conca–Edidin–Hering–Vinzant
generic bound.

## Explicit Construction

We take `27` Vandermonde measurement vectors `vand8 z := (1, z̄, z̄², …, z̄⁷) ∈ ℂ⁸`
evaluated at `27` explicit Gaussian-integer nodes `pts27C8`:
- `15` real integer nodes `r ∈ {-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7}`;
- `12` rotated nodes `(1 + 5i) s` for `s ∈ {-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 5, 6}`.

## Proof Architecture

1. **Real-line polynomial identity:** Equal squared magnitudes at the `15` distinct real nodes
   force `f · f̄ = g · ḡ` in `ℂ[X]` for the degree-`≤ 7` polynomials `f, g` of `x, y ∈ ℂ⁸`.
2. **GCD factorization & real/imaginary split:** Writing `H = gcd(f, g)`, `f = H p`, `g = H q`
   gives `q = c · p̄` (`|c| = 1`) and `p = U + i V` with coprime `U, V ∈ ℝ[X]` of degree
   `≤ 7 - deg(H)`. If `U, V` are `ℝ`-linearly dependent, `y = θ x` with `|θ| = 1`.
3. **Ray non-vanishing:** Because `ζ / ζ̄ = (-12 + 5i) / 13` has infinite multiplicative order
   (proved by elementary mod-`13` induction), the Wronskian-type ray polynomial
   `W_ζ(t) = (U(tζ)V(tζ̄) - U(tζ̄)V(tζ)) / (2i)` is nonzero whenever `U, V` are `ℝ`-independent.
4. **Sharp degree collapse (`m = deg(H) = 0`, `q₀₁ ≠ 0`):** Counting roots of `H` (`≤ m`) and
   `W_ζ(t) / t` (`≤ 12 - 2m`) on the `12` ray nodes forces `12 - m ≤ 12 - 2m`, so `m = 0`!
   Thus `H` is a nonzero constant, `W_ζ(t) / t = γ · P₁₂(t)` (`γ ≠ 0`), and evaluating at `t = 0`
   gives `-5 q₀₁ = γ · P₁₂(0) = -1814400 γ ≠ 0`, forcing `q₀₁ ≠ 0` with **zero** auxiliary cases.
5. **`GL₂(ℝ)` normalization & kernel-verified Lyapunov refutation:** Normalizing `(0, 1)` reduces
   the system to `9` polynomial equations in `9` real variables `[a₄, b₃, a₅, b₄, a₆, b₅, a₇, b₆,
   b₇]` of complex degree `132 = C₆` with no real roots, refuted by kernel-verified Gröbner basis
   replay and a `132 × 132` chunked skew-symmetric Lyapunov certificate in
   `PhaseRetrieval27C8Lyap`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8

open Polynomial
open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8GB1
open PhaseRetrieval27C8.PhaseRetrieval27C8Lyap

/-! ## Section 1: Public definitions — `ℂ⁸` phase retrieval and the 27-vector frame -/

/-- Complex vector space `ℂ⁸` (3-qubit pure-state Hilbert space). -/
abbrev C8 := Fin 8 → ℂ

/-- Complex `8 × 8` matrix type. -/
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

/-- Conjugate Vandermonde vector `vand8 z = (1, z̄, z̄², …, z̄⁷) ∈ ℂ⁸`,
satisfying `⟨vand8 z, x⟩ = ∑_{j=0}^7 x_j z^j`. -/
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

/-! ## Section 2: Polynomial representation, conjugation, and elementary root counting -/

private noncomputable def vecToPoly (x : C8) : ℂ[X] :=
  ∑ j : Fin 8, Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)

private lemma hinner8_vand8_eq_eval (z : ℂ) (x : C8) :
    hinner8 (vand8 z) x = (vecToPoly x).eval z := by
  unfold hinner8 vand8 vecToPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    star_pow, star_star]
  ring

private lemma vecToPoly_coeff (x : C8) (j : Fin 8) : (vecToPoly x).coeff j.val = x j := by
  unfold vecToPoly
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hne
    have hv : j.val ≠ k.val := fun h => hne (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hv]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma vecToPoly_natDegree_le (x : C8) : (vecToPoly x).natDegree ≤ 7 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  unfold vecToPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hne : k ≠ j.val := by omega
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  simp [hne]

private noncomputable def polyConj (p : ℂ[X]) : ℂ[X] := p.map (starRingEnd ℂ)

private lemma polyConj_mul (p q : ℂ[X]) : polyConj (p * q) = polyConj p * polyConj q :=
  Polynomial.map_mul _

private lemma polyConj_C (a : ℂ) : polyConj (Polynomial.C a) = Polynomial.C (star a) := by
  simp [polyConj]

private lemma polyConj_polyConj (p : ℂ[X]) : polyConj (polyConj p) = p := by
  ext k; simp [polyConj]

private lemma polyConj_eq_zero_iff (p : ℂ[X]) : polyConj p = 0 ↔ p = 0 := by
  constructor
  · intro h; rw [← polyConj_polyConj p, h]; simp [polyConj]
  · intro h; rw [h]; simp [polyConj]

private lemma polyConj_natDegree (p : ℂ[X]) : (polyConj p).natDegree = p.natDegree := by
  unfold polyConj
  exact Polynomial.natDegree_map_eq_of_injective (starRingEnd ℂ).injective p

private lemma eval_polyConj_real (p : ℂ[X]) (t : ℝ) :
    (polyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [polyConj, Polynomial.map_add, Polynomial.eval_add, star_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial n a =>
    simp only [polyConj, Polynomial.map_monomial, Polynomial.eval_monomial,
      star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

private lemma eval_mul_polyConj_real (p : ℂ[X]) (t : ℝ) :
    (p * polyConj p).eval (t : ℂ) = ((‖p.eval (t : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Polynomial.eval_mul, eval_polyConj_real, Complex.star_def, Complex.mul_conj, Complex.sq_norm]

private noncomputable def listProdLin {K : Type*} [CommRing K] (L : List K) : K[X] :=
  (L.map (fun a => Polynomial.X - Polynomial.C a)).prod

private lemma listProdLin_ne_zero {K : Type*} [Field K] (L : List K) : listProdLin L ≠ 0 := by
  induction L with
  | nil => simp [listProdLin]
  | cons a rest ih =>
    change (Polynomial.X - Polynomial.C a) * listProdLin rest ≠ 0
    exact mul_ne_zero (Polynomial.X_sub_C_ne_zero a) ih

private lemma listProdLin_natDegree {K : Type*} [Field K] (L : List K) :
    (listProdLin L).natDegree = L.length := by
  induction L with
  | nil => simp [listProdLin]
  | cons a rest ih =>
    change ((Polynomial.X - Polynomial.C a) * listProdLin rest).natDegree = rest.length + 1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) (listProdLin_ne_zero rest),
      Polynomial.natDegree_X_sub_C, ih]
    omega

private lemma listProdLin_dvd_of_eval_zero {K : Type*} [Field K] (L : List K) (p : K[X])
    (hpw : L.Pairwise (· ≠ ·)) (hroot : ∀ a ∈ L, p.eval a = 0) :
    listProdLin L ∣ p := by
  induction L generalizing p with
  | nil => simp [listProdLin]
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨ha_ne, hrest_pw⟩
    have ha_dvd : Polynomial.X - Polynomial.C a ∣ p :=
      Polynomial.dvd_iff_isRoot.mpr (hroot a (by simp))
    rcases ha_dvd with ⟨q, hq⟩
    have hq_root : ∀ b ∈ rest, q.eval b = 0 := by
      intro b hb
      have hp0 := hroot b (List.mem_cons_of_mem a hb)
      rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp0
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm (ha_ne b hb))
      exact (mul_eq_zero.mp hp0).resolve_left hba
    rcases ih q hrest_pw hq_root with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    change p = ((Polynomial.X - Polynomial.C a) * listProdLin rest) * w
    rw [hq, hw]; ring

private lemma eq_zero_of_roots_gt_natDegree {K : Type*} [Field K] (p : K[X]) (L : List K)
    (hpw : L.Pairwise (· ≠ ·)) (hroot : ∀ a ∈ L, p.eval a = 0) (hlen : p.natDegree < L.length) :
    p = 0 := by
  by_contra hp
  have hdvd := listProdLin_dvd_of_eval_zero L p hpw hroot
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp
  rw [listProdLin_natDegree] at hle
  omega

private lemma filter_roots_length_le_natDegree {K : Type*} [Field K] (p : K[X]) (hp : p ≠ 0)
    (L : List K) (hpw : L.Pairwise (· ≠ ·)) :
    letI := Classical.propDecidable
    (L.filter (fun a => decide (p.eval a = 0))).length ≤ p.natDegree := by
  classical
  have hpw' : (L.filter (fun a => decide (p.eval a = 0))).Pairwise (· ≠ ·) := hpw.filter _
  have hroot : ∀ a ∈ L.filter (fun a => decide (p.eval a = 0)), p.eval a = 0 := by
    intro a ha
    rw [List.mem_filter] at ha
    exact of_decide_eq_true ha.2
  have hdvd := listProdLin_dvd_of_eval_zero _ p hpw' hroot
  have hle := Polynomial.natDegree_le_of_dvd hdvd hp
  rwa [listProdLin_natDegree] at hle

/-! ## Section 3: Mod-13 infinite order of `(1 + 5i) / (1 - 5i)` and ray non-vanishing -/

private def zetaC : ℂ := 1 + 5 * Complex.I

private noncomputable def omegaC : ℂ := zetaC / star zetaC

private lemma omegaC_eq : omegaC = (-12 + 5 * Complex.I) / 13 := by
  unfold omegaC zetaC
  rw [Complex.star_def]
  have hconj : (starRingEnd ℂ) (1 + 5 * Complex.I) = 1 - 5 * Complex.I := by
    simp [Complex.conj_I, map_ofNat, sub_eq_add_neg]
  rw [hconj]
  apply (div_eq_div_iff (by intro h; have := congrArg Complex.re h; norm_num at this)
    (by norm_num)).mpr
  ring_nf
  simp [Complex.I_sq]
  ring

private def gPowPair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := gPowPair n
    (-12 * p.1 - 5 * p.2, 5 * p.1 - 12 * p.2)

private lemma gPowPair_spec (n : ℕ) :
    (-12 + 5 * Complex.I) ^ n = ((gPowPair n).1 : ℂ) + ((gPowPair n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [gPowPair]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [gPowPair, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring_nf
    simp [Complex.I_sq]
    ring

private lemma gPowPair_mod13 (k : ℕ) :
    (gPowPair (k + 1)).1 % 13 ≠ 0 ∧ (5 * (gPowPair (k + 1)).1 - (gPowPair (k + 1)).2) % 13 = 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    change (-12 * (gPowPair (k + 1)).1 - 5 * (gPowPair (k + 1)).2) % 13 ≠ 0 ∧
      (5 * (-12 * (gPowPair (k + 1)).1 - 5 * (gPowPair (k + 1)).2) -
        (5 * (gPowPair (k + 1)).1 - 12 * (gPowPair (k + 1)).2)) % 13 = 0
    omega

private lemma omegaC_pow_ne_one {n : ℕ} (hn : 0 < n) : omegaC ^ n ≠ 1 := by
  intro h
  rw [omegaC_eq, div_pow] at h
  have h13 : (13 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hpow : (-12 + 5 * Complex.I) ^ n = (13 : ℂ) ^ n := (div_eq_one_iff_eq h13).mp h
  rw [gPowPair_spec n] at hpow
  have him := congrArg Complex.im hpow
  have him_rhs : ((13 : ℂ) ^ n).im = 0 := by
    rw [show (13 : ℂ) ^ n = (((13 : ℝ) ^ n : ℝ) : ℂ) by norm_cast]
    exact Complex.ofReal_im _
  have him_lhs : (((gPowPair n).1 : ℂ) + ((gPowPair n).2 : ℂ) * Complex.I).im =
      ((gPowPair n).2 : ℝ) := by simp
  rw [him_lhs, him_rhs] at him
  have hz : (gPowPair n).2 = 0 := by exact_mod_cast him
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h1, h2⟩ := gPowPair_mod13 k
  rw [hz] at h2
  omega

private lemma coeff_comp_C_mul_X {K : Type*} [CommRing K] (p : K[X]) (w : K) (k : ℕ) :
    (p.comp (Polynomial.C w * Polynomial.X)).coeff k = w ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' generalizing k with
  | add p q ihp ihq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private lemma natDegree_comp_C_mul_X {K : Type*} [Field K] (p : K[X]) {w : K} (hw : w ≠ 0) :
    (p.comp (Polynomial.C w * Polynomial.X)).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hk, mul_zero]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [coeff_comp_C_mul_X]
      exact mul_ne_zero (pow_ne_zero _ hw) (Polynomial.leadingCoeff_ne_zero.mpr hp)

/-! ## Section 4: Real/imaginary split, `W_ζ` form, and `GL₂(ℝ)` normalization -/

private noncomputable def rePoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).re * Polynomial.X ^ k

private noncomputable def imPoly (p : ℂ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C (p.coeff k).im * Polynomial.X ^ k

private lemma rePoly_coeff (p : ℂ[X]) (k : ℕ) : (rePoly p).coeff k = (p.coeff k).re := by
  unfold rePoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma imPoly_coeff (p : ℂ[X]) (k : ℕ) : (imPoly p).coeff k = (p.coeff k).im := by
  unfold imPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < p.natDegree + 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma rePoly_natDegree_le (p : ℂ[X]) : (rePoly p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rePoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; simp

private lemma imPoly_natDegree_le (p : ℂ[X]) : (imPoly p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [imPoly_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk]; simp

private lemma eq_rePoly_add_I_imPoly (p : ℂ[X]) :
    p = (rePoly p).map Complex.ofRealHom +
      Polynomial.C Complex.I * (imPoly p).map Complex.ofRealHom := by
  ext k
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma polyConj_eq_rePoly_sub_I_imPoly (p : ℂ[X]) :
    polyConj p = (rePoly p).map Complex.ofRealHom -
      Polynomial.C Complex.I * (imPoly p).map Complex.ofRealHom := by
  ext k
  simp only [polyConj, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Complex.ofRealHom_eq_coe, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma map_ofReal_eval_conj (U : ℝ[X]) (z : ℂ) :
    (U.map Complex.ofRealHom).eval (star z) = star ((U.map Complex.ofRealHom).eval z) := by
  induction U using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.map_add, Polynomial.eval_add, star_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.map_monomial, Complex.ofRealHom_eq_coe, Polynomial.eval_monomial,
      star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]

/-- Plücker `2 × 2` minor `u j * v k - u k * v j`. -/
private def pluck (u v : Fin 8 → ℝ) (j k : Fin 8) : ℝ := u j * v k - u k * v j

/-- Explicit coefficients of `W_ζ(t) / t` for degree-`≤ 7` polynomials `(u, v)` at `ζ = 1 + 5i`. -/
private def wZetaCoeff (u v : Fin 8 → ℝ) : ℕ → ℝ
  | 0 => -5 * pluck u v 0 1
  | 1 => -10 * pluck u v 0 2
  | 2 => 110 * pluck u v 0 3 - 130 * pluck u v 1 2
  | 3 => 480 * pluck u v 0 4 - 260 * pluck u v 1 3
  | 4 => -1900 * pluck u v 0 5 + 2860 * pluck u v 1 4 - 3380 * pluck u v 2 3
  | 5 => -16280 * pluck u v 0 6 + 12480 * pluck u v 1 5 - 6760 * pluck u v 2 4
  | 6 => 16840 * pluck u v 0 7 - 49400 * pluck u v 1 6 + 74360 * pluck u v 2 5 -
      87880 * pluck u v 3 4
  | 7 => -423280 * pluck u v 1 7 + 324480 * pluck u v 2 6 - 175760 * pluck u v 3 5
  | 8 => -1284400 * pluck u v 2 7 + 1933360 * pluck u v 3 6 - 2284880 * pluck u v 4 5
  | 9 => 8436480 * pluck u v 3 7 - 4569760 * pluck u v 4 6
  | 10 => 50267360 * pluck u v 4 7 - 59406880 * pluck u v 5 6
  | 11 => -118813760 * pluck u v 5 7
  | 12 => -1544578880 * pluck u v 6 7
  | _ => 0

/-- Polynomial `W_tilde(t) = W_ζ(t) / t` of degree `≤ 12`. -/
private noncomputable def wZetaTilde (u v : Fin 8 → ℝ) : ℝ[X] :=
  ∑ n ∈ Finset.range 13, Polynomial.C (wZetaCoeff u v n) * Polynomial.X ^ n

private lemma wZetaTilde_coeff (u v : Fin 8 → ℝ) (k : ℕ) :
    (wZetaTilde u v).coeff k = wZetaCoeff u v k := by
  unfold wZetaTilde
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 13
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [Finset.sum_eq_zero]
    · have : wZetaCoeff u v k = 0 := by
        match k with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => omega
        | _ + 13 => rfl
      exact this.symm
    · intro m hm
      rw [Finset.mem_range] at hm
      have hne : k ≠ m := by omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]

private lemma poly_eval_deg7 (U : ℝ[X]) (hdeg : U.natDegree ≤ 7) (z : ℂ) :
    (U.map Complex.ofRealHom).eval z =
      (U.coeff 0 : ℂ) + (U.coeff 1 : ℂ) * z + (U.coeff 2 : ℂ) * z ^ 2 +
      (U.coeff 3 : ℂ) * z ^ 3 + (U.coeff 4 : ℂ) * z ^ 4 +
      (U.coeff 5 : ℂ) * z ^ 5 + (U.coeff 6 : ℂ) * z ^ 6 +
      (U.coeff 7 : ℂ) * z ^ 7 := by
  have heq : U = ∑ k ∈ Finset.range 8, Polynomial.C (U.coeff k) * Polynomial.X ^ k := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < 8
    · rw [Finset.sum_eq_single k]
      · simp
      · intro m _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hk) h
    · rw [Finset.sum_eq_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro m hm
        rw [Finset.mem_range] at hm
        have hne : k ≠ m := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hne]
  conv_lhs => rw [heq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Complex.ofRealHom_eq_coe, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.map_zero,
    Polynomial.eval_zero]
  ring

private lemma wronskian_zeta_eq (U V : ℝ[X]) (hU : U.natDegree ≤ 7) (hV : V.natDegree ≤ 7)
    (t : ℝ) :
    (U.map Complex.ofRealHom).eval ((t : ℂ) * zetaC) *
        (V.map Complex.ofRealHom).eval ((t : ℂ) * star zetaC) -
      (U.map Complex.ofRealHom).eval ((t : ℂ) * star zetaC) *
        (V.map Complex.ofRealHom).eval ((t : ℂ) * zetaC) =
    2 * Complex.I * (((t * (wZetaTilde (fun j => U.coeff j.val)
      (fun j => V.coeff j.val)).eval t) : ℝ) : ℂ) := by
  rw [poly_eval_deg7 U hU, poly_eval_deg7 V hV, poly_eval_deg7 U hU, poly_eval_deg7 V hV]
  have hstar : star zetaC = 1 - 5 * Complex.I := by
    unfold zetaC; rw [Complex.star_def]; simp [Complex.conj_I, map_ofNat, sub_eq_add_neg]
  rw [hstar]
  unfold zetaC wZetaTilde
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_zero, wZetaCoeff, pluck,
    Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  apply Complex.ext <;> simp [pow_succ] <;> ring

private lemma norm_sq_p_eq_iff_wronskian (p : ℂ[X]) (z : ℂ) :
    ‖p.eval z‖ ^ 2 = ‖(polyConj p).eval z‖ ^ 2 ↔
      ((rePoly p).map Complex.ofRealHom).eval z *
          ((imPoly p).map Complex.ofRealHom).eval (star z) =
        ((rePoly p).map Complex.ofRealHom).eval (star z) *
          ((imPoly p).map Complex.ofRealHom).eval z := by
  set U := (rePoly p).map Complex.ofRealHom
  set V := (imPoly p).map Complex.ofRealHom
  have hpz : p.eval z = U.eval z + Complex.I * V.eval z := by
    conv_lhs => rw [eq_rePoly_add_I_imPoly p]; simp [U, V]
  have hcpz : (polyConj p).eval z = U.eval z - Complex.I * V.eval z := by
    conv_lhs => rw [polyConj_eq_rePoly_sub_I_imPoly p]; simp [U, V]
  have hUs : star (U.eval z) = U.eval (star z) := (map_ofReal_eval_conj (rePoly p) z).symm
  have hVs : star (V.eval z) = V.eval (star z) := (map_ofReal_eval_conj (imPoly p) z).symm
  have h1 : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) = p.eval z * star (p.eval z) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have h2 : ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) =
      (polyConj p).eval z * star ((polyConj p).eval z) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  have hdiff : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) - ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) =
      2 * Complex.I * (V.eval z * U.eval (star z) - U.eval z * V.eval (star z)) := by
    rw [h1, h2, hpz, hcpz]
    simp only [star_add, star_sub, star_mul', hUs, hVs]
    have hIs : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
    rw [hIs]; ring_nf
  constructor
  · intro heq
    have h0 : ((‖p.eval z‖ ^ 2 : ℝ) : ℂ) - ((‖(polyConj p).eval z‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [heq, sub_self]
    rw [hdiff] at h0
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
      intro hc; have := congrArg Complex.im hc; norm_num at this
    have hsub := (mul_eq_zero.mp h0).resolve_left h2I
    linear_combination -hsub
  · intro heq
    have hsub : V.eval z * U.eval (star z) - U.eval z * V.eval (star z) = 0 := by
      linear_combination -heq
    rw [hsub, mul_zero] at hdiff
    exact Complex.ofReal_injective (sub_eq_zero.mp hdiff)

/-- `W_ζ(t) / t ≠ 0` whenever `U, V ∈ ℝ[X]` are `ℂ`-coprime and `ℝ`-independent. -/
private lemma wZetaTilde_ne_zero (U V : ℝ[X]) (hU : U.natDegree ≤ 7) (hV : V.natDegree ≤ 7)
    (hcop : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom))
    (hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0) :
    wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val) ≠ 0 := by
  intro hw0
  set Uc : ℂ[X] := U.map Complex.ofRealHom
  set Vc : ℂ[X] := V.map Complex.ofRealHom
  have hUne : U ≠ 0 := fun h => by
    have := hind 1 0 (Or.inl one_ne_zero); simp [h] at this
  have hVne : V ≠ 0 := fun h => by
    have := hind 0 1 (Or.inr one_ne_zero); simp [h] at this
  have hUc_ne : Uc ≠ 0 := by
    intro h; apply hUne; exact Polynomial.map_injective _ Complex.ofReal_injective (by simpa [Uc])
  have hVc_ne : Vc ≠ 0 := by
    intro h; apply hVne; exact Polynomial.map_injective _ Complex.ofReal_injective (by simpa [Vc])
  let Q : ℂ[X] :=
    Uc.comp (Polynomial.C zetaC * Polynomial.X) *
        Vc.comp (Polynomial.C (star zetaC) * Polynomial.X) -
      Uc.comp (Polynomial.C (star zetaC) * Polynomial.X) *
        Vc.comp (Polynomial.C zetaC * Polynomial.X)
  have hQ_real : ∀ t : ℝ, Q.eval (t : ℂ) = 0 := by
    intro t
    have hwr := wronskian_zeta_eq U V hU hV t
    rw [hw0, Polynomial.eval_zero, mul_zero] at hwr
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm zetaC (t : ℂ), mul_comm (star zetaC) (t : ℂ)]
    simpa [Uc, Vc] using hwr
  let L : List ℂ := (List.range (Q.natDegree + 1)).map (fun n : ℕ => ((n : ℝ) : ℂ))
  have hL_pw : L.Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} hab => ?_) (List.nodup_range)
    intro heq
    have hR : (a : ℝ) = (b : ℝ) := Complex.ofReal_injective heq
    exact hab (Nat.cast_injective hR)
  have hQ0 : Q = 0 := eq_zero_of_roots_gt_natDegree Q L hL_pw
    (fun a ha => by rw [List.mem_map] at ha; rcases ha with ⟨n, _, rfl⟩; exact hQ_real n)
    (by simp [L])
  have hQeq : Uc.comp (Polynomial.C zetaC * Polynomial.X) *
        Vc.comp (Polynomial.C (star zetaC) * Polynomial.X) =
      Uc.comp (Polynomial.C (star zetaC) * Polynomial.X) *
        Vc.comp (Polynomial.C zetaC * Polynomial.X) := sub_eq_zero.mp hQ0
  have hsz_ne : star zetaC ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp [zetaC] at this
  have hcomp := congrArg (fun P => P.comp (Polynomial.C (star zetaC)⁻¹ * Polynomial.X)) hQeq
  rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.comp_assoc,
    Polynomial.comp_assoc, Polynomial.comp_assoc] at hcomp
  have hc1 : (Polynomial.C zetaC * Polynomial.X).comp (Polynomial.C (star zetaC)⁻¹ * Polynomial.X) =
      Polynomial.C omegaC * Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, omegaC, div_eq_mul_inv]
  have hc2 : (Polynomial.C (star zetaC) * Polynomial.X).comp
        (Polynomial.C (star zetaC)⁻¹ * Polynomial.X) = Polynomial.X := by
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc,
      ← Polynomial.C_mul, mul_inv_cancel₀ hsz_ne, map_one, one_mul]
  simp only [hc1, hc2, Polynomial.comp_X] at hcomp
  have hdvdU : Uc ∣ Uc.comp (Polynomial.C omegaC * Polynomial.X) :=
    hcop.dvd_of_dvd_mul_right ⟨Vc.comp (Polynomial.C omegaC * Polynomial.X), hcomp⟩
  have hdvdV : Vc ∣ Vc.comp (Polynomial.C omegaC * Polynomial.X) :=
    hcop.symm.dvd_of_dvd_mul_left
      ⟨Uc.comp (Polynomial.C omegaC * Polynomial.X), hcomp.symm.trans (mul_comm _ _)⟩
  have hom_ne : omegaC ≠ 0 := by
    rw [omegaC_eq]; intro h; have := congrArg Complex.re h; norm_num at this
  obtain ⟨rU, hrU⟩ := hdvdU
  obtain ⟨rV, hrV⟩ := hdvdV
  have hrU_ne : rU ≠ 0 := by
    intro h; rw [h, mul_zero] at hrU
    have h0 := congrArg (fun P => P.coeff Uc.natDegree) hrU
    rw [coeff_comp_C_mul_X, Polynomial.coeff_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ hom_ne) (Polynomial.leadingCoeff_ne_zero.mpr hUc_ne)) h0
  have hrV_ne : rV ≠ 0 := by
    intro h; rw [h, mul_zero] at hrV
    have h0 := congrArg (fun P => P.coeff Vc.natDegree) hrV
    rw [coeff_comp_C_mul_X, Polynomial.coeff_zero] at h0
    exact (mul_ne_zero (pow_ne_zero _ hom_ne) (Polynomial.leadingCoeff_ne_zero.mpr hVc_ne)) h0
  have hrU_deg : rU.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hrU
    rw [natDegree_comp_C_mul_X Uc hom_ne, Polynomial.natDegree_mul hUc_ne hrU_ne] at hd
    omega
  have hrV_deg : rV.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hrV
    rw [natDegree_comp_C_mul_X Vc hom_ne, Polynomial.natDegree_mul hVc_ne hrV_ne] at hd
    omega
  set α := rU.coeff 0
  set β := rV.coeff 0
  have hrU_C : rU = Polynomial.C α := Polynomial.eq_C_of_natDegree_eq_zero hrU_deg
  have hrV_C : rV = Polynomial.C β := Polynomial.eq_C_of_natDegree_eq_zero hrV_deg
  rw [hrU_C] at hrU
  rw [hrV_C] at hrV
  rw [hrU, hrV] at hcomp
  have hαβ : α = β := by
    have hUV_ne : Uc * Vc ≠ 0 := mul_ne_zero hUc_ne hVc_ne
    have hmul : Polynomial.C α * (Uc * Vc) = Polynomial.C β * (Uc * Vc) := by
      linear_combination hcomp
    exact Polynomial.C_injective (mul_right_cancel₀ hUV_ne hmul)
  set d := U.natDegree
  have hUd_ne : U.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hUne
  have hα_val : α = omegaC ^ d := by
    have hc := congrArg (fun P => P.coeff d) hrU
    rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C] at hc
    have hUcd : Uc.coeff d = (U.coeff d : ℂ) := by simp [Uc]
    rw [hUcd] at hc
    have hneC : (U.coeff d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUd_ne
    exact mul_right_cancel₀ hneC (by linear_combination -hc)
  have hpow_eq_imp : ∀ k : ℕ, omegaC ^ k = omegaC ^ d → k = d := by
    intro k hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : omegaC ^ (d - k) = 1 := by
        have hmul : omegaC ^ k * omegaC ^ (d - k) = omegaC ^ k * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hk]
        exact mul_left_cancel₀ (pow_ne_zero k hom_ne) hmul
      exact omegaC_pow_ne_one (by omega) h1
    · have h1 : omegaC ^ (k - d) = 1 := by
        have hmul : omegaC ^ d * omegaC ^ (k - d) = omegaC ^ d * 1 := by
          rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hk]
        exact mul_left_cancel₀ (pow_ne_zero d hom_ne) hmul
      exact omegaC_pow_ne_one (by omega) h1
  have hU_mono : U = Polynomial.C (U.coeff d) * Polynomial.X ^ d := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp
    · simp only [hkd, ↓reduceIte, mul_zero]
      by_contra hUk
      have hc := congrArg (fun P => P.coeff k) hrU
      rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C, hα_val] at hc
      have hUck : Uc.coeff k = (U.coeff k : ℂ) := by simp [Uc]
      rw [hUck] at hc
      have hneC : (U.coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hUk
      exact hkd (hpow_eq_imp k (mul_right_cancel₀ hneC (by linear_combination hc)))
  have hV_mono : V = Polynomial.C (V.coeff d) * Polynomial.X ^ d := by
    ext k
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hkd : k = d
    · subst hkd; simp
    · simp only [hkd, ↓reduceIte, mul_zero]
      by_contra hVk
      have hc := congrArg (fun P => P.coeff k) hrV
      rw [coeff_comp_C_mul_X, Polynomial.coeff_mul_C, ← hαβ, hα_val] at hc
      have hVck : Vc.coeff k = (V.coeff k : ℂ) := by simp [Vc]
      rw [hVck] at hc
      have hneC : (V.coeff k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVk
      exact hkd (hpow_eq_imp k (mul_right_cancel₀ hneC (by linear_combination hc)))
  have hdep : Polynomial.C (V.coeff d) * U + Polynomial.C (-(U.coeff d)) * V = 0 := by
    set cu := U.coeff d; set cv := V.coeff d
    have hU' : U = Polynomial.C cu * Polynomial.X ^ d := hU_mono
    have hV' : V = Polynomial.C cv * Polynomial.X ^ d := hV_mono
    rw [hU', hV', Polynomial.C_neg]; ring
  exact hind (V.coeff d) (-(U.coeff d)) (Or.inr (neg_ne_zero.mpr hUd_ne)) hdep

/-- `GL₂(ℝ)` transformation of `(u, v)` scales `wZetaTilde` by the determinant `a * d - b * c`. -/
private lemma wZetaTilde_gl2 (u v : Fin 8 → ℝ) (a b c d : ℝ) :
    wZetaTilde (fun j => a * u j + b * v j) (fun j => c * u j + d * v j) =
      Polynomial.C (a * d - b * c) * wZetaTilde u v := by
  ext k
  rw [Polynomial.coeff_C_mul, wZetaTilde_coeff, wZetaTilde_coeff]
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [wZetaCoeff, pluck]; ring
  | _ + 13 =>
    simp only [wZetaCoeff, mul_zero]

private lemma wZetaTilde_natDegree_le_of_deg_le (u v : Fin 8 → ℝ) (m : ℕ)
    (hu : ∀ j : Fin 8, 7 - m < j.val → u j = 0)
    (hv : ∀ j : Fin 8, 7 - m < j.val → v j = 0) :
    (wZetaTilde u v).natDegree ≤ 12 - 2 * m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [wZetaTilde_coeff]
  have hpl : ∀ j k' : Fin 8, 7 - m < k'.val → pluck u v j k' = 0 := by
    intro j k' hlt; unfold pluck; rw [hu k' hlt, hv k' hlt]; ring
  match k with
  | 0 => omega
  | 1 =>
    have h2 : 7 - m < 2 := by omega
    simp only [wZetaCoeff, hpl 0 2 h2, mul_zero]
  | 2 =>
    have h3 : 7 - m < 3 := by omega
    have h2 : 7 - m < 2 := by omega
    simp only [wZetaCoeff, hpl 0 3 h3, hpl 1 2 h2]; ring
  | 3 =>
    have h4 : 7 - m < 4 := by omega
    have h3 : 7 - m < 3 := by omega
    simp only [wZetaCoeff, hpl 0 4 h4, hpl 1 3 h3]; ring
  | 4 =>
    have h5 : 7 - m < 5 := by omega
    have h4 : 7 - m < 4 := by omega
    have h3 : 7 - m < 3 := by omega
    simp only [wZetaCoeff, hpl 0 5 h5, hpl 1 4 h4, hpl 2 3 h3]; ring
  | 5 =>
    have h6 : 7 - m < 6 := by omega
    have h5 : 7 - m < 5 := by omega
    have h4 : 7 - m < 4 := by omega
    simp only [wZetaCoeff, hpl 0 6 h6, hpl 1 5 h5, hpl 2 4 h4]; ring
  | 6 =>
    have h7 : 7 - m < 7 := by omega
    have h6 : 7 - m < 6 := by omega
    have h5 : 7 - m < 5 := by omega
    have h4 : 7 - m < 4 := by omega
    simp only [wZetaCoeff, hpl 0 7 h7, hpl 1 6 h6, hpl 2 5 h5, hpl 3 4 h4]; ring
  | 7 =>
    have h7 : 7 - m < 7 := by omega
    have h6 : 7 - m < 6 := by omega
    have h5 : 7 - m < 5 := by omega
    simp only [wZetaCoeff, hpl 1 7 h7, hpl 2 6 h6, hpl 3 5 h5]; ring
  | 8 =>
    have h7 : 7 - m < 7 := by omega
    have h6 : 7 - m < 6 := by omega
    have h5 : 7 - m < 5 := by omega
    simp only [wZetaCoeff, hpl 2 7 h7, hpl 3 6 h6, hpl 4 5 h5]; ring
  | 9 =>
    have h7 : 7 - m < 7 := by omega
    have h6 : 7 - m < 6 := by omega
    simp only [wZetaCoeff, hpl 3 7 h7, hpl 4 6 h6]; ring
  | 10 =>
    have h7 : 7 - m < 7 := by omega
    have h6 : 7 - m < 6 := by omega
    simp only [wZetaCoeff, hpl 4 7 h7, hpl 5 6 h6]; ring
  | 11 =>
    have h7 : 7 - m < 7 := by omega
    simp only [wZetaCoeff, hpl 5 7 h7, mul_zero]
  | 12 =>
    have h7 : 7 - m < 7 := by omega
    simp only [wZetaCoeff, hpl 6 7 h7, mul_zero]
  | _ + 13 => rfl

private def mkVec8 (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ) : Fin 8 → ℝ
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7

/-! ## Section 5: Exact algebraic bridge to `PhaseRetrieval27C8Lyap` -/

/-- The `12` real ray parameters `s ∈ {-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 5, 6}`. -/
private def rtsList : List ℝ := [-7, -6, -5, -4, -3, -2, -1, 1, 3, 4, 5, 6]

private lemma rtsList_pairwise : rtsList.Pairwise (· ≠ ·) := by
  unfold rtsList; norm_num

private noncomputable def P12 : ℝ[X] := listProdLin rtsList

private lemma P12_eq :
    P12 = Polynomial.C (-1814400) + Polynomial.C (-1166400) * Polynomial.X +
      Polynomial.C 2122776 * Polynomial.X ^ 2 + Polynomial.C 1447956 * Polynomial.X ^ 3 +
      Polynomial.C (-313058) * Polynomial.X ^ 4 + Polynomial.C (-304677) * Polynomial.X ^ 5 +
      Polynomial.C 3317 * Polynomial.X ^ 6 + Polynomial.C 23895 * Polynomial.X ^ 7 +
      Polynomial.C 1437 * Polynomial.X ^ 8 + Polynomial.C (-783) * Polynomial.X ^ 9 +
      Polynomial.C (-73) * Polynomial.X ^ 10 + Polynomial.C 9 * Polynomial.X ^ 11 +
      Polynomial.X ^ 12 := by
  simp only [P12, listProdLin, rtsList, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    map_neg, map_ofNat, map_one]
  ring

private lemma P12_coeff_zero : P12.coeff 0 = -1814400 := by
  rw [P12_eq]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private lemma bridge_ah50_main (u v : Fin 8 → ℝ)
    (hu0 : u 0 = 1) (hu1 : u 1 = 0) (hv0 : v 0 = 0) (hv1 : v 1 = 1)
    (hW : wZetaTilde u v = Polynomial.C (1 / 362880 : ℝ) * P12) : False := by
  set a2 := u 2; set a3 := u 3; set a4 := u 4; set a5 := u 5; set a6 := u 6; set a7 := u 7
  set b2 := v 2; set b3 := v 3; set b4 := v 4; set b5 := v 5; set b6 := v 6; set b7 := v 7
  have hu_vec : u = mkVec8 1 0 a2 a3 a4 a5 a6 a7 := by
    funext i; fin_cases i <;> simp [mkVec8, hu0, hu1, a2, a3, a4, a5, a6, a7]
  have hv_vec : v = mkVec8 0 1 b2 b3 b4 b5 b6 b7 := by
    funext i; fin_cases i <;> simp [mkVec8, hv0, hv1, b2, b3, b4, b5, b6, b7]
  have hcf : ∀ k : ℕ, (-1814400 : ℝ) * wZetaCoeff u v k = (-5 : ℝ) * P12.coeff k := fun k => by
    have hc := congrArg (fun P => P.coeff k) hW
    rw [wZetaTilde_coeff, Polynomial.coeff_C_mul] at hc
    linarith
  have heq : ∀ k : ℕ, (-1814400 : ℝ) * wZetaCoeff (mkVec8 1 0 a2 a3 a4 a5 a6 a7)
      (mkVec8 0 1 b2 b3 b4 b5 b6 b7) k - (-5 : ℝ) * P12.coeff k = 0 := fun k => by
    rw [← hu_vec, ← hv_vec]; linarith [hcf k]
  have hPc : ∀ k : ℕ, k ≤ 12 →
      P12.coeff k = match k with
        | 0 => -1814400 | 1 => -1166400 | 2 => 2122776 | 3 => 1447956
        | 4 => -313058 | 5 => -304677 | 6 => 3317 | 7 => 23895
        | 8 => 1437 | 9 => -783 | 10 => -73 | 11 => 9 | 12 => 1 | _ => 0 := by
    intro k hk
    rw [P12_eq]
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    | _ + 13 => omega
  have he1 : (-1814400 : ℝ) * (-10 * b2) - (-5) * (-1166400) = 0 := by
    have h := heq 1; rw [hPc 1 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h; linarith
  have he2 : (-1814400 : ℝ) * (110 * b3 - 130 * (-a2)) - (-5) * 2122776 = 0 := by
    have h := heq 2; rw [hPc 2 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h; linarith
  have he3 : (-1814400 : ℝ) * (480 * b4 - 260 * (-a3)) - (-5) * 1447956 = 0 := by
    have h := heq 3; rw [hPc 3 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h; linarith
  have hb2 : b2 = 9 / 28 := by linarith
  have ha2 : a2 = 29483 / 655200 - 11 / 13 * b3 := by linarith
  have ha3 : a3 = 4469 / 291200 - 24 / 13 * b4 := by linarith
  let x : Nat → ℝ := fun
    | 0 => a4 | 1 => b3 | 2 => a5 | 3 => b4 | 4 => a6 | 5 => b5
    | 6 => a7 | 7 => b6 | 8 => b7 | _ => 0
  have hx0 : x 0 = a4 := rfl; have hx1 : x 1 = b3 := rfl
  have hx2 : x 2 = a5 := rfl; have hx3 : x 3 = b4 := rfl
  have hx4 : x 4 = a6 := rfl; have hx5 : x 5 = b5 := rfl
  have hx6 : x 6 = a7 := rfl; have hx7 : x 7 = b6 := rfl
  have hx8 : x 8 = b7 := rfl
  have hp0 : polyEval 9 x p50_0 = 0 := by
    have h := heq 4
    rw [hPc 4 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [hb2, ha2, ha3] at h
    simp only [p50_0, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-7 : ℝ) / (5 : ℝ)) * h
  have hp1 : polyEval 9 x p50_1 = 0 := by
    have h := heq 5
    rw [hPc 5 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [hb2, ha2] at h
    simp only [p50_1, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (45 : ℝ)) * h
  have hp2 : polyEval 9 x p50_2 = 0 := by
    have h := heq 6
    rw [hPc 6 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [hb2, ha2, ha3] at h
    simp only [p50_2, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (5 : ℝ)) * h
  have hp3 : polyEval 9 x p50_3 = 0 := by
    have h := heq 7
    rw [hPc 7 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [hb2, ha2, ha3] at h
    simp only [p50_3, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (135 : ℝ)) * h
  have hp4 : polyEval 9 x p50_4 = 0 := by
    have h := heq 8
    rw [hPc 8 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [hb2, ha2, ha3] at h
    simp only [p50_4, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (15 : ℝ)) * h
  have hp5 : polyEval 9 x p50_5 = 0 := by
    have h := heq 9
    rw [hPc 9 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    rw [ha3] at h
    simp only [p50_5, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (135 : ℝ)) * h
  have hp6 : polyEval 9 x p50_6 = 0 := by
    have h := heq 10
    rw [hPc 10 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    simp only [p50_6, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (5 : ℝ)) * h
  have hp7 : polyEval 9 x p50_7 = 0 := by
    have h := heq 11
    rw [hPc 11 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    simp only [p50_7, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (45 : ℝ)) * h
  have hp8 : polyEval 9 x p50_8 = 0 := by
    have h := heq 12
    rw [hPc 12 (by omega)] at h
    simp only [wZetaCoeff, pluck, mkVec8] at h
    simp only [p50_8, polyEval, monEval, monEvalAux]
    norm_num [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
    linear_combination ((-1 : ℝ) / (5 : ℝ)) * h
  exact ah50_no_real_sol x hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8

/-! ## Section 6: Root-count collapse (`deg H = 0`, `q₀₁ ≠ 0`) and main theorems -/

private lemma no_indep_coprime_solution (H : ℂ[X]) (hHne : H ≠ 0) (U V : ℝ[X])
    (hUdeg : U.natDegree + H.natDegree ≤ 7) (hVdeg : V.natDegree + H.natDegree ≤ 7)
    (hcop : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom))
    (hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0)
    (hray : ∀ s ∈ rtsList, H.eval ((s : ℂ) * zetaC) = 0 ∨
      (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0) : False := by
  classical
  set m := H.natDegree
  have hU7 : U.natDegree ≤ 7 := by omega
  have hV7 : V.natDegree ≤ 7 := by omega
  set u : Fin 8 → ℝ := fun j => U.coeff j.val
  set v : Fin 8 → ℝ := fun j => V.coeff j.val
  have hu_hi : ∀ j : Fin 8, 7 - m < j.val → u j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hv_hi : ∀ j : Fin 8, 7 - m < j.val → v j = 0 := fun j hj =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hw_ne : wZetaTilde u v ≠ 0 := wZetaTilde_ne_zero U V hU7 hV7 hcop hind
  have hw_deg : (wZetaTilde u v).natDegree ≤ 12 - 2 * m :=
    wZetaTilde_natDegree_le_of_deg_le u v m hu_hi hv_hi
  let LH : List ℝ := rtsList.filter (fun s => decide (H.eval ((s : ℂ) * zetaC) = 0))
  let LW : List ℝ := rtsList.filter (fun s => decide ((wZetaTilde u v).eval s = 0))
  have hLH_le : LH.length ≤ m := by
    let LHc : List ℂ := LH.map (fun s : ℝ => (s : ℂ) * zetaC)
    have hzeta_ne : zetaC ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [zetaC] at this
    have hLHc_pw : LHc.Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {a b} hab heq => ?_) (rtsList_pairwise.filter _)
      exact hab (Complex.ofReal_injective (mul_right_cancel₀ hzeta_ne heq))
    have hLHc_root : ∀ z ∈ LHc, H.eval z = 0 := by
      intro z hz
      rw [List.mem_map] at hz; rcases hz with ⟨s, hs, rfl⟩
      rw [List.mem_filter] at hs; exact of_decide_eq_true hs.2
    have hdvd := listProdLin_dvd_of_eval_zero LHc H hLHc_pw hLHc_root
    have hle := Polynomial.natDegree_le_of_dvd hdvd hHne
    rw [listProdLin_natDegree] at hle
    simpa [LHc] using hle
  have hLW_le : LW.length ≤ (wZetaTilde u v).natDegree :=
    filter_roots_length_le_natDegree (wZetaTilde u v) hw_ne rtsList rtsList_pairwise
  have hsum_ge : rtsList.length ≤ LH.length + LW.length := by
    let pH : ℝ → Bool := fun s => decide (H.eval ((s : ℂ) * zetaC) = 0)
    let pW : ℝ → Bool := fun s => decide ((wZetaTilde u v).eval s = 0)
    have hgen : ∀ (L : List ℝ), (∀ s ∈ L, pH s = true ∨ pW s = true) →
        L.length ≤ (L.filter pH).length + (L.filter pW).length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a rest ih =>
        have hrest := ih (fun s hs => hL s (List.mem_cons_of_mem a hs))
        simp only [List.length_cons, List.filter_cons]
        rcases hL a (by simp) with ha | ha
        · rw [ha]; simp only [ite_true, List.length_cons]
          cases pW a <;> simp <;> omega
        · rw [ha]; simp only [ite_true, List.length_cons]
          cases pH a <;> simp <;> omega
    exact hgen rtsList (fun s hs => (hray s hs).imp decide_eq_true decide_eq_true)
  have hrts_len : rtsList.length = 12 := rfl
  have hm0 : m = 0 := by omega
  -- m = 0 => H is a nonzero constant => H has NO roots on rtsList!
  have hH_const : H = Polynomial.C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hm0
  have hH0_ne : H.coeff 0 ≠ 0 := by
    intro h0; apply hHne; rw [hH_const, h0, map_zero]
  have hW_all : ∀ s ∈ rtsList, (wZetaTilde u v).eval s = 0 := by
    intro s hs
    rcases hray s hs with hH | hW
    · exfalso; rw [hH_const, Polynomial.eval_C] at hH; exact hH0_ne hH
    · exact hW
  have hP12_dvd : P12 ∣ wZetaTilde u v :=
    listProdLin_dvd_of_eval_zero rtsList (wZetaTilde u v) rtsList_pairwise hW_all
  obtain ⟨Q, hQ⟩ := hP12_dvd
  have hQne : Q ≠ 0 := fun h => hw_ne (by rw [hQ, h, mul_zero])
  have hP12_ne : P12 ≠ 0 := by
    intro h0; have := congrArg (fun P => P.coeff 0) h0
    rw [P12_coeff_zero, Polynomial.coeff_zero] at this; norm_num at this
  have hQdeg : Q.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul hP12_ne hQne, P12, listProdLin_natDegree, hrts_len] at hd
    omega
  set γ := Q.coeff 0
  have hγ_ne : γ ≠ 0 := fun h =>
    hQne (by
      have h0 : Q.coeff 0 = 0 := h
      rw [Polynomial.eq_C_of_natDegree_eq_zero hQdeg, h0, map_zero])
  have hW_eq : wZetaTilde u v = Polynomial.C γ * P12 := by
    rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero hQdeg, mul_comm]
  have hc0 : -5 * pluck u v 0 1 = γ * (-1814400) := by
    have h0 := congrArg (fun P => P.coeff 0) hW_eq
    rw [wZetaTilde_coeff, wZetaCoeff, Polynomial.coeff_C_mul, P12_coeff_zero] at h0
    exact h0
  have hq01_ne : pluck u v 0 1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc0
    have : γ = 0 := by linarith
    exact hγ_ne this
  -- GL₂(ℝ) normalization on columns (0, 1) -> u' = (1, 0, ...), v' = (0, 1, ...)
  set Δ := pluck u v 0 1
  set u' : Fin 8 → ℝ := fun j => (v 1 / Δ) * u j + (-(u 1 / Δ)) * v j
  set v' : Fin 8 → ℝ := fun j => (-(v 0 / Δ)) * u j + (u 0 / Δ) * v j
  have hdet : (v 1 / Δ) * (u 0 / Δ) - (-(u 1 / Δ)) * (-(v 0 / Δ)) = 1 / Δ := by
    have hΔ : Δ = u 0 * v 1 - u 1 * v 0 := rfl
    field_simp; linear_combination -hΔ
  have hu'0 : u' 0 = 1 := by
    have hΔ : Δ = u 0 * v 1 - u 1 * v 0 := rfl
    change (v 1 / Δ) * u 0 + (-(u 1 / Δ)) * v 0 = 1
    calc (v 1 / Δ) * u 0 + (-(u 1 / Δ)) * v 0 = (u 0 * v 1 - u 1 * v 0) / Δ := by ring
      _ = Δ / Δ := by rw [← hΔ]
      _ = 1 := div_self hq01_ne
  have hu'1 : u' 1 = 0 := by
    change (v 1 / Δ) * u 1 + (-(u 1 / Δ)) * v 1 = 0; ring
  have hv'0 : v' 0 = 0 := by
    change (-(v 0 / Δ)) * u 0 + (u 0 / Δ) * v 0 = 0; ring
  have hv'1 : v' 1 = 1 := by
    have hΔ : Δ = u 0 * v 1 - u 1 * v 0 := rfl
    change (-(v 0 / Δ)) * u 1 + (u 0 / Δ) * v 1 = 1
    calc (-(v 0 / Δ)) * u 1 + (u 0 / Δ) * v 1 = (u 0 * v 1 - u 1 * v 0) / Δ := by ring
      _ = Δ / Δ := by rw [← hΔ]
      _ = 1 := div_self hq01_ne
  have hW' : wZetaTilde u' v' = Polynomial.C (1 / 362880 : ℝ) * P12 := by
    have hgl := wZetaTilde_gl2 u v (v 1 / Δ) (-(u 1 / Δ)) (-(v 0 / Δ)) (u 0 / Δ)
    rw [hdet, hW_eq, ← mul_assoc, ← Polynomial.C_mul] at hgl
    have hsc : (1 / Δ) * γ = 1 / 362880 := by
      have hc0' : -5 * Δ = γ * (-1814400) := hc0
      field_simp; linarith
    rw [hsc] at hgl
    exact hgl
  exact bridge_ah50_main u' v' hu'0 hu'1 hv'0 hv'1 hW'

/-! ## Section 7: Public Headline Theorems (`m_ℂ(8) ≤ 27 < 28 = 4 · 8 - 4`) -/

/-- **Main Theorem (AH50):** The explicit `27`-vector Gaussian-integer frame `vec27C8` is
phase-retrievable in `ℂ⁸`, proving `m_ℂ(8) ≤ 27 = 4 · 8 - 5 < 28 = 4d - 4`. -/
theorem phase_retrieval_27_vectors_C8 : IsPhaseRetrievable8 vec27C8 := by
  intro x y hmeas
  set f : ℂ[X] := vecToPoly x
  set g : ℂ[X] := vecToPoly y
  have hpt : ∀ r : Fin 27, ‖f.eval (pts27C8 r)‖ ^ 2 = ‖g.eval (pts27C8 r)‖ ^ 2 := fun r => by
    have hr := congrFun hmeas r
    simp only [phaseMeas8, vec27C8, hinner8_vand8_eq_eval] at hr
    exact hr
  -- Step 1: 15 real nodes force f * polyConj f = g * polyConj g
  have hff_eq_gg : f * polyConj f = g * polyConj g := by
    let D : ℂ[X] := f * polyConj f - g * polyConj g
    have hD_deg : D.natDegree ≤ 14 := by
      have hf7 : f.natDegree ≤ 7 := vecToPoly_natDegree_le x
      have hg7 : g.natDegree ≤ 7 := vecToPoly_natDegree_le y
      have h1 : (f * polyConj f).natDegree ≤ 14 := by
        calc (f * polyConj f).natDegree ≤ f.natDegree + (polyConj f).natDegree :=
              Polynomial.natDegree_mul_le
          _ = f.natDegree + f.natDegree := by rw [polyConj_natDegree]
          _ ≤ 14 := by omega
      have h2 : (g * polyConj g).natDegree ≤ 14 := by
        calc (g * polyConj g).natDegree ≤ g.natDegree + (polyConj g).natDegree :=
              Polynomial.natDegree_mul_le
          _ = g.natDegree + g.natDegree := by rw [polyConj_natDegree]
          _ ≤ 14 := by omega
      exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    let L15 : List ℂ := [-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7]
    have hL15_pw : L15.Pairwise (· ≠ ·) := by unfold L15; norm_num
    have hD_roots : ∀ z ∈ L15, D.eval z = 0 := by
      have hreal_pt : ∀ (r : Fin 27) (t : ℝ) (z : ℂ), z = (t : ℂ) → pts27C8 r = z →
          D.eval z = 0 := by
        intro r t z hzt hpt_eq
        rw [hzt]
        simp only [D, Polynomial.eval_sub, eval_mul_polyConj_real]
        rw [← hzt, ← hpt_eq, hpt r, sub_self]
      intro z hz
      unfold L15 at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hreal_pt 0 (-7) (-7) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 1 (-6) (-6) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 2 (-5) (-5) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 3 (-4) (-4) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 4 (-3) (-3) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 5 (-2) (-2) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 6 (-1) (-1) (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 7 0 0 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 8 1 1 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 9 2 2 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 10 3 3 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 11 4 4 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 12 5 5 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 13 6 6 (by norm_num) (by simp [pts27C8])
      · exact hreal_pt 14 7 7 (by norm_num) (by simp [pts27C8])
    have hD0 : D = 0 := eq_zero_of_roots_gt_natDegree D L15 hL15_pw hD_roots (by simp [L15]; omega)
    exact sub_eq_zero.mp hD0
  have hfrom_poly : ∀ θ : ℂ, ‖θ‖ = 1 → g = Polynomial.C θ * f →
      ∃ θ' : ℂ, ‖θ'‖ = 1 ∧ y = fun j => θ' * x j := fun θ hθ hgf => by
    refine ⟨θ, hθ, funext fun j => ?_⟩
    have hc := congrArg (fun P => P.coeff j.val) hgf
    rw [vecToPoly_coeff, Polynomial.coeff_C_mul, vecToPoly_coeff] at hc
    exact hc
  -- Step 2: Handle f = 0
  by_cases hf0 : f = 0
  · have hg0 : g = 0 := by
      rw [hf0, zero_mul] at hff_eq_gg
      rcases mul_eq_zero.mp hff_eq_gg.symm with h | h
      · exact h
      · exact (polyConj_eq_zero_iff g).mp h
    exact hfrom_poly 1 norm_one (by rw [hf0, hg0, mul_zero])
  have hg0 : g ≠ 0 := by
    intro h; rw [h, zero_mul] at hff_eq_gg
    rcases mul_eq_zero.mp hff_eq_gg with h1 | h2
    · exact hf0 h1
    · exact hf0 ((polyConj_eq_zero_iff f).mp h2)
  -- Step 3: GCD factorization f = H * p, g = C c * H * polyConj p with ‖c‖ = 1
  set H : ℂ[X] := EuclideanDomain.gcd f g
  have hHne : H ≠ 0 := fun h => hf0 (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left f g))
  obtain ⟨p, hfp⟩ := EuclideanDomain.gcd_dvd_left f g
  obtain ⟨q, hgq⟩ := EuclideanDomain.gcd_dvd_right f g
  have hpne : p ≠ 0 := fun h => hf0 (by rw [hfp, h, mul_zero])
  have hqne : q ≠ 0 := fun h => hg0 (by rw [hgq, h, mul_zero])
  have hcop_pq : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA f g, EuclideanDomain.gcdB f g, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab f g
    have hmul : H * (EuclideanDomain.gcdA f g * p + EuclideanDomain.gcdB f g * q) = H * 1 := by
      calc H * (EuclideanDomain.gcdA f g * p + EuclideanDomain.gcdB f g * q)
          = (H * p) * EuclideanDomain.gcdA f g + (H * q) * EuclideanDomain.gcdB f g := by ring
        _ = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g := by rw [← hfp, ← hgq]
        _ = H := hbez.symm
        _ = H * 1 := (mul_one H).symm
    exact mul_left_cancel₀ hHne hmul
  have hpp_eq_qq : p * polyConj p = q * polyConj q := by
    have hH2_ne : H * polyConj H ≠ 0 := mul_ne_zero hHne (mt (polyConj_eq_zero_iff H).mp hHne)
    have hmul : (H * polyConj H) * (p * polyConj p) = (H * polyConj H) * (q * polyConj q) := by
      calc (H * polyConj H) * (p * polyConj p)
          = (H * p) * polyConj (H * p) := by rw [polyConj_mul]; ring
        _ = f * polyConj f := by rw [← hfp]
        _ = g * polyConj g := hff_eq_gg
        _ = (H * q) * polyConj (H * q) := by rw [← hgq]
        _ = (H * polyConj H) * (q * polyConj q) := by rw [polyConj_mul]; ring
    exact mul_left_cancel₀ hH2_ne hmul
  have hp_dvd_cq : p ∣ polyConj q := hcop_pq.dvd_of_dvd_mul_left ⟨polyConj p, hpp_eq_qq.symm⟩
  have hq_dvd_cp : q ∣ polyConj p := hcop_pq.symm.dvd_of_dvd_mul_left ⟨polyConj q, hpp_eq_qq⟩
  have hcq_dvd_p : polyConj q ∣ p := by
    obtain ⟨w, hw⟩ := hq_dvd_cp
    refine ⟨polyConj w, ?_⟩
    have := congrArg polyConj hw
    rw [polyConj_polyConj, polyConj_mul] at this
    exact this
  obtain ⟨uP, huP⟩ := hp_dvd_cq
  obtain ⟨vP, hvP⟩ := hcq_dvd_p
  have huv1 : uP * vP = 1 := by
    have : p * (uP * vP) = p * 1 := by
      calc p * (uP * vP) = (p * uP) * vP := by ring
        _ = polyConj q * vP := by rw [← huP]
        _ = p := hvP.symm
        _ = p * 1 := (mul_one p).symm
    exact mul_left_cancel₀ hpne this
  have huP_ne : uP ≠ 0 := fun h => by rw [h, zero_mul] at huv1; exact zero_ne_one huv1
  have hvP_ne : vP ≠ 0 := fun h => by rw [h, mul_zero] at huv1; exact zero_ne_one huv1
  have huP_deg : uP.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree huv1
    rw [Polynomial.natDegree_mul huP_ne hvP_ne, Polynomial.natDegree_one] at hd
    omega
  set c : ℂ := star (uP.coeff 0)
  have hq_eq : q = Polynomial.C c * polyConj p := by
    have huP_C : uP = Polynomial.C (uP.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero huP_deg
    have := congrArg polyConj huP
    rw [polyConj_polyConj, huP_C, polyConj_mul, polyConj_C, mul_comm] at this
    exact this
  have hc_norm : ‖c‖ = 1 := by
    have hmul : Polynomial.C (c * star c) * (p * polyConj p) =
        Polynomial.C 1 * (p * polyConj p) := by
      calc Polynomial.C (c * star c) * (p * polyConj p)
          = (Polynomial.C c * polyConj p) * polyConj (Polynomial.C c * polyConj p) := by
            rw [polyConj_mul, polyConj_C, polyConj_polyConj, map_mul]; ring
        _ = q * polyConj q := by rw [← hq_eq]
        _ = p * polyConj p := hpp_eq_qq.symm
        _ = Polynomial.C 1 * (p * polyConj p) := by simp
    have hpp_ne : p * polyConj p ≠ 0 := mul_ne_zero hpne (mt (polyConj_eq_zero_iff p).mp hpne)
    have hc1 : c * star c = 1 := Polynomial.C_injective (mul_right_cancel₀ hpp_ne hmul)
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm] at hc1
    have hsq : ‖c‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hc1)
    nlinarith [norm_nonneg c]
  -- Step 4: Split p = U + i V and test ℝ-linear dependence
  set U : ℝ[X] := rePoly p
  set V : ℝ[X] := imPoly p
  by_cases hdep : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ Polynomial.C α * U + Polynomial.C β * V = 0
  · rcases hdep with ⟨α, β, hab, hlin⟩
    have hlinC : Polynomial.C (α : ℂ) * (U.map Complex.ofRealHom) +
        Polynomial.C (β : ℂ) * (V.map Complex.ofRealHom) = 0 := by
      have := congrArg (Polynomial.map Complex.ofRealHom) hlin
      simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using this
    let w : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := by
      intro hw
      have hre := congrArg Complex.re hw
      have him := congrArg Complex.im hw
      simp [w] at hre him
      rcases hab with h | h <;> exact h (by assumption)
    let ω : ℂ := -((star w) / w)
    have hω_norm : ‖ω‖ = 1 := by
      simp only [ω, norm_neg, norm_div, Complex.star_def, Complex.norm_conj]
      exact div_self (norm_ne_zero_iff.mpr hw_ne)
    have hcp_eq : polyConj p = Polynomial.C ω * p := by
      have h1 : Polynomial.C w * polyConj p = Polynomial.C (-(star w)) * p := by
        have hpU : p = U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom :=
          eq_rePoly_add_I_imPoly p
        have hcpU : polyConj p =
            U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom :=
          polyConj_eq_rePoly_sub_I_imPoly p
        rw [hcpU, hpU]
        have hws : star w = (α : ℂ) - (β : ℂ) * Complex.I := by
          simp [w, Complex.conj_I, sub_eq_add_neg]
        rw [hws]
        change Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I) *
              (U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom) =
            Polynomial.C (-((α : ℂ) - (β : ℂ) * Complex.I)) *
              (U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom)
        have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : ℂ[X]) := by
          rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
        calc Polynomial.C ((α : ℂ) + (β : ℂ) * Complex.I) *
              (U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom)
            = (Polynomial.C (α : ℂ) * U.map Complex.ofRealHom +
                Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) +
              Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by
              simp only [map_add, map_mul]
              linear_combination (Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) * (-hI2)
          _ = Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by rw [hlinC, zero_add]
          _ = -(Polynomial.C (α : ℂ) * U.map Complex.ofRealHom +
                Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) +
              Polynomial.C Complex.I * (Polynomial.C (β : ℂ) * U.map Complex.ofRealHom -
                Polynomial.C (α : ℂ) * V.map Complex.ofRealHom) := by rw [hlinC, neg_zero, zero_add]
          _ = Polynomial.C (-((α : ℂ) - (β : ℂ) * Complex.I)) *
                (U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom) := by
              simp only [map_neg, map_sub, map_mul]
              linear_combination -(Polynomial.C (β : ℂ) * V.map Complex.ofRealHom) * hI2
      have hmul : Polynomial.C w * polyConj p = Polynomial.C w * (Polynomial.C ω * p) := by
        rw [h1, ← mul_assoc, ← Polynomial.C_mul]
        congr 2; unfold ω; field_simp
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hw_ne) hmul
    refine hfrom_poly (c * ω) (by rw [norm_mul, hc_norm, hω_norm, mul_one]) ?_
    have hfp' : f = H * p := hfp
    have hgq' : g = H * q := hgq
    rw [hgq', hq_eq, hcp_eq, hfp', map_mul]; ring
  · exfalso
    have hind : ∀ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) → Polynomial.C α * U + Polynomial.C β * V ≠ 0 := by
      intro α β hab h0; exact hdep ⟨α, β, hab, h0⟩
    have hcop_UV : IsCoprime (U.map Complex.ofRealHom) (V.map Complex.ofRealHom) := by
      rcases hcop_pq with ⟨a, b, hab⟩
      rw [hq_eq] at hab
      refine ⟨a + b * Polynomial.C c, Polynomial.C Complex.I * (a - b * Polynomial.C c), ?_⟩
      have hp_eq : p = U.map Complex.ofRealHom + Polynomial.C Complex.I * V.map Complex.ofRealHom :=
        eq_rePoly_add_I_imPoly p
      have hcp_eq : polyConj p =
          U.map Complex.ofRealHom - Polynomial.C Complex.I * V.map Complex.ofRealHom :=
        polyConj_eq_rePoly_sub_I_imPoly p
      rw [hcp_eq, hp_eq] at hab
      linear_combination hab
    have hdeg_fp : H.natDegree + p.natDegree ≤ 7 := by
      rw [← Polynomial.natDegree_mul hHne hpne, ← hfp]
      exact vecToPoly_natDegree_le x
    have hUdeg : U.natDegree + H.natDegree ≤ 7 := by
      have : U.natDegree ≤ p.natDegree := rePoly_natDegree_le p; omega
    have hVdeg : V.natDegree + H.natDegree ≤ 7 := by
      have : V.natDegree ≤ p.natDegree := imPoly_natDegree_le p; omega
    have hU7 : U.natDegree ≤ 7 := by omega
    have hV7 : V.natDegree ≤ 7 := by omega
    have hpt_dich : ∀ r : Fin 27, H.eval (pts27C8 r) = 0 ∨
        (U.map Complex.ofRealHom).eval (pts27C8 r) *
            (V.map Complex.ofRealHom).eval (star (pts27C8 r)) =
          (U.map Complex.ofRealHom).eval (star (pts27C8 r)) *
            (V.map Complex.ofRealHom).eval (pts27C8 r) := by
      intro r
      have heq := hpt r
      have hfp' : f = H * p := hfp
      have hgq' : g = H * (Polynomial.C c * polyConj p) := by rw [hgq, hq_eq]
      rw [hfp', hgq'] at heq
      simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hc_norm, one_mul, mul_pow] at heq
      by_cases hHr : H.eval (pts27C8 r) = 0
      · exact Or.inl hHr
      · right
        have hHsq : ‖H.eval (pts27C8 r)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hHr)
        have hp_eq : ‖p.eval (pts27C8 r)‖ ^ 2 = ‖(polyConj p).eval (pts27C8 r)‖ ^ 2 :=
          mul_left_cancel₀ hHsq heq
        exact (norm_sq_p_eq_iff_wronskian p (pts27C8 r)).mp hp_eq
    have hray : ∀ s ∈ rtsList, H.eval ((s : ℂ) * zetaC) = 0 ∨
        (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0 := by
      have hray_pt : ∀ (r : Fin 27) (s : ℝ), s ≠ 0 → pts27C8 r = (s : ℂ) * zetaC →
          H.eval ((s : ℂ) * zetaC) = 0 ∨
            (wZetaTilde (fun j => U.coeff j.val) (fun j => V.coeff j.val)).eval s = 0 := by
        intro r s hs0 hpr
        rcases hpt_dich r with hH0 | hwr
        · exact Or.inl (hpr ▸ hH0)
        · right
          rw [hpr] at hwr
          have hst : star ((s : ℂ) * zetaC) = (s : ℂ) * star zetaC := by
            rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
          rw [hst] at hwr
          have h0 : (U.map Complex.ofRealHom).eval ((s : ℂ) * zetaC) *
                (V.map Complex.ofRealHom).eval ((s : ℂ) * star zetaC) -
              (U.map Complex.ofRealHom).eval ((s : ℂ) * star zetaC) *
                (V.map Complex.ofRealHom).eval ((s : ℂ) * zetaC) = 0 := sub_eq_zero.mpr hwr
          rw [wronskian_zeta_eq U V hU7 hV7 s] at h0
          have h2I : (2 : ℂ) * Complex.I ≠ 0 := by
            intro hc; have := congrArg Complex.im hc; norm_num at this
          have hR0 : s * (wZetaTilde (fun j => U.coeff j.val)
              (fun j => V.coeff j.val)).eval s = 0 :=
            Complex.ofReal_injective ((mul_eq_zero.mp h0).resolve_left h2I)
          exact (mul_eq_zero.mp hR0).resolve_left hs0
      intro s hs
      unfold rtsList at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hray_pt 15 (-7) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 16 (-6) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 17 (-5) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 18 (-4) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 19 (-3) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 20 (-2) (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 21 (-1) (by norm_num) (by simp [pts27C8, zetaC])
      · exact hray_pt 22 1 (by norm_num) (by simp [pts27C8, zetaC])
      · exact hray_pt 23 3 (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 24 4 (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 25 5 (by norm_num) (by simp [pts27C8, zetaC]; ring)
      · exact hray_pt 26 6 (by norm_num) (by simp [pts27C8, zetaC]; ring)
    exact no_indep_coprime_solution H hHne U V hUdeg hVdeg hcop_UV hind hray

/-- **Existence Theorem (`m_ℂ(8) ≤ 27 < 28 = 4 · 8 - 4`):** There exists a phase-retrievable
frame of `27` vectors in `ℂ⁸`. -/
theorem exists_phase_retrievable_frame_27_C8 : ∃ Φ : Fin 27 → C8, IsPhaseRetrievable8 Φ :=
  ⟨vec27C8, phase_retrieval_27_vectors_C8⟩

/-- **3-Qubit Quantum Pure-State Tomography Corollary:** The `27` rank-one projectors
`|v_r⟩⟨v_r|` of `vec27C8` are pure-state informationally complete in `ℂ⁸` (`27 < 4d - 4 = 28`). -/
theorem pure_state_ic_27_C8 : IsPureStateIC8 vec27C8 := by
  intro x y hmeas
  obtain ⟨θ, hθ, hy⟩ := phase_retrieval_27_vectors_C8 x y hmeas
  funext j k
  unfold outer8
  rw [hy, star_mul']
  dsimp only
  have hθ1 : θ * star θ = 1 := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hθ]; simp
  symm
  calc θ * x j * (star θ * star (x k))
      = (θ * star θ) * (x j * star (x k)) := by ring
    _ = x j * star (x k) := by rw [hθ1, one_mul]

/-- **Capstone:** Bundled summary asserting that `vec27C8 : Fin 27 → ℂ⁸` is both
phase-retrievable and pure-state informationally complete with `27 < 4 · 8 - 4`. -/
theorem phase_retrieval_27_C8_capstone :
    IsPhaseRetrievable8 vec27C8 ∧ IsPureStateIC8 vec27C8 ∧ 27 < 4 * 8 - 4 :=
  ⟨phase_retrieval_27_vectors_C8, pure_state_ic_27_C8, by omega⟩

end PhaseRetrieval27C8.PhaseRetrieval27C8
