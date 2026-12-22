/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Sparse Integer Polynomial & Interval-Rounded Skew-Symmetric Lyapunov Engine

Reusable kernel-verified algebraic certification engine for complex phase retrieval bounds
(`AH49` for `m_ℂ(7) ≤ 23` and `AH50` for `m_ℂ(8) ≤ 27`):

1. **Packed-`Nat` Sparse `Int` Polynomial Pseudo-Reduction Engine (`Section 1–3`):**
   - Monomials in `k` variables are packed into a single `Nat` with 5-bit base-32 lanes
     (`0..15` valid exponents, bit 4 guard bit ensuring zero inter-lane carries on addition).
   - Polynomials are represented as `List (Nat × Int)` sorted ascending in packed `Nat` order.
   - Trace-guided exact-`ℤ` S-polynomial and pseudo-reduction replay with hinted exact division
     (zero `gcd` in the kernel), call-by-name thunk severing (`normRevStrict` / `divRevStrict`),
     and balanced binary trees (`RedTree` / `StepTree`) keeping kernel recursion depth `O(log N)`.
   - `checkChunk_sound` and `checkUnsat_sound`: pure kernel `rfl` certification of ideal
     membership and complex unsatisfiability (`1 ∈ I`).

2. **Interval-Rounded Skew-Symmetric Lyapunov Matrix Engine (`Section 4–5`):**
   - Given a zero-dimensional real system with `n = 2p` standard monomials `std` and exact
     multiplication rows `d_j · x_* · m_j(x) = ∑_i A_{ji} m_i(x)` derived from the certified
     Gröbner basis, certifies `no real solutions` by checking:
     (a) Exact power-of-2 equilibrated rounding `|2^B · M_s(j,i) - M_hat(j,i)| ≤ 1` (`= 0` on
         exact unit rows).
     (b) Strict diagonal dominance of `U = W · V` (implying `V` is surjective on `ℝⁿ`).
     (c) Strict diagonal dominance of `Q_hat = T₁ + T₁ᵀ` (where `T₁ = (Uᵀ J W) (M_hat V)`) by
         more than the explicit `ℓ₁` perturbation bound from `M_s - 2^{-B} M_hat`.
   - Since `Jᵀ = -J`, any real eigenvector `M_s v = λ v` with `v = V u ≠ 0` satisfies
     `uᵀ Q u = 2 λ (W v)ᵀ J (W v) = 0`, contradicting strict positive definiteness `uᵀ Q u > 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrievalCertEngine

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private lemma int_neg_eq (a : Int) : Int.neg a = -a := rfl

private lemma natBeq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
private lemma natBeq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, natBeq_iff]

/-! ## Section 1: Big integer limbs, packed-`Nat` monomials, and sparse polynomials -/

/-- Base `10^50` for wrapping large integer literals cleanly within 100 columns. -/
def b50 : Nat := 100000000000000000000000000000000000000000000000000

/-- Accumulator fold for base-`10^50` natural numbers. -/
def bigNatAux : List Nat → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => bigNatAux ds (Nat.add (Nat.mul acc b50) d)

/-- Base-`10^50` natural number constructor. -/
def bigNat (ds : List Nat) : Nat := bigNatAux ds 0

/-- Positive multi-limb integer constructor. -/
def bigPos (ds : List Nat) : Int := Int.ofNat (bigNat ds)

/-- Negative multi-limb integer constructor. -/
def bigNeg (ds : List Nat) : Int := Int.neg (Int.ofNat (bigNat ds))

/-- Sparse integer polynomial: ascending list of `(packedMonomial, coeff)` pairs. -/
abbrev Poly := List (Nat × Int)

/-- Basis map entry: `(poly, leadingMonomialPack, leadingCoeff)`. -/
abbrev Entry := Poly × Nat × Int

/-- Direct zero test on `Int` without typeclass overhead. -/
def intIsZero : Int → Bool
  | Int.ofNat 0 => true
  | _ => false

/-- Direct equality test on `Int` without typeclass overhead. -/
def intBeq : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

theorem intIsZero_eq_true_iff (z : Int) : intIsZero z = true ↔ z = 0 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      constructor
      · intro h; cases h
      · intro h; cases h
  | negSucc n =>
    constructor
    · intro h; cases h
    · intro h; cases h

theorem intBeq_eq_true_iff (a b : Int) : intBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [intBeq]

/-- Equality test on sparse polynomials. -/
def polyBeq : Poly → Poly → Bool
  | [], [] => true
  | (m1, c1) :: r1, (m2, c2) :: r2 =>
    match Nat.beq m1 m2 with
    | true =>
      match intBeq c1 c2 with
      | true => polyBeq r1 r2
      | false => false
    | false => false
  | _, _ => false

theorem polyBeq_eq_true_iff (p q : Poly) : polyBeq p q = true ↔ p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp [polyBeq]
  | cons h1 t1 ih =>
    rcases h1 with ⟨m1, c1⟩
    cases q with
    | nil => simp [polyBeq]
    | cons h2 t2 =>
      rcases h2 with ⟨m2, c2⟩
      unfold polyBeq
      cases hm : Nat.beq m1 m2
      · have hne : m1 ≠ m2 := (natBeq_false_iff m1 m2).mp hm
        simp [hne]
      · have hm' : m1 = m2 := (natBeq_iff m1 m2).mp hm
        subst hm'
        cases hc : intBeq c1 c2
        · have hne : c1 ≠ c2 := fun he => by
            subst he; rw [(intBeq_eq_true_iff c1 c1).mpr rfl] at hc; cases hc
          simp [hne]
        · have hc' : c1 = c2 := (intBeq_eq_true_iff c1 c2).mp hc
          subst hc'
          simp [ih t2]

/-- Checks that `m` fits in `k` base-32 lanes with every lane `< 16` (carry-free on addition). -/
def safeMon : Nat → Nat → Bool
  | 0, m => Nat.beq m 0
  | k + 1, m =>
    match Nat.blt (Nat.mod m 32) 16 with
    | true => safeMon k (Nat.div m 32)
    | false => false

/-- Checks that every monomial in `p` satisfies `safeMon k`. -/
def safePoly (k : Nat) : Poly → Bool
  | [] => true
  | (m, _) :: rest =>
    match safeMon k m with
    | true => safePoly k rest
    | false => false

/-- Evaluate a base-32 packed monomial `m` in `k` variables `x 0, …, x (k - 1)` shifted by `off`. -/
def monEvalAux (x : Nat → ℝ) : Nat → Nat → Nat → ℝ
  | 0, _, _ => 1
  | k + 1, off, m => x off ^ (m % 32) * monEvalAux x k (off + 1) (m / 32)

/-- Evaluate a base-32 packed monomial `m` in `k` variables `x 0, …, x (k - 1)`. -/
def monEval (k : Nat) (x : Nat → ℝ) (m : Nat) : ℝ := monEvalAux x k 0 m

/-- Evaluate a sparse integer polynomial `p` in `k` variables. -/
def polyEval (k : Nat) (x : Nat → ℝ) : Poly → ℝ
  | [] => 0
  | (m, c) :: rest => (c : ℝ) * monEval k x m + polyEval k x rest

theorem monEvalAux_zero (x : Nat → ℝ) (k off : Nat) : monEvalAux x k off 0 = 1 := by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => simp [monEvalAux, ih]

theorem monEval_zero (k : Nat) (x : Nat → ℝ) : monEval k x 0 = 1 :=
  monEvalAux_zero x k 0

theorem monEvalAux_add (x : Nat → ℝ) (k off a b : Nat)
    (ha : safeMon k a = true) (hb : safeMon k b = true) :
    monEvalAux x k off (Nat.add a b) = monEvalAux x k off a * monEvalAux x k off b := by
  induction k generalizing off a b with
  | zero =>
    simp [monEvalAux]
  | succ k ih =>
    unfold safeMon at ha hb
    cases ha1 : Nat.blt (Nat.mod a 32) 16
    · rw [ha1] at ha; cases ha
    · rw [ha1] at ha
      cases hb1 : Nat.blt (Nat.mod b 32) 16
      · rw [hb1] at hb; cases hb
      · rw [hb1] at hb
        have ha_lt : a % 32 < 16 := Nat.blt_eq.mp ha1
        have hb_lt : b % 32 < 16 := Nat.blt_eq.mp hb1
        have hmod : (Nat.add a b) % 32 = a % 32 + b % 32 := by rw [nat_add_eq]; omega
        have hdiv : (Nat.add a b) / 32 = Nat.add (a / 32) (b / 32) := by
          rw [nat_add_eq, nat_add_eq]; omega
        simp only [monEvalAux, hmod, hdiv, pow_add, ih (off + 1) (a / 32) (b / 32) ha hb]
        ring

theorem monEval_add (k : Nat) (x : Nat → ℝ) (a b : Nat)
    (ha : safeMon k a = true) (hb : safeMon k b = true) :
    monEval k x (Nat.add a b) = monEval k x a * monEval k x b :=
  monEvalAux_add x k 0 a b ha hb

/-! ## Section 2: Tail-recursive polynomial operations and thunk-severing normalizers -/

/-- Lookup coefficient of `target` in ascending polynomial `p`. -/
def getCoeff : Poly → Nat → Int
  | [], _ => 0
  | (m, c) :: rest, target =>
    match Nat.beq m target with
    | true => c
    | false =>
      match Nat.blt m target with
      | true => getCoeff rest target
      | false => 0

/-- Shift monomials by `q` and scale coefficients by `s`, reversing into `acc`. -/
def shiftScaleRev (s : Int) (q : Nat) : Poly → Poly → Poly
  | [], acc => acc
  | (m, c) :: rest, acc => shiftScaleRev s q rest ((Nat.add m q, Int.mul s c) :: acc)

theorem polyEval_shiftScaleRev (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    polyEval k x (shiftScaleRev s q p acc) =
      (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  induction p generalizing acc with
  | nil => simp [shiftScaleRev, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    unfold safePoly at hp
    cases hm : safeMon k m
    · rw [hm] at hp; cases hp
    · rw [hm] at hp
      simp only [shiftScaleRev, polyEval]
      rw [ih _ hp]
      simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x m q hm hq]
      ring

/-- Fuel-bounded tail-recursive linear combination `sf · (qf · f) + sg · (qg · g)` into `acc`.
When `fuel = 0`, appends the remaining shifted/scaled tails so evaluation soundness holds
unconditionally for every `fuel`. -/
def combPolyRev (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) :
    Nat → Poly → Poly → Poly → Poly
  | _, [], g, acc => shiftScaleRev sg qg g acc
  | _, f, [], acc => shiftScaleRev sf qf f acc
  | 0, f, g, acc => shiftScaleRev sg qg g (shiftScaleRev sf qf f acc)
  | n + 1, (mf, cf) :: rf, (mg, cg) :: rg, acc =>
    let mf' := Nat.add mf qf
    let mg' := Nat.add mg qg
    match Nat.beq mf' mg' with
    | true =>
      let c := Int.add (Int.mul sf cf) (Int.mul sg cg)
      match intIsZero c with
      | true => combPolyRev sf qf sg qg n rf rg acc
      | false => combPolyRev sf qf sg qg n rf rg ((mf', c) :: acc)
    | false =>
      match Nat.blt mf' mg' with
      | true =>
        combPolyRev sf qf sg qg n rf ((mg, cg) :: rg) ((mf', Int.mul sf cf) :: acc)
      | false =>
        combPolyRev sf qf sg qg n ((mf, cf) :: rf) rg ((mg', Int.mul sg cg) :: acc)

theorem polyEval_combPolyRev (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (fuel : Nat) (f g acc : Poly)
    (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    polyEval k x (combPolyRev sf qf sg qg fuel f g acc) =
      (sf : ℝ) * monEval k x qf * polyEval k x f +
        (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  induction fuel generalizing f g acc with
  | zero =>
    cases f with
    | nil =>
      simp only [combPolyRev, polyEval_shiftScaleRev k x sg qg g acc hqg hg, polyEval]
      ring
    | cons h1 r1 =>
      cases g with
      | nil =>
        simp only [combPolyRev, polyEval_shiftScaleRev k x sf qf _ acc hqf hf, polyEval]
        ring
      | cons h2 r2 =>
        simp only [combPolyRev,
          polyEval_shiftScaleRev k x sg qg _ _ hqg hg,
          polyEval_shiftScaleRev k x sf qf _ _ hqf hf]
        ring
  | succ n ih =>
    cases f with
    | nil =>
      simp only [combPolyRev, polyEval_shiftScaleRev k x sg qg g acc hqg hg, polyEval]
      ring
    | cons h1 rf =>
      rcases h1 with ⟨mf, cf⟩
      cases g with
      | nil =>
        simp only [combPolyRev, polyEval_shiftScaleRev k x sf qf _ acc hqf hf, polyEval]
        ring
      | cons h2 rg =>
        rcases h2 with ⟨mg, cg⟩
        have hfs := hf
        have hgs := hg
        unfold safePoly at hfs hgs
        cases hmf : safeMon k mf
        · rw [hmf] at hfs; cases hfs
        · rw [hmf] at hfs
          cases hmg : safeMon k mg
          · rw [hmg] at hgs; cases hgs
          · rw [hmg] at hgs
            unfold combPolyRev
            dsimp only
            cases heq : Nat.beq (Nat.add mf qf) (Nat.add mg qg)
            · simp only []
              cases hlt : Nat.blt (Nat.add mf qf) (Nat.add mg qg)
              · simp only []
                rw [ih ((mf, cf) :: rf) rg _ hf hgs]
                simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x mg qg hmg hqg]
                ring
              · simp only []
                rw [ih rf ((mg, cg) :: rg) _ hfs hg]
                simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x mf qf hmf hqf]
                ring
            · simp only []
              have hm_eq : Nat.add mf qf = Nat.add mg qg := (natBeq_iff _ _).mp heq
              cases hz : intIsZero (Int.add (Int.mul sf cf) (Int.mul sg cg))
              · simp only []
                rw [ih rf rg _ hfs hgs]
                simp only [polyEval, int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul]
                have hmf_add := monEval_add k x mf qf hmf hqf
                have hmg_add := monEval_add k x mg qg hmg hqg
                rw [← hm_eq] at hmg_add
                have hmeq : monEval k x mf * monEval k x qf = monEval k x mg * monEval k x qg :=
                  hmf_add.symm.trans hmg_add
                rw [hmf_add]
                linear_combination (sg : ℝ) * (cg : ℝ) * hmeq
              · simp only []
                rw [ih rf rg _ hfs hgs]
                have hc0 : (sf : ℝ) * (cf : ℝ) + (sg : ℝ) * (cg : ℝ) = 0 := by
                  have hzi : sf * cf + sg * cg = 0 := by
                    simpa only [int_add_eq, int_mul_eq] using (intIsZero_eq_true_iff _).mp hz
                  exact_mod_cast hzi
                have hmf_add := monEval_add k x mf qf hmf hqf
                have hmg_add := monEval_add k x mg qg hmg hqg
                rw [← hm_eq] at hmg_add
                simp only [polyEval]
                have hrel :
                    (sf : ℝ) * monEval k x qf * ((cf : ℝ) * monEval k x mf) +
                      (sg : ℝ) * monEval k x qg * ((cg : ℝ) * monEval k x mg) =
                    ((sf : ℝ) * (cf : ℝ) + (sg : ℝ) * (cg : ℝ)) *
                      monEval k x (Nat.add mf qf) := by
                  have hmeq : monEval k x mf * monEval k x qf = monEval k x mg * monEval k x qg :=
                    hmf_add.symm.trans hmg_add
                  rw [hmf_add]
                  linear_combination -(sg : ℝ) * (cg : ℝ) * hmeq
                linarith [mul_eq_zero_of_left hc0 (monEval k x (Nat.add mf qf))]

/-- Strict call-by-name thunk-severing reverse + `safeMon` check for `d = 1`. -/
def normRevStrict (k : Nat) : Poly → Poly → Option Poly
  | [], acc => some acc
  | (m, c) :: rest, acc =>
    match safeMon k m with
    | false => none
    | true =>
      match m with
      | 0 =>
        match c with
        | Int.ofNat 0 => normRevStrict k rest ((0, Int.ofNat 0) :: acc)
        | Int.ofNat (r + 1) => normRevStrict k rest ((0, Int.ofNat (Nat.succ r)) :: acc)
        | Int.negSucc 0 => normRevStrict k rest ((0, Int.negSucc 0) :: acc)
        | Int.negSucc (r + 1) => normRevStrict k rest ((0, Int.negSucc (Nat.succ r)) :: acc)
      | j + 1 =>
        match c with
        | Int.ofNat 0 => normRevStrict k rest ((Nat.succ j, Int.ofNat 0) :: acc)
        | Int.ofNat (r + 1) =>
          normRevStrict k rest ((Nat.succ j, Int.ofNat (Nat.succ r)) :: acc)
        | Int.negSucc 0 => normRevStrict k rest ((Nat.succ j, Int.negSucc 0) :: acc)
        | Int.negSucc (r + 1) =>
          normRevStrict k rest ((Nat.succ j, Int.negSucc (Nat.succ r)) :: acc)

/-- Strict call-by-name thunk-severing reverse + exact division by `d` + `safeMon` check. -/
def divRevStrict (k : Nat) (d : Int) : Poly → Poly → Option Poly
  | [], acc => some acc
  | (m, c) :: rest, acc =>
    match safeMon k m with
    | false => none
    | true =>
      let q := Int.ediv c d
      match intBeq (Int.mul q d) c with
      | false => none
      | true =>
        match m with
        | 0 =>
          match q with
          | Int.ofNat 0 => divRevStrict k d rest ((0, Int.ofNat 0) :: acc)
          | Int.ofNat (r + 1) => divRevStrict k d rest ((0, Int.ofNat (Nat.succ r)) :: acc)
          | Int.negSucc 0 => divRevStrict k d rest ((0, Int.negSucc 0) :: acc)
          | Int.negSucc (r + 1) => divRevStrict k d rest ((0, Int.negSucc (Nat.succ r)) :: acc)
        | j + 1 =>
          match q with
          | Int.ofNat 0 => divRevStrict k d rest ((Nat.succ j, Int.ofNat 0) :: acc)
          | Int.ofNat (r + 1) =>
            divRevStrict k d rest ((Nat.succ j, Int.ofNat (Nat.succ r)) :: acc)
          | Int.negSucc 0 => divRevStrict k d rest ((Nat.succ j, Int.negSucc 0) :: acc)
          | Int.negSucc (r + 1) =>
            divRevStrict k d rest ((Nat.succ j, Int.negSucc (Nat.succ r)) :: acc)

theorem normRevStrict_sound (k : Nat) (x : Nat → ℝ) (p acc out : Poly)
    (hacc : safePoly k acc = true) (h : normRevStrict k p acc = some out) :
    safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc := by
  induction p generalizing acc with
  | nil =>
    simp only [normRevStrict, Option.some.injEq] at h
    subst h
    exact ⟨hacc, by simp [polyEval]⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    unfold normRevStrict at h
    cases hm : safeMon k m
    · rw [hm] at h; cases h
    · rw [hm] at h
      have hacc' : safePoly k ((m, c) :: acc) = true := by simp [safePoly, hm, hacc]
      have hstep : normRevStrict k tl ((m, c) :: acc) = some out := by
        cases m <;> cases c with
        | ofNat r => cases r <;> exact h
        | negSucc r => cases r <;> exact h
      obtain ⟨hs, hev⟩ := ih ((m, c) :: acc) hacc' hstep
      exact ⟨hs, by rw [hev]; simp [polyEval]; ring⟩

theorem divRevStrict_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc out : Poly)
    (hacc : safePoly k acc = true) (h : divRevStrict k d p acc = some out) :
    safePoly k out = true ∧
      (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc := by
  induction p generalizing acc with
  | nil =>
    simp only [divRevStrict, Option.some.injEq] at h
    subst h
    exact ⟨hacc, by simp [polyEval]⟩
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    unfold divRevStrict at h
    cases hm : safeMon k m
    · rw [hm] at h; cases h
    · rw [hm] at h
      dsimp only at h
      cases hq : intBeq (Int.mul (Int.ediv c d) d) c
      · rw [hq] at h; cases h
      · rw [hq] at h
        have hq_eq : (Int.ediv c d : ℝ) * (d : ℝ) = (c : ℝ) := by
          have hi : Int.ediv c d * d = c := by
            simpa only [int_mul_eq] using (intBeq_eq_true_iff _ _).mp hq
          exact_mod_cast hi
        have hacc' : safePoly k ((m, Int.ediv c d) :: acc) = true := by simp [safePoly, hm, hacc]
        have hstep : divRevStrict k d tl ((m, Int.ediv c d) :: acc) = some out := by
          cases m <;> cases hq_val : Int.ediv c d with
          | ofNat r =>
            rw [hq_val] at h
            cases r <;> exact h
          | negSucc r =>
            rw [hq_val] at h
            cases r <;> exact h
        obtain ⟨hs, hev⟩ := ih ((m, Int.ediv c d) :: acc) hacc' hstep
        refine ⟨hs, ?_⟩
        rw [hev]
        simp only [polyEval]
        linear_combination monEval k x m * hq_eq

/-- Combine `sf · (qf · f) + sg · (qg · g)` and divide by nonzero `d`, checking `safeMon k`. -/
def combDivPoly (k : Nat) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (d : Int)
    (f g : Poly) : Option Poly :=
  match intIsZero d with
  | true => none
  | false =>
    match safeMon k qf with
    | false => none
    | true =>
      match safeMon k qg with
      | false => none
      | true =>
        let rev := combPolyRev sf qf sg qg (Nat.add f.length g.length) f g []
        match intBeq d 1 with
        | true => normRevStrict k rev []
        | false => divRevStrict k d rev []

theorem combDivPoly_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (d : Int) (f g out : Poly)
    (hf : safePoly k f = true) (hg : safePoly k g = true)
    (hf0 : polyEval k x f = 0) (hg0 : polyEval k x g = 0)
    (h : combDivPoly k sf qf sg qg d f g = some out) :
    safePoly k out = true ∧ polyEval k x out = 0 := by
  unfold combDivPoly at h
  cases hd0 : intIsZero d
  · rw [hd0] at h
    cases hqf : safeMon k qf
    · rw [hqf] at h; cases h
    · rw [hqf] at h
      cases hqg : safeMon k qg
      · rw [hqg] at h; cases h
      · rw [hqg] at h
        dsimp only at h
        have hd_ne : (d : ℝ) ≠ 0 := by
          have hdi : d ≠ 0 := fun h0 => by subst h0; cases hd0
          exact_mod_cast hdi
        have hrev0 :
            polyEval k x (combPolyRev sf qf sg qg (Nat.add f.length g.length) f g []) = 0 := by
          rw [polyEval_combPolyRev k x sf qf sg qg _ f g [] hqf hqg hf hg, hf0, hg0]
          simp [polyEval]
        cases hd1 : intBeq d 1
        · rw [hd1] at h
          obtain ⟨hs, hev⟩ := divRevStrict_sound k x d _ [] out rfl h
          rw [hrev0] at hev
          simp only [polyEval, mul_zero, add_zero] at hev
          exact ⟨hs, (mul_eq_zero.mp hev).resolve_left hd_ne⟩
        · rw [hd1] at h
          obtain ⟨hs, hev⟩ := normRevStrict_sound k x _ [] out rfl h
          rw [hrev0] at hev
          simp only [polyEval, add_zero] at hev
          exact ⟨hs, hev⟩
  · rw [hd0] at h; cases h

/-! ## Section 3: Binary-indexed basis map, `RedTree`, `StepTree`, and chunk soundness -/

/-- Binary-indexed persistent map for `O(log N)` kernel lookup. -/
inductive BMap (α : Type) where
  | empty
  | node (val : Option α) (left : BMap α) (right : BMap α)

/-- Structural lookup helper in `BMap`. -/
def BMap.getAux {α : Type} : Nat → BMap α → Nat → Option α
  | 0, _, _ => none
  | _, .empty, _ => none
  | d + 1, .node v l r, idx =>
    match Nat.beq idx 0 with
    | true => v
    | false =>
      match Nat.beq (Nat.mod idx 2) 1 with
      | true => BMap.getAux d l (Nat.div idx 2)
      | false => BMap.getAux d r (Nat.div idx 2)

/-- Lookup index `idx < 2^9` in `BMap`. -/
def BMap.get {α : Type} (bm : BMap α) (idx : Nat) : Option α := BMap.getAux 9 bm idx

/-- Structural update helper in `BMap`. -/
def BMap.setAux {α : Type} : Nat → BMap α → Nat → α → BMap α
  | 0, bm, _, _ => bm
  | d + 1, .empty, idx, x =>
    match Nat.beq idx 0 with
    | true => .node (some x) .empty .empty
    | false =>
      match Nat.beq (Nat.mod idx 2) 1 with
      | true => .node none (BMap.setAux d .empty (Nat.div idx 2) x) .empty
      | false => .node none .empty (BMap.setAux d .empty (Nat.div idx 2) x)
  | d + 1, .node v l r, idx, x =>
    match Nat.beq idx 0 with
    | true => .node (some x) l r
    | false =>
      match Nat.beq (Nat.mod idx 2) 1 with
      | true => .node v (BMap.setAux d l (Nat.div idx 2) x) r
      | false => .node v l (BMap.setAux d r (Nat.div idx 2) x)

/-- Set index `idx < 2^9` in `BMap`. -/
def BMap.set {α : Type} (bm : BMap α) (idx : Nat) (x : α) : BMap α := BMap.setAux 9 bm idx x

/-- Structural invariant on all entries stored in a `BMap`. -/
def BMap.Forall {α : Type} (P : α → Prop) : BMap α → Prop
  | .empty => True
  | .node v l r => (∀ a, v = some a → P a) ∧ l.Forall P ∧ r.Forall P

theorem BMap.getAux_forall {α : Type} (P : α → Prop) (d : Nat) (bm : BMap α) (idx : Nat)
    (hbm : bm.Forall P) {a : α} (hg : BMap.getAux d bm idx = some a) : P a := by
  induction d generalizing bm idx with
  | zero => cases hg
  | succ d ih =>
    cases bm with
    | empty => cases hg
    | node v l r =>
      rcases hbm with ⟨hv, hl, hr⟩
      unfold BMap.getAux at hg
      cases h0 : Nat.beq idx 0
      · rw [h0] at hg
        cases h1 : Nat.beq (Nat.mod idx 2) 1
        · rw [h1] at hg; exact ih r (Nat.div idx 2) hr hg
        · rw [h1] at hg; exact ih l (Nat.div idx 2) hl hg
      · rw [h0] at hg; exact hv a hg

theorem BMap.get_forall {α : Type} (P : α → Prop) (bm : BMap α) (idx : Nat)
    (hbm : bm.Forall P) {a : α} (hg : bm.get idx = some a) : P a :=
  BMap.getAux_forall P 9 bm idx hbm hg

theorem BMap.setAux_forall {α : Type} (P : α → Prop) (d : Nat) (bm : BMap α) (idx : Nat) (x : α)
    (hbm : bm.Forall P) (hx : P x) : (BMap.setAux d bm idx x).Forall P := by
  induction d generalizing bm idx with
  | zero => exact hbm
  | succ d ih =>
    cases bm with
    | empty =>
      unfold BMap.setAux
      cases Nat.beq idx 0
      · cases Nat.beq (Nat.mod idx 2) 1
        · exact ⟨(fun _ h => by cases h), trivial, ih .empty _ trivial⟩
        · exact ⟨(fun _ h => by cases h), ih .empty _ trivial, trivial⟩
      · exact ⟨(fun _ h => by cases h; exact hx), trivial, trivial⟩
    | node v l r =>
      rcases hbm with ⟨hv, hl, hr⟩
      unfold BMap.setAux
      cases Nat.beq idx 0
      · cases Nat.beq (Nat.mod idx 2) 1
        · exact ⟨hv, hl, ih r _ hr⟩
        · exact ⟨hv, ih l _ hl, hr⟩
      · exact ⟨(fun _ h => by cases h; exact hx), hl, hr⟩

theorem BMap.set_forall {α : Type} (P : α → Prop) (bm : BMap α) (idx : Nat) (x : α)
    (hbm : bm.Forall P) (hx : P x) : (bm.set idx x).Forall P :=
  BMap.setAux_forall P 9 bm idx x hbm hx

/-- Balanced binary tree of single pseudo-reduction steps `(bidx, q, tlm, hintDiv)`. -/
inductive RedTree where
  | nil
  | one (bidx q tlm : Nat) (hd : Int)
  | seq (l r : RedTree)

/-- Single trace step: either an S-polynomial + reduction tree or a pure reduction tree. -/
inductive Step where
  | spoly (outIdx i j qi qj : Nat) (d0 : Int) (nlm : Nat) (rs : RedTree)
  | red (outIdx src nlm : Nat) (rs : RedTree)

/-- Balanced binary tree of trace steps (guarantees `O(log N)` kernel stack depth). -/
inductive StepTree where
  | nil
  | one (s : Step)
  | seq (l r : StepTree)

/-- Apply a balanced reduction tree to polynomial `f` modulo basis `bm`. -/
def applyRedTree (k : Nat) (bm : BMap Entry) : Poly → RedTree → Option Poly
  | f, .nil => some f
  | f, .one bidx q tlm hd =>
    match bm.get bidx with
    | none => none
    | some (gp, _, cg) =>
      let cf := getCoeff f tlm
      combDivPoly k cg 0 (Int.neg cf) q hd f gp
  | f, .seq l r =>
    match applyRedTree k bm f l with
    | none => none
    | some f1 => applyRedTree k bm f1 r

/-- Execute a single `Step` and insert the resulting polynomial at `outIdx`. -/
def runOneStep (k : Nat) (bm : BMap Entry) : Step → Option (BMap Entry)
  | .spoly outIdx i j qi qj d0 nlm rs =>
    match bm.get i, bm.get j with
    | some (gi, _, ci), some (gj, _, cj) =>
      match combDivPoly k cj qi (Int.neg ci) qj d0 gi gj with
      | none => none
      | some f1 =>
        match applyRedTree k bm f1 rs with
        | none => none
        | some f2 =>
          let nlc := getCoeff f2 nlm
          match intIsZero nlc with
          | true => none
          | false => some (bm.set outIdx (f2, nlm, nlc))
    | _, _ => none
  | .red outIdx src nlm rs =>
    match bm.get src with
    | none => none
    | some (g0, _, _) =>
      match applyRedTree k bm g0 rs with
      | none => none
      | some f2 =>
        let nlc := getCoeff f2 nlm
        match intIsZero nlc with
        | true => none
        | false => some (bm.set outIdx (f2, nlm, nlc))

/-- Execute a balanced `StepTree` on basis `bm`. -/
def runStepTree (k : Nat) (bm : BMap Entry) : StepTree → Option (BMap Entry)
  | .nil => some bm
  | .one s => runOneStep k bm s
  | .seq l r =>
    match runStepTree k bm l with
    | none => none
    | some bm1 => runStepTree k bm1 r

/-- Load initial basis entries `(idx, p, lm)`, checking `safePoly k p` on every entry. -/
def loadEntries (k : Nat) : List (Nat × Poly × Nat) → BMap Entry → Option (BMap Entry)
  | [], acc => some acc
  | (idx, p, lm) :: rest, acc =>
    match safePoly k p with
    | false => none
    | true => loadEntries k rest (acc.set idx (p, lm, getCoeff p lm))

/-- Verify that every `(idx, expected)` in `outputs` matches the polynomial at `idx` in `bm`. -/
def checkOutputs (bm : BMap Entry) : List (Nat × Poly) → Bool
  | [] => true
  | (idx, expected) :: rest =>
    match bm.get idx with
    | some (p, _, _) =>
      match polyBeq p expected with
      | true => checkOutputs bm rest
      | false => false
    | none => false

/-- Check an entire chunk: load `inputs`, execute `steps`, and verify `outputs`. -/
def checkChunk (k : Nat) (inputs : List (Nat × Poly × Nat)) (steps : StepTree)
    (outputs : List (Nat × Poly)) : Bool :=
  match loadEntries k inputs .empty with
  | none => false
  | some bm =>
    match runStepTree k bm steps with
    | none => false
    | some bm' => checkOutputs bm' outputs

/-- Check complex unsatisfiability (`1 ∈ I`) from `inputs` via `steps`, ending at `finalIdx`. -/
def checkUnsat (k : Nat) (inputs : List (Nat × Poly × Nat)) (steps : StepTree)
    (finalIdx : Nat) : Bool :=
  checkChunk k inputs steps [(finalIdx, [(0, 1)])]

theorem safeMon_zero (k : Nat) : safeMon k 0 = true := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

theorem applyRedTree_sound (k : Nat) (x : Nat → ℝ) (bm : BMap Entry) (f out : Poly) (rt : RedTree)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (hf : safePoly k f = true) (hf0 : polyEval k x f = 0)
    (h : applyRedTree k bm f rt = some out) :
    safePoly k out = true ∧ polyEval k x out = 0 := by
  induction rt generalizing f out with
  | nil =>
    simp only [applyRedTree, Option.some.injEq] at h
    subst h
    exact ⟨hf, hf0⟩
  | one bidx q tlm hd =>
    unfold applyRedTree at h
    cases hg : bm.get bidx with
    | none => rw [hg] at h; cases h
    | some e =>
      rcases e with ⟨gp, gl, cg⟩
      rw [hg] at h
      obtain ⟨hgp_s, hgp_0⟩ := BMap.get_forall _ bm bidx hbm hg
      exact combDivPoly_sound k x cg 0 (Int.neg (getCoeff f tlm)) q hd f gp out
        hf hgp_s hf0 hgp_0 h
  | seq l r ihl ihr =>
    unfold applyRedTree at h
    cases hl : applyRedTree k bm f l with
    | none => rw [hl] at h; cases h
    | some f1 =>
      rw [hl] at h
      obtain ⟨hf1_s, hf1_0⟩ := ihl f f1 hf hf0 hl
      exact ihr f1 out hf1_s hf1_0 h

theorem runOneStep_sound (k : Nat) (x : Nat → ℝ) (bm bm' : BMap Entry) (s : Step)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (h : runOneStep k bm s = some bm') :
    bm'.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
  cases s with
  | spoly outIdx i j qi qj d0 nlm rs =>
    unfold runOneStep at h
    dsimp only at h
    cases hi : bm.get i with
    | none => rw [hi] at h; cases h
    | some ei =>
      rcases ei with ⟨gi, lmi, ci⟩
      cases hj : bm.get j with
      | none => rw [hi, hj] at h; cases h
      | some ej =>
        rcases ej with ⟨gj, lmj, cj⟩
        rw [hi, hj] at h
        dsimp only at h
        cases hf1 : combDivPoly k cj qi (Int.neg ci) qj d0 gi gj with
        | none => rw [hf1] at h; cases h
        | some f1 =>
          rw [hf1] at h
          dsimp only at h
          cases hf2 : applyRedTree k bm f1 rs with
          | none => rw [hf2] at h; cases h
          | some f2 =>
            rw [hf2] at h
            dsimp only at h
            cases hz : intIsZero (getCoeff f2 nlm)
            · rw [hz] at h
              cases h
              obtain ⟨hgi_s, hgi_0⟩ := BMap.get_forall _ bm i hbm hi
              obtain ⟨hgj_s, hgj_0⟩ := BMap.get_forall _ bm j hbm hj
              obtain ⟨hf1_s, hf1_0⟩ :=
                combDivPoly_sound k x cj qi (Int.neg ci) qj d0 gi gj f1
                  hgi_s hgj_s hgi_0 hgj_0 hf1
              obtain ⟨hf2_s, hf2_0⟩ := applyRedTree_sound k x bm f1 f2 rs hbm hf1_s hf1_0 hf2
              exact BMap.set_forall _ bm outIdx _ hbm ⟨hf2_s, hf2_0⟩
            · rw [hz] at h; cases h
  | red outIdx src nlm rs =>
    unfold runOneStep at h
    dsimp only at h
    cases hs : bm.get src with
    | none => rw [hs] at h; cases h
    | some e0 =>
      rcases e0 with ⟨g0, lm0, c0⟩
      rw [hs] at h
      dsimp only at h
      cases hf2 : applyRedTree k bm g0 rs with
      | none => rw [hf2] at h; cases h
      | some f2 =>
        rw [hf2] at h
        dsimp only at h
        cases hz : intIsZero (getCoeff f2 nlm)
        · rw [hz] at h
          cases h
          obtain ⟨hg0_s, hg0_0⟩ := BMap.get_forall _ bm src hbm hs
          obtain ⟨hf2_s, hf2_0⟩ := applyRedTree_sound k x bm g0 f2 rs hbm hg0_s hg0_0 hf2
          exact BMap.set_forall _ bm outIdx _ hbm ⟨hf2_s, hf2_0⟩
        · rw [hz] at h; cases h

theorem runStepTree_sound (k : Nat) (x : Nat → ℝ) (bm bm' : BMap Entry) (st : StepTree)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (h : runStepTree k bm st = some bm') :
    bm'.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
  induction st generalizing bm bm' with
  | nil =>
    simp only [runStepTree, Option.some.injEq] at h
    subst h; exact hbm
  | one s => exact runOneStep_sound k x bm bm' s hbm h
  | seq l r ihl ihr =>
    unfold runStepTree at h
    cases hl : runStepTree k bm l with
    | none => rw [hl] at h; cases h
    | some bm1 =>
      rw [hl] at h
      exact ihr bm1 bm' (ihl bm bm1 hbm hl) h

theorem loadEntries_sound (k : Nat) (x : Nat → ℝ) (inputs : List (Nat × Poly × Nat))
    (acc bm : BMap Entry)
    (hacc : acc.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (hin : ∀ e ∈ inputs, polyEval k x e.2.1 = 0)
    (h : loadEntries k inputs acc = some bm) :
    bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
  induction inputs generalizing acc with
  | nil =>
    simp only [loadEntries, Option.some.injEq] at h
    subst h; exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨idx, p, lm⟩
    unfold loadEntries at h
    cases hs : safePoly k p
    · rw [hs] at h; cases h
    · rw [hs] at h
      have hp0 : polyEval k x p = 0 := hin (idx, p, lm) (by simp)
      have htl : ∀ e ∈ tl, polyEval k x e.2.1 = 0 :=
        fun e he => hin e (List.mem_cons_of_mem _ he)
      exact ih _ (BMap.set_forall _ acc idx _ hacc ⟨hs, hp0⟩) htl h

theorem checkOutputs_sound (k : Nat) (x : Nat → ℝ) (bm : BMap Entry) (outputs : List (Nat × Poly))
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (h : checkOutputs bm outputs = true) :
    ∀ o ∈ outputs, polyEval k x o.2 = 0 := by
  induction outputs with
  | nil => intro o ho; cases ho
  | cons hd tl ih =>
    rcases hd with ⟨idx, expected⟩
    unfold checkOutputs at h
    cases hg : bm.get idx with
    | none => rw [hg] at h; cases h
    | some e =>
      rcases e with ⟨p, lm, lc⟩
      rw [hg] at h
      dsimp only at h
      cases hbeq : polyBeq p expected
      · rw [hbeq] at h; cases h
      · rw [hbeq] at h
        have hpe : p = expected := (polyBeq_eq_true_iff p expected).mp hbeq
        subst hpe
        intro o ho
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact (BMap.get_forall _ bm idx hbm hg).2
        · exact ih h o hmem

/-- **Master Chunk Soundness:** if `checkChunk` succeeds and all input polynomials vanish at `x`,
then all verified output polynomials vanish at `x`. -/
theorem checkChunk_sound (k : Nat) (x : Nat → ℝ)
    (inputs : List (Nat × Poly × Nat)) (steps : StepTree) (outputs : List (Nat × Poly))
    (hchk : checkChunk k inputs steps outputs = true)
    (hin : ∀ e ∈ inputs, polyEval k x e.2.1 = 0) :
    ∀ o ∈ outputs, polyEval k x o.2 = 0 := by
  unfold checkChunk at hchk
  cases hl : loadEntries k inputs .empty with
  | none => rw [hl] at hchk; cases hchk
  | some bm =>
    rw [hl] at hchk
    dsimp only at hchk
    cases hr : runStepTree k bm steps with
    | none => rw [hr] at hchk; cases hchk
    | some bm' =>
      rw [hr] at hchk
      have hbm := loadEntries_sound k x inputs .empty bm trivial hin hl
      have hbm' := runStepTree_sound k x bm bm' steps hbm hr
      exact checkOutputs_sound k x bm' outputs hbm' hchk

/-- **Master Nullstellensatz Soundness:** if `checkUnsat` succeeds, no `x` can simultaneously
annihilate all input polynomials. -/
theorem checkUnsat_sound (k : Nat) (x : Nat → ℝ)
    (inputs : List (Nat × Poly × Nat)) (steps : StepTree) (finalIdx : Nat)
    (hchk : checkUnsat k inputs steps finalIdx = true)
    (hin : ∀ e ∈ inputs, polyEval k x e.2.1 = 0) : False := by
  have h1 := checkChunk_sound k x inputs steps [(finalIdx, [(0, 1)])] hchk hin
    (finalIdx, [(0, 1)]) (by simp)
  simp [polyEval, monEval_zero] at h1

/-! ## Section 4: Integer matrix verification helpers for Lyapunov certificates -/

/-- Entry `(i, j)` of a row-major `List (List Int)` matrix (default `0`). -/
def matAt (M : List (List Int)) (i j : Nat) : Int :=
  (M.getD i []).getD j 0

/-- Tail-recursive integer dot product of two equal-length lists. -/
def dotList : List Int → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | a :: as, b :: bs, acc => dotList as bs (Int.add acc (Int.mul a b))

/-- Verify one row of `A * B = C`, where `colsB` stores the columns of `B`. -/
def checkRowMul (rowA : List Int) : List (List Int) → List Int → Bool
  | [], [] => true
  | colB :: colsB, c :: cs =>
    match intBeq (dotList rowA colB 0) c with
    | true => checkRowMul rowA colsB cs
    | false => false
  | _, _ => false

/-- Verify a slice of rows of `A * B = C`. -/
def checkRowsMul (colsB : List (List Int)) : List (List Int) → List (List Int) → Bool
  | [], [] => true
  | rA :: rAs, rC :: rCs =>
    match checkRowMul rA colsB rC with
    | true => checkRowsMul colsB rAs rCs
    | false => false
  | _, _ => false

/-- Check `colsB` is the transpose of `rowsB` on `n × n`. -/
def checkRowTranspose (i : Nat) (row : List Int) : List (List Int) → Bool
  | [] => match row with | [] => true | _ => false
  | col :: cols =>
    match row with
    | [] => false
    | x :: xs =>
      match intBeq (col.getD i 0) x with
      | true => checkRowTranspose i xs cols
      | false => false

/-- Check `cols` is the exact transpose of `rows` starting at row index `i`. -/
def checkTransposeAux (cols : List (List Int)) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, r :: rs =>
    match checkRowTranspose i r cols with
    | true => checkTransposeAux cols (Nat.add i 1) rs
    | false => false

/-- Right-multiply a row vector by block-diagonal `J = diag([[0,-1],[1,0]])`. -/
def applyJRight : List Int → List Int
  | x :: y :: rest => y :: Int.neg x :: applyJRight rest
  | other => other

/-- Build rows of `Uᵀ · J` directly from the columns `uCols` of `U`. -/
def buildUJRows (uCols : List (List Int)) : List (List Int) :=
  uCols.map applyJRight

/-- Check exact length `n` on a list of rows. -/
def checkRowLens (n : Nat) : List (List Int) → Bool
  | [] => true
  | r :: rs =>
    match Nat.beq r.length n with
    | true => checkRowLens n rs
    | false => false

/-- Sum of `|x|` over a list of integers. -/
def l1List : List Int → Int → Int
  | [], acc => acc
  | x :: xs, acc => l1List xs (Int.add acc (Int.ofNat x.natAbs))

/-- Masked `ℓ₁` sum over a list: ignores entries where `exactMask` is `true`. -/
def l1Masked : List Bool → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | true :: ms, _ :: xs, acc => l1Masked ms xs acc
  | false :: ms, x :: xs, acc => l1Masked ms xs (Int.add acc (Int.ofNat x.natAbs))

/-- Check strict diagonal dominance `|row[a]| > ∑_{b ≠ a} |row[b]|` on one row `a`. -/
def checkDiagDomRow (a : Nat) (row : List Int) : Bool :=
  let diagAbs := Int.ofNat (row.getD a 0).natAbs
  let totAbs := l1List row 0
  decide (totAbs < Int.add diagAbs diagAbs)

/-- Check strict diagonal dominance on all rows starting at index `a`. -/
def checkDiagDomMat : Nat → List (List Int) → Bool
  | _, [] => true
  | a, r :: rs =>
    match checkDiagDomRow a r with
    | true => checkDiagDomMat (Nat.add a 1) rs
    | false => false

/-- Sum `|rowT1[b] + colT1[b]|` over all `b ≠ a`. -/
def sumQRowAbsGo (a : Nat) : Nat → List Int → List Int → Int → Int
  | _, [], _, s => s
  | _, _, [], s => s
  | b, x :: xs, y :: ys, s =>
    match Nat.beq b a with
    | true => sumQRowAbsGo a (Nat.add b 1) xs ys s
    | false =>
      sumQRowAbsGo a (Nat.add b 1) xs ys (Int.add s (Int.ofNat (Int.add x y).natAbs))

/-- Check row `a` of symmetric `Q_hat = T₁ + T₁ᵀ` is strictly diagonally dominant by more than
the `ℓ₁` error margin. -/
def checkLyapRow (sumRowUJW sumColV : Int) (a : Nat) (rowT1 colT1 : List Int)
    (rL1 cL1 : Int) : Bool :=
  let qaa := Int.add (rowT1.getD a 0) (colT1.getD a 0)
  let offAbs := sumQRowAbsGo a 0 rowT1 colT1 0
  let errSum := Int.add (Int.mul rL1 sumColV) (Int.mul sumRowUJW cL1)
  decide (Int.add offAbs errSum < qaa)

/-- Check the Lyapunov diagonal dominance condition on all rows `a = 0, …, n - 1`. -/
def checkLyapAll (sumRowUJW sumColV : Int) :
    Nat → List (List Int) → List (List Int) → List Int → List Int → Bool
  | _, [], [], [], [] => true
  | a, rT :: rTs, cT :: cTs, rL :: rLs, cL :: cLs =>
    match checkLyapRow sumRowUJW sumColV a rT cT rL cL with
    | true => checkLyapAll sumRowUJW sumColV (Nat.add a 1) rTs cTs rLs cLs
    | false => false
  | _, _, _, _, _ => false

/-- Top-level `Bool` checker for `Q_hat` Lyapunov diagonal dominance. -/
def checkLyapunovQ (exactMask : List Bool) (ujwRows vCols t1Rows t1Cols : List (List Int)) : Bool :=
  let rL1s := ujwRows.map (fun r => l1Masked exactMask r 0)
  let cL1s := vCols.map (fun c => l1List c 0)
  let sumRowUJW := l1List rL1s 0
  let sumColV := l1List cL1s 0
  checkLyapAll sumRowUJW sumColV 0 t1Rows t1Cols rL1s cL1s

/-! ### List-to-`Finset.sum` bridge lemmas -/

theorem dotList_eq_sum (n : Nat) (xs ys : List Int) (acc : Int)
    (hx : xs.length = n) (hy : ys.length = n) :
    dotList xs ys acc = acc + ∑ k : Fin n, xs.getD k.val 0 * ys.getD k.val 0 := by
  induction n generalizing xs ys acc with
  | zero =>
    cases xs <;> cases ys <;> simp_all [dotList]
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      cases ys with
      | nil => simp at hy
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        simp only [dotList, Fin.sum_univ_succ]
        rw [ih as bs (Int.add acc (Int.mul a b)) hx hy]
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          int_add_eq, int_mul_eq]
        omega

theorem l1List_eq_sum (n : Nat) (xs : List Int) (acc : Int) (hx : xs.length = n) :
    l1List xs acc = acc + ∑ k : Fin n, |xs.getD k.val 0| := by
  induction n generalizing xs acc with
  | zero =>
    cases xs <;> simp_all [l1List]
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      simp only [l1List, Fin.sum_univ_succ]
      rw [ih as _ hx]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, int_add_eq]
      have habs : (Int.ofNat a.natAbs : Int) = |a| := Int.natCast_natAbs a
      rw [habs]
      omega

theorem l1Masked_eq_sum (n : Nat) (ms : List Bool) (xs : List Int) (acc : Int)
    (hm : ms.length = n) (hx : xs.length = n) :
    l1Masked ms xs acc =
      acc + ∑ k : Fin n, if ms.getD k.val false then (0 : Int) else |xs.getD k.val 0| := by
  induction n generalizing ms xs acc with
  | zero =>
    cases ms <;> cases xs <;> simp_all [l1Masked]
  | succ n ih =>
    cases ms with
    | nil => simp at hm
    | cons m ms =>
      cases xs with
      | nil => simp at hx
      | cons a as =>
        simp only [List.length_cons, Nat.succ.injEq] at hm hx
        cases m
        · simp only [l1Masked, Fin.sum_univ_succ]
          rw [ih ms as _ hm hx]
          simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
            Bool.false_eq_true, ↓reduceIte, int_add_eq]
          have habs : (Int.ofNat a.natAbs : Int) = |a| := Int.natCast_natAbs a
          rw [habs]
          omega
        · simp only [l1Masked, Fin.sum_univ_succ]
          rw [ih ms as _ hm hx]
          simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
            ↓reduceIte, zero_add]

theorem checkRowLens_getD (n : Nat) (rows : List (List Int))
    (h : checkRowLens n rows = true) (i : Nat) (hi : i < rows.length) :
    (rows.getD i []).length = n := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    unfold checkRowLens at h
    cases hl : Nat.beq r.length n
    · rw [hl] at h; cases h
    · rw [hl] at h
      cases i with
      | zero => simpa using (natBeq_iff _ _).mp hl
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        simpa using ih h i' hi

theorem checkRowMul_sound (n : Nat) (rowA : List Int) (colsB : List (List Int)) (rowC : List Int)
    (hA : rowA.length = n) (hBlen : colsB.length = n) (hBrows : checkRowLens n colsB = true)
    (hC : rowC.length = n) (h : checkRowMul rowA colsB rowC = true) (b : Fin n) :
    rowC.getD b.val 0 = ∑ k : Fin n, rowA.getD k.val 0 * (colsB.getD b.val []).getD k.val 0 := by
  have hgen : ∀ (m : Nat) (cs : List (List Int)) (rs : List Int),
      cs.length = m → checkRowLens n cs = true → rs.length = m →
      checkRowMul rowA cs rs = true →
      ∀ j : Fin m, rs.getD j.val 0 =
        ∑ k : Fin n, rowA.getD k.val 0 * (cs.getD j.val []).getD k.val 0 := by
    intro m cs rs hcs hcl hrs hcm j
    induction m generalizing cs rs with
    | zero => exact Fin.elim0 j
    | succ m ih =>
      cases cs with
      | nil => simp at hcs
      | cons c1 cs' =>
        cases rs with
        | nil => simp at hrs
        | cons r1 rs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hcs hrs
          unfold checkRowLens at hcl
          cases hl1 : Nat.beq c1.length n
          · rw [hl1] at hcl; cases hcl
          · rw [hl1] at hcl
            unfold checkRowMul at hcm
            cases hdot : intBeq (dotList rowA c1 0) r1
            · rw [hdot] at hcm; cases hcm
            · rw [hdot] at hcm
              refine Fin.cases ?_ ?_ j
              · simp only [Fin.val_zero, List.getD_cons_zero]
                have heq : dotList rowA c1 0 = r1 := (intBeq_eq_true_iff _ _).mp hdot
                rw [← heq, dotList_eq_sum n rowA c1 0 hA ((natBeq_iff _ _).mp hl1), zero_add]
              · intro j'
                simp only [Fin.val_succ, List.getD_cons_succ]
                exact ih cs' rs' hcs hcl hrs hcm j'
  exact hgen n colsB rowC hBlen hBrows hC h b

theorem checkRowsMul_sound (n : Nat) (colsB rowsA rowsC : List (List Int))
    (hBlen : colsB.length = n) (hBrows : checkRowLens n colsB = true)
    (hArows : checkRowLens n rowsA = true) (hCrows : checkRowLens n rowsC = true)
    (h : checkRowsMul colsB rowsA rowsC = true) (a : Nat) (ha : a < rowsA.length) (b : Fin n) :
    matAt rowsC a b.val =
      ∑ k : Fin n, matAt rowsA a k.val * (colsB.getD b.val []).getD k.val 0 := by
  induction rowsA generalizing rowsC a with
  | nil => simp at ha
  | cons rA rAs ih =>
    cases rowsC with
    | nil => cases h
    | cons rC rCs =>
      unfold checkRowLens at hArows hCrows
      cases hlA : Nat.beq rA.length n
      · rw [hlA] at hArows; cases hArows
      · rw [hlA] at hArows
        cases hlC : Nat.beq rC.length n
        · rw [hlC] at hCrows; cases hCrows
        · rw [hlC] at hCrows
          unfold checkRowsMul at h
          cases hrm : checkRowMul rA colsB rC
          · rw [hrm] at h; cases h
          · rw [hrm] at h
            cases a with
            | zero =>
              simpa [matAt] using checkRowMul_sound n rA colsB rC
                ((natBeq_iff _ _).mp hlA) hBlen hBrows ((natBeq_iff _ _).mp hlC) hrm b
            | succ a' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
              simpa [matAt] using ih rCs hArows hCrows h a' ha

theorem checkTransposeAux_sound (cols rows : List (List Int)) (off : Nat)
    (h : checkTransposeAux cols off rows = true)
    (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < cols.length) :
    (cols.getD j []).getD (off + i) 0 = (rows.getD i []).getD j 0 := by
  have hrow : ∀ (r : List Int) (cs : List (List Int)) (idx : Nat),
      checkRowTranspose idx r cs = true →
      ∀ colIdx, colIdx < cs.length → (cs.getD colIdx []).getD idx 0 = r.getD colIdx 0 := by
    intro r cs idx hrt colIdx hci
    induction cs generalizing r colIdx with
    | nil => simp at hci
    | cons c cs' ih =>
      cases r with
      | nil => cases hrt
      | cons x xs =>
        unfold checkRowTranspose at hrt
        dsimp only at hrt
        cases heq : intBeq (c.getD idx 0) x
        · rw [heq] at hrt; cases hrt
        · rw [heq] at hrt
          cases colIdx with
          | zero => simpa using (intBeq_eq_true_iff _ _).mp heq
          | succ c' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hci
            simpa using ih xs hrt c' hci
  induction rows generalizing off i with
  | nil => simp at hi
  | cons r rs ih =>
    unfold checkTransposeAux at h
    cases hrt : checkRowTranspose off r cols
    · rw [hrt] at h; cases h
    · rw [hrt] at h
      cases i with
      | zero => simpa using hrow r cols off hrt j hj
      | succ i' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
        have hsub := ih (Nat.add off 1) h i' hi
        have hidx : Nat.add off 1 + i' = off + (i' + 1) := by rw [nat_add_eq]; omega
        rw [hidx] at hsub
        simpa using hsub

theorem applyJRight_length (l : List Int) : (applyJRight l).length = l.length := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    simp only [applyJRight, List.length_cons, applyJRight_length rest]

/-- Skew-symmetric block-diagonal matrix `J = diag([[0, -1], [1, 0]])` on `Fin n`. -/
def matJ (n : Nat) (i j : Fin n) : Int :=
  if i.val % 2 = 0 ∧ j.val = i.val + 1 then -1
  else if i.val % 2 = 1 ∧ i.val = j.val + 1 then 1
  else 0

theorem matJ_skew (n : Nat) (i j : Fin n) : matJ n i j = -matJ n j i := by
  unfold matJ
  by_cases h1 : i.val % 2 = 0 ∧ j.val = i.val + 1
  · have h2 : ¬(j.val % 2 = 0 ∧ i.val = j.val + 1) := by omega
    have h3 : j.val % 2 = 1 ∧ j.val = i.val + 1 := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3]
  · by_cases h2 : i.val % 2 = 1 ∧ i.val = j.val + 1
    · have h3 : j.val % 2 = 0 ∧ i.val = j.val + 1 := by omega
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]; rfl
    · have h3 : ¬(j.val % 2 = 0 ∧ i.val = j.val + 1) := by omega
      have h4 : ¬(j.val % 2 = 1 ∧ j.val = i.val + 1) := by omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; rfl

theorem applyJRight_getD (p : Nat) (l : List Int) (hl : l.length = 2 * p) (k : Fin (2 * p)) :
    (applyJRight l).getD k.val 0 = ∑ r : Fin (2 * p), l.getD r.val 0 * matJ (2 * p) r k := by
  have hspec : ∀ (q : Nat) (xs : List Int), xs.length = 2 * q →
      ∀ j : Nat, j < 2 * q →
        (applyJRight xs).getD j 0 =
          if j % 2 = 0 then xs.getD (j + 1) 0 else -xs.getD (j - 1) 0 := by
    intro q xs hxs j hj
    induction q generalizing xs j with
    | zero => omega
    | succ q ih =>
      cases xs with
      | nil => simp at hxs
      | cons x rest =>
        cases rest with
        | nil => simp only [List.length_cons, List.length_nil] at hxs; omega
        | cons y tl =>
          simp only [List.length_cons] at hxs
          have htl : tl.length = 2 * q := by omega
          cases j with
          | zero => simp [applyJRight]
          | succ j1 =>
            cases j1 with
            | zero => simp [applyJRight, int_neg_eq]
            | succ j2 =>
              have hj2 : j2 < 2 * q := by omega
              have ihj := ih tl htl j2 hj2
              have hmod : (j2 + 2) % 2 = j2 % 2 := by omega
              change (applyJRight tl).getD j2 0 = _
              rw [ihj, hmod]
              by_cases hp : j2 % 2 = 0
              · rw [ite_eq_left hp, ite_eq_left hp]; rfl
              · rw [ite_eq_right hp, ite_eq_right hp]
                have hget : (x :: y :: tl).getD (j2 + 2 - 1) 0 = tl.getD (j2 - 1) 0 := by
                  cases j2 with
                  | zero => omega
                  | succ m => rfl
                rw [hget]
  rw [hspec p l hl k.val k.isLt]
  by_cases hpar : k.val % 2 = 0
  · simp only [hpar, ↓reduceIte]
    have hk1 : k.val + 1 < 2 * p := by omega
    let r0 : Fin (2 * p) := ⟨k.val + 1, hk1⟩
    rw [Finset.sum_eq_single r0]
    · have h1 : ¬(r0.val % 2 = 0 ∧ k.val = r0.val + 1) := by dsimp [r0]; omega
      have h2 : r0.val % 2 = 1 ∧ r0.val = k.val + 1 := by dsimp [r0]; omega
      have hJ : matJ (2 * p) r0 k = 1 := by unfold matJ; rw [ite_eq_right h1, ite_eq_left h2]
      rw [hJ, mul_one]
    · intro r _ hne
      have hne' : r.val ≠ k.val + 1 := fun h => hne (Fin.ext h)
      have hJ0 : matJ (2 * p) r k = 0 := by
        unfold matJ
        have h1 : ¬(r.val % 2 = 0 ∧ k.val = r.val + 1) := by omega
        have h2 : ¬(r.val % 2 = 1 ∧ r.val = k.val + 1) := by omega
        simp [h1, h2]
      simp [hJ0]
    · intro h; exact absurd (Finset.mem_univ r0) h
  · simp only [hpar, ↓reduceIte]
    have hk0 : k.val - 1 < 2 * p := by omega
    let r0 : Fin (2 * p) := ⟨k.val - 1, hk0⟩
    rw [Finset.sum_eq_single r0]
    · have h1 : r0.val % 2 = 0 ∧ k.val = r0.val + 1 := by dsimp [r0]; omega
      have hJ : matJ (2 * p) r0 k = -1 := by unfold matJ; rw [ite_eq_left h1]
      rw [hJ, mul_neg_one]
    · intro r _ hne
      have hne' : r.val ≠ k.val - 1 := fun h => hne (Fin.ext h)
      have hJ0 : matJ (2 * p) r k = 0 := by
        unfold matJ
        have h1 : ¬(r.val % 2 = 0 ∧ k.val = r.val + 1) := by omega
        have h2 : ¬(r.val % 2 = 1 ∧ r.val = k.val + 1) := by omega
        simp [h1, h2]
      simp [hJ0]
    · intro h; exact absurd (Finset.mem_univ r0) h

theorem checkDiagDomMat_sound (n : Nat) (rows : List (List Int))
    (hlen : rows.length = n) (hrlens : checkRowLens n rows = true)
    (h : checkDiagDomMat 0 rows = true) (a : Fin n) :
    ∑ b ∈ Finset.univ.erase a, |matAt rows a.val b.val| < |matAt rows a.val a.val| := by
  have hgen : ∀ (off : Nat) (rs : List (List Int)),
      checkRowLens n rs = true → checkDiagDomMat off rs = true →
      ∀ (i : Nat) (idx : Fin n), i < rs.length → idx.val = off + i →
        ∑ b ∈ Finset.univ.erase idx, |(rs.getD i []).getD b.val 0| <
          |(rs.getD i []).getD idx.val 0| := by
    intro off rs hrl hdd i idx hi hidx
    induction rs generalizing off i with
    | nil => simp at hi
    | cons r rs' ih =>
      unfold checkRowLens at hrl
      cases hl1 : Nat.beq r.length n
      · rw [hl1] at hrl; cases hrl
      · rw [hl1] at hrl
        unfold checkDiagDomMat at hdd
        cases hr1 : checkDiagDomRow off r
        · rw [hr1] at hdd; cases hdd
        · rw [hr1] at hdd
          cases i with
          | zero =>
            have hidx0 : idx.val = off := by omega
            simp only [List.getD_cons_zero, hidx0]
            unfold checkDiagDomRow at hr1
            have hlt_int : l1List r 0 <
                Int.add (Int.ofNat (r.getD off 0).natAbs) (Int.ofNat (r.getD off 0).natAbs) :=
              of_decide_eq_true hr1
            rw [l1List_eq_sum n r 0 ((natBeq_iff _ _).mp hl1), zero_add, int_add_eq] at hlt_int
            have hsplit := Finset.add_sum_erase Finset.univ (fun b : Fin n => |r.getD b.val 0|)
              (Finset.mem_univ idx)
            rw [hidx0] at hsplit
            have habs : (Int.ofNat (r.getD off 0).natAbs : Int) = |r.getD off 0| :=
              Int.natCast_natAbs _
            rw [habs] at hlt_int
            linarith
          | succ i' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
            have hidx' : idx.val = Nat.add off 1 + i' := by rw [nat_add_eq]; omega
            simpa using ih (Nat.add off 1) hrl hdd i' hi hidx'
  simpa [matAt] using hgen 0 rows hrlens h a.val a (by omega) (by omega)

theorem sumQRowAbsGo_eq (n : Nat) (a : Fin n) (rT cT : List Int)
    (hr : rT.length = n) (hc : cT.length = n) :
    sumQRowAbsGo a.val 0 rT cT 0 =
      ∑ b ∈ Finset.univ.erase a, |rT.getD b.val 0 + cT.getD b.val 0| := by
  have hgo : ∀ (b0 : Nat) (xs ys : List Int) (s : Int),
      xs.length = n - b0 → ys.length = n - b0 → b0 ≤ n →
      sumQRowAbsGo a.val b0 xs ys s =
        s + ∑ b : Fin n, if b0 ≤ b.val ∧ b ≠ a then
          |xs.getD (b.val - b0) 0 + ys.getD (b.val - b0) 0| else 0 := by
    intro b0 xs ys s hxs hys hb0
    induction hrem : n - b0 generalizing b0 xs ys s with
    | zero =>
      rw [hrem] at hxs hys
      cases xs with
      | nil =>
        simp only [sumQRowAbsGo]
        have h0 : ∑ b : Fin n,
            (if b0 ≤ b.val ∧ b ≠ a then
              |[].getD (b.val - b0) 0 + ys.getD (b.val - b0) 0| else 0) = 0 :=
          Finset.sum_eq_zero fun b _ => by
            have : ¬(b0 ≤ b.val) := by omega
            simp [this]
        rw [h0, add_zero]
      | cons _ _ => simp at hxs
    | succ m ih =>
      rw [hrem] at hxs hys
      cases xs with
      | nil => simp at hxs
      | cons x xs' =>
        cases ys with
        | nil => simp at hys
        | cons y ys' =>
          simp only [List.length_cons, Nat.succ.injEq] at hxs hys
          have hlt : b0 < n := by omega
          let b0f : Fin n := ⟨b0, hlt⟩
          have hsub_rem : n - Nat.add b0 1 = m := by rw [nat_add_eq]; omega
          have hb1_le : Nat.add b0 1 ≤ n := by rw [nat_add_eq]; omega
          have hsplit_sum :
              ∑ b : Fin n, (if b0 ≤ b.val ∧ b ≠ a then
                  |(x :: xs').getD (b.val - b0) 0 + (y :: ys').getD (b.val - b0) 0| else 0) =
              (if b0f ≠ a then |x + y| else 0) +
                ∑ b : Fin n, (if Nat.add b0 1 ≤ b.val ∧ b ≠ a then
                  |xs'.getD (b.val - Nat.add b0 1) 0 + ys'.getD (b.val - Nat.add b0 1) 0|
                  else 0) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0f)]
            congr 1
            · simp [b0f]
            · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0f)]
              have hz : (if Nat.add b0 1 ≤ b0f.val ∧ b0f ≠ a then
                  |xs'.getD (b0f.val - Nat.add b0 1) 0 + ys'.getD (b0f.val - Nat.add b0 1) 0|
                  else 0) = 0 := by
                have : ¬(Nat.add b0 1 ≤ b0f.val) := by dsimp [b0f]; omega
                simp [this]
              rw [hz, zero_add]
              refine Finset.sum_congr rfl fun b hb => ?_
              have hne : b.val ≠ b0 := fun he => (Finset.mem_erase.mp hb).1 (Fin.ext he)
              by_cases hge : b0 ≤ b.val
              · have hge1 : Nat.add b0 1 ≤ b.val := by rw [nat_add_eq]; omega
                have hd : b.val - b0 = (b.val - Nat.add b0 1) + 1 := by rw [nat_add_eq]; omega
                simp [hge, hge1, hd]
              · have hnge1 : ¬(Nat.add b0 1 ≤ b.val) := by rw [nat_add_eq]; omega
                simp [hge, hnge1]
          unfold sumQRowAbsGo
          cases hbeq : Nat.beq b0 a.val
          · dsimp only
            have hne : b0f ≠ a := fun he => by
              have : b0 = a.val := congrArg Fin.val he
              exact (natBeq_false_iff b0 a.val).mp hbeq this
            rw [ih (Nat.add b0 1) xs' ys' _ (by rw [hsub_rem]; exact hxs)
              (by rw [hsub_rem]; exact hys) hb1_le hsub_rem, hsplit_sum]
            rw [ite_eq_left hne]
            simp only [int_add_eq]
            have habs : (Int.ofNat (x + y).natAbs : Int) = |x + y| := Int.natCast_natAbs _
            rw [habs]; omega
          · dsimp only
            have heq : b0f = a := Fin.ext ((natBeq_iff b0 a.val).mp hbeq)
            rw [ih (Nat.add b0 1) xs' ys' _ (by rw [hsub_rem]; exact hxs)
              (by rw [hsub_rem]; exact hys) hb1_le hsub_rem, hsplit_sum]
            simp [heq]
  rw [hgo 0 rT cT 0 (by simpa using hr) (by simpa using hc) (Nat.zero_le n), zero_add]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun b _ => by simp)
  ext b
  simp [Finset.mem_erase]

theorem checkLyapunovQ_sound (n : Nat) (exactMask : List Bool)
    (ujwRows vCols t1Rows t1Cols : List (List Int))
    (hmask : exactMask.length = n)
    (hUlen : ujwRows.length = n) (hUrows : checkRowLens n ujwRows = true)
    (hVlen : vCols.length = n) (hVrows : checkRowLens n vCols = true)
    (hTrlen : t1Rows.length = n) (hTrrows : checkRowLens n t1Rows = true)
    (hTclen : t1Cols.length = n) (hTcrows : checkRowLens n t1Cols = true)
    (hTtrans : checkTransposeAux t1Cols 0 t1Rows = true)
    (hchk : checkLyapunovQ exactMask ujwRows vCols t1Rows t1Cols = true) (a : Fin n) :
    (∑ b ∈ Finset.univ.erase a, |matAt t1Rows a.val b.val + matAt t1Rows b.val a.val|) +
      ∑ b : Fin n,
        ((∑ j : Fin n,
            if exactMask.getD j.val false then (0 : Int) else |matAt ujwRows a.val j.val|) *
            (∑ i : Fin n, |(vCols.getD b.val []).getD i.val 0|) +
         (∑ j : Fin n,
            if exactMask.getD j.val false then (0 : Int) else |matAt ujwRows b.val j.val|) *
            (∑ i : Fin n, |(vCols.getD a.val []).getD i.val 0|)) <
      matAt t1Rows a.val a.val + matAt t1Rows a.val a.val := by
  unfold checkLyapunovQ at hchk
  set rL1s := ujwRows.map (fun r => l1Masked exactMask r 0)
  set cL1s := vCols.map (fun c => l1List c 0)
  set sumRowUJW := l1List rL1s 0
  set sumColV := l1List cL1s 0
  have hrL1_get : ∀ x : Fin n,
      rL1s.getD x.val 0 =
        ∑ j : Fin n,
          if exactMask.getD j.val false then (0 : Int) else |matAt ujwRows x.val j.val| := by
    intro x
    have hx : x.val < ujwRows.length := by omega
    have hrx : (ujwRows.getD x.val []).length = n := checkRowLens_getD n ujwRows hUrows x.val hx
    have hget : rL1s.getD x.val 0 = l1Masked exactMask (ujwRows.getD x.val []) 0 := by
      simp [rL1s, List.getD_eq_getElem?_getD, hx]
    rw [hget, l1Masked_eq_sum n exactMask _ 0 hmask hrx, zero_add]
    rfl
  have hcL1_get : ∀ x : Fin n,
      cL1s.getD x.val 0 = ∑ i : Fin n, |(vCols.getD x.val []).getD i.val 0| := by
    intro x
    have hx : x.val < vCols.length := by omega
    have hcx : (vCols.getD x.val []).length = n := checkRowLens_getD n vCols hVrows x.val hx
    have hget : cL1s.getD x.val 0 = l1List (vCols.getD x.val []) 0 := by
      simp [cL1s, List.getD_eq_getElem?_getD, hx]
    rw [hget, l1List_eq_sum n _ 0 hcx, zero_add]
  have hrL1_nonneg : ∀ x : Fin n, 0 ≤ rL1s.getD x.val 0 := fun x => by
    rw [hrL1_get x]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have hcL1_nonneg : ∀ x : Fin n, 0 ≤ cL1s.getD x.val 0 := fun x => by
    rw [hcL1_get x]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsumR : sumRowUJW = ∑ b : Fin n, rL1s.getD b.val 0 := by
    rw [show sumRowUJW = l1List rL1s 0 from rfl,
      l1List_eq_sum n rL1s 0 (by simp [rL1s, hUlen]), zero_add]
    exact Finset.sum_congr rfl fun b _ => abs_of_nonneg (hrL1_nonneg b)
  have hsumC : sumColV = ∑ b : Fin n, cL1s.getD b.val 0 := by
    rw [show sumColV = l1List cL1s 0 from rfl,
      l1List_eq_sum n cL1s 0 (by simp [cL1s, hVlen]), zero_add]
    exact Finset.sum_congr rfl fun b _ => abs_of_nonneg (hcL1_nonneg b)
  have hextract : ∀ (off : Nat) (rTs cTs : List (List Int)) (rLs cLs : List Int),
      checkLyapAll sumRowUJW sumColV off rTs cTs rLs cLs = true →
      ∀ i : Nat, i < rTs.length →
        checkLyapRow sumRowUJW sumColV (off + i) (rTs.getD i []) (cTs.getD i [])
          (rLs.getD i 0) (cLs.getD i 0) = true := by
    intro off rTs cTs rLs cLs hall i hi
    induction rTs generalizing off cTs rLs cLs i with
    | nil => simp at hi
    | cons rT rTs' ih =>
      cases cTs with
      | nil => cases hall
      | cons cT cTs' =>
        cases rLs with
        | nil => cases hall
        | cons rL rLs' =>
          cases cLs with
          | nil => cases hall
          | cons cL cLs' =>
            unfold checkLyapAll at hall
            cases hr0 : checkLyapRow sumRowUJW sumColV off rT cT rL cL
            · rw [hr0] at hall; cases hall
            · rw [hr0] at hall
              cases i with
              | zero => simpa using hr0
              | succ i' =>
                simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
                have hsub := ih (Nat.add off 1) cTs' rLs' cLs' hall i' hi
                have heq : Nat.add off 1 + i' = off + (i' + 1) := by rw [nat_add_eq]; omega
                rw [heq] at hsub
                simpa using hsub
  have hrowA := hextract 0 t1Rows t1Cols rL1s cL1s hchk a.val (by omega)
  simp only [Nat.zero_add] at hrowA
  unfold checkLyapRow at hrowA
  have hineq := of_decide_eq_true hrowA
  simp only [int_add_eq, int_mul_eq] at hineq
  have htr_a : (t1Rows.getD a.val []).length = n :=
    checkRowLens_getD n t1Rows hTrrows a.val (by omega)
  have htc_a : (t1Cols.getD a.val []).length = n :=
    checkRowLens_getD n t1Cols hTcrows a.val (by omega)
  rw [sumQRowAbsGo_eq n a _ _ htr_a htc_a] at hineq
  have hcol_eq : ∀ b : Fin n, (t1Cols.getD a.val []).getD b.val 0 = matAt t1Rows b.val a.val := by
    intro b
    have ht := checkTransposeAux_sound t1Cols t1Rows 0 hTtrans b.val (by omega) a.val (by omega)
    simpa [matAt] using ht
  have hsum_abs :
      ∑ b ∈ Finset.univ.erase a,
        |(t1Rows.getD a.val []).getD b.val 0 + (t1Cols.getD a.val []).getD b.val 0| =
      ∑ b ∈ Finset.univ.erase a, |matAt t1Rows a.val b.val + matAt t1Rows b.val a.val| :=
    Finset.sum_congr rfl fun b _ => by rw [hcol_eq b]; rfl
  have hdiag : (t1Rows.getD a.val []).getD a.val 0 + (t1Cols.getD a.val []).getD a.val 0 =
      matAt t1Rows a.val a.val + matAt t1Rows a.val a.val := by
    rw [hcol_eq a]; rfl
  have herr_eq :
      rL1s.getD a.val 0 * sumColV + sumRowUJW * cL1s.getD a.val 0 =
      ∑ b : Fin n, (rL1s.getD a.val 0 * cL1s.getD b.val 0 +
        rL1s.getD b.val 0 * cL1s.getD a.val 0) := by
    rw [hsumC, hsumR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  rw [hsum_abs, hdiag, herr_eq] at hineq
  convert hineq using 2
  exact Finset.sum_congr rfl fun b _ => by rw [hrL1_get a, hcL1_get b, hrL1_get b, hcL1_get a]

/-! ## Section 5: Real Skew-Symmetric Lyapunov Contradiction & Rounding Bridge -/

/-- Strict diagonal dominance of a real square matrix implies injectivity on `Fin n → ℝ`. -/
theorem diagDom_injective {n : Nat} (U : Fin n → Fin n → ℝ)
    (hU : ∀ a : Fin n, ∑ b ∈ Finset.univ.erase a, |U a b| < |U a a|) :
    Function.Injective (fun u : Fin n → ℝ => fun a => ∑ b : Fin n, U a b * u b) := by
  intro u1 u2 heq
  by_contra hne
  have hex : ∃ a : Fin n, u1 a - u2 a ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext fun a => sub_eq_zero.mp (hall a))
  let d : Fin n → ℝ := fun a => u1 a - u2 a
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases hex with ⟨a, _⟩
    exact ⟨a, Finset.mem_univ a⟩
  obtain ⟨a, _, ha_max⟩ := Finset.exists_max_image Finset.univ (fun i => |d i|) hne_fin
  have ha_pos : 0 < |d a| := by
    rcases hex with ⟨j, hj⟩
    exact lt_of_lt_of_le (abs_pos.mpr hj) (ha_max j (Finset.mem_univ j))
  have hrow0 : ∑ b : Fin n, U a b * d b = 0 := by
    have h1 := congrFun heq a
    have : ∑ b : Fin n, U a b * (u1 b - u2 b) =
        (∑ b : Fin n, U a b * u1 b) - ∑ b : Fin n, U a b * u2 b := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    dsimp [d]; linarith
  have hsplit := Finset.add_sum_erase Finset.univ (fun b : Fin n => U a b * d b) (Finset.mem_univ a)
  have hUa : U a a * d a = -(∑ b ∈ Finset.univ.erase a, U a b * d b) := by linarith
  have hle : |U a a| * |d a| ≤ (∑ b ∈ Finset.univ.erase a, |U a b|) * |d a| := calc
    |U a a| * |d a| = |U a a * d a| := (abs_mul _ _).symm
    _ = |∑ b ∈ Finset.univ.erase a, U a b * d b| := by rw [hUa, abs_neg]
    _ ≤ ∑ b ∈ Finset.univ.erase a, |U a b * d b| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ b ∈ Finset.univ.erase a, |U a b| * |d b| :=
        Finset.sum_congr rfl fun b _ => abs_mul _ _
    _ ≤ ∑ b ∈ Finset.univ.erase a, |U a b| * |d a| :=
        Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (ha_max b (Finset.mem_univ b)) (abs_nonneg _)
    _ = (∑ b ∈ Finset.univ.erase a, |U a b|) * |d a| := (Finset.sum_mul _ _ _).symm
  have hlt := mul_lt_mul_of_pos_right (hU a) ha_pos
  linarith

/-- If `U = W · V` is strictly diagonally dominant, then `V` is surjective on `Fin n → ℝ`. -/
theorem exists_preimage_of_mul_diagDom {n : Nat} (W V : Fin n → Fin n → ℝ)
    (hU : ∀ a : Fin n,
      ∑ b ∈ Finset.univ.erase a, |∑ k : Fin n, W a k * V k b| <
        |∑ k : Fin n, W a k * V k a|)
    (v : Fin n → ℝ) : ∃ u : Fin n → ℝ, ∀ i : Fin n, ∑ b : Fin n, V i b * u b = v i := by
  let lv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i => ∑ b : Fin n, V i b * u b
      map_add' := fun u1 u2 => by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring }
  have hinj : Function.Injective lv := by
    intro u1 u2 h12
    apply diagDom_injective (fun a b => ∑ k : Fin n, W a k * V k b) hU
    ext a
    dsimp only
    have hW : ∀ u : Fin n → ℝ,
        ∑ b : Fin n, (∑ k : Fin n, W a k * V k b) * u b =
        ∑ k : Fin n, W a k * lv u k := fun u => by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by simp [lv, Finset.mul_sum]
    rw [hW u1, hW u2, h12]
  have hsurj : Function.Surjective lv := LinearMap.surjective_of_injective hinj
  obtain ⟨u, hu⟩ := hsurj v
  exact ⟨u, fun i => congrFun hu i⟩

/-- Any symmetric real matrix with strict positive diagonal dominance is strictly positive
definite on `ℝⁿ \ {0}`. -/
theorem symm_diagDom_posDef {n : Nat} (Q : Fin n → Fin n → ℝ)
    (hsym : ∀ a b, Q a b = Q b a)
    (hdd : ∀ a : Fin n, ∑ b ∈ Finset.univ.erase a, |Q a b| < Q a a)
    (u : Fin n → ℝ) (hu : ∃ a : Fin n, u a ≠ 0) :
    0 < ∑ a : Fin n, ∑ b : Fin n, Q a b * u a * u b := by
  have hpt : ∀ a b : Fin n, a ≠ b →
      -(|Q a b| * (u a ^ 2 + u b ^ 2) / 2) ≤ Q a b * u a * u b := by
    intro a b _
    have hsq : |u a * u b| ≤ (u a ^ 2 + u b ^ 2) / 2 := by
      rcases le_or_gt 0 (u a * u b) with h | h
      · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (u a - u b)]
      · rw [abs_of_neg h]; nlinarith [sq_nonneg (u a + u b)]
    have hmul : |Q a b * u a * u b| ≤ |Q a b| * (u a ^ 2 + u b ^ 2) / 2 := by
      rw [mul_assoc, abs_mul]
      nlinarith [abs_nonneg (Q a b)]
    linarith [(abs_le.mp hmul).1]
  have hsplit_inner : ∀ a : Fin n,
      ∑ b : Fin n, Q a b * u a * u b =
        Q a a * u a ^ 2 + ∑ b ∈ Finset.univ.erase a, Q a b * u a * u b := fun a => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    ring_nf
  have hlower :
      ∑ a : Fin n, (Q a a - ∑ b ∈ Finset.univ.erase a, |Q a b|) * u a ^ 2 ≤
        ∑ a : Fin n, ∑ b : Fin n, Q a b * u a * u b := by
    have h1 :
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, -(|Q a b| * (u a ^ 2 + u b ^ 2) / 2) ≤
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, Q a b * u a * u b :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b hb =>
        hpt a b (Finset.mem_erase.mp hb).1.symm
    have h2 :
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (|Q a b| * (u a ^ 2 + u b ^ 2) / 2) =
          ∑ a : Fin n, (∑ b ∈ Finset.univ.erase a, |Q a b|) * u a ^ 2 := by
      have hfull : ∀ f : Fin n → Fin n → ℝ, (∀ a, f a a = 0) →
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, f a b = ∑ a : Fin n, ∑ b : Fin n, f a b := by
        intro f hf
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hf a, zero_add]
      let g : Fin n → Fin n → ℝ := fun a b => if a = b then 0 else |Q a b|
      have hgsym : ∀ a b, g a b = g b a := fun a b => by
        dsimp [g]; by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp [h, h', hsym a b]
      have hga : ∀ a, ∑ b ∈ Finset.univ.erase a, |Q a b| = ∑ b : Fin n, g a b := fun a => by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [g, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun b hb => by
          have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          simp [hne]
      have hga2 :
          ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (|Q a b| * (u a ^ 2 + u b ^ 2) / 2) =
          ∑ a : Fin n, ∑ b : Fin n, g a b * (u a ^ 2 + u b ^ 2) / 2 := by
        rw [← hfull (fun a b => g a b * (u a ^ 2 + u b ^ 2) / 2) (fun a => by simp [g])]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
        have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        simp [g, hne]
      rw [hga2]
      have hsep :
          ∑ a : Fin n, ∑ b : Fin n, g a b * (u a ^ 2 + u b ^ 2) / 2 =
            (∑ a : Fin n, ∑ b : Fin n, g a b * u a ^ 2) / 2 +
            (∑ a : Fin n, ∑ b : Fin n, g a b * u b ^ 2) / 2 := by
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hswap :
          ∑ a : Fin n, ∑ b : Fin n, g a b * u b ^ 2 =
            ∑ a : Fin n, ∑ b : Fin n, g a b * u a ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hgsym b a]
      rw [hsep, hswap]
      simp_rw [← Finset.sum_mul, ← hga]
      ring
    simp_rw [hsplit_inner, Finset.sum_add_distrib]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hneg :
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, -(|Q a b| * (u a ^ 2 + u b ^ 2) / 2) =
          -(∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, |Q a b| * (u a ^ 2 + u b ^ 2) / 2) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg, h2] at h1
    linarith
  have hpos : 0 < ∑ a : Fin n, (Q a a - ∑ b ∈ Finset.univ.erase a, |Q a b|) * u a ^ 2 := by
    rcases hu with ⟨a0, ha0⟩
    refine Finset.sum_pos' (fun a _ => mul_nonneg (by linarith [hdd a]) (sq_nonneg _)) ?_
    exact ⟨a0, Finset.mem_univ a0, mul_pos (by linarith [hdd a0]) (sq_pos_of_ne_zero ha0)⟩
  linarith

/-- Skew-symmetric quadratic form identity: `zᵀ J z = 0` for every real vector `z`. -/
theorem skew_quad_eq_zero {n : Nat} (J : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, J i j = -J j i) (z : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, z i * J i j * z j = 0 := by
  have hneg :
      ∑ i : Fin n, ∑ j : Fin n, z i * J i j * z j =
        -(∑ i : Fin n, ∑ j : Fin n, z i * J i j * z j) := by
    trans ∑ j : Fin n, ∑ i : Fin n, z i * J i j * z j
    · exact Finset.sum_comm
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        rw [hskew i j]; ring
  linarith

/-- **Master Interval-Rounded Skew-Symmetric Lyapunov Contradiction Theorem:**
For `n = 2p`, if `M_s` has a real eigenvector `v ≠ 0` with real eigenvalue `λ`, and `M_s` is
approximated to within `1 / S_B` by `M_hat / S_B` (with `0` error on rows with `exactRow j`),
and the integer matrices `V, W, U = W V, UJW = Uᵀ J W, T₁ = UJW (M_hat V)` satisfy strict
diagonal dominance of `U` and Lyapunov diagonal dominance of `Q_hat = T₁ + T₁ᵀ`, then `False`. -/
theorem lyapunov_no_real_eigenvector {p : Nat} (S_B : ℝ) (hSB : 0 < S_B)
    (M_s : Fin (2 * p) → Fin (2 * p) → ℝ)
    (v : Fin (2 * p) → ℝ) (hv : ∃ i, v i ≠ 0) (lam : ℝ)
    (heig : ∀ j, ∑ i, M_s j i * v i = lam * v j)
    (V W M_hat U UJW T1 : Fin (2 * p) → Fin (2 * p) → ℤ)
    (exactRow : Fin (2 * p) → Bool)
    (hApprox : ∀ j i,
      if exactRow j then M_s j i = (M_hat j i : ℝ) / S_B
      else |M_s j i - (M_hat j i : ℝ) / S_B| ≤ 1 / S_B)
    (hU_eq : ∀ a b, U a b = ∑ k, W a k * V k b)
    (hUJW_eq : ∀ a j, UJW a j = ∑ k, (∑ r, U r a * matJ (2 * p) r k) * W k j)
    (hT1_eq : ∀ a b, T1 a b = ∑ j, UJW a j * (∑ i, M_hat j i * V i b))
    (hU_dd : ∀ a, ∑ b ∈ Finset.univ.erase a, |U a b| < |U a a|)
    (hQ_dd : ∀ a,
      (∑ b ∈ Finset.univ.erase a, |T1 a b + T1 b a|) +
        ∑ b : Fin (2 * p),
          ((∑ j, if exactRow j then (0 : ℤ) else |UJW a j|) * (∑ i, |V i b|) +
           (∑ j, if exactRow j then (0 : ℤ) else |UJW b j|) * (∑ i, |V i a|)) <
        T1 a a + T1 a a) : False := by
  let n := 2 * p
  have hU_ddR : ∀ a : Fin n,
      ∑ b ∈ Finset.univ.erase a, |∑ k : Fin n, (W a k : ℝ) * (V k b : ℝ)| <
        |∑ k : Fin n, (W a k : ℝ) * (V k a : ℝ)| := by
    intro a
    have hcast : ∀ b : Fin n,
        ∑ k : Fin n, (W a k : ℝ) * (V k b : ℝ) = (U a b : ℝ) := fun b => by
      rw [hU_eq a b]; push_cast; rfl
    simp_rw [hcast, ← Int.cast_abs]
    exact_mod_cast hU_dd a
  obtain ⟨u, huV⟩ := exists_preimage_of_mul_diagDom
    (fun a k => (W a k : ℝ)) (fun k b => (V k b : ℝ)) hU_ddR v
  have hu_ne : ∃ a : Fin n, u a ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hv with ⟨i, hi⟩
    have hv0 : v i = 0 := by rw [← huV i]; simp [hall]
    exact hi hv0
  let T : Fin n → Fin n → ℝ := fun a b =>
    ∑ j : Fin n, (UJW a j : ℝ) * (∑ i : Fin n, M_s j i * (V i b : ℝ))
  let Q : Fin n → Fin n → ℝ := fun a b => T a b + T b a
  have huQu_zero : ∑ a : Fin n, ∑ b : Fin n, Q a b * u a * u b = 0 := by
    have hT_zero : ∑ a : Fin n, ∑ b : Fin n, T a b * u a * u b = 0 := by
      let w : Fin n → ℝ := fun k => ∑ j : Fin n, (W k j : ℝ) * v j
      have hstep1 : ∀ a : Fin n,
          ∑ b : Fin n, T a b * u a * u b =
            u a * ∑ j : Fin n, (UJW a j : ℝ) * (lam * v j) := fun a => by
        dsimp [T]
        have hpull :
            ∑ b : Fin n,
                (∑ j : Fin n, (UJW a j : ℝ) * (∑ i : Fin n, M_s j i * (V i b : ℝ))) *
                u a * u b =
              u a * ∑ j : Fin n, (UJW a j : ℝ) *
                (∑ i : Fin n, M_s j i * (∑ b : Fin n, (V i b : ℝ) * u b)) := by
          trans ∑ b : Fin n, ∑ j : Fin n, ∑ i : Fin n,
              u a * ((UJW a j : ℝ) * (M_s j i * ((V i b : ℝ) * u b)))
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            trans ∑ i : Fin n, u a * ((UJW a j : ℝ) * (M_s j i * ∑ b : Fin n, (V i b : ℝ) * u b))
            · exact Finset.sum_congr rfl fun i _ => by
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            · rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [hpull]
        refine congrArg (u a * ·) (Finset.sum_congr rfl fun j _ => ?_)
        refine congrArg ((UJW a j : ℝ) * ·) ?_
        have hsum_v : ∑ i : Fin n, M_s j i * ∑ b : Fin n, (V i b : ℝ) * u b =
            ∑ i : Fin n, M_s j i * v i :=
          Finset.sum_congr rfl fun i _ => by rw [huV i]
        rw [hsum_v, heig j]
      simp_rw [hstep1]
      have hU_u : ∀ r : Fin n, ∑ a : Fin n, (U r a : ℝ) * u a = w r := fun r => by
        dsimp [w]
        have hUr : ∀ a : Fin n, (U r a : ℝ) = ∑ k : Fin n, (W r k : ℝ) * (V k a : ℝ) :=
          fun a => by rw [hU_eq r a]; push_cast; rfl
        simp_rw [hUr, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, huV]
      have hstep2 :
          ∑ a : Fin n, u a * ∑ j : Fin n, (UJW a j : ℝ) * (lam * v j) =
            lam * ∑ r : Fin n, ∑ k : Fin n, w r * (matJ n r k : ℝ) * w k := by
        have hUJW_R : ∀ a j : Fin n,
            (UJW a j : ℝ) = ∑ k : Fin n, (∑ r : Fin n, (U r a : ℝ) * (matJ n r k : ℝ)) *
              (W k j : ℝ) := fun a j => by rw [hUJW_eq a j]; push_cast; rfl
        simp_rw [hUJW_R]
        have hinner : ∀ a : Fin n,
            u a * ∑ j : Fin n,
              (∑ k : Fin n, (∑ r : Fin n, (U r a : ℝ) * (matJ n r k : ℝ)) * (W k j : ℝ)) *
                (lam * v j) =
            lam * ∑ r : Fin n, ∑ k : Fin n,
              ((U r a : ℝ) * u a) * (matJ n r k : ℝ) * w k := fun a => by
          rw [Finset.mul_sum]
          trans ∑ j : Fin n, ∑ k : Fin n, ∑ r : Fin n,
              lam * (((U r a : ℝ) * u a) * (matJ n r k : ℝ) * ((W k j : ℝ) * v j))
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          · rw [Finset.sum_comm]
            trans ∑ k : Fin n, ∑ r : Fin n, ∑ j : Fin n,
                lam * (((U r a : ℝ) * u a) * (matJ n r k : ℝ) * ((W k j : ℝ) * v j))
            · exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
            · rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [hinner, ← Finset.mul_sum]
        refine congrArg (lam * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp_rw [← Finset.sum_mul, hU_u]
      rw [hstep2, skew_quad_eq_zero (fun r k => (matJ n r k : ℝ))
        (fun r k => by exact_mod_cast matJ_skew n r k) w, mul_zero]
    have hT_swap : ∑ a : Fin n, ∑ b : Fin n, T b a * u a * u b = 0 := by
      rw [Finset.sum_comm]
      have hre : ∑ b : Fin n, ∑ a : Fin n, T b a * u a * u b =
          ∑ b : Fin n, ∑ a : Fin n, T b a * u b * u a :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      rw [hre]; exact hT_zero
    have hsplitQ :
        ∑ a : Fin n, ∑ b : Fin n, Q a b * u a * u b =
          (∑ a : Fin n, ∑ b : Fin n, T a b * u a * u b) +
          (∑ a : Fin n, ∑ b : Fin n, T b a * u a * u b) := by
      dsimp [Q]
      simp only [add_mul, Finset.sum_add_distrib]
    rw [hsplitQ, hT_zero, hT_swap, add_zero]
  have hTerr : ∀ a b : Fin n,
      |T a b - (T1 a b : ℝ) / S_B| ≤
        ((∑ j : Fin n, if exactRow j then (0 : ℝ) else |(UJW a j : ℝ)|) *
          (∑ i : Fin n, |(V i b : ℝ)|)) / S_B := by
    intro a b
    have hdiff :
        T a b - (T1 a b : ℝ) / S_B =
          ∑ j : Fin n, (UJW a j : ℝ) *
            (∑ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ)) := by
      dsimp [T]
      have hT1R :
          (T1 a b : ℝ) / S_B =
            ∑ j : Fin n, (UJW a j : ℝ) *
              (∑ i : Fin n, ((M_hat j i : ℝ) / S_B) * (V i b : ℝ)) := by
        rw [hT1_eq a b]; push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hT1R, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((UJW a j : ℝ) * ·)
        (Finset.sum_congr rfl fun i _ => by ring)
    rw [hdiff]
    have hbound_j : ∀ j : Fin n,
        |(UJW a j : ℝ) * (∑ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ))| ≤
          (if exactRow j then (0 : ℝ) else |(UJW a j : ℝ)|) *
            ((∑ i : Fin n, |(V i b : ℝ)|) / S_B) := by
      intro j
      cases hex : exactRow j
      · simp only [Bool.false_eq_true, ↓reduceIte, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |∑ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ)|
              ≤ ∑ i : Fin n, |(M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin n, |M_s j i - (M_hat j i : ℝ) / S_B| * |(V i b : ℝ)| :=
                Finset.sum_congr rfl fun i _ => abs_mul _ _
          _ ≤ ∑ i : Fin n, (1 / S_B) * |(V i b : ℝ)| :=
                Finset.sum_le_sum fun i _ => by
                  have ha := hApprox j i
                  simp only [hex, Bool.false_eq_true, ↓reduceIte] at ha
                  exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
          _ = (∑ i : Fin n, |(V i b : ℝ)|) / S_B := by
                rw [← Finset.mul_sum]; ring
      · simp only [↓reduceIte, zero_mul]
        have hz : ∀ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ) = 0 := fun i => by
          have ha := hApprox j i
          simp only [hex, ↓reduceIte] at ha
          rw [sub_eq_zero.mpr ha, zero_mul]
        rw [Finset.sum_eq_zero fun i _ => hz i, mul_zero, abs_zero]
    calc
      |∑ j : Fin n, (UJW a j : ℝ) *
          (∑ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ))|
          ≤ ∑ j : Fin n,
              |(UJW a j : ℝ) *
                (∑ i : Fin n, (M_s j i - (M_hat j i : ℝ) / S_B) * (V i b : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n,
            (if exactRow j then (0 : ℝ) else |(UJW a j : ℝ)|) *
              ((∑ i : Fin n, |(V i b : ℝ)|) / S_B) :=
            Finset.sum_le_sum fun j _ => hbound_j j
      _ = ((∑ j : Fin n, if exactRow j then (0 : ℝ) else |(UJW a j : ℝ)|) *
            (∑ i : Fin n, |(V i b : ℝ)|)) / S_B := by
            rw [← Finset.sum_mul]; ring
  have hQ_ddR : ∀ a : Fin n, ∑ b ∈ Finset.univ.erase a, |Q a b| < Q a a := by
    intro a
    let err : Fin n → Fin n → ℝ := fun x y =>
      (∑ j : Fin n, if exactRow j then (0 : ℝ) else |(UJW x j : ℝ)|) *
        (∑ i : Fin n, |(V i y : ℝ)|) +
      (∑ j : Fin n, if exactRow j then (0 : ℝ) else |(UJW y j : ℝ)|) *
        (∑ i : Fin n, |(V i x : ℝ)|)
    have hQerr : ∀ x y : Fin n, |Q x y - ((T1 x y + T1 y x : ℤ) : ℝ) / S_B| ≤ err x y / S_B := by
      intro x y
      have hsub :
          Q x y - ((T1 x y + T1 y x : ℤ) : ℝ) / S_B =
            (T x y - (T1 x y : ℝ) / S_B) + (T y x - (T1 y x : ℝ) / S_B) := by
        dsimp [Q]; push_cast; ring
      rw [hsub]
      calc
        |(T x y - (T1 x y : ℝ) / S_B) + (T y x - (T1 y x : ℝ) / S_B)|
            ≤ |T x y - (T1 x y : ℝ) / S_B| + |T y x - (T1 y x : ℝ) / S_B| := abs_add_le _ _
        _ ≤ _ := add_le_add (hTerr x y) (hTerr y x)
        _ = err x y / S_B := by dsimp [err]; ring
    have hdiag_lb : ((T1 a a + T1 a a : ℤ) : ℝ) / S_B - err a a / S_B ≤ Q a a := by
      linarith [(abs_le.mp (hQerr a a)).1]
    have hoff_ub : ∀ b : Fin n,
        |Q a b| ≤ |((T1 a b + T1 b a : ℤ) : ℝ)| / S_B + err a b / S_B := fun b => by
      have h1 := hQerr a b
      have htri : |Q a b| - |((T1 a b + T1 b a : ℤ) : ℝ) / S_B| ≤
          |Q a b - ((T1 a b + T1 b a : ℤ) : ℝ) / S_B| := abs_sub_abs_le_abs_sub _ _
      rw [abs_div, abs_of_pos hSB] at htri
      linarith
    have hsum_off :
        ∑ b ∈ Finset.univ.erase a, |Q a b| ≤
          (∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) / S_B +
            (∑ b ∈ Finset.univ.erase a, err a b) / S_B := by
      calc
        ∑ b ∈ Finset.univ.erase a, |Q a b|
            ≤ ∑ b ∈ Finset.univ.erase a,
                (|((T1 a b + T1 b a : ℤ) : ℝ)| / S_B + err a b / S_B) :=
              Finset.sum_le_sum fun b _ => hoff_ub b
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    have hstrict_int :
        (∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) + ∑ b : Fin n, err a b <
          ((T1 a a + T1 a a : ℤ) : ℝ) := by
      have h0 :
          ((∑ b ∈ Finset.univ.erase a, |T1 a b + T1 b a|) +
            ∑ b : Fin n,
              ((∑ j : Fin n, if exactRow j then (0 : ℤ) else |UJW a j|) * (∑ i : Fin n, |V i b|) +
               (∑ j : Fin n, if exactRow j then (0 : ℤ) else |UJW b j|) *
                 (∑ i : Fin n, |V i a|)) : ℝ) <
            ((T1 a a + T1 a a : ℤ) : ℝ) := by
        exact_mod_cast hQ_dd a
      have hcast_eq :
          ((∑ b ∈ Finset.univ.erase a, |T1 a b + T1 b a|) +
            ∑ b : Fin n,
              ((∑ j : Fin n, if exactRow j then (0 : ℤ) else |UJW a j|) * (∑ i : Fin n, |V i b|) +
               (∑ j : Fin n, if exactRow j then (0 : ℤ) else |UJW b j|) *
                 (∑ i : Fin n, |V i a|)) : ℝ) =
          (∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) + ∑ b : Fin n, err a b := by
        dsimp [err]
        push_cast
        rfl
      rw [← hcast_eq]; exact h0
    have herr_split : err a a + ∑ b ∈ Finset.univ.erase a, err a b = ∑ b : Fin n, err a b :=
      Finset.add_sum_erase Finset.univ (fun b => err a b) (Finset.mem_univ a)
    have hdiv_lt :
        ((∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) + ∑ b : Fin n, err a b) / S_B <
          ((T1 a a + T1 a a : ℤ) : ℝ) / S_B := div_lt_div_of_pos_right hstrict_int hSB
    rw [← herr_split] at hdiv_lt
    have hdiv_eq :
        ((∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) +
          (err a a + ∑ b ∈ Finset.univ.erase a, err a b)) / S_B =
        (∑ b ∈ Finset.univ.erase a, |((T1 a b + T1 b a : ℤ) : ℝ)|) / S_B +
          err a a / S_B + (∑ b ∈ Finset.univ.erase a, err a b) / S_B := by ring
    rw [hdiv_eq] at hdiv_lt
    linarith
  have hpos := symm_diagDom_posDef Q (fun a b => by dsimp [Q]; ring) hQ_ddR u hu_ne
  linarith

/-! ### Rounding verification between certified GB rows and `M_hat` -/

/-- Check one entry of the rounding bound `|2^{B + ej - ei} (-c_i) - d · mHat| ≤ d`. -/
def checkRoundingEntry (B ej ei : Nat) (d negC mHat : Int) : Bool :=
  if ei ≤ Nat.add B ej then
    let sh := Nat.sub (Nat.add B ej) ei
    let num := Int.mul negC (Int.ofNat (Nat.pow 2 sh))
    let diff := Int.sub num (Int.mul d mHat)
    decide (Int.ofNat diff.natAbs ≤ d)
  else
    let sh := Nat.sub ei (Nat.add B ej)
    let den := Int.mul d (Int.ofNat (Nat.pow 2 sh))
    let diff := Int.sub negC (Int.mul den mHat)
    decide (Int.ofNat diff.natAbs ≤ den)

/-- Check that every monomial of `p` except `xm` belongs to `std`. -/
def polySupportedOn (xm : Nat) (std : List Nat) (p : Poly) : Bool :=
  p.all (fun (m, _) => Nat.beq m xm || std.any (fun s => Nat.beq s m))

/-- Check that `std` has no duplicate packed monomials and every entry is `safeMon k`. -/
def checkStdMons (k : Nat) : List Nat → Bool
  | [] => true
  | m :: rest =>
    match safeMon k m with
    | false => false
    | true =>
      match rest.any (fun s => Nat.beq s m) with
      | true => false
      | false => checkStdMons k rest

/-- Helper loop for `checkGBRow`. -/
def checkGBRowGo (B ej : Nat) (p : Poly) (d : Int) :
    List Nat → List Nat → List Int → Bool
  | [], [], [] => true
  | s :: ss, ei :: eis, mh :: mhs =>
    let negC := Int.neg (getCoeff p s)
    match checkRoundingEntry B ej ei d negC mh with
    | true => checkGBRowGo B ej p d ss eis mhs
    | false => false
  | _, _, _ => false

/-- Check rounding of a non-exact row `j` from a certified GB polynomial `p` (`coeff xm > 0`). -/
def checkGBRow (B ej xm : Nat) (p : Poly) (std exps : List Nat) (mHatRow : List Int) : Bool :=
  let d := getCoeff p xm
  match decide (0 < d) with
  | false => false
  | true =>
    match polySupportedOn xm std p with
    | false => false
    | true => checkGBRowGo B ej p d std exps mHatRow

/-- Helper loop for `checkExactRow`. -/
def checkExactRowGo (B ej xm : Nat) : List Nat → List Nat → List Int → Bool
  | [], [], [] => true
  | s :: ss, ei :: eis, mh :: mhs =>
    match Nat.beq s xm with
    | true =>
      if ei ≤ Nat.add B ej then
        let sh := Nat.sub (Nat.add B ej) ei
        match intBeq mh (Int.ofNat (Nat.pow 2 sh)) with
        | true => checkExactRowGo B ej xm ss eis mhs
        | false => false
      else false
    | false =>
      match intIsZero mh with
      | true => checkExactRowGo B ej xm ss eis mhs
      | false => false
  | _, _, _ => false

/-- Check an exact unit row `j` where `std[j] + varMon = std[target]`, `B + ej ≥ e_target`. -/
def checkExactRow (B ej xm : Nat) (std exps : List Nat) (mHatRow : List Int) : Bool :=
  checkExactRowGo B ej xm std exps mHatRow

/-- Check strict ascending order of monomials in a `Poly` (so `getCoeff` is exact!). -/
def polySortedAux : Nat → Poly → Bool
  | _, [] => true
  | prev, (m, _) :: rest =>
    match Nat.blt prev m with
    | true => polySortedAux m rest
    | false => false

/-- Check that `p` has strictly ascending packed monomials. -/
def polySorted : Poly → Bool
  | [] => true
  | (m, _) :: rest => polySortedAux m rest

theorem getCoeff_eq_zero_of_lt (p : Poly) (prev target : Nat)
    (hsort : polySortedAux prev p = true) (hlt : target ≤ prev) :
    getCoeff p target = 0 := by
  cases p with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold polySortedAux at hsort
    cases hpm : Nat.blt prev m
    · rw [hpm] at hsort; cases hsort
    · rw [hpm] at hsort
      have h1 : prev < m := Nat.blt_eq.mp hpm
      have hneq : Nat.beq m target = false := (natBeq_false_iff m target).mpr (by omega)
      have hnlt : Nat.blt m target = false := by
        cases hb : Nat.blt m target
        · rfl
        · have := Nat.blt_eq.mp hb; omega
      simp [getCoeff, hneq, hnlt]

theorem polyEval_eq_sum_getCoeff (k n : Nat) (x : Nat → ℝ) (p : Poly) (xm : Nat)
    (std : List Nat) (hstd_len : std.length = n) (hstd_nodup : checkStdMons k std = true)
    (hxm_not : std.any (fun s => Nat.beq s xm) = false)
    (hsort : polySorted p = true) (hsupp : polySupportedOn xm std p = true) :
    polyEval k x p =
      (getCoeff p xm : ℝ) * monEval k x xm +
        ∑ i : Fin n, (getCoeff p (std.getD i.val 0) : ℝ) * monEval k x (std.getD i.val 0) := by
  have hmem_unique : ∀ (m : Nat) (l : List Nat),
      checkStdMons k l = true → l.any (fun s => Nat.beq s m) = true →
      ∃! i : Fin l.length, l.getD i.val 0 = m := by
    intro m l hnd hany
    induction l with
    | nil => simp at hany
    | cons s ss ih =>
      unfold checkStdMons at hnd
      cases hs : safeMon k s
      · rw [hs] at hnd; cases hnd
      · rw [hs] at hnd
        cases hdup : ss.any (fun t => Nat.beq t s)
        · rw [hdup] at hnd
          simp only [List.any_cons, Bool.or_eq_true] at hany
          rcases hany with hsm | hss
          · have hsm' : s = m := (natBeq_iff s m).mp hsm
            subst hsm'
            refine ⟨⟨0, by simp⟩, by simp, ?_⟩
            intro i hi
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · rfl
            · exfalso
              simp only [Fin.val_succ, List.getD_cons_succ] at hi
              have hmem_s : ss.any (fun t => Nat.beq t s) = true := by
                rw [List.any_eq_true]
                refine ⟨ss[j.val], List.getElem_mem _, ?_⟩
                have : ss.getD j.val 0 = ss[j.val] := by
                  simp [List.getD_eq_getElem?_getD, j.isLt]
                rw [← this, hi]
                exact (natBeq_iff s s).mpr rfl
              simp [hmem_s] at hdup
          · obtain ⟨j, hj, hj_uniq⟩ := ih hnd hss
            refine ⟨j.succ, by simpa using hj, ?_⟩
            intro i hi
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j', rfl⟩
            · exfalso
              simp only [Fin.val_zero, List.getD_cons_zero] at hi
              subst hi
              simp [hss] at hdup
            · congr 1
              exact hj_uniq j' (by simpa using hi)
        · rw [hdup] at hnd; cases hnd
  have haux : ∀ (q : Poly), polySorted q = true → polySupportedOn xm std q = true →
      polyEval k x q =
        (getCoeff q xm : ℝ) * monEval k x xm +
          ∑ i : Fin n, (getCoeff q (std.getD i.val 0) : ℝ) * monEval k x (std.getD i.val 0) := by
    intro q hqs hqsup
    induction q with
    | nil => simp [polyEval, getCoeff]
    | cons hd tl ih =>
      rcases hd with ⟨m, c⟩
      have htl_sort : polySorted tl = true := by
        cases tl with
        | nil => rfl
        | cons h2 t2 =>
          rcases h2 with ⟨m2, c2⟩
          change (match Nat.blt m m2 with | true => polySortedAux m2 t2 | false => false) = true
            at hqs
          cases hlt : Nat.blt m m2
          · rw [hlt] at hqs; cases hqs
          · rw [hlt] at hqs; exact hqs
      have hsup_and :
          (Nat.beq m xm || std.any (fun s => Nat.beq s m)) = true ∧
            polySupportedOn xm std tl = true := by
        unfold polySupportedOn at hqsup
        simp only [List.all_cons, Bool.and_eq_true] at hqsup
        exact hqsup
      obtain ⟨hhd_sup, htl_sup⟩ := hsup_and
      have hget_cons : ∀ t : Nat,
          getCoeff ((m, c) :: tl) t = if m = t then c else getCoeff tl t := by
        intro t
        by_cases hmt : m = t
        · subst hmt
          have hbe : Nat.beq m m = true := (natBeq_iff m m).mpr rfl
          unfold getCoeff
          rw [hbe, ite_eq_left rfl]
        · have hb : Nat.beq m t = false := (natBeq_false_iff m t).mpr hmt
          rw [ite_eq_right hmt]
          have hstep : getCoeff ((m, c) :: tl) t =
              match Nat.blt m t with | true => getCoeff tl t | false => 0 := by
            conv_lhs => unfold getCoeff
            rw [hb]
          rw [hstep]
          cases hlt : Nat.blt m t
          · have hle : t ≤ m := by
              have : ¬(m < t) := fun h => by rw [Nat.blt_eq.mpr h] at hlt; cases hlt
              omega
            exact (getCoeff_eq_zero_of_lt tl m t hqs hle).symm
          · rfl
      rw [polyEval, ih htl_sort htl_sup]
      simp_rw [hget_cons]
      rcases Bool.or_eq_true _ _ |>.mp hhd_sup with hmx | hms
      · have hmx' : m = xm := (natBeq_iff m xm).mp hmx
        subst hmx'
        have hnot_in : ∀ i : Fin n, m ≠ std.getD i.val 0 := by
          intro i heq
          have hi : i.val < std.length := by omega
          have hmem : std.any (fun s => Nat.beq s m) = true := by
            rw [List.any_eq_true]
            refine ⟨std[i.val], List.getElem_mem hi, ?_⟩
            have : std.getD i.val 0 = std[i.val] := by simp [List.getD_eq_getElem?_getD, hi]
            rw [← this, ← heq]
            exact (natBeq_iff m m).mpr rfl
          simp [hmem] at hxm_not
        have htl_m : getCoeff tl m = 0 := getCoeff_eq_zero_of_lt tl m m hqs (le_refl m)
        rw [ite_eq_left rfl, htl_m, Int.cast_zero, zero_mul, zero_add]
        have hsum_eq' :
            ∑ i : Fin n, (((if m = std.getD i.val 0 then c else
                getCoeff tl (std.getD i.val 0) : ℤ) : ℝ)) * monEval k x (std.getD i.val 0) =
            ∑ i : Fin n, (getCoeff tl (std.getD i.val 0) : ℝ) *
                monEval k x (std.getD i.val 0) :=
          Finset.sum_congr rfl fun i _ => by rw [ite_eq_right (hnot_in i)]
        rw [hsum_eq']
      · have hm_ne_xm : m ≠ xm := by
          intro heq; subst heq; simp [hms] at hxm_not
        simp only [hm_ne_xm, ↓reduceIte]
        obtain ⟨i0, hi0, hi0_u⟩ := hmem_unique m std hstd_nodup hms
        let idx0 : Fin n := ⟨i0.val, by omega⟩
        have hidx0 : std.getD idx0.val 0 = m := hi0
        have htl_m : getCoeff tl m = 0 := getCoeff_eq_zero_of_lt tl m m hqs (le_refl m)
        have hsum_split :
            ∑ i : Fin n, (((if m = std.getD i.val 0 then c else
                getCoeff tl (std.getD i.val 0) : ℤ) : ℝ)) * monEval k x (std.getD i.val 0) =
            (c : ℝ) * monEval k x m +
              ∑ i : Fin n, (getCoeff tl (std.getD i.val 0) : ℝ) *
                monEval k x (std.getD i.val 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          rw [hidx0, ite_eq_left rfl, htl_m, Int.cast_zero, zero_mul, zero_add]
          congr 1
          symm
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : m ≠ std.getD i.val 0 := by
            intro heq
            have hfin : (⟨i.val, by omega⟩ : Fin std.length) = i0 := hi0_u _ heq.symm
            have hval : i.val = idx0.val := congrArg (Fin.val : Fin std.length → ℕ) hfin
            exact (Finset.mem_erase.mp hi).1 (Fin.ext hval)
          rw [ite_eq_right hne]
        rw [hsum_split]; ring
  exact haux p hsort hsupp

theorem checkRoundingEntry_sound (B ej ei : Nat) (d negC mHat : Int) (hd : 0 < d)
    (h : checkRoundingEntry B ej ei d negC mHat = true) :
    |((2 : ℝ) ^ ej / (2 : ℝ) ^ ei) * ((negC : ℝ) / (d : ℝ)) -
      (mHat : ℝ) / (2 : ℝ) ^ B| ≤ 1 / (2 : ℝ) ^ B := by
  unfold checkRoundingEntry at h
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
  have h2ei : (0 : ℝ) < (2 : ℝ) ^ ei := by positivity
  by_cases hle : ei ≤ B + ej
  · have hle' : ei ≤ Nat.add B ej := hle
    simp only [hle', ↓reduceIte] at h
    have hint := of_decide_eq_true h
    simp only [nat_add_eq, nat_sub_eq, nat_pow_eq, int_sub_eq, int_mul_eq] at hint
    have habs_int : |negC * (2 : ℤ) ^ (B + ej - ei) - d * mHat| ≤ d := by
      have hcast : (Int.ofNat (negC * (2 : ℤ) ^ (B + ej - ei) - d * mHat).natAbs : ℤ) =
          |negC * (2 : ℤ) ^ (B + ej - ei) - d * mHat| := Int.natCast_natAbs _
      rw [← hcast]; exact hint
    have habsR : |(negC : ℝ) * (2 : ℝ) ^ (B + ej - ei) - (d : ℝ) * (mHat : ℝ)| ≤ (d : ℝ) := by
      exact_mod_cast habs_int
    have hpow : (2 : ℝ) ^ (B + ej - ei) * (2 : ℝ) ^ ei = (2 : ℝ) ^ B * (2 : ℝ) ^ ej := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
    have hident :
        ((2 : ℝ) ^ ej / (2 : ℝ) ^ ei) * ((negC : ℝ) / (d : ℝ)) - (mHat : ℝ) / (2 : ℝ) ^ B =
        ((negC : ℝ) * (2 : ℝ) ^ (B + ej - ei) - (d : ℝ) * (mHat : ℝ)) /
          ((d : ℝ) * (2 : ℝ) ^ B) := by
      field_simp
      linear_combination (negC : ℝ) * hpow.symm
    rw [hident, abs_div, abs_of_pos (mul_pos hdR h2B)]
    rw [div_le_div_iff₀ (mul_pos hdR h2B) h2B]
    nlinarith
  · have hle' : ¬(ei ≤ Nat.add B ej) := hle
    simp only [hle', ↓reduceIte] at h
    have hint := of_decide_eq_true h
    simp only [nat_add_eq, nat_sub_eq, nat_pow_eq, int_sub_eq, int_mul_eq] at hint
    have hsh_add : B + ej + (ei - (B + ej)) = ei := by omega
    have habs_int : |negC - d * (2 : ℤ) ^ (ei - (B + ej)) * mHat| ≤
        d * (2 : ℤ) ^ (ei - (B + ej)) := by
      have hcast : (Int.ofNat (negC - d * (2 : ℤ) ^ (ei - (B + ej)) * mHat).natAbs : ℤ) =
          |negC - d * (2 : ℤ) ^ (ei - (B + ej)) * mHat| := Int.natCast_natAbs _
      rw [← hcast]; exact hint
    have habsR : |(negC : ℝ) - (d : ℝ) * (2 : ℝ) ^ (ei - (B + ej)) * (mHat : ℝ)| ≤
        (d : ℝ) * (2 : ℝ) ^ (ei - (B + ej)) := by
      exact_mod_cast habs_int
    have hpow : (2 : ℝ) ^ B * (2 : ℝ) ^ ej * (2 : ℝ) ^ (ei - (B + ej)) = (2 : ℝ) ^ ei := by
      rw [← pow_add, ← pow_add, hsh_add]
    have hden_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ (ei - (B + ej)) * (2 : ℝ) ^ B := by positivity
    have hident :
        ((2 : ℝ) ^ ej / (2 : ℝ) ^ ei) * ((negC : ℝ) / (d : ℝ)) - (mHat : ℝ) / (2 : ℝ) ^ B =
        ((negC : ℝ) - (d : ℝ) * (2 : ℝ) ^ (ei - (B + ej)) * (mHat : ℝ)) /
          ((d : ℝ) * (2 : ℝ) ^ (ei - (B + ej)) * (2 : ℝ) ^ B) := by
      field_simp
      linear_combination (negC : ℝ) * hpow
    rw [hident, abs_div, abs_of_pos hden_pos]
    rw [div_le_div_iff₀ hden_pos h2B]
    nlinarith

theorem checkGBRow_sound (n B ej xm : Nat) (p : Poly) (std exps : List Nat) (mHatRow : List Int)
    (hstd : std.length = n) (hexps : exps.length = n) (hmh : mHatRow.length = n)
    (hchk : checkGBRow B ej xm p std exps mHatRow = true) :
    0 < getCoeff p xm ∧ polySupportedOn xm std p = true ∧
      ∀ i : Fin n,
        |((2 : ℝ) ^ ej / (2 : ℝ) ^ (exps.getD i.val 0)) *
            ((-(getCoeff p (std.getD i.val 0)) : ℝ) / (getCoeff p xm : ℝ)) -
          (mHatRow.getD i.val 0 : ℝ) / (2 : ℝ) ^ B| ≤ 1 / (2 : ℝ) ^ B := by
  unfold checkGBRow at hchk
  dsimp only at hchk
  cases hd : decide (0 < getCoeff p xm)
  · rw [hd] at hchk; cases hchk
  · rw [hd] at hchk
    have hd_pos : 0 < getCoeff p xm := of_decide_eq_true hd
    cases hsup : polySupportedOn xm std p
    · rw [hsup] at hchk; cases hchk
    · rw [hsup] at hchk
      refine ⟨hd_pos, rfl, ?_⟩
      have hgo : ∀ (m : Nat) (ss es : List Nat) (mhs : List Int),
          ss.length = m → es.length = m → mhs.length = m →
          checkGBRowGo B ej p (getCoeff p xm) ss es mhs = true →
          ∀ i : Fin m,
            |((2 : ℝ) ^ ej / (2 : ℝ) ^ (es.getD i.val 0)) *
                ((-(getCoeff p (ss.getD i.val 0)) : ℝ) / (getCoeff p xm : ℝ)) -
              (mhs.getD i.val 0 : ℝ) / (2 : ℝ) ^ B| ≤ 1 / (2 : ℝ) ^ B := by
        intro m ss es mhs hss hes hmhs hrun i
        induction m generalizing ss es mhs with
        | zero => exact Fin.elim0 i
        | succ m ih =>
          cases ss with
          | nil => simp at hss
          | cons s ss' =>
            cases es with
            | nil => simp at hes
            | cons ei es' =>
              cases mhs with
              | nil => simp at hmhs
              | cons mh mhs' =>
                simp only [List.length_cons, Nat.succ.injEq] at hss hes hmhs
                unfold checkGBRowGo at hrun
                dsimp only at hrun
                cases hce : checkRoundingEntry B ej ei (getCoeff p xm) (Int.neg (getCoeff p s)) mh
                · rw [hce] at hrun; cases hrun
                · rw [hce] at hrun
                  refine Fin.cases ?_ ?_ i
                  · have hc := checkRoundingEntry_sound B ej ei (getCoeff p xm)
                      (Int.neg (getCoeff p s)) mh hd_pos hce
                    rw [int_neg_eq, Int.cast_neg] at hc
                    simpa using hc
                  · intro i'
                    simpa using ih ss' es' mhs' hss hes hmhs hrun i'
      exact hgo n std exps mHatRow hstd hexps hmh hchk

theorem checkExactRow_sound (n B ej xm : Nat) (std exps : List Nat) (mHatRow : List Int)
    (hstd : std.length = n) (hexps : exps.length = n) (hmh : mHatRow.length = n)
    (hchk : checkExactRow B ej xm std exps mHatRow = true) :
    ∀ i : Fin n,
      (if std.getD i.val 0 = xm then (2 : ℝ) ^ ej / (2 : ℝ) ^ (exps.getD i.val 0) else 0) =
        (mHatRow.getD i.val 0 : ℝ) / (2 : ℝ) ^ B := by
  have hgo : ∀ (m : Nat) (ss es : List Nat) (mhs : List Int),
      ss.length = m → es.length = m → mhs.length = m →
      checkExactRowGo B ej xm ss es mhs = true →
      ∀ i : Fin m,
        (if ss.getD i.val 0 = xm then (2 : ℝ) ^ ej / (2 : ℝ) ^ (es.getD i.val 0) else 0) =
          (mhs.getD i.val 0 : ℝ) / (2 : ℝ) ^ B := by
    intro m ss es mhs hss hes hmhs hrun i
    induction m generalizing ss es mhs with
    | zero => exact Fin.elim0 i
    | succ m ih =>
      cases ss with
      | nil => simp at hss
      | cons s ss' =>
        cases es with
        | nil => simp at hes
        | cons ei es' =>
          cases mhs with
          | nil => simp at hmhs
          | cons mh mhs' =>
            simp only [List.length_cons, Nat.succ.injEq] at hss hes hmhs
            unfold checkExactRowGo at hrun
            cases hsm : Nat.beq s xm
            · rw [hsm] at hrun
              cases hz : intIsZero mh
              · rw [hz] at hrun; cases hrun
              · rw [hz] at hrun
                refine Fin.cases ?_ ?_ i
                · have hne : s ≠ xm := (natBeq_false_iff s xm).mp hsm
                  have hmh0 : mh = 0 := (intIsZero_eq_true_iff mh).mp hz
                  simp [hne, hmh0]
                · intro i'; simpa using ih ss' es' mhs' hss hes hmhs hrun i'
            · rw [hsm] at hrun
              by_cases hle : ei ≤ B + ej
              · have hle' : ei ≤ Nat.add B ej := hle
                simp only [hle', ↓reduceIte] at hrun
                cases hbe : intBeq mh (Int.ofNat (Nat.pow 2 (Nat.sub (Nat.add B ej) ei)))
                · rw [hbe] at hrun; cases hrun
                · rw [hbe] at hrun
                  refine Fin.cases ?_ ?_ i
                  · have heq : s = xm := (natBeq_iff s xm).mp hsm
                    have hmh_val : (mh : ℝ) = (2 : ℝ) ^ (B + ej - ei) := by
                      have hi := (intBeq_eq_true_iff _ _).mp hbe
                      simp only [nat_add_eq, nat_sub_eq, nat_pow_eq] at hi
                      exact_mod_cast hi
                    simp only [Fin.val_zero, List.getD_cons_zero, heq, ↓reduceIte, hmh_val]
                    have h2ei : (0 : ℝ) < (2 : ℝ) ^ ei := by positivity
                    have h2B : (0 : ℝ) < (2 : ℝ) ^ B := by positivity
                    rw [div_eq_div_iff (ne_of_gt h2ei) (ne_of_gt h2B)]
                    rw [← pow_add, ← pow_add, Nat.add_comm ej B, Nat.sub_add_cancel hle]
                  · intro i'; simpa using ih ss' es' mhs' hss hes hmhs hrun i'
              · have hle' : ¬(ei ≤ Nat.add B ej) := hle
                simp only [hle', ↓reduceIte] at hrun
                cases hrun
  exact hgo n std exps mHatRow hstd hexps hmh hchk

end PhaseRetrieval27C8.PhaseRetrievalCertEngine
