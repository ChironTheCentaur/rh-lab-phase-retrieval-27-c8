/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrievalCertEngine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Capacity Sparse Polynomial & Chunked Matrix Lyapunov Engine

Extends `PhaseRetrievalCertEngine` without modifying any existing file, adding two
default-`maxRecDepth`-safe (`≤ 512` kernel frames) verification engines required for
`AH50` (`m_ℂ(8) ≤ 27 < 28 = 4d - 4` in `ℂ⁸`, `k = 9` variables, `n = 132 = 6 × 22`
standard monomials):

1. **16-Way Unrolled Sparse `Int` Polynomial Engine (`Section 1`):**
   - Binary-doubled (`1 → 2 → 4 → 8 → 16`) stepping for `shiftScaleRev16`, `combPolyRev16`,
     `normRevStrict16`, `divRevStrict16`, `getCoeff16`, `safePoly16`, `polyBeq16`, and
     `polySorted16`, keeping kernel stack depth `≤ ⌈L / 16⌉` (handling up to `1920` terms
     comfortably below `maxRecDepth = 512`).
   - Depth-10 `BMap` indexing (`1024` basis slots) and pure-kernel `checkChunk16_sound`.

2. **Chunked (`C × B`) Matrix & Skew-Symmetric Lyapunov Engine (`Section 2–3`):**
   - Represents length-`C * B` vectors as `CVec α := List (List α)` (`C` blocks of `B` entries)
     and `(C * B) × (C * B)` matrices as `CMat := List (List (CVec Int))`, keeping all kernel
     list traversals at depth `O(C + B)` (`6 + 22 = 28 << 512`).
   - Bridges directly to `PhaseRetrievalCertEngine.lyapunov_no_real_eigenvector` via
     `lyapunov_chunked_no_real_sol`, eliminating all per-row `fin_cases` boilerplate.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8Engine

open PhaseRetrieval27C8.PhaseRetrievalCertEngine

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private lemma int_neg_eq (a : Int) : Int.neg a = -a := rfl
private lemma natBeq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
private lemma natBeq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, natBeq_iff]

private lemma getD_eq_getElem' {α : Type} (l : List α) (i : Nat) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma map_getD' {α β : Type} (f : α → β) (l : List α) (i : Nat) (da : α) (db : β)
    (hi : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  rw [getD_eq_getElem' (l.map f) i db (by simpa using hi), List.getElem_map,
    getD_eq_getElem' l i da hi]

/-! ## Section 1: 16-way binary-doubled sparse polynomial replay engine -/

/-- Step result for 1-list polynomial traversals (`shiftScale`, `normRevStrict`, `divRevStrict`). -/
inductive RevRes where
  | fail
  | done (out : Poly)
  | cont (p acc : Poly)

/-- Single step of `shiftScaleRev16`. -/
def shiftStep1 (s : Int) (q : Nat) : Poly → Poly → RevRes
  | [], acc => .done acc
  | (m, c) :: rest, acc => .cont rest ((Nat.add m q, Int.mul s c) :: acc)

/-- 2-step unrolling of `shiftStep1`. -/
def shiftStep2 (s : Int) (q : Nat) (p acc : Poly) : RevRes :=
  match shiftStep1 s q p acc with
  | .cont p1 acc1 => shiftStep1 s q p1 acc1
  | r => r

/-- 4-step unrolling of `shiftStep1`. -/
def shiftStep4 (s : Int) (q : Nat) (p acc : Poly) : RevRes :=
  match shiftStep2 s q p acc with
  | .cont p1 acc1 => shiftStep2 s q p1 acc1
  | r => r

/-- 8-step unrolling of `shiftStep1`. -/
def shiftStep8 (s : Int) (q : Nat) (p acc : Poly) : RevRes :=
  match shiftStep4 s q p acc with
  | .cont p1 acc1 => shiftStep4 s q p1 acc1
  | r => r

/-- 16-step unrolling of `shiftStep1`. -/
def shiftStep16 (s : Int) (q : Nat) (p acc : Poly) : RevRes :=
  match shiftStep8 s q p acc with
  | .cont p1 acc1 => shiftStep8 s q p1 acc1
  | r => r

/-- Fuel-bounded 16-way shift-and-scale reverse. -/
def shiftScaleRev16Aux (s : Int) (q : Nat) : Nat → Poly → Poly → Option Poly
  | 0, _, _ => none
  | n + 1, p, acc =>
    match shiftStep16 s q p acc with
    | .fail => none
    | .done out => some out
    | .cont p1 acc1 => shiftScaleRev16Aux s q n p1 acc1

/-- Shift monomials by `q` and scale coefficients by `s` (up to `1920` terms). -/
def shiftScaleRev16 (s : Int) (q : Nat) (p acc : Poly) : Option Poly :=
  shiftScaleRev16Aux s q 120 p acc

private lemma shiftStep1_sound (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    match shiftStep1 s q p acc with
    | .fail => True
    | .done out => polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k p1 = true ∧
        (s : ℝ) * monEval k x q * polyEval k x p1 + polyEval k x acc1 =
          (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  cases p with
  | nil => simp [shiftStep1, polyEval]
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold safePoly at hp
    cases hm : safeMon k m
    · rw [hm] at hp; cases hp
    · rw [hm] at hp
      refine ⟨hp, ?_⟩
      simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x m q hm hq]
      ring

private lemma shiftStep2_sound (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    match shiftStep2 s q p acc with
    | .fail => True
    | .done out => polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k p1 = true ∧
        (s : ℝ) * monEval k x q * polyEval k x p1 + polyEval k x acc1 =
          (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  unfold shiftStep2
  have h1 := shiftStep1_sound k x s q p acc hq hp
  cases h : shiftStep1 s q p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := shiftStep1_sound k x s q p1 acc1 hq h1.1
    dsimp only
    cases h' : shiftStep1 s q p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma shiftStep4_sound (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    match shiftStep4 s q p acc with
    | .fail => True
    | .done out => polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k p1 = true ∧
        (s : ℝ) * monEval k x q * polyEval k x p1 + polyEval k x acc1 =
          (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  unfold shiftStep4
  have h1 := shiftStep2_sound k x s q p acc hq hp
  cases h : shiftStep2 s q p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := shiftStep2_sound k x s q p1 acc1 hq h1.1
    dsimp only
    cases h' : shiftStep2 s q p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma shiftStep8_sound (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    match shiftStep8 s q p acc with
    | .fail => True
    | .done out => polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k p1 = true ∧
        (s : ℝ) * monEval k x q * polyEval k x p1 + polyEval k x acc1 =
          (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  unfold shiftStep8
  have h1 := shiftStep4_sound k x s q p acc hq hp
  cases h : shiftStep4 s q p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := shiftStep4_sound k x s q p1 acc1 hq h1.1
    dsimp only
    cases h' : shiftStep4 s q p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma shiftStep16_sound (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true) :
    match shiftStep16 s q p acc with
    | .fail => True
    | .done out => polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k p1 = true ∧
        (s : ℝ) * monEval k x q * polyEval k x p1 + polyEval k x acc1 =
          (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  unfold shiftStep16
  have h1 := shiftStep8_sound k x s q p acc hq hp
  cases h : shiftStep8 s q p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := shiftStep8_sound k x s q p1 acc1 hq h1.1
    dsimp only
    cases h' : shiftStep8 s q p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

theorem polyEval_shiftScaleRev16 (k : Nat) (x : Nat → ℝ) (s : Int) (q : Nat) (p acc out : Poly)
    (hq : safeMon k q = true) (hp : safePoly k p = true)
    (h : shiftScaleRev16 s q p acc = some out) :
    polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
  have haux : ∀ n p acc, safePoly k p = true → shiftScaleRev16Aux s q n p acc = some out →
      polyEval k x out = (s : ℝ) * monEval k x q * polyEval k x p + polyEval k x acc := by
    intro n
    induction n with
    | zero => intro _ _ _ h0; cases h0
    | succ n ih =>
      intro p acc hp hstep
      unfold shiftScaleRev16Aux at hstep
      have hs := shiftStep16_sound k x s q p acc hq hp
      cases h1 : shiftStep16 s q p acc with
      | fail => rw [h1] at hstep; cases hstep
      | done o =>
        rw [h1] at hstep hs
        simp only [Option.some.injEq] at hstep
        subst hstep; exact hs
      | cont p1 acc1 =>
        rw [h1] at hstep hs
        exact (ih p1 acc1 hs.1 hstep).trans hs.2
  exact haux 120 p acc hp h

/-- Step result for 2-list linear combination `combPolyRev16`. -/
inductive CombRes where
  | fail
  | done (out : Poly)
  | cont (f g acc : Poly)

/-- Single merge step of `combPolyRev16`. -/
def combStep1 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) : Poly → Poly → Poly → CombRes
  | [], g, acc =>
    match shiftScaleRev16 sg qg g acc with
    | none => .fail
    | some out => .done out
  | f, [], acc =>
    match shiftScaleRev16 sf qf f acc with
    | none => .fail
    | some out => .done out
  | (mf, cf) :: rf, (mg, cg) :: rg, acc =>
    let mf' := Nat.add mf qf
    let mg' := Nat.add mg qg
    match Nat.beq mf' mg' with
    | true =>
      let c := Int.add (Int.mul sf cf) (Int.mul sg cg)
      match intIsZero c with
      | true => .cont rf rg acc
      | false => .cont rf rg ((mf', c) :: acc)
    | false =>
      match Nat.blt mf' mg' with
      | true => .cont rf ((mg, cg) :: rg) ((mf', Int.mul sf cf) :: acc)
      | false => .cont ((mf, cf) :: rf) rg ((mg', Int.mul sg cg) :: acc)

/-- 2-step unrolling of `combStep1`. -/
def combStep2 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (f g acc : Poly) : CombRes :=
  match combStep1 sf qf sg qg f g acc with
  | .cont f1 g1 acc1 => combStep1 sf qf sg qg f1 g1 acc1
  | r => r

/-- 4-step unrolling of `combStep1`. -/
def combStep4 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (f g acc : Poly) : CombRes :=
  match combStep2 sf qf sg qg f g acc with
  | .cont f1 g1 acc1 => combStep2 sf qf sg qg f1 g1 acc1
  | r => r

/-- 8-step unrolling of `combStep1`. -/
def combStep8 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (f g acc : Poly) : CombRes :=
  match combStep4 sf qf sg qg f g acc with
  | .cont f1 g1 acc1 => combStep4 sf qf sg qg f1 g1 acc1
  | r => r

/-- 16-step unrolling of `combStep1`. -/
def combStep16 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (f g acc : Poly) : CombRes :=
  match combStep8 sf qf sg qg f g acc with
  | .cont f1 g1 acc1 => combStep8 sf qf sg qg f1 g1 acc1
  | r => r

/-- Fuel-bounded 16-way linear combination `sf · (qf · f) + sg · (qg · g)`. -/
def combPolyRev16Aux (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) :
    Nat → Poly → Poly → Poly → Option Poly
  | 0, _, _, _ => none
  | n + 1, f, g, acc =>
    match combStep16 sf qf sg qg f g acc with
    | .fail => none
    | .done out => some out
    | .cont f1 g1 acc1 => combPolyRev16Aux sf qf sg qg n f1 g1 acc1

/-- 16-way linear combination `sf · (qf · f) + sg · (qg · g)` (up to `1920` merge steps). -/
def combPolyRev16 (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (f g : Poly) : Option Poly :=
  combPolyRev16Aux sf qf sg qg 120 f g []

private lemma combStep1_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g acc : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    match combStep1 sf qf sg qg f g acc with
    | .fail => True
    | .done out =>
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc
    | .cont f1 g1 acc1 =>
      safePoly k f1 = true ∧ safePoly k g1 = true ∧
        (sf : ℝ) * monEval k x qf * polyEval k x f1 +
          (sg : ℝ) * monEval k x qg * polyEval k x g1 + polyEval k x acc1 =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  cases f with
  | nil =>
    unfold combStep1
    dsimp only
    cases hs : shiftScaleRev16 sg qg g acc with
    | none => simp
    | some out =>
      dsimp only
      simp only [polyEval, mul_zero, zero_add]
      exact polyEval_shiftScaleRev16 k x sg qg g acc out hqg hg hs
  | cons h1 rf =>
    rcases h1 with ⟨mf, cf⟩
    cases g with
    | nil =>
      unfold combStep1
      dsimp only
      cases hs : shiftScaleRev16 sf qf ((mf, cf) :: rf) acc with
      | none => simp
      | some out =>
        dsimp only
        simp only [polyEval, mul_zero, add_zero]
        exact polyEval_shiftScaleRev16 k x sf qf ((mf, cf) :: rf) acc out hqf hf hs
    | cons h2 rg =>
      rcases h2 with ⟨mg, cg⟩
      have hfs := hf; have hgs := hg
      unfold safePoly at hfs hgs
      cases hmf : safeMon k mf
      · rw [hmf] at hfs; cases hfs
      · rw [hmf] at hfs
        cases hmg : safeMon k mg
        · rw [hmg] at hgs; cases hgs
        · rw [hmg] at hgs
          unfold combStep1; dsimp only
          cases heq : Nat.beq (Nat.add mf qf) (Nat.add mg qg)
          · simp only []
            cases hlt : Nat.blt (Nat.add mf qf) (Nat.add mg qg)
            · refine ⟨hf, hgs, ?_⟩
              simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x mg qg hmg hqg]
              ring
            · refine ⟨hfs, hg, ?_⟩
              simp only [polyEval, int_mul_eq, Int.cast_mul, monEval_add k x mf qf hmf hqf]
              ring
          · simp only []
            have hm_eq : Nat.add mf qf = Nat.add mg qg := (natBeq_iff _ _).mp heq
            have hmf_add := monEval_add k x mf qf hmf hqf
            have hmg_add := monEval_add k x mg qg hmg hqg
            rw [← hm_eq] at hmg_add
            have hmeq : monEval k x mf * monEval k x qf = monEval k x mg * monEval k x qg :=
              hmf_add.symm.trans hmg_add
            cases hz : intIsZero (Int.add (Int.mul sf cf) (Int.mul sg cg))
            · refine ⟨hfs, hgs, ?_⟩
              simp only [polyEval, int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul, hmf_add]
              linear_combination (sg : ℝ) * (cg : ℝ) * hmeq
            · refine ⟨hfs, hgs, ?_⟩
              have hc0 : (sf : ℝ) * (cf : ℝ) + (sg : ℝ) * (cg : ℝ) = 0 := by
                have hzi : sf * cf + sg * cg = 0 := by
                  simpa only [int_add_eq, int_mul_eq] using (intIsZero_eq_true_iff _).mp hz
                exact_mod_cast hzi
              simp only [polyEval]
              have hrel :
                  (sf : ℝ) * monEval k x qf * ((cf : ℝ) * monEval k x mf) +
                    (sg : ℝ) * monEval k x qg * ((cg : ℝ) * monEval k x mg) =
                  ((sf : ℝ) * (cf : ℝ) + (sg : ℝ) * (cg : ℝ)) *
                    monEval k x (Nat.add mf qf) := by
                rw [hmf_add]
                linear_combination -(sg : ℝ) * (cg : ℝ) * hmeq
              linarith [mul_eq_zero_of_left hc0 (monEval k x (Nat.add mf qf))]

private lemma combStep2_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g acc : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    match combStep2 sf qf sg qg f g acc with
    | .fail => True
    | .done out =>
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc
    | .cont f1 g1 acc1 =>
      safePoly k f1 = true ∧ safePoly k g1 = true ∧
        (sf : ℝ) * monEval k x qf * polyEval k x f1 +
          (sg : ℝ) * monEval k x qg * polyEval k x g1 + polyEval k x acc1 =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  unfold combStep2
  have h1 := combStep1_sound k x sf qf sg qg f g acc hqf hqg hf hg
  cases h : combStep1 sf qf sg qg f g acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont f1 g1 acc1 =>
    rw [h] at h1
    have h2 := combStep1_sound k x sf qf sg qg f1 g1 acc1 hqf hqg h1.1 h1.2.1
    dsimp only
    cases h' : combStep1 sf qf sg qg f1 g1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2.2
    | cont f2 g2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

private lemma combStep4_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g acc : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    match combStep4 sf qf sg qg f g acc with
    | .fail => True
    | .done out =>
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc
    | .cont f1 g1 acc1 =>
      safePoly k f1 = true ∧ safePoly k g1 = true ∧
        (sf : ℝ) * monEval k x qf * polyEval k x f1 +
          (sg : ℝ) * monEval k x qg * polyEval k x g1 + polyEval k x acc1 =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  unfold combStep4
  have h1 := combStep2_sound k x sf qf sg qg f g acc hqf hqg hf hg
  cases h : combStep2 sf qf sg qg f g acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont f1 g1 acc1 =>
    rw [h] at h1
    have h2 := combStep2_sound k x sf qf sg qg f1 g1 acc1 hqf hqg h1.1 h1.2.1
    dsimp only
    cases h' : combStep2 sf qf sg qg f1 g1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2.2
    | cont f2 g2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

private lemma combStep8_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g acc : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    match combStep8 sf qf sg qg f g acc with
    | .fail => True
    | .done out =>
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc
    | .cont f1 g1 acc1 =>
      safePoly k f1 = true ∧ safePoly k g1 = true ∧
        (sf : ℝ) * monEval k x qf * polyEval k x f1 +
          (sg : ℝ) * monEval k x qg * polyEval k x g1 + polyEval k x acc1 =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  unfold combStep8
  have h1 := combStep4_sound k x sf qf sg qg f g acc hqf hqg hf hg
  cases h : combStep4 sf qf sg qg f g acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont f1 g1 acc1 =>
    rw [h] at h1
    have h2 := combStep4_sound k x sf qf sg qg f1 g1 acc1 hqf hqg h1.1 h1.2.1
    dsimp only
    cases h' : combStep4 sf qf sg qg f1 g1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2.2
    | cont f2 g2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

private lemma combStep16_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g acc : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true) :
    match combStep16 sf qf sg qg f g acc with
    | .fail => True
    | .done out =>
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc
    | .cont f1 g1 acc1 =>
      safePoly k f1 = true ∧ safePoly k g1 = true ∧
        (sf : ℝ) * monEval k x qf * polyEval k x f1 +
          (sg : ℝ) * monEval k x qg * polyEval k x g1 + polyEval k x acc1 =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
  unfold combStep16
  have h1 := combStep8_sound k x sf qf sg qg f g acc hqf hqg hf hg
  cases h : combStep8 sf qf sg qg f g acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont f1 g1 acc1 =>
    rw [h] at h1
    have h2 := combStep8_sound k x sf qf sg qg f1 g1 acc1 hqf hqg h1.1 h1.2.1
    dsimp only
    cases h' : combStep8 sf qf sg qg f1 g1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact h2.trans h1.2.2
    | cont f2 g2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.1, h2.2.2.trans h1.2.2⟩

theorem polyEval_combPolyRev16 (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (f g out : Poly) (hqf : safeMon k qf = true) (hqg : safeMon k qg = true)
    (hf : safePoly k f = true) (hg : safePoly k g = true)
    (h : combPolyRev16 sf qf sg qg f g = some out) :
    polyEval k x out =
      (sf : ℝ) * monEval k x qf * polyEval k x f + (sg : ℝ) * monEval k x qg * polyEval k x g := by
  have haux : ∀ n f g acc, safePoly k f = true → safePoly k g = true →
      combPolyRev16Aux sf qf sg qg n f g acc = some out →
      polyEval k x out =
        (sf : ℝ) * monEval k x qf * polyEval k x f +
          (sg : ℝ) * monEval k x qg * polyEval k x g + polyEval k x acc := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h0; cases h0
    | succ n ih =>
      intro f g acc hf hg hstep
      unfold combPolyRev16Aux at hstep
      have hs := combStep16_sound k x sf qf sg qg f g acc hqf hqg hf hg
      cases h1 : combStep16 sf qf sg qg f g acc with
      | fail => rw [h1] at hstep; cases hstep
      | done o =>
        rw [h1] at hstep hs
        simp only [Option.some.injEq] at hstep
        subst hstep; exact hs
      | cont f1 g1 acc1 =>
        rw [h1] at hstep hs
        exact (ih f1 g1 acc1 hs.1 hs.2.1 hstep).trans hs.2.2
  have hres := haux 120 f g [] hf hg h
  simpa [polyEval] using hres

/-- Single strict WHNF-forcing reverse step (`d = 1`). -/
def normStep1 (k : Nat) : Poly → Poly → RevRes
  | [], acc => .done acc
  | (m, c) :: rest, acc =>
    match safeMon k m with
    | false => .fail
    | true =>
      match m with
      | 0 =>
        match c with
        | Int.ofNat 0 => .cont rest ((0, Int.ofNat 0) :: acc)
        | Int.ofNat (r + 1) => .cont rest ((0, Int.ofNat (Nat.succ r)) :: acc)
        | Int.negSucc 0 => .cont rest ((0, Int.negSucc 0) :: acc)
        | Int.negSucc (r + 1) => .cont rest ((0, Int.negSucc (Nat.succ r)) :: acc)
      | j + 1 =>
        match c with
        | Int.ofNat 0 => .cont rest ((Nat.succ j, Int.ofNat 0) :: acc)
        | Int.ofNat (r + 1) => .cont rest ((Nat.succ j, Int.ofNat (Nat.succ r)) :: acc)
        | Int.negSucc 0 => .cont rest ((Nat.succ j, Int.negSucc 0) :: acc)
        | Int.negSucc (r + 1) => .cont rest ((Nat.succ j, Int.negSucc (Nat.succ r)) :: acc)

/-- 2-step unrolling of `normStep1`. -/
def normStep2 (k : Nat) (p acc : Poly) : RevRes :=
  match normStep1 k p acc with | .cont p1 acc1 => normStep1 k p1 acc1 | r => r

/-- 4-step unrolling of `normStep1`. -/
def normStep4 (k : Nat) (p acc : Poly) : RevRes :=
  match normStep2 k p acc with | .cont p1 acc1 => normStep2 k p1 acc1 | r => r

/-- 8-step unrolling of `normStep1`. -/
def normStep8 (k : Nat) (p acc : Poly) : RevRes :=
  match normStep4 k p acc with | .cont p1 acc1 => normStep4 k p1 acc1 | r => r

/-- 16-step unrolling of `normStep1`. -/
def normStep16 (k : Nat) (p acc : Poly) : RevRes :=
  match normStep8 k p acc with | .cont p1 acc1 => normStep8 k p1 acc1 | r => r

/-- Fuel-bounded 16-way strict reverse (`d = 1`). -/
def normRevStrict16Aux (k : Nat) : Nat → Poly → Poly → Option Poly
  | 0, _, _ => none
  | n + 1, p, acc =>
    match normStep16 k p acc with
    | .fail => none
    | .done out => some out
    | .cont p1 acc1 => normRevStrict16Aux k n p1 acc1

/-- 16-way strict thunk-severing reverse + `safeMon` check (`d = 1`). -/
def normRevStrict16 (k : Nat) (p : Poly) : Option Poly :=
  normRevStrict16Aux k 120 p []

private lemma normStep1_sound (k : Nat) (x : Nat → ℝ) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match normStep1 k p acc with
    | .fail => True
    | .done out => safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + polyEval k x acc1 = polyEval k x p + polyEval k x acc := by
  cases p with
  | nil => exact ⟨hacc, by simp [polyEval]⟩
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold normStep1
    dsimp only
    cases hm : safeMon k m
    · simp
    · dsimp only
      have hacc' : safePoly k ((m, c) :: acc) = true := by simp [safePoly, hm, hacc]
      have heq : polyEval k x tl + polyEval k x ((m, c) :: acc) =
          polyEval k x ((m, c) :: tl) + polyEval k x acc := by simp [polyEval]; ring
      cases m with
      | zero =>
        cases c with
        | ofNat r => cases r <;> exact ⟨hacc', heq⟩
        | negSucc r => cases r <;> exact ⟨hacc', heq⟩
      | succ j =>
        cases c with
        | ofNat r => cases r <;> exact ⟨hacc', heq⟩
        | negSucc r => cases r <;> exact ⟨hacc', heq⟩

private lemma normStep2_sound (k : Nat) (x : Nat → ℝ) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match normStep2 k p acc with
    | .fail => True
    | .done out => safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + polyEval k x acc1 = polyEval k x p + polyEval k x acc := by
  unfold normStep2
  have h1 := normStep1_sound k x p acc hacc
  cases h : normStep1 k p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := normStep1_sound k x p1 acc1 h1.1
    dsimp only
    cases h' : normStep1 k p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma normStep4_sound (k : Nat) (x : Nat → ℝ) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match normStep4 k p acc with
    | .fail => True
    | .done out => safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + polyEval k x acc1 = polyEval k x p + polyEval k x acc := by
  unfold normStep4
  have h1 := normStep2_sound k x p acc hacc
  cases h : normStep2 k p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := normStep2_sound k x p1 acc1 h1.1
    dsimp only
    cases h' : normStep2 k p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma normStep8_sound (k : Nat) (x : Nat → ℝ) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match normStep8 k p acc with
    | .fail => True
    | .done out => safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + polyEval k x acc1 = polyEval k x p + polyEval k x acc := by
  unfold normStep8
  have h1 := normStep4_sound k x p acc hacc
  cases h : normStep4 k p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := normStep4_sound k x p1 acc1 h1.1
    dsimp only
    cases h' : normStep4 k p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma normStep16_sound (k : Nat) (x : Nat → ℝ) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match normStep16 k p acc with
    | .fail => True
    | .done out => safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + polyEval k x acc1 = polyEval k x p + polyEval k x acc := by
  unfold normStep16
  have h1 := normStep8_sound k x p acc hacc
  cases h : normStep8 k p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := normStep8_sound k x p1 acc1 h1.1
    dsimp only
    cases h' : normStep8 k p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

theorem normRevStrict16_sound (k : Nat) (x : Nat → ℝ) (p out : Poly)
    (h : normRevStrict16 k p = some out) :
    safePoly k out = true ∧ polyEval k x out = polyEval k x p := by
  have haux : ∀ n p acc, safePoly k acc = true → normRevStrict16Aux k n p acc = some out →
      safePoly k out = true ∧ polyEval k x out = polyEval k x p + polyEval k x acc := by
    intro n
    induction n with
    | zero => intro _ _ _ h0; cases h0
    | succ n ih =>
      intro p acc hacc hstep
      unfold normRevStrict16Aux at hstep
      have hs := normStep16_sound k x p acc hacc
      cases h1 : normStep16 k p acc with
      | fail => rw [h1] at hstep; cases hstep
      | done o =>
        rw [h1] at hstep hs
        simp only [Option.some.injEq] at hstep
        subst hstep; exact hs
      | cont p1 acc1 =>
        rw [h1] at hstep hs
        obtain ⟨hsout, hev⟩ := ih p1 acc1 hs.1 hstep
        exact ⟨hsout, hev.trans hs.2⟩
  obtain ⟨hs, hev⟩ := haux 120 p [] rfl h
  exact ⟨hs, by simpa [polyEval] using hev⟩

/-- Single strict WHNF-forcing reverse + exact division by `d` step. -/
def divStep1 (k : Nat) (d : Int) : Poly → Poly → RevRes
  | [], acc => .done acc
  | (m, c) :: rest, acc =>
    match safeMon k m with
    | false => .fail
    | true =>
      let q := Int.ediv c d
      match intBeq (Int.mul q d) c with
      | false => .fail
      | true =>
        match m with
        | 0 =>
          match q with
          | Int.ofNat 0 => .cont rest ((0, Int.ofNat 0) :: acc)
          | Int.ofNat (r + 1) => .cont rest ((0, Int.ofNat (Nat.succ r)) :: acc)
          | Int.negSucc 0 => .cont rest ((0, Int.negSucc 0) :: acc)
          | Int.negSucc (r + 1) => .cont rest ((0, Int.negSucc (Nat.succ r)) :: acc)
        | j + 1 =>
          match q with
          | Int.ofNat 0 => .cont rest ((Nat.succ j, Int.ofNat 0) :: acc)
          | Int.ofNat (r + 1) => .cont rest ((Nat.succ j, Int.ofNat (Nat.succ r)) :: acc)
          | Int.negSucc 0 => .cont rest ((Nat.succ j, Int.negSucc 0) :: acc)
          | Int.negSucc (r + 1) => .cont rest ((Nat.succ j, Int.negSucc (Nat.succ r)) :: acc)

/-- 2-step unrolling of `divStep1`. -/
def divStep2 (k : Nat) (d : Int) (p acc : Poly) : RevRes :=
  match divStep1 k d p acc with | .cont p1 acc1 => divStep1 k d p1 acc1 | r => r

/-- 4-step unrolling of `divStep1`. -/
def divStep4 (k : Nat) (d : Int) (p acc : Poly) : RevRes :=
  match divStep2 k d p acc with | .cont p1 acc1 => divStep2 k d p1 acc1 | r => r

/-- 8-step unrolling of `divStep1`. -/
def divStep8 (k : Nat) (d : Int) (p acc : Poly) : RevRes :=
  match divStep4 k d p acc with | .cont p1 acc1 => divStep4 k d p1 acc1 | r => r

/-- 16-step unrolling of `divStep1`. -/
def divStep16 (k : Nat) (d : Int) (p acc : Poly) : RevRes :=
  match divStep8 k d p acc with | .cont p1 acc1 => divStep8 k d p1 acc1 | r => r

/-- Fuel-bounded 16-way strict reverse + exact division by `d`. -/
def divRevStrict16Aux (k : Nat) (d : Int) : Nat → Poly → Poly → Option Poly
  | 0, _, _ => none
  | n + 1, p, acc =>
    match divStep16 k d p acc with
    | .fail => none
    | .done out => some out
    | .cont p1 acc1 => divRevStrict16Aux k d n p1 acc1

/-- 16-way strict thunk-severing reverse + exact division by `d` + `safeMon` check. -/
def divRevStrict16 (k : Nat) (d : Int) (p : Poly) : Option Poly :=
  divRevStrict16Aux k d 120 p []

private lemma divStep1_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match divStep1 k d p acc with
    | .fail => True
    | .done out =>
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + (d : ℝ) * polyEval k x acc1 =
          polyEval k x p + (d : ℝ) * polyEval k x acc := by
  cases p with
  | nil => exact ⟨hacc, by simp [polyEval]⟩
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold divStep1
    dsimp only
    cases hm : safeMon k m
    · simp
    · dsimp only
      cases hq : intBeq (Int.mul (Int.ediv c d) d) c
      · simp
      · dsimp only
        have hq_eq : (Int.ediv c d : ℝ) * (d : ℝ) = (c : ℝ) := by
          have hi : Int.ediv c d * d = c := by
            simpa only [int_mul_eq] using (intBeq_eq_true_iff _ _).mp hq
          exact_mod_cast hi
        have hacc' : safePoly k ((m, Int.ediv c d) :: acc) = true := by simp [safePoly, hm, hacc]
        have heq : polyEval k x tl + (d : ℝ) * polyEval k x ((m, Int.ediv c d) :: acc) =
            polyEval k x ((m, c) :: tl) + (d : ℝ) * polyEval k x acc := by
          simp only [polyEval]
          linear_combination monEval k x m * hq_eq
        cases m with
        | zero =>
          cases hqv : Int.ediv c d with
          | ofNat r =>
            rw [hqv] at hacc' heq
            cases r <;> exact ⟨hacc', heq⟩
          | negSucc r =>
            rw [hqv] at hacc' heq
            cases r <;> exact ⟨hacc', heq⟩
        | succ j =>
          cases hqv : Int.ediv c d with
          | ofNat r =>
            rw [hqv] at hacc' heq
            cases r <;> exact ⟨hacc', heq⟩
          | negSucc r =>
            rw [hqv] at hacc' heq
            cases r <;> exact ⟨hacc', heq⟩

private lemma divStep2_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match divStep2 k d p acc with
    | .fail => True
    | .done out =>
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + (d : ℝ) * polyEval k x acc1 =
          polyEval k x p + (d : ℝ) * polyEval k x acc := by
  unfold divStep2
  have h1 := divStep1_sound k x d p acc hacc
  cases h : divStep1 k d p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := divStep1_sound k x d p1 acc1 h1.1
    dsimp only
    cases h' : divStep1 k d p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma divStep4_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match divStep4 k d p acc with
    | .fail => True
    | .done out =>
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + (d : ℝ) * polyEval k x acc1 =
          polyEval k x p + (d : ℝ) * polyEval k x acc := by
  unfold divStep4
  have h1 := divStep2_sound k x d p acc hacc
  cases h : divStep2 k d p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := divStep2_sound k x d p1 acc1 h1.1
    dsimp only
    cases h' : divStep2 k d p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma divStep8_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match divStep8 k d p acc with
    | .fail => True
    | .done out =>
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + (d : ℝ) * polyEval k x acc1 =
          polyEval k x p + (d : ℝ) * polyEval k x acc := by
  unfold divStep8
  have h1 := divStep4_sound k x d p acc hacc
  cases h : divStep4 k d p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := divStep4_sound k x d p1 acc1 h1.1
    dsimp only
    cases h' : divStep4 k d p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

private lemma divStep16_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p acc : Poly)
    (hacc : safePoly k acc = true) :
    match divStep16 k d p acc with
    | .fail => True
    | .done out =>
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc
    | .cont p1 acc1 =>
      safePoly k acc1 = true ∧
        polyEval k x p1 + (d : ℝ) * polyEval k x acc1 =
          polyEval k x p + (d : ℝ) * polyEval k x acc := by
  unfold divStep16
  have h1 := divStep8_sound k x d p acc hacc
  cases h : divStep8 k d p acc with
  | fail => trivial
  | done out => rw [h] at h1; exact h1
  | cont p1 acc1 =>
    rw [h] at h1
    have h2 := divStep8_sound k x d p1 acc1 h1.1
    dsimp only
    cases h' : divStep8 k d p1 acc1 with
    | fail => trivial
    | done out => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩
    | cont p2 acc2 => rw [h'] at h2; exact ⟨h2.1, h2.2.trans h1.2⟩

theorem divRevStrict16_sound (k : Nat) (x : Nat → ℝ) (d : Int) (p out : Poly)
    (h : divRevStrict16 k d p = some out) :
    safePoly k out = true ∧ (d : ℝ) * polyEval k x out = polyEval k x p := by
  have haux : ∀ n p acc, safePoly k acc = true → divRevStrict16Aux k d n p acc = some out →
      safePoly k out = true ∧
        (d : ℝ) * polyEval k x out = polyEval k x p + (d : ℝ) * polyEval k x acc := by
    intro n
    induction n with
    | zero => intro _ _ _ h0; cases h0
    | succ n ih =>
      intro p acc hacc hstep
      unfold divRevStrict16Aux at hstep
      have hs := divStep16_sound k x d p acc hacc
      cases h1 : divStep16 k d p acc with
      | fail => rw [h1] at hstep; cases hstep
      | done o =>
        rw [h1] at hstep hs
        simp only [Option.some.injEq] at hstep
        subst hstep; exact hs
      | cont p1 acc1 =>
        rw [h1] at hstep hs
        obtain ⟨hsout, hev⟩ := ih p1 acc1 hs.1 hstep
        exact ⟨hsout, hev.trans hs.2⟩
  obtain ⟨hs, hev⟩ := haux 120 p [] rfl h
  exact ⟨hs, by simpa [polyEval] using hev⟩

/-- 16-way combine `sf · (qf · f) + sg · (qg · g)` and divide by nonzero `d`. -/
def combDivPoly16 (k : Nat) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat) (d : Int)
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
        match combPolyRev16 sf qf sg qg f g with
        | none => none
        | some rev =>
          match intBeq d 1 with
          | true => normRevStrict16 k rev
          | false => divRevStrict16 k d rev

theorem combDivPoly16_sound (k : Nat) (x : Nat → ℝ) (sf : Int) (qf : Nat) (sg : Int) (qg : Nat)
    (d : Int) (f g out : Poly)
    (hf : safePoly k f = true) (hg : safePoly k g = true)
    (hf0 : polyEval k x f = 0) (hg0 : polyEval k x g = 0)
    (h : combDivPoly16 k sf qf sg qg d f g = some out) :
    safePoly k out = true ∧ polyEval k x out = 0 := by
  unfold combDivPoly16 at h
  cases hd0 : intIsZero d
  · rw [hd0] at h
    cases hqf : safeMon k qf
    · rw [hqf] at h; cases h
    · rw [hqf] at h
      cases hqg : safeMon k qg
      · rw [hqg] at h; cases h
      · rw [hqg] at h
        cases hrev : combPolyRev16 sf qf sg qg f g with
        | none => rw [hrev] at h; cases h
        | some rev =>
          rw [hrev] at h
          have hd_ne : (d : ℝ) ≠ 0 := by
            have hdi : d ≠ 0 := fun h0 => by subst h0; cases hd0
            exact_mod_cast hdi
          have hrev0 : polyEval k x rev = 0 := by
            rw [polyEval_combPolyRev16 k x sf qf sg qg f g rev hqf hqg hf hg hrev, hf0, hg0]
            ring
          cases hd1 : intBeq d 1
          · rw [hd1] at h
            obtain ⟨hs, hev⟩ := divRevStrict16_sound k x d rev out h
            rw [hrev0] at hev
            exact ⟨hs, (mul_eq_zero.mp hev).resolve_left hd_ne⟩
          · rw [hd1] at h
            obtain ⟨hs, hev⟩ := normRevStrict16_sound k x rev out h
            rw [hrev0] at hev
            exact ⟨hs, hev⟩
  · rw [hd0] at h; cases h

/-- Step result for 16-way `getCoeff` lookup. -/
inductive GetRes where
  | found (c : Int)
  | cont (p : Poly)

/-- Single step of `getCoeff16`. -/
def getCoeffStep1 (target : Nat) : Poly → GetRes
  | [] => .found 0
  | (m, c) :: rest =>
    match Nat.beq m target with
    | true => .found c
    | false =>
      match Nat.blt m target with
      | true => .cont rest
      | false => .found 0

/-- 2-step unrolling of `getCoeffStep1`. -/
def getCoeffStep2 (target : Nat) (p : Poly) : GetRes :=
  match getCoeffStep1 target p with | .cont p1 => getCoeffStep1 target p1 | r => r

/-- 4-step unrolling of `getCoeffStep1`. -/
def getCoeffStep4 (target : Nat) (p : Poly) : GetRes :=
  match getCoeffStep2 target p with | .cont p1 => getCoeffStep2 target p1 | r => r

/-- 8-step unrolling of `getCoeffStep1`. -/
def getCoeffStep8 (target : Nat) (p : Poly) : GetRes :=
  match getCoeffStep4 target p with | .cont p1 => getCoeffStep4 target p1 | r => r

/-- 16-step unrolling of `getCoeffStep1`. -/
def getCoeffStep16 (target : Nat) (p : Poly) : GetRes :=
  match getCoeffStep8 target p with | .cont p1 => getCoeffStep8 target p1 | r => r

/-- Fuel-bounded 16-way `getCoeff` returning `Option Int`. -/
def getCoeff16Aux (target : Nat) : Nat → Poly → Option Int
  | 0, _ => none
  | n + 1, p =>
    match getCoeffStep16 target p with
    | .found c => some c
    | .cont p1 => getCoeff16Aux target n p1

/-- 16-way exact `getCoeff` returning `some c` (up to `1920` terms). -/
def getCoeff16Opt (p : Poly) (target : Nat) : Option Int :=
  getCoeff16Aux target 120 p

/-- Total 16-way `getCoeff` (default `0`). -/
def getCoeff16 (p : Poly) (target : Nat) : Int :=
  (getCoeff16Opt p target).getD 0

private lemma getCoeffStep1_eq (target : Nat) (p : Poly) :
    match getCoeffStep1 target p with
    | .found c => getCoeff p target = c
    | .cont p1 => getCoeff p target = getCoeff p1 target := by
  cases p with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    cases h1 : Nat.beq m target
    · cases h2 : Nat.blt m target <;> simp [getCoeffStep1, getCoeff, h1, h2]
    · simp [getCoeffStep1, getCoeff, h1]

private lemma getCoeffStep2_eq (target : Nat) (p : Poly) :
    match getCoeffStep2 target p with
    | .found c => getCoeff p target = c
    | .cont p1 => getCoeff p target = getCoeff p1 target := by
  unfold getCoeffStep2
  have h1 := getCoeffStep1_eq target p
  cases h : getCoeffStep1 target p with
  | found c => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := getCoeffStep1_eq target p1
    dsimp only
    cases h' : getCoeffStep1 target p1 with
    | found c => rw [h'] at h2; exact h1.trans h2
    | cont p2 => rw [h'] at h2; exact h1.trans h2

private lemma getCoeffStep4_eq (target : Nat) (p : Poly) :
    match getCoeffStep4 target p with
    | .found c => getCoeff p target = c
    | .cont p1 => getCoeff p target = getCoeff p1 target := by
  unfold getCoeffStep4
  have h1 := getCoeffStep2_eq target p
  cases h : getCoeffStep2 target p with
  | found c => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := getCoeffStep2_eq target p1
    dsimp only
    cases h' : getCoeffStep2 target p1 with
    | found c => rw [h'] at h2; exact h1.trans h2
    | cont p2 => rw [h'] at h2; exact h1.trans h2

private lemma getCoeffStep8_eq (target : Nat) (p : Poly) :
    match getCoeffStep8 target p with
    | .found c => getCoeff p target = c
    | .cont p1 => getCoeff p target = getCoeff p1 target := by
  unfold getCoeffStep8
  have h1 := getCoeffStep4_eq target p
  cases h : getCoeffStep4 target p with
  | found c => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := getCoeffStep4_eq target p1
    dsimp only
    cases h' : getCoeffStep4 target p1 with
    | found c => rw [h'] at h2; exact h1.trans h2
    | cont p2 => rw [h'] at h2; exact h1.trans h2

private lemma getCoeffStep16_eq (target : Nat) (p : Poly) :
    match getCoeffStep16 target p with
    | .found c => getCoeff p target = c
    | .cont p1 => getCoeff p target = getCoeff p1 target := by
  unfold getCoeffStep16
  have h1 := getCoeffStep8_eq target p
  cases h : getCoeffStep8 target p with
  | found c => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := getCoeffStep8_eq target p1
    dsimp only
    cases h' : getCoeffStep8 target p1 with
    | found c => rw [h'] at h2; exact h1.trans h2
    | cont p2 => rw [h'] at h2; exact h1.trans h2

theorem getCoeff16Opt_eq (p : Poly) (target : Nat) (c : Int)
    (h : getCoeff16Opt p target = some c) : getCoeff p target = c := by
  have haux : ∀ n p, getCoeff16Aux target n p = some c → getCoeff p target = c := by
    intro n
    induction n with
    | zero => intro _ h0; cases h0
    | succ n ih =>
      intro p hstep
      unfold getCoeff16Aux at hstep
      have hs := getCoeffStep16_eq target p
      cases h1 : getCoeffStep16 target p with
      | found c' =>
        rw [h1] at hstep hs
        simp only [Option.some.injEq] at hstep
        subst hstep; exact hs
      | cont p1 =>
        rw [h1] at hstep hs
        exact hs.trans (ih p1 hstep)
  exact haux 120 p h

/-- Step result for 16-way unary boolean predicates on `Poly`. -/
inductive PolyPredRes where
  | fail
  | ok
  | cont (p : Poly)

/-- Generic 16-way predicate runner over a `Poly` (up to `1920` terms). -/
def polyAllStep1 (f : Nat × Int → Bool) : Poly → PolyPredRes
  | [] => .ok
  | h :: t => match f h with | true => .cont t | false => .fail

/-- 2-step unrolling of `polyAllStep1`. -/
def polyAllStep2 (f : Nat × Int → Bool) (p : Poly) : PolyPredRes :=
  match polyAllStep1 f p with | .cont p1 => polyAllStep1 f p1 | r => r

/-- 4-step unrolling of `polyAllStep1`. -/
def polyAllStep4 (f : Nat × Int → Bool) (p : Poly) : PolyPredRes :=
  match polyAllStep2 f p with | .cont p1 => polyAllStep2 f p1 | r => r

/-- 8-step unrolling of `polyAllStep1`. -/
def polyAllStep8 (f : Nat × Int → Bool) (p : Poly) : PolyPredRes :=
  match polyAllStep4 f p with | .cont p1 => polyAllStep4 f p1 | r => r

/-- 16-step unrolling of `polyAllStep1`. -/
def polyAllStep16 (f : Nat × Int → Bool) (p : Poly) : PolyPredRes :=
  match polyAllStep8 f p with | .cont p1 => polyAllStep8 f p1 | r => r

/-- Fuel-bounded 16-way `List.all` on `Poly`. -/
def polyAll16Aux (f : Nat × Int → Bool) : Nat → Poly → Bool
  | 0, _ => false
  | n + 1, p =>
    match polyAllStep16 f p with
    | .fail => false
    | .ok => true
    | .cont p1 => polyAll16Aux f n p1

/-- 16-way `List.all` on `Poly` (up to `1920` terms). -/
def polyAll16 (f : Nat × Int → Bool) (p : Poly) : Bool :=
  polyAll16Aux f 120 p

private lemma polyAllStep1_sound (f : Nat × Int → Bool) (p : Poly) :
    match polyAllStep1 f p with
    | .fail => True
    | .ok => p.all f = true
    | .cont p1 => p1.all f = true → p.all f = true := by
  cases p with
  | nil => rfl
  | cons h t =>
    unfold polyAllStep1
    dsimp only
    cases hf : f h
    · simp
    · dsimp only; intro ht; simp [hf, ht]

private lemma polyAllStep2_sound (f : Nat × Int → Bool) (p : Poly) :
    match polyAllStep2 f p with
    | .fail => True
    | .ok => p.all f = true
    | .cont p1 => p1.all f = true → p.all f = true := by
  unfold polyAllStep2
  have h1 := polyAllStep1_sound f p
  cases h : polyAllStep1 f p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := polyAllStep1_sound f p1
    dsimp only
    cases h' : polyAllStep1 f p1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 => rw [h'] at h2; exact fun hp2 => h1 (h2 hp2)

private lemma polyAllStep4_sound (f : Nat × Int → Bool) (p : Poly) :
    match polyAllStep4 f p with
    | .fail => True
    | .ok => p.all f = true
    | .cont p1 => p1.all f = true → p.all f = true := by
  unfold polyAllStep4
  have h1 := polyAllStep2_sound f p
  cases h : polyAllStep2 f p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := polyAllStep2_sound f p1
    dsimp only
    cases h' : polyAllStep2 f p1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 => rw [h'] at h2; exact fun hp2 => h1 (h2 hp2)

private lemma polyAllStep8_sound (f : Nat × Int → Bool) (p : Poly) :
    match polyAllStep8 f p with
    | .fail => True
    | .ok => p.all f = true
    | .cont p1 => p1.all f = true → p.all f = true := by
  unfold polyAllStep8
  have h1 := polyAllStep4_sound f p
  cases h : polyAllStep4 f p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := polyAllStep4_sound f p1
    dsimp only
    cases h' : polyAllStep4 f p1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 => rw [h'] at h2; exact fun hp2 => h1 (h2 hp2)

private lemma polyAllStep16_sound (f : Nat × Int → Bool) (p : Poly) :
    match polyAllStep16 f p with
    | .fail => True
    | .ok => p.all f = true
    | .cont p1 => p1.all f = true → p.all f = true := by
  unfold polyAllStep16
  have h1 := polyAllStep8_sound f p
  cases h : polyAllStep8 f p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 =>
    rw [h] at h1
    have h2 := polyAllStep8_sound f p1
    dsimp only
    cases h' : polyAllStep8 f p1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 => rw [h'] at h2; exact fun hp2 => h1 (h2 hp2)

theorem polyAll16_sound (f : Nat × Int → Bool) (p : Poly) (h : polyAll16 f p = true) :
    p.all f = true := by
  have haux : ∀ n p, polyAll16Aux f n p = true → p.all f = true := by
    intro n
    induction n with
    | zero => intro _ h0; cases h0
    | succ n ih =>
      intro p hstep
      unfold polyAll16Aux at hstep
      have hs := polyAllStep16_sound f p
      cases h1 : polyAllStep16 f p with
      | fail => rw [h1] at hstep; cases hstep
      | ok => rw [h1] at hs; exact hs
      | cont p1 => rw [h1] at hstep hs; exact hs (ih p1 hstep)
  exact haux 120 p h

/-- 16-way `safePoly` check. -/
def safePoly16 (k : Nat) (p : Poly) : Bool :=
  polyAll16 (fun (m, _) => safeMon k m) p

theorem safePoly16_sound (k : Nat) (p : Poly) (h : safePoly16 k p = true) :
    safePoly k p = true := by
  have hall := polyAll16_sound (fun (m, _) => safeMon k m) p h
  clear h
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [List.all_cons, Bool.and_eq_true] at hall
    simp [safePoly, hall.1, ih hall.2]

/-- Step result for 16-way `polyBeq`. -/
inductive PolyBeqRes where
  | fail
  | ok
  | cont (p q : Poly)

/-- Single step of `polyBeq16`. -/
def polyBeqStep1 : Poly → Poly → PolyBeqRes
  | [], [] => .ok
  | (m1, c1) :: r1, (m2, c2) :: r2 =>
    match Nat.beq m1 m2 with
    | true =>
      match intBeq c1 c2 with
      | true => .cont r1 r2
      | false => .fail
    | false => .fail
  | _, _ => .fail

/-- 2-step unrolling of `polyBeqStep1`. -/
def polyBeqStep2 (p q : Poly) : PolyBeqRes :=
  match polyBeqStep1 p q with | .cont p1 q1 => polyBeqStep1 p1 q1 | r => r

/-- 4-step unrolling of `polyBeqStep1`. -/
def polyBeqStep4 (p q : Poly) : PolyBeqRes :=
  match polyBeqStep2 p q with | .cont p1 q1 => polyBeqStep2 p1 q1 | r => r

/-- 8-step unrolling of `polyBeqStep1`. -/
def polyBeqStep8 (p q : Poly) : PolyBeqRes :=
  match polyBeqStep4 p q with | .cont p1 q1 => polyBeqStep4 p1 q1 | r => r

/-- 16-step unrolling of `polyBeqStep1`. -/
def polyBeqStep16 (p q : Poly) : PolyBeqRes :=
  match polyBeqStep8 p q with | .cont p1 q1 => polyBeqStep8 p1 q1 | r => r

/-- Fuel-bounded 16-way `polyBeq`. -/
def polyBeq16Aux : Nat → Poly → Poly → Bool
  | 0, _, _ => false
  | n + 1, p, q =>
    match polyBeqStep16 p q with
    | .fail => false
    | .ok => true
    | .cont p1 q1 => polyBeq16Aux n p1 q1

/-- 16-way equality check on sparse polynomials (up to `1920` terms). -/
def polyBeq16 (p q : Poly) : Bool := polyBeq16Aux 120 p q

private lemma polyBeqStep1_sound (p q : Poly) :
    match polyBeqStep1 p q with
    | .fail => True
    | .ok => p = q
    | .cont p1 q1 => p1 = q1 → p = q := by
  cases p with
  | nil => cases q <;> simp [polyBeqStep1]
  | cons h1 r1 =>
    rcases h1 with ⟨m1, c1⟩
    cases q with
    | nil => simp [polyBeqStep1]
    | cons h2 r2 =>
      rcases h2 with ⟨m2, c2⟩
      unfold polyBeqStep1
      dsimp only
      cases hm : Nat.beq m1 m2
      · simp
      · dsimp only
        cases hc : intBeq c1 c2
        · simp
        · dsimp only; intro hr
          have hm' : m1 = m2 := (natBeq_iff m1 m2).mp hm
          have hc' : c1 = c2 := (intBeq_eq_true_iff c1 c2).mp hc
          subst hm'; subst hc'; subst hr; rfl

private lemma polyBeqStep2_sound (p q : Poly) :
    match polyBeqStep2 p q with
    | .fail => True
    | .ok => p = q
    | .cont p1 q1 => p1 = q1 → p = q := by
  unfold polyBeqStep2
  have h1 := polyBeqStep1_sound p q
  cases h : polyBeqStep1 p q with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 q1 =>
    rw [h] at h1
    have h2 := polyBeqStep1_sound p1 q1
    dsimp only
    cases h' : polyBeqStep1 p1 q1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 q2 => rw [h'] at h2; exact fun heq => h1 (h2 heq)

private lemma polyBeqStep4_sound (p q : Poly) :
    match polyBeqStep4 p q with
    | .fail => True
    | .ok => p = q
    | .cont p1 q1 => p1 = q1 → p = q := by
  unfold polyBeqStep4
  have h1 := polyBeqStep2_sound p q
  cases h : polyBeqStep2 p q with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 q1 =>
    rw [h] at h1
    have h2 := polyBeqStep2_sound p1 q1
    dsimp only
    cases h' : polyBeqStep2 p1 q1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 q2 => rw [h'] at h2; exact fun heq => h1 (h2 heq)

private lemma polyBeqStep8_sound (p q : Poly) :
    match polyBeqStep8 p q with
    | .fail => True
    | .ok => p = q
    | .cont p1 q1 => p1 = q1 → p = q := by
  unfold polyBeqStep8
  have h1 := polyBeqStep4_sound p q
  cases h : polyBeqStep4 p q with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 q1 =>
    rw [h] at h1
    have h2 := polyBeqStep4_sound p1 q1
    dsimp only
    cases h' : polyBeqStep4 p1 q1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 q2 => rw [h'] at h2; exact fun heq => h1 (h2 heq)

private lemma polyBeqStep16_sound (p q : Poly) :
    match polyBeqStep16 p q with
    | .fail => True
    | .ok => p = q
    | .cont p1 q1 => p1 = q1 → p = q := by
  unfold polyBeqStep16
  have h1 := polyBeqStep8_sound p q
  cases h : polyBeqStep8 p q with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont p1 q1 =>
    rw [h] at h1
    have h2 := polyBeqStep8_sound p1 q1
    dsimp only
    cases h' : polyBeqStep8 p1 q1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont p2 q2 => rw [h'] at h2; exact fun heq => h1 (h2 heq)

theorem polyBeq16_sound (p q : Poly) (h : polyBeq16 p q = true) : p = q := by
  have haux : ∀ n p q, polyBeq16Aux n p q = true → p = q := by
    intro n
    induction n with
    | zero => intro _ _ h0; cases h0
    | succ n ih =>
      intro p q hstep
      unfold polyBeq16Aux at hstep
      have hs := polyBeqStep16_sound p q
      cases h1 : polyBeqStep16 p q with
      | fail => rw [h1] at hstep; cases hstep
      | ok => rw [h1] at hs; exact hs
      | cont p1 q1 => rw [h1] at hstep hs; exact hs (ih p1 q1 hstep)
  exact haux 120 p q h

/-- Step result for 16-way strict ascending monomial check `polySorted16`. -/
inductive SortRes where
  | fail
  | ok
  | cont (prev : Nat) (p : Poly)

/-- Single step of `polySorted16`. -/
def polySortStep1 : Nat → Poly → SortRes
  | _, [] => .ok
  | prev, (m, _) :: rest =>
    match Nat.blt prev m with
    | true => .cont m rest
    | false => .fail

/-- 2-step unrolling of `polySortStep1`. -/
def polySortStep2 (prev : Nat) (p : Poly) : SortRes :=
  match polySortStep1 prev p with | .cont m1 r1 => polySortStep1 m1 r1 | r => r

/-- 4-step unrolling of `polySortStep1`. -/
def polySortStep4 (prev : Nat) (p : Poly) : SortRes :=
  match polySortStep2 prev p with | .cont m1 r1 => polySortStep2 m1 r1 | r => r

/-- 8-step unrolling of `polySortStep1`. -/
def polySortStep8 (prev : Nat) (p : Poly) : SortRes :=
  match polySortStep4 prev p with | .cont m1 r1 => polySortStep4 m1 r1 | r => r

/-- 16-step unrolling of `polySortStep1`. -/
def polySortStep16 (prev : Nat) (p : Poly) : SortRes :=
  match polySortStep8 prev p with | .cont m1 r1 => polySortStep8 m1 r1 | r => r

/-- Fuel-bounded 16-way `polySortedAux`. -/
def polySorted16Aux : Nat → Nat → Poly → Bool
  | 0, _, _ => false
  | n + 1, prev, p =>
    match polySortStep16 prev p with
    | .fail => false
    | .ok => true
    | .cont m1 r1 => polySorted16Aux n m1 r1

/-- 16-way strict ascending order check on `Poly`. -/
def polySorted16 : Poly → Bool
  | [] => true
  | (m, _) :: rest => polySorted16Aux 120 m rest

private lemma polySortStep1_sound (prev : Nat) (p : Poly) :
    match polySortStep1 prev p with
    | .fail => True
    | .ok => polySortedAux prev p = true
    | .cont m1 r1 => polySortedAux m1 r1 = true → polySortedAux prev p = true := by
  cases p with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    unfold polySortStep1
    dsimp only
    cases hlt : Nat.blt prev m
    · simp
    · dsimp only; intro ht; unfold polySortedAux; rw [hlt]; exact ht

private lemma polySortStep2_sound (prev : Nat) (p : Poly) :
    match polySortStep2 prev p with
    | .fail => True
    | .ok => polySortedAux prev p = true
    | .cont m1 r1 => polySortedAux m1 r1 = true → polySortedAux prev p = true := by
  unfold polySortStep2
  have h1 := polySortStep1_sound prev p
  cases h : polySortStep1 prev p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont m1 r1 =>
    rw [h] at h1
    have h2 := polySortStep1_sound m1 r1
    dsimp only
    cases h' : polySortStep1 m1 r1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont m2 r2 => rw [h'] at h2; exact fun hs => h1 (h2 hs)

private lemma polySortStep4_sound (prev : Nat) (p : Poly) :
    match polySortStep4 prev p with
    | .fail => True
    | .ok => polySortedAux prev p = true
    | .cont m1 r1 => polySortedAux m1 r1 = true → polySortedAux prev p = true := by
  unfold polySortStep4
  have h1 := polySortStep2_sound prev p
  cases h : polySortStep2 prev p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont m1 r1 =>
    rw [h] at h1
    have h2 := polySortStep2_sound m1 r1
    dsimp only
    cases h' : polySortStep2 m1 r1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont m2 r2 => rw [h'] at h2; exact fun hs => h1 (h2 hs)

private lemma polySortStep8_sound (prev : Nat) (p : Poly) :
    match polySortStep8 prev p with
    | .fail => True
    | .ok => polySortedAux prev p = true
    | .cont m1 r1 => polySortedAux m1 r1 = true → polySortedAux prev p = true := by
  unfold polySortStep8
  have h1 := polySortStep4_sound prev p
  cases h : polySortStep4 prev p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont m1 r1 =>
    rw [h] at h1
    have h2 := polySortStep4_sound m1 r1
    dsimp only
    cases h' : polySortStep4 m1 r1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont m2 r2 => rw [h'] at h2; exact fun hs => h1 (h2 hs)

private lemma polySortStep16_sound (prev : Nat) (p : Poly) :
    match polySortStep16 prev p with
    | .fail => True
    | .ok => polySortedAux prev p = true
    | .cont m1 r1 => polySortedAux m1 r1 = true → polySortedAux prev p = true := by
  unfold polySortStep16
  have h1 := polySortStep8_sound prev p
  cases h : polySortStep8 prev p with
  | fail => trivial
  | ok => rw [h] at h1; exact h1
  | cont m1 r1 =>
    rw [h] at h1
    have h2 := polySortStep8_sound m1 r1
    dsimp only
    cases h' : polySortStep8 m1 r1 with
    | fail => trivial
    | ok => rw [h'] at h2; exact h1 h2
    | cont m2 r2 => rw [h'] at h2; exact fun hs => h1 (h2 hs)

theorem polySorted16_sound (p : Poly) (h : polySorted16 p = true) : polySorted p = true := by
  have haux : ∀ n prev q, polySorted16Aux n prev q = true → polySortedAux prev q = true := by
    intro n
    induction n with
    | zero => intro _ _ h0; cases h0
    | succ n ih =>
      intro prev q hstep
      unfold polySorted16Aux at hstep
      have hs := polySortStep16_sound prev q
      cases h1 : polySortStep16 prev q with
      | fail => rw [h1] at hstep; cases hstep
      | ok => rw [h1] at hs; exact hs
      | cont m1 r1 => rw [h1] at hstep hs; exact hs (ih m1 r1 hstep)
  cases p with
  | nil => rfl
  | cons hd tl =>
    rcases hd with ⟨m, c⟩
    exact haux 120 m tl h

/-! ### Depth-10 `BMap` and 16-way `checkChunk16` -/

/-- Lookup index `idx < 2^10 = 1024` in `BMap`. -/
def bmapGet10 {α : Type} (bm : BMap α) (idx : Nat) : Option α := BMap.getAux 10 bm idx

/-- Set index `idx < 2^10 = 1024` in `BMap`. -/
def bmapSet10 {α : Type} (bm : BMap α) (idx : Nat) (x : α) : BMap α := BMap.setAux 10 bm idx x

/-- 16-way `applyRedTree` using depth-10 `BMap` and `combDivPoly16`. -/
def applyRedTree16 (k : Nat) (bm : BMap Entry) : Poly → RedTree → Option Poly
  | f, .nil => some f
  | f, .one bidx q tlm hd =>
    match bmapGet10 bm bidx with
    | none => none
    | some (gp, _, cg) =>
      let cf := getCoeff16 f tlm
      combDivPoly16 k cg 0 (Int.neg cf) q hd f gp
  | f, .seq l r =>
    match applyRedTree16 k bm f l with
    | none => none
    | some f1 => applyRedTree16 k bm f1 r

/-- 16-way `runOneStep` using depth-10 `BMap` and `combDivPoly16`. -/
def runOneStep16 (k : Nat) (bm : BMap Entry) : Step → Option (BMap Entry)
  | .spoly outIdx i j qi qj d0 nlm rs =>
    match bmapGet10 bm i, bmapGet10 bm j with
    | some (gi, _, ci), some (gj, _, cj) =>
      match combDivPoly16 k cj qi (Int.neg ci) qj d0 gi gj with
      | none => none
      | some f1 =>
        match applyRedTree16 k bm f1 rs with
        | none => none
        | some f2 =>
          let nlc := getCoeff16 f2 nlm
          match intIsZero nlc with
          | true => none
          | false => some (bmapSet10 bm outIdx (f2, nlm, nlc))
    | _, _ => none
  | .red outIdx src nlm rs =>
    match bmapGet10 bm src with
    | none => none
    | some (g0, _, _) =>
      match applyRedTree16 k bm g0 rs with
      | none => none
      | some f2 =>
        let nlc := getCoeff16 f2 nlm
        match intIsZero nlc with
        | true => none
        | false => some (bmapSet10 bm outIdx (f2, nlm, nlc))

/-- 16-way `runStepTree`. -/
def runStepTree16 (k : Nat) (bm : BMap Entry) : StepTree → Option (BMap Entry)
  | .nil => some bm
  | .one s => runOneStep16 k bm s
  | .seq l r =>
    match runStepTree16 k bm l with
    | none => none
    | some bm1 => runStepTree16 k bm1 r

/-- 16-way `loadEntries` into depth-10 `BMap`. -/
def loadEntries16 (k : Nat) : List (Nat × Poly × Nat) → BMap Entry → Option (BMap Entry)
  | [], acc => some acc
  | (idx, p, lm) :: rest, acc =>
    match safePoly16 k p with
    | false => none
    | true => loadEntries16 k rest (bmapSet10 acc idx (p, lm, getCoeff16 p lm))

/-- 16-way `checkOutputs` from depth-10 `BMap`. -/
def checkOutputs16 (bm : BMap Entry) : List (Nat × Poly) → Bool
  | [] => true
  | (idx, expected) :: rest =>
    match bmapGet10 bm idx with
    | some (p, _, _) =>
      match polyBeq16 p expected with
      | true => checkOutputs16 bm rest
      | false => false
    | none => false

/-- High-capacity (`≤ 1920` terms, `1024` basis slots) chunk verifier. -/
def checkChunk16 (k : Nat) (inputs : List (Nat × Poly × Nat)) (steps : StepTree)
    (outputs : List (Nat × Poly)) : Bool :=
  match loadEntries16 k inputs .empty with
  | none => false
  | some bm =>
    match runStepTree16 k bm steps with
    | none => false
    | some bm' => checkOutputs16 bm' outputs

theorem applyRedTree16_sound (k : Nat) (x : Nat → ℝ) (bm : BMap Entry) (f out : Poly) (rt : RedTree)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (hf : safePoly k f = true) (hf0 : polyEval k x f = 0)
    (h : applyRedTree16 k bm f rt = some out) :
    safePoly k out = true ∧ polyEval k x out = 0 := by
  induction rt generalizing f out with
  | nil =>
    simp only [applyRedTree16, Option.some.injEq] at h
    subst h; exact ⟨hf, hf0⟩
  | one bidx q tlm hd =>
    unfold applyRedTree16 at h
    cases hg : bmapGet10 bm bidx with
    | none => rw [hg] at h; cases h
    | some e =>
      rcases e with ⟨gp, gl, cg⟩
      rw [hg] at h
      obtain ⟨hgp_s, hgp_0⟩ := BMap.getAux_forall _ 10 bm bidx hbm hg
      exact combDivPoly16_sound k x cg 0 (Int.neg (getCoeff16 f tlm)) q hd f gp out
        hf hgp_s hf0 hgp_0 h
  | seq l r ihl ihr =>
    unfold applyRedTree16 at h
    cases hl : applyRedTree16 k bm f l with
    | none => rw [hl] at h; cases h
    | some f1 =>
      rw [hl] at h
      obtain ⟨hf1_s, hf1_0⟩ := ihl f f1 hf hf0 hl
      exact ihr f1 out hf1_s hf1_0 h

theorem runOneStep16_sound (k : Nat) (x : Nat → ℝ) (bm bm' : BMap Entry) (s : Step)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (h : runOneStep16 k bm s = some bm') :
    bm'.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
  cases s with
  | spoly outIdx i j qi qj d0 nlm rs =>
    unfold runOneStep16 at h; dsimp only at h
    cases hi : bmapGet10 bm i with
    | none => rw [hi] at h; cases h
    | some ei =>
      rcases ei with ⟨gi, lmi, ci⟩
      cases hj : bmapGet10 bm j with
      | none => rw [hi, hj] at h; cases h
      | some ej =>
        rcases ej with ⟨gj, lmj, cj⟩
        rw [hi, hj] at h; dsimp only at h
        cases hf1 : combDivPoly16 k cj qi (Int.neg ci) qj d0 gi gj with
        | none => rw [hf1] at h; cases h
        | some f1 =>
          rw [hf1] at h; dsimp only at h
          cases hf2 : applyRedTree16 k bm f1 rs with
          | none => rw [hf2] at h; cases h
          | some f2 =>
            rw [hf2] at h; dsimp only at h
            cases hz : intIsZero (getCoeff16 f2 nlm)
            · rw [hz] at h; cases h
              obtain ⟨hgi_s, hgi_0⟩ := BMap.getAux_forall _ 10 bm i hbm hi
              obtain ⟨hgj_s, hgj_0⟩ := BMap.getAux_forall _ 10 bm j hbm hj
              obtain ⟨hf1_s, hf1_0⟩ :=
                combDivPoly16_sound k x cj qi (Int.neg ci) qj d0 gi gj f1
                  hgi_s hgj_s hgi_0 hgj_0 hf1
              obtain ⟨hf2_s, hf2_0⟩ := applyRedTree16_sound k x bm f1 f2 rs hbm hf1_s hf1_0 hf2
              exact BMap.setAux_forall _ 10 bm outIdx _ hbm ⟨hf2_s, hf2_0⟩
            · rw [hz] at h; cases h
  | red outIdx src nlm rs =>
    unfold runOneStep16 at h; dsimp only at h
    cases hs : bmapGet10 bm src with
    | none => rw [hs] at h; cases h
    | some e0 =>
      rcases e0 with ⟨g0, lm0, c0⟩
      rw [hs] at h; dsimp only at h
      cases hf2 : applyRedTree16 k bm g0 rs with
      | none => rw [hf2] at h; cases h
      | some f2 =>
        rw [hf2] at h; dsimp only at h
        cases hz : intIsZero (getCoeff16 f2 nlm)
        · rw [hz] at h; cases h
          obtain ⟨hg0_s, hg0_0⟩ := BMap.getAux_forall _ 10 bm src hbm hs
          obtain ⟨hf2_s, hf2_0⟩ := applyRedTree16_sound k x bm g0 f2 rs hbm hg0_s hg0_0 hf2
          exact BMap.setAux_forall _ 10 bm outIdx _ hbm ⟨hf2_s, hf2_0⟩
        · rw [hz] at h; cases h

theorem runStepTree16_sound (k : Nat) (x : Nat → ℝ) (bm bm' : BMap Entry) (st : StepTree)
    (hbm : bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0))
    (h : runStepTree16 k bm st = some bm') :
    bm'.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
  induction st generalizing bm bm' with
  | nil => simp only [runStepTree16, Option.some.injEq] at h; subst h; exact hbm
  | one s => exact runOneStep16_sound k x bm bm' s hbm h
  | seq l r ihl ihr =>
    unfold runStepTree16 at h
    cases hl : runStepTree16 k bm l with
    | none => rw [hl] at h; cases h
    | some bm1 => rw [hl] at h; exact ihr bm1 bm' (ihl bm bm1 hbm hl) h

/-- **Master 16-Way Chunk Soundness:** pure-kernel ideal membership for polynomials up to
`1920` terms and `1024` basis indices. -/
theorem checkChunk16_sound (k : Nat) (x : Nat → ℝ)
    (inputs : List (Nat × Poly × Nat)) (steps : StepTree) (outputs : List (Nat × Poly))
    (hchk : checkChunk16 k inputs steps outputs = true)
    (hin : ∀ e ∈ inputs, polyEval k x e.2.1 = 0) :
    ∀ o ∈ outputs, polyEval k x o.2 = 0 := by
  have hload : ∀ ins acc bm,
      acc.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) →
      (∀ e ∈ ins, polyEval k x e.2.1 = 0) →
      loadEntries16 k ins acc = some bm →
      bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) := by
    intro ins
    induction ins with
    | nil =>
      intro acc bm hacc _ h
      simp only [loadEntries16, Option.some.injEq] at h; subst h; exact hacc
    | cons hd tl ih =>
      intro acc bm hacc hin' h
      rcases hd with ⟨idx, p, lm⟩
      unfold loadEntries16 at h
      cases hs : safePoly16 k p
      · rw [hs] at h; cases h
      · rw [hs] at h
        have hsp := safePoly16_sound k p hs
        have hp0 := hin' (idx, p, lm) (by simp)
        have htl : ∀ e ∈ tl, polyEval k x e.2.1 = 0 :=
          fun e he => hin' e (List.mem_cons_of_mem _ he)
        exact ih _ bm (BMap.setAux_forall _ 10 acc idx _ hacc ⟨hsp, hp0⟩) htl h
  have hout : ∀ bm outs,
      bm.Forall (fun e => safePoly k e.1 = true ∧ polyEval k x e.1 = 0) →
      checkOutputs16 bm outs = true → ∀ o ∈ outs, polyEval k x o.2 = 0 := by
    intro bm outs hbm ho
    induction outs with
    | nil => intro o hmem; cases hmem
    | cons hd tl ih =>
      rcases hd with ⟨idx, expected⟩
      unfold checkOutputs16 at ho
      cases hg : bmapGet10 bm idx with
      | none => rw [hg] at ho; cases ho
      | some e =>
        rcases e with ⟨p, lm, lc⟩
        rw [hg] at ho; dsimp only at ho
        cases hbeq : polyBeq16 p expected
        · rw [hbeq] at ho; cases ho
        · rw [hbeq] at ho
          have hpe := polyBeq16_sound p expected hbeq
          subst hpe
          intro o hmem
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact (BMap.getAux_forall _ 10 bm idx hbm hg).2
          · exact ih ho o hmem'
  unfold checkChunk16 at hchk
  cases hl : loadEntries16 k inputs .empty with
  | none => rw [hl] at hchk; cases hchk
  | some bm =>
    rw [hl] at hchk; dsimp only at hchk
    cases hr : runStepTree16 k bm steps with
    | none => rw [hr] at hchk; cases hchk
    | some bm' =>
      rw [hr] at hchk
      exact hout bm' outputs
        (runStepTree16_sound k x bm bm' steps (hload inputs .empty bm trivial hin hl) hr) hchk

/-! ## Section 2: Chunked (`C × B`) vectors, matrices, and append bridge lemmas -/

/-- Chunked vector: `C` blocks of `B` elements (`length = C * B`). -/
abbrev CVec (α : Type) := List (List α)

/-- Chunked matrix: `C` row-blocks of `B` rows, each row a `CVec Int`. -/
abbrev CMat := List (List (CVec Int))

/-- Flatten a chunked vector to a standard `List`. -/
def flatVec {α : Type} (v : CVec α) : List α := v.flatten

/-- Flatten a chunked matrix to row-major `List (List Int)`. -/
def flatMat (M : CMat) : List (List Int) := M.flatten.map flatVec

/-- Check that every block in `v` has exact length `B`. -/
def checkBlockLens {α : Type} (B : Nat) : List (List α) → Bool
  | [] => true
  | blk :: rest =>
    match Nat.beq blk.length B with
    | true => checkBlockLens B rest
    | false => false

/-- Check `v` has `C` blocks, each of length `B`. -/
def checkCVecShape {α : Type} (C B : Nat) (v : CVec α) : Bool :=
  Nat.beq v.length C && checkBlockLens B v

/-- Check a row-block has `B` rows, each of shape `C × B`. -/
def checkRowBlockShape (C B : Nat) (blk : List (CVec Int)) : Bool :=
  Nat.beq blk.length B && blk.all (checkCVecShape C B)

/-- Check `M` is a `(C * B) × (C * B)` chunked matrix. -/
def checkCMatShape (C B : Nat) (M : CMat) : Bool :=
  Nat.beq M.length C && M.all (checkRowBlockShape C B)

theorem flatVec_length_of_blocks {α : Type} (B : Nat) (v : CVec α)
    (h : checkBlockLens B v = true) : (flatVec v).length = v.length * B := by
  induction v with
  | nil => simp [flatVec]
  | cons blk rest ih =>
    unfold checkBlockLens at h
    cases hl : Nat.beq blk.length B
    · rw [hl] at h; cases h
    · rw [hl] at h
      have hbl : blk.length = B := (natBeq_iff _ _).mp hl
      simp only [flatVec, List.flatten_cons, List.length_append, List.length_cons, hbl]
      have := ih h
      simp only [flatVec] at this
      rw [this]; ring

theorem checkCVecShape_length {α : Type} (C B : Nat) (v : CVec α)
    (h : checkCVecShape C B v = true) : (flatVec v).length = C * B := by
  unfold checkCVecShape at h
  simp only [Bool.and_eq_true] at h
  rw [flatVec_length_of_blocks B v h.2, (natBeq_iff _ _).mp h.1]

theorem checkRowLens_append (n : Nat) (r1 r2 : List (List Int)) :
    checkRowLens n (r1 ++ r2) = (checkRowLens n r1 && checkRowLens n r2) := by
  induction r1 with
  | nil => simp [checkRowLens]
  | cons r rs ih =>
    simp only [List.cons_append, checkRowLens]
    cases Nat.beq r.length n
    · rfl
    · exact ih

theorem checkCMatShape_sound (C B : Nat) (M : CMat) (h : checkCMatShape C B M = true) :
    (flatMat M).length = C * B ∧ checkRowLens (C * B) (flatMat M) = true := by
  unfold checkCMatShape at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨hMlen, hMall⟩
  have hMlen' : M.length = C := (natBeq_iff _ _).mp hMlen
  have hgen : ∀ (Ms : CMat), Ms.all (checkRowBlockShape C B) = true →
      (flatMat Ms).length = Ms.length * B ∧ checkRowLens (C * B) (flatMat Ms) = true := by
    intro Ms hMs
    induction Ms with
    | nil => simp [flatMat, checkRowLens]
    | cons blk rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hMs
      rcases hMs with ⟨hblk, hrest⟩
      unfold checkRowBlockShape at hblk
      simp only [Bool.and_eq_true] at hblk
      rcases hblk with ⟨hblen, hball⟩
      have hblen' : blk.length = B := (natBeq_iff _ _).mp hblen
      obtain ⟨hr_len, hr_rl⟩ := ih hrest
      have hblk_rl : checkRowLens (C * B) (blk.map flatVec) = true := by
        clear hblen hblen'
        induction blk with
        | nil => rfl
        | cons r rs ihr =>
          simp only [List.all_cons, Bool.and_eq_true] at hball
          simp only [List.map_cons, checkRowLens]
          have hrl : (flatVec r).length = C * B := checkCVecShape_length C B r hball.1
          rw [(natBeq_iff _ _).mpr hrl]
          exact ihr hball.2
      simp only [flatMat, List.flatten_cons, List.map_append, List.length_append, List.length_map,
        hblen', checkRowLens_append, hblk_rl, Bool.true_and]
      simp only [flatMat, List.length_map] at hr_len hr_rl
      exact ⟨by rw [hr_len]; simp; ring, hr_rl⟩
  obtain ⟨hlen, hrl⟩ := hgen M hMall
  rw [hMlen'] at hlen
  exact ⟨hlen, hrl⟩

/-- Chunked integer dot product (`O(C + B)` stack depth). -/
def dotCVec : CVec Int → CVec Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | b1 :: r1, b2 :: r2, acc => dotCVec r1 r2 (Int.add acc (dotList b1 b2 0))

theorem dotList_add_acc (xs ys : List Int) (a b : Int) :
    dotList xs ys (Int.add a b) = Int.add a (dotList xs ys b) := by
  induction xs generalizing ys b with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [dotList, int_add_eq]
      rw [show a + b + Int.mul x y = a + (b + Int.mul x y) by omega]
      simpa only [int_add_eq] using ih ys (Int.add b (Int.mul x y))

theorem dotList_append (a1 a2 b1 b2 : List Int) (acc : Int) (h : a1.length = b1.length) :
    dotList (a1 ++ a2) (b1 ++ b2) acc = dotList a2 b2 (dotList a1 b1 acc) := by
  induction a1 generalizing b1 acc with
  | nil =>
    cases b1 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, dotList]
      exact ih ys _ h

theorem dotCVec_eq (B : Nat) (xs ys : CVec Int) (acc : Int)
    (hx : checkBlockLens B xs = true) (hy : checkBlockLens B ys = true)
    (hlen : xs.length = ys.length) :
    dotCVec xs ys acc = dotList (flatVec xs) (flatVec ys) acc := by
  induction xs generalizing ys acc with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases ys with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold checkBlockLens at hx hy
      cases h1 : Nat.beq b1.length B
      · rw [h1] at hx; cases hx
      · rw [h1] at hx
        cases h2 : Nat.beq b2.length B
        · rw [h2] at hy; cases hy
        · rw [h2] at hy
          have hbl : b1.length = b2.length :=
            ((natBeq_iff _ _).mp h1).trans ((natBeq_iff _ _).mp h2).symm
          have hacc : Int.add acc (dotList b1 b2 0) = dotList b1 b2 acc := by
            rw [← dotList_add_acc b1 b2 acc 0, int_add_eq, Int.add_zero]
          simp only [dotCVec, flatVec, List.flatten_cons, hacc]
          rw [dotList_append b1 r1.flatten b2 r2.flatten acc hbl]
          exact ih r2 (dotList b1 b2 acc) hx hy hlen

/-- Check one block of columns of `rowA · colsB = rowC`. -/
def checkRowMulBlkC (rowA : CVec Int) : List (CVec Int) → List Int → Bool
  | [], [] => true
  | colB :: colsB, c :: cs =>
    match intBeq (dotCVec rowA colB 0) c with
    | true => checkRowMulBlkC rowA colsB cs
    | false => false
  | _, _ => false

/-- Check all column-blocks of `rowA · colsB = rowC`. -/
def checkRowMulC (rowA : CVec Int) : CMat → CVec Int → Bool
  | [], [] => true
  | cb :: cbs, rb :: rbs =>
    match checkRowMulBlkC rowA cb rb with
    | true => checkRowMulC rowA cbs rbs
    | false => false
  | _, _ => false

/-- Check one row-block (`B` rows) of `rowsA · colsB = rowsC`. -/
def checkBlockMulC (colsB : CMat) : List (CVec Int) → List (CVec Int) → Bool
  | [], [] => true
  | rA :: rAs, rC :: rCs =>
    match checkRowMulC rA colsB rC with
    | true => checkBlockMulC colsB rAs rCs
    | false => false
  | _, _ => false

theorem checkRowMul_append (rowA : List Int) (c1 c2 : List (List Int)) (r1 r2 : List Int)
    (h : c1.length = r1.length) :
    checkRowMul rowA (c1 ++ c2) (r1 ++ r2) =
      (checkRowMul rowA c1 r1 && checkRowMul rowA c2 r2) := by
  induction c1 generalizing r1 with
  | nil =>
    cases r1 with
    | nil => simp [checkRowMul]
    | cons _ _ => simp at h
  | cons col cs ih =>
    cases r1 with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, checkRowMul]
      cases intBeq (dotList rowA col 0) v
      · rfl
      · exact ih vs h

theorem checkRowsMul_append (colsB rA1 rA2 rC1 rC2 : List (List Int))
    (h : rA1.length = rC1.length) :
    checkRowsMul colsB (rA1 ++ rA2) (rC1 ++ rC2) =
      (checkRowsMul colsB rA1 rC1 && checkRowsMul colsB rA2 rC2) := by
  induction rA1 generalizing rC1 with
  | nil =>
    cases rC1 with
    | nil => simp [checkRowsMul]
    | cons _ _ => simp at h
  | cons a as ih =>
    cases rC1 with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, checkRowsMul]
      cases checkRowMul a colsB c
      · rfl
      · exact ih cs h

theorem checkRowMulC_sound (C B : Nat) (rowA : CVec Int) (colsB : CMat) (rowC : CVec Int)
    (hA : checkCVecShape C B rowA = true) (hB : checkCMatShape C B colsB = true)
    (hC : checkCVecShape C B rowC = true) (hchk : checkRowMulC rowA colsB rowC = true) :
    checkRowMul (flatVec rowA) (flatMat colsB) (flatVec rowC) = true := by
  unfold checkCVecShape at hA hC
  simp only [Bool.and_eq_true] at hA hC
  unfold checkCMatShape at hB
  simp only [Bool.and_eq_true] at hB
  have hblk : ∀ (cb : List (CVec Int)) (rb : List Int),
      cb.all (checkCVecShape C B) = true →
      checkRowMulBlkC rowA cb rb = true →
      checkRowMul (flatVec rowA) (cb.map flatVec) rb = true := by
    intro cb rb hcb hrun
    induction cb generalizing rb with
    | nil => cases rb with | nil => rfl | cons _ _ => cases hrun
    | cons col cs ih =>
      cases rb with
      | nil => cases hrun
      | cons v vs =>
        simp only [List.all_cons, Bool.and_eq_true] at hcb
        unfold checkRowMulBlkC at hrun
        have hcs := hcb.1
        unfold checkCVecShape at hcs
        simp only [Bool.and_eq_true] at hcs
        have hlen_eq : rowA.length = col.length :=
          ((natBeq_iff _ _).mp hA.1).trans ((natBeq_iff _ _).mp hcs.1).symm
        have hdot := dotCVec_eq B rowA col 0 hA.2 hcs.2 hlen_eq
        rw [hdot] at hrun
        simp only [List.map_cons, checkRowMul]
        cases hd : intBeq (dotList (flatVec rowA) (flatVec col) 0) v
        · rw [hd] at hrun; cases hrun
        · rw [hd] at hrun; exact ih vs hcb.2 hrun
  have hgen : ∀ (cbs : CMat) (rbs : CVec Int),
      cbs.all (checkRowBlockShape C B) = true → checkBlockLens B rbs = true →
      checkRowMulC rowA cbs rbs = true →
      checkRowMul (flatVec rowA) (flatMat cbs) (flatVec rbs) = true := by
    intro cbs rbs hcbs hrbs hrun
    induction cbs generalizing rbs with
    | nil => cases rbs with | nil => rfl | cons _ _ => cases hrun
    | cons cb cbs' ih =>
      cases rbs with
      | nil => cases hrun
      | cons rb rbs' =>
        simp only [List.all_cons, Bool.and_eq_true] at hcbs
        unfold checkRowBlockShape at hcbs
        simp only [Bool.and_eq_true] at hcbs
        unfold checkBlockLens at hrbs
        cases hrb : Nat.beq rb.length B
        · rw [hrb] at hrbs; cases hrbs
        · rw [hrb] at hrbs
          unfold checkRowMulC at hrun
          cases hb1 : checkRowMulBlkC rowA cb rb
          · rw [hb1] at hrun; cases hrun
          · rw [hb1] at hrun
            have hlen_eq : (cb.map flatVec).length = rb.length := by
              simp only [List.length_map]
              exact ((natBeq_iff _ _).mp hcbs.1.1).trans ((natBeq_iff _ _).mp hrb).symm
            have hfm : flatMat (cb :: cbs') = cb.map flatVec ++ flatMat cbs' := by
              simp [flatMat]
            have hfv : flatVec (rb :: rbs') = rb ++ flatVec rbs' := rfl
            rw [hfm, hfv]
            rw [checkRowMul_append _ _ _ _ _ hlen_eq, hblk cb rb hcbs.1.2 hb1, Bool.true_and]
            exact ih rbs' hcbs.2 hrbs hrun
  exact hgen colsB rowC hB.2 hC.2 hchk

theorem checkBlockMulC_sound (C B : Nat) (colsB : CMat) (blkA blkC : List (CVec Int))
    (hB : checkCMatShape C B colsB = true)
    (hA : checkRowBlockShape C B blkA = true) (hC : checkRowBlockShape C B blkC = true)
    (hchk : checkBlockMulC colsB blkA blkC = true) :
    checkRowsMul (flatMat colsB) (blkA.map flatVec) (blkC.map flatVec) = true := by
  unfold checkRowBlockShape at hA hC
  simp only [Bool.and_eq_true] at hA hC
  have hgen : ∀ (as cs : List (CVec Int)),
      as.all (checkCVecShape C B) = true → cs.all (checkCVecShape C B) = true →
      checkBlockMulC colsB as cs = true →
      checkRowsMul (flatMat colsB) (as.map flatVec) (cs.map flatVec) = true := by
    intro as cs has hcs hrun
    induction as generalizing cs with
    | nil => cases cs with | nil => rfl | cons _ _ => cases hrun
    | cons rA rAs ih =>
      cases cs with
      | nil => cases hrun
      | cons rC rCs =>
        simp only [List.all_cons, Bool.and_eq_true] at has hcs
        unfold checkBlockMulC at hrun
        cases hr : checkRowMulC rA colsB rC
        · rw [hr] at hrun; cases hrun
        · rw [hr] at hrun
          simp only [List.map_cons, checkRowsMul,
            checkRowMulC_sound C B rA colsB rC has.1 hB hcs.1 hr]
          exact ih rCs has.2 hcs.2 hrun
  exact hgen blkA blkC hA.2 hC.2 hchk

/-- Combine block-level `checkBlockMulC` proofs into full `checkRowsMul` on `flatMat`. -/
theorem checkRowsMul_of_blocks (C B : Nat) (colsB rowsA rowsC : CMat)
    (hB : checkCMatShape C B colsB = true)
    (hA : checkCMatShape C B rowsA = true) (hC : checkCMatShape C B rowsC = true)
    (hblks : ∀ rb : Fin C,
      checkBlockMulC colsB (rowsA.getD rb.val []) (rowsC.getD rb.val []) = true) :
    checkRowsMul (flatMat colsB) (flatMat rowsA) (flatMat rowsC) = true := by
  unfold checkCMatShape at hA hC
  simp only [Bool.and_eq_true] at hA hC
  have hlenA : rowsA.length = C := (natBeq_iff _ _).mp hA.1
  have hlenC : rowsC.length = C := (natBeq_iff _ _).mp hC.1
  have hgen : ∀ (m : Nat) (As Cs : CMat),
      As.length = m → Cs.length = m →
      As.all (checkRowBlockShape C B) = true → Cs.all (checkRowBlockShape C B) = true →
      (∀ rb : Fin m, checkBlockMulC colsB (As.getD rb.val []) (Cs.getD rb.val []) = true) →
      checkRowsMul (flatMat colsB) (flatMat As) (flatMat Cs) = true := by
    intro m
    induction m with
    | zero =>
      intro As Cs hAs hCs _ _ _
      cases As with
      | nil => cases Cs with | nil => rfl | cons _ _ => simp at hCs
      | cons _ _ => simp at hAs
    | succ m ih =>
      intro As Cs hAs hCs hAall hCall hb
      cases As with
      | nil => simp at hAs
      | cons bA As' =>
        cases Cs with
        | nil => simp at hCs
        | cons bC Cs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hAs hCs
          simp only [List.all_cons, Bool.and_eq_true] at hAall hCall
          have hb0 := hb ⟨0, Nat.zero_lt_succ m⟩
          simp only [List.getD_cons_zero] at hb0
          have h1 := checkBlockMulC_sound C B colsB bA bC hB hAall.1 hCall.1 hb0
          have h2 := ih As' Cs' hAs hCs hAall.2 hCall.2 (fun rb => by
            have := hb rb.succ; simpa using this)
          have hblen : (bA.map flatVec).length = (bC.map flatVec).length := by
            unfold checkRowBlockShape at hAall hCall
            simp only [Bool.and_eq_true] at hAall hCall
            simp only [List.length_map]
            exact ((natBeq_iff _ _).mp hAall.1.1).trans ((natBeq_iff _ _).mp hCall.1.1).symm
          have hfmA : flatMat (bA :: As') = bA.map flatVec ++ flatMat As' := by simp [flatMat]
          have hfmC : flatMat (bC :: Cs') = bC.map flatVec ++ flatMat Cs' := by simp [flatMat]
          rw [hfmA, hfmC]
          rw [checkRowsMul_append _ _ _ _ _ hblen, h1, Bool.true_and]
          exact h2
  exact hgen C rowsA rowsC hlenA hlenC hA.2 hC.2 hblks

/-! ### Block-wise transpose check (`22 × 22` blocks via `checkTransposeAux`) -/

/-- Check one `B × B` block `(rb, cb)` of `cols = rowsᵀ`. -/
def checkTransSubBlk (rb cb : Nat) (rowBlk colBlk : List (CVec Int)) : Bool :=
  let subR := rowBlk.map (fun r => r.getD cb [])
  let subC := colBlk.map (fun c => c.getD rb [])
  checkTransposeAux subC 0 subR

/-- Check all column-blocks `cb` against one row-block `rb`. -/
def checkTransRowBlk (rb : Nat) (rowBlk : List (CVec Int)) : Nat → CMat → Bool
  | _, [] => true
  | cb, colBlk :: rest =>
    match checkTransSubBlk rb cb rowBlk colBlk with
    | true => checkTransRowBlk rb rowBlk (Nat.add cb 1) rest
    | false => false

/-- Check `cols` is the exact transpose of `rows` across all `C × C` blocks. -/
def checkTransposeCAux (cols : CMat) : Nat → CMat → Bool
  | _, [] => true
  | rb, rowBlk :: rest =>
    match checkTransRowBlk rb rowBlk 0 cols with
    | true => checkTransposeCAux cols (Nat.add rb 1) rest
    | false => false

/-- Top-level `Bool` transpose check for chunked matrices (`O(C + B)` stack depth). -/
def checkTransposeC (cols rows : CMat) : Bool := checkTransposeCAux cols 0 rows

theorem flatVec_getD {α : Type} (B : Nat) (v : CVec α) (d : α)
    (h : checkBlockLens B v = true) (i : Nat) (hi : i < v.length * B) :
    (flatVec v).getD i d = (v.getD (i / B) []).getD (i % B) d := by
  have hB : 0 < B := by
    by_contra h0; have : B = 0 := by omega
    subst this; simp at hi
  induction v generalizing i with
  | nil => simp at hi
  | cons blk rest ih =>
    unfold checkBlockLens at h
    cases hl : Nat.beq blk.length B
    · rw [hl] at h; cases h
    · rw [hl] at h
      have hbl : blk.length = B := (natBeq_iff _ _).mp hl
      simp only [flatVec, List.flatten_cons]
      by_cases hlt : i < B
      · have hd0 : i / B = 0 := Nat.div_eq_of_lt hlt
        have hm0 : i % B = i := Nat.mod_eq_of_lt hlt
        rw [hd0, hm0, List.getD_cons_zero]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < blk.length)]
      · have hge : B ≤ i := by omega
        have hi' : i - B < rest.length * B := by
          simp only [List.length_cons] at hi
          have hmul : (rest.length + 1) * B = rest.length * B + B := by ring
          omega
        have hdiv : i / B = (i - B) / B + 1 := by
          conv_lhs => rw [show i = (i - B) + B by omega]
          rw [Nat.add_div_right _ hB]
        have hmod : i % B = (i - B) % B := by
          conv_lhs => rw [show i = (i - B) + B by omega]
          rw [Nat.add_mod_right]
        rw [hdiv, hmod, List.getD_cons_succ]
        have happ : (blk ++ rest.flatten).getD i d = rest.flatten.getD (i - B) d := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega : blk.length ≤ i), hbl]
        rw [happ]
        exact ih h (i - B) hi'

theorem flatMat_getD (C B : Nat) (M : CMat) (hM : checkCMatShape C B M = true)
    (i : Nat) (hi : i < C * B) :
    (flatMat M).getD i [] = flatVec ((M.getD (i / B) []).getD (i % B) []) := by
  unfold checkCMatShape at hM
  simp only [Bool.and_eq_true] at hM
  have hMlen : M.length = C := (natBeq_iff _ _).mp hM.1
  have hblks : checkBlockLens B M = true := by
    have hgen : ∀ Ms : CMat, Ms.all (checkRowBlockShape C B) = true →
        checkBlockLens B Ms = true := by
      intro Ms hMs
      induction Ms with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hMs
        unfold checkRowBlockShape at hMs
        simp only [Bool.and_eq_true] at hMs
        simp only [checkBlockLens, hMs.1.1]
        exact ih hMs.2
    exact hgen M hM.2
  have hi' : i < M.flatten.length := by
    have hfl := flatVec_length_of_blocks B M hblks
    simp only [flatVec] at hfl
    rw [hMlen] at hfl; omega
  have hget : (flatMat M).getD i [] = flatVec (M.flatten.getD i []) := by
    unfold flatMat
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some]
  rw [hget]
  congr 1
  exact flatVec_getD B M [] hblks i (by rw [hMlen]; exact hi)

theorem checkTransposeAux_of_eq (cols rows : List (List Int)) (off : Nat)
    (hlen : ∀ r ∈ rows, r.length = cols.length)
    (heq : ∀ i, i < rows.length → ∀ j, j < cols.length →
      (cols.getD j []).getD (off + i) 0 = (rows.getD i []).getD j 0) :
    checkTransposeAux cols off rows = true := by
  have hrow : ∀ (idx : Nat) (r : List Int) (cs : List (List Int)),
      r.length = cs.length →
      (∀ j, j < cs.length → (cs.getD j []).getD idx 0 = r.getD j 0) →
      checkRowTranspose idx r cs = true := by
    intro idx r cs hrl hre
    induction cs generalizing r with
    | nil =>
      cases r with
      | nil => rfl
      | cons _ _ => simp at hrl
    | cons c cs' ih =>
      cases r with
      | nil => simp at hrl
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hrl
        unfold checkRowTranspose
        dsimp only
        have h0 := hre 0 (Nat.zero_lt_succ _)
        simp only [List.getD_cons_zero] at h0
        rw [(intBeq_eq_true_iff _ _).mpr h0]
        exact ih xs hrl fun j hj => by
          have := hre (j + 1) (Nat.succ_lt_succ hj)
          simpa using this
  induction rows generalizing off with
  | nil => rfl
  | cons r rs ih =>
    unfold checkTransposeAux
    have hr0 : r.length = cols.length := hlen r (by simp)
    have hrt : checkRowTranspose off r cols = true := hrow off r cols hr0 fun j hj => by
      have := heq 0 (Nat.zero_lt_succ _) j hj
      simpa using this
    rw [hrt]
    exact ih (Nat.add off 1) (fun r' hr' => hlen r' (List.mem_cons_of_mem _ hr'))
      fun i hi j hj => by
      have := heq (i + 1) (Nat.succ_lt_succ hi) j hj
      have hidx : Nat.add off 1 + i = off + (i + 1) := by rw [nat_add_eq]; omega
      rw [hidx]; simpa using this

theorem checkTransposeC_sound (C B : Nat) (cols rows : CMat)
    (hC : checkCMatShape C B cols = true) (hR : checkCMatShape C B rows = true)
    (hchk : checkTransposeC cols rows = true) :
    checkTransposeAux (flatMat cols) 0 (flatMat rows) = true := by
  obtain ⟨hClen, hCrl⟩ := checkCMatShape_sound C B cols hC
  obtain ⟨hRlen, hRrl⟩ := checkCMatShape_sound C B rows hR
  have hextract_sub : ∀ rb cb, rb < C → cb < C →
      checkTransSubBlk rb cb (rows.getD rb []) (cols.getD cb []) = true := by
    have hRlen' : rows.length = C := by
      unfold checkCMatShape at hR; exact (natBeq_iff _ _).mp (Bool.and_eq_true _ _ |>.mp hR).1
    have hClen' : cols.length = C := by
      unfold checkCMatShape at hC; exact (natBeq_iff _ _).mp (Bool.and_eq_true _ _ |>.mp hC).1
    have h1 : ∀ off (rs : CMat), checkTransposeCAux cols off rs = true →
        ∀ k, k < rs.length → checkTransRowBlk (off + k) (rs.getD k []) 0 cols = true := by
      intro off rs hrun k hk
      induction rs generalizing off k with
      | nil => simp at hk
      | cons rb rs' ih =>
        unfold checkTransposeCAux at hrun
        cases hrb : checkTransRowBlk off rb 0 cols
        · rw [hrb] at hrun; cases hrun
        · rw [hrb] at hrun
          cases k with
          | zero => simpa using hrb
          | succ k' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
            have := ih (Nat.add off 1) hrun k' hk
            have heq : Nat.add off 1 + k' = off + (k' + 1) := by rw [nat_add_eq]; omega
            rw [heq] at this; simpa using this
    have h2 : ∀ rb rowBlk off (cs : CMat), checkTransRowBlk rb rowBlk off cs = true →
        ∀ k, k < cs.length → checkTransSubBlk rb (off + k) rowBlk (cs.getD k []) = true := by
      intro rb rowBlk off cs hrun k hk
      induction cs generalizing off k with
      | nil => simp at hk
      | cons cb cs' ih =>
        unfold checkTransRowBlk at hrun
        cases hcb : checkTransSubBlk rb off rowBlk cb
        · rw [hcb] at hrun; cases hrun
        · rw [hcb] at hrun
          cases k with
          | zero => simpa using hcb
          | succ k' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
            have := ih (Nat.add off 1) hrun k' hk
            have heq : Nat.add off 1 + k' = off + (k' + 1) := by rw [nat_add_eq]; omega
            rw [heq] at this; simpa using this
    intro rb cb hrb hcb
    have htr := h1 0 rows hchk rb (by omega)
    simp only [Nat.zero_add] at htr
    simpa using h2 rb (rows.getD rb []) 0 cols htr cb (by omega)
  have hrow_shape : ∀ (M : CMat), checkCMatShape C B M = true →
      ∀ rb, rb < C → (M.getD rb []).length = B ∧
        ∀ ii, ii < B → checkCVecShape C B ((M.getD rb []).getD ii []) = true := by
    intro M hM rb hrb
    unfold checkCMatShape at hM
    simp only [Bool.and_eq_true] at hM
    have hMlen : M.length = C := (natBeq_iff _ _).mp hM.1
    have hgetM : M.getD rb [] = M[rb]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, (by omega : rb < M.length)]
    have hblk := List.all_eq_true.mp hM.2 (M[rb]'(by omega)) (List.getElem_mem _)
    rw [← hgetM] at hblk
    unfold checkRowBlockShape at hblk
    simp only [Bool.and_eq_true] at hblk
    have hblen : (M.getD rb []).length = B := (natBeq_iff _ _).mp hblk.1
    refine ⟨hblen, fun ii hii => ?_⟩
    have hii' : ii < (M.getD rb []).length := by omega
    have hgetI : (M.getD rb []).getD ii [] = (M.getD rb [])[ii]'hii' :=
      getD_eq_getElem' (M.getD rb []) ii [] hii'
    rw [hgetI]
    exact List.all_eq_true.mp hblk.2 _ (List.getElem_mem _)
  apply checkTransposeAux_of_eq (flatMat cols) (flatMat rows) 0
  · intro r hr
    rw [List.mem_iff_getElem] at hr
    rcases hr with ⟨i, hi, rfl⟩
    have hget : (flatMat rows).getD i [] = (flatMat rows)[i] := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [← hget, checkRowLens_getD (C * B) (flatMat rows) hRrl i hi, hClen]
  · intro i hi j hj
    have hB : 0 < B := by
      by_contra h0; have : B = 0 := by omega
      subst this; simp [hRlen] at hi
    rw [hRlen] at hi; rw [hClen] at hj
    have hrb : i / B < C := Nat.div_lt_of_lt_mul (by nlinarith)
    have hcb : j / B < C := Nat.div_lt_of_lt_mul (by nlinarith)
    have hii : i % B < B := Nat.mod_lt i hB
    have hjj : j % B < B := Nat.mod_lt j hB
    have hsub := hextract_sub (i / B) (j / B) hrb hcb
    unfold checkTransSubBlk at hsub
    obtain ⟨hRblen, hRvec⟩ := hrow_shape rows hR (i / B) hrb
    obtain ⟨hCblen, hCvec⟩ := hrow_shape cols hC (j / B) hcb
    have hiiR : i % B < (rows.getD (i / B) []).length := by omega
    have hjjC : j % B < (cols.getD (j / B) []).length := by omega
    have hts := checkTransposeAux_sound
      ((cols.getD (j / B) []).map (fun c => c.getD (i / B) []))
      ((rows.getD (i / B) []).map (fun r => r.getD (j / B) []))
      0 hsub (i % B) (by rw [List.length_map]; exact hiiR) (j % B)
      (by rw [List.length_map]; exact hjjC)
    simp only [Nat.zero_add] at hts
    have hCget : (((cols.getD (j / B) []).map (fun c => c.getD (i / B) [])).getD (j % B) []) =
        ((cols.getD (j / B) []).getD (j % B) []).getD (i / B) [] :=
      map_getD' (fun c => c.getD (i / B) []) (cols.getD (j / B) []) (j % B) [] [] hjjC
    have hRget : (((rows.getD (i / B) []).map (fun r => r.getD (j / B) [])).getD (i % B) []) =
        ((rows.getD (i / B) []).getD (i % B) []).getD (j / B) [] :=
      map_getD' (fun r => r.getD (j / B) []) (rows.getD (i / B) []) (i % B) [] [] hiiR
    rw [hCget, hRget] at hts
    rw [Nat.zero_add, flatMat_getD C B cols hC j hj, flatMat_getD C B rows hR i hi]
    have hCv := hCvec (j % B) hjj
    have hRv := hRvec (i % B) hii
    unfold checkCVecShape at hCv hRv
    simp only [Bool.and_eq_true] at hCv hRv
    have hCl : ((cols.getD (j / B) []).getD (j % B) []).length = C := (natBeq_iff _ _).mp hCv.1
    have hRl : ((rows.getD (i / B) []).getD (i % B) []).length = C := (natBeq_iff _ _).mp hRv.1
    rw [flatVec_getD B _ 0 hCv.2 i (by rw [hCl]; exact hi),
      flatVec_getD B _ 0 hRv.2 j (by rw [hRl]; exact hj)]
    exact hts

/-! ### Block-wise `applyJRight`, diagonal dominance, and Lyapunov `Q_hat` checks -/

/-- Chunked `applyJRight` (distributes across blocks when `B` is even). -/
def applyJRightC (v : CVec Int) : CVec Int := v.map applyJRight

/-- Build chunked `Uᵀ · J` rows from chunked `U` columns. -/
def buildUJRowsC (uCols : CMat) : CMat := uCols.map (fun blk => blk.map applyJRightC)

theorem applyJRight_append (l1 l2 : List Int) (heven : l1.length % 2 = 0) :
    applyJRight (l1 ++ l2) = applyJRight l1 ++ applyJRight l2 := by
  induction h : l1.length / 2 generalizing l1 with
  | zero =>
    cases l1 with
    | nil => rfl
    | cons _ tl =>
      cases tl with
      | nil => simp at heven
      | cons _ _ => simp at h
  | succ k ih =>
    cases l1 with
    | nil => simp at h
    | cons x rest =>
      cases rest with
      | nil => simp at h
      | cons y tl =>
        simp only [List.cons_append, applyJRight]
        have htl_ev : tl.length % 2 = 0 := by simp at heven; omega
        have htl_div : tl.length / 2 = k := by simp at h; omega
        rw [ih tl htl_ev htl_div]

theorem flatVec_applyJRightC (B : Nat) (hBeven : B % 2 = 0) (v : CVec Int)
    (h : checkBlockLens B v = true) :
    flatVec (applyJRightC v) = applyJRight (flatVec v) := by
  induction v with
  | nil => rfl
  | cons blk rest ih =>
    unfold checkBlockLens at h
    cases hl : Nat.beq blk.length B
    · rw [hl] at h; cases h
    · rw [hl] at h
      have hbl : blk.length = B := (natBeq_iff _ _).mp hl
      change applyJRight blk ++ flatVec (applyJRightC rest) = applyJRight (blk ++ flatVec rest)
      rw [applyJRight_append blk (flatVec rest) (by omega), ih h]

theorem checkCMatShape_buildUJRowsC (C B : Nat) (uCols : CMat)
    (h : checkCMatShape C B uCols = true) :
    checkCMatShape C B (buildUJRowsC uCols) = true := by
  unfold checkCMatShape at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨by simpa [buildUJRowsC] using h.1, ?_⟩
  rw [List.all_eq_true]
  intro blk hblk
  simp only [buildUJRowsC, List.mem_map] at hblk
  rcases hblk with ⟨orig, horig, rfl⟩
  have ho := List.all_eq_true.mp h.2 orig horig
  unfold checkRowBlockShape at ho ⊢
  simp only [Bool.and_eq_true] at ho ⊢
  refine ⟨by simpa using ho.1, ?_⟩
  rw [List.all_eq_true]
  intro v hv
  simp only [List.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩
  have huo := List.all_eq_true.mp ho.2 u hu
  unfold checkCVecShape at huo ⊢
  simp only [Bool.and_eq_true] at huo ⊢
  refine ⟨by simpa [applyJRightC] using huo.1, ?_⟩
  have hgen : ∀ vs : CVec Int, checkBlockLens B vs = true →
      checkBlockLens B (applyJRightC vs) = true := by
    intro vs hvs
    induction vs with
    | nil => rfl
    | cons b bs ih =>
      unfold checkBlockLens at hvs
      cases hl : Nat.beq b.length B
      · rw [hl] at hvs; cases hvs
      · rw [hl] at hvs
        simp only [applyJRightC, List.map_cons, checkBlockLens, applyJRight_length, hl]
        exact ih hvs
  exact hgen u huo.2

theorem flatMat_buildUJRowsC (C B : Nat) (hBeven : B % 2 = 0) (uCols : CMat)
    (h : checkCMatShape C B uCols = true) :
    flatMat (buildUJRowsC uCols) = buildUJRows (flatMat uCols) := by
  unfold checkCMatShape at h
  simp only [Bool.and_eq_true] at h
  have hgen : ∀ Ms : CMat, Ms.all (checkRowBlockShape C B) = true →
      flatMat (buildUJRowsC Ms) = buildUJRows (flatMat Ms) := by
    intro Ms hMs
    induction Ms with
    | nil => rfl
    | cons blk rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hMs
      unfold checkRowBlockShape at hMs
      simp only [Bool.and_eq_true] at hMs
      have hblk_eq : (blk.map applyJRightC).map flatVec =
          (blk.map flatVec).map applyJRight := by
        have hba : blk.all (checkCVecShape C B) = true := hMs.1.2
        clear hMs ih
        induction blk with
        | nil => rfl
        | cons v vs ihv =>
          simp only [List.all_cons, Bool.and_eq_true] at hba
          have hv : checkBlockLens B v = true := (Bool.and_eq_true _ _ |>.mp hba.1).2
          simp only [List.map_cons, flatVec_applyJRightC B hBeven v hv]
          congr 1
          exact ihv hba.2
      simp only [buildUJRowsC, buildUJRows, flatMat, List.map_cons, List.flatten_cons,
        List.map_append]
      rw [hblk_eq]
      congr 1
      exact ih hMs.2
  exact hgen uCols h.2

/-- Chunked `ℓ₁` sum (`O(C + B)` stack depth). -/
def l1CVec : CVec Int → Int → Int
  | [], acc => acc
  | b :: rest, acc => l1CVec rest (Int.add acc (l1List b 0))

/-- Chunked masked `ℓ₁` sum (`O(C + B)` stack depth). -/
def l1MaskedCVec : CVec Bool → CVec Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | m :: ms, b :: bs, acc => l1MaskedCVec ms bs (Int.add acc (l1Masked m b 0))

theorem l1List_add_acc (xs : List Int) (a b : Int) :
    l1List xs (Int.add a b) = Int.add a (l1List xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [l1List, int_add_eq]
    rw [show a + b + Int.ofNat x.natAbs = a + (b + Int.ofNat x.natAbs) by omega]
    simpa only [int_add_eq] using ih (Int.add b (Int.ofNat x.natAbs))

theorem l1List_append (a1 a2 : List Int) (acc : Int) :
    l1List (a1 ++ a2) acc = l1List a2 (l1List a1 acc) := by
  induction a1 generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, l1List]; exact ih _

theorem l1CVec_eq (v : CVec Int) (acc : Int) : l1CVec v acc = l1List (flatVec v) acc := by
  induction v generalizing acc with
  | nil => rfl
  | cons b rest ih =>
    have hacc : Int.add acc (l1List b 0) = l1List b acc := by
      rw [← l1List_add_acc b acc 0, int_add_eq, Int.add_zero]
    simp only [l1CVec, flatVec, List.flatten_cons, l1List_append, hacc]
    exact ih (l1List b acc)

theorem l1Masked_add_acc (ms : List Bool) (xs : List Int) (a b : Int) :
    l1Masked ms xs (Int.add a b) = Int.add a (l1Masked ms xs b) := by
  induction ms generalizing xs b with
  | nil => rfl
  | cons m ms ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases m
      · simp only [l1Masked, int_add_eq]
        rw [show a + b + Int.ofNat x.natAbs = a + (b + Int.ofNat x.natAbs) by omega]
        simpa only [int_add_eq] using ih xs (Int.add b (Int.ofNat x.natAbs))
      · simp only [l1Masked]; exact ih xs b

theorem l1Masked_append (m1 m2 : List Bool) (a1 a2 : List Int) (acc : Int)
    (h : m1.length = a1.length) :
    l1Masked (m1 ++ m2) (a1 ++ a2) acc = l1Masked m2 a2 (l1Masked m1 a1 acc) := by
  induction m1 generalizing a1 acc with
  | nil => cases a1 with | nil => rfl | cons _ _ => simp at h
  | cons m ms ih =>
    cases a1 with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases m <;> simp only [List.cons_append, l1Masked] <;> exact ih xs _ h

theorem l1MaskedCVec_eq (B : Nat) (ms : CVec Bool) (xs : CVec Int) (acc : Int)
    (hm : checkBlockLens B ms = true) (hx : checkBlockLens B xs = true)
    (hlen : ms.length = xs.length) :
    l1MaskedCVec ms xs acc = l1Masked (flatVec ms) (flatVec xs) acc := by
  induction ms generalizing xs acc with
  | nil => cases xs with | nil => rfl | cons _ _ => simp at hlen
  | cons m1 mr ih =>
    cases xs with
    | nil => simp at hlen
    | cons x1 xr =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold checkBlockLens at hm hx
      cases h1 : Nat.beq m1.length B
      · rw [h1] at hm; cases hm
      · rw [h1] at hm
        cases h2 : Nat.beq x1.length B
        · rw [h2] at hx; cases hx
        · rw [h2] at hx
          have hbl : m1.length = x1.length :=
            ((natBeq_iff _ _).mp h1).trans ((natBeq_iff _ _).mp h2).symm
          have hacc : Int.add acc (l1Masked m1 x1 0) = l1Masked m1 x1 acc := by
            rw [← l1Masked_add_acc m1 x1 acc 0, int_add_eq, Int.add_zero]
          simp only [l1MaskedCVec, flatVec, List.flatten_cons, hacc]
          rw [l1Masked_append m1 mr.flatten x1 xr.flatten acc hbl]
          exact ih xr (l1Masked m1 x1 acc) hm hx hlen

/-- Check strict diagonal dominance on row `(rb, i)` of a chunked matrix. -/
def checkDiagDomRowC (rb i : Nat) (row : CVec Int) : Bool :=
  let diagAbs := Int.ofNat ((row.getD rb []).getD i 0).natAbs
  let totAbs := l1CVec row 0
  decide (totAbs < Int.add diagAbs diagAbs)

/-- Check strict diagonal dominance on one row-block `rb`. -/
def checkDiagDomBlkC (rb : Nat) : Nat → List (CVec Int) → Bool
  | _, [] => true
  | i, r :: rs =>
    match checkDiagDomRowC rb i r with
    | true => checkDiagDomBlkC rb (Nat.add i 1) rs
    | false => false

/-- Check strict diagonal dominance on all blocks of a chunked matrix. -/
def checkDiagDomCAux : Nat → CMat → Bool
  | _, [] => true
  | rb, blk :: rest =>
    match checkDiagDomBlkC rb 0 blk with
    | true => checkDiagDomCAux (Nat.add rb 1) rest
    | false => false

/-- Top-level strict diagonal dominance checker for chunked matrices. -/
def checkDiagDomC (rows : CMat) : Bool := checkDiagDomCAux 0 rows

theorem checkDiagDomMat_append (off : Nat) (r1 r2 : List (List Int)) :
    checkDiagDomMat off (r1 ++ r2) =
      (checkDiagDomMat off r1 && checkDiagDomMat (off + r1.length) r2) := by
  induction r1 generalizing off with
  | nil => simp [checkDiagDomMat]
  | cons r rs ih =>
    simp only [List.cons_append, checkDiagDomMat, List.length_cons]
    cases checkDiagDomRow off r
    · rfl
    · have h1 := ih (Nat.add off 1)
      have heq : Nat.add off 1 + rs.length = off + (rs.length + 1) := by rw [nat_add_eq]; omega
      rw [heq] at h1; exact h1

theorem checkDiagDomC_sound (C B : Nat) (rows : CMat)
    (hR : checkCMatShape C B rows = true) (hchk : checkDiagDomC rows = true) :
    checkDiagDomMat 0 (flatMat rows) = true := by
  unfold checkCMatShape at hR
  simp only [Bool.and_eq_true] at hR
  have hblk : ∀ (rb i : Nat) (rs : List (CVec Int)),
      i + rs.length ≤ B → rs.all (checkCVecShape C B) = true →
      checkDiagDomBlkC rb i rs = true →
      rb < C →
      checkDiagDomMat (rb * B + i) (rs.map flatVec) = true := by
    intro rb i rs hle hall hrun hrb
    induction rs generalizing i with
    | nil => rfl
    | cons r rs' ih =>
      simp only [List.length_cons] at hle
      simp only [List.all_cons, Bool.and_eq_true] at hall
      unfold checkDiagDomBlkC at hrun
      cases hr : checkDiagDomRowC rb i r
      · rw [hr] at hrun; cases hrun
      · rw [hr] at hrun
        simp only [List.map_cons, checkDiagDomMat]
        have hrv := hall.1
        unfold checkCVecShape at hrv
        simp only [Bool.and_eq_true] at hrv
        have hrlen : r.length = C := (natBeq_iff _ _).mp hrv.1
        have hB : 0 < B := by omega
        have hiB : i < B := by omega
        have hidx : rb * B + i < r.length * B := by rw [hrlen]; nlinarith
        have hdiv : (rb * B + i) / B = rb := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hiB, Nat.zero_add]
        have hmod : (rb * B + i) % B = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiB]
        have hget := flatVec_getD B r 0 hrv.2 (rb * B + i) hidx
        rw [hdiv, hmod] at hget
        have hrow_eq : checkDiagDomRow (rb * B + i) (flatVec r) = true := by
          unfold checkDiagDomRow
          rw [hget, ← l1CVec_eq r 0]
          exact hr
        rw [hrow_eq]
        have hstep := ih (Nat.add i 1) (by rw [nat_add_eq]; omega) hall.2 hrun
        have heq : rb * B + Nat.add i 1 = Nat.add (rb * B + i) 1 := by
          rw [nat_add_eq, nat_add_eq]; omega
        rw [heq] at hstep; exact hstep
  have hgen : ∀ (rb : Nat) (Ms : CMat),
      rb + Ms.length = C → Ms.all (checkRowBlockShape C B) = true →
      checkDiagDomCAux rb Ms = true →
      checkDiagDomMat (rb * B) (flatMat Ms) = true := by
    intro rb Ms hsum hall hrun
    induction Ms generalizing rb with
    | nil => rfl
    | cons blk rest ih =>
      simp only [List.length_cons] at hsum
      simp only [List.all_cons, Bool.and_eq_true] at hall
      unfold checkDiagDomCAux at hrun
      cases hb : checkDiagDomBlkC rb 0 blk
      · rw [hb] at hrun; cases hrun
      · rw [hb] at hrun
        have hblks := hall.1
        unfold checkRowBlockShape at hblks
        simp only [Bool.and_eq_true] at hblks
        have hblen : blk.length = B := (natBeq_iff _ _).mp hblks.1
        have h1 := hblk rb 0 blk (by omega) hblks.2 hb (by omega)
        simp only [Nat.add_zero] at h1
        have h2 := ih (Nat.add rb 1) (by rw [nat_add_eq]; omega) hall.2 hrun
        simp only [flatMat, List.flatten_cons, List.map_append, checkDiagDomMat_append, h1,
          Bool.true_and, List.length_map, hblen]
        have heq : Nat.add rb 1 * B = rb * B + B := by rw [nat_add_eq]; ring
        rw [heq] at h2; exact h2
  have h0 := hgen 0 rows (by rw [Nat.zero_add]; exact (natBeq_iff _ _).mp hR.1) hR.2 hchk
  simpa using h0

/-- Chunked off-diagonal sum `∑_{b ≠ a} |rowT1[b] + colT1[b]|`. -/
def sumQRowAbsC (a B : Nat) : Nat → CVec Int → CVec Int → Int → Int
  | _, [], _, s => s
  | _, _, [], s => s
  | off, bx :: rxs, by_ :: rys, s =>
    sumQRowAbsC a B (Nat.add off B) rxs rys (Int.add s (sumQRowAbsGo a off bx by_ 0))

theorem sumQRowAbsGo_add_acc (a off : Nat) (xs ys : List Int) (s1 s2 : Int) :
    sumQRowAbsGo a off xs ys (Int.add s1 s2) = Int.add s1 (sumQRowAbsGo a off xs ys s2) := by
  induction xs generalizing off ys s2 with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [sumQRowAbsGo]
      cases Nat.beq off a
      · simp only [int_add_eq]
        rw [show s1 + s2 + Int.ofNat (x + y).natAbs =
            s1 + (s2 + Int.ofNat (x + y).natAbs) by omega]
        simpa only [int_add_eq] using
          ih (Nat.add off 1) ys (Int.add s2 (Int.ofNat (Int.add x y).natAbs))
      · exact ih (Nat.add off 1) ys s2

theorem sumQRowAbsGo_append (a off : Nat) (x1 x2 y1 y2 : List Int) (s : Int)
    (h : x1.length = y1.length) :
    sumQRowAbsGo a off (x1 ++ x2) (y1 ++ y2) s =
      sumQRowAbsGo a (off + x1.length) x2 y2 (sumQRowAbsGo a off x1 y1 s) := by
  induction x1 generalizing off y1 s with
  | nil => cases y1 with | nil => simp [sumQRowAbsGo] | cons _ _ => simp at h
  | cons x xs ih =>
    cases y1 with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, sumQRowAbsGo]
      have heq : Nat.add off 1 + xs.length = off + (xs.length + 1) := by rw [nat_add_eq]; omega
      cases Nat.beq off a
      · have := ih (Nat.add off 1) ys (Int.add s (Int.ofNat (Int.add x y).natAbs)) h
        rw [heq] at this; exact this
      · have := ih (Nat.add off 1) ys s h; rw [heq] at this; exact this

theorem sumQRowAbsC_eq (a B off : Nat) (xs ys : CVec Int) (s : Int)
    (hx : checkBlockLens B xs = true) (hy : checkBlockLens B ys = true)
    (hlen : xs.length = ys.length) :
    sumQRowAbsC a B off xs ys s = sumQRowAbsGo a off (flatVec xs) (flatVec ys) s := by
  induction xs generalizing off ys s with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons bx rxs ih =>
    cases ys with
    | nil => simp at hlen
    | cons by_ rys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      unfold checkBlockLens at hx hy
      cases h1 : Nat.beq bx.length B
      · rw [h1] at hx; cases hx
      · rw [h1] at hx
        cases h2 : Nat.beq by_.length B
        · rw [h2] at hy; cases hy
        · rw [h2] at hy
          have hb1 : bx.length = B := (natBeq_iff _ _).mp h1
          have hb2 : by_.length = B := (natBeq_iff _ _).mp h2
          have hacc : Int.add s (sumQRowAbsGo a off bx by_ 0) = sumQRowAbsGo a off bx by_ s := by
            rw [← sumQRowAbsGo_add_acc a off bx by_ s 0, int_add_eq, Int.add_zero]
          simp only [sumQRowAbsC, flatVec, List.flatten_cons, hacc]
          rw [sumQRowAbsGo_append a off bx rxs.flatten by_ rys.flatten s (hb1.trans hb2.symm), hb1]
          exact ih (Nat.add off B) rys _ hx hy hlen

/-- Check Lyapunov diagonal dominance on row `(rb, i)` (global index `rb * B + i`). -/
def checkLyapRowC (B : Nat) (sumRowUJW sumColV : Int) (rb i : Nat) (rT cT : CVec Int)
    (rL cL : Int) : Bool :=
  let a := Nat.add (Nat.mul rb B) i
  let qaa := Int.add ((rT.getD rb []).getD i 0) ((cT.getD rb []).getD i 0)
  let offAbs := sumQRowAbsC a B 0 rT cT 0
  let errSum := Int.add (Int.mul rL sumColV) (Int.mul sumRowUJW cL)
  decide (Int.add offAbs errSum < qaa)

/-- Check Lyapunov diagonal dominance on one row-block `rb`. -/
def checkLyapBlkC (B : Nat) (sumRowUJW sumColV : Int) (rb : Nat) :
    Nat → List (CVec Int) → List (CVec Int) → List Int → List Int → Bool
  | _, [], [], [], [] => true
  | i, rT :: rTs, cT :: cTs, rL :: rLs, cL :: cLs =>
    match checkLyapRowC B sumRowUJW sumColV rb i rT cT rL cL with
    | true => checkLyapBlkC B sumRowUJW sumColV rb (Nat.add i 1) rTs cTs rLs cLs
    | false => false
  | _, _, _, _, _ => false

/-- Check Lyapunov diagonal dominance across all row-blocks. -/
def checkLyapAllC (B : Nat) (sumRowUJW sumColV : Int) :
    Nat → CMat → CMat → CVec Int → CVec Int → Bool
  | _, [], [], [], [] => true
  | rb, rTb :: rTbs, cTb :: cTbs, rLb :: rLbs, cLb :: cLbs =>
    match checkLyapBlkC B sumRowUJW sumColV rb 0 rTb cTb rLb cLb with
    | true => checkLyapAllC B sumRowUJW sumColV (Nat.add rb 1) rTbs cTbs rLbs cLbs
    | false => false
  | _, _, _, _, _ => false

/-- Top-level `Bool` Lyapunov `Q_hat` checker for chunked matrices (`O(C + B)` stack depth). -/
def checkLyapunovQC (B : Nat) (exactMask : CVec Bool) (ujwRows vCols t1Rows t1Cols : CMat) : Bool :=
  let rL1s : CVec Int := ujwRows.map (fun blk => blk.map (fun r => l1MaskedCVec exactMask r 0))
  let cL1s : CVec Int := vCols.map (fun blk => blk.map (fun c => l1CVec c 0))
  let sumRowUJW := l1CVec rL1s 0
  let sumColV := l1CVec cL1s 0
  checkLyapAllC B sumRowUJW sumColV 0 t1Rows t1Cols rL1s cL1s

theorem checkLyapAll_append (sR sC : Int) (off : Nat)
    (rT1 rT2 cT1 cT2 : List (List Int)) (rL1 rL2 cL1 cL2 : List Int)
    (h1 : rT1.length = cT1.length) (h2 : rT1.length = rL1.length) (h3 : rT1.length = cL1.length) :
    checkLyapAll sR sC off (rT1 ++ rT2) (cT1 ++ cT2) (rL1 ++ rL2) (cL1 ++ cL2) =
      (checkLyapAll sR sC off rT1 cT1 rL1 cL1 &&
        checkLyapAll sR sC (off + rT1.length) rT2 cT2 rL2 cL2) := by
  induction rT1 generalizing off cT1 rL1 cL1 with
  | nil =>
    cases cT1 with | cons _ _ => simp at h1 | nil =>
    cases rL1 with | cons _ _ => simp at h2 | nil =>
    cases cL1 with | cons _ _ => simp at h3 | nil =>
    simp [checkLyapAll]
  | cons rT rTs ih =>
    cases cT1 with | nil => simp at h1 | cons cT cTs =>
    cases rL1 with | nil => simp at h2 | cons rL rLs =>
    cases cL1 with | nil => simp at h3 | cons cL cLs =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2 h3
    simp only [List.cons_append, checkLyapAll, List.length_cons]
    cases checkLyapRow sR sC off rT cT rL cL
    · rfl
    · have hsub := ih (Nat.add off 1) cTs rLs cLs h1 h2 h3
      have heq : Nat.add off 1 + rTs.length = off + (rTs.length + 1) := by rw [nat_add_eq]; omega
      rw [heq] at hsub; exact hsub

theorem checkLyapunovQC_sound (C B : Nat) (exactMask : CVec Bool)
    (ujwRows vCols t1Rows t1Cols : CMat)
    (hmask : checkCVecShape C B exactMask = true)
    (hU : checkCMatShape C B ujwRows = true) (hV : checkCMatShape C B vCols = true)
    (hTr : checkCMatShape C B t1Rows = true) (hTc : checkCMatShape C B t1Cols = true)
    (hchk : checkLyapunovQC B exactMask ujwRows vCols t1Rows t1Cols = true) :
    checkLyapunovQ (flatVec exactMask) (flatMat ujwRows) (flatMat vCols)
      (flatMat t1Rows) (flatMat t1Cols) = true := by
  unfold checkLyapunovQC at hchk
  set rL1sC : CVec Int := ujwRows.map (fun blk => blk.map (fun r => l1MaskedCVec exactMask r 0))
  set cL1sC : CVec Int := vCols.map (fun blk => blk.map (fun c => l1CVec c 0))
  set sRC := l1CVec rL1sC 0
  set sCC := l1CVec cL1sC 0
  have hm_shape := hmask
  unfold checkCVecShape at hm_shape
  simp only [Bool.and_eq_true] at hm_shape
  have hrL1_eq :
      flatVec rL1sC = (flatMat ujwRows).map (fun r => l1Masked (flatVec exactMask) r 0) := by
    unfold checkCMatShape at hU
    simp only [Bool.and_eq_true] at hU
    have hgen : ∀ Ms : CMat, Ms.all (checkRowBlockShape C B) = true →
        flatVec (Ms.map (fun blk => blk.map (fun r => l1MaskedCVec exactMask r 0))) =
          (flatMat Ms).map (fun r => l1Masked (flatVec exactMask) r 0) := by
      intro Ms hMs
      induction Ms with
      | nil => rfl
      | cons blk rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hMs
        unfold checkRowBlockShape at hMs
        simp only [Bool.and_eq_true] at hMs
        have hbe : blk.map (fun r => l1MaskedCVec exactMask r 0) =
            (blk.map flatVec).map (fun r => l1Masked (flatVec exactMask) r 0) := by
          have hba : blk.all (checkCVecShape C B) = true := hMs.1.2
          clear hMs ih
          induction blk with
          | nil => rfl
          | cons r rs ihr =>
            simp only [List.all_cons, Bool.and_eq_true] at hba
            have hrv := hba.1
            unfold checkCVecShape at hrv
            simp only [Bool.and_eq_true] at hrv
            have hlen : exactMask.length = r.length :=
              ((natBeq_iff _ _).mp hm_shape.1).trans ((natBeq_iff _ _).mp hrv.1).symm
            simp only [List.map_cons, l1MaskedCVec_eq B exactMask r 0 hm_shape.2 hrv.2 hlen]
            congr 1; exact ihr hba.2
        simp only [flatVec, flatMat, List.map_cons, List.flatten_cons, List.map_append]
        rw [hbe]; exact congrArg _ (ih hMs.2)
    exact hgen ujwRows hU.2
  have hcL1_eq : flatVec cL1sC = (flatMat vCols).map (fun c => l1List c 0) := by
    have hgen : ∀ Ms : CMat,
        flatVec (Ms.map (fun blk => blk.map (fun c => l1CVec c 0))) =
          (flatMat Ms).map (fun c => l1List c 0) := by
      intro Ms
      induction Ms with
      | nil => rfl
      | cons blk rest ih =>
        have hbe : blk.map (fun c => l1CVec c 0) = (blk.map flatVec).map (fun c => l1List c 0) := by
          induction blk with
          | nil => rfl
          | cons c cs ihc => simp only [List.map_cons, l1CVec_eq c 0, ihc]
        simp only [flatVec, flatMat, List.map_cons, List.flatten_cons, List.map_append]
        rw [hbe]; exact congrArg _ ih
    exact hgen vCols
  have hsR_eq :
      sRC = l1List ((flatMat ujwRows).map (fun r => l1Masked (flatVec exactMask) r 0)) 0 := by
    rw [show sRC = l1CVec rL1sC 0 from rfl, l1CVec_eq, hrL1_eq]
  have hsC_eq : sCC = l1List ((flatMat vCols).map (fun c => l1List c 0)) 0 := by
    rw [show sCC = l1CVec cL1sC 0 from rfl, l1CVec_eq, hcL1_eq]
  unfold checkLyapunovQ
  dsimp only
  rw [← hrL1_eq, ← hcL1_eq, ← l1CVec_eq rL1sC 0, ← l1CVec_eq cL1sC 0]
  change checkLyapAll sRC sCC 0 (flatMat t1Rows) (flatMat t1Cols)
    (flatVec rL1sC) (flatVec cL1sC) = true
  have hblk : ∀ (rb i : Nat) (rTs cTs : List (CVec Int)) (rLs cLs : List Int),
      i + rTs.length ≤ B → rb < C →
      rTs.all (checkCVecShape C B) = true → cTs.all (checkCVecShape C B) = true →
      checkLyapBlkC B sRC sCC rb i rTs cTs rLs cLs = true →
      checkLyapAll sRC sCC (rb * B + i) (rTs.map flatVec) (cTs.map flatVec) rLs cLs = true := by
    intro rb i rTs cTs rLs cLs hle hrb hrTa hcTa hrun
    induction rTs generalizing i cTs rLs cLs with
    | nil =>
      cases cTs with | cons _ _ => cases hrun | nil =>
      cases rLs with | cons _ _ => cases hrun | nil =>
      cases cLs with | cons _ _ => cases hrun | nil => rfl
    | cons rT rTs' ih =>
      cases cTs with | nil => cases hrun | cons cT cTs' =>
      cases rLs with | nil => cases hrun | cons rL rLs' =>
      cases cLs with | nil => cases hrun | cons cL cLs' =>
      simp only [List.length_cons] at hle
      simp only [List.all_cons, Bool.and_eq_true] at hrTa hcTa
      unfold checkLyapBlkC at hrun
      cases hrow : checkLyapRowC B sRC sCC rb i rT cT rL cL
      · rw [hrow] at hrun; cases hrun
      · rw [hrow] at hrun
        simp only [List.map_cons, checkLyapAll]
        have hrTv := hrTa.1; have hcTv := hcTa.1
        unfold checkCVecShape at hrTv hcTv
        simp only [Bool.and_eq_true] at hrTv hcTv
        have hB : 0 < B := by omega
        have hiB : i < B := by omega
        have hlenR : rT.length = C := (natBeq_iff _ _).mp hrTv.1
        have hlenC : cT.length = C := (natBeq_iff _ _).mp hcTv.1
        have hdiv : (rb * B + i) / B = rb := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hiB, Nat.zero_add]
        have hmod : (rb * B + i) % B = i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiB]
        have hgetR := flatVec_getD B rT 0 hrTv.2 (rb * B + i) (by rw [hlenR]; nlinarith)
        have hgetC := flatVec_getD B cT 0 hcTv.2 (rb * B + i) (by rw [hlenC]; nlinarith)
        rw [hdiv, hmod] at hgetR hgetC
        have hsum := sumQRowAbsC_eq (rb * B + i) B 0 rT cT 0 hrTv.2 hcTv.2 (hlenR.trans hlenC.symm)
        have hrow_flat :
            checkLyapRow sRC sCC (rb * B + i) (flatVec rT) (flatVec cT) rL cL = true := by
          unfold checkLyapRow
          rw [hgetR, hgetC, ← hsum]
          exact hrow
        rw [hrow_flat]
        have hnext := ih (Nat.add i 1) cTs' rLs' cLs' (by rw [nat_add_eq]; omega) hrTa.2 hcTa.2 hrun
        have heq : rb * B + Nat.add i 1 = Nat.add (rb * B + i) 1 := by
          rw [nat_add_eq, nat_add_eq]; omega
        rw [heq] at hnext; exact hnext
  have hgen : ∀ (rb : Nat) (rTbs cTbs : CMat) (rLbs cLbs : CVec Int),
      rb + rTbs.length = C →
      rTbs.all (checkRowBlockShape C B) = true → cTbs.all (checkRowBlockShape C B) = true →
      checkBlockLens B rLbs = true → checkBlockLens B cLbs = true →
      checkLyapAllC B sRC sCC rb rTbs cTbs rLbs cLbs = true →
      checkLyapAll sRC sCC (rb * B) (flatMat rTbs) (flatMat cTbs)
        (flatVec rLbs) (flatVec cLbs) = true := by
    intro rb rTbs cTbs rLbs cLbs hsum hrT hcT hrL hcL hrun
    induction rTbs generalizing rb cTbs rLbs cLbs with
    | nil =>
      cases cTbs with | cons _ _ => cases hrun | nil =>
      cases rLbs with | cons _ _ => cases hrun | nil =>
      cases cLbs with | cons _ _ => cases hrun | nil => rfl
    | cons rTb rTbs' ih =>
      cases cTbs with | nil => cases hrun | cons cTb cTbs' =>
      cases rLbs with | nil => cases hrun | cons rLb rLbs' =>
      cases cLbs with | nil => cases hrun | cons cLb cLbs' =>
      simp only [List.length_cons] at hsum
      simp only [List.all_cons, Bool.and_eq_true] at hrT hcT
      unfold checkBlockLens at hrL hcL
      cases hrL1 : Nat.beq rLb.length B
      · rw [hrL1] at hrL; cases hrL
      · rw [hrL1] at hrL
        cases hcL1 : Nat.beq cLb.length B
        · rw [hcL1] at hcL; cases hcL
        · rw [hcL1] at hcL
          unfold checkLyapAllC at hrun
          cases h1 : checkLyapBlkC B sRC sCC rb 0 rTb cTb rLb cLb
          · rw [h1] at hrun; cases hrun
          · rw [h1] at hrun
            have hrT1 := hrT.1; have hcT1 := hcT.1
            unfold checkRowBlockShape at hrT1 hcT1
            simp only [Bool.and_eq_true] at hrT1 hcT1
            have hlenR : rTb.length = B := (natBeq_iff _ _).mp hrT1.1
            have hlenC : cTb.length = B := (natBeq_iff _ _).mp hcT1.1
            have hlenRL : rLb.length = B := (natBeq_iff _ _).mp hrL1
            have hlenCL : cLb.length = B := (natBeq_iff _ _).mp hcL1
            have hstep1 := hblk rb 0 rTb cTb rLb cLb (by omega) (by omega) hrT1.2 hcT1.2 h1
            simp only [Nat.add_zero] at hstep1
            have hstep2 := ih (Nat.add rb 1) cTbs' rLbs' cLbs' (by rw [nat_add_eq]; omega)
              hrT.2 hcT.2 hrL hcL hrun
            simp only [flatMat, flatVec, List.flatten_cons, List.map_append]
            rw [checkLyapAll_append sRC sCC (rb * B) _ _ _ _ _ _ _ _
              (by simp [hlenR, hlenC]) (by simp [hlenR, hlenRL]) (by simp [hlenR, hlenCL]),
              hstep1, Bool.true_and, List.length_map, hlenR]
            have heq : Nat.add rb 1 * B = rb * B + B := by rw [nat_add_eq]; ring
            rw [heq] at hstep2; exact hstep2
  have hmk_bl : ∀ (M : CMat) (f : CVec Int → Int),
      checkCMatShape C B M = true → checkBlockLens B (M.map (fun blk => blk.map f)) = true := by
    intro M f hM
    unfold checkCMatShape at hM
    simp only [Bool.and_eq_true] at hM
    have hgen : ∀ Ms : CMat, Ms.all (checkRowBlockShape C B) = true →
        checkBlockLens B (Ms.map (fun blk => blk.map f)) = true := by
      intro Ms hMs
      induction Ms with
      | nil => rfl
      | cons blk rest ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hMs
        unfold checkRowBlockShape at hMs
        simp only [Bool.and_eq_true] at hMs
        simp only [List.map_cons, checkBlockLens, List.length_map, hMs.1.1]
        exact ih hMs.2
    exact hgen M hM.2
  unfold checkCMatShape at hTr hTc
  simp only [Bool.and_eq_true] at hTr hTc
  have hres := hgen 0 t1Rows t1Cols rL1sC cL1sC
    (by rw [Nat.zero_add]; exact (natBeq_iff _ _).mp hTr.1)
    hTr.2 hTc.2 (hmk_bl ujwRows _ hU) (hmk_bl vCols _ hV) hchk
  simpa using hres

/-! ## Section 3: Chunked row-rounding, sorted standard monomials, and master theorem -/

/-- Check that a list of `Nat`s is strictly ascending above `prev` and `safeMon k`. -/
def checkStrictSafeList (k : Nat) : Nat → List Nat → Option Nat
  | prev, [] => some prev
  | prev, m :: rest =>
    match safeMon k m with
    | false => none
    | true =>
      match Nat.blt prev m with
      | true => checkStrictSafeList k m rest
      | false => none

/-- Check that a chunked `CVec Nat` is strictly ascending above `prev` and `safeMon k`. -/
def checkStrictSafeCVec (k : Nat) : Nat → CVec Nat → Bool
  | _, [] => true
  | prev, blk :: rest =>
    match checkStrictSafeList k prev blk with
    | none => false
    | some nxt => checkStrictSafeCVec k nxt rest

/-- Check `std` starts at `0`, is strictly ascending, and every entry satisfies `safeMon k`. -/
def checkStdMonsSortedC (k : Nat) : CVec Nat → Bool
  | (0 :: r0) :: rest =>
    match checkStrictSafeList k 0 r0 with
    | none => false
    | some nxt => checkStrictSafeCVec k nxt rest
  | _ => false

theorem checkStdMonsSortedC_sound (k : Nat) (std : CVec Nat)
    (h : checkStdMonsSortedC k std = true) :
    (flatVec std).getD 0 0 = 0 ∧ checkStdMons k (flatVec std) = true := by
  have hlist_gt : ∀ (prev : Nat) (l : List Nat) (nxt : Nat),
      checkStrictSafeList k prev l = some nxt →
      (∀ x ∈ l, prev < x ∧ x ≤ nxt) ∧ checkStdMons k l = true := by
    intro prev l
    induction l generalizing prev with
    | nil =>
      intro nxt h0
      simp only [checkStrictSafeList, Option.some.injEq] at h0
      exact ⟨(fun _ hx => by cases hx), rfl⟩
    | cons m rest ih =>
      intro nxt h0
      unfold checkStrictSafeList at h0
      cases hs : safeMon k m
      · rw [hs] at h0; cases h0
      · rw [hs] at h0
        cases hlt : Nat.blt prev m
        · rw [hlt] at h0; cases h0
        · rw [hlt] at h0
          have hpm : prev < m := Nat.blt_eq.mp hlt
          obtain ⟨hall, hnd⟩ := ih m nxt h0
          have hm_le : m ≤ nxt := by
            cases rest with
            | nil =>
              simp only [checkStrictSafeList, Option.some.injEq] at h0; omega
            | cons m2 r2 =>
              have := hall m2 (by simp); omega
          have hno : rest.any (fun s => Nat.beq s m) = false := by
            rw [Bool.eq_false_iff]; intro hany
            rw [List.any_eq_true] at hany
            rcases hany with ⟨s, hs_mem, hsm⟩
            have heq : s = m := (natBeq_iff s m).mp hsm
            have := (hall s hs_mem).1; omega
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨hpm, hm_le⟩
            · have := hall x hx'; exact ⟨by omega, this.2⟩
          · unfold checkStdMons; rw [hs, hno]; exact hnd
  have hjoin : ∀ (l1 l2 : List Nat),
      checkStdMons k l1 = true → checkStdMons k l2 = true →
      (∀ a ∈ l1, ∀ b ∈ l2, a ≠ b) → checkStdMons k (l1 ++ l2) = true := by
    intro l1 l2 h1 h2 hdisj
    induction l1 with
    | nil => exact h2
    | cons a as ih =>
      unfold checkStdMons at h1
      cases hs : safeMon k a
      · rw [hs] at h1; cases h1
      · rw [hs] at h1
        cases hd : as.any (fun s => Nat.beq s a)
        · rw [hd] at h1
          have hd2 : l2.any (fun s => Nat.beq s a) = false := by
            rw [Bool.eq_false_iff]; intro hany
            rw [List.any_eq_true] at hany
            rcases hany with ⟨b, hb, hba⟩
            exact hdisj a (by simp) b hb ((natBeq_iff b a).mp hba).symm
          simp only [List.cons_append, checkStdMons, hs, List.any_append, hd, hd2, Bool.or_self]
          exact ih h1 (fun x hx b hb => hdisj x (List.mem_cons_of_mem _ hx) b hb)
        · rw [hd] at h1; cases h1
  have hcvec : ∀ (prev : Nat) (bs : CVec Nat),
      checkStrictSafeCVec k prev bs = true →
      (∀ x ∈ flatVec bs, prev < x) ∧ checkStdMons k (flatVec bs) = true := by
    intro prev bs
    induction bs generalizing prev with
    | nil => intro _; exact ⟨(fun _ hx => by cases hx), rfl⟩
    | cons blk rest ih =>
      intro hrun
      unfold checkStrictSafeCVec at hrun
      cases h1 : checkStrictSafeList k prev blk with
      | none => rw [h1] at hrun; cases hrun
      | some nxt =>
        rw [h1] at hrun
        obtain ⟨hblk_bnd, hblk_nd⟩ := hlist_gt prev blk nxt h1
        obtain ⟨hr_gt, hr_nd⟩ := ih nxt hrun
        refine ⟨fun x hx => ?_, ?_⟩
        · simp only [flatVec, List.flatten_cons, List.mem_append] at hx
          rcases hx with hx1 | hx2
          · exact (hblk_bnd x hx1).1
          · have hprev_le : prev ≤ nxt := by
              cases blk with
              | nil => simp only [checkStrictSafeList, Option.some.injEq] at h1; omega
              | cons m _ => have := hblk_bnd m (by simp); omega
            have := hr_gt x hx2; omega
        · simp only [flatVec, List.flatten_cons]
          exact hjoin blk (flatVec rest) hblk_nd hr_nd fun a ha b hb => by
            have := (hblk_bnd a ha).2; have := hr_gt b hb; omega
  cases std with
  | nil => cases h
  | cons b0 rest =>
    cases b0 with
    | nil => cases h
    | cons m0 r0 =>
      cases m0 with
      | succ _ => cases h
      | zero =>
        simp only [checkStdMonsSortedC] at h
        cases h0 : checkStrictSafeList k 0 r0 with
        | none => rw [h0] at h; cases h
        | some nxt =>
          rw [h0] at h
          obtain ⟨hr0_bnd, hr0_nd⟩ := hlist_gt 0 r0 nxt h0
          obtain ⟨hrest_gt, hrest_nd⟩ := hcvec nxt rest h
          refine ⟨rfl, ?_⟩
          simp only [flatVec, List.flatten_cons, List.cons_append]
          have htail : checkStdMons k (r0 ++ flatVec rest) = true :=
            hjoin r0 (flatVec rest) hr0_nd hrest_nd fun a ha b hb => by
              have := (hr0_bnd a ha).2; have := hrest_gt b hb; omega
          have hno0 : (r0 ++ flatVec rest).any (fun s => Nat.beq s 0) = false := by
            rw [Bool.eq_false_iff]; intro hany
            rw [List.any_eq_true] at hany
            rcases hany with ⟨s, hs_mem, hs0⟩
            have hseq : s = 0 := (natBeq_iff s 0).mp hs0
            rw [List.mem_append] at hs_mem
            rcases hs_mem with h1 | h2
            · have := (hr0_bnd s h1).1; omega
            · have := hrest_gt s h2; omega
          simp only [flatVec] at hno0 htail
          unfold checkStdMons
          rw [safeMon_zero k, hno0]
          exact htail

/-- Chunked membership test `std.any (fun s => Nat.beq s m)` (`O(C + B)` stack depth). -/
def anyNatBeqC (std : CVec Nat) (m : Nat) : Bool :=
  std.any (fun blk => blk.any (fun s => Nat.beq s m))

theorem anyNatBeqC_eq (std : CVec Nat) (m : Nat) :
    anyNatBeqC std m = (flatVec std).any (fun s => Nat.beq s m) := by
  induction std with
  | nil => rfl
  | cons blk rest ih =>
    simp only [anyNatBeqC, flatVec, List.any_cons, List.flatten_cons, List.any_append]
    exact congrArg _ ih

/-- 16-way `polySupportedOn` using chunked `anyNatBeqC`. -/
def polySupportedOnC16 (xm : Nat) (std : CVec Nat) (p : Poly) : Bool :=
  polyAll16 (fun (m, _) => Nat.beq m xm || anyNatBeqC std m) p

theorem polySupportedOnC16_sound (xm : Nat) (std : CVec Nat) (p : Poly)
    (h : polySupportedOnC16 xm std p = true) :
    polySupportedOn xm (flatVec std) p = true := by
  have hall := polyAll16_sound (fun (m, _) => Nat.beq m xm || anyNatBeqC std m) p h
  unfold polySupportedOn
  have hfn : (fun (x : Nat × Int) => Nat.beq x.1 xm || anyNatBeqC std x.1) =
      (fun (x : Nat × Int) => Nat.beq x.1 xm || (flatVec std).any (fun s => Nat.beq s x.1)) := by
    funext ⟨m, _⟩; rw [anyNatBeqC_eq]
  simpa [hfn] using hall

/-- Chunked GB rounding check over one block (`B` entries) using `getCoeff16Opt`. -/
def checkGBRowBlkC (B_bits ej : Nat) (p : Poly) (d : Int) :
    List Nat → List Nat → List Int → Bool
  | [], [], [] => true
  | s :: ss, ei :: eis, mh :: mhs =>
    match getCoeff16Opt p s with
    | none => false
    | some cs =>
      match checkRoundingEntry B_bits ej ei d (Int.neg cs) mh with
      | true => checkGBRowBlkC B_bits ej p d ss eis mhs
      | false => false
  | _, _, _ => false

/-- Chunked GB rounding check across all `C` blocks. -/
def checkGBRowBlocksC (B_bits ej : Nat) (p : Poly) (d : Int) :
    CVec Nat → CVec Nat → CVec Int → Bool
  | [], [], [] => true
  | sb :: sbs, eb :: ebs, mb :: mbs =>
    match checkGBRowBlkC B_bits ej p d sb eb mb with
    | true => checkGBRowBlocksC B_bits ej p d sbs ebs mbs
    | false => false
  | _, _, _ => false

/-- Top-level chunked GB row checker (`O(C + B + ⌈|p|/16⌉)` stack depth). -/
def checkGBRowC (B_bits ej xm : Nat) (p : Poly) (std exps : CVec Nat) (mHatRow : CVec Int) : Bool :=
  match getCoeff16Opt p xm with
  | none => false
  | some d =>
    match decide (0 < d) with
    | false => false
    | true =>
      match polySupportedOnC16 xm std p with
      | false => false
      | true => checkGBRowBlocksC B_bits ej p d std exps mHatRow

theorem checkGBRowGo_append (B_bits ej : Nat) (p : Poly) (d : Int)
    (s1 s2 e1 e2 : List Nat) (m1 m2 : List Int)
    (h1 : s1.length = e1.length) (h2 : s1.length = m1.length) :
    checkGBRowGo B_bits ej p d (s1 ++ s2) (e1 ++ e2) (m1 ++ m2) =
      (checkGBRowGo B_bits ej p d s1 e1 m1 && checkGBRowGo B_bits ej p d s2 e2 m2) := by
  induction s1 generalizing e1 m1 with
  | nil =>
    cases e1 with | cons _ _ => simp at h1 | nil =>
    cases m1 with | cons _ _ => simp at h2 | nil => simp [checkGBRowGo]
  | cons s ss ih =>
    cases e1 with | nil => simp at h1 | cons e es =>
    cases m1 with | nil => simp at h2 | cons m ms =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [List.cons_append, checkGBRowGo]
    cases checkRoundingEntry B_bits ej e d (Int.neg (getCoeff p s)) m
    · rfl
    · exact ih es ms h1 h2

theorem checkGBRowC_sound (C B B_bits ej xm : Nat) (p : Poly)
    (std exps : CVec Nat) (mHatRow : CVec Int)
    (hstd : checkCVecShape C B std = true) (hexps : checkCVecShape C B exps = true)
    (hmh : checkCVecShape C B mHatRow = true)
    (hchk : checkGBRowC B_bits ej xm p std exps mHatRow = true) :
    checkGBRow B_bits ej xm p (flatVec std) (flatVec exps) (flatVec mHatRow) = true := by
  unfold checkGBRowC at hchk
  cases hd_opt : getCoeff16Opt p xm with
  | none => rw [hd_opt] at hchk; cases hchk
  | some d =>
    rw [hd_opt] at hchk; dsimp only at hchk
    have hd_eq : getCoeff p xm = d := getCoeff16Opt_eq p xm d hd_opt
    cases hpos : decide (0 < d)
    · rw [hpos] at hchk; cases hchk
    · rw [hpos] at hchk
      cases hsup : polySupportedOnC16 xm std p
      · rw [hsup] at hchk; cases hchk
      · rw [hsup] at hchk
        unfold checkGBRow; dsimp only
        rw [hd_eq, hpos, polySupportedOnC16_sound xm std p hsup]
        have hblk : ∀ ss es ms, checkGBRowBlkC B_bits ej p d ss es ms = true →
            checkGBRowGo B_bits ej p d ss es ms = true := by
          intro ss es ms hrun
          induction ss generalizing es ms with
          | nil =>
            cases es with | cons _ _ => cases hrun | nil =>
            cases ms with | cons _ _ => cases hrun | nil => rfl
          | cons s ss' ih =>
            cases es with | nil => cases hrun | cons e es' =>
            cases ms with | nil => cases hrun | cons m ms' =>
            unfold checkGBRowBlkC at hrun
            cases hco : getCoeff16Opt p s with
            | none => rw [hco] at hrun; cases hrun
            | some cs =>
              rw [hco] at hrun; dsimp only at hrun
              have hcs : getCoeff p s = cs := getCoeff16Opt_eq p s cs hco
              cases hce : checkRoundingEntry B_bits ej e d (Int.neg cs) m
              · rw [hce] at hrun; cases hrun
              · rw [hce] at hrun
                unfold checkGBRowGo; dsimp only
                rw [hcs, hce]; exact ih es' ms' hrun
        unfold checkCVecShape at hstd hexps hmh
        simp only [Bool.and_eq_true] at hstd hexps hmh
        have hgen : ∀ sbs ebs mbs,
            checkBlockLens B sbs = true → checkBlockLens B ebs = true →
            checkBlockLens B mbs = true →
            checkGBRowBlocksC B_bits ej p d sbs ebs mbs = true →
            checkGBRowGo B_bits ej p d (flatVec sbs) (flatVec ebs) (flatVec mbs) = true := by
          intro sbs ebs mbs hs he hm hrun
          induction sbs generalizing ebs mbs with
          | nil =>
            cases ebs with | cons _ _ => cases hrun | nil =>
            cases mbs with | cons _ _ => cases hrun | nil => rfl
          | cons sb sbs' ih =>
            cases ebs with | nil => cases hrun | cons eb ebs' =>
            cases mbs with | nil => cases hrun | cons mb mbs' =>
            unfold checkBlockLens at hs he hm
            cases hs1 : Nat.beq sb.length B
            · rw [hs1] at hs; cases hs
            · rw [hs1] at hs
              cases he1 : Nat.beq eb.length B
              · rw [he1] at he; cases he
              · rw [he1] at he
                cases hm1 : Nat.beq mb.length B
                · rw [hm1] at hm; cases hm
                · rw [hm1] at hm
                  unfold checkGBRowBlocksC at hrun
                  cases hb1 : checkGBRowBlkC B_bits ej p d sb eb mb
                  · rw [hb1] at hrun; cases hrun
                  · rw [hb1] at hrun
                    have hse : sb.length = eb.length :=
                      ((natBeq_iff _ _).mp hs1).trans ((natBeq_iff _ _).mp he1).symm
                    have hsm : sb.length = mb.length :=
                      ((natBeq_iff _ _).mp hs1).trans ((natBeq_iff _ _).mp hm1).symm
                    simp only [flatVec, List.flatten_cons]
                    rw [checkGBRowGo_append B_bits ej p d _ _ _ _ _ _ hse hsm,
                      hblk sb eb mb hb1, Bool.true_and]
                    exact ih ebs' mbs' hs he hm hrun
        exact hgen std exps mHatRow hstd.2 hexps.2 hmh.2 hchk

/-- Chunked exact unit row check across all `C` blocks. -/
def checkExactRowC (B_bits ej xm : Nat) : CVec Nat → CVec Nat → CVec Int → Bool
  | [], [], [] => true
  | sb :: sbs, eb :: ebs, mb :: mbs =>
    match checkExactRowGo B_bits ej xm sb eb mb with
    | true => checkExactRowC B_bits ej xm sbs ebs mbs
    | false => false
  | _, _, _ => false

theorem checkExactRowGo_append (B_bits ej xm : Nat)
    (s1 s2 e1 e2 : List Nat) (m1 m2 : List Int)
    (h1 : s1.length = e1.length) (h2 : s1.length = m1.length) :
    checkExactRowGo B_bits ej xm (s1 ++ s2) (e1 ++ e2) (m1 ++ m2) =
      (checkExactRowGo B_bits ej xm s1 e1 m1 && checkExactRowGo B_bits ej xm s2 e2 m2) := by
  induction s1 generalizing e1 m1 with
  | nil =>
    cases e1 with | cons _ _ => simp at h1 | nil =>
    cases m1 with | cons _ _ => simp at h2 | nil => simp [checkExactRowGo]
  | cons s ss ih =>
    cases e1 with | nil => simp at h1 | cons e es =>
    cases m1 with | nil => simp at h2 | cons m ms =>
    simp only [List.length_cons, Nat.succ.injEq] at h1 h2
    simp only [List.cons_append, checkExactRowGo]
    cases Nat.beq s xm
    · cases intIsZero m
      · rfl
      · exact ih es ms h1 h2
    · by_cases hle : e ≤ Nat.add B_bits ej
      · simp only [hle, ↓reduceIte]
        cases intBeq m (Int.ofNat (Nat.pow 2 (Nat.sub (Nat.add B_bits ej) e)))
        · rfl
        · exact ih es ms h1 h2
      · have hle' : ¬(e ≤ B_bits + ej) := hle
        simp only [nat_add_eq, hle', ↓reduceIte, Bool.false_and]

theorem checkExactRowC_sound (C B B_bits ej xm : Nat)
    (std exps : CVec Nat) (mHatRow : CVec Int)
    (hstd : checkCVecShape C B std = true) (hexps : checkCVecShape C B exps = true)
    (hmh : checkCVecShape C B mHatRow = true)
    (hchk : checkExactRowC B_bits ej xm std exps mHatRow = true) :
    checkExactRow B_bits ej xm (flatVec std) (flatVec exps) (flatVec mHatRow) = true := by
  unfold checkCVecShape at hstd hexps hmh
  simp only [Bool.and_eq_true] at hstd hexps hmh
  have hgen : ∀ sbs ebs mbs,
      checkBlockLens B sbs = true → checkBlockLens B ebs = true →
      checkBlockLens B mbs = true →
      checkExactRowC B_bits ej xm sbs ebs mbs = true →
      checkExactRowGo B_bits ej xm (flatVec sbs) (flatVec ebs) (flatVec mbs) = true := by
    intro sbs ebs mbs hs he hm hrun
    induction sbs generalizing ebs mbs with
    | nil =>
      cases ebs with | cons _ _ => cases hrun | nil =>
      cases mbs with | cons _ _ => cases hrun | nil => rfl
    | cons sb sbs' ih =>
      cases ebs with | nil => cases hrun | cons eb ebs' =>
      cases mbs with | nil => cases hrun | cons mb mbs' =>
      unfold checkBlockLens at hs he hm
      cases hs1 : Nat.beq sb.length B
      · rw [hs1] at hs; cases hs
      · rw [hs1] at hs
        cases he1 : Nat.beq eb.length B
        · rw [he1] at he; cases he
        · rw [he1] at he
          cases hm1 : Nat.beq mb.length B
          · rw [hm1] at hm; cases hm
          · rw [hm1] at hm
            unfold checkExactRowC at hrun
            cases hb1 : checkExactRowGo B_bits ej xm sb eb mb
            · rw [hb1] at hrun; cases hrun
            · rw [hb1] at hrun
              have hse : sb.length = eb.length :=
                ((natBeq_iff _ _).mp hs1).trans ((natBeq_iff _ _).mp he1).symm
              have hsm : sb.length = mb.length :=
                ((natBeq_iff _ _).mp hs1).trans ((natBeq_iff _ _).mp hm1).symm
              simp only [flatVec, List.flatten_cons]
              rw [checkExactRowGo_append B_bits ej xm _ _ _ _ _ _ hse hsm, hb1, Bool.true_and]
              exact ih ebs' mbs' hs he hm hrun
  exact hgen std exps mHatRow hstd.2 hexps.2 hmh.2 hchk

/-! ### Zero-`fin_cases` unified row-block checker and master chunked Lyapunov theorem -/

/-- Check one row `(std_j, ej, isExact, tgt, p, mHatRow)` of the multiplication matrix `M_x`. -/
def checkRowSpecC (B B_bits varMon : Nat) (std exps : CVec Nat)
    (sj ej : Nat) (isExact : Bool) (tgt : Nat) (p : Poly) (mHatRow : CVec Int) : Bool :=
  let xm := Nat.add sj varMon
  match isExact with
  | true =>
    let tgtMon := (std.getD (Nat.div tgt B) []).getD (Nat.mod tgt B) 0
    Nat.beq tgtMon xm && checkExactRowC B_bits ej xm std exps mHatRow
  | false =>
    polySorted16 p && !(anyNatBeqC std xm) && checkGBRowC B_bits ej xm p std exps mHatRow

/-- Check one block of `B` rows of `M_x` simultaneously. -/
def checkRowSpecBlkC (C B B_bits varMon : Nat) (std exps : CVec Nat) :
    List Nat → List Nat → List Bool → List Nat → List Poly → List (CVec Int) → Bool
  | [], [], [], [], [], [] => true
  | sj :: sjs, ej :: ejs, em :: ems, tg :: tgs, p :: ps, mh :: mhs =>
    match em with
    | true =>
      match Nat.blt tg (Nat.mul C B) with
      | false => false
      | true =>
        match checkRowSpecC B B_bits varMon std exps sj ej true tg p mh with
        | true => checkRowSpecBlkC C B B_bits varMon std exps sjs ejs ems tgs ps mhs
        | false => false
    | false =>
      match checkRowSpecC B B_bits varMon std exps sj ej false tg p mh with
      | true => checkRowSpecBlkC C B B_bits varMon std exps sjs ejs ems tgs ps mhs
      | false => false
  | _, _, _, _, _, _ => false

/-- **Master Chunked Skew-Symmetric Lyapunov Contradiction Theorem:**
Given `n = C * B = 2 * p` (with `B` even, `B > 0`), verified chunked matrices
`V, W, M_hat, U = W V, MV = M_hat V, UJW = Uᵀ J W, T₁ = UJW · MV`, their transposes,
strictly ascending `safeMon k` standard monomials starting at `0`, and per-block row checks
for `M_{x_v}` (`varMon = 32^v`), no real `x : Nat → ℝ` can annihilate all `rowPolys`. -/
theorem lyapunov_chunked_no_real_sol (k C B p B_bits varIdx varMon : Nat)
    (hCB : C * B = 2 * p) (hBeven : B % 2 = 0) (hBpos : 0 < B)
    (x : Nat → ℝ)
    (hsafe_var : safeMon k varMon = true)
    (hmon_var : monEval k x varMon = x varIdx)
    (std exps : CVec Nat) (exactMask : CVec Bool) (exactTgts : CVec Nat) (rowPolys : CVec Poly)
    (matV matVCols matW matWCols matMhat matU matUCols matMV matMVCols
      matUJW matT1 matT1Cols : CMat)
    (hstd_sh : checkCVecShape C B std = true)
    (hexps_sh : checkCVecShape C B exps = true)
    (hmask_sh : checkCVecShape C B exactMask = true)
    (htgts_sh : checkCVecShape C B exactTgts = true)
    (hpolys_sh : checkCVecShape C B rowPolys = true)
    (hV_sh : checkCMatShape C B matV = true) (hVc_sh : checkCMatShape C B matVCols = true)
    (hW_sh : checkCMatShape C B matW = true) (hWc_sh : checkCMatShape C B matWCols = true)
    (hM_sh : checkCMatShape C B matMhat = true)
    (hU_sh : checkCMatShape C B matU = true) (hUc_sh : checkCMatShape C B matUCols = true)
    (hMV_sh : checkCMatShape C B matMV = true) (hMVc_sh : checkCMatShape C B matMVCols = true)
    (hUJW_sh : checkCMatShape C B matUJW = true)
    (hT1_sh : checkCMatShape C B matT1 = true) (hT1c_sh : checkCMatShape C B matT1Cols = true)
    (hstd_ok : checkStdMonsSortedC k std = true)
    (hV_tr : checkTransposeC matVCols matV = true)
    (hW_tr : checkTransposeC matWCols matW = true)
    (hU_tr : checkTransposeC matUCols matU = true)
    (hMV_tr : checkTransposeC matMVCols matMV = true)
    (hT1_tr : checkTransposeC matT1Cols matT1 = true)
    (hU_mul : ∀ rb : Fin C,
      checkBlockMulC matVCols (matW.getD rb.val []) (matU.getD rb.val []) = true)
    (hMV_mul : ∀ rb : Fin C,
      checkBlockMulC matVCols (matMhat.getD rb.val []) (matMV.getD rb.val []) = true)
    (hUJW_mul : ∀ rb : Fin C,
      checkBlockMulC matWCols ((buildUJRowsC matUCols).getD rb.val [])
        (matUJW.getD rb.val []) = true)
    (hT1_mul : ∀ rb : Fin C,
      checkBlockMulC matMVCols (matUJW.getD rb.val []) (matT1.getD rb.val []) = true)
    (hU_dd : checkDiagDomC matU = true)
    (hQ_dd : checkLyapunovQC B exactMask matUJW matVCols matT1 matT1Cols = true)
    (hrows : ∀ rb : Fin C,
      checkRowSpecBlkC C B B_bits varMon std exps
        (std.getD rb.val []) (exps.getD rb.val []) (exactMask.getD rb.val [])
        (exactTgts.getD rb.val []) (rowPolys.getD rb.val []) (matMhat.getD rb.val []) = true)
    (hpoly_zero : ∀ blk ∈ rowPolys, ∀ q ∈ blk, polyEval k x q = 0) : False := by
  set stdF := flatVec std
  set expsF := flatVec exps
  set maskF := flatVec exactMask
  set tgtsF := flatVec exactTgts
  set polysF := flatVec rowPolys
  set mV := flatMat matV; set mVc := flatMat matVCols
  set mW := flatMat matW; set mWc := flatMat matWCols
  set mM := flatMat matMhat; set mU := flatMat matU; set mUc := flatMat matUCols
  set mMV := flatMat matMV; set mMVc := flatMat matMVCols; set mUJW := flatMat matUJW
  set mT1 := flatMat matT1; set mT1c := flatMat matT1Cols
  have hstd_len : stdF.length = 2 * p := (checkCVecShape_length C B std hstd_sh).trans hCB
  have hexps_len : expsF.length = 2 * p := (checkCVecShape_length C B exps hexps_sh).trans hCB
  have hmask_len : maskF.length = 2 * p := (checkCVecShape_length C B exactMask hmask_sh).trans hCB
  obtain ⟨hstd0, hstd_nodup⟩ := checkStdMonsSortedC_sound k std hstd_ok
  obtain ⟨hVlen, hVrl⟩ := checkCMatShape_sound C B matV hV_sh
  obtain ⟨hVclen, hVcrl⟩ := checkCMatShape_sound C B matVCols hVc_sh
  obtain ⟨hWlen, hWrl⟩ := checkCMatShape_sound C B matW hW_sh
  obtain ⟨hWclen, hWcrl⟩ := checkCMatShape_sound C B matWCols hWc_sh
  obtain ⟨hMlen, hMrl⟩ := checkCMatShape_sound C B matMhat hM_sh
  obtain ⟨hUlen, hUrl⟩ := checkCMatShape_sound C B matU hU_sh
  obtain ⟨hUclen, hUcrl⟩ := checkCMatShape_sound C B matUCols hUc_sh
  obtain ⟨hMVlen, hMVrl⟩ := checkCMatShape_sound C B matMV hMV_sh
  obtain ⟨hMVclen, hMVcrl⟩ := checkCMatShape_sound C B matMVCols hMVc_sh
  obtain ⟨hUJWlen, hUJWrl⟩ := checkCMatShape_sound C B matUJW hUJW_sh
  obtain ⟨hT1len, hT1rl⟩ := checkCMatShape_sound C B matT1 hT1_sh
  obtain ⟨hT1clen, hT1crl⟩ := checkCMatShape_sound C B matT1Cols hT1c_sh
  rw [hCB] at hVlen hVrl hVclen hVcrl hWlen hWrl hWclen hWcrl hMlen hMrl hUlen hUrl hUclen hUcrl
  rw [hCB] at hMVlen hMVrl hMVclen hMVcrl hUJWlen hUJWrl hT1len hT1rl hT1clen hT1crl
  change mV.length = 2 * p at hVlen; change mVc.length = 2 * p at hVclen
  change mW.length = 2 * p at hWlen; change mWc.length = 2 * p at hWclen
  change mM.length = 2 * p at hMlen; change mU.length = 2 * p at hUlen
  change mUc.length = 2 * p at hUclen; change mMV.length = 2 * p at hMVlen
  change mMVc.length = 2 * p at hMVclen; change mUJW.length = 2 * p at hUJWlen
  change mT1.length = 2 * p at hT1len; change mT1c.length = 2 * p at hT1clen
  have hV_trF := checkTransposeC_sound C B matVCols matV hVc_sh hV_sh hV_tr
  have hW_trF := checkTransposeC_sound C B matWCols matW hWc_sh hW_sh hW_tr
  have hU_trF := checkTransposeC_sound C B matUCols matU hUc_sh hU_sh hU_tr
  have hMV_trF := checkTransposeC_sound C B matMVCols matMV hMVc_sh hMV_sh hMV_tr
  have hT1_trF := checkTransposeC_sound C B matT1Cols matT1 hT1c_sh hT1_sh hT1_tr
  have hU_mulF := checkRowsMul_of_blocks C B matVCols matW matU hVc_sh hW_sh hU_sh hU_mul
  have hMV_mulF := checkRowsMul_of_blocks C B matVCols matMhat matMV hVc_sh hM_sh hMV_sh hMV_mul
  have hUJ_sh := checkCMatShape_buildUJRowsC C B matUCols hUc_sh
  have hUJW_mulF := checkRowsMul_of_blocks C B matWCols (buildUJRowsC matUCols) matUJW
    hWc_sh hUJ_sh hUJW_sh hUJW_mul
  rw [flatMat_buildUJRowsC C B hBeven matUCols hUc_sh] at hUJW_mulF
  have hT1_mulF := checkRowsMul_of_blocks C B matMVCols matUJW matT1 hMVc_sh hUJW_sh hT1_sh hT1_mul
  have hU_ddF := checkDiagDomC_sound C B matU hU_sh hU_dd
  have hQ_ddF := checkLyapunovQC_sound C B exactMask matUJW matVCols matT1 matT1Cols
    hmask_sh hUJW_sh hVc_sh hT1_sh hT1c_sh hQ_dd
  have hV_col : ∀ i j : Fin (2 * p), (mVc.getD j.val []).getD i.val 0 = matAt mV i.val j.val :=
    fun i j => by
      simpa [matAt] using checkTransposeAux_sound mVc mV 0 hV_trF i.val (by omega) j.val (by omega)
  have hW_col : ∀ i j : Fin (2 * p), (mWc.getD j.val []).getD i.val 0 = matAt mW i.val j.val :=
    fun i j => by
      simpa [matAt] using checkTransposeAux_sound mWc mW 0 hW_trF i.val (by omega) j.val (by omega)
  have hU_col : ∀ i j : Fin (2 * p), (mUc.getD j.val []).getD i.val 0 = matAt mU i.val j.val :=
    fun i j => by
      simpa [matAt] using checkTransposeAux_sound mUc mU 0 hU_trF i.val (by omega) j.val (by omega)
  have hMV_col : ∀ i j : Fin (2 * p), (mMVc.getD j.val []).getD i.val 0 = matAt mMV i.val j.val :=
    fun i j => by
      simpa [matAt] using checkTransposeAux_sound mMVc mMV 0 hMV_trF
        i.val (by omega) j.val (by omega)
  have hU_eq : ∀ a b : Fin (2 * p),
      matAt mU a.val b.val = ∑ r : Fin (2 * p), matAt mW a.val r.val * matAt mV r.val b.val := by
    intro a b
    have h := checkRowsMul_sound (2 * p) mVc mW mU hVclen hVcrl hWrl hUrl hU_mulF a.val (by omega) b
    rw [h]; exact Finset.sum_congr rfl fun r _ => by rw [hV_col r b]
  have hMV_eq : ∀ j b : Fin (2 * p),
      matAt mMV j.val b.val = ∑ i : Fin (2 * p), matAt mM j.val i.val * matAt mV i.val b.val := by
    intro j b
    have h := checkRowsMul_sound (2 * p) mVc mM mMV hVclen hVcrl hMrl hMVrl hMV_mulF
      j.val (by omega) b
    rw [h]; exact Finset.sum_congr rfl fun i _ => by rw [hV_col i b]
  have hUJ_rows : checkRowLens (2 * p) (buildUJRows mUc) = true := by
    have hgen : ∀ cs : List (List Int), checkRowLens (2 * p) cs = true →
        checkRowLens (2 * p) (buildUJRows cs) = true := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c cs' ih =>
        unfold checkRowLens at hcs
        cases hl : Nat.beq c.length (2 * p)
        · rw [hl] at hcs; cases hcs
        · rw [hl] at hcs
          simp only [buildUJRows, List.map_cons, checkRowLens, applyJRight_length, hl]
          exact ih hcs
    exact hgen mUc hUcrl
  have hUJW_eq : ∀ a j : Fin (2 * p),
      matAt mUJW a.val j.val =
        ∑ r : Fin (2 * p),
          (∑ q : Fin (2 * p), matAt mU q.val a.val * matJ (2 * p) q r) * matAt mW r.val j.val := by
    intro a j
    have ha : a.val < (buildUJRows mUc).length := by
      simp only [buildUJRows, List.length_map, hUclen]; exact a.isLt
    have h := checkRowsMul_sound (2 * p) mWc (buildUJRows mUc) mUJW
      hWclen hWcrl hUJ_rows hUJWrl hUJW_mulF a.val ha j
    rw [h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hW_col r j]
    congr 1
    have hget : (buildUJRows mUc).getD a.val [] = applyJRight (mUc.getD a.val []) :=
      map_getD' applyJRight mUc a.val [] [] (by omega)
    have hlen_c : (mUc.getD a.val []).length = 2 * p :=
      checkRowLens_getD (2 * p) mUc hUcrl a.val (by omega)
    change ((buildUJRows mUc).getD a.val []).getD r.val 0 = _
    rw [hget, applyJRight_getD p (mUc.getD a.val []) hlen_c r]
    exact Finset.sum_congr rfl fun q _ => by rw [hU_col q a]
  have hT1_eq : ∀ a b : Fin (2 * p),
      matAt mT1 a.val b.val =
        ∑ j : Fin (2 * p), matAt mUJW a.val j.val *
          (∑ i : Fin (2 * p), matAt mM j.val i.val * matAt mV i.val b.val) := by
    intro a b
    have h := checkRowsMul_sound (2 * p) mMVc mUJW mT1
      hMVclen hMVcrl hUJWrl hT1rl hT1_mulF a.val (by omega) b
    rw [h]; exact Finset.sum_congr rfl fun j _ => by rw [hMV_col j b, hMV_eq j b]
  have hU_dd_fin : ∀ a : Fin (2 * p),
      ∑ b ∈ Finset.univ.erase a, |matAt mU a.val b.val| < |matAt mU a.val a.val| :=
    checkDiagDomMat_sound (2 * p) mU hUlen hUrl hU_ddF
  have hQ_dd_fin : ∀ a : Fin (2 * p),
      (∑ b ∈ Finset.univ.erase a, |matAt mT1 a.val b.val + matAt mT1 b.val a.val|) +
        ∑ b : Fin (2 * p),
          ((∑ j : Fin (2 * p),
              if maskF.getD j.val false then (0 : ℤ) else |matAt mUJW a.val j.val|) *
            (∑ i : Fin (2 * p), |matAt mV i.val b.val|) +
           (∑ j : Fin (2 * p),
              if maskF.getD j.val false then (0 : ℤ) else |matAt mUJW b.val j.val|) *
            (∑ i : Fin (2 * p), |matAt mV i.val a.val|)) <
        matAt mT1 a.val a.val + matAt mT1 a.val a.val := by
    intro a
    have hq := checkLyapunovQ_sound (2 * p) maskF mUJW mVc mT1 mT1c
      hmask_len hUJWlen hUJWrl hVclen hVcrl hT1len hT1rl hT1clen hT1crl hT1_trF hQ_ddF a
    convert hq using 2
    exact Finset.sum_congr rfl fun b _ => by
      congr 1
      · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hV_col i b]
      · congr 1; exact Finset.sum_congr rfl fun i _ => by rw [hV_col i a]
  have hsafe_std : ∀ j : Fin (2 * p), safeMon k (stdF.getD j.val 0) = true := by
    have hgo : ∀ (l : List Nat), checkStdMons k l = true → ∀ idx, idx < l.length →
        safeMon k (l.getD idx 0) = true := by
      intro l hl idx hi
      induction l generalizing idx with
      | nil => simp at hi
      | cons s ss ih =>
        unfold checkStdMons at hl
        cases hs : safeMon k s
        · rw [hs] at hl; cases hl
        · rw [hs] at hl
          cases hd : ss.any (fun t => Nat.beq t s)
          · rw [hd] at hl
            cases idx with
            | zero => simpa using hs
            | succ idx' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
              simpa using ih hl idx' hi
          · rw [hd] at hl; cases hl
    intro j; exact hgo stdF hstd_nodup j.val (by omega)
  -- Extract per-row specification for every j : Fin (2 * p)
  have hblk_extract : ∀ (sjs ejs : List Nat) (ems : List Bool) (tgs : List Nat)
      (ps : List Poly) (mhs : List (CVec Int)),
      checkRowSpecBlkC C B B_bits varMon std exps sjs ejs ems tgs ps mhs = true →
      ∀ ii, ii < sjs.length →
        let sj := sjs.getD ii 0
        let ej := ejs.getD ii 0
        let em := ems.getD ii false
        let tg := tgs.getD ii 0
        let q := ps.getD ii []
        let mh := mhs.getD ii []
        (em = true →
          tg < C * B ∧ checkRowSpecC B B_bits varMon std exps sj ej true tg q mh = true) ∧
        (em = false → checkRowSpecC B B_bits varMon std exps sj ej false tg q mh = true) := by
    intro sjs ejs ems tgs ps mhs hrun ii hii
    induction sjs generalizing ejs ems tgs ps mhs ii with
    | nil => simp at hii
    | cons sj sjs' ih =>
      cases ejs with | nil => cases hrun | cons ej ejs' =>
      cases ems with | nil => cases hrun | cons em ems' =>
      cases tgs with | nil => cases hrun | cons tg tgs' =>
      cases ps with | nil => cases hrun | cons q ps' =>
      cases mhs with | nil => cases hrun | cons mh mhs' =>
      unfold checkRowSpecBlkC at hrun
      cases em
      · cases hr : checkRowSpecC B B_bits varMon std exps sj ej false tg q mh
        · rw [hr] at hrun; cases hrun
        · rw [hr] at hrun
          cases ii with
          | zero => exact ⟨(fun h => by cases h), fun _ => hr⟩
          | succ ii' =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff] at hii
            simpa using ih ejs' ems' tgs' ps' mhs' hrun ii' hii
      · cases hlt : Nat.blt tg (Nat.mul C B)
        · rw [hlt] at hrun; cases hrun
        · rw [hlt] at hrun
          cases hr : checkRowSpecC B B_bits varMon std exps sj ej true tg q mh
          · rw [hr] at hrun; cases hrun
          · rw [hr] at hrun
            cases ii with
            | zero =>
              exact ⟨(fun _ => ⟨Nat.blt_eq.mp hlt, hr⟩), fun h => by cases h⟩
            | succ ii' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hii
              simpa using ih ejs' ems' tgs' ps' mhs' hrun ii' hii
  have hcvec_get : ∀ {α : Type} (v : CVec α) (d : α), checkCVecShape C B v = true →
      ∀ j : Fin (2 * p), (flatVec v).getD j.val d = (v.getD (j.val / B) []).getD (j.val % B) d := by
    intro α v d hv j
    unfold checkCVecShape at hv
    simp only [Bool.and_eq_true] at hv
    have hvlen : v.length = C := (natBeq_iff _ _).mp hv.1
    exact flatVec_getD B v d hv.2 j.val (by rw [hvlen, hCB]; exact j.isLt)
  have hrow_poly_zero : ∀ j : Fin (2 * p), polyEval k x (polysF.getD j.val []) = 0 := by
    intro j
    have hj_lt : j.val < C * B := by omega
    have hrb : j.val / B < C := Nat.div_lt_of_lt_mul (by nlinarith)
    have hii : j.val % B < B := Nat.mod_lt j.val hBpos
    have hps := hpolys_sh
    unfold checkCVecShape at hps
    simp only [Bool.and_eq_true] at hps
    have hplen : rowPolys.length = C := (natBeq_iff _ _).mp hps.1
    have hblk_len : (rowPolys.getD (j.val / B) []).length = B := by
      have hgen : ∀ bs : CVec Poly, checkBlockLens B bs = true → ∀ r, r < bs.length →
          (bs.getD r []).length = B := by
        intro bs hbs r hr
        induction bs generalizing r with
        | nil => simp at hr
        | cons b bs' ih =>
          unfold checkBlockLens at hbs
          cases hl : Nat.beq b.length B
          · rw [hl] at hbs; cases hbs
          · rw [hl] at hbs
            cases r with
            | zero => simpa using (natBeq_iff _ _).mp hl
            | succ r' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
              simpa using ih hbs r' hr
      exact hgen rowPolys hps.2 (j.val / B) (by omega)
    rw [show polysF.getD j.val [] = (rowPolys.getD (j.val / B) []).getD (j.val % B) [] from
      hcvec_get rowPolys [] hpolys_sh j]
    have hrb_mem : rowPolys.getD (j.val / B) [] ∈ rowPolys := by
      have hlt : j.val / B < rowPolys.length := by omega
      rw [getD_eq_getElem' rowPolys (j.val / B) [] hlt]
      exact List.getElem_mem hlt
    have hq_mem : (rowPolys.getD (j.val / B) []).getD (j.val % B) [] ∈
        rowPolys.getD (j.val / B) [] := by
      have hlt : j.val % B < (rowPolys.getD (j.val / B) []).length := by omega
      rw [getD_eq_getElem' (rowPolys.getD (j.val / B) []) (j.val % B) [] hlt]
      exact List.getElem_mem hlt
    exact hpoly_zero _ hrb_mem _ hq_mem
  have hm_row_shape : ∀ j : Fin (2 * p),
      checkCVecShape C B ((matMhat.getD (j.val / B) []).getD (j.val % B) []) = true := by
    intro j
    have hj_lt : j.val < C * B := by omega
    have hrb : j.val / B < C := Nat.div_lt_of_lt_mul (by nlinarith)
    have hii : j.val % B < B := Nat.mod_lt j.val hBpos
    have hM := hM_sh
    unfold checkCMatShape at hM
    simp only [Bool.and_eq_true] at hM
    have hMlen' : matMhat.length = C := (natBeq_iff _ _).mp hM.1
    have hgetM : matMhat.getD (j.val / B) [] = matMhat[j.val / B]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, (by omega : j.val / B < matMhat.length)]
    have hblk := List.all_eq_true.mp hM.2 (matMhat[j.val / B]'(by omega)) (List.getElem_mem _)
    rw [← hgetM] at hblk
    unfold checkRowBlockShape at hblk
    simp only [Bool.and_eq_true] at hblk
    have hblen : (matMhat.getD (j.val / B) []).length = B := (natBeq_iff _ _).mp hblk.1
    have hltI : j.val % B < (matMhat.getD (j.val / B) []).length := by omega
    have hgetI : (matMhat.getD (j.val / B) []).getD (j.val % B) [] =
        (matMhat.getD (j.val / B) [])[j.val % B]'hltI :=
      getD_eq_getElem' (matMhat.getD (j.val / B) []) (j.val % B) [] hltI
    rw [hgetI]
    exact List.all_eq_true.mp hblk.2 _ (List.getElem_mem _)
  -- Equilibrated eigenvector v and scaled multiplication matrix M_s
  let v : Fin (2 * p) → ℝ := fun i =>
    (2 : ℝ) ^ (expsF.getD i.val 0) * monEval k x (stdF.getD i.val 0)
  have hv_ne : ∃ i : Fin (2 * p), v i ≠ 0 := by
    by_cases hp0 : p = 0
    · exfalso
      have : C * B = 0 := by omega
      have hC0 : C = 0 := by
        rcases Nat.mul_eq_zero.mp this with h | h
        · exact h
        · omega
      subst hC0
      unfold checkCVecShape at hstd_sh
      simp only [Bool.and_eq_true] at hstd_sh
      have : std.length = 0 := (natBeq_iff _ _).mp hstd_sh.1
      cases std with
      | nil => cases hstd_ok
      | cons _ _ => simp at this
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp only [v]
      rw [hstd0, monEval_zero, mul_one]
      positivity
  let M_s : Fin (2 * p) → Fin (2 * p) → ℝ := fun j i =>
    if maskF.getD j.val false then
      if stdF.getD i.val 0 = Nat.add (stdF.getD j.val 0) varMon then
        (2 : ℝ) ^ (expsF.getD j.val 0) / (2 : ℝ) ^ (expsF.getD i.val 0)
      else 0
    else
      let q := polysF.getD j.val []
      let d := getCoeff q (Nat.add (stdF.getD j.val 0) varMon)
      ((2 : ℝ) ^ (expsF.getD j.val 0) / (2 : ℝ) ^ (expsF.getD i.val 0)) *
        ((-(getCoeff q (stdF.getD i.val 0)) : ℝ) / (d : ℝ))
  have hrow_both : ∀ j : Fin (2 * p),
      (∑ i : Fin (2 * p), M_s j i * v i = x varIdx * v j) ∧
      (∀ i : Fin (2 * p),
        if maskF.getD j.val false then
          M_s j i = (matAt mM j.val i.val : ℝ) / (2 : ℝ) ^ B_bits
        else
          |M_s j i - (matAt mM j.val i.val : ℝ) / (2 : ℝ) ^ B_bits| ≤ 1 / (2 : ℝ) ^ B_bits) := by
    intro j
    have hj_lt : j.val < C * B := by omega
    have hrb : j.val / B < C := Nat.div_lt_of_lt_mul (by nlinarith)
    have hii : j.val % B < B := Nat.mod_lt j.val hBpos
    have hstd_blen : (std.getD (j.val / B) []).length = B := by
      have hs := hstd_sh; unfold checkCVecShape at hs; simp only [Bool.and_eq_true] at hs
      have hsl : std.length = C := (natBeq_iff _ _).mp hs.1
      have hgen : ∀ bs : CVec Nat, checkBlockLens B bs = true → ∀ r, r < bs.length →
          (bs.getD r []).length = B := by
        intro bs hbs r hr
        induction bs generalizing r with
        | nil => simp at hr
        | cons b bs' ih =>
          unfold checkBlockLens at hbs
          cases hl : Nat.beq b.length B
          · rw [hl] at hbs; cases hbs
          · rw [hl] at hbs
            cases r with
            | zero => simpa using (natBeq_iff _ _).mp hl
            | succ r' =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
              simpa using ih hbs r' hr
      exact hgen std hs.2 (j.val / B) (by omega)
    have hspec := hblk_extract _ _ _ _ _ _ (hrows ⟨j.val / B, hrb⟩) (j.val % B)
      (by dsimp only; omega)
    dsimp only at hspec
    rw [← hcvec_get std 0 hstd_sh j, ← hcvec_get exps 0 hexps_sh j,
      ← hcvec_get exactMask false hmask_sh j, ← hcvec_get exactTgts 0 htgts_sh j,
      ← hcvec_get rowPolys [] hpolys_sh j] at hspec
    have hflatM : flatVec ((matMhat.getD (j.val / B) []).getD (j.val % B) []) = mM.getD j.val [] :=
      (flatMat_getD C B matMhat hM_sh j.val hj_lt).symm
    have hml : (mM.getD j.val []).length = 2 * p :=
      checkRowLens_getD (2 * p) mM hMrl j.val (by omega)
    cases hmask : maskF.getD j.val false
    · -- GB row
      have hrspec := hspec.2 hmask
      unfold checkRowSpecC at hrspec
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrspec
      rcases hrspec with ⟨⟨hsort16, hnotC⟩, hgbC⟩
      have hsort := polySorted16_sound _ hsort16
      have hnot : stdF.any (fun s => Nat.beq s (Nat.add (stdF.getD j.val 0) varMon)) = false := by
        rw [← anyNatBeqC_eq]; exact hnotC
      have hgbF := checkGBRowC_sound C B B_bits (expsF.getD j.val 0)
        (Nat.add (stdF.getD j.val 0) varMon) (polysF.getD j.val []) std exps
        ((matMhat.getD (j.val / B) []).getD (j.val % B) [])
        hstd_sh hexps_sh (hm_row_shape j) hgbC
      rw [hflatM] at hgbF
      obtain ⟨hd_pos, hsupp, happrox⟩ :=
        checkGBRow_sound (2 * p) B_bits (expsF.getD j.val 0)
          (Nat.add (stdF.getD j.val 0) varMon) (polysF.getD j.val []) stdF expsF (mM.getD j.val [])
          hstd_len hexps_len hml hgbF
      have hd_ne : (getCoeff (polysF.getD j.val []) (Nat.add (stdF.getD j.val 0) varMon) : ℝ) ≠ 0 :=
        by exact_mod_cast (ne_of_gt hd_pos)
      constructor
      · have hev := polyEval_eq_sum_getCoeff k (2 * p) x (polysF.getD j.val [])
          (Nat.add (stdF.getD j.val 0) varMon) stdF hstd_len hstd_nodup hnot hsort hsupp
        rw [hrow_poly_zero j] at hev
        have hxm0 : monEval k x (Nat.add (stdF.getD j.val 0) varMon) =
            x varIdx * monEval k x (stdF.getD j.val 0) := by
          rw [monEval_add k x (stdF.getD j.val 0) varMon (hsafe_std j) hsafe_var, hmon_var]
          ring
        have hsum_neg :
            ∑ i : Fin (2 * p),
                (-(getCoeff (polysF.getD j.val []) (stdF.getD i.val 0)) : ℝ) *
                  monEval k x (stdF.getD i.val 0) =
              (getCoeff (polysF.getD j.val []) (Nat.add (stdF.getD j.val 0) varMon) : ℝ) *
                (x varIdx * monEval k x (stdF.getD j.val 0)) := by
          have hneg : ∑ i : Fin (2 * p),
                (-(getCoeff (polysF.getD j.val []) (stdF.getD i.val 0)) : ℝ) *
                  monEval k x (stdF.getD i.val 0) =
              -(∑ i : Fin (2 * p),
                (getCoeff (polysF.getD j.val []) (stdF.getD i.val 0) : ℝ) *
                  monEval k x (stdF.getD i.val 0)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [hneg, ← hxm0]; linarith
        have hterm : ∀ i : Fin (2 * p),
            M_s j i * v i =
              ((2 : ℝ) ^ (expsF.getD j.val 0) /
                (getCoeff (polysF.getD j.val []) (Nat.add (stdF.getD j.val 0) varMon) : ℝ)) *
                ((-(getCoeff (polysF.getD j.val []) (stdF.getD i.val 0)) : ℝ) *
                  monEval k x (stdF.getD i.val 0)) := by
          intro i
          dsimp only [M_s, v]
          simp only [hmask, Bool.false_eq_true, ↓reduceIte]
          have h2pos : (2 : ℝ) ^ (expsF.getD i.val 0) ≠ 0 := by positivity
          field_simp
        simp_rw [hterm, ← Finset.mul_sum, hsum_neg]
        dsimp only [v]
        field_simp
      · intro i
        dsimp only [M_s]
        simp only [hmask, Bool.false_eq_true, ↓reduceIte]
        exact happrox i
    · -- Exact unit row
      obtain ⟨htg_lt, hrspec⟩ := hspec.1 hmask
      unfold checkRowSpecC at hrspec
      simp only [Bool.and_eq_true] at hrspec
      rcases hrspec with ⟨htg_eq, hexC⟩
      change tgtsF.getD j.val 0 < C * B at htg_lt
      let t0 : Fin (2 * p) := ⟨tgtsF.getD j.val 0, by omega⟩
      have ht0_mon : stdF.getD t0.val 0 = Nat.add (stdF.getD j.val 0) varMon := by
        have hget := hcvec_get std 0 hstd_sh t0
        rw [hget]
        exact (natBeq_iff _ _).mp htg_eq
      have hexF := checkExactRowC_sound C B B_bits (expsF.getD j.val 0)
        (Nat.add (stdF.getD j.val 0) varMon) std exps
        ((matMhat.getD (j.val / B) []).getD (j.val % B) [])
        hstd_sh hexps_sh (hm_row_shape j) hexC
      rw [hflatM] at hexF
      have happrox := checkExactRow_sound (2 * p) B_bits (expsF.getD j.val 0)
        (Nat.add (stdF.getD j.val 0) varMon) stdF expsF (mM.getD j.val [])
        hstd_len hexps_len hml hexF
      have huniq : ∀ i : Fin (2 * p),
          stdF.getD i.val 0 = Nat.add (stdF.getD j.val 0) varMon → i = t0 := by
        have hnodup : ∀ (l : List Nat), checkStdMons k l = true →
            ∀ a b, a < l.length → b < l.length → l.getD a 0 = l.getD b 0 → a = b := by
          intro l hl a b ha hb heq
          induction l generalizing a b with
          | nil => simp at ha
          | cons s ss ih =>
            unfold checkStdMons at hl
            cases hs : safeMon k s
            · rw [hs] at hl; cases hl
            · rw [hs] at hl
              cases hd : ss.any (fun t => Nat.beq t s)
              · rw [hd] at hl
                cases a with
                | zero =>
                  cases b with
                  | zero => rfl
                  | succ b' =>
                    exfalso
                    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hb
                    simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
                    have hmem : ss.any (fun t => Nat.beq t s) = true := by
                      rw [List.any_eq_true]
                      refine ⟨ss[b'], List.getElem_mem hb, ?_⟩
                      have : ss.getD b' 0 = ss[b'] := by simp [List.getD_eq_getElem?_getD, hb]
                      rw [← this, ← heq]; exact (natBeq_iff s s).mpr rfl
                    simp [hmem] at hd
                | succ a' =>
                  cases b with
                  | zero =>
                    exfalso
                    simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha
                    simp only [List.getD_cons_zero, List.getD_cons_succ] at heq
                    have hmem : ss.any (fun t => Nat.beq t s) = true := by
                      rw [List.any_eq_true]
                      refine ⟨ss[a'], List.getElem_mem ha, ?_⟩
                      have : ss.getD a' 0 = ss[a'] := by simp [List.getD_eq_getElem?_getD, ha]
                      rw [← this, heq]; exact (natBeq_iff s s).mpr rfl
                    simp [hmem] at hd
                  | succ b' =>
                    simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha hb
                    simp only [List.getD_cons_succ] at heq
                    exact congrArg Nat.succ (ih hl a' b' ha hb heq)
              · rw [hd] at hl; cases hl
        intro i hi
        exact Fin.ext (hnodup stdF hstd_nodup i.val t0.val (by omega) (by omega)
          (hi.trans ht0_mon.symm))
      constructor
      · rw [Finset.sum_eq_single t0]
        · dsimp only [M_s, v]
          simp only [hmask, ↓reduceIte, ht0_mon]
          rw [monEval_add k x (stdF.getD j.val 0) varMon (hsafe_std j) hsafe_var, hmon_var]
          have h2pos : (2 : ℝ) ^ (expsF.getD t0.val 0) ≠ 0 := by positivity
          field_simp
        · intro i _ hne
          dsimp only [M_s]
          simp only [hmask, ↓reduceIte]
          have hnm : stdF.getD i.val 0 ≠ Nat.add (stdF.getD j.val 0) varMon :=
            fun h => hne (huniq i h)
          rw [ite_eq_right hnm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ t0) h
      · intro i
        dsimp only [M_s]
        simp only [hmask, ↓reduceIte]
        exact happrox i
  exact lyapunov_no_real_eigenvector (p := p) ((2 : ℝ) ^ B_bits) (by positivity)
    M_s v hv_ne (x varIdx) (fun j => (hrow_both j).1)
    (fun i j => matAt mV i.val j.val)
    (fun i j => matAt mW i.val j.val)
    (fun i j => matAt mM i.val j.val)
    (fun i j => matAt mU i.val j.val)
    (fun i j => matAt mUJW i.val j.val)
    (fun i j => matAt mT1 i.val j.val)
    (fun j => maskF.getD j.val false)
    (fun j i => (hrow_both j).2 i)
    hU_eq hUJW_eq hT1_eq hU_dd_fin hQ_dd_fin

end PhaseRetrieval27C8.PhaseRetrieval27C8Engine
