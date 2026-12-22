/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

/-!
# Lyapunov Matrix-Product Verification — `UJW = Uᵀ J · W` (Blocks 0–1)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `0..1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWa

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_0 :
    checkRowMulC (applyJRightC matUT_0) matWT matUJW_0 = true := rfl
private theorem chk_r_1 :
    checkRowMulC (applyJRightC matUT_1) matWT matUJW_1 = true := rfl
private theorem chk_r_2 :
    checkRowMulC (applyJRightC matUT_2) matWT matUJW_2 = true := rfl
private theorem chk_r_3 :
    checkRowMulC (applyJRightC matUT_3) matWT matUJW_3 = true := rfl
private theorem chk_r_4 :
    checkRowMulC (applyJRightC matUT_4) matWT matUJW_4 = true := rfl
private theorem chk_r_5 :
    checkRowMulC (applyJRightC matUT_5) matWT matUJW_5 = true := rfl
private theorem chk_r_6 :
    checkRowMulC (applyJRightC matUT_6) matWT matUJW_6 = true := rfl
private theorem chk_r_7 :
    checkRowMulC (applyJRightC matUT_7) matWT matUJW_7 = true := rfl
private theorem chk_r_8 :
    checkRowMulC (applyJRightC matUT_8) matWT matUJW_8 = true := rfl
private theorem chk_r_9 :
    checkRowMulC (applyJRightC matUT_9) matWT matUJW_9 = true := rfl
private theorem chk_r_10 :
    checkRowMulC (applyJRightC matUT_10) matWT matUJW_10 = true := rfl
private theorem chk_r_11 :
    checkRowMulC (applyJRightC matUT_11) matWT matUJW_11 = true := rfl
private theorem chk_r_12 :
    checkRowMulC (applyJRightC matUT_12) matWT matUJW_12 = true := rfl
private theorem chk_r_13 :
    checkRowMulC (applyJRightC matUT_13) matWT matUJW_13 = true := rfl
private theorem chk_r_14 :
    checkRowMulC (applyJRightC matUT_14) matWT matUJW_14 = true := rfl
private theorem chk_r_15 :
    checkRowMulC (applyJRightC matUT_15) matWT matUJW_15 = true := rfl
private theorem chk_r_16 :
    checkRowMulC (applyJRightC matUT_16) matWT matUJW_16 = true := rfl
private theorem chk_r_17 :
    checkRowMulC (applyJRightC matUT_17) matWT matUJW_17 = true := rfl
private theorem chk_r_18 :
    checkRowMulC (applyJRightC matUT_18) matWT matUJW_18 = true := rfl
private theorem chk_r_19 :
    checkRowMulC (applyJRightC matUT_19) matWT matUJW_19 = true := rfl
private theorem chk_r_20 :
    checkRowMulC (applyJRightC matUT_20) matWT matUJW_20 = true := rfl
private theorem chk_r_21 :
    checkRowMulC (applyJRightC matUT_21) matWT matUJW_21 = true := rfl
theorem chk_mul_UJW_0 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 0 []) matUJW_b0 = true :=
  blk_cons chk_r_0 (blk_cons chk_r_1 (blk_cons chk_r_2 (blk_cons chk_r_3 (blk_cons chk_r_4 (
    blk_cons chk_r_5 (blk_cons chk_r_6 (blk_cons chk_r_7 (blk_cons chk_r_8 (blk_cons chk_r_9 (
    blk_cons chk_r_10 (blk_cons chk_r_11 (blk_cons chk_r_12 (blk_cons chk_r_13 (
    blk_cons chk_r_14 (blk_cons chk_r_15 (blk_cons chk_r_16 (blk_cons chk_r_17 (
    blk_cons chk_r_18 (blk_cons chk_r_19 (blk_cons chk_r_20 (
    blk_cons chk_r_21 rfl)))))))))))))))))))))

private theorem chk_r_22 :
    checkRowMulC (applyJRightC matUT_22) matWT matUJW_22 = true := rfl
private theorem chk_r_23 :
    checkRowMulC (applyJRightC matUT_23) matWT matUJW_23 = true := rfl
private theorem chk_r_24 :
    checkRowMulC (applyJRightC matUT_24) matWT matUJW_24 = true := rfl
private theorem chk_r_25 :
    checkRowMulC (applyJRightC matUT_25) matWT matUJW_25 = true := rfl
private theorem chk_r_26 :
    checkRowMulC (applyJRightC matUT_26) matWT matUJW_26 = true := rfl
private theorem chk_r_27 :
    checkRowMulC (applyJRightC matUT_27) matWT matUJW_27 = true := rfl
private theorem chk_r_28 :
    checkRowMulC (applyJRightC matUT_28) matWT matUJW_28 = true := rfl
private theorem chk_r_29 :
    checkRowMulC (applyJRightC matUT_29) matWT matUJW_29 = true := rfl
private theorem chk_r_30 :
    checkRowMulC (applyJRightC matUT_30) matWT matUJW_30 = true := rfl
private theorem chk_r_31 :
    checkRowMulC (applyJRightC matUT_31) matWT matUJW_31 = true := rfl
private theorem chk_r_32 :
    checkRowMulC (applyJRightC matUT_32) matWT matUJW_32 = true := rfl
private theorem chk_r_33 :
    checkRowMulC (applyJRightC matUT_33) matWT matUJW_33 = true := rfl
private theorem chk_r_34 :
    checkRowMulC (applyJRightC matUT_34) matWT matUJW_34 = true := rfl
private theorem chk_r_35 :
    checkRowMulC (applyJRightC matUT_35) matWT matUJW_35 = true := rfl
private theorem chk_r_36 :
    checkRowMulC (applyJRightC matUT_36) matWT matUJW_36 = true := rfl
private theorem chk_r_37 :
    checkRowMulC (applyJRightC matUT_37) matWT matUJW_37 = true := rfl
private theorem chk_r_38 :
    checkRowMulC (applyJRightC matUT_38) matWT matUJW_38 = true := rfl
private theorem chk_r_39 :
    checkRowMulC (applyJRightC matUT_39) matWT matUJW_39 = true := rfl
private theorem chk_r_40 :
    checkRowMulC (applyJRightC matUT_40) matWT matUJW_40 = true := rfl
private theorem chk_r_41 :
    checkRowMulC (applyJRightC matUT_41) matWT matUJW_41 = true := rfl
private theorem chk_r_42 :
    checkRowMulC (applyJRightC matUT_42) matWT matUJW_42 = true := rfl
private theorem chk_r_43 :
    checkRowMulC (applyJRightC matUT_43) matWT matUJW_43 = true := rfl
theorem chk_mul_UJW_1 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 1 []) matUJW_b1 = true :=
  blk_cons chk_r_22 (blk_cons chk_r_23 (blk_cons chk_r_24 (blk_cons chk_r_25 (
    blk_cons chk_r_26 (blk_cons chk_r_27 (blk_cons chk_r_28 (blk_cons chk_r_29 (
    blk_cons chk_r_30 (blk_cons chk_r_31 (blk_cons chk_r_32 (blk_cons chk_r_33 (
    blk_cons chk_r_34 (blk_cons chk_r_35 (blk_cons chk_r_36 (blk_cons chk_r_37 (
    blk_cons chk_r_38 (blk_cons chk_r_39 (blk_cons chk_r_40 (blk_cons chk_r_41 (
    blk_cons chk_r_42 (blk_cons chk_r_43 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWa
