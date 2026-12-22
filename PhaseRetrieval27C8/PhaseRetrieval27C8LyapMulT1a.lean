/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

/-!
# Lyapunov Matrix-Product Verification — `T₁ = UJW · MV` (Blocks 0–1)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `0..1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1a

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_0 :
    checkRowMulC matUJW_0 matMVT matT1_0 = true := rfl
private theorem chk_r_1 :
    checkRowMulC matUJW_1 matMVT matT1_1 = true := rfl
private theorem chk_r_2 :
    checkRowMulC matUJW_2 matMVT matT1_2 = true := rfl
private theorem chk_r_3 :
    checkRowMulC matUJW_3 matMVT matT1_3 = true := rfl
private theorem chk_r_4 :
    checkRowMulC matUJW_4 matMVT matT1_4 = true := rfl
private theorem chk_r_5 :
    checkRowMulC matUJW_5 matMVT matT1_5 = true := rfl
private theorem chk_r_6 :
    checkRowMulC matUJW_6 matMVT matT1_6 = true := rfl
private theorem chk_r_7 :
    checkRowMulC matUJW_7 matMVT matT1_7 = true := rfl
private theorem chk_r_8 :
    checkRowMulC matUJW_8 matMVT matT1_8 = true := rfl
private theorem chk_r_9 :
    checkRowMulC matUJW_9 matMVT matT1_9 = true := rfl
private theorem chk_r_10 :
    checkRowMulC matUJW_10 matMVT matT1_10 = true := rfl
private theorem chk_r_11 :
    checkRowMulC matUJW_11 matMVT matT1_11 = true := rfl
private theorem chk_r_12 :
    checkRowMulC matUJW_12 matMVT matT1_12 = true := rfl
private theorem chk_r_13 :
    checkRowMulC matUJW_13 matMVT matT1_13 = true := rfl
private theorem chk_r_14 :
    checkRowMulC matUJW_14 matMVT matT1_14 = true := rfl
private theorem chk_r_15 :
    checkRowMulC matUJW_15 matMVT matT1_15 = true := rfl
private theorem chk_r_16 :
    checkRowMulC matUJW_16 matMVT matT1_16 = true := rfl
private theorem chk_r_17 :
    checkRowMulC matUJW_17 matMVT matT1_17 = true := rfl
private theorem chk_r_18 :
    checkRowMulC matUJW_18 matMVT matT1_18 = true := rfl
private theorem chk_r_19 :
    checkRowMulC matUJW_19 matMVT matT1_19 = true := rfl
private theorem chk_r_20 :
    checkRowMulC matUJW_20 matMVT matT1_20 = true := rfl
private theorem chk_r_21 :
    checkRowMulC matUJW_21 matMVT matT1_21 = true := rfl
theorem chk_mul_T1_0 :
    checkBlockMulC matMVT matUJW_b0 matT1_b0 = true :=
  blk_cons chk_r_0 (blk_cons chk_r_1 (blk_cons chk_r_2 (blk_cons chk_r_3 (blk_cons chk_r_4 (
    blk_cons chk_r_5 (blk_cons chk_r_6 (blk_cons chk_r_7 (blk_cons chk_r_8 (blk_cons chk_r_9 (
    blk_cons chk_r_10 (blk_cons chk_r_11 (blk_cons chk_r_12 (blk_cons chk_r_13 (
    blk_cons chk_r_14 (blk_cons chk_r_15 (blk_cons chk_r_16 (blk_cons chk_r_17 (
    blk_cons chk_r_18 (blk_cons chk_r_19 (blk_cons chk_r_20 (
    blk_cons chk_r_21 rfl)))))))))))))))))))))

private theorem chk_r_22 :
    checkRowMulC matUJW_22 matMVT matT1_22 = true := rfl
private theorem chk_r_23 :
    checkRowMulC matUJW_23 matMVT matT1_23 = true := rfl
private theorem chk_r_24 :
    checkRowMulC matUJW_24 matMVT matT1_24 = true := rfl
private theorem chk_r_25 :
    checkRowMulC matUJW_25 matMVT matT1_25 = true := rfl
private theorem chk_r_26 :
    checkRowMulC matUJW_26 matMVT matT1_26 = true := rfl
private theorem chk_r_27 :
    checkRowMulC matUJW_27 matMVT matT1_27 = true := rfl
private theorem chk_r_28 :
    checkRowMulC matUJW_28 matMVT matT1_28 = true := rfl
private theorem chk_r_29 :
    checkRowMulC matUJW_29 matMVT matT1_29 = true := rfl
private theorem chk_r_30 :
    checkRowMulC matUJW_30 matMVT matT1_30 = true := rfl
private theorem chk_r_31 :
    checkRowMulC matUJW_31 matMVT matT1_31 = true := rfl
private theorem chk_r_32 :
    checkRowMulC matUJW_32 matMVT matT1_32 = true := rfl
private theorem chk_r_33 :
    checkRowMulC matUJW_33 matMVT matT1_33 = true := rfl
private theorem chk_r_34 :
    checkRowMulC matUJW_34 matMVT matT1_34 = true := rfl
private theorem chk_r_35 :
    checkRowMulC matUJW_35 matMVT matT1_35 = true := rfl
private theorem chk_r_36 :
    checkRowMulC matUJW_36 matMVT matT1_36 = true := rfl
private theorem chk_r_37 :
    checkRowMulC matUJW_37 matMVT matT1_37 = true := rfl
private theorem chk_r_38 :
    checkRowMulC matUJW_38 matMVT matT1_38 = true := rfl
private theorem chk_r_39 :
    checkRowMulC matUJW_39 matMVT matT1_39 = true := rfl
private theorem chk_r_40 :
    checkRowMulC matUJW_40 matMVT matT1_40 = true := rfl
private theorem chk_r_41 :
    checkRowMulC matUJW_41 matMVT matT1_41 = true := rfl
private theorem chk_r_42 :
    checkRowMulC matUJW_42 matMVT matT1_42 = true := rfl
private theorem chk_r_43 :
    checkRowMulC matUJW_43 matMVT matT1_43 = true := rfl
theorem chk_mul_T1_1 :
    checkBlockMulC matMVT matUJW_b1 matT1_b1 = true :=
  blk_cons chk_r_22 (blk_cons chk_r_23 (blk_cons chk_r_24 (blk_cons chk_r_25 (
    blk_cons chk_r_26 (blk_cons chk_r_27 (blk_cons chk_r_28 (blk_cons chk_r_29 (
    blk_cons chk_r_30 (blk_cons chk_r_31 (blk_cons chk_r_32 (blk_cons chk_r_33 (
    blk_cons chk_r_34 (blk_cons chk_r_35 (blk_cons chk_r_36 (blk_cons chk_r_37 (
    blk_cons chk_r_38 (blk_cons chk_r_39 (blk_cons chk_r_40 (blk_cons chk_r_41 (
    blk_cons chk_r_42 (blk_cons chk_r_43 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1a
