/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

/-!
# Lyapunov Matrix-Product Verification — `MV = M_hat · V` (Blocks 0–1)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `0..1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVa

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_0 :
    checkRowMulC matMhat_0 matVT matMV_0 = true := rfl
private theorem chk_r_1 :
    checkRowMulC matMhat_1 matVT matMV_1 = true := rfl
private theorem chk_r_2 :
    checkRowMulC matMhat_2 matVT matMV_2 = true := rfl
private theorem chk_r_3 :
    checkRowMulC matMhat_3 matVT matMV_3 = true := rfl
private theorem chk_r_4 :
    checkRowMulC matMhat_4 matVT matMV_4 = true := rfl
private theorem chk_r_5 :
    checkRowMulC matMhat_5 matVT matMV_5 = true := rfl
private theorem chk_r_6 :
    checkRowMulC matMhat_6 matVT matMV_6 = true := rfl
private theorem chk_r_7 :
    checkRowMulC matMhat_7 matVT matMV_7 = true := rfl
private theorem chk_r_8 :
    checkRowMulC matMhat_8 matVT matMV_8 = true := rfl
private theorem chk_r_9 :
    checkRowMulC matMhat_9 matVT matMV_9 = true := rfl
private theorem chk_r_10 :
    checkRowMulC matMhat_10 matVT matMV_10 = true := rfl
private theorem chk_r_11 :
    checkRowMulC matMhat_11 matVT matMV_11 = true := rfl
private theorem chk_r_12 :
    checkRowMulC matMhat_12 matVT matMV_12 = true := rfl
private theorem chk_r_13 :
    checkRowMulC matMhat_13 matVT matMV_13 = true := rfl
private theorem chk_r_14 :
    checkRowMulC matMhat_14 matVT matMV_14 = true := rfl
private theorem chk_r_15 :
    checkRowMulC matMhat_15 matVT matMV_15 = true := rfl
private theorem chk_r_16 :
    checkRowMulC matMhat_16 matVT matMV_16 = true := rfl
private theorem chk_r_17 :
    checkRowMulC matMhat_17 matVT matMV_17 = true := rfl
private theorem chk_r_18 :
    checkRowMulC matMhat_18 matVT matMV_18 = true := rfl
private theorem chk_r_19 :
    checkRowMulC matMhat_19 matVT matMV_19 = true := rfl
private theorem chk_r_20 :
    checkRowMulC matMhat_20 matVT matMV_20 = true := rfl
private theorem chk_r_21 :
    checkRowMulC matMhat_21 matVT matMV_21 = true := rfl
theorem chk_mul_MV_0 :
    checkBlockMulC matVT matMhat_b0 matMV_b0 = true :=
  blk_cons chk_r_0 (blk_cons chk_r_1 (blk_cons chk_r_2 (blk_cons chk_r_3 (blk_cons chk_r_4 (
    blk_cons chk_r_5 (blk_cons chk_r_6 (blk_cons chk_r_7 (blk_cons chk_r_8 (blk_cons chk_r_9 (
    blk_cons chk_r_10 (blk_cons chk_r_11 (blk_cons chk_r_12 (blk_cons chk_r_13 (
    blk_cons chk_r_14 (blk_cons chk_r_15 (blk_cons chk_r_16 (blk_cons chk_r_17 (
    blk_cons chk_r_18 (blk_cons chk_r_19 (blk_cons chk_r_20 (
    blk_cons chk_r_21 rfl)))))))))))))))))))))

private theorem chk_r_22 :
    checkRowMulC matMhat_22 matVT matMV_22 = true := rfl
private theorem chk_r_23 :
    checkRowMulC matMhat_23 matVT matMV_23 = true := rfl
private theorem chk_r_24 :
    checkRowMulC matMhat_24 matVT matMV_24 = true := rfl
private theorem chk_r_25 :
    checkRowMulC matMhat_25 matVT matMV_25 = true := rfl
private theorem chk_r_26 :
    checkRowMulC matMhat_26 matVT matMV_26 = true := rfl
private theorem chk_r_27 :
    checkRowMulC matMhat_27 matVT matMV_27 = true := rfl
private theorem chk_r_28 :
    checkRowMulC matMhat_28 matVT matMV_28 = true := rfl
private theorem chk_r_29 :
    checkRowMulC matMhat_29 matVT matMV_29 = true := rfl
private theorem chk_r_30 :
    checkRowMulC matMhat_30 matVT matMV_30 = true := rfl
private theorem chk_r_31 :
    checkRowMulC matMhat_31 matVT matMV_31 = true := rfl
private theorem chk_r_32 :
    checkRowMulC matMhat_32 matVT matMV_32 = true := rfl
private theorem chk_r_33 :
    checkRowMulC matMhat_33 matVT matMV_33 = true := rfl
private theorem chk_r_34 :
    checkRowMulC matMhat_34 matVT matMV_34 = true := rfl
private theorem chk_r_35 :
    checkRowMulC matMhat_35 matVT matMV_35 = true := rfl
private theorem chk_r_36 :
    checkRowMulC matMhat_36 matVT matMV_36 = true := rfl
private theorem chk_r_37 :
    checkRowMulC matMhat_37 matVT matMV_37 = true := rfl
private theorem chk_r_38 :
    checkRowMulC matMhat_38 matVT matMV_38 = true := rfl
private theorem chk_r_39 :
    checkRowMulC matMhat_39 matVT matMV_39 = true := rfl
private theorem chk_r_40 :
    checkRowMulC matMhat_40 matVT matMV_40 = true := rfl
private theorem chk_r_41 :
    checkRowMulC matMhat_41 matVT matMV_41 = true := rfl
private theorem chk_r_42 :
    checkRowMulC matMhat_42 matVT matMV_42 = true := rfl
private theorem chk_r_43 :
    checkRowMulC matMhat_43 matVT matMV_43 = true := rfl
theorem chk_mul_MV_1 :
    checkBlockMulC matVT matMhat_b1 matMV_b1 = true :=
  blk_cons chk_r_22 (blk_cons chk_r_23 (blk_cons chk_r_24 (blk_cons chk_r_25 (
    blk_cons chk_r_26 (blk_cons chk_r_27 (blk_cons chk_r_28 (blk_cons chk_r_29 (
    blk_cons chk_r_30 (blk_cons chk_r_31 (blk_cons chk_r_32 (blk_cons chk_r_33 (
    blk_cons chk_r_34 (blk_cons chk_r_35 (blk_cons chk_r_36 (blk_cons chk_r_37 (
    blk_cons chk_r_38 (blk_cons chk_r_39 (blk_cons chk_r_40 (blk_cons chk_r_41 (
    blk_cons chk_r_42 (blk_cons chk_r_43 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVa
