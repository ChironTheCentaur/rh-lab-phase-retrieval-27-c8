/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

/-!
# Lyapunov Matrix-Product Verification — `U = W · V` (Blocks 0–1)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `0..1`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUa

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_0 :
    checkRowMulC matW_0 matVT matU_0 = true := rfl
private theorem chk_r_1 :
    checkRowMulC matW_1 matVT matU_1 = true := rfl
private theorem chk_r_2 :
    checkRowMulC matW_2 matVT matU_2 = true := rfl
private theorem chk_r_3 :
    checkRowMulC matW_3 matVT matU_3 = true := rfl
private theorem chk_r_4 :
    checkRowMulC matW_4 matVT matU_4 = true := rfl
private theorem chk_r_5 :
    checkRowMulC matW_5 matVT matU_5 = true := rfl
private theorem chk_r_6 :
    checkRowMulC matW_6 matVT matU_6 = true := rfl
private theorem chk_r_7 :
    checkRowMulC matW_7 matVT matU_7 = true := rfl
private theorem chk_r_8 :
    checkRowMulC matW_8 matVT matU_8 = true := rfl
private theorem chk_r_9 :
    checkRowMulC matW_9 matVT matU_9 = true := rfl
private theorem chk_r_10 :
    checkRowMulC matW_10 matVT matU_10 = true := rfl
private theorem chk_r_11 :
    checkRowMulC matW_11 matVT matU_11 = true := rfl
private theorem chk_r_12 :
    checkRowMulC matW_12 matVT matU_12 = true := rfl
private theorem chk_r_13 :
    checkRowMulC matW_13 matVT matU_13 = true := rfl
private theorem chk_r_14 :
    checkRowMulC matW_14 matVT matU_14 = true := rfl
private theorem chk_r_15 :
    checkRowMulC matW_15 matVT matU_15 = true := rfl
private theorem chk_r_16 :
    checkRowMulC matW_16 matVT matU_16 = true := rfl
private theorem chk_r_17 :
    checkRowMulC matW_17 matVT matU_17 = true := rfl
private theorem chk_r_18 :
    checkRowMulC matW_18 matVT matU_18 = true := rfl
private theorem chk_r_19 :
    checkRowMulC matW_19 matVT matU_19 = true := rfl
private theorem chk_r_20 :
    checkRowMulC matW_20 matVT matU_20 = true := rfl
private theorem chk_r_21 :
    checkRowMulC matW_21 matVT matU_21 = true := rfl
theorem chk_mul_U_0 :
    checkBlockMulC matVT matW_b0 matU_b0 = true :=
  blk_cons chk_r_0 (blk_cons chk_r_1 (blk_cons chk_r_2 (blk_cons chk_r_3 (blk_cons chk_r_4 (
    blk_cons chk_r_5 (blk_cons chk_r_6 (blk_cons chk_r_7 (blk_cons chk_r_8 (blk_cons chk_r_9 (
    blk_cons chk_r_10 (blk_cons chk_r_11 (blk_cons chk_r_12 (blk_cons chk_r_13 (
    blk_cons chk_r_14 (blk_cons chk_r_15 (blk_cons chk_r_16 (blk_cons chk_r_17 (
    blk_cons chk_r_18 (blk_cons chk_r_19 (blk_cons chk_r_20 (
    blk_cons chk_r_21 rfl)))))))))))))))))))))

private theorem chk_r_22 :
    checkRowMulC matW_22 matVT matU_22 = true := rfl
private theorem chk_r_23 :
    checkRowMulC matW_23 matVT matU_23 = true := rfl
private theorem chk_r_24 :
    checkRowMulC matW_24 matVT matU_24 = true := rfl
private theorem chk_r_25 :
    checkRowMulC matW_25 matVT matU_25 = true := rfl
private theorem chk_r_26 :
    checkRowMulC matW_26 matVT matU_26 = true := rfl
private theorem chk_r_27 :
    checkRowMulC matW_27 matVT matU_27 = true := rfl
private theorem chk_r_28 :
    checkRowMulC matW_28 matVT matU_28 = true := rfl
private theorem chk_r_29 :
    checkRowMulC matW_29 matVT matU_29 = true := rfl
private theorem chk_r_30 :
    checkRowMulC matW_30 matVT matU_30 = true := rfl
private theorem chk_r_31 :
    checkRowMulC matW_31 matVT matU_31 = true := rfl
private theorem chk_r_32 :
    checkRowMulC matW_32 matVT matU_32 = true := rfl
private theorem chk_r_33 :
    checkRowMulC matW_33 matVT matU_33 = true := rfl
private theorem chk_r_34 :
    checkRowMulC matW_34 matVT matU_34 = true := rfl
private theorem chk_r_35 :
    checkRowMulC matW_35 matVT matU_35 = true := rfl
private theorem chk_r_36 :
    checkRowMulC matW_36 matVT matU_36 = true := rfl
private theorem chk_r_37 :
    checkRowMulC matW_37 matVT matU_37 = true := rfl
private theorem chk_r_38 :
    checkRowMulC matW_38 matVT matU_38 = true := rfl
private theorem chk_r_39 :
    checkRowMulC matW_39 matVT matU_39 = true := rfl
private theorem chk_r_40 :
    checkRowMulC matW_40 matVT matU_40 = true := rfl
private theorem chk_r_41 :
    checkRowMulC matW_41 matVT matU_41 = true := rfl
private theorem chk_r_42 :
    checkRowMulC matW_42 matVT matU_42 = true := rfl
private theorem chk_r_43 :
    checkRowMulC matW_43 matVT matU_43 = true := rfl
theorem chk_mul_U_1 :
    checkBlockMulC matVT matW_b1 matU_b1 = true :=
  blk_cons chk_r_22 (blk_cons chk_r_23 (blk_cons chk_r_24 (blk_cons chk_r_25 (
    blk_cons chk_r_26 (blk_cons chk_r_27 (blk_cons chk_r_28 (blk_cons chk_r_29 (
    blk_cons chk_r_30 (blk_cons chk_r_31 (blk_cons chk_r_32 (blk_cons chk_r_33 (
    blk_cons chk_r_34 (blk_cons chk_r_35 (blk_cons chk_r_36 (blk_cons chk_r_37 (
    blk_cons chk_r_38 (blk_cons chk_r_39 (blk_cons chk_r_40 (blk_cons chk_r_41 (
    blk_cons chk_r_42 (blk_cons chk_r_43 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUa
