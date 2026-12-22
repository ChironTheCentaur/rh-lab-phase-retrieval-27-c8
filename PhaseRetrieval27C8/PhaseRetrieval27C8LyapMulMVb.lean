/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

/-!
# Lyapunov Matrix-Product Verification — `MV = M_hat · V` (Blocks 2–3)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `2..3`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVb

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_44 :
    checkRowMulC matMhat_44 matVT matMV_44 = true := rfl
private theorem chk_r_45 :
    checkRowMulC matMhat_45 matVT matMV_45 = true := rfl
private theorem chk_r_46 :
    checkRowMulC matMhat_46 matVT matMV_46 = true := rfl
private theorem chk_r_47 :
    checkRowMulC matMhat_47 matVT matMV_47 = true := rfl
private theorem chk_r_48 :
    checkRowMulC matMhat_48 matVT matMV_48 = true := rfl
private theorem chk_r_49 :
    checkRowMulC matMhat_49 matVT matMV_49 = true := rfl
private theorem chk_r_50 :
    checkRowMulC matMhat_50 matVT matMV_50 = true := rfl
private theorem chk_r_51 :
    checkRowMulC matMhat_51 matVT matMV_51 = true := rfl
private theorem chk_r_52 :
    checkRowMulC matMhat_52 matVT matMV_52 = true := rfl
private theorem chk_r_53 :
    checkRowMulC matMhat_53 matVT matMV_53 = true := rfl
private theorem chk_r_54 :
    checkRowMulC matMhat_54 matVT matMV_54 = true := rfl
private theorem chk_r_55 :
    checkRowMulC matMhat_55 matVT matMV_55 = true := rfl
private theorem chk_r_56 :
    checkRowMulC matMhat_56 matVT matMV_56 = true := rfl
private theorem chk_r_57 :
    checkRowMulC matMhat_57 matVT matMV_57 = true := rfl
private theorem chk_r_58 :
    checkRowMulC matMhat_58 matVT matMV_58 = true := rfl
private theorem chk_r_59 :
    checkRowMulC matMhat_59 matVT matMV_59 = true := rfl
private theorem chk_r_60 :
    checkRowMulC matMhat_60 matVT matMV_60 = true := rfl
private theorem chk_r_61 :
    checkRowMulC matMhat_61 matVT matMV_61 = true := rfl
private theorem chk_r_62 :
    checkRowMulC matMhat_62 matVT matMV_62 = true := rfl
private theorem chk_r_63 :
    checkRowMulC matMhat_63 matVT matMV_63 = true := rfl
private theorem chk_r_64 :
    checkRowMulC matMhat_64 matVT matMV_64 = true := rfl
private theorem chk_r_65 :
    checkRowMulC matMhat_65 matVT matMV_65 = true := rfl
theorem chk_mul_MV_2 :
    checkBlockMulC matVT matMhat_b2 matMV_b2 = true :=
  blk_cons chk_r_44 (blk_cons chk_r_45 (blk_cons chk_r_46 (blk_cons chk_r_47 (
    blk_cons chk_r_48 (blk_cons chk_r_49 (blk_cons chk_r_50 (blk_cons chk_r_51 (
    blk_cons chk_r_52 (blk_cons chk_r_53 (blk_cons chk_r_54 (blk_cons chk_r_55 (
    blk_cons chk_r_56 (blk_cons chk_r_57 (blk_cons chk_r_58 (blk_cons chk_r_59 (
    blk_cons chk_r_60 (blk_cons chk_r_61 (blk_cons chk_r_62 (blk_cons chk_r_63 (
    blk_cons chk_r_64 (blk_cons chk_r_65 rfl)))))))))))))))))))))

private theorem chk_r_66 :
    checkRowMulC matMhat_66 matVT matMV_66 = true := rfl
private theorem chk_r_67 :
    checkRowMulC matMhat_67 matVT matMV_67 = true := rfl
private theorem chk_r_68 :
    checkRowMulC matMhat_68 matVT matMV_68 = true := rfl
private theorem chk_r_69 :
    checkRowMulC matMhat_69 matVT matMV_69 = true := rfl
private theorem chk_r_70 :
    checkRowMulC matMhat_70 matVT matMV_70 = true := rfl
private theorem chk_r_71 :
    checkRowMulC matMhat_71 matVT matMV_71 = true := rfl
private theorem chk_r_72 :
    checkRowMulC matMhat_72 matVT matMV_72 = true := rfl
private theorem chk_r_73 :
    checkRowMulC matMhat_73 matVT matMV_73 = true := rfl
private theorem chk_r_74 :
    checkRowMulC matMhat_74 matVT matMV_74 = true := rfl
private theorem chk_r_75 :
    checkRowMulC matMhat_75 matVT matMV_75 = true := rfl
private theorem chk_r_76 :
    checkRowMulC matMhat_76 matVT matMV_76 = true := rfl
private theorem chk_r_77 :
    checkRowMulC matMhat_77 matVT matMV_77 = true := rfl
private theorem chk_r_78 :
    checkRowMulC matMhat_78 matVT matMV_78 = true := rfl
private theorem chk_r_79 :
    checkRowMulC matMhat_79 matVT matMV_79 = true := rfl
private theorem chk_r_80 :
    checkRowMulC matMhat_80 matVT matMV_80 = true := rfl
private theorem chk_r_81 :
    checkRowMulC matMhat_81 matVT matMV_81 = true := rfl
private theorem chk_r_82 :
    checkRowMulC matMhat_82 matVT matMV_82 = true := rfl
private theorem chk_r_83 :
    checkRowMulC matMhat_83 matVT matMV_83 = true := rfl
private theorem chk_r_84 :
    checkRowMulC matMhat_84 matVT matMV_84 = true := rfl
private theorem chk_r_85 :
    checkRowMulC matMhat_85 matVT matMV_85 = true := rfl
private theorem chk_r_86 :
    checkRowMulC matMhat_86 matVT matMV_86 = true := rfl
private theorem chk_r_87 :
    checkRowMulC matMhat_87 matVT matMV_87 = true := rfl
theorem chk_mul_MV_3 :
    checkBlockMulC matVT matMhat_b3 matMV_b3 = true :=
  blk_cons chk_r_66 (blk_cons chk_r_67 (blk_cons chk_r_68 (blk_cons chk_r_69 (
    blk_cons chk_r_70 (blk_cons chk_r_71 (blk_cons chk_r_72 (blk_cons chk_r_73 (
    blk_cons chk_r_74 (blk_cons chk_r_75 (blk_cons chk_r_76 (blk_cons chk_r_77 (
    blk_cons chk_r_78 (blk_cons chk_r_79 (blk_cons chk_r_80 (blk_cons chk_r_81 (
    blk_cons chk_r_82 (blk_cons chk_r_83 (blk_cons chk_r_84 (blk_cons chk_r_85 (
    blk_cons chk_r_86 (blk_cons chk_r_87 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVb
