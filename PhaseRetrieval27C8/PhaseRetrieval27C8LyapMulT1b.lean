/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

/-!
# Lyapunov Matrix-Product Verification — `T₁ = UJW · MV` (Blocks 2–3)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `2..3`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1b

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_44 :
    checkRowMulC matUJW_44 matMVT matT1_44 = true := rfl
private theorem chk_r_45 :
    checkRowMulC matUJW_45 matMVT matT1_45 = true := rfl
private theorem chk_r_46 :
    checkRowMulC matUJW_46 matMVT matT1_46 = true := rfl
private theorem chk_r_47 :
    checkRowMulC matUJW_47 matMVT matT1_47 = true := rfl
private theorem chk_r_48 :
    checkRowMulC matUJW_48 matMVT matT1_48 = true := rfl
private theorem chk_r_49 :
    checkRowMulC matUJW_49 matMVT matT1_49 = true := rfl
private theorem chk_r_50 :
    checkRowMulC matUJW_50 matMVT matT1_50 = true := rfl
private theorem chk_r_51 :
    checkRowMulC matUJW_51 matMVT matT1_51 = true := rfl
private theorem chk_r_52 :
    checkRowMulC matUJW_52 matMVT matT1_52 = true := rfl
private theorem chk_r_53 :
    checkRowMulC matUJW_53 matMVT matT1_53 = true := rfl
private theorem chk_r_54 :
    checkRowMulC matUJW_54 matMVT matT1_54 = true := rfl
private theorem chk_r_55 :
    checkRowMulC matUJW_55 matMVT matT1_55 = true := rfl
private theorem chk_r_56 :
    checkRowMulC matUJW_56 matMVT matT1_56 = true := rfl
private theorem chk_r_57 :
    checkRowMulC matUJW_57 matMVT matT1_57 = true := rfl
private theorem chk_r_58 :
    checkRowMulC matUJW_58 matMVT matT1_58 = true := rfl
private theorem chk_r_59 :
    checkRowMulC matUJW_59 matMVT matT1_59 = true := rfl
private theorem chk_r_60 :
    checkRowMulC matUJW_60 matMVT matT1_60 = true := rfl
private theorem chk_r_61 :
    checkRowMulC matUJW_61 matMVT matT1_61 = true := rfl
private theorem chk_r_62 :
    checkRowMulC matUJW_62 matMVT matT1_62 = true := rfl
private theorem chk_r_63 :
    checkRowMulC matUJW_63 matMVT matT1_63 = true := rfl
private theorem chk_r_64 :
    checkRowMulC matUJW_64 matMVT matT1_64 = true := rfl
private theorem chk_r_65 :
    checkRowMulC matUJW_65 matMVT matT1_65 = true := rfl
theorem chk_mul_T1_2 :
    checkBlockMulC matMVT matUJW_b2 matT1_b2 = true :=
  blk_cons chk_r_44 (blk_cons chk_r_45 (blk_cons chk_r_46 (blk_cons chk_r_47 (
    blk_cons chk_r_48 (blk_cons chk_r_49 (blk_cons chk_r_50 (blk_cons chk_r_51 (
    blk_cons chk_r_52 (blk_cons chk_r_53 (blk_cons chk_r_54 (blk_cons chk_r_55 (
    blk_cons chk_r_56 (blk_cons chk_r_57 (blk_cons chk_r_58 (blk_cons chk_r_59 (
    blk_cons chk_r_60 (blk_cons chk_r_61 (blk_cons chk_r_62 (blk_cons chk_r_63 (
    blk_cons chk_r_64 (blk_cons chk_r_65 rfl)))))))))))))))))))))

private theorem chk_r_66 :
    checkRowMulC matUJW_66 matMVT matT1_66 = true := rfl
private theorem chk_r_67 :
    checkRowMulC matUJW_67 matMVT matT1_67 = true := rfl
private theorem chk_r_68 :
    checkRowMulC matUJW_68 matMVT matT1_68 = true := rfl
private theorem chk_r_69 :
    checkRowMulC matUJW_69 matMVT matT1_69 = true := rfl
private theorem chk_r_70 :
    checkRowMulC matUJW_70 matMVT matT1_70 = true := rfl
private theorem chk_r_71 :
    checkRowMulC matUJW_71 matMVT matT1_71 = true := rfl
private theorem chk_r_72 :
    checkRowMulC matUJW_72 matMVT matT1_72 = true := rfl
private theorem chk_r_73 :
    checkRowMulC matUJW_73 matMVT matT1_73 = true := rfl
private theorem chk_r_74 :
    checkRowMulC matUJW_74 matMVT matT1_74 = true := rfl
private theorem chk_r_75 :
    checkRowMulC matUJW_75 matMVT matT1_75 = true := rfl
private theorem chk_r_76 :
    checkRowMulC matUJW_76 matMVT matT1_76 = true := rfl
private theorem chk_r_77 :
    checkRowMulC matUJW_77 matMVT matT1_77 = true := rfl
private theorem chk_r_78 :
    checkRowMulC matUJW_78 matMVT matT1_78 = true := rfl
private theorem chk_r_79 :
    checkRowMulC matUJW_79 matMVT matT1_79 = true := rfl
private theorem chk_r_80 :
    checkRowMulC matUJW_80 matMVT matT1_80 = true := rfl
private theorem chk_r_81 :
    checkRowMulC matUJW_81 matMVT matT1_81 = true := rfl
private theorem chk_r_82 :
    checkRowMulC matUJW_82 matMVT matT1_82 = true := rfl
private theorem chk_r_83 :
    checkRowMulC matUJW_83 matMVT matT1_83 = true := rfl
private theorem chk_r_84 :
    checkRowMulC matUJW_84 matMVT matT1_84 = true := rfl
private theorem chk_r_85 :
    checkRowMulC matUJW_85 matMVT matT1_85 = true := rfl
private theorem chk_r_86 :
    checkRowMulC matUJW_86 matMVT matT1_86 = true := rfl
private theorem chk_r_87 :
    checkRowMulC matUJW_87 matMVT matT1_87 = true := rfl
theorem chk_mul_T1_3 :
    checkBlockMulC matMVT matUJW_b3 matT1_b3 = true :=
  blk_cons chk_r_66 (blk_cons chk_r_67 (blk_cons chk_r_68 (blk_cons chk_r_69 (
    blk_cons chk_r_70 (blk_cons chk_r_71 (blk_cons chk_r_72 (blk_cons chk_r_73 (
    blk_cons chk_r_74 (blk_cons chk_r_75 (blk_cons chk_r_76 (blk_cons chk_r_77 (
    blk_cons chk_r_78 (blk_cons chk_r_79 (blk_cons chk_r_80 (blk_cons chk_r_81 (
    blk_cons chk_r_82 (blk_cons chk_r_83 (blk_cons chk_r_84 (blk_cons chk_r_85 (
    blk_cons chk_r_86 (blk_cons chk_r_87 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1b
