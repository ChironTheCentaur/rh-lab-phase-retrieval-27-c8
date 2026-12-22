/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

/-!
# Lyapunov Matrix-Product Verification — `U = W · V` (Blocks 2–3)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `2..3`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUb

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_44 :
    checkRowMulC matW_44 matVT matU_44 = true := rfl
private theorem chk_r_45 :
    checkRowMulC matW_45 matVT matU_45 = true := rfl
private theorem chk_r_46 :
    checkRowMulC matW_46 matVT matU_46 = true := rfl
private theorem chk_r_47 :
    checkRowMulC matW_47 matVT matU_47 = true := rfl
private theorem chk_r_48 :
    checkRowMulC matW_48 matVT matU_48 = true := rfl
private theorem chk_r_49 :
    checkRowMulC matW_49 matVT matU_49 = true := rfl
private theorem chk_r_50 :
    checkRowMulC matW_50 matVT matU_50 = true := rfl
private theorem chk_r_51 :
    checkRowMulC matW_51 matVT matU_51 = true := rfl
private theorem chk_r_52 :
    checkRowMulC matW_52 matVT matU_52 = true := rfl
private theorem chk_r_53 :
    checkRowMulC matW_53 matVT matU_53 = true := rfl
private theorem chk_r_54 :
    checkRowMulC matW_54 matVT matU_54 = true := rfl
private theorem chk_r_55 :
    checkRowMulC matW_55 matVT matU_55 = true := rfl
private theorem chk_r_56 :
    checkRowMulC matW_56 matVT matU_56 = true := rfl
private theorem chk_r_57 :
    checkRowMulC matW_57 matVT matU_57 = true := rfl
private theorem chk_r_58 :
    checkRowMulC matW_58 matVT matU_58 = true := rfl
private theorem chk_r_59 :
    checkRowMulC matW_59 matVT matU_59 = true := rfl
private theorem chk_r_60 :
    checkRowMulC matW_60 matVT matU_60 = true := rfl
private theorem chk_r_61 :
    checkRowMulC matW_61 matVT matU_61 = true := rfl
private theorem chk_r_62 :
    checkRowMulC matW_62 matVT matU_62 = true := rfl
private theorem chk_r_63 :
    checkRowMulC matW_63 matVT matU_63 = true := rfl
private theorem chk_r_64 :
    checkRowMulC matW_64 matVT matU_64 = true := rfl
private theorem chk_r_65 :
    checkRowMulC matW_65 matVT matU_65 = true := rfl
theorem chk_mul_U_2 :
    checkBlockMulC matVT matW_b2 matU_b2 = true :=
  blk_cons chk_r_44 (blk_cons chk_r_45 (blk_cons chk_r_46 (blk_cons chk_r_47 (
    blk_cons chk_r_48 (blk_cons chk_r_49 (blk_cons chk_r_50 (blk_cons chk_r_51 (
    blk_cons chk_r_52 (blk_cons chk_r_53 (blk_cons chk_r_54 (blk_cons chk_r_55 (
    blk_cons chk_r_56 (blk_cons chk_r_57 (blk_cons chk_r_58 (blk_cons chk_r_59 (
    blk_cons chk_r_60 (blk_cons chk_r_61 (blk_cons chk_r_62 (blk_cons chk_r_63 (
    blk_cons chk_r_64 (blk_cons chk_r_65 rfl)))))))))))))))))))))

private theorem chk_r_66 :
    checkRowMulC matW_66 matVT matU_66 = true := rfl
private theorem chk_r_67 :
    checkRowMulC matW_67 matVT matU_67 = true := rfl
private theorem chk_r_68 :
    checkRowMulC matW_68 matVT matU_68 = true := rfl
private theorem chk_r_69 :
    checkRowMulC matW_69 matVT matU_69 = true := rfl
private theorem chk_r_70 :
    checkRowMulC matW_70 matVT matU_70 = true := rfl
private theorem chk_r_71 :
    checkRowMulC matW_71 matVT matU_71 = true := rfl
private theorem chk_r_72 :
    checkRowMulC matW_72 matVT matU_72 = true := rfl
private theorem chk_r_73 :
    checkRowMulC matW_73 matVT matU_73 = true := rfl
private theorem chk_r_74 :
    checkRowMulC matW_74 matVT matU_74 = true := rfl
private theorem chk_r_75 :
    checkRowMulC matW_75 matVT matU_75 = true := rfl
private theorem chk_r_76 :
    checkRowMulC matW_76 matVT matU_76 = true := rfl
private theorem chk_r_77 :
    checkRowMulC matW_77 matVT matU_77 = true := rfl
private theorem chk_r_78 :
    checkRowMulC matW_78 matVT matU_78 = true := rfl
private theorem chk_r_79 :
    checkRowMulC matW_79 matVT matU_79 = true := rfl
private theorem chk_r_80 :
    checkRowMulC matW_80 matVT matU_80 = true := rfl
private theorem chk_r_81 :
    checkRowMulC matW_81 matVT matU_81 = true := rfl
private theorem chk_r_82 :
    checkRowMulC matW_82 matVT matU_82 = true := rfl
private theorem chk_r_83 :
    checkRowMulC matW_83 matVT matU_83 = true := rfl
private theorem chk_r_84 :
    checkRowMulC matW_84 matVT matU_84 = true := rfl
private theorem chk_r_85 :
    checkRowMulC matW_85 matVT matU_85 = true := rfl
private theorem chk_r_86 :
    checkRowMulC matW_86 matVT matU_86 = true := rfl
private theorem chk_r_87 :
    checkRowMulC matW_87 matVT matU_87 = true := rfl
theorem chk_mul_U_3 :
    checkBlockMulC matVT matW_b3 matU_b3 = true :=
  blk_cons chk_r_66 (blk_cons chk_r_67 (blk_cons chk_r_68 (blk_cons chk_r_69 (
    blk_cons chk_r_70 (blk_cons chk_r_71 (blk_cons chk_r_72 (blk_cons chk_r_73 (
    blk_cons chk_r_74 (blk_cons chk_r_75 (blk_cons chk_r_76 (blk_cons chk_r_77 (
    blk_cons chk_r_78 (blk_cons chk_r_79 (blk_cons chk_r_80 (blk_cons chk_r_81 (
    blk_cons chk_r_82 (blk_cons chk_r_83 (blk_cons chk_r_84 (blk_cons chk_r_85 (
    blk_cons chk_r_86 (blk_cons chk_r_87 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUb
