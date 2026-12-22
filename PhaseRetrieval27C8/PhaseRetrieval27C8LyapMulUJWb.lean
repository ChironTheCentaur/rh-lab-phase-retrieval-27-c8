/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

/-!
# Lyapunov Matrix-Product Verification — `UJW = Uᵀ J · W` (Blocks 2–3)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `2..3`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWb

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_44 :
    checkRowMulC (applyJRightC matUT_44) matWT matUJW_44 = true := rfl
private theorem chk_r_45 :
    checkRowMulC (applyJRightC matUT_45) matWT matUJW_45 = true := rfl
private theorem chk_r_46 :
    checkRowMulC (applyJRightC matUT_46) matWT matUJW_46 = true := rfl
private theorem chk_r_47 :
    checkRowMulC (applyJRightC matUT_47) matWT matUJW_47 = true := rfl
private theorem chk_r_48 :
    checkRowMulC (applyJRightC matUT_48) matWT matUJW_48 = true := rfl
private theorem chk_r_49 :
    checkRowMulC (applyJRightC matUT_49) matWT matUJW_49 = true := rfl
private theorem chk_r_50 :
    checkRowMulC (applyJRightC matUT_50) matWT matUJW_50 = true := rfl
private theorem chk_r_51 :
    checkRowMulC (applyJRightC matUT_51) matWT matUJW_51 = true := rfl
private theorem chk_r_52 :
    checkRowMulC (applyJRightC matUT_52) matWT matUJW_52 = true := rfl
private theorem chk_r_53 :
    checkRowMulC (applyJRightC matUT_53) matWT matUJW_53 = true := rfl
private theorem chk_r_54 :
    checkRowMulC (applyJRightC matUT_54) matWT matUJW_54 = true := rfl
private theorem chk_r_55 :
    checkRowMulC (applyJRightC matUT_55) matWT matUJW_55 = true := rfl
private theorem chk_r_56 :
    checkRowMulC (applyJRightC matUT_56) matWT matUJW_56 = true := rfl
private theorem chk_r_57 :
    checkRowMulC (applyJRightC matUT_57) matWT matUJW_57 = true := rfl
private theorem chk_r_58 :
    checkRowMulC (applyJRightC matUT_58) matWT matUJW_58 = true := rfl
private theorem chk_r_59 :
    checkRowMulC (applyJRightC matUT_59) matWT matUJW_59 = true := rfl
private theorem chk_r_60 :
    checkRowMulC (applyJRightC matUT_60) matWT matUJW_60 = true := rfl
private theorem chk_r_61 :
    checkRowMulC (applyJRightC matUT_61) matWT matUJW_61 = true := rfl
private theorem chk_r_62 :
    checkRowMulC (applyJRightC matUT_62) matWT matUJW_62 = true := rfl
private theorem chk_r_63 :
    checkRowMulC (applyJRightC matUT_63) matWT matUJW_63 = true := rfl
private theorem chk_r_64 :
    checkRowMulC (applyJRightC matUT_64) matWT matUJW_64 = true := rfl
private theorem chk_r_65 :
    checkRowMulC (applyJRightC matUT_65) matWT matUJW_65 = true := rfl
theorem chk_mul_UJW_2 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 2 []) matUJW_b2 = true :=
  blk_cons chk_r_44 (blk_cons chk_r_45 (blk_cons chk_r_46 (blk_cons chk_r_47 (
    blk_cons chk_r_48 (blk_cons chk_r_49 (blk_cons chk_r_50 (blk_cons chk_r_51 (
    blk_cons chk_r_52 (blk_cons chk_r_53 (blk_cons chk_r_54 (blk_cons chk_r_55 (
    blk_cons chk_r_56 (blk_cons chk_r_57 (blk_cons chk_r_58 (blk_cons chk_r_59 (
    blk_cons chk_r_60 (blk_cons chk_r_61 (blk_cons chk_r_62 (blk_cons chk_r_63 (
    blk_cons chk_r_64 (blk_cons chk_r_65 rfl)))))))))))))))))))))

private theorem chk_r_66 :
    checkRowMulC (applyJRightC matUT_66) matWT matUJW_66 = true := rfl
private theorem chk_r_67 :
    checkRowMulC (applyJRightC matUT_67) matWT matUJW_67 = true := rfl
private theorem chk_r_68 :
    checkRowMulC (applyJRightC matUT_68) matWT matUJW_68 = true := rfl
private theorem chk_r_69 :
    checkRowMulC (applyJRightC matUT_69) matWT matUJW_69 = true := rfl
private theorem chk_r_70 :
    checkRowMulC (applyJRightC matUT_70) matWT matUJW_70 = true := rfl
private theorem chk_r_71 :
    checkRowMulC (applyJRightC matUT_71) matWT matUJW_71 = true := rfl
private theorem chk_r_72 :
    checkRowMulC (applyJRightC matUT_72) matWT matUJW_72 = true := rfl
private theorem chk_r_73 :
    checkRowMulC (applyJRightC matUT_73) matWT matUJW_73 = true := rfl
private theorem chk_r_74 :
    checkRowMulC (applyJRightC matUT_74) matWT matUJW_74 = true := rfl
private theorem chk_r_75 :
    checkRowMulC (applyJRightC matUT_75) matWT matUJW_75 = true := rfl
private theorem chk_r_76 :
    checkRowMulC (applyJRightC matUT_76) matWT matUJW_76 = true := rfl
private theorem chk_r_77 :
    checkRowMulC (applyJRightC matUT_77) matWT matUJW_77 = true := rfl
private theorem chk_r_78 :
    checkRowMulC (applyJRightC matUT_78) matWT matUJW_78 = true := rfl
private theorem chk_r_79 :
    checkRowMulC (applyJRightC matUT_79) matWT matUJW_79 = true := rfl
private theorem chk_r_80 :
    checkRowMulC (applyJRightC matUT_80) matWT matUJW_80 = true := rfl
private theorem chk_r_81 :
    checkRowMulC (applyJRightC matUT_81) matWT matUJW_81 = true := rfl
private theorem chk_r_82 :
    checkRowMulC (applyJRightC matUT_82) matWT matUJW_82 = true := rfl
private theorem chk_r_83 :
    checkRowMulC (applyJRightC matUT_83) matWT matUJW_83 = true := rfl
private theorem chk_r_84 :
    checkRowMulC (applyJRightC matUT_84) matWT matUJW_84 = true := rfl
private theorem chk_r_85 :
    checkRowMulC (applyJRightC matUT_85) matWT matUJW_85 = true := rfl
private theorem chk_r_86 :
    checkRowMulC (applyJRightC matUT_86) matWT matUJW_86 = true := rfl
private theorem chk_r_87 :
    checkRowMulC (applyJRightC matUT_87) matWT matUJW_87 = true := rfl
theorem chk_mul_UJW_3 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 3 []) matUJW_b3 = true :=
  blk_cons chk_r_66 (blk_cons chk_r_67 (blk_cons chk_r_68 (blk_cons chk_r_69 (
    blk_cons chk_r_70 (blk_cons chk_r_71 (blk_cons chk_r_72 (blk_cons chk_r_73 (
    blk_cons chk_r_74 (blk_cons chk_r_75 (blk_cons chk_r_76 (blk_cons chk_r_77 (
    blk_cons chk_r_78 (blk_cons chk_r_79 (blk_cons chk_r_80 (blk_cons chk_r_81 (
    blk_cons chk_r_82 (blk_cons chk_r_83 (blk_cons chk_r_84 (blk_cons chk_r_85 (
    blk_cons chk_r_86 (blk_cons chk_r_87 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWb
