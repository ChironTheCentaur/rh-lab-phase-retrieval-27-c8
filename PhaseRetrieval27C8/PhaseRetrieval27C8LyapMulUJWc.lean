/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

/-!
# Lyapunov Matrix-Product Verification — `UJW = Uᵀ J · W` (Blocks 4–5)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `4..5`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWc

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_88 :
    checkRowMulC (applyJRightC matUT_88) matWT matUJW_88 = true := rfl
private theorem chk_r_89 :
    checkRowMulC (applyJRightC matUT_89) matWT matUJW_89 = true := rfl
private theorem chk_r_90 :
    checkRowMulC (applyJRightC matUT_90) matWT matUJW_90 = true := rfl
private theorem chk_r_91 :
    checkRowMulC (applyJRightC matUT_91) matWT matUJW_91 = true := rfl
private theorem chk_r_92 :
    checkRowMulC (applyJRightC matUT_92) matWT matUJW_92 = true := rfl
private theorem chk_r_93 :
    checkRowMulC (applyJRightC matUT_93) matWT matUJW_93 = true := rfl
private theorem chk_r_94 :
    checkRowMulC (applyJRightC matUT_94) matWT matUJW_94 = true := rfl
private theorem chk_r_95 :
    checkRowMulC (applyJRightC matUT_95) matWT matUJW_95 = true := rfl
private theorem chk_r_96 :
    checkRowMulC (applyJRightC matUT_96) matWT matUJW_96 = true := rfl
private theorem chk_r_97 :
    checkRowMulC (applyJRightC matUT_97) matWT matUJW_97 = true := rfl
private theorem chk_r_98 :
    checkRowMulC (applyJRightC matUT_98) matWT matUJW_98 = true := rfl
private theorem chk_r_99 :
    checkRowMulC (applyJRightC matUT_99) matWT matUJW_99 = true := rfl
private theorem chk_r_100 :
    checkRowMulC (applyJRightC matUT_100) matWT matUJW_100 = true := rfl
private theorem chk_r_101 :
    checkRowMulC (applyJRightC matUT_101) matWT matUJW_101 = true := rfl
private theorem chk_r_102 :
    checkRowMulC (applyJRightC matUT_102) matWT matUJW_102 = true := rfl
private theorem chk_r_103 :
    checkRowMulC (applyJRightC matUT_103) matWT matUJW_103 = true := rfl
private theorem chk_r_104 :
    checkRowMulC (applyJRightC matUT_104) matWT matUJW_104 = true := rfl
private theorem chk_r_105 :
    checkRowMulC (applyJRightC matUT_105) matWT matUJW_105 = true := rfl
private theorem chk_r_106 :
    checkRowMulC (applyJRightC matUT_106) matWT matUJW_106 = true := rfl
private theorem chk_r_107 :
    checkRowMulC (applyJRightC matUT_107) matWT matUJW_107 = true := rfl
private theorem chk_r_108 :
    checkRowMulC (applyJRightC matUT_108) matWT matUJW_108 = true := rfl
private theorem chk_r_109 :
    checkRowMulC (applyJRightC matUT_109) matWT matUJW_109 = true := rfl
theorem chk_mul_UJW_4 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 4 []) matUJW_b4 = true :=
  blk_cons chk_r_88 (blk_cons chk_r_89 (blk_cons chk_r_90 (blk_cons chk_r_91 (
    blk_cons chk_r_92 (blk_cons chk_r_93 (blk_cons chk_r_94 (blk_cons chk_r_95 (
    blk_cons chk_r_96 (blk_cons chk_r_97 (blk_cons chk_r_98 (blk_cons chk_r_99 (
    blk_cons chk_r_100 (blk_cons chk_r_101 (blk_cons chk_r_102 (blk_cons chk_r_103 (
    blk_cons chk_r_104 (blk_cons chk_r_105 (blk_cons chk_r_106 (blk_cons chk_r_107 (
    blk_cons chk_r_108 (blk_cons chk_r_109 rfl)))))))))))))))))))))

private theorem chk_r_110 :
    checkRowMulC (applyJRightC matUT_110) matWT matUJW_110 = true := rfl
private theorem chk_r_111 :
    checkRowMulC (applyJRightC matUT_111) matWT matUJW_111 = true := rfl
private theorem chk_r_112 :
    checkRowMulC (applyJRightC matUT_112) matWT matUJW_112 = true := rfl
private theorem chk_r_113 :
    checkRowMulC (applyJRightC matUT_113) matWT matUJW_113 = true := rfl
private theorem chk_r_114 :
    checkRowMulC (applyJRightC matUT_114) matWT matUJW_114 = true := rfl
private theorem chk_r_115 :
    checkRowMulC (applyJRightC matUT_115) matWT matUJW_115 = true := rfl
private theorem chk_r_116 :
    checkRowMulC (applyJRightC matUT_116) matWT matUJW_116 = true := rfl
private theorem chk_r_117 :
    checkRowMulC (applyJRightC matUT_117) matWT matUJW_117 = true := rfl
private theorem chk_r_118 :
    checkRowMulC (applyJRightC matUT_118) matWT matUJW_118 = true := rfl
private theorem chk_r_119 :
    checkRowMulC (applyJRightC matUT_119) matWT matUJW_119 = true := rfl
private theorem chk_r_120 :
    checkRowMulC (applyJRightC matUT_120) matWT matUJW_120 = true := rfl
private theorem chk_r_121 :
    checkRowMulC (applyJRightC matUT_121) matWT matUJW_121 = true := rfl
private theorem chk_r_122 :
    checkRowMulC (applyJRightC matUT_122) matWT matUJW_122 = true := rfl
private theorem chk_r_123 :
    checkRowMulC (applyJRightC matUT_123) matWT matUJW_123 = true := rfl
private theorem chk_r_124 :
    checkRowMulC (applyJRightC matUT_124) matWT matUJW_124 = true := rfl
private theorem chk_r_125 :
    checkRowMulC (applyJRightC matUT_125) matWT matUJW_125 = true := rfl
private theorem chk_r_126 :
    checkRowMulC (applyJRightC matUT_126) matWT matUJW_126 = true := rfl
private theorem chk_r_127 :
    checkRowMulC (applyJRightC matUT_127) matWT matUJW_127 = true := rfl
private theorem chk_r_128 :
    checkRowMulC (applyJRightC matUT_128) matWT matUJW_128 = true := rfl
private theorem chk_r_129 :
    checkRowMulC (applyJRightC matUT_129) matWT matUJW_129 = true := rfl
private theorem chk_r_130 :
    checkRowMulC (applyJRightC matUT_130) matWT matUJW_130 = true := rfl
private theorem chk_r_131 :
    checkRowMulC (applyJRightC matUT_131) matWT matUJW_131 = true := rfl
theorem chk_mul_UJW_5 :
    checkBlockMulC matWT ((buildUJRowsC matUT).getD 5 []) matUJW_b5 = true :=
  blk_cons chk_r_110 (blk_cons chk_r_111 (blk_cons chk_r_112 (blk_cons chk_r_113 (
    blk_cons chk_r_114 (blk_cons chk_r_115 (blk_cons chk_r_116 (blk_cons chk_r_117 (
    blk_cons chk_r_118 (blk_cons chk_r_119 (blk_cons chk_r_120 (blk_cons chk_r_121 (
    blk_cons chk_r_122 (blk_cons chk_r_123 (blk_cons chk_r_124 (blk_cons chk_r_125 (
    blk_cons chk_r_126 (blk_cons chk_r_127 (blk_cons chk_r_128 (blk_cons chk_r_129 (
    blk_cons chk_r_130 (blk_cons chk_r_131 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWc
