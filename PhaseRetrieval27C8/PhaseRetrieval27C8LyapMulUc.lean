/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

/-!
# Lyapunov Matrix-Product Verification — `U = W · V` (Blocks 4–5)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `4..5`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUc

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_88 :
    checkRowMulC matW_88 matVT matU_88 = true := rfl
private theorem chk_r_89 :
    checkRowMulC matW_89 matVT matU_89 = true := rfl
private theorem chk_r_90 :
    checkRowMulC matW_90 matVT matU_90 = true := rfl
private theorem chk_r_91 :
    checkRowMulC matW_91 matVT matU_91 = true := rfl
private theorem chk_r_92 :
    checkRowMulC matW_92 matVT matU_92 = true := rfl
private theorem chk_r_93 :
    checkRowMulC matW_93 matVT matU_93 = true := rfl
private theorem chk_r_94 :
    checkRowMulC matW_94 matVT matU_94 = true := rfl
private theorem chk_r_95 :
    checkRowMulC matW_95 matVT matU_95 = true := rfl
private theorem chk_r_96 :
    checkRowMulC matW_96 matVT matU_96 = true := rfl
private theorem chk_r_97 :
    checkRowMulC matW_97 matVT matU_97 = true := rfl
private theorem chk_r_98 :
    checkRowMulC matW_98 matVT matU_98 = true := rfl
private theorem chk_r_99 :
    checkRowMulC matW_99 matVT matU_99 = true := rfl
private theorem chk_r_100 :
    checkRowMulC matW_100 matVT matU_100 = true := rfl
private theorem chk_r_101 :
    checkRowMulC matW_101 matVT matU_101 = true := rfl
private theorem chk_r_102 :
    checkRowMulC matW_102 matVT matU_102 = true := rfl
private theorem chk_r_103 :
    checkRowMulC matW_103 matVT matU_103 = true := rfl
private theorem chk_r_104 :
    checkRowMulC matW_104 matVT matU_104 = true := rfl
private theorem chk_r_105 :
    checkRowMulC matW_105 matVT matU_105 = true := rfl
private theorem chk_r_106 :
    checkRowMulC matW_106 matVT matU_106 = true := rfl
private theorem chk_r_107 :
    checkRowMulC matW_107 matVT matU_107 = true := rfl
private theorem chk_r_108 :
    checkRowMulC matW_108 matVT matU_108 = true := rfl
private theorem chk_r_109 :
    checkRowMulC matW_109 matVT matU_109 = true := rfl
theorem chk_mul_U_4 :
    checkBlockMulC matVT matW_b4 matU_b4 = true :=
  blk_cons chk_r_88 (blk_cons chk_r_89 (blk_cons chk_r_90 (blk_cons chk_r_91 (
    blk_cons chk_r_92 (blk_cons chk_r_93 (blk_cons chk_r_94 (blk_cons chk_r_95 (
    blk_cons chk_r_96 (blk_cons chk_r_97 (blk_cons chk_r_98 (blk_cons chk_r_99 (
    blk_cons chk_r_100 (blk_cons chk_r_101 (blk_cons chk_r_102 (blk_cons chk_r_103 (
    blk_cons chk_r_104 (blk_cons chk_r_105 (blk_cons chk_r_106 (blk_cons chk_r_107 (
    blk_cons chk_r_108 (blk_cons chk_r_109 rfl)))))))))))))))))))))

private theorem chk_r_110 :
    checkRowMulC matW_110 matVT matU_110 = true := rfl
private theorem chk_r_111 :
    checkRowMulC matW_111 matVT matU_111 = true := rfl
private theorem chk_r_112 :
    checkRowMulC matW_112 matVT matU_112 = true := rfl
private theorem chk_r_113 :
    checkRowMulC matW_113 matVT matU_113 = true := rfl
private theorem chk_r_114 :
    checkRowMulC matW_114 matVT matU_114 = true := rfl
private theorem chk_r_115 :
    checkRowMulC matW_115 matVT matU_115 = true := rfl
private theorem chk_r_116 :
    checkRowMulC matW_116 matVT matU_116 = true := rfl
private theorem chk_r_117 :
    checkRowMulC matW_117 matVT matU_117 = true := rfl
private theorem chk_r_118 :
    checkRowMulC matW_118 matVT matU_118 = true := rfl
private theorem chk_r_119 :
    checkRowMulC matW_119 matVT matU_119 = true := rfl
private theorem chk_r_120 :
    checkRowMulC matW_120 matVT matU_120 = true := rfl
private theorem chk_r_121 :
    checkRowMulC matW_121 matVT matU_121 = true := rfl
private theorem chk_r_122 :
    checkRowMulC matW_122 matVT matU_122 = true := rfl
private theorem chk_r_123 :
    checkRowMulC matW_123 matVT matU_123 = true := rfl
private theorem chk_r_124 :
    checkRowMulC matW_124 matVT matU_124 = true := rfl
private theorem chk_r_125 :
    checkRowMulC matW_125 matVT matU_125 = true := rfl
private theorem chk_r_126 :
    checkRowMulC matW_126 matVT matU_126 = true := rfl
private theorem chk_r_127 :
    checkRowMulC matW_127 matVT matU_127 = true := rfl
private theorem chk_r_128 :
    checkRowMulC matW_128 matVT matU_128 = true := rfl
private theorem chk_r_129 :
    checkRowMulC matW_129 matVT matU_129 = true := rfl
private theorem chk_r_130 :
    checkRowMulC matW_130 matVT matU_130 = true := rfl
private theorem chk_r_131 :
    checkRowMulC matW_131 matVT matU_131 = true := rfl
theorem chk_mul_U_5 :
    checkBlockMulC matVT matW_b5 matU_b5 = true :=
  blk_cons chk_r_110 (blk_cons chk_r_111 (blk_cons chk_r_112 (blk_cons chk_r_113 (
    blk_cons chk_r_114 (blk_cons chk_r_115 (blk_cons chk_r_116 (blk_cons chk_r_117 (
    blk_cons chk_r_118 (blk_cons chk_r_119 (blk_cons chk_r_120 (blk_cons chk_r_121 (
    blk_cons chk_r_122 (blk_cons chk_r_123 (blk_cons chk_r_124 (blk_cons chk_r_125 (
    blk_cons chk_r_126 (blk_cons chk_r_127 (blk_cons chk_r_128 (blk_cons chk_r_129 (
    blk_cons chk_r_130 (blk_cons chk_r_131 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUc
