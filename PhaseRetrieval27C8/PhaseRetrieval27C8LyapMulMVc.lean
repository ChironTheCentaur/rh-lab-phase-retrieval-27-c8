/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

/-!
# Lyapunov Matrix-Product Verification — `MV = M_hat · V` (Blocks 4–5)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `4..5`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVc

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_88 :
    checkRowMulC matMhat_88 matVT matMV_88 = true := rfl
private theorem chk_r_89 :
    checkRowMulC matMhat_89 matVT matMV_89 = true := rfl
private theorem chk_r_90 :
    checkRowMulC matMhat_90 matVT matMV_90 = true := rfl
private theorem chk_r_91 :
    checkRowMulC matMhat_91 matVT matMV_91 = true := rfl
private theorem chk_r_92 :
    checkRowMulC matMhat_92 matVT matMV_92 = true := rfl
private theorem chk_r_93 :
    checkRowMulC matMhat_93 matVT matMV_93 = true := rfl
private theorem chk_r_94 :
    checkRowMulC matMhat_94 matVT matMV_94 = true := rfl
private theorem chk_r_95 :
    checkRowMulC matMhat_95 matVT matMV_95 = true := rfl
private theorem chk_r_96 :
    checkRowMulC matMhat_96 matVT matMV_96 = true := rfl
private theorem chk_r_97 :
    checkRowMulC matMhat_97 matVT matMV_97 = true := rfl
private theorem chk_r_98 :
    checkRowMulC matMhat_98 matVT matMV_98 = true := rfl
private theorem chk_r_99 :
    checkRowMulC matMhat_99 matVT matMV_99 = true := rfl
private theorem chk_r_100 :
    checkRowMulC matMhat_100 matVT matMV_100 = true := rfl
private theorem chk_r_101 :
    checkRowMulC matMhat_101 matVT matMV_101 = true := rfl
private theorem chk_r_102 :
    checkRowMulC matMhat_102 matVT matMV_102 = true := rfl
private theorem chk_r_103 :
    checkRowMulC matMhat_103 matVT matMV_103 = true := rfl
private theorem chk_r_104 :
    checkRowMulC matMhat_104 matVT matMV_104 = true := rfl
private theorem chk_r_105 :
    checkRowMulC matMhat_105 matVT matMV_105 = true := rfl
private theorem chk_r_106 :
    checkRowMulC matMhat_106 matVT matMV_106 = true := rfl
private theorem chk_r_107 :
    checkRowMulC matMhat_107 matVT matMV_107 = true := rfl
private theorem chk_r_108 :
    checkRowMulC matMhat_108 matVT matMV_108 = true := rfl
private theorem chk_r_109 :
    checkRowMulC matMhat_109 matVT matMV_109 = true := rfl
theorem chk_mul_MV_4 :
    checkBlockMulC matVT matMhat_b4 matMV_b4 = true :=
  blk_cons chk_r_88 (blk_cons chk_r_89 (blk_cons chk_r_90 (blk_cons chk_r_91 (
    blk_cons chk_r_92 (blk_cons chk_r_93 (blk_cons chk_r_94 (blk_cons chk_r_95 (
    blk_cons chk_r_96 (blk_cons chk_r_97 (blk_cons chk_r_98 (blk_cons chk_r_99 (
    blk_cons chk_r_100 (blk_cons chk_r_101 (blk_cons chk_r_102 (blk_cons chk_r_103 (
    blk_cons chk_r_104 (blk_cons chk_r_105 (blk_cons chk_r_106 (blk_cons chk_r_107 (
    blk_cons chk_r_108 (blk_cons chk_r_109 rfl)))))))))))))))))))))

private theorem chk_r_110 :
    checkRowMulC matMhat_110 matVT matMV_110 = true := rfl
private theorem chk_r_111 :
    checkRowMulC matMhat_111 matVT matMV_111 = true := rfl
private theorem chk_r_112 :
    checkRowMulC matMhat_112 matVT matMV_112 = true := rfl
private theorem chk_r_113 :
    checkRowMulC matMhat_113 matVT matMV_113 = true := rfl
private theorem chk_r_114 :
    checkRowMulC matMhat_114 matVT matMV_114 = true := rfl
private theorem chk_r_115 :
    checkRowMulC matMhat_115 matVT matMV_115 = true := rfl
private theorem chk_r_116 :
    checkRowMulC matMhat_116 matVT matMV_116 = true := rfl
private theorem chk_r_117 :
    checkRowMulC matMhat_117 matVT matMV_117 = true := rfl
private theorem chk_r_118 :
    checkRowMulC matMhat_118 matVT matMV_118 = true := rfl
private theorem chk_r_119 :
    checkRowMulC matMhat_119 matVT matMV_119 = true := rfl
private theorem chk_r_120 :
    checkRowMulC matMhat_120 matVT matMV_120 = true := rfl
private theorem chk_r_121 :
    checkRowMulC matMhat_121 matVT matMV_121 = true := rfl
private theorem chk_r_122 :
    checkRowMulC matMhat_122 matVT matMV_122 = true := rfl
private theorem chk_r_123 :
    checkRowMulC matMhat_123 matVT matMV_123 = true := rfl
private theorem chk_r_124 :
    checkRowMulC matMhat_124 matVT matMV_124 = true := rfl
private theorem chk_r_125 :
    checkRowMulC matMhat_125 matVT matMV_125 = true := rfl
private theorem chk_r_126 :
    checkRowMulC matMhat_126 matVT matMV_126 = true := rfl
private theorem chk_r_127 :
    checkRowMulC matMhat_127 matVT matMV_127 = true := rfl
private theorem chk_r_128 :
    checkRowMulC matMhat_128 matVT matMV_128 = true := rfl
private theorem chk_r_129 :
    checkRowMulC matMhat_129 matVT matMV_129 = true := rfl
private theorem chk_r_130 :
    checkRowMulC matMhat_130 matVT matMV_130 = true := rfl
private theorem chk_r_131 :
    checkRowMulC matMhat_131 matVT matMV_131 = true := rfl
theorem chk_mul_MV_5 :
    checkBlockMulC matVT matMhat_b5 matMV_b5 = true :=
  blk_cons chk_r_110 (blk_cons chk_r_111 (blk_cons chk_r_112 (blk_cons chk_r_113 (
    blk_cons chk_r_114 (blk_cons chk_r_115 (blk_cons chk_r_116 (blk_cons chk_r_117 (
    blk_cons chk_r_118 (blk_cons chk_r_119 (blk_cons chk_r_120 (blk_cons chk_r_121 (
    blk_cons chk_r_122 (blk_cons chk_r_123 (blk_cons chk_r_124 (blk_cons chk_r_125 (
    blk_cons chk_r_126 (blk_cons chk_r_127 (blk_cons chk_r_128 (blk_cons chk_r_129 (
    blk_cons chk_r_130 (blk_cons chk_r_131 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVc
