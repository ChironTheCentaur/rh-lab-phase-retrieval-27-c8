/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

/-!
# Lyapunov Matrix-Product Verification — `T₁ = UJW · MV` (Blocks 4–5)

Per-row `checkRowMulC` pure-kernel `rfl` verification under default heartbeat limits, assembled
into block-level `checkBlockMulC` certificates for row-blocks `4..5`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1c

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b

private lemma blk_cons {colsB : CMat} {rA rC : CVec Int} {rAs rCs : List (CVec Int)}
    (h1 : checkRowMulC rA colsB rC = true) (h2 : checkBlockMulC colsB rAs rCs = true) :
    checkBlockMulC colsB (rA :: rAs) (rC :: rCs) = true := by
  unfold checkBlockMulC; rw [h1]; exact h2

private theorem chk_r_88 :
    checkRowMulC matUJW_88 matMVT matT1_88 = true := rfl
private theorem chk_r_89 :
    checkRowMulC matUJW_89 matMVT matT1_89 = true := rfl
private theorem chk_r_90 :
    checkRowMulC matUJW_90 matMVT matT1_90 = true := rfl
private theorem chk_r_91 :
    checkRowMulC matUJW_91 matMVT matT1_91 = true := rfl
private theorem chk_r_92 :
    checkRowMulC matUJW_92 matMVT matT1_92 = true := rfl
private theorem chk_r_93 :
    checkRowMulC matUJW_93 matMVT matT1_93 = true := rfl
private theorem chk_r_94 :
    checkRowMulC matUJW_94 matMVT matT1_94 = true := rfl
private theorem chk_r_95 :
    checkRowMulC matUJW_95 matMVT matT1_95 = true := rfl
private theorem chk_r_96 :
    checkRowMulC matUJW_96 matMVT matT1_96 = true := rfl
private theorem chk_r_97 :
    checkRowMulC matUJW_97 matMVT matT1_97 = true := rfl
private theorem chk_r_98 :
    checkRowMulC matUJW_98 matMVT matT1_98 = true := rfl
private theorem chk_r_99 :
    checkRowMulC matUJW_99 matMVT matT1_99 = true := rfl
private theorem chk_r_100 :
    checkRowMulC matUJW_100 matMVT matT1_100 = true := rfl
private theorem chk_r_101 :
    checkRowMulC matUJW_101 matMVT matT1_101 = true := rfl
private theorem chk_r_102 :
    checkRowMulC matUJW_102 matMVT matT1_102 = true := rfl
private theorem chk_r_103 :
    checkRowMulC matUJW_103 matMVT matT1_103 = true := rfl
private theorem chk_r_104 :
    checkRowMulC matUJW_104 matMVT matT1_104 = true := rfl
private theorem chk_r_105 :
    checkRowMulC matUJW_105 matMVT matT1_105 = true := rfl
private theorem chk_r_106 :
    checkRowMulC matUJW_106 matMVT matT1_106 = true := rfl
private theorem chk_r_107 :
    checkRowMulC matUJW_107 matMVT matT1_107 = true := rfl
private theorem chk_r_108 :
    checkRowMulC matUJW_108 matMVT matT1_108 = true := rfl
private theorem chk_r_109 :
    checkRowMulC matUJW_109 matMVT matT1_109 = true := rfl
theorem chk_mul_T1_4 :
    checkBlockMulC matMVT matUJW_b4 matT1_b4 = true :=
  blk_cons chk_r_88 (blk_cons chk_r_89 (blk_cons chk_r_90 (blk_cons chk_r_91 (
    blk_cons chk_r_92 (blk_cons chk_r_93 (blk_cons chk_r_94 (blk_cons chk_r_95 (
    blk_cons chk_r_96 (blk_cons chk_r_97 (blk_cons chk_r_98 (blk_cons chk_r_99 (
    blk_cons chk_r_100 (blk_cons chk_r_101 (blk_cons chk_r_102 (blk_cons chk_r_103 (
    blk_cons chk_r_104 (blk_cons chk_r_105 (blk_cons chk_r_106 (blk_cons chk_r_107 (
    blk_cons chk_r_108 (blk_cons chk_r_109 rfl)))))))))))))))))))))

private theorem chk_r_110 :
    checkRowMulC matUJW_110 matMVT matT1_110 = true := rfl
private theorem chk_r_111 :
    checkRowMulC matUJW_111 matMVT matT1_111 = true := rfl
private theorem chk_r_112 :
    checkRowMulC matUJW_112 matMVT matT1_112 = true := rfl
private theorem chk_r_113 :
    checkRowMulC matUJW_113 matMVT matT1_113 = true := rfl
private theorem chk_r_114 :
    checkRowMulC matUJW_114 matMVT matT1_114 = true := rfl
private theorem chk_r_115 :
    checkRowMulC matUJW_115 matMVT matT1_115 = true := rfl
private theorem chk_r_116 :
    checkRowMulC matUJW_116 matMVT matT1_116 = true := rfl
private theorem chk_r_117 :
    checkRowMulC matUJW_117 matMVT matT1_117 = true := rfl
private theorem chk_r_118 :
    checkRowMulC matUJW_118 matMVT matT1_118 = true := rfl
private theorem chk_r_119 :
    checkRowMulC matUJW_119 matMVT matT1_119 = true := rfl
private theorem chk_r_120 :
    checkRowMulC matUJW_120 matMVT matT1_120 = true := rfl
private theorem chk_r_121 :
    checkRowMulC matUJW_121 matMVT matT1_121 = true := rfl
private theorem chk_r_122 :
    checkRowMulC matUJW_122 matMVT matT1_122 = true := rfl
private theorem chk_r_123 :
    checkRowMulC matUJW_123 matMVT matT1_123 = true := rfl
private theorem chk_r_124 :
    checkRowMulC matUJW_124 matMVT matT1_124 = true := rfl
private theorem chk_r_125 :
    checkRowMulC matUJW_125 matMVT matT1_125 = true := rfl
private theorem chk_r_126 :
    checkRowMulC matUJW_126 matMVT matT1_126 = true := rfl
private theorem chk_r_127 :
    checkRowMulC matUJW_127 matMVT matT1_127 = true := rfl
private theorem chk_r_128 :
    checkRowMulC matUJW_128 matMVT matT1_128 = true := rfl
private theorem chk_r_129 :
    checkRowMulC matUJW_129 matMVT matT1_129 = true := rfl
private theorem chk_r_130 :
    checkRowMulC matUJW_130 matMVT matT1_130 = true := rfl
private theorem chk_r_131 :
    checkRowMulC matUJW_131 matMVT matT1_131 = true := rfl
theorem chk_mul_T1_5 :
    checkBlockMulC matMVT matUJW_b5 matT1_b5 = true :=
  blk_cons chk_r_110 (blk_cons chk_r_111 (blk_cons chk_r_112 (blk_cons chk_r_113 (
    blk_cons chk_r_114 (blk_cons chk_r_115 (blk_cons chk_r_116 (blk_cons chk_r_117 (
    blk_cons chk_r_118 (blk_cons chk_r_119 (blk_cons chk_r_120 (blk_cons chk_r_121 (
    blk_cons chk_r_122 (blk_cons chk_r_123 (blk_cons chk_r_124 (blk_cons chk_r_125 (
    blk_cons chk_r_126 (blk_cons chk_r_127 (blk_cons chk_r_128 (blk_cons chk_r_129 (
    blk_cons chk_r_130 (blk_cons chk_r_131 rfl)))))))))))))))))))))

end PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1c
