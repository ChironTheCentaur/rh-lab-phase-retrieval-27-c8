/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import PhaseRetrieval27C8.PhaseRetrieval27C8GB12
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUa
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVa
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWa
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1a
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUb
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVb
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWb
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1b
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUc
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVc
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWc
public import PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1c

import Mathlib.Tactic.FinCases

/-!
# Interval-Rounded Skew-Symmetric Lyapunov Refutation (`n = 132 = C₆`)

Combines the `60` certified `M_{b₇}` Gröbner basis rows from `PhaseRetrieval27C8GB12`
with the chunked (`6 × 22`) `132 × 132` Lyapunov certificate (`PhaseRetrieval27C8LyapData1`–`3b`
and `PhaseRetrieval27C8LyapMul*`) via `lyapunov_chunked_no_real_sol`, proving `ah50_no_real_sol`.
-/

set_option autoImplicit false

@[expose] public section

namespace PhaseRetrieval27C8.PhaseRetrieval27C8Lyap

open PhaseRetrieval27C8.PhaseRetrievalCertEngine
open PhaseRetrieval27C8.PhaseRetrieval27C8Engine
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData1
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData2b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapData3b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUa
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVa
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWa
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1a
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUb
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVb
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWb
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1b
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUc
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulMVc
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulUJWc
open PhaseRetrieval27C8.PhaseRetrieval27C8LyapMulT1c
open PhaseRetrieval27C8.PhaseRetrieval27C8GB1
open PhaseRetrieval27C8.PhaseRetrieval27C8GB2
open PhaseRetrieval27C8.PhaseRetrieval27C8GB3
open PhaseRetrieval27C8.PhaseRetrieval27C8GB4
open PhaseRetrieval27C8.PhaseRetrieval27C8GB5
open PhaseRetrieval27C8.PhaseRetrieval27C8GB6
open PhaseRetrieval27C8.PhaseRetrieval27C8GB7
open PhaseRetrieval27C8.PhaseRetrieval27C8GB8
open PhaseRetrieval27C8.PhaseRetrieval27C8GB9
open PhaseRetrieval27C8.PhaseRetrieval27C8GB10
open PhaseRetrieval27C8.PhaseRetrieval27C8GB11
open PhaseRetrieval27C8.PhaseRetrieval27C8GB12a
open PhaseRetrieval27C8.PhaseRetrieval27C8GB12

private def rowPolys132_b0 : List Poly := [
  [], [], [], [], [], [], [], [], [], [], [], [], p50_116, [], [], [], [], [], [], p50_218, [],
  []
]
private def rowPolys132_b1 : List Poly := [
  [], [], p50_9, [], p50_217, p50_104, p50_112, [], p50_94, p50_26, p50_96, [], [], p50_195,
  [], [], [], [], [], [], p50_216, p50_215
]
private def rowPolys132_b2 : List Poly := [
  p50_123, [], p50_214, p50_213, p50_212, p50_211, p50_210, [], p50_209, p50_77, [], [], [],
  [], [], p50_238, [], [], [], [], p50_208, []
]
private def rowPolys132_b3 : List Poly := [
  p50_207, [], p50_206, p50_25, p50_97, [], [], p50_54, p50_37, p50_74, [], [], [], p50_90,
  p50_24, [], [], [], p50_237, p50_191, [], []
]
private def rowPolys132_b4 : List Poly := [
  [], [], [], [], [], [], p50_236, p50_235, p50_234, p50_233, p50_232, [], [], [], [], [], [],
  p50_231, [], p50_230, p50_229, []
]
private def rowPolys132_b5 : List Poly := [
  p50_228, p50_227, p50_190, [], p50_110, p50_91, p50_226, p50_95, p50_225, p50_224, p50_223,
  [], p50_109, p50_88, p50_222, p50_93, p50_221, p50_142, p50_185, p50_176, [], p50_205
]
private def rowPolys132 : CVec Poly := [
  rowPolys132_b0, rowPolys132_b1, rowPolys132_b2, rowPolys132_b3, rowPolys132_b4, rowPolys132_b5
]

private theorem chk_polys_sh : checkCVecShape 6 22 rowPolys132 = true := rfl

private theorem chk_rows_0 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 0 []) (exps132.getD 0 []) (exactMask132.getD 0 [])
      (exactTgts132.getD 0 []) rowPolys132_b0 matMhat_b0 = true := rfl

private theorem chk_rows_1 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 1 []) (exps132.getD 1 []) (exactMask132.getD 1 [])
      (exactTgts132.getD 1 []) rowPolys132_b1 matMhat_b1 = true := rfl

private theorem chk_rows_2 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 2 []) (exps132.getD 2 []) (exactMask132.getD 2 [])
      (exactTgts132.getD 2 []) rowPolys132_b2 matMhat_b2 = true := rfl

private theorem chk_rows_3 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 3 []) (exps132.getD 3 []) (exactMask132.getD 3 [])
      (exactTgts132.getD 3 []) rowPolys132_b3 matMhat_b3 = true := rfl

private theorem chk_rows_4 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 4 []) (exps132.getD 4 []) (exactMask132.getD 4 [])
      (exactTgts132.getD 4 []) rowPolys132_b4 matMhat_b4 = true := rfl

private theorem chk_rows_5 :
    checkRowSpecBlkC 6 22 64 1099511627776 std132 exps132
      (std132.getD 5 []) (exps132.getD 5 []) (exactMask132.getD 5 [])
      (exactTgts132.getD 5 []) rowPolys132_b5 matMhat_b5 = true := rfl

/-- **Main Refutation:** No real `x : Nat → ℝ` simultaneously annihilates the `9`
initial polynomial equations `p50_0, …, p50_8` of `AH50`. -/
theorem ah50_no_real_sol (x : Nat → ℝ)
    (h0 : polyEval 9 x p50_0 = 0)
    (h1 : polyEval 9 x p50_1 = 0)
    (h2 : polyEval 9 x p50_2 = 0)
    (h3 : polyEval 9 x p50_3 = 0)
    (h4 : polyEval 9 x p50_4 = 0)
    (h5 : polyEval 9 x p50_5 = 0)
    (h6 : polyEval 9 x p50_6 = 0)
    (h7 : polyEval 9 x p50_7 = 0)
    (h8 : polyEval 9 x p50_8 = 0) : False := by
  have hgb := ah50_b7_rows_zero x h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hmon_b7 : monEval 9 x 1099511627776 = x 8 := by
    simp [monEval, monEvalAux]
  have hpoly_zero : ∀ blk ∈ rowPolys132, ∀ q ∈ blk, polyEval 9 x q = 0 := by
    intro blk hblk q hq
    simp only [rowPolys132, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [rowPolys132_b0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (12, p50_116) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (19, p50_218) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · rfl
    · simp only [rowPolys132_b1, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact hgb (24, p50_9) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · exact hgb (26, p50_217) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (27, p50_104) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (28, p50_112) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · exact hgb (30, p50_94) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (31, p50_26) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (32, p50_96) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · rfl
      · exact hgb (35, p50_195) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (42, p50_216) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (43, p50_215) (by simp [b7RowPolys, b7RowPolys_b0])
    · simp only [rowPolys132_b2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hgb (44, p50_123) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · exact hgb (46, p50_214) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (47, p50_213) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (48, p50_212) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (49, p50_211) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (50, p50_210) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · exact hgb (52, p50_209) (by simp [b7RowPolys, b7RowPolys_b0])
      · exact hgb (53, p50_77) (by simp [b7RowPolys, b7RowPolys_b0])
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (59, p50_238) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (64, p50_208) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
    · simp only [rowPolys132_b3, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hgb (66, p50_207) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · exact hgb (68, p50_206) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (69, p50_25) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (70, p50_97) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
      · exact hgb (73, p50_54) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (74, p50_37) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (75, p50_74) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
      · rfl
      · exact hgb (79, p50_90) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (80, p50_24) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
      · rfl
      · exact hgb (84, p50_237) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (85, p50_191) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
    · simp only [rowPolys132_b4, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (94, p50_236) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (95, p50_235) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (96, p50_234) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (97, p50_233) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (98, p50_232) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hgb (105, p50_231) (by simp [b7RowPolys, b7RowPolys_b1])
      · rfl
      · exact hgb (107, p50_230) (by simp [b7RowPolys, b7RowPolys_b1])
      · exact hgb (108, p50_229) (by simp [b7RowPolys, b7RowPolys_b2])
      · rfl
    · simp only [rowPolys132_b5, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hgb (110, p50_228) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (111, p50_227) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (112, p50_190) (by simp [b7RowPolys, b7RowPolys_b2])
      · rfl
      · exact hgb (114, p50_110) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (115, p50_91) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (116, p50_226) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (117, p50_95) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (118, p50_225) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (119, p50_224) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (120, p50_223) (by simp [b7RowPolys, b7RowPolys_b2])
      · rfl
      · exact hgb (122, p50_109) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (123, p50_88) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (124, p50_222) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (125, p50_93) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (126, p50_221) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (127, p50_142) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (128, p50_185) (by simp [b7RowPolys, b7RowPolys_b2])
      · exact hgb (129, p50_176) (by simp [b7RowPolys, b7RowPolys_b2])
      · rfl
      · exact hgb (131, p50_205) (by simp [b7RowPolys, b7RowPolys_b2])
  exact lyapunov_chunked_no_real_sol 9 6 22 66 64 8 1099511627776 rfl rfl (by omega) x rfl
    hmon_b7 std132 exps132 exactMask132 exactTgts132 rowPolys132
    matV matVT matW matWT matMhat matU matUT matMV matMVT matUJW matT1 matT1T
    chk_std_sh chk_exps_sh chk_mask_sh chk_tgts_sh chk_polys_sh
    chk_V_sh chk_VT_sh chk_W_sh chk_WT_sh chk_M_sh chk_U_sh chk_UT_sh
    chk_MV_sh chk_MVT_sh chk_UJW_sh chk_T1_sh chk_T1T_sh
    chk_std_ok chk_tr_V chk_tr_W chk_tr_U chk_tr_MV chk_tr_T1
    (fun rb => by fin_cases rb <;> [exact chk_mul_U_0; exact chk_mul_U_1; exact chk_mul_U_2;
      exact chk_mul_U_3; exact chk_mul_U_4; exact chk_mul_U_5])
    (fun rb => by fin_cases rb <;> [exact chk_mul_MV_0; exact chk_mul_MV_1; exact chk_mul_MV_2;
      exact chk_mul_MV_3; exact chk_mul_MV_4; exact chk_mul_MV_5])
    (fun rb => by fin_cases rb <;> [exact chk_mul_UJW_0; exact chk_mul_UJW_1; exact chk_mul_UJW_2;
      exact chk_mul_UJW_3; exact chk_mul_UJW_4; exact chk_mul_UJW_5])
    (fun rb => by fin_cases rb <;> [exact chk_mul_T1_0; exact chk_mul_T1_1; exact chk_mul_T1_2;
      exact chk_mul_T1_3; exact chk_mul_T1_4; exact chk_mul_T1_5])
    chk_U_dd chk_Q_dd
    (fun rb => by fin_cases rb <;> [exact chk_rows_0; exact chk_rows_1; exact chk_rows_2;
      exact chk_rows_3; exact chk_rows_4; exact chk_rows_5])
    hpoly_zero

end PhaseRetrieval27C8.PhaseRetrieval27C8Lyap
