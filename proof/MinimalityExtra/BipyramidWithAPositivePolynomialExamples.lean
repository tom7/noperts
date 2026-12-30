module

public import MinimalityExtra.BipyramidWithAPositivePolynomialAtAnApexEdge
public import MinimalityExtra.BipyramidShortEdgeSharp

/-!
# Two shapes which satisfy all hypotheses

The solids have `D = 0`, `P = (1, 0, 0)`, `E = (0, 1, 0)`, `Q = (0, 0, 1)`. The first one is closed by the two inequalities. The second one has `1 < lam` and is
closed by the polynomial condition itself.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace PolynomialAtAnApexEdge

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable def xA : Fin 7 → ℝ³ := ![!₂[41097 / 100000, 33 / 50, 29451 / 50000], !₂[4623 / 125000000, -227 / 5000000, 199993 / 200000], !₂[4000 / 7061, -16 / 23, 153051 / 353050], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def UA : Fin 5 → ℝ³ := ![!₂[165000910377 / 250000000000, 139603321 / 12500000000000, 330001166261 / 500000000000], !₂[1227922277423 / 1765250000000, 87038977 / 44131250000000, 613959920649 / 882625000000], !₂[0, -153051 / 353050, -16 / 23], !₂[0, 0, -1], !₂[29451 / 50000, 29451 / 50000, -7097 / 100000]]

noncomputable def VA : Fin 5 → ℝ³ := ![!₂[10439623 / 250000000000, 10196679 / 12500000000000, 21533739 / 500000000000], !₂[-2419773 / 1765250000000, -49595377 / 44131250000000, 511 / 55164062500], !₂[-16 / 23, -4000 / 7061, 0], !₂[-1, 0, 0], !₂[-12451 / 50000, 41097 / 100000, 41097 / 100000]]

theorem faceA0 : IsOuterNormal xA {0, 1, 5} (UA 0) := by
  refine ShortEdge.sharp_normal (v := 165000910377 / 250000000000) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA1 : IsOuterNormal xA {1, 2, 5} (UA 1) := by
  refine ShortEdge.sharp_normal (v := 1227922277423 / 1765250000000) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA2 : IsOuterNormal xA {2, 3, 5} (UA 2) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA3 : IsOuterNormal xA {3, 4, 5} (UA 3) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA4 : IsOuterNormal xA {0, 4, 5} (UA 4) := by
  refine ShortEdge.sharp_normal (v := 29451 / 50000) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA5 : IsOuterNormal xA {0, 1, 6} (VA 0) := by
  refine ShortEdge.sharp_normal (v := 21533739 / 500000000000) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA6 : IsOuterNormal xA {1, 2, 6} (VA 1) := by
  refine ShortEdge.sharp_normal (v := 511 / 55164062500) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA7 : IsOuterNormal xA {2, 3, 6} (VA 2) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA8 : IsOuterNormal xA {3, 4, 6} (VA 3) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceA9 : IsOuterNormal xA {0, 4, 6} (VA 4) := by
  refine ShortEdge.sharp_normal (v := 41097 / 100000) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xA, UA, VA, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem exampleA (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (xA j)) := by
  exact bipyramidWithTwoQuadraticInequalitiesAtAnApexEdgeIsLocallyRupert xA UA VA
    (7061 / 4000) (307 / 250) (153051 / 200000) (4623 / 125000000) (227 / 5000000) (199993 / 200000) (41097 / 100000) (33 / 50) (29451 / 50000) (10738717 / 634617627425) (330001820754 / 330001166261) (20879246 / 21533739) (3398893 / 179447825) (3803486253 / 4980400000) (-24902 / 41097) (449 / 61400000) (29116779 / 30700000) (61419243 / 61400000) (8783886253 / 8219400000) (449 / 58233558) (10458638764247 / 539499644257366479) (15314281256621900 / 179833214752455493)
    faceA0 faceA1 faceA2 faceA3 faceA4 faceA5 faceA6 faceA7 faceA8 faceA9
    (by simp [xA]; ext t; fin_cases t <;> simp <;> norm_num) (by simp [xA]; ext t; fin_cases t <;> simp <;> norm_num) (by simp [xA]; ext t; fin_cases t <;> simp <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) A

noncomputable def xB : Fin 7 → ℝ³ := ![!₂[4 / 11, 23 / 35, 3 / 5], !₂[5 / 48, -2 / 19, 10 / 11], !₂[16 / 31, -1376 / 2635, 480 / 961], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

noncomputable def UB : Fin 5 → ℝ³ := ![!₂[4832 / 7315, 397 / 9680, 230221 / 351120], !₂[1441408 / 3414433, 80 / 10571, 62612 / 150195], !₂[0, -480 / 961, -1376 / 2635], !₂[0, 0, -1], !₂[3 / 5, 3 / 5, -8 / 385]]

noncomputable def VB : Fin 5 → ℝ³ := ![!₂[149 / 1463, 25 / 2904, 7495 / 70224], !₂[-89006 / 17072165, -2647 / 507408, 2 / 30039], !₂[-1376 / 2635, -16 / 31, 0], !₂[-1, 0, 0], !₂[-9 / 35, 4 / 11, 4 / 11]]

theorem faceB0 : IsOuterNormal xB {0, 1, 5} (UB 0) := by
  refine ShortEdge.sharp_normal (v := 4832 / 7315) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB1 : IsOuterNormal xB {1, 2, 5} (UB 1) := by
  refine ShortEdge.sharp_normal (v := 1441408 / 3414433) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB2 : IsOuterNormal xB {2, 3, 5} (UB 2) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB3 : IsOuterNormal xB {3, 4, 5} (UB 3) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB4 : IsOuterNormal xB {0, 4, 5} (UB 4) := by
  refine ShortEdge.sharp_normal (v := 3 / 5) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB5 : IsOuterNormal xB {0, 1, 6} (VB 0) := by
  refine ShortEdge.sharp_normal (v := 7495 / 70224) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB6 : IsOuterNormal xB {1, 2, 6} (VB 1) := by
  refine ShortEdge.sharp_normal (v := 2 / 30039) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB7 : IsOuterNormal xB {2, 3, 6} (VB 2) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB8 : IsOuterNormal xB {3, 4, 6} (VB 3) := by
  refine ShortEdge.sharp_normal (v := 0) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem faceB9 : IsOuterNormal xB {0, 4, 6} (VB 4) := by
  refine ShortEdge.sharp_normal (v := 4 / 11) fun j => ⟨fun hj => ?_, fun hj => ?_⟩
  all_goals fin_cases j <;> simp [xB, UB, VB, PiLp.inner_apply, Fin.sum_univ_three] at hj ⊢ <;> norm_num

theorem exampleB (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun j => A (xB j)) := by
  refine bipyramidWithAPositivePolynomialAtAnApexEdgeIsLocallyRupert xB UB VB
    (31 / 16) (86 / 85) (30 / 31) (5 / 48) (2 / 19) (10 / 11) (4 / 11) (23 / 35) (3 / 5) (158403 / 2532431) (231936 / 230221) (7152 / 7495) (1330 / 16489) (3248 / 52173) (-99 / 140) (274609 / 16422560) (6709 / 6622) (57318 / 46655) (55421 / 73780)
    faceB0 faceB1 faceB2 faceB3 faceB4 faceB5 faceB6 faceB7 faceB8 faceB9
    (by simp [xB]; ext t; fin_cases t <;> simp <;> norm_num) (by simp [xB]; ext t; fin_cases t <;> simp <;> norm_num) (by simp [xB]; ext t; fin_cases t <;> simp <;> norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ A
  intro q l W hW q0 lq l0 lq2 _
  have hq : q ≤ 1 / 50 := by linarith
  have hl : l ≤ 1 / 10 := by linarith
  have hW' : W ≤ 1 / 10 := by linarith
  have h1 : (1 + q) * (1 + W) ≤ (1 + 1 / 50) * (1 + 1 / 10) := by
    rcases le_total 0 (1 + W) with h | h
    · exact mul_le_mul (by linarith) (by linarith) h (by norm_num)
    · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 + q by linarith) h
      linarith
  have h2 : (31 / 16 - 1) * (1 - 1 / 10) ≤ (31 / 16 - 1 + l) * (1 - l) := by
    have := mul_nonneg l0 (show 0 ≤ 2 - 31 / 16 - l by linarith)
    linarith
  linarith

end PolynomialAtAnApexEdge

end MinimalityExtra
