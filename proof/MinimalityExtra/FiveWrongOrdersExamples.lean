module

public import MinimalityExtra.FiveWrongOrders

/-!
# Examples of bipyramids with a view at a vertex or with more outlines

- `exA`: An example for `BipyramidWithTwoNeighboringOutlinesIsLocallyRupert`. The first of the two views at `2` and `4` exists (`exA_out`), so `BipyramidWithFiveWrongOrdersIsLocallyRupert` does not apply.
- `exB`: An example for `BipyramidWithAnOutlineAndTwoVisibleFacesIsLocallyRupert`.
- `exC`: An example for `BipyramidWithAnOutlineAndTwoMissingOnesIsLocallyRupert`.
- `exD`: The view of `label_sign` without the wrong order. The sign of the face is not the one in `label_sign`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.FiveWrongOrders

open EdgeViewOfABipyramid (rename)
open PlaneThroughTwoEdges (outer_of)
open ViewAlongAnApexEdge (Strict)
open CentersOfABipyramid (Cen Lab cen_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

theorem none_2 (F : Five x U V) (h : ∀ w, Strict U V 1 2 0 3 w → 0 < ⟪U 4, w⟫ → 0 < ⟪V 4, w⟫ → False) : ¬ ∃ u, HasOutline x u ![1, 5, 3, 6] := fun ⟨_, c⟩ => by
  obtain ⟨w, S, k, k'⟩ := signs_1 F.rot (Cen.comp ς_inj (cen_of c))
  exact h w ⟨S.ui, S.vi, S.uj, S.vj, S.ul, S.vl, S.uk, S.vk⟩ k k'

theorem none_3 (F : Five x U V) (h : ∀ w, Strict U V 2 3 1 4 w → 0 < ⟪U 0, w⟫ → 0 < ⟪V 0, w⟫ → False) : ¬ ∃ u, HasOutline x u ![2, 5, 4, 6] := fun ⟨_, c⟩ => by
  have c0 : Cen x 2 4 5 6 _ := cen_of c
  have c1 : Cen (fun i => x (ς i)) 1 3 5 6 _ := Cen.comp ς_inj c0
  have c2 : Cen (fun i => x (ς (ς i))) 0 2 5 6 _ := Cen.comp (x := fun i => x (ς i)) ς_inj c1
  obtain ⟨w, S, k, k'⟩ := signs_1 F.rot.rot c2
  exact h w ⟨S.ui, S.vi, S.uj, S.vj, S.ul, S.vl, S.uk, S.vk⟩ k k'

theorem none_4 (F : Five x U V) (h : ∀ w, Strict U V 3 4 2 0 w → 0 < ⟪U 1, w⟫ → 0 < ⟪V 1, w⟫ → False) : ¬ ∃ u, HasOutline x u ![3, 5, 0, 6] := fun ⟨_, c⟩ => by
  obtain ⟨w, S, k, k'⟩ := signs_4 F.bal (cen_of c)
  exact h w S k k'

/-- `0` and `1` have an outline, and `2`, `3`, `4` do not. -/
noncomputable def exA : Fin 7 → ℝ³ := ![!₂[3, 2, -3], !₂[4, -1, -1], !₂[-3, -3, -1], !₂[-4, -1, -1], !₂[-2, 2, 0], !₂[0, 0, 1], !₂[0, 0, -3]]
/-- The outer normals of `exA` at the apex `5`. -/
noncomputable def exAU : Fin 5 → ℝ³ := ![!₂[8, 10, 11], !₂[4, -14, 15], !₂[-4, -2, 9], !₂[-1, 0, 2], !₂[6, 11, 10]]
/-- The outer normals of `exA` at the apex `6`. -/
noncomputable def exAV : Fin 5 → ℝ³ := ![!₂[4, -6, -11], !₂[4, -14, -15], !₂[-4, -2, -9], !₂[-7, 8, -10], !₂[-6, 9, -10]]

theorem exAU_normal : ∀ i : Fin 5, IsOuterNormal exA {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exAU i) := by
  have h0 : IsOuterNormal exA {0, 1, 5} !₂[8, 10, 11] := outer_of 11 (by face exA)
  have h1 : IsOuterNormal exA {1, 2, 5} !₂[4, -14, 15] := outer_of 15 (by face exA)
  have h2 : IsOuterNormal exA {2, 3, 5} !₂[-4, -2, 9] := outer_of 9 (by face exA)
  have h3 : IsOuterNormal exA {3, 4, 5} !₂[-1, 0, 2] := outer_of 2 (by face exA)
  have h4 : IsOuterNormal exA {0, 4, 5} !₂[6, 11, 10] := outer_of 10 (by face exA)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exAV_normal : ∀ i : Fin 5, IsOuterNormal exA {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exAV i) := by
  have h0 : IsOuterNormal exA {0, 1, 6} !₂[4, -6, -11] := outer_of 33 (by face exA)
  have h1 : IsOuterNormal exA {1, 2, 6} !₂[4, -14, -15] := outer_of 45 (by face exA)
  have h2 : IsOuterNormal exA {2, 3, 6} !₂[-4, -2, -9] := outer_of 27 (by face exA)
  have h3 : IsOuterNormal exA {3, 4, 6} !₂[-7, 8, -10] := outer_of 30 (by face exA)
  have h4 : IsOuterNormal exA {0, 4, 6} !₂[-6, 9, -10] := outer_of 30 (by face exA)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exA_five : Five exA exAU exAV := by
  refine ⟨exAU_normal, exAV_normal, ?_, ?_⟩ <;> intro k <;> fin_cases k <;> simp [exA, det3] <;> norm_num

theorem exA_outline_0 : ∃ u, HasOutline exA u ![4, 5, 1, 6] := by
  refine ⟨!₂[-5, -3, 1], outline_at exA_five 0 ?_⟩
  constructor <;> simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exA_outline_1 : ∃ u, HasOutline exA u ![0, 5, 2, 6] := by
  refine ⟨!₂[-3, 1, 1], outline_at exA_five 1 ?_⟩
  constructor <;> simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exA_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exA i)) := by
  refine bipyramidWithTwoNeighboringOutlinesIsLocallyRupert exA exAU exAV exAU_normal exAV_normal (fun k => ⟨exA_five.o1 k, exA_five.o4 k⟩) exA_outline_0 exA_outline_1 (none_2 exA_five ?_) (none_3 exA_five ?_) (none_4 exA_five ?_)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · simp [exA, det3]; norm_num
  · simp [exA, exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rintro ⟨h0, r, r0, h1, h2, h3, h4⟩
    simp [exA, exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    linarith
  · rintro ⟨h0, r, r0, h1, h2, h3, h4⟩
    simp [exA, exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    linarith
  · rintro ⟨-, h0, r, r0, h1, h2, h3, h4⟩
    simp [exA, exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    linarith
  all_goals
    intro c _ h
    have h0 := congrArg (fun v : ℝ³ => v 0) h
    have h1 := congrArg (fun v : ℝ³ => v 1) h
    have h2 := congrArg (fun v : ℝ³ => v 2) h
    exfalso
    revert h0 h1 h2
    clear h
    first | (simp [exAU, exAV]; done) | (simp [exAU, exAV]; intros; linarith)

/-- The view at `2` exists. -/
theorem exA_out : Out exA exAU exAV := by
  refine ⟨?_, 16 / 31, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exA, exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- All vertices of the pentagon except `2` have an outline. -/
noncomputable def exB : Fin 7 → ℝ³ := ![!₂[1, -4, 0], !₂[2, 0, 0], !₂[1, 4, -1], !₂[-1, 2, 0], !₂[-2, -3, 1], !₂[0, 0, 1], !₂[0, 0, -4]]
/-- The outer normals of `exB` at the apex `5`. -/
noncomputable def exBU : Fin 5 → ℝ³ := ![!₂[4, -1, 8], !₂[4, 3, 8], !₂[0, 1, 2], !₂[-3, 2, 7], !₂[3, -2, 11]]
/-- The outer normals of `exB` at the apex `6`. -/
noncomputable def exBV : Fin 5 → ℝ³ := ![!₂[4, -1, -2], !₂[8, 1, -4], !₂[-10, 7, -6], !₂[-22, 3, -7], !₂[-8, -13, -11]]

theorem exBU_normal : ∀ i : Fin 5, IsOuterNormal exB {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exBU i) := by
  have h0 : IsOuterNormal exB {0, 1, 5} !₂[4, -1, 8] := outer_of 8 (by face exB)
  have h1 : IsOuterNormal exB {1, 2, 5} !₂[4, 3, 8] := outer_of 8 (by face exB)
  have h2 : IsOuterNormal exB {2, 3, 5} !₂[0, 1, 2] := outer_of 2 (by face exB)
  have h3 : IsOuterNormal exB {3, 4, 5} !₂[-3, 2, 7] := outer_of 7 (by face exB)
  have h4 : IsOuterNormal exB {0, 4, 5} !₂[3, -2, 11] := outer_of 11 (by face exB)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exBV_normal : ∀ i : Fin 5, IsOuterNormal exB {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exBV i) := by
  have h0 : IsOuterNormal exB {0, 1, 6} !₂[4, -1, -2] := outer_of 8 (by face exB)
  have h1 : IsOuterNormal exB {1, 2, 6} !₂[8, 1, -4] := outer_of 16 (by face exB)
  have h2 : IsOuterNormal exB {2, 3, 6} !₂[-10, 7, -6] := outer_of 24 (by face exB)
  have h3 : IsOuterNormal exB {3, 4, 6} !₂[-22, 3, -7] := outer_of 28 (by face exB)
  have h4 : IsOuterNormal exB {0, 4, 6} !₂[-8, -13, -11] := outer_of 44 (by face exB)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exB_five : Five exB exBU exBV := by
  refine ⟨exBU_normal, exBV_normal, ?_, ?_⟩ <;> intro k <;> fin_cases k <;> simp [exB, det3] <;> norm_num

theorem exB_outline_0 : ∃ u, HasOutline exB u ![4, 5, 1, 6] := by
  refine ⟨!₂[0, 1, 0], outline_at exB_five 0 ?_⟩
  constructor <;> simp [exBU, exBV, PiLp.inner_apply, Fin.sum_univ_three]

theorem exB_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exB i)) := by
  refine bipyramidWithAnOutlineAndTwoVisibleFacesIsLocallyRupert exB exBU exBV exBU_normal exBV_normal (fun k => ⟨exB_five.o1 k, exB_five.o4 k⟩) exB_outline_0 (none_2 exB_five ?_) (.inl ?_) ?_ ?_ ?_ A
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exBU, exBV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · simp [exB, exBU, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · rintro ⟨h0, r, r0, h1, h2, h3, h4⟩
    simp [exB, exBU, exBV, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    linarith
  · simp [exB, exBV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exB, exBV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- All vertices of the pentagon have an outline. -/
noncomputable def exD : Fin 7 → ℝ³ := ![!₂[3, -1, 3], !₂[2, 1, 2], !₂[-1, 1, -1], !₂[-1, 0, -1], !₂[2, -3, 3], !₂[0, 0, 2], !₂[0, 0, -2]]
/-- The outer normals of `exD` at the apex `5`. -/
noncomputable def exDU : Fin 5 → ℝ³ := ![!₂[-1, 2, 5], !₂[-1, 2, 1], !₂[-3, 0, 1], !₂[-9, -5, 3], !₂[-2, 1, 7]]
/-- The outer normals of `exD` at the apex `6`. -/
noncomputable def exDV : Fin 5 → ℝ³ := ![!₂[9, 2, -5], !₂[1, 2, -1], !₂[-1, 0, -1], !₂[-3, -7, -3], !₂[10, -5, -7]]

theorem exDU_normal : ∀ i : Fin 5, IsOuterNormal exD {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exDU i) := by
  have h0 : IsOuterNormal exD {0, 1, 5} !₂[-1, 2, 5] := outer_of 10 (by face exD)
  have h1 : IsOuterNormal exD {1, 2, 5} !₂[-1, 2, 1] := outer_of 2 (by face exD)
  have h2 : IsOuterNormal exD {2, 3, 5} !₂[-3, 0, 1] := outer_of 2 (by face exD)
  have h3 : IsOuterNormal exD {3, 4, 5} !₂[-9, -5, 3] := outer_of 6 (by face exD)
  have h4 : IsOuterNormal exD {0, 4, 5} !₂[-2, 1, 7] := outer_of 14 (by face exD)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exDV_normal : ∀ i : Fin 5, IsOuterNormal exD {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exDV i) := by
  have h0 : IsOuterNormal exD {0, 1, 6} !₂[9, 2, -5] := outer_of 10 (by face exD)
  have h1 : IsOuterNormal exD {1, 2, 6} !₂[1, 2, -1] := outer_of 2 (by face exD)
  have h2 : IsOuterNormal exD {2, 3, 6} !₂[-1, 0, -1] := outer_of 2 (by face exD)
  have h3 : IsOuterNormal exD {3, 4, 6} !₂[-3, -7, -3] := outer_of 6 (by face exD)
  have h4 : IsOuterNormal exD {0, 4, 6} !₂[10, -5, -7] := outer_of 14 (by face exD)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exD_five : Five exD exDU exDV := by
  refine ⟨exDU_normal, exDV_normal, ?_, ?_⟩ <;> intro k <;> fin_cases k <;> simp [exD, det3] <;> norm_num

theorem exD_outline_1 : ∃ u, HasOutline exD u ![0, 5, 2, 6] := by
  refine ⟨!₂[-2, -6, 1], outline_at exD_five 1 ?_⟩
  constructor <;> simp [exDU, exDV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The view at `2` exists and `1` has an outline, but `4` and `0` are not in the wrong order, and `236` is visible from `1` to `5`. -/
theorem exD_view : Lab (exDU 4) (exDV 4) (exDV 0) (exDU 1) (exD 6 - exD 2) (exD 3 - exD 2) ∧ 0 < ⟪exDV 2, exD 4 - exD 0⟫ ∧ 0 < ⟪exDV 2, exD 5 - exD 1⟫ := by
  refine ⟨⟨1 / 10, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp [exD, exDU, exDV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- `0`, `1` and `4` have an outline. -/
noncomputable def exC : Fin 7 → ℝ³ := ![!₂[1, 4, -3], !₂[-4, 1, 2], !₂[-1, -3, 1], !₂[0, -3, 1], !₂[3, 1, 0], !₂[0, 0, 4], !₂[0, 0, -1]]
/-- The outer normals of `exC` at the apex `5`. -/
noncomputable def exCU : Fin 5 → ℝ³ := ![!₂[-1, 30, 17], !₂[-9, -10, 13], !₂[0, -1, 1], !₂[5, -3, 3], !₂[9, 17, 11]]
/-- The outer normals of `exC` at the apex `6`. -/
noncomputable def exCV : Fin 5 → ℝ³ := ![!₂[-14, -5, -17], !₂[-11, -5, -13], !₂[0, -2, -3], !₂[5, -6, -9], !₂[6, -7, -11]]

theorem exCU_normal : ∀ i : Fin 5, IsOuterNormal exC {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (exCU i) := by
  have h0 : IsOuterNormal exC {0, 1, 5} !₂[-1, 30, 17] := outer_of 68 (by face exC)
  have h1 : IsOuterNormal exC {1, 2, 5} !₂[-9, -10, 13] := outer_of 52 (by face exC)
  have h2 : IsOuterNormal exC {2, 3, 5} !₂[0, -1, 1] := outer_of 4 (by face exC)
  have h3 : IsOuterNormal exC {3, 4, 5} !₂[5, -3, 3] := outer_of 12 (by face exC)
  have h4 : IsOuterNormal exC {0, 4, 5} !₂[9, 17, 11] := outer_of 44 (by face exC)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exCV_normal : ∀ i : Fin 5, IsOuterNormal exC {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (exCV i) := by
  have h0 : IsOuterNormal exC {0, 1, 6} !₂[-14, -5, -17] := outer_of 17 (by face exC)
  have h1 : IsOuterNormal exC {1, 2, 6} !₂[-11, -5, -13] := outer_of 13 (by face exC)
  have h2 : IsOuterNormal exC {2, 3, 6} !₂[0, -2, -3] := outer_of 3 (by face exC)
  have h3 : IsOuterNormal exC {3, 4, 6} !₂[5, -6, -9] := outer_of 9 (by face exC)
  have h4 : IsOuterNormal exC {0, 4, 6} !₂[6, -7, -11] := outer_of 11 (by face exC)
  intro i; fin_cases i
  exacts [rename h0 id (by decide), rename h1 id (by decide), rename h2 id (by decide), rename h3 id (by decide), rename h4 id (by decide)]

theorem exC_five : Five exC exCU exCV := by
  refine ⟨exCU_normal, exCV_normal, ?_, ?_⟩ <;> intro k <;> fin_cases k <;> simp [exC, det3] <;> norm_num

theorem exC_outline_1 : ∃ u, HasOutline exC u ![0, 5, 2, 6] := by
  refine ⟨!₂[2, -1, 0], outline_at exC_five 1 ?_⟩
  constructor <;> simp [exCU, exCV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem exC_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exC i)) := by
  refine bipyramidWithAnOutlineAndTwoMissingOnesIsLocallyRupert exC exCU exCV exCU_normal exCV_normal (fun k => ⟨exC_five.o1 k, exC_five.o4 k⟩) exC_outline_1 (none_2 exC_five ?_) (none_3 exC_five ?_) ?_ ?_ ?_ ?_ ?_ A
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exCU, exCV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · rintro w ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    simp [exCU, exCV, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    linarith
  · simp [exC, exCV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exC, det3]; norm_num
  · rintro ⟨h0, r, r0, h1, h2, h3, h4⟩
    simp [exC, exCU, exCV, PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 h3 h4
    linarith
  · simp [exC, exCV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [exC, exCV, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.FiveWrongOrders
