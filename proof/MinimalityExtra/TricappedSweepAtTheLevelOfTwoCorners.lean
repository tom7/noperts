module

public import MinimalityExtra.TricappedViewsAtTheLevelOfTwoCorners
public import MinimalityExtra.TricappedRowsAlongTheBase
public import MinimalityExtra.PathInTheBasePlane
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval

open Minimality.TricappedRows Minimality.PathInTheBasePlane

namespace Minimality.TricappedRows

/-- The letters of a solid. -/
noncomputable def lettersOf (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) : Letters :=
  ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫, ⟪x 3 - x 0, x 3 - x 0⟫,
    ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩

end Minimality.TricappedRows

theorem MinimalityExtra.tricappedSweepAtLevelOfTwoCornersLocally : TricappedSweepAtLevelOfTwoCornersLocally := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ p q r s t k hS n1 n2 n3 c1 c2 c3 h12 h13 h23 ep eq er es et ek E α k1 k2
  replace hS : Solid x := hS
  let L : Letters := lettersOf x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂
  have M : Model x L := ⟨hS.injective, hS, n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_contra hN
  refine hN (isLocallyRupert_of_shape (L := L) (fun S G R => ?_) M c1 c2 c3 h12 h13 h23)
  have P := S.pos
  have fp : L.p = p := (div_eq_iff P.d1.ne').2 (by rw [mul_comm]; exact ep.symm)
  have fq : L.q = q := (div_eq_iff P.d1.ne').2 (by rw [mul_comm]; exact eq.symm)
  have fr : L.r = r := (div_eq_iff P.d2.ne').2 (by rw [mul_comm]; exact er.symm)
  have fs : L.s = s := (div_eq_iff P.b21.ne').2 (by rw [mul_comm]; exact es.symm)
  have ft : L.t = t := (div_eq_iff P.b31.ne').2 (by rw [mul_comm]; exact et.symm)
  have fk : L.k = k := (div_eq_iff P.b31.ne').2 (by rw [mul_comm]; exact ek.symm)
  refine levelPlane_closed S G R (rowA M hN) ?_ ?_
  · rw [Letters.E, fp, fq]; exact k1
  · rw [Letters.E, Letters.c, Letters.K, fp, fq, fr, fs, ft, fk]; exact k2

namespace Minimality.TricappedRows

/-! ### Examples -/

/-- The linear image of a solid is a solid, and its caps have the same numbers. -/
theorem image_solid {y : Fin 7 → ℝ³} (h : Solid y) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : Solid fun i => A (y i) := fun f hf => by
  obtain ⟨m, hm⟩ := h f hf
  refine ⟨LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, ?_⟩
  have e : ∀ v, ⟪LinearMap.adjoint (A.symm : ℝ³ →ₗ[ℝ] ℝ³) m, A v⟫ = ⟪m, v⟫ := fun v => by
    rw [LinearMap.adjoint_inner_left]; simp
  intro i hi j
  simp only [e]
  exact hm i hi j

theorem image_numbers {y : Fin 7 → ℝ³} {i j k p : Fin 7} {d b c : ℝ} (h : IsCapWithNumbers y i j k p d b c) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsCapWithNumbers (fun i => A (y i)) i j k p d b c := by
  have := congrArg A h
  simp only [map_add, map_smul] at this
  exact this

/-- A solid with `d₁ = d₂ = 1`, where the sweep has to stop early: `α < 1`. -/
noncomputable def exE : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[54184790000 / 64241505121, 10322447500 / 64241505121, -8674984879 / 64241505121],
    !₂[-5000 / 7663, 4801 / 7663, 2862 / 7663], !₂[12500000 / 23556129, -11060000 / 23556129, 11056129 / 23556129]]

theorem exE_solid : Solid exE := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], exE j⟫ = ⟪!₂[a, c, e], exE i⟫) ∧ (j ∉ f → ⟪!₂[a, c, e], exE j⟫ < ⟪!₂[a, c, e], exE i⟫)) →
      ∃ m, IsOuterNormal exE f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-2101) (-2500) ?_
  on_goal 2 => refine key _ 0 (-19993) (-20000) ?_
  on_goal 3 => refine key _ (-1601) 0 (-10000) ?_
  on_goal 4 => refine key _ (-1431) 0 (-2500) ?_
  on_goal 5 => refine key _ (-4801) (-5000) 0 ?_
  on_goal 6 => refine key _ (-553) (-625) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 2579 2579 79 ?_
  on_goal 9 => refine key _ 1 0 1 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exE, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exE_numbers : IsCapWithNumbers exE 1 2 3 5 1 (4801 / 5000) (1431 / 2500) ∧ IsCapWithNumbers exE 2 1 3 6 1 (625 / 553) (19993 / 20000) ∧
    IsCapWithNumbers exE 3 1 2 4 (2579 / 2500) (10316 / 1601) (2579 / 2101) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exE]

/-- Every linear image of the first example is locally Rupert. -/
theorem exE_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exE i)) := by
  obtain ⟨n1, n2, n3⟩ := exE_numbers
  have m : min (1 : ℝ) (1 * (1 - 553 / 625 + 553 / 625 * (19993 / 20000))) = 12496129 / 12500000 := by rw [min_eq_right] <;> norm_num
  refine tricappedSweepAtLevelOfTwoCornersLocally _ _ _ _ _ _ _ _ _ _ (4801 / 5000) (1431 / 2500) (19993 / 20000) (553 / 625) (1601 / 10000)
    (1601 / 8404) (image_solid exE_solid A) (image_numbers n1 A) (image_numbers n2 A) (image_numbers n3 A) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [m]; norm_num

/-- A solid with the numbers `d = 1.83, 1.34, 1.001`, where the sweep goes on to its end: `α = 1`. -/
noncomputable def exX : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[6610 / 7243, 1900 / 21729, -1001 / 21729], !₂[-183 / 203, 26 / 29, 104 / 203], !₂[350 / 453, -335 / 453, 188 / 453]]

theorem exX_solid : Solid exX := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j, (j ∈ f → ⟪!₂[a, c, e], exX j⟫ = ⟪!₂[a, c, e], exX i⟫) ∧ (j ∉ f → ⟪!₂[a, c, e], exX j⟫ < ⟪!₂[a, c, e], exX i⟫)) →
      ∃ m, IsOuterNormal exX f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1001) (-1900) ?_
  on_goal 2 => refine key _ 0 (-188) (-335) ?_
  on_goal 3 => refine key _ (-1001) 0 (-19830) ?_
  on_goal 4 => refine key _ (-104) 0 (-183) ?_
  on_goal 5 => refine key _ (-182) (-183) 0 ?_
  on_goal 6 => refine key _ (-67) (-70) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1001 1001 1 ?_
  on_goal 9 => refine key _ 67 17 67 ?_
  on_goal 10 => refine key _ 83 183 183 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exX, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exX_numbers : IsCapWithNumbers exX 1 2 3 5 (183 / 100) (91 / 50) (26 / 25) ∧ IsCapWithNumbers exX 2 1 3 6 (67 / 50) (7 / 5) (94 / 125) ∧
    IsCapWithNumbers exX 3 1 2 4 (1001 / 1000) (1983 / 100) (19 / 10) := by
  refine ⟨?_, ?_, ?_⟩ <;> · unfold IsCapWithNumbers; ext l; fin_cases l <;> norm_num [exX]

/-- Every linear image of the second example is locally Rupert. -/
theorem exX_isLocallyRupert (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (exX i)) := by
  obtain ⟨n1, n2, n3⟩ := exX_numbers
  have m : min (1 : ℝ) (183 / 100 * (1 - 67 / 70 + 67 / 70 * (188 / 335))) = 1 := by rw [min_eq_left]; norm_num
  refine tricappedSweepAtLevelOfTwoCornersLocally _ _ _ _ _ _ _ _ _ _ (182 / 183) (104 / 183) (188 / 335) (67 / 70) (1001 / 19830)
    (190 / 1983) (image_solid exX_solid A) (image_numbers n1 A) (image_numbers n2 A) (image_numbers n3 A) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [m]; norm_num

end Minimality.TricappedRows
