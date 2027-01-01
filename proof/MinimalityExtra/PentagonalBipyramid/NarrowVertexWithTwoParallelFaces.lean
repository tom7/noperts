module

public import MinimalityExtra.PentagonalBipyramid.TwoHiddenFacesAndAVisibleOne
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.PentagonalBipyramid.Statements4

@[expose] public section

/-!
# A narrow vertex at the tie `m = b`, `c + k = 1`

If `c (a - 1) < b J`, then the faces `235` and `046` are parallel. Otherwise `J_pentagonShadow` applies.
The two examples at the end show that both sides occur.
-/

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.EdgeViewOfABipyramid (rename)
open Minimality.TricappedViews (on off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums}

/-! ## The tie `m = b`, `c + k = 1` -/

/-- `a > 1`: the vertex `2` is below the face `015`. -/
theorem one_lt_a_of_tie (R : N.Ring x U V) (L : N.Label) (mb : N.m = N.b) : 1 < N.a := by
  have F := face015_of R L
  have v : ⟪U 0, x 2 - x 3⟫ < ⟪U 0, x 5 - x 3⟫ := by
    have := off' R.a0 5 2
    rw [← sub_sub_sub_cancel_right (x 5) (x 2) (x 3), inner_sub_right] at this
    linarith
  have h := congrArg (fun z => ⟪U 0, z⟫) R.hm
  simp only [inner_add_right, inner_sub_right (𝕜 := ℝ) (U 0) (_ + _), real_inner_smul_right, F.e, mb] at h
  have P : 0 < ⟪U 0, x 5 - x 3⟫ := by
    refine pos_of_mul_pos_right (a := 1 - N.J) ?_ (sub_pos.2 L.J1).le
    rw [F.p]; exact mul_pos (add_pos (mul_pos L.c0 L.s10) L.k0) F.g
  by_contra! a1
  have h1 := mul_lt_mul_of_pos_left v L.a0
  have h2 := mul_le_mul_of_nonneg_right a1 P.le
  have h3 := mul_pos (mul_pos L.b0 (sub_pos.2 L.s11)) F.g
  linarith

/-- `f - d < 1`: the vertex `1` is below the face `046`. -/
theorem f_sub_d_lt_one_of_tie (R : N.Ring x U V) (L : N.Label) (ck : N.c + N.k = 1) : N.f - N.d < 1 := by
  have g4 := R.ev (V 4)
  have w6 : 0 < ⟪V 4, x 6 - x 3⟫ := off' R.b4 6 3
  have a6 : ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by linarith [on R.b4 4 6, inner_sub_right (𝕜 := ℝ) (V 4) (x 4 - x 3) (x 6 - x 3), congrArg (fun z => ⟪V 4, z⟫) (sub_sub_sub_cancel_right (x 4) (x 6) (x 3))]
  have b6 : ⟪V 4, x 0 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by linarith [on R.b4 0 6, inner_sub_right (𝕜 := ℝ) (V 4) (x 0 - x 3) (x 6 - x 3), congrArg (fun z => ⟪V 4, z⟫) (sub_sub_sub_cancel_right (x 0) (x 6) (x 3))]
  have v : ⟪V 4, x 1 - x 3⟫ < ⟪V 4, x 6 - x 3⟫ := by
    have := off' R.b4 6 1
    rw [← sub_sub_sub_cancel_right (x 6) (x 1) (x 3), inner_sub_right] at this
    linarith
  rw [a6, b6] at g4
  have p0 : ⟪V 4, x 5 - x 3⟫ = 0 := by
    have h : N.J * ⟪V 4, x 5 - x 3⟫ = 0 := by linear_combination -g4.2.1 - ⟪V 4, x 6 - x 3⟫ * ck
    exact (mul_eq_zero.1 h).resolve_left (L.i0.trans L.iJ).ne'
  have h : (N.f - N.d) * ⟪V 4, x 6 - x 3⟫ < 1 * ⟪V 4, x 6 - x 3⟫ := by
    have := g4.2.2
    rw [p0] at this
    linarith
  exact lt_of_mul_lt_mul_right h w6.le

/-- The tie with `c (a - 1) < b J`: the faces `235` and `046` are parallel. -/
theorem J_tie_parallel (R : N.Ring x U V) (L : N.Label) (mb : N.m = N.b) (ck : N.c + N.k = 1) (X : N.k < N.b * N.J)
    (S : N.c * (N.a - 1) < N.b * N.J) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  have a1 := one_lt_a_of_tie R L mb
  have fd1 := f_sub_d_lt_one_of_tie R L ck
  have b0 := L.b0
  have a0 := L.a0
  have c1 : N.c < 1 := by linarith [L.k0]
  have fd0 : 0 < N.f - N.d := by
    have h := L.L0
    rw [mb, mul_comm N.b] at h
    exact sub_pos.2 (lt_of_mul_lt_mul_right h b0.le)
  have bJ : 1 < N.b * N.J + N.c := by linarith
  have he : x 4 - x 3 = (x 6 - x 3) - (N.a / N.b) • (x 2 - x 3) + (1 / N.b) • (x 5 - x 3) := by
    have h := R.hm
    rw [mb] at h
    linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-(1 / N.b)) • h
  have h1 : x 1 - x 3 = (N.f - N.d) • (x 6 - x 3) + (N.a * N.d / N.b) • (x 2 - x 3) + (N.i - N.d / N.b) • (x 5 - x 3) := by
    rw [R.hB, he]; match_scalars <;> ring
  have h0 : x 0 - x 3 = (x 6 - x 3) - (N.a * N.c / N.b) • (x 2 - x 3) + (N.J + N.c / N.b) • (x 5 - x 3) := by
    have k : N.k = 1 - N.c := by linarith
    rw [R.hA, he, k]; match_scalars <;> ring
  refine Loc.of_comp hσ (bipyramidWithParallelFacesLocally (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.f - N.d) (N.a * N.d / N.b) (N.i - N.d / N.b) (N.a * N.c / N.b) (N.J + N.c / N.b) (N.a / N.b) (1 / N.b)
    (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide))
    (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide))
    h1 h0 he ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact div_pos (mul_pos a0 L.d0) b0
  · exact div_pos (mul_pos a0 L.c0) b0
  · exact div_lt_div_of_pos_right (mul_lt_of_lt_one_right a0 c1) b0
  · have e : N.J + N.c / N.b = (N.b * N.J + N.c) / N.b := by field_simp
    rw [e]; exact div_lt_div_of_pos_right (by linarith) b0
  · exact div_lt_div_of_pos_right a1 b0
  · have e : N.J + N.c / N.b = (N.b * N.J + N.c) / N.b := by field_simp
    rw [e]; exact div_lt_div_of_pos_right bJ b0
  · have h2 : (N.f - N.d) * (1 - N.J) < 1 - N.J := mul_lt_of_lt_one_left (sub_pos.2 L.J1) fd1
    have h3 : 0 ≤ (N.f - N.d) * (N.c / N.b) := mul_nonneg fd0.le (div_nonneg L.c0.le b0.le)
    have h4 : 0 ≤ N.d / N.b := div_nonneg L.d0.le b0.le
    linarith [L.iJ]

/-- The tie with `b J ≤ c (a - 1)`: the pentagon shadow. -/
theorem J_tie_pentagonShadow (R : N.Ring x U V) (L : N.Label) (mb : N.m = N.b) (ck : N.c + N.k = 1) (X : N.k < N.b * N.J)
    (S : N.b * N.J ≤ N.c * (N.a - 1)) : Loc x := by
  have fd0 : 0 < N.f - N.d := by
    have h := L.L0
    rw [mb, mul_comm N.b] at h
    exact sub_pos.2 (lt_of_mul_lt_mul_right h L.b0.le)
  have c : N.c = 1 - N.k := by linarith
  refine J_pentagonShadow R L ?_ ?_ ?_ ?_
  · rw [mb, c]; linarith
  · rw [mb, mul_comm]; exact X.le
  · rw [show 1 - N.c - N.k = 0 by linarith, mul_zero]; exact mul_pos (L.i0.trans L.iJ) fd0
  · have e : N.J + N.k - 1 = N.J - N.c := by linarith
    rw [mb, e]; linarith

/-! ## From `HasBipyramidNumbers` -/

/-- **The tie `m = b`, `c + k = 1`, `k < b J`.** If `c (a - 1) < b J`, then two faces without a common vertex are parallel and
`BipyramidWithParallelFacesLocally` applies. Otherwise the pentagon shadow applies. -/
theorem bipyramid_locallyRupert_of_tie_with_parallel_faces {a b m i d f J c k H s0 s1 : ℝ} (h : HasBipyramidNumbers x a b m i d f J c k H s0 s1)
    (mb : m = b) (ck : c + k = 1) (X : k < b * J) : ∀ T : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => T (x j)) := by
  obtain ⟨U, V, R, L⟩ := exists_ring h
  rcases lt_or_ge (c * (a - 1)) (b * J) with S | S
  · exact J_tie_parallel R L mb ck X S
  · exact J_tie_pentagonShadow R L mb ck X S

/-! ### Examples: one on each side of `c (a - 1) = b J` -/

/-- A normal of a face, from its values at the seven points relative to one point of the face. -/
theorem outer_of_values {y : Fin 7 → ℝ³} {t t' : Finset (Fin 7)} {n : ℝ³} (i0 : Fin 7)
    (h : ∀ j, (j ∈ t → ⟪n, y j⟫ = ⟪n, y i0⟫) ∧ (j ∉ t → ⟪n, y j⟫ < ⟪n, y i0⟫)) (e : t = t') : IsOuterNormal y t' n := by
  subst e
  intro i hi j
  rw [(h i).1 hi]; exact h j

noncomputable def exParallel : Fin 7 → ℝ³ :=
  ![!₂[1/4, 17/20, 3/20], !₂[1/5, -2/5, 13/10], !₂[3/4, -27/16, 27/16], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

theorem exParallel_numbers : HasBipyramidNumbers exParallel (4/3) (9/4) (9/4) (1/5) (2/5) (13/10) (1/4) (17/20) (3/20) (17/54) (49/54) (171/196) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · refine ⟨⟨_, outer_of_values (y := exParallel) (t := {0, 1, 5}) (n := !₂[1, 171/233, 196/233]) 0 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exParallel) (t := {0, 1, 6}) (n := !₂[17/54, 49/54, 1]) 0 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exParallel) (t := {1, 2, 5}) (n := !₂[1, 164/243, 200/243]) 1 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exParallel) (t := {1, 2, 6}) (n := !₂[-1, -14/37, 6/37]) 1 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exParallel) (t := {2, 3, 5}) (n := !₂[0, -1, -1]) 2 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exParallel) (t := {2, 3, 6}) (n := !₂[-1, -4/9, 0]) 2 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exParallel) (t := {3, 4, 5}) (n := !₂[0.0, 0.0, -1.0]) 3 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exParallel) (t := {3, 4, 6}) (n := !₂[-1.0, 0.0, 0.0]) 3 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exParallel) (t := {0, 4, 5}) (n := !₂[1, 1, -2/3]) 0 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exParallel) (t := {0, 4, 6}) (n := !₂[0, 1, 1]) 0 (fun k => by
        fin_cases k <;> simp [exParallel, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [exParallel] <;> norm_num
    · ext i; fin_cases i <;> simp [exParallel]
    · ext i; fin_cases i <;> simp [exParallel]
      norm_num
    · norm_num

example : ∀ T : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => T (exParallel j)) :=
  bipyramid_locallyRupert_of_tie_with_parallel_faces exParallel_numbers (by norm_num) (by norm_num) (by norm_num)

noncomputable def exShadow : Fin 7 → ℝ³ :=
  ![!₂[1/4, 2/5, 3/5], !₂[1/5, -1/10, 9/10], !₂[1/4, -1, 1], !₂[0, 0, 0], !₂[0, 1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]

theorem exShadow_numbers : HasBipyramidNumbers exShadow (4) (4) (4) (1/5) (1/10) (9/10) (1/4) (2/5) (3/5) (16/21) (11/21) (39/79) := by
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    · refine ⟨⟨_, outer_of_values (y := exShadow) (t := {0, 1, 5}) (n := !₂[1, 13/28, 79/84]) 0 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exShadow) (t := {0, 1, 6}) (n := !₂[16/21, 11/21, 1]) 0 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exShadow) (t := {1, 2, 5}) (n := !₂[1, 5/32, 29/32]) 1 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exShadow) (t := {1, 2, 6}) (n := !₂[4/7, 1/7, 1]) 1 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exShadow) (t := {2, 3, 5}) (n := !₂[0, -1, -1]) 2 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exShadow) (t := {2, 3, 6}) (n := !₂[-1, -1/4, 0]) 2 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exShadow) (t := {3, 4, 5}) (n := !₂[0.0, 0.0, -1.0]) 3 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exShadow) (t := {3, 4, 6}) (n := !₂[-1.0, 0.0, 0.0]) 3 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
    · refine ⟨⟨_, outer_of_values (y := exShadow) (t := {0, 4, 5}) (n := !₂[1, 1, 7/12]) 0 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩,
        ⟨_, outer_of_values (y := exShadow) (t := {0, 4, 6}) (n := !₂[0, 1, 1]) 0 (fun k => by
        fin_cases k <;> simp [exShadow, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num) (by decide)⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [exShadow]
    · ext i; fin_cases i <;> simp [exShadow]
    · ext i; fin_cases i <;> simp [exShadow]
      norm_num
    · norm_num

example : ∀ T : ℝ³ ≃ₗ[ℝ] ℝ³, IsLocallyRupert (univ.image fun j => T (exShadow j)) :=
  bipyramid_locallyRupert_of_tie_with_parallel_faces exShadow_numbers (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra.PentagonalBipyramid
