module

public import MinimalityExtra
public import MinimalityExtra.CubeNormalForm

/-!
# Every combinatorial cube is locally Rupert

`MinimalityExtra.combinatorialCubeIsLocallyRupert`. There is no condition on the position.

1. If some view shows exactly one face, this is `Cube.oneFace`. Otherwise the determinants of three normals have the weak signs of
   the normal form `WP`, up to the names and a mirror image (`Cube.sg`, `Cube.rupert`).
2. Without parallel faces see `WP.not_parallel`.
3. Suppose that `a₀` and `a₁` are parallel, and the solid is not a prism (`WP.parallel`). All views are perpendicular to the normal
   `q₁` of these faces, up to a small tilt that makes one of the two visible. Look almost along the edge `a₀b₁`. If the angle of `a₀`
   between `b₁` and `c₀` is acute, let `c₀` be visible (`WP.par_acute`), otherwise `b₁` and `c₀` (`WP.par_obtuse`). Of the two parallel
   faces we may choose the visible one, and one choice gives one hill, unless the edge `b₀c₀` is parallel to `q₁`. The mirror image works
   unless `b₁c₁` is parallel to `q₁`. In the remaining case the solid is a right prism.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.CubeType

/-- Reorders a determinant of (negated) vectors. -/
local macro "sgm " h:term : tactic =>
  `(tactic| (have hh := $h; simp only [det3_expand, PiLp.neg_apply] at hh ⊢; linarith))

theorem det3_smul₁ (r : ℝ) (x y z : ℝ³) : det3 (r • x) y z = r * det3 x y z := by
  simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_smul_left (r : ℝ) (x y : ℝ³) : cross (r • x) y = r • cross x y := by
  ext t; fin_cases t <;> simp [cross] <;> ring

/-- `z` is not perpendicular to two different directions in the plane perpendicular to `q`, unless it is parallel to `q`. -/
theorem not_both {q x y z : ℝ³} (h : det3 q x y ≠ 0) (hz : cross q z ≠ 0) :
    ⟪z, cross q x⟫ ≠ 0 ∨ ⟪z, cross q y⟫ ≠ 0 := by
  by_contra hc
  push Not at hc
  have e : ∀ x, ⟪x, cross q z⟫ = -⟪z, cross q x⟫ := fun x => by
    rw [inner_cross, inner_cross]; simp only [det3_expand]; ring
  exact hz (eq_zero_of_perp h (by rw [inner_cross, det3_self_left]) (by rw [e, hc.1, neg_zero]) (by rw [e, hc.2, neg_zero]))

namespace WP
variable {V : Finset ℝ³} {q₁ q₂ q₃ q₄ q₅ q₆ u : ℝ³}

/-! ### Two parallel faces `a₀` and `a₁` -/

/-- Two parallel faces, and the angle of the face `a₀` between `b₁` and `c₀` is less than 90 degrees. -/
theorem par_acute {κ : ℝ} (w : WP V q₁ (κ • q₁) q₃ q₄ q₅ q₆) (hκ : 0 < κ) (h134 : 0 < det3 q₁ q₃ q₄)
    (hg : 0 < ⟪cross q₁ q₅, cross q₁ q₄⟫) (h35 : cross q₁ (cross q₃ q₅) ≠ 0) : IsLocallyRupert V := by
  classical
  obtain ⟨ε, ε0, e1, -, -, e2⟩ := exists_eps ⟪cross q₁ q₅, cross q₁ q₃⟫ 0 0 hg one_pos one_pos
    (not_both (x := q₄) (y := q₃) (fun h => h134.ne' (by sgm h)) h35)
  have dd : ∀ x, ⟪x, cross q₁ q₄ + ε • cross q₁ q₃⟫ = det3 q₁ q₄ x + ε * det3 q₁ q₃ x := fun x => by
    rw [inner_add_right, real_inner_smul_right, inner_cross, inner_cross]
  have d1 := dd q₁
  have d3 := dd q₃
  have d4 := dd q₄
  have d5 := dd q₅
  have d6 := dd q₆
  rw [det3_self_left, det3_self_left] at d1
  rw [det3_self_right, show det3 q₁ q₄ q₃ = -det3 q₁ q₃ q₄ by simp only [det3_expand]; ring] at d3
  rw [det3_self_right] at d4
  have m5 := mul_pos ε0 w.h135
  have m6 := mul_pos ε0 w.h136
  have m4 := mul_pos ε0 h134
  rw [← real_inner_smul_right, ← inner_add_right] at e1 e2
  have hq := real_inner_self_pos.2 (ne_of_det w.h135.ne').1
  generalize cross q₁ q₄ + ε • cross q₁ q₃ = d at *
  have ne := fun (U x : ℝ³) (h : 0 < ⟪-x, U⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, U⟫ < 0)
  rcases e2.lt_or_gt with h | h
  · obtain ⟨U, hU, -⟩ := EdgeShadow.exists_generic_view
      ({q₁, -q₃, q₄, q₅, q₆, cross q₁ q₅, -cross q₃ q₅} : Finset ℝ³) d q₁
    have s1 := hU q₁ (by simp) (Or.inr ⟨by linarith, hq⟩)
    have s3 := ne U _ (hU (-q₃) (by simp) (Or.inl (by rw [inner_neg_left]; linarith)))
    have s4 := hU q₄ (by simp) (Or.inl (by linarith))
    have s5 := hU q₅ (by simp) (Or.inl (by linarith [w.h145]))
    have s6 := hU q₆ (by simp) (Or.inl (by linarith [w.h146]))
    have k15 : 0 < det3 q₁ q₅ U := hU (cross q₁ q₅) (by simp) (Or.inl e1)
    have k35 : det3 q₃ q₅ U < 0 := ne U _ (hU (-cross q₃ q₅) (by simp) (Or.inl (by rw [inner_neg_left]; linarith)))
    obtain ⟨v, C⟩ := w.cube
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    refine C.rot.rot.two (i := 0) (i' := 1) (j := 0) (j' := 1) (k := 1) (k' := 0) h01 h01 h01.symm
      s5 (by show ⟪-q₆, U⟫ < 0; rw [inner_neg_left]; linarith) s1
      (by show ⟪-(κ • q₁), U⟫ < 0; rw [inner_neg_left, real_inner_smul_left]; linarith [mul_pos hκ s1])
      (by show ⟪-q₄, U⟫ < 0; rw [inner_neg_left]; linarith) s3 ?_ (Or.inl ?_)
    · exact (C.stepB 0 0 (j := 1) (j' := 0) h01.symm (by show 0 < det3 q₅ q₁ q₃; sgm w.h135)).gt
        (by show det3 q₅ q₁ U < 0; sgm k15)
    · exact (C.stepA 0 0 (i := 1) (i' := 0) h01.symm (by show 0 < det3 q₃ q₅ q₁; sgm w.h135)).gt k35
  · obtain ⟨U, hU, -⟩ := EdgeShadow.exists_generic_view
      ({-q₁, -q₃, q₄, q₅, q₆, cross q₁ q₅, cross q₃ q₅} : Finset ℝ³) d (-q₁)
    have s1 := ne U _ (hU (-q₁) (by simp) (Or.inr ⟨by rw [inner_neg_left]; linarith, by rw [inner_neg_neg]; exact hq⟩))
    have s3 := ne U _ (hU (-q₃) (by simp) (Or.inl (by rw [inner_neg_left]; linarith)))
    have k25 : 0 < det3 (κ • q₁) q₅ U := by
      rw [det3_smul₁]; exact mul_pos hκ (hU (cross q₁ q₅) (by simp) (Or.inl e1))
    exact w.seen₂ (u := U) s1 (by rw [real_inner_smul_left]; exact mul_neg_of_pos_of_neg hκ s1) s3
      (hU q₄ (by simp) (Or.inl (by linarith))) (hU q₅ (by simp) (Or.inl (by linarith [w.h145])))
      (hU q₆ (by simp) (Or.inl (by linarith [w.h146]))) k25.ne' (Or.inr ⟨k25, hU (cross q₃ q₅) (by simp) (Or.inl h)⟩)

/-- Two parallel faces, and the angle of the face `a₀` between `b₁` and `c₀` is at least 90 degrees. -/
theorem par_obtuse {κ : ℝ} (w : WP V q₁ (κ • q₁) q₃ q₄ q₅ q₆) (hκ : 0 < κ) (h134 : 0 < det3 q₁ q₃ q₄)
    (h156 : 0 < det3 q₁ q₅ q₆)
    (hg : ⟪cross q₁ q₅, cross q₁ q₄⟫ ≤ 0) (h35 : cross q₁ (cross q₃ q₅) ≠ 0) : IsLocallyRupert V := by
  classical
  have n4 : 0 < ⟪cross q₁ q₄, cross q₁ q₄⟫ := real_inner_self_pos.2 (cross_ne_zero w.h145.ne')
  have g3 : 0 < ⟪cross q₁ q₃, cross q₁ q₄⟫ := by
    have e : det3 q₁ q₃ q₅ * ⟪cross q₁ q₄, cross q₁ q₄⟫ = det3 q₁ q₄ q₅ * ⟪cross q₁ q₃, cross q₁ q₄⟫ +
        det3 q₁ q₃ q₄ * ⟪cross q₁ q₅, cross q₁ q₄⟫ := by
      simp only [cross_expand]; generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
    refine pos_of_mul_pos_right (a := det3 q₁ q₄ q₅) ?_ w.h145.le
    linarith [mul_pos w.h135 n4, mul_nonneg h134.le (neg_nonneg.2 hg)]
  have g6 : ⟪cross q₁ q₆, cross q₁ q₄⟫ < 0 := by
    have e : det3 q₁ q₄ q₆ * ⟪cross q₁ q₅, cross q₁ q₄⟫ = det3 q₁ q₅ q₆ * ⟪cross q₁ q₄, cross q₁ q₄⟫ +
        det3 q₁ q₄ q₅ * ⟪cross q₁ q₆, cross q₁ q₄⟫ := by
      simp only [cross_expand]; generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
    refine neg_of_mul_neg_right (a := det3 q₁ q₄ q₅) ?_ w.h145.le
    linarith [mul_pos h156 n4, mul_nonneg w.h146.le (neg_nonneg.2 hg)]
  obtain ⟨ε, ε0, e4, e3, e6, e2⟩ := exists_eps ⟪cross q₁ q₄, cross q₁ q₅⟫ ⟪cross q₁ q₃, cross q₁ q₅⟫
    (-⟪cross q₁ q₆, cross q₁ q₅⟫) n4 g3 (neg_pos.2 g6) (not_both (x := q₄) (y := q₅) w.h145.ne' h35)
  have dd : ∀ x, ⟪x, cross q₁ q₄ + ε • cross q₁ q₅⟫ = det3 q₁ q₄ x + ε * det3 q₁ q₅ x := fun x => by
    rw [inner_add_right, real_inner_smul_right, inner_cross, inner_cross]
  have d1 := dd q₁
  have d3 := dd q₃
  have d4 := dd q₄
  have d5 := dd q₅
  have d6 := dd q₆
  rw [det3_self_left, det3_self_left] at d1
  rw [show det3 q₁ q₄ q₃ = -det3 q₁ q₃ q₄ by simp only [det3_expand]; ring,
    show det3 q₁ q₅ q₃ = -det3 q₁ q₃ q₅ by simp only [det3_expand]; ring] at d3
  rw [det3_self_right, show det3 q₁ q₅ q₄ = -det3 q₁ q₄ q₅ by simp only [det3_expand]; ring] at d4
  rw [det3_self_right] at d5
  have m5 := mul_pos ε0 w.h135
  have m6 := mul_pos ε0 h156
  have m4 := mul_pos ε0 w.h145
  have e6' : ⟪cross q₁ q₆, cross q₁ q₄⟫ + ε * ⟪cross q₁ q₆, cross q₁ q₅⟫ < 0 := by linarith
  rw [← real_inner_smul_right, ← inner_add_right] at e4 e3 e6' e2
  have hq := real_inner_self_pos.2 (ne_of_det w.h135.ne').1
  clear e6 g3 g6 hg n4 dd
  generalize cross q₁ q₄ + ε • cross q₁ q₅ = d at *
  have ne := fun (U x : ℝ³) (h : 0 < ⟪-x, U⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, U⟫ < 0)
  obtain ⟨v, C⟩ := w.cube
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- the heights on the two parallel faces
  have H : ∀ U : ℝ³, 0 < ⟪cross q₁ q₃, U⟫ → 0 < ⟪cross q₁ q₄, U⟫ → ⟪cross q₁ q₆, U⟫ < 0 →
      ⟪v 0 0 1, U⟫ < ⟪v 0 0 0, U⟫ ∧ ⟪v 0 1 1, U⟫ < ⟪v 0 0 1, U⟫ ∧ ⟪v 0 1 1, U⟫ < ⟪v 0 1 0, U⟫ ∧
      ⟪v 1 0 1, U⟫ < ⟪v 1 0 0, U⟫ ∧ ⟪v 1 1 1, U⟫ < ⟪v 1 0 1, U⟫ ∧ ⟪v 1 1 1, U⟫ < ⟪v 1 1 0, U⟫ := by
    intro U k3 k4 k6
    have k3' : 0 < det3 (κ • q₁) q₃ U := by rw [det3_smul₁]; exact mul_pos hκ k3
    have k4' : 0 < det3 (κ • q₁) q₄ U := by rw [det3_smul₁]; exact mul_pos hκ k4
    have k6' : det3 (κ • q₁) q₆ U < 0 := by rw [det3_smul₁]; exact mul_neg_of_pos_of_neg hκ k6
    rw [cross_expand] at k3 k4 k6
    have w2 := w.h236
    have w3 := w.h245
    generalize κ • q₁ = q₂ at *
    exact ⟨(C.stepC 0 0 (k := 1) (k' := 0) h01.symm w.h135).lt k3,
      (C.stepB 1 0 (j := 0) (j' := 1) h01 (by show 0 < det3 (-q₆) q₁ (-q₄); sgm w.h146)).gt
        (by show det3 (-q₆) q₁ U < 0; sgm k6),
      (C.stepC 0 1 (k := 0) (k' := 1) h01 (by show 0 < det3 q₁ (-q₄) (-q₆); sgm w.h146)).gt
        (by show det3 q₁ (-q₄) U < 0; sgm k4),
      (C.stepC 1 0 (k := 0) (k' := 1) h01 (by show 0 < det3 (-q₂) q₃ (-q₆); sgm w2)).gt
        (by show det3 (-q₂) q₃ U < 0; sgm k3'),
      (C.stepB 1 1 (j := 1) (j' := 0) h01.symm (by show 0 < det3 (-q₆) (-q₂) q₃; sgm w2)).lt
        (by show 0 < det3 (-q₆) (-q₂) U; sgm k6'),
      (C.stepC 1 1 (k := 1) (k' := 0) h01.symm (by show 0 < det3 (-q₂) (-q₄) q₅; sgm w3)).lt
        (by show 0 < det3 (-q₂) (-q₄) U; sgm k4')⟩
  have S : Step V q₃ q₅ (v 1 0 0) (v 0 0 0) :=
    C.stepA 0 0 (i := 1) (i' := 0) h01.symm (by show 0 < det3 q₃ q₅ q₁; sgm w.h135)
  rcases e2.lt_or_gt with h | h
  · obtain ⟨U, hU, -⟩ := EdgeShadow.exists_generic_view
      ({q₁, -q₃, -q₄, q₅, q₆, cross q₁ q₃, cross q₁ q₄, -cross q₁ q₆, -cross q₃ q₅} : Finset ℝ³) d q₁
    have s1 := hU q₁ (by simp) (Or.inr ⟨by linarith, hq⟩)
    have s3 := ne U _ (hU (-q₃) (by simp) (Or.inl (by rw [inner_neg_left]; linarith)))
    have s4 := hU (-q₄) (by simp) (Or.inl (by rw [inner_neg_left]; linarith))
    have s5 := hU q₅ (by simp) (Or.inl (by linarith [w.h145]))
    have s6 := hU q₆ (by simp) (Or.inl (by linarith [w.h146]))
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := H U (hU _ (by simp) (Or.inl e3)) (hU _ (by simp) (Or.inl e4))
      (ne U _ (hU (-cross q₁ q₆) (by simp) (Or.inl (by rw [inner_neg_left]; linarith))))
    have x7 := S.gt (ne U _ (hU (-cross q₃ q₅) (by simp) (Or.inl (by rw [inner_neg_left]; linarith))))
    refine C.three (i := 0) (i' := 1) (j := 1) (j' := 0) (k := 0) (k' := 1) h01 h01.symm h01
      s1 (by show ⟪-(κ • q₁), U⟫ < 0; rw [inner_neg_left, real_inner_smul_left]; linarith [mul_pos hκ s1])
      s4 s3 s5 (by show ⟪-q₆, U⟫ < 0; rw [inner_neg_left]; linarith) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y1 y2 y3 y4 <;> linarith only [x7, y1, x1, x2, x6, y2]
  · obtain ⟨U, hU, -⟩ := EdgeShadow.exists_generic_view
      ({-q₁, -q₃, -q₄, q₅, q₆, cross q₁ q₃, cross q₁ q₄, -cross q₁ q₆, cross q₃ q₅} : Finset ℝ³) d (-q₁)
    have s1 := ne U _ (hU (-q₁) (by simp) (Or.inr ⟨by rw [inner_neg_left]; linarith, by rw [inner_neg_neg]; exact hq⟩))
    have s3 := ne U _ (hU (-q₃) (by simp) (Or.inl (by rw [inner_neg_left]; linarith)))
    have s4 := hU (-q₄) (by simp) (Or.inl (by rw [inner_neg_left]; linarith))
    have s5 := hU q₅ (by simp) (Or.inl (by linarith [w.h145]))
    have s6 := hU q₆ (by simp) (Or.inl (by linarith [w.h146]))
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := H U (hU _ (by simp) (Or.inl e3)) (hU _ (by simp) (Or.inl e4))
      (ne U _ (hU (-cross q₁ q₆) (by simp) (Or.inl (by rw [inner_neg_left]; linarith))))
    have x7 := S.lt (u := U) (hU (cross q₃ q₅) (by simp) (Or.inl h))
    refine C.three (i := 1) (i' := 0) (j := 1) (j' := 0) (k := 0) (k' := 1) h01.symm h01.symm h01
      (by show 0 < ⟪-(κ • q₁), U⟫; rw [inner_neg_left, real_inner_smul_left]; linarith [mul_neg_of_pos_of_neg hκ s1])
      s1 s4 s3 s5 (by show ⟪-q₆, U⟫ < 0; rw [inner_neg_left]; linarith) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y1 y2 y3 y4 <;> linarith only [x7, y1, x4, x5, x3, y2]

theorem parallel (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (hp : cross q₁ q₂ = 0) : IsLocallyRupert V := by
  have hq := real_inner_self_pos.2 (ne_of_det w.h135.ne').1
  obtain ⟨κ, rfl⟩ : ∃ κ : ℝ, q₂ = κ • q₁ := by
    refine ⟨⟪q₁, q₂⟫ / ⟪q₁, q₁⟫, ext_inner_right ℝ fun z => ?_⟩
    rw [real_inner_smul_left, div_mul_eq_mul_div, eq_div_iff hq.ne', mul_comm]
    exact cross_self_left hp z
  have hκ : 0 < κ := by
    have := w.h245
    rw [det3_smul₁] at this
    exact pos_of_mul_pos_left this w.h145.le
  have half : ∀ {κ : ℝ} {q₁ q₃ q₄ q₅ q₆ : ℝ³} (_ : WP V q₁ (κ • q₁) q₃ q₄ q₅ q₆), 0 < κ → 0 < det3 q₁ q₃ q₄ →
      0 < det3 q₁ q₅ q₆ → cross q₁ (cross q₃ q₅) ≠ 0 → IsLocallyRupert V := by
    intro κ q₁ q₃ q₄ q₅ q₆ w hκ h134 h156 h35
    rcases lt_or_ge 0 ⟪cross q₁ q₅, cross q₁ q₄⟫ with hg | hg
    · exact w.par_acute hκ h134 hg h35
    · exact w.par_obtuse hκ h134 h156 hg h35
  obtain ⟨v, C⟩ := w.cube
  have z1 : ∀ x : ℝ³, ⟪-(κ • q₁), cross q₁ x⟫ = 0 := fun x => by
    rw [inner_neg_left, real_inner_smul_left, inner_cross, det3_self_left, mul_zero, neg_zero]
  rcases w.h134.lt_or_eq with h134 | h134
  · rcases w.h156.lt_or_eq with h156 | h156
    · by_cases h35 : cross q₁ (cross q₃ q₅) = 0
      · by_cases h46 : cross q₁ (cross q₄ q₆) = 0
        · -- a right prism
          have perp : ∀ {z x : ℝ³}, cross q₁ z = 0 → ⟪q₁, z⟫ ≠ 0 → ⟪z, x⟫ = 0 → ⟪x, q₁⟫ = 0 := by
            intro z x h h1 h2
            have := cross_self_left h x
            rw [h2, mul_zero] at this
            rw [real_inner_comm]
            exact (mul_eq_zero.1 this.symm).resolve_left h1
          have n35 : ⟪q₁, cross q₃ q₅⟫ ≠ 0 := by rw [inner_cross]; exact fun h => w.h135.ne' (by sgm h)
          have n46 : ⟪q₁, cross q₄ q₆⟫ ≠ 0 := by rw [inner_cross]; exact fun h => w.h146.ne' (by sgm h)
          refine C.prism (ne_of_det w.h135.ne').1 (fun j => ?_) (fun k => ?_)
          · fin_cases j
            · exact perp h35 n35 (det3_self_left _ _)
            · show ⟪-q₄, q₁⟫ = 0; rw [inner_neg_left, perp h46 n46 (det3_self_left _ _), neg_zero]
          · fin_cases k
            · exact perp h35 n35 (det3_self_right _ _)
            · show ⟪-q₆, q₁⟫ = 0; rw [inner_neg_left, perp h46 n46 (det3_self_right _ _), neg_zero]
        · have w' := w.mir
          have e : -q₁ = κ⁻¹ • -(κ • q₁) := by rw [smul_neg, smul_smul, inv_mul_cancel₀ hκ.ne', one_smul]
          rw [e] at w'
          have t1 : 0 < det3 (κ • q₁) q₅ q₆ := by rw [det3_smul₁]; exact mul_pos hκ h156
          have t2 : 0 < det3 (κ • q₁) q₃ q₄ := by rw [det3_smul₁]; exact mul_pos hκ h134
          refine half w' (inv_pos.2 hκ) ?_ ?_ ?_
          · generalize κ • q₁ = q₂ at *; sgm t1
          · generalize κ • q₁ = q₂ at *; sgm t2
          · rw [cross_neg_neg q₆ q₄, cross_flip q₄ q₆, cross_neg_neg, cross_smul_left]
            exact smul_ne_zero hκ.ne' h46
      · exact half w hκ h134 h156 h35
    · refine C.rot.prism (e := cross q₁ q₅) (cross_ne_zero (z := q₃) fun h => w.h135.ne' (by sgm h)) (fun j => ?_) (fun k => ?_)
      · fin_cases j
        · show ⟪q₅, _⟫ = 0; rw [inner_cross, det3_self_right]
        · show ⟪-q₆, _⟫ = 0; rw [inner_neg_left, inner_cross, ← h156, neg_zero]
      · fin_cases k
        · show ⟪q₁, _⟫ = 0; rw [inner_cross, det3_self_left]
        · exact z1 _
  · refine C.rot.rot.prism (e := cross q₁ q₄) (cross_ne_zero w.h145.ne') (fun j => ?_) (fun k => ?_)
    · fin_cases j
      · show ⟪q₁, _⟫ = 0; rw [inner_cross, det3_self_left]
      · exact z1 _
    · fin_cases k
      · show ⟪q₃, _⟫ = 0; rw [inner_cross]; sgm h134
      · show ⟪-q₄, _⟫ = 0; rw [inner_neg_left, inner_cross, det3_self_right, neg_zero]

/-- The theorem for normals in normal form. -/
theorem rupert (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) : IsLocallyRupert V := by
  by_cases ha : cross q₁ q₂ = 0
  · exact w.parallel ha
  by_cases hb : cross q₃ q₄ = 0
  · exact w.rot.parallel hb
  by_cases hc : cross q₅ q₆ = 0
  · exact w.rot.rot.parallel hc
  exact w.not_parallel ha hb hc

end WP

/-! ### The names of the faces -/

section
variable {V : Finset ℝ³} {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³}

/-- The signs of the determinants of two opposite normals and a third one, for two pairs. -/
def Sg (a b : Fin 2 → ℝ³) : Prop :=
  det3 (a 0) (a 1) (b 0) ≤ 0 ∧ 0 ≤ det3 (a 0) (a 1) (b 1) ∧ det3 (b 0) (b 1) (a 0) ≤ 0 ∧ 0 ≤ det3 (b 0) (b 1) (a 1)

theorem Sg.symm (h : Sg a b) : Sg b a := ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

theorem Sg.neg_flip (h : Sg (fun i => a (1 - i)) b) : Sg (fun i => -a i) (fun i => -b i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [sub_zero, sub_self] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · sgm h1
  · sgm h2
  · sgm h4
  · sgm h3

/-- Exchanging the names in both pairs changes nothing. -/
theorem Sg.flip_flip (h : Sg a b) : Sg (fun i => a (1 - i)) (fun i => b (1 - i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_zero, sub_self]
  · sgm h2
  · sgm h1
  · sgm h4
  · sgm h3

theorem sign_cases {x y z t : ℝ} (h1 : 0 ≤ x * z) (h2 : y * z ≤ 0) (h3 : x * t ≤ 0) (h4 : 0 ≤ y * t)
    (h5 : x = 0 → y = 0 → z * t ≤ 0) (h6 : z = 0 → t = 0 → x * y ≤ 0) :
    (x ≤ 0 ∧ 0 ≤ y ∧ z ≤ 0 ∧ 0 ≤ t) ∨ (0 ≤ x ∧ y ≤ 0 ∧ 0 ≤ z ∧ t ≤ 0) := by
  rcases lt_trichotomy x 0 with x0 | x0 | x0 <;> rcases lt_trichotomy y 0 with y0 | y0 | y0 <;>
    rcases lt_trichotomy z 0 with z0 | z0 | z0 <;> rcases lt_trichotomy t 0 with t0 | t0 | t0 <;>
    first
    | exact Or.inl ⟨by linarith only [x0], by linarith only [y0], by linarith only [z0], by linarith only [t0]⟩
    | exact Or.inr ⟨by linarith only [x0], by linarith only [y0], by linarith only [z0], by linarith only [t0]⟩
    | exact absurd h1 (by nlinarith only [h3, x0, t0, h2, y0, z0, h4, h1])
    | exact absurd (h5 x0 y0) (by nlinarith only [z0, t0])
    | exact absurd (h6 z0 t0) (by nlinarith only [x0, y0])

/-- If the normals of two opposite faces are both parallel to the plane of the others, the signs are opposite. -/
theorem Cube.opp (C : Cube V v a b c) (h1 : det3 (a 0) (a 1) (b 0) = 0) (h2 : det3 (a 0) (a 1) (b 1) = 0) :
    det3 (b 0) (b 1) (a 0) * det3 (b 0) (b 1) (a 1) ≤ 0 := by
  have e : ∀ z, det3 (b 0) (b 1) (a 1) * ⟪a 0, z⟫ = det3 (b 0) (b 1) (a 0) * ⟪a 1, z⟫ -
      det3 (a 0) (a 1) (b 1) * ⟪b 0, z⟫ + det3 (a 0) (a 1) (b 0) * ⟪b 1, z⟫ := by
    intro z
    simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have e' := e (v 1 0 0 - v 0 0 0)
  rw [h1, h2, zero_mul, zero_mul, sub_zero, add_zero] at e'
  have p0 := C.a1 0 1 0 0 0 0 (by decide)
  have p1 := C.a1 1 0 0 0 0 0 (by decide)
  rw [← neg_sub, inner_neg_right, neg_lt_zero] at p1
  generalize det3 (b 0) (b 1) (a 0) = z at *
  generalize det3 (b 0) (b 1) (a 1) = t at *
  generalize ⟪a 0, v 1 0 0 - v 0 0 0⟫ = p at *
  generalize ⟪a 1, v 1 0 0 - v 0 0 0⟫ = q at *
  by_contra h
  push Not at h
  have : (z * t) * q = t * t * p := by linear_combination (-t) * e'
  linarith [mul_pos h p1, mul_nonneg (mul_self_nonneg t) (neg_pos.2 p0).le]

theorem Cube.sg (C : Cube V v a b c) (hV : ¬ HasInwardMotion V) : Sg a b ∨ Sg (fun i => a (1 - i)) b := by
  have pr : ∀ i i' j j' : Fin 2, i ≠ i' → j ≠ j' → det3 (a i) (b j) (a i') * det3 (a i) (b j) (b j') ≤ 0 := by
    intro i i' j j' hi hj
    by_cases h1 : det3 (a i) (b j) (a i') = 0
    · rw [h1, zero_mul]
    by_cases h2 : det3 (a i) (b j) (b j') = 0
    · rw [h2, mul_zero]
    exact (C.pair hV hi hj h1 h2).le
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h00 := pr 0 1 0 1 h01 h01
  have h0 := pr 0 1 1 0 h01 h01.symm
  have h10 := pr 1 0 0 1 h01.symm h01
  have h11 := pr 1 0 1 0 h01.symm h01.symm
  have o1 := C.opp
  have o2 := C.rot.swap.opp
  rw [show det3 (a 0) (b 0) (a 1) = -det3 (a 0) (a 1) (b 0) by simp only [det3_expand]; ring,
    show det3 (a 0) (b 0) (b 1) = det3 (b 0) (b 1) (a 0) by simp only [det3_expand]; ring] at h00
  rw [show det3 (a 0) (b 1) (a 1) = -det3 (a 0) (a 1) (b 1) by simp only [det3_expand]; ring,
    show det3 (a 0) (b 1) (b 0) = -det3 (b 0) (b 1) (a 0) by simp only [det3_expand]; ring] at h0
  rw [show det3 (a 1) (b 0) (a 0) = det3 (a 0) (a 1) (b 0) by simp only [det3_expand]; ring,
    show det3 (a 1) (b 0) (b 1) = det3 (b 0) (b 1) (a 1) by simp only [det3_expand]; ring] at h10
  rw [show det3 (a 1) (b 1) (a 0) = det3 (a 0) (a 1) (b 1) by simp only [det3_expand]; ring,
    show det3 (a 1) (b 1) (b 0) = -det3 (b 0) (b 1) (a 1) by simp only [det3_expand]; ring] at h11
  rcases sign_cases (by linarith) (by linarith) h10 (by linarith) o1 o2 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sub_zero, sub_self]
    · sgm h1
    · sgm h2
    · exact h4
    · exact h3

theorem of_sg (C : Cube V v a b c) (ab : Sg a b) (bc : Sg b c) (ca : Sg c a) : IsLocallyRupert V := by
  have pos : ∀ {v : Fin 2 → Fin 2 → Fin 2 → ℝ³} {a b c : Fin 2 → ℝ³} (_ : Cube V v a b c), Sg a b → Sg b c → Sg c a →
      0 < det3 (a 0) (b 0) (c 0) → IsLocallyRupert V := by
    intro v a b c C ab bc ca hd
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have d110 := C.det_two (k := 0) h01 h01 hd
    have d011 := C.det_two_bc (i := 0) h01 h01 hd
    have d101 := C.det_two_ac (j := 0) h01 h01 hd
    have d100 := C.det_flip h01 hd
    have d010 := C.det_flip h01.symm d110
    have d001 := C.det_flip h01.symm d101
    have d111 := C.det_flip h01 d011
    obtain ⟨x1, x2, x3, x4⟩ := ab
    obtain ⟨y1, y2, y3, y4⟩ := bc
    obtain ⟨z1, z2, z3, z4⟩ := ca
    have C' : Cube V v ![a 0, -(-a 1)] ![b 0, -(-b 1)] ![c 0, -(-c 1)] := by
      have e : ∀ n : Fin 2 → ℝ³, ![n 0, -(-n 1)] = n := fun n => by ext i : 1; fin_cases i <;> simp
      rw [e, e, e]; exact C
    exact WP.rupert (q₁ := a 0) (q₂ := -a 1) (q₃ := b 0) (q₄ := -b 1) (q₅ := c 0) (q₆ := -c 1)
      ⟨⟨v, C'⟩, hd, by sgm d001, by sgm d010, by sgm d011, by sgm d100, by sgm d101, by sgm d110, by sgm d111,
        by sgm x1, by sgm x2, by sgm z3, by sgm z4, by sgm x3, by sgm z1, by sgm x4, by sgm z2,
        by sgm y1, by sgm y2, by sgm y3, by sgm y4⟩
  rcases (C.det_ne 0 0 0).lt_or_gt with hd | hd
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    have d100 := C.det_flip' h01 hd
    exact pos C.flip.flipB.flipC ab.flip_flip bc.flip_flip ca.flip_flip (C.det_two_bc (i := 1) h01 h01 d100)
  · exact pos C ab bc ca hd

theorem Sg.flip_right (h : Sg (fun i => a (1 - i)) b) : Sg a (fun i => b (1 - i)) := by
  simpa only [sub_sub_cancel] using h.flip_flip

/-- **Every combinatorial cube is locally Rupert.** -/
theorem Cube.rupert (C : Cube V v a b c) : IsLocallyRupert V := by
  by_cases hV : HasInwardMotion V
  · exact hV.isLocallyRupert
  have back : IsLocallyRupert (V.image Neg.neg) → IsLocallyRupert V := _root_.Minimality.Frame.isLocallyRupert_neg V
  rcases C.sg hV with ab | ab <;> rcases C.rot.sg hV with bc | bc <;> rcases C.rot.rot.sg hV with ca | ca
  · exact of_sg C ab bc ca
  · -- only the third pair of signs is reversed: a mirror image, and new names for `b`
    exact back (of_sg C.neg.flipB (a := fun i => -a i) (b := fun j => -b (1 - j)) (c := fun k => -c k)
      (Sg.neg_flip (a := a) (b := fun i => b (1 - i)) ab.flip_flip)
      (Sg.neg_flip (a := fun i => b (1 - i)) (b := c) (by simpa only [sub_sub_cancel] using bc)) ca.neg_flip)
  · exact back (of_sg C.neg.flip (a := fun i => -a (1 - i)) (b := fun j => -b j) (c := fun k => -c k)
      (Sg.neg_flip (a := fun i => a (1 - i)) (b := b) (by simpa only [sub_sub_cancel] using ab)) bc.neg_flip
      (Sg.neg_flip (a := c) (b := fun i => a (1 - i)) ca.flip_flip))
  · exact of_sg C.flipC ab bc.flip_right ca
  · exact back (of_sg C.neg.flipC (a := fun i => -a i) (b := fun j => -b j) (c := fun k => -c (1 - k)) ab.neg_flip
      (Sg.neg_flip (a := b) (b := fun i => c (1 - i)) bc.flip_flip)
      (Sg.neg_flip (a := fun i => c (1 - i)) (b := a) (by simpa only [sub_sub_cancel] using ca)))
  · exact of_sg C.flip ab bc ca.flip_right
  · exact of_sg C.flipB ab.flip_right bc ca
  · exact back (of_sg C.neg ab.neg_flip bc.neg_flip ca.neg_flip)

end

theorem _root_.MinimalityExtra.combinatorialCubeIsLocallyRupert :
    MinimalityExtra.CombinatorialCubeIsLocallyRupert := by
  intro v a b c h
  have nrm : ∀ f : ℝ³ →ᵃ[ℝ] ℝ, ∃ N : ℝ³, ∀ y z, f y - f z = ⟪N, y - z⟫ := exists_normal_of_affine
  choose A A1 using fun s => nrm (a s)
  choose B B1 using fun s => nrm (b s)
  choose D D1 using fun s => nrm (c s)
  have C : Cube (univ.image fun e : Fin 2 × Fin 2 × Fin 2 => v e.1 e.2.1 e.2.2) v A B D := by
    refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [eq_comm]
    · intro i j k j' k'
      rw [← A1, (h i j' k' i).1 rfl, (h i j k i).1 rfl, sub_zero]
    · intro i i' j k j' k' hi
      rw [← A1, (h i j k i).1 rfl, sub_zero]; exact (h i' j' k' i).2.1 hi
    · intro i j k i' k'
      rw [← B1, (h i' j k' j).2.2.1 rfl, (h i j k j).2.2.1 rfl, sub_zero]
    · intro i j j' k i' k' hj
      rw [← B1, (h i j k j).2.2.1 rfl, sub_zero]; exact (h i' j' k' j).2.2.2.1 hj
    · intro i j k i' j'
      rw [← D1, (h i' j' k k).2.2.2.2.1 rfl, (h i j k k).2.2.2.2.1 rfl, sub_zero]
    · intro i j k k' i' j' hk
      rw [← D1, (h i j k k).2.2.2.2.1 rfl, sub_zero]; exact (h i' j' k' k).2.2.2.2.2 hk
  exact C.rupert

end Minimality.CubeType
