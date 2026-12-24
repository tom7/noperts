module

public import MinimalityExtra.CubePrism

/-!
# Solids of the type of the cube without parallel faces

Let `q₁ … q₆ = a₀, -a₁, b₀, -b₁, c₀, -c₁`, for the outer normals of the faces, and suppose that no `det (qᵢ, qⱼ, qₖ)`,
`i < j < k`, is negative (`WP`). The names can be rotated (`WP.rot`) and reversed (`WP.mir`). Without parallel faces the solid
is locally Rupert (`WP.not_parallel`):

1. The edges `a₀b₁`, `b₁c₀`, `c₀a₁` form a path. Their directions are `u = q₁ × q₄`, `w = q₄ × q₅`, `t = q₂ × q₅`. Close to `u`
   there is a view that shows `a₁` and `c₀`. If it does not have one hill, then `u · w ≤ 0` (`WP.edge₁₄`). In the
   same way `t · w ≥ 0`.
2. If `u · w < 0 < t · w`, there is a view close to `w` with one hill (`WP.edge₄₅`).
3. So, up to the names, `u · w = 0`. Then `u · t ≤ 0`, or the solid is a prism, or a tilt of `w` works (`WP.tie_s`).
   Two identities show that `c₀` is perpendicular to `u` (`WP.tie_zero`), and the same argument at the neighboring path shows
   this for `c₁`. So these faces would be parallel (`WP.no_tie`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.CubeType

/-- Outer normals in normal form: `a₀, -a₁, b₀, -b₁, c₀, -c₁`. No determinant of three of them, in this order, is
negative, and those with one normal of each pair are positive. -/
structure WP (V : Finset ℝ³) (q₁ q₂ q₃ q₄ q₅ q₆ : ℝ³) : Prop where
  cube : ∃ v, Cube V v ![q₁, -q₂] ![q₃, -q₄] ![q₅, -q₆]
  h135 : 0 < det3 q₁ q₃ q₅
  h136 : 0 < det3 q₁ q₃ q₆
  h145 : 0 < det3 q₁ q₄ q₅
  h146 : 0 < det3 q₁ q₄ q₆
  h235 : 0 < det3 q₂ q₃ q₅
  h236 : 0 < det3 q₂ q₃ q₆
  h245 : 0 < det3 q₂ q₄ q₅
  h246 : 0 < det3 q₂ q₄ q₆
  h123 : 0 ≤ det3 q₁ q₂ q₃
  h124 : 0 ≤ det3 q₁ q₂ q₄
  h125 : 0 ≤ det3 q₁ q₂ q₅
  h126 : 0 ≤ det3 q₁ q₂ q₆
  h134 : 0 ≤ det3 q₁ q₃ q₄
  h156 : 0 ≤ det3 q₁ q₅ q₆
  h234 : 0 ≤ det3 q₂ q₃ q₄
  h256 : 0 ≤ det3 q₂ q₅ q₆
  h345 : 0 ≤ det3 q₃ q₄ q₅
  h346 : 0 ≤ det3 q₃ q₄ q₆
  h356 : 0 ≤ det3 q₃ q₅ q₆
  h456 : 0 ≤ det3 q₄ q₅ q₆

/-- Reorders a determinant of (negated) vectors. -/
local macro "sgm " h:term : tactic =>
  `(tactic| (have hh := $h; simp only [det3_expand, PiLp.neg_apply] at hh ⊢; linarith))

/-- A vector `d` in terms of three others. -/
theorem cram4 (a b c d z : ℝ³) :
    det3 a b c * ⟪d, z⟫ = det3 d b c * ⟪a, z⟫ + det3 a d c * ⟪b, z⟫ + det3 a b d * ⟪c, z⟫ := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

theorem cross_neg_neg (x y : ℝ³) : cross (-x) (-y) = cross x y := by
  ext i; fin_cases i <;> simp [cross]

theorem cross_flip (x y : ℝ³) : cross y x = -cross x y := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem ne_of_det {x y z : ℝ³} (h : det3 x y z ≠ 0) : x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact h (by simp [det3_expand])

namespace WP
variable {V : Finset ℝ³} {q₁ q₂ q₃ q₄ q₅ q₆ u : ℝ³}

theorem rot (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) : WP V q₃ q₄ q₅ q₆ q₁ q₂ :=
  ⟨w.cube.elim fun _ C => ⟨_, C.rot⟩, by sgm w.h135, by sgm w.h235, by sgm w.h136, by sgm w.h236, by sgm w.h145, by sgm w.h245, by sgm w.h146, by sgm w.h246, by sgm w.h345, by sgm w.h346, by sgm w.h134, by sgm w.h234, by sgm w.h356, by sgm w.h123, by sgm w.h456, by sgm w.h124, by sgm w.h156, by sgm w.h256, by sgm w.h125, by sgm w.h126⟩

theorem mir (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) : WP V (-q₂) (-q₁) (-q₆) (-q₅) (-q₄) (-q₃) := by
  refine ⟨w.cube.elim fun v C => ⟨fun i j k => v (1 - i) (1 - k) (1 - j), ?_⟩, by sgm w.h246, by sgm w.h236, by sgm w.h245, by sgm w.h235, by sgm w.h146, by sgm w.h136, by sgm w.h145, by sgm w.h135, by sgm w.h126, by sgm w.h125, by sgm w.h124, by sgm w.h123, by sgm w.h256, by sgm w.h234, by sgm w.h156, by sgm w.h134, by sgm w.h456, by sgm w.h356, by sgm w.h346, by sgm w.h345⟩
  · have e : ∀ x y : ℝ³, ![-y, - -x] = fun i : Fin 2 => ![x, -y] (1 - i) := fun x y => by
      ext i : 1; fin_cases i <;> simp
    rw [e, e, e]
    exact C.flip.flipB.flipC.swap

/-! ### Two views -/

/-- The view that shows `a₁` and `c₀`. -/
theorem seen₂ (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (s1 : ⟪q₁, u⟫ < 0) (s2 : ⟪q₂, u⟫ < 0) (s3 : ⟪q₃, u⟫ < 0) (s4 : 0 < ⟪q₄, u⟫)
    (s5 : 0 < ⟪q₅, u⟫) (s6 : 0 < ⟪q₆, u⟫) (h25 : det3 q₂ q₅ u ≠ 0)
    (h : 0 < det3 q₄ q₅ u ∨ 0 < det3 q₂ q₅ u ∧ 0 < det3 q₃ q₅ u) : IsLocallyRupert V := by
  obtain ⟨v, C⟩ := w.cube
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have t2 : 0 < ⟪-q₂, u⟫ := by rw [inner_neg_left]; linarith
  have t4 : ⟪-q₄, u⟫ < 0 := by rw [inner_neg_left]; linarith
  have t6 : ⟪-q₆, u⟫ < 0 := by rw [inner_neg_left]; linarith
  rcases h25.lt_or_gt with s | s
  · have h45 : 0 < det3 q₄ q₅ u := by
      rcases h with h | h
      · exact h
      · exact absurd h.1 s.not_gt
    refine C.rot.rot.two (i := 0) (i' := 1) (j := 1) (j' := 0) (k := 0) (k' := 1) h01 h01.symm h01
      s5 t6 t2 s1 s3 t4 ?_ (Or.inl ?_)
    · exact (C.stepB 0 1 (j := 0) (j' := 1) h01 (by show 0 < det3 q₅ (-q₂) (-q₄); sgm w.h245)).gt
        (by show det3 q₅ (-q₂) u < 0; sgm s)
    · exact (C.stepA 1 0 (i := 0) (i' := 1) h01 (by show 0 < det3 (-q₄) q₅ (-q₂); sgm w.h245)).gt
        (by show det3 (-q₄) q₅ u < 0; sgm h45)
  · have h35 : 0 < det3 q₃ q₅ u := by
      rcases h with h | h
      · have e : det3 q₃ q₅ u * det3 q₂ q₄ q₅ = det3 q₂ q₅ u * det3 q₃ q₄ q₅ + det3 q₄ q₅ u * det3 q₂ q₃ q₅ := by
          simp only [det3_expand]; ring
        refine pos_of_mul_pos_left (b := det3 q₂ q₄ q₅) ?_ w.h245.le
        rw [e]; exact add_pos_of_nonneg_of_pos (mul_nonneg s.le w.h345) (mul_pos h w.h235)
      · exact h.2
    refine C.rot.rot.two (i := 0) (i' := 1) (j := 1) (j' := 0) (k := 1) (k' := 0) h01 h01.symm h01.symm
      s5 t6 t2 s1 t4 s3 ?_ (Or.inl ?_)
    · exact (C.stepB 0 1 (j := 0) (j' := 1) h01 (by show 0 < det3 q₅ (-q₂) (-q₄); sgm w.h245)).lt
        (by show 0 < det3 q₅ (-q₂) u; sgm s)
    · exact (C.stepA 0 0 (i := 1) (i' := 0) h01.symm (by show 0 < det3 q₃ q₅ q₁; sgm w.h135)).lt h35

/-- The view that shows `a₀`, `b₀` and `c₀`. -/
theorem seen₃ (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (s1 : 0 < ⟪q₁, u⟫) (s2 : 0 < ⟪q₂, u⟫) (s3 : 0 < ⟪q₃, u⟫) (s4 : 0 < ⟪q₄, u⟫)
    (s5 : 0 < ⟪q₅, u⟫) (s6 : 0 < ⟪q₆, u⟫) (h14 : det3 q₁ q₄ u < 0) (h25 : 0 < det3 q₂ q₅ u)
    (h45 : 0 < det3 q₄ q₅ u) : IsLocallyRupert V := by
  obtain ⟨v, C⟩ := w.cube
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have m : ∀ {x : ℝ³}, 0 < ⟪x, u⟫ → ⟪-x, u⟫ < 0 := fun h => by rw [inner_neg_left]; linarith
  have x1 := (C.stepC 0 1 (k := 0) (k' := 1) h01 (by show 0 < det3 q₁ (-q₄) (-q₆); sgm w.h146)).lt (u := u)
    (by show 0 < det3 q₁ (-q₄) u; sgm h14)
  have x2 := (C.stepA 1 0 (i := 0) (i' := 1) h01 (by show 0 < det3 (-q₄) q₅ (-q₂); sgm w.h245)).gt (u := u)
    (by show det3 (-q₄) q₅ u < 0; sgm h45)
  have x3 := (C.stepB 0 1 (j := 0) (j' := 1) h01 (by show 0 < det3 q₅ (-q₂) (-q₄); sgm w.h245)).lt (u := u)
    (by show 0 < det3 q₅ (-q₂) u; sgm h25)
  have h46 : 0 < det3 q₄ q₆ u := by
    have e : det3 q₄ q₆ u * det3 q₁ q₄ q₅ = det3 q₄ q₅ u * det3 q₁ q₄ q₆ + -det3 q₁ q₄ u * det3 q₄ q₅ q₆ := by
      simp only [det3_expand]; ring
    refine pos_of_mul_pos_left (b := det3 q₁ q₄ q₅) ?_ w.h145.le
    rw [e]; exact add_pos_of_pos_of_nonneg (mul_pos h45 w.h146) (mul_nonneg (by linarith) w.h456)
  have x4 : ⟪v 0 1 1, u⟫ < ⟪v 0 0 1, u⟫ ∨ ⟪v 1 0 1, u⟫ < ⟪v 0 0 1, u⟫ := by
    rcases lt_or_ge (det3 q₁ q₆ u) 0 with h | h
    · exact Or.inl ((C.stepB 1 0 (j := 0) (j' := 1) h01 (by show 0 < det3 (-q₆) q₁ (-q₄); sgm w.h146)).gt
        (by show det3 (-q₆) q₁ u < 0; sgm h))
    · have e : det3 q₃ q₆ u * det3 q₁ q₄ q₆ = det3 q₁ q₆ u * det3 q₃ q₄ q₆ + det3 q₄ q₆ u * det3 q₁ q₃ q₆ := by
        simp only [det3_expand]; ring
      have h36 : 0 < det3 q₃ q₆ u := by
        refine pos_of_mul_pos_left (b := det3 q₁ q₄ q₆) ?_ w.h146.le
        rw [e]; exact add_pos_of_nonneg_of_pos (mul_nonneg h w.h346) (mul_pos h46 w.h136)
      exact Or.inr ((C.stepA 0 1 (i := 0) (i' := 1) h01 (by show 0 < det3 q₃ (-q₆) (-q₂); sgm w.h236)).gt
        (by show det3 q₃ (-q₆) u < 0; sgm h36))
  refine C.three (i := 0) (i' := 1) (j := 0) (j' := 1) (k := 0) (k' := 1) h01 h01 h01 s1 (m s2) s3 (m s4) s5 (m s6) ?_
  rcases x4 with x4 | x4 <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro y1 y2 y3 y4 <;> linarith

/-! ### No parallel faces -/

/-- Next to the edge of `a₀` and `b₁`. -/
theorem edge₁₄ (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (hb : cross q₃ q₄ ≠ 0) (hV : ¬ IsLocallyRupert V) :
    det3 q₄ q₅ (cross q₁ q₄) ≤ 0 ∧ (0 < det3 q₂ q₅ (cross q₁ q₄) → det3 q₃ q₅ (cross q₁ q₄) ≤ 0) := by
  classical
  suffices h : ¬ (0 < det3 q₄ q₅ (cross q₁ q₄) ∨ 0 < det3 q₂ q₅ (cross q₁ q₄) ∧ 0 < det3 q₃ q₅ (cross q₁ q₄)) by
    rw [not_or, not_and, not_lt] at h
    exact ⟨h.1, fun x => not_lt.1 (h.2 x)⟩
  intro h
  have p0 : 0 ≤ det3 q₁ q₂ q₅ / det3 q₂ q₄ q₅ := div_nonneg w.h125 w.h245.le
  have p1 : 0 ≤ det3 q₁ q₃ q₅ / det3 q₃ q₄ q₅ := div_nonneg w.h135.le w.h345
  obtain ⟨t, t1, t4⟩ := MinimalityExtra.PlaneView.exists_inner_eq w.h145.ne'
    (-(det3 q₁ q₂ q₅ / det3 q₂ q₄ q₅ + det3 q₁ q₃ q₅ / det3 q₃ q₄ q₅ + 1)) 1
  obtain ⟨U, hU, hU0⟩ := EdgeShadow.exists_generic_view
    ({-q₁, -q₂, -q₃, q₄, q₅, q₆, cross q₂ q₅, cross q₃ q₅, cross q₄ q₅} : Finset ℝ³) (cross q₁ q₄) t
  have ne := fun (x : ℝ³) (h : 0 < ⟪-x, U⟫) => (by rwa [inner_neg_left, neg_pos] at h : ⟪x, U⟫ < 0)
  refine hV (w.seen₂ (u := U) (ne _ (hU _ (by simp) ?_)) (ne _ (hU _ (by simp) ?_)) (ne _ (hU _ (by simp) ?_))
    (hU _ (by simp) ?_) (hU _ (by simp) ?_) (hU _ (by simp) ?_)
    (hU0 (cross q₂ q₅) (by simp) (cross_ne_zero (z := q₄) (fun h0 => w.h245.ne' (by sgm h0)))) ?_)
  · exact Or.inr ⟨by rw [inner_neg_left, inner_cross, det3_self_left, neg_zero], by rw [inner_neg_left, t1]; linarith⟩
  · rw [inner_neg_left, inner_cross, inner_neg_left]
    rcases w.h124.lt_or_eq with g | g
    · exact Or.inl (by sgm g)
    · refine Or.inr ⟨by sgm g, ?_⟩
      have e := cram4 q₁ q₄ q₅ q₂ t
      rw [t1, t4, show det3 q₁ q₄ q₂ = 0 by sgm g, show det3 q₁ q₂ q₅ * (1 : ℝ) =
        det3 q₁ q₂ q₅ / det3 q₂ q₄ q₅ * det3 q₂ q₄ q₅ by rw [div_mul_cancel₀ _ w.h245.ne', mul_one]] at e
      have : det3 q₁ q₄ q₅ * ⟪q₂, t⟫ < 0 := by
        rw [e]; linarith [mul_nonneg w.h245.le p1, w.h245]
      linarith [neg_of_mul_neg_right this w.h145.le]
  · rw [inner_neg_left, inner_cross, inner_neg_left]
    rcases w.h134.lt_or_eq with g | g
    · exact Or.inl (by sgm g)
    · refine Or.inr ⟨by sgm g, ?_⟩
      have g3 : 0 < det3 q₃ q₄ q₅ := by
        refine lt_of_le_of_ne w.h345 fun h0 => hb ?_
        have : ∀ z, det3 q₁ q₄ q₅ * ⟪q₃, z⟫ = det3 q₁ q₃ q₅ * ⟪q₄, z⟫ := fun z => by
          rw [cram4, ← h0, show det3 q₁ q₄ q₃ = 0 by sgm g]; ring
        have h3 : det3 q₁ q₄ q₅ • q₃ = det3 q₁ q₃ q₅ • q₄ := ext_inner_right ℝ fun z => by
          rw [real_inner_smul_left, real_inner_smul_left]; exact this z
        have h4 : det3 q₁ q₄ q₅ • cross q₃ q₄ = 0 := by
          have : det3 q₁ q₄ q₅ • cross q₃ q₄ = cross (det3 q₁ q₄ q₅ • q₃) q₄ := by
            ext i; fin_cases i <;> simp [cross] <;> ring
          rw [this, h3]; ext i; fin_cases i <;> simp [cross] <;> ring
        exact (smul_eq_zero.1 h4).resolve_left w.h145.ne'
      have e := cram4 q₁ q₄ q₅ q₃ t
      rw [t1, t4, show det3 q₁ q₄ q₃ = 0 by sgm g, show det3 q₁ q₃ q₅ * (1 : ℝ) =
        det3 q₁ q₃ q₅ / det3 q₃ q₄ q₅ * det3 q₃ q₄ q₅ by rw [div_mul_cancel₀ _ g3.ne', mul_one]] at e
      have : det3 q₁ q₄ q₅ * ⟪q₃, t⟫ < 0 := by
        rw [e]; linarith [mul_nonneg g3.le p0]
      linarith [neg_of_mul_neg_right this w.h145.le]
  · exact Or.inr ⟨by rw [inner_cross, det3_self_right], by rw [t4]; norm_num⟩
  · exact Or.inl (by rw [inner_cross]; exact w.h145)
  · exact Or.inl (by rw [inner_cross]; exact w.h146)
  · rcases h with h | h
    · exact Or.inl (hU (cross q₄ q₅) (by simp) (Or.inl h))
    · exact Or.inr ⟨hU (cross q₂ q₅) (by simp) (Or.inl h.1), hU (cross q₃ q₅) (by simp) (Or.inl h.2)⟩

/-- Next to the edge of `b₁` and `c₀`. The tilt `t` has the products `x` and `y` with `q₄` and `q₅`. -/
theorem edge₄₅ (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h3 : det3 q₃ q₄ q₅ = 0 → det3 q₁ q₃ q₄ * y < det3 q₁ q₃ q₅ * x)
    (h6 : det3 q₄ q₅ q₆ = 0 → det3 q₁ q₅ q₆ * x < det3 q₁ q₄ q₆ * y)
    (h25 : 0 < det3 q₄ q₅ (cross q₂ q₅))
    (h14 : det3 q₄ q₅ (cross q₁ q₄) < 0 ∨ det3 q₄ q₅ (cross q₁ q₄) = 0 ∧
      ⟪cross q₁ q₄, cross q₁ q₄⟫ * y < det3 q₁ q₅ (cross q₁ q₄) * x) : IsLocallyRupert V := by
  classical
  obtain ⟨t, t4, t5⟩ := MinimalityExtra.PlaneView.exists_inner_eq (a := q₄) (b := q₅) (n := q₁)
    (fun h => w.h145.ne' (by sgm h)) x y
  obtain ⟨U, hU, -⟩ := EdgeShadow.exists_generic_view
    ({q₁, q₂, q₃, q₄, q₅, q₆, cross q₂ q₅, -cross q₁ q₄, cross q₄ q₅} : Finset ℝ³) (cross q₄ q₅) t
  have w0 : cross q₄ q₅ ≠ 0 := cross_ne_zero (z := q₁) (fun h => w.h145.ne' (by sgm h))
  have k14 : 0 < ⟪-cross q₁ q₄, U⟫ := by
    refine hU _ (by simp) ?_
    rw [inner_neg_left, inner_neg_left]
    rw [det3_cross_comm] at h14
    rcases h14 with h | ⟨h, h'⟩
    · exact Or.inl (by linarith [show ⟪cross q₁ q₄, cross q₄ q₅⟫ = det3 q₁ q₄ (cross q₄ q₅) from rfl])
    · refine Or.inr ⟨by rw [neg_eq_zero]; exact h, ?_⟩
      have e := cram4 q₁ q₄ q₅ (cross q₁ q₄) t
      have e1 : det3 (cross q₁ q₄) q₄ q₅ = det3 q₁ q₄ (cross q₄ q₅) := by
        rw [det3_cross_comm q₁ q₄ q₄ q₅]; exact (det3_rot _ _ _).symm
      have e2 : det3 q₁ (cross q₁ q₄) q₅ = -det3 q₁ q₅ (cross q₁ q₄) := by
        generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
      rw [e1, h, e2, det3_cross, t4, t5] at e
      have : det3 q₁ q₄ q₅ * ⟪cross q₁ q₄, t⟫ < 0 := by rw [e]; linarith
      linarith [neg_of_mul_neg_right this w.h145.le]
  rw [inner_neg_left] at k14
  refine w.seen₃ (u := U) (hU _ (by simp) ?_) (hU _ (by simp) ?_) (hU _ (by simp) ?_)
    (hU _ (by simp) ?_) (hU _ (by simp) ?_) (hU _ (by simp) ?_) (by show ⟪cross q₁ q₄, U⟫ < 0; linarith)
    (hU (cross q₂ q₅) (by simp) (Or.inl ?_)) (hU (cross q₄ q₅) (by simp) (Or.inl (real_inner_self_pos.2 w0)))
  · exact Or.inl (by rw [inner_cross]; sgm w.h145)
  · exact Or.inl (by rw [inner_cross]; sgm w.h245)
  · rw [inner_cross]
    rcases w.h345.lt_or_eq with g | g
    · exact Or.inl (by sgm g)
    · refine Or.inr ⟨by sgm g, ?_⟩
      have e := cram4 q₁ q₄ q₅ q₃ t
      rw [← g, t4, t5, show det3 q₁ q₄ q₃ = -det3 q₁ q₃ q₄ by simp only [det3_expand]; ring] at e
      refine pos_of_mul_pos_right (a := det3 q₁ q₄ q₅) ?_ w.h145.le
      rw [e]; linarith [h3 g.symm]
  · exact Or.inr ⟨by rw [inner_cross, det3_self_left], by rw [t4]; exact hx⟩
  · exact Or.inr ⟨by rw [inner_cross, det3_self_right], by rw [t5]; exact hy⟩
  · rw [inner_cross]
    rcases w.h456.lt_or_eq with g | g
    · exact Or.inl g
    · refine Or.inr ⟨g.symm, ?_⟩
      have e := cram4 q₁ q₄ q₅ q₆ t
      rw [show det3 q₆ q₄ q₅ = 0 by sgm g, t4, t5, show det3 q₁ q₆ q₅ = -det3 q₁ q₅ q₆ by simp only [det3_expand]; ring] at e
      refine pos_of_mul_pos_right (a := det3 q₁ q₄ q₅) ?_ w.h145.le
      rw [e]; linarith [h6 g.symm]
  · show 0 < det3 q₂ q₅ (cross q₄ q₅)
    rw [det3_cross_comm]; exact h25

/-- The faces `b` and `c` are parallel to a line. -/
theorem prism_bc (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (h1 : det3 q₃ q₄ q₅ = 0) (h2 : det3 q₄ q₅ q₆ = 0) : IsLocallyRupert V := by
  obtain ⟨v, C⟩ := w.cube
  have w0 : cross q₄ q₅ ≠ 0 := cross_ne_zero (z := q₁) (fun h => w.h145.ne' (by sgm h))
  refine C.prism w0 (fun j => ?_) (fun k => ?_)
  · fin_cases j
    · show ⟪q₃, _⟫ = 0; rw [inner_cross]; sgm h1
    · show ⟪-q₄, _⟫ = 0; rw [inner_neg_left, inner_cross, det3_self_left, neg_zero]
  · fin_cases k
    · show ⟪q₅, _⟫ = 0; rw [inner_cross, det3_self_right]
    · show ⟪-q₆, _⟫ = 0; rw [inner_neg_left, inner_cross, h2, neg_zero]

theorem mirror_det (_ : WP V q₁ q₂ q₃ q₄ q₅ q₆) :
    det3 (-q₅) (-q₄) (cross (-q₂) (-q₅)) = -det3 q₄ q₅ (cross q₂ q₅) ∧
      det3 (-q₁) (-q₄) (cross (-q₂) (-q₅)) = det3 q₂ q₅ (cross q₁ q₄) := by
  rw [cross_neg_neg, det3_cross_comm q₂ q₅]
  generalize cross q₂ q₅ = t
  constructor <;> simp only [det3_expand, PiLp.neg_apply] <;> ring

/-- If the edges `a₀b₁` and `b₁c₀` are perpendicular and `s > 0`. -/
theorem tie_pos (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (hb : cross q₃ q₄ ≠ 0) (hV : ¬ IsLocallyRupert V)
    (hA : det3 q₄ q₅ (cross q₁ q₄) = 0) (hs : 0 < det3 q₂ q₅ (cross q₁ q₄)) : det3 q₃ q₄ q₅ = 0 := by
  have h := (w.edge₁₄ hb hV).2 hs
  have e : det3 q₃ q₅ (cross q₁ q₄) * det3 q₂ q₄ q₅ = det3 q₂ q₅ (cross q₁ q₄) * det3 q₃ q₄ q₅ +
      det3 q₄ q₅ (cross q₁ q₄) * det3 q₂ q₃ q₅ := by
    generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
  rw [hA, zero_mul, add_zero] at e
  have h1 := mul_nonneg hs.le w.h345
  have h2 := mul_nonneg (neg_nonneg.2 h) w.h245.le
  exact (mul_eq_zero.1 (by linarith : det3 q₂ q₅ (cross q₁ q₄) * det3 q₃ q₄ q₅ = 0)).resolve_left hs.ne'

/-- If the edges `a₀b₁` and `b₁c₀` are perpendicular, then `s ≤ 0`. -/
theorem tie_s (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (hb : cross q₃ q₄ ≠ 0) (hc : cross q₅ q₆ ≠ 0) (hV : ¬ IsLocallyRupert V)
    (hA : det3 q₄ q₅ (cross q₁ q₄) = 0) : det3 q₂ q₅ (cross q₁ q₄) ≤ 0 := by
  by_contra hs
  push Not at hs
  have h3 := w.tie_pos hb hV hA hs
  have hc' : cross (-q₆) (-q₅) ≠ 0 := by rw [cross_neg_neg, cross_flip]; exact neg_ne_zero.2 hc
  obtain ⟨m1, m2⟩ := w.mirror_det
  have hT := (w.mir.edge₁₄ hc' hV).1
  rw [m1, neg_nonpos] at hT
  rcases w.h456.lt_or_eq with h6 | h6
  · have hT' : 0 < det3 q₄ q₅ (cross q₂ q₅) := by
      refine lt_of_le_of_ne hT fun h0 => h6.ne' ?_
      have := w.mir.tie_pos hc' hV (by rw [m1, ← h0, neg_zero]) (by rw [m2]; exact hs)
      sgm this
    have e : det3 q₂ q₄ q₅ * det3 q₁ q₅ (cross q₁ q₄) = det3 q₁ q₄ q₅ * det3 q₂ q₅ (cross q₁ q₄) -
        det3 q₁ q₂ q₅ * det3 q₄ q₅ (cross q₁ q₄) := by
      generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
    rw [hA, mul_zero, sub_zero] at e
    have h15 : 0 < det3 q₁ q₅ (cross q₁ q₄) :=
      pos_of_mul_pos_right (by rw [e]; exact mul_pos w.h145 hs) w.h245.le
    have p0 : 0 ≤ det3 q₁ q₃ q₄ / det3 q₁ q₃ q₅ := div_nonneg w.h134 w.h135.le
    have p1 : 0 ≤ ⟪cross q₁ q₄, cross q₁ q₄⟫ / det3 q₁ q₅ (cross q₁ q₄) := div_nonneg real_inner_self_nonneg h15.le
    refine hV (w.edge₄₅ (x := det3 q₁ q₃ q₄ / det3 q₁ q₃ q₅ + ⟪cross q₁ q₄, cross q₁ q₄⟫ / det3 q₁ q₅ (cross q₁ q₄) + 1)
      (y := 1) (by linarith) one_pos (fun _ => ?_) (fun h => absurd h h6.ne') hT' (Or.inr ⟨hA, ?_⟩))
    · have : det3 q₁ q₃ q₅ * (det3 q₁ q₃ q₄ / det3 q₁ q₃ q₅) = det3 q₁ q₃ q₄ := mul_div_cancel₀ _ w.h135.ne'
      rw [mul_add, mul_add, this]; linarith [mul_nonneg w.h135.le p1, w.h135]
    · have : det3 q₁ q₅ (cross q₁ q₄) * (⟪cross q₁ q₄, cross q₁ q₄⟫ / det3 q₁ q₅ (cross q₁ q₄)) = ⟪cross q₁ q₄, cross q₁ q₄⟫ :=
        mul_div_cancel₀ _ h15.ne'
      rw [mul_add, mul_add, this]; linarith [mul_nonneg h15.le p0]
  · exact hV (w.prism_bc h3 h6.symm)

theorem tie_zero (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (ha : cross q₁ q₂ ≠ 0) (hb : cross q₃ q₄ ≠ 0) (hc : cross q₅ q₆ ≠ 0)
    (hV : ¬ IsLocallyRupert V) (hA : det3 q₄ q₅ (cross q₁ q₄) = 0) :
    det3 q₁ q₅ q₆ = 0 ∧ det3 q₁ q₆ (cross q₁ q₄) = 0 ∧ det3 q₁ q₅ (cross q₁ q₄) = 0 := by
  have hs := w.tie_s hb hc hV hA
  have ha' : cross (-q₂) (-q₁) ≠ 0 := by rw [cross_neg_neg, cross_flip]; exact neg_ne_zero.2 ha
  have h16 := (w.rot.mir.edge₁₄ ha' hV).1
  rw [(w.rot.mirror_det).1, neg_nonpos, cross_flip, det3, inner_neg_right] at h16
  have h16' : 0 ≤ det3 q₁ q₆ (cross q₁ q₄) := by
    have : ⟪cross q₆ q₁, cross q₁ q₄⟫ = -det3 q₁ q₆ (cross q₁ q₄) := by
      rw [det3, cross_flip q₁ q₆, inner_neg_left]
    linarith
  have e : det3 q₂ q₄ q₅ * det3 q₁ q₅ (cross q₁ q₄) = det3 q₁ q₄ q₅ * det3 q₂ q₅ (cross q₁ q₄) -
      det3 q₁ q₂ q₅ * det3 q₄ q₅ (cross q₁ q₄) := by
    generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
  have e2 : det3 q₁ q₅ q₆ * ⟪cross q₁ q₄, cross q₁ q₄⟫ + det3 q₁ q₄ q₅ * det3 q₁ q₆ (cross q₁ q₄) =
      det3 q₁ q₄ q₆ * det3 q₁ q₅ (cross q₁ q₄) := by
    rw [← det3_cross]
    generalize cross q₁ q₄ = u; simp only [det3_expand]; ring
  rw [hA, mul_zero, sub_zero] at e
  have n0 : 0 < ⟪cross q₁ q₄, cross q₁ q₄⟫ := real_inner_self_pos.2 (cross_ne_zero w.h145.ne')
  have h15 : det3 q₁ q₅ (cross q₁ q₄) ≤ 0 := by
    by_contra h; push Not at h
    linarith [mul_pos w.h245 h, mul_nonneg w.h145.le (neg_nonneg.2 hs)]
  have f1 := mul_nonneg w.h156 n0.le
  have f2 := mul_nonneg w.h145.le h16'
  have f3 := mul_nonneg w.h146.le (neg_nonneg.2 h15)
  exact ⟨(mul_eq_zero.1 (by linarith : det3 q₁ q₅ q₆ * ⟪cross q₁ q₄, cross q₁ q₄⟫ = 0)).resolve_right n0.ne',
    (mul_eq_zero.1 (by linarith : det3 q₁ q₄ q₅ * det3 q₁ q₆ (cross q₁ q₄) = 0)).resolve_left w.h145.ne',
    (mul_eq_zero.1 (by linarith : det3 q₁ q₄ q₆ * det3 q₁ q₅ (cross q₁ q₄) = 0)).resolve_left w.h146.ne'⟩

/-- The edges `a₀b₁` and `b₁c₀` are not perpendicular. -/
theorem no_tie (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (ha : cross q₁ q₂ ≠ 0) (hb : cross q₃ q₄ ≠ 0) (hc : cross q₅ q₆ ≠ 0)
    (hV : ¬ IsLocallyRupert V) : det3 q₄ q₅ (cross q₁ q₄) ≠ 0 := by
  intro hA
  obtain ⟨h156, h16, h15⟩ := w.tie_zero ha hb hc hV hA
  have m : ∀ {x y : ℝ³}, cross x y ≠ 0 → cross (-y) (-x) ≠ 0 := fun h => by
    rw [cross_neg_neg, cross_flip]; exact neg_ne_zero.2 h
  -- the same for the neighboring path of edges
  have hA' : det3 (-q₁) (-q₆) (cross (-q₄) (-q₁)) = 0 := by
    rw [cross_neg_neg, cross_flip]
    generalize cross q₁ q₄ = u at *
    sgm h16
  have h46 := (w.rot.mir.tie_zero (m hb) (m ha) (m hc) hV hA').2.2
  have h46' : det3 q₄ q₆ (cross q₁ q₄) = 0 := by
    rw [cross_neg_neg, cross_flip] at h46
    generalize cross q₁ q₄ = u at *
    sgm h46
  -- so `q₅` and `q₆` are parallel to `u`
  have par : ∀ x, det3 q₁ x (cross q₁ q₄) = 0 → det3 q₄ x (cross q₁ q₄) = 0 →
      ⟪cross q₁ q₄, cross q₁ q₄⟫ • x = ⟪x, cross q₁ q₄⟫ • cross q₁ q₄ := by
    intro x h1 h2
    have : ⟪cross q₁ q₄, cross q₁ q₄⟫ • x = ⟪x, cross q₁ q₄⟫ • cross q₁ q₄ + det3 q₁ x (cross q₁ q₄) • q₄ -
        det3 q₄ x (cross q₁ q₄) • q₁ := by
      refine ext_inner_right ℝ fun z => ?_
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
      simp only [det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this, h1, h2]; simp
  have n0 : ⟪cross q₁ q₄, cross q₁ q₄⟫ ≠ 0 := (real_inner_self_pos.2 (cross_ne_zero w.h145.ne')).ne'
  have p5 := par q₅ h15 hA
  have p6 := par q₆ h16 h46'
  generalize cross q₁ q₄ = u at *
  have : (⟪u, u⟫ * ⟪u, u⟫) • cross q₅ q₆ = cross (⟪u, u⟫ • q₅) (⟪u, u⟫ • q₆) := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [p5, p6] at this
  have h0 : cross (⟪q₅, u⟫ • u) (⟪q₆, u⟫ • u) = 0 := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [h0] at this
  exact hc ((smul_eq_zero.1 this).resolve_left (mul_ne_zero n0 n0))

theorem not_parallel (w : WP V q₁ q₂ q₃ q₄ q₅ q₆) (ha : cross q₁ q₂ ≠ 0) (hb : cross q₃ q₄ ≠ 0) (hc : cross q₅ q₆ ≠ 0) :
    IsLocallyRupert V := by
  by_contra hV
  have m : ∀ {x y : ℝ³}, cross x y ≠ 0 → cross (-y) (-x) ≠ 0 := fun h => by
    rw [cross_neg_neg, cross_flip]; exact neg_ne_zero.2 h
  have h1 := lt_of_le_of_ne (w.edge₁₄ hb hV).1 (w.no_tie ha hb hc hV)
  have h2 := lt_of_le_of_ne (w.mir.edge₁₄ (m hc) hV).1 (w.mir.no_tie (m ha) (m hc) (m hb) hV)
  rw [w.mirror_det.1, neg_neg_iff_pos] at h2
  have e : (det3 q₁ q₃ q₄ + det3 q₁ q₄ q₆) * det3 q₁ q₃ q₅ - det3 q₁ q₃ q₄ * (det3 q₁ q₃ q₅ + det3 q₁ q₅ q₆) =
      det3 q₁ q₃ q₆ * det3 q₁ q₄ q₅ := by simp only [det3_expand]; ring
  have e' : det3 q₁ q₄ q₆ * (det3 q₁ q₃ q₅ + det3 q₁ q₅ q₆) - det3 q₁ q₅ q₆ * (det3 q₁ q₃ q₄ + det3 q₁ q₄ q₆) =
      det3 q₁ q₃ q₆ * det3 q₁ q₄ q₅ := by simp only [det3_expand]; ring
  have p := mul_pos w.h136 w.h145
  exact hV (w.edge₄₅ (x := det3 q₁ q₃ q₄ + det3 q₁ q₄ q₆) (y := det3 q₁ q₃ q₅ + det3 q₁ q₅ q₆)
    (by linarith [w.h134, w.h146]) (by linarith [w.h135, w.h156]) (fun _ => by linarith) (fun _ => by linarith) h2 (Or.inl h1))

end WP

end Minimality.CubeType
