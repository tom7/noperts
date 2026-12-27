module

public import MinimalityExtra.EdgeShadowLevel

@[expose] public section

/-!
# Faces that share a vertex

1. Two faces with a common vertex contain all the vertices. Along the line where their planes meet the shadow is a triangle, and
   `TriangularAt.hasInwardMotion_of_corner` applies.
2. Three faces that meet in pairs contain all the vertices. Let `o` be the common point of the three planes, and let `x i` be
   a common vertex of the faces `i + 1` and `i + 2`. A point `v` of the solid is `o + ∑ (φ i v / φ i (x i)) (x i - o)`. Its side of the
   plane through the points `x i` is the sign of `∑ φ i v / φ i (x i) - 1`, times the sign of the determinant of the vectors `x i - o`. This last sign does
   not depend on the choice of the `x i`. So one of the two hypotheses gives a face `i` whose vertices have a sum of at most 1. Then
   the shadow along the line of the other two planes is a triangle.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.EdgeShadow

theorem _root_.MinimalityExtra.twoFacesWithACommonVertexIsLocallyRupert :
    MinimalityExtra.TwoFacesWithACommonVertexIsLocallyRupert := by
  intro V φ ψ c hci hc φc ψc hV hφ hψ hex
  obtain ⟨a, ha, b, hb, hS⟩ := TriangularAt.of_twoFaces hc hV hφ hψ
  -- the direction of the line
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ.linear.prod ψ.linear) (by simp))
  have h := Prod.mk.inj (show (φ.linear d, ψ.linear d) = (0, 0) from LinearMap.mem_ker.1 hd)
  exact (hS.hasInwardMotion_of_corner hci hc hd0 φc ψc h.1 h.2 ha hb
    fun he => hex ⟨d, hd0, h.1, h.2, he⟩).isLocallyRupert

/-! ### Three faces -/

/-- The shadow is a triangle, if the vertices of the third face `χ = 0` are inside the line from `x` to `y`. -/
theorem TriangularAt.of_threeFaces {V : Finset ℝ³} {φ ψ χ : ℝ³ →ᵃ[ℝ] ℝ} {x y : ℝ³} (hx : x ∈ V) (hy : y ∈ V)
    (φx : φ x = 0) (ψx : ψ x < 0) (ψy : ψ y = 0) (φy : φ y < 0)
    (hV : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 ∧ (φ v = 0 ∨ ψ v = 0 ∨ χ v = 0))
    (hχ : ∀ v ∈ V, χ v = 0 → φ v / φ y + ψ v / ψ x ≤ 1 ∧ (φ v / φ y + ψ v / ψ x = 1 → φ v = 0 ∨ ψ v = 0)) :
    ∃ a ∈ V, ∃ b ∈ V, TriangularAt V φ ψ a b := by
  classical
  -- the farthest vertices on the two faces
  obtain ⟨a, ha, amin⟩ := exists_min_image (V.filter fun v => φ v = 0) ψ ⟨x, by simp [hx, φx]⟩
  obtain ⟨b, hb, bmin⟩ := exists_min_image (V.filter fun v => ψ v = 0) φ ⟨y, by simp [hy, ψy]⟩
  obtain ⟨ha, φa⟩ := mem_filter.1 ha
  obtain ⟨hb, ψb⟩ := mem_filter.1 hb
  have ax := amin x (mem_filter.2 ⟨hx, φx⟩)
  have yb := bmin y (mem_filter.2 ⟨hy, ψy⟩)
  have ψa : ψ a < 0 := by linarith
  have φb : φ b < 0 := by linarith
  have hpos := mul_pos_of_neg_of_neg φb ψa
  have key : ∀ v, (φ v / φ b + ψ v / ψ a) * (φ b * ψ a) = φ v * ψ a + ψ v * φ b := fun v => by
    field_simp [φb.ne, ψa.ne]
  -- a vertex on the third face
  have third : ∀ v ∈ V, φ v / φ b ≤ φ v / φ y ∧ ψ v / ψ a ≤ ψ v / ψ x := by
    intro v hv
    constructor
    · rw [← neg_div_neg_eq, ← neg_div_neg_eq (φ v) (φ y)]
      exact div_le_div_of_nonneg_left (by linarith [(hV v hv).1]) (by linarith) (by linarith)
    · rw [← neg_div_neg_eq, ← neg_div_neg_eq (ψ v) (ψ x)]
      exact div_le_div_of_nonneg_left (by linarith [(hV v hv).2.1]) (by linarith) (by linarith)
  refine ⟨a, ha, b, hb, fun v hv => ⟨(hV v hv).1, (hV v hv).2.1⟩, φa, ψa, ψb, φb, fun v hv => ?_, fun v hv e => ?_⟩
  · rcases (hV v hv).2.2 with h | h | h
    · rw [h]; linarith only [mul_nonneg (sub_nonneg.2 (amin v (mem_filter.2 ⟨hv, h⟩))) (neg_nonneg.2 φb.le)]
    · rw [h]; linarith only [mul_nonneg (sub_nonneg.2 (bmin v (mem_filter.2 ⟨hv, h⟩))) (neg_nonneg.2 ψa.le)]
    · obtain ⟨h1, h2⟩ := third v hv
      have := mul_le_mul_of_nonneg_right (show φ v / φ b + ψ v / ψ a ≤ 1 by linarith [(hχ v hv h).1]) hpos.le
      rw [key] at this
      linarith
  · rcases (hV v hv).2.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨h1, h2⟩ := third v hv
      rw [← key, mul_eq_right₀ hpos.ne'] at e
      exact (hχ v hv h).2 (le_antisymm (hχ v hv h).1 (by linarith))

/-- The frame of a cone with the apex `o`, and the coordinates in it. -/
theorem cone_frame {φ₀ φ₁ φ₂ : ℝ³ →ᵃ[ℝ] ℝ} {o x₀ x₁ x₂ : ℝ³} (o₀ : φ₀ o = 0) (o₁ : φ₁ o = 0) (o₂ : φ₂ o = 0)
    (h₀ : φ₀ x₀ < 0 ∧ φ₁ x₀ = 0 ∧ φ₂ x₀ = 0) (h₁ : φ₁ x₁ < 0 ∧ φ₂ x₁ = 0 ∧ φ₀ x₁ = 0)
    (h₂ : φ₂ x₂ < 0 ∧ φ₀ x₂ = 0 ∧ φ₁ x₂ = 0) :
    det3 (x₀ - o) (x₁ - o) (x₂ - o) ≠ 0 ∧ ∀ v, v - o = (φ₀ v / φ₀ x₀) • (x₀ - o) + (φ₁ v / φ₁ x₁) • (x₁ - o) +
      (φ₂ v / φ₂ x₂) • (x₂ - o) := by
  have l0 : ∀ r s t : ℝ, φ₀.linear (r • (x₀ - o) + s • (x₁ - o) + t • (x₂ - o)) = r * φ₀ x₀ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, o₀, h₁, h₂, smul_eq_mul]; ring
  have l1 : ∀ r s t : ℝ, φ₁.linear (r • (x₀ - o) + s • (x₁ - o) + t • (x₂ - o)) = s * φ₁ x₁ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, o₁, h₀, h₂, smul_eq_mul]; ring
  have l2 : ∀ r s t : ℝ, φ₂.linear (r • (x₀ - o) + s • (x₁ - o) + t • (x₂ - o)) = t * φ₂ x₂ := by
    intro r s t; simp only [map_add, map_smul, linear_sub_eq, o₂, h₀, h₁, smul_eq_mul]; ring
  have hD : det3 (x₀ - o) (x₁ - o) (x₂ - o) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e0 := l0 (g 0) (g 1) (g 2)
    have e1 := l1 (g 0) (g 1) (g 2)
    have e2 := l2 (g 0) (g 1) (g 2)
    rw [hg, map_zero] at e0 e1 e2
    have g0 := (mul_eq_zero.1 e0.symm).resolve_right h₀.1.ne
    have g1 := (mul_eq_zero.1 e1.symm).resolve_right h₁.1.ne
    have g2 := (mul_eq_zero.1 e2.symm).resolve_right h₂.1.ne
    intro i; fin_cases i <;> assumption
  refine ⟨hD, fun v => ?_⟩
  obtain ⟨r, s, t, h⟩ := exists_coords hD (v - o)
  have e0 := l0 r s t
  have e1 := l1 r s t
  have e2 := l2 r s t
  rw [← h, linear_sub_eq] at e0 e1 e2
  rw [o₀, sub_zero] at e0
  rw [o₁, sub_zero] at e1
  rw [o₂, sub_zero] at e2
  rw [e0, e1, e2, mul_div_cancel_right₀ _ h₀.1.ne, mul_div_cancel_right₀ _ h₁.1.ne, mul_div_cancel_right₀ _ h₂.1.ne]
  exact h

/-- The side of the plane through `x₀`, `x₁`, `x₂`, in the coordinates of the cone. -/
theorem det3_side {o x₀ x₁ x₂ v : ℝ³} {r s t : ℝ} (h : v - o = r • (x₀ - o) + s • (x₁ - o) + t • (x₂ - o)) :
    det3 (x₁ - x₀) (x₂ - x₀) (v - x₀) = (r + s + t - 1) * det3 (x₀ - o) (x₁ - o) (x₂ - o) := by
  rw [show v - x₀ = (v - o) - (x₀ - o) by abel, h, show x₁ - x₀ = (x₁ - o) - (x₀ - o) by abel,
    show x₂ - x₀ = (x₂ - o) - (x₀ - o) by abel]
  generalize x₀ - o = A; generalize x₁ - o = B; generalize x₂ - o = C
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem det_eq_det3 (u v w : ℝ³) : Matrix.det (Matrix.of ![u.ofLp, v.ofLp, w.ofLp]) = det3 u v w := by
  rw [Matrix.det_fin_three, det3_expand]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Three faces.** The point `o` is on all three planes, and `x₀`, `x₁`, `x₂` are common vertices of two faces each. The vertices of the
face `φ₀ = 0` are on the side of `o` of the line `x₁ x₂`. -/
theorem hasInwardMotion_of_threeFaces {V : Finset ℝ³} {φ₀ φ₁ φ₂ : ℝ³ →ᵃ[ℝ] ℝ} {o x₀ x₁ x₂ : ℝ³}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (o₀ : φ₀ o = 0) (o₁ : φ₁ o = 0) (o₂ : φ₂ o = 0)
    (m₀ : x₀ ∈ V) (m₁ : x₁ ∈ V) (m₂ : x₂ ∈ V)
    (h₀ : φ₀ x₀ < 0 ∧ φ₁ x₀ = 0 ∧ φ₂ x₀ = 0) (h₁ : φ₁ x₁ < 0 ∧ φ₂ x₁ = 0 ∧ φ₀ x₁ = 0)
    (h₂ : φ₂ x₂ < 0 ∧ φ₀ x₂ = 0 ∧ φ₁ x₂ = 0)
    (hV : ∀ v ∈ V, φ₁ v ≤ 0 ∧ φ₂ v ≤ 0 ∧ (φ₁ v = 0 ∨ φ₂ v = 0 ∨ φ₀ v = 0))
    (hs : ∀ v ∈ V, φ₀ v = 0 → φ₁ v / φ₁ x₁ + φ₂ v / φ₂ x₂ ≤ 1)
    (hex : ¬ MinimalityExtra.TwoFacesAreLevel V φ₁ φ₂) : HasInwardMotion V := by
  obtain ⟨-, hc⟩ := cone_frame o₀ o₁ o₂ h₀ h₁ h₂
  have hd : x₀ - o ≠ 0 := by
    intro h
    have := h₀.1
    rw [sub_eq_zero.1 h, o₀] at this
    exact lt_irrefl _ this
  have d₁ : φ₁.linear (x₀ - o) = 0 := by rw [linear_sub_eq, h₀.2.1, o₁, sub_zero]
  have d₂ : φ₂.linear (x₀ - o) = 0 := by rw [linear_sub_eq, h₀.2.2, o₂, sub_zero]
  have hl : ∀ v ∈ V, φ₀ v = 0 → φ₁ v / φ₁ x₁ + φ₂ v / φ₂ x₂ = 1 → φ₁ v = 0 ∨ φ₂ v = 0 := by
    intro v hv h e
    -- `v` is on the line `x₁ x₂`, so it is `x₁` or `x₂`
    by_contra hcon
    push Not at hcon
    refine cross_ne_zero_of_convexIndependent hci x₁ m₁ x₂ m₂ v hv ?_ ?_ ?_ ?_
    · rintro rfl; exact h₁.1.ne h₂.2.2
    · rintro rfl; exact hcon.2 h₁.2.1
    · rintro rfl; exact hcon.1 h₂.2.2
    · have h1 := hc v
      rw [h, zero_div, zero_smul, zero_add, show φ₁ v / φ₁ x₁ = 1 - φ₂ v / φ₂ x₂ by linarith] at h1
      rw [show v - x₁ = (φ₂ v / φ₂ x₂) • (x₂ - x₁) by
        rw [show v - x₁ = (v - o) - (x₁ - o) by abel, h1]; module]
      exact cross_smul_self _ _
  obtain ⟨a, ha, b, hb, hS⟩ := TriangularAt.of_threeFaces (φ := φ₁) (ψ := φ₂) (χ := φ₀) m₂ m₁ h₂.2.2 h₂.1 h₁.2.1 h₁.1 hV
    fun v hv h => ⟨hs v hv h, hl v hv h⟩
  exact hS.hasInwardMotion_of_corner hci m₀ hd h₀.2.1 h₀.2.2 d₁ d₂ ha hb fun he => hex ⟨_, hd, d₁, d₂, he⟩

theorem _root_.MinimalityExtra.threeFacesWithAllVerticesIsLocallyRupert :
    MinimalityExtra.ThreeFacesWithAllVerticesIsLocallyRupert := by
  rintro V φ hci hV ⟨x, hx, i, hi⟩ ⟨y, hy, j, hj⟩ ⟨o, ho⟩ hex
  have e01 : (0 : ZMod 3) + 1 = 1 := rfl
  have e02 : (0 : ZMod 3) + 2 = 2 := rfl
  have e11 : (1 : ZMod 3) + 1 = 2 := rfl
  have e12 : (1 : ZMod 3) + 2 = 0 := rfl
  have e21 : (2 : ZMod 3) + 1 = 0 := rfl
  have e22 : (2 : ZMod 3) + 2 = 1 := rfl
  have fr : ∀ z : ZMod 3 → ℝ³, (∀ i, z i ∈ V ∧ φ i (z i) < 0 ∧ φ (i + 1) (z i) = 0 ∧ φ (i + 2) (z i) = 0) →
      det3 (z 0 - o) (z 1 - o) (z 2 - o) ≠ 0 ∧ ∀ v, v - o = (φ 0 v / φ 0 (z 0)) • (z 0 - o) +
        (φ 1 v / φ 1 (z 1)) • (z 1 - o) + (φ 2 v / φ 2 (z 2)) • (z 2 - o) := fun z hz =>
    cone_frame (ho 0) (ho 1) (ho 2) (hz 0).2 (hz 1).2 (hz 2).2
  -- one of the two sides is the side away from `o`
  obtain ⟨z, hz, k, hk⟩ : ∃ z : ZMod 3 → ℝ³,
      (∀ i, z i ∈ V ∧ φ i (z i) < 0 ∧ φ (i + 1) (z i) = 0 ∧ φ (i + 2) (z i) = 0) ∧ ∃ k, ∀ v ∈ V, φ k v = 0 →
        φ 0 v / φ 0 (z 0) + φ 1 v / φ 1 (z 1) + φ 2 v / φ 2 (z 2) ≤ 1 := by
    obtain ⟨Dx, cx⟩ := fr x hx
    obtain ⟨Dy, cy⟩ := fr y hy
    rcases lt_or_gt_of_ne Dx with h | h
    · refine ⟨x, hx, i, fun v hv hv0 => ?_⟩
      have h1 := hi v hv hv0
      rw [det_eq_det3, one_mul, det3_side (cx v)] at h1
      by_contra hc
      have := mul_neg_of_pos_of_neg (sub_pos.2 (not_le.1 hc)) h
      linarith
    · -- the determinants of `x` and `y` have the same sign
      have hs : det3 (y 0 - o) (y 1 - o) (y 2 - o) = φ 0 (y 0) / φ 0 (x 0) * (φ 1 (y 1) / φ 1 (x 1)) *
          (φ 2 (y 2) / φ 2 (x 2)) * det3 (x 0 - o) (x 1 - o) (x 2 - o) := by
        have a0 : φ 1 (y 0) = 0 := (hy 0).2.2.1
        have a0' : φ 2 (y 0) = 0 := (hy 0).2.2.2
        have a1 : φ 2 (y 1) = 0 := (hy 1).2.2.1
        have a1' : φ 0 (y 1) = 0 := (hy 1).2.2.2
        have a2 : φ 0 (y 2) = 0 := (hy 2).2.2.1
        have a2' : φ 1 (y 2) = 0 := (hy 2).2.2.2
        rw [cx (y 0), cx (y 1), cx (y 2), a0, a0', a1, a1', a2, a2']
        simp only [zero_div, zero_smul, add_zero, zero_add]
        simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      have hp : ∀ l, 0 < φ l (y l) / φ l (x l) := fun l => div_pos_of_neg_of_neg (hy l).2.1 (hx l).2.1
      have Dy0 := mul_pos (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)) h
      rw [← hs] at Dy0
      refine ⟨y, hy, j, fun v hv hv0 => ?_⟩
      have h1 := hj v hv hv0
      rw [det_eq_det3, det3_side (cy v)] at h1
      by_contra hc
      have := mul_pos (sub_pos.2 (not_le.1 hc)) Dy0
      linarith
  have cov : ∀ v ∈ V, φ 0 v = 0 ∨ φ 1 v = 0 ∨ φ 2 v = 0 := fun v hv => by
    obtain ⟨l, hl⟩ := (hV v hv).2
    have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hc l with rfl | rfl | rfl
    exacts [Or.inl hl, Or.inr (Or.inl hl), Or.inr (Or.inr hl)]
  have z0 := hz 0
  have z1 := hz 1
  have z2 := hz 2
  rw [e01, e02] at z0
  rw [e11, e12] at z1
  rw [e21, e22] at z2
  have hc : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  apply HasInwardMotion.isLocallyRupert
  rcases hc k with rfl | rfl | rfl
  · refine hasInwardMotion_of_threeFaces hci (ho 0) (ho 1) (ho 2) z0.1 z1.1 z2.1 z0.2 z1.2 z2.2
      (fun v hv => ⟨(hV v hv).1 1, (hV v hv).1 2, by have := cov v hv; tauto⟩) (fun v hv h => ?_) (hex 1)
    have := hk v hv h
    rwa [h, zero_div, zero_add] at this
  · refine hasInwardMotion_of_threeFaces hci (ho 1) (ho 2) (ho 0) z1.1 z2.1 z0.1 z1.2 z2.2 z0.2
      (fun v hv => ⟨(hV v hv).1 2, (hV v hv).1 0, by have := cov v hv; tauto⟩) (fun v hv h => ?_) (hex 2)
    have := hk v hv h
    rw [h, zero_div] at this
    linarith
  · refine hasInwardMotion_of_threeFaces hci (ho 2) (ho 0) (ho 1) z2.1 z0.1 z1.1 z2.2 z0.2 z1.2
      (fun v hv => ⟨(hV v hv).1 0, (hV v hv).1 1, by have := cov v hv; tauto⟩) (fun v hv h => ?_) (hex 0)
    have := hk v hv h
    rw [h, zero_div] at this
    linarith

end Minimality.EdgeShadow

end
