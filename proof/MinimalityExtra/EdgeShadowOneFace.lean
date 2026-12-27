module

public import MinimalityExtra.EdgeShadowBelow
public import MinimalityExtra.EdgeShadowSides

@[expose] public section

/-!
# One face and the vertex farthest from it

Let `φ = 0` be a face, `v` a vertex farthest from it, and `ψ = 0` a face at `v` that has a common vertex with the first face.

1. `hasInwardMotion_of_supportingPlane`: Suppose that a supporting plane `φ + α ψ = φ v` contains `v` and a vertex `w` of the first face. The three planes are parallel to one
   line, and the shadow along this line is a triangle. If the third plane contains only the edge `vw`, this is `TriangularAt.hasInwardMotion_of_corner`. If it contains a
   face, this is `hasInwardMotion_of_prismSide`. What that theorem leaves open, except for level triangles, is `LevelCornerBelow.hasInwardMotion`.
2. `exists_edge`: Take the largest `α` for which `φ + α ψ = φ v` is a supporting plane. Then this plane contains an edge at `v` that is not on the
   second face. So it is enough that all these edges end on the first face.
3. At a vertex of degree 3 there is only one such edge (`eq_of_isEdge`).
-/

open scoped RealInnerProductSpace
open Finset Filter Minimality MinimalityExtra
open scoped Topology

namespace Minimality.EdgeShadow

theorem det3_ne_zero_of_forms {A B d : ℝ³} (F G : ℝ³ →ₗ[ℝ] ℝ) (hd : d ≠ 0) (Fd : F d = 0) (Gd : G d = 0)
    (FA : F A ≠ 0) (GA : G A = 0) (GB : G B ≠ 0) : det3 A B d ≠ 0 := by
  apply det3_ne_zero_of_linearIndependent
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have e2 := congrArg G hg
  simp only [map_add, map_smul, smul_eq_mul, Gd, GA, map_zero, mul_zero, zero_add, add_zero] at e2
  have g1 := (mul_eq_zero.1 e2).resolve_right GB
  have e1 := congrArg F hg
  simp only [map_add, map_smul, smul_eq_mul, Fd, g1, map_zero, mul_zero, zero_mul, add_zero] at e1
  have g0 := (mul_eq_zero.1 e1).resolve_right FA
  rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
  have g2 := (smul_eq_zero.1 hg).resolve_right hd
  intro i; fin_cases i <;> assumption

/-- The direction of the line where two planes meet. -/
theorem exists_direction (φ ψ : ℝ³ →ᵃ[ℝ] ℝ) : ∃ d : ℝ³, d ≠ 0 ∧ φ.linear d = 0 ∧ ψ.linear d = 0 := by
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := φ.linear.prod ψ.linear) (by simp))
  have h := Prod.mk.inj (show (φ.linear d, ψ.linear d) = (0, 0) from LinearMap.mem_ker.1 hd)
  exact ⟨d, hd0, h.1, h.2⟩

/-- The shadow is the triangle between the planes `φ = 0`, `ψ = 0` and the plane `φ + α ψ = φ v` through `v` and `w`. The supporting plane `χ = 0`
contains only the vertices `v` and `w` of the last plane. -/
theorem hasInwardMotion_of_supportingPlane {V : Finset ℝ³} {φ ψ χ : ℝ³ →ᵃ[ℝ] ℝ} {v w c : ℝ³} {α : ℝ}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hV : ∀ x ∈ V, φ x ≤ 0 ∧ ψ x ≤ 0) (hv : v ∈ V) (hw : w ∈ V) (hc : c ∈ V)
    (φv : φ v < 0) (ψv : ψ v = 0) (φw : φ w = 0) (φc : φ c = 0) (ψc : ψ c = 0) (hα : α * ψ w = φ v)
    (hm : ∀ x ∈ V, φ v ≤ φ x + α * ψ x) (hχ : ∀ x ∈ V, χ x ≤ 0) (χv : χ v = 0) (χw : χ w = 0)
    (hs : ∀ x ∈ V, φ x + α * ψ x = φ v → χ x = 0 → x = v ∨ x = w)
    (hex : ¬ IsLevelTriangle V φ ψ v w) : HasInwardMotion V := by
  have ψw : ψ w < 0 := lt_of_le_of_ne (hV w hw).2 fun h => by rw [h, mul_zero] at hα; linarith
  obtain ⟨d, hd, φd, ψd⟩ := exists_direction φ ψ
  by_cases hne : ∃ x ∈ V, φ x + α * ψ x = φ v ∧ χ x ≠ 0
  swap
  · -- the third side is only the edge `vw`
    push Not at hne
    have only : ∀ x ∈ V, φ x + α * ψ x = φ v → x = v ∨ x = w := fun x hx h => hs x hx h (hne x hx h)
    have key : ∀ x, φ x * ψ w + ψ x * φ v = (φ x + α * ψ x) * ψ w := fun x => by rw [← hα]; ring
    have hS : TriangularAt V φ ψ w v :=
      ⟨hV, φw, ψw, ψv, φv, fun x hx => by rw [key]; exact mul_le_mul_of_nonpos_right (hm x hx) ψw.le, fun x hx h => by
        rw [key] at h
        rcases only x hx (mul_right_cancel₀ ψw.ne h) with rfl | rfl
        exacts [Or.inr ψv, Or.inl φw]⟩
    refine hS.hasInwardMotion_of_corner hci hc hd φc ψc φd ψd hw hv ?_
    rintro ⟨h, hh⟩
    have e1 := hh v hv (Or.inr (Or.inl hS.bmin))
    have e2 := hh w hw (Or.inr (Or.inr hS.amin))
    exact hex ⟨d, hd, φd, ψd, by rw [e1, e2], fun p hp h1 h2 => by rw [hh p hp (Or.inl ⟨h1, h2⟩), e2]⟩
  -- the third side is a face, and `vw` is one of its sides
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ³ →ᵃ[ℝ] ℝ, κ = AffineMap.const ℝ ℝ³ (φ v) - (φ + α • ψ) := ⟨_, rfl⟩
  have κx : ∀ x, κ x = φ v - (φ x + α * ψ x) := fun x => by simp [hκ]
  have κd : κ.linear d = 0 := by simp [hκ, φd, ψd]
  rcases hasInwardMotion_of_prismSide (φ₀ := κ) (φ₁ := φ) (φ₂ := ψ) (χ := χ) (x₀ := c) (x₁ := v) (x₂ := w) hci hd κd φd ψd
      ⟨hc, by rw [κx, φc, ψc]; linarith, φc, ψc⟩ ⟨hv, φv, ψv, by rw [κx, ψv]; ring⟩ ⟨hw, ψw, by rw [κx, φw, hα]; ring, φw⟩
      (fun x hx => ⟨by rw [κx]; linarith [hm x hx], hV x hx⟩) hχ χv χw
      (by obtain ⟨x, hx, h1, h2⟩ := hne; exact ⟨x, hx, by rw [κx, h1, sub_self], h2⟩) with h | ⟨lev, low⟩
  · exact h
  -- a common vertex that is not level is on the other side of the level of `v` and `w`
  obtain ⟨p, hp, φp, ψp, hh⟩ : ∃ p ∈ V, φ p = 0 ∧ ψ p = 0 ∧ ⟪p, d⟫ ≠ ⟪v, d⟫ := by
    by_contra hcon
    push Not at hcon
    exact hex ⟨d, hd, φd, ψd, lev, fun p hp h1 h2 => (hcon p hp h1 h2).trans lev⟩
  have frame : ∀ e : ℝ³, e ≠ 0 → φ.linear e = 0 → ψ.linear e = 0 → det3 (v - p) (w - p) e ≠ 0 ∧ ∀ x ∈ V, ∃ r s t : ℝ,
      x - p = r • (v - p) + s • (w - p) + t • e ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧
        (r + s = 1 ↔ φ x + α * ψ x = φ v) ∧ (r + s = 1 → χ x = t * χ.linear e) := by
    intro e he φe ψe
    have hD : det3 (v - p) (w - p) e ≠ 0 := by
      apply det3_ne_zero_of_forms φ.linear ψ.linear he φe ψe <;> rw [linear_sub_eq]
      · rw [φp, sub_zero]; exact φv.ne
      · rw [ψp, ψv, sub_zero]
      · rw [ψp, sub_zero]; exact ψw.ne
    refine ⟨hD, fun x hx => ?_⟩
    obtain ⟨r, s, t, h⟩ := exists_coords hD (x - p)
    have e1 := congrArg φ.linear h
    have e2 := congrArg ψ.linear h
    have e3 := congrArg χ.linear h
    simp only [map_add, map_smul, smul_eq_mul, linear_sub_eq, φp, ψp, ψv, φw, φe, ψe, χv, χw, sub_zero, mul_zero, add_zero,
      zero_add] at e1 e2 e3
    obtain ⟨h1, h2⟩ := hV x hx
    have h3 := hm x hx
    have key : φ x + α * ψ x = (r + s) * φ v := by rw [e1, e2, ← hα]; ring
    refine ⟨r, s, t, h, ?_, ?_, ?_, ⟨fun e => by rw [key, e, one_mul], fun e =>
      mul_right_cancel₀ φv.ne (by rw [← key, e, one_mul])⟩, fun e => by linear_combination e3 - χ p * e⟩
    · by_contra hc; linarith only [e1, h1, mul_pos_of_neg_of_neg (not_le.1 hc) φv]
    · by_contra hc; linarith [mul_pos_of_neg_of_neg (not_le.1 hc) ψw]
    · by_contra hc; linarith only [h3, key, mul_pos_of_neg_of_neg (show 1 - (r + s) < 0 by linarith only [hc]) φv]
  -- `d` is not parallel to the plane `χ = 0`
  have hτ : χ.linear d ≠ 0 := by
    intro h0
    obtain ⟨x, hx, h1, h2⟩ := hne
    obtain ⟨r, s, t, -, -, -, -, h, h'⟩ := (frame d hd φd ψd).2 x hx
    exact h2 (by rw [h' (h.2 h1), h0, mul_zero])
  have hd' : χ.linear d • d ≠ 0 := smul_ne_zero hτ hd
  obtain ⟨hD, hx⟩ := frame (χ.linear d • d) hd' (by rw [map_smul, φd, smul_zero]) (by rw [map_smul, ψd, smul_zero])
  refine LevelCornerBelow.hasInwardMotion (p := p) (a := v) (b := w) (d := χ.linear d • d)
    ⟨hp, hv, hw, hD, cross_ne_zero_of_convexIndependent hci, fun x hxV => ?_, ?_, ?_⟩
  · obtain ⟨r, s, t, h, h1, h2, h3, -, h4⟩ := hx x hxV
    refine ⟨r, s, t, h, h1, h2, h3, fun e => ?_⟩
    have h5 := h4 e
    rw [map_smul, smul_eq_mul] at h5
    by_contra ht
    linarith [mul_pos (not_le.1 ht) (mul_self_pos.2 hτ), hχ x hxV]
  · rw [real_inner_smul_right, inner_sub_left, lev, sub_self, mul_zero]
  · rw [real_inner_smul_right, inner_sub_left, mul_sub]
    refine sub_pos.2 (lt_of_le_of_ne (low p hp φp ψp) fun h => hh (mul_left_cancel₀ hτ h).symm)

theorem _root_.MinimalityExtra.faceAndFarthestVertexIsLocallyRupert :
    MinimalityExtra.FaceAndFarthestVertexIsLocallyRupert := by
  intro V φ ψ χ₁ χ₂ v w c α β₁ β₂ hci hV hv hw hc φv ψv v1 v2 φw w1 w2 φc ψc hvw h1 h2 hcomb hex
  apply HasInwardMotion.isLocallyRupert
  have hα : α * ψ w = φ v := by have := hcomb w; rw [φw, w1, w2] at this; linarith
  have m1 : ∀ x ∈ V, β₁ * χ₁ x ≤ 0 := fun x hx => mul_nonpos_of_nonneg_of_nonpos h1 (hV x hx).2.2.1
  have m2 : ∀ x ∈ V, β₂ * χ₂ x ≤ 0 := fun x hx => mul_nonpos_of_nonneg_of_nonpos h2 (hV x hx).2.2.2
  have hV' : ∀ x ∈ V, φ x ≤ 0 ∧ ψ x ≤ 0 := fun x hx => ⟨(hV x hx).1, (hV x hx).2.1⟩
  have hm : ∀ x ∈ V, φ v ≤ φ x + α * ψ x := fun x hx => by linarith [hcomb x, m1 x hx, m2 x hx]
  by_cases b1 : β₁ = 0
  · have b2 : β₂ ≠ 0 := by
      rintro rfl
      have := hcomb c
      rw [φc, ψc, b1] at this; linarith
    refine hasInwardMotion_of_supportingPlane hci hV' hv hw hc φv ψv φw φc ψc hα hm (fun x hx => (hV x hx).2.2.1) v1 w1
      (fun x hx h h' => hvw x hx h' ?_) hex
    exact (mul_eq_zero.1 (show β₂ * χ₂ x = 0 by linarith [hcomb x, m1 x hx, m2 x hx])).resolve_left b2
  · refine hasInwardMotion_of_supportingPlane hci hV' hv hw hc φv ψv φw φc ψc hα hm (fun x hx => (hV x hx).2.2.2) v2 w2
      (fun x hx h h' => hvw x hx ?_ h') hex
    exact (mul_eq_zero.1 (show β₁ * χ₁ x = 0 by linarith [hcomb x, m1 x hx, m2 x hx])).resolve_left b1

/-! ### An edge in the third side -/

/-- The height along `d` over the plane of `v`, `v + A`, `v + B`. -/
theorem exists_height {A B d : ℝ³} (v : ℝ³) (hD : det3 A B d ≠ 0) : ∃ T : ℝ³ →ᵃ[ℝ] ℝ, T v = 0 ∧
    T.linear A = 0 ∧ T.linear B = 0 ∧ T.linear d = 1 := by
  have e : ⟪cross A B, d⟫ = det3 A B d := by
    simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  set L : ℝ³ →ₗ[ℝ] ℝ := (det3 A B d)⁻¹ • (innerSL ℝ (cross A B)).toLinearMap with hL
  have hLx : ∀ x, L x = (det3 A B d)⁻¹ * ⟪cross A B, x⟫ := fun x => rfl
  refine ⟨L.toAffineMap - AffineMap.const ℝ ℝ³ (L v), by simp, ?_, ?_, ?_⟩
  · simp [hLx, inner_cross_left]
  · simp [hLx, inner_cross_right]
  · simp [hLx, e, inv_mul_cancel₀ hD]

/-- The plane `φ + α ψ = φ v` touches the solid at `v` and at the vertex `w₀`, which is not on the face `ψ = 0`. All vertices of this plane on
the face `ψ = 0` are at least as high as `v`. Then the plane contains an edge `vw` that is not on the face `ψ = 0`. -/
theorem exists_edge {V : Finset ℝ³} {φ ψ : ℝ³ →ᵃ[ℝ] ℝ} {v w₀ c d : ℝ³} {α : ℝ}
    (hci : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hV : ∀ x ∈ V, ψ x ≤ 0) (hv : v ∈ V) (hw₀ : w₀ ∈ V)
    (φv : φ v < 0) (ψv : ψ v = 0) (φc : φ c = 0) (ψc : ψ c = 0) (ψw₀ : ψ w₀ < 0) (hα : φ w₀ + α * ψ w₀ = φ v)
    (hm : ∀ x ∈ V, φ v ≤ φ x + α * ψ x) (hd : d ≠ 0) (φd : φ.linear d = 0) (ψd : ψ.linear d = 0)
    (hup : ∀ x ∈ V, φ x + α * ψ x = φ v → ∀ t : ℝ, x - v = t • d → 0 ≤ t) :
    ∃ w, IsEdge V v w ∧ ψ w < 0 ∧ φ w + α * ψ w = φ v := by
  classical
  have hline := cross_ne_zero_of_convexIndependent hci
  have hD : det3 (c - v) (w₀ - v) d ≠ 0 := by
    apply det3_ne_zero_of_forms φ.linear ψ.linear hd φd ψd <;> rw [linear_sub_eq]
    · rw [φc]; linarith
    · rw [ψc, ψv, sub_zero]
    · rw [ψv, sub_zero]; exact ψw₀.ne
  obtain ⟨T, Tv, -, Tw, Td⟩ := exists_height v hD
  -- the coordinates in the plane
  have co : ∀ x, φ x + α * ψ x = φ v → x - v = (ψ x / ψ w₀) • (w₀ - v) + T x • d := by
    intro x hx
    obtain ⟨r, s, t, h⟩ := exists_coords hD (x - v)
    have e1 := congrArg φ.linear h
    have e2 := congrArg ψ.linear h
    simp only [map_add, map_smul, smul_eq_mul, linear_sub_eq, φc, ψc, ψv, φd, ψd, sub_zero, mul_zero, add_zero,
      zero_add, sub_self] at e1 e2
    have r0 : r = 0 := by
      have : r * φ v = 0 := by linear_combination e1 + α * e2 - hx + s * hα
      exact (mul_eq_zero.1 this).resolve_right φv.ne
    rw [r0, zero_smul, zero_add] at h
    have e3 := congrArg T.linear h
    simp only [map_add, map_smul, smul_eq_mul, Tw, Td, linear_sub_eq, Tv] at e3
    rw [show ψ x / ψ w₀ = s by rw [e2]; field_simp [ψw₀.ne], show T x = t by linarith]
    exact h
  -- the lowest direction
  obtain ⟨w, hw, wmin⟩ := exists_min_image (V.filter fun x => φ x + α * ψ x = φ v ∧ ψ x < 0) (fun x => T x / (-ψ x))
    ⟨w₀, by simp [hw₀, hα, ψw₀]⟩
  obtain ⟨hw, hwm, ψw⟩ := mem_filter.1 hw
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = T w / (-ψ w) := ⟨_, rfl⟩
  rw [← hσ] at wmin
  have Tw' : T w + σ * ψ w = 0 := by rw [hσ]; field_simp [ψw.ne]; ring
  have low : ∀ x ∈ V, φ x + α * ψ x = φ v → 0 ≤ T x + σ * ψ x := by
    intro x hx hxm
    rcases (hV x hx).lt_or_eq with h | h
    · have := wmin x (mem_filter.2 ⟨hx, hxm, h⟩)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · rw [h, mul_zero, add_zero]
      exact hup x hx hxm _ (by have := co x hxm; rwa [h, zero_div, zero_smul, zero_add] at this)
  have hvw : v ≠ w := fun h => by rw [← h] at ψw; linarith
  have low' : ∀ x ∈ V, φ x + α * ψ x = φ v → x ≠ v → x ≠ w → 0 < T x + σ * ψ x := by
    intro x hx hxm h1 h2
    refine lt_of_le_of_ne (low x hx hxm) fun h0 => hline v hv w hw x hx hvw h1.symm h2.symm ?_
    have e1 := co x hxm
    have e2 := co w hwm
    rw [show T x = -(σ * ψ x) by linarith] at e1
    rw [show T w = -(σ * ψ w) by linarith only [Tw']] at e2
    have e3 : ∀ y : ℝ, (y / ψ w₀) • (w₀ - v) + (-(σ * y)) • d = y • ((1 / ψ w₀) • (w₀ - v) - σ • d) := fun y => by module
    rw [e1, e2, e3, e3]
    ext i; fin_cases i <;> simp [cross] <;> ring
  refine ⟨w, ⟨hv, hw, hvw, ?_⟩, ψw, hwm⟩
  · -- turn the plane a little about the edge
    have ev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ V, φ x + α * ψ x ≠ φ v → φ v - (φ x + α * ψ x) - ε * (T x + σ * ψ x) < 0 := by
      rw [eventually_all_finset]
      intro x hx
      by_cases h : φ x + α * ψ x = φ v
      · exact Eventually.of_forall fun _ h' => absurd h h'
      have hc : Continuous fun ε : ℝ => φ v - (φ x + α * ψ x) - ε * (T x + σ * ψ x) := by fun_prop
      have h0 : φ v - (φ x + α * ψ x) - 0 * (T x + σ * ψ x) < 0 := by
        rw [zero_mul, sub_zero]; exact sub_neg.2 (lt_of_le_of_ne (hm x hx) (Ne.symm h))
      exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ h _ => h
    obtain ⟨ε, hε, ε0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have ε0 : 0 < ε := ε0
    refine ⟨AffineMap.const ℝ ℝ³ (φ v) - (φ + α • ψ) - ε • (T + σ • ψ), ?_, ?_, fun x hx h1 h2 => ?_⟩
    · simp [ψv, Tv]
    · have : φ v - (φ w + α * ψ w) - ε * (T w + σ * ψ w) = 0 := by rw [Tw', hwm]; ring
      simpa [mul_add] using this
    · have : φ v - (φ x + α * ψ x) - ε * (T x + σ * ψ x) < 0 := by
        by_cases h : φ x + α * ψ x = φ v
        · rw [h, sub_self, zero_sub]
          exact neg_neg_of_pos (mul_pos ε0 (low' x hx h h1 h2))
        · exact hε x hx h
      simpa [mul_add] using this

theorem _root_.MinimalityExtra.oneFaceWithNeighborsIsLocallyRupert :
    MinimalityExtra.OneFaceWithNeighborsIsLocallyRupert := by
  classical
  rintro V φ hci hφ ⟨v, hv, φv, far, ψ, hψ, ⟨x₀, hx₀, ψx₀⟩, ψv, ⟨c, hc, φc, ψc⟩, hedge, hex⟩
  apply HasInwardMotion.isLocallyRupert
  replace φv := lt_of_le_of_ne (hφ v hv) φv
  have hline := cross_ne_zero_of_convexIndependent hci
  -- turn the plane until it touches a vertex that is not on the second face
  obtain ⟨w₀, hw₀, wmin⟩ := exists_min_image (V.filter fun x => ψ x < 0) (fun x => (φ x - φ v) / (-ψ x))
    ⟨x₀, mem_filter.2 ⟨hx₀, lt_of_le_of_ne (hψ x₀ hx₀) ψx₀⟩⟩
  obtain ⟨hw₀, ψw₀⟩ := mem_filter.1 hw₀
  obtain ⟨α, hα⟩ : ∃ α, α = (φ w₀ - φ v) / (-ψ w₀) := ⟨_, rfl⟩
  rw [← hα] at wmin
  have hα' : φ w₀ + α * ψ w₀ = φ v := by rw [hα]; field_simp [ψw₀.ne]; ring
  have hm : ∀ x ∈ V, φ v ≤ φ x + α * ψ x := by
    intro x hx
    rcases (hψ x hx).lt_or_eq with h | h
    · have := wmin x (mem_filter.2 ⟨hx, h⟩)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
    · rw [h, mul_zero, add_zero]; exact far x hx
  have main : ∀ d : ℝ³, d ≠ 0 → φ.linear d = 0 → ψ.linear d = 0 →
      (∀ x ∈ V, φ x + α * ψ x = φ v → ∀ t : ℝ, x - v = t • d → 0 ≤ t) → HasInwardMotion V := by
    intro d hd φd ψd hup
    obtain ⟨w, he, ψw, hwm⟩ := exists_edge hci hψ hv hw₀ φv ψv φc ψc ψw₀ hα' hm hd φd ψd hup
    have φw := hedge w he ψw.ne
    obtain ⟨χ, χv, χw, hχ⟩ := he.2.2.2
    refine hasInwardMotion_of_supportingPlane (χ := χ) hci (fun x hx => ⟨hφ x hx, hψ x hx⟩) hv he.2.1 hc φv ψv φw φc ψc
      (by linarith) hm (fun x hx => ?_) χv χw (fun x hx _ h => ?_) (hex w he ψw.ne)
    · by_cases h1 : x = v
      · rw [h1, χv]
      by_cases h2 : x = w
      · rw [h2, χw]
      exact (hχ x hx h1 h2).le
    · by_contra hcon
      push Not at hcon
      exact (hχ x hx hcon.1 hcon.2).ne h
  obtain ⟨d, hd, φd, ψd⟩ := exists_direction φ ψ
  by_cases hup : ∀ x ∈ V, φ x + α * ψ x = φ v → ∀ t : ℝ, x - v = t • d → 0 ≤ t
  · exact main d hd φd ψd hup
  push Not at hup
  obtain ⟨y, hy, -, r, hyr, hr⟩ := hup
  refine main (-d) (neg_ne_zero.2 hd) (by rw [map_neg, φd, neg_zero]) (by rw [map_neg, ψd, neg_zero]) fun x hx _ t hxt => ?_
  -- no three vertices are on a line
  by_contra ht
  push Not at ht
  have ne : ∀ s : ℝ, s ≠ 0 → s • d ≠ 0 := fun s hs => smul_ne_zero hs hd
  refine hline v hv y hy x hx ?_ ?_ ?_ ?_
  · rintro rfl; rw [sub_self] at hyr; exact ne r hr.ne hyr.symm
  · rintro rfl; rw [sub_self, smul_neg, ← neg_smul] at hxt; exact ne (-t) (by linarith) hxt.symm
  · rintro rfl
    rw [hyr, smul_neg, ← neg_smul] at hxt
    exact ne (r + t) (by linarith) (by rw [add_smul, hxt, ← add_smul, neg_add_cancel, zero_smul])
  · rw [hyr, hxt]; ext i; fin_cases i <;> simp [cross] <;> ring

/-- At a vertex of degree 3, only the edge to `y 0` is not on the face `χ 0 = 0`. -/
theorem eq_of_isEdge {V : Finset ℝ³} {v w : ℝ³} {χ : ZMod 3 → ℝ³ →ᵃ[ℝ] ℝ} {y : ZMod 3 → ℝ³}
    (h : IsVertexOfDegreeThree V v χ y) (he : IsEdge V v w) (hw : χ 0 w ≠ 0) : w = y 0 := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, hwV, -, κ, κv, κw, hκ⟩ := he
  obtain ⟨n0, v0, y0, a0, b0, c0⟩ := h 0
  obtain ⟨n1, v1, y1, a1, b1, c1⟩ := h 1
  obtain ⟨n2, v2, y2, a2, b2, c2⟩ := h 2
  simp only [show (0 : ZMod 3) + 1 = 1 from rfl, show (0 : ZMod 3) + 2 = 2 from rfl, show (1 : ZMod 3) + 1 = 2 from rfl,
    show (1 : ZMod 3) + 2 = 0 from rfl, show (2 : ZMod 3) + 1 = 0 from rfl, show (2 : ZMod 3) + 2 = 1 from rfl] at *
  have hD : det3 (y 0 - v) (y 1 - v) (y 2 - v) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e0 := congrArg (χ 0).linear hg
    have e1 := congrArg (χ 1).linear hg
    have e2 := congrArg (χ 2).linear hg
    simp only [map_add, map_smul, smul_eq_mul, linear_sub_eq, v0, v1, v2, b0, c0, b1, c1, b2, c2, map_zero, sub_zero, mul_zero,
      add_zero, zero_add] at e0 e1 e2
    have g0 := (mul_eq_zero.1 e0).resolve_right a0.ne
    have g1 := (mul_eq_zero.1 e1).resolve_right a1.ne
    have g2 := (mul_eq_zero.1 e2).resolve_right a2.ne
    intro i; fin_cases i <;> assumption
  obtain ⟨r, s, t, hx⟩ := exists_coords hD (w - v)
  have e0 := congrArg (χ 0).linear hx
  have e1 := congrArg (χ 1).linear hx
  have e2 := congrArg (χ 2).linear hx
  have e3 := congrArg κ.linear hx
  simp only [map_add, map_smul, smul_eq_mul, linear_sub_eq, v0, v1, v2, b0, c0, b1, c1, b2, c2, κv, κw, sub_zero, mul_zero,
    add_zero, zero_add] at e0 e1 e2 e3
  have nonneg : ∀ {r p q : ℝ}, p = r * q → p ≤ 0 → q < 0 → 0 ≤ r := by
    intro r p q h hp hq
    by_contra hc
    linarith [mul_pos_of_neg_of_neg (not_le.1 hc) hq]
  have κ0 : ∀ x ∈ V, κ x ≤ 0 := by
    intro x hx
    by_cases h1 : x = v
    · rw [h1, κv]
    by_cases h2 : x = w
    · rw [h2, κw]
    exact (hκ x hx h1 h2).le
  have k1 := mul_nonpos_of_nonneg_of_nonpos (nonneg e1 (n1 w hwV) a1) (κ0 _ y1)
  have k2 := mul_nonpos_of_nonneg_of_nonpos (nonneg e2 (n2 w hwV) a2) (κ0 _ y2)
  have r0 : 0 < r := lt_of_le_of_ne (nonneg e0 (n0 w hwV) a0) fun h => hw (by rw [e0, ← h, zero_mul])
  by_contra hne
  have := hκ (y 0) y0 (fun h => by rw [h, v0] at a0; exact lt_irrefl _ a0) (Ne.symm hne)
  linarith [mul_neg_of_pos_of_neg r0 this]

theorem _root_.MinimalityExtra.oneFaceAndDegreeThreeIsLocallyRupert :
    MinimalityExtra.OneFaceAndDegreeThreeIsLocallyRupert := by
  classical
  rintro V φ hci hφ ⟨x, hx, φx⟩ H
  obtain ⟨v, hv, far⟩ := exists_min_image V φ ⟨x, hx⟩
  have φv : φ v ≠ 0 := ((far x hx).trans_lt (lt_of_le_of_ne (hφ x hx) φx)).ne
  obtain ⟨χ, y, h, hc, hy, hex⟩ := H v hv φv
  refine MinimalityExtra.oneFaceWithNeighborsIsLocallyRupert V φ hci hφ ⟨v, hv, φv, far, χ 0, (h.2 0).1,
    ⟨y 0, (h.2 0).2.2.1, (h.2 0).2.2.2.1.ne⟩, (h.2 0).2.1, hc, fun w he hw => ?_, fun w he hw => ?_⟩
  · rw [eq_of_isEdge h he hw]; exact hy
  · rw [eq_of_isEdge h he hw]; exact hex

end Minimality.EdgeShadow
