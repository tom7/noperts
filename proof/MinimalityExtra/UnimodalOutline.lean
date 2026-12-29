module

public import MinimalityExtra
public import MinimalityExtra.CubeBasic

/-!
# Unimodality next to a view

Proof of `UnimodalOutlineNextToAViewIsLocallyRupert` from `CubeType.hasInwardMotion_of_normalRim`, which does not need the type of the cube.
-/

@[expose] public section

namespace Minimality.UnimodalOutline
open MinimalityExtra CubeType
open scoped RealInnerProductSpace

/-- A vector orthogonal to `F` and `G` is a multiple of `F × G`, with a positive factor if the determinant is positive. -/
theorem exists_smul_cross {F G e : ℝ³} (hF : ⟪F, e⟫ = 0) (hG : ⟪G, e⟫ = 0) (h' : 0 < MinimalityExtra.det3 F G e) :
    ∃ l : ℝ, 0 < l ∧ e = l • cross F G := by
  have h : 0 < det3 F G e := by
    refine lt_of_lt_of_eq h' ?_
    simp only [MinimalityExtra.det3, det3_expand]
  have hc : cross F G ≠ 0 := cross_ne_zero h.ne'
  have h2 : 0 < ⟪cross F G, cross F G⟫ := real_inner_self_pos.mpr hc
  have h1 := CubeType.cramer F G (cross F G) e
  rw [hF, hG, zero_smul, zero_smul, zero_add, zero_add] at h1
  refine ⟨⟪cross F G, cross F G⟫⁻¹ * det3 F G e, mul_pos (inv_pos.mpr h2) h, ?_⟩
  rw [mul_smul, show det3 F G e = ⟪cross F G, e⟫ from rfl, ← h1, det3_cross, inv_smul_smul₀ h2.ne']

theorem _root_.MinimalityExtra.unimodalOutlineNextToAViewIsLocallyRupert : UnimodalOutlineNextToAViewIsLocallyRupert := by
  intro V u v k r F G hu hk hinj hr hV hF hG hp
  have : NeZero k := ⟨by omega⟩
  have cast : ∀ m : ℕ, 0 < m → m < k → (m : ZMod k) ≠ 0 := fun m h0 h1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have s : ∀ x y : ℝ³, ⟪x - y, u⟫ ≤ 0 → ⟪x, u⟫ ≤ ⟪y, u⟫ := fun x y h => by rwa [inner_sub_left, sub_nonpos] at h
  refine (hasInwardMotion_of_normalRim (v := v) hu (by omega) (by exact_mod_cast cast 2 (by omega) (by omega))
    (by exact_mod_cast cast 3 (by omega) (by omega)) hinj (fun i => ⟨F i, G i, ?_⟩)
    fun i j h1 h2 h3 a b c d => hp i j h1 h2 h3 (s _ _ a) (s _ _ b) (s _ _ c) (s _ _ d)).isLocallyRupert
  obtain ⟨m, f, g, d⟩ := hr i
  refine ⟨⟨m, (hr (i + 1)).1, exists_smul_cross f g d, fun w hw => (hV i w hw).1, fun w hw => (hV i w hw).2.1,
    fun w hw => (hV i w hw).2.2⟩, hF i, ?_⟩
  rcases hG i with h | h
  · exact Or.inl (neg_pos.mpr h)
  · exact Or.inr ⟨by rw [h.1, neg_zero], neg_pos.mpr h.2⟩

end Minimality.UnimodalOutline
