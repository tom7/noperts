module

public import Minimality.Type29.ChamberOtherFive

@[expose] public section

/-! Choosing the five-rim tilt at an axial tie. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.H21

namespace Minimality.H29

/-- Vectors in the plane perpendicular to a nonzero view have coordinates in
any independent pair of normals in that plane. -/
theorem exists_chamber_tie_normal_coordinates {v n₀ n₅ e : ℝ³}
    (hv : v ≠ 0) (hcross : cross n₀ n₅ ≠ 0)
    (h₀ : ⟪v, n₀⟫ = 0) (h₅ : ⟪v, n₅⟫ = 0) (he : ⟪v, e⟫ = 0) :
    ∃ α β : ℝ, e = α • n₀ + β • n₅ := by
  let n := cross n₀ n₅
  have hn : ⟪n, n⟫ ≠ 0 := inner_self_ne_zero.mpr hcross
  have hen : ⟪e, n⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_cross_eq_zero_of_perp hv h₀ h₅ he
  have hrev : cross n (cross e n) = -cross (cross e n) n := by
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hprod : cross n (cross e n) = ⟪n, n⟫ • e := by
    rw [hrev, cross_cross_eq, hen, zero_smul, zero_sub, neg_neg]
  have hspan : ⟪n, n⟫ • e = ⟪n₀, cross e n⟫ • n₅ - ⟪n₅, cross e n⟫ • n₀ := by
    rw [← hprod]
    exact cross_cross_eq n₀ n₅ (cross e n)
  refine ⟨-⟪n₅, cross e n⟫ / ⟪n,n⟫, ⟪n₀, cross e n⟫ / ⟪n,n⟫, ?_⟩
  calc
    e = ⟪n,n⟫⁻¹ • (⟪n,n⟫ • e) := by rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [hspan]; module

/-- If the axial vector is perpendicular to the view, the two five-rim
tilts can give it the same strict sign as the second facing test, unless
it is a nonpositive multiple of the second normal. -/
theorem exists_chamber_tie_tilt {v n₀ n₅ e : ℝ³}
    (hv : v ≠ 0) (hcross : cross n₀ n₅ ≠ 0)
    (h₀ : ⟪v,n₀⟫ = 0) (h₅ : ⟪v,n₅⟫ = 0) (he : ⟪v,e⟫ = 0)
    (hnot : ¬ ∃ β : ℝ, β ≤ 0 ∧ e = β • n₅) :
    ∃ d : ℝ³, 0 < ⟪n₀,d⟫ ∧
      ((0 < ⟪n₅,d⟫ ∧ 0 < ⟪e,d⟫) ∨ (⟪n₅,d⟫ < 0 ∧ ⟪e,d⟫ < 0)) := by
  obtain ⟨α, β, hab⟩ := exists_chamber_tie_normal_coordinates hv hcross h₀ h₅ he
  let n := cross n₀ n₅
  let d₀ := cross n₅ n
  let d₅ := cross n n₀
  have hn : 0 < ⟪n, n⟫ := real_inner_self_pos.mpr hcross
  have h00 : ⟪n₀, d₀⟫ = ⟪n, n⟫ := by
    dsimp [d₀,n]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have h55 : ⟪n₅, d₅⟫ = ⟪n, n⟫ := by
    dsimp [d₅,n]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      cross_apply_zero, cross_apply_one, cross_apply_two]
    ring
  have h05 : ⟪n₀, d₅⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_right n n₀
  have h50 : ⟪n₅, d₀⟫ = 0 := by rw [real_inner_comm]; exact inner_cross_left n₅ n
  by_cases ha : α = 0
  · have hb : 0 < β := by
      by_contra! h
      exact hnot ⟨β,h,by simpa [ha] using hab⟩
    refine ⟨d₀ + d₅, ?_, Or.inl ⟨?_, ?_⟩⟩
    · simpa [inner_add_right,h00,h05] using hn
    · simpa [inner_add_right,h50,h55] using hn
    · simpa [hab,ha,inner_add_right,real_inner_smul_left,h50,h55] using mul_pos hb hn
  have hs : 0 < |β| + 1 := by positivity
  have hsb : 0 < |β| + 1 + β := by linarith [neg_abs_le β]
  let d := (|β| + 1) • d₀ + α • d₅
  have hd₀ : ⟪n₀,d⟫ = (|β| + 1) * ⟪n,n⟫ := by
    simp [d,inner_add_right,real_inner_smul_right,h00,h05]
  have hd₅ : ⟪n₅,d⟫ = α * ⟪n,n⟫ := by
    simp [d,inner_add_right,real_inner_smul_right,h50,h55]
  have hd : ⟪e,d⟫ = α * (|β| + 1 + β) * ⟪n,n⟫ := by
    rw [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left, hd₀, hd₅]
    ring
  refine ⟨d, hd₀ ▸ ?_, ?_⟩
  · exact mul_pos hs hn
  · rw [hd₅, hd]
    rcases lt_or_gt_of_ne ha with hn' | hp
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hn' hn, mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn' hsb) hn⟩
    · exact Or.inl ⟨mul_pos hp hn, mul_pos (mul_pos hp hsb) hn⟩

/-- The two facet normals of the quad ray are independent. A nonzero mixed
corner inner product excludes the exceptional axial direction. -/
theorem exists_chamber_axial_tie_tilt {x : Fin 7 → ℝ³} (N : NF29 x)
    (hv : chamberQView N ≠ 0)
    (he : ⟪chamberQView N, x 3 - x 6⟫ = 0)
    (hmixed : ⟪x 3 - x 6, x 4 - x 6⟫ ≠ 0 ∨ ⟪x 3 - x 6, x 5 - x 6⟫ ≠ 0) :
    let F := s0x_fac29 N.facets
    ∃ d : ℝ³, 0 < ⟪F.N 0,d⟫ ∧
      ((0 < ⟪F.N 5,d⟫ ∧ 0 < ⟪x 3 - x 6,d⟫) ∨
        (⟪F.N 5,d⟫ < 0 ∧ ⟪x 3 - x 6,d⟫ < 0)) := by
  dsimp only
  let F := s0x_fac29 N.facets
  have hf (i : Fin 9) (j k : Fin 7) (hj : j ∈ s0x_S29 i) (hk : k ∈ s0x_S29 i) :
      ⟪F.N i, x j - x k⟫ = 0 := by
    rw [← F.hN i, F.zero i j hj, F.zero i k hk, sub_self]
  have hp : ⟪F.N 0, x 5 - x 1⟫ < 0 := by
    rw [← F.hN 0, F.zero 0 1 (by decide), sub_zero]
    exact F.neg 0 5 (by decide)
  have hq : ⟪F.N 5, x 2 - x 1⟫ < 0 := by
    rw [← F.hN 5, F.zero 5 1 (by decide), sub_zero]
    exact F.neg 5 2 (by decide)
  have hcross : cross (F.N 0) (F.N 5) ≠ 0 := by
    intro h
    have hne : F.N 0 ≠ 0 := by
      intro hz
      rw [hz, inner_zero_left] at hp
      exact lt_irrefl _ hp
    have hpar := eq_smul_of_cross_eq_zero hne h
    rw [hpar, real_inner_smul_left, hf 0 2 1 (by decide) (by decide), mul_zero] at hq
    exact lt_irrefl _ hq
  have h₀ : ⟪chamberQView N, F.N 0⟫ = 0 := by
    rw [real_inner_comm, chamberQView, inner_neg_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right,
      hf 0 2 1 (by decide) (by decide), hf 0 0 1 (by decide) (by decide)]
    ring
  have h₅ : ⟪chamberQView N, F.N 5⟫ = 0 := by
    rw [real_inner_comm, chamberQView, crossingDirection015023 N, inner_neg_right,
      inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      hf 5 4 1 (by decide) (by decide), hf 5 5 1 (by decide) (by decide)]
    ring
  apply exists_chamber_tie_tilt hv hcross h₀ h₅ he
  rintro ⟨β, _, hβ⟩
  rcases hmixed with hm | hm
  · exact hm (by rw [hβ, real_inner_smul_left, hf 5 4 6 (by decide) (by decide), mul_zero])
  · exact hm (by rw [hβ, real_inner_smul_left, hf 5 5 6 (by decide) (by decide), mul_zero])

end Minimality.H29
