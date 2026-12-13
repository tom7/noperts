module

public import Minimality.Type29CapLexNormal

@[expose] public section

open scoped RealInnerProductSpace

namespace Minimality.H29

/-- At the foot normal the depths relative to vertex 1 are exactly
the normal-form heights times the squared length of the normal. -/
theorem capFoot_depths {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) :
    let u := x 3-f
    ⟪x 0-x 1,u⟫ = N.h0*⟪u,u⟫ ∧
      ⟪x 2-x 1,u⟫ = N.h2*⟪u,u⟫ ∧
      ⟪x 3-x 1,u⟫ = ⟪u,u⟫ := by
  let u := x 3-f
  have h4 : ⟪x 4-x 1,u⟫ = 0 := (real_inner_comm _ _).trans hf.2.1
  have h5 : ⟪x 5-x 1,u⟫ = 0 := (real_inner_comm _ _).trans hf.2.2
  obtain ⟨a,b,hab⟩ := hf.1
  have h3 : ⟪x 3-x 1,u⟫ = ⟪u,u⟫ := by
    have hv : x 3-x 1 = u+a • (x 4-x 1)+b • (x 5-x 1) := by
      dsimp only [u]
      rw [hab]
      abel
    simp only [hv,inner_add_left,real_inner_smul_left,h4,h5,mul_zero,add_zero]
  have h0 : x 0-x 1 = N.a0 • (x 4-x 1)+N.b0 • (x 5-x 1)+N.h0 • (x 3-x 1) := by
    nf29_vec N
  have h2 : x 2-x 1 = N.a2 • (x 4-x 1)+N.b2 • (x 5-x 1)+N.h2 • (x 3-x 1) := by
    nf29_vec N
  change ⟪x 0-x 1,u⟫ = N.h0*⟪u,u⟫ ∧ ⟪x 2-x 1,u⟫ = N.h2*⟪u,u⟫ ∧ ⟪x 3-x 1,u⟫ = ⟪u,u⟫
  exact ⟨by simp only [h0,inner_add_left,real_inner_smul_left,h4,h5,h3,mul_zero,zero_add],
    by simp only [h2,inner_add_left,real_inner_smul_left,h4,h5,h3,mul_zero,zero_add], h3⟩

/-- A row which starts positive has an interior root exactly when its
other endpoint is negative. -/
theorem capDepthTie_mem_iff {D u v : ℝ³} (hu : 0 < ⟪D,u⟫) :
    (⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ioo (0 : ℝ) 1) ↔ ⟪D,v⟫ < 0 := by
  constructor
  · rintro ⟨hne,ht⟩
    have hz := capDepthTie_zero D u v hne
    simp only [capArcView,inner_add_right,real_inner_smul_right] at hz
    by_contra! hv
    have h0 := mul_pos (sub_pos.mpr ht.2) hu
    have h1 := mul_nonneg ht.1.le hv
    linarith only [hz,h0,h1]
  · intro hv
    have h : 0 < ⟪D,u⟫-⟪D,v⟫ := sub_pos.mpr (hv.trans hu)
    refine ⟨(hv.trans hu).ne',div_pos hu h,?_⟩
    exact (div_lt_iff₀ h).2 (by linarith only [hv])

/-- The two relevant anchor rows start strictly positive at the foot
normal. Their interior roots depend only on their signs at the other ray. -/
theorem capDepthTies01_12_iff {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) (v : ℝ³) :
    let u := x 3-f
    (∀ D : ℝ³, (D = x 0-x 1 ∨ D = x 2-x 1) →
      ((⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ioo (0 : ℝ) 1) ↔ ⟪D,v⟫ < 0)) := by
  dsimp only
  have hu : x 3-f ≠ 0 := by
    intro hz
    simpa [hz] using cap29_edge15_gap_at_normal N hf
  have hlen := real_inner_self_pos.mpr hu
  obtain ⟨h0,h2,_⟩ := capFoot_depths N hf
  intro D hD
  apply capDepthTie_mem_iff
  rcases hD with rfl | rfl
  · rw [h0]
    exact mul_pos N.hh0 hlen
  · rw [h2]
    exact mul_pos N.hh2 hlen

/-- A depth comparison at the tied view has a division-free sign
test whenever the tied row decreases strictly. -/
theorem capDepthTie_inner_pos_iff (D R u v : ℝ³)
    (h : ⟪D,v⟫ < ⟪D,u⟫) :
    0 < ⟪R,capArcView u v (capDepthTie D u v)⟫ ↔
      0 < ⟪D,u⟫*⟪R,v⟫-⟪D,v⟫*⟪R,u⟫ := by
  have hd : 0 < ⟪D,u⟫-⟪D,v⟫ := sub_pos.mpr h
  have he :
      (⟪D,u⟫-⟪D,v⟫)*⟪R,capArcView u v (capDepthTie D u v)⟫ =
        ⟪D,u⟫*⟪R,v⟫-⟪D,v⟫*⟪R,u⟫ := by
    simp only [capDepthTie,capArcView,inner_add_right,real_inner_smul_right]
    field_simp [hd.ne']
    ring
  rw [← he]
  exact (mul_pos_iff_of_pos_left hd).symm

end Minimality.H29
