module

public import Minimality.Type29CapLexNormal
public import Minimality.SplitSupportChord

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

/-- The 01 anchor is interior exactly when the 34 depth gap in
the segment 01 view exceeds the normal contribution. -/
theorem capDepthTie01_iff_segment_gap {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) :
    let D := x 0-x 1
    let u := x 3-f
    let v := x 4-f
    (⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ioo (0 : ℝ) 1) ↔
      N.h0*‖u‖^2 < ⟪x 4-x 3,x 1-x 0⟫ := by
  dsimp only
  rw [capDepthTies01_12_iff N hf (x 4-f) _ (Or.inl rfl)]
  have hd := (capFoot_depths N hf).1
  have he : ⟪x 0-x 1,x 4-f⟫ =
      N.h0*‖x 3-f‖^2 - ⟪x 4-x 3,x 1-x 0⟫ := by
    rw [show x 4-f = (x 4-x 3)+(x 3-f) by abel,inner_add_right,hd,
      real_inner_self_eq_norm_sq,show x 0-x 1 = -(x 1-x 0) by abel,inner_neg_left,
      real_inner_comm (x 4-x 3) (x 1-x 0)]
    ring
  rw [he,sub_neg]

/-- Express the 01 tie test using the cap foot coefficients and two
ordinary depths along segment 01. -/
theorem capDepthTie01_iff_sandwich {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) {a b : ℝ} (hfoot : f = x 6-a • (x 4-x 6)-b • (x 5-x 6)) :
    let D := x 0-x 1
    let u := x 3-f
    let v := x 4-f
    let w := x 1-x 0
    (⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ioo (0 : ℝ) 1) ↔
      0 < (1+a+b)*(N.s+N.t-1)*⟪x 1-x 4,w⟫ +
        (N.t*(1+a)-(1-N.t)*b)*⟪x 4-x 5,w⟫ := by
  dsimp only
  rw [capDepthTies01_12_iff N hf (x 4-f) _ (Or.inl rfl)]
  let w := x 1-x 0
  have hrel : x 4-x 6 = (N.s+N.t-1) • (x 1-x 4)+N.t • (x 4-x 5) := by
    nf29_vec N
  have hv : x 4-f = (1+a+b) • (x 4-x 6)-b • (x 4-x 5) := by
    rw [hfoot]
    simp only [add_smul,one_smul,smul_sub]
    abel
  rw [show x 0-x 1 = -w by dsimp only [w]; abel,inner_neg_left,neg_lt_zero,
    real_inner_comm (x 4-f) w,hv,hrel]
  simp only [inner_sub_left,inner_add_left,real_inner_smul_left]
  constructor <;> intro h <;> nlinarith only [h]

/-- In the indicated 01 depth order the cap sandwich gives an
interior 01 tie as soon as the foot coefficients meet one linear
comparison. The comparison may be an equality. -/
theorem capDepthTie01_of_sandwich_order {x : Fin 7 → ℝ³} (N : NF29 x) {f : ℝ³}
    (hf : Cap29Foot x f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfoot : f = x 6-a • (x 4-x 6)-b • (x 5-x 6))
    (hcoeff : (1-N.t)*b ≤ N.t*(1+a))
    (h41 : ⟪x 4,x 1-x 0⟫ < ⟪x 1,x 1-x 0⟫)
    (h54 : ⟪x 5,x 1-x 0⟫ ≤ ⟪x 4,x 1-x 0⟫) :
    let D := x 0-x 1
    let u := x 3-f
    let v := x 4-f
    ⟪D,u⟫ ≠ ⟪D,v⟫ ∧ capDepthTie D u v ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only
  apply (capDepthTie01_iff_sandwich N hf hfoot).2
  simp only [inner_sub_left]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (mul_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one ha) hb)
      (sub_pos.mpr N.hst)) (sub_pos.mpr h41))
    (mul_nonneg (sub_nonneg.mpr hcoeff) (sub_nonneg.mpr h54))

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

/-- The exact 01 anchor cannot be free when its tied chord spans both supports
of the base. A nearby view remains eligible for a strict certificate. -/
theorem not_capBaseFreeAt_depthTie01 {x : Fin 7 → ℝ³} {u v : ℝ³}
    (hne : x 0 ≠ x 1) (ht : ⟪x 1 - x 0, u⟫ ≠ ⟪x 1 - x 0, v⟫)
    (hmin : ∀ i : Fin 6, 0 ≤ ⟪x 1 - x 0, capBase29 x i - x 0⟫)
    (hmax : ∀ i : Fin 6, ⟪x 1 - x 0, capBase29 x i - x 1⟫ ≤ 0) :
    ¬ Split.FreeAt (Finset.univ.image (capBase29 x))
      (capArcView u v (capDepthTie (x 1 - x 0) u v)) := by
  apply Split.not_freeAt_of_supportChord
    (Finset.mem_image_of_mem (capBase29 x) (Finset.mem_univ (0 : Fin 6)))
    (Finset.mem_image_of_mem (capBase29 x) (Finset.mem_univ (1 : Fin 6)))
    hne (capDepthTie_zero _ _ _ ht)
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmin i
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hmax i

#print axioms not_capBaseFreeAt_depthTie01

end Minimality.H29
