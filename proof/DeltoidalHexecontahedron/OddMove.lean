module

public import MinimalityExtra.OddMove
public import DeltoidalHexecontahedron.Deformation

/-!
# The deltoidal hexecontahedron has an odd move

So the general theorem `MinimalityExtra.nopertWithOddMoveIsNotIsolated` applies to it.
-/

@[expose] public section

namespace DeltoidalHexecontahedron.Deformation

open DH Filter MinimalityExtra
open scoped RealInnerProductSpace Topology

/-- The 62 vertices, each once. -/
noncomputable def vert (t : {t // t ∈ R}) : ℝ³ := mcPoint t.1.1 t.1.2.1 t.1.2.2

theorem pt_zero (t : T) : pt 0 t = mcPoint t.1 t.2.1 t.2.2 := by simp [pt]

theorem image_vert : Finset.univ.image vert = mcCooey := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, mcCooey]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.1, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨r, hr, h1⟩ := exists_rep t
    exact ⟨⟨r, hr⟩, by simpa only [pt_zero, vert] using h1 0⟩

theorem convexIndependent_vert : ConvexIndependent ℝ vert := by
  refine OddMove.convexIndependent_of_expose fun i => ⟨rv (vZ i.1), fun j hj => ?_⟩
  have h1 := eventually_sharp.self_of_nhds i.1 j.1 i.2 j.2 fun h => hj (Subtype.ext h.symm)
  have h2 : ∀ n x : ℝ³, ⟪n, x⟫ = dotR n x := fun n x => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, dotR, mul_comm]
  simpa only [h2, vert, pt_zero] using h1

theorem exists_isOddMove : ∃ d, IsOddMove vert d := by
  obtain ⟨s, hs, h0⟩ := ((eventually_side.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
    self_mem_nhdsWithin).exists
  have hmove : ∀ t : T, s • move t = pt s t - pt 0 t := fun t => by simp [pt]
  have hopp : ∀ i : {t // t ∈ R}, ∃ j : {t // t ∈ R}, ∀ s, pt s j.1 = pt s (negT i.1) := fun i => by
    obtain ⟨r, hr, h1⟩ := exists_rep (negT i.1)
    exact ⟨⟨r, hr⟩, h1⟩
  refine ⟨fun t => s • move t.1, fun i => ?_, fun i n hn j => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hopp i
    have h1 := pt_sub_pt_neg 0 i.1
    have h2 := pt_sub_pt_neg s i.1
    have h3 : pt 0 (negT i.1) = pt 0 i.1 - (2 : ℝ) • mcPoint i.1.1 i.1.2.1 i.1.2.2 := by rw [← h1]; abel
    have h4 : pt s (negT i.1) = pt s i.1 - (2 : ℝ) • mcPoint i.1.1 i.1.2.1 i.1.2.2 := by rw [← h2]; abel
    refine ⟨j, ?_, ?_⟩
    · simp only [vert, ← pt_zero, hj, h3]
      module
    · simp only [hmove, hj, h3, h4]
      abel
  · have h1 : pt s j.1 - pt s (negT i.1) ∈ convexHull ℝ (twice : Set ℝ³) := by
      rw [hull_differences hs]
      exact subset_convexHull ℝ _ ⟨_, mem_W.mpr ⟨_, rfl⟩, _, mem_W.mpr ⟨_, rfl⟩, rfl⟩
    have h2 : ⟪n, pt s j.1 - pt s (negT i.1)⟫ ≤ 2 * ⟪n, vert i⟫ := by
      refine OddMove.inner_le_of_hull ?_ h1
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      rw [← image_vert, Finset.mem_image] at hy
      obtain ⟨k, -, rfl⟩ := hy
      rw [inner_smul_right]
      linarith [hn k]
    have h3 := pt_sub_pt_neg s i.1
    have h4 : ∀ k : {t // t ∈ R}, vert k + s • move k.1 = pt s k.1 := fun k => rfl
    have h5 : ⟪n, pt s i.1 - pt s (negT i.1)⟫ = 2 * ⟪n, vert i⟫ := by rw [h3, inner_smul_right]; rfl
    rw [inner_sub_right] at h2 h5
    simp only [h4]
    linarith
  · by_contra hc
    push Not at hc
    obtain ⟨r, hr, -⟩ := exists_rep (0, 0, 0)
    refine not_isDeltoidalHexecontahedron h0 hs ⟨s • move r, 1, 1, one_pos, one_mem _, ?_⟩
    have h1 : ∀ t, pt s t = s • move r + mcPoint t.1 t.2.1 t.2.2 := fun t => by
      obtain ⟨r', hr', h2⟩ := exists_rep t
      have h3 := hc ⟨r', hr'⟩ ⟨r, hr⟩
      simp only [hmove r', h2] at h3
      rw [← h3, pt_zero]
      abel
    rw [← coe_mcCooey]
    ext x
    simp only [Finset.mem_coe, mem_W, h1, Set.mem_image, mcCooey, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, by simp [Matrix.toLpLin_one]⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by simp [Matrix.toLpLin_one]⟩

/-- **The deltoidal hexecontahedron is not an isolated nopert**, by the general theorem on odd moves. -/
theorem hasNopertsNearby : HasNopertsNearby vert := by
  obtain ⟨d, hd⟩ := exists_isOddMove
  exact nopertWithOddMoveIsNotIsolated _ _ _ convexIndependent_vert (image_vert ▸ CompactDeltoidalHexecontahedron.isNopert_mcCooey) hd

end DeltoidalHexecontahedron.Deformation

end
