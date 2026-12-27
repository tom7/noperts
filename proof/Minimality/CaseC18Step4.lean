module

public import Minimality.ZModLemmas
public import Mathlib.Analysis.Convex.KreinMilman
public import Minimality.CaseC09Cross
public import Minimality.CaseC18Frame
public import Minimality.RobustAxis
public import Minimality.DepthSepTorque
public import Minimality.SlideDS

@[expose] public section

/-!
# Type 18: the torque of a depth-separated pair at a view

`torque3` is the torque, in space, of the parallel pair formed by an edge and a corner of a cycle of points
at a view.  `hasInwardMotion_of_chordView_torque`: at a view where the points off the cycle are middles over chords
and the pair is depth-separated, a nonzero torque gives a passage.
-/

namespace Minimality

open scoped RealInnerProductSpace Topology
open Finset Filter

/-! ### Generic part (space form of the torque) -/

/-- The torque of the parallel pair `(e, c)`, `e = [x a, x (a+1)]`, at the view `u`, in space:
`⟪x c - q, d_e⟫`, `d_e = x (a+1) - x a`, `q` the point of `e` at depth `⟪·, u⟫ = ⟪x c, u⟫`.  Invariant
under `u ↦ r u` (`r ≠ 0`). -/
noncomputable def torque3 {k : ℕ} (x : ZMod k → ℝ³) (u : ℝ³) (a c : ZMod k) : ℝ :=
  ⟪x c - (x a + (⟪x c - x a, u⟫ / ⟪x (a + 1) - x a, u⟫) • (x (a + 1) - x a)), x (a + 1) - x a⟫

/-- The screen torque of the rotated polygon is `torque3` (a rotation preserves inner products;
the vertical component of `R (x c - q)` is `⟪x c - q, u⟫ / r = 0`). -/
private theorem pairTorque_rot_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ}
    (hr : 0 < r) (hRu : R.toEuclideanLin u = r • ez) {k : ℕ} (x : ZMod k → ℝ³) (a c : ZMod k)
    (hden : ⟪x (a + 1) - x a, u⟫ ≠ 0) :
    pairTorque (fun i => proj_xy (R.toEuclideanLin (x i))) (fun i => (R.toEuclideanLin (x i)) 2) a c
      = torque3 x u a c := by
  have hdepth := depth_rot hR hr.ne' hRu
  set d := x (a + 1) - x a with hd
  set t : ℝ := ⟪x c - x a, u⟫ / ⟪d, u⟫ with ht
  have htd : t * ⟪d, u⟫ = ⟪x c - x a, u⟫ := by rw [ht]; field_simp
  have hz : ((R.toEuclideanLin (x c)) 2 - (R.toEuclideanLin (x a)) 2) /
      ((R.toEuclideanLin (x (a + 1))) 2 - (R.toEuclideanLin (x a)) 2) = t := by
    simp only [hdepth]
    have : r⁻¹ * ⟪x (a + 1), u⟫ - r⁻¹ * ⟪x a, u⟫ = r⁻¹ * ⟪d, u⟫ := by
      rw [hd, inner_sub_left]; ring
    have h2 : r⁻¹ * ⟪x c, u⟫ - r⁻¹ * ⟪x a, u⟫ = r⁻¹ * ⟪x c - x a, u⟫ := by
      rw [inner_sub_left]; ring
    rw [this, h2, ht]
    field_simp
  unfold pairTorque torque3
  rw [hz]
  set w := x c - (x a + t • d) with hw
  have hproj : proj_xy (R.toEuclideanLin w) =
      proj_xy (R.toEuclideanLin (x c)) - (proj_xy (R.toEuclideanLin (x a)) +
        t • (proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)))) := by
    rw [hw, hd]
    simp only [map_sub, map_add, map_smul, proj_xy_sub', proj_xy_add', proj_xy_smul']
  have hprojd : proj_xy (R.toEuclideanLin d) =
      proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)) := by
    rw [hd]; simp only [map_sub, proj_xy_sub']
  rw [← hproj, ← hprojd]
  have hw2 : (R.toEuclideanLin w) 2 = 0 := by
    rw [hdepth, hw, inner_sub_left, inner_add_left, real_inner_smul_left]
    have : ⟪x c - x a, u⟫ = ⟪x c, u⟫ - ⟪x a, u⟫ := inner_sub_left _ _ _
    rw [← htd] at this
    rw [show ⟪x c, u⟫ - (⟪x a, u⟫ + t * ⟪d, u⟫) = 0 by linarith only [this]]; simp
  rw [← inner_toEuclideanLin_SO3 hR]
  have := inner_proj_xy_of_horizontal hw2 (R.toEuclideanLin d)
  exact this

/-- `DepthSepAt` (the first conjunct, `c` strictly farthest from the line of `e`) gives
`PairInterior` of the screen polygon: both neighbours of `c` have `⟪n_e, ·⟫` larger. -/
private theorem pairInterior_of_depthSepAt {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ SO3) {u : ℝ³} {r : ℝ}
    (hr : 0 < r) (hRu : R.toEuclideanLin u = r • ez) {k : ℕ} [NeZero k] (x : ZMod k → ℝ³)
    (hk : 3 ≤ k)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u)
    {a c : ZMod k} (hds : DepthSepAt x u a c) :
    PairInterior (fun i => proj_xy (R.toEuclideanLin (x i))) a c := by
  classical
  obtain ⟨hn, hz⟩ := hds
  have hc1 : c + 1 ≠ c := by
    intro h
    have : Fact (1 < k) := ⟨by omega⟩
    have h1 : c + 1 - c = c - c := by rw [h]
    simp at h1
  have hc2 : c - 1 ≠ c := by
    intro h
    have : Fact (1 < k) := ⟨by omega⟩
    have h1 : c - 1 - c = c - c := by rw [h]
    simp at h1
  have hca : c ≠ a := by
    rintro rfl
    have := hn (c + 1) hc1
    rw [sub_self, show det3 (x (c + 1) - x c) 0 u = 0 by simp [det3_expand], mul_zero] at this
    exact lt_irrefl _ this
  have hca1 : c ≠ a + 1 := by
    rintro rfl
    have := hn (a + 1 + 1) hc1
    rw [show det3 (x (a + 1) - x a) (x (a + 1) - x a) u = 0 by simp only [det3_expand]; ring,
      mul_zero] at this
    exact lt_irrefl _ this
  have hpos := hcyc a c hca hca1
  have key : ∀ j, j ≠ c → 0 < ⟪outNormal (proj_xy (R.toEuclideanLin (x a)))
      (proj_xy (R.toEuclideanLin (x (a + 1)))),
      proj_xy (R.toEuclideanLin (x j)) - proj_xy (R.toEuclideanLin (x c))⟫ := by
    intro j hj
    have h1 := hn j hj
    have hneg : det3 (x (a + 1) - x a) (x j - x c) u < 0 := neg_of_mul_neg_left h1 hpos.le
    rw [inner_outNormal, proj_rot_sub, proj_rot_sub]
    have e := cross2_proj_rot hR hRu (x (a + 1) - x a) (x j - x c)
    rw [← proj_rot_sub, ← proj_rot_sub] at e
    have : cross2 (proj_xy (R.toEuclideanLin (x (a + 1))) - proj_xy (R.toEuclideanLin (x a)))
        (proj_xy (R.toEuclideanLin (x j)) - proj_xy (R.toEuclideanLin (x c))) < 0 := by
      by_contra hh; push Not at hh
      linarith only [hneg, e, mul_nonneg hr.le hh]
    rw [proj_rot_sub, proj_rot_sub] at this
    linarith
  exact ⟨key _ hc1, key _ hc2⟩

/-- **Middles over chords at a view, depth-separated with nonzero torque** (no `pairDirs`/`NoFeet`
hypothesis: `hasInwardMotion_of_chordViewG` with the `DepthSepAt` branch and `hnd` replaced by the torque).
Proof: `exists_rotation_to_ez_pos`, `isDepthSeparatedPair_of_depthSepAt`, `pairInterior_of_depthSepAt`
(above), `pairTorque_rot_eq` (above), `hasInwardMotion_of_chords_depthSeparated_torque`; the first five
hypotheses are those of `hasInwardMotion_of_chordViewG`. -/
theorem hasInwardMotion_of_chordView_torque (V M : Finset ℝ³) (u : ℝ³) (hu : u ≠ 0) {k : ℕ} [NeZero k]
    (x : ZMod k → ℝ³) (hxV : ∀ i, x i ∈ V) (hxM : ∀ i, x i ∉ M) (hk : 3 ≤ k)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (i + 1) - x i) (x j - x i) u)
    (hrest : ∀ y ∈ V, y ∉ M → (∀ j, y ≠ x j) → ∀ i, 0 < det3 (x (i + 1) - x i) (y - x i) u)
    {a c : ZMod k} (hds : DepthSepAt x u a c) (hτ : torque3 x u a c ≠ 0)
    (hM : ∀ m ∈ M, ∃ i : ZMod k, ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      m = x i + s • (x (i + 1) - x i) + δ • u) : HasInwardMotion V := by
  classical
  obtain ⟨R, hR, r, hr, hRu⟩ := exists_rotation_to_ez_pos u hu
  have hp : IsCcwPolygon (fun i => proj_xy (R.toEuclideanLin (x i))) := by
    refine ⟨hk, fun i j hi hj => ?_⟩
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hcyc i j hi hj)
  have hdepth := depth_rot hR hr.ne' hRu
  have hin : ∀ v ∈ V, v ∉ M → (∀ i, v ≠ x i) → proj_xy (R.toEuclideanLin v) ∈
      interior (convexHull ℝ (Set.range fun i => proj_xy (R.toEuclideanLin (x i)))) := by
    intro y hy hyM hyx
    refine hp.mem_interior_of_left fun i => ?_
    simp only [proj_rot_sub]
    exact cross2_proj_rot_pos hR hr hRu (hrest y hy hyM hyx i)
  have hds' := isDepthSeparatedPair_of_depthSepAt hR hr hRu x hk hcyc hds
  have hint := pairInterior_of_depthSepAt hR hr hRu x hk hcyc hds
  have hden : ⟪x (a + 1) - x a, u⟫ ≠ 0 := by
    intro h0
    have hz := hint.depth_between hds'
    simp only [hdepth] at hz
    rw [inner_sub_left] at h0
    have e : ⟪x (a + 1), u⟫ = ⟪x a, u⟫ := by linarith
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e] at h2 <;> linarith
  have hτ' : pairTorque (fun i => proj_xy (R.toEuclideanLin (x i)))
      (fun i => (R.toEuclideanLin (x i)) 2) a c ≠ 0 := by
    rw [pairTorque_rot_eq hR hr hRu x a c hden]; exact hτ
  exact hasInwardMotion_of_chords_depthSeparated_torque V M R hR hr hRu x hxV hxM hp hin hds' hint hτ' hM

end Minimality

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

end Frame7

section pent
variable {α : Type*} (c0 c1 c2 c3 c4 : α)
end pent

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Shape18
variable (S : Shape18)

end Shape18

namespace Frame7
variable {x : Fin 7 → ℝ³} (F : Frame7 x)

end Frame7

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

end Frame18

end Minimality.CaseC18

end
