module

public import MinimalityExtra.TriakisTetrahedronNear
public import TriakisTetrahedron.FarTree
import MinimalityExtra.PassageSymmetry

/-!
# A triakis tetrahedron fits into itself only by its symmetries, given three facts

The solid is `solid (11/20)`. If a shadow of it lies in a shadow of it, contact allowed, then the two poses differ by a symmetry of the tetrahedron
(`fitsOnlyTrivially`). The three hypotheses are:

* `FarTablesValid` (checked by the program `checkTriakisTetrahedronFar`): every fit is equivalent to one with `|w| ≤ 1/200`, or to one with the view close to
  the normal of a mirror (`InCap`) and with `|w| ≤ 1/91`, where `w` is the Cayley vector of the relative rotation;
* `CapFitHolds`: for the views of `InCap`, only `w = 0` with `|w| ≤ 1/91` gives a fit in the cell;
* `NearFitHolds`: for the other views, only `w = 0` with `|w| ≤ 1/200` gives a fit.

The last two are not proved here. `TriakisNear.lean` proves `NearFitHolds`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace TriakisTetrahedron

open Noperts TriakisTetrahedron.Model Noperts.Pipeline Noperts.Pipeline.GroupFar MinimalityExtra Matrix
open Robust (sh)

/-- Close to the normal of a mirror, the identity is the only small relative rotation in the cell that gives a fit. -/
def CapFitHolds : Prop :=
  ∀ q : MatrixPose, FitsWithin 0 q (convexHull ℝ points) → chamber.Mem q.view → InCap q.view → InCell tetrahedral q.view q.relativeRotation →
    ∀ w : Fin 3 → ℝ, q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) → w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2 → w = 0

/-- For the other views, the identity is the only relative rotation with `|w| ≤ 1/200` that gives a fit. -/
def NearFitHolds : Prop :=
  ∀ q : MatrixPose, FitsWithin 0 q (convexHull ℝ points) → chamber.Mem q.view → ¬ InCap q.view →
    ∀ w : Fin 3 → ℝ, q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) → w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 200) ^ 2 → w = 0

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid) (hC : CapFitHolds) (hN : NearFitHolds) {p : MatrixPose} (hfit : FitsWithin 0 p (convexHull ℝ points)) :
    NearTrivial points 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  refine hback ?_
  have h0 : w = 0 := by
    by_cases hv : InCap q.view
    · refine hC q hq hdom hv hcell w hR ?_
      rcases hw with ⟨-, hw⟩ | hw
      · exact hw
      · exact hw.trans (by norm_num)
    · exact hN q hq hdom hv w hR (hw.resolve_left fun h => hv h.1)
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1
  have e : q.innerRot.val = q.outerRot.val := by
    have h1 : q.outerRot.val * q.relativeRotation = q.innerRot.val := by
      rw [MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    rw [← h1, hR, h0]
    simp [cayleyMatrix_zero]
  refine ⟨1, .one _, fun v => ?_⟩
  simp [e, screenSign_one]

/-- The model is half as large as `solid (11/20)`. -/
theorem solid_eq_vertex (i : Fin 8) : solid (11 / 20) i = (2 : ℝ) • toR3 (vertices i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [solid, vertices, toR3] <;> norm_num

/-- A shadow that fits, in terms of the matrix pose. -/
theorem fitsWithin_of_shadow {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3) {o : ℝ²}
    (h : ∀ i, o + sh Ri (toR3 (vertices i)) ∈ convexHull ℝ (Set.range fun j => sh Ro (toR3 (vertices j)))) :
    FitsWithin 0 (MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o) (convexHull ℝ points) := by
  let P : Polyhedron (Fin 8) ℝ³ := ⟨fun i => toR3 (vertices i)⟩
  have hP : P.hull = convexHull ℝ points := rfl
  rw [← hP]
  set p : MatrixPose := MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o
  have ho : outerShadow p P.hull = convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (P.v j))) := by
    rw [BalancedSupport.outerShadow_poly_hull_eq]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  refine subset_trans ?_ (Metric.self_subset_cthickening _)
  rw [ho]
  rintro _ ⟨v, hv, rfl⟩
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.inner p)
  have himage : f '' P.hull ⊆ convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (P.v j))) := by
    rw [Polyhedron.hull, AffineMap.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have e : f (P.v i) = o + proj_xy (Ri.toEuclideanLin (P.v i)) := by
      show proj_xyL (PoseLike.inner p (P.v i)) = _
      rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
    rw [e]
    exact h i
  exact himage ⟨v, hv, rfl⟩

/-- A linear symmetry of the solid permutes the corners of the tetrahedron, since they are farther from the origin than the other vertices. -/
theorem symmetry_corners {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry points g) :
    ∃ π : Equiv.Perm (Fin 4), ∀ i, g.toEuclideanLin (corner i) = corner (π i) := by
  have hGG : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1
  have hin : ∀ x y : ℝ³, ⟪g.toEuclideanLin x, g.toEuclideanLin y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [← Robust.inner_transpose, ← tel_mul, hGG]; simp
  have n : ∀ k, ⟪corner k, corner k⟫ = 3 := fun k => by rw [Robust.inner3]; fin_cases k <;> simp [corner, cornerZ] <;> norm_num
  have hs : ∀ i, ∃ j, g.toEuclideanLin (solid (11 / 20) i) = solid (11 / 20) j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    exact ⟨j, by rw [solid_eq_vertex, solid_eq_vertex, map_smul, ← hj]⟩
  have key : ∀ k, ∃ l, g.toEuclideanLin (corner k) = corner l := by
    intro k
    obtain ⟨j, hj⟩ := hs (tip k)
    rw [solid_tip] at hj
    rcases cases8 j with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨l, by rw [hj, solid_tip]⟩
    · have h3 := hin (corner k) (corner k)
      rw [hj, solid_top, inner_smul_left, inner_smul_right, n, n] at h3
      norm_num at h3
  choose f hf using key
  have hinj : Function.Injective f := by
    intro i j hij
    have h2 : ⟪corner i, corner j⟫ = 3 := by rw [← hin, hf, hf, hij, n]
    rw [Robust.inner3] at h2
    revert h2
    fin_cases i <;> fin_cases j <;> simp [corner, cornerZ] <;> norm_num
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

/-- **The solid fits into itself only by its symmetries**, given the three facts. -/
theorem fitsOnlyTrivially (hF : FarTablesValid) (hC : CapFitHolds) (hN : NearFitHolds) : FitsOnlyTrivially (11 / 20) := by
  intro Ri hRi Ro hRo o h
  have e : ∀ i, toR3 (vertices i) = (1 / 2 : ℝ) • solid (11 / 20) i := fun i => by
    rw [solid_eq_vertex, smul_smul]
    norm_num
  have hS : ∀ i, (1 / 2 : ℝ) • o + sh Ri (toR3 (vertices i)) ∈ convexHull ℝ (Set.range fun j => sh Ro (toR3 (vertices j))) := by
    intro i
    have h1 := Set.mem_image_of_mem ((1 / 2 : ℝ) • LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) (h i)
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    convert h1 using 2
    · refine congrArg Set.range (funext fun j => ?_)
      rw [e, _root_.ArcCap.sh_smul_right]
      rfl
    · change _ + sh Ri _ = (1 / 2 : ℝ) • (o + sh Ri (solid (11 / 20) i))
      rw [e, _root_.ArcCap.sh_smul_right, smul_add]
  obtain ⟨g, hg, hn⟩ := nearTrivial_zero hF hC hN (fitsWithin_of_shadow hRi hRo hS)
  have hE : Ri = screenSign g.det * Ro * g := by
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hn (Pi.single j 1)
    rw [zero_mul] at h1
    rw [Matrix.zero_mulVec]
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨π, hπ⟩ := symmetry_corners hg
  refine ⟨π, fun i => ?_⟩
  rw [hE, Matrix.mul_assoc, ← hπ]
  refine (proj_diag _ _ _).trans ?_
  rw [tel_mul]
  rfl

/-- **The triakis tetrahedra with `a` close to `11/20` are Noperts, and no two of them are similar.** The hypotheses are the three facts above, and `hrig`:
the views `(x, y, z)` with `0 ≤ z ≤ y ≤ x` and `(1 - a) (x - y) ≤ 2 a z` are rigid to first order for `a = 11/20`, except the normal `(1, 1, 0)`. -/
theorem family_of_facts (hF : FarTablesValid) (hC : CapFitHolds) (hN : NearFitHolds)
    (hrig : ∀ x y z : ℝ, 0 ≤ z → z ≤ y → y ≤ x → 0 < x → (1 - 11 / 20) * (x - y) ≤ 2 * (11 / 20) * z → ¬ (x = y ∧ z = 0) →
      Robust.RigidAt (solid (11 / 20)) !₂[x, y, z]) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → IsNopert (Finset.univ.image (solid a))) ∧
      ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b := by
  obtain ⟨ε, hε, H⟩ := isNopert_near (a₀ := 11 / 20) (by norm_num) (by norm_num) (fitsOnlyTrivially hF hC hN) (good_of_views (by norm_num) (by norm_num) hrig)
  refine ⟨min ε (1 / 20), lt_min hε (by norm_num), fun a ha => H a (ha.trans_le (min_le_left _ _)), fun a b ha hb ⟨σ, h⟩ => ?_⟩
  have a1 := abs_lt.1 (ha.trans_le (min_le_right _ _))
  have b1 := abs_lt.1 (hb.trans_le (min_le_right _ _))
  exact eq_of_similar (by linarith) (by linarith) (by linarith) (by linarith) h

end TriakisTetrahedron
