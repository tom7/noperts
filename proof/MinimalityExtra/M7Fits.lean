module

public import MinimalityExtra.M7Near
public import Septopert.ArcFit
public import Septopert.CapFit
public import Pipeline.SymmetryDistance
public import MinimalityExtra.SeptopertRigid
import MinimalityExtra.PassageSymmetry

/-!
# The Septopert fits into itself only in the trivial poses

`fits_trivial`: If a shadow of the Septopert lies in a shadow of the Septopert, even with contact, then the two poses differ by a symmetry:
the shadows of the three edges at the right-angled corner are the same, up to a permutation. The proof uses three hypotheses, which are to be
derived from checked data:

* `FarReduces (1 / 200)`: every fit is equivalent to one with the view in the chamber, whose relative rotation lies in the cell of the
  symmetries and has a Cayley vector `w` with `|w| ≤ 1 / 200`;
* `ArcFitHolds`, `CapFitHolds`: `w = 0` in the region around the arc of dangerous views and in the one around the mirror normal.

`M7Near.near_or_cap` (proved without hypotheses) says that `w = 0` or the view lies in one of these two regions.
`nopertsNearSeptopert_of_reduction` uses this for the symmetric solids near the Septopert.
-/

@[expose] public section

namespace MinimalityExtra.M7Near

open Noperts Septopert Noperts.Pipeline Matrix ThreefoldNear
open Robust (sh sh_eq)

/-- The vertices, as a set. -/
abbrev V7 : Set ℝ³ := Set.range fun i : Fin 7 => toR3 (vertexQ i)

/-- **The far part**: every fit `p` of the solid is equivalent to a fit `q` whose view lies in the chamber, and whose relative rotation lies in the
cell of the symmetries at this view and has a Cayley vector `w` with `|w| ≤ ρ`. Equivalent means here: if `q` is a trivial pose, so is `p`. -/
def FarReduces (ρ : ℝ) : Prop :=
  ∀ p : MatrixPose, FitsWithin 0 p solid → ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q solid ∧ InC3vViewDomain q.view ∧
    InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ ρ ^ 2 ∧
    (NearTrivial V7 0 q.innerRot.val q.outerRot.val → NearTrivial V7 0 p.innerRot.val p.outerRot.val)

/-- A shadow that fits, in terms of the matrix pose. -/
theorem fitsWithin_of_shadowFits {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ}
    (hRi : Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hRo : Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits poly.v Ri o Ro) :
    FitsWithin 0 (MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o) solid := by
  set p : MatrixPose := MatrixPose.mk ⟨Ri, hRi⟩ ⟨Ro, hRo⟩ o
  have ho : outerShadow p solid = convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (poly.v j))) := by
    rw [solid, BalancedSupport.outerShadow_poly_hull_eq]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, by simp only [proj_xy_eq_proj_xyL]; rfl⟩
  refine subset_trans ?_ (Metric.self_subset_cthickening _)
  rw [ho]
  rintro _ ⟨v, hv, rfl⟩
  let f : ℝ³ →ᵃ[ℝ] ℝ² := (proj_xyL.toLinearMap.toAffineMap).comp (PoseLike.inner p)
  have himage : f '' poly.hull ⊆ convexHull ℝ (Set.range fun j => proj_xy (Ro.toEuclideanLin (poly.v j))) := by
    rw [Polyhedron.hull, AffineMap.image_convexHull]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have e : f (poly.v i) = o + proj_xy (Ri.toEuclideanLin (poly.v i)) := by
      show proj_xyL (PoseLike.inner p (poly.v i)) = _
      rw [BalancedSupport.project_inner_apply, add_comm, proj_xy_eq_proj_xyL]
    rw [e]
    exact h i
  exact himage ⟨v, hv, rfl⟩

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarReduces (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) {p : MatrixPose}
    (hfit : FitsWithin 0 p solid) : NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := hF p hfit
  refine hback ?_
  have h0 : w = 0 := by
    rcases near_or_cap hq hdom hR hw with h | h | h
    · exact h
    · refine hA q h w hR ?_ hq
      simp only [KCap.rdot]
      nlinarith
    · refine hC q h w hR ?_ (hcell.2 1) hq
      simp only [InCapCayley, capMu0]
      push_cast
      refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩ <;>
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1
  have e : q.innerRot.val = q.outerRot.val := by
    have h1 : q.outerRot.val * q.relativeRotation = q.innerRot.val := by
      rw [MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    rw [← h1, hR, h0]
    simp [cayleyMatrix_zero]
  refine ⟨1, .one _, fun v => ?_⟩
  simp [e, screenSign_one]

theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = ![1179, 1179, 1179, 801, 801, 801, 507] i / 4096 := by
  fin_cases i <;> simp [vertexQ, toR3, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The edge directions at the corner. -/
theorem edges_eq (i : Fin 3) : edgesM18 i = (32 / 21 : ℝ) • (toR3 (vertexQ (![0, 1, 2] i)) - toR3 (vertexQ 6)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [edgesM18, vertexQ, toR3] <;> norm_num

/-- A linear symmetry of the solid permutes the three edges at the corner. -/
theorem symmetry_edges {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (edgesM18 i) = edgesM18 (π i) := by
  have hn : ∀ i : Fin 7, ∃ j : Fin 7, g.toEuclideanLin (toR3 (vertexQ i)) = toR3 (vertexQ j) ∧
      (![1179, 1179, 1179, 801, 801, 801, 507] i : ℝ) = ![1179, 1179, 1179, 801, 801, 801, 507] j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    refine ⟨j, hj.symm, ?_⟩
    have h1 := dotProduct_mulVec_orthogonal hg.1 (toR3 (vertexQ i)).ofLp
    have h2 : g *ᵥ (toR3 (vertexQ i)).ofLp = (toR3 (vertexQ j)).ofLp := congrArg (·.ofLp) hj.symm
    rw [h2, norm_vertex, norm_vertex] at h1
    linarith
  have h6 : g.toEuclideanLin (toR3 (vertexQ 6)) = toR3 (vertexQ 6) := by
    obtain ⟨j, h1, h2⟩ := hn 6
    rw [h1]
    fin_cases j <;> first | rfl | (norm_num at h2)
  have h3 : ∀ i : Fin 3, ∃ j : Fin 3, g.toEuclideanLin (edgesM18 i) = edgesM18 j := by
    intro i
    obtain ⟨j, h1, h2⟩ := hn (![0, 1, 2] i)
    have hj : ∃ k : Fin 3, ![(0 : Fin 7), 1, 2] k = j := by
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      all_goals (exfalso; fin_cases i <;> norm_num at h2)
    obtain ⟨k, rfl⟩ := hj
    exact ⟨k, by rw [edges_eq, edges_eq, map_smul, map_sub, h1, h6]⟩
  choose f hf using h3
  have hinj : Function.Injective g.toEuclideanLin := by
    intro x y hxy
    have h : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1
    have h2 := congrArg gᵀ.toEuclideanLin hxy
    have h3 : ∀ x : ℝ³, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x = x := fun x => by ext i; simp
    rwa [← tel_mul, ← tel_mul, h, h3, h3] at h2
  have he : Function.Injective edgesM18 := by
    intro i j hij
    by_contra hne
    have h1 := sym_edgesM18 i j
    have h2 := sym_edgesM18 i i
    rw [← hij, ite_eq_right hne] at h1
    rw [ite_eq_left rfl, h1] at h2
    norm_num at h2
  have hfi : Function.Injective f := fun i j hij => he (hinj (by rw [hf, hf, hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), hf⟩

/-- **The Septopert fits into itself only in the trivial poses**, given the reduction of the far part and the two statements about the regions of
dangerous views. The solid is here moved so that the corner is the origin, and scaled. Its edges at the corner have the directions `(-1, 2, 2) / 3`,
`(2, -1, 2) / 3`, `(2, 2, -1) / 3`, as for the SeptopertM18. -/
theorem fits_trivial_turned (hF : FarReduces (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (cap (11 / 14) (2 / 7) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap (11 / 14) (2 / 7) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)) := by
  intro Ri hRi Ro hRo o h
  let a : ℝ³ := !₂[-13 / 64, -13 / 64, -13 / 64]
  have e : ∀ i, poly.v (![6, 0, 1, 2, 3, 4, 5] i) = a + (21 / 32 : ℝ) • cap (11 / 14) (2 / 7) edgesM18 i := fun i => by
    ext k
    fin_cases i <;> fin_cases k <;> simp [poly, vertexQ, toR3, cap, _root_.ArcCap.capSolid, edgesM18, a] <;> norm_num
  have hs : ∀ j : Fin 7, ∃ i : Fin 7, ![(6 : Fin 7), 0, 1, 2, 3, 4, 5] i = j := by decide
  have hS : ShadowFits poly.v Ri ((21 / 32 : ℝ) • o + sh Ro a - sh Ri a) Ro := by
    intro j
    obtain ⟨i, rfl⟩ := hs j
    let L : ℝ² →ᵃ[ℝ] ℝ² := (21 / 32 : ℝ) • AffineMap.id ℝ ℝ² + AffineMap.const ℝ ℝ² (sh Ro a)
    have hL : ∀ y, L y = (21 / 32 : ℝ) • y + sh Ro a := fun y => rfl
    have h1 : L (o + sh Ri (cap (11 / 14) (2 / 7) edgesM18 i)) ∈
        L '' convexHull ℝ (Set.range fun j => sh Ro (cap (11 / 14) (2 / 7) edgesM18 j)) := Set.mem_image_of_mem _ (h i)
    rw [AffineMap.image_convexHull, hL] at h1
    have h2 : (21 / 32 : ℝ) • o + sh Ro a - sh Ri a + proj_xy (Ri.toEuclideanLin (poly.v (![6, 0, 1, 2, 3, 4, 5] i))) =
        (21 / 32 : ℝ) • (o + sh Ri (cap (11 / 14) (2 / 7) edgesM18 i)) + sh Ro a := by
      change _ + sh Ri _ = _
      rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right]
      module
    rw [h2]
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨![6, 0, 1, 2, 3, 4, 5] k, ?_⟩
    change sh Ro _ = _
    rw [e, _root_.ArcCap.sh_add_right, _root_.ArcCap.sh_smul_right, hL, add_comm]
  obtain ⟨g, hg, hn⟩ := nearTrivial_zero hF hA hC (fitsWithin_of_shadowFits hRi hRo hS)
  have hE : Ri = screenSign g.det * Ro * g := by
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hn (Pi.single j 1)
    rw [zero_mul] at h1
    rw [Matrix.zero_mulVec]
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨π, hπ⟩ := symmetry_edges hg
  refine ⟨π, fun i => ?_⟩
  rw [hE, Matrix.mul_assoc, ← hπ]
  refine (proj_diag _ _ _).trans ?_
  rw [tel_mul]
  rfl

/-- The half turn about the axis `(1, 1, 1)`. -/
noncomputable def axisTurn : Matrix (Fin 3) (Fin 3) ℝ := !![-1 / 3, 2 / 3, 2 / 3; 2 / 3, -1 / 3, 2 / 3; 2 / 3, 2 / 3, -1 / 3]

theorem axisTurn_mem : axisTurn ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [axisTurn, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [axisTurn, Matrix.det_fin_three]; norm_num

theorem edges_turned (i : Fin 3) : edgesM7 i = -axisTurn.toEuclideanLin (edgesM18 i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [edgesM7, edgesM18, axisTurn, toLpLin_apply] <;> norm_num

theorem cap_turned (x z : ℝ) (i : Fin 7) : cap x z edgesM7 i = -axisTurn.toEuclideanLin (cap x z edgesM18 i) := by
  fin_cases i <;> simp [cap, _root_.ArcCap.capSolid, edges_turned] <;> module

theorem sh_turned (R : Matrix (Fin 3) (Fin 3) ℝ) (y : ℝ³) : sh R (-axisTurn.toEuclideanLin y) = -sh (R * axisTurn) y := by
  ext k
  fin_cases k <;> simp [sh, proj_xy, toLpLin_apply, mulVec_neg, mulVec_mulVec]

/-- **The Septopert fits into itself only in the trivial poses** (`hfit` of `nopertsNearSeptopert_of`), given the reduction of the far part and the
two statements about the regions of dangerous views. -/
theorem fits_trivial (hF : FarReduces (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (cap (11 / 14) (2 / 7) edgesM7 i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap (11 / 14) (2 / 7) edgesM7 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM7 i) = sh Ro (edgesM7 (π i)) := by
  intro Ri hRi Ro hRo o h
  obtain ⟨π, hπ⟩ := fits_trivial_turned hF hA hC (Ri * axisTurn) (mul_mem hRi axisTurn_mem) (Ro * axisTurn) (mul_mem hRo axisTurn_mem) (-o) (by
    intro i
    have h1 := Set.mem_image_of_mem (-LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) (h i)
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    convert h1 using 2
    · refine congrArg Set.range (funext fun j => ?_)
      simp [cap_turned, sh_turned]
    · rw [cap_turned, sh_turned]
      ext k
      simp
      ring)
  exact ⟨π, fun i => by rw [edges_turned, edges_turned, sh_turned, sh_turned, hπ]⟩

/-- **All solids near the Septopert that satisfy the conditions of `NopertsNearSeptopert` are Noperts**, given the three statements. -/
theorem nopertsNearSeptopert_of_reduction (hF : FarReduces (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) : NopertsNearSeptopert :=
  M7Rigid.nopertsNearSeptopert_of_fits (fits_trivial hF hA hC)

end MinimalityExtra.M7Near
