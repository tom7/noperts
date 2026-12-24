module

public import MinimalityExtra.SeptopertClassicRigid
public import MinimalityExtra.NearCover
public import SeptopertClassic.FarTree
public import SeptopertClassic.CapFit
public import Pipeline.SymmetryDistance
import MinimalityExtra.PassageSymmetry

/-!
# Septopert Classic fits into itself only in the trivial poses, given three facts

`fits_trivial`: if a shadow of Septopert Classic lies in a shadow of Septopert Classic, even with contact, then the two poses differ by a symmetry: the
shadows of the three edges at the apex are the same, up to a permutation. The three hypotheses are:

* `FarTablesValid` (checked by the program `checkSeptopertClassicFar`): every fit is equivalent to one with `|w| ≤ 1 / 700`, or to one with the view in the
  cap at the mirror normal and with `|w| ≤ 1 / 91`, where `w` is the Cayley vector of the relative rotation;
* `NearHolds`: outside this cap no `w` with `0 < |w| ≤ 1 / 700` gives a fit;
* `CapFitHolds` (checked by the program `checkSeptopertClassicCapFit`): in this cap no `w` with `0 < |w| ≤ 1 / 91` gives a fit.

For the Septopert and the SeptopertM18 there is a fourth fact, about an arc of dangerous views. Septopert Classic has no such arc.
-/

@[expose] public section

namespace MinimalityExtra.ClassicNear

open Noperts SeptopertClassic SeptopertClassic.SolutionTree Noperts.Pipeline Matrix ThreefoldNear
open Robust (sh sh_eq)

/-- The vertices, as a set. -/
abbrev V7 : Set ℝ³ := Set.range fun i : Fin 7 => toR3 (vertexQ i)

/-- **The near part**: a fit whose view lies in the chamber and whose relative rotation has a Cayley vector `w` with `|w| ≤ 1 / 700` has `w = 0`, or its view
lies in the cap at the mirror normal. -/
def NearHolds : Prop :=
  ∀ q : MatrixPose, FitsWithin 0 q solid → InC3vViewDomain q.view → ∀ w : Fin 3 → ℝ, q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) →
    w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 700) ^ 2 → w = 0 ∨ InCapView q.view

theorem view_ne_zero (q : MatrixPose) : ¬ (q.view 0 = 0 ∧ q.view 1 = 0 ∧ q.view 2 = 0) := by
  rintro ⟨h0, h1, h2⟩
  have := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1) 2) 2
  simp only [MatrixPose.view] at h0 h1 h2
  simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2] at this

/-- A view that satisfies the two inequalities of the cap, in the chamber, lies in the cap. -/
theorem inCapView_of_le {q : MatrixPose} (hdom : InC3vViewDomain q.view) (h1 : 2 * |q.view 1| ≤ (capMu0 : ℝ) * (q.view 0 - q.view 2))
    (h2 : |q.view 0 + q.view 2| ≤ (capMu0 : ℝ) * (q.view 0 - q.view 2)) : InCapView q.view := by
  obtain ⟨d1, d2, d3⟩ := hdom
  refine ⟨lt_of_le_of_ne (by linarith) fun h => view_ne_zero q ?_, h1, h2⟩
  rw [← h, mul_zero] at h1 h2
  have a := abs_nonpos_iff.mp (by linarith : |q.view 1| ≤ 0)
  have b := abs_nonpos_iff.mp h2
  exact ⟨by linarith, a, by linarith⟩

/-- In the cap, `|w| ≤ 1 / 91` is enough for `CapFitHolds`. -/
theorem eq_zero_of_cap (hC : CapFitHolds) {q : MatrixPose} (hq : FitsWithin 0 q solid) (hv : InCapView q.view)
    (hcell : InC3vCell q.view q.relativeRotation) {w : Fin 3 → ℝ} (hR : q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (hw : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2) : w = 0 := by
  refine hC q hv w hR ?_ (hcell.2 1) hq
  simp only [InCapCayley, capMu0]
  push_cast
  refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩ <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid) (hN : NearHolds) (hC : CapFitHolds) {p : MatrixPose} (hfit : FitsWithin 0 p solid) :
    NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  refine hback ?_
  have h0 : w = 0 := by
    rcases hw with ⟨⟨h1, h2⟩, hw⟩ | hw
    · exact eq_zero_of_cap hC hq (inCapView_of_le hdom h1 h2) hcell hR hw
    · rcases hN q hq hdom w hR hw with h | h
      · exact h
      · exact eq_zero_of_cap hC hq h hcell hR (hw.trans (by norm_num))
  have hO : q.outerRot.val * q.outerRot.valᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp q.outerRot.property.1
  have e : q.innerRot.val = q.outerRot.val := by
    have h1 : q.outerRot.val * q.relativeRotation = q.innerRot.val := by
      rw [MatrixPose.relativeRotation, ← Matrix.mul_assoc, hO, Matrix.one_mul]
    rw [← h1, hR, h0]
    simp [cayleyMatrix_zero]
  refine ⟨1, .one _, fun v => ?_⟩
  simp [e, screenSign_one]

/-- A shadow that fits, in terms of the matrix pose. -/
theorem fitsWithin_of_shadowFits {Ri Ro : Matrix (Fin 3) (Fin 3) ℝ} (hRi : Ri ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hRo : Ro ∈ specialOrthogonalGroup (Fin 3) ℝ) {o : EuclideanSpace ℝ (Fin 2)} (h : ShadowFits poly.v Ri o Ro) :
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

/-- The squares of the lengths of the vertices, times `1048576 ^ 2`. -/
def normSq : Fin 7 → ℝ := ![1099510202646, 1099510202646, 1099510202646, 500138330912, 500138330912, 500138330912, 793226516547]

theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = normSq i / 1048576 ^ 2 := by
  fin_cases i <;> simp [vertexQ, toR3, normSq, dotProduct, Fin.sum_univ_three] <;> norm_num

theorem classic_eq_vertex (i : Fin 7) : classic i = (1048576 : ℝ) • toR3 (vertexQ i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [classic, vertexQ, toR3] <;> norm_num

/-- A linear symmetry of the solid fixes the apex and permutes the three vertices next to it. -/
theorem symmetry_vertices {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (classic (up i) - classic 6) = classic (up (π i)) - classic 6 := by
  have hn : ∀ i : Fin 7, ∃ j : Fin 7, g.toEuclideanLin (classic i) = classic j ∧ normSq i = normSq j := by
    intro i
    obtain ⟨j, hj⟩ := hg.2 ⟨i, rfl⟩
    refine ⟨j, by rw [classic_eq_vertex, classic_eq_vertex, map_smul, ← hj], ?_⟩
    have h1 := dotProduct_mulVec_orthogonal hg.1 (toR3 (vertexQ i)).ofLp
    have h2 : g *ᵥ (toR3 (vertexQ i)).ofLp = (toR3 (vertexQ j)).ofLp := congrArg (·.ofLp) hj.symm
    rw [h2, norm_vertex, norm_vertex] at h1
    linarith
  have h6 : g.toEuclideanLin (classic 6) = classic 6 := by
    obtain ⟨j, h1, h2⟩ := hn 6
    rw [h1]
    fin_cases j <;> first | rfl | (norm_num [normSq] at h2)
  have h3 : ∀ i : Fin 3, ∃ j : Fin 3, g.toEuclideanLin (classic (up i)) = classic (up j) := by
    intro i
    obtain ⟨j, h1, h2⟩ := hn (up i)
    have hj : ∃ k : Fin 3, up k = j := by
      fin_cases j
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      all_goals (exfalso; fin_cases i <;> norm_num [normSq, up] at h2)
    obtain ⟨k, rfl⟩ := hj
    exact ⟨k, h1⟩
  choose f hf using h3
  have hinj : Function.Injective g.toEuclideanLin := by
    intro x y hxy
    have h : gᵀ * g = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hg.1
    have h2 := congrArg gᵀ.toEuclideanLin hxy
    have h3 : ∀ x : ℝ³, (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin x = x := fun x => by ext i; simp
    rwa [← tel_mul, ← tel_mul, h, h3, h3] at h2
  have he : Function.Injective fun k => classic (up k) := by
    intro i j hij
    have h1 := congrArg (·.ofLp i) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [classic, up] at h1)
  have hfi : Function.Injective f := fun i j hij => he (hinj (by simp only [hf, hij]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi), fun i => by rw [map_sub, hf, h6]; rfl⟩

/-- **Septopert Classic fits into itself only in the trivial poses** (`hfit` of `nopertsNearSeptopertClassic_of`), given the three facts. -/
theorem fits_trivial (hF : FarTablesValid) (hN : NearHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (classic i) ∈ convexHull ℝ (Set.range fun j => sh Ro (classic j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (classic (up i) - classic 6) = sh Ro (classic (up (π i)) - classic 6) := by
  intro Ri hRi Ro hRo o h
  have e : ∀ i, poly.v i = (1 / 1048576 : ℝ) • classic i := fun i => by
    rw [classic_eq_vertex, smul_smul]
    norm_num [poly]
  have hS : ShadowFits poly.v Ri ((1 / 1048576 : ℝ) • o) Ro := by
    intro i
    have h1 := Set.mem_image_of_mem ((1 / 1048576 : ℝ) • LinearMap.id : ℝ² →ₗ[ℝ] ℝ²) (h i)
    rw [LinearMap.image_convexHull, ← Set.range_comp] at h1
    convert h1 using 2
    · refine congrArg Set.range (funext fun j => ?_)
      change sh Ro _ = _
      rw [e, _root_.ArcCap.sh_smul_right]
      rfl
    · change _ + sh Ri _ = (1 / 1048576 : ℝ) • (o + sh Ri (classic i))
      rw [e, _root_.ArcCap.sh_smul_right, smul_add]
  obtain ⟨g, hg, hn⟩ := nearTrivial_zero hF hN hC (fitsWithin_of_shadowFits hRi hRo hS)
  have hE : Ri = screenSign g.det * Ro * g := by
    rw [← sub_eq_zero]
    refine Matrix.ext_of_mulVec_single fun j => ?_
    have h1 := hn (Pi.single j 1)
    rw [zero_mul] at h1
    rw [Matrix.zero_mulVec]
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  obtain ⟨π, hπ⟩ := symmetry_vertices hg
  refine ⟨π, fun i => ?_⟩
  rw [hE, Matrix.mul_assoc, ← hπ]
  refine (proj_diag _ _ _).trans ?_
  rw [tel_mul]
  rfl

end MinimalityExtra.ClassicNear
