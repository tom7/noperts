module

public import MinimalityExtra.M7Near
public import Septopert.ArcFit
public import Septopert.CapFit
public import Pipeline.SymmetryDistance
public import MinimalityExtra.SeptopertRigid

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

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarReduces (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) {p : MatrixPose}
    (hfit : FitsWithin 0 p solid) : NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := hF p hfit
  refine hback (ThreefoldFits.nearTrivial_of_eq_zero hR ?_)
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


theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = (![1179, 1179, 1179, 801, 801, 801, 507] i : ℕ) / 4096 := by
  fin_cases i <;> simp [vertexQ, toR3, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The edge directions at the corner. -/
theorem edges_eq (i : Fin 3) : edgesM18 i = (32 / 21 : ℝ) • (toR3 (vertexQ (up i)) - toR3 (vertexQ 6)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [edgesM18, vertexQ, toR3, up] <;> norm_num

/-- A linear symmetry of the solid permutes the three edges at the corner. -/
theorem symmetry_edges {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (edgesM18 i) = edgesM18 (π i) := by
  obtain ⟨π, hπ⟩ := ThreefoldFits.symmetry_apex (by norm_num) norm_vertex (by decide) (by decide) (fun i j hij => by
    have h1 := congrArg (·.ofLp i) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [vertexQ, toR3, up] at h1)) hg
  exact ⟨π, fun i => by rw [edges_eq, edges_eq, map_smul, hπ]⟩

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
  exact ThreefoldFits.fits_of_shadowFits (P := poly) (fun _ => symmetry_edges) (fun _ => nearTrivial_zero hF hA hC) hRi hRo
    (ThreefoldFits.shadowFits_of_affine Base.idx_surj e h)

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
