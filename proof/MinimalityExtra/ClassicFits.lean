module

public import MinimalityExtra.SeptopertClassicRigid
public import MinimalityExtra.ClassicNear
public import SeptopertClassic.FarTree
public import SeptopertClassic.CapFit
public import Pipeline.SymmetryDistance

/-!
# Septopert Classic fits into itself only in the trivial poses, given two checked tables

`fits_trivial`: if a shadow of Septopert Classic lies in a shadow of Septopert Classic, even with contact, then the two poses differ by a symmetry: the
shadows of the three edges at the apex are the same, up to a permutation. The two hypotheses are:

* `FarTablesValid` (checked by the program `checkSeptopertClassicFar`): every fit is equivalent to one with `|w| ≤ 1 / 700`, or to one with the view in the
  cap at the mirror normal and with `|w| ≤ 1 / 91`, where `w` is the Cayley vector of the relative rotation;
* `CapFitHolds` (checked by the program `checkSeptopertClassicCapFit`): in this cap no `w` with `0 < |w| ≤ 1 / 91` gives a fit.

The rest is proved in full: outside this cap no `w` with `0 < |w| ≤ 1 / 700` gives a fit (`near_holds`).

For the Septopert and the SeptopertM18 there is a third table, about an arc of dangerous views. Septopert Classic has no such arc.
-/

@[expose] public section

namespace MinimalityExtra.ClassicNear

open Noperts SeptopertClassic SeptopertClassic.SolutionTree Noperts.Pipeline Matrix ThreefoldNear
open Robust (sh sh_eq)

/-- The vertices, as a set. -/
abbrev V7 : Set ℝ³ := Set.range fun i : Fin 7 => toR3 (vertexQ i)

/-- A view that satisfies the two inequalities of the cap, in the chamber, lies in the cap. -/
theorem inCapView_of_le {q : MatrixPose} (hdom : InC3vViewDomain q.view) (h1 : 2 * |q.view 1| ≤ (capMu0 : ℝ) * (q.view 0 - q.view 2))
    (h2 : |q.view 0 + q.view 2| ≤ (capMu0 : ℝ) * (q.view 0 - q.view 2)) : InCapView q.view := by
  obtain ⟨d1, d2, d3⟩ := hdom
  refine ⟨lt_of_le_of_ne (by linarith) fun h => ThreefoldFits.view_ne q ?_, h1, h2⟩
  rw [← h, mul_zero] at h1 h2
  have a := abs_nonpos_iff.mp (by linarith : |q.view 1| ≤ 0)
  have b := abs_nonpos_iff.mp h2
  rw [show q.view 0 = 0 by linarith, a, show q.view 2 = 0 by linarith]
  rfl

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
theorem nearTrivial_zero (hF : FarTablesValid) (hC : CapFitHolds) {p : MatrixPose} (hfit : FitsWithin 0 p solid) :
    NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  refine hback (ThreefoldFits.nearTrivial_of_eq_zero hR ?_)
  rcases hw with ⟨⟨h1, h2⟩, hw⟩ | hw
  · exact eq_zero_of_cap hC hq (inCapView_of_le hdom h1 h2) hcell hR hw
  · rcases near_holds q hq hdom w hR hw with h | h
    · exact h
    · exact eq_zero_of_cap hC hq h hcell hR (hw.trans (by norm_num))


/-- The squares of the lengths of the vertices, times `1048576 ^ 2`. -/
def normSq : Fin 7 → ℕ := ![1099510202646, 1099510202646, 1099510202646, 500138330912, 500138330912, 500138330912, 793226516547]

theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = normSq i / 1048576 ^ 2 := by
  fin_cases i <;> simp [vertexQ, toR3, normSq, dotProduct, Fin.sum_univ_three] <;> norm_num

theorem classic_eq_vertex (i : Fin 7) : classic i = (1048576 : ℝ) • toR3 (vertexQ i) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [classic, vertexQ, toR3] <;> norm_num

/-- A linear symmetry of the solid fixes the apex and permutes the three vertices next to it. -/
theorem symmetry_vertices {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (classic (up i) - classic 6) = classic (up (π i)) - classic 6 := by
  obtain ⟨π, hπ⟩ := ThreefoldFits.symmetry_apex (by norm_num) norm_vertex (by decide) (by decide) (fun i j hij => by
    have h1 := congrArg (·.ofLp i) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [vertexQ, toR3, up] at h1)) hg
  refine ⟨π, fun i => ?_⟩
  simp only [classic_eq_vertex, ← smul_sub, map_smul, hπ]

/-- **Septopert Classic fits into itself only in the trivial poses** (`hfit` of `nopertsNearSeptopertClassic_of`), given the two tables. -/
theorem fits_trivial (hF : FarTablesValid) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (classic i) ∈ convexHull ℝ (Set.range fun j => sh Ro (classic j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (classic (up i) - classic 6) = sh Ro (classic (up (π i)) - classic 6) := by
  intro Ri hRi Ro hRo o h
  have e : ∀ i, poly.v (id i) = 0 + (1 / 1048576 : ℝ) • classic i := fun i => by
    rw [classic_eq_vertex, smul_smul]
    norm_num [poly]
  exact ThreefoldFits.fits_of_shadowFits (P := poly) (fun _ => symmetry_vertices) (fun _ => nearTrivial_zero hF hC) hRi hRo
    (ThreefoldFits.shadowFits_of_affine Function.surjective_id e h)

end MinimalityExtra.ClassicNear
