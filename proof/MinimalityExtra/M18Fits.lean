module

public import MinimalityExtra.M18Near
public import SeptopertM18.ArcFit
public import SeptopertM18.CapFit
public import MinimalityExtra.OnlyLocalM18
public import MinimalityExtra.SeptopertM18Rigid

/-!
# The SeptopertM18 fits into itself only in the trivial poses

`fits_trivial`: If a shadow of the SeptopertM18 lies in a shadow of the SeptopertM18, even with contact, then the two poses differ by a symmetry:
the shadows of the three edges at the right-angled corner are the same, up to a permutation. The proof has three parts. The first and the third are
hypotheses, since compiled programs check their data:

* `FarTablesValid (1 / 200)`: every fit is equivalent to one whose relative rotation has a Cayley vector `w` with `|w| ≤ 1 / 200`;
* `M18Near.near_or_cap` (proved here in full): then `w = 0`, or the view lies in one of two regions;
* `ArcFitHolds`, `CapFitHolds`: `w = 0` in these regions.

`not_isRupert_near_m18_of_tables` uses this for the symmetric solids near the SeptopertM18.
-/

@[expose] public section

namespace MinimalityExtra.M18Near

open Noperts SeptopertM18 SeptopertM18.SolutionTree Noperts.Pipeline Matrix ThreefoldNear
open Robust (sh sh_eq)

/-- The vertices, as a set. -/
abbrev V7 : Set ℝ³ := Set.range fun i : Fin 7 => toR3 (vertexQ i)

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) {p : MatrixPose}
    (hfit : FitsWithin 0 p solid) : NearTrivial V7 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  push_cast at hw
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


theorem norm_vertex (i : Fin 7) : (toR3 (vertexQ i)).ofLp ⬝ᵥ (toR3 (vertexQ i)).ofLp = (![486, 486, 486, 307, 307, 307, 243] i : ℕ) / 1024 := by
  fin_cases i <;> simp [vertexQ, toR3, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- The edge directions at the corner. -/
theorem edges_eq (i : Fin 3) : edgesM18 i = (32 / 27 : ℝ) • (toR3 (vertexQ (up i)) - toR3 (vertexQ 6)) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [edgesM18, vertexQ, toR3, up] <;> norm_num

/-- A linear symmetry of the solid permutes the three edges at the corner. -/
theorem symmetry_edges {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : IsLinearSymmetry V7 g) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, g.toEuclideanLin (edgesM18 i) = edgesM18 (π i) := by
  obtain ⟨π, hπ⟩ := ThreefoldFits.symmetry_apex (by norm_num) norm_vertex (by decide) (by decide) (fun i j hij => by
    have h1 := congrArg (·.ofLp i) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [vertexQ, toR3, up] at h1)) hg
  exact ⟨π, fun i => by rw [edges_eq, edges_eq, map_smul, hπ]⟩

/-- **The SeptopertM18 fits into itself only in the trivial poses**, given valid far trees and the two statements about the regions of dangerous
views. The solid is here `cap (64 / 81) (22 / 81) edgesM18`, that is, the solid moved so that the corner is the origin, and scaled. -/
theorem fits_trivial (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ specialOrthogonalGroup (Fin 3) ℝ, ∀ o : ℝ²,
      (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)) := by
  intro Ri hRi Ro hRo o h
  let a : ℝ³ := !₂[-9 / 32, -9 / 32, -9 / 32]
  have e : ∀ i, poly.v (![6, 0, 1, 2, 3, 4, 5] i) = a + (27 / 32 : ℝ) • cap (64 / 81) (22 / 81) edgesM18 i := fun i =>
    (OnlyLocalM18.septopertM18Pulled_zero _).symm.trans (septopertM18_eq i)
  exact ThreefoldFits.fits_of_shadowFits (P := poly) (fun _ => symmetry_edges) (fun _ => nearTrivial_zero hF hA hC) hRi hRo
    (ThreefoldFits.shadowFits_of_affine Base.idx_surj e h)

/-- **Symmetric solids near the SeptopertM18 with angles of at least 90 degrees at the corner are Noperts**, given valid far trees and the two
statements about the regions of dangerous views. -/
theorem not_isRupert_near_m18_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x z g s : ℝ) (a : ℝ³) (p : Fin 3 → ℝ³), |x - 64 / 81| < ε → |z - 22 / 81| < ε → |g| < ε → g ≤ 0 → 0 < s →
      Sym g p → (∀ i, ‖p i - edgesM18 i‖ < ε) → ¬ IsRupert (Finset.univ.image fun i => a + s • cap x z p i) :=
  not_isRupert_near_m18 (fits_trivial hF hA hC) M18Rigid.rigidAt_m18

end MinimalityExtra.M18Near
