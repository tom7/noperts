module

public import MinimalityExtra.M12Near
public import MinimalityExtra.NearbyPassages
public import MinimalityExtra.SeptopertM12Rigid
public import SeptopertM12.ArcFit
public import SeptopertM12.CapFit
public import SeptopertM12.FarTree

/-!
# The Noperts near the SeptopertM12, given its checked tables

The SeptopertM12 fits into itself only in the trivial poses, also if contact is allowed (`fits_trivial`). This depends on three tables, each checked
by a compiled program:

* `FarTablesValid`: `checkSeptopertM12Far`. Every fit is equivalent to one with `|w| ≤ 1 / 250`, or to one with the view in the cone of (2, 1, 0),
  (1, 1, 1), (1, 1, 0) and with `|w| ≤ 1 / 46`;
* `ArcFitHolds`: `checkSeptopertM12ArcFit`;
* `CapFitHolds`: `checkSeptopertM12CapFit`.

With them, `nopertsNearSeptopertM12_of_tables` says exactly which solids near the SeptopertM12 are Noperts, and `passagesNearSeptopertM12AreLocal_of_tables`
says that the solids near it have only passages near its symmetries. The other parts are proved here in full: that the solid is rigid to first order
(`M12Rigid`), and that the fits with a small `w` are trivial outside the regions of the last two tables (`M12Near`).
-/

@[expose] public section

namespace MinimalityExtra

open Noperts SeptopertM12 SeptopertM12.SolutionTree Noperts.Pipeline ThreefoldNear

namespace M12Near

/-- **Every fit of the solid is a trivial pose**, up to a symmetry of the solid. -/
theorem nearTrivial_zero (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    NearTrivial (Set.range poly.v) 0 p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  refine hback (ThreefoldFits.nearTrivial_of_eq_zero hR ?_)
  rcases hw with hw | ⟨hv, hw⟩
  · rcases near_or_cap hq hdom hR hw with h | h | h
    · exact h
    · refine hA q h w hR ?_ hq
      simp only [KCap.rdot]
      nlinarith
    · refine hC q h w hR ?_ (hcell.2 1) hq
      simp only [InCapCayley, capMu0]
      push_cast
      refine ⟨abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num), abs_le_of_sq_le_sq ?_ (by norm_num)⟩ <;>
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]
  · exact eq_zero_of_cone hq hv hR hw

theorem poly_eq (i : Fin 7) : poly.v i = (1 / 16 : ℝ) • m12 i := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [poly, m12, vertexQ, toR3] <;> norm_num

/-- **The SeptopertM12 fits into itself only in the trivial poses** (`hfit` of `nopertsNearSeptopertM12_of`), given the three tables. -/
theorem fits_trivial (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ²,
      (∀ i, o + Robust.sh Ri (cap (7 / 9) (5 / 18) edgesM18 i) ∈ convexHull ℝ (Set.range fun j => Robust.sh Ro (cap (7 / 9) (5 / 18) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, Robust.sh Ri (edgesM18 i) = Robust.sh Ro (edgesM18 (π i)) :=
  ThreefoldFits.fits_trivial base_m12 (by norm_num) poly_eq (nearTrivial_zero hF hA hC)

end M12Near

/-- **The Noperts near the SeptopertM12**, given the three checked tables. -/
theorem nopertsNearSeptopertM12_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) : NopertsNearSeptopertM12 :=
  nopertsNearSeptopertM12_of (M12Near.fits_trivial hF hA hC) M12Rigid.hrig_m12

/-- **All passages near the SeptopertM12 are local**: for every `ε > 0` there is a `δ > 0` such that for each set `K` closer to the SeptopertM12 than
`δ`, all fits of `K` into its own shadows are within `ε` of the trivial poses of the SeptopertM12. This is `PassagesNearSeptopertAreLocal` for the
SeptopertM12. -/
theorem passagesNearSeptopertM12AreLocal_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ K : Set ℝ³, AreWithin δ (convexHull ℝ (Set.range m12)) K →
      ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ o,
        FitsItself K Ri o Ro → IsNearSymmetryPose m12 ε Ri Ro :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε
    (shadowFitsOnlyNearSymmetry_of_cap (by norm_num) (by norm_num) le_rfl sym_edgesM18 m12_eq (M12Near.fits_trivial hF hA hC) hε)

end MinimalityExtra
