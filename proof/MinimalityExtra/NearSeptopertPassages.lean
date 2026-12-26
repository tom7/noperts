module

public import MinimalityExtra.NearSeptopertM18OfTables
public import MinimalityExtra.NearSeptopertOfTables
public import MinimalityExtra.NearSeptopertPassagesStatements

/-!
# The passages of the solids near the Septopert

The Septopert fits into its own shadows only in the trivial ways, also if contact is allowed. This follows from its three tables
(`M7Near.fits_trivial`). So all passages of all solids near the Septopert are close to its symmetries. Some of these solids are Rupert, for example those
in which the apex is pulled out. The same holds for the SeptopertM18.
-/

@[expose] public section


namespace MinimalityExtra

section Septopert

open Septopert Septopert.SolutionTree

/-- Every fit of the Septopert into its own shadow is a trivial pose, given the three tables. -/
theorem shadowFitsOnlyNearSymmetry_m7_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) {ε : ℝ} (hε : 0 < ε) :
    ShadowFitsOnlyNearSymmetry (septopertPulled 0) ε :=
  ThreefoldNear.shadowFitsOnlyNearSymmetry_of_cap (by norm_num) (by norm_num) le_rfl ThreefoldNear.sym_edgesM7 septopertPulled_eq
    (M7Near.fits_trivial (M7Near.farReduces_of_tables hF) hA hC) hε

theorem passagesOfPulledSeptopertShrink_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) :
    PassagesOfPulledSeptopertShrink :=
  fun ε hε => pulledSeptopertHasOnlyLocalPassages ε (shadowFitsOnlyNearSymmetry_m7_of_tables hF hA hC hε)

theorem passagesNearSeptopertAreLocal_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) :
    PassagesNearSeptopertAreLocal :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε (shadowFitsOnlyNearSymmetry_m7_of_tables hF hA hC hε)

end Septopert

section SeptopertM18

open SeptopertM18 SeptopertM18.SolutionTree

theorem passagesNearSeptopertM18AreLocal_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    PassagesNearSeptopertM18AreLocal :=
  fun ε hε => fitsNearSymmetryBoundNearbySolids 7 _ ε (ThreefoldNear.shadowFitsOnlyNearSymmetry_m18 (M18Near.fits_trivial hF hA hC) hε)

end SeptopertM18

end MinimalityExtra
