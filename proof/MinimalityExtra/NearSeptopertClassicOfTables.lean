module

public import MinimalityExtra.ClassicFits

/-!
# The Noperts near Septopert Classic, given its checked tables

The theorem `NopertsNearSeptopertClassic` depends on two tables, each checked by a compiled program:

* `FarTablesValid`: `checkSeptopertClassicFar`. Every fit of Septopert Classic into itself, even with contact, is equivalent to one with `|w| ≤ 1 / 700`, or
  to one with the view in the cap at the mirror normal and with `|w| ≤ 1 / 91`;
* `CapFitHolds`: `checkSeptopertClassicCapFit`.

The rest is proved here in full: that the solid is rigid to first order (`ClassicRigid.hrig_classic`), and that the fits with a small `w` are trivial outside
the region of the last table (`ClassicNear.near_holds`).
-/

@[expose] public section

namespace MinimalityExtra

open SeptopertClassic SeptopertClassic.SolutionTree ThreefoldNear

/-- **Near Septopert Classic, the Noperts are exactly the solids with its symmetry**, given the two checked tables. -/
theorem nopertsNearSeptopertClassic_of_tables (hF : FarTablesValid) (hC : CapFitHolds) : NopertsNearSeptopertClassic :=
  nopertsNearSeptopertClassic_of_fits (ClassicNear.fits_trivial hF hC)

end MinimalityExtra
