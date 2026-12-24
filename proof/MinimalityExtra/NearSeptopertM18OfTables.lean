module

public import MinimalityExtra.M18Fits
public import MinimalityExtra.NearSeptopertM18

/-!
# The Noperts near the SeptopertM18, given its checked tables

The theorems of `NearSeptopertM18.lean` with the facts about the SeptopertM18 filled in. That it is rigid to first order
(`M18Rigid.rigidAt_m18`) is proved here in full. That it fits into its own shadow only in the trivial ways (`M18Near.fits_trivial`) depends
on three tables, each checked by a compiled program:

* `FarTablesValid (1 / 200)`: `checkSeptopertM18Far`;
* `ArcFitHolds`: `checkSeptopertM18ArcFit SeptopertM18/data/arc-strict.cert`;
* `CapFitHolds`: `checkSeptopertM18CapFit SeptopertM18/data/mirror-strict.cert`.
-/

@[expose] public section

namespace MinimalityExtra

open SeptopertM18 SeptopertM18.SolutionTree

theorem nopertsNearSeptopertM18_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    NopertsNearSeptopertM18 :=
  nopertsNearSeptopertM18 (M18Near.fits_trivial hF hA hC) M18Rigid.rigidAt_m18

theorem septopertM18FamilyOfNoperts_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    SeptopertM18FamilyOfNoperts :=
  septopertM18FamilyOfNoperts (M18Near.fits_trivial hF hA hC) M18Rigid.rigidAt_m18

theorem passagesOfPulledSeptopertM18Shrink_of_tables (hF : FarTablesValid (1 / 200)) (hA : ArcFitHolds) (hC : CapFitHolds) :
    PassagesOfPulledSeptopertM18Shrink :=
  passagesOfPulledSeptopertM18Shrink (M18Near.fits_trivial hF hA hC)

end MinimalityExtra
