module

public import MinimalityExtra.M7Fits
public import MinimalityExtra.M7NearCone
public import Septopert.FarTree

/-!
# The Noperts near the Septopert, given its checked tables

The theorem `NopertsNearSeptopert` depends on three tables, each checked by a compiled program:

* `FarTablesValid`: `checkSeptopertFar`. Every fit of the Septopert into itself, even with contact, is equivalent to one with `|w| ≤ 1 / 200`, or to one with
  the view in the cone of (2, 1, 0), (1, 1, 1), (1, 1, 0) and with `|w| ≤ 1 / 46`;
* `ArcFitHolds`: `checkSeptopertArcFit`;
* `CapFitHolds`: `checkSeptopertCapFit`.

The rest is proved here in full: that the solid is rigid to first order (`M7Rigid`), and that the fits with a small `w` are trivial outside the two regions of the
last two tables (`M7Near.near_or_cap`, `M7Near.eq_zero_of_cone`).
-/

@[expose] public section

namespace MinimalityExtra

open Noperts Septopert Septopert.SolutionTree

/-- **The far part**, from the tables and the near part in the cone with the larger radius: every fit is equivalent to one with `|w| ≤ 1 / 200`. -/
theorem M7Near.farReduces_of_tables (hF : FarTablesValid) : M7Near.FarReduces (1 / 200) := by
  intro p hfit
  obtain ⟨q, w, hq, hdom, hcell, hR, hw, hback⟩ := exists_reduced_fit hF 0 p hfit
  refine ⟨q, w, hq, hdom, hcell, hR, ?_, hback⟩
  rcases hw with hw | ⟨hv, hw⟩
  · exact hw
  · rw [M7Near.eq_zero_of_cone hq hv hR hw]
    norm_num

/-- **All solids near the Septopert that satisfy the conditions of `NopertsNearSeptopert` are Noperts**, given the three checked tables. -/
theorem nopertsNearSeptopert_of_tables (hF : FarTablesValid) (hA : ArcFitHolds) (hC : CapFitHolds) : NopertsNearSeptopert :=
  M7Near.nopertsNearSeptopert_of_reduction (M7Near.farReduces_of_tables hF) hA hC

end MinimalityExtra
