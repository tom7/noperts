module

public import CompactNopert231.Between
public import CompactNopert231.Cert

@[expose] public section

/-!
# Nopert #231

The two published solids are between the lists in `Solid.lean`, and the root boxes are covered (`Cert.lean`). So they are noperts.
-/

namespace CompactNopert231

open Noperts Noperts.Pipeline Nopert231

/-- **#231 is a nopert**, for each height of the second seed that a `C5Model` can have. -/
theorem isNopert {P : C5Model} (hP : SameSeeds P) : IsNopert P.verts :=
  isNopert_of_covered P (covered (between hP))

/-- The solid with the rational seeds, rotated exactly, is a nopert. -/
theorem isNopert_exactVerts : IsNopert exactVerts :=
  exactModel_verts ▸ isNopert (P := exactModel) (fun _ _ _ => rfl)

/-- The solid with planar quadrilaterals is a nopert. -/
theorem isNopert_ideal231 : IsNopert Ideal231.model.verts :=
  isNopert (fun s i h => by fin_cases i <;> simp_all [Ideal231.model, Ideal231.seed, Ideal231.sx])

end CompactNopert231

end

/-- info: 'CompactNopert231.isNopert_exactVerts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert_exactVerts

/-- info: 'CompactNopert231.isNopert_ideal231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert_ideal231
