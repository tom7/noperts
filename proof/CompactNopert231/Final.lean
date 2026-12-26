module

public import CompactNopert231.Between
public import CompactNopert231.Cert
public import Nopert231.Ideal231

@[expose] public section

/-!
# Nopert #231

Every `C5Model` is between the lists in `Solid.lean`, and the root boxes are covered (`Cert.lean`). So it is a nopert. The two published solids, `exactVerts` and `Ideal231.model`,
are such models.
-/

namespace CompactNopert231

open Noperts Noperts.Pipeline Nopert231

/-- **Every `C5Model` is a nopert**: every solid with exact fivefold symmetry whose vertices are within `6 / 10 ^ 16` of the rational vertices of #231. -/
theorem isNopert (P : C5Model) : IsNopert P.verts :=
  isNopert_of_covered P (covered (between P))

/-- There are such solids. -/
theorem nonempty_c5Model : Nonempty C5Model := ⟨exactModel⟩

/-- The solid with the rational seeds, rotated exactly, is a nopert. -/
theorem isNopert_exactVerts : IsNopert exactVerts :=
  exactModel_verts ▸ isNopert exactModel

/-- The solid with planar quadrilaterals is a nopert. -/
theorem isNopert_ideal231 : IsNopert Ideal231.model.verts :=
  isNopert Ideal231.model

end CompactNopert231

end

/-- info: 'CompactNopert231.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert
