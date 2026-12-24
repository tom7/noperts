module

public import MinimalityExtra.Simplicial.Type30Hub
public import MinimalityExtra.SymmetricTricapped
public import MainTheorem
public import Rupert.Local

@[expose] public section

/-!
# Type 30 (degrees 3335556): every solid is Rupert (OPEN)

The solids of type 30 are combinatorially a tetrahedron `0123` with caps on three of its faces.
`isRupert_type30` is proved from `isRupert_type30_open`, which is stated here and not proved. It is
the case where the three dihedral angles at the edges `01`, `02`, `03` are larger than 90 degrees
and there is no symmetry.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra

namespace Simplicial

/-- A solid of type 30 is a tetrahedron with three capped faces. -/
theorem OrientedFaces.isTricappedTetrahedron {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x) :
    IsTricappedTetrahedron (univ.image x) := by
  refine ⟨x, fun i j hij => ?_, rfl, fun f hf => ?_⟩
  · by_contra hne
    obtain ⟨g, hg, hi, hj⟩ := (by decide +kernel : ∀ i j : Fin 7, i ≠ j → ∃ g ∈ faces 0,
      (i = g.1 ∨ i = g.2.1 ∨ i = g.2.2) ∧ ¬ (j = g.1 ∨ j = g.2.1 ∨ j = g.2.2)) i j hne
    obtain ⟨φ, hφ⟩ := h.exists_affine hg
    have h1 := (hφ i).1 hi
    have h2 := (hφ j).2 hj
    rw [← hij, h1] at h2
    exact lt_irrefl _ h2
  · obtain ⟨g, hg, hfg⟩ := (by decide +kernel : ∀ f ∈ ([{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5},
      {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}] : List (Finset (Fin 7))),
      ∃ g ∈ faces 0, ∀ i, i ∈ f ↔ i = g.1 ∨ i = g.2.1 ∨ i = g.2.2) f hf
    obtain ⟨φ, hφ⟩ := h.exists_affine hg
    exact ⟨φ, fun i => ⟨fun hi => (hφ i).1 ((hfg i).1 hi), fun hi => (hφ i).2 (mt (hfg i).2 hi)⟩⟩

/-- **Open**: a solid of type 30 is Rupert if the dihedral angles at the edges `01`, `02`, `03` are
larger than 90 degrees (the outer normals `m`, `m'` of the two faces at the edge have positive
inner product) and every isometry that preserves the vertices fixes them all.

The hypotheses can be satisfied together. For the points
`(0,2,31), (62,-1,-2), (-32,-52,-1), (-31,49,2), (10,-19,11), (-22,0,12), (11,18,12)`
the normal form holds, the three inner products of the cross-product normals are
932455, 1061952 and 746761, and the 21 distances are pairwise different, so there is no symmetry
(checked in integer arithmetic, not in Lean). -/
theorem isRupert_type30_open {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x)
    (hang : ∀ e a b : Fin 7, (e, a, b) ∈ ({(1, 4, 6), (2, 5, 4), (3, 6, 5)} : Finset (Fin 7 × Fin 7 × Fin 7)) →
      ∀ m m' : ℝ³, IsOuterNormal x {0, e, a} m → IsOuterNormal x {0, e, b} m' → 0 < ⟪m, m'⟫)
    (hsym : ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ univ.image x, g v ∈ univ.image x) →
      ∀ v ∈ univ.image x, g v = v) :
    IsRupert (univ.image x) := by
  /- OPEN.
  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage. The least favourable ones,
  with a 3-fold symmetry, have a small margin; the symmetric ones are excluded here by `hsym`.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

/-- Every solid of type 30 is Rupert (from the open case `isRupert_type30_open`). -/
theorem isRupert_type30 {x : Fin 7 → ℝ³} (h : OrientedFaces 0 x) :
    IsRupert (Finset.univ.image x) := by
  classical
  -- an angle of at most 90 degrees at the hub
  by_cases ha : ∃ e a b : Fin 7, (e, a, b) ∈ ({(1, 4, 6), (2, 5, 4), (3, 6, 5)} : Finset (Fin 7 × Fin 7 × Fin 7)) ∧
      ∃ m m' : ℝ³, IsOuterNormal x {0, e, a} m ∧ IsOuterNormal x {0, e, b} m' ∧ ⟪m, m'⟫ ≤ 0
  · obtain ⟨e, a, b, he, m, m', hm, hm', hang⟩ := ha
    exact (isLocallyRupert_type30 (Or.inl h) he hm hm' hang).isRupert
  -- a symmetry that moves a vertex
  by_cases hs : ∃ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ univ.image x, g v ∈ univ.image x) ∧ ∃ v ∈ univ.image x, g v ≠ v
  · obtain ⟨g, hg, hne⟩ := hs
    exact (symmetricTricappedTetrahedronIsLocallyRupert _ g h.isTricappedTetrahedron hg hne).isRupert
  refine isRupert_type30_open h (fun e a b he m m' hm hm' => ?_) (fun g hg v hv => ?_)
  · exact lt_of_not_ge fun hle => ha ⟨e, a, b, he, m, m', hm, hm', hle⟩
  · by_contra hne
    exact hs ⟨g, hg, v, hv, hne⟩

end Simplicial

end
