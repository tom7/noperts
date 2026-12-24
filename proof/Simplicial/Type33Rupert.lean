module

public import MinimalityExtra.Simplicial.Types
public import MinimalityExtra.Simplicial.Chain
public import MinimalityExtra.MirrorThree
public import MinimalityExtra.SymmetricTricapped
public import MainTheorem
public import Rupert.Local

@[expose] public section

/-!
# Type 33 (degrees 4444455): every solid is Rupert (OPEN)

The solids of type 33 are combinatorially a bipyramid over the pentagon `01234`, which need not be flat.
`isRupert_type33` is proved from `isRupert_type33_open`, which is stated here and not proved. It is the
case without a mirror symmetry through the two apexes.
-/

open scoped RealInnerProductSpace
open Finset

namespace Simplicial

/-- The labellings for a mirror that contains the apexes `5`, `6` and the corner `k` of the pentagon:
`5, 6, k` are fixed, `k + 2` goes to `k + 3` and `k + 1` to `k + 4` (numbers mod 5). -/
def mirrorLabels : Fin 5 → Fin 7 → Fin 7 :=
  ![![5, 6, 0, 2, 3, 1, 4], ![5, 6, 1, 3, 4, 2, 0], ![5, 6, 2, 4, 0, 3, 1], ![5, 6, 3, 0, 1, 4, 2],
    ![5, 6, 4, 1, 2, 0, 3]]

/-- The points of a solid of type 33 are in convex position. -/
theorem OrientedFaces.convexIndependent {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x) :
    ConvexIndependent ℝ x := by
  have face : ∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6},
      {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))), MinimalityExtra.SymmetricTricapped.Face x f := by
    intro f hf
    obtain ⟨g, hg, hfg⟩ := (by decide +kernel : ∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5},
      {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
      ∃ g ∈ faces 3, ∀ i, i ∈ f ↔ i = g.1 ∨ i = g.2.1 ∨ i = g.2.2) f hf
    obtain ⟨φ, hφ⟩ := h.exists_affine hg
    exact ⟨φ, fun i => ⟨fun hi => (hφ i).1 ((hfg i).1 hi), fun hi => (hφ i).2 (mt (hfg i).2 hi)⟩⟩
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨f₁, h₁, f₂, h₂, f₃, h₃, hin, hout⟩ := (by decide +kernel : ∀ i : Fin 7,
    ∃ f₁ ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6},
      {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
    ∃ f₂ ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6},
      {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
    ∃ f₃ ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6},
      {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
      (i ∈ f₁ ∧ i ∈ f₂ ∧ i ∈ f₃) ∧ ∀ j, j ≠ i → j ∉ f₁ ∨ j ∉ f₂ ∨ j ∉ f₃) i
  obtain ⟨φ, h0, hlt⟩ := MinimalityExtra.SymmetricTricapped.Face.vertex (face f₁ h₁) (face f₂ h₂)
    (face f₃ h₃) hin hout
  have sub : convexHull ℝ (x '' (s \ {i})) ⊆ φ ⁻¹' Set.Iio 0 := by
    refine convexHull_min ?_ ((convex_Iio 0).affine_preimage φ)
    rintro _ ⟨j, hj, rfl⟩
    exact hlt j (by simpa using hj.2)
  have := sub hi
  rw [Set.mem_preimage, h0] at this
  exact lt_irrefl (0 : ℝ) this

/-- **Open**: a solid of type 33 is Rupert if it has no mirror symmetry through the apexes `5`, `6`
and a corner `k` whose swapped corners `k + 1`, `k + 4` are joined through the interior.
(By hand: These two are not joined by an edge, so their midpoint is always inside. Then the last
hypothesis of `hmir` is automatic. This is not proved in Lean.)

The hypotheses can be satisfied together. For the points
`(5,-4,8), (6,-10,-12), (-3,-4,-2), (-7,-1,4), (11,12,12), (-12,-6,3), (13,2,-7)`
the normal form holds and the 21 distances are pairwise different, so there is no symmetry at all
(checked in integer arithmetic, not in Lean). -/
theorem isRupert_type33_open {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x)
    (hmir : ∀ (k : Fin 5) (n : ℝ³) (d : ℝ), let y := x ∘ mirrorLabels k
      ‖n‖ = 1 → ⟪n, y 0⟫ = d → ⟪n, y 1⟫ = d → ⟪n, y 2⟫ = d →
      y 4 = y 3 - (2 * (⟪n, y 3⟫ - d)) • n → y 6 = y 5 - (2 * (⟪n, y 5⟫ - d)) • n →
      midpoint ℝ (y 5) (y 6) ∉ interior (convexHull ℝ (Set.range y))) :
    IsRupert (univ.image x) := by
  /- OPEN.
  Also known: A SAT search over sign patterns, with the menu of views that settles most non-simplicial types,
  leaves patterns for which no view of the menu is free. No solid with such a pattern is known. In
  floating-point searches every solid found has a view with a first-order passage.

  Expected: the statement holds, but the menu needs further views or an argument of a new kind. -/
  sorry

/-- Every solid of type 33 is Rupert (from the open case `isRupert_type33_open`). -/
theorem isRupert_type33 {x : Fin 7 → ℝ³} (h : OrientedFaces 3 x) :
    IsRupert (Finset.univ.image x) := by
  classical
  by_cases hm : ∃ (k : Fin 5) (n : ℝ³) (d : ℝ), let y := x ∘ mirrorLabels k
      ‖n‖ = 1 ∧ ⟪n, y 0⟫ = d ∧ ⟪n, y 1⟫ = d ∧ ⟪n, y 2⟫ = d ∧
      y 4 = y 3 - (2 * (⟪n, y 3⟫ - d)) • n ∧ y 6 = y 5 - (2 * (⟪n, y 5⟫ - d)) • n ∧
      midpoint ℝ (y 5) (y 6) ∈ interior (convexHull ℝ (Set.range y))
  swap
  · exact isRupert_type33_open h fun k n d hn h0 h1 h2 h4 h6 hmid =>
      hm ⟨k, n, d, hn, h0, h1, h2, h4, h6, hmid⟩
  -- such a mirror symmetry
  obtain ⟨k, n, d, hn, h0, h1, h2, h4, h6, hmid⟩ := hm
  set y := x ∘ mirrorLabels k with hydef
  have hinj : Function.Injective (mirrorLabels k) :=
    (by decide +kernel : ∀ k, Function.Injective (mirrorLabels k)) k
  have hy : ConvexIndependent ℝ y := h.convexIndependent.comp_embedding ⟨_, hinj⟩
  have himg : univ.image y = univ.image x := by
    rw [hydef, ← image_image,
      image_univ_of_surjective (Finite.injective_iff_surjective.1 hinj)]
  have := (MinimalityExtra.mirrorWithThreeVerticesIsLocallyRupert y n d hy hn h0 h1 h2 h4 h6 hmid).isRupert
  rwa [himg] at this

end Simplicial

end
