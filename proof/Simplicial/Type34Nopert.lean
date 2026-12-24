module

public import Simplicial.Family
public import MainTheorem
public import MinimalityExtra.Simplicial.Apex34
public import Rupert.Local

@[expose] public section

/-!
# Type 34 (degrees 3444555): a nopert is in the Septopert family (OPEN)

The solids of type 34 are combinatorially an octahedron, with opposite pairs `03`, `14`, `25`, and
a cap `6` on the face `012`. The Septopert has this type. `inFamily_type34` is proved from
`inFamily_type34_open`, which is stated here and not proved. It has in addition the necessary
conditions on the depths in quadrilateral shadows.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra

namespace Simplicial

/-- What holds for the depths in every quadrilateral shadow `abcd` of a solid that is not locally
Rupert: the statements `QuadrilateralShadowAlternates` and `QuadrilateralShadowWithTwoSides` for the
vertex set `V`. -/
structure DepthsAlternate (V : Finset ℝ³) : Prop where
  /-- All other vertices project into the interior: the depths alternate strictly. -/
  strict : ∀ a b c d u : ℝ³, a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    AffineIndependent ℝ ![a, b, d, a + u] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, 0 ≤ t ∧ y - t • u ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      ∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) →
    max ⟪b, u⟫ ⟪d, u⟫ < min ⟪a, u⟫ ⟪c, u⟫
  /-- Other vertices may also project to the sides `ab`, `ad` from one side: the depths alternate
  weakly. -/
  twoSides : ∀ (a b c d u : ℝ³) (σ τ : ℝ), a ∈ V → b ∈ V → c ∈ V → d ∈ V →
    AffineIndependent ℝ ![a, b, d, a + u] →
    (∃ y ∈ openSegment ℝ a c, ∃ t : ℝ, y - t • u ∈ openSegment ℝ b d) →
    (∀ v ∈ V, v ≠ a → v ≠ b → v ≠ c → v ≠ d →
      (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {a, b, c, d})) ∨
      (∃ t : ℝ, 0 < σ * t ∧ v + t • u ∈ openSegment ℝ a b) ∨
      (∃ t : ℝ, 0 < τ * t ∧ v + t • u ∈ openSegment ℝ a d) ∨
      (∃ t : ℝ, 0 < σ * t ∧ 0 < τ * t ∧ v + t • u = a)) →
    max ⟪b, u⟫ ⟪d, u⟫ ≤ min ⟪a, u⟫ ⟪c, u⟫ ∨ max ⟪a, u⟫ ⟪c, u⟫ ≤ min ⟪b, u⟫ ⟪d, u⟫

theorem depthsAlternate_of_not_isLocallyRupert {V : Finset ℝ³} (hN : ¬ IsLocallyRupert V) :
    DepthsAlternate V where
  strict a b c d u ha hb hc hd hi hx hV :=
    quadrilateralShadowAlternates V a b c d u ha hb hc hd hi hx hV hN
  twoSides a b c d u σ τ ha hb hc hd hi hx hV :=
    quadrilateralShadowWithTwoSides V a b c d u σ τ ha hb hc hd hi hx hV hN

/-- **Open**: a solid of type 34 that is not Rupert is similar to a member of the Septopert
family.

`hd` and `hapex` follow from `hN` (see `inFamily_type34`), so they do not restrict the statement, and
they hold together with `h` and `hN` for every nopert of this type. The Septopert is one, given
`Septopert.CertificatesValid` (`Septopert.isNopert_intVerts`; labelling `sample 4`).

`hapex`: If the shadow along an edge `6k` of the cap is a quadrilateral with the corner opposite to `k`
in the octahedron, then `6` and this corner are at least as high as the two others. In particular the
edge `6k` makes no acute angle with the two other edges at `6`. -/
theorem inFamily_type34_open {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hN : ¬ IsRupert (univ.image x)) (hd : DepthsAlternate (univ.image x))
    (hapex : ∀ k : Fin 3, ApexShadowIsQuadrilateral x k → ∀ i, i ≠ k →
      ⟪(![x 0, x 1, x 2] : Fin 3 → ℝ³) i, (![x 0, x 1, x 2] : Fin 3 → ℝ³) k - x 6⟫ ≤
        min ⟪x 6, (![x 0, x 1, x 2] : Fin 3 → ℝ³) k - x 6⟫
          ⟪(![x 3, x 4, x 5] : Fin 3 → ℝ³) k, (![x 0, x 1, x 2] : Fin 3 → ℝ³) k - x 6⟫) :
    InFamily (univ.image x) := by
  /- OPEN, and the hardest of the three open types.
  The family does contain noperts, the Septopert among them, so no argument can show that every solid of
  this type is Rupert.

  Proved:
  * Near the Septopert the statement holds (`nearSeptopert`, from
    `MinimalityExtra.septopertIsLocallyUnique`). No size of the neighbourhood is given.

  Also known: There are solids of this type near the family for which a floating-point search finds no
  first-order passage at the identity but does find a passage elsewhere. So views near the identity are not
  enough, and passages near the other symmetries of the family have to be used.

  Expected, with less confidence than for types 30 and 33: the statement holds. Searches found no candidate
  for a nopert outside the family, but they are not exhaustive. A nopert outside the family would refute it. -/
  sorry

/-- A solid of type 34 that is not Rupert is similar to a member of the Septopert family (from the
open case `inFamily_type34_open`). -/
theorem inFamily_type34 {x : Fin 7 → ℝ³} (h : OrientedFaces 4 x)
    (hN : ¬ IsRupert (Finset.univ.image x)) : InFamily (Finset.univ.image x) :=
  have hL : ¬ IsLocallyRupert (univ.image x) := fun hl => hN hl.isRupert
  inFamily_type34_open h hN (depthsAlternate_of_not_isLocallyRupert hL)
    fun _ hS => depths_apex_type34 h hL hS

end Simplicial

end
