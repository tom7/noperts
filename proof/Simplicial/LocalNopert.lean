module

public import MinimalityExtra.Simplicial.Chain
public import MinimalityExtra.LevelLine
public import MinimalityExtra.QuadrilateralShadow
public import MinimalityExtra.SidePlanes

@[expose] public section

/-!
# What is known about a solid that is not locally Rupert

The three open statements (`Type30Rupert.lean`, `Type33Rupert.lean`, `Type34Nopert.lean`) are about solids that are not
locally Rupert. This file collects what we know about them, in the form in which the open statements use it:

* `HasLevelLine`: a view with a level line. A solid that is not locally Rupert has none;
* `DepthsAlternate`: the depths at the corners of a quadrilateral shadow;
* `IsLocalNopert`: not locally Rupert, with these two consequences;
* `HasNoSymmetry`;
* `OrientedFaces.capOpensInward`: the condition on the faces around a cap, in the labelling of the types.
-/

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra

namespace Simplicial

/-- **A view with a level line**: the hypotheses of `LevelLineIsLocallyRupert`. Look along `u`. The edge `rs` of the outline
is opposite to the corner `T`: No vertex is farther from the line `rs` on the screen. The part of the outline between
`T` and `s` is on one side of the depth of `T`, and the part between `T` and `r` is on the other side (`σ` says which
one is less deep).

All conditions are signs of determinants and inner products, one vertex `v` at a time, except the one on `m`. That one says that
`v` is strictly inside the shadow. By hand (not in Lean as a statement about `HasLevelLine`): If the shadow has one hill (the depths
around the outline have one peak and one valley), then this view or one close to it has a level line. -/
def HasLevelLine (V : Finset ℝ³) : Prop :=
  ∃ (u r s T : ℝ³) (σ : ℝ), r ∈ V ∧ s ∈ V ∧ T ∈ V ∧ 0 < MinimalityExtra.det3 (r - s) (T - s) u ∧
    -- no vertex is beyond the line `rs`, and other vertices over this line are behind it
    (∀ v ∈ V, 0 ≤ MinimalityExtra.det3 (r - s) (v - s) u ∧
      (MinimalityExtra.det3 (r - s) (v - s) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v + t • u = s + c • (r - s))) ∧
    -- no vertex is farther from it than `T`, and equally far ones are in front of the parallel line through `T`
    (∀ v ∈ V, MinimalityExtra.det3 (r - s) (v - T) u ≤ 0 ∧
      (MinimalityExtra.det3 (r - s) (v - T) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v - t • u = T + c • (r - s))) ∧
    -- each other vertex is inside the shadow, or beyond `sT` or `rT` with a depth on the correct side of that of `T`
    ∀ v ∈ V, v = T ∨ (∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∃ w ∈ V, ⟪m, v⟫ < ⟪m, w⟫) ∨
      (0 < MinimalityExtra.det3 (v - s) (T - s) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < MinimalityExtra.det3 (T - r) (v - r) u ∧ σ * ⟪u, v - T⟫ < 0)

theorem HasLevelLine.isLocallyRupert {V : Finset ℝ³} (h : HasLevelLine V) : IsLocallyRupert V := by
  obtain ⟨u, r, s, T, σ, hr, hs, hT, hdet, hlow, hhigh, hcl⟩ := h
  exact levelLineIsLocallyRupert V u r s T σ hr hs hT hdet hlow hhigh hcl

/-- What holds for the depths in every quadrilateral shadow `abcd` of a solid that is not locally
Rupert: the conclusions of `QuadrilateralShadowAlternates` and `QuadrilateralShadowWithTwoSides` for the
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

/-- A solid that is not locally Rupert, with two consequences that can be checked view by view. Both follow from the first
field (`isLocalNopert_iff`), so `IsLocalNopert V` says the same as `¬ IsLocallyRupert V`. -/
structure IsLocalNopert (V : Finset ℝ³) : Prop where
  /-- There are no passages close to the trivial position. -/
  notLocallyRupert : ¬ IsLocallyRupert V
  /-- No view has a level line. -/
  noLevelLine : ¬ HasLevelLine V
  /-- The depths alternate in every quadrilateral shadow. -/
  depths : DepthsAlternate V

theorem isLocalNopert_iff {V : Finset ℝ³} : IsLocalNopert V ↔ ¬ IsLocallyRupert V :=
  ⟨IsLocalNopert.notLocallyRupert, fun hN => ⟨hN, fun h => hN h.isLocallyRupert,
    fun a b c d u ha hb hc hd hi hx hV => quadrilateralShadowAlternates V a b c d u ha hb hc hd hi hx hV hN,
    fun a b c d u σ τ ha hb hc hd hi hx hV =>
      quadrilateralShadowWithTwoSides V a b c d u σ τ ha hb hc hd hi hx hV hN⟩⟩

/-- Every isometry that maps the points of `V` to points of `V` fixes them all. -/
def HasNoSymmetry (V : Finset ℝ³) : Prop :=
  ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ V, g v ∈ V) → ∀ v ∈ V, g v = v

/-- The triangles `fs` are among the faces of a type. -/
def AreFacesOf (k : Fin 5) (fs : List (Finset (Fin 7))) : Prop :=
  ∀ f ∈ fs, ∃ g ∈ faces k, f = {g.1, g.2.1, g.2.2}

instance (k : Fin 5) (fs : List (Finset (Fin 7))) : Decidable (AreFacesOf k fs) := by
  unfold AreFacesOf; infer_instance

theorem OrientedFaces.exists_isFaceOf {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x)
    {fs : List (Finset (Fin 7))} (hfs : AreFacesOf k fs) :
    ∀ f ∈ fs, ∃ φ, SidePlanes.IsFaceOf x f φ := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := hfs f hf
  obtain ⟨φ, hφ⟩ := h.exists_affine hg
  exact ⟨φ, fun i => by simpa only [mem_insert, mem_singleton] using hφ i⟩

theorem OrientedFaces.injective {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x) :
    Function.Injective x := by
  intro i j hij
  by_contra hne
  obtain ⟨g, hg, hi, hj⟩ := (by decide +kernel : ∀ k : Fin 5, ∀ i j : Fin 7, i ≠ j → ∃ g ∈ faces k,
    (i = g.1 ∨ i = g.2.1 ∨ i = g.2.2) ∧ ¬ (j = g.1 ∨ j = g.2.1 ∨ j = g.2.2)) k i j hne
  obtain ⟨φ, hφ⟩ := h.exists_affine hg
  have h2 := (hφ j).2 hj
  rw [← hij, (hφ i).1 hi] at h2
  exact lt_irrefl _ h2

/-- A solid in the normal form has the faces of its type. -/
theorem OrientedFaces.hasFaces {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x)
    {fs : List (Finset (Fin 7))} (hfs : AreFacesOf k fs) : HasFaces (univ.image x) fs :=
  ⟨x, h.injective, rfl, h.exists_isFaceOf hfs⟩

/-- **The caps of a solid that is not locally Rupert.** The vertex `a` has degree 3, with the neighbors `p`, `q`, `r`. If the
planes of the three faces behind the triangle `pqr` meet, they meet on the side of `a`. -/
theorem OrientedFaces.capOpensInward {k : Fin 5} {x : Fin 7 → ℝ³} (h : OrientedFaces k x)
    (hN : ¬ IsLocallyRupert (univ.image x)) (a p q r s₁ s₂ s₃ : Fin 7)
    (hd : [a, p, q, r, s₁, s₂, s₃].Nodup)
    (hfs : AreFacesOf k [{a, q, r}, {a, r, p}, {a, p, q}, {q, r, s₁}, {r, p, s₂}, {p, q, s₃}]) :
    CapOpensInward x a p q r s₁ s₂ s₃ := by
  have F := h.exists_isFaceOf hfs
  exact SidePlanes.capOpensInward hN a p q r s₁ s₂ s₃ hd (F _ (by simp)) (F _ (by simp)) (F _ (by simp))
    (F _ (by simp)) (F _ (by simp)) (F _ (by simp))

end Simplicial

end
