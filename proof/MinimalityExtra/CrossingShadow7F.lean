module

public import MinimalityExtra.CrossingShadowGeom

@[expose] public section

/-!
# Concrete 4, 5, 4, 4 crossing shadow bounds for types 701, 702, 703, 707 (Task 23)

Instantiates `MinimalityExtra.CrossingShadowGeom` with the exact face-incidence
bounds from `7f/comparison/REPORT.md#where-seven-faces-are-different`:

- Type 701 (faces `4, 0`, shared edge, `k ≤ 1`): at most **4** generators.
- Type 702 (any pair from `2, 4, 5`, shared edge, `k ≤ 2`): at most **5** generators.
- Type 703 (faces `2, 4`, disjoint, `k ≤ 0`): at most **4** generators.
- Type 707 (faces `3, 5`, disjoint, allowing the 4-face vertex, `k ≤ 0`): at most **4** generators.
-/

open scoped RealInnerProductSpace
open Finset Minimality MinimalityExtra.CrossingShadowGeom

namespace MinimalityExtra.CrossingShadow7F

/-- **Shared-edge bound ≤ 4 (type 701, faces `4, 0`, `k ≤ 1`):** -/
theorem bound_701_at_most_four
    (V F₁ F₂ : Finset ℝ³) (n₁ n₂ : ℝ³) (c₁ c₂ : ℝ)
    (hF₁V : F₁ ⊆ V) (hF₂V : F₂ ⊆ V)
    (hs₁ : ∀ x ∈ V, ⟪n₁, x⟫ ≤ c₁) (hs₂ : ∀ x ∈ V, ⟪n₂, x⟫ ≤ c₂)
    (hF₁ : ∀ x ∈ F₁, ⟪n₁, x⟫ = c₁) (hF₂ : ∀ x ∈ F₂, ⟪n₂, x⟫ = c₂)
    {c : ℝ³} (hc₁ : c ∈ F₁) (hc₂ : c ∈ F₂)
    (hk : (V \ (F₁ ∪ F₂)).card ≤ 1) :
    ∃ G : Finset ℝ³, G ⊆ V ∧ G.card ≤ 4 ∧
      convexHull ℝ (crossingScreen n₁ n₂ '' (G : Set ℝ³)) =
        convexHull ℝ (crossingScreen n₁ n₂ '' (V : Set ℝ³)) :=
  bound_at_most_four V F₁ F₂ n₁ n₂ c₁ c₂ hF₁V hF₂V hs₁ hs₂ hF₁ hF₂ hc₁ hc₂ hk

/-- **Shared-edge bound ≤ 5 (type 702, pairs from `2, 4, 5`, `k ≤ 2`):** -/
theorem bound_702_at_most_five
    (V F₁ F₂ : Finset ℝ³) (n₁ n₂ : ℝ³) (c₁ c₂ : ℝ)
    (hF₁V : F₁ ⊆ V) (hF₂V : F₂ ⊆ V)
    (hs₁ : ∀ x ∈ V, ⟪n₁, x⟫ ≤ c₁) (hs₂ : ∀ x ∈ V, ⟪n₂, x⟫ ≤ c₂)
    (hF₁ : ∀ x ∈ F₁, ⟪n₁, x⟫ = c₁) (hF₂ : ∀ x ∈ F₂, ⟪n₂, x⟫ = c₂)
    {c : ℝ³} (hc₁ : c ∈ F₁) (hc₂ : c ∈ F₂)
    (hk : (V \ (F₁ ∪ F₂)).card ≤ 2) :
    ∃ G : Finset ℝ³, G ⊆ V ∧ G.card ≤ 5 ∧
      convexHull ℝ (crossingScreen n₁ n₂ '' (G : Set ℝ³)) =
        convexHull ℝ (crossingScreen n₁ n₂ '' (V : Set ℝ³)) :=
  bound_at_most_five V F₁ F₂ n₁ n₂ c₁ c₂ hF₁V hF₂V hs₁ hs₂ hF₁ hF₂ hc₁ hc₂ hk

/-- **Disjoint-facets bound ≤ 4 (types 703 faces `2, 4` and 707 faces `3, 5`, `k = 0`):** -/
theorem bound_703_707_at_most_four
    (V F₁ F₂ : Finset ℝ³) (n₁ n₂ : ℝ³) (c₁ c₂ : ℝ)
    (hF₁V : F₁ ⊆ V) (hF₂V : F₂ ⊆ V)
    (hF₁ne : F₁.Nonempty) (hF₂ne : F₂.Nonempty)
    (hF₁ : ∀ x ∈ F₁, ⟪n₁, x⟫ = c₁) (hF₂ : ∀ x ∈ F₂, ⟪n₂, x⟫ = c₂)
    (hcov : V = F₁ ∪ F₂) :
    ∃ G : Finset ℝ³, G ⊆ V ∧ G.card ≤ 4 ∧
      convexHull ℝ (crossingScreen n₁ n₂ '' (G : Set ℝ³)) =
        convexHull ℝ (crossingScreen n₁ n₂ '' (V : Set ℝ³)) := by
  have hk : (V \ (F₁ ∪ F₂)).card = 0 := by rw [hcov, Finset.sdiff_self, Finset.card_empty]
  exact bound_at_most_four_disjoint V F₁ F₂ n₁ n₂ c₁ c₂ hF₁V hF₂V hF₁ne hF₂ne hF₁ hF₂ hk

end MinimalityExtra.CrossingShadow7F
