module

public import MinimalityExtra.ParallelTrianglesRows

/-!
# Two parallel triangles and a tip: the chord test

- `SlideCloses s`: the statement that the solid is Rupert if the smallest of the `hᵢ - m` is at most `s` (two sides of the copy slide along two sides of the solid);
- `ChordTest`, `isRupert_of_chordTest`: the passage along the chord from `a` to `b`, as a condition on eight real numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.ParallelTriangles

variable {a b c : ℝ³} {h₀ h₁ h₂ m t s : ℝ}

/-- The test of `isRupert_of_long_chord`: the chord from `a` to `b`. -/
def ChordTest (h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ) : Prop :=
  ∃ U d L : ℝ, U = (W₀ + W₁) / 4 ∧ 4 * (U * d) = W₁ - W₀ ∧
    L * ((h₀ - h₁) * (W₂ + U * (1 - d ^ 2)) - (h₀ + h₁ + h₂ - m - 1) * d * W₂) = (h₀ + h₁ + h₂ - m - 1) * ((h₀ - h₁) * W₂ - (h₀ + h₁ + h₂ - m - 1) * d * (W₂ - t)) ∧
    h₀ - h₁ < L ∧ L < h₀ + h₁ - 2 * m

/-- The smallest `hᵢ - m` is at most `s`: the solid is Rupert. -/
def SlideCloses (s : ℝ) : Prop :=
  ∀ (a b c : ℝ³) (h₀ h₁ h₂ m t : ℝ), det3 a b c ≠ 0 → ⟪a, b⟫ = -t → ⟪b, c⟫ = -t → ⟪a, c⟫ = -t → Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t) →
    h₁ ≤ h₂ → h₂ ≤ h₀ → h₁ - m ≤ s → IsRupert (solid a b c h₀ h₁ h₂ m)

theorem isRupert_of_chordTest (hdet : det3 a b c ≠ 0) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (H : Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) (h : h₁ < h₀)
    (hT : ChordTest h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t)) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨U, d, L, hU, hd, hL, hL1, hL2⟩ := hT
  refine isRupert_of_long_chord (U := U) (d := d) (L := L) hdet hab hbc hac H.hm H.l2 H.u0 h.le (by rw [hU]; ring) (by rw [hd]; ring) (fun h0 => ?_) ?_ hL1 hL2
  · have := H.r012.o' (by linarith only [hd, h0])
    linarith
  · linear_combination hL

end MinimalityExtra.ParallelTriangles

end
