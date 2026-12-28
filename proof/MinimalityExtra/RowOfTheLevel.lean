module

public import MinimalityExtra.NineInequalities
public import MinimalityExtra.LinearMotion

@[expose] public section

/-!
# The inequality `NL` from the solid

`cm_large` and `xl_xl_rows` have the hypothesis `NL`. It is the condition of `isLocallyRupert_of_level`, two corners at one level.
-/

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewsAlongAHubFace Minimality.FourViews Minimality.OneCloseOuterFace

namespace Minimality.NineInequalities

/-- **`NL` from the solid.** The products are divided by `⟪m, w⟫`. -/
theorem nl_of {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e' f g : ℝ³} (hS : Solid x) (F : Frame x d b e' f g) (hN : ¬ IsLocallyRupert (univ.image x))
    (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h3 : Close d b) (ne : b 1 3 < d 1 ∨ 1 < d 2) :
    let N := ⟪x 2 - x 0, x 3 - x 0⟫
    let u := d 2 * (1 / b 2 1)
    let κ := b 2 3 / b 2 1
    (⟪x 3 - x 0, x 3 - x 0⟫ / N - ⟪x 1 - x 0, x 3 - x 0⟫ / N)
        * (κ + (1 - u) * (⟪x 2 - x 0, x 2 - x 0⟫ / N) - D d b 2 1 3 / b 2 1 * ⟪x 2 - x 0, x 6 - x 0⟫ / N)
      ≤ (⟪x 1 - x 0, x 3 - x 0⟫ / N - 1) * (⟪x 1 - x 0, x 2 - x 0⟫ / N - 1) := by
  intro N u κ
  have N0 : 0 < N := (prods hS F hN (ranked hS F hN h12 h23 h3 ne)).N0
  obtain ⟨y, R⟩ := rows_of hS F hN h12 h23 h3 ne
  have k := not_lt.1 fun h => hN (LinearMotion.isLocallyRupert_of_level hS F h12 h23 h3.le h3.lt_or h)
  have e := R.eMm
  have key : ∀ A B C E K M' M : ℝ, 0 < M → M' = A - u * B + K * M → (B - M) * (C - E) ≤ (C - M) * (A - M) →
      (C / M - E / M) * (K + (1 - u) * (B / M) - M' / M) ≤ (E / M - 1) * (A / M - 1) := by
    intro A B C E K M' M M0 h k
    have M1 := M0.ne'
    have e2 : M' / M = A / M - u * (B / M) + K := by rw [h]; field_simp
    have q := div_le_div_of_nonneg_right k (mul_pos M0 M0).le
    have q1 : (B - M) * (C - E) / (M * M) = (B / M - 1) * (C / M - E / M) := by field_simp
    have q2 : (C - M) * (A - M) / (M * M) = (C / M - 1) * (A / M - 1) := by field_simp
    rw [q1, q2] at q
    rw [e2]; linarith
  exact key _ _ _ _ κ _ N N0 e k

end Minimality.NineInequalities
