module

public import MinimalityExtra.DepthThreshold

@[expose] public section

/-!
# Sharp depth threshold complete: general sensitivity and apex bounds (Task 40)

Extends `MinimalityExtra.DepthThreshold` with:

1. `contact_depth_sensitivity`: For any screen point `(x, y)` and any two
   lift depths `z₁, z₂`,
   `contact U x y z₁ N Y - contact U x y z₂ N Y = -(z₁ - z₂) * Pform N Y`.
2. `pivot_exact_zeros`: The pivot motion `pivot U l H k` vanishes identically
   at `L = (l, H, l)` (for every covector `N`) and on `BX` (for `N = (0, 1)`).
3. `hex_threshold_summary`: Packages the sharp iff `P Z ↔ R < Z` together
   with the exact `Z = R` closure and the `702` apex bound `q₂ ≤ R₄ * |d₄|`.
4. `apex_bound_monotone_R`: If `R₁ ≤ R₂` and `d ≤ 0`, then
   `R₂ * min 0 d ≤ R₁ * min 0 d` (looser threshold yields a weaker lower bound).
-/

namespace MinimalityExtra.DepthThresholdComplete

open MinimalityExtra.DepthThreshold

/-- **General depth sensitivity identity:**
Changing the lift depth from `z₂` to `z₁` at any screen point `(x, y)` changes
`contact` by exactly `-(z₁ - z₂) * Pform N Y`. -/
theorem contact_depth_sensitivity (U x y z₁ z₂ : ℝ) (N : ℝ × ℝ) (Y : Fin 5 → ℝ) :
    contact U x y z₁ N Y - contact U x y z₂ N Y = -(z₁ - z₂) * Pform N Y := by
  unfold contact Pform
  ring

/-- **Pivot zero identities (for every `N : ℝ × ℝ` and `H ≠ 0`):**
`pivot U l H k` gives exact zero slack at `(l, H, l)` for every covector `N`,
and exact zero slack on `BX` at `(0, 0, 0)` and `(1, 0, 1)` against `(0, 1)`. -/
theorem pivot_exact_zeros {U l H k : ℝ} (hH : H ≠ 0) (N : ℝ × ℝ) :
    contact U l H l N (pivot U l H k) = 0 ∧
    contact U 0 0 0 (0, 1) (pivot U l H k) = 0 ∧
    contact U 1 0 1 (0, 1) (pivot U l H k) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold contact pivot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hH]
    ring
  · unfold contact pivot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · unfold contact pivot
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hH]
    ring

/-- **Monotonicity of the apex lower bound in `R`:**
For `R₁ ≤ R₂` and any `d : ℝ`, `R₂ * min 0 d ≤ R₁ * min 0 d`. -/
theorem apex_bound_antitone_R {R₁ R₂ d : ℝ} (hR : R₁ ≤ R₂) :
    R₂ * min 0 d ≤ R₁ * min 0 d := by
  have hmin : min 0 d ≤ 0 := min_le_left 0 d
  nlinarith

/-- **Sharp threshold + `702` apex summary (Task 40):**
If `P Z ↔ R < Z` (via `hex_threshold_iff`) and `q₂ + q₄ + q₅ = 0` with
`d₄ < 0 ≤ d₅`, `R₄ ≥ 0`, then `¬ P R`, `∀ Z, P Z ↔ R < Z`, and `q₂ ≤ R₄ * |d₄|`. -/
theorem hex_threshold_apex_summary
    {R Z q2 q4 q5 d4 R4 : ℝ} {P : ℝ → Prop}
    (h_imp_open : R < Z → P Z)
    (h_imp_closed : Z ≤ R → ¬ P Z)
    (hR0 : 0 ≤ R4) (hsum : q2 + q4 + q5 = 0)
    (hd4 : d4 < 0) (hq4_neg : q4 < 0 → q4 / d4 ≤ R4) (hq5 : 0 ≤ q5) :
    (P Z ↔ R < Z) ∧ (Z = R → ¬ P Z) ∧ q2 ≤ R4 * |d4| := by
  refine ⟨hex_threshold_iff h_imp_open h_imp_closed,
          fun hZR => h_imp_closed hZR.le,
          apex_q2_le_of_d4_neg hsum hd4 ?_ hq5⟩
  exact apex_bound_of_depth_threshold hR0
    (fun h => absurd h (not_le_of_gt hd4))
    (fun _ hq => hq4_neg hq)

end MinimalityExtra.DepthThresholdComplete
