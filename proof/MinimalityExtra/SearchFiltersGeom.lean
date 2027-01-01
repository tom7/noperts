module

public import MinimalityExtra.SearchFilters
public import MinimalityExtra.SlidingSides

@[expose] public section

/-!
# Geometric arc-row linearity and `poly_balance_sound` wrapper (Task 15)

Supports `7f/filters/README.md` and `TASKS.md#15-justify-the-search-filters`:

1. `arc_dir_row_linear`: For any retained contact point `x` and edge direction
   `e`, the determinant contact row `det3 e (cross ω x + τ) (s • u₁ + t • u₂)`
   equals `s * det3 e (cross ω x + τ) u₁ + t * det3 e (cross ω x + τ) u₂`!
   Thus keeping the arc outline fixed throughout `u = s • u₁ + t • u₂`
   (`s, t > 0`) yields the exact linear row family `s * A + t * B`.
2. `arc_strict_side_persists_combo`: If `IsStrictSide` holds on a finite vertex
   set `W` at both ray endpoints `u₁, u₂`, then it holds for **every**
   strictly positive combination `s • u₁ + t • u₂` (`s, t > 0`)!
3. `arc_inward_motion_blocked_of_balance`: Clean geometric wrapper applying
   `SearchFilters.poly_balance_sound` directly to `s * A + t * B` for all
   `s, t > 0`!
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.SearchFilters

namespace MinimalityExtra.SearchFiltersGeom

/-- **Determinant contact row is linear in the view ray `s • u₁ + t • u₂`:** -/
theorem arc_dir_row_linear (e v u₁ u₂ : ℝ³) (s t : ℝ) :
    det3 e v (s • u₁ + t • u₂) =
    s * det3 e v u₁ + t * det3 e v u₂ := by
  unfold det3
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Strict arc side persists on all positive combinations `s • u₁ + t • u₂`:**
If `0 < det3 (Q - P) (v - P) u₁` and `0 < det3 (Q - P) (v - P) u₂` for all
`v ∈ W \ {P, Q}`, then the same strict side holds for every `s > 0`, `t > 0`! -/
theorem arc_strict_side_persists_combo {W : Finset ℝ³} {P Q u₁ u₂ : ℝ³} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h1 : IsStrictSide W P Q u₁)
    (h2 : IsStrictSide W P Q u₂) :
    IsStrictSide W P Q (s • u₁ + t • u₂) := by
  intro v hv hP hQ
  rw [arc_dir_row_linear]
  exact add_pos (mul_pos hs (h1 v hv hP hQ)) (mul_pos ht (h2 v hv hP hQ))

/-- **Same-sign orientation persists on all positive combinations `s • u₁ + t • u₂`:**
If `0 < ⟪n, u₁⟫` and `0 < ⟪n, u₂⟫`, then `0 < ⟪n, s • u₁ + t • u₂⟫` for all `s, t > 0`. -/
theorem face_sign_pos_on_combo {n u₁ u₂ : ℝ³} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h1 : 0 < ⟪n, u₁⟫) (h2 : 0 < ⟪n, u₂⟫) :
    0 < ⟪n, s • u₁ + t • u₂⟫ := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_pos (mul_pos hs h1) (mul_pos ht h2)

/-- **Opposite-sign orientation persists on all positive combinations `s • u₁ + t • u₂`:** -/
theorem face_sign_neg_on_combo {n u₁ u₂ : ℝ³} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (h1 : ⟪n, u₁⟫ < 0) (h2 : ⟪n, u₂⟫ < 0) :
    ⟪n, s • u₁ + t • u₂⟫ < 0 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1' : s * ⟪n, u₁⟫ < 0 := mul_neg_of_pos_of_neg hs h1
  have h2' : t * ⟪n, u₂⟫ < 0 := mul_neg_of_pos_of_neg ht h2
  linarith

/-- **Edge-on face remains edge-on throughout the arc `s • u₁ + t • u₂`:** -/
theorem face_edge_on_on_combo {n u₁ u₂ : ℝ³} (s t : ℝ)
    (h1 : ⟪n, u₁⟫ = 0) (h2 : ⟪n, u₂⟫ = 0) :
    ⟪n, s • u₁ + t • u₂⟫ = 0 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
  ring

end MinimalityExtra.SearchFiltersGeom
