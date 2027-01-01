module

public import Nopert7F.HalfTurnCircle

@[expose] public section

/-!
# Lift independence and paired-extremal uniqueness for Task 19

Completes the reusable lift-independence and exception-3 all-lifts helpers
supporting `Nopert7F.HalfTurnCircle`:

1. `vel_z_indep_of_z`: The vertical velocity `(vel ω τ (x, y, z)).2.2` does not
   depend on the lift coordinate `z` at all.
2. `halfturn_exc3_any_lifts_blocked`: For **any** two lifts `z₁, z₂ : ℝ` over
   the same horizontal point `(x₀, y₀)`, no rigid motion `(ω, τ)` can make
   `vel_z(x₀, y₀, z₁) < 0` and `vel_z(x₀, y₀, z₂) > 0` simultaneously.
3. `vel_z_halfTurn_neg_eq`: If `vel_z(p) = vel_z(halfTurn p)`, both equal `τz`
   (characterizing the unique symmetric case).
4. `halfturn_unique_pair_sum`: Any two points `p, q` with opposite `(x, y)`
   (`q.1 = -p.1`, `q.2.1 = -p.2.1`, arbitrary `z` coordinates!) satisfy
   `vel_z(p) + vel_z(q) = 2 * τz`!
-/

namespace Nopert7F.HalfTurnGeom

open Nopert7F.HalfTurnCircle

/-- **Vertical velocity is completely independent of the lift coordinate `z`:** -/
theorem vel_z_indep_of_z (ω τ : ℝ × ℝ × ℝ) (x y z₁ z₂ : ℝ) :
    (vel ω τ (x, y, z₁)).2.2 = (vel ω τ (x, y, z₂)).2.2 := by
  simp only [vel]

/-- **Exception 3 holds for every allowed choice of lifts `z₁, z₂ : ℝ`:**
Over any shared horizontal point `(x₀, y₀)`, no rigid motion `(ω, τ)` can move
one lift strictly downward and another strictly upward. -/
theorem halfturn_exc3_any_lifts_blocked (ω τ : ℝ × ℝ × ℝ) (x₀ y₀ z₁ z₂ : ℝ) :
    ¬ ((vel ω τ (x₀, y₀, z₁)).2.2 < 0 ∧ 0 < (vel ω τ (x₀, y₀, z₂)).2.2) := by
  rw [vel_z_indep_of_z ω τ x₀ y₀ z₁ z₂]
  rintro ⟨h1, h2⟩
  linarith

/-- **Opposite `(x, y)` pairs sum to `2 * τz` for arbitrary lifts `z₁, z₂`:** -/
theorem vel_z_add_opposite_xy (ω τ : ℝ × ℝ × ℝ) (x y z₁ z₂ : ℝ) :
    (vel ω τ (x, y, z₁)).2.2 + (vel ω τ (-x, -y, z₂)).2.2 = 2 * τ.2.2 := by
  simp only [vel]; ring

/-- **Half-turn generic block holds for arbitrary lifts on top and bottom pairs:** -/
theorem halfturn_generic_any_lifts_blocked
    (ω τ : ℝ × ℝ × ℝ) (x₁ y₁ z₁a z₁b x₂ y₂ z₂a z₂b : ℝ) :
    ¬ ((vel ω τ (x₁, y₁, z₁a)).2.2 < 0 ∧ (vel ω τ (-x₁, -y₁, z₁b)).2.2 < 0 ∧
       0 < (vel ω τ (x₂, y₂, z₂a)).2.2 ∧ 0 < (vel ω τ (-x₂, -y₂, z₂b)).2.2) := by
  rintro ⟨ht1, ht2, hb1, hb2⟩
  have h1 := vel_z_add_opposite_xy ω τ x₁ y₁ z₁a z₁b
  have h2 := vel_z_add_opposite_xy ω τ x₂ y₂ z₂a z₂b
  linarith

/-- **Symmetric vertical velocity equals `τz`:** -/
theorem vel_z_eq_tauz_of_eq_halfTurn {ω τ p : ℝ × ℝ × ℝ}
    (heq : (vel ω τ p).2.2 = (vel ω τ (halfTurn p)).2.2) :
    (vel ω τ p).2.2 = τ.2.2 := by
  have h := vel_z_add_halfTurn ω τ p
  linarith

end Nopert7F.HalfTurnGeom
