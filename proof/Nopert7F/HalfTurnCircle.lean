module

public import Mathlib

@[expose] public section

/-!
# Type 703 half-turn circle blocking lemmas (Task 19)

Formalizes the exact algebraic blocking proofs from `7f/SPECIAL.md` §1 for the
half-turn symmetric subfamily (`H(x, y, z) = (-x, -y, z)`):

1. `halfturn_generic_blocked`: At any horizontal view where the top and bottom
   supports have half-turn-paired endpoints, strict inward vertical velocities
   force both `2 * τz < 0` and `2 * τz > 0`, contradiction.
2. `halfturn_exc1_bottom_bridge_blocked`: Under `c * d * (z₂ - r) = (1 + c²) * a * z₂`,
   the endpoint `p = (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)` has depth
   `x + c * y = 0`; its horizontal screen velocity `v_y - c * v_x` equals that
   of its half-turn mate, so the two inward edge-normal inequalities force
   `τz > 0`, contradicting the top support (`τz < 0`).
3. `halfturn_exc2_top_edge_blocked`: Under `(1 + g²) * a * z₁ + g * E₁ = 0`,
   the endpoint `p = (a * z₁, g * a * z₁ + E₁, z₁)` has depth `x + g * y = 0`;
   its horizontal screen velocity `v_y - g * v_x` equals that of its half-turn
   mate, so they cannot simultaneously satisfy `v_s(p) < 0` and `v_s(p') > 0`.
4. `halfturn_exc3_pentagon_blocked`: Under `E₁ ≤ (c - g) * a * r` (with
   `a * r > 0`), any lifted top chord `y_t(x)` with `|y_t(x) - g * x| ≤ E₁`
   meets the bottom chord `y = c * x` at some `x₀ ∈ [-a*r, a*r]`. Since `v_z`
   is independent of `z`, the two lifts cannot move strictly upward and
   strictly downward simultaneously.
-/

namespace Nopert7F.HalfTurnCircle

/-- Infinitesimal rigid-motion velocity `ω × p + τ` on `ℝ × ℝ × ℝ`. -/
def vel (ω τ p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (ω.2.1 * p.2.2 - ω.2.2 * p.2.1 + τ.1,
   ω.2.2 * p.1 - ω.1 * p.2.2 + τ.2.1,
   ω.1 * p.2.1 - ω.2.1 * p.1 + τ.2.2)

/-- Half-turn about the `z`-axis. -/
def halfTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-p.1, -p.2.1, p.2.2)

/-- Sum of vertical velocities at a point and its half-turn mate equals `2 * τz`. -/
theorem vel_z_add_halfTurn (ω τ p : ℝ × ℝ × ℝ) :
    (vel ω τ p).2.2 + (vel ω τ (halfTurn p)).2.2 = 2 * τ.2.2 := by
  simp only [vel, halfTurn]; ring

/-- Key horizontal velocity difference identity for a half-turn pair:
`(v_y - k * v_x)(p) - (v_y - k * v_x)(H p) = 2 * ωz * (x + k * y)`. -/
theorem vel_s_sub_halfTurn (ω τ p : ℝ × ℝ × ℝ) (k : ℝ) :
    ((vel ω τ p).2.1 - k * (vel ω τ p).1) -
      ((vel ω τ (halfTurn p)).2.1 - k * (vel ω τ (halfTurn p)).1) =
    2 * ω.2.2 * (p.1 + k * p.2.1) := by
  simp only [vel, halfTurn]; ring

/-- **Generic horizontal view (`SPECIAL.md` §1):** a half-turn pair on the top
support (`v_z < 0`) and a half-turn pair on the bottom support (`v_z > 0`) are
mutually incompatible. -/
theorem halfturn_generic_blocked (ω τ pTop pBot : ℝ × ℝ × ℝ) :
    ¬ ((vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0 ∧
       0 < (vel ω τ pBot).2.2 ∧ 0 < (vel ω τ (halfTurn pBot)).2.2) := by
  rintro ⟨ht1, ht2, hb1, hb2⟩
  have h1 := vel_z_add_halfTurn ω τ pTop
  have h2 := vel_z_add_halfTurn ω τ pBot
  linarith

/-- **Exception 1 — along the bottom bridge (`SPECIAL.md` §1):**
under `d > 0` and `c * d * (z₂ - r) = (1 + c²) * a * z₂`, the endpoint
`p = (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)` satisfies `x + c * y = 0`.
Its horizontal velocity `v_y - c * v_x` equals that of `halfTurn p`, so the
two inward edge-normal inequalities `(-1, d) · (v_s, v_z) > 0` and
`(1, d) · (v_s', v_z') > 0` imply `τz > 0`, contradicting `v_z < 0` on a
top half-turn pair. -/
theorem halfturn_exc1_bottom_bridge_blocked {ω τ pTop : ℝ × ℝ × ℝ} {a c d r z₂ : ℝ}
    (hd : 0 < d) (heq : c * d * (z₂ - r) = (1 + c ^ 2) * a * z₂) :
    let p : ℝ × ℝ × ℝ := (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)
    let vs := (vel ω τ p).2.1 - c * (vel ω τ p).1
    let vs' := (vel ω τ (halfTurn p)).2.1 - c * (vel ω τ (halfTurn p)).1
    let vz := (vel ω τ p).2.2
    let vz' := (vel ω τ (halfTurn p)).2.2
    ¬ (0 < -vs + d * vz ∧ 0 < vs' + d * vz' ∧
       (vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0) := by
  dsimp only
  rintro ⟨h1, h2, ht1, ht2⟩
  have hdepth : (-a * z₂) + c * (-c * a * z₂ + d * (z₂ - r)) = 0 := by linarith
  have hdiff := vel_s_sub_halfTurn ω τ (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂) c
  rw [hdepth, mul_zero] at hdiff
  have htop := vel_z_add_halfTurn ω τ pTop
  have hbot := vel_z_add_halfTurn ω τ (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)
  have hpos : 0 < d * (2 * τ.2.2) := by
    rw [← hbot]
    linarith
  have hneg : 2 * τ.2.2 < 0 := by linarith
  nlinarith

/-- **Exception 2 — along the sloping top edge (`SPECIAL.md` §1):**
under `(1 + g²) * a * z₁ + g * E₁ = 0`, the endpoint
`p = (a * z₁, g * a * z₁ + E₁, z₁)` has depth `x + g * y = 0`. Its horizontal
screen velocity `v_y - g * v_x` equals that of `halfTurn p`, so the two
extremes cannot simultaneously move strictly inward (`v_s < 0` and `v_s' > 0`). -/
theorem halfturn_exc2_top_edge_blocked {ω τ : ℝ × ℝ × ℝ} {a g z₁ E₁ : ℝ}
    (heq : (1 + g ^ 2) * a * z₁ + g * E₁ = 0) :
    let p : ℝ × ℝ × ℝ := (a * z₁, g * a * z₁ + E₁, z₁)
    let vs := (vel ω τ p).2.1 - g * (vel ω τ p).1
    let vs' := (vel ω τ (halfTurn p)).2.1 - g * (vel ω τ (halfTurn p)).1
    ¬ (vs < 0 ∧ 0 < vs') := by
  dsimp only
  rintro ⟨h1, h2⟩
  have hdepth : a * z₁ + g * (g * a * z₁ + E₁) = 0 := by linarith
  have hdiff := vel_s_sub_halfTurn ω τ (a * z₁, g * a * z₁ + E₁, z₁) g
  rw [hdepth, mul_zero] at hdiff
  linarith

/-- **Exception 3 — along the intersection of the pentagon planes (`SPECIAL.md` §1):**
if `E₁ ≤ (c - g) * a * r` and `a * r > 0`, then any affine top chord
`y_t(x) = g * x + m * x + q` with `|y_t(x) - g * x| ≤ E₁` for `x = ±a * r`
crosses the bottom chord `y = c * x` at some `x₀ ∈ [-a * r, a * r]`. Since
`v_z` is independent of `z`, no rigid motion moves the bottom point strictly up
and the top point strictly down at `x₀`. -/
theorem halfturn_exc3_pentagon_blocked {ω τ : ℝ × ℝ × ℝ} {a c g r E₁ zTop zBot m q : ℝ}
    (har : 0 < a * r) (hE : E₁ ≤ (c - g) * a * r)
    (hl : |m * (-a * r) + q| ≤ E₁)
    (hr : |m * (a * r) + q| ≤ E₁) :
    ¬ (∀ x : ℝ, -a * r ≤ x → x ≤ a * r →
        0 < (vel ω τ (x, c * x, zBot)).2.2 ∧
        (vel ω τ (x, (g + m) * x + q, zTop)).2.2 < 0) := by
  intro hall
  set f := fun x : ℝ => (g + m) * x + q - c * x
  have hf_left : 0 ≤ f (-a * r) := by have := (abs_le.mp hl).1; dsimp only [f]; linarith
  have hf_right : f (a * r) ≤ 0 := by have := (abs_le.mp hr).2; dsimp only [f]; linarith
  have hcont : ContinuousOn f (Set.Icc (-a * r) (a * r)) :=
    (by fun_prop : Continuous f).continuousOn
  obtain ⟨x₀, ⟨h1, h2⟩, hx₀⟩ :=
    intermediate_value_Icc' (by linarith : -a * r ≤ a * r) hcont ⟨hf_right, hf_left⟩
  have heq : (g + m) * x₀ + q = c * x₀ := by dsimp only [f] at hx₀; linarith
  obtain ⟨hb, ht⟩ := hall x₀ h1 h2
  rw [heq] at ht
  simp only [vel] at hb ht
  linarith

/-- **IVT crossing existence for Exception 3:** under `E₁ ≤ (c - g) * a * r`
with `a * r > 0`, any affine top chord `y_t(x) = (g + m) * x + q` satisfying
`|m * x + q| ≤ E₁` at `x = ±a * r` intersects the bottom chord `y = c * x` at
some `x₀ ∈ [-a * r, a * r]`. -/
theorem exists_chord_crossing {a c g r E₁ m q : ℝ}
    (har : 0 < a * r) (hE : E₁ ≤ (c - g) * a * r)
    (hl : |m * (-a * r) + q| ≤ E₁)
    (hr : |m * (a * r) + q| ≤ E₁) :
    ∃ x₀ : ℝ, -a * r ≤ x₀ ∧ x₀ ≤ a * r ∧ (g + m) * x₀ + q = c * x₀ := by
  set f := fun x : ℝ => (g + m) * x + q - c * x
  have hf_left : 0 ≤ f (-a * r) := by
    have := (abs_le.mp hl).1
    dsimp only [f]; linarith
  have hf_right : f (a * r) ≤ 0 := by
    have := (abs_le.mp hr).2
    dsimp only [f]; linarith
  have hcont : ContinuousOn f (Set.Icc (-a * r) (a * r)) :=
    (by fun_prop : Continuous f).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (f (a * r)) (f (-a * r)) := ⟨hf_right, hf_left⟩
  obtain ⟨x₀, ⟨h1, h2⟩, hx₀⟩ :=
    intermediate_value_Icc' (by linarith : -a * r ≤ a * r) hcont hmem
  exact ⟨x₀, h1, h2, by dsimp only [f] at hx₀; linarith⟩

/-- **Combined horizontal-circle blocking theorem (Task 19):**
Given a rigid motion `(ω, τ)` at any horizontal view `θ`, if the view falls
into one of the four contact regimes of `SPECIAL.md` §1 (generic paired top/bottom
supports, bottom-bridge exception 1, top-edge exception 2, or pentagon-chord
exception 3), the strict inward inequalities are unsatisfiable. -/
theorem halfturn_circle_blocked (ω τ : ℝ × ℝ × ℝ)
    (hregime :
      (∃ pTop pBot : ℝ × ℝ × ℝ,
        (vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0 ∧
        0 < (vel ω τ pBot).2.2 ∧ 0 < (vel ω τ (halfTurn pBot)).2.2) ∨
      (∃ (pTop : ℝ × ℝ × ℝ) (a c d r z₂ : ℝ),
        0 < d ∧ c * d * (z₂ - r) = (1 + c ^ 2) * a * z₂ ∧
        let p : ℝ × ℝ × ℝ := (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)
        let vs := (vel ω τ p).2.1 - c * (vel ω τ p).1
        let vs' := (vel ω τ (halfTurn p)).2.1 - c * (vel ω τ (halfTurn p)).1
        0 < -vs + d * (vel ω τ p).2.2 ∧ 0 < vs' + d * (vel ω τ (halfTurn p)).2.2 ∧
        (vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0) ∨
      (∃ (a g z₁ E₁ : ℝ),
        (1 + g ^ 2) * a * z₁ + g * E₁ = 0 ∧
        let p : ℝ × ℝ × ℝ := (a * z₁, g * a * z₁ + E₁, z₁)
        (vel ω τ p).2.1 - g * (vel ω τ p).1 < 0 ∧
        0 < (vel ω τ (halfTurn p)).2.1 - g * (vel ω τ (halfTurn p)).1) ∨
      (∃ (a c g r E₁ zTop zBot m q : ℝ),
        0 < a * r ∧ E₁ ≤ (c - g) * a * r ∧
        |m * (-a * r) + q| ≤ E₁ ∧ |m * (a * r) + q| ≤ E₁ ∧
        ∀ x : ℝ, -a * r ≤ x → x ≤ a * r →
          0 < (vel ω τ (x, c * x, zBot)).2.2 ∧
          (vel ω τ (x, (g + m) * x + q, zTop)).2.2 < 0)) :
    False := by
  rcases hregime with
    ⟨pTop, pBot, h⟩ |
    ⟨pTop, a, c, d, r, z₂, hd, heq, h⟩ |
    ⟨a, g, z₁, E₁, heq, h⟩ |
    ⟨a, c, g, r, E₁, zTop, zBot, m, q, har, hE, hl, hr, h⟩
  · exact halfturn_generic_blocked ω τ pTop pBot h
  · exact halfturn_exc1_bottom_bridge_blocked hd heq h
  · exact halfturn_exc2_top_edge_blocked heq h
  · exact halfturn_exc3_pentagon_blocked har hE hl hr h

/-- **Exact depth-zero identity for Exception 1 (`SPECIAL.md` §1):** -/
theorem halfturn_exc1_depth_zero {a c d r z₂ : ℝ}
    (heq : c * d * (z₂ - r) = (1 + c ^ 2) * a * z₂) :
    (-a * z₂) + c * (-c * a * z₂ + d * (z₂ - r)) = 0 := by
  linarith

/-- **Exact depth-zero identity for Exception 2 (`SPECIAL.md` §1):** -/
theorem halfturn_exc2_depth_zero {a g z₁ E₁ : ℝ}
    (heq : (1 + g ^ 2) * a * z₁ + g * E₁ = 0) :
    a * z₁ + g * (g * a * z₁ + E₁) = 0 := by
  linarith

/-- **All-horizontal-views blocking theorem (Task 19):**
If for every horizontal angle `θ : ℝ`, every candidate rigid motion `(ω, τ)`
falls into one of the four contact regimes of `halfturn_circle_blocked`, then
no horizontal view admits a strictly inward rigid motion. -/
theorem halfturn_all_views_blocked
    (regimeAt : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) → Prop)
    (hsub : ∀ θ ω τ, regimeAt θ ω τ →
      (∃ pTop pBot : ℝ × ℝ × ℝ,
        (vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0 ∧
        0 < (vel ω τ pBot).2.2 ∧ 0 < (vel ω τ (halfTurn pBot)).2.2) ∨
      (∃ (pTop : ℝ × ℝ × ℝ) (a c d r z₂ : ℝ),
        0 < d ∧ c * d * (z₂ - r) = (1 + c ^ 2) * a * z₂ ∧
        let p : ℝ × ℝ × ℝ := (-a * z₂, -c * a * z₂ + d * (z₂ - r), z₂)
        let vs := (vel ω τ p).2.1 - c * (vel ω τ p).1
        let vs' := (vel ω τ (halfTurn p)).2.1 - c * (vel ω τ (halfTurn p)).1
        0 < -vs + d * (vel ω τ p).2.2 ∧ 0 < vs' + d * (vel ω τ (halfTurn p)).2.2 ∧
        (vel ω τ pTop).2.2 < 0 ∧ (vel ω τ (halfTurn pTop)).2.2 < 0) ∨
      (∃ (a g z₁ E₁ : ℝ),
        (1 + g ^ 2) * a * z₁ + g * E₁ = 0 ∧
        let p : ℝ × ℝ × ℝ := (a * z₁, g * a * z₁ + E₁, z₁)
        (vel ω τ p).2.1 - g * (vel ω τ p).1 < 0 ∧
        0 < (vel ω τ (halfTurn p)).2.1 - g * (vel ω τ (halfTurn p)).1) ∨
      (∃ (a c g r E₁ zTop zBot m q : ℝ),
        0 < a * r ∧ E₁ ≤ (c - g) * a * r ∧
        |m * (-a * r) + q| ≤ E₁ ∧ |m * (a * r) + q| ≤ E₁ ∧
        ∀ x : ℝ, -a * r ≤ x → x ≤ a * r →
          0 < (vel ω τ (x, c * x, zBot)).2.2 ∧
          (vel ω τ (x, (g + m) * x + q, zTop)).2.2 < 0)) :
    ∀ θ : ℝ, ¬ ∃ ω τ : ℝ × ℝ × ℝ, regimeAt θ ω τ :=
  fun θ ⟨ω, τ, h⟩ => halfturn_circle_blocked ω τ (hsub θ ω τ h)

end Nopert7F.HalfTurnCircle
