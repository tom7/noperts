module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic

/-!
# The arc of nearly degenerate views: the plane part

A solid with a three-fold axis has the apex `0`, three edges `p₀, p₁, p₂` of length `1` with the same product `g = pᵢ·pⱼ`, and the
lower vertices `x pᵢ + x pⱼ + z pₖ`. We look along `U = p₂ - t p₀ - b p₁`. In the screen, take the shadows of `p₀` and `p₁` as
a basis. Then the shadow of `p₂` is `(t, b)`, and all seven points of the outer shadow are known.

A second pose, close to the first one and moved by an offset, is written as `mu` times a direction of norm `1`: the shadows of
`p₀` and `p₁` are `(1 + mu a0, mu a1)` and `(mu b0, 1 + mu b1)`, the view has the parameters `t + mu d` and `b + mu s`, and the
offset is `mu (o0, o1)`. The lengths and angles of the edges give three equations `G00 = G01 = G11 = 0`.

`ArcCap.no_fit`: for `g ≤ 0`, no such pose has its shadow inside the first shadow, if all of this is close to `b = 0`,
`g = 0`, `mu = 0` and `0 ≤ t ≤ z / x`.

Sketch. To first order the outline leaves only one motion, a ray, and on this ray `s < 0`, that is, the edge `p₁` (or, at the end
`t = 0`, one of `p₀` and `p₁`) becomes more nearly perpendicular to the view (`ray_one`, `ray_two`). Then the shadow of this
edge gets longer. But it already spans the full width of the outline at this place, because the angle at the apex is at least a right angle
(`leg`). For `leg` the motion and the tilt of the edge can have different orders of magnitude; both are divided
by their sum.
-/

@[expose] public section

open Filter Topology

namespace ArcCap

/-- The parameters of two poses, see the head of the file. -/
abbrev Pt := Fin 14 → ℝ

namespace Pt
def x (p : Pt) : ℝ := p 0
def z (p : Pt) : ℝ := p 1
def g (p : Pt) : ℝ := p 2
def t (p : Pt) : ℝ := p 3
def b (p : Pt) : ℝ := p 4
def mu (p : Pt) : ℝ := p 5
def a0 (p : Pt) : ℝ := p 6
def a1 (p : Pt) : ℝ := p 7
def b0 (p : Pt) : ℝ := p 8
def b1 (p : Pt) : ℝ := p 9
def s (p : Pt) : ℝ := p 10
def d (p : Pt) : ℝ := p 11
def o0 (p : Pt) : ℝ := p 12
def o1 (p : Pt) : ℝ := p 13

@[fun_prop] theorem continuous_x : Continuous x := continuous_apply 0
@[fun_prop] theorem continuous_z : Continuous z := continuous_apply 1
@[fun_prop] theorem continuous_g : Continuous g := continuous_apply 2
@[fun_prop] theorem continuous_t : Continuous t := continuous_apply 3
@[fun_prop] theorem continuous_b : Continuous b := continuous_apply 4
@[fun_prop] theorem continuous_mu : Continuous mu := continuous_apply 5
@[fun_prop] theorem continuous_a0 : Continuous a0 := continuous_apply 6
@[fun_prop] theorem continuous_a1 : Continuous a1 := continuous_apply 7
@[fun_prop] theorem continuous_b0 : Continuous b0 := continuous_apply 8
@[fun_prop] theorem continuous_b1 : Continuous b1 := continuous_apply 9
@[fun_prop] theorem continuous_s : Continuous s := continuous_apply 10
@[fun_prop] theorem continuous_d : Continuous d := continuous_apply 11
@[fun_prop] theorem continuous_o0 : Continuous o0 := continuous_apply 12
@[fun_prop] theorem continuous_o1 : Continuous o1 := continuous_apply 13

/-- `p₀·U`, `p₁·U` and `|U|²`. -/
def U0 (p : Pt) : ℝ := p.g - p.t - p.b * p.g
@[inherit_doc U0] def U1 (p : Pt) : ℝ := p.g - p.t * p.g - p.b
@[inherit_doc U0] def Q (p : Pt) : ℝ :=
  1 + p.t ^ 2 + p.b ^ 2 - 2 * p.t * p.g - 2 * p.b * p.g + 2 * p.t * p.b * p.g

/-- The changes of `U0`, `U1` and `Q` from the first pose to the second one, divided by `mu`. -/
def u0 (p : Pt) : ℝ := -p.d - p.g * p.s
@[inherit_doc u0] def u1 (p : Pt) : ℝ := -(p.g * p.d) - p.s
@[inherit_doc u0] def q (p : Pt) : ℝ :=
  2 * p.t * p.d + p.mu * p.d ^ 2 + 2 * p.b * p.s + p.mu * p.s ^ 2 - 2 * p.g * p.d - 2 * p.g * p.s
    + 2 * p.g * (p.t * p.s + p.b * p.d + p.mu * p.d * p.s)

/-- `Q` times the inner products of the shadows of `p₀` and `p₁` in the first pose. -/
def K00 (p : Pt) : ℝ := p.Q - p.U0 ^ 2
@[inherit_doc K00] def K01 (p : Pt) : ℝ := p.g * p.Q - p.U0 * p.U1
@[inherit_doc K00] def K11 (p : Pt) : ℝ := p.Q - p.U1 ^ 2

/-- The equations that say that the second pose shows the same solid, divided by `mu`. -/
def G00 (p : Pt) : ℝ :=
  p.q * p.U0 ^ 2 - p.Q * (2 * p.u0 * p.U0 + p.mu * p.u0 ^ 2) - (p.Q + p.mu * p.q) *
    (p.K00 * (2 * p.a0 + p.mu * p.a0 ^ 2) + 2 * p.K01 * (1 + p.mu * p.a0) * p.a1 + p.K11 * p.mu * p.a1 ^ 2)
@[inherit_doc G00] def G01 (p : Pt) : ℝ :=
  p.q * p.U0 * p.U1 - p.Q * (p.u0 * p.U1 + p.U0 * p.u1 + p.mu * p.u0 * p.u1) - (p.Q + p.mu * p.q) *
    (p.K00 * (1 + p.mu * p.a0) * p.b0 + p.K01 * (p.a0 + p.b1 + p.mu * p.a0 * p.b1) + p.K01 * p.mu * p.a1 * p.b0
      + p.K11 * p.a1 * (1 + p.mu * p.b1))
@[inherit_doc G00] def G11 (p : Pt) : ℝ :=
  p.q * p.U1 ^ 2 - p.Q * (2 * p.u1 * p.U1 + p.mu * p.u1 ^ 2) - (p.Q + p.mu * p.q) *
    (p.K00 * p.mu * p.b0 ^ 2 + 2 * p.K01 * p.b0 * (1 + p.mu * p.b1) + p.K11 * p.b1 * (2 + p.mu * p.b1))

@[fun_prop] theorem continuous_U0 : Continuous U0 := by unfold U0; fun_prop
@[fun_prop] theorem continuous_U1 : Continuous U1 := by unfold U1; fun_prop
@[fun_prop] theorem continuous_Q : Continuous Q := by unfold Q; fun_prop
@[fun_prop] theorem continuous_u0 : Continuous u0 := by unfold u0; fun_prop
@[fun_prop] theorem continuous_u1 : Continuous u1 := by unfold u1; fun_prop
@[fun_prop] theorem continuous_q : Continuous q := by unfold q; fun_prop
@[fun_prop] theorem continuous_K00 : Continuous K00 := by unfold K00; fun_prop
@[fun_prop] theorem continuous_K01 : Continuous K01 := by unfold K01; fun_prop
@[fun_prop] theorem continuous_K11 : Continuous K11 := by unfold K11; fun_prop
@[fun_prop] theorem continuous_G00 : Continuous G00 := by unfold G00; fun_prop
@[fun_prop] theorem continuous_G01 : Continuous G01 := by unfold G01; fun_prop
@[fun_prop] theorem continuous_G11 : Continuous G11 := by unfold G11; fun_prop

/-- The value of the linear form `(m0, m1)` at the shadow of `A p₀ + B p₁` in the second pose. -/
def inn (p : Pt) (m0 m1 A B : ℝ) : ℝ :=
  m0 * (p.mu * p.o0 + A * (1 + p.mu * p.a0) + B * (p.mu * p.b0))
    + m1 * (p.mu * p.o1 + A * (p.mu * p.a1) + B * (1 + p.mu * p.b1))

/-- The same two poses with `p₀` and `p₁` exchanged. -/
def swap (p : Pt) : Pt :=
  ![p.x, p.z, p.g, p.b, p.t, p.mu, p.b1, p.b0, p.a1, p.a0, p.d, p.s, p.o1, p.o0]

theorem continuous_swap : Continuous swap := by
  unfold swap
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> fun_prop

@[simp] theorem swap_x (p : Pt) : p.swap.x = p.x := rfl
@[simp] theorem swap_z (p : Pt) : p.swap.z = p.z := rfl
@[simp] theorem swap_g (p : Pt) : p.swap.g = p.g := rfl
@[simp] theorem swap_t (p : Pt) : p.swap.t = p.b := rfl
@[simp] theorem swap_b (p : Pt) : p.swap.b = p.t := rfl
@[simp] theorem swap_mu (p : Pt) : p.swap.mu = p.mu := rfl
@[simp] theorem swap_a0 (p : Pt) : p.swap.a0 = p.b1 := rfl
@[simp] theorem swap_a1 (p : Pt) : p.swap.a1 = p.b0 := rfl
@[simp] theorem swap_b0 (p : Pt) : p.swap.b0 = p.a1 := rfl
@[simp] theorem swap_b1 (p : Pt) : p.swap.b1 = p.a0 := rfl
@[simp] theorem swap_s (p : Pt) : p.swap.s = p.d := rfl
@[simp] theorem swap_d (p : Pt) : p.swap.d = p.s := rfl
@[simp] theorem swap_o0 (p : Pt) : p.swap.o0 = p.o1 := rfl
@[simp] theorem swap_o1 (p : Pt) : p.swap.o1 = p.o0 := rfl

end Pt

/-- The two poses show the same solid, they are different, and the second shadow lies in the first one: each half-plane
that contains the seven points of the first shadow contains those of the second. -/
structure Fit (p : Pt) : Prop where
  mu_pos : 0 < p.mu
  norm : |p.a0| + |p.a1| + |p.b0| + |p.b1| + |p.s| + |p.d| + |p.o0| + |p.o1| = 1
  g00 : p.G00 = 0
  g01 : p.G01 = 0
  g11 : p.G11 = 0
  cont : ∀ m0 m1 h : ℝ, 0 ≤ h → m0 ≤ h → m1 ≤ h → m0 * p.t + m1 * p.b ≤ h →
    m0 * (p.z + p.x * p.t) + m1 * (p.x + p.x * p.b) ≤ h →
    m0 * (p.x + p.x * p.t) + m1 * (p.z + p.x * p.b) ≤ h →
    m0 * (p.x + p.z * p.t) + m1 * (p.x + p.z * p.b) ≤ h →
    p.inn m0 m1 0 0 ≤ h ∧ p.inn m0 m1 1 0 ≤ h ∧ p.inn m0 m1 0 1 ≤ h ∧
    p.inn m0 m1 (p.t + p.mu * p.d) (p.b + p.mu * p.s) ≤ h ∧
    p.inn m0 m1 (p.z + p.x * (p.t + p.mu * p.d)) (p.x + p.x * (p.b + p.mu * p.s)) ≤ h ∧
    p.inn m0 m1 (p.x + p.x * (p.t + p.mu * p.d)) (p.z + p.x * (p.b + p.mu * p.s)) ≤ h ∧
    p.inn m0 m1 (p.x + p.z * (p.t + p.mu * p.d)) (p.x + p.z * (p.b + p.mu * p.s)) ≤ h

theorem Fit.swap {p : Pt} (h : Fit p) : Fit p.swap where
  mu_pos := h.mu_pos
  norm := by have := h.norm; simp only [Pt.swap_a0, Pt.swap_a1, Pt.swap_b0, Pt.swap_b1, Pt.swap_s, Pt.swap_d,
    Pt.swap_o0, Pt.swap_o1]; linarith
  g00 := by
    have := h.g11
    simp only [Pt.G00, Pt.G11, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0, Pt.u1, Pt.swap_a0, Pt.swap_a1,
      Pt.swap_s, Pt.swap_d, Pt.swap_t, Pt.swap_b, Pt.swap_g, Pt.swap_mu] at this ⊢
    linear_combination this
  g01 := by
    have := h.g01
    simp only [Pt.G01, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0, Pt.u1, Pt.swap_a0, Pt.swap_a1,
      Pt.swap_b0, Pt.swap_b1, Pt.swap_s, Pt.swap_d, Pt.swap_t, Pt.swap_b, Pt.swap_g, Pt.swap_mu] at this ⊢
    linear_combination this
  g11 := by
    have := h.g00
    simp only [Pt.G00, Pt.G11, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0, Pt.u1,
      Pt.swap_b0, Pt.swap_b1, Pt.swap_s, Pt.swap_d, Pt.swap_t, Pt.swap_b, Pt.swap_g, Pt.swap_mu] at this ⊢
    linear_combination this
  cont := by
    intro m0 m1 k h0 h1 h2 h3 h4 h5 h6
    simp only [Pt.swap_t, Pt.swap_b, Pt.swap_x, Pt.swap_z] at h3 h4 h5 h6
    obtain ⟨c, c0, c1, c2, c3, c4, c5⟩ := h.cont m1 m0 k h0 h2 h1 (by linarith) (by linarith) (by linarith) (by linarith)
    simp only [Pt.inn, Pt.swap_a0, Pt.swap_a1, Pt.swap_b0, Pt.swap_b1, Pt.swap_s, Pt.swap_d, Pt.swap_t, Pt.swap_b,
      Pt.swap_x, Pt.swap_z, Pt.swap_mu, Pt.swap_o0, Pt.swap_o1] at c c0 c1 c2 c3 c4 c5 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The limit: views on the arc `p₂ - t p₀`, `0 ≤ t ≤ z / x`, a right angle at the apex, no motion. -/
structure Shape (p : Pt) : Prop where
  hx : 1 / 2 < p.x
  hx1 : p.x < 1
  hz : 0 < p.z
  hzx : p.z < p.x ^ 2
  hk : p.x * (1 - p.x) < p.z * (p.x + p.z)
  hS : p.z ^ 3 < (p.x ^ 2 + p.z ^ 2) * (1 - p.x)
  ht : 0 ≤ p.t
  htz : p.t * p.x ≤ p.z
  hb : p.b = 0
  hg : p.g = 0
  hmu : p.mu = 0

theorem Shape.zltx {p : Pt} (S : Shape p) : p.z < p.x := by nlinarith [S.hx, S.hx1, S.hzx]

theorem Shape.t_lt_one {p : Pt} (S : Shape p) : p.t < 1 := by nlinarith [S.hx, S.zltx, S.htz]

/-! ## Limits -/

section limits
variable {l : Filter Pt} {P : Pt}

theorem lim_nonneg [NeBot l] (hl : l ≤ 𝓝 P) {F : Pt → ℝ} (hF : Continuous F) (h : ∀ᶠ p in l, 0 ≤ F p) : 0 ≤ F P :=
  ge_of_tendsto ((hF.tendsto P).mono_left hl) h

theorem lim_eq [NeBot l] (hl : l ≤ 𝓝 P) {F : Pt → ℝ} (hF : Continuous F) (h : ∀ᶠ p in l, F p = 0) : F P = 0 :=
  le_antisymm (le_of_tendsto ((hF.tendsto P).mono_left hl) (h.mono fun _ h => h.le))
    (lim_nonneg hl hF (h.mono fun _ h => h.ge))

theorem ev_pos (hl : l ≤ 𝓝 P) {F : Pt → ℝ} (hF : Continuous F) (h : 0 < F P) : ∀ᶠ p in l, 0 < F p :=
  ((hF.tendsto P).mono_left hl).eventually (lt_mem_nhds h)

end limits

theorem nonneg_of_mu {p : Pt} (h : Fit p) {R : ℝ} (hR : 0 ≤ p.mu * R) : 0 ≤ R :=
  nonneg_of_mul_nonneg_right hR h.mu_pos

/-! ## The rows: which half-planes bound the first shadow -/

section rows
variable {l : Filter Pt} {P : Pt}

/-- The line through the shadows of `p₁` and `x p₀ + x p₁ + z p₂`. -/
theorem row_top (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) :
    ∀ᶠ p in l, 0 ≤ -((1 - p.x - p.z * p.b) * (p.o0 + p.b0) + (p.x + p.z * p.t) * (p.o1 + p.b1)) := by
  obtain ⟨hx, hx1, hz, hzx, hk, hS, ht, htz, hb, hg, hmu⟩ := S
  have hzx' : P.z < P.x := by nlinarith only [hx, hx1, hzx]
  have ht1 : P.t < 1 := by nlinarith only [hx, hx1, hzx, htz]
  have hzt : 0 ≤ P.z * P.t := by positivity
  filter_upwards [hf,
    ev_pos hl (F := fun p => p.x + p.z * p.t) (by fun_prop) (by linarith),
    ev_pos hl (F := fun p => p.x + p.z * p.t - (1 - p.x - p.z * p.b)) (by fun_prop) (by simp only [hb]; linarith only [hx, hzt]),
    ev_pos hl (F := fun p => p.x + p.z * p.t - ((1 - p.x - p.z * p.b) * p.t + (p.x + p.z * p.t) * p.b)) (by fun_prop)
      (by simp only [hb]; nlinarith only [hx, hx1, ht, ht1, hzt]),
    ev_pos hl (F := fun p => p.x + p.z * p.t - ((1 - p.x - p.z * p.b) * (p.z + p.x * p.t)
      + (p.x + p.z * p.t) * (p.x + p.x * p.b))) (by fun_prop)
      (by simp only [hb]; linarith only [mul_pos (mul_pos (sub_pos.2 hzx') (sub_pos.2 ht1)) (sub_pos.2 hx1)]),
    ev_pos hl (F := fun p => p.x + p.z * p.t - ((1 - p.x - p.z * p.b) * (p.x + p.x * p.t)
      + (p.x + p.z * p.t) * (p.z + p.x * p.b))) (by fun_prop)
      (by
        simp only [hb]
        have h1 : (1 - P.x) * (P.t * P.x) ≤ (1 - P.x) * P.z := mul_le_mul_of_nonneg_left htz (by linarith)
        have h2 : 0 ≤ P.z * P.t * (1 - P.z) := mul_nonneg hzt (by linarith)
        linarith only [hzx, h1, h2])] with p h h0 h1 h2 h3 h4
  have c := (h.cont (1 - p.x - p.z * p.b) (p.x + p.z * p.t) (p.x + p.z * p.t) h0.le (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) (le_of_eq (by ring))).2.2.1
  refine nonneg_of_mu h ?_
  simp only [Pt.inn] at c
  linear_combination c

/-- The line through the apex and the shadow of `p₁`, if the shadow of `p₂` is on the right side of it. -/
theorem row_left (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (ht : ∀ᶠ p in l, 0 ≤ p.t) :
    ∀ᶠ p in l, 0 ≤ p.o0 ∧ 0 ≤ p.o0 + p.b0 := by
  have hx : 0 < P.x := by linarith [S.hx]
  have hz := S.hz
  have hxt := mul_nonneg hx.le S.ht
  have hzt := mul_nonneg hz.le S.ht
  filter_upwards [hf, ht,
    ev_pos hl (F := fun p => p.z + p.x * p.t) (by fun_prop) (by linarith),
    ev_pos hl (F := fun p => p.x + p.x * p.t) (by fun_prop) (by linarith),
    ev_pos hl (F := fun p => p.x + p.z * p.t) (by fun_prop) (by linarith)] with p h h0 h1 h2 h3
  obtain ⟨c, -, c1, -⟩ := h.cont (-1) 0 0 le_rfl (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [Pt.inn] at c c1
  exact ⟨nonneg_of_mu h (by linear_combination c), nonneg_of_mu h (by linear_combination c1)⟩

/-- The line through the apex and the shadow of `p₀`, if the shadow of `p₂` is above it. -/
theorem row_bottom (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (hb : ∀ᶠ p in l, 0 ≤ p.b) :
    ∀ᶠ p in l, 0 ≤ p.o1 ∧ 0 ≤ p.o1 + p.a1 ∧
      0 ≤ p.b + p.mu * (p.o1 + (p.t + p.mu * p.d) * p.a1 + p.s + (p.b + p.mu * p.s) * p.b1) := by
  have hx : 0 < P.x := by linarith [S.hx]
  have hz := S.hz
  filter_upwards [hf, hb,
    ev_pos hl (F := fun p => p.x + p.x * p.b) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.z + p.x * p.b) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.x + p.z * p.b) (by fun_prop) (by simp only [S.hb]; linarith)] with p h h0 h1 h2 h3
  obtain ⟨c, c0, -, c2, -⟩ := h.cont 0 (-1) 0 le_rfl le_rfl (by norm_num) (by linarith only [h0]) (by linarith) (by linarith)
    (by linarith)
  simp only [Pt.inn] at c c0 c2
  exact ⟨nonneg_of_mu h (by linear_combination c), nonneg_of_mu h (by linear_combination c0), by linear_combination c2⟩

/-- The line through the apex and the shadow of `p₂`, if this shadow is below the one of `p₀`. -/
theorem row_apex (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (hb : ∀ᶠ p in l, p.b < 0) (ht : 0 < P.t) :
    ∀ᶠ p in l, 0 ≤ p.t * p.o1 - p.b * p.o0 ∧
      0 ≤ p.t * (p.o1 + (p.t + p.mu * p.d) * p.a1 + p.s + (p.b + p.mu * p.s) * p.b1)
        - p.b * (p.o0 + p.d + (p.t + p.mu * p.d) * p.a0 + (p.b + p.mu * p.s) * p.b0) := by
  have hx : 0 < P.x := by linarith [S.hx]
  have hz := S.hz
  have h1 := mul_pos ht hx
  have h2 := mul_pos ht hz
  filter_upwards [hf, hb, ev_pos hl (F := fun p => p.t) (by fun_prop) ht,
    ev_pos hl (F := fun p => p.t * (p.x + p.x * p.b) - p.b * (p.z + p.x * p.t)) (by fun_prop)
      (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.t * (p.z + p.x * p.b) - p.b * (p.x + p.x * p.t)) (by fun_prop)
      (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.t * (p.x + p.z * p.b) - p.b * (p.x + p.z * p.t)) (by fun_prop)
      (by simp only [S.hb]; linarith)] with p h h0 h1 h2 h3 h4
  obtain ⟨c, -, -, c2, -⟩ := h.cont p.b (-p.t) 0 le_rfl h0.le (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [Pt.inn] at c c2
  exact ⟨nonneg_of_mu h (by linear_combination c), nonneg_of_mu h (by linear_combination c2)⟩

/-- The line through the shadows of `p₂` and `p₀`, if the shadow of `p₂` is below. -/
theorem row_low (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (hb : ∀ᶠ p in l, p.b < 0) :
    ∀ᶠ p in l, 0 ≤ (1 - p.t) * (p.o1 + p.a1) + p.b * (p.o0 + p.a0) ∧
      0 ≤ (1 - p.t) * (p.o1 + (p.t + p.mu * p.d) * p.a1 + p.s + (p.b + p.mu * p.s) * p.b1)
        + p.b * (p.o0 + p.d + (p.t + p.mu * p.d) * p.a0 + (p.b + p.mu * p.s) * p.b0) := by
  have hx : 0 < P.x := by linarith [S.hx]
  have hz := S.hz
  have ht := S.t_lt_one
  have h1 := mul_pos (sub_pos.2 ht) hx
  have h2 := mul_pos (sub_pos.2 ht) hz
  filter_upwards [hf, hb, ev_pos hl (F := fun p => 1 - p.t - p.b) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => (1 - p.t) * (p.x + p.x * p.b) + p.b * (p.z + p.x * p.t - 1)) (by fun_prop)
      (by simp only [S.hb]; linarith only [h1]),
    ev_pos hl (F := fun p => (1 - p.t) * (p.z + p.x * p.b) + p.b * (p.x + p.x * p.t - 1)) (by fun_prop)
      (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => (1 - p.t) * (p.x + p.z * p.b) + p.b * (p.x + p.z * p.t - 1)) (by fun_prop)
      (by simp only [S.hb]; linarith)] with p h h0 h1 h2 h3 h4
  obtain ⟨-, c0, -, c2, -⟩ := h.cont (-p.b) (-(1 - p.t)) (-p.b) (by linarith) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [Pt.inn] at c0 c2
  exact ⟨nonneg_of_mu h (by linear_combination c0), nonneg_of_mu h (by linear_combination c2)⟩

/-- The line through the shadows of `p₂` and `p₁`, if the shadow of `p₂` is outside. -/
theorem row_side (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (ht : ∀ᶠ p in l, p.t < 0) :
    ∀ᶠ p in l, 0 ≤ (1 - p.b) * (p.o0 + p.b0) + p.t * (p.o1 + p.b1) ∧
      0 ≤ (1 - p.b) * (p.o0 + p.d + (p.t + p.mu * p.d) * p.a0 + (p.b + p.mu * p.s) * p.b0)
        + p.t * (p.o1 + (p.t + p.mu * p.d) * p.a1 + p.s + (p.b + p.mu * p.s) * p.b1) := by
  by_cases hl' : NeBot l
  swap
  · rw [not_neBot] at hl'; simp [hl']
  have ht0 : P.t = 0 := by
    have := lim_nonneg hl (F := fun p => -p.t) (by fun_prop) (ht.mono fun p h => by linarith)
    linarith [S.ht]
  have hx : 0 < P.x := by linarith [S.hx]
  have hz := S.hz
  filter_upwards [hf, ht, ev_pos hl (F := fun p => 1 - p.t - p.b) (by fun_prop) (by simp only [S.hb, ht0]; norm_num),
    ev_pos hl (F := fun p => (1 - p.b) * (p.z + p.x * p.t) + p.t * (p.x + p.x * p.b - 1)) (by fun_prop)
      (by simp only [S.hb, ht0]; linarith),
    ev_pos hl (F := fun p => (1 - p.b) * (p.x + p.x * p.t) + p.t * (p.z + p.x * p.b - 1)) (by fun_prop)
      (by simp only [S.hb, ht0]; linarith),
    ev_pos hl (F := fun p => (1 - p.b) * (p.x + p.z * p.t) + p.t * (p.x + p.z * p.b - 1)) (by fun_prop)
      (by simp only [S.hb, ht0]; linarith)] with p h h0 h1 h2 h3 h4
  obtain ⟨-, -, c1, c2, -⟩ := h.cont (-(1 - p.b)) (-p.t) (-p.t) (by linarith) (by linarith) le_rfl (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [Pt.inn] at c1 c2
  exact ⟨nonneg_of_mu h (by linear_combination c1), nonneg_of_mu h (by linear_combination c2)⟩

/-- The line through the shadows of `p₀` and `x p₀ + x p₁ + z p₂`, if it bounds the outline. -/
theorem row_right_one [NeBot l] (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p)
    (hc : ∀ᶠ p in l, 0 ≤ p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.x + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.z + p.x * p.b))) :
    P.t * (P.x + P.z) ≤ 1 - P.x ∧
    ∀ᶠ p in l, 0 ≤ -((p.x + p.z * p.b) * (p.o0 + p.a0) + (1 - p.x - p.z * p.t) * (p.o1 + p.a1)) ∧
      0 ≤ -((p.x + p.z * p.b) * (p.o0 + p.z * p.d + (p.x + p.z * (p.t + p.mu * p.d)) * p.a0
            + (p.x + p.z * (p.b + p.mu * p.s)) * p.b0)
          + (1 - p.x - p.z * p.t) * (p.o1 + p.z * p.s + (p.x + p.z * (p.t + p.mu * p.d)) * p.a1
            + (p.x + p.z * (p.b + p.mu * p.s)) * p.b1)) := by
  have hzx := S.zltx
  have ht1 := S.t_lt_one
  have hx := S.hx
  have hz := S.hz
  have hzt := mul_nonneg hz.le S.ht
  have h0 := lim_nonneg hl (by fun_prop) hc
  simp only [S.hb] at h0
  have h1 : 0 ≤ (P.x - P.z) * (1 - P.x - P.t * (P.x + P.z)) := by linear_combination h0
  refine ⟨by linarith [nonneg_of_mul_nonneg_right h1 (sub_pos.2 hzx)], ?_⟩
  filter_upwards [hf, hc, ev_pos hl (F := fun p => p.x + p.z * p.b) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.x + p.z * p.b - (1 - p.x - p.z * p.t)) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.x + p.z * p.b - ((p.x + p.z * p.b) * p.t + (1 - p.x - p.z * p.t) * p.b)) (by fun_prop)
      (by simp only [S.hb]; nlinarith only [hzx, hx, hzt, h0]),
    ev_pos hl (F := fun p => p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.z + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.x + p.x * p.b))) (by fun_prop)
      (by simp only [S.hb]; linarith only [mul_pos (mul_pos (sub_pos.2 hzx) (sub_pos.2 ht1)) (by linarith only [hzx, hz] : 0 < P.x)])]
    with p h hc h0 h1 h2 h3
  obtain ⟨-, c0, -, -, -, -, c5⟩ := h.cont (p.x + p.z * p.b) (1 - p.x - p.z * p.t) (p.x + p.z * p.b) h0.le le_rfl
    (by linarith) (by linarith) (by linarith) (by linarith) (le_of_eq (by ring))
  simp only [Pt.inn] at c0 c5
  exact ⟨nonneg_of_mu h (by linear_combination c0), nonneg_of_mu h (by linear_combination c5)⟩

/-- The line through the shadows of `p₀` and `x p₀ + z p₁ + x p₂`, if it bounds the outline. -/
theorem row_right_two [NeBot l] (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p)
    (hc : ∀ᶠ p in l, p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.x + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.z + p.x * p.b)) < 0) :
    1 - P.x ≤ P.t * (P.x + P.z) ∧
    ∀ᶠ p in l, 0 ≤ -((p.z + p.x * p.b) * (p.o0 + p.a0) + (1 - p.x - p.x * p.t) * (p.o1 + p.a1)) ∧
      0 ≤ -((p.z + p.x * p.b) * (p.o0 + p.x * p.d + (p.x + p.x * (p.t + p.mu * p.d)) * p.a0
            + (p.z + p.x * (p.b + p.mu * p.s)) * p.b0)
          + (1 - p.x - p.x * p.t) * (p.o1 + p.x * p.s + (p.x + p.x * (p.t + p.mu * p.d)) * p.a1
            + (p.z + p.x * (p.b + p.mu * p.s)) * p.b1)) := by
  have hzx := S.zltx
  have ht1 := S.t_lt_one
  have hx := S.hx
  have hz := S.hz
  have hzt : P.z * P.t < P.z := by nlinarith
  have h0 := lim_nonneg hl (F := fun p => -(p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.x + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.z + p.x * p.b)))) (by fun_prop) (hc.mono fun p h => by linarith only [h])
  simp only [S.hb] at h0
  have h1 : 0 ≤ (P.x - P.z) * (P.t * (P.x + P.z) - (1 - P.x)) := by linear_combination h0
  have h2 := nonneg_of_mul_nonneg_right h1 (sub_pos.2 hzx)
  refine ⟨by linarith, ?_⟩
  filter_upwards [hf, hc, ev_pos hl (F := fun p => p.z + p.x * p.b) (by fun_prop) (by simp only [S.hb]; linarith),
    ev_pos hl (F := fun p => p.z + p.x * p.b - (1 - p.x - p.x * p.t)) (by fun_prop) (by simp only [S.hb]; linarith only [hzt, h2]),
    ev_pos hl (F := fun p => p.z + p.x * p.b - ((p.z + p.x * p.b) * p.t + (1 - p.x - p.x * p.t) * p.b)) (by fun_prop)
      (by simp only [S.hb]; linarith only [hzt]),
    ev_pos hl (F := fun p => p.z + p.x * p.b - ((p.z + p.x * p.b) * (p.z + p.x * p.t)
      + (1 - p.x - p.x * p.t) * (p.x + p.x * p.b))) (by fun_prop)
      (by simp only [S.hb]; linarith only [h0, mul_pos (mul_pos (sub_pos.2 hzx) (sub_pos.2 ht1)) hz])]
    with p h hc h0 h1 h2 h3
  obtain ⟨-, c0, -, -, -, c4, -⟩ := h.cont (p.z + p.x * p.b) (1 - p.x - p.x * p.t) (p.z + p.x * p.b) h0.le le_rfl
    (by linarith) (by linarith) (by linarith) (le_of_eq (by ring)) (by linarith)
  simp only [Pt.inn] at c0 c4
  exact ⟨nonneg_of_mu h (by linear_combination c0), nonneg_of_mu h (by linear_combination c4)⟩

end rows

/-! ## First order: only a ray is left -/

theorem ray_one {x z t a0 a1 o0 s d : ℝ} (hx : 1 / 2 < x) (hx1 : x < 1) (hz : 0 < z) (hk : t * x < z)
    (ht0 : 0 ≤ t) (htr : z * t < 1 - x) (ha0 : (1 + t ^ 2) * a0 = -(t * d)) (ha1 : (1 + t ^ 2) * a1 = o0 - t * s)
    (ho : 0 ≤ o0) (h1 : 0 ≤ -(x * (o0 + a0) + (1 - x - z * t) * a1))
    (h2 : 0 ≤ -(x * (o0 + z * d + (x + z * t) * a0 - x * o0) + (1 - x - z * t) * (z * s + (x + z * t) * a1))) :
    o0 = 0 ∧ x * d + (1 - x - z * t) * s ≤ 0 ∧ 0 ≤ t * (x * d + (1 - x - z * t) * s) := by
  have hT : 0 < 1 + t ^ 2 := by positivity
  have hq : 0 < 1 - x - z * t := by linarith only [htr]
  have hx0 : 0 < x := by linarith only [hx, hx1]
  have hk' : 0 < z - x * t := by linarith only [hk]
  have e1 : (x * (1 + t ^ 2) + (1 - x - z * t)) * o0 ≤ t * (x * d + (1 - x - z * t) * s) := by
    linear_combination (1 + t ^ 2) * h1 - x * ha0 - (1 - x - z * t) * ha1
  have e2 : (x * (1 - x) * (1 + t ^ 2) + (1 - x - z * t) * (x + z * t)) * o0
      + (z - x * t) * (x * d + (1 - x - z * t) * s) ≤ 0 := by
    linear_combination (1 + t ^ 2) * h2 - x * (x + z * t) * ha0 - (1 - x - z * t) * (x + z * t) * ha1
  have hA : 0 < x * (1 + t ^ 2) + (1 - x - z * t) := by positivity
  have hB : 0 < x * (1 - x) * (1 + t ^ 2) + (1 - x - z * t) * (x + z * t) := by
    have : 0 < 1 - x := by linarith only [hx1]
    have : 0 < x + z * t := by positivity
    positivity
  have h3 : ((z - x * t) * (x * (1 + t ^ 2) + (1 - x - z * t))
      + t * (x * (1 - x) * (1 + t ^ 2) + (1 - x - z * t) * (x + z * t))) * o0 ≤ 0 := by
    linear_combination (z - x * t) * e1 + t * e2
  have ho0 : o0 = 0 := by
    refine le_antisymm ?_ ho
    by_contra hcon
    have := mul_pos (add_pos_of_pos_of_nonneg (mul_pos hk' hA) (mul_nonneg ht0 hB.le)) (not_le.1 hcon)
    linarith only [h3, this]
  rw [ho0] at e1 e2
  refine ⟨ho0, ?_, by linarith only [e1]⟩
  by_contra hcon
  have := mul_pos hk' (not_le.1 hcon)
  linarith

theorem ray_two {x z t a0 a1 o0 s d : ℝ} (hx : 1 / 2 < x) (hx1 : x < 1) (hz : 0 < z) (ht1 : t < 1) (hk : t * x ≤ z)
    (hS : z ^ 3 < (x ^ 2 + z ^ 2) * (1 - x))
    (ht0 : 0 < t) (ha0 : (1 + t ^ 2) * a0 = -(t * d)) (ha1 : (1 + t ^ 2) * a1 = o0 - t * s)
    (ho : 0 ≤ o0) (h1 : 0 ≤ -(z * (o0 + a0) + (1 - x - x * t) * a1))
    (h2 : 0 ≤ -(z * (o0 + x * d + (x + x * t) * a0 - z * o0) + (1 - x - x * t) * (x * s + (x + x * t) * a1))) :
    o0 = 0 ∧ z * d + (1 - x - x * t) * s = 0 := by
  have hT : 0 < 1 + t ^ 2 := by positivity
  have hx0 : 0 < x := by linarith
  have e1 : (z * (1 + t ^ 2) + (1 - x - x * t)) * o0 ≤ t * (z * d + (1 - x - x * t) * s) := by
    linear_combination (1 + t ^ 2) * h1 - z * ha0 - (1 - x - x * t) * ha1
  have e2 : (z * (1 - z) * (1 + t ^ 2) + (1 - x - x * t) * (x + x * t)) * o0
      + x * (1 - t) * (z * d + (1 - x - x * t) * s) ≤ 0 := by
    linear_combination (1 + t ^ 2) * h2 - z * (x + x * t) * ha0 - (1 - x - x * t) * (x + x * t) * ha1
  have hC : 0 < x * z * (1 - t) + t * z * (1 - z) + x * (1 - x - x * t) := by
    have h3 : 0 ≤ (z - t * x) * (x * (1 - x) + x * z) := mul_nonneg (by linarith only [hk]) (by nlinarith only [hx, hx1, mul_pos hx0 hz])
    have h4 : 0 < t * ((x ^ 2 + z ^ 2) * (1 - x) - z ^ 3) := mul_pos ht0 (by linarith)
    have : 0 < z * (x * z * (1 - t) + t * z * (1 - z) + x * (1 - x - x * t)) := by linarith
    exact pos_of_mul_pos_right this hz.le
  have h3 : ((1 + t ^ 2) * (x * z * (1 - t) + t * z * (1 - z) + x * (1 - x - x * t))) * o0 ≤ 0 := by
    linear_combination x * (1 - t) * e1 + t * e2
  have ho0 : o0 = 0 := by
    refine le_antisymm ?_ ho
    by_contra hcon
    have := mul_pos (mul_pos hT hC) (not_le.1 hcon)
    linarith
  rw [ho0] at e1 e2
  have h5 : 0 < x * (1 - t) := mul_pos hx0 (by linarith)
  refine ⟨ho0, le_antisymm ?_ ?_⟩
  · by_contra hcon
    have := mul_pos h5 (not_le.1 hcon)
    linarith
  · by_contra hcon
    have := mul_neg_of_pos_of_neg ht0 (not_le.1 hcon)
    linarith

/-- The equations for the lengths and the angle, to first order. -/
theorem gram_limit {l : Filter Pt} [NeBot l] {P : Pt} (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) :
    (1 + P.t ^ 2) * P.a0 = -(P.t * P.d) ∧ P.b0 + (1 + P.t ^ 2) * P.a1 = -(P.t * P.s) ∧ P.b1 = 0 := by
  have h0 := lim_eq hl (by fun_prop) (hf.mono fun _ h => h.g00)
  have h1 := lim_eq hl (by fun_prop) (hf.mono fun _ h => h.g01)
  have h2 := lim_eq hl (by fun_prop) (hf.mono fun _ h => h.g11)
  simp only [Pt.G00, Pt.G01, Pt.G11, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0, Pt.u1, S.hb, S.hg,
    S.hmu] at h0 h1 h2
  have hT : (1 + P.t ^ 2) ≠ 0 := by positivity
  refine ⟨?_, mul_left_cancel₀ hT ?_, mul_left_cancel₀ (mul_ne_zero hT hT) ?_⟩
  · linear_combination (-1 / 2) * h0
  · linear_combination -h1
  · linear_combination (-1 / 2) * h2

/-! ## The leg -/

/-- The end of the edge `p₁` cannot move up. -/
theorem end_not_up (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hb : ∀ᶠ p : Pt in V, 0 ≤ p.b) : ∀ᶠ p : Pt in V, p.b1 ≤ 0 := by
  have hx := S.hx
  have hzt := mul_nonneg S.hz.le S.ht
  have hbot := row_bottom hl S hf hb
  have hpos1 := ev_pos hl (F := fun p => 1 - p.x - p.z * p.b) (by fun_prop) (by simp only [S.hb]; linarith only [S.hx1])
  have hpos2 := ev_pos hl (F := fun p => p.x + p.z * p.t) (by fun_prop) (by linarith)
  rcases V.em (fun p : Pt => 0 ≤ p.t) with ht | ht
  · filter_upwards [row_top hl S hf, row_left hl S hf ht, hbot, hpos1, hpos2] with p h1 h2 h3 h4 h5
    by_contra hcon
    push Not at hcon
    have := mul_nonneg h4.le h2.2
    have := mul_pos h5 (add_pos_of_nonneg_of_pos h3.1 hcon)
    linarith
  · have ht : ∀ᶠ p : Pt in V, p.t < 0 := ht.mono fun _ h => not_le.1 h
    filter_upwards [row_top hl S hf, row_side hl S hf ht, hbot, hpos1, hpos2, ht,
      ev_pos hl (F := fun p => 1 - p.b) (by fun_prop) (by simp only [S.hb]; norm_num)] with p h1 h2 h3 h4 h5 h6 h7
    by_contra hcon
    push Not at hcon
    have h8 := add_pos_of_nonneg_of_pos h3.1 hcon
    have h9 := mul_neg_of_neg_of_pos h6 h8
    have h10 : 0 < p.o0 + p.b0 := pos_of_mul_pos_right (by linarith only [h9, h2.1]) h7.le
    have := mul_pos h4 h10
    have := mul_pos h5 h8
    linarith

theorem leg_identity {Q q U0 U1 u1 K00 K11 g mu b0 b1 ρ : ℝ} (hρ : ρ ≠ 0)
    (h : q * U1 ^ 2 - Q * (2 * u1 * U1 + mu * u1 ^ 2) - (Q + mu * q) *
      (K00 * mu * b0 ^ 2 + 2 * (g * Q - U0 * U1) * b0 * (1 + mu * b1) + K11 * b1 * (2 + mu * b1)) = 0) :
    (Q + mu * q) * (K00 * (mu / ρ) * b0 ^ 2 + 2 * (-(-g / ρ) * Q + U0 * (-U1 / ρ)) * b0 * (1 + mu * b1))
      - (q * -U1 * (-U1 / ρ) + Q * u1 * (2 * (-U1 / ρ) - mu / ρ * u1))
      = (Q + mu * q) * (K11 * -b1 * (2 + mu * b1)) / ρ := by
  rw [eq_div_iff hρ]
  have e : ∀ a : ℝ, a / ρ = a * ρ⁻¹ := fun a => div_eq_mul_inv a ρ
  have h1 : ρ⁻¹ * ρ = 1 := inv_mul_cancel₀ hρ
  simp only [e]
  linear_combination -h + ((Q + mu * q) * (K00 * mu * b0 ^ 2 + 2 * (g * Q - U0 * U1) * b0 * (1 + mu * b1))
      - (q * U1 ^ 2 + Q * u1 * (-2 * U1 - mu * u1))) * h1

/-- The room for the edge `p₁`, from the equation for its length. The last three arguments are the ratios in `leg`. -/
def room (y : Pt × ℝ × ℝ × ℝ) : ℝ :=
  (y.1.Q + y.1.mu * y.1.q) * (y.1.K00 * y.2.2.1 * y.1.b0 ^ 2
      + 2 * (-y.2.2.2 * y.1.Q + y.1.U0 * y.2.1) * y.1.b0 * (1 + y.1.mu * y.1.b1))
    - (y.1.q * -y.1.U1 * y.2.1 + y.1.Q * y.1.u1 * (2 * y.2.1 - y.2.2.1 * y.1.u1))

theorem continuous_room : Continuous room := by unfold room; fun_prop

/-- **The leg.** The edge `p₁` is tilted by about `b ≥ 0` against the screen, and in the second pose its tilt is
smaller to first order (`s < 0`). Its shadow would be longer, but there is no room for that. -/
theorem leg (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hg : ∀ᶠ p : Pt in V, p.g ≤ 0) (hb : ∀ᶠ p : Pt in V, 0 ≤ p.b) (hb0 : P.b0 = 0) (ho1 : P.o1 = 0)
    (ha1 : (1 + P.t ^ 2) * P.a1 = -(P.t * P.s)) (hs : P.s < 0) : False := by
  have hb1 : P.b1 = 0 := (gram_limit hl S hf).2.2
  have ht1 := S.t_lt_one
  have hx := S.hx
  have hz := S.hz
  have ht0 := S.ht
  have hzt := mul_nonneg hz.le ht0
  have hbot := row_bottom hl S hf hb
  have hb1' := end_not_up V hl S hf hb
  -- the three ratios
  let ρ : Pt → ℝ := fun p => -p.U1 + p.mu
  have hβ : ∀ᶠ p : Pt in V, 0 < 1 - p.t ∧ p.b ≤ -p.U1 ∧ (1 - p.t) * (-p.g) ≤ -p.U1 := by
    filter_upwards [hg, hb, ev_pos hl (F := fun p => 1 - p.t) (by fun_prop) (by linarith only [ht1])] with p h1 h2 h3
    have := mul_nonneg h3.le (neg_nonneg.2 h1)
    simp only [Pt.U1]
    exact ⟨h3, by linarith only [this], by linarith⟩
  have hρ : ∀ᶠ p : Pt in V, 0 < ρ p := by
    filter_upwards [hβ, hf, hb] with p h1 h2 h3
    have := h2.mu_pos
    simp only [ρ]; linarith [h1.2.1]
  have hπ : ∀ᶠ p : Pt in V, -p.U1 / ρ p ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hβ, hf, hb, hρ] with p h1 h2 h3 h4
    refine ⟨div_nonneg (by linarith only [h3, h1.2.1]) h4.le, (div_le_one h4).2 ?_⟩
    have := h2.mu_pos
    simp only [ρ]; linarith only [this]
  have hr : ∀ᶠ p : Pt in V, p.mu / ρ p ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hβ, hf, hb, hρ] with p h1 h2 h3 h4
    refine ⟨div_nonneg h2.mu_pos.le h4.le, (div_le_one h4).2 ?_⟩
    simp only [ρ]; linarith [h1.2.1]
  have hγ : ∀ᶠ p : Pt in V, -p.g / ρ p ∈ Set.Icc (0 : ℝ) (2 / (1 - P.t)) := by
    filter_upwards [hβ, hf, hg, hρ,
      ev_pos hl (F := fun p => 1 - p.t - (1 - P.t) / 2) (by fun_prop) (by linarith)] with p h1 h2 h3 h4 h5
    refine ⟨div_nonneg (by linarith) h4.le, ?_⟩
    rw [div_le_div_iff₀ h4 (by linarith)]
    have := h2.mu_pos
    have := mul_nonneg h5.le (neg_nonneg.2 h3)
    simp only [ρ]; linarith [h1.2.2]
  obtain ⟨π, hπ0, lπ⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map fun p => -p.U1 / ρ p) hπ
  obtain ⟨r, hr0, lr⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map fun p => p.mu / ρ p) hr
  obtain ⟨γ, -, lγ⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map fun p => -p.g / ρ p) hγ
  have L : Tendsto (fun p : Pt => (p, -p.U1 / ρ p, p.mu / ρ p, -p.g / ρ p)) V (𝓝 (P, π, r, γ)) :=
    (show Tendsto id (V : Filter Pt) (𝓝 P) from hl).prodMk_nhds
      ((show Tendsto _ (V : Filter Pt) (𝓝 π) from lπ).prodMk_nhds
        ((show Tendsto _ (V : Filter Pt) (𝓝 r) from lr).prodMk_nhds lγ))
  -- their sum
  have e0 : π + r = 1 := by
    have hF : Continuous fun y : Pt × ℝ × ℝ × ℝ => y.2.1 + y.2.2.1 := by fun_prop
    refine tendsto_nhds_unique ((hF.tendsto _).comp L) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hρ] with p h
    simp only [Function.comp_apply]
    rw [← add_div]; exact (div_self h.ne').symm
  -- `p₂` stays above the lowest edge
  have e1 : 0 ≤ π + r * (P.o1 + (P.t + P.mu * P.d) * P.a1 + P.s + (P.b + P.mu * P.s) * P.b1) := by
    have hF : Continuous fun y : Pt × ℝ × ℝ × ℝ => y.2.1 + y.2.2.1 *
      (y.1.o1 + (y.1.t + y.1.mu * y.1.d) * y.1.a1 + y.1.s + (y.1.b + y.1.mu * y.1.s) * y.1.b1) := by fun_prop
    refine ge_of_tendsto ((hF.tendsto _).comp L) ?_
    filter_upwards [hρ, hβ, hbot] with p h h1 h2
    simp only [Function.comp_apply]
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_nonneg (by linarith [h1.2.1, h2.2.2]) h.le
  -- the length of the edge
  have e2 : 0 ≤ room (P, π, r, γ) := by
    refine ge_of_tendsto ((continuous_room.tendsto _).comp L) ?_
    have hT : 0 < 1 + P.t ^ 2 := by positivity
    filter_upwards [hρ, hf, hb1',
      ev_pos hl (F := fun p => p.Q + p.mu * p.q) (by fun_prop) (by simp only [Pt.Q, S.hb, S.hg, S.hmu]; linarith),
      ev_pos hl (F := fun p => p.K11) (by fun_prop) (by simp only [Pt.K11, Pt.U1, Pt.Q, S.hb, S.hg]; linarith),
      ev_pos hl (F := fun p => 2 + p.mu * p.b1) (by fun_prop) (by simp only [S.hmu]; linarith)] with p h h1 h2 h3 h4 h5
    have h6 := h1.g11
    have h7 : 0 ≤ (p.Q + p.mu * p.q) * (p.K11 * -p.b1 * (2 + p.mu * p.b1)) :=
      mul_nonneg h3.le (mul_nonneg (mul_nonneg h4.le (by linarith)) h5.le)
    simp only [Function.comp_apply, room]
    rw [leg_identity h.ne' h6]
    exact div_nonneg h7 h.le
  simp only [room, Pt.Q, Pt.U1, Pt.u1, S.hb, S.hg, S.hmu, hb0] at e1 e2
  have hT : 0 < 1 + P.t ^ 2 := by positivity
  have e3 : 2 * π + r * P.s ≤ 0 := by
    by_contra hcon
    have := mul_pos (mul_pos hT (neg_pos.2 hs)) (not_le.1 hcon)
    linarith
  have e4 : 0 ≤ (1 + P.t ^ 2) * π + r * P.s := by
    have := mul_nonneg hT.le e1
    rw [ho1] at this
    linear_combination this + r * P.t * ha1
  have h1 : 0 < 1 - P.t ^ 2 := by nlinarith only [ht1, ht0]
  have h2 : π = 0 := by
    refine le_antisymm ?_ hπ0.1
    by_contra hcon
    have := mul_pos h1 (not_le.1 hcon)
    linarith
  rw [h2] at e0 e4
  rw [show r = 1 by linarith only [e0]] at e4
  linarith

/-! ## The cases -/

/-- No motion has norm `1` and all components zero. -/
theorem norm_limit {l : Filter Pt} [NeBot l] {P : Pt} (hl : l ≤ 𝓝 P) (hf : ∀ᶠ p in l, Fit p) (h0 : P.a0 = 0)
    (h1 : P.a1 = 0) (h2 : P.b0 = 0) (h3 : P.b1 = 0) (h4 : P.s = 0) (h5 : P.d = 0) (h6 : P.o0 = 0) (h7 : P.o1 = 0) :
    False := by
  have := lim_eq hl (F := fun p => |p.a0| + |p.a1| + |p.b0| + |p.b1| + |p.s| + |p.d| + |p.o0| + |p.o1| - 1)
    (by fun_prop) (hf.mono fun p h => by have := h.norm; linarith only [this])
  simp [h0, h1, h2, h3, h4, h5, h6, h7] at this

/-- The right side of the outline. If the other sides leave only the offset `o0` and a turn of the same size, both
vanish, and the change of the view lies on a ray. -/
theorem right_limit (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (ho0 : 0 ≤ P.o0) (ho1 : P.o1 = 0) (hb0 : P.b0 = -P.o0) (ha1 : 0 ≤ P.a1) :
    P.o0 = 0 ∧ (0 < P.t → P.s < 0) ∧ (P.t = 0 → P.x * P.d + (1 - P.x) * P.s ≤ 0) := by
  obtain ⟨g0, g1, g2⟩ := gram_limit hl S hf
  have hx := S.hx
  have hz := S.hz
  have ht := S.ht
  have hx1 := S.hx1
  have g1' : (1 + P.t ^ 2) * P.a1 = P.o0 - P.t * P.s := by linarith only [hb0, g1]
  -- a change with `s = 0` on the ray is zero
  have fin : P.o0 = 0 → 0 < P.t → (P.s = 0 → P.d = 0) → P.s < 0 := by
    intro h0 ht h1
    have hT : 0 < 1 + P.t ^ 2 := by positivity
    have h2 : P.t * P.s ≤ 0 := by have := mul_nonneg hT.le ha1; linarith
    have h3 : P.s ≤ 0 := by
      by_contra hcon
      have := mul_pos ht (not_le.1 hcon)
      linarith only [h2, this]
    refine lt_of_le_of_ne h3 fun h4 => ?_
    have h5 := h1 h4
    rw [h5] at g0
    rw [h4, h0] at g1'
    refine norm_limit hl hf ?_ ?_ (by rw [hb0, h0, neg_zero]) g2 h4 h5 h0 ho1
    · exact (mul_eq_zero.1 (g0.trans (by ring))).resolve_left hT.ne'
    · exact (mul_eq_zero.1 (g1'.trans (by ring))).resolve_left hT.ne'
  rcases V.em (fun p : Pt => 0 ≤ p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.x + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.z + p.x * p.b))) with hc | hc
  · obtain ⟨htr, hr⟩ := row_right_one hl S hf hc
    have r0 := lim_nonneg hl (by fun_prop) (hr.mono fun _ h => h.1)
    have r5 := lim_nonneg hl (by fun_prop) (hr.mono fun _ h => h.2)
    simp only [S.hb, S.hmu, ho1, hb0, g2] at r0 r5
    have hk : P.t * P.x < P.z := by
      have h1 := S.hk
      have h2 : P.t * (P.x + P.z) * P.x ≤ (1 - P.x) * P.x := mul_le_mul_of_nonneg_right htr (by linarith)
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by linarith only [hx, hz, hx1] : 0 ≤ P.x + P.z)
      linarith only [h1, h2, this]
    have hq : P.z * P.t < 1 - P.x := by
      rcases ht.eq_or_lt with h | h
      · rw [← h]; linarith only [hx1]
      · have := mul_pos h (by linarith : 0 < P.x)
        linarith
    obtain ⟨h1, h2, h3⟩ := ray_one hx hx1 hz hk ht hq g0 g1' ho0 (by linarith) (by linarith)
    refine ⟨h1, fun htp => fin h1 htp fun h4 => ?_, fun h4 => by rw [h4] at h2; linarith⟩
    have h5 := nonneg_of_mul_nonneg_right h3 htp
    rw [h4] at h2 h5
    have : P.x * P.d = 0 := by linarith only [h2, h5]
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  · obtain ⟨htr, hr⟩ := row_right_two hl S hf (hc.mono fun _ h => not_le.1 h)
    have r0 := lim_nonneg hl (by fun_prop) (hr.mono fun _ h => h.1)
    have r4 := lim_nonneg hl (by fun_prop) (hr.mono fun _ h => h.2)
    simp only [S.hb, S.hmu, ho1, hb0, g2] at r0 r4
    have htp : 0 < P.t := by
      rcases ht.eq_or_lt with h | h
      · rw [← h] at htr; linarith
      · exact h
    obtain ⟨h1, h2⟩ := ray_two hx hx1 hz S.t_lt_one S.htz S.hS htp g0 g1' ho0 (by linarith) (by linarith)
    refine ⟨h1, fun htp => fin h1 htp fun h4 => ?_, fun h4 => absurd h4 htp.ne'⟩
    rw [h4] at h2
    exact (mul_eq_zero.1 (show P.z * P.d = 0 by linarith)).resolve_left hz.ne'

/-- The upper corner: its two edges and the lower end of the edge `p₁`. -/
theorem top_limit {l : Filter Pt} [NeBot l] {P : Pt} (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p) (ho1 : 0 ≤ P.o1)
    (h : 0 ≤ P.o0 + P.b0) : P.o1 = 0 ∧ P.b0 = -P.o0 := by
  have h1 := lim_nonneg hl (by fun_prop) (row_top hl S hf)
  simp only [S.hb, (gram_limit hl S hf).2.2] at h1
  have hx := S.hx
  have hx1 : 0 < 1 - P.x := by linarith only [S.hx1]
  have h2 : 0 < P.x + P.z * P.t := by have := mul_nonneg S.hz.le S.ht; linarith
  have h3 := mul_nonneg hx1.le h
  have h4 := mul_nonneg h2.le ho1
  refine ⟨le_antisymm ?_ ho1, ?_⟩
  · by_contra hcon
    have := mul_pos h2 (not_le.1 hcon)
    linarith only [h1, h3, this]
  · have : P.o0 + P.b0 ≤ 0 := by
      by_contra hcon
      have := mul_pos hx1 (not_le.1 hcon)
      linarith only [h1, h4, this]
    linarith only [h, this]

theorem Shape.swap {P : Pt} (S : Shape P) (ht : P.t = 0) : Shape P.swap where
  hx := S.hx
  hx1 := S.hx1
  hz := S.hz
  hzx := S.hzx
  hk := S.hk
  hS := S.hS
  ht := by rw [Pt.swap_t, S.hb]
  htz := by rw [Pt.swap_t, S.hb, zero_mul]; exact S.hz.le
  hb := ht
  hg := S.hg
  hmu := S.hmu

theorem tendsto_swap {V : Ultrafilter Pt} {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) :
    ((V.map Pt.swap : Ultrafilter Pt) : Filter Pt) ≤ 𝓝 P.swap :=
  (Pt.continuous_swap.tendsto P).mono_left hl

/-- The shadow of `p₂` lies in the corner of the two edges `p₀` and `p₁`. -/
theorem no_fit_inside (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hg : ∀ᶠ p : Pt in V, p.g ≤ 0) (hb : ∀ᶠ p : Pt in V, 0 ≤ p.b) (ht : ∀ᶠ p : Pt in V, 0 ≤ p.t) : False := by
  obtain ⟨g0, g1, g2⟩ := gram_limit hl S hf
  have hL := row_left hl S hf ht
  have hB := row_bottom hl S hf hb
  have o0 := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.1)
  have o0b := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.2)
  have o1 := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.1)
  have o1a := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.2.1)
  obtain ⟨t1, t2⟩ := top_limit hl S hf o1 o0b
  rw [t1, zero_add] at o1a
  obtain ⟨r1, r2, r3⟩ := right_limit V hl S hf o0 t1 t2 o1a
  have hb0 : P.b0 = 0 := by rw [t2, r1, neg_zero]
  have ha1 : (1 + P.t ^ 2) * P.a1 = -(P.t * P.s) := by linarith only [g1, o0, o0b, t2, r1]
  rcases S.ht.eq_or_lt with h0 | h0
  swap
  · exact leg V hl S hf hg hb hb0 t1 ha1 (r2 h0)
  have h0 := h0.symm
  by_cases hs : P.s < 0
  · exact leg V hl S hf hg hb hb0 t1 ha1 hs
  have a00 : P.a0 = 0 := by rw [h0] at g0; linarith
  have a10 : P.a1 = 0 := by rw [h0] at ha1; linarith
  by_cases hd : P.d < 0
  · refine leg (V.map Pt.swap) (tendsto_swap hl) (S.swap h0) (hf.mono fun _ h => h.swap) hg ht a10 r1 ?_ hd
    simp [hb0, S.hb]
  · have h1 := r3 h0
    push Not at hs hd
    have hx := S.hx
    have hx1 : 0 < 1 - P.x := by linarith only [S.hx1]
    have h2 := mul_nonneg (by linarith only [hx, hx1] : 0 ≤ P.x) hd
    have h3 := mul_nonneg hx1.le hs
    exact norm_limit hl hf a00 a10 hb0 g2 ((mul_eq_zero.1 (by linarith only [h1, h2, h3] : (1 - P.x) * P.s = 0)).resolve_left hx1.ne')
      ((mul_eq_zero.1 (by linarith only [h1, h2, h3] : P.x * P.d = 0)).resolve_left (by linarith)) r1 t1

/-- The end `t = 0`: the shadow of `p₂` is outside the edge `p₁`, but not outside `p₀`. -/
theorem no_fit_side (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hg : ∀ᶠ p : Pt in V, p.g ≤ 0) (hb : ∀ᶠ p : Pt in V, 0 ≤ p.b) (ht : ∀ᶠ p : Pt in V, p.t < 0) : False := by
  obtain ⟨g0, g1, g2⟩ := gram_limit hl S hf
  have h0 : P.t = 0 := by
    have := lim_nonneg hl (F := fun p => -p.t) (by fun_prop) (ht.mono fun p h => by linarith)
    linarith [S.ht]
  have hL := row_side hl S hf ht
  have hB := row_bottom hl S hf hb
  have o0b := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.1)
  have o0d := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.2)
  have o1 := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.1)
  have o1a := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.2.1)
  simp only [S.hb, h0, S.hmu] at o0b o0d
  rw [h0] at g0 g1
  obtain ⟨t1, t2⟩ := top_limit hl S hf o1 (by linarith)
  rw [t1, zero_add] at o1a
  obtain ⟨r1, -, r3⟩ := right_limit V hl S hf (by linarith) t1 t2 o1a
  have h1 := r3 h0
  have hb0 : P.b0 = 0 := by rw [t2, r1, neg_zero]
  have hd : 0 ≤ P.d := by linarith
  have hx := S.hx
  have hx1 : 0 < 1 - P.x := by linarith only [S.hx1]
  have h2 := mul_nonneg (by linarith : 0 ≤ P.x) hd
  rcases lt_or_ge P.s 0 with hs | hs
  · exact leg V hl S hf hg hb hb0 t1 (by rw [h0]; linarith only [g1, o1a, o0b, r1]) hs
  · have h3 := mul_nonneg hx1.le hs
    exact norm_limit hl hf (by linarith) (by linarith only [g1, o1a, o0b, r1]) hb0 g2
      ((mul_eq_zero.1 (by linarith only [h1, h2, h3] : (1 - P.x) * P.s = 0)).resolve_left hx1.ne')
      ((mul_eq_zero.1 (by linarith : P.x * P.d = 0)).resolve_left (by linarith)) r1 t1

/-- The shadow of `p₂` is below the edge `p₀`, away from the end `t = 0`. -/
theorem no_fit_below (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hb : ∀ᶠ p : Pt in V, p.b < 0) (h0 : 0 < P.t) : False := by
  obtain ⟨g0, g1, g2⟩ := gram_limit hl S hf
  have ht : ∀ᶠ p : Pt in V, 0 ≤ p.t := (ev_pos hl (F := fun p => p.t) (by fun_prop) h0).mono fun _ h => h.le
  have hL := row_left hl S hf ht
  have hA := row_apex hl S hf hb h0
  have hB := row_low hl S hf hb
  have o0 := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.1)
  have o0b := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.2)
  have o1 := lim_nonneg hl (by fun_prop) (hA.mono fun _ h => h.1)
  have o1s := lim_nonneg hl (by fun_prop) (hA.mono fun _ h => h.2)
  have o1a := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.1)
  simp only [S.hb, S.hmu, zero_mul, sub_zero, add_zero] at o1 o1s o1a
  obtain ⟨t1, t2⟩ := top_limit hl S hf (nonneg_of_mul_nonneg_right o1 h0) o0b
  rw [t1, zero_add] at o1a o1s
  obtain ⟨r1, r2, -⟩ := right_limit V hl S hf o0 t1 t2
    (nonneg_of_mul_nonneg_right o1a (by linarith [S.t_lt_one]))
  have hs := r2 h0
  have h1 := nonneg_of_mul_nonneg_right o1s h0
  have h2 := mul_nonneg (by positivity : 0 ≤ 1 + P.t ^ 2) h1
  have h3 : (1 + P.t ^ 2) * P.a1 = -(P.t * P.s) := by linarith only [g1, o0b, o1s, o1a, r1, hs, h1]
  have h4 : 0 ≤ P.s := by linear_combination h2 + P.t * h3
  linarith only [g1, o0b, o1s, o1a, r1, hs, h1]

/-- The end `t = 0`: the shadow of `p₂` is outside both edges, and the apex is inside the outline. -/
theorem no_fit_outside (V : Ultrafilter Pt) {P : Pt} (hl : (V : Filter Pt) ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p : Pt in V, Fit p)
    (hb : ∀ᶠ p : Pt in V, p.b < 0) (ht : ∀ᶠ p : Pt in V, p.t < 0) : False := by
  obtain ⟨g0, g1, g2⟩ := gram_limit hl S hf
  have h0 : P.t = 0 := by
    have := lim_nonneg hl (F := fun p => -p.t) (by fun_prop) (ht.mono fun p h => by linarith)
    linarith only [this, S.ht]
  have hx := S.hx
  have hz := S.hz
  have hx1 : 0 < 1 - P.x := by linarith only [S.hx1]
  have hL := row_side hl S hf ht
  have hB := row_low hl S hf hb
  have c1 := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.1)
  have c2 := lim_nonneg hl (by fun_prop) (hL.mono fun _ h => h.2)
  have c3 := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.1)
  have c4 := lim_nonneg hl (by fun_prop) (hB.mono fun _ h => h.2)
  have c5 := lim_nonneg hl (by fun_prop) (row_top hl S hf)
  have hc : ∀ᶠ p : Pt in V, 0 ≤ p.x + p.z * p.b - ((p.x + p.z * p.b) * (p.x + p.x * p.t)
      + (1 - p.x - p.z * p.t) * (p.z + p.x * p.b)) :=
    (ev_pos hl (by fun_prop) (by simp only [S.hb, h0]; linarith only [mul_pos hx1 (sub_pos.2 S.zltx)])).mono
      fun _ h => h.le
  have hR := (row_right_one hl S hf hc).2
  have c6 := lim_nonneg hl (by fun_prop) (hR.mono fun _ h => h.1)
  have c7 := lim_nonneg hl (by fun_prop) (hR.mono fun _ h => h.2)
  simp only [S.hb, h0, S.hmu, g2] at g0 g1 c1 c2 c3 c4 c5 c6 c7
  have a0 : P.a0 = 0 := by linarith
  have a1 : P.a1 = -P.b0 := by linarith only [g1]
  rw [a0, a1] at c6 c7
  rw [a1] at c3
  have x0 : 0 < P.x := by linarith
  have d1 : 0 ≤ P.o0 + P.b0 := by linarith
  have d3 : 0 ≤ P.o1 - P.b0 := by linarith
  have e1 : P.o1 ≤ 0 := by
    by_contra hcon
    have := mul_pos x0 (not_le.1 hcon)
    have := mul_nonneg hx1.le d1
    linarith
  have e2 : P.o0 ≤ 0 := by
    by_contra hcon
    have := mul_pos x0 (not_le.1 hcon)
    have := mul_nonneg hx1.le d3
    linarith
  have b00 : P.b0 = 0 := by linarith
  have o00 : P.o0 = 0 := by linarith
  have o10 : P.o1 = 0 := by linarith
  rw [b00, o00, o10] at c7
  have hd : 0 ≤ P.d := by linarith
  have hs : 0 ≤ P.s := by linarith
  have h2 := mul_nonneg (mul_nonneg x0.le hz.le) hd
  have h3 := mul_nonneg (mul_nonneg hx1.le hz.le) hs
  exact norm_limit hl hf a0 (by linarith only [g1, c1, c3, e1, e2]) b00 g2
    ((mul_eq_zero.1 (by linarith only [c7, h2, h3] : (1 - P.x) * P.z * P.s = 0)).resolve_left (mul_pos hx1 hz).ne')
    ((mul_eq_zero.1 (by linarith only [c7, h2, h3] : P.x * P.z * P.d = 0)).resolve_left (mul_pos x0 hz).ne') o00 o10

/-- **No fit near the arc.** The parameters of two different poses with one shadow inside the other, with `g ≤ 0`, do
not accumulate at the arc. -/
theorem no_fit {l : Filter Pt} [NeBot l] {P : Pt} (hl : l ≤ 𝓝 P) (S : Shape P) (hf : ∀ᶠ p in l, Fit p)
    (hg : ∀ᶠ p in l, p.g ≤ 0) : False := by
  have hV : (Ultrafilter.of l : Filter Pt) ≤ l := Ultrafilter.of_le l
  have hl := hV.trans hl
  have hf := hf.filter_mono hV
  have hg := hg.filter_mono hV
  rcases (Ultrafilter.of l).em (fun p : Pt => 0 ≤ p.b) with hb | hb <;>
    rcases (Ultrafilter.of l).em (fun p : Pt => 0 ≤ p.t) with ht | ht
  · exact no_fit_inside _ hl S hf hg hb ht
  · exact no_fit_side _ hl S hf hg hb (ht.mono fun _ h => not_le.1 h)
  · have hb : ∀ᶠ p : Pt in (Ultrafilter.of l : Filter Pt), p.b < 0 := hb.mono fun _ h => not_le.1 h
    rcases S.ht.eq_or_lt with h0 | h0
    · exact no_fit_side ((Ultrafilter.of l).map Pt.swap) (tendsto_swap hl) (S.swap h0.symm)
        (hf.mono fun _ h => h.swap) hg ht hb
    · exact no_fit_below _ hl S hf hb h0
  · exact no_fit_outside _ hl S hf (hb.mono fun _ h => not_le.1 h) (ht.mono fun _ h => not_le.1 h)

end ArcCap
