module

public import MinimalityExtra.ShearInThePentagon
public import MinimalityExtra.ObliqueBox

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Minimality

/-!
# Boxes, and seven points near an oblique box without a corner, are locally Rupert

`A B C` are three mutually orthogonal vectors and the view is `u = A + 6 B + 12 C`. The screen coordinates of
`y0 A + y1 B + y2 C` are `(6 y0 - y1, 2 y1 - y2)`. The corners `C`, `A + C`, `A`, `A + B`, `B`, `B + C` of the box
spanned by `A B C` are seen as a hexagon with three peaks, and the corner `0` is inside it. One rigid motion moves all six
corners strictly into the hexagon. The margins are large enough for skew coordinates and errors.

## Main results
- `boxesAreLocallyRupertAlongOneView`
- `sevenPointsNearObliqueBoxAreLocallyRupert`
-/

namespace MinimalityExtra

namespace BoxNear

open ShearInThePentagon

/-! ### A corner and a point inside, and the free motion -/

/-- `cur` is a corner between `prev` and `next` of the screen, and the velocity `v` points into the angle. -/
def Corner (prev cur next v : ℝ × ℝ) : Prop :=
  0 < cr (next - cur) (prev - cur) ∧ 0 < cr (next - cur) v ∧ 0 < cr (cur - prev) v

/-- `p` is inside the triangle `a b c`. -/
def Inside (a b c p : ℝ × ℝ) : Prop :=
  0 < cr (b - a) (p - a) ∧ 0 < cr (c - b) (p - b) ∧ 0 < cr (a - c) (p - c)

/-- A linear form which is not zero and is largest at a corner decreases along an inward velocity. -/
theorem corner_neg {prev cur next v : ℝ × ℝ} (h : Corner prev cur next v) {α β : ℝ} (ne : α ≠ 0 ∨ β ≠ 0)
    (h0 : α * prev.1 + β * prev.2 ≤ α * cur.1 + β * cur.2) (h1 : α * next.1 + β * next.2 ≤ α * cur.1 + β * cur.2) :
    α * v.1 + β * v.2 < 0 := by
  obtain ⟨c0, c1, c2⟩ := h
  have c2' : 0 < cr v (prev - cur) := by
    have e : cr v (prev - cur) = cr (cur - prev) v := by simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
    rw [e]; exact c2
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ, F = fun w => α * w.1 + β * w.2 := ⟨_, rfl⟩
  have key : cr (next - cur) (prev - cur) * F v =
      cr v (prev - cur) * F (next - cur) + cr (next - cur) v * F (prev - cur) := by
    simp only [hF, cr, Prod.fst_sub, Prod.snd_sub]; ring
  have f0 : F (prev - cur) ≤ 0 := by simp only [hF, Prod.fst_sub, Prod.snd_sub]; linarith
  have f1 : F (next - cur) ≤ 0 := by simp only [hF, Prod.fst_sub, Prod.snd_sub]; linarith
  have t0 := mul_nonpos_of_nonneg_of_nonpos c1.le f0
  have t1 := mul_nonpos_of_nonneg_of_nonpos c2'.le f1
  have goal : F v < 0 := by
    by_contra hv
    have t := mul_nonneg c0.le (not_lt.1 hv)
    have z0 : F (prev - cur) = 0 := by
      refine (mul_eq_zero.1 (show cr (next - cur) v * F (prev - cur) = 0 by linarith)).resolve_left c1.ne'
    have z1 : F (next - cur) = 0 := by
      refine (mul_eq_zero.1 (show cr v (prev - cur) * F (next - cur) = 0 by linarith)).resolve_left c2'.ne'
    simp only [hF] at z0 z1
    have a0 : α * cr (next - cur) (prev - cur) = 0 := by
      simp only [cr]; linear_combination (prev - cur).2 * z1 - (next - cur).2 * z0
    have b0 : β * cr (next - cur) (prev - cur) = 0 := by
      simp only [cr]; linear_combination (next - cur).1 * z0 - (prev - cur).1 * z1
    rcases ne with n | n
    · exact n ((mul_eq_zero.1 a0).resolve_right c0.ne')
    · exact n ((mul_eq_zero.1 b0).resolve_right c0.ne')
  simpa only [hF] using goal

/-- A linear form which is not zero is not largest at a point inside a triangle. -/
theorem inside_not_top {a b c p : ℝ × ℝ} (h : Inside a b c p) {α β : ℝ} (ne : α ≠ 0 ∨ β ≠ 0)
    (ha : α * a.1 + β * a.2 ≤ α * p.1 + β * p.2) (hb : α * b.1 + β * b.2 ≤ α * p.1 + β * p.2)
    (hc : α * c.1 + β * c.2 ≤ α * p.1 + β * p.2) : False := by
  obtain ⟨c1, c2, c3⟩ := h
  have key : cr (b - a) (p - a) * (α * (c.1 - p.1) + β * (c.2 - p.2)) +
      cr (c - b) (p - b) * (α * (a.1 - p.1) + β * (a.2 - p.2)) +
      cr (a - c) (p - c) * (α * (b.1 - p.1) + β * (b.2 - p.2)) = 0 := by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have t1 := mul_nonpos_of_nonneg_of_nonpos c1.le (show α * (c.1 - p.1) + β * (c.2 - p.2) ≤ 0 by linarith)
  have t2 := mul_nonpos_of_nonneg_of_nonpos c2.le (show α * (a.1 - p.1) + β * (a.2 - p.2) ≤ 0 by linarith)
  have t3 := mul_nonpos_of_nonneg_of_nonpos c3.le (show α * (b.1 - p.1) + β * (b.2 - p.2) ≤ 0 by linarith)
  have z1 : α * (c.1 - p.1) + β * (c.2 - p.2) = 0 :=
    (mul_eq_zero.1 (show cr (b - a) (p - a) * (α * (c.1 - p.1) + β * (c.2 - p.2)) = 0 by linarith)).resolve_left c1.ne'
  have z2 : α * (a.1 - p.1) + β * (a.2 - p.2) = 0 :=
    (mul_eq_zero.1 (show cr (c - b) (p - b) * (α * (a.1 - p.1) + β * (a.2 - p.2)) = 0 by linarith)).resolve_left c2.ne'
  have z3 : α * (b.1 - p.1) + β * (b.2 - p.2) = 0 :=
    (mul_eq_zero.1 (show cr (a - c) (p - c) * (α * (b.1 - p.1) + β * (b.2 - p.2)) = 0 by linarith)).resolve_left c3.ne'
  have area : cr (b - a) (c - a) = cr (b - a) (p - a) + cr (c - b) (p - b) + cr (a - c) (p - c) := by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]; ring
  have pos : 0 < cr (b - a) (c - a) := by rw [area]; positivity
  have a0 : α * cr (b - a) (c - a) = 0 := by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]
    linear_combination (c.2 - a.2) * (z3 - z2) - (b.2 - a.2) * (z1 - z2)
  have b0 : β * cr (b - a) (c - a) = 0 := by
    simp only [cr, Prod.fst_sub, Prod.snd_sub]
    linear_combination (b.1 - a.1) * (z1 - z2) - (c.1 - a.1) * (z3 - z2)
  rcases ne with n | n
  · exact n ((mul_eq_zero.1 a0).resolve_right pos.ne')
  · exact n ((mul_eq_zero.1 b0).resolve_right pos.ne')

/-- The rigid motion of `hasMotionForScreen` moves every extreme vertex strictly inwards at the view `u`, and the solid is
locally Rupert. -/
theorem free_motion {n : ℕ} (x : Fin n → ℝ³) (o : Fin n) (P Q u : ℝ³) (hD : Minimality.det3 P Q u ≠ 0)
    (S v : Fin n → ℝ × ℝ) (μ : Fin n → ℝ)
    (hS : ∀ m, x m - x o = (S m).1 • P + (S m).2 • Q + μ m • u) (a1 b2 s M τ : ℝ)
    (h1 : ∀ m, (v m).1 = a1 - M * ⟪x m - x o, u⟫ - s * ⟪Q, x m - x o⟫)
    (h2 : ∀ m, (v m).2 = τ + b2 * ⟪x m - x o, u⟫ + s * ⟪P, x m - x o⟫)
    (h : ∀ m, (∃ m0 m1, Corner (S m0) (S m) (S m1) (v m)) ∨ ∃ a b c, Inside (S a) (S b) (S c) (S m)) :
    (∃ ω τ' : ℝ³, ∀ d : ℝ³, ⟪d, u⟫ = 0 → d ≠ 0 → ∀ i, (∀ j, ⟪d, x j⟫ ≤ ⟪d, x i⟫) →
        ⟪d, Minimality.cross ω (x i) + τ'⟫ < 0) ∧ IsLocallyRupert (Finset.univ.image x) := by
  refine ⟨?_, hasMotionForScreen x o P Q u hD S v μ hS a1 b2 s M τ h1 h2 h⟩
  set ω := (-b2) • Minimality.cross Q u + (-M) • Minimality.cross u P + s • Minimality.cross P Q with hω
  refine ⟨ω, (a1 • P + τ • Q) - Minimality.cross ω (x o), fun d du d0 i top => ?_⟩
  have vel : Minimality.cross ω (x i) + ((a1 • P + τ • Q) - Minimality.cross ω (x o))
      = Minimality.cross ω (x i - x o) + (a1 • P + τ • Q) := by
    rw [cross_minus]; abel
  rw [vel]
  obtain ⟨w, hw⟩ : ∃ w, w = Minimality.cross ω (x i - x o) + (a1 • P + τ • Q) := ⟨_, rfl⟩
  rw [← hw]
  obtain ⟨e1, e2⟩ := velocity P Q u (x i - x o) a1 b2 s M τ
  rw [← hω, ← hw, ← h1 i] at e1
  rw [← hω, ← hw, ← h2 i] at e2
  have cramer : ∀ w : ℝ³, Minimality.det3 P Q u * ⟪d, w⟫ =
      Minimality.det3 w Q u * ⟪d, P⟫ + Minimality.det3 P w u * ⟪d, Q⟫ + Minimality.det3 P Q w * ⟪d, u⟫ := fun w => by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have dw : ⟪d, w⟫ = ⟪d, P⟫ * (v i).1 + ⟪d, Q⟫ * (v i).2 := by
    refine mul_left_cancel₀ hD ?_
    rw [cramer w, du, e1, e2]; ring
  have ne : ⟪d, P⟫ ≠ 0 ∨ ⟪d, Q⟫ ≠ 0 := by
    by_contra c
    push Not at c
    have z : ⟪d, d⟫ = 0 := by
      have := cramer d
      rw [c.1, c.2, du] at this
      exact (mul_eq_zero.1 (this.trans (by ring))).resolve_left hD
    exact d0 (inner_self_eq_zero.1 z)
  have form : ∀ j, ⟪d, P⟫ * (S j).1 + ⟪d, Q⟫ * (S j).2 ≤ ⟪d, P⟫ * (S i).1 + ⟪d, Q⟫ * (S i).2 := fun j => by
    have e : ∀ k, ⟪d, x k⟫ - ⟪d, x o⟫ = ⟪d, P⟫ * (S k).1 + ⟪d, Q⟫ * (S k).2 := fun k => by
      rw [← inner_sub_right, hS k, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, du]
      ring
    have := top j
    have := e i
    have := e j
    linarith
  rw [dw]
  rcases h i with ⟨m0, m1, c⟩ | ⟨a, b, c, k⟩
  · exact corner_neg c ne (form m0) (form m1)
  · exact (inside_not_top k ne (form a) (form b) (form c)).elim

/-! ### The numbers -/

/-- A product of two bounded numbers. -/
theorem abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have h : |a * b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  exact abs_le.1 h

/-- The first velocity component about the center. -/
def vF (r y0 y1 y2 : ℝ) : ℝ := r * y0 + 6 * y1 + 3 * y2

/-- The second velocity component about the center. -/
noncomputable def vD (r s y0 y1 y2 : ℝ) : ℝ := (-2 * r + 8 / 3 * r * s) * y0 + 13 * s * y1 + 26 * y2

section Velocities

variable {r s d0 d1 d2 : ℝ} (r0 : 0 < r) (r1 : r ≤ 1001 / 1000) (s0 : 0 < s) (s1 : s ≤ 1)
  (h0 : |d0| ≤ 7 / 1000) (h1 : |d1| ≤ 16 / 1000) (h2 : |d2| ≤ 25 / 1000)

include r0 r1 s0 s1 h0 h1 h2

omit h2 in
theorem products : (-(2002 / 1000) ≤ -2 * r + 8 / 3 * r * s ∧ -2 * r + 8 / 3 * r * s ≤ 668 / 1000) ∧
    |r * d0| ≤ 7007 / 1000000 ∧ |(-2 * r + 8 / 3 * r * s) * d0| ≤ 14014 / 1000000 ∧ |s * d1| ≤ 16 / 1000 := by
  have rs : r * s ≤ r := mul_le_of_le_one_right r0.le s1
  have rs0 : 0 ≤ r * s := (mul_pos r0 s0).le
  have g : -(2002 / 1000) ≤ -2 * r + 8 / 3 * r * s ∧ -2 * r + 8 / 3 * r * s ≤ 668 / 1000 := by
    constructor <;> nlinarith
  have ar : |r| ≤ 1001 / 1000 := by rw [abs_of_pos r0]; exact r1
  have as : |s| ≤ 1 := by rw [abs_of_pos s0]; exact s1
  have ag : |-2 * r + 8 / 3 * r * s| ≤ 2002 / 1000 := abs_le.2 ⟨g.1, g.2.trans (by norm_num)⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · exact (abs_le.2 (abs_mul_bound ar h0)).trans (by norm_num)
  · exact (abs_le.2 (abs_mul_bound ag h0)).trans (by norm_num)
  · exact (abs_le.2 (abs_mul_bound as h1)).trans (by norm_num)

theorem vel_W : (-(22 / 10) ≤ vF r (-(1/2) + d0) (-(1/2) + d1) (1/2 + d2) ∧
      vF r (-(1/2) + d0) (-(1/2) + d1) (1/2 + d2) ≤ -(13 / 10)) ∧
    526 / 100 ≤ vD r s (-(1/2) + d0) (-(1/2) + d1) (1/2 + d2) := by
  obtain ⟨⟨g0, g1⟩, p, q, t⟩ := products r0 r1 s0 s1 h0 h1
  rw [abs_le] at p q t h1 h2
  unfold vF vD
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

theorem vel_m : (-(22 / 10) ≤ vF r (1/2 + d0) (-(1/2) + d1) (1/2 + d2) ∧
      vF r (1/2 + d0) (-(1/2) + d1) (1/2 + d2) ≤ -(8 / 10)) ∧
    459 / 100 ≤ vD r s (1/2 + d0) (-(1/2) + d1) (1/2 + d2) ∧ vD r s (1/2 + d0) (-(1/2) + d1) (1/2 + d2) ≤ 1425 / 100 := by
  obtain ⟨⟨g0, g1⟩, p, q, t⟩ := products r0 r1 s0 s1 h0 h1
  rw [abs_le] at p q t h1 h2
  unfold vF vD
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem vel_L : vF r (1/2 + d0) (-(1/2) + d1) (-(1/2) + d2) ≤ -(38 / 10) ∧
    -(2141 / 100) ≤ vD r s (1/2 + d0) (-(1/2) + d1) (-(1/2) + d2) ∧
    vD r s (1/2 + d0) (-(1/2) + d1) (-(1/2) + d2) ≤ -(1176 / 100) := by
  obtain ⟨⟨g0, g1⟩, p, q, t⟩ := products r0 r1 s0 s1 h0 h1
  rw [abs_le] at p q t h1 h2
  unfold vF vD
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Velocities

theorem vF_neg (r y0 y1 y2 : ℝ) : vF r (-y0) (-y1) (-y2) = -vF r y0 y1 y2 := by unfold vF; ring

theorem vD_neg (r s y0 y1 y2 : ℝ) : vD r s (-y0) (-y1) (-y2) = -vD r s y0 y1 y2 := by unfold vD; ring

/-- A side along the first edge of the box, at either end. -/
theorem testA {h1 h2 F D : ℝ} (a : 593 / 100 ≤ h1) (b : |h2| ≤ 8 / 100) (d : 459 / 100 ≤ D) (f : |F| ≤ 22 / 10) :
    0 < h1 * D - h2 * F := by
  have t := (abs_mul_bound b f).2
  have u : 593 / 100 * (459 / 100) ≤ h1 * D := mul_le_mul a d (by norm_num) (by linarith)
  linarith

/-- A side along the third edge of the box, at either end. -/
theorem testC {h1 h2 F D d f : ℝ} (a : |h1| ≤ 5 / 100) (b : 97 / 100 ≤ h2) (hD : |D| ≤ d) (hF : F ≤ -f) (f0 : 0 ≤ f)
    (k : 5 / 100 * d < 97 / 100 * f) : 0 < h1 * D - h2 * F := by
  have t := (abs_mul_bound a hD).1
  have u : 97 / 100 * f ≤ h2 * (-F) := mul_le_mul b (by linarith) f0 (by linarith)
  linarith

/-- A side along the second edge of the box, at the end with low speed. -/
theorem testB {h1 h2 F D : ℝ} (a : h1 ≤ -(95 / 100)) (b : 196 / 100 ≤ h2) (b' : h2 ≤ 204 / 100) (d : D ≤ -(526 / 100))
    (f : F ≤ 22 / 10) : 0 < h1 * D - h2 * F := by
  have u : 95 / 100 * (526 / 100) ≤ (-h1) * (-D) := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have t : h2 * F ≤ 204 / 100 * (22 / 10) := (mul_le_mul_of_nonneg_left f (by linarith)).trans
    (mul_le_mul_of_nonneg_right b' (by norm_num))
  linarith

/-- A side along the second edge of the box, at the end with high speed. -/
theorem testB' {h1 h2 F D : ℝ} (a : h1 < 0) (b : 0 < h2) (d : D < 0) (f : F < 0) : 0 < h1 * D - h2 * F := by
  have := mul_pos_of_neg_of_neg a d
  have := mul_neg_of_pos_of_neg b f
  linarith

theorem turnAC {a1 a2 c1 c2 : ℝ} (a : 593 / 100 ≤ a1) (a' : |a2| ≤ 8 / 100) (c : |c1| ≤ 5 / 100) (c' : 97 / 100 ≤ c2) :
    0 < a1 * c2 - a2 * c1 := by
  have t := (abs_mul_bound a' c).2
  have u : 593 / 100 * (97 / 100) ≤ a1 * c2 := mul_le_mul a c' (by norm_num) (by linarith)
  linarith

theorem turnCB {c1 c2 b1 b2 : ℝ} (c : |c1| ≤ 5 / 100) (c' : 97 / 100 ≤ c2) (b : b1 ≤ -(95 / 100)) (b' : |b2| ≤ 204 / 100) :
    0 < c1 * b2 - c2 * b1 := by
  have t := (abs_mul_bound c b').1
  have u : 97 / 100 * (95 / 100) ≤ c2 * (-b1) := mul_le_mul c' (by linarith) (by norm_num) (by linarith)
  linarith

theorem turnBA {a1 a2 b1 b2 : ℝ} (a : 593 / 100 ≤ a1) (a' : |a2| ≤ 8 / 100) (b : |b1| ≤ 105 / 100) (b' : 196 / 100 ≤ b2) :
    0 < b2 * a1 - b1 * a2 := by
  have t := (abs_mul_bound b a').2
  have u : 196 / 100 * (593 / 100) ≤ b2 * a1 := mul_le_mul b' a (by norm_num) (by linarith)
  linarith

/-- The screen coordinates of `y0 A + y1 B + y2 C`. -/
def scr (y : Fin 3 → ℝ) : ℝ × ℝ := (6 * y 0 - y 1, 2 * y 1 - y 2)

set_option maxHeartbeats 2000000 in
-- many linear estimates with twelve variables
/-- The six corners of the hexagon for skew coordinates `i j k` and errors `e f g` of the three far points. -/
theorem hexagon {r s i j k e0 e1 e2 f0 f1 f2 g0 g1 g2 : ℝ} (r0 : 0 < r) (r1 : r ≤ 1001 / 1000) (s0 : 0 < s) (s1 : s ≤ 1)
    (hi : |i| ≤ 18 / 1000) (hj : |j| ≤ 18 / 1000) (hk : |k| ≤ 18 / 1000)
    (he0 : |e0| ≤ 7 / 1000) (he1 : |e1| ≤ 7 / 1000) (he2 : |e2| ≤ 7 / 1000)
    (hf0 : |f0| ≤ 7 / 1000) (hf1 : |f1| ≤ 7 / 1000) (hf2 : |f2| ≤ 7 / 1000)
    (hg0 : |g0| ≤ 7 / 1000) (hg1 : |g1| ≤ 7 / 1000) (hg2 : |g2| ≤ 7 / 1000)
    (y : Fin 7 → Fin 3 → ℝ) (v : Fin 7 → ℝ × ℝ)
    (y1 : y 1 = ![0 + e0, 1 + e1, 1 + k + e2]) (y2 : y 2 = ![1 + f0, i + f1, j + 1 + f2])
    (y3 : y 3 = ![1 + g0, i + 1 + g1, j + k + g2]) (y4 : y 4 = ![1, i, j]) (y5 : y 5 = ![0, 1, k])
    (y6 : y 6 = ![0, 0, 1])
    (hv : ∀ m, v m = (vF r (y m 0 - 1/2) (y m 1 - (1 + i)/2) (y m 2 - (1 + j + k)/2),
      vD r s (y m 0 - 1/2) (y m 1 - (1 + i)/2) (y m 2 - (1 + j + k)/2))) :
    Corner (scr (y 1)) (scr (y 6)) (scr (y 2)) (v 6) ∧ Corner (scr (y 6)) (scr (y 2)) (scr (y 4)) (v 2) ∧
    Corner (scr (y 2)) (scr (y 4)) (scr (y 3)) (v 4) ∧ Corner (scr (y 4)) (scr (y 3)) (scr (y 5)) (v 3) ∧
    Corner (scr (y 3)) (scr (y 5)) (scr (y 1)) (v 5) ∧ Corner (scr (y 5)) (scr (y 1)) (scr (y 6)) (v 1) := by
  rw [abs_le] at hi hj hk he0 he1 he2 hf0 hf1 hf2 hg0 hg1 hg2
  -- the velocities
  have W := vel_W (d0 := 0) (d1 := -i/2) (d2 := -(j + k)/2) r0 r1 s0 s1 (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have m := vel_m (d0 := f0) (d1 := i/2 + f1) (d2 := (j - k)/2 + f2) r0 r1 s0 s1 (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have L := vel_L (d0 := 0) (d1 := i/2) (d2 := (j - k)/2) r0 r1 s0 s1 (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have w := vel_W (d0 := -g0) (d1 := -(i/2 + g1)) (d2 := -((j + k)/2 + g2)) r0 r1 s0 s1 (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have M := vel_m (d0 := 0) (d1 := i/2) (d2 := (j - k)/2) r0 r1 s0 s1 (by norm_num)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have l := vel_L (d0 := -e0) (d1 := i/2 - e1) (d2 := (j - k)/2 - e2) r0 r1 s0 s1 (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have v6 : v 6 = (vF r (-(1/2) + 0) (-(1/2) + -i/2) (1/2 + -(j+k)/2), vD r s (-(1/2) + 0) (-(1/2) + -i/2) (1/2 + -(j+k)/2)) := by
    rw [hv, y6]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  have v2 : v 2 = (vF r (1/2 + f0) (-(1/2) + (i/2 + f1)) (1/2 + ((j-k)/2 + f2)),
      vD r s (1/2 + f0) (-(1/2) + (i/2 + f1)) (1/2 + ((j-k)/2 + f2))) := by
    rw [hv, y2]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  have v4 : v 4 = (vF r (1/2 + 0) (-(1/2) + i/2) (-(1/2) + (j-k)/2), vD r s (1/2 + 0) (-(1/2) + i/2) (-(1/2) + (j-k)/2)) := by
    rw [hv, y4]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  have v3 : v 3 = (-vF r (-(1/2) + -g0) (-(1/2) + -(i/2+g1)) (1/2 + -((j+k)/2+g2)),
      -vD r s (-(1/2) + -g0) (-(1/2) + -(i/2+g1)) (1/2 + -((j+k)/2+g2))) := by
    rw [hv, y3, ← vF_neg, ← vD_neg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  have v5 : v 5 = (-vF r (1/2 + 0) (-(1/2) + i/2) (1/2 + (j-k)/2), -vD r s (1/2 + 0) (-(1/2) + i/2) (1/2 + (j-k)/2)) := by
    rw [hv, y5, ← vF_neg, ← vD_neg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  have v1 : v 1 = (-vF r (1/2 + -e0) (-(1/2) + (i/2 - e1)) (-(1/2) + ((j-k)/2 - e2)),
      -vD r s (1/2 + -e0) (-(1/2) + (i/2 - e1)) (-(1/2) + ((j-k)/2 - e2))) := by
    rw [hv, y1, ← vF_neg, ← vD_neg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; congr 2 <;> ring
  obtain ⟨⟨W1, W2⟩, W3⟩ := W
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m
  obtain ⟨L1, L2, L3⟩ := L
  obtain ⟨⟨w1, w2⟩, w3⟩ := w
  obtain ⟨⟨M1, M2⟩, M3, M4⟩ := M
  obtain ⟨l1, l2, l3⟩ := l
  have WF : |vF r (-(1/2) + 0) (-(1/2) + -i/2) (1/2 + -(j+k)/2)| ≤ 22/10 := abs_le.2 ⟨W1, by linarith⟩
  have mF : |vF r (1/2 + f0) (-(1/2) + (i/2 + f1)) (1/2 + ((j-k)/2 + f2))| ≤ 22/10 := abs_le.2 ⟨m1, by linarith⟩
  have wF : |vF r (-(1/2) + -g0) (-(1/2) + -(i/2+g1)) (1/2 + -((j+k)/2+g2))| ≤ 22/10 := abs_le.2 ⟨w1, by linarith⟩
  have MF : |vF r (1/2 + 0) (-(1/2) + i/2) (1/2 + (j-k)/2)| ≤ 22/10 := abs_le.2 ⟨M1, by linarith⟩
  have mD : |vD r s (1/2 + f0) (-(1/2) + (i/2 + f1)) (1/2 + ((j-k)/2 + f2))| ≤ 1425/100 := abs_le.2 ⟨by linarith, m4⟩
  have MD : |vD r s (1/2 + 0) (-(1/2) + i/2) (1/2 + (j-k)/2)| ≤ 1425/100 := abs_le.2 ⟨by linarith, M4⟩
  have LD : |vD r s (1/2 + 0) (-(1/2) + i/2) (-(1/2) + (j-k)/2)| ≤ 2141/100 := abs_le.2 ⟨L2, by linarith⟩
  have lD : |vD r s (1/2 + -e0) (-(1/2) + (i/2 - e1)) (-(1/2) + ((j-k)/2 - e2))| ≤ 2141/100 := abs_le.2 ⟨l2, by linarith⟩
  -- the sides, each in the direction in which the first coordinate of the box grows
  have Wm : 593/100 ≤ (scr (y 2)).1 - (scr (y 6)).1 ∧ |(scr (y 2)).2 - (scr (y 6)).2| ≤ 8/100 := by
    simp only [scr, y2, y6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have Mw : 593/100 ≤ (scr (y 3)).1 - (scr (y 5)).1 ∧ |(scr (y 3)).2 - (scr (y 5)).2| ≤ 8/100 := by
    simp only [scr, y3, y5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have mL : |(scr (y 4)).1 - (scr (y 2)).1| ≤ 5/100 ∧ 97/100 ≤ (scr (y 4)).2 - (scr (y 2)).2 := by
    simp only [scr, y4, y2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have lM : |(scr (y 1)).1 - (scr (y 5)).1| ≤ 5/100 ∧ (scr (y 1)).2 - (scr (y 5)).2 ≤ -(97/100) := by
    simp only [scr, y1, y5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have Lw : -(105/100) ≤ (scr (y 3)).1 - (scr (y 4)).1 ∧ (scr (y 3)).1 - (scr (y 4)).1 ≤ -(95/100) ∧
      196/100 ≤ (scr (y 3)).2 - (scr (y 4)).2 ∧ (scr (y 3)).2 - (scr (y 4)).2 ≤ 204/100 := by
    simp only [scr, y3, y4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have Wl : -(105/100) ≤ (scr (y 1)).1 - (scr (y 6)).1 ∧ (scr (y 1)).1 - (scr (y 6)).1 ≤ -(95/100) ∧
      196/100 ≤ (scr (y 1)).2 - (scr (y 6)).2 ∧ (scr (y 1)).2 - (scr (y 6)).2 ≤ 204/100 := by
    simp only [scr, y1, y6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨Wm1, Wm2⟩ := Wm
  obtain ⟨Mw1, Mw2⟩ := Mw
  obtain ⟨mL1, mL2⟩ := mL
  obtain ⟨lM1, lM2⟩ := lM
  obtain ⟨Lw1, Lw2, Lw3, Lw4⟩ := Lw
  obtain ⟨Wl1, Wl2, Wl3, Wl4⟩ := Wl
  have lM1' : |(scr (y 5)).1 - (scr (y 1)).1| ≤ 5/100 := by rw [abs_sub_comm]; exact lM1
  have lM2' : 97/100 ≤ (scr (y 5)).2 - (scr (y 1)).2 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [v1, v2, v3, v4, v5, v6, cr, Prod.fst_sub, Prod.snd_sub]
  -- the corner `C`
  · have := turnBA Wm1 Wm2 (abs_le.2 ⟨Wl1, by linarith⟩) Wl3
    linarith
  · exact testA Wm1 Wm2 (by linarith) WF
  · have := testB (h1 := (scr (y 1)).1 - (scr (y 6)).1) (h2 := (scr (y 1)).2 - (scr (y 6)).2) Wl2 Wl3 Wl4
      (D := -vD r s (-(1/2) + 0) (-(1/2) + -i/2) (1/2 + -(j+k)/2)) (F := -vF r (-(1/2) + 0) (-(1/2) + -i/2) (1/2 + -(j+k)/2))
      (by linarith) (by linarith)
    linarith
  -- the corner `A + C`
  · have := turnAC Wm1 Wm2 mL1 mL2
    linarith
  · exact testC mL1 mL2 mD m2 (by norm_num) (by norm_num)
  · exact testA Wm1 Wm2 m3 mF
  -- the corner `A`
  · have := turnCB mL1 mL2 Lw2 (abs_le.2 ⟨by linarith, Lw4⟩)
    linarith
  · exact testB' (by linarith) (by linarith) (by linarith) (by linarith)
  · exact testC mL1 mL2 LD L1 (by norm_num) (by norm_num)
  -- the corner `A + B`
  · have := turnBA Mw1 Mw2 (abs_le.2 ⟨Lw1, by linarith⟩) Lw3
    linarith
  · have := testA Mw1 Mw2 (D := vD r s (-(1/2) + -g0) (-(1/2) + -(i/2+g1)) (1/2 + -((j+k)/2+g2))) (by linarith) wF
    linarith
  · exact testB Lw2 Lw3 Lw4 (by linarith) (by linarith)
  -- the corner `B`
  · have := turnAC Mw1 Mw2 lM1' lM2'
    linarith
  · have := testC lM1' lM2' MD M2 (by norm_num) (by norm_num)
    linarith
  · have := testA Mw1 Mw2 M3 MF
    linarith
  -- the corner `B + C`
  · have := turnCB lM1' lM2' Wl2 (abs_le.2 ⟨by linarith, Wl4⟩)
    linarith
  · have := testB' (h1 := (scr (y 1)).1 - (scr (y 6)).1) (h2 := (scr (y 1)).2 - (scr (y 6)).2)
      (D := vD r s (1/2 + -e0) (-(1/2) + (i/2 - e1)) (-(1/2) + ((j-k)/2 - e2)))
      (F := vF r (1/2 + -e0) (-(1/2) + (i/2 - e1)) (-(1/2) + ((j-k)/2 - e2)))
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have := testC lM1' lM2' lD l1 (by norm_num) (by norm_num)
    linarith

/-! ### The solid in coordinates -/

/-- Mutually orthogonal nonzero vectors are not in a plane. -/
theorem det_orthogonal {A B C : ℝ³} (AB : ⟪A, B⟫ = 0) (AC : ⟪A, C⟫ = 0) (BC : ⟪B, C⟫ = 0)
    (hA : 0 < ⟪A, A⟫) (hB : 0 < ⟪B, B⟫) (hC : 0 < ⟪C, C⟫) : Minimality.det3 A B C ≠ 0 := by
  have gram : Minimality.det3 A B C ^ 2 = ⟪A, A⟫ * ⟪B, B⟫ * ⟪C, C⟫ + 2 * ⟪A, B⟫ * ⟪B, C⟫ * ⟪A, C⟫
      - ⟪A, A⟫ * ⟪B, C⟫ ^ 2 - ⟪B, B⟫ * ⟪A, C⟫ ^ 2 - ⟪C, C⟫ * ⟪A, B⟫ ^ 2 := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [AB, AC, BC] at gram
  intro h
  rw [h] at gram
  have := mul_pos (mul_pos hA hB) hC
  linarith

/-- **A solid near a box.** `A B C` are orthogonal, of non-decreasing lengths up to the factor `1001/1000`. The points are
`H + y m 0 • A + y m 1 • B + y m 2 • C` with `y 0 = 0`, the skew coordinates `i j k` of the single edges and the errors
`e f g` of the three far points. The eighth point is inside a triangle on the screen. -/
theorem near_box {A B C H : ℝ³} (AB : ⟪A, B⟫ = 0) (AC : ⟪A, C⟫ = 0) (BC : ⟪B, C⟫ = 0)
    (hA : 0 < ⟪A, A⟫) (hB : 0 < ⟪B, B⟫) (hC : 0 < ⟪C, C⟫)
    (r1 : ⟪A, A⟫ / ⟪B, B⟫ ≤ 1001 / 1000) (s1 : ⟪B, B⟫ / ⟪C, C⟫ ≤ 1)
    {i j k e0 e1 e2 f0 f1 f2 g0 g1 g2 : ℝ}
    (hi : |i| ≤ 18 / 1000) (hj : |j| ≤ 18 / 1000) (hk : |k| ≤ 18 / 1000)
    (he0 : |e0| ≤ 7 / 1000) (he1 : |e1| ≤ 7 / 1000) (he2 : |e2| ≤ 7 / 1000)
    (hf0 : |f0| ≤ 7 / 1000) (hf1 : |f1| ≤ 7 / 1000) (hf2 : |f2| ≤ 7 / 1000)
    (hg0 : |g0| ≤ 7 / 1000) (hg1 : |g1| ≤ 7 / 1000) (hg2 : |g2| ≤ 7 / 1000)
    (x : Fin 8 → ℝ³) (y : Fin 8 → Fin 3 → ℝ) (hx : ∀ m, x m = H + (y m 0 • A + y m 1 • B + y m 2 • C))
    (y0 : y 0 = ![0, 0, 0])
    (y1 : y 1 = ![0 + e0, 1 + e1, 1 + k + e2]) (y2 : y 2 = ![1 + f0, i + f1, j + 1 + f2])
    (y3 : y 3 = ![1 + g0, i + 1 + g1, j + k + g2]) (y4 : y 4 = ![1, i, j]) (y5 : y 5 = ![0, 1, k])
    (y6 : y 6 = ![0, 0, 1])
    (h7 : ∃ a b c, Inside (scr (y a)) (scr (y b)) (scr (y c)) (scr (y 7))) :
    (∃ ω τ : ℝ³, ∀ d : ℝ³, ⟪d, A + (6 : ℝ) • B + (12 : ℝ) • C⟫ = 0 → d ≠ 0 → ∀ m, (∀ n, ⟪d, x n⟫ ≤ ⟪d, x m⟫) →
        ⟪d, Minimality.cross ω (x m) + τ⟫ < 0) ∧ IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨X, hX⟩ : ∃ X, ⟪A, A⟫ = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ X, ⟪B, B⟫ = X := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ X, ⟪C, C⟫ = X := ⟨_, rfl⟩
  have D0 := det_orthogonal AB AC BC hA hB hC
  rw [hX] at hA r1
  rw [hY] at hB r1 s1
  rw [hZ] at hC s1
  have BA : ⟪B, A⟫ = 0 := by rw [real_inner_comm]; exact AB
  have CA : ⟪C, A⟫ = 0 := by rw [real_inner_comm]; exact AC
  have CB : ⟪C, B⟫ = 0 := by rw [real_inner_comm]; exact BC
  obtain ⟨r, hr⟩ : ∃ r, r = X / Y := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Y / Z := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have s0 : 0 < s := by rw [hs]; positivity
  rw [← hr] at r1
  rw [← hs] at s1
  obtain ⟨v, hv⟩ : ∃ v : Fin 8 → ℝ × ℝ, v = fun m => (vF r (y m 0 - 1/2) (y m 1 - (1 + i)/2) (y m 2 - (1 + j + k)/2),
      vD r s (y m 0 - 1/2) (y m 1 - (1 + i)/2) (y m 2 - (1 + j + k)/2)) := ⟨_, rfl⟩
  have det : Minimality.det3 ((1/6 : ℝ) • A) (-C) (A + (6 : ℝ) • B + (12 : ℝ) • C) = Minimality.det3 A B C := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have diff : ∀ m, x m - x 0 = y m 0 • A + y m 1 • B + y m 2 • C := fun m => by
    rw [hx m, hx 0, y0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_smul, add_zero]
    abel
  refine free_motion x 0 ((1/6 : ℝ) • A) (-C) (A + (6 : ℝ) • B + (12 : ℝ) • C) (det ▸ D0)
    (fun m => scr (y m)) v (fun m => y m 1 / 6)
    (fun m => ?_) (-(vF r (1/2) ((1 + i)/2) ((1 + j + k)/2))) (13 / (6 * Z)) (3 / Z - 12 / Y) (-1 / Y)
    (-(vD r s (1/2) ((1 + i)/2) ((1 + j + k)/2))) (fun m => ?_) (fun m => ?_) (fun m => ?_)
  · rw [diff m]; simp only [scr]; module
  · rw [diff m, hv]
    simp only [inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      hX, hY, hZ, AB, AC, BC, BA, CA, CB, vF, hr]
    field_simp
    ring
  · rw [diff m, hv]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hX, hY, hZ, AB, AC, BC, BA, CA, CB, vD, hr, hs]
    field_simp
    ring
  · have hex := hexagon r0 r1 s0 s1 hi hj hk he0 he1 he2 hf0 hf1 hf2 hg0 hg1 hg2
      (fun m => y m.castSucc) (fun m => v m.castSucc) y1 y2 y3 y4 y5 y6 (fun m => by rw [hv])
    obtain ⟨c6, c2, c4, c3, c5, c1⟩ := hex
    have c0 : Inside (scr (y 6)) (scr (y 4)) (scr (y 5)) (scr (y 0)) := by
      rw [abs_le] at hi hj hk
      simp only [Inside, scr, cr, y0, y4, y5, y6, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith
    fin_cases m
    · exact .inr ⟨6, 4, 5, c0⟩
    · exact .inl ⟨5, 6, c1⟩
    · exact .inl ⟨6, 4, c2⟩
    · exact .inl ⟨4, 5, c3⟩
    · exact .inl ⟨2, 3, c4⟩
    · exact .inl ⟨3, 1, c5⟩
    · exact .inl ⟨1, 2, c6⟩
    · exact .inr h7

/-- The corner `0` is inside a triangle on the screen. -/
theorem zero_inside {i j k : ℝ} (hi : |i| ≤ 18 / 1000) (hj : |j| ≤ 18 / 1000) (hk : |k| ≤ 18 / 1000) :
    Inside (scr ![0, 0, 1]) (scr ![1, i, j]) (scr ![0, 1, k]) (scr ![0, 0, 0]) := by
  rw [abs_le] at hi hj hk
  simp only [Inside, scr, cr, Prod.fst_sub, Prod.snd_sub, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by linarith, ?_, ?_⟩ <;> nlinarith

/-! ### Seven points near an oblique box with nearly right angles -/

/-- The seven points with sorted edges and nearly right angles. -/
theorem right_angles (p : ℝ³) (E : Fin 3 → ℝ³) (L : Fin 3 → ℝ) (hE : ∀ n, ‖E n‖ = 1) (L0 : 0 < L 0) (L01 : L 0 ≤ L 1)
    (L12 : L 1 ≤ L 2) (c01 : |⟪E 0, E 1⟫| ≤ 1 / 60) (c02 : |⟪E 0, E 2⟫| ≤ 1 / 60) (c12 : |⟪E 1, E 2⟫| ≤ 1 / 60)
    (α β γ : Fin 3 → ℝ) (hα : ∀ n, |α n| ≤ 1 / 150) (hβ : ∀ n, |β n| ≤ 1 / 150) (hγ : ∀ n, |γ n| ≤ 1 / 150)
    (x : Fin 8 → ℝ³)
    (hx : x = ![p, p + (L 1 • E 1 + L 2 • E 2 + (α 0 • L 0 • E 0 + α 1 • L 1 • E 1 + α 2 • L 2 • E 2)),
      p + (L 0 • E 0 + L 2 • E 2 + (β 0 • L 0 • E 0 + β 1 • L 1 • E 1 + β 2 • L 2 • E 2)),
      p + (L 0 • E 0 + L 1 • E 1 + (γ 0 • L 0 • E 0 + γ 1 • L 1 • E 1 + γ 2 • L 2 • E 2)),
      p + L 0 • E 0, p + L 1 • E 1, p + L 2 • E 2, p]) :
    IsLocallyRupert (Finset.univ.image x) := by
  have L1 : 0 < L 1 := L0.trans_le L01
  have L2 : 0 < L 2 := L1.trans_le L12
  have unit : ∀ n, ⟪E n, E n⟫ = 1 := fun n => by rw [real_inner_self_eq_norm_sq, hE n, one_pow]
  obtain ⟨a01, h01⟩ : ∃ a, ⟪E 0, E 1⟫ = a := ⟨_, rfl⟩
  obtain ⟨a02, h02⟩ : ∃ a, ⟪E 0, E 2⟫ = a := ⟨_, rfl⟩
  obtain ⟨a12, h12⟩ : ∃ a, ⟪E 1, E 2⟫ = a := ⟨_, rfl⟩
  rw [h01] at c01
  rw [h02] at c02
  rw [h12] at c12
  have h10 : ⟪E 1, E 0⟫ = a01 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪E 2, E 0⟫ = a02 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪E 2, E 1⟫ = a12 := by rw [real_inner_comm]; exact h12
  have sq12 : a12 ^ 2 ≤ 1 / 3600 := by
    have := pow_le_pow_left₀ (abs_nonneg a12) c12 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  have q0 : 0 < 1 - a12 ^ 2 := by linarith
  -- the skew coordinates
  obtain ⟨t, ht⟩ : ∃ t, t = (a01 - a12 * a02) / (1 - a12 ^ 2) := ⟨_, rfl⟩
  have tb : |t| ≤ 18 / 1000 := by
    have num : |a01 - a12 * a02| ≤ 1 / 60 + 1 / 60 * (1 / 60) := by
      refine (abs_sub _ _).trans (add_le_add c01 ?_)
      rw [abs_mul]
      exact mul_le_mul c12 c02 (abs_nonneg _) (by norm_num)
    rw [ht, abs_div, abs_of_pos q0, div_le_iff₀ q0]
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = L 1 / L 2 * a12 := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ k, k = L 0 / L 2 * a02 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ k, k = L 0 / L 1 * t := ⟨_, rfl⟩
  have small : ∀ u w c b : ℝ, 0 < u → u ≤ w → |c| ≤ b → |u / w * c| ≤ b := fun u w c b u0 uw cb => by
    rw [abs_mul, abs_of_nonneg (div_nonneg u0.le (u0.le.trans uw))]
    exact (mul_le_of_le_one_left (abs_nonneg c) ((div_le_one (u0.trans_le uw)).2 uw)).trans cb
  have kb : |k| ≤ 18 / 1000 := hk ▸ small _ _ _ _ L1 L12 (c12.trans (by norm_num))
  have jb : |j| ≤ 18 / 1000 := hj ▸ small _ _ _ _ L0 (L01.trans L12) (c02.trans (by norm_num))
  have ib : |i| ≤ 18 / 1000 := hi ▸ small _ _ _ _ L0 L01 tb
  obtain ⟨C, hC⟩ : ∃ C, C = L 2 • E 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = L 1 • E 1 - k • C := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = L 0 • E 0 - i • B - j • C := ⟨_, rfl⟩
  have eA : L 0 • E 0 = A + i • B + j • C := by rw [hA]; abel
  have eB : L 1 • E 1 = B + k • C := by rw [hB]; abel
  have CC : ⟪C, C⟫ = L 2 ^ 2 := by
    rw [hC, real_inner_smul_left, real_inner_smul_right, unit]; ring
  have BC : ⟪B, C⟫ = 0 := by
    rw [hB, inner_sub_left, real_inner_smul_left _ _ k, CC, hC]
    simp only [real_inner_smul_left, real_inner_smul_right, h12, hk]
    field_simp
    ring
  have BB : ⟪B, B⟫ = L 1 ^ 2 * (1 - a12 ^ 2) := by
    have : ⟪B, B⟫ = ⟪L 1 • E 1, L 1 • E 1⟫ - k ^ 2 * ⟪C, C⟫ := by
      have e := congrArg (fun w => ⟪w, w⟫) eB
      simp only [inner_add_left, inner_add_right (𝕜 := ℝ) (E := ℝ³), real_inner_smul_left, real_inner_smul_right,
        BC, show ⟪C, B⟫ = 0 by rw [real_inner_comm]; exact BC] at e ⊢
      linear_combination -e
    rw [this, CC, real_inner_smul_left, real_inner_smul_right, unit, hk]
    field_simp
  have B0 : 0 < ⟪B, B⟫ := by rw [BB]; positivity
  have C0 : 0 < ⟪C, C⟫ := by rw [CC]; positivity
  have AC : ⟪A, C⟫ = 0 := by
    rw [hA, inner_sub_left, inner_sub_left, real_inner_smul_left _ _ i, real_inner_smul_left _ _ j, BC, CC, hC]
    simp only [real_inner_smul_left, real_inner_smul_right, h02, hj]
    field_simp
    ring
  have AB : ⟪A, B⟫ = 0 := by
    have CB : ⟪C, B⟫ = 0 := by rw [real_inner_comm]; exact BC
    have m : ⟪L 0 • E 0, B⟫ = i * ⟪B, B⟫ := by
      rw [BB, hB, hC]
      simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right, h01, h02, hi, ht, hk]
      have := q0.ne'
      field_simp
    rw [hA, inner_sub_left, inner_sub_left, real_inner_smul_left _ _ i, real_inner_smul_left _ _ j, CB, m]
    ring
  have AA : ⟪A, A⟫ = L 0 ^ 2 - i ^ 2 * ⟪B, B⟫ - j ^ 2 * ⟪C, C⟫ := by
    have BA : ⟪B, A⟫ = 0 := by rw [real_inner_comm]; exact AB
    have CA : ⟪C, A⟫ = 0 := by rw [real_inner_comm]; exact AC
    have CB : ⟪C, B⟫ = 0 := by rw [real_inner_comm]; exact BC
    have e := congrArg (fun w => ⟪w, w⟫) eA
    simp only [inner_add_left, inner_add_right (𝕜 := ℝ) (E := ℝ³), real_inner_smul_left, real_inner_smul_right,
      AB, AC, BC, BA, CA, CB, unit] at e
    linear_combination -e
  -- the sizes
  have isq : i ^ 2 ≤ 1 / 3000 ∧ j ^ 2 ≤ 1 / 3000 := by
    constructor
    · have := pow_le_pow_left₀ (abs_nonneg i) ib 2
      rw [sq_abs] at this; exact this.trans (by norm_num)
    · have := pow_le_pow_left₀ (abs_nonneg j) jb 2
      rw [sq_abs] at this; exact this.trans (by norm_num)
  have iB : i ^ 2 * ⟪B, B⟫ ≤ L 0 ^ 2 / 3000 := by
    have e : i ^ 2 * ⟪B, B⟫ = L 0 ^ 2 * (t ^ 2 * (1 - a12 ^ 2)) := by
      rw [BB, hi]; field_simp
    have t2 : t ^ 2 ≤ 1 / 3000 := by
      have := pow_le_pow_left₀ (abs_nonneg t) tb 2
      rw [sq_abs] at this; exact this.trans (by norm_num)
    have : t ^ 2 * (1 - a12 ^ 2) ≤ 1 / 3000 :=
      (mul_le_of_le_one_right (sq_nonneg t) (by linarith [sq_nonneg a12])).trans t2
    rw [e]
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq (by ring)
  have jC : j ^ 2 * ⟪C, C⟫ ≤ L 0 ^ 2 / 3000 := by
    have e : j ^ 2 * ⟪C, C⟫ = L 0 ^ 2 * a02 ^ 2 := by rw [CC, hj]; field_simp
    have : a02 ^ 2 ≤ 1 / 3000 := by
      have := pow_le_pow_left₀ (abs_nonneg a02) c02 2
      rw [sq_abs] at this; exact this.trans (by norm_num)
    rw [e]
    exact (mul_le_mul_of_nonneg_left this (sq_nonneg _)).trans_eq (by ring)
  have A0 : 0 < ⟪A, A⟫ := by
    have := pow_pos L0 2
    rw [AA]; linarith
  have r1 : ⟪A, A⟫ / ⟪B, B⟫ ≤ 1001 / 1000 := by
    rw [div_le_iff₀ B0]
    have le : ⟪A, A⟫ ≤ L 0 ^ 2 := by
      have := mul_nonneg (sq_nonneg i) B0.le
      have := mul_nonneg (sq_nonneg j) C0.le
      rw [AA]; linarith
    have sq : L 0 ^ 2 ≤ L 1 ^ 2 := pow_le_pow_left₀ L0.le L01 2
    have : L 1 ^ 2 * (3599 / 3600) ≤ ⟪B, B⟫ := by
      rw [BB]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith [sq_nonneg (L 1)]
  have s1 : ⟪B, B⟫ / ⟪C, C⟫ ≤ 1 := by
    rw [div_le_one C0, BB, CC]
    exact (mul_le_of_le_one_right (sq_nonneg _) (by linarith [sq_nonneg a12])).trans (pow_le_pow_left₀ L1.le L12 2)
  -- the errors
  have err : ∀ δ : Fin 3 → ℝ, (∀ n, |δ n| ≤ 1 / 150) → |δ 0| ≤ 7 / 1000 ∧ |δ 0 * i + δ 1| ≤ 7 / 1000 ∧
      |δ 0 * j + δ 1 * k + δ 2| ≤ 7 / 1000 := fun δ hδ => by
    have a := (abs_mul_bound (hδ 0) ib)
    have b := (abs_mul_bound (hδ 0) jb)
    have c := (abs_mul_bound (hδ 1) kb)
    have d0 := abs_le.1 (hδ 0)
    have d1 := abs_le.1 (hδ 1)
    have d2 := abs_le.1 (hδ 2)
    refine ⟨(hδ 0).trans (by norm_num), abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  obtain ⟨e0, e1, e2⟩ := err α hα
  obtain ⟨f0, f1, f2⟩ := err β hβ
  obtain ⟨g0, g1, g2⟩ := err γ hγ
  obtain ⟨y, hy⟩ : ∃ y : Fin 8 → Fin 3 → ℝ, y = ![![0, 0, 0],
      ![0 + α 0, 1 + (α 0 * i + α 1), 1 + k + (α 0 * j + α 1 * k + α 2)],
      ![1 + β 0, i + (β 0 * i + β 1), j + 1 + (β 0 * j + β 1 * k + β 2)],
      ![1 + γ 0, i + 1 + (γ 0 * i + γ 1), j + k + (γ 0 * j + γ 1 * k + γ 2)],
      ![1, i, j], ![0, 1, k], ![0, 0, 1], ![0, 0, 0]] := ⟨_, rfl⟩
  have pts : ∀ m, x m = p + (y m 0 • A + y m 1 • B + y m 2 • C) := fun m => by
    fin_cases m <;> simp only [hx, hy, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, eA, eB, ← hC] <;> module
  refine (near_box AB AC BC A0 B0 C0 r1 s1 ib jb kb e0 e1 e2 f0 f1 f2 g0 g1 g2 x y pts
    (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl)
    (by rw [hy]; rfl) ⟨6, 4, 5, ?_⟩).2
  have := zero_inside ib jb kb
  rw [hy]
  exact this

end BoxNear

open BoxNear ShearInThePentagon

/-- `SevenPointsNearObliqueBoxAreLocallyRupert`. Why: large angles by `obliqueBoxWithoutCornerIsUnimodal`; otherwise sort
the lengths and use `BoxNear.right_angles`. -/
theorem sevenPointsNearObliqueBoxAreLocallyRupert : SevenPointsNearObliqueBoxAreLocallyRupert := by
  intro p e l x y z a hli he ha hl herr
  by_cases big : ∃ i j, i ≠ j ∧ 5 / 2 * (1 / 150 : ℝ) < |⟪e i, e j⟫|
  · exact obliqueBoxWithoutCornerIsUnimodal p e l x y z a (1 / 150) hli he ha hl le_rfl
      (fun i => by obtain ⟨h1, h2, h3⟩ := herr i; exact ⟨by linarith, by linarith, by linarith⟩) big
  have cos : ∀ i j, i ≠ j → |⟪e i, e j⟫| ≤ 1 / 60 := fun i j ij => by
    by_contra h
    exact big ⟨i, j, ij, by linarith [not_le.1 h]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 3), Monotone (l ∘ σ) := ⟨_, Tuple.monotone_sort l⟩
  -- the errors of the point near the sum of the two edges other than `i`, as multiples of the edges
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Fin 3 → ℝ, d = ![y, z, x] := ⟨_, rfl⟩
  have l0 : ∀ i, 0 < l i := fun i => ha.trans_le (hl i)
  have db : ∀ i n, |d i n / l n| ≤ 1 / 150 := fun i n => by
    have h : |d i n| ≤ a / 150 := by
      obtain ⟨h1, h2, h3⟩ := herr n
      rw [hd]; fin_cases i
      exacts [h2, h3, h1]
    rw [abs_div, abs_of_pos (l0 n), div_le_iff₀ (l0 n)]
    exact h.trans (by linarith [hl n])
  have back : ∀ i n, (d i n / l n) • l n • e n = d i n • e n := fun i n => by
    rw [smul_smul, div_mul_cancel₀ _ (l0 n).ne']
  have key := right_angles p (fun n => e (σ n)) (fun n => l (σ n)) (fun n => he _) (l0 _) (hσ (by decide : (0 : Fin 3) ≤ 1))
    (hσ (by decide : (1 : Fin 3) ≤ 2)) (cos _ _ (σ.injective.ne (by decide))) (cos _ _ (σ.injective.ne (by decide)))
    (cos _ _ (σ.injective.ne (by decide))) (fun n => d (σ 0) (σ n) / l (σ n)) (fun n => d (σ 1) (σ n) / l (σ n))
    (fun n => d (σ 2) (σ n) / l (σ n)) (fun n => db _ _) (fun n => db _ _) (fun n => db _ _) _ rfl
  -- the same points, listed by the omitted edge
  obtain ⟨F, hF⟩ : ∃ F : Fin 3 → ℝ³, F = fun i => p + (∑ n, l n • e n - l i • e i + ∑ n, d i n • e n) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin 3 → ℝ³, G = fun i => p + l i • e i := ⟨_, rfl⟩
  have total : ∀ f : Fin 3 → ℝ³, f (σ 0) + f (σ 1) + f (σ 2) = ∑ n, f n := fun f => by
    rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]
  have far : ∀ i : Fin 3, ∀ w : ℝ³, w = ∑ n, l n • e n - l i • e i →
      p + (w + ((d i (σ 0) / l (σ 0)) • l (σ 0) • e (σ 0) + (d i (σ 1) / l (σ 1)) • l (σ 1) • e (σ 1)
        + (d i (σ 2) / l (σ 2)) • l (σ 2) • e (σ 2))) = F i := fun i w hw => by
    rw [back, back, back, total (fun n => d i n • e n), hF, hw]
  have sum : ∑ n, l n • e n = l (σ 0) • e (σ 0) + l (σ 1) • e (σ 1) + l (σ 2) • e (σ 2) :=
    (total (fun n => l n • e n)).symm
  rw [far (σ 0) _ (by rw [sum]; abel), far (σ 1) _ (by rw [sum]; abel), far (σ 2) _ (by rw [sum]; abel)] at key
  have same : ∀ f : Fin 3 → ℝ³, ({f (σ 0), f (σ 1), f (σ 2)} : Finset ℝ³) = {f 0, f 1, f 2} := fun f => by
    have h : ∀ g : Fin 3 → ℝ³, ({g 0, g 1, g 2} : Finset ℝ³) = univ.image g := fun g => by
      ext w; simp [Fin.exists_fin_succ, eq_comm]
    rw [h (fun n => f (σ n)), h f]
    ext w
    simp only [mem_image, mem_univ, true_and]
    exact (σ.surjective.exists (p := fun n => f n = w)).symm
  have set : ∀ f g : Fin 3 → ℝ³, univ.image ![p, f (σ 0), f (σ 1), f (σ 2), g (σ 0), g (σ 1), g (σ 2), p]
      = insert p (({f (σ 0), f (σ 1), f (σ 2)} : Finset ℝ³) ∪ {g (σ 0), g (σ 1), g (σ 2)}) := fun f g => by
    ext w
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_union, mem_singleton, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, eq_comm (b := w)]
    tauto
  have img := set F G
  simp only [hG] at img
  rw [img] at key
  have eG := same G
  simp only [hG] at eG
  rw [same F, eG] at key
  have target : ({p, p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2, p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i,
      p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i, p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i} : Finset ℝ³)
      = insert p (({F 0, F 1, F 2} : Finset ℝ³) ∪ {p + l 0 • e 0, p + l 1 • e 1, p + l 2 • e 2}) := by
    have F0 : F 0 = p + l 1 • e 1 + l 2 • e 2 + ∑ i, y i • e i := by
      simp only [hF, hd, Matrix.cons_val_zero, Fin.sum_univ_three (fun n => l n • e n)]; abel
    have F1 : F 1 = p + l 0 • e 0 + l 2 • e 2 + ∑ i, z i • e i := by
      simp only [hF, hd, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_three (fun n => l n • e n)]; abel
    have F2 : F 2 = p + l 0 • e 0 + l 1 • e 1 + ∑ i, x i • e i := by
      simp only [hF, hd, Matrix.cons_val, Fin.sum_univ_three (fun n => l n • e n)]; abel
    rw [F0, F1, F2]
    ext w
    simp only [mem_insert, mem_union, mem_singleton]
    tauto
  rw [target]
  exact key

/-- `BoxesAreLocallyRupertAlongOneView`. Why: `BoxNear.near_box` with the edges of the box and no errors. -/
theorem boxesAreLocallyRupertAlongOneView : BoxesAreLocallyRupertAlongOneView := by
  intro a b c a0 ab bc V hV
  have b0 : 0 < b := a0.trans_le ab
  have c0 : 0 < c := b0.trans_le bc
  obtain ⟨A, hA⟩ : ∃ A : ℝ³, A = !₂[2 * a, 0, 0] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ³, B = !₂[0, 2 * b, 0] := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ³, C = !₂[0, 0, 2 * c] := ⟨_, rfl⟩
  have ip : ∀ v w : ℝ³, ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := fun v w => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring
  have AB : ⟪A, B⟫ = 0 := by rw [ip, hA, hB]; simp
  have AC : ⟪A, C⟫ = 0 := by rw [ip, hA, hC]; simp
  have BC : ⟪B, C⟫ = 0 := by rw [ip, hB, hC]; simp
  have AA : ⟪A, A⟫ = 4 * a ^ 2 := by rw [ip, hA]; simp; ring
  have BB : ⟪B, B⟫ = 4 * b ^ 2 := by rw [ip, hB]; simp; ring
  have CC : ⟪C, C⟫ = 4 * c ^ 2 := by rw [ip, hC]; simp; ring
  have r1 : ⟪A, A⟫ / ⟪B, B⟫ ≤ 1001 / 1000 := by
    rw [AA, BB, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ a0.le ab 2, sq_nonneg b]
  have s1 : ⟪B, B⟫ / ⟪C, C⟫ ≤ 1 := by
    rw [BB, CC, div_le_one (by positivity)]
    linarith [pow_le_pow_left₀ b0.le bc 2]
  -- the eighth point is the far corner, or the corner `0` again
  obtain ⟨n, hn, last⟩ : ∃ n : Fin 8, (n = 7 ∨ n = 0) ∧ V = univ.image (boxPts a b c ∘ ![0, 6, 5, 3, 1, 2, 4, n]) := by
    rcases hV with h | h
    · refine ⟨7, .inl rfl, ?_⟩
      have e : univ.image ![(0 : Fin 8), 6, 5, 3, 1, 2, 4, 7] = univ := by decide
      rw [h, ← image_image, e]
    · refine ⟨0, .inr rfl, ?_⟩
      have e : univ.image ![(0 : Fin 8), 6, 5, 3, 1, 2, 4, 0] = univ.erase 7 := by decide
      rw [h, ← image_image, e]
  have zero : |(0 : ℝ)| ≤ 18 / 1000 := by norm_num
  have zero' : |(0 : ℝ)| ≤ 7 / 1000 := by norm_num
  obtain ⟨y, hy⟩ : ∃ y : Fin 8 → Fin 3 → ℝ, y = ![![0, 0, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![1, 0, 0], ![0, 1, 0],
      ![0, 0, 1], if n = 7 then ![1, 1, 1] else ![0, 0, 0]] := ⟨_, rfl⟩
  have pts : ∀ m, (boxPts a b c ∘ ![0, 6, 5, 3, 1, 2, 4, n]) m
      = boxPts a b c 0 + (y m 0 • A + y m 1 • B + y m 2 • C) := fun m => by
    rcases hn with rfl | rfl <;>
    · ext q
      fin_cases m <;> fin_cases q <;>
        simp [hy, hA, hB, hC, boxPts, boxSign] <;> ring
  have h7 : ∃ u v w, Inside (scr (y u)) (scr (y v)) (scr (y w)) (scr (y 7)) := by
    rcases hn with rfl | rfl
    · refine ⟨2, 3, 6, ?_⟩
      have e : y 7 = ![1, 1, 1] := by rw [hy]; rfl
      rw [e, hy]
      norm_num [Inside, scr, cr]
    · refine ⟨6, 4, 5, ?_⟩
      have e : y 7 = ![0, 0, 0] := by rw [hy]; rfl
      rw [e, hy]
      exact zero_inside zero zero zero
  have main := near_box (H := boxPts a b c 0) AB AC BC (by rw [AA]; positivity) (by rw [BB]; positivity)
    (by rw [CC]; positivity) r1 s1 (i := 0) (j := 0) (k := 0) (e0 := 0) (e1 := 0) (e2 := 0) (f0 := 0) (f1 := 0) (f2 := 0)
    (g0 := 0) (g1 := 0) (g2 := 0) zero zero zero zero' zero' zero' zero' zero' zero' zero' zero' zero'
    (boxPts a b c ∘ ![0, 6, 5, 3, 1, 2, 4, n]) y pts (by rw [hy]; rfl) (by rw [hy]; simp) (by rw [hy]; simp)
    (by rw [hy]; simp) (by rw [hy]; rfl) (by rw [hy]; rfl) (by rw [hy]; rfl) h7
  obtain ⟨⟨ω, τ, free⟩, lr⟩ := main
  rw [last]
  refine ⟨⟨ω, τ, fun m mu m0 v hv top => ?_⟩, lr⟩
  obtain ⟨q, -, rfl⟩ := mem_image.1 hv
  refine free m ?_ m0 q fun j => top _ (mem_image_of_mem _ (mem_univ j))
  have u : A + (6 : ℝ) • B + (12 : ℝ) • C = (2 : ℝ) • !₂[a, 6 * b, 12 * c] := by
    rw [hA, hB, hC]
    ext q
    fin_cases q <;> simp <;> ring
  rw [u, real_inner_smul_right, mu, mul_zero]

end MinimalityExtra
