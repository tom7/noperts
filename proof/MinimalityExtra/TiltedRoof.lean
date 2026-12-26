module

public import MinimalityExtra
public import MinimalityExtra.LeverAlongAnEdge
public import MinimalityExtra.FoldedRoof

/-!
# Folded and tilted roofs

Proof of `TiltedRoofIsLocallyRupert`.

- `quad_cross`, `outline_quad`, `cross_quad`: the views `e - κ f`, where the outline is `1, 5, 3, 6`.
- `ring_cross`, `closure_one`, `closure_five`: the two outlines next to the edge from `1` to `5`.
- `signs`: the inequalities between the values of a linear function.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace TiltedRoof

open FoldedRoof (Dual)
open LeverAlongAnEdge (outline_of_cross)

variable {e f g : ℝ³} {r h t p q m a b d κ : ℝ}

/-- The hypotheses about the shape. -/
structure Shape (r h t p q m a b d : ℝ) : Prop where
  r0 : 3 / 4 ≤ r
  r1 : r ≤ 19 / 20
  h1 : h ≤ 3 / 20
  t0 : 0 < t
  t1 : t ≤ 3 / 20
  th : t ≤ 4 * h
  p0 : -(1 / 10) ≤ p
  p1 : p ≤ 1 / 10
  q0 : -(1 / 5) ≤ q
  q1 : q ≤ 1 / 5
  m0 : 0 < m
  m1 : m ≤ 1 / 5
  d0 : 0 < d
  d1 : d ≤ 1 / 5
  db : d * b ≤ 3 / 5
  b0 : -1 / 3 ≤ b
  a0 : -1 ≤ a
  a1 : a * (1 + t) < r

/-- The hypotheses can be satisfied. -/
theorem shape_example : Shape (9 / 10) (1 / 10) (1 / 10) 0 0 (1 / 20) 0 0 (1 / 10) := by constructor <;> norm_num

theorem Shape.a2 (H : Shape r h t p q m a b d) : a ≤ 19 / 20 := by
  by_contra k
  nlinarith only [k, H.a1, H.r1, H.t0]

/-- A product of two bounded numbers. -/
theorem mul_bd {x y A B : ℝ} (h1 : -A ≤ x) (h2 : x ≤ A) (h3 : -B ≤ y) (h4 : y ≤ B) : -(A * B) ≤ x * y ∧ x * y ≤ A * B := by
  have := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h4)
  have := mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ y + B)
  have := mul_nonneg (by linarith : 0 ≤ x + A) (sub_nonneg.2 h4)
  have := mul_nonneg (by linarith : 0 ≤ x + A) (by linarith : 0 ≤ y + B)
  constructor <;> linarith

/-- The products of a normal with the vertices. -/
def val (r h t p q m a b d X Y Z : ℝ) : Fin 7 → ℝ :=
  ![(1 + p) * X + q * Y + m * Z, -Y + d * (a * X + b * Y - Z), (-1 + p) * X + q * Y + m * Z, -(r * X) + h * Y + (1 + t) * Z, r * X - h * Y + (1 - t) * Z, Y, -Y]

theorem inner_tiltedRoof {n : ℝ³} {X Y Z : ℝ} (h1 : ⟪n, e⟫ = X) (h2 : ⟪n, f⟫ = Y) (h3 : ⟪n, g⟫ = Z) (j : Fin 7) :
    ⟪n, tiltedRoof e f g r h t p q m a b d j⟫ = val r h t p q m a b d X Y Z j := by
  fin_cases j <;> simp [tiltedRoof, val, inner_add_right, inner_sub_right, inner_smul_right, h1, h2, h3]

theorem injective (D : Dual e f g) (H : Shape r h t p q m a b d) : Function.Injective (tiltedRoof e f g r h t p q m a b d) := by
  obtain ⟨n1, a1, a2, a3⟩ := D 1 0 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 1 0
  obtain ⟨n3, c1, c2, c3⟩ := D 0 0 1
  obtain ⟨-, -, -, t0, t1, -, -, -, -, -, m0, m1, d0, -, -, -, -, -⟩ := H
  intro i j hij
  have h1 := congrArg (fun v => ⟪n1, v⟫) hij
  have h2 := congrArg (fun v => ⟪n2, v⟫) hij
  have h3 := congrArg (fun v => ⟪n3, v⟫) hij
  simp only [inner_tiltedRoof a1 a2 a3, inner_tiltedRoof b1 b2 b3, inner_tiltedRoof c1 c2 c3] at h1 h2 h3
  revert h1 h2 h3
  clear hij
  fin_cases i <;> fin_cases j <;> simp [val] <;> intros <;> linarith

/-! ### The quadrilateral -/

/-- `κ` is close enough to `(h + t) / r`. -/
structure Near (r h t κ : ℝ) : Prop where
  pos : 0 < κ
  lower : h - t < κ * r
  upper : κ * r < h + t

theorem Near.le (H : Shape r h t p q m a b d) (K : Near r h t κ) : κ ≤ 2 / 5 := by
  by_contra k
  nlinarith only [k, K.upper, H.r0, H.h1, H.t1]

/-- The coordinates of the shadow along `e - κ f`, with `c = κ r - h` and `δ = b + κ a`. -/
theorem quad_cross {s₀ s₂ δ c : ℝ} (s0 : s₀ ≤ 16 / 25) (s1 : -(16 / 25) ≤ s₀) (s2 : s₂ ≤ 16 / 25) (s3 : -(16 / 25) ≤ s₂) (δ0 : 0 < δ * (1 + t) + (1 - t)) (δ1 : -1 ≤ δ)
    (δ2 : d * δ ≤ 1) (c0 : -t < c) (c1 : c < t) (t0 : 0 < t) (t1 : t ≤ 3 / 20) (m0 : 0 < m) (m1 : m ≤ 1 / 5) (d0 : 0 < d) (i : Fin 4) (j : Fin 7)
    (h1 : j ≠ (![1, 5, 3, 6] : Fin 4 → Fin 7) i) (h2 : j ≠ (![1, 5, 3, 6] : Fin 4 → Fin 7) (i + 1)) : let S : Fin 7 → ℝ := ![s₀, -1 + d * δ, s₂, -c, c, 1, -1]
    let T : Fin 7 → ℝ := ![m, -d, m, 1 + t, 1 - t, 0, 0]; let r : Fin 4 → Fin 7 := ![1, 5, 3, 6]
    0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  have δ3 : 0 < δ * (1 + t) + (1 - c) := by linarith only [δ0, c1]
  have w1 := mul_pos (by linarith only [δ2] : 0 < 2 - d * δ) m0
  have w2 := mul_pos d0 (by linarith only [s0, c0, c1, t1] : 0 < 1 - s₀)
  have w3 := mul_pos d0 (by linarith only [s2, c0, c1, t1] : 0 < 1 - s₂)
  have w4 := mul_pos (by linarith only [δ2, c0, c1, t1] : 0 < 2 - d * δ) (by linarith only [c0, c1, t1] : 0 < 1 + t)
  have w5 := mul_pos (by linarith only [δ2, c0, c1, t1] : 0 < 2 - d * δ) (by linarith only [c0, c1, t1] : 0 < 1 - t)
  have w6 := mul_pos d0 (by linarith only [c0, c1, t1] : 0 < 1 + c)
  have w7 := mul_pos d0 (by linarith only [c0, c1, t1] : 0 < 1 - c)
  have w8 := mul_pos t0 (by linarith only [s0, c0, c1, t1] : 0 < 1 - s₀)
  have w9 := mul_pos t0 (by linarith only [s2, c0, c1, t1] : 0 < 1 - s₂)
  have w10 := mul_pos t0 (by linarith only [s1, c0, c1, t1] : 0 < 1 + s₀)
  have w11 := mul_pos t0 (by linarith only [s3, c0, c1, t1] : 0 < 1 + s₂)
  have w12 := mul_nonneg m0.le (by linarith only [c1, t1] : 0 ≤ 3 / 20 - c)
  have w13 := mul_nonneg m0.le (by linarith only [c0, t1] : 0 ≤ 3 / 20 + c)
  have w14 := mul_pos d0 δ3
  have w15 := mul_nonneg m0.le (by linarith only [δ1] : 0 ≤ δ + 1)
  have w16 := mul_pos d0 (by linarith only [s1, c0, c1, t1, m1, w15] : 0 < δ * m + 1 + s₀)
  have w17 := mul_pos d0 (by linarith only [s3, c0, c1, t1, m1, w15] : 0 < δ * m + 1 + s₂)
  have w18 := mul_nonneg (by linarith only [c0, c1, t1] : 0 ≤ 1 - t) (by linarith only [δ1] : 0 ≤ δ + 1)
  have w19 := mul_pos d0 (by linarith only [c0, w18] : 0 < δ * (1 - t) + 1 + c)
  revert h1 h2
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem delta (H : Shape r h t p q m a b d) (K : Near r h t κ) : 0 < (b + κ * a) * (1 + t) + (1 - t) ∧ -1 ≤ b + κ * a ∧ d * (b + κ * a) ≤ 1 := by
  have k1 := K.le H
  have k0 := K.pos
  have a2 := H.a2
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, db, b0, a0, a1⟩ := H
  have w1 := mul_nonneg k0.le (by linarith only [a0] : 0 ≤ a + 1)
  have w2 := mul_nonneg k0.le (by linarith only [a2, t0, t1] : 0 ≤ 1 - a)
  have w3 := mul_nonneg d0.le (by linarith only [k1, w2] : 0 ≤ 2 / 5 - κ * a)
  have w4 := mul_nonneg t0.le (by linarith only [k1, b0, w1] : 0 ≤ b + κ * a + 11 / 15)
  exact ⟨by linarith only [k1, t0, t1, b0, w1, w4], by linarith only [k1, t0, t1, b0, w1], by linarith only [t0, t1, d1, db, w3]⟩

theorem outline_quad (D : Dual e f g) (H : Shape r h t p q m a b d) (K : Near r h t κ) : HasOutline (tiltedRoof e f g r h t p q m a b d) (e - κ • f) ![1, 5, 3, 6] := by
  obtain ⟨n1, a1, a2, a3⟩ := D κ 1 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 0 1
  obtain ⟨n3, c1, c2, c3⟩ := D 1 0 0
  have k1 := K.le H
  obtain ⟨δ0, δ1, δ2⟩ := delta H K
  obtain ⟨k0, k2, k3⟩ := K
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, -, -, -, -⟩ := H
  have w1 := mul_nonneg k0.le (by linarith only [p1] : 0 ≤ 1 / 10 - p)
  have w2 := mul_nonneg k0.le (by linarith only [p0] : 0 ≤ p + 1 / 10)
  refine outline_of_cross ![q + κ * (1 + p), -1 + d * (b + κ * a), q + κ * (p - 1), -(κ * r - h), κ * r - h, 1, -1] ![m, -d, m, 1 + t, 1 - t, 0, 0] (m₁ := n1) (m₂ := n2) ?_ ?_ ?_ ?_ ?_
    (quad_cross (by linarith only [k1, q1, w1]) (by linarith only [k0, k2, k3, t1, q0, w2]) (by linarith only [k0, k2, k3, t1, q1, w1])
      (by linarith only [k1, q0, w2]) δ0 δ1 δ2 (by linarith only [k2]) (by linarith only [k3]) t0 t1 m0 m1 d0)
  · intro h0
    have := congrArg (fun v => ⟪n3, v⟫) h0
    simp [inner_sub_right, inner_smul_right, c1, c2] at this
  · rw [inner_sub_right, inner_smul_right, a1, a2]; ring
  · rw [inner_sub_right, inner_smul_right, b1, b2]; ring
  · intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [val] <;> ring_nf; simp
  · intro j; rw [inner_tiltedRoof b1 b2 b3]; fin_cases j <;> simp [val]

/-- The diagonal `56` is in front. -/
theorem cross_quad (H : Shape r h t p q m a b d) (K : Near r h t κ) : let x := tiltedRoof e f g r h t p q m a b d
    ∃ y ∈ segment ℝ (x 5) (x 6), ∃ z ∈ segment ℝ (x 1) (x 3), ∃ s : ℝ, 0 < s ∧ y - z = s • (e - κ • f) := by
  intro x
  obtain ⟨δ0, δ1, δ2⟩ := delta H K
  obtain ⟨k0, k2, k3⟩ := K
  obtain ⟨r0, r1, h1, t0, t1, th, -, -, -, -, -, -, d0, d1, -, -, -, a1⟩ := H
  have hD : 0 < 1 + t + d := by linarith only [k2, k3, t1, d0]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = d / (1 + t + d) := ⟨_, rfl⟩
  have e1 : μ * (1 + t + d) = d := by rw [hμ]; exact div_mul_cancel₀ _ hD.ne'
  have μ0 : 0 < μ := by rw [hμ]; exact div_pos d0 hD
  have μ1 : μ < 1 := by rw [hμ, div_lt_one hD]; linarith only [k2, k3, t1]
  have e2 : (1 - μ) * d = μ * (1 + t) := by linarith only [e1]
  obtain ⟨c, hc⟩ : ∃ c, c = (1 - μ) * (-1 + d * (b + κ * a)) + μ * (h - κ * r) := ⟨_, rfl⟩
  have e3 : (1 - μ) * (d * (b + κ * a)) = μ * ((b + κ * a) * (1 + t)) := by linear_combination (b + κ * a) * e2
  have w1 := mul_pos μ0 δ0
  have w2 := mul_pos μ0 (by linarith only [k3] : 0 < t - (κ * r - h))
  have w3 := mul_nonneg (sub_pos.2 μ1).le (by linarith only [δ2] : 0 ≤ 1 - d * (b + κ * a))
  have w4 := mul_nonneg μ0.le (by linarith only [k2, k3, t1] : 0 ≤ 1 - (h - κ * r))
  have c0 : -1 ≤ c := by linarith only [hc, e3, w1, w2]
  have c1 : c ≤ 1 := by linarith only [μ1, hc, w3, w4]
  refine ⟨c • f, ⟨(1 + c) / 2, (1 - c) / 2, by linarith only [hc, e3, w1, w2], by linarith only [μ1, hc, w3, w4], by ring, ?_⟩, _,
    ⟨1 - μ, μ, by linarith only [μ1], μ0.le, by ring, rfl⟩, μ * (r - a * (1 + t)), mul_pos μ0 (by linarith only [a1]), ?_⟩
  · simp only [x, tiltedRoof, Matrix.cons_val]; module
  · have : c • f - ((1 - μ) • x 1 + μ • x 3) - (μ * (r - a * (1 + t))) • (e - κ • f) =
        (-(a * ((1 - μ) * d - μ * (1 + t)))) • e + (c - (1 - μ) * (-1 + d * b) - μ * h + κ * (μ * (r - a * (1 + t)))) • f + ((1 - μ) * d - μ * (1 + t)) • g := by
      simp only [x, tiltedRoof, Matrix.cons_val]; module
    have e4 : c - (1 - μ) * (-1 + d * b) - μ * h + κ * (μ * (r - a * (1 + t))) = 0 := by rw [hc]; linear_combination κ * a * e2
    rw [← sub_eq_zero, this, e4, e2]
    simp

/-! ### The two pentagons -/

/-- Bounds for the coordinates of the shadow next to the edge from `1` to `5`. The corner is at `(A, -v)`, and the hidden point is at `(A, -v')`. -/
structure Ring (c A η v v' H R τ : ℝ) : Prop where
  c0 : -(7 / 50) ≤ c
  c1 : c ≤ 7 / 50
  η0 : 0 < η
  η1 : η ≤ 4 / 25
  A0 : -(10 / 9 * η) ≤ A
  A1 : A ≤ 10 / 9 * η
  A2 : -(3 / 20) ≤ A
  A3 : A ≤ 3 / 20
  v0 : η ≤ v
  v1 : v ≤ 1 / 5
  v2 : 0 ≤ v'
  v3 : v' < v
  H0 : -(1 / 25) ≤ H
  H1 : H ≤ 6 / 25
  H2 : 0 < H + v
  R0 : 18 / 25 ≤ R
  R1 : R ≤ 49 / 50
  τ0 : -(1 / 25) ≤ τ
  τ1 : τ ≤ 3 / 20

variable {c A η v v' H R τ : ℝ}

/-- The positive products for the corner `v`, and for the hidden point if `v` is replaced by `v'`. -/
theorem ring_corner (B : Ring c A η v v' H R τ) {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ v) :
    0 < (1 + c - A) * (1 - τ + u) - (H + u) * (R - A) ∧ 0 < (1 - c + A) * (1 + τ + u) - (H + u) * (R + A) ∧ 0 < R * (1 + u) - τ * A := by
  obtain ⟨c0, c1, η0, η1, A0, A1, A2, A3, v0, v1, v2, v3, H0, H1, H2, R0, R1, τ0, τ1⟩ := B
  have w1 := mul_nonneg (by linarith only [c0, A3] : 0 ≤ 1 + c - A - 71 / 100) (by linarith only [u0, τ1] : 0 ≤ 1 - τ + u)
  have w2 := mul_nonneg (by linarith only [u1, v1, H1] : 0 ≤ 11 / 25 - (H + u)) (by linarith only [η1, A1, R0] : 0 ≤ R - A)
  have w3 := mul_nonneg (by linarith only [c1, A2] : 0 ≤ 1 - c + A - 71 / 100) (by linarith only [u0, τ0] : 0 ≤ 1 + τ + u)
  have w4 := mul_nonneg (by linarith only [u1, v1, H1] : 0 ≤ 11 / 25 - (H + u)) (by linarith only [A2, R0] : 0 ≤ R + A)
  have w5 := mul_nonneg (by linarith only [R0] : 0 ≤ R) u0
  have w6 := mul_bd (by linarith only [τ0] : -(3 / 20) ≤ τ) τ1 A2 A3
  exact ⟨by linarith only [u0, η0, η1, A2, R1, τ1, w1, w2], by linarith only [u0, A3, R1, τ0, w3, w4], by linarith only [R0, w5, w6]⟩

theorem ring_other (B : Ring c A η v v' H R τ) : 0 < R * (1 - H) - τ * (1 + c) ∧ 0 < R * (1 - H) + τ * (1 - c) ∧ 0 < R * (1 - η) + τ * A ∧
    0 < (R - (1 + c)) * (η - H) + (1 - τ - H) * (A + (1 + c)) ∧ 0 < (R - (1 - c)) * (η - H) + (1 + τ - H) * ((1 - c) - A) ∧
    0 < (1 + c - A) * (η + v) + 2 * A * (H + v) ∧ 0 < (1 - c + A) * (η + v) - 2 * A * (H + v) := by
  obtain ⟨c0, c1, η0, η1, A0, A1, A2, A3, v0, v1, v2, v3, H0, H1, H2, R0, R1, τ0, τ1⟩ := B
  have w1 := mul_nonneg (by linarith only [R0] : 0 ≤ R - 18 / 25) (by linarith only [η0, η1, H1] : 0 ≤ 1 - H)
  have w2 := mul_nonneg (by linarith only [τ1] : 0 ≤ 3 / 20 - τ) (by linarith only [c0] : 0 ≤ 1 + c)
  have w3 := mul_nonneg (by linarith only [τ0] : 0 ≤ τ + 1 / 25) (by linarith only [c1] : 0 ≤ 1 - c)
  have w4 := mul_nonneg (by linarith only [R0] : 0 ≤ R - 18 / 25) (by linarith only [η1] : 0 ≤ 1 - η)
  have w5 := mul_bd (by linarith only [η0, η1, τ0] : -(3 / 20) ≤ τ) τ1 A2 A3
  have w6 := mul_nonneg (by linarith only [c0, A2] : 0 ≤ A + (1 + c) - 71 / 100) (by linarith only [η0, η1, H1, τ1] : 0 ≤ 1 - τ - H)
  have w7 := mul_nonneg (by linarith only [c1, A3] : 0 ≤ (1 - c) - A - 71 / 100) (by linarith only [η0, η1, H1, τ0] : 0 ≤ 1 + τ - H)
  have w8 := mul_bd (by linarith only [c1, R0] : -(21 / 50) ≤ R - (1 + c)) (by linarith only [c0, η0, η1, R1])
    (by linarith only [η0, H1] : -(6 / 25) ≤ η - H) (by linarith only [η1, H0])
  have w9 := mul_bd (by linarith only [c0, R0] : -(21 / 50) ≤ R - (1 - c)) (by linarith only [c1, η0, η1, R1])
    (by linarith only [η0, H1] : -(6 / 25) ≤ η - H) (by linarith only [η1, H0])
  have w10 := mul_nonneg (by linarith only [A0] : 0 ≤ A + 10 / 9 * η) H2.le
  have w11 := mul_nonneg (by linarith only [A1] : 0 ≤ 10 / 9 * η - A) H2.le
  have w12 := mul_nonneg η0.le (by linarith only [v1, H1] : 0 ≤ 11 / 25 - (H + v))
  have w13 := mul_nonneg (by linarith only [c0, A3] : 0 ≤ 1 + c - A - 71 / 100) (by linarith only [η0, v0] : 0 ≤ η + v)
  have w14 := mul_nonneg (by linarith only [c1, A2] : 0 ≤ 1 - c + A - 71 / 100) (by linarith only [η0, v0] : 0 ≤ η + v)
  exact ⟨by linarith only [c1, η0, η1, H1, w1, w2], by linarith only [c0, η0, η1, H1, w1, w3], by linarith only [η1, w4, w5],
    by linarith only [η0, η1, H1, τ1, w6, w8], by linarith only [η0, η1, H1, τ0, w7, w9], by linarith only [η0, v0, w10, w12, w13],
    by linarith only [η0, v0, w11, w12, w14]⟩

theorem ring_cross (B : Ring c A η v v' H R τ) (s : Bool) (i : Fin 5) (j : Fin 7) : let r : Fin 5 → Fin 7 := bif s then ![1, 0, 4, 3, 2] else ![5, 0, 4, 3, 2]
    let S : Fin 7 → ℝ := ![1 + c, A, -1 + c, -R, R, A, -A]
    let T : Fin 7 → ℝ := ![H, bif s then -v else -v', H, 1 + τ, 1 - τ, bif s then -v' else -v, η]
    j ≠ r i → j ≠ r (i + 1) → 0 < (S (r (i + 1)) - S (r i)) * (T j - T (r i)) - (T (r (i + 1)) - T (r i)) * (S j - S (r i)) := by
  obtain ⟨a1, a2, a3⟩ := ring_corner B (B.v2.trans B.v3.le) le_rfl
  obtain ⟨b1, b2, b3⟩ := ring_corner B B.v2 B.v3.le
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := ring_other B
  obtain ⟨c0, c1, η0, η1, A0, A1, A2, A3, v0, v1, v2, v3, H0, H1, H2, R0, R1, τ0, τ1⟩ := B
  have w1 := mul_pos (by linarith only [c0, η1, A1] : 0 < 1 + c - A) (by linarith only [o6, o7, v0, τ0] : 0 < 1 + τ + v)
  have w2 := mul_pos H2 (by linarith only [A2, R0] : 0 < R + A)
  have w3 := mul_pos (by linarith only [c0, η1, A1] : 0 < 1 + c - A) (sub_pos.2 v3)
  have w4 := mul_pos (by linarith only [c1, A2] : 0 < 1 - c + A) (sub_pos.2 v3)
  have w5 := mul_pos (by linarith only [c1, A2] : 0 < 1 - c + A) (by linarith only [η0, η1, H1, τ1] : 0 < 1 - τ - H)
  have w6 := mul_pos H2 (by linarith only [c1, R0] : 0 < R + (1 - c))
  cases s <;> fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem edge_eq : tiltedRoof e f g r h t p q m a b d 5 - tiltedRoof e f g r h t p q m a b d 1 = (-(d * a)) • e + (2 - d * b) • f + (d - 0) • g := by
  simp only [tiltedRoof, Matrix.cons_val]; module

theorem ring_bounds_aux (H : Shape r h t p q m a b d) {ε N η A : ℝ} (hN : N = 2 - d * b) (hη : η * N = d - ε) (hA : A * N = d * a) (e0 : -(d / 10) ≤ ε) (e1 : ε ≤ d / 10) :
    0 < η ∧ η ≤ 4 / 25 ∧ 9 / 10 * d ≤ 31 / 15 * η ∧ -(10 / 9 * η) ≤ A ∧ A ≤ 10 / 9 * η ∧ -(3 / 20) ≤ A ∧ A ≤ 3 / 20 := by
  have a2 := H.a2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d0, d1, db, b0, a0, -⟩ := H
  have N0 : 7 / 5 ≤ N := by linarith only [hN, db]
  have N1 : N ≤ 31 / 15 := by linarith [mul_nonneg d0.le (by linarith only [b0] : 0 ≤ b + 1 / 3)]
  have N2 : 0 < N := by linarith only [hN, d0, d1, db]
  have η0 : 0 < η := pos_of_mul_pos_left (by rw [hη]; linarith only [e1, d0]) N2.le
  have da := mul_nonneg d0.le (by linarith only [a0] : 0 ≤ a + 1)
  have da' := mul_nonneg d0.le (by linarith only [a2, d0, d1] : 0 ≤ 1 - a)
  have le : ∀ {u v : ℝ}, u * N ≤ v * N → u ≤ v := fun h => le_of_mul_le_mul_right h N2
  refine ⟨η0, le (by linarith only [hN, hη, e0, d0, d1, db]), ?_, le (by linarith only [hη, hA, e1, da]), le
    (by linarith only [hη, hA, e1, da']),
    le (by linarith only [hN, hA, d0, d1, db, da]), le (by linarith only [hN, hA, d0, d1, db, da'])⟩
  linarith [mul_nonneg η0.le (by linarith only [N1] : 0 ≤ 31 / 15 - N)]

/-- The bounds are true if `ε` is small. -/
theorem ring_bounds (H : Shape r h t p q m a b d) {ε N η A : ℝ} (hN : N = 2 - d * b) (hη : η * N = d - ε) (hA : A * N = d * a) (e0 : -(d / 10) ≤ ε) (e1 : ε ≤ d / 10) {v v' : ℝ}
    (hv : v = η ∧ v' = η + ε ∧ ε < 0 ∨ v = η + ε ∧ v' = η ∧ 0 < ε) : Ring (p + q * A) A η v v' (m - q * η) (r - h * A) (t - h * η) := by
  obtain ⟨η0, η1, η2, A0, A1, A2, A3⟩ := ring_bounds_aux H hN hη hA e0 e1
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, -, -, -, -⟩ := H
  clear hN hη hA
  obtain ⟨w1, w1'⟩ := mul_bd q0 q1 A2 A3
  obtain ⟨w2, w2'⟩ := mul_bd (by linarith only [t0, t1, th] : -(3 / 20) ≤ h) h1 A2 A3
  have w3 := mul_nonneg (by linarith only [t0, th] : 0 ≤ h) η0.le
  have w4 := mul_nonneg (by linarith only [h1] : 0 ≤ 3 / 20 - h) η0.le
  have w5 := mul_nonneg (by linarith only [q1] : 0 ≤ 1 / 5 - q) η0.le
  have w6 := mul_nonneg (by linarith only [q0] : 0 ≤ q + 1 / 5) η0.le
  obtain ⟨v0, v1, v2, v3⟩ : η ≤ v ∧ v ≤ 1 / 5 ∧ 0 ≤ v' ∧ v' < v := by
    rcases hv with ⟨rfl, rfl, e2⟩ | ⟨rfl, rfl, e2⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [e0, d1, η1, e2, η2, e1]
  exact ⟨by linarith only [p0, w1], by linarith only [t0, t1, p1, w1'], η0, η1, A0, A1, A2, A3, v0, v1, v2, v3,
    by linarith only [η1, m0, w5], by linarith only [η1, t0, t1, m1, w6], by linarith only [η0, m0, w5, v0],
    by linarith only [r0, t0, t1, w2'], by linarith only [η0, η1, r1, w2], by linarith only [η1, t0, t1, w4], by linarith only [t1, w3]⟩

theorem outline_ring (D : Dual e f g) (H : Shape r h t p q m a b d) {ε : ℝ} (e0 : -(d / 10) ≤ ε) (e1 : ε ≤ d / 10) (s : Bool) (hs : bif s then 0 < ε else ε < 0) :
    HasOutline (tiltedRoof e f g r h t p q m a b d) ((-(d * a)) • e + (2 - d * b) • f + (d - ε) • g) (bif s then ![1, 0, 4, 3, 2] else ![5, 0, 4, 3, 2]) := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 - d * b := ⟨_, rfl⟩
  have N0 : 0 < N := by linarith [H.db]
  obtain ⟨η, h1⟩ : ∃ η, η = (d - ε) / N := ⟨_, rfl⟩
  obtain ⟨A, h2⟩ : ∃ A, A = d * a / N := ⟨_, rfl⟩
  have hη : η * N = d - ε := by rw [h1]; exact div_mul_cancel₀ _ N0.ne'
  have hA : A * N = d * a := by rw [h2]; exact div_mul_cancel₀ _ N0.ne'
  have hv : (bif s then η + ε else η) = η ∧ (bif s then η else η + ε) = η + ε ∧ ε < 0 ∨ (bif s then η + ε else η) = η + ε ∧ (bif s then η else η + ε) = η ∧ 0 < ε := by
    cases s
    · exact .inl ⟨rfl, rfl, hs⟩
    · exact .inr ⟨rfl, rfl, hs⟩
  have B := ring_bounds H hN hη hA e0 e1 hv
  obtain ⟨n1, a1, a2, a3⟩ := D 1 A 0
  obtain ⟨n2, b1, b2, b3⟩ := D 0 (-η) 1
  obtain ⟨n3, c1, c2, c3⟩ := D 0 1 0
  rw [← hN]
  refine outline_of_cross _ _ (m₁ := n1) (m₂ := n2) ?_ ?_ ?_ ?_ ?_ (ring_cross B s)
  · intro h0
    have := congrArg (fun v => ⟪n3, v⟫) h0
    simp only [inner_add_right, inner_smul_right, c1, c2, c3, inner_zero_right] at this
    linarith only [N0, this]
  · simp only [inner_add_right, inner_smul_right, a1, a2, a3]; linarith only [hA]
  · simp only [inner_add_right, inner_smul_right, b1, b2, b3]; linarith only [hη]
  · have k : d * a + A * (d * b) = 2 * A := by rw [← hA, hN]; ring
    intro j; rw [inner_tiltedRoof a1 a2 a3]; fin_cases j <;> simp [val] <;> linarith only [k]
  · have k : -(η * (d * b)) = d - ε - 2 * η := by rw [← hη, hN]; ring
    intro j; rw [inner_tiltedRoof b1 b2 b3]; cases s <;> fin_cases j <;> simp [val] <;> linarith only [k]

theorem closure_one (D : Dual e f g) (H : Shape r h t p q m a b d) : let x := tiltedRoof e f g r h t p q m a b d
    x 5 - x 1 ∈ closure {w | HasOutline x w ![1, 0, 4, 3, 2]} := by
  have k : Continuous fun ε : ℝ => (-(d * a)) • e + (2 - d * b) • f + (d - ε) • g := by fun_prop
  have d0 := H.d0
  intro x
  rw [show x 5 - x 1 = _ from edge_eq]
  refine mem_closure_of_tendsto (k.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 0 < d / 10)] with ε hε using outline_ring D H (by linarith [hε.1]) hε.2.le true hε.1

theorem closure_five (D : Dual e f g) (H : Shape r h t p q m a b d) : let x := tiltedRoof e f g r h t p q m a b d
    x 5 - x 1 ∈ closure {w | HasOutline x w ![5, 0, 4, 3, 2]} := by
  have k : Continuous fun ε : ℝ => (-(d * a)) • e + (2 - d * b) • f + (d - ε) • g := by fun_prop
  have d0 := H.d0
  intro x
  rw [show x 5 - x 1 = _ from edge_eq]
  refine mem_closure_of_tendsto (k.continuousAt.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] (0 : ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -(d / 10) < 0)] with ε hε using outline_ring D H hε.1.le (by linarith [hε.2]) false hε.2

/-! ### Linear functions

`(k, 1, z)` with `z = zP` or `z = zS`, and `(1, y, zT)`, are the three rays. -/

/-- The ray where the values at `e - k f` and `x 0 - x 4` are zero. -/
theorem ray_P (H : Shape r h t p q m a b d) {k z : ℝ} (k0 : 0 < k) (k1 : k ≤ 2 / 5) (hk : r * k = h + t) (hz : (1 - t - m) * z = k * (1 + p - r) + q + h) :
    0 < r * k - h - t * z ∧ 0 < (1 - p) * k + (1 - q) - m * z ∧ 0 < (1 - p - r) * k + (h - q) + (1 + t - m) * z ∧
      0 < (1 + p - d * a) * k + (1 + q - d * b) + (m + d) * z := by
  have a2 := H.a2
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, db, b0, a0, a1⟩ := H
  have G0 : 0 < 1 - t - m := by linarith only [t0, t1, m1]
  have w1 := mul_nonneg k0.le (by linarith only [r0, p1] : 0 ≤ 7 / 20 - (1 + p - r))
  have w2 := mul_nonneg k0.le (by linarith only [r1, p0] : 0 ≤ (1 + p - r) + 1 / 20)
  have z1 : z < 1 := by
    by_contra c
    linarith only [k1, hz, h1, t0, t1, q1, m1, w1, mul_nonneg G0.le (by linarith only [c] : 0 ≤ z - 1)]
  have z0 : -(7 / 20) ≤ z := by
    by_contra c
    linarith only [k1, hz, t0, t1, th, q0, m1, w2, mul_nonneg G0.le (by linarith only [c] : 0 ≤ -(7 / 20) - z)]
  have w3 := mul_pos t0 (sub_pos.2 z1)
  have w4 := mul_pos m0 (sub_pos.2 z1)
  have w5 := mul_pos k0 (by linarith only [t0, t1, p1] : 0 < 1 - p)
  have w6 := mul_nonneg d0.le (by linarith only [a2, t0, t1] : 0 ≤ 1 - a)
  have w7 := mul_pos k0 (by linarith only [t0, t1, p0, d1, w6] : 0 < 1 + p - d * a)
  have w8 := mul_nonneg (by linarith only [m0, d0] : 0 ≤ m + d) (by linarith only [z0] : 0 ≤ z + 7 / 20)
  refine ⟨by linarith only [hk, w3], by linarith only [k0, hk, h1, t0, t1, q1, m1, w1, w4], ?_,
    by linarith only [t0, t1, q0, m1, d1, db, w7, w8]⟩
  -- here the condition `t ≤ 4 h` is used
  have J : 0 < (1 - r) * (1 - m) + p * t := by
    linarith only [t0, t1, m1, mul_nonneg (by linarith only [r1] : 0 ≤ 1 - r - 1 / 20) (by linarith only [t0, t1, m1] : 0 ≤ 1 - m),
      mul_nonneg (by linarith only [p0] : 0 ≤ p + 1 / 10) t0.le]
  have K : 0 ≤ h * (1 - m) + q * t := by
    linarith [mul_nonneg (by linarith only [t0, th] : 0 ≤ h) (by linarith only [m1] : 0 ≤ 1 / 5 - m), mul_nonneg
      (by linarith only [q0] : 0 ≤ q + 1 / 5) t0.le]
  have e1 : (1 - t - m) * ((1 - p - r) * k + (h - q) + (1 + t - m) * z) = 2 * (k * ((1 - r) * (1 - m) + p * t) + (h * (1 - m) + q * t)) := by
    linear_combination (1 + t - m) * hz
  exact pos_of_mul_pos_right (by rw [e1]; linarith only [K, mul_pos k0 J]) G0.le

/-- The ray where the values at `x 5 - x 1` and `e - k f` are zero. -/
theorem ray_S (H : Shape r h t p q m a b d) {k z : ℝ} (k0 : 0 < k) (k1 : k ≤ 2 / 5) (hk : r * k = h + t) (hz : d * z = d * a * k - (2 - d * b)) :
    0 < r * k - h - t * z ∧ 0 < (1 - p) * k + (1 - q) - m * z ∧ (1 - p - r) * k + (h - q) + (1 + t - m) * z < 0 ∧
      (1 + p - d * a) * k + (1 + q - d * b) + (m + d) * z < 0 ∧ z < -5 := by
  have a2 := H.a2
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, db, b0, a0, a1⟩ := H
  have w1 := mul_nonneg d0.le (mul_nonneg k0.le (by linarith only [a2, t0, t1] : 0 ≤ 1 - a))
  have w2 := mul_nonneg d0.le (by linarith only [k1] : 0 ≤ 2 / 5 - k)
  have z1 : z < -5 := by
    by_contra c
    linarith only [hz, t0, t1, d1, db, w1, w2, mul_nonneg d0.le (by linarith only [c] : 0 ≤ z + 5)]
  have w3 := mul_pos t0 (by linarith only [t0, t1, z1] : 0 < -z)
  have w4 := mul_pos m0 (by linarith only [t0, t1, z1] : 0 < -z)
  have w5 := mul_pos k0 (by linarith only [t0, t1, p1] : 0 < 1 - p)
  have w6 := mul_nonneg k0.le (by linarith only [r0, p0] : 0 ≤ 7 / 20 - (1 - p - r))
  have w7 := mul_nonneg (by linarith only [t0, m1] : 0 ≤ (1 + t - m) - 4 / 5) (by linarith only [t0, t1, z1] : 0 ≤ -z)
  have w8 := mul_nonneg k0.le (by linarith only [p1] : 0 ≤ 1 / 10 - p)
  exact ⟨by linarith only [hk, t0, w3], by linarith only [t0, t1, q1, w4, w5], by linarith only [k1, h1, t0, t1, q0, z1, w6, w7],
    by linarith only [k1, hz, t0, t1, q1, w4, w8], z1⟩

theorem ray_T_bounds (H : Shape r h t p q m a b d) {y z : ℝ} (h1 : (2 - d * b) * y + d * z = d * a) (h2 : (1 - t - m) * z = (1 + p - r) + (q + h) * y) :
    -(13 / 80 + (1 + p - r) / 4) ≤ y ∧ y ≤ 1 / 4 ∧ -(7 / 10) ≤ z ∧ z ≤ 7 / 10 := by
  have a2 := H.a2
  obtain ⟨r0, r1, h1', t0, t1, th, p0, p1, q0, q1, m0, m1, d0, d1, db, b0, a0, -⟩ := H
  have G0 : 0 < 1 - t - m := by linarith only [t0, t1, m1]
  have h3 : ((2 - d * b) * (1 - t - m) + d * (q + h)) * y = d * (a * (1 - t - m) - (1 + p - r)) := by linear_combination (1 - t - m) * h1 - d * h2
  have den : 7 / 5 * (1 - t - m) - 1 / 25 ≤ (2 - d * b) * (1 - t - m) + d * (q + h) := by
    linarith only [d1, mul_nonneg (by linarith only [db] : 0 ≤ 2 - d * b - 7 / 5) G0.le,
      mul_nonneg d0.le (by linarith only [t0, th, q0] : 0 ≤ q + h + 1 / 5)]
  clear h1
  generalize (2 - d * b) * (1 - t - m) + d * (q + h) = F at h3 den
  obtain ⟨G, hG⟩ : ∃ G, G = 1 - t - m := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 1 + p - r := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = q + h := ⟨_, rfl⟩
  rw [← hG] at G0 h2 h3 den
  rw [← hv] at h2 h3 ⊢
  rw [← hc] at h2
  have G1 : 13 / 20 ≤ G := by linarith only [t1, m1, hG]
  have G2 : G ≤ 1 := by linarith only [t0, m0, hG]
  have v0 : -(1 / 20) ≤ v := by linarith only [r1, p0, hv]
  have v1 : v ≤ 7 / 20 := by linarith only [r0, p1, hv]
  have c0 : -(7 / 20) ≤ c := by linarith only [t0, t1, th, q0, hc]
  have c1 : c ≤ 7 / 20 := by linarith only [h1', q1, hc]
  clear hG hv hc r0 r1 h1' t0 t1 th p0 p1 q0 q1 m0 m1 db b0
  have F0 : 0 < F := by linarith only [d0, d1, den, G1]
  have y1 : y ≤ 1 / 4 := by
    refine le_of_mul_le_mul_left ?_ F0
    linarith [mul_nonneg d0.le (mul_nonneg G0.le (by linarith only [a2, d0, d1] : 0 ≤ 1 - a)),
      mul_nonneg d0.le (by linarith only [v0] : 0 ≤ v + 1 / 20), mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 5 - d)
      (by linarith only [d0, d1, G1] : 0 ≤ G + 1 / 20)]
  -- this lower bound is good if `v = 1 + p - r` is small
  have y0 : -(13 / 80 + v / 4) ≤ y := by
    refine le_of_mul_le_mul_left ?_ F0
    linarith [mul_nonneg (by linarith only [den] : 0 ≤ F - (7 / 5 * G - 1 / 25)) (by linarith only [d0, d1, v0] : 0 ≤ 13 / 80 + v / 4),
      mul_nonneg (by linarith only [G1] : 0 ≤ G - 13 / 20) (by linarith only [v0] : 0 ≤ v + 1 / 20),
      mul_nonneg d0.le (mul_nonneg G0.le (by linarith only [a0] : 0 ≤ a + 1)), mul_nonneg (by linarith only [d1] : 0 ≤ 1 / 5 - d)
        (by linarith only [d0, d1, G1, v0] : 0 ≤ G + v)]
  obtain ⟨w1, w2⟩ := mul_bd c0 c1 (by linarith only [v1, y0] : -(1 / 4) ≤ y) y1
  exact ⟨y0, y1, le_of_mul_le_mul_left (by linarith only [d0, d1, h2, G1, v0, w1]) G0, le_of_mul_le_mul_left
    (by linarith only [d0, d1, h2, G1, v1, w2]) G0⟩

theorem ray_T_slope (H : Shape r h t p q m a b d) {y : ℝ} (y0 : -(13 / 80 + (1 + p - r) / 4) ≤ y) : 0 < ((1 - r) * (1 - m) + p * t) + (h * (1 - m) + q * t) * y := by
  obtain ⟨r0, r1, h1, t0, t1, th, p0, p1, q0, q1, m0, m1, -, -, -, -, -, -⟩ := H
  have M0 : 0 ≤ 1 - m - 4 / 5 := by linarith only [m1]
  have K0 : 0 ≤ h * (1 - m) + q * t := by
    linarith only [th, mul_nonneg (by linarith only [t0, th] : 0 ≤ h) M0, mul_nonneg (by linarith only [q0] : 0 ≤ q + 1 / 5) t0.le]
  have K1 : h * (1 - m) + q * t ≤ 3 / 20 * (1 - m) + 3 / 100 := by
    linarith only [t1, mul_nonneg (by linarith only [h1] : 0 ≤ 3 / 20 - h) (by linarith only [t0, t1, m1] : 0 ≤ 1 - m),
      mul_nonneg (by linarith only [q1] : 0 ≤ 1 / 5 - q) t0.le]
  generalize h * (1 - m) + q * t = K at K0 K1
  have u1 := mul_nonneg K0 (by linarith only [y0] : 0 ≤ y + (13 / 80 + (1 + p - r) / 4))
  have u2 := mul_nonneg (by linarith only [K1] : 0 ≤ 3 / 20 * (1 - m) + 3 / 100 - K)
    (by linarith only [r1, t0, t1, p0] : 0 ≤ 13 / 80 + (1 + p - r) / 4)
  have u3 := mul_nonneg M0 (by linarith only [r1] : 0 ≤ 19 / 20 - r)
  have u4 := mul_nonneg m0.le (by linarith only [p0] : 0 ≤ p + 1 / 10)
  have u5 : -(3 / 200) + 3 / 40 * (p + 1 / 10) ≤ p * t := by
    rcases le_total 0 p with s | s
    · linarith only [p1, mul_nonneg s t0.le]
    · linarith only [p0, mul_nonneg (neg_nonneg.2 s) (by linarith only [t1] : 0 ≤ 3 / 20 - t)]
  linarith only [r1, t0, t1, p0, m1, u1, u2, u3, u4, u5]

/-- The ray where the values at `x 5 - x 1` and `x 0 - x 4` are zero. -/
theorem ray_T (H : Shape r h t p q m a b d) {y z : ℝ} (h1 : (2 - d * b) * y + d * z = d * a) (h2 : (1 - t - m) * z = (1 + p - r) + (q + h) * y) :
    0 < r - h * y - t * z ∧ 0 < (1 - p) + (1 - q) * y - m * z ∧ 0 < (1 - p - r) + (h - q) * y + (1 + t - m) * z ∧
      0 < (1 + p - d * a) + (1 + q - d * b) * y + (m + d) * z ∧ y ≤ 1 / 4 := by
  obtain ⟨y0, y1, z0, z1⟩ := ray_T_bounds H h1 h2
  have J := ray_T_slope H y0
  have e1 : (1 - t - m) * ((1 - p - r) + (h - q) * y + (1 + t - m) * z) = 2 * (((1 - r) * (1 - m) + p * t) + (h * (1 - m) + q * t) * y) := by
    linear_combination (1 + t - m) * h2
  obtain ⟨r0, r1, h1', t0, t1, th, p0, p1, q0, q1, m0, m1, -, -, -, -, -, -⟩ := H
  have y2 : -(1 / 4) ≤ y := by linarith only [y0, r0, p1]
  obtain ⟨w1, w1'⟩ := mul_bd (by linarith only [t0, t1, th] : -(3 / 20) ≤ h) h1' y2 y1
  obtain ⟨w2, w2'⟩ := mul_bd (by linarith only [t0, t1] : -(3 / 20) ≤ t) t1 z0 z1
  obtain ⟨w3, w3'⟩ := mul_bd (by linarith only [t0, t1, m0] : -(1 / 5) ≤ m) m1 z0 z1
  obtain ⟨w4, w4'⟩ := mul_bd q0 q1 y2 y1
  refine ⟨by linarith only [h2, z1, t0, t1, p0, w3, w4], by linarith only [h2, y0, z1, r1, t0, t1, p1, w1, w2], ?_,
    by linarith only [h1, y1, t0, t1, p0, w3, w4], y1⟩
  refine pos_of_mul_pos_right (?_ : 0 < (1 - t - m) * _) (by linarith only [t0, t1, m1])
  rw [e1]
  linarith only [J]

/-- The inequalities between the values of a linear function. -/
theorem signs (H : Shape r h t p q m a b d) {X Y Z : ℝ} (U : 0 < -(d * a * X) + (2 - d * b) * Y + d * Z) (W : (h + t) * Y ≤ r * X) : let V := val r h t p q m a b d X Y Z
    (V 4 ≤ V 0 → V 3 < V 4 ∧ V 2 < V 5) ∧ (V 0 ≤ V 4 → V 2 < V 3 ∧ V 1 < V 0) := by
  have d0 := H.d0
  have r0 : 0 < r := by linarith only [H.r0]
  have G0 : 0 < 1 - t - m := by linarith only [H.t1, H.m1]
  obtain ⟨k, hk'⟩ : ∃ k, k = (h + t) / r := ⟨_, rfl⟩
  have hk : r * k = h + t := by rw [hk']; field_simp
  have k0 : 0 < k := by rw [hk']; exact div_pos (by linarith [H.t0, H.th]) r0
  have k1 : k ≤ 2 / 5 := by rw [hk', div_le_iff₀ r0]; linarith [H.r0, H.h1, H.t1]
  obtain ⟨zP, hP⟩ : ∃ z, (1 - t - m) * z = k * (1 + p - r) + q + h := ⟨(k * (1 + p - r) + q + h) / (1 - t - m), by field_simp⟩
  obtain ⟨zS, hS⟩ : ∃ z, d * z = d * a * k - (2 - d * b) := ⟨(d * a * k - (2 - d * b)) / d, by field_simp⟩
  have F0 : 0 < (2 - d * b) * (1 - t - m) + d * (q + h) := by
    linarith only [G0, mul_nonneg (by linarith only [H.db] : 0 ≤ 2 - d * b - 7 / 5) G0.le,
      mul_nonneg d0.le (by linarith only [H.q0, H.t0, H.th] : 0 ≤ q + h + 1 / 5), H.d1, H.t1, H.m1]
  obtain ⟨y, hy⟩ : ∃ y, y = d * (a * (1 - t - m) - (1 + p - r)) / ((2 - d * b) * (1 - t - m) + d * (q + h)) := ⟨_, rfl⟩
  have hy' : ((2 - d * b) * (1 - t - m) + d * (q + h)) * y = d * (a * (1 - t - m) - (1 + p - r)) := by rw [hy]; exact mul_div_cancel₀ _ F0.ne'
  obtain ⟨zT, hT⟩ : ∃ z, (1 - t - m) * z = (1 + p - r) + (q + h) * y := ⟨((1 + p - r) + (q + h) * y) / (1 - t - m), by field_simp⟩
  have hT' : (2 - d * b) * y + d * zT = d * a := by
    refine mul_left_cancel₀ G0.ne' ?_
    linear_combination hy' + d * hT
  obtain ⟨P1, P2, P3, P4⟩ := ray_P H k0 k1 hk hP
  obtain ⟨S1, S2, S3, S4, S5⟩ := ray_S H k0 k1 hk hS
  obtain ⟨T1, T2, T3, T4, T5⟩ := ray_T H hT' hT
  have zP0 : -5 < zP := by
    by_contra c
    linarith only [G0, k1, hP, mul_nonneg G0.le (by linarith only [c] : 0 ≤ -5 - zP),
      mul_nonneg k0.le (by linarith only [H.p0, H.r1] : 0 ≤ 1 + p - r + 1 / 20), H.q0, H.th, H.t1, H.m1]
  have gap : 0 < zP - zS := by linarith only [S5, zP0]
  have ky : 0 < 1 - k * y := by linarith [mul_nonneg k0.le (by linarith only [T5] : 0 ≤ 1 / 4 - y)]
  have W' : 0 ≤ X - k * Y := by
    have : 0 ≤ r * (X - k * Y) := by linarith only [W, show r * (k * Y) = (h + t) * Y by rw [← hk]; ring]
    exact nonneg_of_mul_nonneg_right this r0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (X - k * Y) / (1 - k * y) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg W' ky.le
  have hμ' : μ * (1 - k * y) = X - k * Y := by rw [hμ]; exact div_mul_cancel₀ _ ky.ne'
  obtain ⟨l, hl⟩ : ∃ l, l = ((Z - μ * zT) - zS * (Y - μ * y)) / (zP - zS) := ⟨_, rfl⟩
  have hl' : l * (zP - zS) = (Z - μ * zT) - zS * (Y - μ * y) := by rw [hl]; exact div_mul_cancel₀ _ gap.ne'
  obtain ⟨n, hn⟩ : ∃ n, n = Y - μ * y - l := ⟨_, rfl⟩
  have eY : Y = l + μ * y + n := by rw [hn]; ring
  have eX : X = l * k + μ + n * k := by rw [hn]; linear_combination -hμ'
  have eZ : Z = l * zP + μ * zT + n * zS := by rw [hn]; linear_combination -hl'
  have l0 : 0 < l := by
    have : 0 < d * (l * (zP - zS)) := by
      have : d * (l * (zP - zS)) = -(d * a * X) + (2 - d * b) * Y + d * Z := by
        rw [eX, eY, eZ]; linear_combination -μ * hT' - (l + n) * hS
      rw [this]; exact U
    exact pos_of_mul_pos_left (pos_of_mul_pos_right this d0.le) gap.le
  have eF : (1 + p - r) * X + (q + h) * Y - (1 - t - m) * Z = n * ((1 - t - m) * (zP - zS)) := by
    rw [eX, eY, eZ]; linear_combination -μ * hT - (l + n) * hP
  have g0 := mul_pos G0 gap
  have p1 := mul_pos l0 P1
  have p2 := mul_pos l0 P2
  have p3 := mul_pos l0 P3
  have p4 := mul_pos l0 P4
  have t1 := mul_nonneg μ0 T1.le
  have t2 := mul_nonneg μ0 T2.le
  have t3 := mul_nonneg μ0 T3.le
  have t4 := mul_nonneg μ0 T4.le
  constructor
  · intro hF
    simp only [val, Matrix.cons_val] at hF ⊢
    have n0 : 0 ≤ n := nonneg_of_mul_nonneg_left (by rw [← eF]; linarith only [hF]) g0
    have s1 := mul_nonneg n0 S1.le
    have s2 := mul_nonneg n0 S2.le
    rw [eX, eY, eZ]
    constructor <;> linarith only [p1, t1, s1, p2, t2, s2]
  · intro hF
    simp only [val, Matrix.cons_val] at hF ⊢
    have n0 : n ≤ 0 := by
      by_contra c
      linarith only [eF, hF, mul_pos (not_le.1 c) g0]
    have s3 := mul_nonneg_of_nonpos_of_nonpos n0 S3.le
    have s4 := mul_nonneg_of_nonpos_of_nonpos n0 S4.le
    rw [eX, eY, eZ]
    constructor <;> linarith only [p3, t3, s3, p4, t4, s4]

theorem locallyRupert (D : Dual e f g) (H : Shape r h t p q m a b d) : IsLocallyRupert (univ.image (tiltedRoof e f g r h t p q m a b d)) := by
  refine leverAlongAnEdgeIsLocallyRupert _ (injective D H) fun n ne nQ => ?_
  obtain ⟨X, hX⟩ : ∃ X, ⟪n, e⟫ = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, ⟪n, f⟫ = Y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, ⟪n, g⟫ = Z := ⟨_, rfl⟩
  have r0 : 0 < r := by linarith [H.r0]
  have U : 0 < -(d * a * X) + (2 - d * b) * Y + d * Z := by
    rw [edge_eq] at ne
    simp only [inner_add_right, inner_smul_right, hX, hY, hZ] at ne
    linarith
  have W : (h + t) * Y ≤ r * X := by
    -- take the limit of the views `e - κ f`
    have k0 : 0 < (h + t) / r := div_pos (by linarith [H.t0, H.th]) r0
    have k1 : (h - t) / r < (h + t) / r := by gcongr; linarith [H.t0]
    have ev : ∀ᶠ κ : ℝ in 𝓝[<] ((h + t) / r), κ * Y ≤ X := by
      filter_upwards [Ioo_mem_nhdsLT k0, Ioo_mem_nhdsLT k1] with κ h1 h2
      have K : Near r h t κ := ⟨h1.1, (div_lt_iff₀ r0).1 h2.1, (lt_div_iff₀ r0).1 h1.2⟩
      have := nQ _ ⟨3, 6, by decide, outline_quad D H K, cross_quad H K⟩
      rw [inner_sub_right, inner_smul_right, hX, hY] at this
      linarith
    have c : ContinuousAt (fun κ : ℝ => κ * Y) ((h + t) / r) := by fun_prop
    have := le_of_tendsto (c.tendsto.mono_left nhdsWithin_le_nhds) ev
    rw [div_mul_eq_mul_div, div_le_iff₀ r0] at this
    linarith
  obtain ⟨s1, s2⟩ := signs H U W
  have V := inner_tiltedRoof (r := r) (h := h) (t := t) (p := p) (q := q) (m := m) (a := a) (b := b) (d := d) hX hY hZ
  rcases lt_trichotomy (val r h t p q m a b d X Y Z 0) (val r h t p q m a b d X Y Z 4) with F | F | F
  · obtain ⟨k1, k2⟩ := s2 F.le
    refine ⟨2, _, by decide, closure_one D H, 2, fun i => ?_⟩
    simp only [V]
    fin_cases i
    exacts [fun _ _ => .inr k2, fun _ _ => .inr F, fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => .inl k1]
  · obtain ⟨k1, k2⟩ := s2 F.le
    obtain ⟨k3, k4⟩ := s1 F.ge
    refine ⟨2, _, by decide, closure_one D H, 1, fun i => ?_⟩
    simp only [V]
    fin_cases i
    exacts [fun _ _ => .inr k2, fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => .inl k3, fun _ _ => .inl k1]
  · obtain ⟨k3, k4⟩ := s1 F.le
    refine ⟨2, _, by decide, closure_five D H, 0, fun i => ?_⟩
    simp only [V]
    fin_cases i
    exacts [fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ _ => .inl F, fun _ _ => .inl k3, fun _ _ => .inr k4]

end TiltedRoof

open TiltedRoof in
theorem tiltedRoofIsLocallyRupert : TiltedRoofIsLocallyRupert := by
  intro e f g r h t p q m a b d hi r0 r1 h1 t0 t1 th hp hq m0 m1 d0 d1 db b0 a0 a1
  rw [abs_le] at hp hq
  exact locallyRupert (FoldedRoof.dual hi) ⟨r0, r1, h1, t0, t1, th, hp.1, hp.2, hq.1, hq.2, m0, m1, d0, d1, db, b0, a0, a1⟩

end MinimalityExtra
