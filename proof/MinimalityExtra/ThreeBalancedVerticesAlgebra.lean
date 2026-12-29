module

public import MinimalityExtra.FiveWrongOrdersAlgebra

/-!
# Inequalities for a bipyramid over a pentagon with three balanced vertices

The inequalities for `BipyramidWithWrongOrdersIsLocallyRupert`, if three vertices are balanced, in terms of real numbers. The pentagon is `A B C D E`, the apexes are `P`, `Q`. In the projection along `PQ`, the vertices are
`A = (1, 0)`, `B = (0, 1)`, `C = (-p, q)`, `D = (-r, -s)`, `E = (-t, -l)`, and `[X, y]` is the determinant of `X` and `y`. The third coordinates of the vertices are `0`, `0`, `i`, `j`, `k`, and those of `P`, `Q` are `1`, `-1`.
`u₁`, `u₂`, `u₃`, `u₄`, `u₀` are the outer normals of the faces at `BC`, `CD`, `DE`, `EA`, `AB` with the apex `P`, and `v₁`, ... are those with the apex `Q`. The value of a normal is `1` on its face.

- `Nums`: `a`, ..., `e` are the numbers with `u₀ - u₄ = a [A, y]`, `u₁ - u₀ = b [B, y]` and so on. `a'`, ..., `e'` are those for the apex `Q`.
- `CenD`: There is a view in which the faces at `D` are hidden and all others are visible. `Lab`: A view at `C` in the plane of the face `EAQ`.
- `wall`, `at_xs`: Conditions for `CenD`, for the views `(x, 1)` in the plane of the face `EAQ`. `upper`, `upper'`: The sign of `u₁` there.
- `label`: The first case, in which the view `w` with `u₂ = v₁ = 0` has `v₄ < 0`. Then `CenD` or `Lab` is true.
- `last`: The last case. Then `CenD` is true.
- `View`: A limit of views in which the faces at `B` are hidden. `view_w`, `view_ring`, `view_quad`: Three such views. `values`, `point_ring`, `point_quad`: The second view, from a point of `AC` to a point of `PQ`.

The wrong order at `B` may be weak (`D₀ c' ≤ b' (p - r)`), except when `p c = 2` and `p b' = 2`.
-/

@[expose] public section

namespace MinimalityExtra.ThreeBalancedVertices

open FiveWrongOrders (small)

structure Nums (p q r s t l i j k a b c d e a' b' c' d' e' : ℝ) : Prop where
  p0 : 0 < p
  q0 : 0 < q
  r0 : 0 < r
  s0 : 0 < s
  l0 : 0 < l
  t0 : 0 ≤ t
  de : 0 < r * l - s * t
  a0 : 0 < a
  b0 : 0 < b
  c0 : 0 < c
  d0 : 0 < d
  e0 : 0 < e
  a0' : 0 < a'
  b0' : 0 < b'
  c0' : 0 < c'
  d0' : 0 < d'
  e0' : 0 < e'
  cA : a = p * c + r * d + t * e
  cB : b + q * c = s * d + l * e
  cA' : a' = p * c' + r * d' + t * e'
  cB' : b' + q * c' = s * d' + l * e'
  C1 : -p + q + i + p * b = 1
  C2 : -p + q - i + p * b' = 1
  D1 : -r - s + j + r * b + (p * s + q * r) * c = 1
  D2 : -r - s - j + r * b' + (p * s + q * r) * c' = 1
  D3 : -r - s + j + s * a + (r * l - s * t) * e = 1
  D4 : -r - s - j + s * a' + (r * l - s * t) * e' = 1
  E1 : -t - l + k + l * a = 1
  E2 : -t - l - k + l * a' = 1
  F : t * b' < l * a'

variable {p q r s t l i j k a b c d e a' b' c' d' e' x : ℝ}

/-- There is a view in which the faces at `D` are hidden, and all others are visible. -/
def CenD (p q t l a b c e a' b' c' e' : ℝ) : Prop :=
  ∃ α β γ : ℝ, (α + β + γ - b * α - c * (p * β + q * α) < 0 ∧ α + β + γ - a * β - e * (l * α - t * β) < 0 ∧
      0 < α + β + γ - a * β ∧ 0 < α + β + γ ∧ 0 < α + β + γ - b * α) ∧
    α + β - γ - b' * α - c' * (p * β + q * α) < 0 ∧ α + β - γ - a' * β - e' * (l * α - t * β) < 0 ∧
      0 < α + β - γ - a' * β ∧ 0 < α + β - γ ∧ 0 < α + β - γ - b' * α

/-- A view `ρ • (P - C) - (D - C)`. -/
def Lab (p q r s i j a b' a' : ℝ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ (ρ * p + r - p) + (s + q - ρ * q) - (ρ * (1 - i) - j + i) - a' * (s + q - ρ * q) = 0 ∧ (ρ * p + r - p) + (s + q - ρ * q) + (ρ * (1 - i) - j + i) - a * (s + q - ρ * q) < 0 ∧
    0 < (ρ * p + r - p) + (s + q - ρ * q) + (ρ * (1 - i) - j + i) ∧ 0 < (ρ * p + r - p) + (s + q - ρ * q) - (ρ * (1 - i) - j + i) - b' * (ρ * p + r - p)

/-- Lemma D: Some faces may be seen from the side. -/
theorem cenD_of (α β γ : ℝ) (h2 : α + β + γ - b * α - c * (p * β + q * α) ≤ 0) (h3 : α + β + γ - a * β - e * (l * α - t * β) ≤ 0)
    (h4 : 0 < α + β + γ - a * β) (h0 : 0 < α + β + γ) (h1 : 0 < α + β + γ - b * α)
    (k2 : α + β - γ - b' * α - c' * (p * β + q * α) < 0) (k3 : α + β - γ - a' * β - e' * (l * α - t * β) < 0)
    (k4 : 0 ≤ α + β - γ - a' * β) (k0 : 0 ≤ α + β - γ) (k1 : 0 ≤ α + β - γ - b' * α) : CenD p q t l a b c e a' b' c' e' := by
  obtain ⟨ε, ε0, h⟩ := exists_between (lt_min (lt_min h4 (lt_min h0 h1)) (lt_min (neg_pos.2 k2) (neg_pos.2 k3)))
  simp only [lt_min_iff] at h
  obtain ⟨⟨g4, g0, g1⟩, g2, g3⟩ := h
  exact ⟨α, β, γ - ε, ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, by linarith, by linarith, by linarith, by linarith, by linarith⟩

section
variable (N : Nums p q r s t l i j k a b c d e a' b' c' d' e')
include N

theorem Nums.D0 : 0 < p * s + q * r := add_pos (mul_pos N.p0 N.s0) (mul_pos N.q0 N.r0)

theorem Nums.sumE : l * (r * l - s * t) * (e + e') = 2 * (r * l - s * t + l - s) := by linear_combination l * (N.D3 + N.D4) - s * (N.E1 + N.E2)

/-- The views `(x, 1)` in the plane `v₄ = 0`. -/
theorem wall (x : ℝ) (h2 : (2 - (b + q * c)) * x + (2 - p * c) - a' ≤ 0) (h3 : 2 * x + 2 - a' - a - e * (l * x - t) ≤ 0) (h4 : 0 < 2 * x + 2 - a' - a)
    (h1 : 0 < 2 * x + 2 - a' - b * x) (k1 : b' * x ≤ a') (k2 : a' - b' * x - c' * (p + q * x) < 0) (k3 : t < l * x) : CenD p q t l a b c e a' b' c' e' := by
  have := mul_pos N.e0' (sub_pos.2 k3)
  have := N.a0
  have := N.a0'
  exact cenD_of x 1 (x + 1 - a') (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- `u₂` and `u₃` in this plane. -/
theorem u_two (x : ℝ) : (2 - (b + q * c)) * x + (2 - p * c) - a' = 2 * x + 2 - a' - a - e * (l * x - t) - d * (s * x - r) := by linear_combination N.cA - x * N.cB
theorem v_two (x : ℝ) : a' - b' * x - c' * (p + q * x) = -(e' * (l * x - t)) - d' * (s * x - r) := by linear_combination N.cA' - x * N.cB'
theorem u_three (x : ℝ) : l * (2 * x + 2 - a' - a - e * (l * x - t)) = (2 - l * e) * (l * x - t) - 2 := by linear_combination -N.E1 - N.E2
theorem u_four (x : ℝ) : l * (2 * x + 2 - a' - a) = 2 * (l * x - (1 + t)) := by linear_combination -N.E1 - N.E2

theorem at_zero (hx : (2 - l * e) * (l * x - t) = 2) : (s * x - r) * (2 - l * e) = 2 - (r * l - s * t) * e' :=
  mul_left_cancel₀ N.l0.ne' (by linear_combination s * hx + l * (N.D3 + N.D4) - s * (N.E1 + N.E2))

/-- `C` is below `D` in the plane `v₃ = 0`, or in the plane `u₃ = 0`. -/
theorem below (rp : r < p) : (r * l - s * t) * e < p * b + q * a ∧ (r * l - s * t) * e' < p * b' + q * a' := by
  have e1 : p * b + q * a = (p * s + q * r) * d + (p * l + q * t) * e := by linear_combination p * N.cB + q * N.cA
  have e2 : p * b' + q * a' = (p * s + q * r) * d' + (p * l + q * t) * e' := by linear_combination p * N.cB' + q * N.cA'
  have k := add_pos_of_pos_of_nonneg (mul_pos N.l0 (sub_pos.2 rp)) (mul_nonneg N.t0 (add_pos N.s0 N.q0).le)
  constructor
  · rw [e1]; linarith [mul_pos N.D0 N.d0, mul_pos k N.e0]
  · rw [e2]; linarith [mul_pos N.D0 N.d0', mul_pos k N.e0']

/-- Lemma U. -/
theorem upper (P : b * c' ≤ b' * c) (hx : (2 - l * e) * (l * x - t) = 2) (h : 0 ≤ s * x - r) (k1 : b' * x ≤ a') : 0 < 2 * x + 2 - a' - b * x := by
  have e1 := at_zero N hx
  have e2 : s * c' * (2 * x + 2 - a' - b * x) = (s * x - r) * (b' * c - b * c') + (s * x - r) * (l * e * c') + (r * l - s * t) * e' * c + s * c * (a' - b' * x) := by
    linear_combination (-(c + c')) * (N.D4 - N.D2) - c' * (N.D1 + N.D2) + c' * e1
  refine pos_of_mul_pos_right (a := s * c') ?_ (mul_pos N.s0 N.c0').le
  rw [e2]
  linarith [mul_nonneg h (sub_nonneg.2 P), mul_nonneg h (mul_pos (mul_pos N.l0 N.e0) N.c0').le, mul_pos (mul_pos N.de N.e0') N.c0, mul_nonneg (mul_pos N.s0 N.c0).le (sub_nonneg.2 k1)]

/-- Lemma X. -/
theorem upper' (P : b * c' ≤ b' * c) (h2 : l * e + b' ≤ 2) (ls : s < l) (hx : b' * x = a') (h4 : 1 + t < l * x) : 0 < 2 * x + 2 - a' - b * x := by
  have p0 := N.p0
  have b0 := N.b0'
  have x0 : 0 < x := pos_of_mul_pos_right (a := l) (by linarith [N.t0]) N.l0.le
  have eU : p * (2 * x + 2 - a' - b * x) = 2 * (p - (1 - q) * x) := by linear_combination p * hx - x * (N.C1 + N.C2)
  refine pos_of_mul_pos_right (a := p) ?_ p0.le
  rw [eU]
  by_contra! H
  have q1 : 0 < 1 - q := pos_of_mul_pos_left (b := x) (by linarith) x0.le
  have I : l * ((p * s + q * r) * c') = 2 * (l - s) + s * b' * (l * x - t) + (2 - l * e - b') * (r * l - s * t) := by
    linear_combination (-l) * (N.D4 - N.D2) + l * (N.D3 + N.D4) - s * (N.E1 + N.E2) - s * l * hx
  have J : (p * s + q * r) * c' * (1 + p - q) ≤ b' * (p * s + q * r + p - r) := by
    have h := mul_nonneg (mul_pos p0 N.D0).le (sub_nonneg.2 P)
    have e1 : p * (p * s + q * r) * (b' * c - b * c') = 2 * (b' * (p * s + q * r + p - r)) - 2 * ((p * s + q * r) * c' * (1 + p - q)) := by
      linear_combination b' * (p * (N.D1 + N.D2) - r * (N.C1 + N.C2)) - (p * s + q * r) * c' * (N.C1 + N.C2)
    linarith
  have K : b' * (l - s + s * (l * x - t)) ≤ l * ((p * s + q * r) * c') := by
    rw [I]
    linarith [mul_nonneg (show 0 ≤ 2 - b' by linarith [mul_pos N.l0 N.e0]) (sub_pos.2 ls).le, mul_nonneg (show 0 ≤ 2 - l * e - b' by linarith) N.de.le]
  have M : (1 + p - q) * (l - s + s * (l * x - t)) ≤ l * (p * s + q * r + p - r) := by
    refine le_of_mul_le_mul_left (a := b') ?_ b0
    linarith [mul_le_mul_of_nonneg_left K (show 0 ≤ 1 + p - q by linarith), mul_le_mul_of_nonneg_left J N.l0.le]
  linarith [mul_pos (mul_pos p0 N.s0) (sub_pos.2 h4), mul_pos q1 (sub_pos.2 ls), mul_pos q1 N.de, mul_nonneg (mul_pos N.s0 N.l0).le (show 0 ≤ (1 - q) * x - p by linarith)]

/-- The view with `u₃ = v₄ = 0`. -/
theorem at_xs (P : b * c' ≤ b' * c) (g0 : 0 < 2 - l * e) (hx : (2 - l * e) * (l * x - t) = 2) (h : 0 ≤ s * x - r) (k1 : b' * x ≤ a') : CenD p q t l a b c e a' b' c' e' := by
  have z0 : 0 < l * x - t := pos_of_mul_pos_right (by rw [hx]; norm_num) g0.le
  have u3 : 2 * x + 2 - a' - a - e * (l * x - t) = 0 := by
    have := u_three N x
    rw [hx, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left N.l0.ne'
  refine wall N x ?_ u3.le ?_ (upper N P hx h k1) k1 ?_ (by linarith)
  · rw [u_two N, u3]; linarith [mul_nonneg N.d0.le h]
  · linarith [mul_pos N.e0 z0]
  · rw [v_two N]; linarith [mul_pos N.e0' z0, mul_nonneg N.d0'.le h]

/-! ### The first case -/

/-- What is known after `BipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert`, for two edges. -/
structure Known (p q r s b c b' c' : ℝ) : Prop where
  P : b * c' ≤ b' * c
  rp : r < p
  W : (p * s + q * r) * c' ≤ b' * (p - r)
  T0 : p * c ≤ 2
  ne : ¬ (p * c = 2 ∧ p * b' = 2)

variable (K : Known p q r s b c b' c')
include K

theorem Known.pb : 2 < p * b' := by
  have e1 : (p - r) * (p * b' - 2) = p * (b' * (p - r) - (p * s + q * r) * c') + (p * s + q * r) * (2 - p * c) := by linear_combination p * (N.D1 + N.D2) - r * (N.C1 + N.C2)
  have m1 := mul_nonneg N.p0.le (sub_nonneg.2 K.W)
  have m2 := mul_nonneg N.D0.le (sub_nonneg.2 K.T0)
  have pr := sub_pos.2 K.rp
  have h : 0 ≤ p * b' - 2 := nonneg_of_mul_nonneg_right (by rw [e1]; linarith) pr
  refine sub_pos.1 (h.lt_of_ne' fun z => K.ne ⟨?_, by linarith⟩)
  rw [z, mul_zero] at e1
  have : (p * s + q * r) * (2 - p * c) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left N.D0.ne'
  linarith

theorem Known.b2 : b + q * c < 2 := by
  refine lt_of_mul_lt_mul_left (a := p) ?_ N.p0.le
  linarith [N.C1, N.C2, K.pb N, mul_nonneg N.q0.le (sub_nonneg.2 K.T0)]

/-- The view with `u₂ = v₄ = 0` is a multiple of a view at `C`. -/
theorem rho (h2 : (2 - (b + q * c)) * x + (2 - p * c) - a' = 0) (y : 0 < p + q * x) :
    ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ κ * x = ρ * p + r - p ∧ κ = s + q - ρ * q ∧ κ * (x + 1 - a') = ρ * (1 - i) - j + i ∧ κ * (a' - b' * x - c' * (p + q * x)) = -(2 * ρ) := by
  have q0 := N.q0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (p * s + q * r) / (p + q * x) := ⟨_, rfl⟩
  have κy : κ * (p + q * x) = p * s + q * r := by rw [hκ, div_mul_cancel₀ _ y.ne']
  have κ0 : 0 < κ := by rw [hκ]; exact div_pos N.D0 y
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (s + q - κ) / q := ⟨_, rfl⟩
  have hY' : ρ * q = s + q - κ := by rw [hρ, div_mul_cancel₀ _ q0.ne']
  have hY : κ = s + q - ρ * q := by linarith
  have hX : κ * x = ρ * p + r - p := mul_left_cancel₀ q0.ne' (by linear_combination κy - p * hY')
  have hG : κ * (x + 1 - a') = ρ * (1 - i) - j + i := by linear_combination κ * h2 - (1 - b - c * q) * hX - (1 - c * p) * hY + ρ * N.C1 + N.D1 - N.C1
  refine ⟨κ, ρ, κ0, ?_, hX, hY, hG, by linear_combination (1 - b' - c' * q) * hX + (1 - c' * p) * hY - hG - ρ * N.C2 - N.D2 + N.C2⟩
  have e1 : ρ * (p * b' + q * a' - 2) = p * b' + q * a' - (r * l - s * t) * e' := by linear_combination ρ * N.C2 - N.C2 + N.D4 - hX - (1 - a') * hY + hG
  refine pos_of_mul_pos_left (b := p * b' + q * a' - 2) ?_ (by linarith [K.pb N, mul_pos q0 N.a0'])
  rw [e1]; linarith [(below N K.rp).2]

/-- The view with `u₂ = u₄ = v₄ = 0`. -/
theorem tie (h2 : (2 - (b + q * c)) * x + (2 - p * c) - a' = 0) (h3 : 2 * x + 2 - a' - a - e * (l * x - t) < 0) (h4 : 2 * x + 2 - a' - a = 0)
    (h1 : 0 < 2 * x + 2 - a' - b * x) (k1 : b' * x < a') (k2 : a' - b' * x - c' * (p + q * x) < 0) (k3 : t < l * x) : CenD p q t l a b c e a' b' c' e' := by
  have b2 := K.b2 N
  have b0 : 0 < b + q * c := add_pos N.b0 (mul_pos N.q0 N.c0)
  have e3 := mul_pos N.e0' (sub_pos.2 k3)
  obtain ⟨ε, ε0, g1, g2, g3, g4⟩ := small (lt_min (neg_pos.2 h3) h1) (sub_pos.2 k1) (neg_pos.2 k2) e3 (|(b + q * c) / 2 - e * l| + |(b + q * c) / 2 - b|) (-(2 - (b + q * c) / 2 - b')) (2 - (b + q * c) / 2 - b' - c' * q) (2 - (b + q * c) / 2 - e' * l)
  obtain ⟨g1, g5⟩ := lt_min_iff.1 g1
  have m1 := mul_le_mul_of_nonneg_left (le_abs_self ((b + q * c) / 2 - e * l)) ε0.le
  have m2 := mul_le_mul_of_nonneg_left (neg_abs_le ((b + q * c) / 2 - b)) ε0.le
  have m3 := mul_nonneg ε0.le (abs_nonneg ((b + q * c) / 2 - e * l))
  have m4 := mul_nonneg ε0.le (abs_nonneg ((b + q * c) / 2 - b))
  have m5 := mul_pos ε0 b0
  have m6 := mul_pos ε0 (sub_pos.2 b2)
  have := N.a0
  have := N.a0'
  exact cenD_of (x + ε) 1 (x + 1 - a' + ε * ((b + q * c) / 2 - 1)) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- The first case: `v₄ < 0` in the view `w`. -/
theorem label (h : a' * (b' + (b + q * c) - 2) < b' * (2 - p * c)) : CenD p q t l a b c e a' b' c' e' ∨ Lab p q r s i j a b' a' := by
  have b2 := sub_pos.2 (K.b2 N)
  have q0 := N.q0
  have l0 := N.l0
  have b0 := N.b0'
  obtain ⟨x, hx⟩ : ∃ x, x = (a' - (2 - p * c)) / (2 - (b + q * c)) := ⟨_, rfl⟩
  have h2 : (2 - (b + q * c)) * x + (2 - p * c) - a' = 0 := by rw [hx, mul_div_cancel₀ _ b2.ne']; ring
  have y : 0 < p + q * x := by
    refine pos_of_mul_pos_right (a := 2 - (b + q * c)) ?_ b2.le
    have e1 : (2 - (b + q * c)) * (p + q * x) = q * a' + (p * b' - 2) := by linear_combination q * h2 - N.C1 - N.C2
    rw [e1]; linarith [mul_pos q0 N.a0', K.pb N]
  have k1 : b' * x < a' := by
    refine sub_pos.1 (pos_of_mul_pos_right (a := 2 - (b + q * c)) ?_ b2.le)
    have e1 : (2 - (b + q * c)) * (a' - b' * x) = b' * (2 - p * c) - a' * (b' + (b + q * c) - 2) := by linear_combination (-b') * h2
    rw [e1]; linarith
  obtain ⟨κ, ρ, κ0, ρ0, hX, hY, hG, hV⟩ := rho N K h2 y
  have k2 : a' - b' * x - c' * (p + q * x) < 0 := by
    by_contra! g
    linarith [mul_nonneg κ0.le g]
  have cy := mul_pos N.c0 y
  have h1 : 0 < 2 * x + 2 - a' - b * x := by linarith
  have h4 := u_four N x
  rcases lt_or_ge (l * x) (1 + t) with g | g
  · right
    have u4 : 2 * x + 2 - a' - a < 0 := by
      by_contra! g'
      linarith [mul_nonneg l0.le g']
    have u0 : 0 < 2 * x + 2 - a' := by
      have e1 : 2 * x + 2 - a' = c * (p + q * x) + b * x := by linear_combination h2
      rw [e1]
      refine pos_of_mul_pos_right (a := b') ?_ b0.le
      linarith [mul_nonneg y.le (sub_nonneg.2 K.P), mul_pos N.b0 (neg_pos.2 k2), mul_pos N.b0 N.a0']
    refine ⟨ρ, ρ0, ?_, ?_, ?_, ?_⟩ <;> rw [← hX, ← hY, ← hG]
    · ring
    · linarith [mul_pos κ0 (neg_pos.2 u4)]
    · linarith [mul_pos κ0 u0]
    · linarith [mul_pos κ0 (sub_pos.2 k1)]
  left
  have K1 : (2 - (b + q * c)) * (s * x - r) = 2 - (r * l - s * t) * e' := by linear_combination s * h2 + N.D1 + N.D4
  have U3 := u_three N x
  have U2 := u_two N x
  rcases le_or_gt ((r * l - s * t) * e') 2 with g' | g'
  · have z : 0 ≤ s * x - r := nonneg_of_mul_nonneg_right (by rw [K1]; linarith) b2
    have g0 : 0 < 2 - l * e := by
      by_contra! n
      have m1 := mul_nonneg (neg_nonneg.2 n) (show 0 ≤ l * x - t by linarith)
      have m2 := mul_nonneg l0.le (mul_nonneg N.d0.le z)
      have m3 : 2 * x + 2 - a' - a - e * (l * x - t) = d * (s * x - r) := by linarith
      rw [m3] at U3
      linarith
    obtain ⟨z, hz⟩ : ∃ z, z = (2 / (2 - l * e) + t) / l := ⟨_, rfl⟩
    have hz' : (2 - l * e) * (l * z - t) = 2 := by rw [hz, mul_div_cancel₀ _ l0.ne', add_sub_cancel_right, mul_div_cancel₀ _ g0.ne']
    have he : 0 ≤ s * z - r := nonneg_of_mul_nonneg_left (by rw [at_zero N hz']; linarith) g0
    refine at_xs N K.P g0 hz' he ?_
    have u3 : 2 * z + 2 - a' - a - e * (l * z - t) = 0 := by
      have := u_three N z
      rw [hz', sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left l0.ne'
    have zx : z ≤ x := by
      refine le_of_mul_le_mul_left (a := 2 - (b + q * c)) ?_ b2
      linarith [u_two N z, mul_nonneg N.d0.le he]
    linarith [mul_nonneg b0.le (sub_nonneg.2 zx)]
  · have z : s * x - r < 0 := by
      by_contra! n
      linarith [mul_nonneg b2.le n]
    have h3 : 2 * x + 2 - a' - a - e * (l * x - t) < 0 := by linarith [mul_pos N.d0 (neg_pos.2 z)]
    rcases g.lt_or_eq with g | g
    · refine wall N x h2.le h3.le ?_ h1 k1.le k2 (by linarith)
      refine pos_of_mul_pos_right (a := l) ?_ l0.le
      rw [h4]; linarith
    · refine tie N K h2 h3 ?_ h1 k1 k2 (by linarith)
      rw [← g, sub_self, mul_zero] at h4
      exact (mul_eq_zero.1 h4).resolve_left l0.ne'

/-! ### The view `w` -/

omit K in
theorem pS : p * (b' + (b + q * c) - 2) + q * (2 - p * c) = 2 := by linear_combination N.C1 + N.C2

omit K in
theorem a2 : 0 < a - p * c := by linarith [N.cA, mul_pos N.r0 N.d0, mul_nonneg N.t0 N.e0.le]

/-- `u₄ < 0` in the view `w`. -/
theorem pos_of (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (a - p * c) * (b' + (b + q * c) - 2) < (b + q * c) * (2 - p * c)) :
    0 < 2 - p * c ∧ 0 < b' + (b + q * c) - 2 := by
  have h := pS N
  have T : 0 < 2 - p * c := by
    refine lt_of_le_of_ne (sub_nonneg.2 K.T0) fun T => ?_
    rw [← T] at h h2
    have := pos_of_mul_pos_right (show 0 < p * (b' + (b + q * c) - 2) by linarith) N.p0.le
    linarith [mul_pos (a2 N) this]
  exact ⟨T, pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos N.b0' T) h1) N.a0'.le⟩

/-- The last case. -/
theorem last (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (a - p * c) * (b' + (b + q * c) - 2) < (b + q * c) * (2 - p * c))
    (h3 : 2 < l * e') (h4 : b' ≤ 2) (h5 : 1 ≤ q ∨ l * e + b' ≤ 2) : CenD p q t l a b c e a' b' c' e' := by
  obtain ⟨T, S⟩ := pos_of N K h1 h2
  have b0 := N.b0'
  have l0 := N.l0
  have M : 0 < (2 - p * c) * (2 - b') + (b' + (b + q * c) - 2) * (2 - a) := by linarith
  have ls : s < l := by linarith [N.sumE, mul_pos N.de (sub_pos.2 h3), mul_pos N.de (mul_pos l0 N.e0)]
  rcases le_or_gt (l * e + b') 2 with g | g
  · obtain ⟨x, hx⟩ : ∃ x, x = a' / b' := ⟨_, rfl⟩
    have hx : b' * x = a' := by rw [hx, mul_div_cancel₀ _ b0.ne']
    have x0 : 0 < x := pos_of_mul_pos_right (by rw [hx]; exact N.a0') b0.le
    have Sx : 2 - p * c ≤ (b' + (b + q * c) - 2) * x := by
      refine le_of_mul_le_mul_left (a := b') ?_ b0
      linarith [congrArg ((b' + (b + q * c) - 2) * ·) hx]
    have u4 : 0 < 2 * x + 2 - a' - a := by
      refine pos_of_mul_pos_right (a := b' + (b + q * c) - 2) ?_ S.le
      linarith [mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 Sx), congrArg ((b' + (b + q * c) - 2) * ·) hx]
    have lx : 1 + t < l * x := by linarith [u_four N x, mul_pos l0 u4]
    have u2 : (2 - (b + q * c)) * x + (2 - p * c) - a' ≤ 0 := by linarith
    have g0 : 0 < 2 - l * e := by linarith
    have b2 := sub_pos.2 (K.b2 N)
    rcases le_or_gt ((2 - l * e) * (l * x - t)) 2 with n | n
    · have cy := mul_pos N.c0' (add_pos N.p0 (mul_pos N.q0 x0))
      refine wall N x u2 ?_ u4 (upper' N K.P g ls hx lx) hx.le (by linarith) (by linarith)
      by_contra! m
      linarith [u_three N x, mul_pos l0 m]
    · obtain ⟨z, hz⟩ : ∃ z, z = (2 / (2 - l * e) + t) / l := ⟨_, rfl⟩
      have hz' : (2 - l * e) * (l * z - t) = 2 := by rw [hz, mul_div_cancel₀ _ l0.ne', add_sub_cancel_right, mul_div_cancel₀ _ g0.ne']
      have zx : z < x := by
        refine lt_of_mul_lt_mul_left (a := (2 - l * e) * l) ?_ (mul_pos g0 l0).le
        linarith
      have u3 : 2 * z + 2 - a' - a - e * (l * z - t) = 0 := by
        have := u_three N z
        rw [hz', sub_self] at this
        exact (mul_eq_zero.1 this).resolve_left l0.ne'
      refine at_xs N K.P g0 hz' (le_of_lt ?_) (by linarith [mul_pos b0 (sub_pos.2 zx)])
      refine pos_of_mul_pos_right (a := d) ?_ N.d0.le
      linarith [u_two N z, mul_pos b2 (sub_pos.2 zx)]
  · have q1 : 1 ≤ q := h5.resolve_right (not_le.2 g)
    obtain ⟨h, h0, g1, g2, g3, g4⟩ := small b0 S (show 0 < l * e' - b' by linarith) (show 0 < l * e + b' - 2 by linarith) a' (2 - p * c) (e' * t - a') (2 - a + e * t)
    have ph := mul_pos N.p0 h0
    have cy := mul_pos N.c0' (add_pos ph N.q0)
    have u1 : 0 < 2 + 2 * h - b' - b := by
      refine pos_of_mul_pos_right (a := p) ?_ N.p0.le
      linarith [N.C1, N.C2]
    have u4 : 0 < 2 - b' + h * (2 - a) := by
      refine pos_of_mul_pos_right (a := b' + (b + q * c) - 2) ?_ S.le
      linarith [mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 g2).le, mul_pos h0 M]
    have := mul_pos h0 N.a0
    exact cenD_of 1 h (1 + h - b') (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

end

/-! ### Limits of views in which the faces at `B` are hidden -/

/-- The faces at `B` are hidden or seen from the side, and all others are visible or seen from the side. -/
structure View (p q t l a b c e a' b' c' e' α β γ : ℝ) : Prop where
  u0 : α + β + γ ≤ 0
  u1 : α + β + γ - b * α < 0
  u2 : 0 ≤ α + β + γ - b * α - c * (p * β + q * α)
  u3 : 0 ≤ α + β + γ - a * β - e * (l * α - t * β)
  u4 : 0 ≤ α + β + γ - a * β
  v0 : α + β - γ ≤ 0
  v1 : α + β - γ - b' * α ≤ 0
  v2 : 0 ≤ α + β - γ - b' * α - c' * (p * β + q * α)
  v3 : 0 ≤ α + β - γ - a' * β - e' * (l * α - t * β)
  v4 : 0 ≤ α + β - γ - a' * β

section
variable (N : Nums p q r s t l i j k a b c d e a' b' c' d' e')
include N

/-- `u₃` and `v₃` from the other side. -/
theorem u_three' (α β γ : ℝ) : α + β + γ - a * β - e * (l * α - t * β) = α + β + γ - b * α - c * (p * β + q * α) + d * (s * α - r * β) := by linear_combination (-β) * N.cA + α * N.cB
theorem v_three' (α β γ : ℝ) : α + β - γ - a' * β - e' * (l * α - t * β) = α + β - γ - b' * α - c' * (p * β + q * α) + d' * (s * α - r * β) := by linear_combination (-β) * N.cA' + α * N.cB'

/-- The view `w` with `u₂ = v₁ = 0`. -/
theorem view_w (K : Known p q r s b c b' c') (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (b + q * c) * (2 - p * c) ≤ (a - p * c) * (b' + (b + q * c) - 2)) :
    ∃ α β γ, View p q t l a b c e a' b' c' e' α β γ ∧ α ≤ 0 ∧ α + β - γ - b' * α = 0 ∧ α + β + γ - b * α - c * (p * β + q * α) = 0 := by
  have T := sub_nonneg.2 K.T0
  have h := pS N
  have c0 := N.c0
  have c0' := N.c0'
  have m1 := mul_nonneg N.b0.le T
  have m2 := mul_nonneg N.b0'.le T
  have w : 0 ≤ r * (b' + (b + q * c) - 2) - s * (2 - p * c) := by
    by_contra! g
    have T' : 0 < 2 - p * c := by
      refine lt_of_le_of_ne T fun T => ?_
      rw [← T] at h g
      have := pos_of_mul_pos_right (show 0 < p * (b' + (b + q * c) - 2) by linarith) N.p0.le
      linarith [mul_pos N.r0 this]
    have E : t * (b' + (b + q * c) - 2) - l * (2 - p * c) < 0 := by
      by_contra! g'
      linarith [mul_nonneg N.r0.le g', mul_nonneg N.t0 (neg_pos.2 g).le, mul_pos N.de T']
    have e1 : (a - p * c) * (b' + (b + q * c) - 2) - (b + q * c) * (2 - p * c) = d * (r * (b' + (b + q * c) - 2) - s * (2 - p * c)) + e * (t * (b' + (b + q * c) - 2) - l * (2 - p * c)) := by
      linear_combination (b' + (b + q * c) - 2) * N.cA - (2 - p * c) * N.cB
    linarith [mul_pos N.d0 (neg_pos.2 g), mul_pos N.e0 (neg_pos.2 E)]
  have dw := mul_nonneg N.d0.le w
  have dw' := mul_nonneg N.d0'.le w
  have e2 : -(2 - p * c) + -(b' + (b + q * c) - 2) + (-(2 - p * c) - (b' + (b + q * c) - 2) + b' * (2 - p * c)) - b * -(2 - p * c) - c * (p * -(b' + (b + q * c) - 2) + q * -(2 - p * c)) = 0 := by ring
  refine ⟨-(2 - p * c), -(b' + (b + q * c) - 2), -(2 - p * c) - (b' + (b + q * c) - 2) + b' * (2 - p * c), ⟨?_, ?_, e2.ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by linarith, by ring, e2⟩
  · linarith [congrArg (c * ·) h]
  · linarith [congrArg (c * ·) h]
  · rw [u_three' N, e2]; linarith
  · linarith [congrArg (c * ·) h]
  · linarith
  · linarith
  · linarith [congrArg (c' * ·) h]
  · rw [v_three' N]; linarith [congrArg (c' * ·) h]
  · linarith

/-- The view with `u₂ = u₄ = 0`, and the turns of the pentagon. -/
theorem view_ring (K : Known p q r s b c b' c') (h1 : b' * (2 - p * c) ≤ a' * (b' + (b + q * c) - 2)) (h2 : (a - p * c) * (b' + (b + q * c) - 2) < (b + q * c) * (2 - p * c)) :
    ∃ α β γ, View p q t l a b c e a' b' c' e' α β γ ∧ α + β + γ - b * α - c * (p * β + q * α) = 0 ∧ 0 < α + β - γ - b' * α - c' * (p * β + q * α) ∧
      α + β + γ - a * β = 0 ∧ 0 < α + β - γ - a' * β ∧ b' * (α + β + γ - b * α) - b * (α + β - γ - b' * α) < 0 := by
  obtain ⟨T, S⟩ := pos_of N K h1 h2
  have A := a2 N
  have B : 0 < b + q * c := add_pos N.b0 (mul_pos N.q0 N.c0)
  have h := pS N
  have b2 := K.b2 N
  have m0 : 0 < p * (b + q * c) + q * (a - p * c) := add_pos (mul_pos N.p0 B) (mul_pos N.q0 A)
  have u2 : -(a - p * c) + -(b + q * c) + ((a - p * c) + (b + q * c) - a * (b + q * c)) - b * -(a - p * c) - c * (p * -(b + q * c) + q * -(a - p * c)) = 0 := by ring
  have u4 : -(a - p * c) + -(b + q * c) + ((a - p * c) + (b + q * c) - a * (b + q * c)) - a * -(b + q * c) = 0 := by ring
  have w0 : 0 < b' - (b' + (b + q * c) - 2) := by linarith
  have v2 : 0 < -(a - p * c) + -(b + q * c) - ((a - p * c) + (b + q * c) - a * (b + q * c)) - b' * -(a - p * c) - c' * (p * -(b + q * c) + q * -(a - p * c)) := by
    refine pos_of_mul_pos_right (a := p * s + q * r) ?_ N.D0.le
    have e1 : (p * s + q * r) * (-(a - p * c) + -(b + q * c) - ((a - p * c) + (b + q * c) - a * (b + q * c)) - b' * -(a - p * c) - c' * (p * -(b + q * c) + q * -(a - p * c))) =
        2 * ((a - p * c) * (s + q) + (b + q * c) * (p - r)) := by
      linear_combination ((a - p * c) * s - (b + q * c) * r) * (N.C1 + N.C2) + (p * (b + q * c) + q * (a - p * c)) * (N.D1 + N.D2)
    rw [e1]
    linarith [mul_pos A (add_pos N.s0 N.q0), mul_pos B (sub_pos.2 K.rp)]
  have v1 : -(a - p * c) + -(b + q * c) - ((a - p * c) + (b + q * c) - a * (b + q * c)) - b' * -(a - p * c) = (a - p * c) * (b' + (b + q * c) - 2) - (b + q * c) * (2 - p * c) := by ring
  have v4 : 0 < -(a - p * c) + -(b + q * c) - ((a - p * c) + (b + q * c) - a * (b + q * c)) - a' * -(b + q * c) := by
    refine pos_of_mul_pos_right (a := b' + (b + q * c) - 2) ?_ S.le
    linarith [mul_nonneg B.le (sub_nonneg.2 h1), mul_pos w0 (sub_pos.2 h2)]
  have dz : s * -(a - p * c) - r * -(b + q * c) = e * (r * l - s * t) := by linear_combination (-s) * N.cA + r * N.cB
  have aB := mul_pos N.a0 B
  have bA := mul_pos N.b0 A
  have bA' := mul_pos N.b0' A
  have cm := mul_pos N.c0 m0
  refine ⟨-(a - p * c), -(b + q * c), (a - p * c) + (b + q * c) - a * (b + q * c), ⟨?_, ?_, u2.ge, ?_, u4.ge, ?_, ?_, v2.le, ?_, v4.le⟩, u2, v2, u4, v4, ?_⟩
  · linarith
  · linarith
  · rw [u_three' N, u2, dz]; linarith [mul_pos N.d0 (mul_pos N.e0 N.de)]
  · linarith
  · linarith
  · rw [v_three' N, dz]; linarith [mul_pos N.d0' (mul_pos N.e0 N.de)]
  · linarith [mul_nonneg m0.le (sub_nonneg.2 K.P), mul_pos N.b0 v2]

/-- The second view for the pentagon. All values at `Q` are at least `-1` at a point of `AC`. -/
theorem point_ring (hC : (p * s + q * r) * d' ≤ 2) (hA : l * e' ≤ 2) : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧
    0 ≤ (1 - τ) * 2 + τ * (2 - p * b') ∧ 0 ≤ (1 - τ) * (2 - b') + τ * 2 ∧ 0 ≤ (1 - τ) * (2 - b' - q * c') + τ * 2 ∧ 0 ≤ (1 - τ) * (2 - l * e') + τ * (2 - (p * s + q * r) * d') ∧
    0 ≤ (1 - τ) * 2 + τ * (2 - p * b' - q * a') := by
  have qc := mul_pos N.q0 N.c0'
  have qa := mul_pos N.q0 N.a0'
  rcases le_or_gt (b' + q * c') 2 with g | g
  · exact ⟨0, le_rfl, zero_le_one, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = 1 - 2 / (b' + q * c') := ⟨_, rfl⟩
  have B : 0 < b' + q * c' := by linarith
  have e1 : (1 - τ) * (b' + q * c') = 2 := by rw [hτ, sub_sub_cancel, div_mul_cancel₀ _ B.ne']
  have τ1 : 0 < 1 - τ := pos_of_mul_pos_left (by rw [e1]; norm_num) B.le
  have τ0 : 0 < τ := by
    by_contra! n
    linarith [mul_nonneg (neg_nonneg.2 n) B.le]
  have k3 := add_nonneg (mul_nonneg τ1.le (sub_nonneg.2 hA)) (mul_nonneg τ0.le (sub_nonneg.2 hC))
  have m1 := mul_nonneg τ1.le qc.le
  have m2 := mul_nonneg τ0.le qa.le
  have k4 : 0 ≤ (1 - τ) * 2 + τ * (2 - p * b' - q * a') := by
    by_contra! n
    -- the sides of the lines through `D` and `E`
    have e2 : (1 - τ) * (2 - l * e') + τ * (2 - (p * s + q * r) * d') = (1 - τ) * (2 - b' - q * c') + τ * 2 + d' * (s * ((1 - τ) - τ * p) - r * (τ * q)) := by linear_combination (1 - τ) * N.cB'
    have e3 : (1 - τ) * 2 + τ * (2 - p * b' - q * a') = (1 - τ) * (2 - l * e') + τ * (2 - (p * s + q * r) * d') + e' * (l * ((1 - τ) - τ * p) - t * (τ * q)) := by linear_combination (-(τ * p)) * N.cB' - (τ * q) * N.cA'
    have y1 : 0 ≤ s * ((1 - τ) - τ * p) - r * (τ * q) := nonneg_of_mul_nonneg_right (a := d') (by linarith) N.d0'
    have y2 : l * ((1 - τ) - τ * p) - t * (τ * q) < 0 := by
      by_contra! m
      linarith [mul_nonneg N.e0'.le m]
    linarith [mul_nonneg N.l0.le y1, mul_pos N.s0 (neg_pos.2 y2), mul_pos N.de (mul_pos τ0 N.q0)]
  exact ⟨τ, τ0.le, by linarith, by linarith, by linarith, by linarith, k3, k4⟩

/-- The view with `u₂ = v₀ = 0`. -/
theorem view_quad (K : Known p q r s b c b' c') : ∃ α β γ, View p q t l a b c e a' b' c' e' α β γ ∧ 0 ≤ α ∧ 0 ≤ l * α - t * β ∧ α + β - γ = 0 := by
  have T := sub_nonneg.2 K.T0
  have B := sub_pos.2 (K.b2 N)
  have pb := sub_pos.2 (K.pb N)
  have y : p * -(2 - (b + q * c)) + q * (2 - p * c) = -(p * b' - 2) := by linear_combination N.C1 + N.C2
  have u2 : (2 - p * c) + -(2 - (b + q * c)) + ((2 - p * c) - (2 - (b + q * c))) - b * (2 - p * c) - c * (p * -(2 - (b + q * c)) + q * (2 - p * c)) = 0 := by ring
  have v2 : 0 ≤ c' * (p * b' - 2) - b' * (2 - p * c) := by
    refine nonneg_of_mul_nonneg_right (a := p * s + q * r) ?_ N.D0
    have e1 : (p * s + q * r) * (c' * (p * b' - 2) - b' * (2 - p * c)) = 2 * (b' * (p - r) - (p * s + q * r) * c') := by
      linear_combination b' * (p * (N.D1 + N.D2) - r * (N.C1 + N.C2))
    rw [e1]; linarith [K.W]
  have u0 : b * (2 - p * c) ≤ c * (p * b' - 2) := by
    refine le_of_mul_le_mul_left (a := b') ?_ N.b0'
    linarith [mul_nonneg N.b0.le v2, mul_nonneg pb.le (sub_nonneg.2 K.P)]
  have m1 := mul_nonneg N.b0'.le T
  have m2 := mul_nonneg N.l0.le T
  have m3 := mul_nonneg N.t0 B.le
  have dy : 0 ≤ s * (2 - p * c) - r * -(2 - (b + q * c)) := by linarith [mul_nonneg N.s0.le T, mul_pos N.r0 B]
  have cp := mul_pos N.c0 pb
  have u3 := u_three' N (2 - p * c) (-(2 - (b + q * c))) ((2 - p * c) - (2 - (b + q * c)))
  have v3 := v_three' N (2 - p * c) (-(2 - (b + q * c))) ((2 - p * c) - (2 - (b + q * c)))
  have ey := mul_nonneg N.e0.le (add_nonneg m2 m3)
  have dy1 := mul_nonneg N.d0.le dy
  have dy2 := mul_nonneg N.d0'.le dy
  have aB := mul_pos N.a0' B
  have cy := congrArg (c * ·) y
  have cy' := congrArg (c' * ·) y
  refine ⟨2 - p * c, -(2 - (b + q * c)), (2 - p * c) - (2 - (b + q * c)), ⟨?_, ?_, u2.ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, T, by linarith, by ring⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The normals in the view `z = h • P - (1 - τ) • A - τ • C`. -/
theorem values (τ h : ℝ) :
    ((-(1 - τ) + τ * p) + -(τ * q) + (h - τ * i) = h - 1 + τ * (p * b) ∧ (-(1 - τ) + τ * p) + -(τ * q) + (h - τ * i) - b * (-(1 - τ) + τ * p) = h - 1 + (1 - τ) * b ∧
      (-(1 - τ) + τ * p) + -(τ * q) + (h - τ * i) - b * (-(1 - τ) + τ * p) - c * (p * -(τ * q) + q * (-(1 - τ) + τ * p)) = h - 1 + (1 - τ) * (b + q * c) ∧
      (-(1 - τ) + τ * p) + -(τ * q) + (h - τ * i) - a * -(τ * q) - e * (l * (-(1 - τ) + τ * p) - t * -(τ * q)) = h - 1 + (1 - τ) * (l * e) + τ * ((p * s + q * r) * d) ∧
      (-(1 - τ) + τ * p) + -(τ * q) + (h - τ * i) - a * -(τ * q) = h - 1 + τ * (p * b + q * a)) ∧
    ((-(1 - τ) + τ * p) + -(τ * q) - (h - τ * i) = -h - 1 + τ * (p * b') ∧ (-(1 - τ) + τ * p) + -(τ * q) - (h - τ * i) - b' * (-(1 - τ) + τ * p) = -h - 1 + (1 - τ) * b' ∧
      (-(1 - τ) + τ * p) + -(τ * q) - (h - τ * i) - b' * (-(1 - τ) + τ * p) - c' * (p * -(τ * q) + q * (-(1 - τ) + τ * p)) = -h - 1 + (1 - τ) * (b' + q * c') ∧
      (-(1 - τ) + τ * p) + -(τ * q) - (h - τ * i) - a' * -(τ * q) - e' * (l * (-(1 - τ) + τ * p) - t * -(τ * q)) = -h - 1 + (1 - τ) * (l * e') + τ * ((p * s + q * r) * d') ∧
      (-(1 - τ) + τ * p) + -(τ * q) - (h - τ * i) - a' * -(τ * q) = -h - 1 + τ * (p * b' + q * a')) := by
  have e1 : p * b + q * a = (p * s + q * r) * d + (p * l + q * t) * e := by linear_combination p * N.cB + q * N.cA
  have e2 : p * b' + q * a' = (p * s + q * r) * d' + (p * l + q * t) * e' := by linear_combination p * N.cB' + q * N.cA'
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (-τ) * N.C1
  · linear_combination (-τ) * N.C1
  · linear_combination (-τ) * N.C1
  · linear_combination (-τ) * N.C1 + τ * e1
  · linear_combination (-τ) * N.C1
  · linear_combination (-τ) * N.C2
  · linear_combination (-τ) * N.C2
  · linear_combination (-τ) * N.C2
  · linear_combination (-τ) * N.C2 + τ * e2
  · linear_combination (-τ) * N.C2

omit N in
/-- The second view for the quadrilateral around `A`. -/
theorem point_quad (q0 : 0 < q) (c0 : 0 < c) (c0' : 0 < c') (b0 : 0 < b) (b2 : b + q * c < 2) (e0 : 0 < l * e) (he : 2 < l * e') (h : 2 < b' ∨ 2 < b + b' ∧ 2 < l * e + b') : ∃ z : ℝ, -1 < z ∧ z < 1 ∧
    0 < z - 1 + b ∧ 0 < z - 1 + b + q * c ∧ 0 < z - 1 + l * e ∧ 0 < -z - 1 + b' ∧ 0 < -z - 1 + b' + q * c' ∧ 0 < -z - 1 + l * e' := by
  have qc := mul_pos q0 c0
  have qc' := mul_pos q0 c0'
  obtain ⟨z, z1, z2⟩ : ∃ z, max (1 - b) (1 - l * e) < z ∧ z < min 1 (b' - 1) :=
    exists_between (max_lt (lt_min (by linarith) (by rcases h with h | h <;> linarith)) (lt_min (by linarith) (by rcases h with h | h <;> linarith)))
  obtain ⟨z1, z3⟩ := max_lt_iff.1 z1
  obtain ⟨z2, z4⟩ := lt_min_iff.1 z2
  exact ⟨z, by linarith, z2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end

end MinimalityExtra.ThreeBalancedVertices
