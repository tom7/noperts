module

public import Mathlib.Tactic

/-!
# One wrong sign on the near side: algebra for the angle to `x (3 + j)`

Inequalities between real numbers. `core` is the last step; `height` is the use of `h_j ≤ h_k`; `first_pos_of_le`, `second_pos_of_le` and
`second_pos_of_lt` are the two linear functions; `polytope` and `polytope_nonpos` reduce a linear function to vertices.
-/

@[expose] public section

namespace MinimalityExtra.NearSideY

/-- The last step: a function that is affine in `K` and in `om`. -/
theorem core {K om k₀ b ke F A i₀ z Z₀ B : ℝ} (F0 : 0 < F) (om0 : 0 < om) (BI : 0 < Z₀ * (B + i₀)) (h1 : k₀ - b * om ≤ K) (h2 : ke ≤ K)
    (hG : 0 ≤ k₀ * F - Z₀ * (z * A - i₀))
    (hY : 1 < b → ke < k₀ → 0 < b * (k₀ * F - Z₀ * (z * A - i₀)) + (k₀ - ke) * ((1 - b) * F + Z₀ * (B + i₀))) :
    0 < K * F - Z₀ * (z * A - i₀) + om * (F + Z₀ * (B + i₀)) := by
  have X0 : 0 < om * (F + Z₀ * (B + i₀)) := mul_pos om0 (by linarith)
  rcases le_or_gt k₀ K with k | k
  · have := mul_nonneg (sub_nonneg.2 k) F0.le
    linarith
  rcases le_or_gt b 1 with b1 | b1
  · have a := mul_nonneg (sub_nonneg.2 h1) F0.le
    have c := mul_nonneg (mul_nonneg (sub_nonneg.2 b1) om0.le) F0.le
    have d := mul_pos om0 BI
    linear_combination a + c + d + hG
  have y := hY b1 (h2.trans_lt k)
  generalize hg : k₀ * F - Z₀ * (z * A - i₀) = G at hG y
  generalize Z₀ * (B + i₀) = R at *
  have b0 : 0 < b := by linarith
  have q0 : 0 < k₀ - ke := by linarith
  have s0 : 0 < k₀ - K := by linarith
  refine pos_of_mul_pos_right (a := b * (k₀ - ke)) ?_ (mul_pos b0 q0).le
  have a := mul_nonneg (mul_nonneg b0.le hG) (sub_nonneg.2 h2)
  have c := mul_pos s0 y
  have d := mul_nonneg (mul_nonneg q0.le (show (0 : ℝ) ≤ b * om - (k₀ - K) by linarith)) (show 0 ≤ F + R by linarith)
  linear_combination a + c + d - b * (k₀ - ke) * hg

/-- The row `h_j ≤ h_k` gives a lower bound for `K`. -/
theorem height {K om k₀ b u p Q g o z y δ : ℝ} (hδ : δ = p - u * Q) (δ0 : 0 < δ) (u0 : 0 < u) (Q0 : 0 ≤ Q) (z0 : 0 < z) (om0 : 0 < om) (y0 : 0 < y)
    (p0 : 0 < p) (yu : y ≤ u) (oz : om ≤ z) (zy : z * y ≤ om * (p + y))
    (near : (1 + y - u * (1 + g * o)) * (z - om - Q * (1 + om)) ≤ (K + om - (1 + g * o) * (1 + om)) * δ)
    (hk : δ * k₀ = δ * (1 + g * o) + (z - Q) * (1 - u * (1 + g * o)))
    (hb : z * (δ * b) = if Q ≤ z then z * (p - (p + u - 1) + Q - g * o * (p + u)) + Q * u else
      z * (Q - (p + u - 1) - g * o * (p + u)) + Q * (p + u)) : k₀ - b * om ≤ K := by
  refine le_of_mul_le_mul_left (a := z * δ) ?_ (mul_pos z0 δ0)
  split_ifs at hb with h
  · have V : 0 ≤ om * (Q * u * (z + 1)) + z * (z - Q - om * (1 + Q)) * y := by
      rcases le_total 0 (z - Q - om * (1 + Q)) with n | n
      · positivity
      · have a := mul_nonneg (mul_nonneg z0.le (neg_nonneg.2 n)) (sub_nonneg.2 yu)
        have b := mul_nonneg (mul_nonneg u0.le (sub_nonneg.2 h)) (sub_nonneg.2 oz)
        linear_combination a + b
    have := mul_le_mul_of_nonneg_left near z0.le
    subst hδ
    linear_combination this + V + z * hk - om * hb
  · have h := (not_le.1 h).le
    have V : 0 ≤ om * (z * (Q * u - p) + Q * (p + u)) + z * (z - Q - om * (1 + Q)) * y := by
      refine nonneg_of_mul_nonneg_right (a := p + y) ?_ (by positivity)
      have sl : 0 ≤ z * (Q * u - p) + Q * (p + u) - z * (1 + Q) * y := by
        have a := mul_nonneg (mul_nonneg z0.le (show (0 : ℝ) ≤ 1 + Q by linarith)) (sub_nonneg.2 yu)
        have b := mul_nonneg (show 0 ≤ p + u by linarith) (sub_nonneg.2 h)
        linear_combination a + b
      have a := mul_nonneg sl (sub_nonneg.2 zy)
      have b := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg z0.le y0.le) Q0) (sub_nonneg.2 yu)) (show (0 : ℝ) ≤ z + 1 by linarith)
      linear_combination a + b
    have := mul_le_mul_of_nonneg_left near z0.le
    subst hδ
    linear_combination this + V + z * hk - om * hb

section

variable {k₀ b u p Q g o z δ A i₀ F Z₀ e Wp : ℝ}

/-- The identity for the first linear function. -/
theorem first_eq (he : e = Z₀ - o) (hδ : δ = p - u * Q) (hF : F = e * (p * A - u * i₀) - (i₀ - Q * A))
    (hk : δ * k₀ = δ * Z₀ + (z - Q) * (1 - u * Z₀)) (hW : Wp = Z₀ * e * (p - u * z) - (z - Q) * o) :
    δ * (k₀ * F - Z₀ * (z * A - i₀)) = (p * Wp + (z - Q) * Q) * A - (u * Wp + (z - Q)) * i₀ := by
  have : δ * (k₀ * F - Z₀ * (z * A - i₀)) = (δ * k₀) * F - δ * Z₀ * (z * A - i₀) := by ring
  rw [this, hk]
  subst hF hW hδ
  rw [he]; ring

/-- The first linear function is positive if `z ≤ Q`. -/
theorem first_pos_of_le (i0 : 0 < i₀) (Z0 : 0 < Z₀) (e0 : 0 < e) (o0 : 0 < o) (u0 : 0 < u) (p0 : 0 < p) (z0 : 0 < z)
    (hδ : δ = p - u * Q) (δ0 : 0 < δ) (hF : F = e * (p * A - u * i₀) - (i₀ - Q * A)) (F0 : 0 < F) (zQ : z ≤ Q) (Qo : Q ≤ p * o)
    (hW : Wp = Z₀ * e * (p - u * z) - (z - Q) * o) :
    0 < (p * Wp + (z - Q) * Q) * A - (u * Wp + (z - Q)) * i₀ := by
  have pz : 0 < p - u * z := by linarith only [hδ, δ0, mul_le_mul_of_nonneg_left zQ u0.le]
  have q := mul_pos (mul_pos Z0 e0) pz
  have W0 : 0 < Wp := by linarith only [hW, q, mul_nonneg (sub_nonneg.2 zQ) o0.le]
  rcases le_or_gt 0 (i₀ - Q * A) with y | y
  · have M : 0 < p * A - u * i₀ := pos_of_mul_pos_right (a := e) (by linarith only [hF, F0, y]) e0.le
    have a := mul_pos M W0
    have b := mul_nonneg (sub_nonneg.2 zQ) y
    linear_combination a + b
  · have Q0 : 0 < Q := by linarith
    have xn : 0 < p * Wp + (z - Q) * Q := by
      have a := mul_pos p0 q
      have b := mul_nonneg (sub_nonneg.2 zQ) (sub_nonneg.2 Qo)
      rw [hW]; linear_combination a + b
    refine pos_of_mul_pos_right (a := Q) ?_ Q0.le
    have a := mul_pos xn (neg_pos.2 y)
    have b := mul_pos i0 (mul_pos W0 δ0)
    rw [hδ] at b
    linear_combination a + b

/-- The second linear function is positive if `z ≤ Q`. -/
theorem second_pos_of_le {ke v B : ℝ} (i0 : 0 < i₀) (Z0 : 0 < Z₀) (e0 : 0 < e) (u0 : 0 < u) (p0 : 0 < p) (v0 : 0 < v) (z0 : 0 < z)
    (pz : 0 < p - u * z) (hF : F = e * (p * A - u * i₀) - (i₀ - Q * A)) (F0 : 0 < F) (zQ : z ≤ Q) (hB : B = v * A + u * i₀) (keZ : Z₀ ≤ ke)
    (b1 : 1 < b) (kk : ke < k₀) :
    0 < b * (k₀ * F - Z₀ * (z * A - i₀)) + (k₀ - ke) * ((1 - b) * F + Z₀ * (B + i₀)) := by
  have b0 : 0 < b := by linarith
  have k0 : 0 < k₀ - ke := by linarith
  have Q0 : 0 < Q := by linarith
  have f1 : 0 < e * p + Q := by positivity
  have f2 : 0 < 1 + e * u := by positivity
  -- at `i₀ = 0`
  have c1 : 0 < b * (ke * (e * p + Q) - Z₀ * z) + (k₀ - ke) * (e * p + Q + Z₀ * v) := by
    have a := mul_nonneg (sub_nonneg.2 keZ) f1.le
    have c := mul_pos Z0 (show 0 < e * p + Q - z by linarith [mul_pos e0 p0])
    have d := mul_pos b0 (show 0 < ke * (e * p + Q) - Z₀ * z by linear_combination a + c)
    have := mul_pos k0 (show 0 < e * p + Q + Z₀ * v by positivity)
    linarith
  -- at `F = 0`
  have c2 : 0 < b * (Z₀ * ((e * p + Q) - z * (1 + e * u))) + (k₀ - ke) * (Z₀ * (v * (1 + e * u) + (u + 1) * (e * p + Q))) := by
    have a := mul_pos e0 pz
    have := mul_pos b0 (mul_pos Z0 (show 0 < (e * p + Q) - z * (1 + e * u) by linear_combination a + zQ))
    have := mul_pos k0 (mul_pos Z0 (show 0 < v * (1 + e * u) + (u + 1) * (e * p + Q) by positivity))
    linarith
  refine pos_of_mul_pos_right (a := e * p + Q) ?_ f1.le
  have a := mul_pos F0 c1
  have c := mul_pos i0 c2
  rw [hB]
  rw [hF] at a ⊢
  linear_combination a + c

/-- The second linear function is positive if `Q < z`. -/
theorem second_pos_of_lt {ke v B : ℝ} (A0 : 0 < A) (i0 : 0 < i₀) (Z0 : 0 < Z₀) (e0 : 0 < e) (u0 : 0 < u) (z0 : 0 < z)
    (hv : v = 1 - p) (hZ : Z₀ = 1 + g * o) (he : e = Z₀ - o) (hδ : δ = p - u * Q) (δ0 : 0 < δ)
    (pz : 0 < p - u * z) (uo : u * o < 1) (hF : F = e * (p * A - u * i₀) - (i₀ - Q * A)) (zQ : Q < z) (hB : B = v * A + u * i₀)
    (hk : δ * k₀ = δ * Z₀ + (z - Q) * (1 - u * Z₀)) (hW : Wp = Z₀ * e * (p - u * z) - (z - Q) * o)
    (hb : z * (δ * b) = z * (p - (p + u - 1) + Q - g * o * (p + u)) + Q * u)
    (h1 : 0 ≤ (p * Wp + (z - Q) * Q) * A - (u * Wp + (z - Q)) * i₀)
    (S1 : 0 < (p - u * z) * e * (z * (1 + Q * (1 + u)) + Q * u) + (z - Q) * (z * (u - (p + u) * o * (1 - g)) - Q * u))
    (S0 : 0 ≤ b * (ke * (e * p + Q) - Z₀ * z) + (k₀ - ke) * (e * p + Q + Z₀ * v)) (kk : ke < k₀) :
    0 < b * (k₀ * F - Z₀ * (z * A - i₀)) + (k₀ - ke) * ((1 - b) * F + Z₀ * (B + i₀)) := by
  have k0 : 0 < k₀ - ke := by linarith
  have xd : 0 < u * Wp + (z - Q) := by
    have a := mul_pos u0 (mul_pos (mul_pos Z0 e0) pz)
    have c := mul_pos (sub_pos.2 zQ) (sub_pos.2 uo)
    rw [hW]; linear_combination a + c
  have xn : 0 < p * Wp + (z - Q) * Q := pos_of_mul_pos_left (b := A) (by linarith [mul_pos xd i0]) A0.le
  -- the value at the zero of the first function
  have X : z * ((1 - b) * (e * (p * (u * Wp + (z - Q)) - u * (p * Wp + (z - Q) * Q)) - ((p * Wp + (z - Q) * Q) - Q * (u * Wp + (z - Q)))) +
      Z₀ * (v * (u * Wp + (z - Q)) + (u + 1) * (p * Wp + (z - Q) * Q))) =
      Z₀ * ((p - u * z) * e * (z * (1 + Q * (1 + u)) + Q * u) + (z - Q) * (z * (u - (p + u) * o * (1 - g)) - Q * u)) := by
    have e1 : e * (p * (u * Wp + (z - Q)) - u * (p * Wp + (z - Q) * Q)) - ((p * Wp + (z - Q) * Q) - Q * (u * Wp + (z - Q))) =
        δ * (e * (z - Q) - Wp) := by rw [hδ]; ring
    rw [e1]
    have e2 : z * ((1 - b) * (δ * (e * (z - Q) - Wp)) + Z₀ * (v * (u * Wp + (z - Q)) + (u + 1) * (p * Wp + (z - Q) * Q))) =
        (z * δ - z * (δ * b)) * (e * (z - Q) - Wp) + z * (Z₀ * (v * (u * Wp + (z - Q)) + (u + 1) * (p * Wp + (z - Q) * Q))) := by ring
    rw [e2, hb, hδ, hW, hv, he, hZ]; ring
  have X0 : 0 < (1 - b) * (e * (p * (u * Wp + (z - Q)) - u * (p * Wp + (z - Q) * Q)) - ((p * Wp + (z - Q) * Q) - Q * (u * Wp + (z - Q)))) +
      Z₀ * (v * (u * Wp + (z - Q)) + (u + 1) * (p * Wp + (z - Q) * Q)) :=
    pos_of_mul_pos_right (a := z) (X ▸ mul_pos Z0 S1) z0.le
  have G0 : δ * (k₀ * (e * (p * (u * Wp + (z - Q)) - u * (p * Wp + (z - Q) * Q)) - ((p * Wp + (z - Q) * Q) - Q * (u * Wp + (z - Q)))) -
      Z₀ * (z * (u * Wp + (z - Q)) - (p * Wp + (z - Q) * Q))) = 0 := by
    rw [first_eq he hδ rfl hk hW]; ring
  have G1 := (mul_eq_zero.1 G0).resolve_left δ0.ne'
  refine pos_of_mul_pos_right (a := p * Wp + (z - Q) * Q) ?_ xn.le
  have a := mul_nonneg S0 h1
  have c := mul_pos i0 (mul_pos k0 X0)
  rw [hB, hF]
  linear_combination a + c - i₀ * b * G1

end

/-- The least value on the polytope, for the first linear function. -/
theorem polytope {τ Q P A₀ A₁ A₂ A₃ D a b d : ℝ} (τ0 : 0 < τ) (D0 : 0 ≤ D) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (dP : d ≤ P * D) (cut : τ * a + b ≤ Q * (τ * D - d)) (A2 : A₂ ≤ 0) (V1 : 0 ≤ A₀ + A₁ * Q) (V2 : 0 ≤ A₀ + A₂ * (Q * τ))
    (V4 : 0 ≤ A₀ * τ + A₁ * (Q * (τ - P)) + A₃ * (P * τ)) (V5 : 0 ≤ A₀ + A₂ * (Q * (τ - P)) + A₃ * P) :
    0 ≤ A₀ * D + A₁ * a + A₂ * b + A₃ * d := by
  have line : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ x + y * P → 0 ≤ x * D + y * d := fun {x y} h1 h2 => by
    rcases le_total 0 y with h | h
    · positivity
    · have := mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 dP)
      have := mul_nonneg h2 D0
      linarith
  rcases le_total A₁ (A₂ * τ) with h | h
  · refine nonneg_of_mul_nonneg_right (a := τ) ?_ τ0
    have l := line (x := τ * (A₀ + A₁ * Q)) (y := A₃ * τ - A₁ * Q) (mul_nonneg τ0.le V1) (by linear_combination V4)
    have m := mul_nonneg b0 (sub_nonneg.2 h)
    have n := mul_nonneg (show 0 ≤ -A₁ by linarith [mul_nonpos_of_nonpos_of_nonneg A2 τ0.le]) (sub_nonneg.2 cut)
    linear_combination l + m + n
  · have l := line (x := A₀ + A₂ * (Q * τ)) (y := A₃ - A₂ * Q) V2 (by linear_combination V5)
    have m := mul_nonneg a0 (sub_nonneg.2 h)
    have n := mul_nonneg (neg_nonneg.2 A2) (sub_nonneg.2 cut)
    linear_combination l + m + n

/-- The least value on the polytope, for the second linear function. -/
theorem polytope_nonpos {τ Q P B₀ B₁ B₂ B₃ D a b d : ℝ} (τ0 : 0 < τ) (D0 : 0 < D) (b0 : 0 ≤ b) (d0 : 0 ≤ d)
    (dP : d ≤ P * D) (cut : τ * a + b ≤ Q * (τ * D - d)) (B1 : B₁ ≤ 0) (B2 : 0 ≤ B₂)
    (V : B₀ * τ + B₁ * (Q * (τ - P)) + B₃ * (P * τ) ≤ τ * (B₀ + B₁ * Q)) (h : B₀ * D + B₁ * a + B₂ * b + B₃ * d ≤ 0) :
    B₀ * τ + B₁ * (Q * (τ - P)) + B₃ * (P * τ) ≤ 0 := by
  by_contra! n
  have m := mul_nonneg b0 B2
  have q := mul_nonneg (neg_nonneg.2 B1) (sub_nonneg.2 cut)
  have r := mul_nonneg (neg_nonneg.2 B1) b0
  have s := mul_le_mul_of_nonneg_left h τ0.le
  have s' := mul_nonneg τ0.le m
  have key : τ * (B₀ + B₁ * Q) * D + (B₃ * τ - B₁ * Q) * d ≤ 0 := by linear_combination q + r + s + s'
  rcases le_total 0 (B₃ * τ - B₁ * Q) with k | k
  · have := mul_nonneg k d0
    have := mul_pos (n.trans_le V) D0
    linarith
  · have a1 := mul_nonneg (neg_nonneg.2 k) (sub_nonneg.2 dP)
    have a2 := mul_pos n D0
    exact lt_irrefl (0 : ℝ) (by linear_combination key + a1 + a2)

/-- The second linear function at two vertices. -/
theorem vertex_le {P R p v u g τ μ Q : ℝ} (hv : v = 1 - p) (p1 : p ≤ 1) (v0 : 0 ≤ v) (u0 : 0 ≤ u) (g0 : 0 ≤ g) (μ0 : 0 ≤ μ) (P0 : 0 ≤ P) (R1 : 1 ≤ R)
    (hR : p * R = 1 + μ) (τ1 : u * R + μ ≤ τ) (τ2 : 1 ≤ τ) (Qτ : Q * τ ≤ p) :
    0 ≤ P * (τ * (R * (1 + (τ + g) - v - μ) - g) - Q * (u * R * (R - g) + R * (v * g + u * (τ + g)) + g * μ)) := by
  refine mul_nonneg P0 ?_
  have R0 : 0 ≤ R := by linarith
  have τ0 : 0 < τ := by linarith
  have rr : 0 ≤ u * R := mul_nonneg u0 R0
  refine nonneg_of_mul_nonneg_right (a := τ) ?_ τ0
  have Br : 0 ≤ u * R * R + R * v * g + u * R * τ + g * μ := by positivity
  have a := mul_nonneg (sub_nonneg.2 Qτ) Br
  have tt : 1 ≤ τ * τ := by nlinarith
  have t3 : u * R ≤ τ * τ := by nlinarith
  have b := mul_nonneg (show (0 : ℝ) ≤ 1 + μ by linarith) (sub_nonneg.2 t3)
  have c := mul_nonneg (mul_nonneg rr τ0.le) (show 0 ≤ τ * R - p by nlinarith)
  have d := mul_nonneg (mul_nonneg g0 (sub_nonneg.2 R1)) (show 0 ≤ τ * τ - p by linarith)
  have e := mul_nonneg (mul_nonneg (mul_nonneg τ0.le τ0.le) R0) (sub_nonneg.2 τ1)
  rw [hv] at a ⊢
  linear_combination a + b + c + d + e - (τ * τ - u * R + g * p) * hR

end MinimalityExtra.NearSideY
