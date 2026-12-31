module

public import MinimalityExtra.TwoWrongSignsThirdShearCase

/-!
# One wrong sign for the type of the Septopert: two views and a shape inequality

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. `p l = x l - x 6` and `Q a = x (3 + a) - x 6`, with
`Q a = ∑ b, q a b • p b`. For different `i`, `j`, `k` write `I, J, K = p i, p j, p k` and `X, Y, Z = Q i, Q j, Q k`.

- `two_views_combination`: the linear combination of two views and two rows of the tip.
- `shape_from_one_wrong_sign`: algebra, the shape inequality for one wrong sign and `x_i y_k ≥ x_k y_i`.
- `locallyRupertForTwoViewsAndAShapeInequality`, `locallyRupertForTwoViewsWithOneWrongSign`: the two statements.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignTwoViews

open TipPiercing Below AcuteBase OneWrongSign TwoShears

/-! ## The combination of the rows -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Two views and two rows of the tip.** `M` is a combination of the two views, `P` the view through two piercing points and `R` the row of an altitude.
`α`, `γ` are the piercing numbers and `ρ = (1 - γ) / γ`. -/
theorem two_views_combination (I J K : E) (t g S T ρ α γ : ℝ) (g0 : 0 < g) (S0 : 0 ≤ S) (α0 : 0 < α) (γ0 : 0 < γ) (e0 : 0 < 1 - α - γ)
    (hρ : ρ * γ = 1 - γ) (ht : t = g + ρ) (main : g * (1 + S) * ((1 - α - γ) / α) < t * (T - S)) (I0 : I ≠ 0) (J0 : J ≠ 0)
    (IJ : ⟪I, J⟫ ≤ 0) (IK : ⟪I, K⟫ ≤ 0) (JK : ⟪J, K⟫ ≤ 0) (M : 0 ≤ ⟪I + T • J, g • I - t • J - K⟫)
    (P : 0 ≤ ⟪J - I, α • I + γ • K + (1 - α - γ) • J⟫) (R : 0 ≤ ⟪ρ • J + K, I + S • J⟫) : False := by
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - α - γ) / α := ⟨_, rfl⟩
  rw [← hG] at main
  have G0 : 0 < G := hG ▸ div_pos e0 α0
  have eG : G * α = 1 - α - γ := by rw [hG, div_mul_cancel₀ _ α0.ne']
  have ρ0 : 0 < ρ := pos_of_mul_pos_left (show 0 < ρ * γ by linarith only [hρ, e0, α0]) γ0.le
  have t0 : 0 < t := by linarith only [ht, g0, ρ0]
  obtain ⟨F, hF⟩ : ∃ F, F = t * T - g * G := ⟨_, rfl⟩
  have F1 : S * (t + g * G) < F := by linear_combination main - hF
  have F0 : 0 < F := (mul_nonneg S0 (add_pos t0 (mul_pos g0 G0)).le).trans_lt F1
  have T0 : 0 < T := by
    refine pos_of_mul_pos_right (a := t) ?_ t0.le
    linarith only [F0, hF, mul_pos g0 G0]
  have a0 : 0 < ⟪I, I⟫ := real_inner_self_pos.2 I0
  have b0 : 0 < ⟪J, J⟫ := real_inner_self_pos.2 J0
  have eM : ⟪I + T • J, g • I - t • J - K⟫ = g * ⟪I, I⟫ - t * ⟪I, J⟫ - ⟪I, K⟫ + T * g * ⟪I, J⟫ - T * t * ⟪J, J⟫ - T * ⟪J, K⟫ := by
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I J]
    ring
  have eP : ⟪J - I, α • I + γ • K + (1 - α - γ) • J⟫
      = -α * ⟪I, I⟫ + (1 - α - γ) * ⟪J, J⟫ + (α - (1 - α - γ)) * ⟪I, J⟫ - γ * ⟪I, K⟫ + γ * ⟪J, K⟫ := by
    simp only [inner_add_right, inner_sub_left, real_inner_smul_right]
    rw [real_inner_comm I J]
    ring
  have eR : ⟪ρ • J + K, I + S • J⟫ = ρ * ⟪I, J⟫ + ρ * S * ⟪J, J⟫ + ⟪I, K⟫ + S * ⟪J, K⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I J, real_inner_comm J K, real_inner_comm I K]
    ring
  rw [eM] at M
  rw [eP] at P
  rw [eR] at R
  rcases S0.eq_or_lt with h | S1
  · subst h
    have h1 := mul_nonpos_of_nonneg_of_nonpos ρ0.le IJ
    have r : ⟪I, K⟫ = 0 := le_antisymm IK (by linarith only [R, h1])
    have p : ⟪I, J⟫ = 0 := by
      refine le_antisymm IJ (le_of_mul_le_mul_left ?_ ρ0)
      linarith only [R, IK]
    rw [p, r] at M P
    obtain ⟨m, hm⟩ : ∃ m, m = t * T / (1 - α - γ) := ⟨_, rfl⟩
    have em : m * (1 - α - γ) = t * T := by rw [hm, div_mul_cancel₀ _ e0.ne']
    have m0 : 0 < m := hm ▸ div_pos (mul_pos t0 T0) e0
    have c1 : g - m * α < 0 := by
      have : (g - m * α) * (1 - α - γ) < 0 * (1 - α - γ) := by
        have h := mul_neg_of_neg_of_pos (show g * G - t * T < 0 by linarith only [F0, hF]) α0
        linear_combination h - α * em - g * eG
      exact lt_of_mul_lt_mul_right this e0.le
    have c2 : 0 < m * γ - T := by
      have h1 : 1 - α - γ < t * γ := by
        have k1 := mul_pos g0 γ0
        have e : t * γ = g * γ + (1 - γ) := by rw [ht]; linear_combination hρ
        linarith only [k1, e, α0]
      have : 0 * (1 - α - γ) < (m * γ - T) * (1 - α - γ) := by
        have h := mul_pos T0 (sub_pos.2 h1)
        linear_combination h - γ * em
      exact lt_of_mul_lt_mul_right this e0.le
    have sum := add_nonneg M (mul_nonneg m0.le P)
    have e : g * ⟪I, I⟫ - t * 0 - 0 + T * g * 0 - T * t * ⟪J, J⟫ - T * ⟪J, K⟫
          + m * (-α * ⟪I, I⟫ + (1 - α - γ) * ⟪J, J⟫ + (α - (1 - α - γ)) * 0 - γ * 0 + γ * ⟪J, K⟫)
        = (g - m * α) * ⟪I, I⟫ + (m * γ - T) * ⟪J, K⟫ := by linear_combination ⟪J, J⟫ * em
    have k1 := mul_neg_of_neg_of_pos c1 a0
    have k2 := mul_nonpos_of_nonneg_of_nonpos c2.le JK
    linarith only [sum, e, k1, k2]
  · obtain ⟨m, hm⟩ : ∃ m, m = F / (S * ρ) := ⟨_, rfl⟩
    have em : m * S * ρ = F := by rw [hm, mul_assoc, div_mul_cancel₀ _ (mul_pos S1 ρ0).ne']
    have m0 : 0 < m := hm ▸ div_pos F0 (mul_pos S1 ρ0)
    have big : t + g * G < m * ρ := by
      refine lt_of_mul_lt_mul_left ?_ S0
      linear_combination F1 - em
    obtain ⟨n, hn⟩ : ∃ n, n = g / α := ⟨_, rfl⟩
    have en : n * α = g := by rw [hn, div_mul_cancel₀ _ α0.ne']
    have n0 : 0 ≤ n := hn ▸ (div_pos g0 α0).le
    have neG : n * (1 - α - γ) = g * G := by rw [← eG]; linear_combination G * en
    have nγ : n * γ * ρ = g * (1 + G) := by linear_combination n * hρ + neG + en
    have Aij : 0 < m * ρ - ρ + T * g - g * G := by
      have k1 := mul_pos g0 T0
      linarith only [big, ht, k1, g0]
    have Aik : 0 < m - 1 - n * γ := by
      refine pos_of_mul_pos_left (a := m - 1 - n * γ) (b := ρ) ?_ ρ0.le
      have e : (m - 1 - n * γ) * ρ = m * ρ - (t + g * G) := by rw [ht]; linear_combination -nγ
      linarith only [e, big]
    have Ajk : 0 < -T + n * γ + m * S := by
      refine pos_of_mul_pos_left (a := -T + n * γ + m * S) (b := ρ) ?_ ρ0.le
      have e : (-T + n * γ + m * S) * ρ = g * T + g := by linear_combination nγ + em + hF + T * ht
      linarith only [e, mul_pos g0 T0, g0]
    have sum : g * ⟪I, I⟫ - t * ⟪I, J⟫ - ⟪I, K⟫ + T * g * ⟪I, J⟫ - T * t * ⟪J, J⟫ - T * ⟪J, K⟫
          + n * (-α * ⟪I, I⟫ + (1 - α - γ) * ⟪J, J⟫ + (α - (1 - α - γ)) * ⟪I, J⟫ - γ * ⟪I, K⟫ + γ * ⟪J, K⟫)
          + m * (ρ * ⟪I, J⟫ + ρ * S * ⟪J, J⟫ + ⟪I, K⟫ + S * ⟪J, K⟫)
        = (m * ρ - ρ + T * g - g * G) * ⟪I, J⟫ + (m - 1 - n * γ) * ⟪I, K⟫ + (-T + n * γ + m * S) * ⟪J, K⟫ := by
      linear_combination (⟪J, J⟫) * (neG + em + hF) + (⟪I, J⟫ - ⟪I, I⟫) * en - ⟪I, J⟫ * neG - ⟪I, J⟫ * ht
    have k1 := mul_nonpos_of_nonneg_of_nonpos Aij.le IJ
    have k2 := mul_nonpos_of_nonneg_of_nonpos Aik.le IK
    have k3 := mul_nonpos_of_nonneg_of_nonpos Ajk.le JK
    have nP := mul_nonneg n0 P
    have mR := mul_nonneg m0.le R
    have z1 : (m * ρ - ρ + T * g - g * G) * ⟪I, J⟫ = 0 := by linarith only [sum, M, nP, mR, k1, k2, k3]
    have z2 : (m - 1 - n * γ) * ⟪I, K⟫ = 0 := by linarith only [sum, M, nP, mR, k1, k2, k3]
    have z3 : (-T + n * γ + m * S) * ⟪J, K⟫ = 0 := by linarith only [sum, M, nP, mR, k1, k2, k3]
    have p : ⟪I, J⟫ = 0 := (mul_eq_zero.1 z1).resolve_left Aij.ne'
    have r : ⟪I, K⟫ = 0 := (mul_eq_zero.1 z2).resolve_left Aik.ne'
    have s : ⟪J, K⟫ = 0 := (mul_eq_zero.1 z3).resolve_left Ajk.ne'
    have pos : 0 < m * (ρ * ⟪I, J⟫ + ρ * S * ⟪J, J⟫ + ⟪I, K⟫ + S * ⟪J, K⟫) := by
      rw [p, r, s]
      simp only [mul_zero, add_zero, zero_add]
      exact mul_pos m0 (mul_pos (mul_pos ρ0 S1) b0)
    linarith only [sum, M, nP, pos, z1, z2, z3]

/-- An instance of the numbers of `two_views_combination`. -/
example : (1 : ℝ) * (1 / 2) = 1 - 1 / 2 ∧ (1 : ℝ) * (1 + 0) * ((1 - 1 / 4 - 1 / 2) / (1 / 4)) < 2 * (2 - 0) ∧ (2 : ℝ) = 1 + 1 := by
  norm_num

/-! ## The shape inequality for one wrong sign -/

/-- **The shape inequality from one wrong sign.** `X = (u, x, 1)`, `Y = (1, l, k)`, `Z = (1, t o, o)` are the rows, divided by one entry, and
`x + v`, `k + w`, `1 + g o` are their right sides in the equations of the normals. `a`, `b` are the wrong sign and one right sign,
`h₁ h₂ h₃` are the values of the face `X Y Z` on the edges at the tip. -/
theorem shape_from_one_wrong_sign {u v w x l k t g o a b h₁ h₂ h₃ : ℝ} (u0 : 0 < u) (v0 : 0 ≤ v) (v1 : v < 1) (w0 : 0 ≤ w) (w1 : w < 1)
    (g0 : 0 < g) (o0 : 0 < o) (l0 : 0 < l) (P : v ≤ u) (S0 : 0 ≤ o * (1 + t - g) - 1) (y : x ≤ 1 - v + u) (kt : l < k * t)
    (a0 : a ≤ 0) (face : l * a + k * (g - t * a) = k + w - 1) (above : u + x * a + (g - t * a) < x + v) (b0 : 0 ≤ b)
    (above' : w - l * b + t * o * b + o < 1 + g * o) (z : t * o < 1 + g * o)
    (sum : u / (1 - v + u) + l / (1 + l - w) + 1 / (1 + t - g) ≤ 1)
    (e1 : u * h₁ + x * h₂ + h₃ = x + v) (e2 : h₁ + l * h₂ + k * h₃ = k + w) (e3 : h₁ + t * o * h₂ + o * h₃ = 1 + g * o)
    (h1 : h₁ < 1) (h23 : h₃ ≤ h₂) (uk : 1 ≤ u * k) :
    g * (1 + (o * (1 + t - g) - 1)) * ((1 - u / (1 - v + u) - 1 / (1 + t - g)) / (u / (1 - v + u)))
      < t * ((l - v * w) / (1 + u * w) - (o * (1 + t - g) - 1)) := by
  obtain ⟨S, hS⟩ : ∃ S, S = o * (1 + t - g) - 1 := ⟨_, rfl⟩
  rw [← hS] at S0 ⊢
  have k0 : 0 < k := pos_of_mul_pos_right (one_pos.trans_le uk) u0.le
  have t0 : 0 < t := pos_of_mul_pos_right (l0.trans kt) k0.le
  have A0 : 0 < 1 - v + u := by linarith only [v1, u0]
  have B0 : 0 < 1 + l - w := by linarith only [w1, l0]
  have H0 : 0 < 1 + t - g := pos_of_mul_pos_right (show 0 < o * (1 + t - g) by linarith only [hS, S0]) o0.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = t - g := ⟨_, rfl⟩
  have eH : 1 + t - g = 1 + ρ := by rw [hρ]; ring
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - v) * ρ - u := ⟨_, rfl⟩
  have csum : l * (1 - v + u + u * (1 + ρ)) ≤ E * (1 - w) := by
    have e : 1 - (u / (1 - v + u) + l / (1 + l - w) + 1 / (1 + t - g))
        = (E * (1 - w) - l * (1 - v + u + u * (1 + ρ))) / ((1 - v + u) * (1 + l - w) * (1 + ρ)) := by
      have h1' := A0.ne'
      have h2' := B0.ne'
      have h3' : 1 + ρ ≠ 0 := eH ▸ H0.ne'
      rw [eH, hE]
      field_simp
      ring
    have h : 0 ≤ (E * (1 - w) - l * (1 - v + u + u * (1 + ρ))) / ((1 - v + u) * (1 + l - w) * (1 + ρ)) := by rw [← e]; linarith only [sum]
    have pos : 0 < (1 - v + u) * (1 + l - w) * (1 + ρ) := mul_pos (mul_pos A0 B0) (eH ▸ H0)
    rw [le_div_iff₀ pos, zero_mul] at h
    linarith only [h]
  have ρ1 : 0 < 1 + ρ := eH ▸ H0
  have E0 : 0 < E := by
    refine pos_of_mul_pos_left (b := 1 - w) ?_ (sub_pos.2 w1).le
    exact (mul_pos l0 (add_pos A0 (mul_pos u0 ρ1))).trans_le csum
  have ρ0 : 0 < ρ := by
    refine pos_of_mul_pos_right (a := 1 - v) ?_ (sub_pos.2 v1).le
    linarith only [E0, hE, u0]
  have uρ : u < ρ := by
    have := mul_nonneg v0 ρ0.le
    linarith only [E0, hE, this]
  have oρ : o * ρ < 1 := by rw [hρ]; linear_combination z
  have eS : S = o * ρ + o - 1 := by rw [hS, hρ]; ring
  have ρS : ρ * S < 1 := by
    have h := mul_lt_mul_of_pos_left oρ ρ0
    have := mul_le_mul_of_nonneg_left oρ.le ρ0.le
    have e : ρ * S = ρ * (o * ρ) + o * ρ - ρ := by rw [eS]; ring
    linarith only [e, h, oρ]
  have o1 : o < 1 + S := by
    have := mul_pos o0 ρ0
    linarith only [this, eS]
  have uo : u * o < 1 := by
    have h := mul_lt_mul_of_pos_right uρ o0
    linear_combination h + oρ
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - v - u * S := ⟨_, rfl⟩
  have D0 : 0 < D := by
    have h1' : ρ * (u * S) ≤ u := by
      have := mul_le_mul_of_nonneg_left ρS.le u0.le
      linear_combination this
    have : ρ * 0 < ρ * D := by
      have e : ρ * D = E + (u - ρ * (u * S)) := by rw [hD, hE]; ring
      linarith only [e, E0, h1']
    exact lt_of_mul_lt_mul_left this ρ0.le
  -- the height of the cap side
  have g1 : g < 1 ∧ 1 - w ≤ k * (1 - g) := by
    have h : 0 ≤ (l - k * t) * a := mul_nonneg_of_nonpos_of_nonpos (by linarith only [kt]) a0
    have h' : 1 - w ≤ k * (1 - g) := by linear_combination h + face
    refine ⟨?_, h'⟩
    have : 0 < k * (1 - g) := (sub_pos.2 w1).trans_le h'
    exact sub_pos.1 (pos_of_mul_pos_right this k0.le)
  obtain ⟨g1, k1⟩ := g1
  have yg : 0 < x + v - u - g := by
    rcases le_or_gt x t with h | h
    · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) a0
      linarith only [this, above]
    · linarith only [h, hρ, uρ, v0]
  have ko : o < k := by
    by_contra! h
    have h1' : 0 ≤ (t * o - l) * b := by
      refine mul_nonneg (sub_nonneg.2 ?_) b0
      have := mul_le_mul_of_nonneg_left h t0.le
      linarith only [this, kt]
    have h2 : (1 - g) * o < 1 - w := by linear_combination above' + h1'
    have h3 : (1 - g) * k ≤ (1 - g) * o := mul_le_mul_of_nonneg_left h (sub_pos.2 g1).le
    linarith only [h2, h3, k1]
  -- the determinant and the two heights
  obtain ⟨det, hdet⟩ : ∃ d, d = u * (l * o - k * (t * o)) - x * (o - k) + (t * o - l) := ⟨_, rfl⟩
  have det0 : 0 < det := by
    have key : (1 - h₁) * det = (x + v - (u + x * a + (g - t * a))) * (o * (k * t - l)) := by
      have c : (h₁ - 1) * det = (x + v - (u + x * a + (g - t * a))) * (l * o - k * (t * o)) := by
        rw [hdet]
        linear_combination (l * o - k * (t * o)) * e1 + (t * o - x * o) * e2 + (x * k - l) * e3
          + (x * o - t * o) * face
      linear_combination -c
    have : 0 < (1 - h₁) * det := key ▸ mul_pos (sub_pos.2 above) (mul_pos o0 (sub_pos.2 kt))
    exact pos_of_mul_pos_right this (sub_pos.2 h1).le
  obtain ⟨d, hd⟩ : ∃ d, d = l - w - S := ⟨_, rfl⟩
  have height : (h₂ - h₃) * det = (1 - (1 - v + u - x) - u * g * o) * d - D * (k + w - 1 - g * o) := by
    rw [hdet, hd, hD, hS]
    linear_combination (k - o - t * o + l) * e1 + (u * o - 1 - x + u * (t * o)) * e2 + (1 - u * k - u * l + x) * e3
  have y1 : g * (1 - u * o) ≤ 1 - (1 - v + u - x) - u * g * o := by linear_combination yg.le
  have y2 : 1 - (1 - v + u - x) - u * g * o ≤ 1 := by
    have := mul_nonneg (mul_nonneg u0.le g0.le) o0.le
    linarith only [this, y]
  have m0 : 0 < 1 - (1 - v + u - x) - u * g * o := (mul_pos g0 (sub_pos.2 uo)).trans_le y1
  have NZ : g * (k - o) ≤ k + w - 1 - g * o := by linear_combination k1
  have NZ0 : 0 < k + w - 1 - g * o := (mul_pos g0 (sub_pos.2 ko)).trans_le NZ
  have hd1 : D * (k + w - 1 - g * o) ≤ (1 - (1 - v + u - x) - u * g * o) * d := by
    have := mul_nonneg (sub_nonneg.2 h23) det0.le
    linarith only [this, height]
  have d0 : 0 < d := pos_of_mul_pos_right ((mul_pos D0 NZ0).trans_le hd1) m0.le
  have dk : D * (g * (k - o)) ≤ d :=
    ((mul_le_mul_of_nonneg_left NZ D0.le).trans hd1).trans (mul_le_of_le_one_left d0.le y2)
  have ud : g * D * (1 - u * o) ≤ u * d := by
    have h1' := mul_le_mul_of_nonneg_left dk u0.le
    have h2 := mul_le_mul_of_nonneg_left (show 1 - u * o ≤ u * k - u * o by linarith only [uk]) (mul_pos g0 D0).le
    linear_combination h1' + h2
  -- the entry z_j
  have zS : S * (1 - w) < l := by
    have := mul_nonneg S0 w0
    linarith only [d0, hd, this, w0]
  have ES : S * (1 - v + u + u * (1 + ρ)) < E := by
    refine lt_of_mul_lt_mul_right (a := 1 - w) ?_ (sub_pos.2 w1).le
    have h := mul_le_mul_of_nonneg_right zS.le (add_pos A0 (mul_pos u0 ρ1)).le
    have h' := mul_lt_mul_of_pos_right zS (add_pos A0 (mul_pos u0 ρ1))
    linear_combination h' + csum
  have ρD : u * (1 + S) + S * (1 - v + u) < ρ * D := by
    have e : ρ * D = E + u - ρ * u * S := by rw [hD, hE]; ring
    linear_combination ES - e
  have ρD1 : u * (1 + S) + S < ρ := by
    have h1' : ρ * D ≤ ρ := by
      have h : D ≤ 1 := by
        have := mul_nonneg u0.le S0
        linarith only [this, v0, hD]
      exact mul_le_of_le_one_right ρ0.le h
    have h2 : S ≤ S * (1 - v + u) := le_mul_of_one_le_right S0 (by linarith only [P])
    linarith only [h1', h2, ρD]
  have ten : (1 + S) * E < ρ * D * (1 - u * o) * (1 + ρ) := by
    have eo : u * o * (1 + ρ) = u * (1 + S) := by rw [eS]; ring
    have id : ρ * D * (1 - u * o) * (1 + ρ) - (1 + S) * E = ρ * D * (ρ - S - u * (1 + S)) + u * (1 + S) * (1 - ρ * S) := by
      have e : (1 - u * o) * (1 + ρ) = 1 + ρ - u * (1 + S) := by linear_combination -eo
      rw [mul_assoc (ρ * D), e, hE, hD]; ring
    have p1 : 0 < ρ * D := lt_of_le_of_lt (add_nonneg (mul_nonneg u0.le (by linarith only [S0])) (mul_nonneg S0 A0.le)) ρD
    have k1 := mul_pos p1 (show 0 < ρ - S - u * (1 + S) by linarith only [ρD1])
    have k2 := mul_pos (mul_pos u0 (show 0 < 1 + S by linarith only [S0])) (sub_pos.2 ρS)
    linarith only [id, k1, k2]
  have eG : (1 - u / (1 - v + u) - 1 / (1 + t - g)) / (u / (1 - v + u)) = E / (u * (1 + ρ)) := by
    have h1' := A0.ne'
    have h2 := u0.ne'
    have h3 : 1 + ρ ≠ 0 := ρ1.ne'
    rw [eH, hE]
    field_simp
    ring
  obtain ⟨G, hG⟩ : ∃ G, G = E / (u * (1 + ρ)) := ⟨_, rfl⟩
  have G0 : 0 < G := hG ▸ div_pos E0 (mul_pos u0 ρ1)
  have eG' : G * (u * (1 + ρ)) = E := by rw [hG, div_mul_cancel₀ _ (mul_pos u0 ρ1).ne']
  rw [eG, ← hG]
  have tD : u * (1 + S) * G < t * D * (1 - u * o) := by
    have h1' : u * (1 + S) * G < ρ * D * (1 - u * o) := by
      refine lt_of_mul_lt_mul_right (a := 1 + ρ) ?_ ρ1.le
      have e : u * (1 + S) * G * (1 + ρ) = (1 + S) * E := by rw [← eG']; ring
      rw [e]; exact ten
    refine h1'.trans ?_
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith only [hρ, g0]) D0) (sub_pos.2 uo)
  have tD' : u * (1 + S) * G ≤ t * D := by
    refine tD.le.trans (mul_le_of_le_one_right (mul_pos t0 D0).le ?_)
    have := mul_pos u0 o0
    linarith only [this]
  have W0 : 0 < 1 + u * w := add_pos_of_pos_of_nonneg one_pos (mul_nonneg u0.le w0)
  have eT : (l - v * w) / (1 + u * w) - S = (d + D * w) / (1 + u * w) := by
    rw [div_sub' W0.ne', hd, hD]
    congr 1
    ring
  rw [eT, mul_div_assoc', lt_div_iff₀ W0]
  refine lt_of_mul_lt_mul_left (a := u) ?_ u0.le
  have h1' := mul_lt_mul_of_pos_left tD g0
  have h2 := mul_le_mul_of_nonneg_left ud t0.le
  have h3 : g * (u * (1 + S) * G) ≤ t * D :=
    (mul_le_of_le_one_left (mul_pos (mul_pos u0 (by linarith only [S0])) G0).le g1.le).trans tD'
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg u0.le w0)
  linear_combination h1' + h2 + h4

/-- The numbers of `shape_from_one_wrong_sign` for the rows `(540, 797, 460)`, `(981, 110, 907)`, `(996, 796, 204)`, each divided by `1000`. -/
example : (203 / 460 : ℝ) ≤ 27 / 23 ∧ (0 : ℝ) ≤ 17 / 83 * (1 + 199 / 51 - 1 / 51) - 1 ∧ (797 / 460 : ℝ) ≤ 1 - 203 / 460 + 27 / 23 ∧
    (110 / 981 : ℝ) < 907 / 981 * (199 / 51) ∧ (110 / 981 : ℝ) * (-62 / 174883) + 907 / 981 * (1 / 51 - 199 / 51 * (-62 / 174883)) = 907 / 981 + 31 / 327 - 1 ∧
    (27 / 23 : ℝ) + 797 / 460 * (-62 / 174883) + (1 / 51 - 199 / 51 * (-62 / 174883)) < 797 / 460 + 203 / 460 ∧
    (31 / 327 : ℝ) - 110 / 981 * (53280 / 80273) + 199 / 51 * (17 / 83) * (53280 / 80273) + 17 / 83 < 1 + 1 / 51 * (17 / 83) ∧
    (199 / 51 : ℝ) * (17 / 83) < 1 + 1 / 51 * (17 / 83) ∧
    (27 / 23 : ℝ) / (1 - 203 / 460 + 27 / 23) + 110 / 981 / (1 + 110 / 981 - 31 / 327) + 1 / (1 + 199 / 51 - 1 / 51) ≤ 1 ∧
    (27 / 23 : ℝ) * (2448875 / 6827038) + 797 / 460 * (2199500 / 3413519) + 4344875 / 6827038 = 797 / 460 + 203 / 460 ∧
    (2448875 / 6827038 : ℝ) + 110 / 981 * (2199500 / 3413519) + 907 / 981 * (4344875 / 6827038) = 907 / 981 + 31 / 327 ∧
    (2448875 / 6827038 : ℝ) + 199 / 51 * (17 / 83) * (2199500 / 3413519) + 17 / 83 * (4344875 / 6827038) = 1 + 1 / 51 * (17 / 83) ∧
    (2448875 / 6827038 : ℝ) < 1 ∧ (4344875 / 6827038 : ℝ) ≤ 2199500 / 3413519 ∧ (1 : ℝ) ≤ 27 / 23 * (907 / 981) := by
  norm_num

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- The piercing numbers are positive, and two of them have a sum below one. -/
theorem piercing (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (∀ a, 0 < q a a / (∑ b, q a b - 1)) ∧ q i i / (∑ b, q i b - 1) + q j j / (∑ b, q j b - 1) + q k k / (∑ b, q k b - 1) ≤ 1 := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  refine ⟨fun a => div_pos (N.pos a a) (N.height a), ?_⟩
  have all : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1 := by simpa only [Fin.sum_univ_three] using H.sum_le hN
  rwa [sum_three' (fun l => q l l / (∑ m, q l m - 1)) hij hjk hik] at all

/-- **Two views and the shape inequality contradict each other.** -/
theorem two_views (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (jk : 0 ≤ ⟪G j, P x k⟫) (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0)
    (W : ⟪TwoShears.Q x j - P x k, TwoShears.Q x k - P x i⟫ ≤ 0) (shape : ShapeInequalityForTwoViews q i j k) : False := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ b, q k b - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Rk := N.height k
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  have c0 : ∀ a, 0 < c a := fun a => cv a ▸ cpos a
  have e0 : 0 < 1 - c i - c k := by
    have := c0 j
    simp only [← cv] at csum
    linarith only [csum, this]
  have main := shape c cv
  have qki := N.pos k i
  have qkk := N.pos k k
  have qik := N.pos i k
  have qji := N.pos j i
  have two : 1 ≤ q k k + q k j := by
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm (not_le.1 s) (G j)
      (S.normal j) (.inl jk))
  obtain ⟨s, hs⟩ : ∃ s, s = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  rw [← hs] at main
  have s0 : 0 ≤ s := hs ▸ div_nonneg (by linarith only [two]) qki.le
  have es : s * q k i = q k k + q k j - 1 := by rw [hs, div_mul_cancel₀ _ qki.ne']
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = q j j / q j i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - q j k) / q j i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  rw [← ht, ← hg] at main
  have g0 : 0 < g := hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk
  have u0 : 0 < u := hu ▸ div_pos (N.pos i i) qik
  have w0 : 0 ≤ w := hw ▸ div_nonneg (sub_pos.2 (S.below j k hjk)).le qji.le
  have W0 : 0 < 1 + u * w := add_pos_of_pos_of_nonneg one_pos (mul_nonneg u0.le w0)
  obtain ⟨T, hT⟩ : ∃ T, T = (l - v * w) / (1 + u * w) := ⟨_, rfl⟩
  have eT : (q j j * q i k - (1 - q i j) * (1 - q j k)) / (q i k * q j i + q i i * (1 - q j k)) = T := by
    have h1 := qik.ne'
    have h2 := qji.ne'
    have h3 : q i k * q j i + q i i * (1 - q j k) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos qik qji) (mul_nonneg (N.pos i i).le (sub_pos.2 (S.below j k hjk)).le)).ne'
    rw [hT, hl, hv, hw, hu]
    field_simp
  rw [eT] at main
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - c k) / c k := ⟨_, rfl⟩
  have ρc : ρ * c k = 1 - c k := by rw [hρ, div_mul_cancel₀ _ (c0 k).ne']
  have etρ : t = g + ρ := by
    have h1 := qkk.ne'
    have h2 : q k i + q k j + q k k - 1 ≠ 0 := (eRk ▸ Rk).ne'
    rw [ht, hg, hρ, cv, eRk]
    field_simp
    ring
  -- the two views
  have eV : TwoShears.Q x i - P x j = q i k • (u • P x i - v • P x j + P x k) := by
    have a : q i k * u = q i i := by rw [hu, mul_div_cancel₀ _ qik.ne']
    have b : q i k * v = 1 - q i j := by rw [hv, mul_div_cancel₀ _ qik.ne']
    rw [Q_expand S i hij hjk hik, smul_add, smul_sub, smul_smul, smul_smul, a, b]
    module
  have eZ : TwoShears.Q x k - P x i = (-q k k) • (g • P x i - t • P x j - P x k) := by
    have a : q k k * g = 1 - q k i := by rw [hg, mul_div_cancel₀ _ qkk.ne']
    have b : q k k * t = q k j := by rw [ht, mul_div_cancel₀ _ qkk.ne']
    rw [Q_expand S k hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, neg_mul, a, neg_mul, b]
    module
  have eY : TwoShears.Q x j - P x k = q j i • (P x i + l • P x j - w • P x k) := by
    have a : q j i * l = q j j := by rw [hl, mul_div_cancel₀ _ qji.ne']
    have b : q j i * w = 1 - q j k := by rw [hw, mul_div_cancel₀ _ qji.ne']
    rw [Q_expand S j hij hjk hik, smul_sub, smul_add, smul_smul, smul_smul, a, b]
    module
  have V0 : 0 ≤ ⟪u • P x i - v • P x j + P x k, g • P x i - t • P x j - P x k⟫ := by
    rw [eZ, eV, real_inner_smul_left, real_inner_smul_right, neg_mul, neg_nonpos, real_inner_comm] at V
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right V qkk) qik
  have W1 : 0 ≤ ⟪P x i + l • P x j - w • P x k, g • P x i - t • P x j - P x k⟫ := by
    rw [eY, eZ, real_inner_smul_left, real_inner_smul_right, neg_mul, mul_neg, neg_nonpos] at W
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right W qji) qkk
  have M : 0 ≤ ⟪P x i + T • P x j, g • P x i - t • P x j - P x k⟫ := by
    have e : (1 + u * w) • (P x i + T • P x j) = w • (u • P x i - v • P x j + P x k) + (P x i + l • P x j - w • P x k) := by
      have a : (1 + u * w) * T = l - v * w := by rw [hT, mul_div_cancel₀ _ W0.ne']
      rw [smul_add, smul_smul, a]
      module
    have h : 0 ≤ (1 + u * w) * ⟪P x i + T • P x j, g • P x i - t • P x j - P x k⟫ := by
      rw [← real_inner_smul_left, e, inner_add_left, real_inner_smul_left]
      exact add_nonneg (mul_nonneg w0 V0) W1
    exact nonneg_of_mul_nonneg_right h W0
  -- the rows of the tip
  have view := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN i k j hik hjk.symm hij _ rfl
  have R1 := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
      c cv (G k) (G j) (S.normal k) (S.normal j) s (.inl ⟨jk, es.ge⟩)
      (c k / (1 - c k)) ((1 - c j) / c j)
      (.inl (div_mul_cancel₀ _ (show 1 - c k ≠ 0 by
        have := c0 i
        exact (show 0 < 1 - c k by linarith only [e0, this]).ne')).le)
      (div_nonneg (show 0 ≤ 1 - c j by
        have := c0 i
        have := c0 k
        simp only [← cv] at csum
        linarith only [csum, this, c0 i]) (c0 j).le) (.inl (div_mul_cancel₀ _ (c0 j).ne').ge)).1
  have ck1 : 0 < 1 - c k := by
    have := c0 i
    linarith only [e0, this]
  have eA : ρ * (c k / (1 - c k)) = 1 := by
    have h1 := (c0 k).ne'
    have h2 := ck1.ne'
    rw [hρ]
    field_simp
  have R : 0 ≤ ⟪ρ • P x j + P x k, P x i + s • P x j⟫ := by
    have ρ0 : 0 ≤ ρ := hρ ▸ (div_pos ck1 (c0 k)).le
    have h := mul_le_mul_of_nonneg_left R1 ρ0
    rw [mul_add, ← mul_assoc ρ, eA, one_mul] at h
    have e : ⟪ρ • P x j + P x k, P x i + s • P x j⟫
        = ρ * ⟪P x i, P x j⟫ + ρ * s * ⟪P x j, P x j⟫ + ⟪P x k, P x i⟫ + s * ⟪P x k, P x j⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (P x i) (P x j)]
      ring
    rw [e]
    rw [real_inner_comm (P x i) (P x j)] at h
    linear_combination h
  refine two_views_combination (P x i) (P x j) (P x k) t g s T ρ (c i) (c k) g0 s0 (c0 i) (c0 k) e0 ρc etρ main (S.edge_ne i) (S.edge_ne j)
    (S.acute hN i j hij) (S.acute hN i k hik) (S.acute hN j k hjk) M ?_ R
  rw [inner_sub_left, sub_nonneg]
  exact view

/-- **One wrong sign and `x_i y_k ≥ x_k y_i` give the shape inequality.** `h` is the normal of the face `x 3`, `x 4`, `x 5`, of any length. -/
theorem shape_of_one_wrong_sign (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (h : ℝ³) (hh : IsOuterNormal x {3, 4, 5} h) (side : ⟪h, P x k⟫ ≤ ⟪h, P x j⟫) (uk : q i k * q j i ≤ q i i * q j k) :
    ShapeInequalityForTwoViews q i j k := by
  intro c cv
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ b, q k b - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := eRi ▸ N.height i
  have Rj := eRj ▸ N.height j
  have Rk := eRk ▸ N.height k
  have qii := N.pos i i
  have qik := N.pos i k
  have qji := N.pos j i
  have qjj := N.pos j j
  have qki := N.pos k i
  have qkk := N.pos k k
  have two : ∀ a b d : Fin 3, a ≠ b → b ≠ d → a ≠ d → 0 ≤ ⟪G b, P x a⟫ → 1 ≤ q a a + q a b := by
    intro a b d h1 h2 h3 n
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below a b d h1 h2 h3 (not_le.1 s) (G b) (S.normal b) (.inl n))
  have Pij := two i j k hij hjk hik ji
  have Pik := two i k j hik hjk.symm hij ki
  have Pkj := two k j i hjk.symm hij.symm hik.symm jk
  -- the face `x 3`, `x 4`, `x 5`
  have hQ : ∀ a : Fin 3, ⟪h, TwoShears.Q x a⟫ = ⟪h, TwoShears.Q x i⟫ := by
    have m : ∀ a : Fin 3, ⟪h, TwoShears.Q x a⟫ = ⟪h, x 3 - x 6⟫ := fun a => by
      fin_cases a
      · rfl
      · exact same hh (i := 3) (j := 4) (by decide) (by decide)
      · exact same hh (i := 3) (j := 5) (by decide) (by decide)
    exact fun a => (m a).trans (m i).symm
  obtain ⟨C, hC⟩ : ∃ C, C = ⟪h, TwoShears.Q x i⟫ := ⟨_, rfl⟩
  have m3 : ⟪h, TwoShears.Q x i⟫ = ⟪h, x 3 - x 6⟫ := (hQ 0).symm.trans rfl
  have C0 : 0 < C := by
    have := less hh (i := 3) (j := 6) (by decide) (by decide)
    rw [sub_self, inner_zero_right] at this
    rwa [hC, m3]
  have under : ⟪h, P x i⟫ < C := by
    have : ∀ a : Fin 3, ⟪h, P x a⟫ < ⟪h, x 3 - x 6⟫ := fun a => by
      fin_cases a
      · exact less hh (i := 3) (j := 0) (by decide) (by decide)
      · exact less hh (i := 3) (j := 1) (by decide) (by decide)
      · exact less hh (i := 3) (j := 2) (by decide) (by decide)
    rw [hC, m3]
    exact this i
  have eh : ∀ a : Fin 3, q a i * (⟪h, P x i⟫ / C) + q a j * (⟪h, P x j⟫ / C) + q a k * (⟪h, P x k⟫ / C) = 1 := fun a => by
    have e : ⟪h, TwoShears.Q x a⟫ = q a i * ⟪h, P x i⟫ + q a j * ⟪h, P x j⟫ + q a k * ⟪h, P x k⟫ := by
      rw [Q_expand S a hij hjk hik, TipPiercing.comb]
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div, ← add_div, ← e, hQ a, ← hC, div_self C0.ne']
  -- the faces with one vertex next to the tip
  have fc : ∀ a b : Fin 3, a ≠ b → q b i * ⟪G a, P x i⟫ + q b j * ⟪G a, P x j⟫ + q b k * ⟪G a, P x k⟫ = 1 := fun a b h => by
    have h1 := N.face a b h
    rwa [sum_three' _ hij hjk hik] at h1
  have op : ∀ a : Fin 3, q a i * ⟪G a, P x i⟫ + q a j * ⟪G a, P x j⟫ + q a k * ⟪G a, P x k⟫ < 1 := fun a => by
    have h1 := N.opposite a
    rwa [sum_three' _ hij hjk hik] at h1
  have fij := fc i j hij
  have fik := fc i k hik
  have fkj := fc k j hjk.symm
  have oi := op i
  have ok := op k
  simp only [S.one, mul_one] at fij fik fkj oi ok
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = q j j / q j i := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = q j k / q j i := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (1 - q j k) / q j i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  have h1 := qik.ne'
  have h2 := qji.ne'
  have h3 := qki.ne'
  have h4 := qkk.ne'
  have eto : t * o = q k j / q k i := by rw [ht, ho]; field_simp
  have ego : 1 + g * o = 1 / q k i := by rw [hg, ho]; field_simp; ring
  have ekw : κ + w = 1 / q j i := by rw [hκ, hw]; field_simp; ring
  have exv : X + v = 1 / q i k := by rw [hX, hv]; field_simp; ring
  have ci1 : c i < 1 := by
    have := cpos j
    have := cpos k
    linarith only [csum, cpos j, cpos k]
  have cj1 : c j < 1 := by
    have := cpos i
    have := cpos k
    linarith only [csum, cpos i, cpos k]
  rw [cv, eRi, div_lt_one Ri] at ci1
  rw [cv, eRj, div_lt_one Rj] at cj1
  have Rij : q i i * (q k i + q k j + q k k - 1) < q k i * (q i i + q i j + q i k - 1) := by
    rw [← eRi, ← eRk]; exact N.pierce i k hik
  have pjk := N.pierce j k hjk
  have pkj := N.pierce k j hjk.symm
  rw [eRj, eRk] at pjk pkj
  have det : q j j * q k k < q j k * q k j := by
    have m := mul_lt_mul'' pjk pkj (mul_pos qjj Rk).le (mul_pos qkk Rj).le
    refine lt_of_mul_lt_mul_right (a := (q j i + q j j + q j k - 1) * (q k i + q k j + q k k - 1)) ?_ (mul_pos Rj Rk).le
    linear_combination m
  have eα : u / (1 - v + u) = c i := by
    have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
    rw [e, hu, cv, eRi]
    field_simp
  have eβ : l / (1 + l - w) = c j := by
    have e : 1 + l - w = (q j i + q j j + q j k - 1) / q j i := by rw [hl, hw]; field_simp; ring
    rw [e, hl, cv, eRj]
    field_simp
  have eγ : 1 / (1 + t - g) = c k := by
    have e : 1 + t - g = (q k i + q k j + q k k - 1) / q k k := by rw [ht, hg]; field_simp; ring
    rw [e, cv, eRk, one_div_div]
  have eS : o * (1 + t - g) - 1 = (q k k + q k j - 1) / q k i := by rw [ho, ht, hg]; field_simp; ring
  have eT : (l - v * w) / (1 + u * w) = (q j j * q i k - (1 - q i j) * (1 - q j k)) / (q i k * q j i + q i i * (1 - q j k)) := by
    have h5 : q i k * q j i + q i i * (1 - q j k) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (mul_pos qik qji) (mul_nonneg qii.le (sub_pos.2 (S.below j k hjk)).le)).ne'
    rw [hl, hv, hw, hu]
    field_simp
  have en : ⟪G i, P x k⟫ = g - t * ⟪G i, P x j⟫ := by
    rw [hg, ht]; field_simp; linear_combination fik
  have key := shape_from_one_wrong_sign (u := u) (v := v) (w := w) (x := X) (l := l) (k := κ) (t := t) (g := g) (o := o)
    (a := ⟪G i, P x j⟫) (b := ⟪G k, P x j⟫) (h₁ := ⟪h, P x i⟫ / C) (h₂ := ⟪h, P x j⟫ / C) (h₃ := ⟪h, P x k⟫ / C)
    (hu ▸ div_pos qii qik) (hv ▸ div_nonneg (sub_pos.2 (S.below i j hij)).le qik.le)
    (by rw [hv, div_lt_one qik]; linarith only [ci1]) (hw ▸ div_nonneg (sub_pos.2 (S.below j k hjk)).le qji.le)
    (by rw [hw, div_lt_one qji]; linarith only [cj1]) (hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk) (ho ▸ div_pos qkk qki)
    (hl ▸ div_pos qjj qji) (by rw [hv, hu]; exact div_le_div_of_nonneg_right (by linarith only [Pij]) qik.le)
    (eS ▸ div_nonneg (by linarith only [Pkj]) qki.le)
    (by
      have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
      rw [e, hX]; exact div_le_div_of_nonneg_right (by linarith only [Pik]) qik.le)
    (by
      have e : κ * t = q j k * q k j / (q j i * q k k) := by rw [hκ, ht]; field_simp
      have e' : l = q j j * q k k / (q j i * q k k) := by rw [hl]; field_simp
      rw [e, e']; exact div_lt_div_of_pos_right det (mul_pos qji qkk))
    ij ?face ?above kj ?above' ?z (by rw [eα, eβ, eγ]; exact csum) ?e1 ?e2 ?e3
    (by rw [div_lt_one C0]; exact under) (div_le_div_of_nonneg_right side C0.le)
    (by
      have e : u * κ = q i i * q j k / (q i k * q j i) := by rw [hu, hκ]; field_simp
      rw [e, one_le_div (mul_pos qik qji)]; exact uk)
  · rw [eα, eS, eγ, eT, hg, ht] at key
    exact key
  case face =>
    rw [← en, ekw.trans rfl |> fun e => show κ + w - 1 = 1 / q j i - 1 by rw [e], hl, hκ]
    field_simp
    linear_combination fij
  case above =>
    rw [← en, exv, hu, hX, lt_div_iff₀ qik]
    have e : (q i i / q i k + q i j / q i k * ⟪G i, P x j⟫ + ⟪G i, P x k⟫) * q i k
        = q i i + q i j * ⟪G i, P x j⟫ + q i k * ⟪G i, P x k⟫ := by field_simp
    rw [e]; exact oi
  case above' =>
    have en' : ⟪G k, P x i⟫ = w - l * ⟪G k, P x j⟫ := by
      rw [hw, hl]; field_simp; linear_combination fkj
    rw [← en', eto, ego, ho, lt_div_iff₀ qki]
    have e : (⟪G k, P x i⟫ + q k j / q k i * ⟪G k, P x j⟫ + q k k / q k i) * q k i
        = q k i * ⟪G k, P x i⟫ + q k j * ⟪G k, P x j⟫ + q k k := by field_simp
    rw [e]; exact ok
  case z =>
    rw [eto, ego]; exact div_lt_div_of_pos_right (S.below k j hjk.symm) qki
  case e1 =>
    rw [exv, hu, hX]; linear_combination (norm := (field_simp; ring)) (1 / q i k) * eh i
  case e2 =>
    rw [ekw, hl, hκ]; linear_combination (norm := (field_simp; ring)) (1 / q j i) * eh j
  case e3 =>
    rw [ego, eto, ho]; linear_combination (norm := (field_simp; ring)) (1 / q k i) * eh k

/-! ## The statements -/

theorem _root_.MinimalityExtra.locallyRupertForTwoViewsAndAShapeInequality : LocallyRupertForTwoViewsAndAShapeInequality := by
  intro x q hF hq below i j k hij hjk hik H hH jk V W shape
  by_contra hN
  obtain ⟨m, hm⟩ := hF (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (by clear * -; revert i; decide)
  obtain ⟨n, hn⟩ := hF (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) (by clear * -; revert k; decide)
  obtain ⟨G, S, -, -, ge, -⟩ := exists_normals_at hF hq below hij hjk hik hm hH hn
  exact two_views S hN hij hjk hik (ge _ jk) (by rw [Q_sub_P, Q_sub_P]; exact V) (by rw [Q_sub_P, Q_sub_P]; exact W) shape

theorem _root_.MinimalityExtra.locallyRupertForTwoViewsWithOneWrongSign : LocallyRupertForTwoViewsWithOneWrongSign := by
  intro x q hF hq below i j k hij hjk hik F H M W hF' hH hM hW ij ji jk ki kj side uk V Z
  by_contra hN
  obtain ⟨n, ni, nj, nk⟩ : ∃ n : Fin 3 → ℝ³, n i = F ∧ n j = H ∧ n k = M :=
    ⟨fun l => if l = i then F else if l = j then H else M, ite_eq_left rfl, by simp only [ite_eq_right hij.symm, ite_eq_left],
      by simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm]⟩
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  have hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    rcases all l with e | e | e <;> rw [e]
    exacts [ni.symm ▸ hF', nj.symm ▸ hH, nk.symm ▸ hM]
  obtain ⟨G, S, e⟩ := exists_three_normals hF hq below n hn
  have le : ∀ l v, ⟪n l, v⟫ ≤ 0 → ⟪G l, v⟫ ≤ 0 := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (e l).1.le) s
  have ge : ∀ l v, 0 ≤ ⟪n l, v⟫ → 0 ≤ ⟪G l, v⟫ := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonneg (inv_nonneg.2 (e l).1.le) s
  have shape : ShapeInequalityForTwoViews q i j k :=
    shape_of_one_wrong_sign S hN hij hjk hik (le i _ (ni.symm ▸ ij)) (ge j _ (nj.symm ▸ ji)) (ge j _ (nj.symm ▸ jk)) (ge k _ (nk.symm ▸ ki))
      (ge k _ (nk.symm ▸ kj)) W hW (by
        have h : ⟪W, P x k - P x j⟫ ≤ 0 := by
          unfold P; rw [sub_sub_sub_cancel_right]; exact side
        rw [inner_sub_right] at h
        linarith only [h]) uk
  exact two_views S hN hij hjk hik (ge j _ (nj.symm ▸ jk)) (by rw [Q_sub_P, Q_sub_P]; exact V) (by rw [Q_sub_P, Q_sub_P]; exact Z) shape

end OneWrongSignTwoViews

end MinimalityExtra
