module

public import MinimalityExtra.OneWrongSignSeparatedView
public import MinimalityExtra.OneWrongSignOneView

/-!
# One wrong sign on the near side: real inequalities for `q j j + q j i < 1`

The letters are ratios of the coordinates and of the products of the edges `I`, `J`, `K` at the tip, with `I · I = 1`:
`D = J · J`, `E = K · K`, `a = -I · J`, `b = -I · K`, `d = -J · K`. The vertices over the base are `X = (u, 1 - v + y, 1) / (1 + y)`,
`Y = (1, l, k) / (1 + H)`, `Z = (1, t o, o) / (1 + g o)` in the basis `I`, `J`, `K`. Further `τ = t - g` and `ρ = u / (1 - v)`.
-/

@[expose] public section

namespace MinimalityExtra

namespace OneWrongSignSumBelowOne

/-- If the upper end of the view is not too far, then `g` is at most the square of the coordinate `m`. -/
theorem g_le_sq {m g t τ ρ : ℝ} (m0 : 0 < m) (m1 : m ≤ 1) (g0 : 0 ≤ g) (hτ : τ = t - g) (uv : 1 - m ≤ ρ * m)
    (M2 : (1 + m) * (1 + ρ) ≤ 1 + τ) (tρ : t * ρ ≤ 1 - g) : 1 ≤ m * τ ∧ g ≤ m ^ 2 := by
  have h1 : 1 ≤ m * τ := by
    have h := mul_le_mul_of_nonneg_left M2 m0.le
    have h' := mul_le_mul_of_nonneg_left uv (by linarith only [m0] : 0 ≤ 1 + m)
    linarith only [h, h']
  refine ⟨h1, ?_⟩
  have tm : 1 + g * m ≤ t * m := by rw [hτ] at h1; linarith only [h1]
  have gm := mul_nonneg g0 m0.le
  have h2 := mul_le_mul tm uv (by linarith only [m1]) (by linarith only [tm, gm])
  have h3 := mul_le_mul_of_nonneg_right tρ (sq_nonneg m)
  have h4 : g * m ≤ m ^ 2 + m - 1 := by linarith only [h2, h3]
  have h5 : 0 ≤ (m - 1) ^ 2 * (m + 1) := mul_nonneg (sq_nonneg _) (by linarith only [m0])
  refine le_of_mul_le_mul_right (a := m) ?_ m0
  linarith only [h4, h5]

/-- The hypotheses of `g_le_sq` can hold. -/
example : ∃ m g t τ ρ : ℝ, 0 < m ∧ m ≤ 1 ∧ 0 ≤ g ∧ τ = t - g ∧ 1 - m ≤ ρ * m ∧ (1 + m) * (1 + ρ) ≤ 1 + τ ∧ t * ρ ≤ 1 - g :=
  ⟨9 / 10, 1 / 10, 21 / 10, 2, 1 / 9, by norm_num⟩

/-- The value at `q = γ`, before the correction. -/
theorem value_at_piercing {r z ρ γ : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (z0 : 0 ≤ z) (ρ0 : 0 ≤ ρ)
    (sum : γ * ((1 + z) * (1 + ρ)) ≤ 1 - ρ * z) :
    r * (γ * (1 - ρ * z)) + (1 - r) * (z * (1 - γ * (1 + ρ))) ≤ (r + z) * (1 - ρ * γ) - z * (1 + ρ * r) * (r + γ) := by
  have h1 := mul_nonneg r0 (sub_nonneg.2 sum)
  have h2 := mul_nonneg (mul_nonneg z0 ρ0) (mul_nonneg r0 (sub_nonneg.2 r1))
  linear_combination h1 + h2

/-- The correction term for `q > γ`. -/
theorem correction {r z ρ γ c s : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (z0 : 0 ≤ z) (ρ0 : 0 ≤ ρ) (ρz : ρ * z ≤ 1)
    (sum : γ * ((1 + z) * (1 + ρ)) ≤ 1 - ρ * z) (c0 : 0 ≤ c) (cγ : c ≤ γ) (cs : c ≤ s) (s0 : s ≤ 1 - γ * (1 + ρ)) :
    c * (γ * (z * (1 + ρ * r) + ρ * (r + z))) ≤ r * (γ * (1 - ρ * z)) + (1 - r) * (z * (1 - γ * (1 + ρ))) := by
  have z1 : 0 < 1 + z := by linarith only [z0]
  have rz : 0 ≤ r + z := add_nonneg r0 z0
  have σ0 : 0 ≤ 1 - ρ * z := sub_nonneg.2 ρz
  -- `γ (S + ρ A) (1 + z) ≤ (1 - ρ z) (r + z)`
  have γ0 : 0 ≤ γ := c0.trans cγ
  have h1 : γ * (z * (1 + ρ * r) + ρ * (r + z)) * (1 + z) ≤ (1 - ρ * z) * (r + z) := by
    have h := mul_le_mul_of_nonneg_right sum rz
    have h' := mul_nonneg (mul_nonneg γ0 z1.le) (mul_nonneg r0 σ0)
    linear_combination h + h'
  refine le_of_mul_le_mul_right (a := 1 + z) ?_ z1
  have h2 := mul_le_mul_of_nonneg_left h1 c0
  have h3 := mul_le_mul_of_nonneg_right cγ (mul_nonneg (mul_nonneg r0 σ0) z1.le)
  have h4 := mul_le_mul_of_nonneg_right (cs.trans s0) (mul_nonneg (sub_nonneg.2 r1) (mul_nonneg z0 σ0))
  have h5 := mul_nonneg (mul_nonneg (sub_nonneg.2 r1) z0) (mul_nonneg (c0.trans (cs.trans s0)) (mul_nonneg z0 (by linarith only [ρ0] : 0 ≤ 1 + ρ)))
  linear_combination h2 + h3 + h4 + h5

/-- The hypotheses of `value_at_piercing` and `correction` can hold. -/
example : ∃ r z ρ γ c s : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 0 ≤ z ∧ 0 ≤ ρ ∧ ρ * z ≤ 1 ∧ γ * ((1 + z) * (1 + ρ)) ≤ 1 - ρ * z ∧ 0 ≤ c ∧ c ≤ γ ∧ c ≤ s ∧
    s ≤ 1 - γ * (1 + ρ) :=
  ⟨1 / 2, 1 / 2, 1 / 9, 1 / 3, 1 / 10, 1 / 5, by norm_num⟩

/-- **The inequality of the shape.** No numbers satisfy the last inequality. -/
theorem shape_contradiction {r z ρ g t τ x m q : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) (z0 : 0 < z) (ρ0 : 0 < ρ) (ρz : ρ * z < 1) (g0 : 0 ≤ g)
    (hτ : τ = t - g) (m0 : 0 < m) (m1 : m ≤ 1) (mx : m ≤ x) (uv : 1 - m ≤ ρ * m) (M2 : (1 + x) * (1 + ρ) ≤ 1 + τ)
    (sum : (1 + z) * (1 + ρ) ≤ (1 - ρ * z) * (1 + τ)) (up : t * ρ * (r + z) ≤ z * (1 + ρ * r) - g * (r + z))
    (hq : q * ((1 + t) * τ) ≤ t) (main : (1 - g) * (1 - ρ * q) < t * ρ * (r + q)) (q0 : 0 ≤ q) : False := by
  have A0 : 0 < r + z := add_pos r0 z0
  have ρ1 : 0 < 1 + ρ := by linarith only [ρ0]
  have σ0 : 0 < 1 - ρ * z := sub_pos.2 ρz
  have tρ : t * ρ ≤ 1 - g := by
    refine le_of_mul_le_mul_right (a := r + z) ?_ A0
    linarith only [up, mul_pos r0 σ0]
  have M2' : (1 + m) * (1 + ρ) ≤ 1 + τ := (mul_le_mul_of_nonneg_right (by linarith only [mx]) ρ1.le).trans M2
  obtain ⟨mτ, gm⟩ := g_le_sq m0 m1 g0 hτ uv M2' tρ
  have τ1 : 1 ≤ τ := by
    have τ0 : 0 < τ := pos_of_mul_pos_right (one_pos.trans_le mτ) m0.le
    have := mul_le_mul_of_nonneg_right m1 τ0.le
    linarith only [mτ, this]
  have τ0 : 0 < τ := one_pos.trans_le τ1
  have t0 : 0 < t := by linarith only [hτ, τ0, g0]
  have g1 : g < 1 := by linarith only [tρ, mul_pos t0 ρ0]
  have x0 : 0 < x := m0.trans_le mx
  have gx : g ≤ x ^ 2 := gm.trans (pow_le_pow_left₀ m0.le mx 2)
  have xτ : x ≤ τ := by linarith only [M2, mul_pos ρ0 x0, ρ0]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * (1 + τ) = 1 := ⟨(1 + τ)⁻¹, inv_mul_cancel₀ (by linarith only [τ0])⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ * ((1 + t) * τ) = 1 := ⟨((1 + t) * τ)⁻¹, inv_mul_cancel₀ (by positivity)⟩
  have γ0 : 0 < γ := pos_of_mul_pos_left (by rw [hγ]; exact one_pos) (by linarith only [τ0])
  have tτ : 0 < (1 + t) * τ := by positivity
  have κ0 : 0 < κ := pos_of_mul_pos_left (by rw [hκ]; exact one_pos) tτ.le
  have sum' : γ * ((1 + z) * (1 + ρ)) ≤ 1 - ρ * z := by
    have h := mul_le_mul_of_nonneg_left sum γ0.le
    linear_combination h + (1 - ρ * z) * hγ
  -- the bound of `q`
  have qγ : q ≤ γ + g * κ * γ := by
    refine le_of_mul_le_mul_right (a := (1 + t) * τ) ?_ tτ
    have e : (γ + g * κ * γ) * ((1 + t) * τ) = t := by
      rw [hτ] at hγ hκ ⊢
      linear_combination g * γ * hκ + t * hγ
    rw [e]; exact hq
  have c0 : 0 ≤ g * κ := mul_nonneg g0 κ0.le
  have cγ : g * κ ≤ γ := by
    refine le_of_mul_le_mul_right (a := (1 + t) * τ * (1 + τ)) ?_ (by positivity)
    have h := mul_le_mul (g1.le.trans τ1) (by linarith only [hτ, g0] : 1 + τ ≤ 1 + t) (by linarith only [τ0]) τ0.le
    linear_combination h + g * (1 + τ) * hκ - (1 + t) * τ * hγ
  obtain ⟨s, hs⟩ : ∃ s, s * (1 + x) = x := ⟨x / (1 + x), div_mul_cancel₀ _ (by linarith only [x0])⟩
  have cs : g * κ ≤ s := by
    refine le_of_mul_le_mul_right (a := (1 + t) * τ * (1 + x)) ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_right gx (by linarith only [x0] : 0 ≤ 1 + x)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul xτ (by linarith only [hτ, g0, xτ] : 1 + x ≤ 1 + t) (by linarith only [x0]) τ0.le) x0.le
    linear_combination h1 + h2 + g * (1 + x) * hκ - (1 + t) * τ * hs
  have s1 : s ≤ 1 - γ * (1 + ρ) := by
    refine le_of_mul_le_mul_right (a := 1 + x) ?_ (by linarith only [x0])
    have h := mul_le_mul_of_nonneg_left M2 γ0.le
    linear_combination h + hs + hγ
  have V := value_at_piercing r0.le r1 z0.le ρ0.le sum'
  have W := correction r0.le r1 z0.le ρ0.le ρz.le sum' c0 cγ cs s1
  have VW := mul_le_mul_of_nonneg_left (W.trans V) (sub_nonneg.2 g1.le)
  have U := mul_lt_mul_of_pos_right main A0
  have U' := mul_le_mul_of_nonneg_right up (add_nonneg r0.le q0)
  -- replace `q` by its bound
  have SA : 0 ≤ z * (1 + ρ * r) - g * (r + z) := le_trans (by positivity) up
  have h1 := mul_le_mul_of_nonneg_left qγ (add_nonneg SA (mul_nonneg (mul_nonneg (sub_nonneg.2 g1.le) ρ0.le) A0.le))
  have h2 : 0 ≤ g * (r * (1 - ρ * z)) * (r + γ) := by positivity
  have h3 : 0 ≤ g * κ * γ * (g * (r * (1 - ρ * z))) := by positivity
  linarith only [VW, U, U', h1, h2, h3]

/-- The hypotheses of `shape_contradiction` without `main` can hold. -/
example : ∃ r z ρ g t τ x m q : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < z ∧ 0 < ρ ∧ ρ * z < 1 ∧ 0 ≤ g ∧ τ = t - g ∧ 0 < m ∧ m ≤ 1 ∧ m ≤ x ∧ 1 - m ≤ ρ * m ∧
    (1 + x) * (1 + ρ) ≤ 1 + τ ∧ (1 + z) * (1 + ρ) ≤ (1 - ρ * z) * (1 + τ) ∧ t * ρ * (r + z) ≤ z * (1 + ρ * r) - g * (r + z) ∧
    q * ((1 + t) * τ) ≤ t ∧ 0 ≤ q :=
  ⟨1 / 2, 1 / 2, 1 / 9, 1 / 10, 21 / 10, 2, 9 / 10, 9 / 10, 1 / 10, by norm_num⟩

/-- The view does not stop at the lower end if `l < H`. -/
theorem not_lower_end {l k H D a b d z β γ : ℝ} (l0 : 0 < l) (k0 : 0 < k) (lH : l < H) (b0 : 0 ≤ b) (a0 : 0 ≤ a) (d0 : 0 ≤ d)
    (hz : z * (1 - β) = β) (β1 : β < 1) (γ0 : 0 ≤ γ) (pierce : γ * l ≤ k * β) (A0 : 0 < 1 - z * a)
    (PV : β * D ≤ 1 - β - γ + (1 - 2 * β - γ) * a + γ * (d - b)) (W : H + l * a + k * b ≤ z * (l * D + H * a - k * d)) : False := by
  have β0 : 0 < 1 - β := sub_pos.2 β1
  have h1 := mul_le_mul_of_nonneg_right W β0.le
  have h2 := mul_le_mul_of_nonneg_left PV l0.le
  have h3 := mul_pos (mul_pos (sub_pos.2 lH) A0) β0
  have h4 := mul_nonneg (mul_nonneg k0.le b0) β0.le
  have h5 := mul_le_mul_of_nonneg_right pierce d0
  have h6 : 0 ≤ l * γ * (1 + a + b) := by positivity
  refine lt_irrefl (0 : ℝ) ?_
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + (l * D + l * a - k * d) * hz

/-- The hypotheses of `not_lower_end` without the last one can hold. -/
example : ∃ l k H D a b d z β γ : ℝ, 0 < l ∧ 0 < k ∧ l < H ∧ 0 ≤ b ∧ 0 ≤ a ∧ 0 ≤ d ∧ z * (1 - β) = β ∧ β < 1 ∧ 0 ≤ γ ∧ γ * l ≤ k * β ∧
    0 < 1 - z * a ∧ β * D ≤ 1 - β - γ + (1 - 2 * β - γ) * a + γ * (d - b) :=
  ⟨1, 1, 2, 1, 1 / 10, 1 / 10, 1 / 10, 1 / 2, 1 / 3, 1 / 4, by norm_num⟩

/-- The view at the height crossing bounds `v D + d`. -/
theorem bound_at_crossing {u v l k H D a b d s : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (l0 : 0 ≤ l) (k0 : 0 ≤ k) (H0 : 0 < H) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (d0 : 0 ≤ d) (D0 : 0 ≤ D) (s0 : 0 < s) (ulv : v * H ≤ u * l) (cross : s * (v * D + u * a + d) ≤ u + v * a - b)
    (W : H + l * a + k * b ≤ s * (l * D + H * a - k * d)) : H * (v * D + d) ≤ u * l * D := by
  have R0 : 0 < H + l * a + k * b := by positivity
  have M0 : 0 ≤ l * D + H * a - k * d := (pos_of_mul_pos_right (R0.trans_le W) s0.le).le
  have p0 : 0 ≤ v * D + u * a + d := by positivity
  have h1 := mul_le_mul_of_nonneg_left W p0
  have h2 := mul_le_mul_of_nonneg_right cross M0
  have h3 : 0 ≤ (l + k * v) * (b * D + a * d) + k * u * (d + a * b) + H * (a * b) := by positivity
  have h4 := mul_nonneg (sub_nonneg.2 ulv) (sq_nonneg a)
  linear_combination h1 + h2 + h3 + h4

/-- The hypotheses of `bound_at_crossing` can hold. -/
example : ∃ u v l k H D a b d s : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ l ∧ 0 ≤ k ∧ 0 < H ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ D ∧ 0 < s ∧ v * H ≤ u * l ∧
    s * (v * D + u * a + d) ≤ u + v * a - b ∧ H + l * a + k * b ≤ s * (l * D + H * a - k * d) :=
  ⟨1, 0, 1, 1, 1 / 2, 2, 0, 0, 0, 1, by norm_num⟩

/-- The rows give an inequality of the shape. -/
theorem shape_of_rows {u v x y l H g t Q q r D E a b d : ℝ} (u0 : 0 < u) (t0 : 0 ≤ t) (g1 : g ≤ 1) (Q0 : 0 ≤ Q) (y0 : 0 ≤ y) (H0 : 0 < H) (D0 : 0 < D)
    (d0 : 0 ≤ d) (hq : q * (1 + t) = t * Q) (hr : r * H = l) (base₁ : x * D ≤ E - u * b + v * d + u * a - y * d)
    (base₂ : (1 + t) * a ≤ Q * (t * D - d)) (N0 : E - u * b + v * d ≤ g * (u + v * a - b) + t * (v * D + u * a + d))
    (le : u + v * a - b ≤ E - u * b + v * d) (bound : H * (v * D + d) ≤ u * l * D) (g0 : 0 ≤ g) :
    (1 - g) * (x - u * q) ≤ t * u * (r + q) := by
  have aq : a ≤ q * D := by
    refine le_of_mul_le_mul_right (a := 1 + t) ?_ (by linarith only [t0])
    linear_combination base₂ - D * hq + mul_nonneg Q0 d0
  have p : v * D + d ≤ u * r * D := by
    refine le_of_mul_le_mul_right (a := H) ?_ H0
    linear_combination bound - u * D * hr
  refine le_of_mul_le_mul_right (a := D) ?_ D0
  have h1 := mul_le_mul_of_nonneg_left aq u0.le
  have h2 : (x - u * q) * D ≤ E - u * b + v * d := by linarith only [h1, base₁, mul_nonneg y0 d0]
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 g1)
  have h4 := mul_le_mul_of_nonneg_left le g0
  have h5 := mul_le_mul_of_nonneg_left (add_le_add p h1) t0
  linarith only [h3, h4, h5, N0]

/-- The hypotheses of `shape_of_rows` can hold. -/
example : ∃ u v x y l H g t Q q r D E a b d : ℝ, 0 < u ∧ 0 ≤ t ∧ g ≤ 1 ∧ 0 ≤ Q ∧ 0 ≤ y ∧ 0 < H ∧ 0 < D ∧ 0 ≤ d ∧ q * (1 + t) = t * Q ∧ r * H = l ∧
    x * D ≤ E - u * b + v * d + u * a - y * d ∧ (1 + t) * a ≤ Q * (t * D - d) ∧
    E - u * b + v * d ≤ g * (u + v * a - b) + t * (v * D + u * a + d) ∧ u + v * a - b ≤ E - u * b + v * d ∧ H * (v * D + d) ≤ u * l * D ∧ 0 ≤ g :=
  ⟨1, 1 / 2, 1, 0, 1 / 2, 1, 0, 2, 1, 2 / 3, 1 / 2, 1, 1, 0, 0, 0, by norm_num⟩

/-- `x i` is not higher than `x k` above `x j` in the direction to `x (3 + i)`. -/
theorem heights_le {u v E a b d α β C ρ : ℝ} (hρ : ρ * (1 - v) = u) (v0 : 0 ≤ v) (ρ0 : 0 ≤ ρ) (hα : α * (1 + ρ) = ρ) (β0 : 0 ≤ β)
    (hC : C = 1 - α - β) (C0 : 0 < C) (b0 : 0 ≤ b) (d0 : 0 ≤ d) (aρ : a ≤ ρ)
    (PV : 0 ≤ C * E - α - α * b + C * b + β * a - β * d) : u + v * a - b ≤ E - u * b + v * d := by
  have L0 : 0 ≤ β + C * v := by positivity
  refine le_of_mul_le_mul_left (a := C) ?_ C0
  have h1 := mul_nonneg L0 (add_nonneg (sub_nonneg.2 aρ) d0)
  have h2 := mul_nonneg (mul_nonneg L0 ρ0) b0
  have e : α - u * C = (β + C * v) * ρ := by rw [hC]; linear_combination hα + (1 - α - β) * hρ
  linear_combination PV + h1 + h2 - (1 + b) * e

/-- The hypotheses of `heights_le` can hold. -/
example : ∃ u v E a b d α β C ρ : ℝ, ρ * (1 - v) = u ∧ 0 ≤ v ∧ 0 ≤ ρ ∧ α * (1 + ρ) = ρ ∧ 0 ≤ β ∧ C = 1 - α - β ∧ 0 < C ∧ 0 ≤ b ∧ 0 ≤ d ∧ a ≤ ρ ∧
    0 ≤ C * E - α - α * b + C * b + β * a - β * d :=
  ⟨1, 0, 2, 0, 0, 0, 1 / 2, 1 / 4, 1 / 4, 1, by norm_num⟩

end OneWrongSignSumBelowOne

end MinimalityExtra
