module

public import MinimalityExtra.TwoWrongSignsFourthShearCase

/-!
# Two wrong signs for the type of the Septopert: a failed shape test and a second corner

Proof of `LocallyRupertForTwoWrongSignsAFailedShapeTestAndASecondCorner`. The solid is an octahedron with a cap, with the numbers of
`OneOfTwoFacesIsSeenAlongItsChord`. Let `K'` be the normal of the face at `x (3 + k)`. Where the third inequality of `ShapeTestForTwoWrongSigns` fails and
`⟪K', x (3 + k) - x j⟫ ≤ 0`, the second corner at `i k`, `⟪X - Y, X - K⟫ ≤ 0`, alone is impossible.

- `corner_shape`, `scalar_positive`, `no_outline_signs`: the statements on numbers.
- `no_outline_combination`: the vector inequality.
- `no_outline_impossible`: the statement for the solid.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoShears

open TipPiercing Below AcuteBase OneWrongSign

/-! ## The numbers -/

/-- From the face at `x j`: `b (1 - d) < e (1 - a)`. -/
theorem corner_shape {a b c d e f γ δ : ℝ} (c1 : c < 1) (e0 : 0 < e) (df : 0 ≤ d + f - 1) (δ0 : δ ≤ 0)
    (on : γ * e + d + δ * f = 1) (under : γ * b + a + δ * c < 1) (AB : a * e < (b + c - 1) * (d + f - 1)) : b * (1 - d) < e * (1 - a) := by
  by_contra! h
  have key : b * (1 - d) + (-δ) * (b * f - c * e) < e * (1 - a) := by
    have k := mul_lt_mul_of_pos_left under e0
    have e1 : b * (γ * e) = b * (1 - d - δ * f) := by rw [show γ * e = 1 - d - δ * f by linear_combination on]
    linear_combination k - e1
  have bfce : b * f < c * e := by
    by_contra! h'
    have := mul_nonneg (neg_nonneg.2 δ0) (sub_nonneg.2 h')
    linarith only [key, h, this]
  have ce : c * e ≤ e := mul_le_of_le_one_left e0.le c1.le
  have eb : e < b * f := by
    have k := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 c1.le) df
    linear_combination AB + h + k
  linarith only [eb, bfce, ce]

/-- The polynomial inequality behind the bound on `B₀`. -/
theorem scalar_positive {s V : ℝ} (s0 : 0 ≤ s) (s47 : s ≤ 47 / 100) (V0 : 0 < V) (V1 : V < 1) (sV : s * ((1 - V) * (1 + V + 2 * V ^ 2)) ≤ V ^ 2) :
    s * (1 - V) * (1 + V + s * V ^ 2) * (1 - s + s * V) < (1 - 2 * s + s * V - s ^ 2 * V) * (1 + V * (1 - V) * (1 - s + s * V)) := by
  have mono : ∀ t : ℝ, s ≤ t → t ≤ 47 / 100 →
      t * (1 - V) * (1 + V + t * V ^ 2) * (1 - t + t * V) < (1 - 2 * t + t * V - t ^ 2 * V) * (1 + V * (1 - V) * (1 - t + t * V)) →
      s * (1 - V) * (1 + V + s * V ^ 2) * (1 - s + s * V) < (1 - 2 * s + s * V - s ^ 2 * V) * (1 + V * (1 - V) * (1 - s + s * V)) := by
    intro t st t47 P
    have t0 : 0 ≤ t := s0.trans st
    have u : 0 ≤ 1 - V := (sub_pos.2 V1).le
    have f1 : 1 - 2 * t + t * V - t ^ 2 * V ≤ 1 - 2 * s + s * V - s ^ 2 * V := by
      have k := mul_nonneg (sub_nonneg.2 st) (show 0 ≤ 2 - V + (s + t) * V by nlinarith only [V1, V0, s0, t0])
      linear_combination k
    have f1pos : 0 ≤ 1 - 2 * t + t * V - t ^ 2 * V := by
      have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 t47 2) V0.le
      nlinarith only [k, t47, V0, mul_le_mul_of_nonneg_right t47 (sub_pos.2 V1).le]
    have f2 : 1 + V * (1 - V) * (1 - t + t * V) ≤ 1 + V * (1 - V) * (1 - s + s * V) := by
      have k := mul_nonneg (mul_nonneg (mul_nonneg V0.le u) u) (sub_nonneg.2 st)
      linear_combination k
    have f2pos : 0 ≤ 1 + V * (1 - V) * (1 - t + t * V) := by
      have : 0 ≤ 1 - t + t * V := by nlinarith only [t47, t0, V0]
      have := mul_nonneg (mul_nonneg V0.le u) this
      linarith only [this]
    have g1 : s * (1 - s + s * V) ≤ t * (1 - t + t * V) := by
      have k := mul_nonneg (sub_nonneg.2 st) (show 0 ≤ 1 - (1 - V) * (s + t) by nlinarith only [V0, V1, s0, t0, st, t47])
      linear_combination k
    have g2 : 1 + V + s * V ^ 2 ≤ 1 + V + t * V ^ 2 := by
      have := mul_le_mul_of_nonneg_right st (sq_nonneg V)
      linarith only [this]
    have g0 : 0 ≤ s * (1 - s + s * V) := mul_nonneg s0 (by nlinarith only [s0, st, t47, V0])
    have g20 : 0 ≤ 1 + V + s * V ^ 2 := by
      have := mul_nonneg s0 (sq_nonneg V)
      linarith only [this, V0]
    have G := mul_le_mul_of_nonneg_left (mul_le_mul g1 g2 g20 (g0.trans g1)) u
    have F := mul_le_mul f1 f2 f2pos (f1pos.trans f1)
    calc s * (1 - V) * (1 + V + s * V ^ 2) * (1 - s + s * V) = (1 - V) * (s * (1 - s + s * V) * (1 + V + s * V ^ 2)) := by ring
      _ ≤ (1 - V) * (t * (1 - t + t * V) * (1 + V + t * V ^ 2)) := G
      _ = t * (1 - V) * (1 + V + t * V ^ 2) * (1 - t + t * V) := by ring
      _ < _ := P
      _ ≤ _ := F
  rcases le_or_gt V (16 / 25) with hV | hV
  · obtain ⟨D, hD⟩ : ∃ D, D = (1 - V) * (1 + V + 2 * V ^ 2) := ⟨_, rfl⟩
    have D0 : 0 < D := hD ▸ mul_pos (sub_pos.2 V1) (by positivity)
    obtain ⟨t, ht⟩ : ∃ t, t = V ^ 2 / D := ⟨_, rfl⟩
    refine mono t ?_ ?_ ?_
    · rw [ht, le_div_iff₀ D0, hD]; exact sV
    · rw [ht, div_le_iff₀ D0, hD]
      nlinarith only [V0, hV, mul_nonneg V0.le (sub_nonneg.2 hV), pow_le_pow_left₀ V0.le hV 3]
    · have N : 0 < 1 + V - V ^ 2 - 5 * V ^ 3 - 5 * V ^ 4 + 3 * V ^ 5 + 8 * V ^ 6 + 6 * V ^ 7 - 4 * V ^ 8 - 5 * V ^ 9 - V ^ 10 + 2 * V ^ 11 := by
        obtain ⟨u, hu⟩ : ∃ u, u = V := ⟨_, rfl⟩
        obtain ⟨w, hw⟩ : ∃ w, w = 16 / 25 - V := ⟨_, rfl⟩
        have u0 : 0 < u := hu ▸ V0
        have w0 : 0 ≤ w := hw ▸ sub_nonneg.2 hV
        have e : 1 + V - V ^ 2 - 5 * V ^ 3 - 5 * V ^ 4 + 3 * V ^ 5 + 8 * V ^ 6 + 6 * V ^ 7 - 4 * V ^ 8 - 5 * V ^ 9 - V ^ 10 + 2 * V ^ 11
            = (2384185791015625/17592186044416 : ℝ) * (u ^ 0 * w ^ 11) + (27751922607421875/17592186044416 : ℝ) * (u ^ 1 * w ^ 10)
              + (145412445068359375/17592186044416 : ℝ) * (u ^ 2 * w ^ 9) + (450141143798828125/17592186044416 : ℝ) * (u ^ 3 * w ^ 8)
              + (453865264892578125/8796093022208 : ℝ) * (u ^ 4 * w ^ 7) + (619582577880859375/8796093022208 : ℝ) * (u ^ 5 * w ^ 6)
              + (575943582412109375/8796093022208 : ℝ) * (u ^ 6 * w ^ 5) + (357060875973828125/8796093022208 : ℝ) * (u ^ 7 * w ^ 4)
              + (280180221211578125/17592186044416 : ℝ) * (u ^ 8 * w ^ 3) + (62520538154309375/17592186044416 : ℝ) * (u ^ 9 * w ^ 2)
              + (6111661775377475/17592186044416 : ℝ) * (u ^ 10 * w ^ 1) + (40880557860057/17592186044416 : ℝ) * (u ^ 11 * w ^ 0) := by
          rw [hu, hw]; ring
        rw [e]
        positivity
      have id : (1 - 2 * t + t * V - t ^ 2 * V) * (1 + V * (1 - V) * (1 - t + t * V)) - t * (1 - V) * (1 + V + t * V ^ 2) * (1 - t + t * V)
          = (1 + V - V ^ 2 - 5 * V ^ 3 - 5 * V ^ 4 + 3 * V ^ 5 + 8 * V ^ 6 + 6 * V ^ 7 - 4 * V ^ 8 - 5 * V ^ 9 - V ^ 10 + 2 * V ^ 11) * (1 - V) ^ 0 / D ^ 3 * (D ^ 3 /
            (1 + V - V ^ 2 - 5 * V ^ 3 - 5 * V ^ 4 + 3 * V ^ 5 + 8 * V ^ 6 + 6 * V ^ 7 - 4 * V ^ 8 - 5 * V ^ 9 - V ^ 10 + 2 * V ^ 11))
            * ((1 - 2 * t + t * V - t ^ 2 * V) * (1 + V * (1 - V) * (1 - t + t * V)) - t * (1 - V) * (1 + V + t * V ^ 2) * (1 - t + t * V)) := by
        have := N.ne'
        have := D0.ne'
        rw [pow_zero, mul_one, div_mul_div_cancel₀, div_self, one_mul] <;> positivity
      clear id
      have E : (1 - 2 * t + t * V - t ^ 2 * V) * (1 + V * (1 - V) * (1 - t + t * V)) - t * (1 - V) * (1 + V + t * V ^ 2) * (1 - t + t * V)
          = (1 + V - V ^ 2 - 5 * V ^ 3 - 5 * V ^ 4 + 3 * V ^ 5 + 8 * V ^ 6 + 6 * V ^ 7 - 4 * V ^ 8 - 5 * V ^ 9 - V ^ 10 + 2 * V ^ 11) / D ^ 3 := by
        rw [eq_div_iff (pow_ne_zero 3 D0.ne'), ht]
        have := D0.ne'
        field_simp
        rw [hD]; ring
      have := div_pos N (pow_pos D0 3)
      linarith only [E, this]
  · refine mono (47 / 100) s47 le_rfl ?_
    obtain ⟨u, hu⟩ : ∃ u, u = V - 16 / 25 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - V := ⟨_, rfl⟩
    have u0 : 0 < u := hu ▸ sub_pos.2 hV
    have w0 : 0 < w := hw ▸ sub_pos.2 V1
    have e : (1 - 2 * (47 / 100) + 47 / 100 * V - (47 / 100) ^ 2 * V) * (1 + V * (1 - V) * (1 - 47 / 100 + 47 / 100 * V))
        - 47 / 100 * (1 - V) * (1 + V + 47 / 100 * V ^ 2) * (1 - 47 / 100 + 47 / 100 * V)
        = (373694389/1640250000 : ℝ) * (u ^ 0 * w ^ 4) + (230871727/16402500 : ℝ) * (u ^ 1 * w ^ 3) + (79514521/1749600 : ℝ) * (u ^ 2 * w ^ 2)
          + (5250475/104976 : ℝ) * (u ^ 3 * w ^ 1) + (1931875/104976 : ℝ) * (u ^ 4 * w ^ 0) := by
      rw [hu, hw]; ring
    rw [← sub_pos, e]
    positivity

/-- **The signs of the six coefficients.** `(a, b, c)`, `(d, e, f)`, `(g, h, l)` are the rows, `α, β` the products of the face at `x j` with the edges to `x i`, `x k`,
`γ, δ` those of the face at `x i` with the edges to `x j`, `x k`, and `m, n` those of the face at `x k` with the edges to `x i`, `x j`. -/
theorem no_outline_signs {a b c d e f g h l α β γ δ m n : ℝ} (a0 : 0 < a) (b0 : 0 < b) (b1 : b < 1) (c0 : 0 < c) (c1 : c < 1) (d0 : 0 < d) (d1 : d < 1)
    (e0 : 0 < e) (f1 : f < 1) (h1 : h < 1) (g1 : g < 1) (l0 : 0 < l) (R0 : 0 < a + b + c - 1) (S0 : 0 < d + e + f - 1)
    (T0 : 0 < g + h + l - 1) (sum : a / (a + b + c - 1) + e / (d + e + f - 1) + l / (g + h + l - 1) ≤ 1)
    (α1 : α < 1) (β0 : β ≤ 0) (Xj : α * a + b + β * c = 1) (Yj : α * d + e + β * f < 1) (δ0 : δ ≤ 0) (Yi : γ * e + d + δ * f = 1)
    (Xi : γ * b + a + δ * c < 1) (m0 : 0 ≤ m) (m1 : m < 1) (n0 : 0 ≤ n) (n1 : n < 1) (Xk : m * a + c + n * b = 1) (Yk : n * e + f + m * d = 1)
    (M1 : e ≤ (d + f - 1) * -β) (M1a : 1 ≤ a + c) (M1e : 1 ≤ e + f) (out : m * g + n * h + l - n ≤ 0)
    (test : (1 - g) + h * ((a + c - 1) / b) + (h * ((1 - a) / b) - (1 - g)) * ((d + f - 1) / e - (a + c - 1) / b) / ((1 - a) / b + d / e) < l) :
    ∀ j k1 k G' δ' B Z : ℝ, j = (b - e) / (d - a) → k1 = (c - f) / (d - a) → k = l / (g + h - 1) → G' = (e + f - 1) / d →
      δ' = (a + b + c - 1) * (l / (g + h + l - 1)) → B = (1 - c) + δ' → Z = max 0 (max (a * j - a - B) ((a * k1 + B) / k)) →
      0 < d - a ∧ 0 < j ∧ k1 < 0 ∧ 0 < k ∧ 0 ≤ G' ∧ 0 < δ' ∧ 0 ≤ b * j - (b - (1 - c) - δ') - Z * G' := by
  intro j k1 k G' δ' B Z hj hk1 hk hG' hδ hB hZ
  have A0 : 0 < a / (a + b + c - 1) := div_pos a0 R0
  have B0' : 0 < e / (d + e + f - 1) := div_pos e0 S0
  have C0 : 0 < l / (g + h + l - 1) := div_pos l0 T0
  have T1 : 0 < g + h - 1 := by
    have : l / (g + h + l - 1) < 1 := by linarith only [sum, A0, B0']
    rw [div_lt_one T0] at this
    linarith only [this]
  have AB : a * e < (b + c - 1) * (d + f - 1) := by
    have h : a / (a + b + c - 1) + e / (d + e + f - 1) < 1 := by linarith only [sum, C0]
    rw [div_add_div _ _ R0.ne' S0.ne', div_lt_one (mul_pos R0 S0)] at h
    linear_combination h
  have df : 0 < d + f - 1 := by
    have : e / (d + e + f - 1) < 1 := by linarith only [sum, A0, C0]
    rw [div_lt_one S0] at this
    linarith only [this]
  have bc : 0 < b + c - 1 := by
    have : a / (a + b + c - 1) < 1 := by linarith only [sum, B0', C0]
    rw [div_lt_one R0] at this
    linarith only [this]
  have ci := corner_shape c1 e0 df.le δ0 Yi Xi AB
  have cj : d * (1 - b) < a * (1 - e) :=
    corner_shape (a := e) (b := d) (c := f) (d := b) (e := a) (f := c) (γ := α) (δ := β) f1 a0 bc.le β0 Xj (by linear_combination Yj)
      (by linear_combination AB)
  have a1 : a < 1 := by
    by_contra! h
    have k1' := mul_pos b0 (sub_pos.2 d1)
    have k2 := mul_nonpos_of_nonneg_of_nonpos e0.le (sub_nonpos.2 h)
    linarith only [ci, k1', k2]
  have E0 : 0 < 1 - m := sub_pos.2 m1
  obtain ⟨V, hV⟩ : ∃ V, V = (1 - n) / (1 - m) := ⟨_, rfl⟩
  have eV : V * (1 - m) = 1 - n := by rw [hV, div_mul_cancel₀ _ E0.ne']
  have mn : m < n := by
    have k1' := mul_nonneg n0 (show 0 ≤ g + h - 1 from T1.le)
    have : m * g < n * g := by linear_combination out + l0 + k1'
    exact lt_of_mul_lt_mul_right this (by linarith only [T1, h1])
  have V0 : 0 < V := hV ▸ div_pos (sub_pos.2 n1) E0
  have V1 : V < 1 := by rw [hV, div_lt_one E0]; linarith only [mn]
  obtain ⟨s, hs⟩ : ∃ s, s = e / d := ⟨_, rfl⟩
  have es : e = s * d := by rw [hs, div_mul_cancel₀ _ d0.ne']
  have s0 : 0 < s := hs ▸ div_pos e0 d0
  have ec : c = 1 - m * a - n * b := by linear_combination Xk
  have ef : f = 1 - n * e - m * d := by linear_combination Yk
  have en : n = 1 - V * (1 - m) := by linear_combination eV
  have i16 : s * (a + (1 - a) * V) < a + b - 1 := by
    have cM : -β * c < a + b - 1 := by
      have := mul_lt_mul_of_pos_right α1 a0
      linear_combination this - Xj
    have h : e * c < (a + b - 1) * (d + f - 1) := by
      have k1' := mul_le_mul_of_nonneg_right M1 c0.le
      have k2 := mul_lt_mul_of_pos_left cM df
      linear_combination k1' + k2
    have id : (a + b - 1) * (d + f - 1) - e * c = (1 - m) * d * ((a + b - 1) - s * (a + (1 - a) * V)) := by
      rw [ef, ec, es, en]; ring
    exact sub_pos.1 (pos_of_mul_pos_right (id ▸ sub_pos.2 h) (mul_pos E0 d0).le)
  have s1 : s < 1 := by
    have k1' := mul_nonneg s0.le (mul_nonneg (sub_pos.2 a1).le V0.le)
    have : s * a < 1 * a := by linear_combination i16 + k1' + b1
    exact lt_of_mul_lt_mul_right this a0.le
  have bV : b ≤ a + V * b := by
    have h : (1 - m) * b ≤ (1 - m) * (a + V * b) := by
      have e1 : (1 - m) * (a + V * b) - (1 - m) * b = (a + c - 1) + m * b := by rw [ec, en]; ring
      have := mul_nonneg m0 b0.le
      linarith only [e1, this, M1a]
    exact le_of_mul_le_mul_left h E0
  obtain ⟨H, hH⟩ : ∃ H, H = b + s * (1 - a) := ⟨_, rfl⟩
  have H0 : 0 < H := hH ▸ add_pos b0 (mul_pos s0 (sub_pos.2 a1))
  have k0 : 0 < k := hk ▸ div_pos l0 T1
  have ek : k * (g + h - 1) = l := by rw [hk, div_mul_cancel₀ _ T1.ne']
  obtain ⟨z, hz⟩ : ∃ z, z = (k + n) / (1 - m) := ⟨_, rfl⟩
  have ezE : z * (1 - m) = k + n := by rw [hz, div_mul_cancel₀ _ E0.ne']
  have i13 : 1 < z * H := by
    obtain ⟨z0, hz0⟩ : ∃ z0, z0 = (1 - a) / b := ⟨_, rfl⟩
    have ea : a = 1 - z0 * b := by rw [hz0, div_mul_cancel₀ _ b0.ne']; ring
    rw [← hz0] at test
    have z00 : 0 < z0 := hz0 ▸ div_pos (sub_pos.2 a1) b0
    have z01 : z0 ≤ 1 := by
      rw [hz0, div_le_one b0]
      have := mul_pos s0 (add_pos_of_pos_of_nonneg a0 (mul_nonneg (sub_pos.2 a1).le V0.le))
      linarith only [i16, this]
    have W0 : 0 < z0 + d / e := add_pos z00 (div_pos d0 e0)
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 = (c / b + (1 - f) / e) / (z0 + d / e) := ⟨_, rfl⟩
    have x00 : 0 ≤ x0 := hx0 ▸ div_nonneg (add_nonneg (div_pos c0 b0).le (div_nonneg (sub_pos.2 f1).le e0.le)) W0.le
    have rhs : (1 - g) + h * ((a + c - 1) / b) + (h * z0 - (1 - g)) * ((d + f - 1) / e - (a + c - 1) / b) / (z0 + d / e)
        = (g + h - 1) * (c / b - z0 * x0) + (1 - g) * (c / b + (1 - z0) * x0) := by
      have B1 : (d + f - 1) / e - (a + c - 1) / b = (z0 + d / e) - (c / b + (1 - f) / e) := by
        rw [ea]; field_simp; ring
      have G1 : (a + c - 1) / b = c / b - z0 := by rw [ea]; field_simp; ring
      have X1 : c / b + (1 - f) / e = x0 * (z0 + d / e) := by rw [hx0, div_mul_cancel₀ _ W0.ne']
      rw [B1, X1, G1, mul_div_assoc, show (z0 + d / e - x0 * (z0 + d / e)) / (z0 + d / e) = 1 - x0 by
        rw [div_eq_iff W0.ne']; ring]
      ring
    have kk : c / b - z0 * x0 < k := by
      have pos : 0 ≤ (1 - g) * (c / b + (1 - z0) * x0) :=
        mul_nonneg (sub_pos.2 g1).le (add_nonneg (div_pos c0 b0).le (mul_nonneg (sub_nonneg.2 z01) x00))
      rw [rhs, ← ek] at test
      refine lt_of_mul_lt_mul_left ?_ T1.le
      linear_combination test + pos
    have id : c / b - z0 * x0 = (1 - m) / H - n := by
      have D0 : 0 < z0 * e + d := add_pos (mul_pos z00 e0) d0
      have ex : x0 = (s * c + b * m + b * n * s) / H := by
        have ea' : z0 = (1 - a) / b := hz0
        have eH : b * (z0 * e + d) = d * H := by rw [hH, es, ea]; ring
        have num : b * (c * e + b * (1 - f)) = b * d * (s * c + b * m + b * n * s) := by rw [ef, es]; ring
        have e2 : x0 = (c * e + b * (1 - f)) / (b * (z0 * e + d)) := by
          rw [hx0]
          have := D0.ne'
          field_simp
        rw [e2, eH, div_eq_div_iff (mul_pos d0 H0).ne' H0.ne']
        have : c * e + b * (1 - f) = d * (s * c + b * m + b * n * s) := by rw [ef, es]; ring
        rw [this]; ring
      have ez0 : z0 * b = 1 - a := by rw [ea]; ring
      have key : c * H - (1 - a) * (s * c + b * m + b * n * s) = b * ((1 - m) - n * H) := by
        rw [hH, ec]; ring
      rw [ex]
      have := H0.ne'
      have := b0.ne'
      field_simp
      linear_combination key - (s * c + b * m + b * n * s) * ez0
    rw [id, sub_lt_iff_lt_add, div_lt_iff₀ H0, ← ezE] at kk
    exact lt_of_mul_lt_mul_left (by linear_combination kk) E0.le
  have z0' : 0 < z := pos_of_mul_pos_left (one_pos.trans i13) H0.le
  have HsV : H ≤ 1 + s * V := by
    rcases le_or_gt (1 - a) V with t | t
    · have := mul_le_mul_of_nonneg_left t s0.le
      linarith only [this, hH, b1]
    · have := mul_le_of_le_one_left (sub_pos.2 t).le s1.le
      have vb : V * b ≤ V := mul_le_of_le_one_right V0.le b1.le
      have : b ≤ a + V := by linarith only [bV, vb]
      nlinarith only [this, hH, s1, t, s0]
  have sV0 : 0 ≤ s * V := (mul_pos s0 V0).le
  have zsV : 1 < z * (1 + s * V) := i13.trans_le (mul_le_mul_of_nonneg_left HsV z0'.le)
  have zV : 0 < z + V := add_pos z0' V0
  have eR : a + b + c - 1 = (1 - m) * (a + b * V) := by rw [ec, en]; ring
  have eS : d + e + f - 1 = (1 - m) * (d * (1 + s * V)) := by rw [ef, es, en]; ring
  have eC : l / (g + h + l - 1) = k / (1 + k) := by
    rw [div_eq_div_iff T0.ne' (by positivity)]
    linear_combination -ek
  have ek1 : 1 + k = (1 - m) * (z + V) := by linear_combination -ezE - eV
  have abV : 0 < a + b * V := add_pos a0 (mul_pos b0 V0)
  have sV1 : 0 < 1 + s * V := add_pos_of_pos_of_nonneg one_pos sV0
  have i14 : a / (a + b * V) + s / (1 + s * V) ≤ 1 / (z + V) := by
    have e1 : a / (a + b + c - 1) = a / (a + b * V) / (1 - m) := by rw [eR, div_div, mul_comm (1 - m)]
    have e2 : e / (d + e + f - 1) = s / (1 + s * V) / (1 - m) := by
      rw [eS, es]
      have := d0.ne'
      have := E0.ne'
      have := sV1.ne'
      field_simp
    have e3 : l / (g + h + l - 1) = 1 - 1 / (z + V) / (1 - m) := by
      rw [eC, div_div, mul_comm (z + V), ← ek1]
      have : 1 + k ≠ 0 := by positivity
      field_simp
      ring
    rw [e1, e2, e3] at sum
    have : (a / (a + b * V) + s / (1 + s * V)) / (1 - m) ≤ 1 / (z + V) / (1 - m) := by
      rw [add_div]; linarith only [sum]
    exact (div_le_div_iff_of_pos_right E0).1 this
  have main : a * (1 + H * V) * (1 + s * V) < (a + b * V) * (b - a * s) := by
    have HV : 0 < 1 + H * V := add_pos one_pos (mul_pos H0 V0)
    have lt1 : 1 / (z + V) < H / (1 + H * V) := by
      rw [div_lt_div_iff₀ zV HV]
      linear_combination i13
    have h : a / (a + b * V) < H / (1 + H * V) - s / (1 + s * V) := by linarith only [i14, lt1]
    have e1 : H / (1 + H * V) - s / (1 + s * V) = (b - a * s) / ((1 + H * V) * (1 + s * V)) := by
      rw [div_sub_div _ _ HV.ne' sV1.ne', hH]
      congr 1
      ring
    rw [e1, div_lt_div_iff₀ abV (mul_pos HV sV1)] at h
    linear_combination h
  obtain ⟨t, ht⟩ : ∃ t, t = a / b := ⟨_, rfl⟩
  have eat : a = t * b := by rw [ht, div_mul_cancel₀ _ b0.ne']
  have t0 : 0 < t := ht ▸ div_pos a0 b0
  have at' : a ≤ t := eat.le.trans (mul_le_of_le_one_right t0.le b1.le)
  have tV : 1 - V ≤ t := by
    have : (1 - V) * b ≤ t * b := by linear_combination bV + eat
    exact le_of_mul_le_mul_right this b0
  have i18 : t * V * (1 + s * (3 - a + V)) + s * t ^ 2 < V := by
    have Hb : b ≤ H := by
      have := mul_nonneg s0.le (sub_pos.2 a1).le
      linarith only [this, hH]
    have : b ^ 2 * (t * V * (1 + s * (3 - a + V)) + s * t ^ 2) < b ^ 2 * V := by
      have k1' : 0 ≤ a * V * (H - b * (1 + s * (1 - a))) := by
        refine mul_nonneg (mul_nonneg a0.le V0.le) ?_
        have := mul_nonneg (mul_nonneg s0.le (sub_pos.2 a1).le) (sub_pos.2 b1).le
        linear_combination this - hH
      have k2 := mul_nonneg a0.le (sub_pos.2 b1).le
      have k3 := mul_nonneg (mul_nonneg (mul_nonneg a0.le s0.le) V0.le) (sub_pos.2 b1).le
      have k4 := mul_nonneg (mul_nonneg (mul_nonneg a0.le s0.le) (sq_nonneg V)) (sub_nonneg.2 Hb)
      have id : b ^ 2 * (t * V * (1 + s * (3 - a + V)) + s * t ^ 2)
          = a * b * V * (1 + s * (3 - a + V)) + s * a ^ 2 := by rw [eat]; ring
      rw [id]
      rw [hH] at k1' k4 main
      linear_combination main + k1' + k2 + k3 + k4
    exact lt_of_mul_lt_mul_left this (sq_nonneg b)
  have srmax : s * ((1 - V) * (1 + V + 2 * V ^ 2)) ≤ V ^ 2 := by
    have i18' : t * V * (1 + s * (3 - t + V)) + s * t ^ 2 < V := by
      have := mul_le_mul_of_nonneg_left (show 3 - t + V ≤ 3 - a + V by linarith only [at']) s0.le
      have := mul_le_mul_of_nonneg_left (show 1 + s * (3 - t + V) ≤ 1 + s * (3 - a + V) by linarith only [this]) (mul_pos t0 V0).le
      linarith only [this, i18]
    have mono : (1 - V) * V * (1 + s * (3 - (1 - V) + V)) + s * (1 - V) ^ 2 ≤ t * V * (1 + s * (3 - t + V)) + s * t ^ 2 := by
      have k := mul_nonneg (sub_nonneg.2 tV)
        (show 0 ≤ V * (1 + s * (3 + V)) + s * (t + (1 - V)) * (1 - V) by
          have : 0 ≤ t + (1 - V) := by linarith only [t0, V1]
          have := mul_nonneg (mul_nonneg s0.le this) (sub_pos.2 V1).le
          have : 0 ≤ V * (1 + s * (3 + V)) := by positivity
          linarith)
      linear_combination k
    have e1 : (1 - V) * V * (1 + s * (3 - (1 - V) + V)) + s * (1 - V) ^ 2 = V * (1 - V) + s * ((1 - V) * (1 + V + 2 * V ^ 2)) := by ring
    have h := e1 ▸ (mono.trans_lt i18').le
    linear_combination h
  have s47 : s ≤ 47 / 100 := by
    by_contra! h47
    have br : 19 / 5 ≤ 3 - a + V + t / V := by
      have h : (1 - V) ^ 2 / V ≤ t * (1 - V) / V := by
        apply div_le_div_of_nonneg_right _ V0.le
        have := mul_le_mul_of_nonneg_right tV (sub_pos.2 V1).le
        linear_combination this
      have h2 : 4 / 5 ≤ (1 - V) ^ 2 / V + V := by
        rw [div_add' _ _ _ V0.ne', le_div_iff₀ V0]
        nlinarith only [sq_nonneg (V - 7 / 10), V0]
      have e1 : t / V = t * (1 - V) / V + t := by field_simp; ring
      linarith only [h, h2, e1, at']
    have t9 : t < 9 / 25 := by
      have h1' : t * V * (1 + s * (3 - a + V + t / V)) < V := by
        have e1 : t * V * (1 + s * (3 - a + V + t / V)) = t * V * (1 + s * (3 - a + V)) + s * t ^ 2 := by
          field_simp
          ring
        linarith only [e1, i18]
      have h2 : t * V * (1 + 47 / 100 * (19 / 5)) ≤ t * V * (1 + s * (3 - a + V + t / V)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos t0 V0).le
        have := mul_le_mul h47.le br (by norm_num) s0.le
        linarith only [this]
      have h3 : t * (1 + 47 / 100 * (19 / 5)) < 1 := by
        refine lt_of_mul_lt_mul_right ?_ V0.le
        linear_combination h1' + h2
      linarith only [h3]
    have V16 : 16 / 25 ≤ V := by linarith only [t9, tV]
    have h1' : 47 / 100 * (a + (1 - a) * (16 / 25)) ≤ s * (a + (1 - a) * V) := by
      have k := mul_le_mul_of_nonneg_left V16 (sub_pos.2 a1).le
      refine mul_le_mul h47.le (by linarith only [k]) ?_ s0.le
      have := sub_pos.2 a1
      positivity
    linarith only [h1', i16, b1, t9, at']
  have P := scalar_positive s0.le s47 V0 V1 srmax
  have G'0 : 0 ≤ G' := hG' ▸ div_nonneg (by linarith only [M1e]) d0.le
  have eG' : G' = (1 - m) * (1 + s * V) - 1 := by
    rw [hG', div_eq_iff d0.ne', ef, es, en]; ring
  have δ'0 : 0 < δ' := hδ ▸ mul_pos R0 C0
  have B0 : 0 < B := by rw [hB]; linarith only [δ'0, c1]
  have eB : B = a + b - (a + b * V) / (z + V) := by
    rw [hB, hδ, eC, ek1, eR, ec, en]
    have := E0.ne'
    have := zV.ne'
    have : k = (1 - m) * (z + V) - 1 := by linear_combination ek1
    rw [this]
    field_simp
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 - s + s * V := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; linarith only [s1, sV0]
  have i22 : G' * Q ≤ s * (1 + s * V) * k := by
    have z1 : V * Q ≤ (z + V - 1) * (1 + s * V) := by
      have e1 : (z + V - 1) * (1 + s * V) - V * Q = z * (1 + s * V) - 1 := by rw [hQ]; ring
      linarith only [e1, zsV]
    have zz : 0 ≤ z + V - 1 - s * V := by
      have h : (1 - V + s * V) * (1 + s * V) ≤ 1 := by
        have k := mul_nonneg V0.le (show 0 ≤ (1 - s) * (1 + s * V) - s by nlinarith only [s47, s0, V0, V1, sV0])
        linear_combination k
      have := lt_of_mul_lt_mul_right (h.trans_lt zsV) sV1.le
      linarith only [this]
    have k1' := mul_nonneg zz (show 0 ≤ 1 - (1 - m) by linarith only [m0])
    have st1 : G' * (z + V - 1) ≤ s * V * k := by
      have e1 : s * V * k - G' * (z + V - 1) = (z + V - 1 - s * V) * (1 - (1 - m)) := by
        rw [eG', show k = (1 - m) * (z + V) - 1 by linear_combination ek1]; ring
      linarith only [e1, k1']
    have h : V * (G' * Q) ≤ V * (s * (1 + s * V) * k) := by
      have a1' := mul_le_mul_of_nonneg_left z1 G'0
      have a2 := mul_le_mul_of_nonneg_right st1 sV1.le
      linear_combination a1' + a2
    exact le_of_mul_le_mul_left h V0
  obtain ⟨D2, hD2⟩ : ∃ D, D = 1 + V + s * V ^ 2 := ⟨_, rfl⟩
  have D20 : 0 < D2 := by rw [hD2]; positivity
  have iB : b * (1 + V * (1 - V) * Q) < B * D2 := by
    have h1' : D2 < (z + V) * (1 + s * V) := by
      have e1 : (z + V) * (1 + s * V) - D2 = z * (1 + s * V) - 1 := by rw [hD2]; ring
      linarith only [e1, zsV]
    have h2 : (a + b * V) / (z + V) * D2 < (a + b * V) * (1 + s * V) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ zV]
      have := mul_lt_mul_of_pos_left h1' abV
      linear_combination this
    have e1 : (a + b) * D2 - (a + b * V) * (1 + s * V) = b + a * V * Q := by rw [hD2, hQ]; ring
    have k := mul_le_mul_of_nonneg_left (show (1 - V) * b ≤ a by linear_combination bV) (mul_pos V0 Q0).le
    rw [eB, sub_mul]
    linear_combination h2 - e1 + k
  have f1pos : 0 < 1 - 2 * s + s * V - s ^ 2 * V := by
    have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0.le s47 2) V0.le
    nlinarith only [k, s47, V0, mul_le_mul_of_nonneg_right s47 (sub_pos.2 V1).le]
  have i21 : b * s * (1 - V) < (1 - G' / k) * B := by
    have h1' : (1 - 2 * s + s * V - s ^ 2 * V) / Q ≤ 1 - G' / k := by
      have : G' / k ≤ s * (1 + s * V) / Q := by
        rw [div_le_div_iff₀ k0 Q0]; exact i22
      have e1 : (1 - 2 * s + s * V - s ^ 2 * V) / Q = 1 - s * (1 + s * V) / Q := by
        rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq Q0.ne', hQ]; ring
      linarith only [this, e1]
    have h2 : b * s * (1 - V) < (1 - 2 * s + s * V - s ^ 2 * V) / Q * B := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ Q0]
      refine lt_of_mul_lt_mul_right ?_ D20.le
      have k1' := mul_lt_mul_of_pos_left iB f1pos
      have k2 := mul_lt_mul_of_pos_left P b0
      rw [← hQ, ← hD2] at k2
      linear_combination k1' + k2
    exact h2.trans_le (mul_le_mul_of_nonneg_right h1' B0.le)
  -- the shape
  have x0 : 0 < d - a ∧ 0 < b - e := by
    have h1' : (1 - b) * (d - a) < a * (b - e) := by linear_combination cj
    have h2 : (1 - d) * (b - e) < e * (d - a) := by linear_combination ci
    have ab1 : 1 - b < a := by
      have := mul_pos s0 (add_pos_of_pos_of_nonneg a0 (mul_nonneg (sub_pos.2 a1).le V0.le))
      linarith only [i16, this]
    have ed : e < d := by rw [es]; exact mul_lt_of_lt_one_left d0 s1
    have ed1 : 1 - d ≤ e := by
      by_contra! h
      have k1' := mul_lt_mul_of_pos_left h b0
      have k2 : e * (1 - a) ≤ e * b := mul_le_mul_of_nonneg_left (by linarith only [ab1]) e0.le
      nlinarith only [ci, h, b0, k2, d1, ab1, a1]
    have prod : (1 - b) * (1 - d) < a * e := by
      have k1' := mul_lt_mul_of_pos_right ab1 e0
      have k2 := mul_le_mul_of_nonneg_left ed1 (sub_pos.2 b1).le
      linarith only [k1', k2]
    have y0 : 0 < b - e := by
      have k1' := mul_lt_mul_of_pos_left h1' e0
      have k2 := mul_lt_mul_of_pos_left h2 (sub_pos.2 b1)
      have : 0 < (a * e - (1 - b) * (1 - d)) * (b - e) := by linear_combination k1' + k2
      exact pos_of_mul_pos_right this (sub_pos.2 prod).le
    refine ⟨?_, y0⟩
    have := (mul_pos (sub_pos.2 d1) y0).trans h2
    exact pos_of_mul_pos_right this e0.le
  obtain ⟨x0, y0⟩ := x0
  have j0 : 0 < j := hj ▸ div_pos y0 x0
  have ej : j * (d - a) = b - e := by rw [hj, div_mul_cancel₀ _ x0.ne']
  have i19 : 1 - s * (1 - V) < j := by
    have h1' : (b - s) / (1 - a) ≤ j := by
      rw [hj, div_le_div_iff₀ (sub_pos.2 a1) x0, es]
      have bas : 0 ≤ b - a * s := by
        have := mul_nonneg s0.le (mul_nonneg (sub_pos.2 a1).le V0.le)
        linarith only [i16, this, a1]
      have := mul_nonneg (sub_pos.2 d1).le bas
      linear_combination this
    have h2 : 1 - s * (1 - V) < (b - s) / (1 - a) := by
      rw [lt_div_iff₀ (sub_pos.2 a1)]
      linear_combination i16
    exact h2.trans_le h1'
  have ek1' : k1 = m - n * j := by
    rw [hk1, hj, ec, ef]; have := x0.ne'; field_simp; ring
  have k10 : k1 < 0 := by
    have h1' : n * s < 1 - m := by
      have h : 0 ≤ (1 - m) * (1 + s * V) - 1 := eG' ▸ G'0
      rw [en]
      nlinarith only [h, s1, m1]
    have h2 := mul_le_mul_of_nonneg_left i19.le n0
    have h3 := mul_lt_mul_of_pos_left h1' (sub_pos.2 V1)
    rw [ek1']
    have e1 : m - n = -((1 - m) * (1 - V)) := by rw [en]; ring
    linarith only [h2, h3, e1]
  refine ⟨x0, j0, k10, k0, G'0, δ'0, ?_⟩
  have j19 : -(b * s * (1 - V)) ≤ b * (j - 1) := by
    have := mul_le_mul_of_nonneg_left i19.le b0.le
    linear_combination this
  have eJ : b * j - (b - (1 - c) - δ') = B + b * (j - 1) := by rw [hB]; ring
  have G'B : 0 ≤ G' / k * B := mul_nonneg (div_nonneg G'0 k0.le) B0.le
  have JB : G' / k * B < B + b * (j - 1) := by linear_combination i21 + j19
  have GB : G' * (B / k) = G' / k * B := by ring
  rw [eJ, sub_nonneg, hZ, max_mul_of_nonneg _ _ G'0, max_mul_of_nonneg _ _ G'0, zero_mul]
  refine max_le (G'B.trans JB.le) (max_le ?_ ?_)
  · have aG : a * G' ≤ b := by
      have h : a * (e + f - 1) ≤ b * d := by
        have k1' := mul_le_mul_of_nonneg_right (show b + c - 1 ≤ b by linarith only [c1]) df.le
        have k2 := mul_nonneg a0.le (sub_pos.2 f1).le
        have k3 := mul_nonneg b0.le (sub_pos.2 f1).le
        linear_combination AB + k1' + k2 + k3
      have e1 : a * G' * d = a * (e + f - 1) := by rw [mul_assoc, hG', div_mul_cancel₀ _ d0.ne']
      exact le_of_mul_le_mul_right (e1.le.trans h) d0
    rcases le_or_gt 1 j with t | t
    · have k1' := mul_nonneg (sub_nonneg.2 aG) (sub_nonneg.2 t)
      have k2 := mul_nonneg (add_nonneg zero_le_one G'0) B0.le
      linear_combination k1' + k2
    · have k1' := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0.le G'0) (sub_nonpos.2 t.le)
      have k2 := mul_nonneg G'0 B0.le
      have k3 : 0 ≤ G' / k * B := G'B
      linear_combination JB.le + k1' + k2 + k3
  · have e1 : (a * k1 + B) / k * G' = a * k1 * (G' / k) + G' / k * B := by ring
    have k1' := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos a0.le k10.le) (div_nonneg G'0 k0.le)
    linarith only [e1, k1', JB]

/-! ## The vector inequality -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The combination of the second corner with the two rows.** `PV` is the view through two piercing points and `R1` an inequality from an altitude. -/
theorem no_outline_combination (I J K : E) (a b c d e f j k k1 G' δ' B Z : ℝ) (b0 : 0 ≤ b) (c1 : c < 1) (x0 : 0 < d - a) (j0 : 0 ≤ j) (k10 : k1 < 0) (k0 : 0 ≤ k)
    (G0 : 0 ≤ G') (δ0 : 0 ≤ δ') (Z0 : 0 ≤ Z) (ej : j * (d - a) = b - e) (ek1 : k1 * (d - a) = c - f) (JJ : 0 ≤ b * j - (b - (1 - c) - δ') - Z * G')
    (IJc : a * j - a - B ≤ Z) (IKc : a * k1 + B ≤ Z * k) (eB : B = (1 - c) + δ') (K0 : K ≠ 0) (IJ : ⟪I, J⟫ ≤ 0) (IK : ⟪I, K⟫ ≤ 0) (JK : ⟪J, K⟫ ≤ 0)
    (PV : 0 ≤ ⟪J - I, a • I + (b - (1 - c) - δ') • J + δ' • K⟫) (R1 : 0 ≤ ⟪I + G' • J, J + k • K⟫) (X Y : E) (hX : X = a • I + b • J + c • K)
    (hY : Y = d • I + e • J + f • K) (C : ⟪X - Y, X - K⟫ ≤ 0) : False := by
  have U : X - Y = (d - a) • (-I + j • J + k1 • K) := by
    have eb : b = j * (d - a) + e := by linear_combination -ej
    have ec : c = k1 * (d - a) + f := by linear_combination -ek1
    rw [hX, hY]
    conv_lhs => rw [eb, ec]
    module
  have id : ⟪X - Y, X - K⟫ - (d - a) * (⟪J - I, a • I + (b - (1 - c) - δ') • J + δ' • K⟫ + Z * ⟪I + G' • J, J + k • K⟫)
      = (d - a) * ((b * j - (b - (1 - c) - δ') - Z * G') * ⟪J, J⟫ + (-(1 - c) * k1) * ⟪K, K⟫ + (a * j - a - B - Z) * ⟪I, J⟫
        + (a * k1 + B - Z * k) * ⟪I, K⟫ + (b * k1 - (1 - c) * j - δ' - Z * G' * k) * ⟪J, K⟫) := by
    have V : X - K = a • I + b • J + (c - 1) • K := by rw [hX]; module
    rw [U, V, eB]
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm I J, real_inner_comm I K, real_inner_comm J K]
    ring
  have k1' := mul_nonneg JJ (real_inner_self_nonneg (x := J))
  have k2 : 0 < (-(1 - c) * k1) * ⟪K, K⟫ :=
    mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sub_pos.2 c1)) k10) (real_inner_self_pos.2 K0)
  have k3 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 IJc) IJ
  have k4 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 IKc) IK
  have k5 : 0 ≤ (b * k1 - (1 - c) * j - δ' - Z * G' * k) * ⟪J, K⟫ := by
    refine mul_nonneg_of_nonpos_of_nonpos ?_ JK
    have l1 := mul_nonpos_of_nonneg_of_nonpos b0 k10.le
    have l2 := mul_nonneg (sub_pos.2 c1).le j0
    have l3 := mul_nonneg (mul_nonneg Z0 G0) k0
    linarith only [l1, l2, l3, δ0]
  have rhs := mul_pos x0 (show 0 < (b * j - (b - (1 - c) - δ') - Z * G') * ⟪J, J⟫ + (-(1 - c) * k1) * ⟪K, K⟫ + (a * j - a - B - Z) * ⟪I, J⟫
        + (a * k1 + B - Z * k) * ⟪I, K⟫ + (b * k1 - (1 - c) * j - δ' - Z * G' * k) * ⟪J, K⟫ by linarith only [k1', k2, k3, k4, k5])
  have l := mul_nonneg x0.le (add_nonneg PV (mul_nonneg Z0 R1))
  linarith only [id, rhs, l, C]

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- **Where the shape test fails and the face at `x (3 + k)` is not above its vertex in the direction `x (3 + k) - x j`, the second corner at `i k` is impossible.** -/
theorem no_outline_impossible (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ik : ⟪G i, P x k⟫ ≤ 0) (jk : ⟪G j, P x k⟫ ≤ 0) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫) (out : ⟪G k, Q x k - P x j⟫ ≤ 0)
    (test : (1 - q k i) + q k j * ((q i i + q i k - 1) / q i j)
        + (q k j * ((1 - q i i) / q i j) - (1 - q k i)) * ((q j i + q j k - 1) / q j j - (q i i + q i k - 1) / q i j) / ((1 - q i i) / q i j + q j i / q j j) < q k k)
    (C : ⟪Q x i - Q x j, Q x i - P x k⟫ ≤ 0) : False := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have eRi : ∑ m, q i m - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ m, q j m - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ m, q k m - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := N.height i
  have Rj := N.height j
  have Rk := N.height k
  have sum : q i i / (q i i + q i j + q i k - 1) + q j j / (q j i + q j j + q j k - 1) + q k k / (q k i + q k j + q k k - 1) ≤ 1 := by
    have h := H.sum_le hN
    have all : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1 := by simpa only [Fin.sum_univ_three] using h
    rwa [sum_three' _ hij hjk hik, eRi, eRj, eRk] at all
  have eout : ⟪G k, Q x k - P x j⟫ = ⟪G k, P x i⟫ * q k i + ⟪G k, P x j⟫ * q k j + q k k - ⟪G k, P x j⟫ := by
    rw [inner_sub_right, Q_expand S k hij hjk hik]
    simp only [inner_add_right, real_inner_smul_right, S.one k]
    ring
  rw [eout] at out
  have m1 : ⟪G k, P x i⟫ < 1 := N.below k i hik.symm
  have n1 : ⟪G k, P x j⟫ < 1 := N.below k j hjk.symm
  have small : q k k + q k j < 1 := by
    have k1 := mul_nonneg ki (N.pos k i).le
    have k2 := mul_lt_mul_of_pos_right n1 (sub_pos.2 (S.below k j hjk.symm))
    linear_combination out + k1 + k2
  have low : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → q a a + q a b < 1 →
      0 ≤ ⟪G b, P x a⟫ ∨ 0 < ⟪G b, (q b a + q b c - 1) • P x a + q b b • P x b⟫ → False := fun a b c h1 h2 h3 s h =>
    hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below a b c h1 h2 h3 s (G b) (S.normal b) h)
  have M1a : 1 ≤ q i i + q i k := not_lt.1 fun s => low i k j hik hjk.symm hij s (.inl ki)
  have M1e : 1 ≤ q j j + q j k := not_lt.1 fun s => low j k i hjk hik.symm hij.symm s (.inl kj)
  have M1 : q j j ≤ (q j i + q j k - 1) * -⟪G j, P x k⟫ := by
    by_contra! h
    refine low k j i hjk.symm hij.symm hik.symm small ?_
    rcases jk.lt_or_eq with t | t
    · refine .inr ?_
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, S.one j]
      linear_combination h
    · exact .inl t.ge
  obtain ⟨fj, fj'⟩ := S.face_row i j k hij hjk hik
  obtain ⟨fi, fi'⟩ := S.face_row j i k hij.symm hik hjk
  obtain ⟨fk, _⟩ := S.face_row i k j hik hjk.symm hij
  obtain ⟨fk', _⟩ := S.face_row j k i hjk hik.symm hij.symm
  obtain ⟨x0, j0, k10, k0, G0, δ0, JJ⟩ := no_outline_signs (α := ⟪G j, P x i⟫) (β := ⟪G j, P x k⟫) (γ := ⟪G i, P x j⟫) (δ := ⟪G i, P x k⟫)
    (m := ⟪G k, P x i⟫) (n := ⟪G k, P x j⟫) (N.pos i i) (N.pos i j) (S.below i j hij) (N.pos i k) (S.below i k hik) (N.pos j i) (S.below j i hij.symm)
    (N.pos j j) (S.below j k hjk) (S.below k j hjk.symm) (S.below k i hik.symm) (N.pos k k) (eRi ▸ Ri) (eRj ▸ Rj) (eRk ▸ Rk) sum (N.below j i hij.symm) jk
    fj fj' ik fi fi' ki m1 kj n1 (by linear_combination fk) (by linear_combination fk') M1 M1a M1e out test _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun l => q l l / (∑ m, q l m - 1) := ⟨_, rfl⟩
  have ci : c i = q i i / (q i i + q i j + q i k - 1) := by rw [hc, ← eRi]
  have ck : c k = q k k / (q k i + q k j + q k k - 1) := by rw [hc, ← eRk]
  have cpos : ∀ l, 0 < q l l / (∑ m, q l m - 1) := fun l => div_pos (N.pos l l) (N.height l)
  have view := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) (fun l => by rw [hc]) S.below hN i k j hik hjk.symm hij _ rfl
  have Cj : q j j / (∑ m, q j m - 1) < 1 := by
    rw [eRj]
    have := div_pos (N.pos i i) (eRi ▸ Ri)
    have := div_pos (N.pos k k) (eRk ▸ Rk)
    linarith only [sum, ‹0 < q i i / (q i i + q i j + q i k - 1)›, this]
  have Ck : q k k / (q k i + q k j + q k k - 1) < 1 := by
    have := div_pos (N.pos i i) (eRi ▸ Ri)
    have := div_pos (N.pos j j) (eRj ▸ Rj)
    linarith only [sum, ‹0 < q i i / (q i i + q i j + q i k - 1)›, this]
  have T1 : 0 < q k i + q k j - 1 := by
    rw [div_lt_one (eRk ▸ Rk)] at Ck
    linarith only [Ck]
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = q k k / (q k i + q k j - 1) := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = (q j j + q j k - 1) / q j i := ⟨_, rfl⟩
  have eG : G' * q j i = q j j + q j k - 1 := by rw [hG', div_mul_cancel₀ _ (N.pos j i).ne']
  have cj0 := cpos j
  have R1 := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
      (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (G k) (G j) (S.normal k) (S.normal j) G' (.inr ⟨kj, eG.ge⟩)
      kk ((1 - q j j / (∑ m, q j m - 1)) / (q j j / (∑ m, q j m - 1)))
      (.inl (le_of_eq (by
        have h := (eRk ▸ Rk : 0 < q k i + q k j + q k k - 1).ne'
        have h' := T1.ne'
        rw [eRk, hkk]; field_simp; ring)))
      (div_nonneg (sub_nonneg.2 Cj.le) cj0.le) (.inl (div_mul_cancel₀ _ cj0.ne').ge)).1
  rw [← hkk] at k0 JJ
  rw [← hG'] at G0 JJ
  refine no_outline_combination (P x i) (P x j) (P x k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) _ kk _ G' _ _ _ (N.pos i j).le (S.below i k hik)
    x0 j0.le k10 k0.le G0 δ0.le (le_max_left 0 _) (div_mul_cancel₀ _ x0.ne') (div_mul_cancel₀ _ x0.ne') JJ
    ((le_max_left _ _).trans (le_max_right _ _)) ?_ rfl (S.edge_ne k) (S.acute hN i j hij) (S.acute hN i k hik) (S.acute hN j k hjk) ?_ ?_ _ _
    (Q_expand S i hij hjk hik) (Q_expand S j hij hjk hik) C
  · exact (div_le_iff₀ (hkk ▸ k0 : 0 < kk)).1 ((le_max_right _ _).trans (le_max_right _ _))
  · have h : 0 ≤ ⟪P x j - P x i, c i • P x i + c k • P x k + (1 - c i - c k) • P x j⟫ := by
      rw [inner_sub_left, sub_nonneg]; exact view
    have R0 : 0 < q i i + q i j + q i k - 1 := eRi ▸ Ri
    have e : q i i • P x i + (q i j - (1 - q i k) - (q i i + q i j + q i k - 1) * (q k k / (q k i + q k j + q k k - 1))) • P x j
        + ((q i i + q i j + q i k - 1) * (q k k / (q k i + q k j + q k k - 1))) • P x k
        = (q i i + q i j + q i k - 1) • (c i • P x i + c k • P x k + (1 - c i - c k) • P x j) := by
      have e1 : (q i i + q i j + q i k - 1) * c i = q i i := by rw [ci, mul_div_cancel₀ _ R0.ne']
      rw [← ck, smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_sub, mul_sub, mul_one, e1]
      module
    rw [e, real_inner_smul_right]
    exact mul_nonneg R0.le h
  · have e : ⟪P x i + G' • P x j, P x j + kk • P x k⟫
        = ⟪P x i, P x j⟫ + G' * ⟪P x j, P x j⟫ + kk * ⟪P x k, P x i⟫ + kk * G' * ⟪P x k, P x j⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (P x k) (P x i), real_inner_comm (P x k) (P x j)]
      ring
    rw [e]
    rw [real_inner_comm (P x i) (P x j)] at R1
    linear_combination R1

/-! ## The statement -/

theorem _root_.MinimalityExtra.locallyRupertForTwoWrongSignsAFailedShapeTestAndASecondCorner :
    MinimalityExtra.LocallyRupertForTwoWrongSignsAFailedShapeTestAndASecondCorner := by
  intro x q hF hq below i j k hij hjk hik g h k' hg hh hk gk hk' ki kj out T C
  by_contra hN
  obtain ⟨n, ni, nj, nk⟩ : ∃ n : Fin 3 → ℝ³, n i = g ∧ n j = h ∧ n k = k' :=
    ⟨fun l => if l = i then g else if l = j then h else k', ite_eq_left rfl, by simp only [ite_eq_right hij.symm, ite_eq_left], by simp only [ite_eq_right hik.symm, ite_eq_right hjk.symm]⟩
  have all : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  have hn : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (n l) := fun l => by
    rcases all l with e | e | e <;> rw [e]
    exacts [ni.symm ▸ hg, nj.symm ▸ hh, nk.symm ▸ hk]
  obtain ⟨G, S, e⟩ := exists_three_normals hF hq below n hn
  have le : ∀ l v, ⟪n l, v⟫ ≤ 0 → ⟪G l, v⟫ ≤ 0 := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (e l).1.le) s
  have ge : ∀ l v, 0 ≤ ⟪n l, v⟫ → 0 ≤ ⟪G l, v⟫ := fun l v s => by
    rw [(e l).2, real_inner_smul_left]; exact mul_nonneg (inv_nonneg.2 (e l).1.le) s
  simp only [ShapeTestForTwoWrongSigns, not_or, not_le] at T
  exact no_outline_impossible S hN hij hjk hik (le i _ (ni.symm ▸ gk)) (le j _ (nj.symm ▸ hk')) (ge k _ (nk.symm ▸ ki)) (ge k _ (nk.symm ▸ kj))
    (le k _ (by rw [Q_sub_P, nk]; exact out)) T.2.2 (by rw [Q_sub_Q, Q_sub_P]; exact C)

/-! ## Instances of the hypotheses -/

/-- The rows `(63, 99, 73)`, `(99, 6, 95)`, `(97, 18, 13)` over `100` satisfy all the hypotheses of `no_outline_signs`. -/
example : 0 < (99 / 100 : ℝ) - 63 / 100 :=
  (no_outline_signs (a := 63 / 100) (b := 99 / 100) (c := 73 / 100) (d := 99 / 100) (e := 6 / 100) (f := 95 / 100) (g := 97 / 100) (h := 18 / 100)
    (l := 13 / 100) (α := 5973 / 6262) (β := -(5069 / 6262)) (γ := 1 / 6) (δ := 0) (m := 37 / 1047) (n := 262 / 1047)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl).1

example : (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) * ((1 - 1 / 2) * (1 + 1 / 2 + 2 * (1 / 2) ^ 2)) ≤ (1 / 2) ^ 2 := by norm_num

end MinimalityExtra.TwoShears
