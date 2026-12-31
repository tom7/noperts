module

public import MinimalityExtra.TwoWrongSignsThirdShearCase

/-!
# Two wrong signs for the type of the Septopert: from the fourth case of the shear to the third

The notation is as in the file on the two shears: `I, J, K = p i, p j, p k`, `X, Y, Z = x (3 + i), x (3 + j), x (3 + k)`, relative to the tip, and `V = X - J`.
The rows of `X, Y, Z` are `(a, b, c)`, `(d, e, f)`, `(g, h, l)`. Let `z = (1 - a) / b`, `G = (a + c - 1) / b` and `B = (d + f - 1) / e`.

The third case of the shear is `⟪X - I, V⟫ ≤ 0`, the fourth one `⟪X - Z, V⟫ ≤ 0`. The fourth case and the first corner at `j k`, `⟪Y - K, V⟫ ≤ 0`,
give the third case if `b ≤ h`, or `h z ≤ 1 - g`, or `l ≤ (1 - g) + h G + (h z - (1 - g)) (B - G) / (z + d / e)` (`ShapeTestForTwoWrongSigns`). In the first of these the fourth
case alone is impossible, in the second the corner is not needed.

- `fourth_to_third`: the vector inequality.
- `second_shear_impossible`, `second_shear_reduces`: the statements for the solid.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwoShears

open TipPiercing Below AcuteBase OneWrongSign

/-! ## The signs of the shape -/

/-- `a G' < c`, where `G' d = e + f - 1`. Here `a e < (b + c - 1) (d + f - 1)` says that the two piercing numbers have sum below one. -/
theorem sign_row {a b c d e f G' : ℝ} (b1 : b < 1) (bc : 0 ≤ b + c - 1) (d0 : 0 < d) (f1 : f ≤ 1) (a0 : 0 ≤ a) (AB : a * e < (b + c - 1) * (d + f - 1))
    (eG : G' * d = e + f - 1) : a * G' < c := by
  refine lt_of_mul_lt_mul_right ?_ d0.le
  have k1 := mul_nonneg bc (sub_nonneg.2 f1)
  have k2 := mul_nonneg a0 (sub_nonneg.2 f1)
  have k3 := mul_pos (sub_pos.2 b1) d0
  have e1 : a * G' * d = a * (e + f - 1) := by rw [mul_assoc, eG]
  linear_combination AB + k1 + k2 + k3 + e1

/-- `G < B`. -/
theorem sign_guard {a b c d e f : ℝ} (b0 : 0 < b) (e0 : 0 < e) (c1 : c < 1) (R0 : 0 < a + b + c - 1) (bc : 0 < b + c - 1)
    (AB : a * e < (b + c - 1) * (d + f - 1)) : (a + c - 1) / b < (d + f - 1) / e := by
  rw [div_lt_div_iff₀ b0 e0]
  refine lt_of_mul_lt_mul_left ?_ bc.le
  have k1 := mul_pos (mul_pos e0 (sub_pos.2 c1)) R0
  have k2 := mul_lt_mul_of_pos_left AB b0
  linear_combination k1 + k2

/-- In the first region, `g ≤ a` and `l < c`. The two equations are those of the face at `x j`, with `m ≤ 0` its product with the edge to `x k`. -/
theorem sign_first {a b c g h l n m : ℝ} (a0 : 0 < a) (b1 : b < 1) (bc : 0 ≤ b + c - 1) (h1 : h < 1) (bh : b ≤ h) (m0 : m ≤ 0)
    (X : n * a + b + m * c = 1) (Z : n * g + h + m * l = 1) (minor : a * l < c * g) (AC : a * l < (b + c - 1) * (g + h - 1)) : g ≤ a ∧ l < c := by
  have e : a * (1 - h) - (1 - b) * g = m * (a * l - g * c) := by linear_combination g * X - a * Z
  have k1 := mul_nonneg_of_nonpos_of_nonpos m0 (sub_nonpos.2 (minor.le.trans_eq (mul_comm _ _)))
  have k2 := mul_le_mul_of_nonneg_left (sub_le_sub_left bh 1) a0.le
  have ga : g ≤ a := by
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 b1)
    linear_combination k1 + k2 - e
  refine ⟨ga, ?_⟩
  have k3 := mul_le_mul_of_nonneg_left (show g + h - 1 ≤ a by linarith only [ga, h1]) bc
  have : l < b + c - 1 := lt_of_mul_lt_mul_left (by linear_combination AC + k3) a0.le
  linarith only [this, b1]

/-- If `h z ≤ 1 - g`, then `l < h c / b`. The two relations are those of the face at `x i`, with `m ≤ 0` its product with the edge to `x k`. -/
theorem sign_second {a b c g h l n m : ℝ} (b0 : 0 < b) (h0 : 0 < h) (m0 : m ≤ 0) (Z : g + n * h + m * l = 1) (X : a + n * b + m * c < 1)
    (q : h * ((1 - a) / b) - (1 - g) ≤ 0) : l < h * c / b := by
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - a) / b := ⟨_, rfl⟩
  have ez : z * b = 1 - a := by rw [hz, div_mul_cancel₀ _ b0.ne']
  rw [← hz] at q
  rw [lt_div_iff₀ b0]
  have k1 := mul_lt_mul_of_pos_left X h0
  have k2 := mul_le_mul_of_nonneg_left q b0.le
  have e1 : h * (z * b) = h * (1 - a) := by rw [ez]
  have e2 : b * g + b * (n * h) + b * (m * l) = b := by linear_combination b * Z
  have k3 : 0 < (-m) * (h * c - l * b) := by linear_combination k1 + k2 - e1 - e2
  exact sub_pos.1 (pos_of_mul_pos_right k3 (neg_nonneg.2 m0))

/-! ## The three regions -/

/-- The identities of the three regions, in the numbers `P = ⟪I, V⟫`, `M = ⟪J, V⟫`, `L = ⟪K, V⟫`. -/
theorem regions {a b c d e f g h l P M L : ℝ} (b0 : 0 < b) (e0 : 0 < e) (c0 : 0 < c) (f1 : f ≤ 1) (P0 : 0 < P) (M0 : M < 0) (L0 : 0 < L)
    (GB : (a + c - 1) / b < (d + f - 1) / e) (first : b ≤ h → g ≤ a ∧ l < c) (second : h * ((1 - a) / b) - (1 - g) ≤ 0 → l < h * c / b)
    (T : ShapeTestForTwoWrongSigns a b c d e f g h l) (D4 : (a - g) * P + (b - h) * M + (c - l) * L ≤ 0)
    (Q1 : (b ≤ h ∨ h * ((1 - a) / b) - (1 - g) ≤ 0) ∨ d * P + e * M + (f - 1) * L ≤ 0) :
    h < b ∧ (a - 1) * P + b * M + c * L ≤ 0 := by
  have hb : h < b := by
    by_contra! bh
    obtain ⟨ga, lc⟩ := first bh
    have k1 := mul_nonneg (sub_nonneg.2 ga) P0.le
    have k2 := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 bh) M0.le
    have k3 := mul_pos (sub_pos.2 lc) L0
    linarith only [D4, k1, k2, k3]
  refine ⟨hb, ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (1 - a) / b := ⟨_, rfl⟩
  have ez : a = 1 - z * b := by rw [hz, div_mul_cancel₀ _ b0.ne']; ring
  obtain ⟨D3, hD3⟩ : ∃ D, D = (a - 1) * P + b * M + c * L := ⟨_, rfl⟩
  rw [← hD3]
  have eM : M = (D3 - (a - 1) * P - c * L) / b := by
    rw [hD3]; field_simp; ring
  have id4 : (a - g) * P + (b - h) * M + (c - l) * L = (b - h) / b * D3 - (h * z - (1 - g)) * P + (h * c / b - l) * L := by
    rw [eM, ez]; field_simp; ring
  have al : 0 < (b - h) / b := div_pos (sub_pos.2 hb) b0
  rcases le_or_gt (h * z - (1 - g)) 0 with q | q
  · have lc := second (hz ▸ q)
    have k1 := mul_nonpos_of_nonpos_of_nonneg q P0.le
    have k2 := mul_pos (sub_pos.2 lc) L0
    refine nonpos_of_mul_nonpos_right (a := (b - h) / b) ?_ al
    linarith only [D4, id4, k1, k2]
  replace Q1 : d * P + e * M + (f - 1) * L ≤ 0 := by
    rcases Q1 with (t | t) | t
    · exact absurd t (not_le.2 hb)
    · rw [← hz] at t; exact absurd t (not_le.2 q)
    · exact t
  have T' : l ≤ (1 - g) + h * ((a + c - 1) / b) + (h * z - (1 - g)) * ((d + f - 1) / e - (a + c - 1) / b) / (z + d / e) := by
    rcases T with t | t | t
    · exact absurd t (not_le.2 hb)
    · rw [← hz] at t; exact absurd t (not_le.2 q)
    · rwa [← hz] at t
  have eW : z + d / e = c / b + (1 - f) / e + ((d + f - 1) / e - (a + c - 1) / b) := by
    rw [ez]; field_simp; ring
  have W0 : 0 < z + d / e := by
    rw [eW]
    exact add_pos (add_pos_of_pos_of_nonneg (div_pos c0 b0) (div_nonneg (sub_nonneg.2 f1) e0.le)) (sub_pos.2 GB)
  obtain ⟨W, hW⟩ : ∃ W, W = z + d / e := ⟨_, rfl⟩
  have ed : d = (W - z) * e := by rw [hW, add_sub_cancel_left, div_mul_cancel₀ _ e0.ne']
  rw [← hW] at T' W0
  have eta : 0 ≤ h * c / b - l - (h * z - (1 - g)) * (c / b + (1 - f) / e) / W := by
    have e1 : h * c / b - l - (h * z - (1 - g)) * (c / b + (1 - f) / e) / W
        = (1 - g) + h * ((a + c - 1) / b) + (h * z - (1 - g)) * ((d + f - 1) / e - (a + c - 1) / b) / W - l := by
      have := W0.ne'
      rw [ed, ez]; field_simp; ring
    rw [e1]; exact sub_nonneg.2 T'
  have id5 : (a - g) * P + (b - h) * M + (c - l) * L + (h * z - (1 - g)) / (e * W) * (d * P + e * M + (f - 1) * L)
      = ((b - h) / b + (h * z - (1 - g)) / (b * W)) * D3 + (h * c / b - l - (h * z - (1 - g)) * (c / b + (1 - f) / e) / W) * L := by
    have := W0.ne'
    rw [id4, eM, ed, ez]; field_simp; ring
  have k1 := mul_nonpos_of_nonneg_of_nonpos (div_pos q (mul_pos e0 W0)).le Q1
  have k2 := mul_nonneg eta L0.le
  refine nonpos_of_mul_nonpos_right (a := (b - h) / b + (h * z - (1 - g)) / (b * W)) ?_ (add_pos al (div_pos q (mul_pos b0 W0)))
  linarith only [D4, id5, k1, k2]

/-! ## The vector inequality -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The fourth case of the shear and the first corner give the third case**, where the shape test holds. The rows `L2` and `L1` are those of two altitudes, `n, m`
and `n', m'` are the products of the faces at `x j` and `x i` with two edges, `AB` and `AC` are the piercing numbers. Moreover then `h < b`. -/
theorem fourth_to_third (I J K : E) (a b c d e f g h l G' G2 n m n' m' : ℝ) (a0 : 0 < a) (b0 : 0 < b) (b1 : b < 1) (c0 : 0 < c) (c1 : c < 1) (d0 : 0 < d)
    (e0 : 0 < e) (f1 : f ≤ 1) (h0 : 0 < h) (h1 : h < 1) (R0 : 0 < a + b + c - 1) (bc : 0 < b + c - 1)
    (AB : a * e < (b + c - 1) * (d + f - 1)) (AC : a * l < (b + c - 1) * (g + h - 1)) (minor : a * l < c * g)
    (m0 : m ≤ 0) (X1 : n * a + b + m * c = 1) (Z1 : n * g + h + m * l = 1) (m0' : m' ≤ 0) (Z2 : g + n' * h + m' * l = 1) (X2 : a + n' * b + m' * c < 1)
    (eG : G' * d = e + f - 1) (eG2 : G2 * c = a + b - 1) (I0 : I ≠ 0) (J0 : J ≠ 0) (K0 : K ≠ 0) (IJ : ⟪I, J⟫ ≤ 0) (JK : ⟪J, K⟫ ≤ 0)
    (L1 : 0 ≤ ⟪I + G' • K, K⟫) (L2 : 0 ≤ ⟪K + G2 • I, I⟫) (X Y Z : E) (hX : X = a • I + b • J + c • K) (hY : Y = d • I + e • J + f • K)
    (hZ : Z = g • I + h • J + l • K) (T : ShapeTestForTwoWrongSigns a b c d e f g h l) (D4 : ⟪X - Z, X - J⟫ ≤ 0) (Q1 : (b ≤ h ∨ h * ((1 - a) / b) - (1 - g) ≤ 0) ∨ ⟪Y - K, X - J⟫ ≤ 0) :
    h < b ∧ ⟪X - I, X - J⟫ ≤ 0 := by
  have P0 : 0 < ⟪I, X - J⟫ := hX ▸ vertex_product_inequality I J K a b c G2 b1 c0.le eG2 I0 IJ L2
  have M0 : ⟪J, X - J⟫ < 0 := by
    have e1 : ⟪J, X - J⟫ = a * ⟪I, J⟫ - (1 - b) * ⟪J, J⟫ + c * ⟪J, K⟫ := by
      rw [hX]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right]; rw [real_inner_comm I J]; ring
    have k1 := mul_nonpos_of_nonneg_of_nonpos a0.le IJ
    have k2 := mul_pos (sub_pos.2 b1) (real_inner_self_pos.2 J0)
    have k3 := mul_nonpos_of_nonneg_of_nonpos c0.le JK
    linarith only [e1, k1, k2, k3]
  have L0 : 0 < ⟪K, X - J⟫ := by
    have e1 : ⟪K, X - J⟫ = a * ⟪I + G' • K, K⟫ + (c - a * G') * ⟪K, K⟫ - (1 - b) * ⟪J, K⟫ := by
      rw [hX]; simp only [inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm I K, real_inner_comm J K]; ring
    have k1 := mul_nonneg a0.le L1
    have k2 := mul_pos (sub_pos.2 (sign_row b1 bc.le d0 f1 a0.le AB eG)) (real_inner_self_pos.2 K0)
    have k3 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 b1).le JK
    linarith only [e1, k1, k2, k3]
  have eD4 : ⟪X - Z, X - J⟫ = (a - g) * ⟪I, X - J⟫ + (b - h) * ⟪J, X - J⟫ + (c - l) * ⟪K, X - J⟫ := by
    have : X - Z = (a - g) • I + (b - h) • J + (c - l) • K := by rw [hX, hZ]; module
    rw [this, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have eQ1 : ⟪Y - K, X - J⟫ = d * ⟪I, X - J⟫ + e * ⟪J, X - J⟫ + (f - 1) * ⟪K, X - J⟫ := by
    have : Y - K = d • I + e • J + (f - 1) • K := by rw [hY]; module
    rw [this, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  have eD3 : ⟪X - I, X - J⟫ = (a - 1) * ⟪I, X - J⟫ + b * ⟪J, X - J⟫ + c * ⟪K, X - J⟫ := by
    have : X - I = (a - 1) • I + b • J + c • K := by rw [hX]; module
    rw [this, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
  rw [eD3]
  exact regions b0 e0 c0 f1 P0 M0 L0 (sign_guard b0 e0 c1 R0 bc AB) (fun bh => sign_first a0 b1 bc.le h1 bh m0 X1 Z1 minor AC)
    (sign_second b0 h0 m0' Z2 X2) T (eD4 ▸ D4) (eQ1 ▸ Q1)

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- The shape test at the rows of `x (3 + i)`, `x (3 + j)`, `x (3 + k)`. -/
def Passes (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop := ShapeTestForTwoWrongSigns (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k)

/-- The part of the shape test where no corner is needed: `b ≤ h` or `h z ≤ 1 - g`. -/
def NoCorner (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop := q i j ≤ q k j ∨ q k j * ((1 - q i i) / q i j) - (1 - q k i) ≤ 0

/-- A lower bound for one row from all large multipliers of the other. -/
theorem nonneg_of_cuts {c W Z : ℝ} (c0 : 0 < c) (cuts : ∀ B : ℝ, 0 ≤ B → 1 - c ≤ B * c → W ≤ B * Z) : 0 ≤ Z := by
  by_contra! h
  obtain ⟨B, hB⟩ : ∃ B, B = max (max 0 ((1 - c) / c)) ((1 - W) / -Z) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have B1 : (1 - c) / c ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have B2 : (1 - W) / -Z ≤ B := hB ▸ le_max_right _ _
  rw [div_le_iff₀ c0] at B1
  rw [div_le_iff₀ (neg_pos.2 h)] at B2
  linarith only [cuts B B0 B1, B2]

/-- **The fourth case of the shear and a corner `Y` give the third case**, where the shape test holds with the row `(d, e, f)` of `Y - tip`. This `Y` need not be a
vertex, so that the same statement serves the regions where no corner is used. -/
theorem fourth_to_third_of_solid (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ik : ⟪G i, P x k⟫ ≤ 0) (jk : ⟪G j, P x k⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫) (T : Passes q i j k)
    (D4 : ⟪Q x i - Q x k, Q x i - P x j⟫ ≤ 0)
    (Q1 : NoCorner q i j k ∨ ⟪Q x j - P x k, Q x i - P x j⟫ ≤ 0) : q k j < q i j ∧ ⟪Q x i - P x i, Q x i - P x j⟫ ≤ 0 := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have Ri := N.height i
  have Rj := N.height j
  have Rk := N.height k
  have eRi : ∑ m, q i m - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRj : ∑ m, q j m - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ m, q k m - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have cpos : ∀ l, 0 < q l l / (∑ m, q l m - 1) := fun l => div_pos (N.pos l l) (N.height l)
  have all : q i i / (∑ m, q i m - 1) + q j j / (∑ m, q j m - 1) + q k k / (∑ m, q k m - 1) ≤ 1 := by
    have h := H.sum_le hN
    have all : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1 := by simpa only [Fin.sum_univ_three] using h
    rwa [sum_three' _ hij hjk hik] at all
  have pair : ∀ {a b R T : ℝ}, 0 < R → 0 < T → a / R + b / T < 1 → a * b < (R - a) * (T - b) := fun {a b R T} R0 T0 h => by
    rw [div_add_div _ _ R0.ne' T0.ne', div_lt_one (mul_pos R0 T0)] at h
    linear_combination h
  have AB := pair Ri Rj (show q i i / (∑ m, q i m - 1) + q j j / (∑ m, q j m - 1) < 1 by linarith only [all, cpos k])
  have AC := pair Ri Rk (show q i i / (∑ m, q i m - 1) + q k k / (∑ m, q k m - 1) < 1 by linarith only [all, cpos j])
  rw [eRi, eRj] at AB
  rw [eRi, eRk] at AC
  have AB' : q i i * q j j < (q i j + q i k - 1) * (q j i + q j k - 1) := by linear_combination AB
  have AC' : q i i * q k k < (q i j + q i k - 1) * (q k i + q k j - 1) := by linear_combination AC
  have bc : 0 < q i j + q i k - 1 := by
    have h : q i i / (∑ m, q i m - 1) < 1 := by linarith only [all, cpos j, cpos k]
    rw [div_lt_one Ri, eRi] at h
    linarith only [h]
  obtain ⟨G', hG'⟩ : ∃ G', G' = (q j j + q j k - 1) / q j i := ⟨_, rfl⟩
  have eG : G' * q j i = q j j + q j k - 1 := by rw [hG', div_mul_cancel₀ _ (N.pos j i).ne']
  obtain ⟨G2, hG2⟩ : ∃ G2, G2 = (q i i + q i j - 1) / q i k := ⟨_, rfl⟩
  have eG2 : G2 * q i k = q i i + q i j - 1 := by rw [hG2, div_mul_cancel₀ _ (N.pos i k).ne']
  have L2 : 0 ≤ ⟪P x k + G2 • P x i, P x i⟫ := by
    have P0 := vertex_product_pos S hN hij hjk hik ji
    have cj0 : 0 < q j j / (∑ m, q j m - 1) := cpos j
    have cuts : ∀ B : ℝ, 0 ≤ B → 1 - q j j / (∑ m, q j m - 1) ≤ B * (q j j / (∑ m, q j m - 1)) →
        -⟪P x j, P x k⟫ + G2 * -⟪P x i, P x j⟫ ≤ B * (G2 * ⟪P x i, P x i⟫ - -⟪P x i, P x k⟫) := fun B B0 hB =>
      (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN i j k hij hjk hik (P x) (fun _ => rfl)
        (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (G i) (G j) (S.normal i) (S.normal j) G2 (.inl ⟨ji, eG2.ge⟩)
        0 B (.inl (by rw [zero_mul]; exact (cpos i).le)) B0 (.inl hB)).2
    exact nonneg_of_cuts (W := -⟪P x j, P x k⟫ + G2 * -⟪P x i, P x j⟫) cj0 (fun B B0 hB => by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm (P x i) (P x k)]
      linear_combination cuts B B0 hB)
  have L1 : 0 ≤ ⟪P x i + G' • P x k, P x k⟫ := by
    have cj0 : 0 < q j j / (∑ m, q j m - 1) := cpos j
    have cuts : ∀ B : ℝ, 0 ≤ B → 1 - q j j / (∑ m, q j m - 1) ≤ B * (q j j / (∑ m, q j m - 1)) →
        -⟪P x j, P x i⟫ + G' * -⟪P x k, P x j⟫ ≤ B * (G' * ⟪P x k, P x k⟫ - -⟪P x k, P x i⟫) := fun B B0 hB =>
      (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
        (fun l => q l l / (∑ m, q l m - 1)) (fun _ => rfl) (G k) (G j) (S.normal k) (S.normal j) G' (.inr ⟨kj, eG.ge⟩)
        0 B (.inl (by rw [zero_mul]; exact (cpos k).le)) B0 (.inl hB)).2
    exact nonneg_of_cuts (W := -⟪P x j, P x i⟫ + G' * -⟪P x k, P x j⟫) cj0 (fun B B0 hB => by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm (P x k) (P x i)]
      linear_combination cuts B B0 hB)
  obtain ⟨fj, _⟩ := S.face_row i j k hij hjk hik
  obtain ⟨fjZ, _⟩ := S.face_row k j i hjk.symm hij.symm hik.symm
  obtain ⟨fiZ, _⟩ := S.face_row k i j hik.symm hij hjk.symm
  obtain ⟨_, fiX⟩ := S.face_row j i k hij.symm hik hjk
  exact fourth_to_third (P x i) (P x j) (P x k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) G' G2
    ⟪G j, P x i⟫ ⟪G j, P x k⟫ ⟪G i, P x j⟫ ⟪G i, P x k⟫ (N.pos i i) (N.pos i j) (S.below i j hij) (N.pos i k) (S.below i k hik)
    (N.pos j i) (N.pos j j) (S.below j k hjk).le (N.pos k j) (S.below k j hjk.symm) (eRi ▸ Ri) bc AB' AC' (minor_pos N hik)
    jk fj (by linear_combination fjZ) ik (by linear_combination fiZ) (by linear_combination fiX) eG eG2 (S.edge_ne i) (S.edge_ne j) (S.edge_ne k)
    (S.acute hN i j hij) (S.acute hN j k hjk) L1 L2 _ _ _ (Q_expand S i hij hjk hik) (Q_expand S j hij hjk hik) (Q_expand S k hij hjk hik) T D4 Q1

/-- **The fourth case of the shear, the first corner at `j k` and the second corner at `i k` contradict each other**, where the shape test holds. -/
theorem second_shear_impossible (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ik : ⟪G i, P x k⟫ ≤ 0) (jk : ⟪G j, P x k⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫) (T : Passes q i j k)
    (D4 : ⟪Q x i - Q x k, Q x i - P x j⟫ ≤ 0) (Q1 : ⟪Q x j - P x k, Q x i - P x j⟫ ≤ 0) (Q2 : ⟪Q x i - Q x j, Q x i - P x k⟫ ≤ 0) : False :=
  second_shear_and_second_corner S hN hij hjk hik ik jk ki (fourth_to_third_of_solid S hN hij hjk hik ik jk ji kj T D4 (.inr Q1)).2 Q2

/-! ## The statement -/

theorem _root_.MinimalityExtra.locallyRupertForTwoWrongSignsThreeLowVerticesAndAShapeTest : LocallyRupertForTwoWrongSignsThreeLowVerticesAndAShapeTest := by
  intro x q hF hq below i j k hij hjk hik g h k' hg hh hk gk hk' hi ki kj T D4 Q1 Q2
  by_contra hN
  obtain ⟨G, S, lei, lej, gej, gek⟩ := exists_normals_at hF hq below hij hjk hik hg hh hk
  exact second_shear_impossible S hN hij hjk hik (lei _ gk) (lej _ hk') (gej _ hi) (gek _ ki) (gek _ kj) T (by rw [Q_sub_Q, Q_sub_P]; exact D4)
    (by rw [Q_sub_P, Q_sub_P]; exact Q1) (by rw [Q_sub_Q, Q_sub_P]; exact Q2)

/-! ## An instance of the hypotheses -/

/-- The rows `(40, 94, 88)`, `(96, 42, 90)`, `(84, 84, 28)` over `100` satisfy the hypotheses on the numbers, with `b > h`, `h z > 1 - g` and the test. -/
example : ShapeTestForTwoWrongSigns (40 / 100) (94 / 100) (88 / 100) (96 / 100) (42 / 100) (90 / 100) (84 / 100) (84 / 100) (28 / 100) ∧
    (40 / 100 : ℝ) * (42 / 100) < (94 / 100 + 88 / 100 - 1) * (96 / 100 + 90 / 100 - 1) ∧
    (40 / 100 : ℝ) * (28 / 100) < (94 / 100 + 88 / 100 - 1) * (84 / 100 + 84 / 100 - 1) ∧ (40 / 100 : ℝ) * (28 / 100) < 88 / 100 * (84 / 100) := by
  refine ⟨.inr (.inr (by norm_num)), ?_⟩
  norm_num

end MinimalityExtra.TwoShears
