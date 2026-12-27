module

public import MinimalityExtra.AltitudeFeet
public import MinimalityExtra.KiteShadow

/-!
# A kite over the base, for vertices over the feet of the altitudes

The solid has the type of the Septopert, with right angles at the tip `x 6`.

- `Bounds`: the numbers `p`, `s`, `q` (the piercing numbers in decreasing order) and `σ` (a height). `Bounds.side` and `Bounds.tip` are the inequalities that are needed for the kite.
- `inner_screen`, `det_screen`, `isRupert_of_screen`: `KiteShadowIsRupert` for a view that is given by two perpendicular vectors, the coordinates of the screen.
- `kite_first`, `rightAngledTipWithAKiteIsRupert`: the kite `x k`, `x i`, `x (3 + k)`, `x j`, as a test in numbers.
- `hidden`, `isRupert_of_bounds`: `Bounds` implies the test, if the three vertices are over the feet of the altitudes.
- `verticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric`: the piercing numbers are equal (then `verticesOverTheFeetOfTheAltitudesOfNopert` applies), or the largest and the smallest one give a kite.
- `example34`, `exampleKite`: two solids.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.AltitudeFeetKite

open TipPiercing RightAngledTipBounds Below

/-! ## Numbers -/

/-- The three numbers `p`, `s`, `q` are the piercing numbers in decreasing order, and `σ` is the number `R (1 - s)` of the vertex next to `s`. The bounds `lo`, `up` for `σ` come from an altitude and from a coordinate below one. -/
structure Bounds (p q s σ : ℝ) : Prop where
  q0 : 0 < q
  qs : q ≤ s
  sp : s ≤ p
  one : p + q + s = 1
  lo : p ≤ σ * (1 - p)
  up : σ * p < q

namespace Bounds

variable {p q s σ : ℝ}

theorem p0 (B : Bounds p q s σ) : 0 < p := by linarith [B.q0, B.qs, B.sp]

theorem p1 (B : Bounds p q s σ) : p < 1 := by linarith [B.q0, B.qs, B.one]

theorem σ0 (B : Bounds p q s σ) : 0 < σ := pos_of_mul_pos_left (B.p0.trans_le B.lo) (sub_pos.2 B.p1).le

/-- The interval for `σ` is not empty. -/
theorem range (B : Bounds p q s σ) : p ^ 2 < q * (1 - p) := by
  linarith [mul_le_mul_of_nonneg_right B.lo B.p0.le, mul_lt_mul_of_pos_right B.up (sub_pos.2 B.p1)]

theorem half (B : Bounds p q s σ) : 2 * p < 1 := by
  by_contra! h
  have := mul_nonneg B.q0.le (sub_nonneg.2 h)
  nlinarith [B.range, B.qs, B.sp, B.one, B.p0, B.q0]

/-- The smallest number is larger than `p (1 - p)`. -/
theorem q_gt (B : Bounds p q s σ) : p * (1 - p) < q := by
  rcases lt_or_ge p ((1 - p) ^ 2) with h | h
  · linarith [B.one, B.sp]
  · refine lt_of_mul_lt_mul_right (lt_of_le_of_lt ?_ B.range) (sub_pos.2 B.p1).le
    linarith [mul_le_mul_of_nonneg_left h B.p0.le]

theorem s_lt (B : Bounds p q s σ) : s < (1 - p) ^ 2 := by linarith [B.q_gt, B.one]

/-- The kite is higher than the point over it: `A i` and `A j` are inside. -/
theorem side (B : Bounds p q s σ) : p - q < s * σ ^ 2 := by
  have s0 := B.q0.trans_le B.qs
  have u := sub_pos.2 B.p1
  have a : p ^ 2 ≤ (σ * (1 - p)) ^ 2 := pow_le_pow_left₀ B.p0.le B.lo 2
  have b := mul_pos (sub_pos.2 B.half) (sub_pos.2 B.s_lt)
  refine lt_of_mul_lt_mul_right (a := (1 - p) ^ 2) ?_ (sq_nonneg _)
  have e : q = 1 - p - s := by linarith [B.one]
  subst e
  linarith [mul_le_mul_of_nonneg_left a s0.le]

/-- The value at the upper end of the interval for `σ`. -/
theorem upper_end (B : Bounds p q s σ) : 0 ≤ q * (p + q) ^ 2 + q ^ 2 * p - q ^ 2 - p ^ 3 := by
  have p3 : 1 ≤ 3 * p := by linarith [B.one, B.qs, B.sp]
  have mono : ∀ r, 0 ≤ r → r ≤ q → r * (p + r) ^ 2 + r ^ 2 * p - r ^ 2 - p ^ 3 ≤ q * (p + q) ^ 2 + q ^ 2 * p - q ^ 2 - p ^ 3 := fun r r0 h => by
    have e : q * (p + q) ^ 2 + q ^ 2 * p - q ^ 2 - p ^ 3 - (r * (p + r) ^ 2 + r ^ 2 * p - r ^ 2 - p ^ 3) = (q - r) * (p ^ 2 + (3 * p - 1) * (q + r) + (q ^ 2 + q * r + r ^ 2)) := by ring
    have : 0 ≤ (q - r) * (p ^ 2 + (3 * p - 1) * (q + r) + (q ^ 2 + q * r + r ^ 2)) :=
      mul_nonneg (sub_nonneg.2 h) (add_nonneg (add_nonneg (sq_nonneg p) (mul_nonneg (by linarith) (add_nonneg B.q0.le r0))) (add_nonneg (add_nonneg (sq_nonneg q) (mul_nonneg B.q0.le r0)) (sq_nonneg r)))
    linarith
  rcases lt_or_ge p ((1 - p) ^ 2) with h | h
  · refine le_trans ?_ (mono (1 - 2 * p) (by linarith [B.half]) (by linarith [B.one, B.sp]))
    have := mul_nonneg B.p0.le (sub_nonneg.2 h.le)
    linarith
  · have u := sub_pos.2 B.p1
    have r0 : 0 ≤ p ^ 2 / (1 - p) := (div_pos (pow_pos B.p0 2) u).le
    refine le_trans ?_ (mono (p ^ 2 / (1 - p)) r0 ((div_le_iff₀ u).2 B.range.le))
    have e : p ^ 2 / (1 - p) * (p + p ^ 2 / (1 - p)) ^ 2 + (p ^ 2 / (1 - p)) ^ 2 * p - (p ^ 2 / (1 - p)) ^ 2 - p ^ 3 = p ^ 3 * (p - (1 - p) ^ 2) / (1 - p) ^ 3 := by
      field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg (pow_pos B.p0 3).le (sub_nonneg.2 h)) (pow_pos u 3).le

/-- The tip is inside. The difference of the two sides is a concave function of `σ`, so it is enough to look at the ends of the interval. -/
theorem tip (B : Bounds p q s σ) : (p - q) * (1 + σ) < σ * (1 - s - s * σ) := by
  have u := sub_pos.2 B.p1
  have s0 := B.q0.trans_le B.qs
  have x1 := sub_nonneg.2 B.lo
  have x2 := sub_pos.2 B.up
  have g := B.range
  have k1 := mul_pos (sub_pos.2 B.q_gt) (mul_pos B.p0 x2)
  have k2 := mul_nonneg B.upper_end (mul_nonneg u.le x1)
  have k3 := mul_nonneg (mul_nonneg s0.le (mul_nonneg x1 x2.le)) (sub_pos.2 g).le
  have g' := mul_pos (mul_pos B.p0 u) (sub_pos.2 g)
  refine sub_pos.1 (pos_of_mul_pos_right (a := p * (1 - p) * (q * (1 - p) - p ^ 2)) ?_ g'.le)
  have e : s = 1 - p - q := by linarith [B.one]
  subst e
  linarith

end Bounds

/-- An instance. -/
example : Bounds (17 / 48) (15 / 48) (1 / 3) (11 / 20) := by constructor <;> norm_num

/-! ## The kite in coordinates of the screen -/

/-- The products of two vectors, computed in the orthogonal basis `X`, `Y`, `cross X Y`. -/
theorem inner_screen (v w X Y : ℝ³) (h : ⟪X, Y⟫ = 0) : ⟪v, w⟫ * ⟪cross X Y, cross X Y⟫ = ⟪v, cross X Y⟫ * ⟪w, cross X Y⟫ + ⟪X, v⟫ * ⟪X, w⟫ * ⟪Y, Y⟫ + ⟪Y, v⟫ * ⟪Y, w⟫ * ⟪X, X⟫ := by
  have e : ⟪v, w⟫ * ⟪cross X Y, cross X Y⟫ = ⟪v, cross X Y⟫ * ⟪w, cross X Y⟫ + ⟪X, v⟫ * ⟪X, w⟫ * ⟪Y, Y⟫ + ⟪Y, v⟫ * ⟪Y, w⟫ * ⟪X, X⟫ - ⟪X, Y⟫ * (⟪X, v⟫ * ⟪Y, w⟫ + ⟪X, w⟫ * ⟪Y, v⟫) := by
    simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [e, h]; ring

theorem inner_cross_left (X Y : ℝ³) : ⟪X, cross X Y⟫ = 0 ∧ ⟪Y, cross X Y⟫ = 0 := by
  constructor <;>
  · simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem det_screen (v w X Y : ℝ³) : det3 v w (cross X Y) = ⟪X, v⟫ * ⟪Y, w⟫ - ⟪X, w⟫ * ⟪Y, v⟫ := by
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **A kite on the screen with the coordinates `X`, `Y`.** The corners are `(0, 0)`, `(-1, 1)`, `(0, h)`, `(1, 1)`, and the other points are above the two lower sides and below the two upper sides. The vector `w` shows that the side corners have different depths. -/
theorem isRupert_of_screen {n : ℕ} {x : Fin n → ℝ³} {X Y w : ℝ³} {K L N M : Fin n} {h : ℝ} (hi : Function.Injective ![K, L, N, M]) (XY : ⟪X, Y⟫ = 0) (h1 : 1 < h)
    (XL : ⟪X, x L - x K⟫ = -1) (XM : ⟪X, x M - x K⟫ = 1) (XN : ⟪X, x N - x K⟫ = 0) (YL : ⟪Y, x L - x K⟫ = 1) (YM : ⟪Y, x M - x K⟫ = 1) (YN : ⟪Y, x N - x K⟫ = h)
    (hid : ∀ j, j ≠ K → j ≠ L → j ≠ N → j ≠ M → |⟪X, x j - x K⟫| < ⟪Y, x j - x K⟫ ∧ ⟪Y, x j - x K⟫ + (h - 1) * |⟪X, x j - x K⟫| < h) (w1 : ⟪x L - x M, w⟫ = 0) (w2 : ⟪X, w⟫ ≠ 0) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨u1, u2⟩ := inner_cross_left X Y
  have X0 : X ≠ 0 := by rintro rfl; simp at w2
  have Y0 : Y ≠ 0 := by rintro rfl; simp at YL
  have hu : cross X Y ≠ 0 := fun k => by
    have := inner_screen X X X Y XY
    rw [k] at this
    simp only [inner_zero_right, mul_zero, real_inner_comm X Y, XY, zero_mul, add_zero, zero_add] at this
    exact mul_ne_zero (mul_ne_zero (inner_self_ne_zero.2 X0) (inner_self_ne_zero.2 X0)) (inner_self_ne_zero.2 Y0) this.symm
  have XK : ⟪X, x K - x K⟫ = 0 := by simp
  have YK : ⟪Y, x K - x K⟫ = 0 := by simp
  have LM : ⟪X, x L - x M⟫ = -2 ∧ ⟪Y, x L - x M⟫ = 0 := by
    rw [← sub_sub_sub_cancel_right (x L) (x M) (x K), inner_sub_right X, inner_sub_right Y, XL, XM, YL, YM]; norm_num
  have side : ∀ (α β : ℝ) (P Q : Fin n), α * ⟪X, x Q - x K⟫ + β * ⟪Y, x Q - x K⟫ = α * ⟪X, x P - x K⟫ + β * ⟪Y, x P - x K⟫ →
      (∀ j, j ≠ P → j ≠ Q → α * ⟪X, x j - x K⟫ + β * ⟪Y, x j - x K⟫ < α * ⟪X, x P - x K⟫ + β * ⟪Y, x P - x K⟫) →
      ∃ m : ℝ³, ⟪m, cross X Y⟫ = 0 ∧ ⟪m, x Q - x P⟫ = 0 ∧ ∀ j, j ≠ P → j ≠ Q → ⟪m, x j - x P⟫ < 0 := fun α β P Q hQ hj => by
    have e : ∀ j, ⟪α • X + β • Y, x j - x P⟫ = α * ⟪X, x j - x K⟫ + β * ⟪Y, x j - x K⟫ - (α * ⟪X, x P - x K⟫ + β * ⟪Y, x P - x K⟫) := fun j => by
      rw [← sub_sub_sub_cancel_right (x j) (x P) (x K), inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
    exact ⟨α • X + β • Y, by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, u1, u2]; ring, by rw [e, hQ, sub_self], fun j a b => by rw [e]; exact sub_neg.2 (hj j a b)⟩
  have all : ∀ (α β v : ℝ) (P Q : Fin n), (∀ j, j ≠ P → j ≠ Q → j = K ∨ j = L ∨ j = N ∨ j = M → α * ⟪X, x j - x K⟫ + β * ⟪Y, x j - x K⟫ < v) →
      (∀ a b : ℝ, |a| < b → b + (h - 1) * |a| < h → α * a + β * b < v) → ∀ j, j ≠ P → j ≠ Q → α * ⟪X, x j - x K⟫ + β * ⟪Y, x j - x K⟫ < v := fun α β v P Q hc hh j a b => by
    by_cases k : j = K ∨ j = L ∨ j = N ∨ j = M
    · exact hc j a b k
    · push Not at k
      obtain ⟨k1, k2⟩ := hid j k.1 k.2.1 k.2.2.1 k.2.2.2
      exact hh _ _ k1 k2
  refine kiteShadowIsRupert n x (cross X Y) K L N M hi ⟨hu, fun i => ?_⟩ ?_ ?_ fun k => ?_
  · fin_cases i
    · refine side (-1) (-1) K L (by rw [XL, YL, XK, YK]; ring) (all _ _ _ K L ?_ fun a b ab b1 => ?_)
      · rintro j a b (rfl | rfl | rfl | rfl)
        · exact absurd rfl a
        · exact absurd rfl b
        · rw [XN, YN, XK, YK]; linarith
        · rw [XM, YM, XK, YK]; linarith
      · rw [XK, YK]; linarith [neg_abs_le a]
    · refine side (-(h - 1)) 1 L N (by rw [XL, YL, XN, YN]; ring) (all _ _ _ L N ?_ fun a b ab b1 => ?_)
      · rintro j a b (rfl | rfl | rfl | rfl)
        · rw [XL, YL, XK, YK]; linarith
        · exact absurd rfl a
        · exact absurd rfl b
        · rw [XM, YM, XL, YL]; linarith
      · rw [XL, YL]; linarith [mul_le_mul_of_nonneg_left (neg_abs_le a) (sub_pos.2 h1).le]
    · refine side (h - 1) 1 N M (by rw [XM, YM, XN, YN]; ring) (all _ _ _ N M ?_ fun a b ab b1 => ?_)
      · rintro j a b (rfl | rfl | rfl | rfl)
        · rw [XN, YN, XK, YK]; linarith
        · rw [XN, YN, XL, YL]; linarith
        · exact absurd rfl a
        · exact absurd rfl b
      · rw [XN, YN]; linarith [mul_le_mul_of_nonneg_left (le_abs_self a) (sub_pos.2 h1).le]
    · refine side 1 (-1) M K (by rw [XM, YM, XK, YK]; ring) (all _ _ _ M K ?_ fun a b ab b1 => ?_)
      · rintro j a b (rfl | rfl | rfl | rfl)
        · exact absurd rfl b
        · rw [XM, YM, XL, YL]; linarith
        · rw [XM, YM, XN, YN]; linarith
        · exact absurd rfl a
      · rw [XM, YM]; linarith [le_abs_self a]
  · rw [inner_screen _ _ _ _ XY, XN, LM.2]; ring
  · rw [det_screen, XN, inner_add_right, XL, XM]; ring
  · have e := inner_screen (x L - x M) w X Y XY
    rw [w1, LM.1, LM.2, inner_sub_left, real_inner_comm (cross X Y) (x L), real_inner_comm (cross X Y) (x M), k, sub_self] at e
    have := mul_ne_zero w2 (inner_self_ne_zero (𝕜 := ℝ).2 Y0)
    exact this (by linarith)

/-! ## The view -/

/-- A vector with given products with three orthogonal vectors. -/
theorem exists_dual {a b c : ℝ³} (h01 : ⟪a, b⟫ = 0) (h02 : ⟪a, c⟫ = 0) (h12 : ⟪b, c⟫ = 0) (ha : ⟪a, a⟫ ≠ 0) (hb : ⟪b, b⟫ ≠ 0) (hc : ⟪c, c⟫ ≠ 0) (α β γ : ℝ) :
    ∃ X : ℝ³, X = (α / ⟪a, a⟫) • a + (β / ⟪b, b⟫) • b + (γ / ⟪c, c⟫) • c ∧ ⟪X, a⟫ = α ∧ ⟪X, b⟫ = β ∧ ⟪X, c⟫ = γ := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> rw [comb']
  · rw [real_inner_comm a b, real_inner_comm a c, h01, h02, div_mul_cancel₀ _ ha]; ring
  · rw [real_inner_comm b c, h01, h12, div_mul_cancel₀ _ hb]; ring
  · rw [h02, h12, div_mul_cancel₀ _ hc]; ring

/-- **The kite for the order `0`, `1`, `2`.** The kite is `x 2`, `x 0`, `x 5`, `x 1`. -/
theorem kite_first {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {W : Fin 3 → ℝ} (hq : Coordinates x q) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0)
    (W0 : W 0 = ⟪x 0 - x 6, x 0 - x 6⟫) (W1 : W 1 = ⟪x 1 - x 6, x 1 - x 6⟫) (W2 : W 2 = ⟪x 2 - x 6, x 2 - x 6⟫) (hW : ∀ l, W l ≠ 0) {g y h : ℝ} (g0 : g ≠ 0) (cen : q 2 0 - q 2 1 = g * (∑ m, q 2 m - 1))
    (orth : (1 - y) * ((1 + g) / W 1 - (1 - g) / W 0) = y * (g / W 2)) (hh : h = q 2 0 + q 2 1 - y * (∑ m, q 2 m - 1)) (h1 : 1 < h) (tip : |g| < y ∧ y + (h - 1) * |g| < h)
    (hid : ∀ l, l ≠ 2 → |q l 1 - q l 0 + g * (∑ m, q l m - 1)| < q l 0 + q l 1 - y * (∑ m, q l m - 1) ∧
      q l 0 + q l 1 - y * (∑ m, q l m - 1) + (h - 1) * |q l 1 - q l 0 + g * (∑ m, q l m - 1)| < h) : IsRupert (Finset.univ.image x) := by
  obtain ⟨X, -, X0, X1, X2⟩ := exists_dual h01 h02 h12 (W0 ▸ hW 0) (W1 ▸ hW 1) (W2 ▸ hW 2) (-1 + g) (1 + g) g
  obtain ⟨Y, hY, Y0, Y1, Y2⟩ := exists_dual h01 h02 h12 (W0 ▸ hW 0) (W1 ▸ hW 1) (W2 ▸ hW 2) (1 - y) (1 - y) (-y)
  have r : ∀ (m : ℝ³) j, ⟪m, x j - x 2⟫ = ⟪m, x j - x 6⟫ - ⟪m, x 2 - x 6⟫ := fun m j => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have t : ∀ m : ℝ³, ⟪m, x 6 - x 6⟫ = 0 := fun m => by simp
  have A : ∀ (m : ℝ³) l, ⟪m, ![x 3, x 4, x 5] l - x 6⟫ = q l 0 * ⟪m, x 0 - x 6⟫ + q l 1 * ⟪m, x 1 - x 6⟫ + q l 2 * ⟪m, x 2 - x 6⟫ := fun m l => by
    rw [hq l, Fin.sum_univ_three]; exact comb _ _ _ _ _ _ _
  have r' : ∀ (m : ℝ³) l, ⟪m, ![x 3, x 4, x 5] l - x 2⟫ = ⟪m, ![x 3, x 4, x 5] l - x 6⟫ - ⟪m, x 2 - x 6⟫ := fun m l => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have XA : ∀ l, ⟪X, ![x 3, x 4, x 5] l - x 2⟫ = q l 1 - q l 0 + g * (∑ m, q l m - 1) := fun l => by rw [r', A, X0, X1, X2, Fin.sum_univ_three]; ring
  have YA : ∀ l, ⟪Y, ![x 3, x 4, x 5] l - x 2⟫ = q l 0 + q l 1 - y * (∑ m, q l m - 1) := fun l => by rw [r', A, Y0, Y1, Y2, Fin.sum_univ_three]; ring
  refine isRupert_of_screen (x := x) (X := X) (Y := Y) (w := x 2 - x 6) (K := 2) (L := 0) (N := 5) (M := 1) (h := h) (by decide) ?_ h1 (by rw [r, X0, X2]; ring) (by rw [r, X1, X2]; ring) ((XA 2).trans (by rw [← cen]; ring))
    (by rw [r, Y0, Y2]; ring) (by rw [r, Y1, Y2]; ring) ((YA 2).trans hh.symm) (fun j j2 j0 j5 j1 => ?_) (by rw [← sub_sub_sub_cancel_right (x 0) (x 1) (x 6), inner_sub_left, h02, h12, sub_self]) (by rw [X2]; exact g0)
  · rw [hY, comb, X0, X1, X2, ← W0, ← W1, ← W2]
    linear_combination orth
  · have j' : j = 3 ∨ j = 4 ∨ j = 6 := by revert j; decide
    rcases j' with rfl | rfl | rfl
    · have a := XA 0
      have b := YA 0
      change ⟪X, x 3 - x 2⟫ = _ at a
      change ⟪Y, x 3 - x 2⟫ = _ at b
      rw [a, b]; exact hid 0 (by decide)
    · have a := XA 1
      have b := YA 1
      change ⟪X, x 4 - x 2⟫ = _ at a
      change ⟪Y, x 4 - x 2⟫ = _ at b
      rw [a, b]; exact hid 1 (by decide)
    · rw [r, r, X2, Y2, t, t, zero_sub, zero_sub, neg_neg, abs_neg]; exact tip

/-- The sum of three vectors in any order. -/
theorem sum_vectors (a : Fin 3 → ℝ³) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ m, a m = a i + a j + a k := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := RightAngledTip.exists_perm i j k hij hjk hik
  exact (Equiv.sum_comp σ a).symm.trans (Fin.sum_univ_three _)

theorem _root_.MinimalityExtra.rightAngledTipWithAKiteIsRupert : RightAngledTipWithAKiteIsRupert := by
  intro x q W hq hperp hW W0 i j k hij hjk hik g y h g0 cen orth hh h1 tip hi hj
  rw [← image_perm (x := x) hij hjk hik]
  have hW' : ∀ l, W l = ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ := fun l => (hW l).trans (real_inner_self_eq_norm_sq _).symm
  have s : ∀ l, ∑ m, q (![i, j, k] l) (![i, j, k] m) = ∑ m, q (![i, j, k] l) m := fun l => by rw [Fin.sum_univ_three, sum_three _ hij hjk hik]; rfl
  refine kite_first (x := perm x i j k) (q := fun l m => q (![i, j, k] l) (![i, j, k] m)) (W := W ∘ ![i, j, k]) (g := g) (y := y) (h := h) (fun l => ?_) (hperp i j hij) (hperp i k hik) (hperp j k hjk) (hW' i) (hW' j) (hW' k)
    (fun l => W0 _) g0 ?_ orth ?_ h1 tip fun l hl => ?_
  · have e := hq (![i, j, k] l)
    rw [sum_vectors _ hij hjk hik] at e
    rw [Fin.sum_univ_three]
    refine Eq.trans ?_ e
    fin_cases l <;> rfl
  · rw [s]; exact cen
  · rw [s]; exact hh
  · rw [s]
    fin_cases l
    · exact hi
    · exact hj
    · exact absurd rfl hl

/-! ## Vertices over the feet of the altitudes -/

/-- A hidden point next to the kite. The numbers `u X`, `u Y` are its coordinates times `u`. -/
theorem hidden {u r s α κ τ σ X Y h : ℝ} (u0 : 0 < u) (r0 : 0 < r) (e : r + s = u) (s0 : 0 < s) (a0 : 0 < α) (a1 : α < 1) (k0 : 0 < κ) (k1 : κ < τ) (hτ : τ = s * σ) (σ1 : σ < 1) (h1 : 1 < h)
    (hX : u * X = r + α * κ ∨ u * X = -r + α * κ) (hY : u * Y = r + α * τ) : |X| < Y ∧ Y + (h - 1) * |X| < h := by
  have b1 := mul_pos a0 k0
  have b2 := mul_lt_mul_of_pos_left k1 a0
  have b3 := mul_lt_mul_of_pos_right a1 (k0.trans k1)
  have b4 := mul_lt_mul_of_pos_left σ1 s0
  have A : |X| < Y := by
    refine abs_lt.2 ⟨lt_of_mul_lt_mul_left (a := u) ?_ u0.le, lt_of_mul_lt_mul_left (a := u) ?_ u0.le⟩ <;> rcases hX with k | k <;> linarith
  have B : Y < 1 := lt_of_mul_lt_mul_left (a := u) (by linarith) u0.le
  have := mul_lt_mul_of_pos_left (A.trans B) (sub_pos.2 h1)
  exact ⟨A, by linarith⟩

/-- An instance. -/
example : |(1 / 2 : ℝ)| < 3 / 5 ∧ (3 / 5 : ℝ) + (2 - 1) * |1 / 2| < 2 := by
  refine hidden (u := 2 / 3) (r := 1 / 4) (s := 5 / 12) (α := 1 / 2) (κ := 1 / 6) (τ := 3 / 10) (σ := 18 / 25) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) ?_ <;> norm_num

/-- **The kite for the largest and the smallest piercing number.** All conditions of `RightAngledTipWithAKiteIsRupert` follow from `Bounds`. The numbers `s l` are `R l * (1 - c l)`. -/
theorem isRupert_of_bounds {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {W R c s : Fin 3 → ℝ} {ω : ℝ} (hq : Coordinates x q) (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0)
    (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (W0 : ∀ l, 0 < W l) (hω : ∀ l, W l * c l = ω) (hR : ∀ l, R l = ∑ m, q l m - 1) (diag : ∀ l, q l l = R l * c l) (hs : ∀ l, s l = R l * (1 - c l))
    (row : ∀ l m, l ≠ m → q l m * (1 - c l) = c m * (1 + s l)) (s0 : ∀ l, 0 < s l) (s1 : ∀ l, s l < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (B : Bounds (c i) (c j) (c k) (s k)) (lt : c j < c i) :
    IsRupert (Finset.univ.image x) := by
  have p0 := B.p0
  have q0 := B.q0
  have k0 := q0.trans_le B.qs
  have one := B.one
  have σ0 := s0 k
  have u : 0 < 1 - c i := by linarith
  have v : 0 < 1 - c j := by linarith
  have w : 0 < 1 - c k := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (c i - c j) / s k := ⟨_, rfl⟩
  have κσ : κ * s k = c i - c j := by rw [hκ, div_mul_cancel₀ _ σ0.ne']
  have κ0 : 0 < κ := by rw [hκ]; exact div_pos (sub_pos.2 lt) σ0
  have κ1 : κ < c k * s k := by rw [hκ, div_lt_iff₀ σ0]; linarith [B.side]
  have R0 : 0 < R k := pos_of_mul_pos_left (hs k ▸ σ0) w.le
  have ω0 : 0 < ω := hω i ▸ mul_pos (W0 i) p0
  have inv : ∀ l, 0 < c l → 1 / W l = c l / ω := fun l h => by rw [← hω l]; field_simp [(W0 l).ne', h.ne']
  have κR : κ * R k * (1 - c k) = c i - c j := by rw [mul_assoc, ← hs, κσ]
  have g0 : 0 < c i - c j + κ := by linarith
  have h1 : 1 < 1 + R k * (c k * s k) := by linarith [mul_pos R0 (mul_pos k0 σ0)]
  have r1 := row k i hik.symm
  have r2 := row k j hjk.symm
  have T : c i - c j + κ < 1 - c k - c k * s k := by
    refine lt_of_mul_lt_mul_right (a := s k) ?_ σ0.le
    linarith [B.tip]
  have Y1 : 1 - c k - c k * s k < 1 := by linarith [mul_pos k0 σ0]
  refine rightAngledTipWithAKiteIsRupert x q W hq hperp hW (fun l => (W0 l).ne') i j k hij hjk hik (c i - c j + κ) (1 - c k - c k * s k) (1 + R k * (c k * s k)) g0.ne' ?_ ?_ ?_ h1 ?_ ?_ ?_
  · rw [← hR]
    refine mul_right_cancel₀ w.ne' ?_
    linear_combination r1 - r2 + (c i - c j) * hs k - κR
  · have e : ∀ a : ℝ, ∀ l, 0 < c l → a / W l = a * (c l / ω) := fun a l h => by rw [← inv l h]; ring
    rw [e _ i p0, e _ j q0, e _ k k0]
    have : c k * (1 + s k) * ((1 + (c i - c j + κ)) * c j - (1 - (c i - c j + κ)) * c i) = (1 - c k - c k * s k) * (c i - c j + κ) * c k := by
      linear_combination c k * κσ + c k * (1 + s k) * (c i - c j + κ) * one
    linear_combination this / ω
  · rw [← hR]
    refine mul_right_cancel₀ w.ne' ?_
    linear_combination -r1 - r2 - (1 + s k) * one - (1 - c k) * hs k
  · rw [abs_of_pos g0]
    exact ⟨T, by linarith [mul_lt_mul_of_pos_left (T.trans Y1) (sub_pos.2 h1)]⟩
  · rw [← hR]
    refine hidden (u := 1 - c i) (r := c j) (s := c k) (α := s i) (κ := κ) (τ := c k * s k) (σ := s k) u q0 (by linarith) k0 (s0 i) (s1 i) κ0 κ1 rfl (s1 k) h1 (.inl ?_) ?_
    · linear_combination row i j hij - (1 - c i) * diag i - (κ - c j) * hs i
    · linear_combination row i j hij + (1 - c i) * diag i + (c j - c k * s k) * hs i + R i * (1 - c i) * one
  · rw [← hR]
    refine hidden (u := 1 - c j) (r := c i) (s := c k) (α := s j) (κ := κ) (τ := c k * s k) (σ := s k) v p0 (by linarith) k0 (s0 j) (s1 j) κ0 κ1 rfl (s1 k) h1 (.inr ?_) ?_
    · linear_combination -row j i hij.symm + (1 - c j) * diag j - (κ + c i) * hs j
    · linear_combination row j i hij.symm + (1 - c j) * diag j + (c i - c k * s k) * hs j + R j * (1 - c j) * one

/-- The smallest, the middle and the largest of three numbers. -/
theorem exists_order (c : Fin 3 → ℝ) : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c j ≤ c k ∧ c k ≤ c i := by
  rcases le_total (c 0) (c 1) with a | a <;> rcases le_total (c 1) (c 2) with b | b <;> rcases le_total (c 0) (c 2) with d | d
  · exact ⟨2, 0, 1, by decide, by decide, by decide, a, b⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, a, b⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, d, b⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, d, a⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, a, d⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, b, d⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, b, a⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, b, a⟩

theorem _root_.MinimalityExtra.verticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric : VerticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric := by
  intro x q R c hF hq hR hc B hperp one feet hN
  have hL : ¬ IsLocallyRupert (Finset.univ.image x) := fun h => hN h.isRupert
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have N := H.nums
  have R0 : ∀ l, 0 < R l := fun l => by rw [hR]; exact N.height l
  have c0 : ∀ l, 0 < c l := fun l => by rw [hc]; exact div_pos (N.pos l l) (R0 l)
  have diag : ∀ l, q l l = R l * c l := fun l => by rw [hc, mul_div_cancel₀ _ (R0 l).ne']
  have sum : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → c i + c j + c k = 1 := fun hij hjk hik => by rw [← sum_three c hij hjk hik]; exact one
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k := by decide
  have c1 : ∀ l, 0 < 1 - c l := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := (by decide : ∀ l : Fin 3, ∃ m, l ≠ m) l
    obtain ⟨n, h1, h2⟩ := third l m hm
    linarith [sum hm h1 h2, c0 m, c0 n]
  obtain ⟨s, hs⟩ : ∃ s : Fin 3 → ℝ, ∀ l, s l = R l * (1 - c l) := ⟨_, fun _ => rfl⟩
  have s0 : ∀ l, 0 < s l := fun l => by rw [hs]; exact mul_pos (R0 l) (c1 l)
  have two : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → q i j + q i k = 1 + s i := fun {i j k} hij hjk hik => by
    have := hR i
    rw [sum_three (q i) hij hjk hik] at this
    linarith [hs i, diag i]
  have row : ∀ l m, l ≠ m → q l m * (1 - c l) = c m * (1 + s l) := fun l m h => by
    obtain ⟨n, h1, h2⟩ := third l m h
    linear_combination -q l m * sum h h1 h2 + feet l m n h h1 h2 + c m * two h h1 h2
  -- the bounds for `s i`
  have up : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → s i * c j < c k := fun {i j k} hij hjk hik => by
    linarith [mul_lt_mul_of_pos_right (B i j hij) (c1 i), row i j hij, sum hij hjk hik]
  have lo : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → c k ≤ s i * (1 - c k) := fun {i j k} hij hjk hik => by
    have a := mul_le_mul_of_nonneg_right (altitudesForCoordinatesBelowOne x q hF hq B hperp hL i j hij) (c1 i).le
    linarith [row i j hij, congrArg (· * (1 - c i)) (diag i), congrArg (c i * ·) (hs i), congrArg (s i * ·) (sum hij hjk hik), sum hij hjk hik]
  have s1 : ∀ l, s l < 1 := fun l => by
    obtain ⟨m, hm⟩ : ∃ m, l ≠ m := (by decide : ∀ l : Fin 3, ∃ m, l ≠ m) l
    obtain ⟨n, h1, h2⟩ := third l m hm
    rcases le_total (c m) (c n) with a | a
    · exact lt_of_mul_lt_mul_right (by linarith [up h2 h1.symm hm]) (c0 n).le
    · exact lt_of_mul_lt_mul_right (by linarith [up hm h1 h2]) (c0 m).le
  have len : ∀ {j k : Fin 3}, j ≠ k → ‖![x 0, x 1, x 2] j - x 6‖ ^ 2 * c j = ‖![x 0, x 1, x 2] k - x 6‖ ^ 2 * c k := fun {j k} hjk => by
    obtain ⟨i, h1, h2⟩ := third j k hjk
    exact AltitudeFeet.products_eq (W := fun l => ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) H hL B (fun i => by rw [hc, hR]) hperp (fun _ => rfl) one h2.symm hjk h1.symm
  obtain ⟨i, j, k, hij, hjk, hik, jk, ki⟩ := exists_order c
  rcases (jk.trans ki).lt_or_eq with lt | eq
  · refine (hN ?_).elim
    refine isRupert_of_bounds (W := fun l => ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (R := R) (c := c) (s := s) (ω := ‖![x 0, x 1, x 2] 0 - x 6‖ ^ 2 * c 0) hq hperp (fun _ => rfl) (length_pos H fun _ => rfl) (fun l => ?_) hR diag hs row s0 s1 hij hjk hik
      ⟨c0 j, jk, ki, sum hij hjk hik, lo hjk.symm hij.symm hik.symm, up hik.symm hij hjk.symm⟩ lt
    by_cases h : l = 0
    · rw [h]
    · exact len h
  · have all : ∀ l m, c l = c m := by
      have e1 : c k = c i := le_antisymm ki (eq ▸ jk)
      have e : ∀ l, c l = c i := fun l => by
        have : l = i ∨ l = j ∨ l = k := (by decide : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l = i ∨ l = j ∨ l = k) i j k l hij hjk hik
        rcases this with rfl | rfl | rfl
        exacts [rfl, eq, e1]
      exact fun l m => (e l).trans (e m).symm
    have S := (verticesOverTheFeetOfTheAltitudesOfNopert x q R c s hF hq hR hc B hperp one feet hs hL).2.1
    intro l m
    have sR : s l = s m := by
      rcases le_total (s l) (s m) with h | h
      · exact (S m l (all l m).le h).2
      · exact (S l m (all m l).le h).2.symm
    have Rl : R l = R m := mul_right_cancel₀ (c1 l).ne' (by rw [← hs, sR, hs, all l m])
    refine ⟨?_, by rw [diag, diag, Rl, all l m]⟩
    by_cases h : l = m
    · rw [h]
    · have e := len h
      rw [all l m] at e
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mul_right_cancel₀ (c0 m).ne' e)

/-! ## An example -/

/-- A solid with three vertices over the feet of the altitudes and different heights. The lengths of the edges at the tip are 40, 41, 42. The plane of `x 0`, `x 1`, `x 2` divides the edges to `x 3`, `x 4`, `x 5`, and the coordinates off the diagonal are `D l * c m` with `D = (7 / 3, 37 / 16, 16 / 7)`. -/
noncomputable def example34 : Fin 7 → ℝ³ := ![!₂[40, 0, 0], !₂[0, 41, 0], !₂[0, 0, 42], !₂[812496958959 / 73010608450, 67502400 / 2119321, 65895200 / 2119321], !₂[137144385 / 4238642, 811375658100 / 73076307401, 65306850 / 2119321], !₂[67777920 / 2119321, 66124800 / 2119321, 1597524229600 / 146023336221], !₂[0, 0, 0]]

/-- The coordinates of `example34`. -/
noncomputable def exampleCoordinates : Fin 3 → Fin 3 → ℝ := ![![812496958959 / 2920424338000, 1646400 / 2119321, 4706800 / 6357963], ![27428877 / 33909136, 811375658100 / 2996128603441, 1554925 / 2119321], ![1694448 / 2119321, 1612800 / 2119321, 798762114800 / 3066490060641]]

/-- The piercing numbers of `example34`. Their sum is 1. -/
noncomputable def examplePiercing : Fin 3 → ℝ := ![741321 / 2119321, 705600 / 2119321, 672400 / 2119321]

/-- The heights of `x 3`, `x 4`, `x 5` over the plane of `x 0`, `x 1`, `x 2`, in units of the height of the tip. -/
noncomputable def exampleHeights : Fin 3 → ℝ := ![3288037 / 4134000, 18398541 / 22619536, 1187927 / 1446921]

theorem example_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal example34 s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[-34450 / 741321, 1 / 41, 1 / 42], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 40, -34481 / 705600, 1 / 42], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 40, 1 / 41, -68901 / 1344800], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 40, 527646097 / 108447236100, 142213675253 / 31967917234400], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1435828300 / 251094565659, 1 / 41, 91135756263 / 17764513488800], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[15219424350 / 2465558607841, 55413139303 / 9240344574300, 1 / 42], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[523878083950 / 39001906747881, 704858774507 / 51971606850240, 6666864372381 / 495262307909600], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [example34, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩

theorem example_coordinates : Coordinates example34 exampleCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [example34, exampleCoordinates] <;> norm_num

theorem example_below : ∀ i l, i ≠ l → exampleCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCoordinates]; norm_num)

theorem example_perp : ∀ i j, i ≠ j → ⟪![example34 0, example34 1, example34 2] i - example34 6, ![example34 0, example34 1, example34 2] j - example34 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [example34, PiLp.inner_apply, Fin.sum_univ_three]

theorem example_heights : ∀ i, exampleHeights i = ∑ j, exampleCoordinates i j - 1 := by
  intro i; rw [Fin.sum_univ_three]; fin_cases i <;> simp [exampleHeights, exampleCoordinates] <;> norm_num

theorem example_piercing : ∀ i, examplePiercing i = exampleCoordinates i i / exampleHeights i := by
  intro i; fin_cases i <;> simp [examplePiercing, exampleHeights, exampleCoordinates] <;> norm_num

theorem example_sum : ∑ l, examplePiercing l = 1 := by
  rw [Fin.sum_univ_three]; simp [examplePiercing]; norm_num

theorem example_feet : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → exampleCoordinates i j * examplePiercing k = exampleCoordinates i k * examplePiercing j := by
  intro i j k hij hjk hik
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp [exampleCoordinates, examplePiercing]; norm_num)

/-- The lengths at the tip are not equal, so the solid is not in the family of the Septopert. -/
theorem example_isRupert : IsRupert (Finset.univ.image example34) := by
  by_contra hN
  have k := (verticesOverTheFeetOfTheAltitudesAreRupertOrSymmetric _ _ _ _ example_faces example_coordinates example_heights example_piercing example_below example_perp example_sum example_feet hN 0 1).1
  have k2 := congrArg (· ^ 2) k
  simp [example34, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at k2

/-- The first conclusion of `VerticesOverTheFeetOfTheAltitudesOfNopert` is true for this solid, for all six orders. The altitudes satisfy the inequality of `AltitudesForCoordinatesBelowOne`, too. So these statements do not show that it is Rupert. -/
theorem example_old : (∀ i j k, i ≠ j → j ≠ k → i ≠ k → exampleHeights k * (1 - examplePiercing k) * examplePiercing k < exampleHeights j * (1 - examplePiercing j) * examplePiercing j →
      examplePiercing j * (exampleHeights i * (1 - examplePiercing i) + exampleHeights j * (1 - examplePiercing j) - exampleHeights k * (1 - examplePiercing k)) ≤
        examplePiercing k * (exampleHeights i * (1 - examplePiercing i) + exampleHeights k * (1 - examplePiercing k) - exampleHeights j * (1 - examplePiercing j))) ∧
    (∀ j k, examplePiercing k ≤ examplePiercing j → exampleHeights k * (1 - examplePiercing k) ≤ exampleHeights j * (1 - examplePiercing j) → k = j) ∧
    (¬ ∃ D : ℝ, ∀ i l, i ≠ l → exampleCoordinates i l = D * examplePiercing l) ∧ ∀ i l, i ≠ l → 1 ≤ exampleCoordinates i i + exampleCoordinates i l := by
  refine ⟨fun i j k hij hjk hik => ?_, fun j k => ?_, fun ⟨D, h⟩ => ?_, fun i l h => ?_⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp [exampleHeights, examplePiercing]; norm_num)
  · fin_cases j <;> fin_cases k <;> first | exact fun _ _ => rfl | (simp [exampleHeights, examplePiercing]; norm_num)
  · have a := h 0 1 (by decide)
    have b := h 2 1 (by decide)
    rw [← b] at a
    simp [exampleCoordinates] at a
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCoordinates]; norm_num)

/-- A solid for `RightAngledTipWithAKiteIsRupert`. The lengths of the edges at the tip are 10, 11, 12, and the coordinates of `x 3`, `x 4`, `x 5` are tenths. The sum of the piercing numbers is less than 1, so the tip is not straight over the orthocenter. -/
noncomputable def exampleKite : Fin 7 → ℝ³ := ![!₂[10, 0, 0], !₂[0, 11, 0], !₂[0, 0, 12], !₂[3, 77 / 10, 42 / 5], !₂[9, 33 / 10, 42 / 5], !₂[9, 44 / 5, 6 / 5], !₂[0, 0, 0]]

/-- The kite has the corners `x 2`, `x 0`, `x 5`, `x 1`, and `g = 1 / 8`. -/
theorem exampleKite_isRupert : IsRupert (Finset.univ.image exampleKite) := by
  refine rightAngledTipWithAKiteIsRupert exampleKite ![![3 / 10, 7 / 10, 7 / 10], ![9 / 10, 3 / 10, 7 / 10], ![9 / 10, 4 / 5, 1 / 10]] ![100, 121, 144] (fun i => ?_) (fun i j h => ?_) (fun l => ?_) (fun l => ?_) 0 1 2 (by decide) (by decide) (by decide)
    (1 / 8) (1908 / 4933) (68597 / 49330) (by norm_num) ?_ ?_ ?_ (by norm_num) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleKite] <;> norm_num
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleKite, PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases l <;> simp [exampleKite, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] <;> norm_num
  · fin_cases l <;> simp
  all_goals simp [Fin.sum_univ_three, abs_lt]
  all_goals norm_num [abs_of_pos, abs_of_neg]

end MinimalityExtra.AltitudeFeetKite
