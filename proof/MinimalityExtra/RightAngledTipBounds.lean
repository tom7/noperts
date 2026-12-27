module

public import MinimalityExtra.RightAngledTip

/-!
# Right angles at the tip: a seventh test, and bounds for the piercing numbers

Proofs of `TwoSidesWithACommonCornerSlideNextToARightAngledTip`, `SixProductsOfRightAngledSolidThatIsNotLocallyRupert` and `PiercingNumbersOfRightAngledSolidThatIsNotLocallyRupert`.

- `price`, `case1`, `case2`: the inequalities for the six products. `test`: the test with `r = 3 / 5` succeeds if the smallest piercing number is at most `.22`.
- `side_left`: a side of the outline, given by the normals of its two faces, has all vertices on its left.
- `outline`, `corner`: the quadrilateral shadow, and the motion for which the two sides at one corner slide.
- `two`: the ends of the front diagonal of a quadrilateral shadow are higher. This is `2 c i + c j ≤ 1` for right angles and equal lengths, but the lemma is for all angles and lengths.
- `Nums`, `Good`: what we know about the piercing numbers and the other coordinates, divided by the heights. `Good.pos`: all products are positive.
- `exampleCorner`, `exampleM18`: the conditions can hold together. -/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.RightAngledTipBounds

open ThreefoldEdge ThreefoldFace RightAngledTip
open TipPiercing hiding comb

/-! ## Inequalities for real numbers -/

/-- The view from the end of an edge at the tip, without the smaller terms. -/
theorem row3 {p q α t : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ α) (ht : t ≤ q) (h : q * (1 - p + α) ≤ t * p + α * (1 - q + t)) : q * (1 - 2 * p) ≤ α * (1 - q) := by
  linarith [mul_nonneg ha (sub_nonneg.2 ht), mul_nonneg hp (sub_nonneg.2 ht)]

/-- **The price of a product that is not positive**: `t` is small. -/
theorem price {p q α h t β : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : 2 * p + q ≤ 1) (h2 : 2 * q + p ≤ 1) (ha : 0 < α) (hh : 0 ≤ h) (ht : 0 ≤ t) (hβ : β ≤ q) (hK : 0 < 1 + α - h)
    (hr : p * (1 - 2 * q) ≤ β * (1 - p)) (hb0 : 0 ≤ β)
    (hg : (p ^ 2 + (1 - p + α) ^ 2 + α ^ 2) * (1 - q + β + t) ≤ (p * (1 - q + β) + (1 - p + α) * q + α * β) * (1 + α - h)) :
    (p ^ 2 + (1 - p) ^ 2) * t < 2 * q * (1 - p - p ^ 2) - (1 - 2 * p) := by
  have b0 : 0 < 1 - q + β := by linarith
  have p2 : 0 < 1 - 2 * p := by linarith
  have p3 : 0 < 1 - 2 * p ^ 2 := by nlinarith only [hp, hq, h1]
  have C0 : 0 ≤ p ^ 2 + (1 - p) ^ 2 := by positivity
  -- the lower bound of the left side
  have k1 : (1 + α - h) * (p ^ 2 + (1 - p) ^ 2 + (1 - 2 * p ^ 2) * α + (p ^ 2 + (1 - p) ^ 2) * h) ≤ p ^ 2 + (1 - p + α) ^ 2 + α ^ 2 := by
    have : 0 ≤ (1 + 2 * p ^ 2) * α ^ 2 + 2 * (p * (1 - 2 * p)) * (h * α) + (p ^ 2 + (1 - p) ^ 2) * h ^ 2 := by positivity
    linarith
  have k2 := (mul_le_mul_of_nonneg_right k1 (add_pos_of_pos_of_nonneg b0 ht).le).trans hg
  have k3 : (p ^ 2 + (1 - p) ^ 2 + (1 - 2 * p ^ 2) * α + (p ^ 2 + (1 - p) ^ 2) * h) * (1 - q + β + t) ≤ p * (1 - q + β) + (1 - p + α) * q + α * β := by
    refine le_of_mul_le_mul_left ?_ hK
    linarith
  have a1 : 0 < α * ((1 - 2 * q) - 2 * p ^ 2 * (1 - q + β)) := by
    refine mul_pos ha ?_
    have := mul_nonneg (sq_nonneg p) (sub_nonneg.2 hβ)
    have := mul_pos hp p2
    linarith
  have a2 := mul_nonneg p2.le (sub_nonneg.2 hr)
  have a3 := mul_nonneg (mul_nonneg p3.le ha.le) ht
  have a4 := mul_nonneg (mul_nonneg C0 hh) (add_pos_of_pos_of_nonneg b0 ht).le
  linarith

theorem F_le_p {p q : ℝ} (hp : 0 < p) (h1 : 2 * p < 1) (h2 : 2 * q + p ≤ 1) : 2 * q * (1 - p - p ^ 2) - (1 - 2 * p) ≤ p ^ 3 := by
  have : 0 ≤ 1 - p - p ^ 2 := by nlinarith
  linarith [mul_nonneg (sub_nonneg.2 h2) this]

theorem F_le_q {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : 2 * p + q ≤ 1) (h3 : 3 * q ≤ 1) : 2 * q * (1 - p - p ^ 2) - (1 - 2 * p) ≤ q ^ 3 := by
  have a : 0 ≤ q * ((1 - 3 * q) * (1 - q)) := mul_nonneg hq.le (mul_nonneg (by linarith) (by linarith))
  have b : 0 ≤ 1 - q * (1 + (1 - q) / 2 + p) := by nlinarith
  linarith only [a, mul_nonneg (by linarith only [h1] : 0 ≤ 1 - q - 2 * p) b]

/-- The lower bound for `t` from the face at the end of the first edge. -/
theorem lower {q s t e m n : ℝ} (hq : 0 < q) (hs : 0 < s) (h1 : 2 * s + q ≤ 1) (hn : 0 < n) (ht : 0 ≤ t) (htq : t ≤ q) (he : 0 ≤ e)
    (e1 : t = q * m + (1 - q + t) * n) (e2 : e = (1 - s + e) * m + s * n) (hr : q * (1 - 2 * s) ≤ e * (1 - q)) : 2 * q ^ 3 < t * (1 + q ^ 2) := by
  have q1 : 0 < 1 - q := by linarith
  have s1 : 0 < 1 - s := by linarith
  have a : 0 < t * (1 - s + e) - q * e := by
    have k : 0 < n * ((1 - q - s) + (1 - q) * e + t * (1 - s) + t * e) := by
      have : 0 < 1 - q - s := by linarith
      positivity
    refine lt_of_lt_of_eq k ?_
    linear_combination (1 - s + e) * (-e1) + q * e2
  have b : q * (1 - 2 * s) * (q - t) < t * ((1 - s) * (1 - q)) := by
    have k1 := mul_pos q1 a
    have k2 := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 htq)
    linarith
  have c : 2 * q * (1 - s) ≤ (1 - 2 * s) * (1 + q) := by linarith
  have d : (1 - s) * (2 * q ^ 2 * (q - t)) < (1 - s) * (t * (1 - q ^ 2)) := by
    have k1 := mul_lt_mul_of_pos_right b (by linarith : 0 < 1 + q)
    have k2 := mul_le_mul_of_nonneg_left c (mul_nonneg hq.le (sub_nonneg.2 htq))
    linarith
  linarith [lt_of_mul_lt_mul_left d s1.le]

/-- The first case. -/
theorem case1 {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (h1 : 2 * p + q ≤ 1) (h2 : 2 * q + p ≤ 1) (hl : 2 * q ^ 3 < t * (1 + q ^ 2))
    (hF : (p ^ 2 + (1 - p) ^ 2) * t < 2 * q * (1 - p - p ^ 2) - (1 - 2 * p)) : False := by
  have C0 : 0 < p ^ 2 + (1 - p) ^ 2 := by linarith only [hp, hq, h1, sq_nonneg (2 * p - 1)]
  have G0 : 0 < 1 + q ^ 2 := by positivity
  have k1 := mul_lt_mul_of_pos_left hl C0
  have k2 := mul_lt_mul_of_pos_right hF G0
  rcases le_total p q with h | h
  · have k3 := mul_le_mul_of_nonneg_right (F_le_p hp (by linarith) h2) G0.le
    have k4 : 0 ≤ q ^ 3 * ((1 - p) * (1 - 3 * p)) := mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have k5 : 0 ≤ (q - p) * (q ^ 2 + q * p + p ^ 2 + p ^ 2 * q ^ 2) := mul_nonneg (sub_nonneg.2 h) (by positivity)
    linarith
  · have k3 := mul_le_mul_of_nonneg_right (F_le_q hp hq h1 (by linarith)) G0.le
    have k4 : 0 ≤ q ^ 3 * ((1 - q - 2 * p) * (1 + q - 2 * p)) := mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    linarith

/-- The second case. -/
theorem case2 {p q s t β : ℝ} (hp : 0 < p) (hs : 0 < s) (h1 : 2 * q + p ≤ 1) (h2 : 2 * q + s ≤ 1) (p1 : 2 * p < 1) (s1 : 2 * s < 1)
    (ht : (p ^ 2 + (1 - p) ^ 2) * t < p ^ 3) (hβ : (s ^ 2 + (1 - s) ^ 2) * β < s ^ 3) (r1 : s * (1 - 2 * q) ≤ t * (1 - s)) (r2 : p * (1 - 2 * q) ≤ β * (1 - p)) : False := by
  have key : ∀ {a b c : ℝ}, 0 < a → 0 < b → 2 * a < 1 → 2 * b < 1 → 2 * q + b ≤ 1 → (a ^ 2 + (1 - a) ^ 2) * c < a ^ 3 → b * (1 - 2 * q) ≤ c * (1 - b) → b ^ 2 < 2 * (a ^ 3 * (1 - b)) := by
    intro a b c ha hb a1 b1 hq h k
    have k1 : b ^ 2 ≤ c * (1 - b) := by linarith [mul_nonneg hb.le (sub_nonneg.2 hq)]
    have c0 : 0 < c := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) k1) (by linarith)
    have k2 := mul_lt_mul_of_pos_right h (by linarith : 0 < 1 - b)
    have k3 := mul_nonneg (mul_nonneg (sq_nonneg (1 - 2 * a)) c0.le) (by linarith : 0 ≤ 1 - b)
    linarith
  have a1 := key hp hs p1 s1 h2 ht r1
  have a2 := key hs hp s1 p1 h1 hβ r2
  have a3 := mul_lt_mul'' a1 a2 (sq_nonneg _) (sq_nonneg _)
  have b1 : p * (1 - p) ≤ 1 / 4 := by linarith [sq_nonneg (2 * p - 1)]
  have b2 : s * (1 - s) ≤ 1 / 4 := by linarith [sq_nonneg (2 * s - 1)]
  have b3 := mul_le_mul b1 b2 (mul_nonneg hs.le (by linarith)) (by norm_num)
  have b4 := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ 4 * (p ^ 2 * s ^ 2))
  have : 0 < p ^ 2 * s ^ 2 := by positivity
  linarith only [a3, b4, this]

/-- The third inequality of the test. -/
theorem test_three {q β : ℝ} (q0 : 0 < q) (hq : q ≤ 11 / 39) (hβ : β ≤ q) (rb : q * (1 - 2 * q) ≤ β) :
    β * (1 - q + β + 3 / 5 * (q - β)) < (3 / 5 * (1 - q + β) - q) * (1 - q + β) := by
  obtain ⟨z, hz⟩ : ∃ z, z = q - β := ⟨_, rfl⟩
  have z0 : 0 ≤ z := by linarith
  have z1 : z ≤ 4 / 25 := by linarith [mul_nonneg q0.le (sub_nonneg.2 hq)]
  obtain rfl : β = q - z := by linarith only [hz]
  linarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 z1), sq_nonneg z]

/-- The estimate that needs `p ≤ .22`. -/
theorem test_small {p q K : ℝ} (hpq : p ≤ q) (q0 : 0 < q) (hq : q ≤ 11 / 39) (hp' : p ≤ 11 / 50) (rK : K * (1 - q) ≤ p * (1 + q) - q) :
    173 / 100 * K < 2 / 5 * (3 / 5 - q - 14 / 5 * (p * q) * (1 - q)) := by
  have q1 : 0 < 1 - q := by linarith
  refine lt_of_mul_lt_mul_right ?_ q1.le
  have qq : 0 ≤ q * (1 - q) := by positivity
  refine lt_of_le_of_lt (by linarith : _ ≤ 173 / 100 * (p * (1 + q) - q)) ?_
  rcases le_total q (11 / 50) with h | h
  · have a1 := mul_nonneg (sub_nonneg.2 hpq) (by linarith : 0 ≤ 1 + q)
    have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hpq) qq) q1.le
    have b0 := mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 39 / 50 - q)
    have b1 := mul_nonneg (sub_nonneg.2 h) qq
    have b2 : 27 / 100 ≤ 3 / 5 - q - 14 / 5 * (q * q) * (1 - q) := by linarith only [q0, h, b0, b1]
    have b3 := mul_le_mul b2 (by linarith only [h] : 39 / 50 ≤ 1 - q) (by norm_num) (by linarith only [q0, h, b0, b1])
    have b4 := mul_nonneg (sub_nonneg.2 h) (by linarith only [q0, h] : 0 ≤ 11 / 50 + q)
    linarith only [q0, h, a1, a2, b3, b4]
  · have a1 := mul_nonneg (sub_nonneg.2 hp') (by linarith : 0 ≤ 1 + q)
    have a2 := mul_nonneg (mul_nonneg (sub_nonneg.2 hp') qq) q1.le
    linarith [sq_nonneg (q - 11 / 50), mul_nonneg (sq_nonneg (q - 11 / 50)) q1.le]

/-- The left side of the last inequality. -/
theorem test_left {p q α β m : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hp' : p ≤ 11 / 50) (ha : 0 < α) (rα : q * (1 - 2 * p) ≤ α * (1 - q)) (m0 : 0 < m) (B : β * (3 / 5 - q) ≤ q * m) :
    (3 / 5 - q) * ((1 - p + α - 3 / 5 * p) * β + m * α) ≤ m * α * (69 / 40 - q) := by
  have a1 : (1 - q) * (1 - 8 / 5 * p) ≤ (1 - 2 * p) * (9 / 8 - q) := by
    linarith [mul_nonneg hp.le (sub_nonneg.2 hpq), mul_nonneg hp.le (sub_nonneg.2 hp'), mul_nonneg (sub_nonneg.2 hp')
      (by linarith only [hp, hp'] : 0 ≤ 39 / 50 - p)]
  have a2 : q * (1 - 8 / 5 * p) ≤ α * (9 / 8 - q) := by
    refine le_of_mul_le_mul_right ?_ (by linarith only [hp, hp'] : 0 < 1 - 2 * p)
    have b1 := mul_le_mul_of_nonneg_right rα (by linarith only [hp, hp'] : 0 ≤ 1 - 8 / 5 * p)
    have b2 := mul_le_mul_of_nonneg_left a1 ha.le
    linarith only [b1, b2]
  have a3 := mul_le_mul_of_nonneg_right B (by linarith only [hp, hp', ha] : 0 ≤ 1 - p + α - 3 / 5 * p)
  have a4 := mul_le_mul_of_nonneg_left a2 m0.le
  linarith only [a3, a4]

/-- The right side of the last inequality. Here `D` is a determinant, and `J` is the other term. -/
theorem test_right {p q β m D J : ℝ} (hp : 0 < p) (q0 : 0 < q) (q6 : 0 < 3 / 5 - q) (m0 : 0 < m) (hb : 0 < β) (A : J ≤ p * (2 / 5 + 4 / 5 * q)) (B : β * (3 / 5 - q) ≤ q * m) (C : 1 - 4 * (p * q) ≤ D) :
    m * (3 / 5 - q - 14 / 5 * (p * q) * (1 - q)) ≤ (3 / 5 - q) * (m * D - β * J) := by
  have c1 := mul_le_mul_of_nonneg_left C (mul_pos q6 m0).le
  have c2 := mul_le_mul_of_nonneg_left A (mul_pos q6 hb).le
  have c3 := mul_le_mul_of_nonneg_right B (by positivity : 0 ≤ p * (2 / 5 + 4 / 5 * q))
  have c4 : 0 ≤ m * (p * q ^ 2) := by positivity
  linarith

/-- The two sides together. -/
theorem test_both {q α m K Q X Y L : ℝ} (q6 : 0 < 3 / 5 - q) (ha : 0 < α) (m0 : 0 < m) (hK : 0 ≤ K) (Q0 : 0 ≤ Q) (E : Q * (69 / 40 - q) ≤ 173 / 100) (F : 173 / 100 * K < 2 / 5 * L)
    (hX : (3 / 5 - q) * X ≤ m * α * (69 / 40 - q)) (hY : m * L ≤ (3 / 5 - q) * Y) : K * Q * X < 2 / 5 * α * Y := by
  refine lt_of_mul_lt_mul_left ?_ q6.le
  have ma := mul_pos m0 ha
  have s1 := mul_le_mul_of_nonneg_left hX (mul_nonneg hK Q0)
  have s2 := mul_le_mul_of_nonneg_left E (mul_nonneg hK ma.le)
  have s3 := mul_lt_mul_of_pos_left F ma
  have s5 := mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ 2 / 5 * α)
  linarith only [s1, s2, s3, s5]

/-- The test with `r = 3 / 5` succeeds if the smallest number `p` is at most `.22`. -/
theorem test {p q α β K : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≤ 11 / 39) (hp' : p ≤ 11 / 50) (hqp : q * (1 - p) ≤ p) (ha : 0 < α) (hα : α ≤ p) (rα : q * (1 - 2 * p) ≤ α * (1 - q))
    (hb : 0 < β) (hβ : β ≤ q) (rβ : p * (1 - 2 * q) ≤ β * (1 - p)) (hK : 0 ≤ K) (rK : K * (1 - q) ≤ p * (1 + q) - q) :
    α < 1 - p + α - 3 / 5 * p ∧ 3 / 5 * β < 3 / 5 * (1 - q + β) - q ∧ β * (1 - q + β + 3 / 5 * (q - β)) < (3 / 5 * (1 - q + β) - q) * (1 - q + β) ∧
    K * (1 - q + β + 3 / 5 * q) * ((1 - p + α - 3 / 5 * p) * β + (3 / 5 * (1 - q + β) - q) * α) <
      2 / 5 * α * ((3 / 5 * (1 - q + β) - q) * ((1 - p + α) * (1 - q + β) - p * q) - β * (α * (1 - q + β + 3 / 5 * q) - β * (p + 3 / 5 * (1 - p + α)))) := by
  have q0 : 0 < q := hp.trans_le hpq
  have p2 : 0 < 1 - p := by linarith
  have q6 : 0 < 3 / 5 - q := by linarith
  have q2 : 0 < 1 - 2 * q := by linarith
  have rb : q * (1 - 2 * q) ≤ β := by
    refine le_of_mul_le_mul_right ?_ p2
    linarith only [rβ, mul_le_mul_of_nonneg_right hqp q2.le]
  have m0 : 0 < 3 / 5 * (1 - q + β) - q := by linarith
  have B : β * (3 / 5 - q) ≤ q * (3 / 5 * (1 - q + β) - q) := by
    linarith [mul_nonneg (sub_nonneg.2 hβ) (by linarith only [hp, hq, hp'] : 0 ≤ 3 / 5 - 8 / 5 * q)]
  have A : α * (1 - q + β + 3 / 5 * q) - β * (p + 3 / 5 * (1 - p + α)) ≤ p * (2 / 5 + 4 / 5 * q) := by
    have a1 := mul_nonneg (sub_nonneg.2 hα) (by linarith only [hp, hq, hp', hb] : 0 ≤ 1 - 2 / 5 * q + 2 / 5 * β)
    linarith only [rβ, a1, mul_pos hp hb]
  have C : 1 - 4 * (p * q) ≤ (1 - p + α) * (1 - q + β) - p * q := by linarith only [rα, rβ, mul_pos ha hb]
  have E : (1 - q + β + 3 / 5 * q) * (69 / 40 - q) ≤ 173 / 100 := by
    have := mul_nonneg (sub_nonneg.2 hβ) (by linarith only [hp, hq, hp'] : 0 ≤ 69 / 40 - q)
    linarith only [hp, hp', hβ, B, sq_nonneg (q - 7 / 240)]
  exact ⟨by linarith only [hp, hp'], by linarith only [hp, hq, hp'], test_three q0 hq hβ rb,
    test_both q6 ha m0 hK (by linarith only [hp, hq, hp', hb]) E (test_small hpq q0 hq hp' rK) (test_left hp hpq hp' ha rα m0 B)
    (test_right hp q0 q6 m0 hb A B C)⟩

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The outline of the shadow -/

/-- All vertices are on the left of a side of the outline, after a small tilt. -/
theorem side_left {u v : ℝ³} {m n : Fin 7} (h : Side x u v m n) {k : Fin 7} (h1 : k ≠ m) (h2 : k ≠ n) :
    0 < det3 (x n - x m) (x k - x m) u ∨ det3 (x n - x m) (x k - x m) u = 0 ∧ 0 < det3 (x n - x m) (x k - x m) v := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, hFv, hGv⟩ := h
  have m1 : m ∈ S ∧ m ∈ S' := Finset.mem_inter.1 (by rw [hS]; simp)
  have m2 : n ∈ S ∧ n ∈ S' := Finset.mem_inter.1 (by rw [hS]; simp)
  have eF := inner_eq hF m1.1 m2.1
  have eG := inner_eq hG m1.2 m2.2
  have lF := inner_le hF m1.1 k
  have lG := inner_le hG m1.2 k
  have ne : ⟪F, x k - x m⟫ < 0 ∨ ⟪G, x k - x m⟫ < 0 := by
    by_contra! c
    have k1 : k ∈ S := by by_contra h; exact (inner_lt hF m1.1 h).not_ge c.1
    have k2 : k ∈ S' := by by_contra h; exact (inner_lt hG m1.2 h).not_ge c.2
    have : k ∈ S ∩ S' := Finset.mem_inter.2 ⟨k1, k2⟩
    rw [hS] at this
    rcases Finset.mem_insert.1 this with h | h
    · exact h1 h
    · exact h2 (Finset.mem_singleton.1 h)
  have he : 0 < ⟪x n - x m, x n - x m⟫ := real_inner_self_pos.2 fun h0 => by rw [h0] at hd; simp [det3] at hd
  have key : ∀ y : ℝ³, det3 F G (x n - x m) * det3 (x n - x m) (x k - x m) y = ⟪x n - x m, x n - x m⟫ * (⟪F, x k - x m⟫ * ⟪G, y⟫ - ⟪F, y⟫ * ⟪G, x k - x m⟫) := fun y => by
    rw [gram, eF, eG]; ring
  generalize ⟪F, x k - x m⟫ = a at *
  generalize ⟪G, x k - x m⟫ = b at *
  have pos : ∀ y : ℝ³, 0 < a * ⟪G, y⟫ - ⟪F, y⟫ * b → 0 < det3 (x n - x m) (x k - x m) y := fun y h =>
    pos_of_mul_pos_right (by rw [key]; exact mul_pos he h) hd.le
  have zero : ∀ y : ℝ³, a * ⟪G, y⟫ - ⟪F, y⟫ * b = 0 → det3 (x n - x m) (x k - x m) y = 0 := fun y h =>
    (mul_eq_zero.1 (by rw [key, h, mul_zero])).resolve_left hd.ne'
  rcases hFv with f1 | ⟨f1, f2⟩ <;> rcases hGv with g1 | ⟨g1, g2⟩
  · refine .inl (pos _ ?_)
    rcases ne with c | c
    · linarith [mul_pos_of_neg_of_neg c g1, mul_nonneg f1.le (neg_nonneg.2 lG)]
    · linarith [mul_nonneg_of_nonpos_of_nonpos lF g1.le, mul_pos f1 (neg_pos.2 c)]
  · rcases lG.lt_or_eq with c | c
    · exact .inl (pos _ (by rw [g1]; linarith [mul_pos f1 (neg_pos.2 c)]))
    · refine .inr ⟨zero _ (by rw [g1, c]; ring), pos _ ?_⟩
      rw [c]; linarith [mul_pos_of_neg_of_neg (ne.resolve_right (by rw [c]; exact lt_irrefl _)) g2]
  · rcases lF.lt_or_eq with c | c
    · exact .inl (pos _ (by rw [f1]; linarith [mul_pos_of_neg_of_neg c g1]))
    · refine .inr ⟨zero _ (by rw [f1, c]; ring), pos _ ?_⟩
      rw [c]; linarith [mul_pos f2 (neg_pos.2 (ne.resolve_left (by rw [c]; exact lt_irrefl _)))]
  · refine .inr ⟨zero _ (by rw [f1, g1]; ring), pos _ ?_⟩
    rcases ne with c | c
    · linarith [mul_pos_of_neg_of_neg c g2, mul_nonneg f2.le (neg_nonneg.2 lG)]
    · linarith [mul_nonneg_of_nonpos_of_nonpos lF g2.le, mul_pos f2 (neg_pos.2 c)]

/-- The three edges at the tip. -/
def edges (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := fun l => ![x 0, x 1, x 2] l - x 6

theorem inner_comb (m : ℝ³) (a b c : ℝ) : ⟪m, comb (edges x) ![a, b, c]⟫ = a * ⟪m, x 0 - x 6⟫ + b * ⟪m, x 1 - x 6⟫ + c * ⟪m, x 2 - x 6⟫ :=
  TipPiercing.comb m (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) a b c

theorem comb_inner (m : ℝ³) (a b c : ℝ) : ⟪comb (edges x) ![a, b, c], m⟫ = a * ⟪x 0 - x 6, m⟫ + b * ⟪x 1 - x 6, m⟫ + c * ⟪x 2 - x 6, m⟫ :=
  TipPiercing.comb' m (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) a b c

theorem comb_two : comb (edges x) ![0, 0, 1] = x 2 - x 6 := by simp [comb, edges]

theorem diff (H : Cap x q t f) : ∀ i j, x i - x j = comb (edges x) (cs q i) - comb (edges x) (cs q j) := by
  have h : ∀ i, x i - x 6 = comb (edges x) (cs q i) := by
    refine forall_seven ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [comb, edges, cs0]
    · simp [comb, edges, cs1]
    · simp [comb, edges, cs2]
    · exact H.a0
    · exact H.a1
    · exact H.a2
    · simp [comb, cs6]
  intro i j
  rw [← h, ← h]; abel

/-! ## Two sides with a common corner slide -/

/-- Writes out the coordinates. -/
local macro "vals" : tactic => `(tactic|
  simp only [sideHeight, ip, dd, cs0, cs1, cs2, cs3, cs4, cs5, cs6, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val])

/-- The shadow along `u` for the first and `1 - u` for the second edge is the quadrilateral `0, 1, 2, 4`. This does not depend on the angles and the lengths. -/
theorem outline (H : Solid x q t f g) (P : Pos x g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u : ℝ} (u0 : 0 < u) (u1 : u < 1)
    (h0 : u * (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 0) (h1 : q 1 1 < (1 - u) * (q 1 0 + q 1 1 + q 1 2 - 1)) :
    let U := comb (edges x) ![u, 1 - u, 0]
    Side x U (x 2 - x 6) 0 1 ∧ Side x U (x 2 - x 6) 1 2 ∧ Side x U (x 2 - x 6) 2 4 ∧ Side x U (x 2 - x 6) 4 0 := by
  intro U
  have w0 : 0 < 1 - u := sub_pos.2 u1
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, -⟩, -⟩ := H.next
  obtain ⟨⟨p00, -⟩, ⟨-, p11, -⟩, -⟩ := H.pos
  obtain ⟨m1, -, -, -, m5, m6, -⟩ := H.sides hD U (x 2 - x 6)
  have f1 : ⟪f 1, U⟫ < 0 := by
    have : q 1 1 * ⟪f 1, U⟫ < 0 := by rw [inner_comb, h2']; linarith [congrArg (· * (1 - u)) d1]
    exact (pos_iff_neg_of_mul_neg this).1 p11
  have f0 : 0 < ⟪f 0, U⟫ := by
    refine (mul_pos_iff_of_pos_left p00).1 ?_
    rw [inner_comb, H.nf0]; linarith [congrArg (· * u) d0]
  refine ⟨m1 (.inl ?_) (.inr ⟨?_, ?_⟩), ⟨f 0, t 0, _, _, H.f0, H.t0, by decide, ?_, .inl f0, .inl ?_⟩, m5 (.inl ?_) (.inl f1), m6 (.inl ?_) (.inl f1)⟩
  · rw [inner_comb, H.nf2, h3']; linarith
  · rw [inner_comb, e5, e6]; ring
  · rw [H.nt2]; norm_num
  · refine orient (p := x 2 - x 6) (q := x 0 - x 6) (inner_eq H.f0 (by decide) (by decide)) (inner_eq H.t0 (by decide) (by decide)) ?_
    have s : x 2 - x 1 = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
    rw [s, (det_comb (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) _ _ _).2.1, h1', H.nt0, e2]; linarith
  · rw [inner_comb, H.nt0, e1]; linarith
  · rw [inner_comb]; linarith [mul_pos u0 P.b20, mul_pos w0 P.b21]
  · rw [inner_comb, H.ng0]; linarith [mul_pos w0 P.b01]

/-- **The sliding sides**, for a basis of positive orientation. -/
theorem corner_aux (H : Solid x q t f g) (P : Pos x g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {W₀ W₁ W₂ u : ℝ} (hp : Perp (edges x) W₀ W₁ W₂) (hW0 : 0 < W₀) (hW1 : 0 < W₁) (hW2 : 0 < W₂)
    (l : 0 ≤ q 1 0 + q 1 1 - 1) (k1 : W₁ * W₂ < (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) * u) (k2 : (W₀ + W₁) * u < W₁)
    (h0 : u * (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 0) (h1 : q 1 1 < (1 - u) * (q 1 0 + q 1 1 + q 1 2 - 1))
    (hT : W₀ * W₁ ^ 2 * (q 1 0 + q 1 1 - 1) * (q 1 0 - u * (q 1 0 + q 1 1 + q 1 2 - 1)) * (1 - u) <
      (1 - q 1 2) * (W₁ - (W₀ + W₁) * u) * ((q 1 0 + q 1 1 + q 1 2 - 1) * W₁ * W₂ * (1 - u) + ((W₀ * W₁ + W₁ * W₂ + W₂ * W₀) * u - W₁ * W₂) * q 1 0)) :
    Opens x := by
  intro V hV
  have u0 : 0 < u := pos_of_mul_pos_right ((mul_pos hW1 hW2).trans k1) (by positivity)
  have u1 : u < 1 := by
    by_contra! c
    linarith [mul_nonneg (add_pos hW0 hW1).le (sub_nonneg.2 c)]
  obtain ⟨s1, s2, s3, s4⟩ := outline H P hD u0 u1 h0 h1
  obtain ⟨⟨R0, R1, -⟩, -, ⟨x10, -⟩, -⟩ := H.excess
  obtain ⟨⟨p00, -⟩, ⟨p10, p11, p12⟩, -⟩ := H.pos
  have y1 : q 1 2 < 1 := H.swap.lt_one P.swap
  have PP := sub_pos.2 k2
  have FF := sub_pos.2 k1
  have w0 := sub_pos.2 u1
  -- the first coordinate of `x 4` on the screen
  have X0 : 0 < q 1 0 - u * (q 1 0 + q 1 1 + q 1 2 - 1) := by
    have a := mul_lt_mul_of_pos_left h0 R1
    exact (mul_pos_iff_of_pos_right R0).1 (by linarith)
  refine anySlidingSidesNextToAViewIsLocallyRupert _ 4 (fun m => x ((![0, 1, 2, 4] : Fin 4 → Fin 7) m)) (comb (edges x) ![u, 1 - u, 0]) (x 2 - x 6) (0 : Fin 4) (1 : Fin 4) (-1) (by decide)
    (fun m => hV.mem _ ((by decide : ∀ m : Fin 4, (![0, 1, 2, 4] : Fin 4 → Fin 7) m ≠ 6) m)) ?_ ⟨?_, ?_⟩
  · change ∀ m : Fin 4, _
    intro m
    fin_cases m
    exacts [hV.left (by decide) (by decide) fun _ => side_left s1, hV.left (by decide) (by decide) fun _ => side_left s2, hV.left (by decide) (by decide) fun _ => side_left s3, hV.left (by decide) (by decide) fun _ => side_left s4]
  · change det3 (x 1 - x 0) (x 2 - x 1) _ ≠ 0
    rw [diff H.toCap, diff H.toCap 2 1, comb_sub, comb_sub, det3_comb]
    refine mul_ne_zero hD.ne' ?_
    vals; ring_nf; norm_num
  · have sv : ∀ (a b c d n m v : Fin 7), slidingVelocity (x a) (x b) (x c) (x d) (comb (edges x) ![u, 1 - u, 0]) (x n - x m) (x v) =
        slidingVelocity (comb (edges x) (cs q a)) (comb (edges x) (cs q b)) (comb (edges x) (cs q c)) (comb (edges x) (cs q d)) (comb (edges x) ![u, 1 - u, 0])
          (comb (edges x) (cs q n) - comb (edges x) (cs q m)) (comb (edges x) (cs q v)) := fun a b c d n m v => by
      simp only [slidingVelocity, heightAboveSide, diff H.toCap b a, diff H.toCap d c, diff H.toCap n m, diff H.toCap v a, diff H.toCap v c]
    have hD' : 0 < det3 (edges x 0) (edges x 1) (edges x 2) := hD
    have T := sub_pos.2 hT
    -- the other inequality for `x 4`
    have T' : 0 < q 1 2 * (W₁ - (W₀ + W₁) * u) * ((q 1 0 + q 1 1 + q 1 2 - 1) * W₁ * W₂ * (1 - u) + ((W₀ * W₁ + W₁ * W₂ + W₂ * W₀) * u - W₁ * W₂) * q 1 0) -
        W₀ * W₁ ^ 2 * (q 1 0 + q 1 1 - 1) * (1 - (q 1 0 - u * (q 1 0 + q 1 1 + q 1 2 - 1))) * (1 - u) := by
      refine (mul_pos_iff_of_pos_left (sub_pos.2 y1)).1 (lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (mul_pos p12 T) (mul_nonneg (mul_nonneg (mul_nonneg (mul_pos hW0 (pow_pos hW1 2)).le l) (sub_pos.2 h1).le) w0.le)) ?_)
      ring
    change ∀ m : Fin 4, _
    intro m
    fin_cases m
    · exact fun h => absurd rfl h
    · exact fun _ h => absurd rfl h
    · intro _ _
      change 0 < -1 * slidingVelocity (x 0) (x 1) (x 1) (x 2) _ (x 4 - x 2) (x 2) ∧ 0 < -1 * slidingVelocity (x 0) (x 1) (x 1) (x 2) _ (x 4 - x 2) (x 4)
      rw [sv, sv]
      simp only [slidingVelocity, comb_sub, det3_comb, hp.inner, hp.height]
      constructor
      · refine lt_of_lt_of_eq (mul_pos hD' (mul_pos (mul_pos (mul_pos hW0 (pow_pos hW1 2)) w0) X0)) ?_
        vals; ring
      · refine lt_of_lt_of_eq (mul_pos hD' T) ?_
        vals; ring
    · intro _ _
      change 0 < -1 * slidingVelocity (x 0) (x 1) (x 1) (x 2) _ (x 0 - x 4) (x 4) ∧ 0 < -1 * slidingVelocity (x 0) (x 1) (x 1) (x 2) _ (x 0 - x 4) (x 0)
      rw [sv, sv]
      simp only [slidingVelocity, comb_sub, det3_comb, hp.inner, hp.height]
      constructor
      · refine lt_of_lt_of_eq (mul_pos hD' T') ?_
        vals; ring
      · refine lt_of_lt_of_eq (mul_pos hD' (mul_pos p12 (mul_pos PP FF))) ?_
        vals; ring

theorem perp_neg {W₀ W₁ W₂ : ℝ} (hp : Perp (edges x) W₀ W₁ W₂) : Perp (edges fun i => -x i) W₀ W₁ W₂ := by
  have e : (edges fun i => -x i) = fun l => -edges x l := by
    funext l; fin_cases l <;> exact neg_sub' _
  rw [e]; exact hp.neg

/-- **The sliding sides**, for all bases. -/
theorem corner (H : Solid x q t f g) (P : Pos x g) {W₀ W₁ W₂ u : ℝ} (hp : Perp (edges x) W₀ W₁ W₂) (hW0 : 0 < W₀) (hW1 : 0 < W₁) (hW2 : 0 < W₂)
    (l : 0 ≤ q 1 0 + q 1 1 - 1) (k1 : W₁ * W₂ < (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) * u) (k2 : (W₀ + W₁) * u < W₁)
    (h0 : u * (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 0) (h1 : q 1 1 < (1 - u) * (q 1 0 + q 1 1 + q 1 2 - 1))
    (hT : W₀ * W₁ ^ 2 * (q 1 0 + q 1 1 - 1) * (q 1 0 - u * (q 1 0 + q 1 1 + q 1 2 - 1)) * (1 - u) <
      (1 - q 1 2) * (W₁ - (W₀ + W₁) * u) * ((q 1 0 + q 1 1 + q 1 2 - 1) * W₁ * W₂ * (1 - u) + ((W₀ * W₁ + W₁ * W₂ + W₂ * W₀) * u - W₁ * W₂) * q 1 0)) :
    Opens x := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Opens.of_neg (corner_aux H.neg ?_ ?_ (perp_neg hp) hW0 hW1 hW2 l k1 k2 h0 h1 hT)
    · constructor <;> simp only [neg_sub', inner_neg_neg]
      exacts [P.b01, P.b02, P.b10, P.b12, P.b20, P.b21]
    · simp only [neg_sub', det_neg]; linarith
  · exact corner_aux H P hD hp hW0 hW1 hW2 l k1 k2 h0 h1 hT

/-- A sum over the three indices, in another order. -/
theorem sum_three (a : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ m, a m = a i + a j + a k := by
  obtain ⟨σ, rfl, rfl, rfl⟩ := exists_perm i j k hij hjk hik
  exact (Equiv.sum_comp σ a).symm.trans (Fin.sum_univ_three _)

theorem _root_.MinimalityExtra.twoSidesWithACommonCornerSlideWithAnotherTip : TwoSidesWithACommonCornerSlideWithAnotherTip := by
  intro x q h hq hp hperp i j k hij hjk hik W R S u hW hR hS k1 k2 h0 h1 hT V hV hV'
  refine Opens.between (x := x) ?_ hV hV'
  by_contra hN
  obtain ⟨τ, f, g, H⟩ := exists_solid h hq
  subst hS
  simp only [hR, sum_three _ hij hjk hik] at h0 h1 hT
  refine six_of (N := fun x => ¬ Opens x) not_swap' not_cycle' (C := fun x q => Perp (edges x) (W i) (W j) (W k) → 0 < W i → 0 < W j → 0 < W k → u * (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 0 → q 1 1 < (1 - u) * (q 1 0 + q 1 1 + q 1 2 - 1) →
      W i * W j ^ 2 * (q 1 0 + q 1 1 - 1) * (q 1 0 - u * (q 1 0 + q 1 1 + q 1 2 - 1)) * (1 - u) <
        (1 - q 1 2) * (W j - (W i + W j) * u) * ((q 1 0 + q 1 1 + q 1 2 - 1) * W j * W k * (1 - u) + ((W i * W j + W j * W k + W k * W i) * u - W j * W k) * q 1 0) → False)
    (fun {x q τ f g} H P hN hp w0 w1 w2 h0 h1 hT => hN (corner H P hp w0 w1 w2 ?_ k1 k2 h0 h1 hT)) H (H.positive hp) hN i j k hij hjk hik ?_ ?_ ?_ ?_ h0 h1 hT
  · have := H.swap.coordinates' P.swap ((real_inner_comm _ _).trans hp.h01).le hp.h12.le hp.h02.le (not_swap' hN)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    linarith
  · refine ⟨?_, ?_, ?_, hperp i j hij, hperp i k hik, hperp j k hjk⟩ <;> rw [hW] <;> exact real_inner_self_eq_norm_sq _
  all_goals
    rw [hW]
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
    have inj := H.injective
  · fin_cases i <;> exact inj.ne (by decide)
  · fin_cases j <;> exact inj.ne (by decide)
  · fin_cases k <;> exact inj.ne (by decide)

theorem _root_.MinimalityExtra.twoSidesWithACommonCornerSlideNextToARightAngledTip : TwoSidesWithACommonCornerSlideNextToARightAngledTip := fun x q h hq hp hperp i j k hij hjk hik W R S u hW hR hS k1 k2 h0 h1 hT =>
  twoSidesWithACommonCornerSlideWithAnotherTip x q h hq hp hperp i j k hij hjk hik W R S u hW hR hS k1 k2 h0 h1 hT _ (image_between x).1 (image_between x).2

/-! ## Two piercing numbers -/

/-- The view along the point with the coordinates `1 - a - b`, `a`, `b`, where `a` and `b` are the piercing numbers of `x 4` and `x 5`, for a basis of positive orientation. The angles and the lengths are arbitrary. -/
theorem two_aux (H : Solid x q t f g) (P : Pos x g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {a b : ℝ} (ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1) (hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2)
    (hs : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1))
    (h : ⟪x 0 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ < ⟪x 1 - x 6, comb (edges x) ![1 - a - b, a, b]⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨U, hU⟩ : ∃ U, U = comb (edges x) ![1 - a - b, a, b] := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = comb (edges x) ![2, -1, -1] := ⟨_, rfl⟩
  rw [← hU] at h
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨h1', h2', h3'⟩, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  obtain ⟨⟨R0, R1, R2⟩, ⟨x01, x02⟩, -⟩ := H.excess
  have a0 : 0 < a := pos_of_mul_pos_left (by rw [ha]; exact p11) R1.le
  have b0 : 0 < b := pos_of_mul_pos_left (by rw [hb]; exact p22) R2.le
  have s0 : 0 < 1 - a - b := pos_of_mul_pos_left (p00.trans_le hs) R0.le
  have uu : 0 < ⟪U, U⟫ := by
    refine real_inner_self_pos.2 fun k => ?_
    have : ⟪t 1, U⟫ = -a := by rw [hU, inner_comb, H.nt1, e3, e4]; ring
    rw [k, inner_zero_right] at this; linarith only [a0, this]
  obtain ⟨m1, m2, m3, m4, -⟩ := H.sides hD U V
  have f0 : ⟪f 0, U⟫ < 0 ∨ ⟪f 0, U⟫ = 0 ∧ ⟪f 0, V⟫ < 0 := by
    have k : ⟪f 0, U⟫ ≤ 0 := by
      refine nonpos_of_mul_nonpos_right (a := q 0 0) ?_ p00
      rw [hU, inner_comb, H.nf0, h1']; linarith only [hs, congrArg (· * (1 - a - b)) d0]
    refine k.lt_or_eq.imp id fun k => ⟨k, ?_⟩
    rw [hV, inner_comb, H.nf0, h1']; linarith only [c0]
  have f1 : ⟪f 1, U⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : q 1 1 * ⟪f 1, U⟫ = 0)).resolve_left p11.ne'
    rw [hU, inner_comb, H.nf1, h2']; linear_combination a * d1 - ha
  have f2 : ⟪f 2, U⟫ = 0 := by
    refine (mul_eq_zero.1 (?_ : q 2 2 * ⟪f 2, U⟫ = 0)).resolve_left p22.ne'
    rw [hU, inner_comb, H.nf2, h3']; linear_combination b * d2 - hb
  refine rim4 (u := U) (v := V) H.injective (fun k => by rw [k, inner_zero_left] at uu; exact lt_irrefl _ uu) 0 1 3 2 (by decide) (m1 (.inr ⟨f2, ?_⟩) (.inl ?_)) (m2 (.inl ?_) f0) (m3 (.inl ?_) f0)
    (m4 (.inr ⟨f1, ?_⟩) (.inl ?_)) (fun k _ _ _ => absurd h k.not_gt) ?_
  · rw [hV, inner_comb, H.nf2, h3']; linarith
  · rw [hU, inner_comb, H.nt2, e5, e6]; linarith
  · rw [hU, inner_comb, H.ng1]; linarith [mul_pos s0 P.b10, mul_pos b0 P.b12]
  · rw [hU, inner_comb, H.ng2]; linarith [mul_pos s0 P.b20, mul_pos a0 P.b21]
  · rw [hV, inner_comb, H.nf1, h2']; linarith
  · rw [hU, inner_comb, H.nt1, e3, e4]; linarith only [a0]
  · -- the diagonal from `x 0` to `x 3` is in front of the diagonal from `x 1` to `x 2`
    intro k1 k2 k3 k4
    have e : ⟪U, U⟫ = (1 - a - b) * ⟪x 0 - x 6, U⟫ + a * ⟪x 1 - x 6, U⟫ + b * ⟪x 2 - x 6, U⟫ := by
      nth_rewrite 1 [hU]; exact comb_inner _ _ _ _
    have c3 : ⟪x 3 - x 6, U⟫ = q 0 0 * ⟪x 0 - x 6, U⟫ + q 0 1 * ⟪x 1 - x 6, U⟫ + q 0 2 * ⟪x 2 - x 6, U⟫ := by rw [H.a0, comb']
    have g1 : 0 < q 0 1 - (q 0 0 + q 0 1 + q 0 2 - 1) * a := by
      refine (mul_pos_iff_of_pos_left R1).1 ?_
      linarith only [x01, congrArg (· * (q 0 0 + q 0 1 + q 0 2 - 1)) ha]
    have g2 : 0 < q 0 2 - (q 0 0 + q 0 1 + q 0 2 - 1) * b := by
      refine (mul_pos_iff_of_pos_left R2).1 ?_
      linarith only [x02, congrArg (· * (q 0 0 + q 0 1 + q 0 2 - 1)) hb]
    have r := mul_pos R0 uu
    rw [e] at r
    generalize ⟪x 0 - x 6, U⟫ = I at *
    generalize ⟪x 1 - x 6, U⟫ = J at *
    generalize ⟪x 2 - x 6, U⟫ = Z at *
    generalize ⟪x 3 - x 6, U⟫ = Y at *
    have hs' := sub_nonneg.2 hs
    rcases le_total J Z with c | c
    · linarith [mul_nonneg hs' (sub_nonneg.2 k1), mul_nonneg g2.le (sub_nonneg.2 c)]
    · linarith [mul_nonneg hs' (sub_nonneg.2 k3), mul_nonneg g1.le (sub_nonneg.2 c)]

/-- **Two piercing numbers.** At the view with the coordinates `1 - a - b`, `a`, `b`, the vertex `x 0` is not lower than `x 1`. The angles and the lengths are arbitrary. -/
theorem two (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {a b : ℝ} (ha : a * (q 1 0 + q 1 1 + q 1 2 - 1) = q 1 1) (hb : b * (q 2 0 + q 2 1 + q 2 2 - 1) = q 2 2) :
    ⟪x 1 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ ≤ ⟪x 0 - x 6, comb (edges x) ![1 - a - b, a, b]⟫ := by
  by_contra! h
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  have hs : q 0 0 ≤ (1 - a - b) * (q 0 0 + q 0 1 + q 0 2 - 1) := by
    have k := H.sum_le hN
    rw [(div_eq_iff R1.ne').2 ha.symm, (div_eq_iff R2.ne').2 hb.symm] at k
    rw [← div_le_iff₀ R0]; linarith
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · have e : comb (edges fun i => -x i) ![1 - a - b, a, b] = -comb (edges x) ![1 - a - b, a, b] := by
      have : ∀ l, edges (fun i => -x i) l = -edges x l := fun l => by fin_cases l <;> exact TipPiercing.neg_sub' _
      simp only [comb, this]; module
    refine hN (of_neg (two_aux H.neg ?_ ?_ ha hb hs ?_))
    · constructor <;> simp only [TipPiercing.neg_sub', inner_neg_neg]
      exacts [P.b01, P.b02, P.b10, P.b12, P.b20, P.b21]
    · simp only [TipPiercing.neg_sub', det_neg]; linarith
    · simpa only [e, TipPiercing.neg_sub', inner_neg_neg] using h
  · exact hN (two_aux H P hD ha hb hs h)

/-! ## The numbers of a solid -/

/-- The sign of this number is the sign of the product of `x 3 - x 4` and `x 3 - x 2`. Here `p`, `q` are the piercing numbers of `x 3`, `x 4`, and `α'`, `α`, `β'`, `β` are `1 -` the other coordinates of these two points, divided by the heights. -/
def gv (p q α' α β' β : ℝ) : ℝ := (p ^ 2 + (1 - p + α) ^ 2 + α ^ 2) * (1 - q + β + β') - (p * (1 - q + β) + (1 - p + α) * q + α * β) * (1 + α - (p - α'))

/-- What we know about the piercing numbers `c₀`, `c₁`, `c₂` and the numbers `d i j = (1 - q i j) / R i`, in one order of the indices, for right angles and equal lengths. -/
structure Nums (c₀ c₁ c₂ d₀₁ d₀₂ d₁₀ d₁₂ d₂₀ d₂₁ : ℝ) : Prop where
  c0 : 0 < c₀
  d1 : 0 < d₀₁
  d1' : d₀₁ ≤ c₀
  d2 : 0 < d₀₂
  two : 2 * c₁ + c₂ ≤ 1
  total : gv c₀ c₁ d₀₁ d₀₂ d₁₀ d₁₂ ≤ 0 → 0 < gv c₁ c₀ d₁₀ d₁₂ d₀₁ d₀₂
  row : 0 < gv c₁ c₀ d₁₀ d₁₂ d₀₁ d₀₂ → c₀ * (1 - c₁ + d₁₂) ≤ d₀₁ * c₁ + d₁₂ * (1 - c₀ + d₀₁)
  normal : ∃ m n : ℝ, 0 < m ∧ 0 < n ∧ d₁₀ = c₁ * m + (1 - c₁ + d₁₀) * n ∧ d₂₀ = (1 - c₂ + d₂₀) * m + c₂ * n

/-- The same for all orders of the indices. -/
def Good (c : Fin 3 → ℝ) (d : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i j k, i ≠ j → j ≠ k → i ≠ k → Nums (c i) (c j) (c k) (d i j) (d i k) (d j i) (d j k) (d k i) (d k j)

section Good

variable {c : Fin 3 → ℝ} {d : Fin 3 → Fin 3 → ℝ} (G : Good c d) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include G hij hjk hik

/-- The first consequence of a positive product. -/
theorem Good.price (h : 0 < gv (c i) (c j) (d i j) (d i k) (d j i) (d j k)) : c j * (1 - 2 * c i) ≤ d i k * (1 - c j) := by
  have N := G j i k hij.symm hik hjk
  exact row3 (G i j k hij hjk hik).c0.le (G i j k hij hjk hik).d2.le N.d1' (N.row h)

/-- If a product is not positive, then `d j i` is small. -/
theorem Good.small (h : gv (c i) (c j) (d i j) (d i k) (d j i) (d j k) ≤ 0) : (c i ^ 2 + (1 - c i) ^ 2) * d j i < 2 * c j * (1 - c i - c i ^ 2) - (1 - 2 * c i) := by
  have N := G i j k hij hjk hik
  have N' := G j i k hij.symm hik hjk
  have r := G.price hij.symm hik hjk (N.total h)
  have t1 := (G k i j hik.symm hij hjk.symm).two
  have t2 := (G k j i hjk.symm hij.symm hik.symm).two
  exact RightAngledTipBounds.price N.c0 N'.c0 t1 t2 N.d2 (sub_nonneg.2 N.d1') N'.d1.le (G j k i hjk hik.symm hij.symm).d1' (by linarith [N.d1, N.d2, N'.c0]) r N'.d2.le (by unfold gv at h; linarith)

/-- **All products are positive.** -/
theorem Good.pos : 0 < gv (c i) (c j) (d i j) (d i k) (d j i) (d j k) := by
  by_contra! h
  have hF := G.small hij hjk hik h
  have ci := (G i j k hij hjk hik).c0
  have cj := (G j i k hij.symm hik hjk).c0
  have ck := (G k i j hik.symm hij hjk.symm).c0
  have ij := (G k i j hik.symm hij hjk.symm).two
  have ji := (G k j i hjk.symm hij.symm hik.symm).two
  have kj := (G i k j hik hjk.symm hij).two
  have jk := (G i j k hij hjk hik).two
  rcases lt_or_ge 0 (gv (c k) (c j) (d k j) (d k i) (d j k) (d j i)) with h' | h'
  · obtain ⟨m, n, -, n0, e1, e2⟩ := (G i j k hij hjk hik).normal
    have N := G j i k hij.symm hik hjk
    exact case1 ci cj ij ji (lower cj ck kj n0 N.d1.le N.d1' (G k i j hik.symm hij hjk.symm).d1.le e1 e2 (G.price hjk.symm hij.symm hik.symm h')) hF
  · have hF' := G.small hjk.symm hij.symm hik.symm h'
    have r1 := G.price hjk hik.symm hij.symm ((G k j i hjk.symm hij.symm hik.symm).total h')
    have r2 := G.price hij.symm hik hjk ((G i j k hij hjk hik).total h)
    exact case2 ci ck ji jk (by linarith) (by linarith) (hF.trans_le (F_le_p ci (by linarith) ji)) (hF'.trans_le (F_le_p ck (by linarith) jk)) r1 r2

/-- Two piercing numbers are not very different. -/
theorem Good.ratio : c j * (1 - c i) ≤ c i := by
  have r := G.price hij hjk hik (G.pos hij hjk hik)
  have cj := (G j i k hij.symm hik hjk).c0
  have ji := (G k j i hjk.symm hij.symm hik.symm).two
  have := mul_le_mul_of_nonneg_right (G i k j hik hjk.symm hij).d1' (by linarith [(G i j k hij hjk hik).c0] : 0 ≤ 1 - c j)
  linarith

/-- The upper bound. -/
theorem Good.upper : c i ≤ (√3 - 1) / 2 := by
  have r := G.ratio hij.symm hik hjk
  have ci := (G i j k hij hjk hik).c0
  have ij := (G k i j hik.symm hij hjk.symm).two
  have := mul_le_mul_of_nonneg_right (by linarith : c j ≤ 1 - 2 * c i) (by linarith : 0 ≤ 1 + c i)
  have : 2 * c i + 1 ≤ √3 := Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- The test of `SixTestsForRightAnglesAtTheTip` for `r = 3 / 5` succeeds if the smallest piercing number is at most `.22`. -/
theorem Good.test (h1 : c i ≤ c j) (h2 : c j ≤ c k) (h : c i ≤ 11 / 50) :
    d i k < 1 - c i + d i k - 3 / 5 * c i ∧ 3 / 5 * d j k < 3 / 5 * (1 - c j + d j k) - c j ∧ d j k * (1 - c j + d j k + 3 / 5 * (c j - d j k)) < (3 / 5 * (1 - c j + d j k) - c j) * (1 - c j + d j k) ∧
    (c i - d i j) * (1 - c j + d j k + 3 / 5 * c j) * ((1 - c i + d i k - 3 / 5 * c i) * d j k + (3 / 5 * (1 - c j + d j k) - c j) * d i k) <
      2 / 5 * d i k * ((3 / 5 * (1 - c j + d j k) - c j) * ((1 - c i + d i k) * (1 - c j + d j k) - c i * c j) -
        d j k * (d i k * (1 - c j + d j k + 3 / 5 * c j) - d j k * (c i + 3 / 5 * (1 - c i + d i k)))) := by
  have N := G i j k hij hjk hik
  have N' := G j i k hij.symm hik hjk
  have r := G.ratio hij hjk hik
  have ji := (G k j i hjk.symm hij.symm hik.symm).two
  have p1 : 0 < 1 - 2 * c i := by linarith
  have q1 : 0 ≤ 1 - c j := by linarith [N.c0]
  have hq : c j ≤ 11 / 39 := by
    have := mul_le_mul_of_nonneg_left h N'.c0.le
    linarith
  refine RightAngledTipBounds.test N.c0 h1 hq h r N.d2 (G i k j hik hjk.symm hij).d1' (G.price hij hjk hik (G.pos hij hjk hik)) N'.d2 (G j k i hjk hik.symm hij.symm).d1'
    (G.price hij.symm hik hjk (G.pos hij.symm hik hjk)) (sub_nonneg.2 N.d1') ?_
  have a1 := G.price hik hjk.symm hij (G.pos hik hjk.symm hij)
  have a2 := mul_le_mul_of_nonneg_right h2 p1.le
  have a3 := mul_nonneg N.d1.le (sub_nonneg.2 h2)
  linarith

end Good

/-! ## From the solid to the numbers -/

/-- The product of `x 3 - x 4` and `x 3 - x 2`. -/
theorem inner_gv (H : Cap x q t f) {W : ℝ} (hp : Perp (edges x) W W W) {R₀ R₁ c₀ c₁ d₀₁ d₀₂ d₁₀ d₁₂ : ℝ} (e00 : q 0 0 = R₀ * c₀) (e01 : q 0 1 = 1 - R₀ * d₀₁) (e02 : q 0 2 = 1 - R₀ * d₀₂)
    (e10 : q 1 0 = 1 - R₁ * d₁₀) (e11 : q 1 1 = R₁ * c₁) (e12 : q 1 2 = 1 - R₁ * d₁₂) (r0 : R₀ * (1 - c₀ + d₀₁ + d₀₂) = 1) (r1 : R₁ * (1 - c₁ + d₁₀ + d₁₂) = 1) :
    ⟪x 3 - x 4, x 3 - x 2⟫ = W * R₀ ^ 2 * R₁ * gv c₀ c₁ d₀₁ d₀₂ d₁₀ d₁₂ := by
  have f01 : q 0 1 = R₀ * (1 - c₀ + d₀₂) := by linear_combination e01 - r0
  have f10 : q 1 0 = R₁ * (1 - c₁ + d₁₂) := by linear_combination e10 - r1
  have g : ⟪x 3 - x 4, x 3 - x 2⟫ = W * (R₀ ^ 2 * (c₀ ^ 2 + (1 - c₀ + d₀₂) ^ 2 + d₀₂ ^ 2) - R₀ * R₁ * (c₀ * (1 - c₁ + d₁₂) + (1 - c₀ + d₀₂) * c₁ + d₀₂ * d₁₂)) := by
    rw [diff H, diff H 3 2, comb_sub, comb_sub, hp.inner]
    simp only [ip, cs2, cs3, cs4, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e00, f01, e02, f10, e11, e12]
    ring
  rw [g, gv]
  linear_combination (-(W * R₀ ^ 2 * (c₀ ^ 2 + (1 - c₀ + d₀₂) ^ 2 + d₀₂ ^ 2))) * r1 + W * R₀ * R₁ * (c₀ * (1 - c₁ + d₁₂) + (1 - c₀ + d₀₂) * c₁ + d₀₂ * d₁₂) * r0

/-- The number `d i j` for the height `R` and the coordinate `y`. -/
theorem of_deficit {R y d : ℝ} (hR : R ≠ 0) (h : d = (1 - y) / R) : y = 1 - R * d := by
  rw [h, mul_div_cancel₀ _ hR]; ring

/-- The numbers for the first order of the indices. -/
theorem nums (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) {W : ℝ} (hW : 0 < W) (hp : Perp (edges x) W W W)
    {R₀ R₁ R₂ c₀ c₁ c₂ d₀₁ d₀₂ d₁₀ d₁₂ d₂₀ d₂₁ : ℝ} (hR0 : R₀ = q 0 0 + q 0 1 + q 0 2 - 1) (hR1 : R₁ = q 1 0 + q 1 1 + q 1 2 - 1) (hR2 : R₂ = q 2 0 + q 2 1 + q 2 2 - 1)
    (hc0 : c₀ = q 0 0 / R₀) (hc1 : c₁ = q 1 1 / R₁) (hc2 : c₂ = q 2 2 / R₂) (h01 : d₀₁ = (1 - q 0 1) / R₀) (h02 : d₀₂ = (1 - q 0 2) / R₀) (h10 : d₁₀ = (1 - q 1 0) / R₁) (h12 : d₁₂ = (1 - q 1 2) / R₁)
    (h20 : d₂₀ = (1 - q 2 0) / R₂) (h21 : d₂₁ = (1 - q 2 1) / R₂) : Nums c₀ c₁ c₂ d₀₁ d₀₂ d₁₀ d₁₂ d₂₀ d₂₁ := by
  obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
  rw [← hR0] at R0
  rw [← hR1] at R1
  rw [← hR2] at R2
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  have e00 : q 0 0 = R₀ * c₀ := by rw [hc0, mul_div_cancel₀ _ R0.ne']
  have e11 : q 1 1 = R₁ * c₁ := by rw [hc1, mul_div_cancel₀ _ R1.ne']
  have e22 : q 2 2 = R₂ * c₂ := by rw [hc2, mul_div_cancel₀ _ R2.ne']
  have e01 := of_deficit R0.ne' h01
  have e02 := of_deficit R0.ne' h02
  have e10 := of_deficit R1.ne' h10
  have e12 := of_deficit R1.ne' h12
  have e20 := of_deficit R2.ne' h20
  have e21 := of_deficit R2.ne' h21
  have r0 : R₀ * (1 - c₀ + d₀₁ + d₀₂) = 1 := by linear_combination hR0 + e00 + e01 + e02
  have r1 : R₁ * (1 - c₁ + d₁₀ + d₁₂) = 1 := by linear_combination hR1 + e11 + e10 + e12
  have r2 : R₂ * (1 - c₂ + d₂₀ + d₂₁) = 1 := by linear_combination hR2 + e22 + e20 + e21
  have g0 := inner_gv H.toCap hp e00 e01 e02 e10 e11 e12 r0 r1
  have g1 : ⟪x 4 - x 3, x 4 - x 2⟫ = W * R₁ ^ 2 * R₀ * gv c₁ c₀ d₁₀ d₁₂ d₀₁ d₀₂ := by
    have hp' : Perp (edges (x ∘ ![1, 0, 2, 4, 3, 5, 6])) W W W := ⟨hp.h1, hp.h0, hp.h2, (real_inner_comm _ _).trans hp.h01, hp.h12, hp.h02⟩
    exact inner_gv H.swap.toCap hp' e11 e10 e12 e01 e00 e02 (by linarith only [hR1, e11, e10, e12])
      (by linarith only [hR0, e00, e01, e02])
  have pg : 0 < W * R₁ ^ 2 * R₀ := by positivity
  have ne : x 3 ≠ x 4 := H.injective.ne (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc0]; exact div_pos p00 R0
  · rw [h01]; exact div_pos (sub_pos.2 (H.lt_one' P)) R0
  · rw [h01, hc0]; exact div_le_div_of_nonneg_right (by linarith only [H.coordinates P hN]) R0.le
  · rw [h02]; exact div_pos (sub_pos.2 (H.lt_one P)) R0
  · have k := two H P hN (a := c₁) (b := c₂) (by rw [← hR1, e11]; ring) (by rw [← hR2, e22]; ring)
    have i00 : ⟪x 0 - x 6, x 0 - x 6⟫ = W := hp.h0
    have i11 : ⟪x 1 - x 6, x 1 - x 6⟫ = W := hp.h1
    have i01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0 := hp.h01
    have i02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0 := hp.h02
    have i12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0 := hp.h12
    rw [inner_comb, inner_comb, real_inner_comm (x 0 - x 6) (x 1 - x 6), i00, i11, i01, i02, i12] at k
    have : 0 ≤ W * (1 - 2 * c₁ - c₂) := by linarith only [k]
    linarith only [nonneg_of_mul_nonneg_right this hW]
  · intro k
    have s : 0 < ⟪x 3 - x 4, x 3 - x 2⟫ + ⟪x 4 - x 3, x 4 - x 2⟫ := by
      have : ⟪x 3 - x 4, x 3 - x 2⟫ + ⟪x 4 - x 3, x 4 - x 2⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ := by
        rw [← neg_sub (x 3) (x 4), inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right]; congr 1; abel
      rw [this]; exact real_inner_self_pos.2 (sub_ne_zero.2 ne)
    rw [g0, g1] at s
    have : W * R₀ ^ 2 * R₁ * gv c₀ c₁ d₀₁ d₀₂ d₁₀ d₁₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) k
    exact (mul_pos_iff_of_pos_left pg).1 (by linarith only [s, this])
  · intro k
    have k1 : 0 < ⟪x 4 - x 3, x 4 - x 2⟫ := by rw [g1]; exact mul_pos pg k
    have ea : ∀ a b, ⟪x a - x b, x 4 - x 2⟫ = ⟪x a - x 6, x 4 - x 2⟫ - ⟪x b - x 6, x 4 - x 2⟫ := fun a b => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
    have v : ∀ i, ⟪x i - x 6, x 4 - x 2⟫ = ip W W W (cs q i - cs q 6) (cs q 4 - cs q 2) := fun i => by rw [diff H.toCap, diff H.toCap 4 2, comb_sub, comb_sub, hp.inner]
    have k0 : 0 < ⟪x 0 - x 6, x 4 - x 2⟫ := by
      rw [v]; simp only [ip, cs0, cs2, cs4, cs6, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith only [mul_pos hW p10]
    rw [ea] at k1
    have k2 := H.doubled P hN hm k0 (by linarith only [k1])
    have f01 : q 0 1 = R₀ * (1 - c₀ + d₀₂) := by linear_combination e01 - r0
    have f02 : q 0 2 = R₀ * (1 - c₀ + d₀₁) := by linear_combination e02 - r0
    have f10 : q 1 0 = R₁ * (1 - c₁ + d₁₂) := by linear_combination e10 - r1
    rw [v, v] at k2
    simp only [ip, cs1, cs2, cs3, cs4, cs6, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at k2
    have k3 : 0 ≤ W * R₀ * R₁ * (d₀₁ * c₁ + d₁₂ * (1 - c₀ + d₀₁) - c₀ * (1 - c₁ + d₁₂)) := by
      rw [e00, f02, f10, e11, e12] at k2
      have : W * (R₁ * c₁) * (R₀ * d₀₁) = W * (R₁ * c₁) * (1 - q 0 1) := by rw [e01]; ring
      linarith only [k2, this]
    linarith only [nonneg_of_mul_nonneg_right k3 (by positivity)]
  · have h1 := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
    have h2 := (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans H.ng0
    rw [H.a1, TipPiercing.comb, H.ng0] at h1
    rw [H.a2, TipPiercing.comb, H.ng0] at h2
    have f12 : q 1 2 = R₁ * (1 - c₁ + d₁₀) := by linear_combination e12 - r1
    have f21 : q 2 1 = R₂ * (1 - c₂ + d₂₀) := by linear_combination e21 - r2
    refine ⟨_, _, P.b01, P.b02, mul_left_cancel₀ R1.ne' ?_, mul_left_cancel₀ R2.ne' ?_⟩
    · rw [e11, f12] at h1; linear_combination e10 - h1
    · rw [e22, f21] at h2; linear_combination e20 - h2

/-- The numbers for all orders of the indices. -/
theorem good (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {m : ℝ³} (hm : IsOuterNormal x {3, 4, 5} m) {W : ℝ} (hW : 0 < W)
    (h0 : ∀ i j, i ≠ j → ⟪edges x i, edges x j⟫ = 0) (h1 : ∀ i, ⟪edges x i, edges x i⟫ = W) {R : Fin 3 → ℝ} (hR : ∀ i, R i = ∑ j, q i j - 1) : Good (fun i => q i i / R i) fun i j => (1 - q i j) / R i := by
  intro i j k hij hjk hik
  have := six (C := fun x q => IsOuterNormal x {3, 4, 5} m → Perp (edges x) W W W → Nums (q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1))
      ((1 - q 0 1) / (q 0 0 + q 0 1 + q 0 2 - 1)) ((1 - q 0 2) / (q 0 0 + q 0 1 + q 0 2 - 1)) ((1 - q 1 0) / (q 1 0 + q 1 1 + q 1 2 - 1)) ((1 - q 1 2) / (q 1 0 + q 1 1 + q 1 2 - 1))
      ((1 - q 2 0) / (q 2 0 + q 2 1 + q 2 2 - 1)) ((1 - q 2 1) / (q 2 0 + q 2 1 + q 2 2 - 1)))
    (fun H P hN hm hp => nums H P hN hm hW hp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) H P hN i j k hij hjk hik (top_perm hm i j k hij hjk hik) ⟨h1 i, h1 j, h1 k, h0 i j hij, h0 i k hik, h0 j k hjk⟩
  simp only [hR, sum_three _ hij hjk hik]
  exact this

/-- The product for the first order of the indices, if the number `gv` is positive. -/
theorem product_pos (H : Solid x q t f g) {W : ℝ} (hW : 0 < W) (hp : Perp (edges x) W W W)
    (h : 0 < gv (q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) ((1 - q 0 1) / (q 0 0 + q 0 1 + q 0 2 - 1)) ((1 - q 0 2) / (q 0 0 + q 0 1 + q 0 2 - 1))
      ((1 - q 1 0) / (q 1 0 + q 1 1 + q 1 2 - 1)) ((1 - q 1 2) / (q 1 0 + q 1 1 + q 1 2 - 1))) : 0 < ⟪x 3 - x 4, x 3 - x 2⟫ := by
  obtain ⟨⟨R0, R1, -⟩, -⟩ := H.excess
  rw [inner_gv H.toCap hp (mul_div_cancel₀ _ R0.ne').symm (of_deficit R0.ne' rfl) (of_deficit R0.ne' rfl) (of_deficit R1.ne' rfl) (mul_div_cancel₀ _ R1.ne').symm (of_deficit R1.ne' rfl)
    (by have := R0.ne'; field_simp; ring) (by have := R1.ne'; field_simp; ring)]
  positivity

/-- Right angles and equal lengths, in the form that we need. -/
theorem lengths {L : ℝ} (inj : Function.Injective x) (hL : ∀ i, ‖![x 0, x 1, x 2] i - x 6‖ = L) : 0 < L ^ 2 ∧ ∀ i, ⟪edges x i, edges x i⟫ = L ^ 2 := by
  refine ⟨?_, fun i => (real_inner_self_eq_norm_sq _).trans (by rw [← hL i]; rfl)⟩
  rw [← hL 0]
  exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 (inj.ne (by decide : (0 : Fin 7) ≠ 6)))) 2

/-- The nine faces of the ten. -/
theorem nine (h : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) :
    ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m :=
  fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)

theorem _root_.MinimalityExtra.sixProductsOfRightAngledSolidThatIsNotLocallyRupert : SixProductsOfRightAngledSolidThatIsNotLocallyRupert := by
  intro x L h hp hperp hL hN i j k hij hjk hik
  obtain ⟨m, hm⟩ := h {3, 4, 5} (by decide)
  obtain ⟨q, hq⟩ := exists_coordinates (x := x) fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨τ, f, g, H⟩ := exists_solid (nine h) hq
  obtain ⟨hW, h1⟩ := lengths H.injective hL
  have G := (good H (H.positive hp) hN hm hW hperp h1 fun _ => rfl).pos hij hjk hik
  simp only [sum_three _ hij hjk hik] at G
  exact six (C := fun x q => Perp (edges x) (L ^ 2) (L ^ 2) (L ^ 2) → 0 < gv (q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1)) (q 1 1 / (q 1 0 + q 1 1 + q 1 2 - 1)) ((1 - q 0 1) / (q 0 0 + q 0 1 + q 0 2 - 1))
      ((1 - q 0 2) / (q 0 0 + q 0 1 + q 0 2 - 1)) ((1 - q 1 0) / (q 1 0 + q 1 1 + q 1 2 - 1)) ((1 - q 1 2) / (q 1 0 + q 1 1 + q 1 2 - 1)) → 0 < ⟪x 3 - x 4, x 3 - x 2⟫)
    (fun H _ _ hp h => product_pos H hW hp h) H (H.positive hp) hN i j k hij hjk hik ⟨h1 i, h1 j, h1 k, hperp i j hij, hperp i k hik, hperp j k hjk⟩ G

/-- Three numbers in increasing order. -/
theorem exists_sorted (c : Fin 3 → ℝ) : ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c i ≤ c j ∧ c j ≤ c k := by
  rcases le_total (c 0) (c 1) with a | a <;> rcases le_total (c 1) (c 2) with b | b <;> rcases le_total (c 0) (c 2) with e | e
  · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, e, b⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, e, a⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, a, e⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, b, e⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩

/-- The test in the form of `SixTestsForRightAnglesAtTheTip`. -/
theorem to_six {W R₀ R₁ p q α' α β y₀₀ y₀₁ y₀₂ y₁₀ y₁₁ y₁₂ : ℝ} (hW : 0 < W) (R0 : 0 < R₀) (R1 : 0 < R₁) (e00 : y₀₀ = R₀ * p) (e01 : y₀₁ = R₀ * (1 - p + α)) (e02 : y₀₂ = 1 - R₀ * α)
    (e : y₀₀ + y₀₁ - 1 = R₀ * (p - α')) (e10 : y₁₀ = R₁ * (1 - q + β)) (e11 : y₁₁ = R₁ * q) (e12 : y₁₂ = 1 - R₁ * β)
    (h : α < 1 - p + α - 3 / 5 * p ∧ 3 / 5 * β < 3 / 5 * (1 - q + β) - q ∧ β * (1 - q + β + 3 / 5 * (q - β)) < (3 / 5 * (1 - q + β) - q) * (1 - q + β) ∧
      (p - α') * (1 - q + β + 3 / 5 * q) * ((1 - p + α - 3 / 5 * p) * β + (3 / 5 * (1 - q + β) - q) * α) <
        2 / 5 * α * ((3 / 5 * (1 - q + β) - q) * ((1 - p + α) * (1 - q + β) - p * q) - β * (α * (1 - q + β + 3 / 5 * q) - β * (p + 3 / 5 * (1 - p + α))))) :
    1 - y₀₂ < y₀₁ - 3 / 5 * y₀₀ ∧ 3 / 5 * (1 - y₁₂) < 3 / 5 * y₁₀ - y₁₁ ∧ W * (1 - y₁₂) * (y₁₀ + 3 / 5 * (y₁₁ + y₁₂ - 1)) < W * (3 / 5 * y₁₀ - y₁₁) * y₁₀ ∧
      W * (y₀₀ + y₀₁ - 1) * (y₁₀ + 3 / 5 * y₁₁) * ((y₀₁ - 3 / 5 * y₀₀) * (1 - y₁₂) + (3 / 5 * y₁₀ - y₁₁) * (1 - y₀₂)) <
        (1 - 3 / 5) * (1 - y₀₂) * (W * (3 / 5 * y₁₀ - y₁₁) * (y₀₁ * y₁₀ - y₀₀ * y₁₁) + W * (1 - y₁₂) * ((1 - y₁₂) * (y₀₀ + 3 / 5 * y₀₁) - (1 - y₀₂) * (y₁₀ + 3 / 5 * y₁₁))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [e, e00, e01, e02, e10, e11, e12]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [mul_lt_mul_of_pos_left h1 R0]
  · linarith only [mul_lt_mul_of_pos_left h2 R1]
  · linarith only [mul_lt_mul_of_pos_left h3 (mul_pos hW (mul_pos R1 R1))]
  · linarith only [mul_lt_mul_of_pos_left h4 (mul_pos hW (mul_pos (mul_pos R0 R0) (mul_pos R1 R1)))]

theorem _root_.MinimalityExtra.piercingNumbersOfRightAngledSolidThatIsNotLocallyRupert : PiercingNumbersOfRightAngledSolidThatIsNotLocallyRupert := by
  intro x q R c L h hq hR hc hp hperp hL hN
  obtain ⟨m, hm⟩ := h {3, 4, 5} (by decide)
  obtain ⟨τ, f, g, H⟩ := exists_solid (nine h) hq
  obtain ⟨hW, h1⟩ := lengths H.injective hL
  have G := good H (H.positive hp) hN hm hW hperp h1 hR
  obtain rfl : c = fun i => q i i / R i := funext hc
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k := by decide
  have R0 : ∀ i, 0 < R i := by
    obtain ⟨⟨R0, R1, R2⟩, -⟩ := H.excess
    intro i
    rw [hR, Fin.sum_univ_three]
    fin_cases i
    exacts [R0, R1, R2]
  refine ⟨fun a => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · by_contra! ha
    obtain ⟨i, j, k, hij, hjk, hik, l1, l2⟩ := exists_sorted fun i => q i i / R i
    have hi : q i i / R i ≤ 11 / 50 := by
      have : ∀ i j k a : Fin 3, i ≠ j → j ≠ k → i ≠ k → a = i ∨ a = j ∨ a = k := by decide
      rcases this i j k a hij hjk hik with rfl | rfl | rfl
      exacts [ha, l1.trans ha, (l1.trans l2).trans ha]
    have T := G.test hij hjk hik l1 l2 hi
    have ri := (R0 i).ne'
    have rj := (R0 j).ne'
    have si := hR i
    have sj := hR j
    rw [sum_three _ hij hjk hik] at si sj
    have ci : q i i = R i * (q i i / R i) := (mul_div_cancel₀ _ ri).symm
    have cj : q j j = R j * (q j j / R j) := (mul_div_cancel₀ _ rj).symm
    have d1 := of_deficit (y := q i j) ri rfl
    have d2 := of_deficit (y := q i k) ri rfl
    have d3 := of_deficit (y := q j k) rj rfl
    obtain ⟨t1, t2, t3, t4⟩ := to_six hW (R0 i) (R0 j) ci (y₀₁ := q i j) (by linear_combination -si - ci - d2) d2 (α' := (1 - q i j) / R i) (by linear_combination ci + d1) (y₁₀ := q j i) (by linear_combination -sj - cj - d3) cj d3 T
    refine hN (sixTestsForRightAnglesAtTheTip x q (nine h) hq hp hperp i j k hij hjk hik (fun _ => L ^ 2) (3 / 5) (3 / 5) _ _ (fun l => by rw [hL]) (by norm_num) (by norm_num) (mul_div_cancel_right₀ _ hW.ne').symm rfl rfl t1 t2 t3 t4)
  · obtain ⟨j, hij⟩ : ∃ j, a ≠ j := by revert a; decide
    obtain ⟨k, hjk, hik⟩ := third a j hij
    exact G.upper hij hjk hik
  · obtain ⟨k, hjk, hik⟩ := third i j hij
    have r := G.ratio hij hjk hik
    have t := (G k i j hik.symm hij hjk.symm).two
    refine ⟨t, (le_div_iff₀ ?_).2 r⟩
    linarith [(G i j k hij hjk hik).c0, (G j i k hij.symm hik hjk).c0]

/-! ## Examples -/

theorem normal_of_values {y : Fin 7 → ℝ³} (a b c h : ℝ) {s : Finset (Fin 7)} (hs : ∀ j, (j ∈ s → ⟪!₂[a, b, c], y j⟫ = h) ∧ (j ∉ s → ⟪!₂[a, b, c], y j⟫ < h)) : ∃ m, IsOuterNormal y s m :=
  ⟨!₂[a, b, c], fun i hi j => ⟨fun hj => ((hs j).1 hj).trans ((hs i).1 hi).symm, fun hj => ((hs j).2 hj).trans_eq ((hs i).1 hi).symm⟩⟩

/-- Checks a normal of a face of an explicit solid. -/
local macro "face" y:ident a:term:max b:term:max c:term:max h:term:max : tactic => `(tactic| (
  refine normal_of_values $a $b $c $h fun j => ?_
  fin_cases j <;> simp [$y:ident, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

/-- An example for `TwoSidesWithACommonCornerSlideNextToARightAngledTip`: The piercing numbers are `5 / 14`, `1 / 3` and `7 / 23`. Their sum is less than `1`. -/
noncomputable def exampleCorner : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[3 / 10, 77 / 100, 77 / 100], !₂[11 / 14, 2 / 7, 11 / 14], !₂[11 / 14, 11 / 14, 1 / 4], !₂[0, 0, 0]]

/-- The coordinates of `exampleCorner`. -/
noncomputable def exampleCornerCoordinates : Fin 3 → Fin 3 → ℝ := ![![3 / 10, 77 / 100, 77 / 100], ![11 / 14, 2 / 7, 11 / 14], ![11 / 14, 11 / 14, 1 / 4]]

/-- All conditions are true for `exampleCorner` and `u = 17 / 50`. -/
theorem exampleCorner_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleCorner) := by
  refine twoSidesWithACommonCornerSlideNextToARightAngledTip exampleCorner exampleCornerCoordinates ?_ ?_ ?_ ?_ 0 1 2 (by decide) (by decide) (by decide) (fun _ => 1) ![21 / 25, 6 / 7, 23 / 28] 3 (17 / 50) ?_ ?_ (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · face exampleCorner (-1) 0 0 0
    · face exampleCorner 0 (-1) 0 0
    · face exampleCorner 0 0 (-1) 0
    · face exampleCorner (-(9 / 5)) 1 1 1
    · face exampleCorner 1 (-2) 1 1
    · face exampleCorner 1 1 (-(16 / 7)) 1
    · face exampleCorner 1 (45 / 214) (21 / 107) 1
    · face exampleCorner (43 / 212) 1 (163 / 742) 1
    · face exampleCorner (139 / 727) (163 / 727) 1 1
  · intro i
    ext l
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases l <;> simp [exampleCorner, exampleCornerCoordinates]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · have h1 := (hm 0 (by decide) 4).1 (by decide)
      have h2 := (hm 0 (by decide) 5).1 (by decide)
      have h3 := (hm 0 (by decide) 6).2 (by decide)
      simp [exampleCorner, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 1 (by decide) 3).1 (by decide)
      have h2 := (hm 1 (by decide) 5).1 (by decide)
      have h3 := (hm 1 (by decide) 6).2 (by decide)
      simp [exampleCorner, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 2 (by decide) 3).1 (by decide)
      have h2 := (hm 2 (by decide) 4).1 (by decide)
      have h3 := (hm 2 (by decide) 6).2 (by decide)
      simp [exampleCorner, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exampleCorner, PiLp.inner_apply, Fin.sum_univ_three] at hij ⊢
  · intro l
    fin_cases l <;> simp [exampleCorner, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · intro l
    rw [Fin.sum_univ_three]
    fin_cases l <;> simp [exampleCornerCoordinates] <;> norm_num
  all_goals simp [exampleCornerCoordinates]; norm_num

/-- The SeptopertM18, with the tip at the origin and edges of length 1. -/
noncomputable def exampleM18 : Fin 7 → ℝ³ :=
  ![!₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[-(22 / 81), -(64 / 81), -(64 / 81)], !₂[-(64 / 81), -(22 / 81), -(64 / 81)], !₂[-(64 / 81), -(64 / 81), -(22 / 81)], !₂[0, 0, 0]]

/-- The SeptopertM18 satisfies all conditions of `SixProductsOfRightAngledSolidThatIsNotLocallyRupert` except for the last one, which is `RightAngledSolidsAroundSeptopertM18AreNotLocallyRupert`. -/
theorem exampleM18_conditions :
    (∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleM18 t m) ∧
    (∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal exampleM18 t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, exampleM18 i - exampleM18 6⟫) ∧
    (∀ i j, i ≠ j → ⟪![exampleM18 0, exampleM18 1, exampleM18 2] i - exampleM18 6, ![exampleM18 0, exampleM18 1, exampleM18 2] j - exampleM18 6⟫ = 0) ∧
    ∀ i, ‖![exampleM18 0, exampleM18 1, exampleM18 2] i - exampleM18 6‖ = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · face exampleM18 1 0 0 0
    · face exampleM18 0 1 0 0
    · face exampleM18 0 0 1 0
    · face exampleM18 (47 / 22) (-1) (-1) 1
    · face exampleM18 (-1) (47 / 22) (-1) 1
    · face exampleM18 (-1) (-1) (47 / 22) 1
    · face exampleM18 (-1) (-(17 / 86)) (-(17 / 86)) 1
    · face exampleM18 (-(17 / 86)) (-1) (-(17 / 86)) 1
    · face exampleM18 (-(17 / 86)) (-(17 / 86)) (-1) 1
    · face exampleM18 (-1) (-1) (-1) (50 / 27)
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · have h1 := (hm 0 (by decide) 4).1 (by decide)
      have h2 := (hm 0 (by decide) 5).1 (by decide)
      have h3 := (hm 0 (by decide) 6).2 (by decide)
      simp [exampleM18, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 1 (by decide) 3).1 (by decide)
      have h2 := (hm 1 (by decide) 5).1 (by decide)
      have h3 := (hm 1 (by decide) 6).2 (by decide)
      simp [exampleM18, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 2 (by decide) 3).1 (by decide)
      have h2 := (hm 2 (by decide) 4).1 (by decide)
      have h3 := (hm 2 (by decide) 6).2 (by decide)
      simp [exampleM18, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exampleM18, PiLp.inner_apply, Fin.sum_univ_three] at hij ⊢
  · intro l
    fin_cases l <;> simp [exampleM18, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- So the conditions of `SixProductsOfRightAngledSolidThatIsNotLocallyRupert` can hold together. -/
theorem exampleM18_not_isLocallyRupert (h : RightAngledSolidsAroundSeptopertM18AreNotLocallyRupert) : ¬ IsLocallyRupert (Finset.univ.image exampleM18) := by
  have k := h.1 (64 / 81) (22 / 81) h.2
  have e := image_comp (x := (![0, !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 0, -1], !₂[-(22 / 81), -(64 / 81), -(64 / 81)], !₂[-(64 / 81), -(22 / 81), -(64 / 81)], !₂[-(64 / 81), -(64 / 81), -(22 / 81)]] : Fin 7 → ℝ³))
    ![1, 2, 3, 4, 5, 6, 0] (by decide)
  rw [← e] at k
  convert k using 3
  refine funext (forall_seven rfl rfl rfl rfl rfl rfl ?_)
  ext l; fin_cases l <;> simp [exampleM18]

end MinimalityExtra.RightAngledTipBounds
