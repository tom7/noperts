module

public import MinimalityExtra.RightAngledTip.Numbers

/-!
# The first product of the view from `x k` to `x (3 + j)`, if `b j i` is small

`branch_one`: `0 < w p d - e (1 - x) - t y (1 - z)`. The hypotheses are `Hyp`, the bound `x (y (1 - s) - h (1 - x)) ≤ w d (r y - d h)` for the product `b j i`, and the views from `x j` to a point between `x k` and `x (3 + i)` (`gap`, `CC`).

Letters: `a = 1-x`, `b = 1-y`, `L = 1-z`, `v = 1-s`, `X = 1-b-a`, `J = h-v`, `R = 1-b-h`, `c = v-a`, `W = w d`, `ρ = r-d`.
Inside the lemmas `x`, `y`, `s` are written `1-a`, `1-b`, `1-v`.

If the first product is not positive, then `W` is small (`low`). For `P = t R - c ≤ 0` this is a contradiction (`branch_neg`). For `P > 0` the views on the segment give one of two inequalities (`crossing`), and each of them is false (`eight_false`, `case_le`, `case_gt`).
-/

@[expose] public section

namespace MinimalityExtra.NonpositiveProduct.Numbers

namespace BranchOne

/-! ## Bounds for `L`, `F` and `W` -/

/-- `e/t + L ≤ α F - c₀ ε`. -/
private theorem mid_sum {d X J p e L al eps r t F c0 : ℝ} (hp : p = d + al * (r - d))
    (he : e = eps + L + (1 - al) * X + al * J) (hc : c0 * (d + X) = d)
    (hF : F * (d + X) = r * X - d * J) (hdX : 0 < d + X)
    (P12 : e * (d + X) ≤ t * (X * (p - L) - d * e)) :
    e + t * L ≤ t * (al * F - c0 * eps) := by
  have id : (e + t * L - t * (al * F - c0 * eps)) * (d + X)
      = e * (d + X) - t * (X * (p - L) - d * e) := by
    linear_combination (-t * al) * hF + t * eps * hc + t * X * hp - t * d * he
  by_contra hn
  have := mul_pos (sub_pos.2 (not_le.1 hn)) hdX
  linarith

/-- A bound for `L`, times `1 + t`. No term is dropped. -/
private theorem L_bound {X e L al eps t F c0 h v : ℝ}
    (he : e = eps + L + (1 - al) * X + al * (h - v))
    (hs : e + t * L ≤ t * (al * F - c0 * eps)) :
    (1 + t) * L ≤ al * ((1 + t) * (F - h) - (F - v - t * h)) - (1 - al) * X - (1 + t * c0) * eps := by
  linear_combination hs - he

/-- `L < α (F - h)`. -/
private theorem L_lt {X L al eps t F c0 h v : ℝ} (hal : 0 ≤ al) (hal1 : al ≤ 1) (hX : 0 ≤ X) (ht : 0 ≤ t)
    (hc0 : 0 ≤ c0) (heps : 0 < eps) (hN : t * h + v ≤ F)
    (hL : (1 + t) * L ≤ al * ((1 + t) * (F - h) - (F - v - t * h)) - (1 - al) * X
      - (1 + t * c0) * eps) :
    L < al * (F - h) := by
  have h1 : 0 ≤ al * (F - v - t * h) := mul_nonneg hal (by linarith)
  have h2 : 0 ≤ (1 - al) * X := mul_nonneg (by linarith) hX
  have h3 : 0 ≤ t * c0 * eps := by positivity
  by_contra hn
  have := mul_le_mul_of_nonneg_left (not_lt.1 hn) (by linarith : 0 ≤ 1 + t)
  linarith

/-- If the first product `E₁` is not positive, then `r W < t (G - C η)`. -/
private theorem low {d a X p e L al eta r t F c0 C h v W : ℝ} (hal : 0 < al) (hal1 : al < 1)
    (hX : 0 ≤ X) (ht : 0 < t) (ha : 0 ≤ a) (hd : 0 < d) (hW : 0 < W)
    (hp : p = d + al * (r - d)) (hN : t * h + v ≤ F)
    (hC : C * (1 + t) = X + c0 * (a + t * (a + X)))
    (hs : e + t * L ≤ t * (al * F - c0 * (al * eta)))
    (hL : (1 + t) * L ≤ al * ((1 + t) * (F - h) - (F - v - t * h)) - (1 - al) * X
      - (1 + t * c0) * (al * eta))
    (hE : p * W - e * a - t * (a + X) * L ≤ 0) :
    r * W < t * ((a + X) * F - X * h - C * eta) := by
  have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (1 + t) * a)
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ t * X)
  have h3 : 0 ≤ t * X * (al * (F - v - t * h)) :=
    mul_nonneg (by positivity) (mul_nonneg hal.le (by linarith))
  have h4 : 0 ≤ t * X * ((1 - al) * X) := mul_nonneg (by positivity) (mul_nonneg (by linarith) hX)
  have h5 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1 + t)
  have h6 : (1 + t) * (p * W) ≤ (1 + t) * (al * (t * ((a + X) * F - X * h - C * eta))) := by
    linear_combination h1 + h2 + h3 + h4 + h5 + (t * al * eta) * hC
  have h7 := le_of_mul_le_mul_left h6 (by positivity)
  have h8 : 0 < (1 - al) * d * W := mul_pos (mul_pos (by linarith) hd) hW
  have h9 : al * (r * W) < al * (t * ((a + X) * F - X * h - C * eta)) := by
    rw [hp] at h7
    linarith
  exact lt_of_mul_lt_mul_left h9 hal.le

/-- `F < y`. -/
private theorem F_lt {d a b r J F : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : b ≤ d) (hr : r ≤ 1) (hJ : 0 ≤ J)
    (hX : 0 < 1 - b - a) (hF : F * (d + (1 - b - a)) = r * (1 - b - a) - d * J) : F < 1 - b := by
  have h1 : 0 < d * (a + J) := by positivity
  have h2 : 0 ≤ (1 - b - a) * (d - b) := mul_nonneg hX.le (by linarith)
  have h3 : 0 ≤ (1 - b - a) * (1 - r) := mul_nonneg hX.le (by linarith)
  by_contra hn
  have := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (by linarith : 0 ≤ d + (1 - b - a))
  linarith

/-- `F ≤ F₁`, the value at `r = 1`, `d = M`. -/
private theorem F_le {d M X r J F F1 : ℝ} (hM : 0 ≤ M) (hMd : M ≤ d) (hr : r ≤ 1) (hJ : 0 ≤ J) (hX : 0 < X)
    (hF : F * (d + X) = r * X - d * J) (hF1 : F1 * (M + X) = X - M * J) : F ≤ F1 := by
  have h1 : 0 ≤ X * (d - M) := mul_nonneg hX.le (by linarith)
  have h2 : 0 ≤ X * M * (1 - r) := mul_nonneg (by positivity) (by linarith)
  have h3 : 0 ≤ X * X * (1 - r) := mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ J * X * (d - M) := mul_nonneg (by positivity) (by linarith)
  have id : (F1 - F) * ((d + X) * (M + X)) = X * (d - M) + X * M * (1 - r) + X * X * (1 - r)
      + J * X * (d - M) := by
    linear_combination (d + X) * hF1 - (M + X) * hF
  by_contra hn
  have h5 : 0 < (d + X) * (M + X) := mul_pos (by linarith) (by linarith)
  have := mul_pos (sub_pos.2 (not_le.1 hn)) h5
  linarith

/-- A bound for `F₁`, for `b ≤ a`. -/
private theorem g_le_a {a b h v F1 : ℝ} (hab : b ≤ a) (hah : a ≤ h)
    (hF1 : F1 * (a + (1 - b - a)) = (1 - b - a) - a * (h - v)) :
    (1 - b) * F1 - (1 - b - a) * h ≤ (1 - a) * (1 - b - h) + a * (v - a) := by
  have := mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hah)
  linarith

/-- A bound for `F₁`, for `a ≤ b`. -/
private theorem g_le_b {a b h v F1 : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (ha1 : a < 1) (hX : 0 ≤ 1 - b - a)
    (hy : h ≤ 1 - b) (hJ : v ≤ h)
    (hF1 : F1 * (b + (1 - b - a)) = (1 - b - a) - b * (h - v)) :
    (1 - b) * F1 - (1 - b - a) * h ≤ (1 - a) * (1 - b - h) + a * (v - a) := by
  have h1 : 0 ≤ (b - a) * (a * (1 - b - a) + (1 - a) * (1 - b - h) + (1 - b - a) * (h - v)) :=
    mul_nonneg (by linarith) (add_nonneg (add_nonneg (mul_nonneg ha hX)
      (mul_nonneg (by linarith) (by linarith))) (mul_nonneg hX (by linarith)))
  have id : (1 - a) * ((1 - a) * (1 - b - h) + a * (v - a) - ((1 - b) * F1 - (1 - b - a) * h))
      = (b - a) * (a * (1 - b - a) + (1 - a) * (1 - b - h) + (1 - b - a) * (h - v)) := by
    linear_combination (-(1 - b)) * hF1
  by_contra hn
  have := mul_pos (by linarith : 0 < 1 - a) (sub_pos.2 (not_le.1 hn))
  linarith

/-- The case `d / r = M` of the next lemma. -/
private theorem four_aux {M X y h F c0 : ℝ} (hm : 0 < M + X) (hM1 : M ≤ 1) (hn : 1 - X ≤ 2 * M)
    (hh : 0 ≤ h) (hhy : h ≤ y) (hX : 0 ≤ X) (hF : F * (M + X) ≤ X) (hc : M ≤ c0 * (M + X)) :
    (1 - M) * (y * F - X * h - c0 * X * h) ≤ X * (y - h) := by
  have hy : 0 ≤ y := hh.trans hhy
  have h1 := mul_le_mul_of_nonneg_left hF (mul_nonneg (by linarith : 0 ≤ 1 - M) hy)
  have h2 := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 - M) hX) hh)
  have h3 : 0 ≤ X * (2 * M + X - 1) * (y - h * M) :=
    mul_nonneg (mul_nonneg hX (by linarith)) (by nlinarith)
  by_contra hq
  have := mul_pos (sub_pos.2 (not_le.1 hq)) hm
  linarith

/-- `λ G - X R ≤ λ c₀ X h` with `λ = (r-d)/r`, times `r`. -/
private theorem four {d r M X y h F c0 : ℝ} (hr : 0 < r) (hdr : d < r) (hrM : r * M ≤ d)
    (hX : 0 ≤ X) (hhy : h ≤ y) (h4 : (1 - M) * (y * F - X * h - c0 * X * h) ≤ X * (y - h)) :
    (r - d) * (y * F - X * h) - r * (X * (y - h)) ≤ (r - d) * (c0 * X * h) := by
  have h0 : 0 ≤ r * (X * (y - h)) := mul_nonneg hr.le (mul_nonneg hX (by linarith))
  rcases le_total (y * F - X * h - c0 * X * h) 0 with hK | hK
  · have := mul_nonneg (by linarith : 0 ≤ r - d) (neg_nonneg.2 hK)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left h4 hr.le
    have h2 := mul_nonneg (by linarith : 0 ≤ r * (1 - M) - (r - d)) hK
    linarith

/-! ## The case `P ≤ 0` -/

private theorem branch_neg {d a b r v h W t F G : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (hh : 0 < h) (hy : h < 1 - b) (hW : 0 < W)
    (hP : t * (1 - b - h) - (v - a) ≤ 0) (hN : t * h + v ≤ F) (hFy : F < 1 - b)
    (hG : r * W < t * G) (hg : G ≤ (1 - a) * (1 - b - h) + a * (v - a))
    (hi : (1 - a) * ((1 - b) * v - h * a) ≤ W * (r * (1 - b) - d * h)) : False := by
  have hty : t * (1 - b) < 1 - b - a := by linarith
  have hab := mul_pos ha hb
  have htx : t < 1 - a := by
    by_contra hn
    have := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) (by linarith : 0 ≤ 1 - b)
    linarith
  have htt : t * (t * (1 - b)) ≤ 1 - a := by
    have h1 := mul_lt_mul_of_pos_left hty ht
    have h2 : 0 ≤ t * (a + b) := by positivity
    linarith
  have hta : t * a ≤ 1 - a := by
    have : 0 ≤ t * (1 - a) := mul_nonneg ht.le (by linarith)
    linarith
  have h1 := mul_nonneg (sub_nonneg.2 hta) (neg_nonneg.2 hP)
  have h2 := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ t)
  have h3 : t * G - (1 - a) * (v - a) ≤ a * t * t * (1 - b - h) := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1 - b)
  have h5 := mul_le_mul_of_nonneg_left htt (mul_nonneg ha.le (by linarith : 0 ≤ 1 - b - h))
  have h6 := mul_lt_mul_of_pos_left hG (by linarith : 0 < 1 - b)
  have h7 : 0 < W * (d * h) := by positivity
  linarith

/-! ## The case `P > 0` with `Eight` -/

/-- `t c ≤ x R / y`. -/
private theorem six {a b v h t : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hav : a < v) (hvh : v ≤ h)
    (hy : h < 1 - b) (hP : 0 < t * (1 - b - h) - (v - a))
    (hs : t * h + (v - a) < 1 - b - a) :
    (1 - b) * (t * (v - a)) ≤ (1 - a) * (1 - b - h) := by
  have hh : 0 < h := by linarith
  have hc : 0 < v - a := by linarith
  have hR : 0 < 1 - b - h := by linarith
  rcases le_total t 1 with h1 | h1
  · have e1 := mul_lt_mul_of_pos_left hP hh
    have e2 := mul_lt_mul_of_pos_left hs hR
    have e3 : 0 ≤ (1 - t) * ((1 - b) * (v - a)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hc.le)
    have e4 : 0 < b * (1 - b - h) := mul_pos hb hR
    linarith
  · have key : t * (v - a) ≤ 1 - b - a - h := by
      rcases le_total (1 - b - a) (2 * h) with h2 | h2
      · have e1 := mul_lt_mul_of_pos_left hs ht
        have e2 : 0 ≤ (t - 1) * (h * (t + 1) - (1 - b - a)) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      · have e1 := mul_lt_mul_of_pos_left hs hc
        have e2 : 0 ≤ (h - (v - a)) * (1 - b - a - h - (v - a)) :=
          mul_nonneg (by linarith) (by linarith)
        have e3 : h * (t * (v - a)) ≤ h * (1 - b - a - h) := by linarith
        exact le_of_mul_le_mul_left e3 hh
    have e1 := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ 1 - b)
    have e2 : 0 ≤ b * (1 - b - h) := mul_nonneg hb.le hR.le
    have e3 : 0 < a * h := mul_pos ha hh
    linarith

/-- `x P > t C η`. -/
private theorem five {d a b r v h W t G Ce : ℝ} (ht : 0 < t) (ha : 0 < a) (hb1 : b < 1) (hd : 0 < d)
    (hh : 0 < h) (hW : 0 < W) (hG : r * W < t * (G - Ce))
    (hg : G ≤ (1 - a) * (1 - b - h) + a * (v - a))
    (hi : (1 - a) * ((1 - b) * v - h * a) ≤ W * (r * (1 - b) - d * h))
    (h6 : (1 - b) * (t * (v - a)) ≤ (1 - a) * (1 - b - h)) :
    t * Ce < (1 - a) * (t * (1 - b - h) - (v - a)) := by
  have h1 := mul_lt_mul_of_pos_left hG (by linarith : 0 < 1 - b)
  have h2 := mul_le_mul_of_nonneg_left hg (mul_nonneg (by linarith : 0 ≤ 1 - b) ht.le)
  have h3 : 0 < W * (d * h) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h6 ha.le
  have h5 : (1 - b) * (t * Ce) < (1 - b) * ((1 - a) * (t * (1 - b - h) - (v - a))) := by linarith
  exact lt_of_mul_lt_mul_left h5 (by linarith)

/-- An upper bound for `Q`, times `r t`. -/
private theorem Q_lt {d a b r v h W t F c0 Ce : ℝ} (ht : 0 < t) (ha : 0 < a) (hr : 0 < r) (hdr : d < r)
    (hP : 0 < t * (1 - b - h) - (v - a))
    (hG : r * W < t * ((1 - b) * F - (1 - b - a) * h - Ce))
    (h4 : (r - d) * ((1 - b) * F - (1 - b - a) * h) - r * ((1 - b - a) * (1 - b - h))
      ≤ (r - d) * (c0 * (1 - b - a) * h)) :
    r * (W * (r - d) - t * (1 - b) * (1 - b - h) + a * (v - a))
      < t * ((r - d) * (c0 * (1 - b - a) * h - Ce)) := by
  have h1 := mul_lt_mul_of_pos_left hG (by linarith : 0 < r - d)
  have h2 := mul_le_mul_of_nonneg_left h4 ht.le
  have h3 : 0 < r * a * (t * (1 - b - h) - (v - a)) := by positivity
  linarith

/-- The bound for `C`: `C (1+J) ≥ y h`. -/
private theorem C_low {d a X r J h v t F c0 C : ℝ} (ht : 0 < t) (ha : 0 < a) (hX : 0 < X)
    (hh1 : h ≤ 1) (had : a ≤ d) (hr : r ≤ 1) (hJ : 0 ≤ J) (hJv : J = h - v)
    (hc0 : 0 < c0) (hc01 : c0 < 1) (hc : c0 * (d + X) = d) (hF : F = r - c0 * (r + J))
    (hN : t * h + v ≤ F) (hC : C * (1 + t) = X + c0 * (a + t * (a + X))) :
    (a + X) * h ≤ C * (1 + J) := by
  have h1 : h * (1 + t) ≤ (1 - c0) * (1 + J) := by
    have : 0 ≤ (1 - c0) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    subst hF hJv
    linarith
  have h2 : a ≤ c0 * (a + X) := by
    have e1 : 0 ≤ (d - a) * X := mul_nonneg (by linarith) hX.le
    have hdX : 0 < d + X := by linarith
    by_contra hn
    have e2 := mul_pos (sub_pos.2 (not_le.1 hn)) hdX
    have e3 : (a - c0 * (a + X)) * (d + X) = a * (d + X) - d * (a + X) := by
      linear_combination (-(a + X)) * hc
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hX.le
  have h4 : 0 ≤ c0 * (a + X) * J * (1 + t) := by positivity
  have h5 : a * h ≤ c0 * (a + X) := by
    have : 0 ≤ a * (1 - h) := mul_nonneg ha.le (by linarith)
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ 1 + t)
  have h7 : (1 + t) * ((a + X) * h) ≤ (1 + t) * (C * (1 + J)) := by
    linear_combination h3 + h4 + h6 - (1 + J) * hC
  exact le_of_mul_le_mul_left h7 (by linarith)

/-- The contradiction with `Eight`. Here `Db = D (1-B)`. -/
private theorem eight_false {x y X J h r rho t C eta al c0 F P Q D Db U : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hX : 0 < X) (hJ : 0 ≤ J) (hr : 0 < r) (hrho : 0 < rho)
    (ht : 0 < t) (hC : 0 < C) (heta : 0 < eta) (hal : 0 < al) (hc0 : 0 < c0)
    (hxy : rho * x ≤ r * y) (hD : rho * y ≤ D) (hDb : X * D ≤ y * Db)
    (hU : al * (1 - F) ≤ U) (hF : c0 * (1 + J) ≤ 1 - F) (hCh : y * h ≤ C * (1 + J))
    (hP : t * (C * eta) < x * P) (hQ : r * Q < t * (rho * (c0 * X * h - C * eta)))
    (hg : al * eta * D < Db * U)
    (h8 : P * (Db * U - al * eta * D) ≤ rho * (al * eta) * Q) : False := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨be, hbe⟩ : ∃ be, Db = be * D := ⟨Db / D, by field_simp⟩
  subst hbe
  have hbX : X ≤ y * be := by
    have : X * D ≤ (y * be) * D := by linarith
    exact le_of_mul_le_mul_right this hD0
  have hbe0 : 0 < be := by
    by_contra hn
    have := mul_nonneg hy.le (neg_nonneg.2 (not_lt.1 hn))
    linarith
  have hk : 0 < be * U - al * eta := by
    have : 0 * D < (be * U - al * eta) * D := by linarith
    exact lt_of_mul_lt_mul_right this hD0.le
  -- `t C κ D < x ρ α Q`
  have e1 := mul_lt_mul_of_pos_right hP (mul_pos hk hD0)
  have e2 := mul_le_mul_of_nonneg_left h8 hx.le
  have e3 : eta * (t * C * ((be * U - al * eta) * D)) < eta * (x * rho * al * Q) := by linarith
  have e4 := lt_of_mul_lt_mul_left e3 heta.le
  have e5 := mul_lt_mul_of_pos_left e4 hr
  have e6 := mul_lt_mul_of_pos_left hQ (by positivity : 0 < x * rho * al)
  have e7 : t * (r * C * ((be * U - al * eta) * D))
      < t * (x * rho * al * (rho * (c0 * X * h - C * eta))) := by linarith
  have e8 := lt_of_mul_lt_mul_left e7 ht.le
  -- `ρ² x ≤ r D`
  have f1 := mul_le_mul_of_nonneg_left hD hr.le
  have f2 := mul_le_mul_of_nonneg_left hxy hrho.le
  have f3 : rho * rho * x ≤ r * D := by linarith
  have f4 := mul_le_mul_of_nonneg_left f3 (mul_pos hC hk).le
  have f5 : (rho * rho * x) * (C * (be * U - al * eta))
      < (rho * rho * x) * (al * (c0 * X * h - C * eta)) := by linarith
  have f6 := lt_of_mul_lt_mul_left f5 (by positivity)
  -- `C (1-B) (1-F) < c₀ X h`
  have g1 := mul_le_mul_of_nonneg_left hU (mul_pos hC hbe0).le
  have g2 : al * (C * be * (1 - F)) < al * (c0 * X * h) := by linarith
  have g3 := lt_of_mul_lt_mul_left g2 hal.le
  have g4 := mul_lt_mul_of_pos_left g3 hy
  have hF0 : 0 < 1 - F := lt_of_lt_of_le (by positivity) hF
  have g5 := mul_le_mul_of_nonneg_left hbX (mul_pos hC hF0).le
  have g6 : X * (C * (1 - F)) < X * (c0 * (y * h)) := by linarith
  have g7 := lt_of_mul_lt_mul_left g6 hX.le
  have g8 := mul_le_mul_of_nonneg_left hF hC.le
  have g9 := mul_le_mul_of_nonneg_left hCh hc0.le
  linarith

/-! ## The case `P > 0` with `FTwo` -/

/-- Lemma U: `r u y ≤ h x`. -/
private theorem lemma_U {a b r v h : ℝ} (hb : 0 ≤ b) (hr : r < 1) (hr0 : 0 < r) (hu : 1 - r ≤ h)
    (hav : a < v) (hvh : v ≤ h) (hvr : v < r) :
    r * (1 - r) * (1 - b) ≤ h * (1 - a) := by
  have hh : 0 < h := by linarith
  by_contra hn
  have h0 : 0 ≤ r * (1 - r) * b := mul_nonneg (mul_nonneg hr0.le (by linarith)) hb
  have h1 : 0 < h * (h - a) := mul_pos hh (by linarith)
  have h2 : 0 < h * (r - a) := mul_pos hh (by linarith)
  have h3 : 0 < (1 - r) * (r - h) := by linarith
  have h4 : h < r := by
    by_contra hq
    have := mul_nonneg (by linarith : 0 ≤ 1 - r) (sub_nonneg.2 (not_lt.1 hq))
    linarith
  have h5 := mul_nonneg (by linarith : 0 ≤ h - (1 - r)) (by linarith : 0 ≤ r - h)
  linarith

/-- The contradiction with `FTwo` for `h (r-d) ≤ (1-r) R`. -/
private theorem case_le {d a b r v h F S N sg : ℝ} (hb1 : b ≤ 1) (hb : 0 ≤ b) (hd : 0 ≤ d) (hbd : b ≤ d)
    (hX : 0 < 1 - b - a) (hr : r < 1) (hr0 : 0 < r) (hu : 1 - r ≤ h) (hav : a < v) (hvh : v ≤ h)
    (hvr : v < r) (hS : 0 < S) (hsg : 0 < sg)
    (hF : F * (d + (1 - b - a)) = r * (1 - b - a) - d * (h - v))
    (hG0 : 0 < (1 - b) * F - (1 - b - a) * h)
    (hN : h * N = sg * (h * (r - d) - (1 - r) * (1 - b - h)) + (1 - r) * S)
    (hst : r * (1 - b - a) * S < ((1 - b) * F - (1 - b - a) * h) * N)
    (hc : h * (r - d) ≤ (1 - r) * (1 - b - h)) : False := by
  have hh : 0 < h := by linarith
  have hF0 : 0 < F := by
    by_contra hn
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - b) (neg_nonneg.2 (not_lt.1 hn))
    have h2 := mul_pos hX hh
    linarith
  have hFx : (1 - a) * F ≤ r * (1 - b - a) := by
    have h1 := mul_nonneg hF0.le (by linarith : 0 ≤ d - b)
    have h2 := mul_nonneg hd (by linarith : 0 ≤ h - v)
    linarith
  have hU := lemma_U hb hr hr0 hu hav hvh hvr
  have h1 := mul_le_mul_of_nonneg_left hFx
    (mul_nonneg (by linarith : 0 ≤ 1 - r) (by linarith : 0 ≤ 1 - b))
  have h2 := mul_le_mul_of_nonneg_left hU hX.le
  have h3 : (1 - a) * ((1 - r) * ((1 - b) * F - (1 - b - a) * h))
      ≤ (1 - a) * (h * r * (1 - b - a)) := by linarith
  have h4 := le_of_mul_le_mul_left h3 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 hS.le
  have h6 := mul_nonneg (mul_pos hG0 hsg).le (sub_nonneg.2 hc)
  have h7 := mul_lt_mul_of_pos_left hst hh
  have h8 : h * (((1 - b) * F - (1 - b - a) * h) * N) = ((1 - b) * F - (1 - b - a) * h) *
      (sg * (h * (r - d) - (1 - r) * (1 - b - h)) + (1 - r) * S) := by rw [← hN]; ring
  linarith

/-- Lemma B, `a ≥ b`, times `D₀ x`. -/
private theorem B_a {a b v h F1 : ℝ} (hab : b ≤ a) (ha : 0 < a) (hb : 0 < b) (ha1 : a < 1)
    (hX : 0 < 1 - b - a) (hav : a < v) (hvh : v ≤ h) (hv1 : v < 1) (hy : h < 1 - b)
    (hS : 0 < (1 - v) * (1 - b) - h * (1 - a))
    (hF1 : F1 * (a + (1 - b - a)) = (1 - b - a) - a * (h - v)) :
    (1 - v) * ((1 - b) * F1 - (1 - b - a) * h) * ((1 - b - a * h) * (1 - a))
      ≤ h * ((1 - a) * ((1 - b) * v - h * a)) * (1 - a)
        + (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a)) * (1 - b - a * h) := by
  have hh : 0 < h := by linarith
  have hv : 0 < v := by linarith
  have hx : 0 < 1 - a := by linarith
  have hs : 0 < 1 - v := by linarith
  have hg : (1 - b) * F1 = (1 - b - a) - a * (h - v) := by linarith
  rw [hg]
  have hT : 0 ≤ (1 - a) * (h * b * v) + (1 - a) * ((1 - v) * a * (h - v))
      + (1 - v) * (1 - b - a) * (a - b) := by
    have e1 : 0 ≤ (1 - a) * (h * b * v) := by positivity
    have e2 : 0 ≤ (1 - a) * ((1 - v) * a * (h - v)) :=
      mul_nonneg hx.le (mul_nonneg (by positivity) (by linarith))
    have e3 : 0 ≤ (1 - v) * (1 - b - a) * (a - b) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hD : 0 ≤ (1 - b) * v - a * h := by
    have e1 := mul_nonneg (by linarith : 0 ≤ 1 - b) (by linarith : 0 ≤ v - a)
    have e2 := mul_nonneg ha.le (by linarith : 0 ≤ 1 - b - h)
    linarith
  have h1 := mul_nonneg hD hT
  have hT2 : 0 ≤ (1 - a) * (1 - v) * a * (h - v) + (1 - v) * (1 - b - a) * (a - b) := by
    have e2 : 0 ≤ (1 - a) * (1 - v) * a * (h - v) := mul_nonneg (by positivity) (by linarith)
    have e3 : 0 ≤ (1 - v) * (1 - b - a) * (a - b) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h2 := mul_nonneg hS.le hT2
  have h3 : 0 ≤ h * (1 - a) * (1 - v) * ((1 - b - a) * (a - b) * (1 - v)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hX.le (by linarith)) hs.le)
  have h4 : 0 ≤ (1 - b) * (1 - v) * ((1 - a) * (h * b * v)) := by
    have : 0 < 1 - b := by linarith
    positivity
  nlinarith

/-- Lemma B, `b ≥ a`, times `D₀ y`. -/
private theorem B_b {a b v h F1 : ℝ} (hab : a ≤ b) (ha : 0 < a) (hX : 0 < 1 - b - a)
    (hav : a < v) (hvh : v ≤ h) (hy : h < 1 - b)
    (hS : 0 < (1 - v) * (1 - b) - h * (1 - a))
    (hF1 : F1 * (b + (1 - b - a)) = (1 - b - a) - b * (h - v)) :
    (1 - v) * ((1 - b) * F1 - (1 - b - a) * h) * ((1 - b - b * h) * (1 - b))
      ≤ h * ((1 - a) * ((1 - b) * v - h * a)) * (1 - b)
        + (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a)) * (1 - b - b * h) := by
  have hh : 0 < h := by linarith
  have hb : 0 < b := by linarith
  have hx : 0 < 1 - a := by linarith
  have hy0 : 0 < 1 - b := by linarith
  have hyv : 0 ≤ (1 - b) * v - h * a := by
    have e1 := mul_nonneg hy0.le (by linarith : 0 ≤ v - a)
    have e2 := mul_nonneg ha.le (by linarith : 0 ≤ 1 - b - h)
    linarith
  -- the statement with `D₀` replaced by `y`
  have key : (1 - v) * ((1 - b) * F1 - (1 - b - a) * h) * (1 - b)
      ≤ h * ((1 - a) * ((1 - b) * v - h * a))
        + (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a)) := by
    have e1 : 0 ≤ ((1 - v) * (1 - b) - h * (1 - a)) * ((1 - b) * b * (h - v)) :=
      mul_nonneg hS.le (mul_nonneg (by positivity) (by linarith))
    have e2 : 0 ≤ ((1 - v) * (1 - b) - h * (1 - a)) * ((b - a) * (1 - b - a)) :=
      mul_nonneg hS.le (mul_nonneg (by linarith) hX.le)
    have e3 : 0 ≤ h * h * (1 - a) * ((b - a) * (1 - b - a)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) hX.le)
    have e4 : (1 - a) * ((1 - v) * ((1 - b) * F1 - (1 - b - a) * h) * (1 - b))
        ≤ (1 - a) * (h * ((1 - a) * ((1 - b) * v - h * a))
          + (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a))) := by
      linear_combination e1 + e2 + e3 + ((1 - v) * (1 - b) * (1 - b)) * hF1
    exact le_of_mul_le_mul_left e4 hx
  have hD0 : 0 ≤ 1 - b - b * h := by
    have := mul_nonneg hb.le (by linarith : 0 ≤ 1 - b - h)
    have := mul_nonneg hb.le hb.le
    have := mul_pos hb ha
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right key hD0
  have h2 : 0 ≤ h * ((1 - a) * ((1 - b) * v - h * a)) * (b * h) := by positivity
  linarith

/-- Lemma V, `a ≥ b`. -/
private theorem V_a {a b v h F1 : ℝ} (hab : b ≤ a) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 ≤ 1 - b - a)
    (hvh : v ≤ h) (hF1 : F1 * (a + (1 - b - a)) = (1 - b - a) - a * (h - v)) :
    ((1 - b) * F1 - (1 - b - a) * h) * (1 - a) ≤ (1 - b - a) * (1 - b - h + h * a) := by
  have h1 := mul_nonneg hX (sub_nonneg.2 hab)
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.2 ha1) ha) (sub_nonneg.2 hvh)
  linear_combination h1 + h2 + (1 - a) * hF1

/-- Lemma V, `b ≥ a`. -/
private theorem V_b {a b v h F1 : ℝ} (hab : a ≤ b) (hb : 0 ≤ b) (ha1 : a < 1) (hX : 0 ≤ 1 - b - a)
    (hb1 : b ≤ 1) (hvh : v ≤ h) (hF1 : F1 * (b + (1 - b - a)) = (1 - b - a) - b * (h - v)) :
    ((1 - b) * F1 - (1 - b - a) * h) * (1 - b) ≤ (1 - b - a) * (1 - b - h + h * b) := by
  have h1 := mul_nonneg (mul_nonneg (sub_nonneg.2 hb1) hX) (sub_nonneg.2 hab)
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 hb1) (sub_nonneg.2 hb1)) hb)
    (sub_nonneg.2 hvh)
  have h3 : (1 - a) * (((1 - b) * F1 - (1 - b - a) * h) * (1 - b))
      ≤ (1 - a) * ((1 - b - a) * (1 - b - h + h * b)) := by
    linear_combination h1 + h2 + (1 - b) * (1 - b) * hF1
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- The contradiction with `FTwo` for `(1-r) R ≤ h (r-d)`. Here `V = x (y v - h a)`, `s = sg + t h`. -/
private theorem case_gt {d r M X y h t W V G g S N sg : ℝ} (hM : M ≤ d) (hrM : r * M ≤ d) (hM1 : M < 1)
    (hh : 0 < h) (hD0 : 0 < y - M * h) (hX : 0 < X) (hS : 0 < S) (hN0 : 0 < N) (hr : r ≤ 1)
    (ht : 0 < t) (hW : 0 < W) (hG : r * W < t * G) (hGg : G ≤ g)
    (hi : V ≤ W * (r * y - d * h))
    (hB : (sg + t * h) * g * ((y - M * h) * (1 - M)) ≤ h * V * (1 - M) + X * S * (y - M * h))
    (hV : g * (1 - M) ≤ X * (y - h + h * M))
    (hN : h * N = sg * (h * (r - d) - (1 - r) * (y - h)) + (1 - r) * S)
    (hst : r * X * S < G * N)
    (hc : (1 - r) * (y - h) ≤ h * (r - d)) : False := by
  have hl : 0 < 1 - M := by linarith
  have h1 : V ≤ t * g * (y - M * h) := by
    have e1 : 0 ≤ W * h * (d - r * M) := mul_nonneg (by positivity) (by linarith)
    have e2 := mul_lt_mul_of_pos_right hG hD0
    have e3 := mul_le_mul_of_nonneg_left hGg (mul_pos ht hD0).le
    linarith
  -- `sg g l ≤ X S`
  have h2 : sg * g * (1 - M) ≤ X * S := by
    have e1 := mul_le_mul_of_nonneg_left h1 (mul_pos hh hl).le
    have e2 : (y - M * h) * (sg * g * (1 - M)) ≤ (y - M * h) * (X * S) := by linarith
    exact le_of_mul_le_mul_left e2 hD0
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hc)
  have h4 := mul_le_mul_of_nonneg_left hV (mul_nonneg (by linarith : 0 ≤ 1 - r) hS.le)
  have h5 := mul_le_mul_of_nonneg_right hGg (mul_pos hN0 (mul_pos hh hl)).le
  have h6 := mul_lt_mul_of_pos_right hst (mul_pos hh hl)
  have h7 : g * (1 - M) * (h * N) = g * (1 - M) *
      (sg * (h * (r - d) - (1 - r) * (y - h)) + (1 - r) * S) := by rw [hN]
  have h8 : 0 ≤ h * X * S * (d - M) := mul_nonneg (by positivity) (by linarith)
  linarith

/-! ## The views on a segment -/

private theorem small_step {A B : ℝ} (hA : 0 < A) : ∃ q, 0 < q ∧ q ≤ 1 ∧ 0 < (1 - q) * A + q * B := by
  refine ⟨A / (2 * (A + |B|)), by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]
    have := abs_nonneg B
    linarith
  · have h0 : 0 < 2 * (A + |B|) := by positivity
    have h1 := neg_abs_le B
    have h2 := abs_nonneg B
    have : (1 - A / (2 * (A + |B|))) * A + A / (2 * (A + |B|)) * B
        = A * (2 * (A + |B|) - A + B) / (2 * (A + |B|)) := by
      field_simp
    rw [this]
    exact div_pos (mul_pos hA (by linarith)) h0

/-- Two linear functions of `l` that are not both positive for `l₀ ≤ l ≤ 1`. Here `l₀ : 1 - l₀ = A₁ : A₂`, first number `(1-l) T + l S₁`, second `(1-l) P - l Q`. -/
private theorem crossing {A1 A2 P Q T S1 : ℝ} (h1 : 0 < A1) (h2 : 0 < A2) (hP : 0 < P) (hQ : 0 ≤ Q)
    (hC : ∀ l : ℝ, A1 * (1 - l) ≤ A2 * l → l ≤ 1 →
      ¬ (0 < (1 - l) * T + l * S1 ∧ 0 < (1 - l) * P - l * Q)) :
    P * A2 ≤ A1 * Q ∨ P * S1 ≤ Q * (-T) := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  have hs : 0 < A1 + A2 := by positivity
  have hm : 0 < P + Q := by positivity
  have hf : 0 < (Q * T + P * S1) / (P + Q) := div_pos (by linarith) hm
  obtain ⟨q, q0, q1, hq⟩ := small_step (B := (A2 * T + A1 * S1) / (A1 + A2)) hf
  have k0 : 0 < (P * A2 - A1 * Q) / (A1 + A2) := div_pos (by linarith) hs
  have k1 : 0 < (P * A2 - A1 * Q) / (P + Q) := div_pos (by linarith) hm
  refine hC ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2))) ?_ ?_ ⟨?_, ?_⟩
  · have e : A2 * ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2)))
        - A1 * (1 - ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2))))
        = (1 - q) * ((P * A2 - A1 * Q) / (P + Q)) := by
      field_simp
      ring
    have := mul_nonneg (by linarith : 0 ≤ 1 - q) k1.le
    linarith
  · have e1 : P / (P + Q) ≤ 1 := by rw [div_le_one hm]; linarith
    have e2 : A1 / (A1 + A2) ≤ 1 := by rw [div_le_one hs]; linarith
    have e3 := mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ 1 - q)
    have e4 := mul_le_mul_of_nonneg_left e2 q0.le
    linarith
  · have e : (1 - ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2)))) * T
        + ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2))) * S1
        = (1 - q) * ((Q * T + P * S1) / (P + Q)) + q * ((A2 * T + A1 * S1) / (A1 + A2)) := by
      field_simp
      ring
    rw [e]
    exact hq
  · have e : (1 - ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2)))) * P
        - ((1 - q) * (P / (P + Q)) + q * (A1 / (A1 + A2))) * Q
        = q * ((P * A2 - A1 * Q) / (A1 + A2)) := by
      field_simp
      ring
    rw [e]
    exact mul_pos q0 k0

end BranchOne

/-! ## The numbers of the statement -/

/-- `ρ ε` -/
def epsR (d x y p e z r s h : ℝ) : ℝ :=
  (r - d) * (e - (1 - z)) - (r - p) * (y - (1 - x)) - (p - d) * (h - (1 - s))
/-- `ρ U₁` -/
def U1R (d y p z r h : ℝ) : ℝ := (r - d) * ((1 - y) - (1 - z)) + (p - d) * (y - h)
/-- `D = r y - d h` -/
def DD (d y r h : ℝ) : ℝ := r * y - d * h
/-- `D (1 - B)`, as `B D = r a - d v` -/
def DB (d x y r s h : ℝ) : ℝ := r * y - d * h - (r * (1 - x) - d * (1 - s))
/-- `ρ D ((1 - B) U₁ - ε)` -/
def gap (d x y p e z r s h : ℝ) : ℝ :=
  DB d x y r s h * U1R d y p z r h - epsR d x y p e z r s h * DD d y r h
/-- `P = t R - c` -/
def PP (x y s h t : ℝ) : ℝ := t * (y - h) - ((1 - s) - (1 - x))
/-- `Q = W ρ - t y R + a c` -/
def QQ (d x y r s h w t : ℝ) : ℝ :=
  w * d * (r - d) - t * y * (y - h) + (1 - x) * ((1 - s) - (1 - x))
/-- `S₁ = t y h - a s - W u` -/
def SS (d x y r s h w t : ℝ) : ℝ := t * y * h - (1 - x) * s - w * d * (1 - r)

/-- The first of two consequences of `CC`, times `ρ`: `ρ (ρ ε) Q ≥ P · ρ D ((1-B) U₁ - ε)`. -/
def Eight (d x y p e z r s h w t : ℝ) : Prop :=
  PP x y s h t * gap d x y p e z r s h ≤ (r - d) * epsR d x y p e z r s h * QQ d x y r s h w t

/-- The second of two consequences of `CC`: `t X S ≤ W (ρ (s - t h) + u P)`. -/
def FTwo (d x y r s h w t : ℝ) : Prop :=
  t * (y - (1 - x)) * (s * y - h * x)
    ≤ w * d * ((r - d) * (s - t * h) + (1 - r) * PP x y s h t)

/-- The views from `x j` to a point between `x k` and `x (3 + i)` do not work: The two products are not both positive. The parameter `l` starts at the point `l₀` where the view is parallel to the plane of the three lower vertices. The condition `l₀ ≤ l` is `ρ (ρ ε) (1-l) ≤ ρ D ((1-B) U₁ - ε) l`. -/
def CC (d x y p e z r s h w t : ℝ) : Prop :=
  ∀ l : ℝ, (r - d) * epsR d x y p e z r s h * (1 - l) ≤ gap d x y p e z r s h * l → l ≤ 1 →
    ¬ (0 < (1 - l) * (t * h - s) + l * SS d x y r s h w t ∧
      0 < (1 - l) * PP x y s h t - l * QQ d x y r s h w t)

open BranchOne in
/-- `CC` gives `Eight` or `FTwo`. -/
private theorem eight_or_fTwo {d x y p e z r s h w t : ℝ} (hdr : d < r)
    (heps : 0 < epsR d x y p e z r s h) (hg : 0 < gap d x y p e z r s h)
    (hQ : 0 ≤ QQ d x y r s h w t) (hC : CC d x y p e z r s h w t) :
    Eight d x y p e z r s h w t ∨ FTwo d x y r s h w t := by
  have hA : 0 < (r - d) * epsR d x y p e z r s h := mul_pos (by linarith) heps
  rcases le_or_gt (PP x y s h t) 0 with hP | hP
  · left
    have h1 := mul_nonneg hA.le hQ
    have h2 := mul_nonneg (neg_nonneg.2 hP) hg.le
    unfold Eight
    linarith
  · rcases crossing hA hg hP hQ hC with h8 | h2
    · exact Or.inl h8
    · right
      unfold FTwo
      unfold SS QQ PP at h2
      unfold PP
      linarith

open BranchOne in
/-- The three cases together, in the letters `a, b, L, v`, with `α`, `η` (`ε = α η`), `U = U₁`. -/
private theorem core {d a b p e L r v h W t al eta U : ℝ}
    (hd : 0 < d) (hdr : d < r) (hr : r ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hv1 : v < 1) (hh : 0 < h) (hy : h < 1 - b) (hW : 0 < W) (ht : 0 < t)
    (had : a ≤ d) (hbd : b ≤ d) (hu : 1 - r ≤ h) (hvh : v ≤ h) (hX : 0 < 1 - b - a)
    (hvr : v < r) (hav : a < v)
    (hal : 0 < al) (hal1 : al < 1) (heta : 0 < eta) (hp : p = d + al * (r - d))
    (he : e = al * eta + L + (1 - al) * (1 - b - a) + al * (h - v))
    (hU : U = b - L + al * (1 - b - h))
    (P12 : e * (d + (1 - b - a)) ≤ t * ((1 - b - a) * (p - L) - d * e))
    (P21 : (t * h + v) * (d + (1 - b - a)) ≤ r * (1 - b - a) - d * (h - v))
    (S1 : a * (1 - v) + W * (1 - r) < t * (1 - b) * h)
    (S2 : t * (1 - b) * (1 - b - h) - a * (v - a) ≤ W * (r - d))
    (hi : (1 - a) * ((1 - b) * v - h * a) ≤ W * (r * (1 - b) - d * h))
    (hg : al * eta * (r * (1 - b) - d * h) < (r * (1 - b) - d * h - (r * a - d * v)) * U)
    (h82 : (t * (1 - b - h) - (v - a)) * ((r * (1 - b) - d * h - (r * a - d * v)) * U
          - al * eta * (r * (1 - b) - d * h))
        ≤ (r - d) * (al * eta) * (W * (r - d) - t * (1 - b) * (1 - b - h) + a * (v - a)) ∨
      t * (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a))
        ≤ W * ((r - d) * (1 - v - t * h) + (1 - r) * (t * (1 - b - h) - (v - a)))) :
    0 < p * W - e * a - t * (1 - b) * L := by
  by_contra hE
  have hE := not_lt.1 hE
  have hr0 : 0 < r := by linarith
  have hx : 0 < 1 - a := by linarith
  have hy0 : 0 < 1 - b := by linarith
  have hdX : 0 < d + (1 - b - a) := by linarith
  have hJ : 0 ≤ h - v := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F * (d + (1 - b - a)) = r * (1 - b - a) - d * (h - v) :=
    ⟨_, div_mul_cancel₀ _ hdX.ne'⟩
  obtain ⟨c0, hc⟩ : ∃ c0, c0 * (d + (1 - b - a)) = d := ⟨_, div_mul_cancel₀ _ hdX.ne'⟩
  obtain ⟨C, hC⟩ : ∃ C, C * (1 + t) = (1 - b - a) + c0 * (a + t * (a + (1 - b - a))) :=
    ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  have hc0 : 0 < c0 := by
    have : 0 * (d + (1 - b - a)) < c0 * (d + (1 - b - a)) := by linarith
    exact lt_of_mul_lt_mul_right this hdX.le
  have hc01 : c0 < 1 := by
    have : c0 * (d + (1 - b - a)) < 1 * (d + (1 - b - a)) := by linarith
    exact lt_of_mul_lt_mul_right this hdX.le
  have hC0 : 0 < C := by
    have e1 : 0 < c0 * (a + t * (a + (1 - b - a))) := by
      have : 0 < a + (1 - b - a) := by linarith
      positivity
    have : 0 * (1 + t) < C * (1 + t) := by linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hN : t * h + v ≤ F := by
    have : (t * h + v) * (d + (1 - b - a)) ≤ F * (d + (1 - b - a)) := by linarith
    exact le_of_mul_le_mul_right this hdX
  have hFc : F = r - c0 * (r + (h - v)) := by
    have : F * (d + (1 - b - a)) = (r - c0 * (r + (h - v))) * (d + (1 - b - a)) := by
      linear_combination hF + (r + (h - v)) * hc
    exact mul_right_cancel₀ hdX.ne' this
  have hs := mid_sum hp he hc hF hdX P12
  have hLb := L_bound he hs
  have hL := L_lt hal.le hal1.le hX.le ht.le hc0.le (mul_pos hal heta) hN hLb
  have hlow := low hal hal1 hX.le ht ha.le hd hW hp hN hC hs hLb (by
    linear_combination hE)
  have hFy := F_lt hd ha hbd hr hJ hX hF
  have hlow' : r * W < t * ((1 - b) * F - (1 - b - a) * h - C * eta) := by
    linear_combination hlow
  have hG : r * W < t * ((1 - b) * F - (1 - b - a) * h) := by
    have : 0 < t * (C * eta) := by positivity
    linarith
  -- the larger one of `a`, `b`
  obtain ⟨M, F1, hM0, hMd, hM1, hMX, hF1, hg3, hBV⟩ : ∃ M F1 : ℝ, 0 ≤ M ∧ M ≤ d ∧ M < 1 ∧
      1 - (1 - b - a) ≤ 2 * M ∧
      F1 * (M + (1 - b - a)) = (1 - b - a) - M * (h - v) ∧
      (1 - b) * F1 - (1 - b - a) * h ≤ (1 - a) * (1 - b - h) + a * (v - a) ∧
      (0 < (1 - v) * (1 - b) - h * (1 - a) →
        (1 - v) * ((1 - b) * F1 - (1 - b - a) * h) * ((1 - b - M * h) * (1 - M))
          ≤ h * ((1 - a) * ((1 - b) * v - h * a)) * (1 - M)
            + (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a)) * (1 - b - M * h) ∧
        ((1 - b) * F1 - (1 - b - a) * h) * (1 - M)
          ≤ (1 - b - a) * (1 - b - h + h * M)) := by
    rcases le_total b a with hab | hab
    · obtain ⟨F1, hF1⟩ : ∃ F1, F1 * (a + (1 - b - a)) = (1 - b - a) - a * (h - v) :=
        ⟨_, div_mul_cancel₀ _ (by linarith)⟩
      exact ⟨a, F1, ha.le, had, by linarith, by linarith, hF1, g_le_a hab (by linarith) hF1,
        fun hS => ⟨B_a hab ha hb (by linarith) hX hav hvh hv1 hy hS hF1,
          V_a hab ha.le (by linarith) hX.le hvh hF1⟩⟩
    · obtain ⟨F1, hF1⟩ : ∃ F1, F1 * (b + (1 - b - a)) = (1 - b - a) - b * (h - v) :=
        ⟨_, div_mul_cancel₀ _ (by linarith)⟩
      exact ⟨b, F1, hb.le, hbd, by linarith, by linarith, hF1,
        g_le_b hab ha.le (by linarith) hX.le hy.le hvh hF1,
        fun hS => ⟨B_b hab ha hX hav hvh hy hS hF1,
          V_b hab hb.le (by linarith) hX.le (by linarith) hvh hF1⟩⟩
  have hFF := F_le hM0 hMd hr hJ hX hF hF1
  have hGg : (1 - b) * F - (1 - b - a) * h ≤ (1 - b) * F1 - (1 - b - a) * h := by
    have := mul_le_mul_of_nonneg_left hFF hy0.le
    linarith
  have hG3 := hGg.trans hg3
  have hrM : r * M ≤ d := by
    have := mul_nonneg (by linarith : 0 ≤ 1 - r) hM0
    linarith
  rcases le_or_gt (t * (1 - b - h) - (v - a)) 0 with hP | hP
  · exact branch_neg ht ha hb hd hh hy hW hP hN hFy hG hG3 hi
  rcases h82 with h8 | hF2
  · have h6 := six ht ha hb hav hvh hy hP (by linarith)
    have h5 := five ht ha (by linarith) hd hh hW hlow' hG3 hi h6
    have hF1M : F * (M + (1 - b - a)) ≤ 1 - b - a := by
      have e1 := mul_le_mul_of_nonneg_right hFF (by linarith : 0 ≤ M + (1 - b - a))
      have e2 := mul_nonneg hM0 hJ
      linarith
    have hcM : M ≤ c0 * (M + (1 - b - a)) := by
      have e1 := mul_nonneg (by linarith : 0 ≤ 1 - c0) (sub_nonneg.2 hMd)
      linarith
    have h4a := four_aux (by linarith) hM1.le hMX hh.le hy.le hX.le hF1M hcM
    have h4 := four hr0 hdr hrM hX.le hy.le h4a
    have hQ := Q_lt ht ha hr0 hdr hP hlow' h4
    have hCl := C_low ht ha hX (by linarith) had hr hJ rfl hc0 hc01 hc hFc hN hC
    refine eight_false (F := F) hx hy0 hX hJ hr0 (sub_pos.2 hdr) ht hC0 heta hal hc0 ?_ ?_ ?_ ?_ ?_ ?_ h5 hQ
      hg h8
    · have e1 := mul_nonneg hr0.le (sub_nonneg.2 hbd)
      have e2 := mul_nonneg hd.le (by linarith : 0 ≤ 1 - r)
      have e3 := mul_nonneg (sub_pos.2 hdr).le ha.le
      linarith
    · have := mul_nonneg hd.le (sub_nonneg.2 hy.le)
      linarith
    · have e1 := mul_nonneg hd.le (mul_nonneg hy0.le (sub_nonneg.2 hav.le))
      have e2 := mul_nonneg hd.le (mul_nonneg ha.le (sub_nonneg.2 hy.le))
      linarith
    · have := mul_nonneg (by linarith : 0 ≤ 1 - al) hb.le
      rw [hU]
      linarith
    · have := mul_nonneg (by linarith : 0 ≤ 1 - c0) (by linarith : 0 ≤ 1 - r)
      rw [hFc]
      linarith
    · linear_combination hCl
  · -- `Q sg ≥ P S₁ > 0`
    have hsg : 0 < 1 - v - t * h := by
      by_contra hn
      have e1 := mul_nonneg (sub_nonneg.2 S2) (neg_nonneg.2 (not_lt.1 hn))
      have e2 := mul_pos hP (sub_pos.2 S1)
      linarith
    have hS : 0 < (1 - v) * (1 - b) - h * (1 - a) := by
      have e1 := mul_pos (sub_pos.2 hy) hsg
      have e2 := mul_pos hh hP
      linarith
    have hN0 : 0 < (r - d) * (1 - v - t * h) + (1 - r) * (t * (1 - b - h) - (v - a)) :=
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) hsg) (mul_nonneg (by linarith) hP.le)
    have hNid : h * ((r - d) * (1 - v - t * h) + (1 - r) * (t * (1 - b - h) - (v - a)))
        = (1 - v - t * h) * (h * (r - d) - (1 - r) * (1 - b - h))
          + (1 - r) * ((1 - v) * (1 - b) - h * (1 - a)) := by ring
    have hst : r * (1 - b - a) * ((1 - v) * (1 - b) - h * (1 - a))
        < ((1 - b) * F - (1 - b - a) * h)
          * ((r - d) * (1 - v - t * h) + (1 - r) * (t * (1 - b - h) - (v - a))) := by
      have e1 := mul_le_mul_of_nonneg_left hF2 hr0.le
      have e2 := mul_lt_mul_of_pos_right hG hN0
      refine lt_of_mul_lt_mul_left (a := t) ?_ ht.le
      linarith
    have hG0 : 0 < (1 - b) * F - (1 - b - a) * h := by
      have e1 := mul_pos hr0 hW
      refine lt_of_mul_lt_mul_left (a := t) ?_ ht.le
      linarith
    rcases le_total (h * (r - d)) ((1 - r) * (1 - b - h)) with hcs | hcs
    · have hr' : r < 1 := by
        by_contra hn
        have e1 := mul_pos hh (sub_pos.2 hdr)
        have e2 := mul_nonneg (by linarith : 0 ≤ r - 1) (sub_pos.2 hy).le
        linarith
      exact case_le (by linarith) hb.le hd.le hbd hX hr' hr0 hu hav hvh hvr hS hsg hF hG0 hNid hst hcs
    · obtain ⟨hB, hV⟩ := hBV hS
      have hD0 : 0 < 1 - b - M * h := by
        have := mul_nonneg (by linarith : 0 ≤ 1 - M) hh.le
        linarith
      exact case_gt hMd hrM hM1 hh hD0 hX hS hN0 hr ht hW hG hGg hi
        (by rw [show 1 - v - t * h + t * h = 1 - v by ring]; exact hB) hV hNid hst hcs

/-- **The first product** with `Eight` or `FTwo` instead of `CC`. -/
private theorem branch_one_of {d x y p e z r s h w t : ℝ} (H : Hyp d x y p e z r s h w t)
    (hi : x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (r * y - d * h))
    (hg : 0 < gap d x y p e z r s h)
    (h82 : Eight d x y p e z r s h w t ∨ FTwo d x y r s h w t) :
    0 < p * (w * d) - e * (1 - x) - t * y * (1 - z) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = 1 - a := ⟨1 - x, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = 1 - b := ⟨1 - y, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, s = 1 - v := ⟨1 - s, by ring⟩
  obtain ⟨L, rfl⟩ : ∃ L, z = 1 - L := ⟨1 - z, by ring⟩
  have hdr : d < r := H.dp.trans H.pr
  have hrho : 0 < r - d := by linarith
  have hpd : 0 < p - d := by linarith [H.dp]
  obtain ⟨al, hal⟩ : ∃ al, al * (r - d) = p - d := ⟨_, div_mul_cancel₀ _ hrho.ne'⟩
  have hal0 : 0 < al := by
    have : 0 * (r - d) < al * (r - d) := by linarith
    exact lt_of_mul_lt_mul_right this hrho.le
  have hal1 : al < 1 := by
    have : al * (r - d) < 1 * (r - d) := by linarith [H.pr]
    exact lt_of_mul_lt_mul_right this hrho.le
  obtain ⟨eta, heta⟩ : ∃ eta, eta * al = e - L - (1 - al) * (1 - b - a) - al * (h - v) :=
    ⟨_, div_mul_cancel₀ _ hal0.ne'⟩
  have heps : epsR d (1 - a) (1 - b) p e (1 - L) r (1 - v) h = (r - d) * (al * eta) := by
    unfold epsR
    linear_combination (-(1 - b - a - (h - v))) * hal - (r - d) * heta
  have hU1 : U1R d (1 - b) p (1 - L) r h = (r - d) * (b - L + al * (1 - b - h)) := by
    unfold U1R
    linear_combination (-(1 - b - h)) * hal
  have hgap : gap d (1 - a) (1 - b) p e (1 - L) r (1 - v) h = (r - d) *
      ((r * (1 - b) - d * h - (r * a - d * v)) * (b - L + al * (1 - b - h))
        - al * eta * (r * (1 - b) - d * h)) := by
    unfold gap
    rw [heps, hU1]
    unfold DB DD
    ring
  have heta0 : 0 < eta := by
    have h1 : 0 < epsR d (1 - a) (1 - b) p e (1 - L) r (1 - v) h := by
      unfold epsR
      linarith [H.eps]
    rw [heps] at h1
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h1 hrho.le) hal0.le
  have hg' : 0 < (r * (1 - b) - d * h - (r * a - d * v)) * (b - L + al * (1 - b - h))
        - al * eta * (r * (1 - b) - d * h) := by
    rw [hgap] at hg
    exact pos_of_mul_pos_right hg hrho.le
  have P12 := H.P12
  have P21 := H.P21
  have S1 := H.S1
  have S2 := H.S2
  have h1 := H.x_lt
  have h2 := H.y_lt
  have h4 := H.s_pos
  have h5 := H.J_lt
  have h6 := H.hv
  have h7 := H.sx
  have h8 := H.Z_pos
  have h9 := H.da
  have h10 := H.db
  simp only [sub_sub_cancel] at P12 P21 S1 S2 hi h5 h6 h8 h9 h10 ⊢
  refine core (al := al) (eta := eta) H.d_pos hdr H.r_lt (by linarith) (by linarith) (by linarith)
    H.h_pos H.hy (mul_pos H.w_pos H.d_pos) H.t_pos h9 h10 H.hu h6 (by linarith) (by linarith)
    (by linarith) hal0 hal1 heta0 (by linarith) (by linarith) rfl P12 P21 S1 S2 hi (by linarith) ?_
  rcases h82 with h8 | hF
  · left
    unfold Eight at h8
    rw [heps, hgap] at h8
    unfold PP QQ at h8
    simp only [sub_sub_cancel] at h8
    have hr2 : 0 < (r - d) := hrho
    refine le_of_mul_le_mul_left (a := r - d) ?_ hr2
    linarith
  · right
    unfold FTwo PP at hF
    simp only [sub_sub_cancel] at hF
    exact hF

/-- **The first product is positive**, if the product `b j i` is small. This is the hypothesis `hi`. -/
theorem branch_one {d x y p e z r s h w t : ℝ} (H : Hyp d x y p e z r s h w t)
    (hi : x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (r * y - d * h))
    (hg : 0 < gap d x y p e z r s h) (hC : CC d x y p e z r s h w t) :
    0 < p * (w * d) - e * (1 - x) - t * y * (1 - z) := by
  refine branch_one_of H hi hg (eight_or_fTwo (H.dp.trans H.pr) ?_ hg ?_ hC)
  · unfold epsR
    linarith [H.eps]
  · unfold QQ
    linarith [H.S2]

/-! ## The hypotheses are satisfiable -/

/-- All hypotheses of `branch_one`, with `P > 0`, `FTwo` true and `Eight` false. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧
    x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (r * y - d * h) ∧ 0 < gap d x y p e z r s h ∧
    CC d x y p e z r s h w t ∧ 0 < PP x y s h t ∧ FTwo d x y r s h w t ∧
    ¬ Eight d x y p e z r s h w t := by
  refine ⟨21/100, 93/100, 88/100, 81/100, 45/100, 75/100, 90/100, 86/100, 20/100, 859/100,
    158/100, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · norm_num
  · norm_num [gap, DB, DD, U1R, epsR]
  · intro l h1 h2 h3
    norm_num [gap, DB, DD, U1R, epsR, PP, QQ, SS] at h1 h3
    linarith [h3.1, h3.2]
  · norm_num [PP]
  · norm_num [FTwo, PP]
  · norm_num [Eight, gap, DB, DD, U1R, epsR, PP, QQ]

/-- The hypotheses of `branch_one_of`, with `P > 0` and `Eight`. -/
example : ∃ d x y p e z r s h w t : ℝ, Hyp d x y p e z r s h w t ∧
    x * (y * (1 - s) - h * (1 - x)) ≤ w * d * (r * y - d * h) ∧ 0 < gap d x y p e z r s h ∧
    0 < PP x y s h t ∧ Eight d x y p e z r s h w t := by
  refine ⟨16/100, 97/100, 96/100, 89/100, 70/100, 87/100, 90/100, 80/100, 25/100, 1033/100,
    129/100, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · norm_num
  · norm_num [gap, DB, DD, U1R, epsR]
  · norm_num [PP]
  · norm_num [Eight, gap, DB, DD, U1R, epsR, PP, QQ]

end MinimalityExtra.NonpositiveProduct.Numbers
