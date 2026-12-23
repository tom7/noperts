module

public import Minimality.A49s1
public import Minimality.A50
public import Minimality.A50d

@[expose] public section

set_option autoImplicit false

/-!
# Astra A53: `A49.ResPos` (`PltLeft`, `t < 1`, `k > 0`)

Pure scalar part (A53 sec. 2, 3) first (`scalarCore`); then the A50 sec. 2 cuts in general metric (`cutB_core`, `cutS_core`,
from `A50d.splitMH` / `A50d.lex01234`), the facet-235 endpoint cut `cutQ`, and the wiring `resPos`.
Notation (A53): `A = x0-x1, B = x2-x1, C = x6-x1`; `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`;
Gram `g, i, j, k, X, Y`; projected `lam = i/X, nu = k/X, gp = g - lam i, Yp = Y - nu k, jp = j + lam k`,
`G0 = gp/Yp, rho = jp/Yp`; `Fd = f/d`, `eta = f/(d+e-1)`.
-/

namespace Minimality.A53

open Minimality.A49s1 (Gq)

/-! ## pure algebra -/

/-- A53 (1): `aq > bp`, `D = c - 1 > 0`, `eta (a+b) < D`. -/
private theorem st1 {p q r a b c w I J eta : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (ha : 0 < a) (hb : 0 < b)
    (hwp : w * p = q + r - 1) (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c)
    (hJ1 : J < 1) (hJI : I ≤ J) (h7 : b + c - 1 < w * a) (heta : eta * (p + q) < r - 1) :
    b * p < a * q ∧ 0 < c - 1 ∧ eta * (a + b) < c - 1 := by
  have k1 : (a * q - b * p) * (1 - J) = p * (w * a - b - c + 1) := by
    linear_combination (-a) * hwp - a * e8a + p * e8b
  have k2 : (a * q - b * p) * (J - I) = (p + q) * (c - 1) - (a + b) * (r - 1) := by
    linear_combination (a + b) * e8a - (p + q) * e8b
  have h1 : 0 < (a * q - b * p) * (1 - J) := by rw [k1]; exact mul_pos hp (by linarith)
  have h2 : b * p < a * q := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ b * p - a * q) (by linarith : (0:ℝ) ≤ 1 - J)]
  have h3 : (a + b) * (r - 1) ≤ (p + q) * (c - 1) := by
    nlinarith [mul_nonneg (sub_pos.2 h2).le (sub_nonneg.2 hJI)]
  have h4 : 0 < c - 1 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (add_pos ha hb) (sub_pos.2 hr), mul_nonneg (add_pos hp hq).le (neg_nonneg.2 hc)]
  refine ⟨h2, h4, ?_⟩
  have : eta * (a + b) * (p + q) < (c - 1) * (p + q) := by
    nlinarith [mul_lt_mul_of_pos_left heta (add_pos ha hb)]
  exact lt_of_mul_lt_mul_right this (add_pos hp hq).le

/-- the orthogonal projection perpendicular to `B` (A53 sec. 2). -/
private theorem gq_proj (g i j k X Y lam nu a0 a1 a2 b0 b1 b2 : ℝ) (hl : lam * X = i) (hn : nu * X = k) :
    Gq g i j k X Y a0 a1 a2 b0 b1 b2 = (g - lam * i) * a0 * b0 - (j + lam * k) * (a0 * b2 + a2 * b0) +
      (Y - nu * k) * a2 * b2 + X * (a1 - lam * a0 - nu * a2) * (b1 - lam * b0 - nu * b2) := by
  subst hl hn; unfold Gq; ring

/-- `mu = lam + (1 + nu) rho` (A53 sec. 2). -/
private theorem mu_eq53 {i j k X Y lam nu rho Yp jp mu : ℝ} (hl : lam * X = i) (hn : nu * X = k)
    (hYp : Yp = Y - nu * k) (hjp : jp = j + lam * k) (hrho : jp = rho * Yp) (hX : 0 < X) (hYp0 : 0 < Yp)
    (hmu : mu * (X * Y - k ^ 2) = i * (Y + k) + j * (X + k)) : mu = lam + (1 + nu) * rho := by
  subst hl hn hYp hjp
  have e : (lam + (1 + nu) * rho) * (X * (Y - nu * (nu * X))) = lam * X * (Y + nu * X) + j * (X + nu * X) := by
    linear_combination (-(1 + nu) * X) * hrho
  have e2 : mu * (X * (Y - nu * (nu * X))) = lam * X * (Y + nu * X) + j * (X + nu * X) := by
    rw [← hmu]; ring
  have hp : 0 < X * (Y - nu * (nu * X)) := mul_pos hX hYp0
  exact mul_right_cancel₀ hp.ne' (e2.trans e.symm)

/-- A53 (6) from A50 (16) in projected form `c (rho + z) <= a (G0 + z rho)`, `z >= 1`. -/
private theorem proj6 {a c G0 rho z : ℝ} (ha : 0 < a) (hz : 1 ≤ z) (hrho : 0 ≤ rho) (hG : rho ^ 2 < G0)
    (h4 : c * (rho + z) ≤ a * (G0 + z * rho)) : c + (c - a) * rho ≤ a * G0 := by
  have hpos : 0 < rho + z := by linarith
  have e : (G0 + z * rho) * (rho + 1) ≤ (G0 + rho) * (rho + z) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (sub_pos.2 hG).le]
  have key : c * (rho + 1) * (rho + z) ≤ a * (G0 + rho) * (rho + z) := by
    nlinarith [mul_le_mul_of_nonneg_left e ha.le, mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ rho + 1)]
  have := le_of_mul_le_mul_right key hpos
  nlinarith

/-- A53 (5): `w >= c / a` from (16) and `P . Z(xB) >= 0`. -/
private theorem w_ge {a c w G0 rho z : ℝ} (hpz : 0 < rho + z) (h4 : c * (rho + z) ≤ a * (G0 + z * rho))
    (hPZ : G0 + z * rho ≤ w * (rho + z)) (ha : 0 < a) : c ≤ a * w := by
  have : c * (rho + z) ≤ a * w * (rho + z) := by nlinarith [mul_le_mul_of_nonneg_left hPZ ha.le]
  exact le_of_mul_le_mul_right this hpz

/-- A53 (7): `L + lam + rho <= F < eta`. -/
private theorem f_bds {d e f L K lam nu rho mu Fd eta : ℝ} (hd : 0 < d) (hf : 0 < f) (hK : 0 ≤ K) (hnu : 0 ≤ nu)
    (hrho : 0 ≤ rho) (hRA : 1 ≤ e + f - d * mu) (hmu : mu = lam + (1 + nu) * rho) (E5 : L * d + K * f = 1 - e)
    (hFd : Fd * d = f) (heta : eta * (d + e - 1) = f) (he1 : e < 1) (hde : 0 < d + e - 1) :
    L + lam + rho ≤ Fd ∧ Fd < eta := by
  constructor
  · have : d * (L + lam + rho) ≤ d * Fd := by
      subst hmu
      nlinarith [mul_nonneg hK hf.le, mul_nonneg hd.le (mul_nonneg hnu hrho)]
    exact le_of_mul_le_mul_left this hd
  · have he : 0 < eta := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (neg_nonneg.2 hc) hde.le]
    have : Fd * d < eta * d := by nlinarith
    exact lt_of_mul_lt_mul_right this hd.le

/-- A53 (8), first part: `c nu <= a (eta - rho)^2` (from the facet-235 endpoint (9)). -/
private theorem nu_bd {a b c L K lam nu rho G0 Fd eta : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hK : 0 ≤ K) (hnu : 0 ≤ nu) (hrho : 0 ≤ rho) (hLl : 0 < L + lam)
    (h6 : c + (c - a) * rho ≤ a * G0) (hF : L + lam + rho ≤ Fd) (hFe : Fd < eta) (hE : eta * (a + b) < c - 1)
    (h9 : (K + nu) * (G0 - Fd * rho) ≤ (L + lam) * (Fd - rho)) :
    c * nu ≤ a * (eta - rho) ^ 2 := by
  have heta : 0 < eta := by linarith
  have hc1 : 1 < c := by nlinarith [mul_pos heta (add_pos ha hb)]
  have haE : a * eta < c - a := by
    have h1 : (a * eta - (c - a)) * (a + b) < 0 := by
      nlinarith [mul_lt_mul_of_pos_left hE ha, mul_pos ha (sub_pos.2 ha1), mul_pos hb (by linarith : (0:ℝ) < c - a)]
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (add_pos ha hb).le]
  have hA : c ≤ a * (G0 - Fd * rho) := by
    nlinarith [mul_nonneg hrho (by nlinarith : (0:ℝ) ≤ c - a - a * Fd)]
  have hB : c * (K + nu) ≤ a * ((L + lam) * (Fd - rho)) := by
    nlinarith [mul_le_mul_of_nonneg_left hA (add_nonneg hK hnu), mul_le_mul_of_nonneg_left h9 ha.le]
  have hC : (L + lam) * (Fd - rho) ≤ (eta - rho) ^ 2 := by
    have h0 : L + lam ≤ Fd - rho := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h0 (by linarith : (0:ℝ) ≤ Fd - rho)]
  nlinarith [mul_le_mul_of_nonneg_left hC ha.le, mul_nonneg (by linarith : (0:ℝ) ≤ c) hK]

/-- A53 (8), second part: `k / Y <= (a/c) min(1, eta^2)`, and `X <= Y + j`, `j <= rho Y`. -/
private theorem kY_bd {a c g i j k X Y w lam nu rho eta Yp jp : ℝ} (ha : 0 < a) (hw : c ≤ a * w) (hac : a < c)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hm1 : w * (X + i) ≤ g + i) (hm2 : g + j ≤ w * (Y + j)) (hPP : 0 ≤ g - w * i - w * j - w ^ 2 * k)
    (hn : nu * X = k) (hYp : Yp = Y - nu * k) (hjp : jp = j + lam * k) (hrho : jp = rho * Yp)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hrho0 : 0 ≤ rho) (hre : rho ≤ eta)
    (hnb : c * nu ≤ a * (eta - rho) ^ 2) :
    X ≤ Y + j ∧ j ≤ rho * Y ∧ c * k ≤ a * Y ∧ (eta ≤ 1 → c * k ≤ a * eta ^ 2 * Y) := by
  have hw1 : 1 < w := by
    by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc ha.le]
  have hw0 : 0 < w := by linarith
  have hXY : X ≤ Y + j := by
    have : w * X ≤ w * (Y + j) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ w - 1) hi]
    exact le_of_mul_le_mul_left this hw0
  have hjY : j ≤ rho * Y := by
    have h1 : j ≤ jp := by rw [hjp]; nlinarith [mul_nonneg hlam hk]
    have h2 : Yp ≤ Y := by rw [hYp]; nlinarith [mul_nonneg hnu hk]
    nlinarith [mul_le_mul_of_nonneg_left h2 hrho0]
  have hYw : w * k ≤ Y := by
    have : w * (w * k) ≤ w * Y := by nlinarith
    exact le_of_mul_le_mul_left this hw0
  refine ⟨hXY, hjY, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hw hk]
  · intro he1
    have hYpos : 0 ≤ Y := le_trans (mul_nonneg hw0.le hk) hYw
    have hk1 : k ≤ nu * Y * (1 + rho) := by
      rw [← hn]; nlinarith [mul_le_mul_of_nonneg_left hXY hnu, mul_le_mul_of_nonneg_left hjY hnu]
    have hpoly : (eta - rho) ^ 2 * (1 + rho) ≤ eta ^ 2 := by
      nlinarith [mul_nonneg hrho0 (sub_nonneg.2 hre), mul_nonneg (mul_nonneg hrho0 (sub_nonneg.2 hre))
        (sub_nonneg.2 he1), mul_nonneg (mul_nonneg hrho0 (sub_nonneg.2 hre)) (sub_nonneg.2 hre)]
    have h1 : c * k ≤ c * nu * (Y * (1 + rho)) := by nlinarith [mul_le_mul_of_nonneg_left hk1 (by linarith : (0:ℝ) ≤ c)]
    have h2 : c * nu * (Y * (1 + rho)) ≤ a * (eta - rho) ^ 2 * (Y * (1 + rho)) :=
      mul_le_mul_of_nonneg_right hnb (mul_nonneg hYpos (by linarith))
    have h3 : a * (eta - rho) ^ 2 * (Y * (1 + rho)) ≤ a * eta ^ 2 * Y := by
      nlinarith [mul_le_mul_of_nonneg_left hpoly (mul_nonneg ha.le hYpos)]
    linarith

/-- the slope cut (A50 (11)) multiplied by `b`: A53 before (11). -/
private theorem slope_est {a b c i j k X Y l rho eta : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc1 : 1 < c)
    (hY : 0 < Y) (hk : 0 ≤ k) (hik : i ≤ k) (hlb : l * b = a + c - 1)
    (hslope : l * (c * Y - a * j) ≤ a * i + c * k + (1 - b) * (X - l * k))
    (hXY : X ≤ Y + j) (hjY : j ≤ rho * Y) (hre : rho < eta) :
    ((a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta)) * Y < b * (a + c) * k := by
  have hM0 : 0 < a + c - 1 := by linarith
  have hj' : j < eta * Y := lt_of_le_of_lt hjY (mul_lt_mul_of_pos_right hre hY)
  have h1 : (a + c - 1) * (c * Y - a * j) ≤ b * (a * i + c * k) + b * (1 - b) * (X - l * k) := by
    have := mul_le_mul_of_nonneg_left hslope hb.le
    rw [← hlb]; nlinarith
  have h2 : b * (1 - b) * (X - l * k) ≤ b * (1 - b) * (Y + j) := by
    have : 0 ≤ l * k := by
      have hl : 0 < l := by
        by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.2 hc) hb.le]
      exact mul_nonneg hl.le hk
    nlinarith [mul_pos hb (by linarith : (0:ℝ) < 1 - b)]
  nlinarith [mul_lt_mul_of_pos_left hj' (mul_pos hM0 ha), mul_le_mul_of_nonneg_left hj'.le
    (mul_pos hb (by linarith : (0:ℝ) < 1 - b)).le, mul_le_mul_of_nonneg_left hik (mul_pos hb ha).le]

/-- A53 (12) case analysis: pure. -/
private theorem shape10_core {a b D E0 : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hD : 0 < D)
    (hE : E0 * (a + b) = D)
    (H1 : (a + D) * (1 + b * E0) < b * (1 - b) * (1 + E0) + 2 * a * b * E0)
    (H2 : (a + D) * (1 + b * E0) < b * (1 - b) * (1 + E0) + 2 * a * b * E0 ^ 2) :
    a + D < 1 - b := by
  have hE0 : 0 < E0 := by
    by_contra hc; push Not at hc; nlinarith [mul_nonneg (neg_nonneg.2 hc) (add_pos ha hb).le]
  by_contra hM; push Not at hM
  have K1 : (a + D) - b * (1 - b) ≤ (a + D) * (1 + b * E0) - b * (1 - b) * (1 + E0) := by
    nlinarith [mul_nonneg (mul_pos hb hE0).le (sub_nonneg.2 hM)]
  have U1 : 2 * a * b * E0 < D := by
    rw [← hE]; nlinarith [mul_pos (mul_pos ha (sub_pos.2 hb1)) hE0, mul_pos (mul_pos hb (sub_pos.2 ha1)) hE0]
  have U2 : 4 * a * b * E0 ^ 2 ≤ D ^ 2 := by
    rw [← hE]; nlinarith [mul_nonneg (sq_nonneg (a - b)) (sq_nonneg E0)]
  rcases le_or_gt (a + D) (1 / 2) with hh | hh
  · have : (a + D) ^ 2 ≤ (a + D) - b * (1 - b) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hM) (by linarith : (0:ℝ) ≤ 1 - (a + D) - (1 - b))]
    nlinarith [mul_pos ha hD, sq_nonneg D]
  · rcases le_or_gt (b * (1 - b)) a with hab | hab
    · linarith
    · have hb4 : b * (1 - b) ≤ 1 / 4 := by nlinarith [sq_nonneg (b - 1 / 2)]
      have : 2 * a * b * E0 ≤ 2 * a * D := by
        rw [← hE]; nlinarith [mul_pos (mul_pos ha ha) hE0]
      nlinarith [mul_pos ha hD]

/-- `X - l k > 0` from `B . u > 0` (A50 2b). -/
private theorem xlk_pos {i k X l al be ga : ℝ} (hal : 0 < al) (hbe : 0 < be) (hk : 0 ≤ k) (hik : i ≤ k)
    (hBu : 0 < al * i + be * X - ga * k) (h4u : al + l * be < ga) : 0 < X - l * k := by
  have : al * i + be * X - ga * k ≤ be * (X - l * k) := by
    nlinarith [mul_le_mul_of_nonneg_left hik hal.le, mul_le_mul_of_nonneg_right h4u.le hk]
  have h := lt_of_lt_of_le hBu this
  by_contra hc; push Not at hc; nlinarith [mul_nonneg hbe.le (neg_nonneg.2 (sub_nonpos.2 hc))]

/-- A53 (3): `xB < x6` (`B . Z(x6) >= B . u / alpha > 0`). -/
private theorem xb_lt {i k X l al be ga L K x6 xB : ℝ} (hal : 0 < al) (hk : 0 ≤ k) (hK : 0 ≤ K) (hl : 0 < l)
    (hBu : 0 < al * i + be * X - ga * k) (h6u : be = L * al - K * ga) (h4u : al + l * be < ga)
    (hx6 : x6 * (1 + l * K) = L - K) (hXl : 0 < X - l * k) (hxB : xB * (X - l * k) = k - i) : xB < x6 := by
  have hlK : 0 < 1 + l * K := by nlinarith [mul_nonneg hl.le hK]
  have e1 : (1 + l * K) * (al * x6 - be) = K * (ga - al - l * be) := by
    linear_combination al * hx6 - (1 + l * K) * h6u + (l * K) * h6u
  have e2 : (1 + l * K) * (ga - al * (1 + l * x6)) = ga - al - l * be := by
    linear_combination (-(al * l)) * hx6 + l * h6u
  have h1 : 0 ≤ al * x6 - be := by
    have : 0 ≤ (1 + l * K) * (al * x6 - be) := by rw [e1]; nlinarith
    exact (mul_nonneg_iff_of_pos_left hlK).1 this
  have h2 : 0 < ga - al * (1 + l * x6) := by
    have : 0 < (1 + l * K) * (ga - al * (1 + l * x6)) := by rw [e2]; linarith
    exact (pos_iff_pos_of_mul_pos this).1 hlK
  have hBZ : 0 < al * (i - k + x6 * (X - l * k)) := by
    nlinarith [mul_nonneg h1 (by nlinarith [mul_nonneg hl.le hk] : (0:ℝ) ≤ X - l * k + l * k), mul_nonneg h2.le hk]
  have hBZ' : 0 < i - k + x6 * (X - l * k) := (pos_iff_pos_of_mul_pos hBZ).1 hal
  have : xB * (X - l * k) < x6 * (X - l * k) := by linarith
  exact lt_of_mul_lt_mul_right this hXl.le

/-- `P . Z(xB) >= 0` by interpolation between `P . H >= 0` and `P . Z(x6) > 0`, `Z(x6) ∥ M + h4 H`. -/
private theorem pz_pure {g i j k X Y w a b c l L K x6 xB : ℝ} (hb : 0 < b) (hlK : 0 < 1 + l * K)
    (hlb : l * b = a + c - 1) (hx6 : x6 * (1 + l * K) = L - K) (hn6M : L ≤ L * a + b + K * c)
    (hxB0 : 0 ≤ xB) (hxB : xB ≤ x6)
    (hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1) (hPM : 0 < Gq g i j k X Y 1 0 w (a - 1) b c) :
    0 ≤ Gq g i j k X Y 1 0 w (-1) xB (1 + l * xB) := by
  have hx60 : 0 ≤ x6 := hxB0.trans hxB
  have hbx : (1 - a) * x6 ≤ b := by
    have : (1 - a) * x6 * (1 + l * K) ≤ b * (1 + l * K) := by
      have e : b * (1 + l * K) = b + K * (a + c - 1) := by linear_combination K * hlb
      rw [mul_assoc, hx6, e]; nlinarith
    exact le_of_mul_le_mul_right this hlK
  have id1 : b * Gq g i j k X Y 1 0 w (-1) x6 (1 + l * x6) =
      x6 * Gq g i j k X Y 1 0 w (a - 1) b c + (b - (1 - a) * x6) * Gq g i j k X Y 1 0 w (-1) 0 1 := by
    unfold Gq; linear_combination (x6 * (w * Y - j)) * hlb
  have h6 : 0 ≤ Gq g i j k X Y 1 0 w (-1) x6 (1 + l * x6) := by
    have : 0 ≤ b * Gq g i j k X Y 1 0 w (-1) x6 (1 + l * x6) := by
      rw [id1]; exact add_nonneg (mul_nonneg hx60 hPM.le) (mul_nonneg (by linarith) hPH)
    exact (mul_nonneg_iff_of_pos_left hb).1 this
  have id2 : x6 * Gq g i j k X Y 1 0 w (-1) xB (1 + l * xB) =
      (x6 - xB) * Gq g i j k X Y 1 0 w (-1) 0 1 + xB * Gq g i j k X Y 1 0 w (-1) x6 (1 + l * x6) := by
    unfold Gq; ring
  rcases hx60.lt_or_eq with hp | hz
  · have : 0 ≤ x6 * Gq g i j k X Y 1 0 w (-1) xB (1 + l * xB) := by
      rw [id2]; exact add_nonneg (mul_nonneg (by linarith) hPH) (mul_nonneg hxB0 h6)
    exact (mul_nonneg_iff_of_pos_left hp).1 this
  · have : xB = 0 := le_antisymm (hz ▸ hxB) hxB0
    subst this; simpa using hPH

/-- A53 (14): `a tau > c alpha / gamma`, from `W . u <= 0` in projected form. -/
private theorem s14 {a c al ga tau xW lam nu Bu Au Cu gp jp G0 rho Yp : ℝ} (ha : 0 < a) (hc : 0 < c) (hal : 0 < al)
    (hag : al < ga) (hYp : 0 < Yp) (hrho : 0 ≤ rho) (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hBu : 0 < Bu)
    (htau : 0 < tau) (hxW : 0 < xW) (h6 : c + (c - a) * rho ≤ a * G0)
    (hgp : gp = G0 * Yp) (hjp : jp = rho * Yp)
    (hAu : Au = -(al * gp) - ga * jp - lam * Bu) (hCu : Cu = al * jp + ga * Yp - nu * Bu)
    (hW : -Au + xW * Bu ≤ tau * Cu) : c * al < a * tau * ga := by
  subst hAu hCu hgp hjp
  have hga : 0 < ga := by linarith
  have e1 : (al * G0 + ga * rho) * Yp < tau * (al * rho + ga) * Yp := by
    nlinarith [mul_pos hxW hBu, mul_nonneg hlam hBu.le, mul_nonneg htau.le (mul_nonneg hnu hBu.le)]
  have e2 : al * G0 + ga * rho < tau * (al * rho + ga) := lt_of_mul_lt_mul_right e1 hYp.le
  have e3 : c * al * (al * rho + ga) ≤ a * ga * (al * G0 + ga * rho) := by
    nlinarith [mul_le_mul_of_nonneg_left h6 (mul_pos hal hga).le,
      mul_nonneg hrho (mul_nonneg (sub_pos.2 hag).le (by positivity : (0:ℝ) ≤ a * ga + c * al))]
  have e4 := mul_lt_mul_of_pos_left e2 (mul_pos ha hga)
  have hpos : 0 < al * rho + ga := by nlinarith [mul_nonneg hal.le hrho]
  have : c * al * (al * rho + ga) < a * tau * ga * (al * rho + ga) := by nlinarith
  exact lt_of_mul_lt_mul_right this hpos.le

/-- A53 (15): `1 < a + a tau + b theta`. -/
private theorem s15 {a b c d e f p q r s t tau θ : ℝ} (ha : 0 < a) (hc : 0 < c) (hf : 0 < f)
    (hs : 0 < s) (ht1 : t < 1) (htau : 0 < tau)
    (hx0 : p - 1 = s * (a - 1) + t * (d - 1)) (hx1 : q = s * b + t * e) (hx2 : r = s * c + t * f)
    (hbe : e < q) (hθ0 : 0 ≤ θ) (hθ : 1 - d ≤ θ * e) (h14 : c * (d - p) < a * tau * (r - f)) :
    1 < a + a * tau + b * θ := by
  have hal : s * (1 - a - b * θ) ≤ d - p := by
    have h1 : (1 - t) * (1 - d) ≤ (1 - t) * (θ * e) := mul_le_mul_of_nonneg_left hθ (by linarith)
    have h2 : (1 - t) * e ≤ s * b := by linarith
    have h3 : (1 - t) * e * θ ≤ s * b * θ := mul_le_mul_of_nonneg_right h2 hθ0
    nlinarith
  have hga : r - f < s * c := by nlinarith [mul_pos (sub_pos.2 ht1) hf]
  have h1 : c * (s * (1 - a - b * θ)) < a * tau * (s * c) := by
    nlinarith [mul_le_mul_of_nonneg_left hal hc.le, mul_lt_mul_of_pos_left hga (mul_pos ha htau)]
  have h2 : (s * c) * (1 - a - b * θ) < (s * c) * (a * tau) := by linarith
  have := lt_of_mul_lt_mul_left h2 (mul_pos hs hc).le
  linarith

/-- A53 sec. 3, `J <= 0`. -/
private theorem fin_le {a b c tau xW J θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hM0 : a + c - 1 < 1 - b) (hxW : 0 < xW)
    (hJ : J ≤ 0) (h13 : a * tau = (c - 1) + (b + a * xW) * J) (hθ1 : θ < 1)
    (h15 : 1 < a + a * tau + b * θ) : False := by
  have : (b + a * xW) * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hJ
  nlinarith [mul_lt_mul_of_pos_left hθ1 hb]

set_option maxHeartbeats 1600000 in
/-- A53 (16), the `J > 0` shape bounds. -/
private theorem jpos16 {p q r a b c w I J eta Y k : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hc1 : 1 < c) (hwp : w * p = q + r - 1) (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c)
    (hJ0 : 0 < J) (hJ1 : J < 1) (hw : c ≤ a * w) (hbp : b * p < a * q) (hr : 1 < r)
    (heta0 : 0 < eta) (heta : eta * (p + q) < r - 1) (hM0 : a + c - 1 < 1 - b) (hY : 0 < Y)
    (hsl : ((a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta)) * Y < b * (a + c) * k)
    (hkY : eta ≤ 1 → c * k ≤ a * eta ^ 2 * Y) :
    eta < c - 1 ∧ J * (c - b) < c - 1 ∧ c - 1 < b * (1 - b) ∧ a + c - 1 < 1 / 3 ∧
      a * w * eta < c * (c - 1) := by
  have hb1 : b < 1 := by linarith
  have j1 : J * (c - b) < c - 1 := by
    have e : p * (I + w * J) = (1 - r) * (1 - J) := by linear_combination e8a + J * hwp
    have h : p * (I + w * J) < 0 := by rw [e]; exact mul_neg_of_neg_of_pos (sub_neg.2 hr) (sub_pos.2 hJ1)
    have hI : I + w * J < 0 := by
      exact neg_of_mul_neg_right h hp.le
    linarith only [e8b, mul_le_mul_of_nonneg_right hw hJ0.le, mul_lt_mul_of_pos_left hI ha]
  have j2 : a * (r - 1) = p * (c - 1) - J * (a * q - b * p) := by linear_combination a * e8a - p * e8b
  have j2' : a * (r - 1) < p * (c - 1) := by rw [j2]; linarith only [mul_pos hJ0 (sub_pos.2 hbp)]
  have j3 : p < a * q := by linarith only [j2', congrArg (a * ·) hwp, mul_le_mul_of_nonneg_right hw hp.le]
  have j3' : r - 1 < q * (c - 1) := by
    have : a * (r - 1) < a * (q * (c - 1)) := by linarith only [j2', mul_lt_mul_of_pos_right j3 (by linarith : (0:ℝ) < c - 1)]
    exact lt_of_mul_lt_mul_left this ha.le
  have j4 : eta < c - 1 := by
    have : eta * (p + q) < (c - 1) * (p + q) := by linarith only [heta, j3', mul_pos hp (sub_pos.2 hc1)]
    exact lt_of_mul_lt_mul_right this (by linarith)
  have hD1 : c - 1 < 1 := by linarith
  have hck : c * k ≤ a * (c - 1) ^ 2 * Y := by
    have := hkY (by linarith)
    linarith only [this, mul_le_mul_of_nonneg_left (mul_self_le_mul_self heta0.le j4.le) (mul_pos ha hY).le]
  -- c (M0 (c - a D) - b B0 c) < a b (a + c) D^2
  have j6 : c * ((a + c - 1) * (c - a * (c - 1)) - b * (1 - b) * c) < a * b * (a + c) * (c - 1) ^ 2 := by
    have h1 : ((a + c - 1) * (c - a * (c - 1)) - b * (1 - b) * c) * Y <
        ((a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta)) * Y := by
      have : (a + c - 1) * (c - a * (c - 1)) - b * (1 - b) * c <
          (a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta) := by
        linarith only [mul_pos (mul_pos (by linarith : (0:ℝ) < a + c - 1) ha) (sub_pos.2 j4),
          mul_pos (mul_pos hb (sub_pos.2 hb1)) (sub_pos.2 j4)]
      exact mul_lt_mul_of_pos_right this hY
    have h2 : c * (b * (a + c) * k) ≤ a * b * (a + c) * (c - 1) ^ 2 * Y := by
      linarith only [mul_le_mul_of_nonneg_left hck (mul_pos hb (by linarith : (0:ℝ) < a + c)).le]
    have h3 : c * (((a + c - 1) * (c - a * (c - 1)) - b * (1 - b) * c) * Y) <
        a * b * (a + c) * (c - 1) ^ 2 * Y := by
      linarith only [h2, mul_lt_mul_of_pos_left (h1.trans hsl) (by linarith : (0:ℝ) < c)]
    have : (c * ((a + c - 1) * (c - a * (c - 1)) - b * (1 - b) * c)) * Y < (a * b * (a + c) * (c - 1) ^ 2) * Y := by
      rw [mul_assoc]; exact h3
    exact lt_of_mul_lt_mul_right this hY.le
  -- M0 + 2 b D < c
  have j7a : (a + c - 1) + 2 * b * (c - 1) < c := by
    rcases le_or_gt b (1 / 2) with hb2 | hb2
    · linarith only [hM0, hb, hc1, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * b) (by linarith : (0:ℝ) ≤ c - 1)]
    · linarith only [hM0, hb2, mul_lt_mul_of_pos_left (by linarith : c - 1 < a + c - 1) (by linarith : (0:ℝ) < 2 * b - 1),
        mul_lt_mul_of_pos_left hM0 (by linarith : (0:ℝ) < 2 * b), sq_nonneg (b - 1 / 2)]
  have j7 : a + c - 1 < b * (1 - b) + a * (c - 1) := by
    have h1 : c * (a + c - 1) + b * (a + c) * (c - 1) < c * c := by
      linarith only [mul_lt_mul_of_pos_left j7a (show 0 < c by linarith), mul_lt_mul_of_pos_left (by linarith : a < c) (mul_pos hb (by linarith : (0:ℝ) < c - 1))]
    have h2 : c ^ 2 * ((a + c - 1) - b * (1 - b)) < a * (c - 1) * c ^ 2 := by
      linarith only [j6, mul_lt_mul_of_pos_left h1 (mul_pos ha (by linarith : (0:ℝ) < c - 1))]
    have := lt_of_mul_lt_mul_left (by linarith only [h2] : c ^ 2 * ((a + c - 1) - b * (1 - b)) < c ^ 2 * (a * (c - 1)))
      (by positivity : (0:ℝ) ≤ c ^ 2)
    linarith
  have j8 : c - 1 < b * (1 - b) := by linarith only [j7, mul_pos ha (sub_pos.2 hD1)]
  have j9 : a + c - 1 < 1 / 3 := by
    have hb4 : b * (1 - b) ≤ 1 / 4 := by linarith only [sq_nonneg (b - 1 / 2)]
    have h4 : 4 * (a * (c - 1)) ≤ (a + c - 1) ^ 2 := by linarith only [sq_nonneg (a - (c - 1))]
    by_contra hc; push Not at hc
    linarith only [j7, hb4, h4, hc, mul_nonneg (show 0 ≤ a + c - 1 by linarith)
      (show 0 ≤ 1 - (a + c - 1) by linarith)]
  have j10 : a * w * eta < c * (c - 1) := by
    have h1 : a * eta * (p + q) < p * (c - 1) := by linarith only [j2', mul_lt_mul_of_pos_left heta ha]
    have h2 : w * p < q * c := by linarith only [hwp, j3']
    have h3 : a * w * eta * (p + q) < c * (c - 1) * (p + q) := by
      have hw0 : 0 < w := by
        exact pos_of_mul_pos_right ((show 0 < c by linarith).trans_le hw) ha.le
      linarith only [mul_pos (mul_pos hp (show 0 < c by linarith)) (sub_pos.2 hc1), mul_lt_mul_of_pos_left h1 hw0, mul_lt_mul_of_pos_right h2 (by linarith : (0:ℝ) < c - 1)]
    exact lt_of_mul_lt_mul_right h3 (by linarith)
  exact ⟨j4, j1, j8, j9, j10⟩

/-- `Y' > 15 Y / 16` (A53 before (17)). -/
private theorem yp_bd {a c k nu eta Y Yp : ℝ} (ha : 0 < a) (hac : a < c) (hnu : 0 ≤ nu) (hY : 0 < Y)
    (heta0 : 0 ≤ eta) (heta : eta < 1 / 4) (hYp : Yp = Y - nu * k) (hnb : c * nu ≤ a * eta ^ 2)
    (hkY : c * k ≤ a * eta ^ 2 * Y) : 15 * Y < 16 * Yp := by
  have hc : 0 < c := by linarith
  have he2 : eta ^ 2 < 1 / 16 := by nlinarith
  have h1 : nu < 1 / 16 := by
    have : c * nu < c * (1 / 16) := by nlinarith [mul_lt_mul_of_pos_left he2 ha]
    exact lt_of_mul_lt_mul_left this hc.le
  have h2 : k < Y := by
    have : c * k < c * Y := by nlinarith [mul_lt_mul_of_pos_left he2 ha, mul_pos ha hY]
    exact lt_of_mul_lt_mul_left this hc.le
  rw [hYp]; nlinarith [mul_le_mul_of_nonneg_left h2.le hnu, mul_lt_mul_of_pos_right h1 hY]

/-- A53 (17): `theta <= 16 D / 15` (`d < 1`). -/
private theorem theta17 {a c d e f g i j k w eta Y Yp gp D : ℝ} (ha : 0 < a) (hc : 0 < c) (hd1 : d < 1) (he : 0 < e)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hw0 : 0 < w) (hY : 0 < Y)
    (hNP : 0 ≤ (d - 1) * (g - w * j) - e * (i + w * k) + f * (w * Y - j))
    (heta : eta * (d + e - 1) = f) (hf : 0 < f) (hjY : j ≤ eta * Y)
    (hgp : gp ≤ g) (h6 : c * Yp ≤ a * gp) (hYp : 15 * Y < 16 * Yp) (hwe : a * w * eta < c * D) :
    15 * (1 - d) < 16 * D * e := by
  have h1 : (1 - d) * (g - w * j) ≤ f * (w * Y) := by
    nlinarith [mul_nonneg he.le (add_nonneg hi (mul_nonneg hw0.le hk)), mul_nonneg hf.le hj]
  have h2 : (1 - d) * g ≤ w * eta * Y * e := by
    have : (1 - d) * (g - w * j + w * eta * Y) ≤ w * eta * Y * e := by rw [← heta] at h1; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hjY (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - d) hw0.le)]
  have h3 : 15 * c * Y * (1 - d) < 16 * a * g * (1 - d) := by
    have : 15 * c * Y < 16 * a * g := by nlinarith [mul_lt_mul_of_pos_left hYp hc]
    exact mul_lt_mul_of_pos_right this (by linarith)
  have h4 : 16 * a * g * (1 - d) ≤ 16 * a * (w * eta * Y * e) := by nlinarith [mul_le_mul_of_nonneg_left h2 ha.le]
  have h5 : 16 * a * (w * eta * Y * e) < 16 * c * D * Y * e := by
    nlinarith [mul_lt_mul_of_pos_right hwe (mul_pos hY he)]
  have : (c * Y) * (15 * (1 - d)) < (c * Y) * (16 * D * e) := by nlinarith
  exact lt_of_mul_lt_mul_left this (mul_pos hc hY).le

/-- A53 sec. 3, `J > 0`: the final contradiction (13)-(18). -/
private theorem fin_gt {a b c tau xW L K J θ : ℝ} (ha : 0 < a) (hb : 0 < b) (htau : 0 < tau)
    (hxW : xW = L + K * tau) (hLD : L < c - 1) (hK : 0 ≤ K) (hKL : K < L)
    (h13 : a * tau = (c - 1) + (b + a * xW) * J) (hJ0 : 0 < J) (hJb : J * (c - b) < c - 1)
    (hDb : c - 1 < b * (1 - b)) (hM0 : a + c - 1 < 1 / 3) (hθ0 : 0 ≤ θ) (hθ : 15 * θ ≤ 16 * (c - 1))
    (h15 : 1 < a + a * tau + b * θ) : False := by
  have hD : 0 < c - 1 := by linarith
  have hb1 : b < 1 := by nlinarith
  have hx : xW < (c - 1) * (1 + tau) := by
    rw [hxW]; nlinarith [mul_lt_mul_of_pos_right (hKL.trans hLD) htau]
  have h18 : (1 - (c - 1) * J) * (a + a * tau) < (a + c - 1) + b * J := by
    nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hx ha) hJ0]
  have hJ2 : J < 1 / 2 := by
    by_contra hc; push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : (0:ℝ) ≤ c - b)]
  have hbD : b + (c - 1) < 1 := by nlinarith [sq_nonneg (1 - b)]
  have hbθ : b * θ < 1 / 6 := by
    have : 15 * (b * θ) < 16 * b * (b * (1 - b)) := by nlinarith [mul_le_mul_of_nonneg_left hθ hb.le]
    nlinarith [sq_nonneg (b - 2 / 3), mul_nonneg (sq_nonneg (b - 2 / 3)) (by linarith : (0:ℝ) ≤ b + 1 / 3)]
  have hDJ : (c - 1) * J < 1 := by nlinarith
  have hsum : (a + c - 1) + b * J + (c - 1) * J + b * θ < 1 := by nlinarith
  have : (1 - (c - 1) * J) * (a + a * tau + b * θ) < 1 - (c - 1) * J := by
    nlinarith [mul_nonneg (mul_nonneg hD.le hJ0.le) (mul_nonneg hb.le hθ0)]
  nlinarith

/-- (11) -> (12) input: `M0 (1 + b E0) < b B0 (1 + E0) + 2 a b Φ` from the slope estimate and `c k <= a Φ Y`. -/
private theorem h12_slope {a b c k Y eta E0 Φ : ℝ} (ha : 0 < a) (hb : 0 < b) (hb1 : b < 1) (hc1 : 1 < c) (hac : a < c)
    (hY : 0 < Y) (hk : 0 ≤ k) (hE : E0 * (a + b) = c - 1) (hη : eta ≤ E0)
    (hsl : ((a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta)) * Y < b * (a + c) * k)
    (hkΦ : c * k ≤ a * Φ * Y) :
    (a + (c - 1)) * (1 + b * E0) < b * (1 - b) * (1 + E0) + 2 * a * b * Φ := by
  have e1 : c - a * E0 = 1 + b * E0 := by linear_combination (-1 : ℝ) * hE
  have h1 : (a + c - 1) * (c - a * E0) - b * (1 - b) * (1 + E0) ≤
      (a + c - 1) * (c - a * eta) - b * (1 - b) * (1 + eta) := by
    nlinarith [mul_nonneg (mul_pos (by linarith : (0:ℝ) < a + c - 1) ha).le (sub_nonneg.2 hη),
      mul_nonneg (mul_pos hb (sub_pos.2 hb1)).le (sub_nonneg.2 hη)]
  have h2 : b * (a + c) * k ≤ 2 * a * b * Φ * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hac.le (mul_nonneg hb.le hk), mul_le_mul_of_nonneg_left hkΦ hb.le]
  have h3 : ((a + c - 1) * (c - a * E0) - b * (1 - b) * (1 + E0)) * Y < (2 * a * b * Φ) * Y := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hY.le]
  have := lt_of_mul_lt_mul_right h3 hY.le
  rw [e1] at this; linarith

private theorem eq0_of_mul' {X φ : ℝ} (hφ : 0 < φ) (h : X * φ = 0) : X = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h hφ.ne'

private theorem le0_of_mul {X φ : ℝ} (hφ : 0 < φ) (h : X * φ ≤ 0) : X ≤ 0 := by
  by_contra hc; push Not at hc; linarith [mul_pos hc hφ]

private theorem nn_of_mul {X φ : ℝ} (hφ : 0 < φ) (h : 0 ≤ X * φ) : 0 ≤ X := by
  by_contra hc; push Not at hc; linarith [mul_neg_of_neg_of_pos hc hφ]

/-- the projected Gram facts (A53 sec. 2 setup). -/
private theorem proj_setup {g i j k X Y lam nu gp Yp jp : ℝ} (hX : 0 < X) (hS : 0 < X * Y - k ^ 2)
    (hD : 0 < g * (X * Y - k ^ 2) - Y * i ^ 2 - 2 * i * j * k - X * j ^ 2)
    (hlam : lam * X = i) (hnu : nu * X = k) (hgp : gp = g - lam * i) (hYp : Yp = Y - nu * k)
    (hjp : jp = j + lam * k) : 0 < Yp ∧ jp ^ 2 < gp * Yp := by
  have hXYp : X * Yp = X * Y - k ^ 2 := by rw [hYp]; linear_combination (-k) * hnu
  have hYp0 : 0 < Yp := by
    have : 0 < X * Yp := by rw [hXYp]; exact hS
    exact (pos_iff_pos_of_mul_pos this).1 hX
  have hXgp : X * gp = g * X - i ^ 2 := by rw [hgp]; linear_combination (-i) * hlam
  have hXjp : X * jp = j * X + i * k := by rw [hjp]; linear_combination k * hlam
  have e : X ^ 2 * (gp * Yp - jp ^ 2) = X * (g * (X * Y - k ^ 2) - Y * i ^ 2 - 2 * i * j * k - X * j ^ 2) := by
    linear_combination (X * Yp) * hXgp + (g * X - i ^ 2) * hXYp - (X * jp + j * X + i * k) * hXjp
  have h2 : 0 < X ^ 2 * (gp * Yp - jp ^ 2) := by rw [e]; exact mul_pos hX hD
  have := (pos_iff_pos_of_mul_pos h2).1 (pow_pos hX 2)
  exact ⟨hYp0, by linarith⟩

private theorem div_eq {u v : ℝ} (hv : 0 < v) : ∃ w : ℝ, w = u / v ∧ w * v = u :=
  ⟨u / v, rfl, div_mul_cancel₀ u hv.ne'⟩

set_option maxHeartbeats 4000000 in
/-- **The scalar core of A53**: all inputs in frame coordinates; the four cuts are A50 (16) at `xB` (`hcB`), the
slope cut A50 (11) (`hcS`), the facet-235 endpoint A53 (9) (`hcQ`) and the A49 intersection cut `W . u <= 0` (`hcW`). -/
theorem scalarCore {p q r a b c d e f s t w l L K I J g i j k X Y mu eta h xB : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 1 < r) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) (hs : 0 < s) (ht1 : t < 1)
    (hx0 : p - 1 = s * (a - 1) + t * (d - 1)) (hx1 : q = s * b + t * e) (hx2 : r = s * c + t * f)
    (hal : p < d) (hbe : e < q) (hga : f < r)
    (hwp : w * p = q + r - 1) (hlb : l * b = a + c - 1) (hl : 0 < l)
    (hetaf : eta * (d + e - 1) = f) (hde : 0 < d + e - 1) (hetar : eta * (p + q) < r - 1)
    (E3 : L * p + K * r = 1 - q) (E5 : L * d + K * f = 1 - e) (S4 : L * a + b + K * c < 1)
    (hK : 0 ≤ K) (hKL : K < L) (hL1 : L < 1)
    (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c) (hJ1 : J < 1) (hJI : I ≤ J)
    (h7 : b + c - 1 < w * a) (h4u : (d - p) + l * (q - e) < r - f)
    (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k) (hik : i ≤ k) (hS : 0 < X * Y - k ^ 2)
    (hD : 0 < g * (X * Y - k ^ 2) - Y * i ^ 2 - 2 * i * j * k - X * j ^ 2)
    (hm1 : w * (X + i) ≤ g + i) (hm2 : g + j ≤ w * (Y + j)) (hPP : 0 ≤ g - w * i - w * j - w ^ 2 * k)
    (hNP : 0 ≤ Gq g i j k X Y (d - 1) e f 1 0 w) (hPM : 0 < Gq g i j k X Y (a - 1) b c 1 0 w)
    (hRA : 1 ≤ e + f - d * mu) (hmu : mu * (X * Y - k ^ 2) = i * (Y + k) + j * (X + k))
    (hBu : 0 < Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f))
    (hxB : xB = (k - i) / (X - l * k))
    (hcB : Gq g i j k X Y a (b - 1) c (-1) xB (1 + l * xB) ≤ 0)
    (hcS : Gq g i j k X Y a (b - 1) c 0 1 l ≤ 0)
    (hcQ : Gq g i j k X Y (-d) (1 - e) (-f) (-(X * K + k)) (L * k - i * K) (X * L + i) ≤ 0)
    (hh : h * (1 - I * d - J * e - f) = 1 - J) (hh0 : 0 < h) (hh1 : h < 1)
    (hcW : Gq g i j k X Y (p - d) (q - e) (r - f) (-p + h * (p - d)) (1 - q + h * (q - e))
      (-r + h * (r - f)) ≤ 0) : False := by
  obtain ⟨hbp, hD1, hE⟩ := st1 hp hq hr ha hb hwp e8a e8b hJ1 hJI h7 hetar
  have heta0 : 0 < eta := (pos_iff_pos_of_mul_pos (hetaf.symm ▸ hf)).2 hde
  have hL0 : 0 < L := by linarith
  have hb1 : b < 1 := by linarith [mul_pos hL0 ha, mul_nonneg hK hc.le]
  have he1 : e < 1 := by linarith [mul_pos hL0 hd, mul_nonneg hK hf.le]
  have hac : a < c := by linarith
  have hY : 0 < Y := by
    by_contra hc'; push Not at hc'; linarith [mul_nonneg hX.le (neg_nonneg.2 hc'), sq_nonneg k]
  -- projection
  obtain ⟨lam, -, hlam⟩ := div_eq (u := i) hX
  obtain ⟨nu, -, hnu⟩ := div_eq (u := k) hX
  have hlam0 : 0 ≤ lam := nn_of_mul hX (hlam.symm ▸ hi)
  have hnu0 : 0 ≤ nu := nn_of_mul hX (hnu.symm ▸ hk)
  obtain ⟨gp, hgp⟩ : ∃ v : ℝ, v = g - lam * i := ⟨_, rfl⟩
  obtain ⟨Yp, hYp⟩ : ∃ v : ℝ, v = Y - nu * k := ⟨_, rfl⟩
  obtain ⟨jp, hjp⟩ : ∃ v : ℝ, v = j + lam * k := ⟨_, rfl⟩
  obtain ⟨hYp0, hdet⟩ := proj_setup hX hS hD hlam hnu hgp hYp hjp
  obtain ⟨G0, -, hG0'⟩ := div_eq (u := gp) hYp0
  obtain ⟨rho, -, hrho'⟩ := div_eq (u := jp) hYp0
  have hG0 : gp = G0 * Yp := hG0'.symm
  have hrho : jp = rho * Yp := hrho'.symm
  have hjp0 : 0 ≤ jp := by rw [hjp]; exact add_nonneg hj (mul_nonneg hlam0 hk)
  have hrho0 : 0 ≤ rho := nn_of_mul hYp0 (hrho ▸ hjp0)
  have hGr : rho ^ 2 < G0 := by
    have h' : rho ^ 2 * (Yp * Yp) < G0 * (Yp * Yp) := by
      have := hdet; rw [hG0, hrho] at this; linarith
    exact lt_of_mul_lt_mul_right h' (by positivity)
  -- the B-coordinate kills
  have hBu' : 0 < (d - p) * i + (q - e) * X - (r - f) * k := by unfold Gq at hBu; linarith
  have hXl := xlk_pos (sub_pos.2 hal) (sub_pos.2 hbe) hk hik hBu' h4u
  have hxB' : xB * (X - l * k) = k - i := by rw [hxB]; exact div_mul_cancel₀ _ hXl.ne'
  have hxB0 : 0 ≤ xB := by
    have : 0 ≤ xB * (X - l * k) := by rw [hxB']; linarith
    exact nn_of_mul hXl this
  have hlK : 0 < 1 + l * K := by linarith [mul_nonneg hl.le hK]
  obtain ⟨x6, -, hx6⟩ := div_eq (u := L - K) hlK
  have h6u : q - e = L * (d - p) - K * (r - f) := by linear_combination E3 - E5
  have hxBx6 := xb_lt (sub_pos.2 hal) hk hK hl hBu' h6u h4u hx6 hXl hxB'
  have hn6M : L ≤ L * a + b + K * c := by
    have e : s * (L * a + b + K * c - L) = (1 - t) * (1 - L) := by
      linear_combination -(L * hx0) - hx1 - K * hx2 + E3 - t * E5
    have : 0 ≤ (L * a + b + K * c - L) * s := by
      rw [mul_comm, e]; exact mul_nonneg (by linarith) (by linarith)
    linarith [nn_of_mul hs this]
  have hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1 := by unfold Gq; linarith
  have hPM' : 0 < Gq g i j k X Y 1 0 w (a - 1) b c := by unfold Gq at hPM ⊢; linarith
  have hPZ0 := pz_pure hb hlK hlb hx6 hn6M hxB0 hxBx6.le hPH hPM'
  obtain ⟨z, hz⟩ : ∃ v : ℝ, v = 1 + l * xB := ⟨_, rfl⟩
  rw [← hz] at hcB hPZ0
  have hz1 : 1 ≤ z := by rw [hz]; linarith [mul_nonneg hl.le hxB0]
  have hkill : xB - lam * -1 - nu * z = 0 := by
    have : (xB - lam * -1 - nu * z) * X = 0 := by
      rw [hz]; linear_combination hxB' + hlam - (1 + l * xB) * hnu
    exact eq0_of_mul' hX this
  -- (16) and P.Z in projected form
  have h4 : c * (rho + z) ≤ a * (G0 + z * rho) := by
    have e := gq_proj g i j k X Y lam nu a (b - 1) c (-1) xB z hlam hnu
    rw [hkill, mul_zero, ← hgp, ← hjp, ← hYp, hG0, hrho] at e
    have : (c * (rho + z) - a * (G0 + z * rho)) * Yp ≤ 0 := by
      have e2 : (c * (rho + z) - a * (G0 + z * rho)) * Yp = Gq g i j k X Y a (b - 1) c (-1) xB z := by
        rw [e]; ring
      rw [e2]; exact hcB
    linarith [le0_of_mul hYp0 this]
  have hPZ : G0 + z * rho ≤ w * (rho + z) := by
    have e := gq_proj g i j k X Y lam nu 1 0 w (-1) xB z hlam hnu
    rw [hkill, mul_zero, ← hgp, ← hjp, ← hYp, hG0, hrho] at e
    have : 0 ≤ (w * (rho + z) - (G0 + z * rho)) * Yp := by
      have e2 : (w * (rho + z) - (G0 + z * rho)) * Yp = Gq g i j k X Y 1 0 w (-1) xB z := by
        rw [e]; ring
      rw [e2]; exact hPZ0
    linarith [nn_of_mul hYp0 this]
  have h6 := proj6 ha hz1 hrho0 hGr h4
  have hw := w_ge (by linarith) h4 hPZ ha
  -- (7)
  have hmu' := mu_eq53 hlam hnu hYp hjp hrho hX hYp0 hmu
  obtain ⟨Fd, -, hFd⟩ := div_eq (u := f) hd
  obtain ⟨hF7, hFe⟩ := f_bds hd hf hK hnu0 hrho0 hRA hmu' E5 hFd hetaf he1 hde
  -- (9)
  have h9 : (K + nu) * (G0 - Fd * rho) ≤ (L + lam) * (Fd - rho) := by
    have eQ := gq_proj g i j k X Y lam nu (-d) (1 - e) (-f) (-(X * K + k)) (L * k - i * K) (X * L + i) hlam hnu
    have hk0 : L * k - i * K - lam * -(X * K + k) - nu * (X * L + i) = 0 := by
      linear_combination (K + nu) * hlam - (L + lam) * hnu
    rw [hk0, mul_zero, ← hgp, ← hjp, ← hYp, hG0, hrho] at eQ
    have e2 : ((K + nu) * (G0 - Fd * rho) - (L + lam) * (Fd - rho)) * (X * d * Yp) =
        Gq g i j k X Y (-d) (1 - e) (-f) (-(X * K + k)) (L * k - i * K) (X * L + i) := by
      rw [eQ, ← hFd, ← hnu, ← hlam]; ring
    have : ((K + nu) * (G0 - Fd * rho) - (L + lam) * (Fd - rho)) * (X * d * Yp) ≤ 0 := by rw [e2]; exact hcQ
    linarith [le0_of_mul (mul_pos (mul_pos hX hd) hYp0) this]
  have hLl : 0 < L + lam := by linarith
  have hnb := nu_bd ha ha1 hb hK hnu0 hrho0 hLl h6 hF7 hFe hE h9
  have hre : rho < eta := by linarith
  obtain ⟨hXY, hjY, -, hkY2⟩ := kY_bd ha hw hac hi hj hk hm1 hm2 hPP hnu hYp hjp hrho hlam0 hnu0 hrho0 hre.le hnb
  have hkY1 : c * k ≤ a * Y := (kY_bd ha hw hac hi hj hk hm1 hm2 hPP hnu hYp hjp hrho hlam0 hnu0 hrho0 hre.le
    hnb).2.2.1
  -- slope
  have hslope : l * (c * Y - a * j) ≤ a * i + c * k + (1 - b) * (X - l * k) := by
    unfold Gq at hcS; linarith
  have hsl := slope_est ha hb hb1 (by linarith) hY hk hik hlb hslope hXY hjY hre
  -- (10)
  obtain ⟨E0, -, hE0⟩ := div_eq (u := c - 1) (v := a + b) (by linarith)
  have hηE : eta ≤ E0 := by
    have : eta * (a + b) ≤ E0 * (a + b) := by rw [hE0]; exact hE.le
    exact le_of_mul_le_mul_right this (by linarith)
  have haY : 0 < a * Y := mul_pos ha hY
  have hkE : c * k ≤ a * E0 * Y ∧ c * k ≤ a * E0 ^ 2 * Y := by
    rcases le_or_gt eta 1 with h1 | h1
    · have h2 := hkY2 h1
      have h3 : eta ^ 2 ≤ eta := by
        rw [pow_two]; have := mul_le_mul_of_nonneg_left h1 heta0.le; linarith
      have h4 : eta ^ 2 ≤ E0 ^ 2 := pow_le_pow_left₀ heta0.le hηE 2
      constructor
      · have := mul_le_mul_of_nonneg_left (h3.trans hηE) haY.le; linarith
      · have := mul_le_mul_of_nonneg_left h4 haY.le; linarith
    · have h5 : 1 ≤ E0 := by linarith
      have h6 : 1 ≤ E0 ^ 2 := one_le_pow₀ h5
      constructor
      · have := mul_le_mul_of_nonneg_left h5 haY.le; linarith
      · have := mul_le_mul_of_nonneg_left h6 haY.le; linarith
  have H1 := h12_slope ha hb hb1 (by linarith) hac hY hk hE0 hηE hsl hkE.1
  have H2 := h12_slope ha hb hb1 (by linarith) hac hY hk hE0 hηE hsl hkE.2
  have hM0 : a + c - 1 < 1 - b := by linarith [shape10_core ha ha1 hb hb1 hD1 hE0 H1 H2]
  -- W . u <= 0
  obtain ⟨om, hom⟩ : ∃ v : ℝ, v = p + h * (d - p) := ⟨_, rfl⟩
  have hom0 : 0 < om := by rw [hom]; linarith [mul_pos hh0 (sub_pos.2 hal)]
  obtain ⟨xW, -, hxW⟩ := div_eq (u := 1 - q + h * (q - e)) hom0
  obtain ⟨tau, -, htau⟩ := div_eq (u := r - h * (r - f)) hom0
  have htau0 : 0 < tau := by
    have : 0 < tau * om := by rw [htau]; linarith [mul_lt_mul_of_pos_right hh1 (sub_pos.2 hga)]
    exact (pos_iff_pos_of_mul_pos this).2 hom0
  have hxWL : xW = L + K * tau := by
    have : (xW - (L + K * tau)) * om = 0 := by
      linear_combination hxW - K * htau - L * hom - (1 - h) * E3 - h * E5
    linarith [eq0_of_mul' hom0 this]
  have hxW0 : 0 < xW := by rw [hxWL]; linarith [mul_nonneg hK htau0.le]
  have h13 : a * tau = (c - 1) + (b + a * xW) * J := by
    have h8W : (-I + J * xW - tau) * om = 0 := by
      linear_combination J * hxW - htau - I * hom + hh - (1 - h) * e8a
    have h8W' := eq0_of_mul' hom0 h8W
    linear_combination (-a) * h8W' - e8b
  have hWu : -Gq g i j k X Y 1 0 0 (p - d) (q - e) (r - f) + xW * Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) ≤
      tau * Gq g i j k X Y 0 0 1 (p - d) (q - e) (r - f) := by
    have e : Gq g i j k X Y (p - d) (q - e) (r - f) (-p + h * (p - d)) (1 - q + h * (q - e))
        (-r + h * (r - f)) = (-Gq g i j k X Y 1 0 0 (p - d) (q - e) (r - f) +
          xW * Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) - tau * Gq g i j k X Y 0 0 1 (p - d) (q - e) (r - f)) * om := by
      have e0 : Gq g i j k X Y (p - d) (q - e) (r - f) (-p + h * (p - d)) (1 - q + h * (q - e))
          (-r + h * (r - f)) = -Gq g i j k X Y 1 0 0 (p - d) (q - e) (r - f) * om +
            Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) * (xW * om) -
            Gq g i j k X Y 0 0 1 (p - d) (q - e) (r - f) * (tau * om) := by
        rw [hxW, htau, hom]; unfold Gq; ring
      rw [e0]; ring
    rw [e] at hcW
    linarith [le0_of_mul hom0 hcW]
  have hAu : Gq g i j k X Y 1 0 0 (p - d) (q - e) (r - f) = -((d - p) * gp) - (r - f) * jp -
      lam * Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) := by
    rw [gq_proj g i j k X Y lam nu 1 0 0 _ _ _ hlam hnu, gq_proj g i j k X Y lam nu 0 1 0 _ _ _ hlam hnu, hgp, hjp]
    ring
  have hCu : Gq g i j k X Y 0 0 1 (p - d) (q - e) (r - f) = (d - p) * jp + (r - f) * Yp -
      nu * Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) := by
    rw [gq_proj g i j k X Y lam nu 0 0 1 _ _ _ hlam hnu, gq_proj g i j k X Y lam nu 0 1 0 _ _ _ hlam hnu, hYp, hjp]
    ring
  have h14 := s14 ha hc (sub_pos.2 hal)
    (show d - p < r - f by linarith [mul_pos hl (sub_pos.2 hbe)]) hYp0 hrho0 hlam0 hnu0 hBu htau0 hxW0 h6 hG0 hrho hAu hCu hWu
  -- theta
  obtain ⟨θ, hθ0, hθ, hθ1, hθD, hθ1d⟩ : ∃ θ : ℝ, 0 ≤ θ ∧ 1 - d ≤ θ * e ∧ θ < 1 ∧
      (d < 1 → θ * e = 1 - d) ∧ (1 ≤ d → θ = 0) := by
    rcases le_or_gt 1 d with h1 | h1
    · exact ⟨0, le_refl _, by linarith, by norm_num, fun h' => absurd h' (not_lt.2 h1), fun _ => rfl⟩
    · refine ⟨(1 - d) / e, div_nonneg (by linarith) he.le, (div_mul_cancel₀ _ he.ne').ge, ?_,
        fun _ => div_mul_cancel₀ _ he.ne', fun h' => absurd h' (not_le.2 h1)⟩
      rw [div_lt_one he]; linarith
  have h15 := s15 ha hc hf hs ht1 htau0 hx0 hx1 hx2 hbe hθ0 hθ h14
  rcases le_or_gt J 0 with hJ | hJ
  · exact fin_le ha hb hM0 hxW0 hJ h13 hθ1 h15
  · obtain ⟨hηD, hJb, hDb, hM3, hwe⟩ := jpos16 hp hq ha hb (by linarith) hwp e8a e8b hJ hJ1 hw hbp hr heta0
      hetar hM0 hY hsl hkY2
    have hθ15 : 15 * θ ≤ 16 * (c - 1) := by
      rcases le_or_gt 1 d with h1 | h1
      · rw [hθ1d h1]; linarith
      · have hb4 : b * (1 - b) ≤ 1 / 4 := by have := sq_nonneg (b - 1 / 2); linarith
        have hnb' : c * nu ≤ a * eta ^ 2 := by
          have : (eta - rho) ^ 2 ≤ eta ^ 2 := by
            have := mul_nonneg hrho0 (by linarith : (0:ℝ) ≤ 2 * eta - rho); linarith
          linarith [mul_le_mul_of_nonneg_left this ha.le]
        have hYp16 := yp_bd ha hac hnu0 hY heta0.le (by linarith) hYp hnb' (hkY2 (by linarith))
        have hNP' : 0 ≤ (d - 1) * (g - w * j) - e * (i + w * k) + f * (w * Y - j) := by
          unfold Gq at hNP; linarith
        have h6' : c * Yp ≤ a * gp := by
          rw [hG0]; have := mul_le_mul_of_nonneg_right h6 hYp0.le
          linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hac.le) hrho0) hYp0.le]
        have hgpg : gp ≤ g := by rw [hgp]; linarith [mul_nonneg hlam0 hi]
        have hw0 : 0 < w := by
          by_contra hc'; push Not at hc'; linarith [mul_nonneg ha.le (neg_nonneg.2 hc')]
        have hjη : j ≤ eta * Y := hjY.trans (mul_le_mul_of_nonneg_right hre.le hY.le)
        have := theta17 ha hc h1 he hi hj hk hw0 hY hNP' hetaf hf hjη hgpg h6' hYp16 hwe
        have he' := hθD h1
        have : 15 * θ * e < 16 * (c - 1) * e := by rw [mul_assoc, he']; linarith
        exact (lt_of_mul_lt_mul_right this he.le).le
    exact fin_gt ha hb htau0 hxWL (by linarith) hK hKL h13 hJ hJb hDb hM3 hθ0 hθ15 h15

end Minimality.A53

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j
open Minimality.A42lt Minimality.Split38 Minimality.A49 Minimality.A49s1

namespace Minimality.A53

variable {x : Fin 7 → ℝ³}

/-! ## the A50 sec. 2 cuts in general metric (`12346` split at `Z(z)`, `01234` view at `Z(y)`) -/

/-- a point just right of `a` where a linear function positive at `a` stays positive -/
private theorem pick {V0 V1 a b : ℝ} (hab : a < b) (hV : 0 < V0 + V1 * a) :
    ∃ z, a < z ∧ z < b ∧ 0 < V0 + V1 * z := by
  rcases le_or_gt 0 V1 with h | h
  · exact ⟨(a + b) / 2, by linarith, by linarith, by linarith [mul_nonneg h (sub_pos.2 hab).le]⟩
  · have hW : 0 < -2 * V1 := by linarith
    have hδ0 : 0 < min ((b - a) / 2) ((V0 + V1 * a) / (-2 * V1)) := lt_min (by linarith) (div_pos hV hW)
    have hδ1 := min_le_left ((b - a) / 2) ((V0 + V1 * a) / (-2 * V1))
    have hδ2 := min_le_right ((b - a) / 2) ((V0 + V1 * a) / (-2 * V1))
    refine ⟨a + min ((b - a) / 2) ((V0 + V1 * a) / (-2 * V1)), by linarith, by linarith, ?_⟩
    have e : V1 * ((V0 + V1 * a) / (-2 * V1)) = -(V0 + V1 * a) / 2 := by
      rw [mul_div_assoc', div_eq_iff hW.ne']; ring
    have := mul_le_mul_of_nonpos_left hδ2 h.le
    linarith

/-- The conditions of the `12346` split at `Z(z)`, `xB < z`, `z (1 + l K) <= L - K` (A50 2a/2c, A53 (3)). -/
private theorem zconds {p q r a b c s t d e f l L K I J g i j k X Y z : ℝ}
    (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hr : 1 < r) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hs : 0 < s) (ht1 : t < 1)
    (hx0 : p - 1 = s * (a - 1) + t * (d - 1)) (hx1 : q = s * b + t * e) (hx2 : r = s * c + t * f)
    (hlb : l * b = a + c - 1) (hl : 0 < l)
    (E3 : L * p + K * r = 1 - q) (E5 : L * d + K * f = 1 - e) (S4 : L * a + b + K * c < 1)
    (hK : 0 ≤ K) (hKL : K < L) (hL1 : L < 1)
    (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c) (hJ1 : J < 1) (hJI : I ≤ J)
    (hbp : b * p < a * q) (h43 : p - l * q + r < 1)
    (hXl : 0 < X - l * k) (hik : i ≤ k) (hzB : (k - i) / (X - l * k) < z) (hz6 : z * (1 + l * K) ≤ L - K) :
    0 < z ∧ z * (1 - a) ≤ b ∧ p * z ≤ 1 - q ∧ 0 < (p - a) * z + q - b ∧
      0 < Gq g i j k X Y 0 1 0 (-1) z (1 + l * z) := by
  have hL0 : 0 < L := by linarith
  have hlK : 0 < 1 + l * K := by linarith [mul_nonneg hl.le hK]
  have hn6M : L ≤ L * a + b + K * c := by
    have e : s * (L * a + b + K * c - L) = (1 - t) * (1 - L) := by
      linear_combination -(L * hx0) - hx1 - K * hx2 + E3 - t * E5
    have : 0 ≤ (L * a + b + K * c - L) * s := by
      rw [mul_comm, e]; exact mul_nonneg (by linarith) (by linarith)
    linarith [nn_of_mul hs this]
  have hI0 : I < 0 := by
    by_contra h; push Not at h
    linarith [mul_nonneg h hp.le, mul_nonneg (le_trans h hJI) hq0.le]
  have hqb : b < q := by
    rcases le_or_gt a p with hap | hap
    · have h1 : b * a ≤ b * p := mul_le_mul_of_nonneg_left hap hb.le
      exact lt_of_mul_lt_mul_left (by linarith : a * b < a * q) ha.le
    · have key : (L - K * I) * (p - a) + (1 - K * J) * (q - b) = 1 - (L * a + b + K * c) := by
        linear_combination E3 - K * e8a + K * e8b
      by_contra h; push Not at h
      have h1 : (L - K * I) * (p - a) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [mul_nonpos_of_nonneg_of_nonpos hK hI0.le]) (by linarith)
      have h2 : (1 - K * J) * (q - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [mul_le_mul_of_nonneg_left hJ1.le hK]) (by linarith)
      linarith
  have hxB0 : 0 ≤ (k - i) / (X - l * k) := div_nonneg (by linarith) hXl.le
  have hz0 : 0 < z := by linarith
  have hzL : z ≤ L := by
    have : z * (1 + l * K) ≤ L * (1 + l * K) := by linarith [mul_nonneg (mul_nonneg hl.le hK) hL0.le]
    exact le_of_mul_le_mul_right this hlK
  refine ⟨hz0, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 - a) * (z * (1 + l * K)) ≤ (1 - a) * (L - K) := mul_le_mul_of_nonneg_left hz6 (by linarith)
    have e : (1 + l * K) * b - (1 - a) * (L - K) = L * a + b + K * c - L := by linear_combination K * hlb
    have : 0 ≤ (b - z * (1 - a)) * (1 + l * K) := by linarith
    linarith [nn_of_mul hlK this]
  · linarith [mul_le_mul_of_nonneg_left hzL hp.le, mul_nonneg hK (by linarith : (0:ℝ) ≤ r)]
  · rcases le_or_gt a p with hap | hap
    · linarith [mul_nonneg (sub_nonneg.2 hap) hz0.le]
    · have h1 : (p - a) * (L - K) ≤ (p - a) * (z * (1 + l * K)) := mul_le_mul_of_nonpos_left hz6 (by linarith)
      have key : (1 + l * K) * (q - b) + (p - a) * (L - K) = (1 - (L * a + b + K * c)) - K * ((p - l * q + r) - 1) := by
        linear_combination E3 - K * hlb
      have h2 : 0 ≤ K * (1 - (p - l * q + r)) := mul_nonneg hK (by linarith)
      have : 0 < ((p - a) * z + q - b) * (1 + l * K) := by linarith
      exact (pos_iff_pos_of_mul_pos this).2 hlK
  · have := (div_lt_iff₀ hXl).1 hzB
    unfold Gq; linarith

/-- The `R` and `C - B` depth rows at `Z(z)`, `0 < z`, `z (1 - a) <= b`: `Z(z)` is a nonnegative combination of
`M` and `H`, and `w R = r P - (1 - q) P'`, `w (C - B) = P - P'`. -/
private theorem zrows {g i j k X Y p q r a b c w l z : ℝ} (hw : 0 < w) (hq1 : q < 1) (hr : 0 < r) (hb : 0 < b)
    (hz : 0 < z) (hzb : z * (1 - a) ≤ b) (hwp : w * p = q + r - 1) (hlb : l * b = a + c - 1)
    (hPM : 0 < Gq g i j k X Y 1 0 w (a - 1) b c) (hMP' : Gq g i j k X Y 1 w 0 (a - 1) b c ≤ 0)
    (hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1) (hP'H : Gq g i j k X Y 1 w 0 (-1) 0 1 < 0) :
    0 < Gq g i j k X Y p (q - 1) r (-1) z (1 + l * z) ∧ 0 < Gq g i j k X Y 0 (-1) 1 (-1) z (1 + l * z) := by
  have hc' : c = l * b - a + 1 := by linarith
  subst hc'
  have eZ : ∀ u0 u1 u2 : ℝ, b * Gq g i j k X Y u0 u1 u2 (-1) z (1 + l * z) =
      z * Gq g i j k X Y u0 u1 u2 (a - 1) b (l * b - a + 1) + (b - z * (1 - a)) * Gq g i j k X Y u0 u1 u2 (-1) 0 1 := by
    intro u0 u1 u2; unfold Gq; ring
  have eR : ∀ b0 b1 b2 : ℝ, w * Gq g i j k X Y p (q - 1) r b0 b1 b2 =
      r * Gq g i j k X Y 1 0 w b0 b1 b2 - (1 - q) * Gq g i j k X Y 1 w 0 b0 b1 b2 := by
    intro b0 b1 b2; unfold Gq; linear_combination (b0 * g - b1 * i - b2 * j) * hwp
  have eC : ∀ b0 b1 b2 : ℝ, w * Gq g i j k X Y 0 (-1) 1 b0 b1 b2 =
      Gq g i j k X Y 1 0 w b0 b1 b2 - Gq g i j k X Y 1 w 0 b0 b1 b2 := by
    intro b0 b1 b2; unfold Gq; ring
  have hβ : 0 ≤ b - z * (1 - a) := by linarith
  have hq' : 0 < 1 - q := by linarith
  have hRM : 0 < Gq g i j k X Y p (q - 1) r (a - 1) b (l * b - a + 1) := by
    have : 0 < w * Gq g i j k X Y p (q - 1) r (a - 1) b (l * b - a + 1) := by
      rw [eR]; linarith [mul_pos hr hPM, mul_nonneg hq'.le (neg_nonneg.2 hMP')]
    exact (pos_iff_pos_of_mul_pos this).1 hw
  have hRH : 0 < Gq g i j k X Y p (q - 1) r (-1) 0 1 := by
    have : 0 < w * Gq g i j k X Y p (q - 1) r (-1) 0 1 := by
      rw [eR]; linarith [mul_nonneg hr.le hPH, mul_pos hq' (neg_pos.2 hP'H)]
    exact (pos_iff_pos_of_mul_pos this).1 hw
  have hCM : 0 < Gq g i j k X Y 0 (-1) 1 (a - 1) b (l * b - a + 1) := by
    have : 0 < w * Gq g i j k X Y 0 (-1) 1 (a - 1) b (l * b - a + 1) := by rw [eC]; linarith
    exact (pos_iff_pos_of_mul_pos this).1 hw
  have hCH : 0 < Gq g i j k X Y 0 (-1) 1 (-1) 0 1 := by
    have : 0 < w * Gq g i j k X Y 0 (-1) 1 (-1) 0 1 := by rw [eC]; linarith
    exact (pos_iff_pos_of_mul_pos this).1 hw
  constructor
  · have : 0 < b * Gq g i j k X Y p (q - 1) r (-1) z (1 + l * z) := by
      rw [eZ]; linarith [mul_pos hz hRM, mul_nonneg hβ hRH.le]
    exact (pos_iff_pos_of_mul_pos this).1 hb
  · have : 0 < b * Gq g i j k X Y 0 (-1) 1 (-1) z (1 + l * z) := by
      rw [eZ]; linarith [mul_pos hz hCM, mul_nonneg hβ hCH.le]
    exact (pos_iff_pos_of_mul_pos this).1 hb

private theorem gq_scaleZ {g i j k X Y a b c l z u0 u1 u2 : ℝ} (hlb : l * b = a + c - 1) :
    Gq g i j k X Y u0 u1 u2 (z * (a - 1) - (b - z * (1 - a))) (z * b) (z * c + (b - z * (1 - a))) =
      b * Gq g i j k X Y u0 u1 u2 (-1) z (1 + l * z) := by
  have hc' : c = l * b - a + 1 := by linarith
  subst hc'; unfold Gq; ring

/-- **The `12346` split at `Z(z)`** in scalar form: from `A50d.splitMH` at `z M + (b - z (1 - a)) H = b Z(z)`. -/
theorem splitZ (F : S0xFac 9 s0x_S24 x) (hns : ¬ Gen.SplitAny F) (ha : Yf x 4 0 < 1) (hq : Yf x 3 1 < 1)
    (hw : 0 < omega3 x) (hb : 0 < Yf x 4 1) (hL0 : 0 < Lc F) (hφ6 : 0 < -F.f 6 (x 1))
    (hf0 : F.f 6 (x 0) = (Lc F - 1) * (-F.f 6 (x 1))) (hf6 : F.f 6 (x 6) = (Kc F - 1) * (-F.f 6 (x 1)))
    (hf4 : F.f 6 (x 4) = (Lc F * Yf x 4 0 + Yf x 4 1 + Kc F * Yf x 4 2 - 1) * (-F.f 6 (x 1)))
    (hlb : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1)
    {z : ℝ} (hz : 0 < z) (hzb : z * (1 - Yf x 4 0) ≤ Yf x 4 1)
    (h6 : z * (1 + omega4 x * Kc F) ≤ Lc F - Kc F) (hk23 : Yf x 3 0 * z ≤ 1 - Yf x 3 1)
    (hk34 : 0 < (Yf x 3 0 - Yf x 4 0) * z + Yf x 3 1 - Yf x 4 1)
    (dB : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 1 0 (-1) z (1 + omega4 x * z))
    (dR : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) (-1) z
      (1 + omega4 x * z))
    (d4 : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (Yf x 4 0) (Yf x 4 1 - 1) (Yf x 4 2) (-1) z
      (1 + omega4 x * z))
    (d6 : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 (-1) 1 (-1) z (1 + omega4 x * z)) : False := by
  have hβ : 0 ≤ Yf x 4 1 - z * (1 - Yf x 4 0) := by linarith
  have eZ : ∀ u0 u1 u2 : ℝ, ⟪capView x u0 u1 u2, A50d.Zmh x z (Yf x 4 1 - z * (1 - Yf x 4 0))⟫ =
      Yf x 4 1 * Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) u0 u1 u2 (-1) z (1 + omega4 x * z) := by
    intro u0 u1 u2; rw [A50d.cvZmh F, gram_cv]; exact gq_scaleZ hlb
  have hL : F.f 6 (x 1) < F.f 6 (x 0) := by rw [hf0]; nlinarith
  refine hns (A50d.splitMH F ha hq hL hw hz.le hβ (by linarith) ?_ ?_ ?_ (Or.inl ?_) (Or.inl ?_) (Or.inl ?_)
    (Or.inl ?_))
  · rw [hf0, hf6, hf4]
    have key : z * ((Lc F * Yf x 4 0 + Yf x 4 1 + Kc F * Yf x 4 2 - 1) * (-F.f 6 (x 1)) -
        (Lc F - 1) * (-F.f 6 (x 1))) + (Yf x 4 1 - z * (1 - Yf x 4 0)) * ((Kc F - 1) * (-F.f 6 (x 1)) -
        (Lc F - 1) * (-F.f 6 (x 1))) =
        (-F.f 6 (x 1)) * Yf x 4 1 * (z * (1 + omega4 x * Kc F) - (Lc F - Kc F)) := by
      linear_combination (-((-F.f 6 (x 1)) * z * Kc F)) * hlb
    rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hφ6.le hb.le) (by linarith)
  · linarith [mul_le_mul_of_nonneg_right hk23 hb.le]
  · linarith [mul_pos hb hk34]
  · rw [cvB, eZ]; exact mul_pos hb dB
  · rw [vR F, eZ]; exact mul_pos hb dR
  · rw [A50d.cv42 F, eZ]; exact mul_pos hb d4
  · rw [A50d.cv62, eZ]; exact mul_pos hb d6

/-- mirror image of `pick`: a point just left of `b` -/
theorem pickL {V0 V1 a b : ℝ} (hab : a < b) (hV : 0 < V0 + V1 * b) :
    ∃ z, a < z ∧ z < b ∧ 0 < V0 + V1 * z := by
  obtain ⟨z, h1, h2, h3⟩ := pick (V0 := V0) (V1 := -V1) (a := -b) (b := -a) (by linarith) (by linarith)
  exact ⟨-z, by linarith, by linarith, by linarith⟩

/-- the pencil endpoints (A53 (3), first part): `X - l k > 0` and `xB < x6`. -/
private theorem pencil {p q r d e f l L K g i j k X Y : ℝ} (hal : p < d) (hbe : e < q) (hk : 0 ≤ k) (hik : i ≤ k)
    (hK : 0 ≤ K) (hl : 0 < l) (hBu : 0 < Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f))
    (h4u : (d - p) + l * (q - e) < r - f) (E3 : L * p + K * r = 1 - q) (E5 : L * d + K * f = 1 - e) :
    0 < X - l * k ∧ ∃ x6, x6 * (1 + l * K) = L - K ∧ (k - i) / (X - l * k) < x6 := by
  have hBu' : 0 < (d - p) * i + (q - e) * X - (r - f) * k := by unfold Gq at hBu; linarith
  have hXl := xlk_pos (sub_pos.2 hal) (sub_pos.2 hbe) hk hik hBu' h4u
  have hxB' : (k - i) / (X - l * k) * (X - l * k) = k - i := div_mul_cancel₀ _ hXl.ne'
  have hlK : 0 < 1 + l * K := by linarith [mul_nonneg hl.le hK]
  obtain ⟨x6, -, hx6⟩ := div_eq (u := L - K) hlK
  have h6u : q - e = L * (d - p) - K * (r - f) := by linear_combination E3 - E5
  exact ⟨hXl, x6, hx6, xb_lt (sub_pos.2 hal) hk hK hl hBu' h6u h4u hx6 hXl hxB'⟩

/-- A50 2b in scalar form: if the slope `(x4 - x2) . T` were positive while `(x4 - x2) . Z6 <= 0`, a view `Z(y)`,
`-1/l < y < xR < 0`, has the `01234` depth chain. -/
theorem slope_pure {g i j k X Y p q r a b c w l x6 : ℝ} (hw : 0 < w) (hl : 0 < l) (hwl : 1 < w * l)
    (hp : 0 < p) (hq1 : q < 1) (hr : 0 < r) (ha1 : a < 1) (hb : 0 < b) (hk : 0 < k) (hi : 0 ≤ i)
    (hj : 0 ≤ j) (hik : i ≤ k) (hX : 0 < X) (hg : 0 < g) (hlb : l * b = a + c - 1) (hwp : w * p = q + r - 1)
    (hPP : 0 ≤ g - w * i - w * j - w ^ 2 * k) (hm2 : g + j ≤ w * (Y + j))
    (hRP : 0 ≤ Gq g i j k X Y p (q - 1) r 1 w 0) (hMP' : Gq g i j k X Y 1 w 0 (a - 1) b c ≤ 0)
    (hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1) (hP'H : Gq g i j k X Y 1 w 0 (-1) 0 1 < 0)
    (hXl : 0 < X - l * k) (hx6 : 0 < x6)
    (hV6 : Gq g i j k X Y a (b - 1) c (-1) x6 (1 + l * x6) ≤ 0) (hS : 0 < Gq g i j k X Y a (b - 1) c 0 1 l) :
    ∃ y, y < 0 ∧ -1 < l * y ∧ 0 < Gq g i j k X Y (a - 1) b c (-1) y (1 + l * y) ∧
      0 < Gq g i j k X Y (p - a) (q - b) (r - c) (-1) y (1 + l * y) ∧
      Gq g i j k X Y p (q - 1) r (-1) y (1 + l * y) < 0 ∧ Gq g i j k X Y 0 1 0 (-1) y (1 + l * y) < 0 := by
  have lin : ∀ u0 u1 u2 y : ℝ, Gq g i j k X Y u0 u1 u2 (-1) y (1 + l * y) =
      Gq g i j k X Y u0 u1 u2 (-1) 0 1 + y * Gq g i j k X Y u0 u1 u2 0 1 l := by
    intro u0 u1 u2 y; unfold Gq; ring
  have hq' : 0 < 1 - q := by linarith
  -- R . H > 0, R . B < 0, R . T > l R . H
  have hRH : 0 < Gq g i j k X Y p (q - 1) r (-1) 0 1 := by
    have e : w * Gq g i j k X Y p (q - 1) r (-1) 0 1 =
        r * Gq g i j k X Y 1 0 w (-1) 0 1 - (1 - q) * Gq g i j k X Y 1 w 0 (-1) 0 1 := by
      unfold Gq; linear_combination (-g - j) * hwp
    have : 0 < w * Gq g i j k X Y p (q - 1) r (-1) 0 1 := by
      rw [e]; linarith [mul_nonneg hr.le hPH, mul_pos hq' (neg_pos.2 hP'H)]
    exact (pos_iff_pos_of_mul_pos this).1 hw
  have hRB : Gq g i j k X Y p (q - 1) r 0 1 0 < 0 := by
    unfold Gq; linarith [mul_nonneg hp.le hi, mul_pos hr hk, mul_pos hq' hX]
  have eRP : Gq g i j k X Y p (q - 1) r 1 w 0 =
      Gq g i j k X Y p (q - 1) r 1 0 0 + w * Gq g i j k X Y p (q - 1) r 0 1 0 := by unfold Gq; ring
  have eRl : l * Gq g i j k X Y p (q - 1) r (-1) 0 1 - Gq g i j k X Y p (q - 1) r 0 1 l =
      -(l * Gq g i j k X Y p (q - 1) r 1 0 0) - Gq g i j k X Y p (q - 1) r 0 1 0 := by unfold Gq; ring
  have hRT : l * Gq g i j k X Y p (q - 1) r (-1) 0 1 < Gq g i j k X Y p (q - 1) r 0 1 l := by
    have h1 : 0 ≤ l * Gq g i j k X Y p (q - 1) r 1 w 0 := mul_nonneg hl.le hRP
    rw [eRP] at h1
    have h2 := mul_neg_of_pos_of_neg (sub_pos.2 hwl) hRB
    linarith
  have hRT0 : 0 < Gq g i j k X Y p (q - 1) r 0 1 l := by linarith [mul_pos hl hRH]
  -- the zero xR of R . Z
  obtain ⟨xR, -, hxR⟩ := div_eq (u := -Gq g i j k X Y p (q - 1) r (-1) 0 1) hRT0
  have hxR0 : xR < 0 := by
    by_contra hc; push Not at hc; linarith [mul_nonneg hc hRT0.le]
  have hxRl : -1 / l < xR := by
    rw [div_lt_iff₀ hl]
    have : 0 < (l * xR + 1) * Gq g i j k X Y p (q - 1) r 0 1 l := by
      have e : (l * xR + 1) * Gq g i j k X Y p (q - 1) r 0 1 l =
          Gq g i j k X Y p (q - 1) r 0 1 l - l * Gq g i j k X Y p (q - 1) r (-1) 0 1 := by
        linear_combination l * hxR
      rw [e]; linarith
    have := (pos_iff_pos_of_mul_pos this).2 hRT0
    linarith
  -- V(xR) < 0
  have hVR : Gq g i j k X Y a (b - 1) c (-1) xR (1 + l * xR) < 0 := by
    rw [lin] at hV6 ⊢
    have : xR * Gq g i j k X Y a (b - 1) c 0 1 l < x6 * Gq g i j k X Y a (b - 1) c 0 1 l :=
      mul_lt_mul_of_pos_right (by linarith) hS
    linarith
  -- pick y just left of xR
  obtain ⟨y, hy1, hy2, hW⟩ := pickL (V0 := Gq g i j k X Y p (q - 1) r (-1) 0 1 - Gq g i j k X Y a (b - 1) c (-1) 0 1)
    (V1 := Gq g i j k X Y p (q - 1) r 0 1 l - Gq g i j k X Y a (b - 1) c 0 1 l) hxRl
    (by rw [lin] at hVR; linarith)
  have hly : -1 < l * y := by have := (div_lt_iff₀ hl).1 hy1; linarith
  refine ⟨y, by linarith, hly, ?_, ?_, ?_, ?_⟩
  · -- M . Z(y) > 0
    have hYw : w * k ≤ Y := by
      have : 0 ≤ w * (Y - w * k) := by linarith [mul_nonneg hw.le hi]
      have := nn_of_mul hw (by linarith : 0 ≤ (Y - w * k) * w)
      linarith
    have hcwb : 0 < c * w - b := by
      have e : c * w - b = (1 - a) * w + b * (w * l - 1) := by linear_combination (-w) * hlb
      rw [e]; linarith [mul_pos (sub_pos.2 ha1) hw, mul_pos hb (sub_pos.2 hwl)]
    have hc0 : 0 < c := by nlinarith [mul_pos hl hb]
    have hCM : 0 < Gq g i j k X Y (a - 1) b c 0 0 1 := by
      unfold Gq
      linarith [mul_le_mul_of_nonneg_left hYw hc0.le, mul_pos hk hcwb,
        mul_nonneg (sub_pos.2 ha1).le hj]
    have hAM : Gq g i j k X Y 1 0 0 (a - 1) b c < 0 := by
      unfold Gq; linarith [mul_pos (sub_pos.2 ha1) hg, mul_nonneg hb.le hi, mul_nonneg hc0.le hj]
    have hMH : 0 < Gq g i j k X Y (a - 1) b c (-1) 0 1 := by
      have e : Gq g i j k X Y (a - 1) b c (-1) 0 1 = Gq g i j k X Y (a - 1) b c 0 0 1 -
          Gq g i j k X Y 1 0 0 (a - 1) b c := by unfold Gq; ring
      rw [e]; linarith
    have hMl : 0 < l * Gq g i j k X Y (a - 1) b c (-1) 0 1 - Gq g i j k X Y (a - 1) b c 0 1 l := by
      have e : w * (l * Gq g i j k X Y (a - 1) b c (-1) 0 1 - Gq g i j k X Y (a - 1) b c 0 1 l) =
          -(w * l - 1) * Gq g i j k X Y 1 0 0 (a - 1) b c - Gq g i j k X Y 1 w 0 (a - 1) b c := by
        unfold Gq; ring
      have : 0 < w * (l * Gq g i j k X Y (a - 1) b c (-1) 0 1 - Gq g i j k X Y (a - 1) b c 0 1 l) := by
        rw [e]; linarith [mul_pos (sub_pos.2 hwl) (neg_pos.2 hAM)]
      exact (pos_iff_pos_of_mul_pos this).1 hw
    rw [lin]
    rcases le_or_gt (Gq g i j k X Y (a - 1) b c 0 1 l) 0 with h | h
    · linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : y ≤ 0) h]
    · have h1 := mul_lt_mul_of_pos_right hly h
      have : 0 < (Gq g i j k X Y (a - 1) b c (-1) 0 1 + y * Gq g i j k X Y (a - 1) b c 0 1 l) * l := by
        linarith
      exact (pos_iff_pos_of_mul_pos this).2 hl
  · have e : Gq g i j k X Y (p - a) (q - b) (r - c) (-1) y (1 + l * y) =
        Gq g i j k X Y p (q - 1) r (-1) y (1 + l * y) - Gq g i j k X Y a (b - 1) c (-1) y (1 + l * y) := by
      unfold Gq; ring
    rw [e, lin, lin]; linarith
  · rw [lin]
    have := mul_lt_mul_of_pos_right hy2 hRT0
    linarith
  · unfold Gq
    have := mul_neg_of_neg_of_pos (by linarith : y < 0) hXl
    linarith

/-- The `01234` view at `Z(y)` in scalar form (from `A50d.lex01234`). -/
theorem lexZy (F : S0xFac 9 s0x_S24 x) (hnl : ¬ Gen.LexAny F) {s t : ℝ} (hF : H38Facts x F s t)
    (ha : Yf x 4 0 < 1) (hKL : F.f 6 (x 6) < F.f 6 (x 0)) (hL : F.f 6 (x 1) < F.f 6 (x 0))
    (hJI : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) {y : ℝ} (hy0 : y < 0) (hy1 : -1 < omega4 x * y)
    (dM : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (Yf x 4 0 - 1) (Yf x 4 1) (Yf x 4 2) (-1) y
      (1 + omega4 x * y))
    (dv : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (Yf x 3 0 - Yf x 4 0) (Yf x 3 1 - Yf x 4 1)
      (Yf x 3 2 - Yf x 4 2) (-1) y (1 + omega4 x * y))
    (dR : Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) (-1) y
      (1 + omega4 x * y) < 0)
    (dB : Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 1 0 (-1) y (1 + omega4 x * y) < 0) : False := by
  refine hnl (A50d.lex01234 F hF ha hKL hL hJI hy0 hy1 ?_ ?_ ?_ ?_)
  · refine ll_of_lt ?_
    have : 0 < ⟪x 4 - x 0, A50d.Zl x y⟫ := by rw [vM F, A50d.cvZl, gram_cv]; exact dM
    rw [inner_sub_left] at this; linarith
  · refine ll_of_lt ?_
    have : 0 < ⟪x 3 - x 4, A50d.Zl x y⟫ := by rw [vS4 F 3 4, A50d.cvZl, gram_cv]; exact dv
    rw [inner_sub_left] at this; linarith
  · refine ll_of_lt ?_
    have : ⟪x 3 - x 2, A50d.Zl x y⟫ < 0 := by rw [vR F, A50d.cvZl, gram_cv]; exact dR
    rw [inner_sub_left] at this; linarith
  · refine ll_of_lt ?_
    have : ⟪x 2 - x 1, A50d.Zl x y⟫ < 0 := by rw [cvB, A50d.cvZl, gram_cv]; exact dB
    rw [inner_sub_left] at this; linarith

/-- **A50 (16) / A53 (4)**: `(x4 - x2) . Z(xB) <= 0`; a strict violation persists just right of `xB`, where the
`12346` split at `Z(z)` has all four depth rows strict. -/
theorem cutB_core (F : S0xFac 9 s0x_S24 x) (hns : ¬ Gen.SplitAny F)
    {p q r a b c s t d e f w l L K I J g i j k X Y : ℝ}
    (ep : p = Yf x 3 0) (eq' : q = Yf x 3 1) (er : r = Yf x 3 2) (ea : a = Yf x 4 0) (eb : b = Yf x 4 1)
    (ec : c = Yf x 4 2) (ew : w = omega3 x) (el : l = omega4 x) (eL : L = Lc F) (eK : K = Kc F)
    (eg : g = gG x) (ei : i = gI x) (ej : j = gJ x) (ek : k = gK x) (eX : X = gX x) (eY : Y = gY x)
    (hφ6 : 0 < -F.f 6 (x 1)) (hf0 : F.f 6 (x 0) = (L - 1) * (-F.f 6 (x 1)))
    (hf6 : F.f 6 (x 6) = (K - 1) * (-F.f 6 (x 1))) (hf4 : F.f 6 (x 4) = (L * a + b + K * c - 1) * (-F.f 6 (x 1)))
    (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hr : 1 < r) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hs : 0 < s) (ht1 : t < 1)
    (hx0 : p - 1 = s * (a - 1) + t * (d - 1)) (hx1 : q = s * b + t * e) (hx2 : r = s * c + t * f)
    (hlb : l * b = a + c - 1) (hl : 0 < l)
    (E3 : L * p + K * r = 1 - q) (E5 : L * d + K * f = 1 - e) (S4 : L * a + b + K * c < 1)
    (hK : 0 ≤ K) (hKL : K < L) (hL1 : L < 1)
    (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c) (hJ1 : J < 1) (hJI : I ≤ J)
    (hbp : b * p < a * q) (h43 : p - l * q + r < 1)
    (hal : p < d) (hbe : e < q) (hk : 0 ≤ k) (hik : i ≤ k) (hBu : 0 < Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f))
    (h4u : (d - p) + l * (q - e) < r - f)
    (hw : 0 < w) (hwp : w * p = q + r - 1)
    (hPM : 0 < Gq g i j k X Y 1 0 w (a - 1) b c) (hMP' : Gq g i j k X Y 1 w 0 (a - 1) b c ≤ 0)
    (hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1) (hP'H : Gq g i j k X Y 1 w 0 (-1) 0 1 < 0) :
    Gq g i j k X Y a (b - 1) c (-1) ((k - i) / (X - l * k)) (1 + l * ((k - i) / (X - l * k))) ≤ 0 := by
  by_contra hV; push Not at hV
  obtain ⟨hXl, x6, hx6, hBx6⟩ := pencil hal hbe hk hik hK hl hBu h4u E3 E5
  have lin : ∀ z : ℝ, Gq g i j k X Y a (b - 1) c (-1) z (1 + l * z) =
      Gq g i j k X Y a (b - 1) c (-1) 0 1 + Gq g i j k X Y a (b - 1) c 0 1 l * z := by
    intro z; unfold Gq; ring
  obtain ⟨z, hzB, hz6, hVz⟩ := pick hBx6 (by rw [← lin]; exact hV)
  rw [← lin] at hVz
  have hlK : 0 < 1 + l * K := by linarith [mul_nonneg hl.le hK]
  have hz6' : z * (1 + l * K) ≤ L - K := by rw [← hx6]; exact (mul_lt_mul_of_pos_right hz6 hlK).le
  obtain ⟨hz0, hzb, hk23, hk34, dB⟩ := zconds (g := g) (j := j) (Y := Y) hp hq0 hq1 hr ha ha1 hb hs ht1
    hx0 hx1 hx2 hlb hl E3 E5 S4 hK hKL hL1 e8a e8b hJ1 hJI hbp h43 hXl hik hzB hz6'
  obtain ⟨dR, d6⟩ := zrows hw hq1 (by linarith) hb hz0 hzb hwp hlb hPM hMP' hPH hP'H
  subst ep eq' er ea eb ec ew el eL eK eg ei ej ek eX eY
  exact splitZ F hns ha1 hq1 hw hb (by linarith) hφ6 hf0 hf6 hf4 hlb hz0 hzb hz6' hk23 hk34 dB dR hVz d6

/-- **A50 (10)**: the slope cut `(x4 - x2) . T <= 0`, from the `12346` split at `Z6` (A50 (9)) and the `01234`
view just left of the zero `xR` of `R . Z` (A50 (15)). -/
theorem cutS_core (F : S0xFac 9 s0x_S24 x) (hns : ¬ Gen.SplitAny F) (hnl : ¬ Gen.LexAny F)
    {p q r a b c s t d e f w l L K I J g i j k X Y : ℝ} (hF : H38Facts x F s t)
    (hJI8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫)
    (ep : p = Yf x 3 0) (eq' : q = Yf x 3 1) (er : r = Yf x 3 2) (ea : a = Yf x 4 0) (eb : b = Yf x 4 1)
    (ec : c = Yf x 4 2) (ew : w = omega3 x) (el : l = omega4 x) (eL : L = Lc F) (eK : K = Kc F)
    (eg : g = gG x) (ei : i = gI x) (ej : j = gJ x) (ek : k = gK x) (eX : X = gX x) (eY : Y = gY x)
    (hφ6 : 0 < -F.f 6 (x 1)) (hf0 : F.f 6 (x 0) = (L - 1) * (-F.f 6 (x 1)))
    (hf6 : F.f 6 (x 6) = (K - 1) * (-F.f 6 (x 1))) (hf4 : F.f 6 (x 4) = (L * a + b + K * c - 1) * (-F.f 6 (x 1)))
    (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hr : 1 < r) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hs : 0 < s) (ht1 : t < 1)
    (hx0 : p - 1 = s * (a - 1) + t * (d - 1)) (hx1 : q = s * b + t * e) (hx2 : r = s * c + t * f)
    (hlb : l * b = a + c - 1) (hl : 0 < l)
    (E3 : L * p + K * r = 1 - q) (E5 : L * d + K * f = 1 - e) (S4 : L * a + b + K * c < 1)
    (hK : 0 ≤ K) (hKL : K < L) (hL1 : L < 1)
    (e8a : I * p + J * q = 1 - r) (e8b : I * a + J * b = 1 - c) (hJ1 : J < 1) (hJI : I ≤ J)
    (hbp : b * p < a * q) (h43 : p - l * q + r < 1)
    (hal : p < d) (hbe : e < q) (hk : 0 < k) (hik : i ≤ k) (hBu : 0 < Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f))
    (h4u : (d - p) + l * (q - e) < r - f)
    (hw : 0 < w) (hwp : w * p = q + r - 1) (hwl : 1 < w * l) (hi : 0 ≤ i) (hj : 0 ≤ j) (hX : 0 < X) (hg : 0 < g)
    (hPP : 0 ≤ g - w * i - w * j - w ^ 2 * k) (hm2 : g + j ≤ w * (Y + j))
    (hRP : 0 ≤ Gq g i j k X Y p (q - 1) r 1 w 0)
    (hPM : 0 < Gq g i j k X Y 1 0 w (a - 1) b c) (hMP' : Gq g i j k X Y 1 w 0 (a - 1) b c ≤ 0)
    (hPH : 0 ≤ Gq g i j k X Y 1 0 w (-1) 0 1) (hP'H : Gq g i j k X Y 1 w 0 (-1) 0 1 < 0) :
    Gq g i j k X Y a (b - 1) c 0 1 l ≤ 0 := by
  by_contra hS; push Not at hS
  obtain ⟨hXl, x6, hx6, hBx6⟩ := pencil hal hbe hk.le hik hK hl hBu h4u E3 E5
  have hx60 : 0 < x6 := lt_of_le_of_lt (div_nonneg (by linarith) hXl.le) hBx6
  have hV6 : Gq g i j k X Y a (b - 1) c (-1) x6 (1 + l * x6) ≤ 0 := by
    by_contra hV; push Not at hV
    obtain ⟨hz0, hzb, hk23, hk34, dB⟩ := zconds (g := g) (j := j) (Y := Y) hp hq0 hq1 hr ha ha1 hb hs ht1
      hx0 hx1 hx2 hlb hl E3 E5 S4 hK hKL hL1 e8a e8b hJ1 hJI hbp h43 hXl hik hBx6 hx6.le
    obtain ⟨dR, d6⟩ := zrows hw hq1 (by linarith) hb hz0 hzb hwp hlb hPM hMP' hPH hP'H
    subst ep eq' er ea eb ec ew el eL eK eg ei ej ek eX eY
    exact splitZ F hns ha1 hq1 hw hb (by linarith) hφ6 hf0 hf6 hf4 hlb hz0 hzb hx6.le hk23 hk34 dB dR hV d6
  obtain ⟨y, hy0, hy1, dM, dv, dR, dB⟩ := slope_pure hw hl hwl hp hq1 (by linarith) ha1 hb hk hi hj hik hX hg
    hlb hwp hPP hm2 hRP hMP' hPH hP'H hXl hx60 hV6 hS
  have hKL' : F.f 6 (x 6) < F.f 6 (x 0) := by rw [hf0, hf6]; linarith [mul_lt_mul_of_pos_right hKL hφ6]
  have hL' : F.f 6 (x 1) < F.f 6 (x 0) := by rw [hf0]; linarith [mul_pos (by linarith : 0 < L) hφ6]
  subst ep eq' er ea eb ec ew el eL eK eg ei ej ek eX eY
  exact lexZy F hnl hF ha1 hKL' hL' hJI8 hy0 hy1 dM dv dR dB


/-! ## the geometric survivor cuts (named) -/

/-- A53 (9) (A44 (11)/(12)): the facet-235 endpoint `y . Q <= 0`, `y = x2 - x5`, `Q` the column
`(-(X K + k), L k - i K, X L + i)` (`B . Q = n6(Q) = 0`); a violation is closed by the view `(Q, R, N)`, rim `06125`. -/
def CutQ : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PltLeft x F s t → t < 1 →
  Yf x 3 1 < 1 → 0 < gK x →
    ⟪x 2 - x 5, capView x (-(gX x * Kc F + gK x)) (Lc F * gK x - gI x * Kc F) (gX x * Lc F + gI x)⟫ ≤ 0

private theorem lt0_of_mul {X φ : ℝ} (hφ : 0 < φ) (h : X * φ < 0) : X < 0 := by
  by_contra hc; push Not at hc; nlinarith [mul_nonneg hc hφ.le]

private theorem eq0_of_mul {X φ : ℝ} (hφ : 0 < φ) (h : X * φ = 0) : X = 0 := by
  rcases mul_eq_zero.1 h with h | h
  · exact h
  · exact absurd h hφ.ne'

/-! ## the facet-235 endpoint cut (A53 (9)): view `(Q, R, N)`, rim `06125` -/

def c06125q : ZMod 5 → Fin 7 := ![0, 6, 1, 2, 5]
private theorem c06125q_inj : Function.Injective c06125q := by decide
private theorem c06125q_cyc : S0xCycUD s0x_S24 c06125q {3, 4, 5, 6, 7, 8} {0, 1, 2} := by decide +kernel

private theorem cl06125 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (f3 : FU F b d e 3) (f4 : FU F b d e 4) (f5 : FU F b d e 5) (f6 : FU F b d e 6) (f7 : FU F b d e 7)
    (f8 : FU F b d e 8) (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2)
    (l52 : LL x b d e 5 2) (l21 : LL x b d e 2 1) (l16 : LL x b d e 1 6) : Gen.LexAny F := by
  refine gen_closer F c06125q (by norm_num) c06125q_inj _ _ c06125q_cyc b d e ?_ ?_
    [(4, 3), (3, 2), (2, 1)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · intro pr hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    exacts [l52, l21, l16]

/-- proportional columns give proportional Gram values. -/
private theorem gq_prop (g i j k X Y a0 a1 a2 v0 v1 v2 Q0 Q1 σ : ℝ) (h0 : σ * v0 = v2 * Q0) (h1 : σ * v1 = v2 * Q1) :
    σ * Gq g i j k X Y a0 a1 a2 v0 v1 v2 = v2 * Gq g i j k X Y a0 a1 a2 Q0 Q1 σ := by
  unfold Gq; linear_combination (a0 * g - a1 * i - a2 * j) * h0 + (-(a0 * i) + a1 * X - a2 * k) * h1

set_option maxHeartbeats 1600000 in
/-- **A53 (9)**: the facet-235 endpoint cut.  If `y . Q > 0`, the view `Qv = u + hB R` (`B . Qv = 0`,
`Qv ∥ Q`) with tilts `R`, `N` has up set `{3,4,5,6,7,8}`, rim `06125`, chain `5 < 2 < 1 < 6`. -/
theorem cutQ : CutQ := by
  intro x F s t h ht hq hk
  by_contra hc
  push Not at hc
  apply h38_hnl h.1
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  have hC := ctx_of_pltLeft h
  have hM : HighMix x F t := by
    rcases high38_reduce_h38 hF hO with hM | hT | hQ1
    · exact hM
    · exact absurd hT.2.1 (not_le.2 ht)
    · exact absurd hQ1.1 hq.ne
  obtain ⟨-, -, hal, hbe, hga, hKL, hK, hik, -, hBu, -⟩ := hM
  obtain ⟨hp, hq0, hr0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, hc4⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  have hO1 : OB1 x := hCR.1
  have hX := gX_pos F (x := x)
  have hSp := gS_pos F (x := x)
  unfold gS at hSp
  have hi := gI_nn hO1
  have hj := gJ_nn hO1
  have hY : 0 < gY x := gY_pos F
  have hlb := l_mul_b F (x := x)
  -- facet 6
  have hφ6 : 0 < -F.f 6 (x 1) := by linarith [F.neg 6 1 (by decide)]
  have hLφ : Lc F * (-F.f 6 (x 1)) = F.f 6 (x 0) - F.f 6 (x 1) := by unfold Lc; exact div_mul_cancel₀ _ hφ6.ne'
  have hKφ : Kc F * (-F.f 6 (x 1)) = F.f 6 (x 6) - F.f 6 (x 1) := by unfold Kc; exact div_mul_cancel₀ _ hφ6.ne'
  have e63 := f_expand F 6 3
  have e65 := f_expand F 6 5
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e63
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e65
  have E3 : Lc F * Yf x 3 0 + Kc F * Yf x 3 2 = 1 - Yf x 3 1 := by
    have := eq0_of_mul hφ6 (by linear_combination Yf x 3 0 * hLφ + Yf x 3 2 * hKφ - e63 :
      (Lc F * Yf x 3 0 + Kc F * Yf x 3 2 - (1 - Yf x 3 1)) * (-F.f 6 (x 1)) = 0)
    linarith
  have E5 : Lc F * Yf x 5 0 + Kc F * Yf x 5 2 = 1 - Yf x 5 1 := by
    have := eq0_of_mul hφ6 (by linear_combination Yf x 5 0 * hLφ + Yf x 5 2 * hKφ - e65 :
      (Lc F * Yf x 5 0 + Kc F * Yf x 5 2 - (1 - Yf x 5 1)) * (-F.f 6 (x 1)) = 0)
    linarith
  have hL0 : 0 < Lc F := by linarith
  -- B . R < 0, hB
  have hBR : ⟪x 2 - x 1, x 3 - x 2⟫ < 0 := by
    rw [cvB, vR F, gram_cv]; unfold Gq
    linarith [mul_nonneg hp.le hi, mul_nonneg hr0.le hk.le, mul_pos (sub_pos.2 hq) hX]
  obtain ⟨hB, -, hBe⟩ := div_eq (u := ⟪x 2 - x 1, x 3 - x 5⟫) (v := -⟪x 2 - x 1, x 3 - x 2⟫) (by linarith)
  have hB0 : 0 < hB := (pos_iff_pos_of_mul_pos (hBe.symm ▸ hBu)).2 (by linarith)
  obtain ⟨Qv, hQv⟩ : ∃ v : ℝ³, v = (x 3 - x 5) + hB • (x 3 - x 2) := ⟨_, rfl⟩
  have hBQ : ⟪x 2 - x 1, Qv⟫ = 0 := by
    rw [hQv, inner_add_right, real_inner_smul_right]; linarith
  obtain ⟨v0, hv0⟩ : ∃ v : ℝ, v = (Yf x 3 0 - Yf x 5 0) + hB * Yf x 3 0 := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ v : ℝ, v = (Yf x 3 1 - Yf x 5 1) + hB * (Yf x 3 1 - 1) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ v : ℝ, v = (Yf x 3 2 - Yf x 5 2) + hB * Yf x 3 2 := ⟨_, rfl⟩
  have hQc : Qv = capView x v0 v1 v2 := by
    rw [hQv, vS4 F 3 5, vR F, hv0, hv1, hv2]; unfold capView; module
  have hBQ' : -gI x * v0 + gX x * v1 - gK x * v2 = 0 := by
    rw [hQc, cvB, gram_cv] at hBQ; unfold Gq at hBQ; linarith
  have hn6 : Lc F * v0 + v1 + Kc F * v2 = 0 := by
    rw [hv0, hv1, hv2]; linear_combination (1 + hB) * E3 - E5
  have hσ : 0 < gX x * Lc F + gI x := by linarith [mul_pos hX hL0]
  have e0 : (gX x * Lc F + gI x) * v0 = v2 * (-(gX x * Kc F + gK x)) := by
    linear_combination gX x * hn6 - hBQ'
  have e1 : (gX x * Lc F + gI x) * v1 = v2 * (Lc F * gK x - gI x * Kc F) := by
    linear_combination Lc F * hBQ' + gI x * hn6
  have hv2p : 0 < v2 := by rw [hv2]; linarith [mul_pos hB0 hr0]
  have hv1p : 0 < v1 := by
    have : 0 < Lc F * gK x - gI x * Kc F := by
      linarith [mul_le_mul_of_nonneg_right hik hK, mul_pos (sub_pos.2 hKL) hk]
    have h2 : 0 < (gX x * Lc F + gI x) * v1 := by rw [e1]; exact mul_pos hv2p this
    exact (pos_iff_pos_of_mul_pos h2).1 hσ
  have hv0n : v0 < 0 := by
    have : 0 < gX x * Kc F + gK x := by linarith [mul_nonneg hX.le hK]
    have h2 : (gX x * Lc F + gI x) * v0 < 0 := by rw [e0]; linarith [mul_pos hv2p this]
    by_contra hc'; push Not at hc'; linarith [mul_nonneg hσ.le hc']
  -- depth comparisons
  have hyQ : 0 < ⟪x 2 - x 5, Qv⟫ := by
    rw [vY F, gram_cv] at hc
    rw [hQc, vY F, gram_cv]
    have := gq_prop (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (-Yf x 5 0) (1 - Yf x 5 1) (-Yf x 5 2) v0 v1 v2
      _ _ _ e0 e1
    have h2 : 0 < (gX x * Lc F + gI x) * Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) (-Yf x 5 0) (1 - Yf x 5 1)
        (-Yf x 5 2) v0 v1 v2 := by rw [this]; exact mul_pos hv2p hc
    exact (pos_iff_pos_of_mul_pos h2).1 hσ
  have hCQ : 0 < ⟪x 6 - x 1, Qv⟫ := by
    rw [hQc, cvC, gram_cv]
    have := gq_prop (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 0 1 v0 v1 v2 _ _ _ e0 e1
    have hCr : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 0 1 (-(gX x * Kc F + gK x))
        (Lc F * gK x - gI x * Kc F) (gX x * Lc F + gI x) := by
      unfold Gq
      linarith [mul_pos hL0 hSp, mul_nonneg hK (add_nonneg (mul_nonneg hj hX.le) (mul_nonneg hi hk.le)),
        mul_nonneg hk.le hj, mul_nonneg hi hY.le]
    have h2 : 0 < (gX x * Lc F + gI x) * Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 0 0 1 v0 v1 v2 := by
      rw [this]; exact mul_pos hv2p hCr
    exact (pos_iff_pos_of_mul_pos h2).1 hσ
  have l52 : LL x Qv (x 3 - x 2) (x 5 - x 0) 5 2 := ll_sub (by
    rw [show x 5 - x 2 = -(x 2 - x 5) by abel, inner_neg_left]; linarith)
  have l21 : LL x Qv (x 3 - x 2) (x 5 - x 0) 2 1 := by
    rw [inner_sub_left] at hBQ hBR
    exact ll_of_eq_lt (by linarith) (by linarith)
  have l16 : LL x Qv (x 3 - x 2) (x 5 - x 0) 1 6 := ll_sub (by
    rw [show x 1 - x 6 = -(x 6 - x 1) by abel, inner_neg_left]; linarith)
  -- facet values at Qv
  have nQ : ∀ τ : Fin 9, ⟪F.N τ, Qv⟫ = (F.f τ (x 3) - F.f τ (x 5)) + hB * (F.f τ (x 3) - F.f τ (x 2)) := by
    intro τ; rw [hQv, inner_add_right, real_inner_smul_right, nvv F, nvv F]
  have g0 : FD F Qv (x 3 - x 2) (x 5 - x 0) 0 := by
    have e3 := f_expand F 0 3
    have e5 := f_expand F 0 5
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at e3 e5
    have : ⟪F.N 0, Qv⟫ = v2 * F.f 0 (x 6) := by
      rw [nQ, F.zero 0 2 (by decide), hv2]; linear_combination (1 + hB) * e3 - e5
    refine Or.inl ?_
    rw [this]; linarith [mul_pos hv2p (neg_pos.2 (F.neg 0 6 (by decide)))]
  have g1 : FD F Qv (x 3 - x 2) (x 5 - x 0) 1 := by
    have e3 := f_expand F 1 3
    have e5 := f_expand F 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at e3 e5
    have : ⟪F.N 1, Qv⟫ = v1 * F.f 1 (x 2) := by
      rw [nQ, hv1]; linear_combination (1 + hB) * e3 - e5
    refine Or.inl ?_
    rw [this]; linarith [mul_pos hv1p (neg_pos.2 (F.neg 1 2 (by decide)))]
  have g2 : FD F Qv (x 3 - x 2) (x 5 - x 0) 2 := by
    refine Or.inl ?_
    rw [nQ, F.zero 2 5 (by decide), F.zero 2 2 (by decide)]
    linarith [mul_pos hB0 (neg_pos.2 (F.neg 2 3 (by decide))), F.neg 2 3 (by decide)]
  have f3 : FU F Qv (x 3 - x 2) (x 5 - x 0) 3 := by
    refine Or.inl ?_
    rw [nQ, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]
    linarith [mul_pos hB0 (neg_pos.2 (F.neg 3 2 (by decide)))]
  have f4 : FU F Qv (x 3 - x 2) (x 5 - x 0) 4 := by
    have hn := n4u F hC
    rw [nvv F] at hn
    have e3 := f_expand F 4 3
    have e4 := f_expand F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e4
    rw [F.zero 4 4 (by decide)] at e4
    have h41 := F.neg 4 1 (by decide)
    have h45 := F.neg 4 5 (by decide)
    have hδ : F.f 4 (x 2) - F.f 4 (x 1) = F.f 4 (x 1) * omega4 x := by
      have : (F.f 4 (x 2) - F.f 4 (x 1) - F.f 4 (x 1) * omega4 x) * Yf x 4 1 = 0 := by
        linear_combination -e4 - F.f 4 (x 1) * hlb
      linarith [eq0_of_mul hb this]
    have hR4 : 0 < F.f 4 (x 3) - F.f 4 (x 2) := by
      have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
      rw [hδ] at e3
      linarith [mul_pos (neg_pos.2 h41) (add_pos hp hr0),
        mul_nonneg (mul_pos (neg_pos.2 h41) hl).le (sub_pos.2 hq).le]
    refine Or.inl ?_
    rw [nQ, hn]
    linarith [mul_pos hB0 hR4, mul_pos_of_neg_of_neg (by linarith : t - 1 < 0) h45]
  have f5 : FU F Qv (x 3 - x 2) (x 5 - x 0) 5 := by
    have e3 := f_expand F 5 3
    have e5 := f_expand F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e3 e5
    have : ⟪F.N 5, Qv⟫ = v0 * F.f 5 (x 0) := by
      rw [nQ, F.zero 5 2 (by decide), hv0]; linear_combination (1 + hB) * e3 - e5
    refine Or.inl ?_
    rw [this]; linarith [mul_pos_of_neg_of_neg hv0n (F.neg 5 0 (by decide))]
  have f6 : FU F Qv (x 3 - x 2) (x 5 - x 0) 6 := by
    refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [nQ, F.zero 6 3 (by decide), F.zero 6 5 (by decide), F.zero 6 2 (by decide)]; ring
    · rw [nvv F, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
    · rw [nvv F, F.zero 6 5 (by decide)]; linarith [F.neg 6 0 (by decide)]
  have f7 : FU F Qv (x 3 - x 2) (x 5 - x 0) 7 := by
    refine Or.inl ?_
    rw [nQ, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]
    linarith [F.neg 7 5 (by decide)]
  have f8 : FU F Qv (x 3 - x 2) (x 5 - x 0) 8 := by
    refine Or.inl ?_
    rw [nQ, F.zero 8 3 (by decide)]
    linarith [mul_pos hB0 (neg_pos.2 (F.neg 8 2 (by decide))), F.neg 8 5 (by decide)]
  exact cl06125 F _ _ _ f3 f4 f5 f6 f7 f8 g0 g1 g2 l52 l21 l16

set_option maxHeartbeats 4000000 in
/-- **A49.ResPos** (A53): `scalarCore` fed with the cuts `cutB_core` (A50 (16)), `cutS_core` (A50 (10)),
`cutQ` (A53 (9)) and `W . u <= 0` (`A49s1.uW_nonpos`). -/
theorem resPos : A49.ResPos := by
  intro x F s t h ht hk
  have hF := h.1
  have hO := h.2.1
  have hCR := h38_dom hF
  rcases (h38_hq hF).lt_or_eq with hq | hq
  swap
  · exact A48b.noSplit_of_dom F hCR (A50.splitAny_q1_pltLeft F h hq)
  have hM : HighMix x F t := by
    rcases high38_reduce_h38 hF hO with hM | hT | hQ1
    · exact hM
    · exact absurd hT.2.1 (not_le.2 ht)
    · exact absurd hQ1.1 hq.ne
  obtain ⟨-, -, hal, hbe, hga, hKL, hK, hik, -, hBu, -⟩ := hM
  have hC := ctx_of_pltLeft h
  obtain ⟨hp, hq0, hr0⟩ := yf_pos' F 3 (by decide)
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  obtain ⟨hd, he, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨c0, c1, c2⟩ := A38.coords_comb' F hCR
  have hs := h38_hs hF
  have hr := h38_hr hF
  have hwp := w_mul_p F
  have hlb := l_mul_b F (x := x)
  have hl : 0 < omega4 x := (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR).2.1
  have hw := w_pos hCR
  have hmf := yf52_mul_o5 F
  have hmr := Minimality.B17.m_r_gt F hF.h2
  have hm0 : 0 < o5_of x := by
    by_contra hc'; push Not at hc'
    nlinarith [mul_nonneg (neg_nonneg.2 hc') (by linarith : (0:ℝ) ≤ Yf x 3 2 - 1)]
  have hde : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by rw [← hmf]; exact mul_pos hf hm0
  set eta := 1 / o5_of x with heta_def
  have hetaf : eta * (Yf x 5 0 + Yf x 5 1 - 1) = Yf x 5 2 := by
    rw [← hmf, heta_def]; field_simp
  have hetar : eta * (Yf x 3 0 + Yf x 3 1) < Yf x 3 2 - 1 := by
    rw [heta_def, one_div, inv_mul_lt_iff₀ hm0]; linarith
  -- facet 6
  have hφ6 : 0 < -F.f 6 (x 1) := by linarith [F.neg 6 1 (by decide)]
  have hLφ : Lc F * (-F.f 6 (x 1)) = F.f 6 (x 0) - F.f 6 (x 1) := by unfold Lc; exact div_mul_cancel₀ _ hφ6.ne'
  have hKφ : Kc F * (-F.f 6 (x 1)) = F.f 6 (x 6) - F.f 6 (x 1) := by unfold Kc; exact div_mul_cancel₀ _ hφ6.ne'
  have e63 := f_expand F 6 3
  have e65 := f_expand F 6 5
  have e64 := f_expand F 6 4
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at e63
  rw [F.zero 6 5 (by decide), F.zero 6 2 (by decide)] at e65
  rw [F.zero 6 2 (by decide)] at e64
  have E3 : Lc F * Yf x 3 0 + Kc F * Yf x 3 2 = 1 - Yf x 3 1 := by
    have := eq0_of_mul hφ6 (by linear_combination Yf x 3 0 * hLφ + Yf x 3 2 * hKφ - e63 :
      (Lc F * Yf x 3 0 + Kc F * Yf x 3 2 - (1 - Yf x 3 1)) * (-F.f 6 (x 1)) = 0)
    linarith
  have E5 : Lc F * Yf x 5 0 + Kc F * Yf x 5 2 = 1 - Yf x 5 1 := by
    have := eq0_of_mul hφ6 (by linear_combination Yf x 5 0 * hLφ + Yf x 5 2 * hKφ - e65 :
      (Lc F * Yf x 5 0 + Kc F * Yf x 5 2 - (1 - Yf x 5 1)) * (-F.f 6 (x 1)) = 0)
    linarith
  have S4 : Lc F * Yf x 4 0 + Yf x 4 1 + Kc F * Yf x 4 2 < 1 := by
    have e : (Lc F * Yf x 4 0 + Yf x 4 1 + Kc F * Yf x 4 2 - 1) * (-F.f 6 (x 1)) = F.f 6 (x 4) := by
      linear_combination Yf x 4 0 * hLφ + Yf x 4 2 * hKφ - e64
    have := lt0_of_mul hφ6 (e.trans_lt (F.neg 6 4 (by decide)))
    linarith
  have hf4 : F.f 6 (x 4) = (Lc F * Yf x 4 0 + Yf x 4 1 + Kc F * Yf x 4 2 - 1) * (-F.f 6 (x 1)) := by
    linear_combination -(Yf x 4 0 * hLφ) - Yf x 4 2 * hKφ + e64
  have hf0 : F.f 6 (x 0) = (Lc F - 1) * (-F.f 6 (x 1)) := by linear_combination (-1 : ℝ) * hLφ
  have hf6 : F.f 6 (x 6) = (Kc F - 1) * (-F.f 6 (x 1)) := by linear_combination (-1 : ℝ) * hKφ
  have hL1 : Lc F < 1 := A38.L_lt_one F
  -- facet 8
  have hφ8 : 0 < -F.f 8 (x 1) := by linarith [F.neg 8 1 (by decide)]
  set I := (F.f 8 (x 0) - F.f 8 (x 1)) / (-F.f 8 (x 1)) with hI_def
  set J := (F.f 8 (x 2) - F.f 8 (x 1)) / (-F.f 8 (x 1)) with hJ_def
  have hIφ : I * (-F.f 8 (x 1)) = F.f 8 (x 0) - F.f 8 (x 1) := div_mul_cancel₀ _ hφ8.ne'
  have hJφ : J * (-F.f 8 (x 1)) = F.f 8 (x 2) - F.f 8 (x 1) := div_mul_cancel₀ _ hφ8.ne'
  have e83 := f_expand F 8 3
  have e84 := f_expand F 8 4
  have e85 := f_expand F 8 5
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e83
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e84
  rw [F.zero 8 6 (by decide)] at e85
  have e8a : I * Yf x 3 0 + J * Yf x 3 1 = 1 - Yf x 3 2 := by
    have := eq0_of_mul hφ8 (by linear_combination Yf x 3 0 * hIφ + Yf x 3 1 * hJφ - e83 :
      (I * Yf x 3 0 + J * Yf x 3 1 - (1 - Yf x 3 2)) * (-F.f 8 (x 1)) = 0)
    linarith
  have e8b : I * Yf x 4 0 + J * Yf x 4 1 = 1 - Yf x 4 2 := by
    have := eq0_of_mul hφ8 (by linear_combination Yf x 4 0 * hIφ + Yf x 4 1 * hJφ - e84 :
      (I * Yf x 4 0 + J * Yf x 4 1 - (1 - Yf x 4 2)) * (-F.f 8 (x 1)) = 0)
    linarith
  have f85 : (I * Yf x 5 0 + J * Yf x 5 1 + Yf x 5 2 - 1) * (-F.f 8 (x 1)) = F.f 8 (x 5) := by
    linear_combination Yf x 5 0 * hIφ + Yf x 5 1 * hJφ - e85
  have f82 : (J - 1) * (-F.f 8 (x 1)) = F.f 8 (x 2) := by linear_combination hJφ
  have hJ1 : J < 1 := by
    have := lt0_of_mul hφ8 (f82.trans_lt (F.neg 8 2 (by decide))); linarith
  have hJI8 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := h.2.2.2.2.2.1
  have hJI : I ≤ J := by
    have h0 := h.2.2.2.2.2.1
    rw [F.inner_sub] at h0
    have e : (J - I) * (-F.f 8 (x 1)) = F.f 8 (x 2) - F.f 8 (x 0) := by linear_combination hJφ - hIφ
    have : 0 ≤ (J - I) * (-F.f 8 (x 1)) := by rw [e]; exact h0
    linarith [nn_of_mul hφ8 this]
  -- facet 7
  have h7 : Yf x 4 1 + Yf x 4 2 - 1 < omega3 x * Yf x 4 0 := by
    have e := f_expand F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
    have c7 := cA7_eq F
    have h1 := F.neg 7 1 (by decide)
    have h4 := F.neg 7 4 (by decide)
    have e2 : (Yf x 4 1 + Yf x 4 2 - 1 - omega3 x * Yf x 4 0) * (-F.f 7 (x 1)) = F.f 7 (x 4) := by
      linear_combination -e - Yf x 4 0 * c7
    have := lt0_of_mul (by linarith) (e2.trans_lt h4); linarith
  -- facet 4 at 3
  have h43 : Yf x 3 0 - omega4 x * Yf x 3 1 + Yf x 3 2 < 1 := by
    have e3 := f_expand F 4 3
    have e4 := f_expand F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e4
    rw [F.zero 4 4 (by decide)] at e4
    have h41 := F.neg 4 1 (by decide)
    have hδ : (F.f 4 (x 2) - F.f 4 (x 1)) = -(omega4 x * (-F.f 4 (x 1))) := by
      have : ((F.f 4 (x 2) - F.f 4 (x 1)) + omega4 x * (-F.f 4 (x 1))) * Yf x 4 1 = 0 := by
        linear_combination -e4 - F.f 4 (x 1) * hlb
      linarith [eq0_of_mul hb this]
    have e : (Yf x 3 0 - omega4 x * Yf x 3 1 + Yf x 3 2 - 1) * (-F.f 4 (x 1)) = F.f 4 (x 3) := by
      linear_combination -e3 - Yf x 3 1 * hδ
    have := lt0_of_mul (by linarith) (e.trans_lt (F.neg 4 3 (by decide))); linarith
  -- facet 4 at u
  have h4u : (Yf x 5 0 - Yf x 3 0) + omega4 x * (Yf x 3 1 - Yf x 5 1) < Yf x 3 2 - Yf x 5 2 := by
    have hn := n4u F hC
    rw [nvv F] at hn
    have e3 := f_expand F 4 3
    have e5 := f_expand F 4 5
    have e4 := f_expand F 4 4
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3 e5 e4
    rw [F.zero 4 4 (by decide)] at e4
    have h41 := F.neg 4 1 (by decide)
    have h45 := F.neg 4 5 (by decide)
    have hδ : (F.f 4 (x 2) - F.f 4 (x 1)) = -(omega4 x * (-F.f 4 (x 1))) := by
      have : ((F.f 4 (x 2) - F.f 4 (x 1)) + omega4 x * (-F.f 4 (x 1))) * Yf x 4 1 = 0 := by
        linear_combination -e4 - F.f 4 (x 1) * hlb
      linarith [eq0_of_mul hb this]
    have hpos : 0 < (t - 1) * F.f 4 (x 5) := mul_pos_of_neg_of_neg (by linarith) h45
    rw [hδ] at e3 e5
    have e : ((Yf x 3 2 - Yf x 5 2) - (Yf x 5 0 - Yf x 3 0) - omega4 x * (Yf x 3 1 - Yf x 5 1)) *
        (-F.f 4 (x 1)) = (t - 1) * F.f 4 (x 5) := by linear_combination hn - e3 + e5
    have := (pos_iff_pos_of_mul_pos (e ▸ hpos)).2 (by linarith); linarith
  -- Gram
  have hO1 : OB1 x := hCR.1
  have hX := gX_pos F (x := x)
  have hSp := gS_pos F (x := x)
  have hDp := gD_pos F (x := x)
  unfold gS at hSp
  unfold gD gS at hDp
  have hm1 : omega3 x * (gX x + gI x) ≤ gG x + gI x := by
    have hbox := hF.hD
    have g00 : Gm x 0 0 = gG x := rfl
    have g01 : Gm x 0 1 = -gI x := by simp only [gI, neg_neg]; rfl
    have g11 : Gm x 1 1 = gX x := rfl
    rw [g00, g01, g11] at hbox; linarith
  have hm2 : gG x + gJ x ≤ omega3 x * (gY x + gJ x) := by
    have := (mirror_rows hCR hq.le).1; unfold gG gJ gY; linarith
  obtain ⟨-, -, -, hRP⟩ := Minimality.A33Rows.crown_pack hCR hr
  rw [vR F, cvP', gram_cv] at hRP
  have hPP : 0 ≤ gG x - omega3 x * gI x - omega3 x * gJ x - omega3 x ^ 2 * gK x := by
    have hPP' : 0 ≤ Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 (omega3 x) 0 1 (omega3 x) 0 := by
      rw [← gram_cv]; exact real_inner_self_nonneg
    have := pp_nonneg hwp (by linarith) hq.le hw hRP hPP'
    unfold Gq at this; linarith
  have hNP := (mirror_rows hCR hq.le).2
  rw [vN F, cvP, gram_cv] at hNP
  have hPM := (gram_facts F hC).2.2.2
  rw [vM F, cvP, gram_cv] at hPM
  have hRA : 1 ≤ Yf x 5 1 + Yf x 5 2 - Yf x 5 0 * muG x := h.2.2.2.1
  have hmu : muG x * (gX x * gY x - gK x ^ 2) = gI x * (gY x + gK x) + gJ x * (gX x + gK x) := by
    rw [show gX x * gY x - gK x ^ 2 = gS x from rfl]; unfold muG; exact div_mul_cancel₀ _ (gS_pos F).ne'
  rw [cvB, vS4 F 3 5, gram_cv] at hBu
  have v42 : x 4 - x 2 = capView x (Yf x 4 0) (Yf x 4 1 - 1) (Yf x 4 2) := by
    have := vS3 F 4 2 0 1 0 cvB; simpa using this
  -- the two A50 cuts
  have hns := A48b.noSplit_of_dom F hCR
  have hnl := h38_hnl hF
  have hwl : 1 < omega3 x * omega4 x :=
    Minimality.T24.Cell.cham_omega34 (Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR)
  have hMP' : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ ≤ 0 := by
    have hA := (Minimality.A11.crown_data_of_rgt1 hCR hr).2.2.2.1.2.2.1
    have hb' : bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by simp [bE9, capView]
    rw [hb', ← sub_nonneg, ← inner_sub_left] at hA
    have e : ⟪x 4 - x 0, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ =
        -⟪x 0 - x 4, (x 0 - x 1) + omega3 x • (x 2 - x 1)⟫ := by
      rw [← inner_neg_left]; congr 1; abel
    rw [e]; linarith
  rw [vM F, cvP', gram_cv] at hMP'
  have hMP'' : Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 (omega3 x) 0 (Yf x 4 0 - 1) (Yf x 4 1) (Yf x 4 2) ≤ 0 := by
    unfold Gq at hMP' ⊢; linarith
  have hPM' : 0 < Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 0 (omega3 x) (Yf x 4 0 - 1) (Yf x 4 1) (Yf x 4 2) := by
    unfold Gq at hPM ⊢; linarith
  have hPH : 0 ≤ Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 0 (omega3 x) (-1) 0 1 := by unfold Gq; linarith
  have hP'H : Gq (gG x) (gI x) (gJ x) (gK x) (gX x) (gY x) 1 (omega3 x) 0 (-1) 0 1 < 0 := by
    unfold Gq; linarith [gG_pos F (x := x), gJ_nn hO1, mul_le_mul_of_nonneg_left hik hw.le]
  have hbp := (st1 hp hq0 hr ha hb hwp e8a e8b hJ1 hJI h7 hetar).1
  have hcB := cutB_core F hns rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hφ6 hf0 hf6 hf4
    hp hq0 hq hr ha h.2.2.2.2.1 hb hs ht (by linarith) c1 c2 hlb hl E3 E5 S4 hK hKL hL1 e8a e8b hJ1 hJI hbp h43
    hal hbe hk.le hik hBu h4u hw hwp hPM' hMP'' hPH hP'H
  have hcS := cutS_core F hns hnl hF hJI8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hφ6 hf0
    hf6 hf4 hp hq0 hq hr ha h.2.2.2.2.1 hb hs ht (by linarith) c1 c2 hlb hl E3 E5 S4 hK hKL hL1 e8a e8b hJ1 hJI
    hbp h43 hal hbe hk hik hBu h4u hw hwp hwl (gI_nn hO1) (gJ_nn hO1) hX (gG_pos F) hPP hm2 hRP hPM' hMP''
    hPH hP'H
  have hcQ := cutQ x F s t h ht hq hk
  rw [vY F, gram_cv] at hcQ
  -- W . u
  obtain ⟨hh0, hh1⟩ := eta_bds F hC
  have hcW := uW_nonpos F hC
  have hWv : A49s1.Wv F = capView x (-Yf x 3 0 + A49s1.eta F * (Yf x 3 0 - Yf x 5 0))
      (1 - Yf x 3 1 + A49s1.eta F * (Yf x 3 1 - Yf x 5 1)) (-Yf x 3 2 + A49s1.eta F * (Yf x 3 2 - Yf x 5 2)) := by
    unfold A49s1.Wv
    rw [vSm 3 _ _ _ (hxY F 3), vS4 F 3 5]; unfold capView; module
  rw [hWv, vS4 F 3 5, gram_cv] at hcW
  have hh : A49s1.eta F * (1 - I * Yf x 5 0 - J * Yf x 5 1 - Yf x 5 2) = 1 - J := by
    have h5 := F.neg 8 5 (by decide)
    have e : A49s1.eta F * F.f 8 (x 5) = F.f 8 (x 2) := by unfold A49s1.eta; exact div_mul_cancel₀ _ h5.ne
    rw [← f85, ← f82] at e
    have := eq0_of_mul hφ8 (by linear_combination (-1 : ℝ) * e :
      (A49s1.eta F * (1 - I * Yf x 5 0 - J * Yf x 5 1 - Yf x 5 2) - (1 - J)) * (-F.f 8 (x 1)) = 0)
    linarith
  exact scalarCore hp hq0 hr ha h.2.2.2.2.1 hb hc hd he hf hs ht (by linarith) c1 c2 hal hbe hga hwp hlb hl hetaf hde hetar
    E3 E5 S4 hK hKL hL1 e8a e8b hJ1 hJI (by linarith) h4u hX (gI_nn hO1) (gJ_nn hO1) hk.le hik hSp hDp
    (by linarith) hm2 hPP hNP hPM hRA hmu hBu rfl hcB hcS hcQ hh hh0 hh1 hcW

end Minimality.A53
