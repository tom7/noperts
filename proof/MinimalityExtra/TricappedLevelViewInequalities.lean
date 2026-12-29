module

public import Mathlib.Tactic

/-!
# Two views with two corners at one level: the inequalities

Real numbers only. The shape is `a b c d e p q u`, the scalar products of the solid are `Z X P C Y`.
Short names: `h = 1 - u`, `k = a - u`, `s = a + b - 1`, `i = 1 - a`, `tau = h + c u`, `alpha = X + h`,
`R = C + h P`, `U = P + k Y`, `N = R + k (P + h Y)`.

* `first_view`: the inequalities of the first view.
* `small_of_range`, `second_view_of_le`: the two inequalities of the second view.
* `diagonal_bound`: the auxiliary inequality for the second view.
-/

@[expose] public section

namespace Minimality.TricappedLevelViewInequalities

variable {a b c d e p q u Z X P C Y alpha N U : ℝ}

/-! ### The first view -/

/-- **The first view.** Suppose that the comparisons `H13` and `S` hold, `P ≥ 0`, and `e alpha ≤ u (Z - 1 - c e)`.
Then the inequalities of the first view hold, the last three even in a stronger form.

Why: With `t = u / e`, `j = b + c - b c` and `D = u (Z - 1 - c e) - e alpha ≥ 0`, the comparison `H13` says
`c (e R - u alpha) ≥ j D + (positive) + e (b + c) P`. So `R > t alpha`. If `r = b - (1 - u)` is larger than `t`,
then `S` bounds `alpha - b` by `D`, and this gives `R > r alpha`. -/
theorem first_view (hu : 0 < u) (hu1 : u < 1) (hue : u ≤ e) (hd : 0 < d) (ha : a ≤ 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c)
    (hc1 : c ≤ 1) (hcb : c * e < b * d) (halpha : 0 < X + (1 - u)) (hP : 0 ≤ P)
    (H13 : 0 ≤ -(b + c - b * c) * Z + ((b + c - b * c) * (e / u) - c) * X + c * (e / u) * C
      - (b + c * u) * (e / u) * P + (b + c * u))
    (S : e * (1 + d * (a + b - 1)) * (((1 - u) + c * u) * Z + X)
      ≤ d * (u + e * ((1 - u) + c * u)) * ((a + b - 1) * Z - X - (a - u)))
    (hJ : e * (X + (1 - u)) ≤ u * (Z - 1 - c * e)) :
    u * (X + (1 - u)) < e * (C + (1 - u) * P) ∧
    (X + (1 - u)) * (b - (1 - u)) < C + (1 - u) * P ∧
    (X + (1 - u)) * X < (C + (1 - u) * P) * (Z - 1 - e * c) ∧
    (X + (1 - u)) * X < (C + (1 - u) * P) * Z ∧
    (X + (1 - u)) * (X - P) < (C + (1 - u) * P) * (Z - 1) := by
  have he : 0 < e := lt_of_lt_of_le hu hue
  set alpha := X + (1 - u) with halphadef
  set R := C + (1 - u) * P with hR
  set j := b + c - b * c with hj
  set tau := (1 - u) + c * u with htaudef
  set A := u + e * tau with hA
  set F := 1 + d * (a + b - 1) with hFdef
  set D := u * (Z - 1 - c * e) - e * alpha with hD
  have D0 : 0 ≤ D := by rw [hD]; linarith
  have hjb : b < j := by nlinarith [mul_pos hc (sub_pos.2 hb1)]
  have hj0 : 0 < j := hb.trans hjb
  have htau : c ≤ tau := by nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_pos.2 hu1).le]
  have htau0 : 0 < tau := hc.trans_le htau
  have hA0 : 0 < A := by have := mul_pos he htau0; rw [hA]; linarith
  have T : 0 < Z - 1 - c * e := by
    refine pos_of_mul_pos_right (a := u) ?_ hu.le
    have := mul_pos he halpha
    linarith
  have Z1 : 0 ≤ Z - 1 := by have := mul_pos hc he; linarith
  have key : A * (alpha * d - (b * d + 1 - Z)) ≤ F * D := by
    have eq : F * D - A * (alpha * d - (b * d + 1 - Z))
        = d * A * ((a + b - 1) * Z - X - (a - u)) - e * F * (tau * Z + X) := by
      rw [hD, hA, hFdef, htaudef, halphadef]; ring
    linarith
  set G := j * A - u * (b + c) with hG
  have H : j * D + G ≤ c * (e * R - u * alpha) := by
    have h := mul_nonneg hu.le H13
    have eq : u * (-j * Z + (j * (e / u) - c) * X + c * (e / u) * C - (b + c * u) * (e / u) * P + (b + c * u))
        = c * (e * R - u * alpha) - (j * D + G) - e * (b + c) * P := by
      rw [hR, hG, hD, hA, htaudef, halphadef]; field_simp; ring
    have : 0 ≤ e * (b + c) * P := mul_nonneg (mul_nonneg he.le (by linarith)) hP
    linarith
  have G0 : 0 < G := by
    have h1 : b * c < j * tau := mul_lt_mul hjb htau hc hj0.le
    have h2 : u * (b * c) ≤ e * (b * c) := mul_le_mul_of_nonneg_right hue (mul_pos hb hc).le
    have h3 := mul_lt_mul_of_pos_left h1 he
    have e1 : G = e * (j * tau) - u * (b * c) := by rw [hG, hA, hj]; ring
    linarith
  have R1 : u * alpha < e * R := by
    have := mul_nonneg hj0.le D0
    have : 0 < c * (e * R - u * alpha) := by linarith
    have := pos_of_mul_pos_right this hc.le
    linarith
  have R0 : 0 < R := pos_of_mul_pos_right ((mul_pos hu halpha).trans R1) he.le
  have R2 : alpha * (b - (1 - u)) < R := by
    set r := b - (1 - u) with hr
    have key2 : e * (alpha * r) < e * R := by
      rcases le_or_gt (e * r) u with h | h
      · have := mul_le_mul_of_nonneg_left h halpha.le
        linarith
      have r0 : 0 < r := pos_of_mul_pos_right (hu.trans h) he.le
      have w0 : 0 < c * (e * r - u) := mul_pos hc (sub_pos.2 h)
      have g1 : c * (e * r - u) * b < G := by
        have h1 : r * b < j * u := by
          have := mul_lt_mul (show r < u by rw [hr]; linarith) hjb.le hb hu.le
          linarith
        have h2 := mul_lt_mul_of_pos_left h1 (mul_pos hc he)
        have h3 := mul_pos (mul_pos hj0 he) (sub_pos.2 hu1)
        have e1 : G - c * (e * r - u) * b = j * e * (1 - u) + (c * e * (j * u) - c * e * (r * b)) := by
          rw [hG, hA, htaudef, hj, hr]; ring
        linarith
      have shape : c * (e * r - u) * F ≤ j * (A * d) := by
        have F1 : F ≤ 1 + d * b := by
          have := mul_le_mul_of_nonneg_left (show a + b - 1 ≤ b by linarith) hd.le
          rw [hFdef]; linarith
        have k1 : c * (e * r) ≤ d * (j * u) := by
          have h1 : r * b ≤ j * u := by
            have := mul_le_mul (show r ≤ u by rw [hr]; linarith) hjb.le hb.le hu.le
            linarith
          have h2 := mul_le_mul_of_nonneg_right hcb.le r0.le
          have h3 := mul_le_mul_of_nonneg_left h1 hd.le
          linarith
        have k2 : c * (e * r) * b ≤ j * (e * tau) := by
          have h1 : c * r ≤ tau := (mul_le_of_le_one_right hc.le (by rw [hr]; linarith)).trans htau
          have h2 := mul_le_mul h1 hjb.le hb.le htau0.le
          have h3 := mul_le_mul_of_nonneg_left h2 he.le
          linarith
        have k3 := mul_le_mul_of_nonneg_left k2 hd.le
        have h4 := mul_le_mul_of_nonneg_left F1 w0.le
        have := mul_pos hc hu
        have := mul_nonneg this.le (mul_nonneg hd.le hb.le)
        have e1 : j * (A * d) = d * (j * u) + d * (j * (e * tau)) := by rw [hA]; ring
        linarith
      have g2 : c * (e * r - u) * (alpha - b) ≤ j * D := by
        rcases le_or_gt alpha b with h' | h'
        · exact (mul_nonpos_of_nonneg_of_nonpos w0.le (by linarith)).trans (mul_nonneg hj0.le D0)
        refine le_of_mul_le_mul_right ?_ (mul_pos hA0 hd)
        have h1 : A * (d * (alpha - b)) ≤ F * D :=
          (mul_le_mul_of_nonneg_left (by linarith) hA0.le).trans key
        have h2 := mul_le_mul_of_nonneg_left h1 w0.le
        have h3 := mul_le_mul_of_nonneg_right shape D0
        linarith
      have : c * ((e * r - u) * alpha) < c * (e * R - u * alpha) := by linarith
      have := lt_of_mul_lt_mul_left this hc.le
      linarith
    exact lt_of_mul_lt_mul_left key2 he.le
  have aX : alpha * X ≤ alpha * alpha := mul_le_mul_of_nonneg_left (by rw [halphadef]; linarith) halpha.le
  have R3 : alpha * X < R * (Z - 1 - e * c) := by
    have h1 := mul_lt_mul_of_pos_right R1 T
    have h2 := mul_le_mul_of_nonneg_left hJ halpha.le
    have : e * (alpha * alpha) < e * (R * (Z - 1 - c * e)) := by linarith
    have := lt_of_mul_lt_mul_left this he.le
    rw [mul_comm e c]; linarith
  have Rec : 0 < R * (e * c) := mul_pos R0 (mul_pos he hc)
  refine ⟨R1, R2, R3, by linarith, ?_⟩
  have := mul_nonneg halpha.le hP
  linarith

/-! ### The second view -/

/-- **The auxiliary inequality.** The three comparisons `H16`, `H24`, `H46`, written with `N` and `U`, give
`N > s alpha`, and if `x = alpha - (1 - a)` is positive, then `N > b x` and `(a + s) (U - N) < a² x`.

Why: Divide by `x` and suppose that the last inequality fails. Then `H46` bounds `p - (1 - a)` from above,
`H24` bounds it from below, and `H16` shows that the two bounds do not fit. -/
theorem diagonal_bound (ha : a ≤ 1) (hb1 : b < 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hq : 0 < q) (hqc : q ≤ c) (hp : 0 < p) (hpb : p < b) (halpha : alpha < b)
    (H16 : 0 ≤ (1 - c) * (N - (a + b - 1) * alpha) + c * (U - (a + b - 1)))
    (H24 : U ≤ N + (p - (1 - a)) * (1 - alpha))
    (H46 : (p + q) * U ≤ (p + q - p * q) * (alpha - (1 - a)) + q * N) :
    (a + b - 1) * alpha < N ∧
    (0 < alpha - (1 - a) → b * (alpha - (1 - a)) < N ∧
      (a + (a + b - 1)) * (U - N) < a ^ 2 * (alpha - (1 - a))) := by
  have h1a : 0 < 1 - alpha := by linarith
  have mu : (a + b - 1) * alpha < N := by
    by_contra h
    have hN : N ≤ (a + b - 1) * alpha := not_lt.1 h
    have hU : U < a + b - 1 := by
      have := mul_pos h1a (sub_pos.2 hpb)
      linarith
    have := mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hN)
    have := mul_pos hc (sub_pos.2 hU)
    linarith
  refine ⟨mu, fun hx => ?_⟩
  have hbx : b * (alpha - (1 - a)) < N := by
    have := mul_nonneg (sub_nonneg.2 ha) (sub_pos.2 halpha).le
    linarith
  refine ⟨hbx, ?_⟩
  by_contra hcon
  have hcon' : a ^ 2 * (alpha - (1 - a)) ≤ (a + (a + b - 1)) * (U - N) := not_lt.1 hcon
  obtain ⟨s, hs⟩ : ∃ s, s = a + b - 1 := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, i = 1 - a := ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = alpha - (1 - a) := ⟨_, rfl⟩
  rw [← hs, ← hxdef] at hcon'
  rw [← hs] at H16
  rw [← hxdef] at H46 hx hbx
  rw [← hi] at H24
  have hs0 : 0 < s := by linarith
  have hsa : s ≤ a := by linarith
  have ha0 : 0 < a := hs0.trans_le hsa
  have hi0 : 0 ≤ i := by linarith
  obtain ⟨n, hn⟩ : ∃ n, N = n * x := ⟨N / x, by field_simp⟩
  obtain ⟨z, hz⟩ : ∃ z, U - N = z * x := ⟨(U - N) / x, by field_simp⟩
  obtain ⟨T, hT⟩ : ∃ T, x = T * (1 - alpha) := ⟨x / (1 - alpha), by field_simp⟩
  have hU : U = n * x + z * x := by linarith
  have hnb : b < n := lt_of_mul_lt_mul_right (hn ▸ hbx) hx.le
  have hz0 : a ^ 2 ≤ (a + s) * z := by
    rw [hz] at hcon'
    exact le_of_mul_le_mul_right (by linarith) hx
  have hzpos : 0 < z := pos_of_mul_pos_right ((pow_pos ha0 2).trans_le hz0) (by linarith)
  have hzlow : a - s ≤ z := by
    have h1 : (a + s) * (a - s) ≤ (a + s) * z := by
      have := sq_nonneg s
      linarith
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hnz : 1 < n + z := by linarith
  have h13 : (p - i) * (n + z - 1 + c) ≤ c * (a - z) := by
    have h10 : p * (n + z - 1) ≤ q * (1 - p - z) := by
      have : (p * (n + z - 1)) * x ≤ (q * (1 - p - z)) * x := by rw [hU, hn] at H46; linarith
      exact le_of_mul_le_mul_right this hx
    have h1pz : 0 ≤ 1 - p - z := (pos_of_mul_pos_right ((mul_pos hp (by linarith)).trans_le h10) hq.le).le
    have h2 : q * (1 - p - z) ≤ c * (1 - p - z) := mul_le_mul_of_nonneg_right hqc h1pz
    have h3 := mul_nonneg hi0 (show 0 ≤ n + z - 1 by linarith)
    have e1 : (p - i) * (n + z - 1 + c) = p * (n + z - 1) + p * c - i * (n + z - 1) - i * c := by ring
    have e2 : c * (a - z) = c * (1 - p - z) + p * c - i * c := by rw [hi]; ring
    linarith
  have h14 : z * T ≤ p - i := by
    have : (z * T) * (1 - alpha) ≤ (p - i) * (1 - alpha) := by
      have e1 : z * T * (1 - alpha) = z * x := by rw [hT]; ring
      linarith
    exact le_of_mul_le_mul_right this h1a
  have hTpos : 0 < T := pos_of_mul_pos_left (hT ▸ hx) h1a.le
  have h16 : c * s < a * T * (n + z - 1 + c) := by
    obtain ⟨c1, hc1def⟩ : ∃ c1, c1 = c + (1 - c) * i := ⟨_, rfl⟩
    have hc1pos : 0 < c1 := by
      have := mul_nonneg (sub_nonneg.2 hc1) hi0
      linarith
    have haxT : a * T = x * (1 + T) := by
      have : a = 1 - alpha + x := by rw [hxdef]; ring
      rw [this, hT]; ring
    have h15 : s * c1 ≤ (a * (n + c * z) - s) * T := by
      have h8 : s * (c1 + (1 - c) * x) ≤ (n + c * z) * x := by
        have e1 : alpha = x + i := by rw [hxdef, hi]; ring
        rw [hU, hn, e1] at H16
        rw [hc1def]; linarith
      have h9 := mul_le_mul_of_nonneg_right h8 (show 0 ≤ 1 + T by linarith)
      have e2 : (n + c * z) * x * (1 + T) = (n + c * z) * (a * T) := by rw [haxT]; ring
      have e3 : s * (c1 + (1 - c) * x) * (1 + T) = s * c1 + s * c1 * T + s * (1 - c) * (a * T) := by
        rw [haxT]; ring
      have e4 : s * c1 * T + s * (1 - c) * (a * T) = s * T := by rw [hc1def, hi]; ring
      linarith
    have pos : c * (a * (n + c * z) - s) < a * c1 * (n + z - 1 + c) := by
      have e1 : a * c1 * (n + z - 1 + c) - c * (a * (n + c * z) - s)
          = a * ((1 - c) * i * (n + z - 1) - c * (1 - c) * (a - z)) + c * s := by
        rw [hc1def, hi]; ring
      have h1 : 0 ≤ (1 - c) * i * (n + z - 1) :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 hc1) hi0) (by linarith)
      have h2 : a * (c * (1 - c) * (a - z)) < c * s := by
        have h3 : a * ((1 - c) * (a - z)) < s := by
          have h4 : (1 - c) * (a - z) ≤ (1 - c) * s := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 hc1)
          have h5 : (1 - c) * s < s := by
            have := mul_pos hc hs0
            linarith
          have h6 := mul_le_mul_of_nonneg_left (h4.trans h5.le) ha0.le
          have h7 : a * ((1 - c) * s) ≤ (1 - c) * s := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.2 hc1) hs0.le) ha
          have h8 := mul_le_mul_of_nonneg_left h4 ha0.le
          linarith
        have := mul_lt_mul_of_pos_left h3 hc
        linarith
      have := mul_nonneg ha0.le h1
      linarith
    have : (c * s) * c1 < (a * T * (n + z - 1 + c)) * c1 := by
      have h1 := mul_le_mul_of_nonneg_left h15 hc.le
      have h2 := mul_lt_mul_of_pos_right pos hTpos
      linarith
    exact lt_of_mul_lt_mul_right this hc1pos.le
  have hQ : 0 < n + z - 1 + c := by linarith
  have h1 := mul_le_mul_of_nonneg_right h14 hQ.le
  have h2 := mul_lt_mul_of_pos_left h16 hzpos
  have h3 := mul_le_mul_of_nonneg_left h1 ha0.le
  have : c * (z * s) < c * (a * (a - z)) := by
    have := mul_le_mul_of_nonneg_left h13 ha0.le
    linarith
  have := lt_of_mul_lt_mul_left this hc.le
  linarith

/-- The three comparisons of the second view in the letters `N`, `U`, `alpha`. -/
theorem rows_of_second_view
    (H16 : 0 ≤ -(1 - c) * (a + b - 1) * X + (1 - c) * C + ((1 - c) * (a - u) + ((1 - u) + c * u)) * P
      + ((1 - u) + c * u) * (a - u) * Y - ((1 - u) + c * u) * (a + b - 1))
    (H24 : 0 ≤ C + (1 - a - p) * (X - u) + ((a - u) - u) * P - u * (a - u) * Y)
    (H46 : 0 ≤ (p + q - p * q) * (X + (a - u)) + q * C - (p + q * u - (a - u) * q) * P
      - (a - u) * (p + q * u) * Y)
    (hN : N = C + (1 - u) * P + (a - u) * (P + (1 - u) * Y)) (hU : U = P + (a - u) * Y)
    (halpha : alpha = X + (1 - u)) :
    0 ≤ (1 - c) * (N - (a + b - 1) * alpha) + c * (U - (a + b - 1)) ∧
    U ≤ N + (p - (1 - a)) * (1 - alpha) ∧
    (p + q) * U ≤ (p + q - p * q) * (alpha - (1 - a)) + q * N := by
  subst hN hU halpha
  exact ⟨by linear_combination H16, by linear_combination H24, by linear_combination H46⟩

/-- **The second view.** Suppose that `alpha < b`, the three comparisons of `diagonal_bound` hold, and `Z` is
small enough (in the two inequalities `hK1`, `hK2`). Then `N > s alpha` and
`(1 + b d - Z) N > alpha ((1 + b d) U - X - k)`.

Why: With `K = (1 + b d - Z) / (d alpha)` and `V = b + 1 / d` the claim is `K N > V U - x / d`. If `x ≤ 0`,
use `H46`. Otherwise use `diagonal_bound`. -/
theorem second_view_of_le (ha : a ≤ 1) (hab : 1 < a + b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c ≤ 1)
    (hq : 0 < q) (hqc : q ≤ c) (hp : 0 < p) (hpb : p < b) (hd : 1 ≤ d) (halpha0 : 0 < alpha) (halpha : alpha < b)
    (H16 : 0 ≤ (1 - c) * (N - (a + b - 1) * alpha) + c * (U - (a + b - 1)))
    (H24 : U ≤ N + (p - (1 - a)) * (1 - alpha))
    (H46 : (p + q) * U ≤ (p + q - p * q) * (alpha - (1 - a)) + q * N)
    (hK1 : alpha * (1 + b * d) ≤ 1 + b * d - Z)
    (hK2 : alpha * (d * (b * (a + (a + b - 1))) + (1 + b * d) * (a + b - 1) ^ 2)
      ≤ (1 + b * d - Z) * (b * (a + (a + b - 1)))) :
    (a + b - 1) * alpha < N ∧ alpha * ((1 + b * d) * U - (alpha - (1 - a))) < (1 + b * d - Z) * N := by
  obtain ⟨mu, hx⟩ := diagonal_bound ha hb1 hc hc1 hq hqc hp hpb halpha H16 H24 H46
  refine ⟨mu, ?_⟩
  have hb : 0 < b := hp.trans hpb
  have hs0 : 0 < a + b - 1 := by linarith
  have hN : 0 < N := (mul_pos hs0 halpha0).trans mu
  have hd0 : 0 < d := by linarith
  set x := alpha - (1 - a) with hxdef
  set D := 1 + b * d with hD
  have hD0 : 0 < D := by have := mul_pos hb hd0; linarith
  have KV : alpha * D * N ≤ (D - Z) * N := mul_le_mul_of_nonneg_right hK1 hN.le
  rcases le_or_gt x 0 with h | h
  · have coef : 0 < b * d * (p + q) - D * (p * q) := by
      have hq1 : q ≤ 1 := hqc.trans hc1
      have h1 : p * q ≤ p := mul_le_of_le_one_right hp.le hq1
      have h2 : p * q < b * q := mul_lt_mul_of_pos_right hpb hq
      have h3 : b * (p * q) ≤ b * p := mul_le_mul_of_nonneg_left h1 hb.le
      have h4 : 0 ≤ p + q - p * q := by linarith
      have h5 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb.le hd) h4
      rw [hD]; linarith
    have key : (p + q) * (D * U - x) < (p + q) * (D * N) := by
      have h1 := mul_le_mul_of_nonneg_left H46 hD0.le
      have h2 := mul_nonpos_of_nonneg_of_nonpos coef.le h
      have h3 : 0 < D * N * p := mul_pos (mul_pos hD0 hN) hp
      have e1 : D * ((p + q - p * q) * x + q * N) - (p + q) * x
          = (b * d * (p + q) - D * (p * q)) * x + D * N * q := by rw [hD]; ring
      linarith
    have := mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left key (by linarith)) halpha0
    linarith
  · obtain ⟨hbx, hUN⟩ := hx h
    set s := a + b - 1 with hs
    have has : 0 < a + s := by linarith
    have step : (a + s) * (D * U - x) < (a + s) * (D * N) + (D * a ^ 2 - (a + s)) * x := by
      have := mul_lt_mul_of_pos_left hUN hD0
      linarith
    have goal : (a + s) * (D * U - x) * alpha < (a + s) * ((D - Z) * N) := by
      rcases le_or_gt (D * a ^ 2 - (a + s)) 0 with w | w
      · have h1 := mul_nonpos_of_nonpos_of_nonneg w h.le
        have h2 := mul_lt_mul_of_pos_right (show (a + s) * (D * U - x) < (a + s) * (D * N) by linarith) halpha0
        have h3 := mul_le_mul_of_nonneg_left KV has.le
        linarith
      · have h1 : (D * a ^ 2 - (a + s)) * (b * x) < (D * a ^ 2 - (a + s)) * N := mul_lt_mul_of_pos_left hbx w
        have h2 : b * ((a + s) * (D * U - x)) < (b * (a + s) * D + (D * a ^ 2 - (a + s))) * N := by
          have := mul_lt_mul_of_pos_left step hb
          linarith
        have e1 : b * (a + s) * D + (D * a ^ 2 - (a + s)) = d * (b * (a + s)) + D * s ^ 2 := by
          rw [hD, hs]; ring
        rw [e1] at h2
        have h3 := mul_lt_mul_of_pos_right h2 halpha0
        have h4 := mul_le_mul_of_nonneg_right hK2 hN.le
        have : b * ((a + s) * (D * U - x) * alpha) < b * ((a + s) * ((D - Z) * N)) := by linarith
        exact lt_of_mul_lt_mul_left this hb.le
    have : (a + s) * (alpha * (D * U - x)) < (a + s) * ((D - Z) * N) := by linarith
    exact lt_of_mul_lt_mul_left this has.le

/-- **The second view, for small `Z`.** If `Z ≤ 1 + c e` and the cap `5` is not higher than the cap `6` (`S`),
then `alpha < b` and `Z` is small enough for `second_view_of_le`.

Why: `S` says `A (K - 1) + B (J - 1) ≥ 0` with `J ≤ 0`, so `K ≥ 1 + B / A`. -/
theorem small_of_range (hu : 0 < u) (hu1 : u < 1) (hua : u ≤ a) (ha : a ≤ 1) (hbu : 1 - u < b) (hb1 : b < 1)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hc : 0 < c) (hc1 : c ≤ 1) (hZ0 : 0 < Z) (halpha0 : 0 < X + (1 - u))
    (S : e * (1 + d * (a + b - 1)) * (((1 - u) + c * u) * Z + X)
      ≤ d * (u + e * ((1 - u) + c * u)) * ((a + b - 1) * Z - X - (a - u)))
    (hZ : Z ≤ 1 + c * e) :
    X + (1 - u) < b ∧
    (X + (1 - u)) * (1 + b * d) ≤ 1 + b * d - Z ∧
    (X + (1 - u)) * (d * (b * (a + (a + b - 1))) + (1 + b * d) * (a + b - 1) ^ 2)
      ≤ (1 + b * d - Z) * (b * (a + (a + b - 1))) := by
  set alpha := X + (1 - u) with halphadef
  set tau := (1 - u) + c * u with htaudef
  set s := a + b - 1 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  have hsa : s ≤ a := by rw [hs]; linarith
  have hsb : s ≤ b := by rw [hs]; linarith
  have hb : 0 < b := by linarith
  have ha0 : 0 < a := hu.trans_le hua
  have hd0 : 0 < d := by linarith
  have he0 : 0 < e := by linarith
  have htau : 0 < tau := by have := mul_pos hc hu; rw [htaudef]; linarith
  set A := u + e * tau with hA
  set F := 1 + d * s with hF
  have hA0 : 0 < A := by have := mul_pos he0 htau; rw [hA]; linarith
  have hF0 : 0 < F := by have := mul_pos hd0 hs0; rw [hF]; linarith
  set D := 1 + b * d with hD
  -- the row `S`
  have key : F * (e * alpha - u * (Z - 1 - c * e)) ≤ A * (D - Z - alpha * d) := by
    have eq : A * (D - Z - alpha * d) - F * (e * alpha - u * (Z - 1 - c * e))
        = d * A * (s * Z - X - (a - u)) - e * F * (tau * Z + X) := by
      rw [hD, hA, hF, hs, htaudef, halphadef]; ring
    linarith
  have key' : F * (e * alpha) ≤ A * (D - Z - alpha * d) := by
    refine (mul_le_mul_of_nonneg_left ?_ hF0.le).trans key
    have := mul_nonpos_of_nonneg_of_nonpos hu.le (show Z - 1 - c * e ≤ 0 by linarith)
    linarith
  have hab : alpha < b := by
    have S' : e * F * alpha + A * d * (alpha - (1 - a)) - e * F * (1 - u)
        ≤ (A * d * s - e * F * tau) * Z := by
      have eq : (A * d * s - e * F * tau) * Z - (e * F * alpha + A * d * (alpha - (1 - a)) - e * F * (1 - u))
          = d * A * (s * Z - X - (a - u)) - e * F * (tau * Z + X) := by
        rw [halphadef]; ring
      linarith
    rcases le_or_gt alpha (1 - a) with hx | hx
    · linarith
    rcases le_or_gt 0 (A * d * s - e * F * tau) with hw | hw
    · have h1 := S'.trans (mul_le_mul_of_nonneg_left hZ hw)
      have eq : (A * d * s - e * F * tau) * (1 + c * e)
            - (e * F * alpha + A * d * (alpha - (1 - a)) - e * F * (1 - u))
          = (A * (b * d - c * e) - (e * F + A * d) * alpha) := by
        rw [hA, hF, hs, htaudef]; ring
      have h2 : (e * F + A * d) * alpha < (e * F + A * d) * b := by
        have := mul_pos hA0 (mul_pos hc he0)
        have := mul_pos (mul_pos he0 hF0) hb
        linarith
      exact lt_of_mul_lt_mul_left h2 (by have := mul_pos he0 hF0; have := mul_pos hA0 hd0; linarith)
    · have h1 := S'.trans_lt (mul_neg_of_neg_of_pos hw hZ0)
      have h2 : alpha < 1 - u := by
        by_contra h
        have h3 : 0 ≤ alpha - (1 - a) := by linarith [not_lt.1 h]
        have h4 := mul_nonneg (mul_pos hA0 hd0).le h3
        have h6 := mul_le_mul_of_nonneg_left (not_lt.1 h) (mul_pos he0 hF0).le
        linarith
      exact h2.trans hbu
  have hA2 : A ≤ e * (1 + u) := by
    have h1 : tau ≤ 1 := by
      have := mul_le_of_le_one_left hu.le hc1
      rw [htaudef]; linarith
    have h2 : u ≤ e * u := le_mul_of_one_le_left hu.le he
    have h3 := mul_le_mul_of_nonneg_left h1 he0.le
    rw [hA]; linarith
  have hAa : A ≤ e * (1 + a) := hA2.trans (mul_le_mul_of_nonneg_left (by linarith) he0.le)
  have hbd : 0 < b * d := mul_pos hb hd0
  -- `K ≥ V`
  have K1 : alpha * D ≤ D - Z := by
    have h1 : A * (alpha * (b * d + 1 - d)) ≤ F * (e * alpha) := by
      have h2 : A * (b * d + 1 - d) ≤ F * e := by
        rcases le_total (b * d + 1 - d) 0 with h | h
        · have := mul_nonpos_of_nonneg_of_nonpos hA0.le h
          have := mul_pos hF0 he0
          linarith
        have h3 := mul_le_mul_of_nonneg_right hAa h
        have h4 : (1 + a) * (b * d + 1 - d) ≤ F := by
          have e1 : F - (1 + a) * (b * d + 1 - d) = a * (d * (1 - b)) + a * (d - 1) := by
            rw [hF, hs]; ring
          have := mul_nonneg ha0.le (mul_nonneg hd0.le (sub_nonneg.2 hb1.le))
          have := mul_nonneg ha0.le (sub_nonneg.2 hd)
          linarith
        have := mul_le_mul_of_nonneg_left h4 he0.le
        linarith
      have := mul_le_mul_of_nonneg_left h2 halpha0.le
      linarith
    have h3 := le_of_mul_le_mul_left (h1.trans key') hA0
    rw [hD]; linarith
  refine ⟨hab, K1, ?_⟩
  -- `K ≥ 1 + V s² / (b (a + s))`
  have shape : A * (D * s ^ 2) ≤ F * e * (b * (a + s)) := by
    have h1 : A ≤ e * 2 := hA2.trans (mul_le_mul_of_nonneg_left (by linarith) he0.le)
    have h2 : D * s ≤ F * b := by
      have e1 : F * b - D * s = b - s := by rw [hF, hD]; ring
      linarith
    have h3 : s * 2 ≤ a + s := by linarith
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ D * s ^ 2 by
      exact mul_nonneg (by rw [hD]; linarith) (sq_nonneg _))
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ e * (s * 2) by
      exact mul_nonneg he0.le (by linarith))
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ e * F * b by
      exact mul_nonneg (mul_nonneg he0.le hF0.le) hb.le)
    linarith
  have h1 : A * (alpha * (d * (b * (a + s)) + D * s ^ 2)) ≤ A * ((D - Z) * (b * (a + s))) := by
    have h2 := mul_le_mul_of_nonneg_left shape halpha0.le
    have h3 := mul_le_mul_of_nonneg_right key' (show 0 ≤ b * (a + s) by
      exact mul_nonneg hb.le (by linarith))
    linarith
  exact le_of_mul_le_mul_left h1 hA0

/-! ### Examples: the hypotheses can hold together -/

/-- `first_view`. -/
example : (1 / 2 : ℝ) * 1 < 3 / 5 * 1 ∧ (0 : ℝ) < -19 / 100 + (1 - 4 / 5) ∧
    (1 : ℝ) * (-19 / 100 + (1 - 4 / 5)) ≤ 4 / 5 * (9 / 5 - 1 - 1 / 2 * 1) ∧
    (0 : ℝ) ≤ -(3 / 5 + 1 / 2 - 3 / 5 * (1 / 2)) * (9 / 5) + ((3 / 5 + 1 / 2 - 3 / 5 * (1 / 2)) * (1 / (4 / 5)) - 1 / 2) * (-19 / 100)
      + 1 / 2 * (1 / (4 / 5)) * 1 - (3 / 5 + 1 / 2 * (4 / 5)) * (1 / (4 / 5)) * 0 + (3 / 5 + 1 / 2 * (4 / 5)) ∧
    (1 : ℝ) * (1 + 1 * (9 / 10 + 3 / 5 - 1)) * (((1 - 4 / 5) + 1 / 2 * (4 / 5)) * (9 / 5) + -19 / 100)
      ≤ 1 * (4 / 5 + 1 * ((1 - 4 / 5) + 1 / 2 * (4 / 5))) * ((9 / 10 + 3 / 5 - 1) * (9 / 5) - -19 / 100 - (9 / 10 - 4 / 5)) := by
  norm_num

/-- Small `Z`: all hypotheses of `small_of_range` and `second_view_of_le` (with the three comparisons) hold
for `Z = 1/2`, `X = -1/10`, `P = 0`, `C = 1`, `Y = 0`. -/
example : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 + 1 / 2 * 1 ∧ (0 : ℝ) < -1 / 10 + (1 - 4 / 5) ∧
    (1 : ℝ) * (1 + 1 * (9 / 10 + 3 / 5 - 1)) * (((1 - 4 / 5) + 1 / 2 * (4 / 5)) * (1 / 2) + -1 / 10)
      ≤ 1 * (4 / 5 + 1 * ((1 - 4 / 5) + 1 / 2 * (4 / 5)))
        * ((9 / 10 + 3 / 5 - 1) * (1 / 2) - -1 / 10 - (9 / 10 - 4 / 5)) ∧
    (0 : ℝ) ≤ -(1 - 1 / 2) * (9 / 10 + 3 / 5 - 1) * (-1 / 10) + (1 - 1 / 2) * 1
      - ((1 - 4 / 5) + 1 / 2 * (4 / 5)) * (9 / 10 + 3 / 5 - 1) ∧
    (0 : ℝ) ≤ 1 + (1 - 9 / 10 - 3 / 10) * (-1 / 10 - 4 / 5) ∧
    (0 : ℝ) ≤ (3 / 10 + 1 / 5 - 3 / 10 * (1 / 5)) * (-1 / 10 + (9 / 10 - 4 / 5)) + 1 / 5 * 1 := by
  norm_num

end Minimality.TricappedLevelViewInequalities
