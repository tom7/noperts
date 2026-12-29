module

public import MinimalityExtra.LevelOfACorner
public import MinimalityExtra.TricappedNoperts

/-!
# Two outer faces that are closer to the hub, on a tetrahedron with three caps

Proofs of `TricappedWithTwoCloseOuterFacesIsLocallyRupert`, `TricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert` and `TricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert`. The notation is that of `MinimalityExtra.LevelOfACorner`: `d i`, `b i j` are the numbers of the caps, and `e`, `f`, `g` is the dual basis of the edges from the hub to `1`, `2`, `3`.

We write the numbers of the caps as `b 1 2 = d 1 * be`, `b 1 3 = d 1 * al`, `b 2 1 = d 2 * g`, `b 2 3 = d 2 * ta`, `b 3 1 = d 3 * s`, `b 3 2 = d 3 * f`. Further letters are `h = 1 - be`, `th = 1 / s`, `v = g - 1`, `c = 1 - ta`, `G = g - 1 + ta`, `om = al - 1 + 1 / g`, `S = s * ta`, `k = S + c`, `t = s * h`, `ep = d 3 / ta`.
The products of the edges are `A = ⟪a, a⟫`, `P = ⟪a, y⟫`, `Y = ⟪y, y⟫`, `p = -⟪a, m⟫`, `N = -⟪y, m⟫` with `a = x 1 - x 2`, `y = x 3 - x 2`, `m = x 2 - x 0`.

* `ends`, `four`, `three`, `first_case`: The case `d 1 < 1`. The inequalities between the products contradict each other. No geometry is used here.
* `vertices`, `second_case`: The same for `1 ≤ d 1`.
* `num_one`, `num_two`, `num_three`, `num_low`: The numbers of the caps, if the older criteria fail.
* `row_13`, `row_23`: Two views in which the diagonal `13` or `23` is in front.
* `products`: All inequalities between the products of a solid that is not locally Rupert.
* `isLocallyRupert_of_two`: The theorem for one numbering. The theorem for all numberings follows, because one of the six numberings has the right order.
* `infDist_outer`, `closer_iff`: The number `d i` is the quotient of the distances of the hub and the corner `i` from the outer face across from `i`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace Minimality.TwoCloseOuterFaces

open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge Minimality.ViewAlongAHubEdge Minimality.LevelOfACorner

/-! ### Inequalities between real numbers -/

/-- A concave quadratic function that is not negative at the ends of an interval. For example, `1 - o ^ 2` between `-1` and `1`. -/
theorem concave_nonneg {a0 a1 a2 u v o : ℝ} (h2 : 0 ≤ a2) (hu : 0 ≤ a0 + a1 * u - a2 * (u * u)) (hv : 0 ≤ a0 + a1 * v - a2 * (v * v)) (uo : u ≤ o) (ov : o ≤ v) (uv : u < v) :
    0 ≤ a0 + a1 * o - a2 * (o * o) := by
  refine nonneg_of_mul_nonneg_right (a := v - u) ?_ (sub_pos.2 uv)
  have k1 := mul_nonneg (sub_nonneg.2 ov) hu
  have k2 := mul_nonneg (sub_nonneg.2 uo) hv
  have k3 := mul_nonneg h2 (mul_nonneg (mul_nonneg (sub_nonneg.2 uo) (sub_nonneg.2 ov)) (sub_pos.2 uv).le)
  linarith

/-- A linear function that is negative at both ends of an interval is negative between them. -/
theorem affine_neg {a m Z z : ℝ} (h0 : a < 0) (h1 : a + Z * m < 0) (z0 : 0 ≤ z) (z1 : z ≤ Z) : a + z * m < 0 := by
  rcases le_or_gt m 0 with h | h
  · linarith [mul_nonneg z0 (neg_nonneg.2 h)]
  · linarith [mul_nonneg (sub_nonneg.2 z1) h.le]

section
variable {g v t c G s S k al om th h ep x : ℝ}

/-- The first end, `om = 1 / g`. With `S = g * G + x`, no coefficient is negative. For example, `v = 1`, `t = c = 1 / 2`, `x = 0`. -/
theorem end_one (v0 : 0 < v) (x0 : 0 ≤ x) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (hS : S = g * G + x) (hk : k = S + c) :
    0 ≤ S * G * (g * k - G) - v * t * k * (g * k + S) - c * t * G := by
  have key : S * G * (g * k - G) - v * t * k * (g * k + S) - c * t * G =
      c^3*v^6 + 3*c^3*v^5 + 3*c^3*v^4 + 2*c^3*v^3 + c^3*v^2 + 2*c^2*t*v^6 + 8*c^2*t*v^5 + 10*c^2*t*v^4 + 5*c^2*t*v^3 + 2*c^2*t*v^2 + c*t^2*v^6 + 5*c*t^2*v^5 + 8*c*t^2*v^4 + 4*c*t^2*v^3 + x^2*(c^3*v^2 + c^3*v + 2*c^2*t*v^2 + 2*c^2*t*v + c^2*t + c*t^2*v^2 + c*t^2*v + 2*c*t^2 + t^3) + x*(2*c^3*v^4 + 4*c^3*v^3 + 2*c^3*v^2 + c^3*v + 4*c^2*t*v^4 + 10*c^2*t*v^3 + 7*c^2*t*v^2 + 2*c^2*t*v + c^2*t + 2*c*t^2*v^4 + 6*c*t^2*v^3 + 6*c*t^2*v^2 + 3*c*t^2*v + 2*c*t^2 + t^3*v^2 + 2*t^3*v + t^3) := by
    obtain rfl : t = 1 - c := by linarith
    subst hk hS hG hg; ring
  rw [key]; positivity

/-- The second end, `om = G / S`. Again no coefficient is negative. For example, `v = 1`, `t = c = 1 / 2`, `x = 0`. -/
theorem end_two (v0 : 0 < v) (x0 : 0 ≤ x) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (hS : S = g * G + x) (hk : k = S + c) :
    0 ≤ (g * G + v * S) * G * (S * k - G * G) - g * v * t * S * k * (k + G) - c * g * t * (G * G) := by
  have key : (g * G + v * S) * G * (S * k - G * G) - g * v * t * S * k * (k + G) - c * g * t * (G * G) = (k + G) *
      (c^3*v^6 + 2*c^3*v^5 + c^3*v^4 + c^3*v^3 + 2*c^2*t*v^6 + 6*c^2*t*v^5 + 5*c^2*t*v^4 + 2*c^2*t*v^3 + c^2*t*v^2 + c*t^2*v^6 + 4*c*t^2*v^5 + 5*c*t^2*v^4 + 2*c*t^2*v^3 + x^2*(c^3*v^2 + 2*c^2*t*v^2 + c*t^2*v^2) + x*(2*c^3*v^4 + 2*c^3*v^3 + c^3*v^2 + 4*c^2*t*v^4 + 6*c^2*t*v^3 + 4*c^2*t*v^2 + c^2*t*v + 2*c*t^2*v^4 + 4*c*t^2*v^3 + 4*c*t^2*v^2 + 3*c*t^2*v + c*t^2 + t^3*v^2 + 2*t^3*v + t^3)) := by
    obtain rfl : t = 1 - c := by linarith
    subst hk hS hG hg; ring
  rw [key, hk, hS, hG, hg]; positivity

/-- The inequality `four` in the limit `k * ep = om`. For example, `v = 1`, `t = c = 1 / 2`, `s = 8`, `al = 1`, `om = 1 / 2`.

Why: It is concave in `om`, and `om` is between `G / S` and `1 / g`. -/
theorem ends (v0 : 0 < v) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (s0 : 0 < s) (hS : S = s * t) (hk : k = S + c) (hom : g * om + v = g * al)
    (al1 : al ≤ 1) (hGS : G < S * om) : 0 ≤ s * al * G * (k - G * om) - v * k * (k + S * om) - c * G * om := by
  have g0 : 0 < g := by linarith
  have G0 : 0 < G := by linarith
  have S0 : 0 < S := hS ▸ mul_pos s0 t0
  have go : g * om ≤ 1 := by linarith [mul_nonneg g0.le (sub_nonneg.2 al1)]
  have x0 : g * G < S := by linarith [mul_lt_mul_of_pos_left hGS g0, mul_nonneg S0.le (sub_nonneg.2 go)]
  obtain ⟨z, hz⟩ : ∃ z, g * z = S := ⟨_, mul_div_cancel₀ _ g0.ne'⟩
  have e1 := end_one v0 (x := S - g * G) (by linarith) t0 c0 hc hg hG (by ring) hk
  have e2 := end_two v0 (x := S - g * G) (by linarith) t0 c0 hc hg hG (by ring) hk
  have q := concave_nonneg (a0 := v * S * G * (S * k) - g * v * t * S * k * k) (a1 := g * G * (S * k) - v * S * (G * G) - g * v * t * S * k - c * g * t * G) (a2 := g * (G * G))
    (u := G) (v := z) (o := S * om) (by positivity) (by linarith) (by
      have := mul_nonneg S0.le e1
      refine this.trans_eq ?_
      rw [← hz, hg]; ring) hGS.le (le_of_mul_le_mul_left (a := g) (by linarith [mul_nonneg S0.le (sub_nonneg.2 go)]) g0) (lt_of_mul_lt_mul_left (a := g) (by linarith) g0.le)
  refine nonneg_of_mul_nonneg_right (a := S * t * g) ?_ (by positivity)
  refine q.trans_eq ?_
  subst hS
  linear_combination (G * (s * t * k - G * (s * t * om)) * (s * t)) * hom

/-- The inequality `three` for the largest `h`, which is `v / g`. For example, the numbers of `ends` with `ep = 1 / 10`.

Why: The difference of the two sides decreases with `ep`, and `ep` is smaller than `om / k`. -/
theorem four (v0 : 0 < v) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (s0 : 0 < s) (hS : S = s * t) (hk : k = S + c) (hom : g * om + v = g * al)
    (al0 : 0 < al) (al1 : al ≤ 1) (hGS : G < S * om) (hep : k * ep < om) : v * k * (1 + S * ep) + c * G * ep < s * al * G * (1 - G * ep) := by
  have e := ends v0 t0 c0 hc hg hG s0 hS hk hom al1 hGS
  have G0 : 0 < G := by linarith
  have S0 : 0 < S := hS ▸ mul_pos s0 t0
  have k0 : 0 < k := by linarith
  have h := mul_pos (sub_pos.2 hep) (show 0 < s * al * (G * G) + v * k * S + c * G by positivity)
  refine lt_of_mul_lt_mul_left (a := k) ?_ k0.le
  linarith

/-- The inequality that the first case needs. For example, the numbers of `ends` with `ep = 1 / 10`, `th = 1 / 8`, `h = 1 / 4`.

Why: It is linear in `h`. For `h = 0` it says that a number `E` is positive, and this follows from the other end, `h = v / g`. -/
theorem three (v0 : 0 < v) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (s0 : 0 < s) (hS : S = s * t) (hk : k = S + c) (hom : g * om + v = g * al)
    (al0 : 0 < al) (al1 : al ≤ 1) (hGS : G < S * om) (hep : k * ep < om) (ep0 : 0 < ep) (hth : s * th = 1) (h0 : 0 ≤ h) (h1 : g * h < v) :
    h * (1 + S * ep) * (t + c * th) < (al * (1 - G * ep) - c * th * ep) * (t + c * h) := by
  have f := four v0 t0 c0 hc hg hG s0 hS hk hom al0 al1 hGS hep
  have g0 : 0 < g := by linarith
  have G0 : 0 < G := by linarith
  have S0 : 0 < S := hS ▸ mul_pos s0 t0
  have th0 : 0 < th := pos_of_mul_pos_right (hth ▸ one_pos) s0.le
  obtain ⟨E, hE⟩ : ∃ E, E = al * (1 - G * ep) - c * th * ep := ⟨_, rfl⟩
  rw [← hE]
  have k1 : s * (t + c * th) = k := by rw [hk, hS]; linear_combination c * hth
  have sE : s * E = s * al * (1 - G * ep) - c * ep := by rw [hE]; linear_combination (-(c * ep)) * hth
  have m1 : v * (1 + S * ep) * (s * (t + c * th)) < G * (s * E) := by rw [k1, sE]; linarith
  have m2 : v * ((1 + S * ep) * (t + c * th)) < G * E := lt_of_mul_lt_mul_left (a := s) (by linarith) s0.le
  have E0 : 0 < E := pos_of_mul_pos_right (a := G) (lt_trans (by positivity) m2) G0.le
  -- the ends are `h = 0` and `g h = v`
  refine lt_of_mul_lt_mul_left (a := v) ?_ v0.le
  have a1 := mul_pos (sub_pos.2 h1) (mul_pos E0 t0)
  have a2 := mul_nonneg h0 (sub_pos.2 m2).le
  have eG : G = g * t + c * v := by rw [hG, hg]; linear_combination (-v) * hc
  rw [eG] at a2
  linarith

/-- **The case `d₁ < 1`.** The five inequalities `ri`, …, `r4` for the products contradict each other.

Why: The first four give `(t + c * th) * P ≥ E * Q` with `Q = t * Y + c * P`, and the last two give `(t + c * h) * P ≤ h * (1 + S * ep) * Q`. By `three` this is impossible. -/
theorem first_case {A P Y p N : ℝ} (v0 : 0 < v) (t0 : 0 < t) (c0 : 0 < c) (hc : c + t = 1) (hg : g = 1 + v) (hG : G = v + t) (s0 : 0 < s) (hS : S = s * t) (hk : k = S + c) (hom : g * om + v = g * al)
    (al0 : 0 < al) (al1 : al ≤ 1) (hGS : G < S * om) (hep : k * ep < om) (ep0 : 0 < ep) (hth : s * th = 1) (h0 : 0 ≤ h) (h1 : g * h < v) (P0 : 0 < P) (Y0 : 0 < Y)
    (ri : A ≤ p) (re : p ≤ th * N) (rd : 0 ≤ G * al * N + g * A + (t - g * al) * P - al * t * Y - G * p) (rc : N ≤ (1 + c * ep) * P + t * ep * Y) (r4 : P ≤ h * Y + s * h * (N - P)) : False := by
  have G0 : 0 < G := by linarith
  have th0 : 0 < th := pos_of_mul_pos_right (hth ▸ one_pos) s0.le
  have r3 := three v0 t0 c0 hc hg hG s0 hS hk hom al0 al1 hGS hep ep0 hth h0 h1
  have Q0 : 0 < t * Y + c * P := by positivity
  have k1 := mul_nonneg (show 0 ≤ G * al + c * th by positivity) (sub_nonneg.2 rc)
  have k2 := mul_nonneg c0.le (sub_nonneg.2 re)
  have k3 := mul_nonneg (show 0 ≤ g by linarith) (sub_nonneg.2 ri)
  have one : (al * (1 - G * ep) - c * th * ep) * (t * Y + c * P) ≤ (t + c * th) * P := by
    have eg : g = G + c := by rw [hg, hG]; linarith
    rw [eg] at k3 rd
    have := add_nonneg (add_nonneg (add_nonneg rd k1) k2) k3
    linarith
  have two : (t + c * h) * P ≤ h * (1 + S * ep) * (t * Y + c * P) := by
    have k4 := mul_nonneg (mul_nonneg s0.le h0) (sub_nonneg.2 rc)
    have := mul_nonneg t0.le (add_nonneg (sub_nonneg.2 r4) k4)
    rw [hS]; linarith
  have a1 := mul_le_mul_of_nonneg_left one (show 0 ≤ t + c * h by positivity)
  have a2 := mul_le_mul_of_nonneg_left two (show 0 ≤ t + c * th by positivity)
  have a3 := mul_lt_mul_of_pos_right r3 Q0
  linarith

end

/-! ### The case `1 ≤ d₁` -/

/-- The inequalities between the numbers in the second case. -/
structure Vertices (t h dw al ta G dm : ℝ) : Prop where
  aa : 0 < 1 - al * (1 - ta) - G * dw
  t1 : t < 1
  v0 : (1 - al * (1 - ta) - G * dw) * h < al * ta - G * dw
  v1 : (1 - al * (1 - ta) - G * dw) * (h + t * dw) < al * ta - al * G * dw
  v2 : ∀ q, 0 < 1 - dm - dw → q * (1 - t * (1 - dm - dw)) = h + t * dw →
    (1 - al * (1 - ta) - G * dw - (1 - ta + G * (dm + dw)) - G * (1 - al) * (1 - dm - dw)) * q < al * ta - al * G * dw

section
variable {g ta G al om s h t dl dm dw : ℝ}

/-- The numbers in the second case. For example, `g = 11 / 10`, `ta = 1 / 2`, `al = 3 / 4`, `s = 8`, `h = 0`, `dl = 1`, `dm = 19 / 20`, `dw = 1 / 1000`.

Why: After multiplying by `s`, the first two inequalities say that some number is smaller than `S * al`. We know that `S * al` is larger than `1` and larger than `t * ta + G`, and an average of these two is enough. For the third one, `h ≤ t * dm` is enough. -/
theorem vertices (g1 : 1 < g) (a0 : 0 < ta) (a1 : ta < 1) (hG : G = g - 1 + ta) (b0 : 0 < al) (b1 : al ≤ 1) (s0 : 0 < s) (h0 : 0 ≤ h) (h1 : g * h < g - 1) (ht : t = s * h)
    (hom : g * om + (g - 1) = g * al) (l1 : 1 ≤ dl) (m0 : 0 < dm) (m1 : dm < 1) (w0 : 0 < dw) (H1 : G * dm < om * dl) (H2 : dl < s * ta * (1 - (1 - al) * dl)) (hj : 1 - (1 - al) * dl ≤ dm)
    (H5 : s * (s * ta + (1 - ta)) * dw < ta * (1 - t) * dl) : Vertices t h dw al ta G dm := by
  have g0 : 0 < g := by linarith
  have G0 : 0 < G := by linarith
  have S0 : 0 < s * ta := mul_pos s0 a0
  have k0 : 0 < s * ta + (1 - ta) := by linarith
  have l0 : 0 < dl := by linarith
  have t0 : 0 ≤ t := ht ▸ mul_nonneg s0.le h0
  have q0 : 0 < 1 - t := by
    have := lt_trans (show 0 < s * (s * ta + (1 - ta)) * dw by positivity) H5
    exact pos_of_mul_pos_right (a := ta) (pos_of_mul_pos_left this l0.le) a0.le
  have o0 : 0 < om := pos_of_mul_pos_left ((mul_pos G0 m0).trans H1) l0.le
  have l2 : dl < s * ta * dm := H2.trans_le (mul_le_mul_of_nonneg_left hj S0.le)
  have Sm : s * ta * dm < s * ta := by linarith [mul_pos S0 (sub_pos.2 m1)]
  have GS : G < s * ta * om := lt_of_mul_lt_mul_right (a := dm) (by linarith [mul_lt_mul_of_pos_left l2 o0]) m0.le
  -- `e = s dw`
  have e1 : s * dw < ta * (1 - t) := lt_of_mul_lt_mul_left (a := s * ta + (1 - ta)) (by
    have := mul_pos (mul_pos a0 q0) (show 0 < s * ta + (1 - ta) - dl by linarith)
    linarith) k0.le
  have o1 : om ≤ al := le_of_mul_le_mul_left (a := g) (by linarith) g0
  have Gk : G < (s * ta + (1 - ta)) * al := by linarith [mul_nonneg S0.le (sub_nonneg.2 o1), mul_pos (sub_pos.2 a1) b0]
  have kw : (s * ta + (1 - ta)) * dw < ta * ta * (1 - t) := lt_of_mul_lt_mul_left (a := s) (by
    have := mul_pos (mul_pos a0 q0) (show 0 < s * ta - dl by linarith)
    linarith) s0.le
  have Gw : G * dw < al * (ta * ta) * (1 - t) := lt_of_mul_lt_mul_left (a := s * ta + (1 - ta)) (by
    have := mul_lt_mul_of_pos_left kw G0
    have := mul_pos (mul_pos (mul_pos a0 a0) q0) (sub_pos.2 Gk)
    linarith) k0.le
  have x1 : 1 < s * ta * al := by
    have := mul_nonneg S0.le (sub_nonneg.2 l1)
    exact lt_of_mul_lt_mul_right (a := dl) (by linarith) l0.le
  have x2 : t * ta + G < s * ta * al := by
    refine lt_of_mul_lt_mul_left (a := g) ?_ g0.le
    have := mul_lt_mul_of_pos_left GS g0
    have := mul_pos S0 (sub_pos.2 h1)
    have e : s * ta * (g * om + (g - 1)) = s * ta * (g * al) := by rw [hom]
    rw [ht]; linarith
  have tm : h ≤ t * dm := by
    have : 1 < s * dm := by linarith [mul_pos (mul_pos s0 m0) (sub_pos.2 a1)]
    rw [ht]; linarith [mul_nonneg h0 (sub_pos.2 this).le]
  have tw : t * dw ≤ h * (ta * (1 - t)) := by
    have := mul_nonneg h0 (sub_pos.2 e1).le
    rw [ht] at *; linarith
  have aq : ta * (1 - t) ≤ 1 - t := by linarith [mul_pos q0 (sub_pos.2 a1)]
  have aq0 := mul_pos a0 q0
  have at1 : ta * (1 - t) ≤ 1 := by linarith
  have ba : al * ta ≤ 1 := by linarith [mul_nonneg b0.le (sub_pos.2 a1).le]
  have Gw' : G * dw < al * ta * (1 - t) := by linarith [mul_nonneg (mul_pos (mul_pos b0 a0) q0).le (sub_pos.2 a1).le]
  have aa0 : 0 < 1 - al * (1 - ta) - G * dw := by linarith [mul_nonneg (mul_pos b0 a0).le t0]
  have w1 := mul_pos G0 w0
  have cb := mul_pos b0 (sub_pos.2 a1)
  have ew := mul_pos s0 w0
  refine ⟨aa0, by linarith, ?_, ?_, fun q hm hq => ?_⟩
  · refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
    have k1 := mul_nonneg (sub_nonneg.2 at1) (sub_pos.2 x1).le
    have k2 := mul_pos aq0 (sub_pos.2 x2)
    have k3 := mul_nonneg q0.le (show 0 ≤ 1 - ta + t * (ta * ta) by have := mul_nonneg t0 (mul_pos a0 a0).le; linarith)
    have k4 := mul_nonneg cb.le t0
    have k5 := mul_pos G0 (sub_pos.2 e1)
    have k6 := mul_nonneg w1.le t0
    rw [ht] at *; linarith
  · refine lt_of_mul_lt_mul_left (a := s) ?_ s0.le
    have L0 : t * (1 + ta * (1 - t)) ≤ 1 := by
      have := mul_nonneg t0 (sub_nonneg.2 aq)
      linarith [mul_nonneg q0.le q0.le]
    have L1 : ta * (t * (1 + ta * (1 - t))) + G * (ta * (1 - t)) ≤ t * ta + G := by
      have u1 : 0 ≤ 1 - ta * (1 - t) * (1 + t) := by
        have := mul_nonneg (sub_pos.2 a1).le (show 0 ≤ 1 - t * t by linarith [mul_nonneg t0 q0.le])
        linarith [mul_nonneg t0 t0]
      have u2 := mul_nonneg a0.le u1
      have u3 := mul_nonneg (show 0 ≤ G - ta by linarith) (sub_nonneg.2 at1)
      linarith
    have k1 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 L0)
    have k2 := mul_nonneg b0.le (sub_nonneg.2 L1)
    have k3 := mul_nonneg (sub_nonneg.2 b1) (sub_pos.2 x1).le
    have k4 := mul_pos b0 (sub_pos.2 x2)
    have k5 := mul_pos (mul_pos b0 G0) (sub_pos.2 e1)
    have k6 := mul_nonneg (show 0 ≤ 1 - al * (1 - ta) by linarith) (mul_nonneg t0 (sub_pos.2 e1).le)
    have k7 := mul_nonneg w1.le (mul_nonneg t0 (show 0 ≤ 1 + s * dw by linarith))
    have e : s * ((1 - al * (1 - ta) - G * dw) * (h + t * dw)) = (1 - al * (1 - ta) - G * dw) * (t * (1 + s * dw)) := by rw [ht]; ring
    rw [e]; linarith
  · have D0 : 0 < 1 - dm := sub_pos.2 m1
    have tD : 0 < 1 - t * (1 - dm) := by linarith [mul_nonneg t0 m0.le]
    have tmu : 1 - t * (1 - dm) ≤ 1 - t * (1 - dm - dw) := by linarith [mul_nonneg t0 w0.le]
    have q1 : 0 ≤ q := nonneg_of_mul_nonneg_left (b := 1 - t * (1 - dm - dw)) (by rw [hq]; positivity) (by linarith)
    have K : (1 - al * (1 - ta) - G * dw - (1 - ta + G * (dm + dw)) - G * (1 - al) * (1 - dm - dw)) ≤ al * ta * (1 - dm) := by
      have u := mul_nonneg (show 0 ≤ G - ta by linarith) (show 0 ≤ 1 - al + al * dm + (1 + al) * dw by have := mul_pos b0 m0; have := mul_pos (show 0 < 1 + al by linarith) w0; linarith)
      have := mul_pos (mul_pos a0 w0) (show 0 < 1 + al by linarith)
      linarith
    have q2 : q * (1 - t * (1 - dm)) ≤ h * (1 + (1 - t)) := by
      have := mul_nonneg q1 (sub_nonneg.2 tmu)
      have := mul_nonneg h0 (sub_nonneg.2 aq)
      linarith
    have q3 : (1 - dm) * q ≤ t := by
      refine le_of_mul_le_mul_right (a := 1 - t * (1 - dm)) ?_ tD
      have u1 := mul_le_mul_of_nonneg_left q2 D0.le
      have u2 := mul_nonneg D0.le (mul_nonneg (sub_nonneg.2 tm) (show 0 ≤ 1 + (1 - t) by linarith))
      have u3 : (1 - dm) * (t + (2 - t) * dm) ≤ 1 := by linarith [mul_nonneg D0.le (mul_nonneg q0.le D0.le), mul_pos m0 m0]
      have u4 := mul_nonneg t0 (sub_nonneg.2 u3)
      linarith
    have u1 := mul_le_mul_of_nonneg_right K q1
    have u2 := mul_nonneg (mul_pos b0 a0).le (sub_nonneg.2 q3)
    have u3 := mul_lt_mul_of_pos_left Gw' b0
    have u4 := mul_nonneg (mul_pos (mul_pos b0 a0) q0).le (sub_nonneg.2 b1)
    linarith

/-- **The case `1 ≤ d₁`.** The inequalities for the products contradict each other.

Why: Let `n = N - P` and `B = P - A`. Two of them give `aa * P ≥ G * (1 - al) * n + r * Y + la * B` with positive numbers `aa`, `la`, and `r4` is an upper bound for `P`. So a linear function of `n` is not negative. If `n ≤ dw * Y`, then it is negative at the ends `n = 0` and `n = dw * Y`.
Otherwise `n` is at most `(1 - dm - dw) * B + dw * Y`, and the same argument works for `z = (n - dw * Y) / (1 - dm - dw)`. The three ends are the inequalities `v0`, `v1`, `v2` of `Vertices`. -/
theorem second_case {A P Y p N : ℝ} (V : Vertices t h dw al ta G dm) (hG : G = g - 1 + ta) (G0 : 0 < G) (a1 : ta < 1) (m0 : 0 < dm) (w0 : 0 < dw) (t0 : 0 ≤ t)
    (P0 : 0 < P) (Y0 : 0 < Y) (A0 : 0 ≤ A) (ri : A ≤ p) (pP : p ≤ P) (n0 : 0 < N - P)
    (rd : 0 ≤ G * al * N + g * A + (ta - g * al) * P - al * ta * Y - G * p) (rc : N ≤ p + (1 - dm - dw) * (P - A) + dw * (Y - P)) (r4 : P ≤ h * Y + t * (N - P)) : False := by
  obtain ⟨aa0, t1, v0, v1, v2⟩ := V
  obtain ⟨n, hn⟩ : ∃ n, n = N - P := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = P - A := ⟨_, rfl⟩
  obtain rfl : N = n + P := by linarith
  obtain rfl : A = P - B := by linarith
  have B0 : 0 ≤ B := by linarith
  have five : 0 ≤ (1 - al * (1 - ta) - G * dw) * P - G * (1 - al) * n - (al * ta - G * dw) * Y - (1 - ta + G * (dm + dw)) * B := by
    have := mul_nonneg G0.le (sub_nonneg.2 rc)
    have eg : g = G + 1 - ta := by linarith
    rw [eg] at rd
    linarith
  have la : 0 < 1 - ta + G * (dm + dw) := by have := mul_pos G0 (add_pos m0 w0); linarith
  have r4' : P ≤ h * Y + t * n := by linarith
  have up := mul_le_mul_of_nonneg_left r4' aa0.le
  have w1 := mul_pos w0 P0
  have six : n ≤ (1 - dm - dw) * B + dw * Y := by linarith
  have z0 : ((1 - al * (1 - ta) - G * dw) * h - (al * ta - G * dw)) * Y < 0 := mul_neg_of_neg_of_pos (by linarith) Y0
  have z1 : ((1 - al * (1 - ta) - G * dw) * (h + t * dw) - (al * ta - al * G * dw)) * Y < 0 := mul_neg_of_neg_of_pos (by linarith) Y0
  rcases le_or_gt n (dw * Y) with hc | hc
  · have := affine_neg (m := (1 - al * (1 - ta) - G * dw) * t - G * (1 - al)) (Z := dw * Y) z0 (by linarith) (by linarith : 0 ≤ n) hc
    linarith [mul_nonneg la.le B0]
  · have mu0 : 0 < 1 - dm - dw := by
      by_contra hneg
      linarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) B0]
    obtain ⟨z, hz⟩ : ∃ z, (1 - dm - dw) * z = n - dw * Y := ⟨_, mul_div_cancel₀ _ mu0.ne'⟩
    have z2 : 0 < z := pos_of_mul_pos_right (a := 1 - dm - dw) (by linarith) mu0.le
    have zB : z ≤ B := le_of_mul_le_mul_left (a := 1 - dm - dw) (by linarith) mu0
    have tm : 0 < 1 - t * (1 - dm - dw) := by linarith [mul_nonneg t0 (add_pos m0 w0).le]
    obtain ⟨q, hq⟩ : ∃ q, q * (1 - t * (1 - dm - dw)) = h + t * dw := ⟨_, div_mul_cancel₀ _ tm.ne'⟩
    have en : n = dw * Y + (1 - dm - dw) * z := by linarith
    have zq : z ≤ q * Y := by
      refine le_of_mul_le_mul_right (a := 1 - t * (1 - dm - dw)) ?_ tm
      have e : q * Y * (1 - t * (1 - dm - dw)) = (h + t * dw) * Y := by rw [← hq]; ring
      rw [e]; rw [en] at r4'; linarith
    have e2 := mul_neg_of_neg_of_pos (sub_neg.2 (v2 q mu0 hq)) Y0
    have := affine_neg (m := (1 - al * (1 - ta) - G * dw) * (t * (1 - dm - dw)) - G * (1 - al) * (1 - dm - dw) - (1 - ta + G * (dm + dw))) (Z := q * Y) z1 (by
      have e : (1 - al * (1 - ta) - G * dw) * Y * (q * (1 - t * (1 - dm - dw))) = (1 - al * (1 - ta) - G * dw) * Y * (h + t * dw) := by rw [hq]
      linarith) z2.le zq
    rw [en] at up five
    linarith [mul_nonneg la.le (sub_nonneg.2 zB)]

end

/-! ### The numbers of the caps -/

section
variable {g ta G al be om s f th i dl dm dw : ℝ}

/-- The two caps `5` and `6` are not similar. -/
theorem num_one (g0 : 0 < g) (hi : g * i = 1) (hG : G = g - 1 + ta) (hom : g * om + (g - 1) = g * al) (h : (1 - i) * (dl + g * dm) < al * dl - ta * dm) : G * dm < om * dl := by
  have k := mul_lt_mul_of_pos_left h g0
  have e : g * ((1 - i) * (dl + g * dm)) = (g - 1) * (dl + g * dm) := by linear_combination (-(dl + g * dm)) * hi
  refine lt_of_mul_lt_mul_left (a := g) ?_ g0.le
  rw [e] at k
  have e2 : g * (om * dl) = (g * al - (g - 1)) * dl := by rw [← hom]; ring
  rw [e2, hG]; linarith

/-- The two caps `6` and `4` are not similar. Here `i = 1 / f`. -/
theorem num_two (a0 : 0 < ta) (f0 : 0 < f) (hf : 1 < ta * f) (hi : f * i = 1) (hG : G = g - 1 + ta) (m0 : 0 < dm) (w0 : 0 < dw)
    (h : (1 - i) * (dm + f * dw) < g * dm - s * dw) : (s * ta + (1 - ta)) * dw < ta * (G * dm) := by
  have i1 : i < ta := lt_of_mul_lt_mul_left (a := f) (by linarith) f0.le
  have e : (1 - i) * (dm + f * dw) = (1 - i) * dm + (f - 1) * dw := by linear_combination (-dw) * hi
  rw [e] at h
  have k1 := mul_pos m0 (sub_pos.2 i1)
  have k2 := mul_pos (sub_pos.2 hf) w0
  have k3 : (s + f - 1) * dw < G * dm := by rw [hG]; linarith
  linarith [mul_lt_mul_of_pos_left k3 a0]

/-- The two caps `5` and `4` are not similar. -/
theorem num_three (s0 : 0 < s) (hth : s * th = 1) (h : (1 - th) * (dl + s * dw) < be * dl - f * dw) : s * (s + f - 1) * dw < (1 - s * (1 - be)) * dl := by
  have e : (1 - th) * (dl + s * dw) = (1 - th) * dl + (s - 1) * dw := by linear_combination (-dw) * hth
  rw [e] at h
  have k := mul_lt_mul_of_pos_left h s0
  have e2 : s * ((1 - th) * dl) = (s - 1) * dl := by linear_combination (-dl) * hth
  linarith

/-- In the first view, the face `036` is hidden. -/
theorem num_low {ep : ℝ} (a0 : 0 < ta) (a1 : ta < 1) (g1 : 1 < g) (hG : G = g - 1 + ta) (s0 : 0 < s) (hom : g * om + (g - 1) = g * al) (b1 : al ≤ 1) (o0 : 0 < om)
    (hGS : G < s * ta * om) (h : (s * ta + (1 - ta)) * ep < om) : G * ep < 1 := by
  have S0 := mul_pos s0 a0
  have G0 : 0 < G := by linarith
  have o1 : om ≤ 1 := by
    refine le_of_mul_le_mul_left (a := g) ?_ (by linarith)
    linarith [mul_nonneg (by linarith : 0 ≤ g) (sub_nonneg.2 b1)]
  refine lt_of_mul_lt_mul_left (a := s * ta + (1 - ta)) ?_ (by linarith)
  have k1 := mul_lt_mul_of_pos_left h G0
  have k2 := mul_lt_mul_of_pos_right hGS o0
  have k3 := mul_nonneg S0.le (mul_nonneg (by linarith : 0 ≤ 1 + om) (sub_nonneg.2 o1))
  linarith

end

/-! ### Two views -/

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {e f g u : ℝ³}

/-- The view with the coordinates `1 - p - q`, `q`, `p`. -/
noncomputable def viewAt (x : Fin 7 → ℝ³) (p q : ℝ) : ℝ³ := (1 - p - q) • (x 1 - x 0) + q • (x 2 - x 0) + p • (x 3 - x 0)

theorem inner_viewAt (m : ℝ³) (p q : ℝ) : ⟪m, viewAt x p q⟫ = (1 - p - q) * ⟪m, x 1 - x 0⟫ + q * ⟪m, x 2 - x 0⟫ + p * ⟪m, x 3 - x 0⟫ := by
  simp only [viewAt, inner_add_right, real_inner_smul_right]

theorem sub_viewAt (k l : Fin 7) (p q : ℝ) : ⟪x k - x l, viewAt x p q⟫ = (1 - p - q) * ⟪x k - x 0, x 1 - x 0⟫ + q * ⟪x k - x 0, x 2 - x 0⟫ + p * ⟪x k - x 0, x 3 - x 0⟫ -
    ((1 - p - q) * ⟪x l - x 0, x 1 - x 0⟫ + q * ⟪x l - x 0, x 2 - x 0⟫ + p * ⟪x l - x 0, x 3 - x 0⟫) := by
  rw [show x k - x l = (x k - x 0) - (x l - x 0) by abel, inner_sub_left, inner_viewAt, inner_viewAt]

theorem viewAt_coords (F : Frame x d b e f g) (p q : ℝ) : ⟪e, viewAt x p q⟫ = 1 - p - q ∧ ⟪f, viewAt x p q⟫ = q ∧ ⟪g, viewAt x p q⟫ = p := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_viewAt, F.e1, F.e2, F.e3]; ring
  · rw [inner_viewAt, F.f1, F.f2, F.f3]; ring
  · rw [inner_viewAt, F.g1, F.g2, F.g3]; ring

/-- The outline `1 2 3 6`. The faces `123`, `136` are visible, and `124`, `235`, `036`, `016` are hidden. -/
theorem outline_1236 (hS : Solid x) (F : Frame x d b e f g) (h0 : 0 < ⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) (h1 : ⟪f, u⟫ < d 2 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫)) (h2 : d 3 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪g, u⟫)
    (h3 : d 1 * (⟪e, u⟫ + ⟪f, u⟫ + ⟪g, u⟫) < ⟪e, u⟫) (h4 : 0 < d 2 * ⟪e, u⟫ + b 2 1 * ⟪f, u⟫) (h5 : 0 < d 2 * ⟪g, u⟫ + b 2 3 * ⟪f, u⟫) : HasOutline x u ![1, 2, 3, 6] := by
  obtain ⟨s1, -, -, s4, s5, -, -, s8, s9, s10⟩ := F.signs
  obtain ⟨m1, n1⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K1, K10, k1⟩ := s1 _ n1
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have p1 : 0 < ⟪m1, u⟫ := by rw [k1]; linarith [mul_pos K10 h0]
  have p4 : ⟪m4, u⟫ < 0 := by rw [k4]; linarith [mul_pos K40 h4]
  have p5 : ⟪m5, u⟫ < 0 := by rw [k5]; linarith [mul_pos K50 h5]
  have p8 : ⟪m8, u⟫ < 0 := by rw [k8]; linarith [mul_pos K80 (sub_pos.2 h3)]
  have p9 : 0 < ⟪m9, u⟫ := by rw [k9]; linarith [mul_pos K90 (sub_pos.2 h1)]
  have p10 : ⟪m10, u⟫ < 0 := by rw [k10]; linarith [mul_pos K100 (sub_pos.2 h2)]
  refine ⟨by rintro rfl; simp at p1, fun l => ?_⟩
  fin_cases l
  exacts [side n1 n10 p1 p10 1 2, side n1 n8 p1 p8 2 3, side n9 n4 p9 p4 3 6, side n9 n5 p9 p5 6 1]

/-- **The first view.** The outline is `1 2 3 6`, and the segment `13` is in front, so `3` is not lower than `2`. The faces `016` and `124` may be parallel to the view.

For example, for `p = d 3` and `q = -(d 2 * d 3) / b 2 3` both are parallel to it.

Why: Tilt the view a little toward `3`, so that these two faces are hidden. -/
theorem row_13 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {p q : ℝ} (h1 : q < d 2) (h2 : d 3 ≤ p) (h3 : d 1 < 1 - p - q)
    (h4 : 0 < d 2 * (1 - p - q) + b 2 1 * q) (h5 : 0 ≤ d 2 * p + b 2 3 * q) : 0 ≤ ⟪x 3 - x 2, viewAt x p q⟫ := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have c : Continuous fun ε : ℝ => ⟪x 3 - x 2, viewAt x (p + ε) q⟫ := by unfold viewAt; fun_prop
  have := lim0 c (by
    filter_upwards [pos, ev0 (f := fun ε => 1 - (p + ε) - q - d 1) (by fun_prop) (by simp only [add_zero]; linarith),
      ev0 (f := fun ε => d 2 * (1 - (p + ε) - q) + b 2 1 * q) (by fun_prop) (by simpa using h4)] with ε e0 a3 a4
    obtain ⟨k1, k2, k3⟩ := viewAt_coords F (p + ε) q
    have hs : 1 - (p + ε) - q + q + (p + ε) = 1 := by ring
    have a5 := mul_pos F.T.cj.d0 e0
    have O : HasOutline x (viewAt x (p + ε) q) ![1, 2, 3, 6] := by
      apply outline_1236 hS F <;> simp only [k1, k2, k3, hs] <;> linarith
    have uu := inner_viewAt (x := x) (viewAt x (p + ε) q) (p + ε) q
    have pu := real_inner_self_pos.2 O.1
    have cap := F.T.cj.inner (viewAt x (p + ε) q)
    rw [real_inner_comm]
    refine (front hS.injective hN (by decide) O (A := b 2 1 + (1 - (p + ε) - q)) (B := b 2 3 + (p + ε)) (C := d 2 - q) (E := D d b 2 1 3) (by linarith [F.T.cj.b0, F.T.ci.d0]) (by linarith [F.T.cj.b1, F.T.ck.d0])
      (by linarith) F.T.cj.D0 (by simp only [D]; ring) (by linarith)).1.1)
  simpa using this

/-- **The second view.** The outline is `3 1 2 5`, and the segment `23` is in front, so `3` is not lower than `1`. The faces `136` and `124` may be parallel to the view.

For example, for `p = d 3` and `q = d 2` both are parallel to it.

Why: Tilt the view a little toward `2` and `3`, so that these two faces are hidden. -/
theorem row_23 (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) {p q : ℝ} (h1 : 1 - p - q < d 1) (h2 : d 3 ≤ p) (h3 : d 2 ≤ q)
    (h4 : 0 < d 1 * q + b 1 2 * (1 - p - q)) (h5 : 0 < d 1 * p + b 1 3 * (1 - p - q)) : 0 ≤ ⟪x 3 - x 1, viewAt x p q⟫ := by
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have c : Continuous fun ε : ℝ => ⟪x 3 - x 1, viewAt x (p + ε) (q + ε)⟫ := by unfold viewAt; fun_prop
  have := lim0 c (by
    filter_upwards [pos, ev0 (f := fun ε => d 1 * (q + ε) + b 1 2 * (1 - (p + ε) - (q + ε))) (by fun_prop) (by simpa using h4),
      ev0 (f := fun ε => d 1 * (p + ε) + b 1 3 * (1 - (p + ε) - (q + ε))) (by fun_prop) (by simpa using h5)] with ε e0 a4 a5
    obtain ⟨k1, k2, k3⟩ := viewAt_coords F (p + ε) (q + ε)
    have hs : 1 - (p + ε) - (q + ε) + (q + ε) + (p + ε) = 1 := by ring
    rw [real_inner_comm]
    refine (heights_3125 hS F hN ?_ ?_ ?_ ?_ ?_ ?_).1.2 <;> simp only [k1, k2, k3, hs] <;> linarith)
  simpa using this

/-! ### The products -/

/-- The square of a difference. -/
theorem self_sub (a c : ℝ³) : ⟪a - c, a - c⟫ = ⟪a, a⟫ - 2 * ⟪c, a⟫ + ⟪c, c⟫ := by rw [real_inner_sub_sub_self, real_inner_comm c a]

/-- The products of the edges at the hub: `ll = ⟪x 1 - x 0, x 1 - x 0⟫`, `lm = ⟪x 1 - x 0, x 2 - x 0⟫`, and so on, for `l`, `m`, `w = x 1 - x 0`, `x 2 - x 0`, `x 3 - x 0`. -/
structure Products (al be g ta s f ll lm lw mm mw ww : ℝ) : Prop where
  A0 : 0 ≤ ll - 2 * lm + mm
  Y0 : 0 < ww - 2 * mw + mm
  V0 : 0 < ww - mw
  a0 : 0 < lw - (1 - be) * ww - be * mw
  lt : lw - (1 - be) * ww - be * mw < lw - (1 - be) * ww - be * mw - (lm - (1 - be) * mw - be * mm)
  ri : ll ≤ lm
  rd : 0 ≤ -(lm - (1 - al) * mm - al * mw) + g * (ll - (1 - al) * lm - al * lw) + ta * (lw - (1 - al) * mw - al * ww)
  re : ∀ th, s * th = 1 → 0 ≤ lm - (1 - th) * mm - th * mw
  rw : 0 ≤ -(lw - (1 - be) * ww - be * mw) + s * (ll - (1 - be) * lw - be * lm) + f * (lm - (1 - be) * mw - be * mm)

/-- The last inequality: `P ≤ h Y + s h (N - P)`. -/
theorem Products.four {al be g ta s f ll lm lw mm mw ww : ℝ} (R : Products al be g ta s f ll lm lw mm mw ww) (s0 : 0 < s) (f1 : 1 < f) :
    lw - lm - mw + mm ≤ (1 - be) * (ww - 2 * mw + mm) + s * (1 - be) * (lm - lw) := by
  have k1 := R.rw
  have k2 := mul_nonneg s0.le (sub_nonneg.2 R.ri)
  have k3 := mul_pos (sub_pos.2 f1) (sub_pos.2 R.lt)
  linarith

theorem products (hS : Solid x) (F : Frame x d b e f g) (hN : ¬ IsLocallyRupert (univ.image x)) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 < d 2) (h13 : b 1 3 ≤ d 1) (h3 : d 3 < 1) (hj : 1 + b 1 3 - d 1 ≤ d 2)
    (hd : d 1 + d 3 < 1 + b 1 2) {be al g' ta s f' : ℝ} (hbe : d 1 * be = b 1 2) (hal : d 1 * al = b 1 3) (hg : d 2 * g' = b 2 1) (hta : d 2 * ta = b 2 3) (hs : d 3 * s = b 3 1) (hf : d 3 * f' = b 3 2) :
    Products al be g' ta s f' ⟪x 1 - x 0, x 1 - x 0⟫ ⟪x 1 - x 0, x 2 - x 0⟫ ⟪x 1 - x 0, x 3 - x 0⟫ ⟪x 2 - x 0, x 2 - x 0⟫ ⟪x 2 - x 0, x 3 - x 0⟫ ⟪x 3 - x 0, x 3 - x 0⟫ := by
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have h2 := lt_of_fold F h12
  have be0 : 0 < be := pos_of_mul_pos_right (hbe ▸ F.T.ci.b0) d1.le
  have be1 : be ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have al1 : al ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have h31 : d 3 < b 3 1 := one_lt_of_fold F.T.ik h13 F.T.ci.b1 F.T.ck.b0
  have P := prods hS F hN hbe h12 h23 h3.le (cap_angle_row hS F hN h12 h13 h3.le (Or.inl h3) hj)
  have n0 : 0 < D d b 1 2 3 - 1 := sub_pos.2 (by rw [D_symm]; exact one_lt_D F.T.rot hS.injective hN)
  have τ1 : b 2 3 / d 2 < 1 := (div_lt_one d2).2 h23
  have τ0 : 0 < b 2 3 / d 2 := div_pos F.T.cj.b1 d2
  have B : 0 < 1 - be * (1 - b 2 3 / d 2) := by linarith [mul_nonneg (sub_nonneg.2 be1) (sub_pos.2 τ1).le]
  have lt := P.lt d1 n0 τ1 B
  have a0 := P.a0
  have V0 := P.V0
  have T2 := F.T.rot.swap
  have g0 : 0 < b 1 2 * b 2 1 - d 1 * d 2 := sub_pos.2 F.T.ij
  obtain ⟨-, o4, -, -⟩ := interval F.T.rot hS.injective hN h2 (s := be) (le_of_mul_le_mul_left (a := d 1) (by
    have e : d 1 * (b 2 1 * be) = b 1 2 * b 2 1 := by rw [← hbe]; ring
    rw [e]; linarith) d1) be1 hbe.le
  obtain ⟨-, o6, -, -⟩ := interval T2 hS.injective hN h31 (s := al) (le_of_mul_le_mul_left (a := d 1) (by
    have e : d 1 * (b 3 1 * al) = b 1 3 * b 3 1 := by rw [← hal]; ring
    rw [e]; linarith [F.T.ik]) d1) al1 hal.le
  have o4' := mul_nonneg F.T.ck.D0.le o4
  have o6' := mul_nonneg F.T.cj.D0.le o6
  rw [real_inner_comm, F.T.ck.inner] at o4'
  rw [real_inner_comm, F.T.cj.inner] at o6'
  have c21 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c31 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c32 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have w : ∀ m β, ⟪turn x β, m⟫ = ⟪m, x 1 - x 0⟫ - (1 - β) * ⟪m, x 3 - x 0⟫ - β * ⟪m, x 2 - x 0⟫ := fun m β => by rw [real_inner_comm, inner_turn]
  have w' : ∀ m β, ⟪view x 2 1 3 (1 - β) β, m⟫ = ⟪m, x 1 - x 0⟫ - (1 - β) * ⟪m, x 2 - x 0⟫ - β * ⟪m, x 3 - x 0⟫ := fun m β => by rw [real_inner_comm, inner_view']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun th hth => ?_, ?_⟩
  · have := real_inner_self_nonneg (x := (x 2 - x 0) - (x 1 - x 0))
    rw [self_sub] at this
    linarith
  · have := real_inner_self_pos.2 (sub_ne_zero.2 (hS.injective.ne (show (3 : Fin 7) ≠ 2 by decide)))
    rw [show x 3 - x 2 = (x 3 - x 0) - (x 2 - x 0) by abel, self_sub] at this
    linarith
  · rw [diff] at V0; linarith
  · rw [inner_turn, c31, c32] at a0; linarith
  · rw [diff, w, w, inner_turn] at lt; linarith
  · by_contra hlt
    exact hN (isLocallyRupert_of_angle F.T hS.injective h12 (Or.inl hd) (not_le.1 hlt))
  · rw [w', w', w', c21, c31, c32, ← hg, ← hta] at o6'
    refine nonneg_of_mul_nonneg_right (a := d 2) ?_ d2
    linarith
  · have hth' : b 3 1 * th = d 3 := by rw [← hs, mul_assoc, hth, mul_one]
    have b31 := F.T.ck.b0
    obtain ⟨o5, -, -, -⟩ := interval T2 hS.injective hN h31 (s := th) hth'.ge (le_of_mul_le_mul_left (a := b 3 1) (by linarith) b31) (le_of_mul_le_mul_left (a := b 3 1) (by
      have e : b 3 1 * (d 1 * th) = d 1 * d 3 := by rw [← hth']; ring
      rw [e]; linarith [F.T.ik]) b31)
    rw [inner_view', c21] at o5; linarith
  · change 0 ≤ -(d 3) * ⟪turn x be, x 3 - x 0⟫ + b 3 1 * ⟪turn x be, x 1 - x 0⟫ + b 3 2 * ⟪turn x be, x 2 - x 0⟫ at o4'
    rw [w, w, w, c21, c31, c32, ← hs, ← hf] at o4'
    refine nonneg_of_mul_nonneg_right (a := d 3) ?_ d3
    linarith

/-! ### The theorem -/

/-- The theorem for one numbering. The rows of `products` hold in both cases, and `row_13` (if `d 1 < 1`) or `row_23` (if `1 ≤ d 1`) gives one more. -/
theorem isLocallyRupert_of_two (hS : Solid x) (F : Frame x d b e f g) (h12 : b 1 2 ≤ d 1) (h23 : b 2 3 ≤ d 2) (h' : d 1 < 1 ∧ d 2 < 1 ∨ d 1 < 1 ∧ d 3 < 1 ∨ d 2 < 1 ∧ d 3 < 1) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have d1 := F.T.ci.d0
  have d2 := F.T.cj.d0
  have d3 := F.T.ck.d0
  have ⟨h13, hj'⟩ := ranking hS F hN h12 h23
  have hj'' : 1 + b 1 3 - d 1 ≤ d 2 := by linarith
  have h21 := lt_of_fold F h12
  have h31 : d 3 < b 3 1 := one_lt_of_fold F.T.ik h13 F.T.ci.b1 F.T.ck.b0
  have h32 : d 3 < b 3 2 := one_lt_of_fold F.T.jk h23 F.T.cj.b1 F.T.ck.b1
  obtain ⟨be, hbe⟩ : ∃ z, d 1 * z = b 1 2 := ⟨_, mul_div_cancel₀ _ d1.ne'⟩
  obtain ⟨al, hal⟩ : ∃ z, d 1 * z = b 1 3 := ⟨_, mul_div_cancel₀ _ d1.ne'⟩
  obtain ⟨g', hg⟩ : ∃ z, d 2 * z = b 2 1 := ⟨_, mul_div_cancel₀ _ d2.ne'⟩
  obtain ⟨ta, hta⟩ : ∃ z, d 2 * z = b 2 3 := ⟨_, mul_div_cancel₀ _ d2.ne'⟩
  obtain ⟨s, hs⟩ : ∃ z, d 3 * z = b 3 1 := ⟨_, mul_div_cancel₀ _ d3.ne'⟩
  obtain ⟨f', hf⟩ : ∃ z, d 3 * z = b 3 2 := ⟨_, mul_div_cancel₀ _ d3.ne'⟩
  have be1 : be ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have al0 : 0 < al := pos_of_mul_pos_right (hal ▸ F.T.ci.b1) d1.le
  have al1 : al ≤ 1 := le_of_mul_le_mul_left (a := d 1) (by linarith) d1
  have g1 : 1 < g' := lt_of_mul_lt_mul_left (a := d 2) (by linarith) d2.le
  have g0 : 0 < g' := by linarith
  have ta0 : 0 < ta := pos_of_mul_pos_right (hta ▸ F.T.cj.b1) d2.le
  have s1 : 1 < s := lt_of_mul_lt_mul_left (a := d 3) (by linarith) d3.le
  have s0 : 0 < s := by linarith
  have f1 : 1 < f' := lt_of_mul_lt_mul_left (a := d 3) (by linarith) d3.le
  have f0 : 0 < f' := by linarith
  have h0 : 0 ≤ 1 - be := sub_nonneg.2 be1
  obtain ⟨th, hth⟩ : ∃ th, s * th = 1 := ⟨_, mul_inv_cancel₀ s0.ne'⟩
  have th31 : d 3 / b 3 1 = th := by rw [div_eq_iff F.T.ck.b0.ne', ← hs]; linear_combination (-(d 3)) * hth
  -- the first and the third row are not similar
  have R3 : d 2 < 1 → s * (s + f' - 1) * d 3 < (1 - s * (1 - be)) * d 1 := fun h => by
    have := not_le.1 fun g => hN (similar_132 hS F h13 h g)
    rw [th31, ← hbe, ← hf, ← hs] at this
    exact num_three s0 hth (by linarith)
  have h3 : d 3 < 1 := by
    by_contra hn
    have hn' := not_lt.1 hn
    obtain ⟨m1, m2⟩ : d 1 < 1 ∧ d 2 < 1 := by
      rcases h' with h | h | h
      · exact h
      · exact absurd h.2 hn
      · exact absurd h.2 hn
    have k1 := R3 m2
    have k2 := mul_nonneg (mul_nonneg s0.le h0) d1.le
    have k3 : 1 < s * (s + f' - 1) := one_lt_mul_of_lt_of_le s1 (by linarith)
    have k4 := mul_nonneg (by linarith : 0 ≤ s * (s + f' - 1)) (sub_nonneg.2 hn')
    linarith
  have hE := not_le.1 fun h => hN (isLocallyRupert_of_similar hS F h12 h3 h)
  have h23' : b 2 3 < d 2 := by
    rcases h23.eq_or_lt with e | h
    · have := mul_pos (sub_pos.2 ((div_lt_one F.T.cj.b0).2 h21)) (add_pos d1 F.T.cj.b0)
      exact absurd (FaceParallelToABaseEdge.isLocallyRupert_of_parallel F.T.rot.rot hS.injective e (Or.inr (by linarith))) hN
    · exact h
  have ta1 : ta < 1 := lt_of_mul_lt_mul_left (a := d 2) (by linarith) d2.le
  have hF := not_lt.1 fun h => hN (isLocallyRupert_of_unimodal' hS F h12 h23 h3.le (Or.inl h3) h)
  have R2 : d 1 < 1 → (1 - d 3 / b 3 2) * (d 2 + b 3 2) < b 2 1 - b 3 1 := fun h => not_le.1 fun g => hN (similar_231 hS F h23 h g)
  have S := exists_turn F h21
  have one : d 1 < 1 ∨ d 2 < 1 := by
    rcases h' with h | h | h
    exacts [.inl h.1, .inl h.1, .inr h.1]
  have hd := distance d3 F.T.ck.b0 h31 h32 F.T.jk h13 hj'' S.hs (by linarith [S.c0, S.hc]) hE hF
    (one.imp (fun h => ⟨h, R2 h⟩) fun h => ⟨h, not_le.1 fun g => hN (similar_132 hS F h13 h g)⟩)
  have R := products hS F hN h12 h23' h13 h3 hj'' hd hbe hal hg hta hs hf
  -- the folds
  have bg : 1 < be * g' := lt_of_mul_lt_mul_left (a := d 1 * d 2) (by
    have e : d 1 * d 2 * (be * g') = b 1 2 * b 2 1 := by rw [← hbe, ← hg]; ring
    rw [e, mul_one]; exact F.T.ij) (mul_pos d1 d2).le
  have tf : 1 < ta * f' := lt_of_mul_lt_mul_left (a := d 2 * d 3) (by
    have e : d 2 * d 3 * (ta * f') = b 2 3 * b 3 2 := by rw [← hta, ← hf]; ring
    rw [e, mul_one]; exact F.T.jk) (mul_pos d2 d3).le
  -- the numbers
  obtain ⟨om, hom⟩ : ∃ om, g' * om = g' * al - (g' - 1) := ⟨_, mul_div_cancel₀ _ g0.ne'⟩
  obtain ⟨G, hG⟩ : ∃ G, G = g' - 1 + ta := ⟨_, rfl⟩
  have hom' : g' * om + (g' - 1) = g' * al := by linarith
  have G0 : 0 < G := by linarith
  have H1 : G * d 2 < om * d 1 := by
    refine num_one (i := d 2 / b 2 1) g0 ?_ hG hom' ?_
    · rw [← hg]; field_simp
    · rw [← hal, ← hta, ← hg] at hE; rw [← hg]; linarith
  have o0 : 0 < om := pos_of_mul_pos_left ((mul_pos G0 d2).trans H1) d1.le
  have S0 := mul_pos s0 ta0
  have H2 : d 1 < s * ta * (1 - (1 - al) * d 1) := by
    have k1 : d 1 * f' ≤ (1 - (1 - al) * d 1) * s := by
      refine le_of_mul_le_mul_left (a := d 3) ?_ d3
      rw [← hf, ← hs, ← hal] at hF; linarith
    linarith [mul_le_mul_of_nonneg_left k1 ta0.le, mul_pos d1 (sub_pos.2 tf)]
  have hj3 : 1 - (1 - al) * d 1 ≤ d 2 := by rw [← hal] at hj''; linarith
  have H3 : G < s * ta * om := by
    have := H2.trans_le (mul_le_mul_of_nonneg_left hj3 S0.le)
    exact lt_of_mul_lt_mul_right (a := d 2) (by linarith [mul_lt_mul_of_pos_left this o0]) d2.le
  have r4 := R.four s0 f1
  have wr := R.a0
  have wy := mul_nonneg h0 R.V0.le
  have Cy := R.lt
  have hY := mul_nonneg h0 R.Y0.le
  have hgh : g' * (1 - be) < g' - 1 := by linarith
  have P0 : 0 < ⟪x 1 - x 0, x 3 - x 0⟫ - ⟪x 1 - x 0, x 2 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫ + ⟪x 2 - x 0, x 2 - x 0⟫ := by linarith
  have rd := R.rd
  have c21 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c31 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c32 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  rcases lt_or_ge (d 1) 1 with l1 | l1
  · obtain ⟨ep, hep⟩ : ∃ ep, ta * ep = d 3 := ⟨_, mul_div_cancel₀ _ ta0.ne'⟩
    have ep0 : 0 < ep := pos_of_mul_pos_right (hep ▸ d3) ta0.le
    have H4 : (s * ta + (1 - ta)) * ep < om := by
      have k := R2 l1
      obtain ⟨i, hi⟩ : ∃ i, f' * i = 1 := ⟨_, mul_inv_cancel₀ f0.ne'⟩
      have i32 : d 3 / b 3 2 = i := by rw [div_eq_iff F.T.ck.b1.ne', ← hf]; linear_combination (-(d 3)) * hi
      rw [i32, ← hg, ← hs, ← hf] at k
      have := num_two (g := g') (s := s) ta0 f0 tf hi hG d2 d3 (by linarith)
      rw [← hep] at this
      have k2 : (s * ta + (1 - ta)) * ep < G * d 2 := lt_of_mul_lt_mul_left (a := ta) (by linarith) ta0.le
      linarith [mul_pos o0 (sub_pos.2 l1)]
    have low := num_low ta0 ta1 g1 hG s0 hom' al1 o0 H3 H4
    have r := row_13 hS F hN (p := d 3) (q := -ep) (by linarith) le_rfl (by linarith [mul_pos (sub_pos.2 ta1) ep0]) (by
        have := mul_pos d2 (sub_pos.2 low)
        rw [hG] at this
        rw [← hg, ← hep]; linarith) (by rw [← hta, ← hep]; linarith)
    rw [sub_viewAt, c21, c31, c32, ← hep] at r
    exact first_case (c := 1 - ta) (v := g' - 1) (A := ⟪x 1 - x 0, x 1 - x 0⟫ - 2 * ⟪x 1 - x 0, x 2 - x 0⟫ + ⟪x 2 - x 0, x 2 - x 0⟫)
      (Y := ⟪x 3 - x 0, x 3 - x 0⟫ - 2 * ⟪x 2 - x 0, x 3 - x 0⟫ + ⟪x 2 - x 0, x 2 - x 0⟫) (p := ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 1 - x 0, x 2 - x 0⟫) (N := ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫)
      (by linarith) ta0 (by linarith) (by ring) (by ring) hG s0 rfl rfl hom' al0 al1 H3 H4 ep0 hth h0 hgh P0 R.Y0 (by linarith [R.ri]) (by linarith [R.re th hth])
      (by rw [hG]; linarith) (by linarith) (by linarith)
  · have m1 : d 2 < 1 := by
      rcases h' with h | h | h
      · exact h.2
      · exact absurd h.1 (not_lt.2 l1)
      · exact h.1
    have H5 : s * (s * ta + (1 - ta)) * d 3 < ta * (1 - s * (1 - be)) * d 1 := by
      have k1 := mul_lt_mul_of_pos_left (R3 m1) ta0
      have k2 := mul_pos (mul_pos s0 d3) (sub_pos.2 tf)
      linarith
    have V := vertices g1 ta0 ta1 hG al0 al1 s0 h0 hgh rfl hom' l1 d2 m1 d3 H1 H2 hj3 H5
    have be0 : 0 < be := pos_of_mul_pos_right (hbe ▸ F.T.ci.b0) d1.le
    have pos : ∀ z c, 0 < c → c ≤ 1 → 0 < z → 0 < z + (1 - d 3 - d 2) → 0 < z + c * (1 - d 3 - d 2) := fun z c c0 c1 z0 h => by
      rcases le_or_gt 0 (1 - d 3 - d 2) with g | g
      · linarith [mul_nonneg c0.le g]
      · linarith [mul_nonneg (sub_nonneg.2 c1) (neg_pos.2 g).le]
    have r := row_23 hS F hN (p := d 3) (q := d 2) (by linarith [F.T.ci.b1]) le_rfl le_rfl
      (by rw [← hbe]; linarith [mul_pos d1 (pos (d 2) be be0 be1 d2 (by linarith))]) (by rw [← hal]; linarith [mul_pos d1 (pos (d 3) al al0 al1 d3 (by linarith))])
    rw [sub_viewAt, c31, c32] at r
    have t0 : 0 ≤ s * (1 - be) := mul_nonneg s0.le h0
    exact second_case (A := ⟪x 1 - x 0, x 1 - x 0⟫ - 2 * ⟪x 1 - x 0, x 2 - x 0⟫ + ⟪x 2 - x 0, x 2 - x 0⟫)
      (Y := ⟪x 3 - x 0, x 3 - x 0⟫ - 2 * ⟪x 2 - x 0, x 3 - x 0⟫ + ⟪x 2 - x 0, x 2 - x 0⟫) (p := ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 1 - x 0, x 2 - x 0⟫) (N := ⟪x 2 - x 0, x 2 - x 0⟫ - ⟪x 2 - x 0, x 3 - x 0⟫)
      V hG G0 ta1 d2 d3 t0 P0 R.Y0 R.A0 (by linarith [R.ri]) (by linarith) (pos_of_mul_pos_right (a := s * (1 - be)) (by linarith) t0) (by rw [hG]; linarith) (by linarith) (by linarith)

/-! ### All numberings -/

theorem _root_.MinimalityExtra.tricappedWithTwoCloseOuterFacesIsLocallyRupert : TricappedWithTwoCloseOuterFacesIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h12 h23 h'
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  exact isLocallyRupert_of_two hS F h12 h23 h'

/-- Two of three statements are true, in another order. -/
theorem swap12 {P Q R : Prop} (h : P ∧ Q ∨ P ∧ R ∨ Q ∧ R) : Q ∧ P ∨ Q ∧ R ∨ P ∧ R := by
  rcases h with ⟨h, k⟩ | h | h
  exacts [.inl ⟨k, h⟩, .inr (.inr h), .inr (.inl h)]

theorem swap23 {P Q R : Prop} (h : P ∧ Q ∨ P ∧ R ∨ Q ∧ R) : P ∧ R ∨ P ∧ Q ∨ R ∧ Q := by
  rcases h with h | h | ⟨h, k⟩
  exacts [.inr (.inl h), .inl h, .inr (.inr ⟨k, h⟩)]

theorem _root_.MinimalityExtra.tricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert : TricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert := by
  intro x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS c1 c2 c3 h'
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T c1
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot.swap c2
  obtain ⟨rfl, rfl, rfl⟩ := numbers F.T.rot c3
  by_contra hN
  have two := @tricappedWithTwoCloseOuterFacesIsLocallyRupert
  -- for each pair of corners, one of the two caps is not too large
  have pair : ∀ {i j k p q r : Fin 7}, Tent x d b i j k p q r → b k j ≤ d k ∨ b j k ≤ d j := fun T => by
    by_contra h
    push Not at h
    exact hN (no_tie T hS.injective h.1 h.2)
  have o123 : ¬ (b 1 2 ≤ d 1 ∧ b 2 3 ≤ d 2) := fun h => hN (isLocallyRupert_of_two hS F h.1 h.2 h')
  have o213 : ¬ (b 2 1 ≤ d 2 ∧ b 1 3 ≤ d 1) := fun h => hN (by
    have T := F.T.rot.swap
    rw [← image_comp s12]
    exact two (x ∘ s12) (d 2) (b 2 1) (b 2 3) (d 1) (b 1 2) (b 1 3) (d 3) (b 3 2) (b 3 1) hS.s12 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h.1 h.2 (swap12 h'))
  have o132 : ¬ (b 1 3 ≤ d 1 ∧ b 3 2 ≤ d 3) := fun h => hN (by
    have T := F.T.rot.rot.swap
    rw [← image_comp s23]
    exact two (x ∘ s23) (d 1) (b 1 3) (b 1 2) (d 3) (b 3 1) (b 3 2) (d 2) (b 2 1) (b 2 3) hS.s23 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h.1 h.2 (swap23 h'))
  have o312 : ¬ (b 3 1 ≤ d 3 ∧ b 1 2 ≤ d 1) := fun h => hN (by
    have T := F.T.rot
    rw [← image_comp s23, ← image_comp s12]
    exact two ((x ∘ s23) ∘ s12) (d 3) (b 3 1) (b 3 2) (d 1) (b 1 3) (b 1 2) (d 2) (b 2 3) (b 2 1) hS.s23.s12 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h.1 h.2 (swap12 (swap23 h')))
  have o231 : ¬ (b 2 3 ≤ d 2 ∧ b 3 1 ≤ d 3) := fun h => hN (by
    have T := F.T.rot.rot
    rw [← image_comp s12, ← image_comp s23]
    exact two ((x ∘ s12) ∘ s23) (d 2) (b 2 3) (b 2 1) (d 3) (b 3 2) (b 3 1) (d 1) (b 1 2) (b 1 3) hS.s12.s23 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h.1 h.2 (swap23 (swap12 h')))
  have o321 : ¬ (b 3 2 ≤ d 3 ∧ b 2 1 ≤ d 2) := fun h => hN (by
    have T := F.T.swap
    rw [← image_comp s13]
    exact two (x ∘ s13) (d 3) (b 3 2) (b 3 1) (d 2) (b 2 3) (b 2 1) (d 1) (b 1 3) (b 1 2) hS.s13 (cap_numbers T.ci :) (cap_numbers T.cj :) (cap_numbers T.ck :) h.1 h.2 (swap23 (swap12 (swap23 h'))))
  have p23 := pair F.T
  have p12 := pair F.T.rot
  have p13 := pair F.T.rot.rot
  rcases p12 with h21 | h12 <;> rcases p13 with h13 | h31
  · exact o213 ⟨h21, h13⟩
  · exact p23.elim (fun h => o321 ⟨h, h21⟩) fun h => o231 ⟨h, h31⟩
  · exact p23.elim (fun h => o132 ⟨h13, h⟩) fun h => o123 ⟨h12, h⟩
  · exact o312 ⟨h31, h12⟩

/-! ### Distances -/

section
variable {i j k p q r : Fin 7}

/-- If `y - p` is `s (z - p)`, up to a direction of `A`, then the distance of `y` from `A` is at most `s` times that of `z`. (This is `TricappedNoperts.infDist_le` with the factor.) -/
theorem infDist_le_mul {A : AffineSubspace ℝ ℝ³} {p y z : ℝ³} {s : ℝ} (hp : p ∈ A) (h : y - p - s • (z - p) ∈ A.direction) (s0 : 0 ≤ s) :
    Metric.infDist y A ≤ s * Metric.infDist z A := by
  obtain ⟨z₀, hz₀, e⟩ := (AffineSubspace.isClosed_of_finiteDimensional A).exists_infDist_eq_dist ⟨p, hp⟩ z
  have hy₀ : (y - p - s • (z - p) + s • (z₀ - p)) + p ∈ A :=
    AffineSubspace.vadd_mem_of_mem_direction (A.direction.add_mem h (A.direction.smul_mem s (AffineSubspace.vsub_mem_direction hz₀ hp))) hp
  refine (Metric.infDist_le_dist_of_mem hy₀).trans_eq ?_
  have : y - ((y - p - s • (z - p) + s • (z₀ - p)) + p) = s • (z - z₀) := by module
  rw [e, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg s0, dist_eq_norm]

/-- The corner `i` is not in the plane of the outer face across from it. -/
theorem corner_notMem (H : Tent x d b i j k p q r) : x i ∉ affineSpan ℝ {x j, x k, x p} := by
  obtain ⟨e, f, g, ⟨e1, e2, e3⟩, ⟨f1, f2, f3⟩, g1, g2, g3⟩ := H.dual
  have hp := H.ci.inner (d i • (e + f + g) - e)
  have v : ∀ m : ℝ³, ⟪d i • (e + f + g) - e, m⟫ = d i * (⟪e, m⟫ + ⟪f, m⟫ + ⟪g, m⟫) - ⟪e, m⟫ := fun m => by
    rw [inner_sub_left, real_inner_smul_left, inner_add_left, inner_add_left]
  have vj : ⟪d i • (e + f + g) - e, x j - x 0⟫ = d i := by rw [v, e2, f2, g2]; ring
  have vk : ⟪d i • (e + f + g) - e, x k - x 0⟫ = d i := by rw [v, e3, f3, g3]; ring
  have vi : ⟪d i • (e + f + g) - e, x i - x 0⟫ = d i - 1 := by rw [v, e1, f1, g1]; ring
  have vp : ⟪d i • (e + f + g) - e, x p - x 0⟫ = d i := mul_left_cancel₀ H.ci.D0.ne' (by rw [hp, vi, vj, vk]; simp only [D]; ring)
  generalize d i • (e + f + g) - e = m at *
  intro hi
  have hle : affineSpan ℝ {x j, x k, x p} ≤ (affineSpan ℝ {⟪m, x 0⟫ + d i}).comap (innerₛₗ ℝ m).toAffineMap := by
    refine affineSpan_le.2 ?_
    rintro y (rfl | rfl | rfl) <;> refine (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).2 ?_ <;> show ⟪m, _⟫ = _
    · rw [inner_sub_right] at vj; linarith
    · rw [inner_sub_right] at vk; linarith
    · rw [inner_sub_right] at vp; linarith
  have h : ⟪m, x i⟫ = ⟪m, x 0⟫ + d i := (AffineSubspace.mem_affineSpan_singleton ℝ ℝ).1 (hle hi)
  rw [inner_sub_right] at vi
  linarith

/-- The plane of the outer face across from `i` has the distances `d i : 1` from the hub and from `i`. -/
theorem infDist_outer (H : Tent x d b i j k p q r) :
    Metric.infDist (x 0) (affineSpan ℝ {x j, x k, x p}) = d i * Metric.infDist (x i) (affineSpan ℝ {x j, x k, x p}) := by
  have d0 := H.ci.d0
  have mj : x j ∈ affineSpan ℝ {x j, x k, x p} := mem_affineSpan ℝ (by simp)
  have mk : x k ∈ affineSpan ℝ {x j, x k, x p} := mem_affineSpan ℝ (by simp)
  have mp : x p ∈ affineSpan ℝ {x j, x k, x p} := mem_affineSpan ℝ (by simp)
  have h : x 0 - x j - d i • (x i - x j) ∈ (affineSpan ℝ {x j, x k, x p}).direction := by
    have e : x 0 - x j - d i • (x i - x j) = D d b i j k • (x p - x j) + (-b i k) • (x k - x j) := by
      have h1 : D d b i j k • (x p - x j) = D d b i j k • (x p - x 0) - D d b i j k • (x j - x 0) := by module
      rw [h1, H.ci.eq]
      simp only [D]; module
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction mp mj)) (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction mk mj))
  refine le_antisymm (infDist_le_mul mj h d0.le) ?_
  have h' := infDist_le_mul (y := x i) (z := x 0) (s := (d i)⁻¹) mj (by
    have e : x i - x j - (d i)⁻¹ • (x 0 - x j) = (-(d i)⁻¹) • (x 0 - x j - d i • (x i - x j)) := by
      have := inv_mul_cancel₀ d0.ne'
      rw [smul_sub (-(d i)⁻¹) (x 0 - x j), smul_smul, neg_mul, this]; module
    rw [e]; exact Submodule.smul_mem _ _ h) (inv_pos.2 d0).le
  rwa [inv_mul_eq_div, le_div_iff₀ d0, mul_comm] at h'

/-- The outer face across from `i` is closer to the hub than to `i` if and only if `d i < 1`. -/
theorem closer_iff (H : Tent x d b i j k p q r) :
    Metric.infDist (x 0) (affineSpan ℝ {x j, x k, x p}) < Metric.infDist (x i) (affineSpan ℝ {x j, x k, x p}) ↔ d i < 1 := by
  have mj : x j ∈ affineSpan ℝ {x j, x k, x p} := mem_affineSpan ℝ (by simp)
  have h0 := ((AffineSubspace.isClosed_of_finiteDimensional (affineSpan ℝ {x j, x k, x p})).notMem_iff_infDist_pos ⟨_, mj⟩).1 (corner_notMem H)
  rw [infDist_outer H]
  exact mul_lt_iff_lt_one_left h0

end

theorem _root_.MinimalityExtra.tricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert : TricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert := by
  intro x hS δ h
  replace hS : Solid x := hS
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  simp only [δ, closer_iff F.T, closer_iff F.T.rot.swap, closer_iff F.T.rot] at h
  exact tricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert x _ _ _ _ _ _ _ _ _ hS (cap_numbers F.T.ci) (cap_numbers F.T.cj) (cap_numbers F.T.ck) h

/-! ### Example -/

/-- An example for both theorems. The numbers are `d₁, b₁₂, b₁₃ = 1, 91/100, 4/5`, and `d₂, b₂₁, b₂₃ = 9/10, 1, 1/2`, and `d₃, b₃₁, b₃₂ = 1/20, 3/20, 1/10`. -/
noncomputable def ex : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1 / 8, 1 / 12, -1 / 24], !₂[-100 / 171, 91 / 171, 80 / 171], !₂[5 / 8, -9 / 16, 5 / 16]]

theorem ex_solid : Solid ex := by
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], ex j⟫ = ⟪!₂[a, c, e], ex i⟫) ∧ (j ∉ t → ⟪!₂[a, c, e], ex j⟫ < ⟪!₂[a, c, e], ex i⟫)) →
      ∃ m, IsOuterNormal ex t m := fun t a c e h => ⟨_, h⟩
  intro t ht
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-1) (-2) ?_
  on_goal 2 => refine key _ 0 (-5) (-9) ?_
  on_goal 3 => refine key _ (-1) 0 (-3) ?_
  on_goal 4 => refine key _ (-4) 0 (-5) ?_
  on_goal 5 => refine key _ (-91) (-100) 0 ?_
  on_goal 6 => refine key _ (-9) (-10) 0 ?_
  on_goal 7 => refine key _ 1 1 1 ?_
  on_goal 8 => refine key _ 1 1 (-19) ?_
  on_goal 9 => refine key _ 9 (-1) 9 ?_
  on_goal 10 => refine key _ 0 1 1 ?_
  all_goals
    intro i hi j
    fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [ex, inner3] <;> norm_num)

theorem ex_isLocallyRupert : IsLocallyRupert (univ.image ex) := by
  refine tricappedWithTwoCloseOuterFacesIsLocallyRupert ex 1 (91 / 100) (4 / 5) (9 / 10) 1 (1 / 2) (1 / 20) (3 / 20) (1 / 10) ex_solid ?_ ?_ ?_ (by norm_num) (by norm_num)
    (Or.inr (Or.inr (by norm_num)))
  all_goals ext l; fin_cases l <;> norm_num [ex]

/-- The same solid, with the other theorem. -/
theorem ex_isLocallyRupert' : IsLocallyRupert (univ.image ex) := by
  refine tricappedWithTwoCloseOuterFacesInAnyOrderIsLocallyRupert ex 1 (91 / 100) (4 / 5) (9 / 10) 1 (1 / 2) (1 / 20) (3 / 20) (1 / 10) ex_solid ?_ ?_ ?_
    (Or.inr (Or.inr (by norm_num)))
  all_goals ext l; fin_cases l <;> norm_num [ex]

/-- The same solid, with the distances. -/
theorem ex_isLocallyRupert'' : IsLocallyRupert (univ.image ex) := by
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame ex_solid
  have n2 : d 2 = 9 / 10 := (numbers F.T.rot.swap (d' := 9 / 10) (b' := 1) (c' := 1 / 2) (by ext l; fin_cases l <;> norm_num [ex])).1.symm
  have n3 : d 3 = 1 / 20 := (numbers F.T.rot (d' := 1 / 20) (b' := 3 / 20) (c' := 1 / 10) (by ext l; fin_cases l <;> norm_num [ex])).1.symm
  exact tricappedWithTwoOuterFacesCloserToTheHubIsLocallyRupert ex ex_solid (Or.inr (Or.inr ⟨(closer_iff F.T.rot.swap).2 (by rw [n2]; norm_num), (closer_iff F.T.rot).2 (by rw [n3]; norm_num)⟩))

end Minimality.TwoCloseOuterFaces
