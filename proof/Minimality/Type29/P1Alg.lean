module

public import MathlibSubset
public import Basic
public import Minimality.SVC
public import Minimality.TailClassALits
public import Minimality.TailK1aZ16Base
public import Minimality.TailK2Closed

/-!
# Type 29, piece P1 (`q = 0`): the algebraic contradiction of Astra A205 section 3c

Frame `X = x4 - x1`, `Y = x5 - x1`, `P = x3 - x4`; `V = g X + e Y` (`g = 1 + c - k`).  The rows
(13) `(A - X) D ≤ 0`, `(O - A) P ≥ 0`, `D Q ≥ 0`, (14) `a Z Y ≤ b Y Y`, (12) `(O - Z) Y ≤ 0`, `Y T ≤ 0`,
`Y P > 0`, `D Y < 0` are incompatible at `q = 0` when `g > 1` (A205 (15)-(21), without division).
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Minimality.H29.P1A205

/-- The scalar core of A205 section 3c, in the Gram entries of the frame `(X, Y, P)`. -/
theorem alg3c_core {a b h c e k xx xy xp yy yp pp : ℝ}
    (hq0 : a * (1 - k) = c * (1 - h)) (hh : 0 < h) (hhk : h < k) (hk1 : k < 1) (hha : h < a)
    (he : 0 ≤ e) (hck : k < c)
    (r13 : (-(1 - k) * (k * pp - (1 + c - k) * xp - e * yp) - (1 + c - k) * (k * xp - (1 + c - k) * xx - e * xy) -
        e * (k * yp - (1 + c - k) * xy - e * yy)) ≤ 0)
    (rOA : 0 ≤ (h - k) * pp + (h - a - k + c) * xp + (b + e) * yp)
    (rDQ : 0 ≤ -(1 - k) * (-(k * a - h * c) * xp + (k * b + h * e) * yp) -
      (1 + c - k) * (-(k * a - h * c) * xx + (k * b + h * e) * xy) - e * (-(k * a - h * c) * xy + (k * b + h * e) * yy))
    (r14 : a * (yp + xy) ≤ b * yy)
    (r12 : (h - 1) * yp + (h - a - 1) * xy + b * yy ≤ 0)
    (rYT : h * (1 + c - k) * yp - (a - h) * ((1 + c - k) * xy + e * yy) ≤ 0)
    (hYP : 0 < yp) (hDY : -(1 - k) * yp - (1 + c - k) * xy - e * yy < 0) (hYY : 0 < yy) : False := by
  have hg1 : 1 < 1 + c - k := by linarith
  have hn0 : 0 < 1 - k := by linarith
  have hkh : 0 < k - h := by linarith
  have ha0 : 0 < a := by linarith
  have hk0 : 0 < k := by linarith
  have h1h : 0 < 1 - h := by linarith
  have hK0 : 0 < k * a - h * c := by
    have : (1 - h) * (k * a - h * c) = a * (k - h) := by linear_combination h * hq0
    nlinarith [mul_pos ha0 hkh]
  -- the V-frame quantities (V = g X + e Y)
  set g := 1 + c - k with hg
  set n := 1 - k with hn
  set K := k * a - h * c with hK
  set H := k * b + h * e with hH
  set I' := g * g * xx + 2 * g * e * xy + e * e * yy with hI'
  set M' := g * xp + e * yp with hM'
  set x' := g * xy + e * yy with hx'
  set Sg := x' + n * yp with hSg
  set gB := g * b + e * (1 + a - h) with hgB
  have hx'pos : 0 < x' := by
    have : h * g * yp ≤ (a - h) * x' := by rw [hx']; linarith
    have : 0 < (a - h) * x' := lt_of_lt_of_le (mul_pos (mul_pos hh (by linarith)) hYP) this
    exact pos_of_mul_pos_right this (by linarith)
  have hSg0 : 0 < Sg := by rw [hSg, hx']; linarith
  -- D Q, (13), (O - A) P in the V-frame
  have eDQ : 0 ≤ K * (I' + n * M') - (g * H + K * e) * Sg := by
    have : g * (-(1 - k) * (-(k * a - h * c) * xp + (k * b + h * e) * yp) -
      (1 + c - k) * (-(k * a - h * c) * xx + (k * b + h * e) * xy) - e * (-(k * a - h * c) * xy + (k * b + h * e) * yy)) =
        K * (I' + n * M') - (g * H + K * e) * Sg := by
      rw [hI', hM', hSg, hx', hg, hn, hK, hH]; ring
    rw [← this]; exact mul_nonneg (by linarith) rDQ
  have e13 : I' + n * M' - k * (M' + n * pp) ≤ 0 := by
    have : I' + n * M' - k * (M' + n * pp) = (-(1 - k) * (k * pp - (1 + c - k) * xp - e * yp) - (1 + c - k) * (k * xp - (1 + c - k) * xx - e * xy) -
        e * (k * yp - (1 + c - k) * xy - e * yy)) := by
      rw [hI', hM', hg, hn]; ring
    linarith
  -- (O - A) P and q = 0 give g (k - h) (M' + n pp) ≤ n gB yp
  have eOA : g * (k - h) * (M' + n * pp) ≤ n * gB * yp := by
    have : n * gB * yp - g * (k - h) * (M' + n * pp) = n * g * ((h - k) * pp + (h - a - k + c) * xp + (b + e) * yp) := by
      rw [hM', hgB, hg, hn]; linear_combination ((1 + c - k) * xp + e * yp) * hq0
    have := mul_nonneg (mul_pos hn0 (by linarith : (0:ℝ) < g)).le rOA
    linarith
  -- (i)+(ii): g (k - h) (g H + K e) Sg ≤ K k n gB yp
  have hgk : 0 < g * (k - h) := mul_pos (by linarith) hkh
  have S1 : g * (k - h) * ((g * H + K * e) * Sg) ≤ K * k * (n * gB * yp) := by
    have a1 : g * (k - h) * ((g * H + K * e) * Sg) ≤ g * (k - h) * (K * (I' + n * M')) :=
      mul_le_mul_of_nonneg_left (by linarith) hgk.le
    have a2 : g * (k - h) * (K * (I' + n * M')) ≤ g * (k - h) * (K * (k * (M' + n * pp))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK0.le) hgk.le
    have a3 : g * (k - h) * (K * (k * (M' + n * pp))) ≤ K * k * (n * gB * yp) := by
      have := mul_le_mul_of_nonneg_left eOA (mul_pos hK0 hk0).le
      linarith
    linarith
  -- (12): gB yy ≤ (1 + a - h) Sg
  have e12 : gB * yy ≤ (1 + a - h) * Sg := by
    have : (1 + a - h) * Sg - gB * yy = -(g * ((h - 1) * yp + (h - a - 1) * xy + b * yy)) := by
      rw [hSg, hx', hgB, hg, hn]; linear_combination yp * hq0
    have := mul_nonneg (by linarith : (0:ℝ) ≤ g) (neg_nonneg.2 r12)
    linarith
  -- combine: g (k - h) (g H + K e) yy ≤ K k n (1 + a - h) yp
  have S2 : g * (k - h) * (g * H + K * e) * yy ≤ K * k * n * (1 + a - h) * yp := by
    have b1 := mul_le_mul_of_nonneg_right S1 hYY.le
    have hKkn : 0 ≤ K * k * n * yp := (mul_pos (mul_pos (mul_pos hK0 hk0) hn0) hYP).le
    have b2 := mul_le_mul_of_nonneg_left e12 hKkn
    have b3 : (g * (k - h) * (g * H + K * e) * yy) * Sg ≤ (K * k * n * (1 + a - h) * yp) * Sg := by
      have i1 : (g * (k - h) * (g * H + K * e) * yy) * Sg = g * (k - h) * ((g * H + K * e) * Sg) * yy := by ring
      have i2 : K * k * (n * gB * yp) * yy = K * k * n * yp * (gB * yy) := by ring
      have i3 : K * k * n * yp * ((1 + a - h) * Sg) = (K * k * n * (1 + a - h) * yp) * Sg := by ring
      linarith
    exact le_of_mul_le_mul_right b3 hSg0
  -- g H + K e ≥ k (g b + a e)
  have hHK : k * (g * b + a * e) ≤ g * H + K * e := by
    have : g * H + K * e - k * (g * b + a * e) = h * e * n := by rw [hg, hH, hK, hn]; ring
    have := mul_nonneg (mul_nonneg hh.le he) hn0.le
    linarith
  -- (14): a (g yp + x') ≤ (g b + a e) yy
  have e14 : a * (g * yp + x') ≤ (g * b + a * e) * yy := by
    have j := mul_le_mul_of_nonneg_left r14 (by linarith : (0:ℝ) ≤ g)
    have j1 : a * (g * yp + x') = g * (a * (yp + xy)) + a * e * yy := by rw [hx']; ring
    have j2 : (g * b + a * e) * yy = g * (b * yy) + a * e * yy := by ring
    linarith
  -- K n (1 + a - h) = a g (k - h) at q = 0
  have eK : K * n * (1 + a - h) = a * g * (k - h) := by
    rw [hK, hn, hg]; linear_combination (h * (1 + c - k) + (k * a - h * c)) * hq0
  have c1 : g * (k - h) * (k * (g * b + a * e)) * yy ≤ K * k * n * (1 + a - h) * yp :=
    le_trans (by
      have := mul_le_mul_of_nonneg_left hHK (mul_pos hgk hYY).le
      have j1 : g * (k - h) * yy * (k * (g * b + a * e)) = g * (k - h) * (k * (g * b + a * e)) * yy := by ring
      have j2 : g * (k - h) * yy * (g * H + K * e) = g * (k - h) * (g * H + K * e) * yy := by ring
      linarith) S2
  have c2 : k * (g * (k - h)) * (a * (g * yp + x')) ≤ k * (g * (k - h)) * (a * yp) := by
    have j0 := mul_le_mul_of_nonneg_left e14 (mul_pos hk0 hgk).le
    have e' : K * k * n * (1 + a - h) * yp = k * (g * (k - h)) * (a * yp) := by linear_combination (k * yp) * eK
    have j1 : k * (g * (k - h)) * ((g * b + a * e) * yy) = g * (k - h) * (k * (g * b + a * e)) * yy := by ring
    linarith
  have c3 : a * (g * yp + x') ≤ a * yp := le_of_mul_le_mul_left c2 (mul_pos hk0 hgk)
  have j1 := mul_pos ha0 hx'pos
  have j2 := mul_pos (mul_pos ha0 (by linarith : (0:ℝ) < g - 1)) hYP
  have j3 : a * (g * yp + x') = a * x' + a * (g - 1) * yp + a * yp := by ring
  linarith

end Minimality.H29.P1A205
