module

public import Mathlib

/-!
# Two sliding sides: the real inequalities

A solid close to the family of the Septopert with a right-angled tip has the vertices `e 0`, `e 1`, `e 2`, the tip and `A 0`, `A 1`, `A 2`. Compare it with its image under the exchange of the axes
0 and 1. Half of the difference of the points `A l` depends on four numbers `a`, `b`, `c`, `d` (`odd`).

* `sector_of_blocked`: If neither copy fits into the other one in two views with a quadrilateral as shadow, then `a`, `b`, `c` lie in the sector `Sector` (up to the sign).
* `exists_slideTest`: In the sector one of three slides passes the test `SlideTest`, for one of the two signs, unless `a = b = c = d = 0`.
* `exists_time`: The test gives a time `t` for the slide.
* `corner_i_upper` and so on: At this time the two moving corners are strictly inside the pentagon.
* `slopes`: For the solids near the family, the slopes of the three upper sides of the pentagon are bounded.
* `rows_k`, `rows_hidden`: All rows of the pentagon hold for the points `A k` and `e k` of the moved copy.
-/

@[expose] public section

namespace SlideCore

/-- Half of the difference of the points `A 0`, `A 1`, `A 2` (rows) of the mirror image and of the solid. -/
def odd (a b c d : ℝ) : Fin 3 → Fin 3 → ℝ := ![![-a, -b, -c], ![b, a, c], ![-d, d, 0]]

/-- The test for the slide with the order `i`, `j`, `k` of the axes. The screen has the coordinates `w i + 29/10 w k` and `w j + 6/5 w k`. The point `A i` moves by `(-U, -V)` and `A j` by `(W, Z)`. -/
def Test (U V W Z : ℝ) : Prop :=
  0 < U ∧ 0 < V ∧ W < 3 / 2 * (U + 9 / 10 * V) ∧ W + 6 / 5 * Z < 3 / 2 * (U + 9 / 10 * V) ∧ W - 2 * Z < 3 / 2 * (U + 9 / 10 * V)

def SlideTest (D : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  Test (-(D i i + 29 / 10 * D i k)) (-(D i j + 6 / 5 * D i k)) (D j i + 29 / 10 * D j k) (D j j + 6 / 5 * D j k)

/-- `b` and `c` have different signs, and `a` is between two bounds. -/
def Sector (a b c : ℝ) : Prop := 0 ≤ b ∧ c ≤ 0 ∧ 27 / 50 * b + 53 / 50 * c ≤ a ∧ a ≤ 53 / 50 * b + 27 / 50 * c

/-! ## The two quadrilaterals -/

/-- What we know if neither copy fits into the other: `a` is at least one of two combinations of `b`, `c`, and at most one of two others. The coefficients are in the interval from `m` to `M`. -/
def Blocked (m M a b c : ℝ) : Prop :=
  (∃ g h, m ≤ g ∧ g ≤ M ∧ m ≤ h ∧ h ≤ M ∧ g * b + h * c ≤ a) ∧ ∃ g h, m ≤ g ∧ g ≤ M ∧ m ≤ h ∧ h ≤ M ∧ a ≤ g * b + h * c

theorem sector_of_blocked {m M a b c : ℝ} (hm : 53 / 50 < m) (h1 : Blocked (27 / 50) (53 / 50) a b c) (h2 : Blocked m M a b c) :
    Sector a b c ∨ Sector (-a) (-b) (-c) := by
  obtain ⟨⟨g₁, h₁, g1, g2, g3, g4, g5⟩, g₂, h₂, k1, k2, k3, k4, k5⟩ := h1
  obtain ⟨⟨g₃, h₃, l1, -, l3, -, l5⟩, g₄, h₄, m1, -, m3, -, m5⟩ := h2
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · have hbc : b + c ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_right k2 hb, mul_le_mul_of_nonneg_right k4 hc, mul_le_mul_of_nonneg_right l1 hb, mul_le_mul_of_nonneg_right l3 hc]
    obtain rfl : b = 0 := by linarith
    obtain rfl : c = 0 := by linarith
    left; refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> linarith
  · left
    exact ⟨hb, hc, by nlinarith [mul_le_mul_of_nonneg_right g1 hb, mul_le_mul_of_nonpos_right g4 hc],
      by nlinarith [mul_le_mul_of_nonneg_right k2 hb, mul_le_mul_of_nonpos_right k3 hc]⟩
  · right
    exact ⟨by linarith, by linarith, by nlinarith [mul_le_mul_of_nonpos_right k1 hb, mul_le_mul_of_nonneg_right k4 hc],
      by nlinarith [mul_le_mul_of_nonpos_right g2 hb, mul_le_mul_of_nonneg_right g3 hc]⟩
  · have hbc : 0 ≤ b + c := by
      nlinarith [mul_le_mul_of_nonpos_right g2 hb, mul_le_mul_of_nonpos_right g4 hc, mul_le_mul_of_nonpos_right m1 hb, mul_le_mul_of_nonpos_right m3 hc]
    obtain rfl : b = 0 := by linarith
    obtain rfl : c = 0 := by linarith
    left; refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> linarith

/-! ## Three slides -/

/-- `C` is large: the order 0, 1, 2, with the copies exchanged. -/
theorem slide_012 {a b c d : ℝ} (h : Sector a b c) (hc : b < 6 / 5 * -c) : SlideTest (odd (-a) (-b) (-c) (-d)) 0 1 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [SlideTest, Test, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `C` and `d` are small: the order 0, 2, 1. -/
theorem slide_021 {a b c d : ℝ} (h : Sector a b c) (hc : 6 / 5 * -c ≤ b) (hb : 0 < b) (hd : |d| ≤ 5 / 4 * b) : SlideTest (odd a b c d) 0 2 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := abs_le.1 hd
  simp only [SlideTest, Test, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `C` is small and `d` is large: the order 2, 0, 1. -/
theorem slide_201 {a b c d : ℝ} (h : Sector a b c) (hc : 6 / 5 * -c ≤ b) (hd : 5 / 4 * b < -d) : SlideTest (odd a b c d) 2 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [SlideTest, Test, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The same with the copies exchanged. -/
theorem slide_201' {a b c d : ℝ} (h : Sector a b c) (hc : 6 / 5 * -c ≤ b) (hd : 5 / 4 * b < d) : SlideTest (odd (-a) (-b) (-c) (-d)) 2 0 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [SlideTest, Test, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem exists_slideTest_of_sector {a b c d : ℝ} (h : Sector a b c) (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (SlideTest (odd a b c d) i j k ∨ SlideTest (odd (-a) (-b) (-c) (-d)) i j k) := by
  rcases lt_or_ge b (6 / 5 * -c) with hc | hc
  · exact ⟨0, 1, 2, by decide, by decide, by decide, .inr (slide_012 h hc)⟩
  rcases lt_or_ge (5 / 4 * b) |d| with hd | hd
  · refine ⟨2, 0, 1, by decide, by decide, by decide, ?_⟩
    rcases lt_abs.1 hd with hd | hd
    · exact .inr (slide_201' h hc hd)
    · exact .inl (slide_201 h hc hd)
  · refine ⟨0, 2, 1, by decide, by decide, by decide, .inl (slide_021 h hc (h.1.lt_of_ne ?_) hd)⟩
    rintro rfl
    obtain ⟨-, h2, h3, h4⟩ := h
    have h5 : c = 0 := by linarith
    have h6 : d = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg d))
    exact h0 ⟨by subst h5; linarith, rfl, h5, h6⟩

/-- **One of the three slides passes the test.** -/
theorem exists_slideTest {m M a b c d : ℝ} (hm : 53 / 50 < m) (h1 : Blocked (27 / 50) (53 / 50) a b c) (h2 : Blocked m M a b c) (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (SlideTest (odd a b c d) i j k ∨ SlideTest (odd (-a) (-b) (-c) (-d)) i j k) := by
  rcases sector_of_blocked hm h1 h2 with h | h
  · exact exists_slideTest_of_sector h h0
  · obtain ⟨i, j, k, h3, h4, h5, h6⟩ := exists_slideTest_of_sector (d := -d) h (by simpa only [neg_eq_zero] using h0)
    exact ⟨i, j, k, h3, h4, h5, by simpa only [neg_neg] using h6.symm⟩

/-! ## The time of the slide -/

/-- `F` and `H` are the speeds of `A i` and `A j` on the screen, and `r` is the shear. The bound `T` is for the hidden corners. -/
theorem exists_time {U V W Z F H r T : ℝ} (h : Test U V W Z) (hF : 0 < F) (hFH : 3 / 2 * F ≤ (1 - 6 / 5 * r) * H)
    (hU : U < T * F) (h1 : W < T * ((1 - 6 / 5 * r) * H)) (h2 : W + 6 / 5 * Z < T * ((1 - 6 / 5 * r) * H)) (h3 : W - 2 * Z < T * ((1 - 6 / 5 * r) * H)) :
    ∃ t, 0 < t ∧ t < T ∧ U ≤ t * F ∧ t * F < U + 9 / 10 * V ∧ W < t * ((1 - 6 / 5 * r) * H) ∧ W + 6 / 5 * Z < t * ((1 - 6 / 5 * r) * H) ∧ W - 2 * Z < t * ((1 - 6 / 5 * r) * H) := by
  obtain ⟨u, v, w1, w2, w3⟩ := h
  set K := (1 - 6 / 5 * r) * H
  have hK : 0 < K := by linarith
  have key : ∀ X, X < 3 / 2 * (U + 9 / 10 * V) → X / K < (U + 9 / 10 * V) / F := by
    intro X hX
    rw [div_lt_div_iff₀ hK hF]
    nlinarith
  set L := max (U / F) (max (W / K) (max ((W + 6 / 5 * Z) / K) ((W - 2 * Z) / K)))
  have hL : L < min T ((U + 9 / 10 * V) / F) := by
    refine max_lt (lt_min ((div_lt_iff₀ hF).2 hU) (by gcongr; linarith)) (max_lt (lt_min ((div_lt_iff₀ hK).2 h1) (key _ w1))
      (max_lt (lt_min ((div_lt_iff₀ hK).2 h2) (key _ w2)) (lt_min ((div_lt_iff₀ hK).2 h3) (key _ w3))))
  obtain ⟨t, t1, t2⟩ := exists_between hL
  obtain ⟨t3, t4⟩ := lt_min_iff.1 t2
  simp only [L, max_lt_iff] at t1
  obtain ⟨s1, s2, s3, s4⟩ := t1
  exact ⟨t, (div_pos u hF).trans s1, t3, ((div_lt_iff₀ hF).1 s1).le, (lt_div_iff₀ hF).1 t4, (div_lt_iff₀ hK).1 s2, (div_lt_iff₀ hK).1 s3, (div_lt_iff₀ hK).1 s4⟩

/-! ## The two moving corners

The side from `A j` to `A i` has the direction `(-B, A)`, with `A`, `B > 0`. The quotient `B / A` is `λ`. -/

/-- `A i` moves inward from the side `A j`, `A i`. -/
theorem corner_i_upper {A B U V F r t : ℝ} (hA : 0 < A) (hB : 9 / 10 * A ≤ B) (hV : 0 < V) (hr : 0 ≤ r) (h1 : 0 ≤ t * F) (h2 : t * F < U + 9 / 10 * V) :
    A * (-U + t * F) + B * (-V - r * (t * F)) < 0 := by
  have hB0 : 0 ≤ B := by linarith
  nlinarith [mul_pos hA (sub_pos.2 h2), mul_le_mul_of_nonneg_right hB hV.le, mul_nonneg hB0 (mul_nonneg hr h1)]

/-- `A i` moves inward from the side `A i`, `B j`. The direction of this side is `(-Q, -S)` with `S ≥ 0`, `Q > 0`. -/
theorem corner_i_left {Q S U V F r t : ℝ} (hQ : 0 < Q) (hS : 0 ≤ S) (hV : 0 < V) (hr : 0 ≤ r) (h1 : 0 ≤ t * F) (h2 : U ≤ t * F) :
    Q * (-V - r * (t * F)) - S * (-U + t * F) < 0 := by
  nlinarith [mul_pos hQ hV, mul_nonneg hQ.le (mul_nonneg hr h1), mul_nonneg hS (sub_nonneg.2 h2)]

/-- `A j` moves inward from the side `A j`, `A i`. -/
theorem corner_j_upper {A B W Z H r t : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hB : B ≤ 6 / 5 * A) (hr : 0 ≤ r) (hH : 0 ≤ t * H)
    (h1 : W < t * ((1 - 6 / 5 * r) * H)) (h2 : W + 6 / 5 * Z < t * ((1 - 6 / 5 * r) * H)) :
    A * (W - t * H) + B * (Z + r * (t * H)) < 0 := by
  have e : t * ((1 - 6 / 5 * r) * H) = t * H - 6 / 5 * (r * (t * H)) := by ring
  rw [e] at h1 h2
  have h3 := mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hr hH)
  rcases le_total 0 Z with hZ | hZ
  · nlinarith [mul_pos hA (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hB) hZ]
  · nlinarith [mul_pos hA (sub_pos.2 h1), mul_nonneg hB0 (neg_nonneg.2 hZ)]

/-- `A j` moves inward from the side `B i`, `A j`. The direction of this side is `(E, G)` with `E ≤ 2 G`. -/
theorem corner_j_right {E G W Z H r t : ℝ} (hG : 0 < G) (hE0 : 0 ≤ E) (hE : E ≤ 2 * G) (hr : 0 ≤ r) (hH : 0 ≤ t * H)
    (h1 : W < t * ((1 - 6 / 5 * r) * H)) (h2 : W - 2 * Z < t * ((1 - 6 / 5 * r) * H)) :
    G * (W - t * H) - E * (Z + r * (t * H)) < 0 := by
  have e : t * ((1 - 6 / 5 * r) * H) = t * H - 6 / 5 * (r * (t * H)) := by ring
  rw [e] at h1 h2
  have h0 := mul_nonneg hr hH
  have h3 := mul_nonneg hE0 h0
  have h4 := mul_nonneg hG.le h0
  rcases le_total 0 Z with hZ | hZ
  · nlinarith [mul_pos hG (sub_pos.2 h1), mul_nonneg hE0 hZ]
  · nlinarith [mul_pos hG (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hE) (neg_nonneg.2 hZ)]

/-! ## Rows from slopes -/

theorem row_upper {A B p q : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hB : B ≤ 6 / 5 * A) (h1 : p < 0) (h2 : p + 6 / 5 * q < 0) : A * p + B * q < 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith [mul_pos hA (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 hB) hq]
  · nlinarith [mul_pos hA (neg_pos.2 h1), mul_nonneg hB0 (neg_nonneg.2 hq)]

theorem row_right {E G p q : ℝ} (hG : 0 < G) (hE0 : 0 ≤ E) (hE : E ≤ 2 * G) (h1 : p < 0) (h2 : p - 2 * q < 0) : G * p - E * q < 0 := by
  rcases le_total 0 q with hq | hq
  · nlinarith [mul_pos hG (neg_pos.2 h1), mul_nonneg hE0 hq]
  · nlinarith [mul_pos hG (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 hE) (neg_nonneg.2 hq)]

/-! ## The pentagon near the family

The coordinates of a point are in the order `i`, `j`, `k`. The picture of the solid is `(sx - t f, sy + r t f)`, and the picture of the copy is `(sx + t f, sy - r t f)`. -/

/-- A triangle that contains all members of the family that can be Noperts. -/
def Tri (z x : ℝ) : Prop := 1 / 2 ≤ x - z ∧ 2 * x + z ≤ 1868 / 1000 ∧ 237 / 100 ≤ 2 * x + 3 * z

noncomputable def sx (w : Fin 3 → ℝ) : ℝ := w 0 + 29 / 10 * w 2
noncomputable def sy (w : Fin 3 → ℝ) : ℝ := w 1 + 6 / 5 * w 2
noncomputable def sf (w : Fin 3 → ℝ) : ℝ := 6 / 5 - 29 / 10 * w 0 - 6 / 5 * w 1 + w 2

/-- The distance is at most `1 / 500` in each coordinate. -/
def Near (w : Fin 3 → ℝ) (a b c : ℝ) : Prop := |w 0 - a| ≤ 1 / 500 ∧ |w 1 - b| ≤ 1 / 500 ∧ |w 2 - c| ≤ 1 / 500

/-- Bounds for the point `A i`. -/
theorem bounds_i {z x : ℝ} (h : Tri z x) {w : Fin 3 → ℝ} (hw : Near w z x x) :
    77 / 400 < sf w ∧ sf w < 33 / 100 ∧ |sx w - (z + 29 / 10 * x)| ≤ 78 / 10000 ∧ |sy w - 11 / 5 * x| ≤ 44 / 10000 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  simp only [sx, sy, sf, abs_le]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Bounds for the point `A j`. -/
theorem bounds_j {z x : ℝ} (h : Tri z x) {w : Fin 3 → ℝ} (hw : Near w x z x) :
    58 / 100 < -sf w ∧ -sf w < 69 / 100 ∧ |sx w - 39 / 10 * x| ≤ 78 / 10000 ∧ |sy w - (z + 6 / 5 * x)| ≤ 44 / 10000 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  simp only [sx, sy, sf, abs_le]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Bounds for the point `A k`. -/
theorem bounds_k {z x : ℝ} (h : Tri z x) {w : Fin 3 → ℝ} (hw : Near w x x z) :
    8 / 5 < -sf w ∧ -sf w < 2 ∧ 149 / 100 < sx w ∧ sx w < 167 / 100 ∧ 107 / 100 < sy w ∧ sy w < 23 / 20 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  simp only [sx, sy, sf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four corners `A i`, `A j`, `e i`, `e j` of the pentagon: `(Xi, Yi)`, `(Xj, Yj)`, `(Xb, Yb)`, `(0, 1)`. The slopes of the three upper sides are bounded. -/
structure Slopes (Xi Yi Xj Yj Xb Yb : ℝ) : Prop where
  a : 0 < Yi - Yj
  b : 9 / 10 * (Yi - Yj) ≤ Xj - Xi
  b' : Xj - Xi ≤ 6 / 5 * (Yi - Yj)
  g : 0 < Yj - Yb
  e : 7 / 5 * (Yj - Yb) ≤ Xj - Xb
  e' : Xj - Xb ≤ 2 * (Yj - Yb)
  q : 0 < Xi
  s : 1 / 4 * Xi ≤ Yi - 1

theorem slopes {z x r t : ℝ} (h : Tri z x) (hr : 0 ≤ r) (hr1 : r ≤ 11 / 100) (ht : 0 ≤ t) (ht1 : t ≤ 41 / 1000) {u v : Fin 3 → ℝ} (hu : Near u z x x) (hv : Near v x z x) :
    Slopes (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 17 / 10 * t) (-(17 / 10 * (r * t))) := by
  obtain ⟨a1, a2, a3, a4⟩ := bounds_i h hu
  obtain ⟨b1, b2, b3, b4⟩ := bounds_j h hv
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at a3 a4 b3 b4
  -- the products
  have hm := mul_nonneg hr ht
  have hm1 : r * t ≤ 46 / 10000 := by nlinarith
  have p1 : 0 ≤ t * sf u := by nlinarith
  have p2 : t * sf u ≤ 33 / 100 * t := by nlinarith
  have p3 : 58 / 100 * t ≤ t * -sf v := by nlinarith
  have p4 : t * -sf v ≤ 69 / 100 * t := by nlinarith
  have q1 : 0 ≤ r * (t * sf u) := mul_nonneg hr p1
  have q2 : r * (t * sf u) ≤ 33 / 100 * (r * t) := by nlinarith
  have q3 : 0 ≤ r * (t * -sf v) := mul_nonneg hr (by linarith)
  have q4 : r * (t * -sf v) ≤ 69 / 100 * (r * t) := by nlinarith
  rw [mul_neg] at p3 p4 q3 q4
  rw [mul_neg] at q3 q4
  constructor <;> linarith

/-- The rows of the pentagon for a point `(X, Y)`: The three upper sides, and the two sides at the tip `(Xt, Yt)`. The lower side is on the line `Y + r X = r`. -/
structure Rows (Xi Yi Xj Yj Xb Yb Xt r X Y : ℝ) : Prop where
  upper : (Yi - Yj) * (X - Xj) + (Xj - Xi) * (Y - Yj) < 0
  right : (Yj - Yb) * (X - Xj) - (Xj - Xb) * (Y - Yj) < 0
  left : Xi * (Y - 1) - (Yi - 1) * X < 0
  lower : r < Y + r * X
  tip : Xt * (1 - Y - r * X) < (1 - r) * X

theorem Slopes.rows {Xi Yi Xj Yj Xb Yb Xt r X Y : ℝ} (S : Slopes Xi Yi Xj Yj Xb Yb) (hr : 0 ≤ r) (hr1 : r ≤ 11 / 100) (hT : |Xt| ≤ 1 / 5)
    (h1 : X < Xj) (h2 : X - Xj + 6 / 5 * (Y - Yj) < 0) (h3 : X - Xj - 2 * (Y - Yj) < 0) (h4 : Y - 1 < 1 / 4 * X) (h5 : 1 < Y) (h5' : Y < 2) :
    Rows Xi Yi Xj Yj Xb Yb Xt r X Y := by
  obtain ⟨a, b, b', g, e, e', q, s⟩ := S
  have hX : 0 ≤ X := by linarith
  have hrX := mul_nonneg hr hX
  refine ⟨row_upper a (by linarith) b' (by linarith) h2, row_right g (by linarith) e' (by linarith) h3, ?_, by nlinarith, ?_⟩
  · nlinarith [mul_pos q (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 s) hX]
  · rw [abs_le] at hT
    have h7 : 0 ≤ Y + r * X - 1 := by linarith
    have h8 : r * X ≤ 11 / 100 * X := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Xt + 1 / 5) h7]

/-- The third corner of the triangle satisfies all rows of the pentagon. -/
theorem rows_k {z x r t Xt : ℝ} (h : Tri z x) (hr : 0 ≤ r) (hr1 : r ≤ 11 / 100) (ht : 0 ≤ t) (ht1 : t ≤ 41 / 1000) (hT : |Xt| ≤ 1 / 5) {u v w : Fin 3 → ℝ}
    (hu : Near u z x x) (hv : Near v x z x) (hw : Near w x x z) :
    Rows (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 17 / 10 * t) (-(17 / 10 * (r * t))) Xt r (sx w + t * sf w) (sy w - r * (t * sf w)) := by
  have S := slopes h hr hr1 ht ht1 hu hv
  obtain ⟨b1, b2, b3, b4⟩ := bounds_j h hv
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bounds_k h hw
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at b3 b4
  have p3 : 0 ≤ t * -sf v := mul_nonneg ht (by linarith)
  have p4 : t * -sf v ≤ 41 / 1000 * (69 / 100) := by gcongr
  have q3 : 0 ≤ r * (t * -sf v) := mul_nonneg hr p3
  have q4 : r * (t * -sf v) ≤ 11 / 100 * (41 / 1000 * (69 / 100)) := by gcongr
  have k1 : 0 ≤ t * -sf w := mul_nonneg ht (by linarith)
  have k2 : t * -sf w ≤ 41 / 1000 * 2 := by gcongr
  have k3 : 0 ≤ r * (t * -sf w) := mul_nonneg hr k1
  have k4 : r * (t * -sf w) ≤ 11 / 100 * (41 / 1000 * 2) := by gcongr
  simp only [mul_neg] at p3 p4 q3 q4 k1 k2 k3 k4
  clear b1 b2 c1 c2 hu hv hw
  refine S.rows hr hr1 hT ?_ ?_ ?_ ?_ ?_ ?_ <;> clear S hT <;> linarith

/-- The vertex `e k` satisfies all rows of the pentagon. This is the tight one: The outline changes nearby. -/
theorem rows_hidden {z x r t Xt : ℝ} (h : Tri z x) (hr : 0 ≤ r) (hr1 : r ≤ 11 / 100) (ht : 0 ≤ t) (ht1 : t ≤ 41 / 1000) (hT : |Xt| ≤ 1 / 5) {u v : Fin 3 → ℝ}
    (hu : Near u z x x) (hv : Near v x z x) :
    Rows (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 17 / 10 * t) (-(17 / 10 * (r * t))) Xt r (29 / 10 + 11 / 5 * t) (6 / 5 - 11 / 5 * (r * t)) := by
  have S := slopes h hr hr1 ht ht1 hu hv
  obtain ⟨b1, b2, -, -⟩ := bounds_j h hv
  obtain ⟨v0, v1, v2⟩ := hv
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at v0 v1 v2
  have hm := mul_nonneg hr ht
  have hm1 : r * t ≤ 11 / 100 * (41 / 1000) := by gcongr
  have p3 := mul_le_mul_of_nonneg_left b1.le ht
  have q3 := mul_le_mul_of_nonneg_left b1.le hm
  have q4 := mul_le_mul_of_nonneg_left b2.le hm
  rw [mul_assoc r t (-sf v)] at q3 q4
  simp only [mul_neg] at p3 q3 q4
  have e1 : sx v = v 0 + 29 / 10 * v 2 := rfl
  have e2 : sy v = v 1 + 6 / 5 * v 2 := rfl
  clear b1 b2 hu
  refine S.rows hr hr1 hT ?_ ?_ ?_ ?_ ?_ ?_ <;> clear S hT <;> rw [← sub_pos] <;> try rw [e1]
  all_goals try rw [e2]
  all_goals linarith

/-- The hypotheses of `exists_time` hold with `T = 41 / 1000`. Here `u`, `v` are the points `A i`, `A j` of the solid, and `u'`, `v'` those of the copy. -/
theorem exists_time_near {z x r : ℝ} (h : Tri z x) (hr1 : r ≤ 11 / 100) {u v u' v' : Fin 3 → ℝ} (hu : Near u z x x) (hv : Near v x z x) (hu' : Near u' z x x)
    (hv' : Near v' x z x) (hT : Test ((sx u - sx u') / 2) ((sy u - sy u') / 2) ((sx v' - sx v) / 2) ((sy v' - sy v) / 2)) :
    ∃ t, 0 < t ∧ t < 41 / 1000 ∧ (sx u - sx u') / 2 ≤ t * ((sf u + sf u') / 2) ∧ t * ((sf u + sf u') / 2) < (sx u - sx u') / 2 + 9 / 10 * ((sy u - sy u') / 2) ∧
      (sx v' - sx v) / 2 < t * ((1 - 6 / 5 * r) * (-(sf v + sf v') / 2)) ∧
      (sx v' - sx v) / 2 + 6 / 5 * ((sy v' - sy v) / 2) < t * ((1 - 6 / 5 * r) * (-(sf v + sf v') / 2)) ∧
      (sx v' - sx v) / 2 - 2 * ((sy v' - sy v) / 2) < t * ((1 - 6 / 5 * r) * (-(sf v + sf v') / 2)) := by
  obtain ⟨a1, -, a3, -⟩ := bounds_i h hu
  obtain ⟨a1', -, a3', -⟩ := bounds_i h hu'
  obtain ⟨b1, -, b3, b4⟩ := bounds_j h hv
  obtain ⟨b1', -, b3', b4'⟩ := bounds_j h hv'
  rw [abs_le] at a3 a3' b3 b3' b4 b4'
  have hK : 217 / 250 * (-(sf v + sf v') / 2) ≤ (1 - 6 / 5 * r) * (-(sf v + sf v') / 2) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hFH : 3 / 2 * ((sf u + sf u') / 2) ≤ 217 / 250 * (-(sf v + sf v') / 2) := by
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨a, b, c⟩ := hu
    obtain ⟨a', b', c'⟩ := hu'
    obtain ⟨d, e, f⟩ := hv
    obtain ⟨d', e', f'⟩ := hv'
    rw [abs_le] at a b c a' b' c' d e f d' e' f'
    simp only [sf]
    linarith
  exact exists_time hT (by linarith) (hFH.trans hK) (by linarith) (by linarith) (by linarith) (by linarith)

end SlideCore
