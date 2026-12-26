module

public import Mathlib

/-!
# Two sliding sides: the real inequalities

A solid close to the family of the Septopert with a right-angled tip has the vertices `e 0`, `e 1`, `e 2`, the tip and `A 0`, `A 1`, `A 2`. Compare it with its image under the exchange of the axes
0 and 1. Half of the difference of the points `A l` depends on four numbers `a`, `b`, `c`, `d` (`odd`).

The nine coordinates of the points `A l` have errors up to `e = 3 / 500 * (1 - 16 τ)`, where `(τ, τ, τ)` is the tip and `0 ≤ τ ≤ 1 / 24`. So the errors can be larger if the tip is close to the origin.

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

/-- The test for the slide with the order `i`, `j`, `k` of the axes. The screen has the coordinates `w i + 137/50 w k` and `w j + 117/100 w k`. The point `A i` moves by `(-U, -V)` and `A j` by `(W, Z)`. -/
def Test (U V W Z : ℝ) : Prop :=
  0 < U ∧ 0 < V ∧ W + 32 / 25 * Z < 61 / 50 * (U + 17 / 20 * V) ∧ W - 7 / 4 * Z < 61 / 50 * (U + 17 / 20 * V)

/-- The slide needs little time. The last term is there because a large difference of the two points `A i` makes `A i` faster. The number `κ` is a parameter, and `e` is the bound for the errors. -/
def Quick (κ e U V W Z G : ℝ) : Prop :=
  U - 29 / 10 * V ≤ κ * e + 9 / 200 * G ∧ W + 32 / 25 * Z ≤ 131 / 25 * e ∧ W - 7 / 4 * Z ≤ 131 / 25 * e

def SlideTest (κ e : ℝ) (D : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  Test (-(D i i + 137 / 50 * D i k)) (-(D i j + 117 / 100 * D i k)) (D j i + 137 / 50 * D j k) (D j j + 117 / 100 * D j k) ∧
    Quick κ e (-(D i i + 137 / 50 * D i k)) (-(D i j + 117 / 100 * D i k)) (D j i + 137 / 50 * D j k) (D j j + 117 / 100 * D j k)
      (137 / 50 * |D i i| + 117 / 100 * |D i j| + |D i k|)

/-- `b` and `c` have different signs, neither is much larger than the other one, and `a` is between two bounds. -/
def Sector (m M a b c : ℝ) : Prop :=
  0 ≤ b ∧ c ≤ 0 ∧ 21 / 100 * -c ≤ b ∧ 21 / 100 * b ≤ -c ∧ m * b + M * c ≤ a ∧ a ≤ M * b + m * c

/-- The two cases for the first view with a quadrilateral as shadow: `z ≤ 27 / 100`, and `27 / 100 ≤ z`. -/
def Range (z m M κ : ℝ) : Prop :=
  z ≤ 27 / 100 ∧ m = 27 / 50 ∧ M = 53 / 50 ∧ κ = 277 / 100 ∨ 27 / 100 ≤ z ∧ m = 21 / 40 ∧ M = 33 / 40 ∧ κ = 2413 / 1000

/-! ## The two quadrilaterals -/

/-- What we know if neither copy fits into the other: `a` is at least one of two combinations of `b`, `c`, and at most one of two others. The coefficients are in the interval from `m` to `M`. -/
def Blocked (m M a b c : ℝ) : Prop :=
  (∃ g h, m ≤ g ∧ g ≤ M ∧ m ≤ h ∧ h ≤ M ∧ g * b + h * c ≤ a) ∧ ∃ g h, m ≤ g ∧ g ≤ M ∧ m ≤ h ∧ h ≤ M ∧ a ≤ g * b + h * c

/-- One view: `b` and `c` are zero or have different signs, or `a` has the sign of both. -/
theorem Blocked.bounds {m M a b c : ℝ} (h : Blocked m M a b c) (hb : 0 ≤ b) (hc : c ≤ 0) : m * b + M * c ≤ a ∧ a ≤ M * b + m * c := by
  obtain ⟨⟨g₁, h₁, g1, g2, g3, g4, g5⟩, g₂, h₂, k1, k2, k3, k4, k5⟩ := h
  exact ⟨by linarith only [g5, mul_le_mul_of_nonneg_right g1 hb, mul_le_mul_of_nonpos_right g4 hc],
    by linarith only [k5, mul_le_mul_of_nonneg_right k2 hb, mul_le_mul_of_nonpos_right k3 hc]⟩

theorem Blocked.bounds' {m M a b c : ℝ} (h : Blocked m M a b c) (hb : 0 ≤ b) (hc : 0 ≤ c) : m * (b + c) ≤ a ∧ a ≤ M * (b + c) := by
  obtain ⟨⟨g₁, h₁, g1, g2, g3, g4, g5⟩, g₂, h₂, k1, k2, k3, k4, k5⟩ := h
  exact ⟨by linarith only [g5, mul_le_mul_of_nonneg_right g1 hb, mul_le_mul_of_nonneg_right g3 hc],
    by linarith only [k5, mul_le_mul_of_nonneg_right k2 hb, mul_le_mul_of_nonneg_right k4 hc]⟩

theorem Blocked.neg {m M a b c : ℝ} (h : Blocked m M a b c) : Blocked m M (-a) (-b) (-c) := by
  obtain ⟨⟨g₁, h₁, g1, g2, g3, g4, g5⟩, g₂, h₂, k1, k2, k3, k4, k5⟩ := h
  exact ⟨⟨g₂, h₂, k1, k2, k3, k4, by linarith⟩, g₁, h₁, g1, g2, g3, g4, by linarith⟩

theorem Range.cases {z m M κ : ℝ} (h : Range z m M κ) : m = 27 / 50 ∧ M = 53 / 50 ∧ κ = 277 / 100 ∨ m = 21 / 40 ∧ M = 33 / 40 ∧ κ = 2413 / 1000 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  exacts [.inl h, .inr h]

theorem sector_of_nonneg {z m M κ a b c : ℝ} (hm : Range z m M κ) (h1 : Blocked m M a b c) (h2 : Blocked (1879 / 100) (8121 / 100) a b c) (hb : 0 ≤ b) : Sector m M a b c := by
  rcases le_total 0 c with hc | hc
  · obtain ⟨-, k1⟩ := h1.bounds' hb hc
    obtain ⟨k2, -⟩ := h2.bounds' hb hc
    have hbc : b + c ≤ 0 := by rcases hm.cases with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith only [k2, k1]
    obtain rfl : b = 0 := by linarith only [hb, hc, hbc]
    obtain rfl : c = 0 := by linarith only [hc, hbc]
    refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨k1, k2⟩ := h1.bounds hb hc
    obtain ⟨k3, k4⟩ := h2.bounds hb hc
    refine ⟨hb, hc, ?_, ?_, k1, k2⟩ <;> rcases hm.cases with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith

theorem sector_of_blocked {z m M κ a b c : ℝ} (hm : Range z m M κ) (h1 : Blocked m M a b c) (h2 : Blocked (1879 / 100) (8121 / 100) a b c) :
    Sector m M a b c ∨ Sector m M (-a) (-b) (-c) := by
  rcases le_total 0 b with hb | hb
  · exact .inl (sector_of_nonneg hm h1 h2 hb)
  · exact .inr (sector_of_nonneg hm h1.neg h2.neg (by linarith))

/-! ## Three slides -/

section Slides

variable {z m M κ e a b c d : ℝ}

/-- `C` is large: the order 0, 1, 2, with the copies exchanged. -/
theorem slide_012 (hm : Range z m M κ) (h : Sector m M a b c) (hc : b ≤ -c) (h0 : c < 0) (he : -c ≤ e) : SlideTest κ e (odd (-a) (-b) (-c) (-d)) 0 1 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [SlideTest, Test, Quick, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_neg, abs_of_nonneg h1, abs_of_nonpos h2]
  have := neg_abs_le a
  rcases hm.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- `C` and `d` are small: the order 0, 2, 1. -/
theorem slide_021 (hm : Range z m M κ) (h : Sector m M a b c) (hc : -c < b) (he : b ≤ e) (hd' : |d| ≤ e)
    (hd : 81 / 25 * |d| < 61 / 50 * (a + 137 / 50 * b + 17 / 20 * (117 / 100 * b + c))) : SlideTest κ e (odd a b c d) 0 2 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [SlideTest, Test, Quick, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_of_nonneg h1, abs_of_nonpos h2]
  have := le_abs_self a
  have := le_abs_self d
  have := neg_abs_le d
  rcases hm.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- `C` is small and `d` is large: the order 2, 0, 1. -/
theorem slide_201 (hm : Range z m M κ) (h : Sector m M a b c) (hc : -c ≤ b) (hd' : -d ≤ e) (h0 : d < 0)
    (hd : 61 / 50 * (a + 137 / 50 * b + 17 / 20 * (117 / 100 * b + c)) ≤ 81 / 25 * -d) : SlideTest κ e (odd a b c d) 2 0 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [SlideTest, Test, Quick, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_zero, abs_of_neg h0]
  rcases hm.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The same with the copies exchanged. -/
theorem slide_201' (hm : Range z m M κ) (h : Sector m M a b c) (hc : -c ≤ b) (hd' : d ≤ e) (h0 : 0 < d)
    (hd : 61 / 50 * (a + 137 / 50 * b + 17 / 20 * (117 / 100 * b + c)) ≤ 81 / 25 * d) : SlideTest κ e (odd (-a) (-b) (-c) (-d)) 2 0 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [SlideTest, Test, Quick, odd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_neg, abs_zero, abs_of_pos h0]
  rcases hm.cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

theorem exists_slideTest_of_sector (hm : Range z m M κ) (h : Sector m M a b c) (hb : |b| ≤ e) (hc : |c| ≤ e) (hd : |d| ≤ e) (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (SlideTest κ e (odd a b c d) i j k ∨ SlideTest κ e (odd (-a) (-b) (-c) (-d)) i j k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id h
  have hb' := (abs_le.1 hb).2
  have hc' := (abs_le.1 hc).1
  have hd' := abs_le.1 hd
  by_cases k : b ≤ -c ∧ c < 0
  · exact ⟨0, 1, 2, by decide, by decide, by decide, .inr (slide_012 hm h k.1 k.2 (by linarith only [hc']))⟩
  have hcb : -c ≤ b := by
    by_contra k1
    exact k ⟨by linarith only [k1], by linarith⟩
  have big : 61 / 50 * (a + 137 / 50 * b + 17 / 20 * (117 / 100 * b + c)) ≤ 81 / 25 * |d| → d ≠ 0 := by
    rintro k1 rfl
    rw [abs_zero] at k1
    have b0 : b = 0 := by rcases hm.cases with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> linarith only [h1, hcb, k1, h5]
    subst b0
    obtain rfl : c = 0 := by linarith only [h2, h3]
    exact h0 ⟨by linarith only [h5, h6], rfl, rfl, rfl⟩
  rcases lt_or_ge (81 / 25 * |d|) (61 / 50 * (a + 137 / 50 * b + 17 / 20 * (117 / 100 * b + c))) with k1 | k1
  · refine ⟨0, 2, 1, by decide, by decide, by decide, .inl (slide_021 hm h (hcb.lt_of_ne fun k2 => ?_) hb' hd k1)⟩
    have c0 : c = 0 := by
      by_contra k3
      exact k ⟨k2.ge, lt_of_le_of_ne h2 k3⟩
    have b0 : b = 0 := by linarith only [h1, k2, c0]
    subst b0 c0
    linarith only [h6, k1, abs_nonneg d]
  · refine ⟨2, 0, 1, by decide, by decide, by decide, ?_⟩
    rcases lt_or_gt_of_ne (big k1) with k2 | k2
    · exact .inl (slide_201 hm h hcb (by linarith only [hd']) k2 (by rwa [abs_of_neg k2] at k1))
    · exact .inr (slide_201' hm h hcb hd'.2 k2 (by rwa [abs_of_pos k2] at k1))

/-- **One of the three slides passes the test.** -/
theorem exists_slideTest (hm : Range z m M κ) (h1 : Blocked m M a b c) (h2 : Blocked (1879 / 100) (8121 / 100) a b c) (hb : |b| ≤ e) (hc : |c| ≤ e) (hd : |d| ≤ e)
    (h0 : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (SlideTest κ e (odd a b c d) i j k ∨ SlideTest κ e (odd (-a) (-b) (-c) (-d)) i j k) := by
  rcases sector_of_blocked hm h1 h2 with h | h
  · exact exists_slideTest_of_sector hm h hb hc hd h0
  · obtain ⟨i, j, k, h3, h4, h5, h6⟩ := exists_slideTest_of_sector (e := e) (d := -d) hm h (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (by simpa only [neg_eq_zero] using h0)
    exact ⟨i, j, k, h3, h4, h5, by simpa only [neg_neg] using h6.symm⟩

end Slides

/-! ## The time of the slide -/

/-- `F` and `H` are the speeds of `A i` and `A j` on the screen, and `K` is a lower bound for the useful part of `H`. The bound `T` is for the hidden corners. -/
theorem exists_time {U V W Z F K T : ℝ} (h : Test U V W Z) (hT : 0 < T) (hF : 0 < F) (hFK : 61 / 50 * F ≤ K)
    (hU : U - 29 / 10 * V < T * F) (h1 : W + 32 / 25 * Z < T * K) (h2 : W - 7 / 4 * Z < T * K) :
    ∃ t, 0 < t ∧ t < T ∧ U - 29 / 10 * V < t * F ∧ t * F < U + 17 / 20 * V ∧ W + 32 / 25 * Z < t * K ∧ W - 7 / 4 * Z < t * K := by
  obtain ⟨u, v, w1, w2⟩ := h
  have hK : 0 < K := by linarith only [hF, hFK]
  have key : ∀ X, X < 61 / 50 * (U + 17 / 20 * V) → X / K < (U + 17 / 20 * V) / F := by
    intro X hX
    rw [div_lt_div_iff₀ hK hF]
    nlinarith only [hF, hFK, u, v, hX]
  obtain ⟨t, t1, t2⟩ := exists_between (a₁ := max 0 (max ((U - 29 / 10 * V) / F) (max ((W + 32 / 25 * Z) / K) ((W - 7 / 4 * Z) / K)))) (a₂ := min T ((U + 17 / 20 * V) / F))
    (max_lt (lt_min hT (by positivity)) (max_lt (lt_min ((div_lt_iff₀ hF).2 hU) (by gcongr; linarith only [v]))
      (max_lt (lt_min ((div_lt_iff₀ hK).2 h1) (key _ w1)) (lt_min ((div_lt_iff₀ hK).2 h2) (key _ w2)))))
  obtain ⟨t3, t4⟩ := lt_min_iff.1 t2
  simp only [max_lt_iff] at t1
  obtain ⟨s0, s1, s2, s3⟩ := t1
  exact ⟨t, s0, t3, (div_lt_iff₀ hF).1 s1, (lt_div_iff₀ hF).1 t4, (div_lt_iff₀ hK).1 s2, (div_lt_iff₀ hK).1 s3⟩

/-! ## The two moving corners

The side from `A j` to `A i` has the direction `(-B, A)`, with `A`, `B > 0`. The quotient `B / A` is `λ`. -/

/-- `A i` moves inward from the side `A j`, `A i`. -/
theorem corner_i_upper {A B U V F r t : ℝ} (hA : 0 < A) (hB : 17 / 20 * A ≤ B) (hV : 0 < V) (hr : 0 ≤ r) (h1 : 0 ≤ t * F) (h2 : t * F < U + 17 / 20 * V) :
    A * (-U + t * F) + B * (-V - r * (t * F)) < 0 := by
  have hB0 : 0 ≤ B := by linarith only [hA, hB]
  linarith only [mul_pos hA (sub_pos.2 h2), mul_le_mul_of_nonneg_right hB hV.le, mul_nonneg hB0 (mul_nonneg hr h1)]

/-- `A i` moves inward from the side `A i`, `B j`. The direction of this side is `(-Q, -S)` with `0 < S ≤ 10/29 Q`. So it is enough that `t * F` is larger than `U - 29/10 V`: The downward motion helps. -/
theorem corner_i_left {Q S U V F r t : ℝ} (hS : 0 < S) (hQ : 29 / 10 * S ≤ Q) (hV : 0 < V) (hr : 0 ≤ r) (h1 : 0 ≤ t * F) (h2 : U - 29 / 10 * V < t * F) :
    Q * (-V - r * (t * F)) - S * (-U + t * F) < 0 := by
  linarith only [mul_nonneg (sub_nonneg.2 hQ) hV.le, mul_nonneg (by linarith only [hS, hQ] : 0 ≤ Q) (mul_nonneg hr h1),
    mul_pos hS (sub_pos.2 h2)]

/-- `A j` moves inward from the side `A j`, `A i`. -/
theorem corner_j_upper {A B W Z H r t : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hB : B ≤ 32 / 25 * A) (hr : 0 ≤ r) (hH : 0 ≤ t * H)
    (h1 : W + 32 / 25 * Z < t * ((1 - 32 / 25 * r) * H)) (h2 : W - 7 / 4 * Z < t * ((1 - 32 / 25 * r) * H)) :
    A * (W - t * H) + B * (Z + r * (t * H)) < 0 := by
  have e : t * ((1 - 32 / 25 * r) * H) = t * H - 32 / 25 * (r * (t * H)) := by ring
  rw [e] at h1 h2
  have h3 := mul_nonneg (sub_nonneg.2 hB) (mul_nonneg hr hH)
  rcases le_total 0 Z with hZ | hZ
  · linarith only [h3, mul_pos hA (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hB) hZ]
  · nlinarith [mul_pos hA (sub_pos.2 (by linarith only [h1, h2] : W < t * H - 32 / 25 * (r * (t * H)))), mul_nonneg hB0 (neg_nonneg.2 hZ)]

/-- `A j` moves inward from the side `B i`, `A j`. The direction of this side is `(E, G)` with `E ≤ 7/4 G`. -/
theorem corner_j_right {E G W Z H r t : ℝ} (hG : 0 < G) (hE0 : 0 ≤ E) (hE : E ≤ 7 / 4 * G) (hr : 0 ≤ r) (hH : 0 ≤ t * H)
    (h1 : W + 32 / 25 * Z < t * ((1 - 32 / 25 * r) * H)) (h2 : W - 7 / 4 * Z < t * ((1 - 32 / 25 * r) * H)) :
    G * (W - t * H) - E * (Z + r * (t * H)) < 0 := by
  have e : t * ((1 - 32 / 25 * r) * H) = t * H - 32 / 25 * (r * (t * H)) := by ring
  rw [e] at h1 h2
  have h0 := mul_nonneg hr hH
  have h3 := mul_nonneg hE0 h0
  have h4 := mul_nonneg hG.le h0
  rcases le_total 0 Z with hZ | hZ
  · linarith only [h3, h4, mul_pos hG (sub_pos.2 (by linarith only [h1, hZ] : W < t * H - 32 / 25 * (r * (t * H)))), mul_nonneg hE0 hZ]
  · linarith only [h3, h4, mul_pos hG (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hE) (neg_nonneg.2 hZ)]

/-! ## Rows from slopes -/

theorem row_upper {A B p q : ℝ} (hA : 0 < A) (hB0 : 0 ≤ B) (hB : B ≤ 32 / 25 * A) (h1 : p < 0) (h2 : p + 32 / 25 * q < 0) : A * p + B * q < 0 := by
  rcases le_total 0 q with hq | hq
  · linarith only [mul_pos hA (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 hB) hq]
  · linarith only [mul_pos hA (neg_pos.2 h1), mul_nonneg hB0 (neg_nonneg.2 hq)]

theorem row_right {E G p q : ℝ} (hG : 0 < G) (hE0 : 0 ≤ E) (hE : E ≤ 7 / 4 * G) (h1 : p < 0) (h2 : p - 7 / 4 * q < 0) : G * p - E * q < 0 := by
  rcases le_total 0 q with hq | hq
  · linarith only [mul_pos hG (neg_pos.2 h1), mul_nonneg hE0 hq]
  · linarith only [mul_pos hG (neg_pos.2 h2), mul_nonneg (sub_nonneg.2 hE) (neg_nonneg.2 hq)]

/-! ## The pentagon near the family

The coordinates of a point are in the order `i`, `j`, `k`. The picture of the solid is `(sx - t f, sy + r t f)`, and the picture of the copy is `(sx + t f, sy - r t f)`. -/

/-- A triangle that contains all members of the family that can be Noperts. -/
def Tri (z x : ℝ) : Prop := 1 / 2 ≤ x - z ∧ 2 * x + z ≤ 1868 / 1000 ∧ 237 / 100 ≤ 2 * x + 3 * z

noncomputable def sx (w : Fin 3 → ℝ) : ℝ := w 0 + 137 / 50 * w 2
noncomputable def sy (w : Fin 3 → ℝ) : ℝ := w 1 + 117 / 100 * w 2
noncomputable def sf (w : Fin 3 → ℝ) : ℝ := 117 / 100 - 137 / 50 * w 0 - 117 / 100 * w 1 + w 2

/-- The distance is at most `e` in each coordinate. -/
def Near (e : ℝ) (w : Fin 3 → ℝ) (a b c : ℝ) : Prop := |w 0 - a| ≤ e ∧ |w 1 - b| ≤ e ∧ |w 2 - c| ≤ e

/-- The bound for the errors, if the tip is `(τ, τ, τ)`. It goes from `3 / 500` for `τ = 0` to `1 / 500` for `τ = 1 / 24`. -/
noncomputable def radius (τ : ℝ) : ℝ := 3 / 500 * (1 - 16 * τ)

/-- The bounds for the tip `(τ, τ, τ)`, the shear `r` and the time `t` of the slide. -/
structure Times (τ r t : ℝ) : Prop where
  τ0 : 0 ≤ τ
  τ1 : τ ≤ 1 / 24
  r0 : 0 ≤ r
  r1 : r ≤ 643 / 250 * τ
  t0 : 0 < t
  t1 : t ≤ 17 / 250 - 11 / 20 * τ

theorem Times.r2 {τ r t : ℝ} (h : Times τ r t) : r ≤ 11 / 100 := by linarith [h.τ1, h.r1]

theorem Times.rt {τ r t : ℝ} (h : Times τ r t) : 0 ≤ r * t ∧ r * t ≤ 643 / 250 * (17 / 250) * τ ∧ r * t ≤ 1 / 200 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have k : r * t ≤ 643 / 250 * τ * (17 / 250 - 11 / 20 * τ) := mul_le_mul h4 h6 h5.le (by positivity)
  refine ⟨by positivity, by linarith only [k, mul_nonneg h1 h1], by nlinarith only [h2, h5, h6, k]⟩

/-- Bounds for a number `f` between two bounds, times `t` and `r t`. -/
theorem Times.products {τ r t f m M : ℝ} (h : Times τ r t) (h1 : m ≤ f) (h2 : f ≤ M) :
    m * t ≤ t * f ∧ t * f ≤ M * t ∧ m * (r * t) ≤ r * (t * f) ∧ r * (t * f) ≤ M * (r * t) := by
  have a := h.t0.le
  have b := h.rt.1
  exact ⟨by nlinarith only [h1, a], by nlinarith, by nlinarith, by nlinarith⟩

section Bounds

variable {τ r t z x : ℝ} {u v w u' v' : Fin 3 → ℝ}

/-- Bounds for the point `A i`. -/
theorem bounds_i {e : ℝ} (hw : Near e w z x x) : |sf w - (117 / 100 - 137 / 50 * z - 17 / 100 * x)| ≤ 491 / 100 * e ∧
    |sx w - (z + 137 / 50 * x)| ≤ 187 / 50 * e ∧ |sy w - 217 / 100 * x| ≤ 217 / 100 * e := by
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  simp only [sx, sy, sf, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Bounds for the point `A j`. -/
theorem bounds_j {e : ℝ} (hw : Near e w x z x) : |-sf w - (87 / 50 * x + 117 / 100 * z - 117 / 100)| ≤ 491 / 100 * e ∧
    |sx w - 187 / 50 * x| ≤ 187 / 50 * e ∧ |sy w - (z + 117 / 100 * x)| ≤ 217 / 100 * e := by
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  simp only [sx, sy, sf, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem speed_i (h : Tri z x) (h0 : 0 ≤ τ) (hw : Near (radius τ) w z x x) : 427 / 2000 ≤ sf w ∧ sf w ≤ 3 / 8 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := abs_le.1 (bounds_i hw).1
  unfold radius at this
  constructor <;> linarith

theorem speed_j (h : Tri z x) (h0 : 0 ≤ τ) (hw : Near (radius τ) w x z x) : 2339 / 5000 ≤ -sf w ∧ -sf w ≤ 1143 / 2000 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := abs_le.1 (bounds_j hw).1
  unfold radius at this
  constructor <;> linarith

/-- Bounds for the point `A k`. -/
theorem bounds_k (h : Tri z x) (h0 : 0 ≤ τ) (hw : Near (radius τ) w x x z) :
    3 / 2 ≤ -sf w ∧ -sf w ≤ 9 / 5 ∧ 143 / 100 < sx w ∧ sx w < 163 / 100 ∧ 53 / 50 < sy w ∧ sy w < 23 / 20 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b, c⟩ := hw
  rw [abs_le] at a b c
  unfold radius at a b c
  simp only [sx, sy, sf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The four corners `A i`, `A j`, `e i`, `e j` of the pentagon: `(Xi, Yi)`, `(Xj, Yj)`, `(Xb, Yb)`, `(0, 1)`. The slopes of the three upper sides are bounded. -/
structure Slopes (Xi Yi Xj Yj Xb Yb : ℝ) : Prop where
  a : 0 < Yi - Yj
  b : 17 / 20 * (Yi - Yj) ≤ Xj - Xi
  b' : Xj - Xi ≤ 32 / 25 * (Yi - Yj)
  g : 0 < Yj - Yb
  e : 5 / 4 * (Yj - Yb) ≤ Xj - Xb
  e' : Xj - Xb ≤ 7 / 4 * (Yj - Yb)
  q : 0 < Xi
  s : 1 / 4 * Xi ≤ Yi - 1
  s' : 29 / 10 * (Yi - 1) ≤ Xi

theorem slopes (h : Tri z x) (H : Times τ r t) (hu : Near (radius τ) u z x x) (hv : Near (radius τ) v x z x) :
    Slopes (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 157 / 100 * t) (-(157 / 100 * (r * t))) := by
  obtain ⟨a1, a3, a4⟩ := bounds_i hu
  obtain ⟨b1, b3, b4⟩ := bounds_j hv
  obtain ⟨f1, f2⟩ := speed_i h H.τ0 hu
  obtain ⟨g1, g2⟩ := speed_j h H.τ0 hv
  obtain ⟨p1, p2, p3, p4⟩ := H.products f1 f2
  obtain ⟨q1, q2, q3, q4⟩ := H.products g1 g2
  obtain ⟨m1, m2, m3⟩ := H.rt
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at a1 a3 a4 b1 b3 b4
  -- the two speeds together
  have d0 : 0 ≤ t * (sf u - sf v) := mul_nonneg H.t0.le (by linarith only [f1, g1])
  have d1 : t * (sf u - sf v) ≤ 17 / 250 * (157 / 100 * (x - z) + 491 / 50 * radius τ) := mul_le_mul (by linarith only [p3, p4, m2, H.t1])
    (by linarith only [a1, b1]) (by linarith only [f1, g1]) (by norm_num)
  have d2 : 0 ≤ r * (t * (sf u - sf v)) := mul_nonneg H.r0 d0
  have d3 : r * (t * (sf u - sf v)) ≤ 11 / 100 * (t * (sf u - sf v)) := mul_le_mul_of_nonneg_right H.r2 d0
  obtain ⟨h4, h5, -, -, h6, h7⟩ := H
  unfold radius at a1 a3 a4 b1 b3 b4 d1
  clear hu hv
  constructor <;> linarith

/-- The rows of the pentagon for a point `(X, Y)`: The three upper sides, and the two sides at the tip `(Xt, Yt)`. The lower side is on the line `Y + r X = r`. -/
structure Rows (Xi Yi Xj Yj Xb Yb Xt r X Y : ℝ) : Prop where
  upper : (Yi - Yj) * (X - Xj) + (Xj - Xi) * (Y - Yj) < 0
  right : (Yj - Yb) * (X - Xj) - (Xj - Xb) * (Y - Yj) < 0
  left : Xi * (Y - 1) - (Yi - 1) * X < 0
  lower : r < Y + r * X
  tip : Xt * (1 - Y - r * X) < (1 - r) * X

theorem Slopes.rows {Xi Yi Xj Yj Xb Yb Xt r X Y : ℝ} (S : Slopes Xi Yi Xj Yj Xb Yb) (hr : 0 ≤ r) (hr1 : r ≤ 11 / 100) (hT : |Xt| ≤ 1 / 5)
    (h1 : X < Xj) (h2 : X - Xj + 32 / 25 * (Y - Yj) < 0) (h3 : X - Xj - 7 / 4 * (Y - Yj) < 0) (h4 : Y - 1 < 1 / 4 * X) (h5 : 1 < Y) (h5' : Y < 2) :
    Rows Xi Yi Xj Yj Xb Yb Xt r X Y := by
  obtain ⟨a, b, b', g, e, e', q, s, -⟩ := S
  have hX : 0 ≤ X := by linarith only [h4, h5]
  have hrX := mul_nonneg hr hX
  refine ⟨row_upper a (by linarith only [a, b]) b' (by linarith only [h1]) h2,
    row_right g (by linarith only [g, e]) e' (by linarith only [h1]) h3, ?_, by linarith only [hr1, h5, h5', hrX], ?_⟩
  · linarith only [mul_pos q (sub_pos.2 h4), mul_nonneg (sub_nonneg.2 s) hX]
  · rw [abs_le] at hT
    have h7 : 0 ≤ Y + r * X - 1 := by linarith only [h5, hrX]
    have h8 : r * X ≤ 11 / 100 * X := by nlinarith only [hr1, h4, h5]
    linarith only [h4, h5, h8, mul_nonneg (by linarith only [hT] : (0 : ℝ) ≤ Xt + 1 / 5) h7]

/-- The third corner of the triangle satisfies all rows of the pentagon. -/
theorem rows_k {Xt : ℝ} (h : Tri z x) (H : Times τ r t) (hT : |Xt| ≤ 1 / 5) (hu : Near (radius τ) u z x x) (hv : Near (radius τ) v x z x) (hw : Near (radius τ) w x x z) :
    Rows (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 157 / 100 * t) (-(157 / 100 * (r * t))) Xt r (sx w + t * sf w) (sy w - r * (t * sf w)) := by
  have S := slopes h H hu hv
  obtain ⟨-, b3, b4⟩ := bounds_j hv
  obtain ⟨g1, g2⟩ := speed_j h H.τ0 hv
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := bounds_k h H.τ0 hw
  obtain ⟨q1, q2, q3, q4⟩ := H.products g1 g2
  obtain ⟨p1, p2, p3, p4⟩ := H.products c1 c2
  obtain ⟨m1, m2, m3⟩ := H.rt
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at b3 b4
  unfold radius at b3 b4
  have h4 := H.τ0
  have h5 := H.t0
  have h6 := H.t1
  clear hu hv hw
  refine S.rows H.r0 H.r2 hT ?_ ?_ ?_ ?_ ?_ ?_ <;> clear S hT H <;> linarith

/-- The vertex `e k` satisfies all rows of the pentagon. This is the tight one: The outline changes nearby. -/
theorem rows_hidden {Xt : ℝ} (h : Tri z x) (H : Times τ r t) (hT : |Xt| ≤ 1 / 5) (hu : Near (radius τ) u z x x) (hv : Near (radius τ) v x z x) :
    Rows (sx u - t * sf u) (sy u + r * (t * sf u)) (sx v - t * sf v) (sy v + r * (t * sf v)) (1 + 157 / 100 * t) (-(157 / 100 * (r * t))) Xt r
      (137 / 50 + 217 / 100 * t) (117 / 100 - 217 / 100 * (r * t)) := by
  have S := slopes h H hu hv
  obtain ⟨g1, g2⟩ := speed_j h H.τ0 hv
  obtain ⟨q1, q2, q3, q4⟩ := H.products g1 g2
  obtain ⟨m1, m2, m3⟩ := H.rt
  obtain ⟨v0, v1, v2⟩ := hv
  obtain ⟨h1, h2, h3⟩ := h
  rw [abs_le] at v0 v1 v2
  unfold radius at v0 v1 v2
  have h4 := H.τ0
  have h5 := H.t0
  have h6 := H.t1
  have e1 : sx v = v 0 + 137 / 50 * v 2 := rfl
  have e2 : sy v = v 1 + 117 / 100 * v 2 := rfl
  clear hu
  refine S.rows H.r0 H.r2 hT ?_ ?_ ?_ ?_ ?_ ?_ <;> clear S hT H <;> linarith

/-- Two numbers near `a` with a large difference: Their mean is closer to `a`. -/
theorem mean_bounds {a e y y' : ℝ} (h : |y - a| ≤ e) (h' : |y' - a| ≤ e) : a - e + |(y' - y) / 2| ≤ (y + y') / 2 ∧ (y + y') / 2 ≤ a + e - |(y' - y) / 2| := by
  rw [abs_le] at h h'
  rcases abs_cases ((y' - y) / 2) with ⟨k, -⟩ | ⟨k, -⟩ <;> rw [k] <;> constructor <;> linarith

/-- The slide is quick enough for `A i`. Here `F` is the mean speed of `A i`, and `G` is the gain from the large difference. -/
theorem cap_i {m M κ F G X : ℝ} (h : Tri z x) (hm : Range z m M κ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24) (hG : 0 ≤ G)
    (hF : 117 / 100 - 137 / 50 * z - 17 / 100 * x - 491 / 100 * radius τ + G ≤ F) (hX : X ≤ κ * radius τ + 9 / 200 * G) : X < (17 / 250 - 11 / 20 * τ) * F := by
  obtain ⟨t1, t2, t3⟩ := h
  have T0 : 0 ≤ 17 / 250 - 11 / 20 * τ := by linarith only [h1]
  have T1 : 9 / 200 * G ≤ (17 / 250 - 11 / 20 * τ) * G := mul_le_mul_of_nonneg_right (by linarith only [h1]) hG
  unfold radius at hF hX
  rcases hm with ⟨k1, rfl, rfl, rfl⟩ | ⟨k1, rfl, rfl, rfl⟩
  · have k2 : (17 / 250 - 11 / 20 * τ) * (263 / 1000 + G) ≤ (17 / 250 - 11 / 20 * τ) * F :=
      mul_le_mul_of_nonneg_left (by linarith only [h0, hF, t2, k1]) T0
    clear hF t1 t2 t3
    linarith
  · have k2 : (17 / 250 - 11 / 20 * τ) * (427 / 2000 + G) ≤ (17 / 250 - 11 / 20 * τ) * F :=
      mul_le_mul_of_nonneg_left (by linarith only [h0, hF, t1, t2]) T0
    clear hF t1 t2 t3
    linarith

/-- The shear makes `A j` a little slower. -/
theorem useful_speed {H : ℝ} (h0 : 0 ≤ τ) (hr1 : r ≤ 643 / 250 * τ) (h2 : 0 ≤ H) (h3 : H ≤ 1143 / 2000) : H - 19 / 10 * τ ≤ (1 - 32 / 25 * r) * H := by
  have hK : (1 - 32 / 25 * (643 / 250 * τ)) * H ≤ (1 - 32 / 25 * r) * H := mul_le_mul_of_nonneg_right (by linarith) h2
  have hK1 : τ * H ≤ τ * (1143 / 2000) := mul_le_mul_of_nonneg_left h3 h0
  linarith only [h0, hK, hK1]

/-- The slide is quick enough for `A j`. -/
theorem cap_j {K : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24) (hK : 2339 / 5000 - 19 / 10 * τ ≤ K) : 131 / 25 * radius τ < (17 / 250 - 11 / 20 * τ) * K := by
  have k : (17 / 250 - 11 / 20 * τ) * (2339 / 5000 - 19 / 10 * τ) ≤ (17 / 250 - 11 / 20 * τ) * K :=
    mul_le_mul_of_nonneg_left hK (by linarith only [h1])
  unfold radius
  linarith only [h0, k, mul_nonneg h0 h0]

/-- The hypotheses of `exists_time` hold with `T = 17 / 250 - 11 / 20 τ`. Here `u`, `v` are the points `A i`, `A j` of the solid, and `u'`, `v'` those of the copy. -/
theorem exists_time_near {m M κ : ℝ} (h : Tri z x) (hm : Range z m M κ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 24) (hr1 : r ≤ 643 / 250 * τ)
    (hu : Near (radius τ) u z x x) (hv : Near (radius τ) v x z x) (hu' : Near (radius τ) u' z x x) (hv' : Near (radius τ) v' x z x)
    (hT : Test ((sx u - sx u') / 2) ((sy u - sy u') / 2) ((sx v' - sx v) / 2) ((sy v' - sy v) / 2))
    (hQ : Quick κ (radius τ) ((sx u - sx u') / 2) ((sy u - sy u') / 2) ((sx v' - sx v) / 2) ((sy v' - sy v) / 2)
      (137 / 50 * |(u' 0 - u 0) / 2| + 117 / 100 * |(u' 1 - u 1) / 2| + |(u' 2 - u 2) / 2|)) :
    ∃ t, 0 < t ∧ t < 17 / 250 - 11 / 20 * τ ∧ (sx u - sx u') / 2 - 29 / 10 * ((sy u - sy u') / 2) < t * ((sf u + sf u') / 2) ∧
      t * ((sf u + sf u') / 2) < (sx u - sx u') / 2 + 17 / 20 * ((sy u - sy u') / 2) ∧
      (sx v' - sx v) / 2 + 32 / 25 * ((sy v' - sy v) / 2) < t * ((1 - 32 / 25 * r) * (-(sf v + sf v') / 2)) ∧
      (sx v' - sx v) / 2 - 7 / 4 * ((sy v' - sy v) / 2) < t * ((1 - 32 / 25 * r) * (-(sf v + sf v') / 2)) := by
  obtain ⟨f1, f2⟩ := speed_i h h0 hu
  obtain ⟨f1', f2'⟩ := speed_i h h0 hu'
  obtain ⟨g1, g2⟩ := speed_j h h0 hv
  obtain ⟨g1', g2'⟩ := speed_j h h0 hv'
  have a := abs_le.1 (bounds_i hu).1
  have a' := abs_le.1 (bounds_i hu').1
  have b := abs_le.1 (bounds_j hv).1
  have b' := abs_le.1 (bounds_j hv').1
  obtain ⟨t1, t2, t3⟩ := h
  obtain ⟨Q1, Q2, Q3⟩ := hQ
  -- the mean speed of `A i`
  have c0 := (mean_bounds hu.1 hu'.1).2
  have c1 := (mean_bounds hu.2.1 hu'.2.1).2
  have c2 := (mean_bounds hu.2.2 hu'.2.2).1
  set G := 137 / 50 * |(u' 0 - u 0) / 2| + 117 / 100 * |(u' 1 - u 1) / 2| + |(u' 2 - u 2) / 2| with hG
  have G0 : 0 ≤ G := by positivity
  have hF : 117 / 100 - 137 / 50 * z - 17 / 100 * x - 491 / 100 * radius τ + G ≤ (sf u + sf u') / 2 := by
    rw [hG]; simp only [sf]; linarith only [c0, c1, c2]
  have hK := useful_speed (H := -(sf v + sf v') / 2) h0 hr1 (by linarith only [g1, g1']) (by linarith only [g2, g2'])
  have cap2 := cap_j h0 h1 (le_trans (by linarith only [g1, g1']) hK)
  refine exists_time hT (by linarith only [h1]) (by linarith only [f1, f1']) (le_trans ?_ hK) (cap_i ⟨t1, t2, t3⟩ hm h0 h1 G0 hF Q1)
    (Q2.trans_lt cap2) (Q3.trans_lt cap2)
  clear hK cap2 hF Q1 Q2 Q3 c0 c1 c2 hT hm f1 f2 f1' f2' g1 g2 g1' g2' hG
  unfold radius at a a' b b'
  linarith

end Bounds

end SlideCore
