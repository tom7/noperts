module

public import MinimalityExtra.ContactSlide
public import MinimalityExtra.MirrorSlideSymmetry

/-!
# Close to the family of the Septopert, a solid with two different lengths is Rupert

The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, and the vertices `∑ j, q i j • p j`, where `q` is close to a matrix with `z` on the diagonal and `x` elsewhere. The three lengths of the axes are not equal.
Compare the solid with its image under the exchange of a longer axis and a shorter one. Then the slide of `ContactSlide.isRupert_of_slide_pentagon` works, and the time of the slide is given by the difference of the lengths.

In the proof the longer axis has the number 0 and the length `1 + e`, the shorter one has the number 2 and the length `1 - e`, and the length of the axis 1 is `h`. The view is `p = 137 / 50`, `q = 117 / 100`, and the time is `2 e`.

* `Outline`: The slopes of the three upper sides of the outer pentagon are bounded. `outline` proves this for the solids near the family.
* `Outline.right`, `Outline.upper`, `Outline.left`: To test one of these sides, it is enough to test the two extreme slopes.
* `row_hidden`, `row_i`, `row_i_corner`, `row_j`, `row_k`: The tests for the four points of the inner copy that are not contacts.
* `isRupert_of_longer_axis`: The theorem for the axes 0, 1, 2.
* `solidNearTheSeptopertWithALongerAxisIsRupert`, `septopertWithUnequalAxesIsRupert`: The theorems for any order of the axes.
* `Example.isRupert`: The SeptopertM7 with the lengths 1.01, 1, 0.99.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality
open SlideCore (area Tri Close coords solid)
open ContactSlide (pic)

namespace LongerAxis

/-! ## The outer pentagon -/

/-- The pentagon with the corners `(0, 0)`, `(Xb, 0)`, `(Xj, Yj)`, `(Xi, Yi)`, `(Xc, h)`. The slopes of the last three sides are bounded. -/
structure Outline (Xb Xj Yj Xi Yi Xc h : ℝ) : Prop where
  r0 : 0 ≤ Xj - Xb
  r1 : Xj - Xb ≤ 7 / 4 * Yj
  u0 : 0 ≤ Xj - Xi
  u1 : Xj - Xi ≤ 13 / 10 * (Yi - Yj)
  l0 : 0 < Xi - Xc
  l1 : 27 / 100 * (Xi - Xc) ≤ Yi - h
  l2 : Yi - h ≤ 8 / 25 * (Xi - Xc)
  yj : 0 < Yj
  yi : 0 < Yi - Yj
  xb : 0 < Xb
  h0 : 0 < h

section

variable {Xb Xj Yj Xi Yi Xc h X Y : ℝ}

theorem Outline.right (H : Outline Xb Xj Yj Xi Yi Xc h) (h1 : 0 < Xj - X) (h2 : 0 < Xj - X - 7 / 4 * (Yj - Y)) : 0 < area ![Xb, 0] ![Xj, Yj] ![X, Y] := by
  have e : area ![Xb, 0] ![Xj, Yj] ![X, Y] = 4 / 7 * ((7 / 4 * Yj - (Xj - Xb)) * (Xj - X) + (Xj - Xb) * (Xj - X - 7 / 4 * (Yj - Y))) := by simp [area]; ring
  rw [e]
  rcases H.r0.eq_or_lt with h | h
  · rw [← h]; have := mul_pos H.yj h1; linarith only [this]
  · have := mul_pos h h2; have := mul_nonneg (sub_nonneg.2 H.r1) h1.le; linarith

theorem Outline.upper (H : Outline Xb Xj Yj Xi Yi Xc h) (h1 : 0 < Xj - X) (h2 : 0 < Xj - X + 13 / 10 * (Yj - Y)) : 0 < area ![Xj, Yj] ![Xi, Yi] ![X, Y] := by
  have e : area ![Xj, Yj] ![Xi, Yi] ![X, Y] = 10 / 13 * ((13 / 10 * (Yi - Yj) - (Xj - Xi)) * (Xj - X) + (Xj - Xi) * (Xj - X + 13 / 10 * (Yj - Y))) := by simp [area]; ring
  rw [e]
  rcases H.u0.eq_or_lt with h | h
  · rw [← h]; have := mul_pos H.yi h1; linarith only [this]
  · have := mul_pos h h2; have := mul_nonneg (sub_nonneg.2 H.u1) h1.le; linarith

theorem Outline.left (H : Outline Xb Xj Yj Xi Yi Xc h) (h1 : Y - h < 27 / 100 * (X - Xc)) (h2 : Y - h < 8 / 25 * (X - Xc)) : 0 < area ![Xi, Yi] ![Xc, h] ![X, Y] := by
  have e : area ![Xi, Yi] ![Xc, h] ![X, Y] =
      20 * ((8 / 25 * (Xi - Xc) - (Yi - h)) * (27 / 100 * (X - Xc) - (Y - h)) + ((Yi - h) - 27 / 100 * (Xi - Xc)) * (8 / 25 * (X - Xc) - (Y - h))) := by simp [area]; ring
  rw [e]
  have l0 := H.l0
  rcases H.l2.eq_or_lt with g | g
  · have := mul_pos (by linarith only [l0, g] : 0 < (Yi - h) - 27 / 100 * (Xi - Xc)) (sub_pos.2 h2); rw [g] at this ⊢; linarith only [this]
  · have := mul_pos (sub_pos.2 g) (sub_pos.2 h1); have := mul_nonneg (sub_nonneg.2 H.l1) (sub_pos.2 h2).le; linarith

/-- The two sides at the corner `(Xi, Yi)`, for a point to the left of the corner and below it. -/
theorem Outline.corner (H : Outline Xb Xj Yj Xi Yi Xc h) (h1 : 0 < Xi - X) (h2 : 0 < (Yi - Y) - 8 / 25 * (Xi - X)) :
    0 < area ![Xj, Yj] ![Xi, Yi] ![X, Y] ∧ 0 < area ![Xi, Yi] ![Xc, h] ![X, Y] := by
  constructor
  · have e : area ![Xj, Yj] ![Xi, Yi] ![X, Y] = (Yi - Yj) * (Xi - X) + (Xj - Xi) * (Yi - Y) := by simp [area]; ring
    have := mul_pos H.yi h1; have := mul_nonneg H.u0 (by linarith only [h1, h2] : 0 ≤ Yi - Y); linarith
  · have e : area ![Xi, Yi] ![Xc, h] ![X, Y] = (Xi - Xc) * ((Yi - Y) - 8 / 25 * (Xi - X)) + (8 / 25 * (Xi - Xc) - (Yi - h)) * (Xi - X) := by simp [area]; ring
    have := mul_pos H.l0 h2; have := mul_nonneg (sub_nonneg.2 H.l2) h1.le; linarith

end

/-! ## The solid -/

/-- The axes have the lengths `1 + e`, `h`, `1 - e`. The matrix `A` is close to a member of the family, and the exchange of the axes 0 and 2 changes each entry by at most `e / 2`. -/
structure Data (z x e h : ℝ) (A : Fin 3 → Fin 3 → ℝ) : Prop where
  tri : Tri z x
  near : Close (3 / 500) A z x
  e0 : 0 < e
  e1 : e ≤ 1 / 50
  h1 : |h - 1| ≤ 1 / 50
  odd : ∀ l m, |A l m - A (Equiv.swap 0 2 l) (Equiv.swap 0 2 m)| ≤ e / 2

/-- The abscissa of a point of the outer copy. The point has the coordinates `b0 (1 - e)`, `b1 h`, `b2 (1 + e)`. -/
noncomputable def outX (e h b0 b1 b2 : ℝ) : ℝ := (1 + 137 / 50 * (2 * e)) * (b0 * (1 - e)) + 117 / 100 * (2 * e) * (b1 * h) + (137 / 50 - 2 * e) * (b2 * (1 + e))
/-- The ordinate of a point of the outer copy. -/
noncomputable def outY (e h b1 b2 : ℝ) : ℝ := b1 * h + 117 / 100 * (b2 * (1 + e))
/-- The abscissa of a point of the inner copy, with the coordinates `a0 (1 + e)`, `a1 h`, `a2 (1 - e)`. -/
noncomputable def inX (e h a0 a1 a2 : ℝ) : ℝ := (1 - 137 / 50 * (2 * e)) * (a0 * (1 + e)) - 117 / 100 * (2 * e) * (a1 * h) + (137 / 50 + 2 * e) * (a2 * (1 - e)) + 117 / 25 * (e * h)
/-- The ordinate of a point of the inner copy. -/
noncomputable def inY (e h a1 a2 : ℝ) : ℝ := a1 * h + 117 / 100 * (a2 * (1 - e))

/-- Bounds for the products of a number `b` between `lo` and `hi` with `e` and `h - 1`. -/
def Products (e h b lo hi : ℝ) : Prop :=
  (e * lo ≤ e * b ∧ e * b ≤ e * hi) ∧ (0 ≤ e * (e * b) ∧ e * (e * b) ≤ 1 / 50 * (e * hi)) ∧ (-(1 / 50 * hi) ≤ (h - 1) * b ∧ (h - 1) * b ≤ 1 / 50 * hi) ∧
    (-(1 / 50 * (e * hi)) ≤ e * ((h - 1) * b) ∧ e * ((h - 1) * b) ≤ 1 / 50 * (e * hi))

theorem products {e h b lo hi : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 50) (h1 : |h - 1| ≤ 1 / 50) (h0 : 0 ≤ lo) (hl : lo ≤ b) (hh : b ≤ hi) : Products e h b lo hi := by
  have b0 : 0 ≤ b := h0.trans hl
  have k1 := mul_le_mul_of_nonneg_left hl e0.le
  have k2 := mul_le_mul_of_nonneg_left hh e0.le
  have k3 := mul_nonneg e0.le b0
  have k4 := mul_le_mul_of_nonneg_right e1 k3
  obtain ⟨g1, g2⟩ := abs_le.1 h1
  have k5 := mul_le_mul_of_nonneg_right g1 b0
  have k6 := mul_le_mul_of_nonneg_right g2 b0
  have k7 := mul_le_mul_of_nonneg_left k5 e0.le
  have k8 := mul_le_mul_of_nonneg_left k6 e0.le
  refine ⟨⟨k1, k2⟩, ⟨mul_nonneg e0.le k3, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [k2, k4, hh, k5, k6, k7, k8]

section

variable {z x e h : ℝ} {A : Fin 3 → Fin 3 → ℝ}

/-- The bounds for an entry on the diagonal. -/
theorem Data.diag (D : Data z x e h A) (l : Fin 3) : z - 3 / 500 ≤ A l l ∧ A l l ≤ z + 3 / 500 ∧ 49 / 200 ≤ A l l ∧ A l l ≤ 1477 / 5000 := by
  have h1 := abs_le.1 (D.near l l)
  obtain ⟨t1, t2, t3⟩ := D.tri
  rw [ite_eq_left rfl] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The bounds for the other entries. -/
theorem Data.off (D : Data z x e h A) {l m : Fin 3} (hlm : l ≠ m) : x - 3 / 500 ≤ A l m ∧ A l m ≤ x + 3 / 500 ∧ 96 / 125 ≤ A l m ∧ A l m ≤ 1629 / 2000 := by
  have h1 := abs_le.1 (D.near l m)
  obtain ⟨t1, t2, t3⟩ := D.tri
  rw [ite_eq_right hlm] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Data.pdiag (D : Data z x e h A) (l : Fin 3) : Products e h (A l l) (49 / 200) (1477 / 5000) := products (b := A l l) D.e0 D.e1 D.h1 (by norm_num) (D.diag l).2.2.1 (D.diag l).2.2.2
theorem Data.poff (D : Data z x e h A) {l m : Fin 3} (hlm : l ≠ m) : Products e h (A l m) (96 / 125) (1629 / 2000) := products (b := A l m) D.e0 D.e1 D.h1 (by norm_num) (D.off hlm).2.2.1 (D.off hlm).2.2.2
theorem Data.pone (D : Data z x e h A) : Products e h 1 1 1 := products (b := 1) D.e0 D.e1 D.h1 zero_le_one le_rfl le_rfl

/-- The slopes of the outer pentagon. -/
theorem outline (D : Data z x e h A) : Outline ((1 - e) * (1 + 137 / 50 * (2 * e))) (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (outX e h (A 2 2) (A 2 1) (A 2 0)) (outY e h (A 2 1) (A 2 0))
    (117 / 100 * (2 * e) * h) h := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have b0 := D.diag 2; have b1 := D.off (l := 2) (m := 1) (by decide); have b2 := D.off (l := 2) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  have pb0 := D.pdiag 2; have pb1 := D.poff (l := 2) (m := 1) (by decide); have pb2 := D.poff (l := 2) (m := 0) (by decide)
  have pc := products (b := 1 - A 2 1) (lo := 371 / 2000) (hi := 29 / 125) D.e0 D.e1 D.h1 (by norm_num) (by linarith only [b1])
    (by linarith only [b1])
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY
  constructor <;> linarith

/-- Where the corner `A 1` of the outer copy is. -/
theorem corner_j (D : Data z x e h A) : 14 / 5 ≤ outX e h (A 1 2) (A 1 1) (A 1 0) ∧ 1 ≤ outY e h (A 1 1) (A 1 0) ∧ outY e h (A 1 1) (A 1 0) ≤ 13 / 10 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The hidden vertex on the axis 2. -/
theorem row_hidden (D : Data z x e h A) :
    (0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h 0 0 1 ∧ 0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h 0 0 1 - 7 / 4 * (outY e h (A 1 1) (A 1 0) - inY e h 0 1)) ∧
    0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h 0 0 1 + 13 / 10 * (outY e h (A 1 1) (A 1 0) - inY e h 0 1) ∧
    (inY e h 0 1 - h < 27 / 100 * (inX e h 0 0 1 - 117 / 100 * (2 * e) * h) ∧ inY e h 0 1 - h < 8 / 25 * (inX e h 0 0 1 - 117 / 100 * (2 * e) * h)) ∧ 2 ≤ inX e h 0 0 1 ∧ 1 ≤ inY e h 0 1 ∧ inY e h 0 1 ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 0` of the inner copy. -/
theorem row_i (D : Data z x e h A) :
    (0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 0 0) (A 0 1) (A 0 2) ∧
      0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 0 0) (A 0 1) (A 0 2) - 7 / 4 * (outY e h (A 1 1) (A 1 0) - inY e h (A 0 1) (A 0 2))) ∧
    1 ≤ inX e h (A 0 0) (A 0 1) (A 0 2) ∧ 1 ≤ inY e h (A 0 1) (A 0 2) ∧ inY e h (A 0 1) (A 0 2) ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have c0 := D.diag 0; have c1 := D.off (l := 0) (m := 1) (by decide); have c2 := D.off (l := 0) (m := 2) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  have pc0 := D.pdiag 0; have pc1 := D.poff (l := 0) (m := 1) (by decide); have pc2 := D.poff (l := 0) (m := 2) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 0` of the inner copy, compared with the corner `A 2` of the outer copy. All terms have the factor `e`. -/
theorem row_i_corner (D : Data z x e h A) :
    0 < outX e h (A 2 2) (A 2 1) (A 2 0) - inX e h (A 0 0) (A 0 1) (A 0 2) ∧
      0 < (outY e h (A 2 1) (A 2 0) - inY e h (A 0 1) (A 0 2)) - 8 / 25 * (outX e h (A 2 2) (A 2 1) (A 2 0) - inX e h (A 0 0) (A 0 1) (A 0 2)) := by
  have e0 := D.e0; have e1 := D.e1
  obtain ⟨-, -, -, o1, o2⟩ := D.pone
  obtain ⟨t1, t2, t3⟩ := D.tri
  obtain ⟨u1, u2⟩ := abs_le.1 (D.odd 0 0); obtain ⟨v1, v2⟩ := abs_le.1 (D.odd 0 1); obtain ⟨w1, w2⟩ := abs_le.1 (D.odd 0 2)
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  rw [Equiv.swap_apply_left] at u1 u2 v1 v2 w1 w2; rw [s1] at v1 v2; rw [Equiv.swap_apply_right] at w1 w2
  -- the length `h` times a small difference
  obtain ⟨g1, g2⟩ := abs_le.1 D.h1
  have h0 : 0 < h := by linarith only [e0, e1, g1]
  have rh1 := mul_le_mul_of_nonneg_left v1 h0.le
  have rh2 := mul_le_mul_of_nonneg_left v2 h0.le
  have he := mul_le_mul_of_nonneg_left g2 e0.le
  -- the terms with `e ^ 2`
  have ee := mul_le_mul_of_nonneg_left e1 e0.le
  have e2 := mul_nonneg e0.le e0.le
  have k1 := mul_le_mul_of_nonneg_left (by linarith only [e1, u1] : -(1 / 100) ≤ A 0 0 - A 2 2) e2
  have k2 := mul_le_mul_of_nonneg_left (by linarith only [e1, u2] : A 0 0 - A 2 2 ≤ 1 / 100) e2
  have k3 := mul_le_mul_of_nonneg_left (by linarith only [e1, w1] : -(1 / 100) ≤ A 0 2 - A 2 0) e2
  have k4 := mul_le_mul_of_nonneg_left (by linarith only [e1, w2] : A 0 2 - A 2 0 ≤ 1 / 100) e2
  -- the terms with `e`
  have m1 := mul_le_mul_of_nonneg_left t1 e0.le
  have m2 := mul_le_mul_of_nonneg_left t2 e0.le
  have m3 := mul_le_mul_of_nonneg_left t3 e0.le
  have n1 := mul_le_mul_of_nonneg_left (D.diag 0).1 e0.le; have n1' := mul_le_mul_of_nonneg_left (D.diag 0).2.1 e0.le
  have n2 := mul_le_mul_of_nonneg_left (D.diag 2).1 e0.le; have n2' := mul_le_mul_of_nonneg_left (D.diag 2).2.1 e0.le
  have n3 := mul_le_mul_of_nonneg_left (D.off (l := 0) (m := 1) (by decide)).1 e0.le; have n3' := mul_le_mul_of_nonneg_left (D.off (l := 0) (m := 1) (by decide)).2.1 e0.le
  have n4 := mul_le_mul_of_nonneg_left (D.off (l := 2) (m := 1) (by decide)).1 e0.le; have n4' := mul_le_mul_of_nonneg_left (D.off (l := 2) (m := 1) (by decide)).2.1 e0.le
  have n5 := mul_le_mul_of_nonneg_left (D.off (l := 0) (m := 2) (by decide)).1 e0.le; have n5' := mul_le_mul_of_nonneg_left (D.off (l := 0) (m := 2) (by decide)).2.1 e0.le
  have n6 := mul_le_mul_of_nonneg_left (D.off (l := 2) (m := 0) (by decide)).1 e0.le; have n6' := mul_le_mul_of_nonneg_left (D.off (l := 2) (m := 0) (by decide)).2.1 e0.le
  obtain ⟨-, -, -, p1, p2⟩ := D.poff (l := 0) (m := 1) (by decide)
  obtain ⟨-, -, -, p3, p4⟩ := D.poff (l := 2) (m := 1) (by decide)
  clear D
  unfold outX outY inX inY
  constructor <;> linarith

/-- The point `A 1` of the inner copy. The corner of the outer copy at this place is `A 1`. -/
theorem row_j (D : Data z x e h A) :
    (0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 1 0) (A 1 1) (A 1 2) ∧
      0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 1 0) (A 1 1) (A 1 2) - 7 / 4 * (outY e h (A 1 1) (A 1 0) - inY e h (A 1 1) (A 1 2))) ∧
    0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 1 0) (A 1 1) (A 1 2) + 13 / 10 * (outY e h (A 1 1) (A 1 0) - inY e h (A 1 1) (A 1 2)) ∧
    (inY e h (A 1 1) (A 1 2) - h < 27 / 100 * (inX e h (A 1 0) (A 1 1) (A 1 2) - 117 / 100 * (2 * e) * h) ∧ inY e h (A 1 1) (A 1 2) - h < 8 / 25 * (inX e h (A 1 0) (A 1 1) (A 1 2) - 117 / 100 * (2 * e) * h)) ∧
    1 ≤ inX e h (A 1 0) (A 1 1) (A 1 2) ∧ 1 ≤ inY e h (A 1 1) (A 1 2) ∧ inY e h (A 1 1) (A 1 2) ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have r0 := abs_le.1 (D.odd 1 0)
  have s1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  rw [Equiv.swap_apply_left, s1] at r0
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 2` of the inner copy. -/
theorem row_k (D : Data z x e h A) :
    (0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 2 0) (A 2 1) (A 2 2) ∧
      0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 2 0) (A 2 1) (A 2 2) - 7 / 4 * (outY e h (A 1 1) (A 1 0) - inY e h (A 2 1) (A 2 2))) ∧
    0 < outX e h (A 1 2) (A 1 1) (A 1 0) - inX e h (A 2 0) (A 2 1) (A 2 2) + 13 / 10 * (outY e h (A 1 1) (A 1 0) - inY e h (A 2 1) (A 2 2)) ∧
    (inY e h (A 2 1) (A 2 2) - h < 27 / 100 * (inX e h (A 2 0) (A 2 1) (A 2 2) - 117 / 100 * (2 * e) * h) ∧ inY e h (A 2 1) (A 2 2) - h < 8 / 25 * (inX e h (A 2 0) (A 2 1) (A 2 2) - 117 / 100 * (2 * e) * h)) ∧
    1 ≤ inX e h (A 2 0) (A 2 1) (A 2 2) ∧ 1 ≤ inY e h (A 2 1) (A 2 2) ∧ inY e h (A 2 1) (A 2 2) ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have b0 := D.diag 2; have b1 := D.off (l := 2) (m := 1) (by decide); have b2 := D.off (l := 2) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  have pb0 := D.pdiag 2; have pb1 := D.poff (l := 2) (m := 1) (by decide); have pb2 := D.poff (l := 2) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The first and the last side of the pentagon, for a point with `1 ≤ X` and `1 ≤ Y ≤ 2`. -/
theorem Data.low (D : Data z x e h A) {X Y : ℝ} (hX : 1 ≤ X) (h1 : 1 ≤ Y) (h2 : Y ≤ 2) :
    0 < area ![0, 0] ![(1 - e) * (1 + 137 / 50 * (2 * e)), 0] ![X, Y] ∧ 0 < area ![117 / 100 * (2 * e) * h, h] ![0, 0] ![X, Y] := by
  have e0 := D.e0; have e1 := D.e1; have hh := abs_le.1 D.h1
  constructor
  · have : 0 < (1 - e) * (1 + 137 / 50 * (2 * e)) := mul_pos (by linarith only [e0, e1]) (by linarith only [e0, e1])
    have := mul_pos this (by linarith only [h1, e0, e1] : 0 < Y)
    simpa [area] using this
  · have k : 0 < h * (X - 117 / 100 * (2 * e) * Y) := mul_pos (by linarith) (by nlinarith only [hX, h1, h2, e0, e1])
    have e : area ![117 / 100 * (2 * e) * h, h] ![0, 0] ![X, Y] = h * (X - 117 / 100 * (2 * e) * Y) := by simp [area]; ring
    rwa [e]

end

/-! ## The passage -/

/-- **A longer axis and a shorter one**, for the axes 0 and 2. The number `m` is the mean of their lengths. -/
theorem isRupert_of_longer_axis {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {z x e m : ℝ} {ℓ : Fin 3 → ℝ} (hm : 0 < m) (h0 : ℓ 0 = 1 + e) (h2 : ℓ 2 = 1 - e) (D : Data z x e (ℓ 1) q)
    (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then (m * ℓ i) ^ 2 else 0) : IsRupert (solid p q 0) := by
  have e0 := D.e0; have e1 := D.e1; have hh := abs_le.1 D.h1
  have hℓ : ∀ k, 0 < ℓ k := by
    intro k; fin_cases k
    · change 0 < ℓ 0; linarith only [h0, e0, e1]
    · change 0 < ℓ 1; linarith
    · change 0 < ℓ 2; linarith only [h2, e0, e1]
  let f : Fin 3 → ℝ³ := fun k => (m ^ 2 * ℓ k)⁻¹ • p k
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have s0 : σ 0 = 2 := by decide
  have s1 : σ 1 = 1 := by decide
  have s2 : σ 2 = 0 := by decide
  have hf : ∀ i j, ⟪f i, f j⟫ = if i = j then (m ^ 2)⁻¹ else 0 := by
    intro i j
    simp only [f, real_inner_smul_left, real_inner_smul_right, hp]
    have := (hℓ i).ne'
    split_ifs with h
    · subst h; field_simp
    · simp
  have hg : ∀ i j, ⟪f (σ i), f (σ j)⟫ = if i = j then (m ^ 2)⁻¹ else 0 := fun i j => by
    rw [hf]; simp only [EmbeddingLike.apply_eq_iff_eq]
  let v : Unit ⊕ Fin 3 ⊕ Fin 3 → ℝ³ := fun i => ∑ k, coords q 0 i k • p k
  let c : Unit ⊕ Fin 3 ⊕ Fin 3 → Fin 3 → ℝ := fun i k => coords q 0 i k * ℓ k
  have v0 : v (.inl ()) = 0 := by simp [v, coords]
  have hin : ∀ i k, ⟪f k, v i - v (.inl ())⟫ = c i k := by
    intro i k
    rw [v0, sub_zero]
    simp only [v, f, c, inner_sum, real_inner_smul_left, real_inner_smul_right, hp, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    have := (hℓ k).ne'
    field_simp
  rw [← SlideCore.image_coords]
  have O := outline D
  have Oa : pic (137 / 50) (117 / 100) 0 (2 * e) (fun k => c (.inl ()) (σ k)) = ![0, 0] := by simp [pic, c, coords]
  have Ob : pic (137 / 50) (117 / 100) 0 (2 * e) (fun k => c (.inr (.inl 2)) (σ k)) = ![(1 - e) * (1 + 137 / 50 * (2 * e)), 0] := by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2, h2]; ring
  have Oc : pic (137 / 50) (117 / 100) 0 (2 * e) (fun k => c (.inr (.inl 1)) (σ k)) = ![117 / 100 * (2 * e) * ℓ 1, ℓ 1] := by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2]
  have Oq : ∀ l, pic (137 / 50) (117 / 100) 0 (2 * e) (fun k => c (.inr (.inr l)) (σ k)) = ![outX e (ℓ 1) (q l 2) (q l 1) (q l 0), outY e (ℓ 1) (q l 1) (q l 0)] := fun l => by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2, h0, h2, outX, outY]
  have Ib : pic (137 / 50) (117 / 100) (-0) (-(2 * e)) (c (.inr (.inl 2))) + ![117 / 25 * (e * ℓ 1), 0] = ![inX e (ℓ 1) 0 0 1, inY e (ℓ 1) 0 1] := by
    ext k; fin_cases k <;> simp [pic, c, coords, h2, inX, inY]
  have Iq : ∀ l, pic (137 / 50) (117 / 100) (-0) (-(2 * e)) (c (.inr (.inr l))) + ![117 / 25 * (e * ℓ 1), 0] = ![inX e (ℓ 1) (q l 0) (q l 1) (q l 2), inY e (ℓ 1) (q l 1) (q l 2)] := fun l => by
    ext k; fin_cases k <;> simp [pic, c, coords, h0, h2, inX, inY]; ring
  have eh : 0 < e * ℓ 1 := mul_pos e0 (hℓ 1)
  have eh' : e * ℓ 1 ≤ e * (51 / 50) := mul_le_mul_of_nonneg_left (by linarith only [hh]) e0.le
  have ee : e * e ≤ 1 / 50 * e := mul_le_mul_of_nonneg_right e1 e0.le
  have ee' : 0 < e * e := mul_pos e0 e0
  have Xb1 : 1 ≤ (1 - e) * (1 + 137 / 50 * (2 * e)) := by linarith only [ee, ee']
  have Xb2 : (1 - e) * (1 + 137 / 50 * (2 * e)) ≤ 11 / 10 := by linarith only [e1, ee, ee']
  have B := row_hidden D
  obtain ⟨oj1, oj2, oj3⟩ := corner_j D
  refine ContactSlide.isRupert_of_slide_pentagon (v := v) (f := f) (g := fun k => f (σ k)) (r := (m ^ 2)⁻¹) hf hg (a := .inl ()) (b := .inr (.inl 2)) (c := .inr (.inl 1)) (d := .inr (.inr 1)) (e := .inr (.inr 2))
    (a' := .inl ()) (b' := .inr (.inl 0)) (c' := .inr (.inl 1)) (cin := c) (cout := fun i k => c i (σ k)) hin (fun i k => hin i (σ k)) (by simp [c, coords]) (by simp [c, coords]) (by simp [c, coords])
    (by simp [c, coords, s1]) (by simp [c, coords, s2]) (by simp [c, coords, s2]) (by simpa [c, coords] using hℓ 1) (by simpa [c, coords, s1] using hℓ 1)
    (p := 137 / 50) (q := 117 / 100) (κ := 0) (t := 2 * e) (u := 117 / 25 * (e * ℓ 1)) (.inl (by norm_num)) (by simp [c, coords, s1])
      (by simp [c, coords, s0, s1]; ring) (by linarith only [eh])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [c, coords, s0, h2]; linarith only [e1, eh', ee]
  · simp [c, coords, h0]; linarith only [e1, eh, ee, ee']
  · simp [c, coords, s0, h0, h2]; linarith only [eh', ee, ee']
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.right (by linarith only [e1, ee, ee', oj1]) (by linarith only [e1, ee, ee', oj1, oj3]),
      O.right (by linarith only [e1, eh', ee, ee', oj1]) (by linarith only [e1, hh, eh', ee, ee', oj1, oj3])⟩
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.upper (by linarith only [e1, ee, ee', oj1]) (by linarith only [e1, ee, ee', B]),
      O.upper (by linarith only [e1, ee, ee', oj1]) (by linarith only [e1, ee, ee', B]),
      O.upper (by linarith only [e1, eh', ee, ee', oj1]) (by linarith only [e1, hh, eh', ee, ee', B])⟩
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.left (by linarith only [e1, hh, eh', ee, ee']) (by linarith only [e1, hh, eh', ee, ee']), O.left
      (by linarith only [e1, hh, eh', ee, ee']) (by linarith only [e1, hh, eh', ee, ee'])⟩
  · intro i
    simp only [Oa, Ob, Oc, Oq]
    rcases i with - | l | l <;> intro i1 i2 i3
    · exact absurd rfl i1
    · fin_cases l
      · exact absurd rfl i2
      · exact absurd rfl i3
      · obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6, a7, a8⟩ := B
        obtain ⟨b1, b2⟩ := D.low (by linarith only [e1, ee, ee', a6] : 1 ≤ inX e (ℓ 1) 0 0 1) a7 a8
        simp only [Fin.reduceFinMk, Ib]
        exact ⟨b1, O.right a1 a2, O.upper a1 a3, O.left a4 a5, b2⟩
    · simp only [Iq]
      fin_cases l
      · obtain ⟨⟨a1, a2⟩, a6, a7, a8⟩ := row_i D
        obtain ⟨a3, a4⟩ := row_i_corner D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        obtain ⟨b3, b4⟩ := O.corner a3 a4
        exact ⟨b1, O.right a1 a2, b3, b4, b2⟩
      · obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6, a7, a8⟩ := row_j D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        exact ⟨b1, O.right a1 a2, O.upper a1 a3, O.left a4 a5, b2⟩
      · obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6, a7, a8⟩ := row_k D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        exact ⟨b1, O.right a1 a2, O.upper a1 a3, O.left a4 a5, b2⟩

end LongerAxis

namespace MinimalityExtra

open SlideCore (exists_perm exists_third solid_eq solid_perm)

theorem solid_zero (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : ({0, p 0, p 1, p 2} ∪ univ.image fun i => ∑ j, q i j • p j) = solid p q 0 := by
  rw [← solid_eq, zero_smul]

/-- `SolidNearTheSeptopertWithALongerAxisIsRupert` is true. -/
theorem solidNearTheSeptopertWithALongerAxisIsRupert : SolidNearTheSeptopertWithALongerAxisIsRupert := by
  intro p q z x L i j k hij hjk hik hL h1 h2 hp t1 t2 t3 hq hodd
  rw [solid_zero]
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  rw [← solid_perm π]
  have hS : 0 < L (π 0) + L (π 2) := by linarith only [hL, h1]
  have hm : 0 < (L (π 0) + L (π 2)) / 2 := by linarith only [hL, h1]
  have hS' := hS.ne'
  obtain ⟨e, he⟩ : ∃ e, e * (L (π 0) + L (π 2)) = L (π 0) - L (π 2) := ⟨_, div_mul_cancel₀ _ hS'⟩
  refine LongerAxis.isRupert_of_longer_axis (z := z) (x := x) (e := e) (ℓ := fun a => L (π a) / ((L (π 0) + L (π 2)) / 2)) hm ?_ ?_ ⟨⟨t1, t2, t3⟩, fun a b => ?_, ?_, ?_, ?_, fun l m => ?_⟩ fun a b => ?_
  · rw [div_eq_iff hm.ne']; linarith only [he]
  · rw [div_eq_iff hm.ne']; linarith only [he]
  · simpa only [EmbeddingLike.apply_eq_iff_eq] using hq (π a) (π b)
  · refine pos_of_mul_pos_left (b := L (π 0) + L (π 2)) ?_ hS.le
    rw [he]; linarith only [hL]
  · refine le_of_mul_le_mul_right (a := L (π 0) + L (π 2)) ?_ hS
    rw [he]; linarith only [h1]
  · have g := abs_le.1 h2
    rw [abs_le]
    constructor
    · rw [← sub_nonneg, show L (π 1) / ((L (π 0) + L (π 2)) / 2) - 1 - -(1 / 50) = (2 * L (π 1) - (L (π 0) + L (π 2)) + (L (π 0) + L (π 2)) / 50) / (L (π 0) + L (π 2)) by field_simp; ring]
      exact div_nonneg (by linarith only [g]) hS.le
    · rw [← sub_nonneg, show 1 / 50 - (L (π 1) / ((L (π 0) + L (π 2)) / 2) - 1) = ((L (π 0) + L (π 2)) / 50 - (2 * L (π 1) - (L (π 0) + L (π 2)))) / (L (π 0) + L (π 2)) by field_simp]
      exact div_nonneg (by linarith only [g]) hS.le
  · have s : ∀ a, Equiv.swap (π 0) (π 2) (π a) = π (Equiv.swap 0 2 a) := fun a => by rw [Equiv.swap_apply_apply]; simp
    have g := hodd (π l) (π m)
    rw [s, s] at g
    refine le_of_mul_le_mul_left (a := 2 * (L (π 0) + L (π 2))) ?_ (by linarith only [hL, h1])
    linarith only [he, g]
  · rw [hp]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [mul_div_cancel₀ _ hm.ne']

/-- `SeptopertWithUnequalAxesIsRupert` is true. -/
theorem septopertWithUnequalAxesIsRupert : SeptopertWithUnequalAxesIsRupert := by
  intro p z x L hL hne hp t1 t2 t3
  obtain ⟨i, hi⟩ := Finite.exists_max L
  obtain ⟨k, hk⟩ := Finite.exists_min L
  obtain ⟨a, b, hab⟩ := hne
  have hlt : L k < L i := by
    refine lt_of_not_ge fun h => hab ?_
    linarith only [h, hi a, hi b, hk a, hk b]
  have hik : i ≠ k := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨j, hkj, hij⟩ := exists_third i k
  have h1 := hL i k
  refine solidNearTheSeptopertWithALongerAxisIsRupert p (fun k l => if k = l then z else x) z x L i j k hij hkj.symm hik hlt h1 ?_ hp t1 t2 t3 (fun a b => by rw [sub_self, abs_zero]; norm_num) fun l m => ?_
  · rw [abs_le]; constructor <;> linarith only [h1, hi j, hk j]
  · simp only [EmbeddingLike.apply_eq_iff_eq, sub_self, abs_zero, mul_zero]
    linarith only [hlt]

end MinimalityExtra

namespace LongerAxis.Example

/-- The lengths of the three axes. -/
noncomputable def L : Fin 3 → ℝ := ![101 / 100, 1, 99 / 100]

/-- The SeptopertM7 with the lengths 1.01, 1, 0.99 of the axes is Rupert. So the hypotheses of the theorems can hold. -/
theorem isRupert : IsRupert ({0, L 0 • SlideCore.axis 0, L 1 • SlideCore.axis 1, L 2 • SlideCore.axis 2} ∪ univ.image fun k => ∑ l, (if k = l then 2 / 7 else 11 / 14 : ℝ) • L l • SlideCore.axis l) := by
  refine MinimalityExtra.septopertWithUnequalAxesIsRupert (fun i => L i • SlideCore.axis i) (2 / 7) (11 / 14) L ?_ ⟨0, 1, ?_⟩ ?_ (by norm_num) (by norm_num) (by norm_num)
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L]
  · norm_num [L]
  · intro i j; fin_cases i <;> fin_cases j <;> simp only [real_inner_smul_left, real_inner_smul_right] <;> simp [L, SlideCore.axis, EuclideanSpace.inner_single_left] <;> norm_num

end LongerAxis.Example
