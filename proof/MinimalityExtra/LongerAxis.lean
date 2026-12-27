module

public import MinimalityExtra.ContactSlide
public import MinimalityExtra.MirrorSlideSymmetry

/-!
# Close to the family of the Septopert, a solid with two different lengths is Rupert

The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, and the vertices `∑ j, q i j • p j`, where `q` is close to a matrix with `z` on the diagonal and `x` elsewhere. The three lengths of the axes are not equal.
Compare the solid with its image under the exchange of a longer axis and a shorter one. Then the slide of `ContactSlide.isRupert_of_slide_pentagon` works, and the time of the slide is given by the difference of the lengths.

In the proof the longer axis has the number 0 and the length `1 + e`, the shorter one has the number 2 and the length `1 - e`, and the length of the axis 1 is `h`. The view is `p = 51 / 20`, `q = 6 / 5`, and the time is `2 e`.

* `between`: To test a side of the outline, it is enough to test two slopes, one below and one above the slope of the side.
* `Outline`: Bounds for the slopes of the three upper sides of the outer pentagon. `outline` proves them for the solids near the family.
* `row_hidden`, `row_i`, `row_i_corner`, `row_j`, `row_k`: The tests for the four points of the inner copy that are not contacts. All terms of `row_i_corner` and of the right side in `row_j` have the factor `e`.
* `isRupert_of_longer_axis`: The theorem for the axes 0, 1, 2.
* `solidWithADominantLengthDifferenceIsRupert`: The theorem for any order of the axes, with errors up to 1/50 in the matrix.
* `solidNearTheSeptopertWithALongerAxisIsRupert`, `septopertWithUnequalAxesIsRupert`: Two special cases.
* `Example.isRupert`, `Example.wide_isRupert`: The SeptopertM7 with the lengths 1.01, 1, 0.99, and a solid with the same lengths at the distance 1/50 from the family.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality
open SlideCore (area Tri Close coords solid)
open ContactSlide (pic)

namespace LongerAxis

/-! ## The outer pentagon -/

/-- If `N / D` is between `lo` and `hi`, then `D * u - N * v` is positive if this is true for the two extreme slopes. -/
theorem between {N D lo hi u v : ℝ} (hD : 0 < D) (h1 : lo * D ≤ N) (h2 : N ≤ hi * D) (t1 : 0 < u - lo * v) (t2 : 0 < u - hi * v) : 0 < D * u - N * v := by
  rcases le_total 0 v with hv | hv
  · have := mul_pos hD t2; have := mul_le_mul_of_nonneg_right h2 hv; linarith
  · have := mul_pos hD t1; have := mul_le_mul_of_nonpos_right h1 hv; linarith

/-- The pentagon with the corners `(0, 0)`, `(Xb, 0)`, `(Xj, Yj)`, `(Xi, Yi)`, `(Xc, h)`. The slopes of the last three sides are bounded. -/
structure Outline (Xb Xj Yj Xi Yi Xc h : ℝ) : Prop where
  r0 : 13 / 10 * Yj ≤ Xj - Xb
  r1 : Xj - Xb ≤ 8 / 5 * Yj
  u0 : 2 / 5 * (Yi - Yj) ≤ Xj - Xi
  u1 : Xj - Xi ≤ 9 / 5 * (Yi - Yj)
  l0 : 0 < Xi - Xc
  l1 : 7 / 25 * (Xi - Xc) ≤ Yi - h
  l2 : Yi - h ≤ 37 / 100 * (Xi - Xc)
  yj : 0 < Yj
  yi : 0 < Yi - Yj

/-- The point `(X, Y)` is to the left of the lines through `(Xj, Yj)` with the two extreme slopes of the right side. -/
def RightTest (Xj Yj X Y : ℝ) : Prop := 0 < Xj - X - 13 / 10 * (Yj - Y) ∧ 0 < Xj - X - 8 / 5 * (Yj - Y)
/-- The point `(X, Y)` is below the lines through the corner `(X', Y')` with the two extreme slopes of the upper side. -/
def UpperTest (X' Y' X Y : ℝ) : Prop := 0 < X' - X - 2 / 5 * (Y - Y') ∧ 0 < X' - X - 9 / 5 * (Y - Y')
/-- The point `(X, Y)` is below the lines through the corner `(X', Y')` with the two extreme slopes of the left upper side. -/
def LeftTest (X' Y' X Y : ℝ) : Prop := 0 < Y' - Y - 7 / 25 * (X' - X) ∧ 0 < Y' - Y - 37 / 100 * (X' - X)

section

variable {Xb Xj Yj Xi Yi Xc h X Y : ℝ}

theorem Outline.right (H : Outline Xb Xj Yj Xi Yi Xc h) (t : RightTest Xj Yj X Y) : 0 < area ![Xb, 0] ![Xj, Yj] ![X, Y] := by
  have e : area ![Xb, 0] ![Xj, Yj] ![X, Y] = Yj * (Xj - X) - (Xj - Xb) * (Yj - Y) := by simp [area]; ring
  rw [e]; exact between H.yj H.r0 H.r1 t.1 t.2

theorem Outline.upper (H : Outline Xb Xj Yj Xi Yi Xc h) (t : UpperTest Xj Yj X Y) : 0 < area ![Xj, Yj] ![Xi, Yi] ![X, Y] := by
  have e : area ![Xj, Yj] ![Xi, Yi] ![X, Y] = (Yi - Yj) * (Xj - X) - (Xj - Xi) * (Y - Yj) := by simp [area]; ring
  rw [e]; exact between H.yi H.u0 H.u1 t.1 t.2

theorem Outline.left (H : Outline Xb Xj Yj Xi Yi Xc h) (t : LeftTest Xc h X Y) : 0 < area ![Xi, Yi] ![Xc, h] ![X, Y] := by
  have e : area ![Xi, Yi] ![Xc, h] ![X, Y] = (Xi - Xc) * (h - Y) - (Yi - h) * (Xc - X) := by simp [area]; ring
  rw [e]; exact between H.l0 H.l1 H.l2 t.1 t.2

/-- The upper side, tested at its left end. -/
theorem Outline.upper_i (H : Outline Xb Xj Yj Xi Yi Xc h) (t : UpperTest Xi Yi X Y) : 0 < area ![Xj, Yj] ![Xi, Yi] ![X, Y] := by
  have e : area ![Xj, Yj] ![Xi, Yi] ![X, Y] = (Yi - Yj) * (Xi - X) - (Xj - Xi) * (Y - Yi) := by simp [area]; ring
  rw [e]; exact between H.yi H.u0 H.u1 t.1 t.2

/-- The left upper side, tested at its right end. -/
theorem Outline.left_i (H : Outline Xb Xj Yj Xi Yi Xc h) (t : LeftTest Xi Yi X Y) : 0 < area ![Xi, Yi] ![Xc, h] ![X, Y] := by
  have e : area ![Xi, Yi] ![Xc, h] ![X, Y] = (Xi - Xc) * (Yi - Y) - (Yi - h) * (Xi - X) := by simp [area]; ring
  rw [e]; exact between H.l0 H.l1 H.l2 t.1 t.2

end

/-! ## The solid -/

/-- The axes have the lengths `1 + e`, `h`, `1 - e`. The matrix `A` is close to a member of the family. The exchange of the axes 0 and 2 changes the entries of the rows 0 and 2 by at most `e / 2`. The point `A 1` has the coordinates `A 1 0 * (1 + e)` and
`A 1 2 * (1 - e)` on these axes; the first one is not smaller, and the difference is at most `5 / 2 * e`. -/
structure Data (z x e h : ℝ) (A : Fin 3 → Fin 3 → ℝ) : Prop where
  tri : Tri z x
  near : Close (1 / 50) A z x
  e0 : 0 < e
  e1 : e ≤ 1 / 50
  h1 : |h - 1| ≤ 1 / 50
  oa : |A 0 0 - A 2 2| ≤ e / 2
  ob : |A 0 2 - A 2 0| ≤ e / 2
  oc : |A 0 1 - A 2 1| ≤ e / 2
  j0 : 0 ≤ A 1 0 * (1 + e) - A 1 2 * (1 - e)
  j1 : A 1 0 * (1 + e) - A 1 2 * (1 - e) ≤ 5 / 2 * e

/-- The abscissa of a point of the outer copy. The point has the coordinates `b0 (1 - e)`, `b1 h`, `b2 (1 + e)`. -/
noncomputable def outX (e h b0 b1 b2 : ℝ) : ℝ := (1 + 51 / 20 * (2 * e)) * (b0 * (1 - e)) + 6 / 5 * (2 * e) * (b1 * h) + (51 / 20 - 2 * e) * (b2 * (1 + e))
/-- The ordinate of a point of the outer copy. -/
noncomputable def outY (e h b1 b2 : ℝ) : ℝ := b1 * h + 6 / 5 * (b2 * (1 + e))
/-- The abscissa of a point of the inner copy, with the coordinates `a0 (1 + e)`, `a1 h`, `a2 (1 - e)`. -/
noncomputable def inX (e h a0 a1 a2 : ℝ) : ℝ := (1 - 51 / 20 * (2 * e)) * (a0 * (1 + e)) - 6 / 5 * (2 * e) * (a1 * h) + (51 / 20 + 2 * e) * (a2 * (1 - e)) + 24 / 5 * (e * h)
/-- The ordinate of a point of the inner copy. -/
noncomputable def inY (e h a1 a2 : ℝ) : ℝ := a1 * h + 6 / 5 * (a2 * (1 - e))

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
  refine ⟨⟨k1, k2⟩, ⟨mul_nonneg e0.le k3, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

section

variable {z x e h : ℝ} {A : Fin 3 → Fin 3 → ℝ}

/-- The bounds for an entry on the diagonal. -/
theorem Data.diag (D : Data z x e h A) (l : Fin 3) : z - 1 / 50 ≤ A l l ∧ A l l ≤ z + 1 / 50 ∧ 231 / 1000 ≤ A l l ∧ A l l ≤ 1547 / 5000 := by
  have h1 := abs_le.1 (D.near l l)
  obtain ⟨t1, t2, t3⟩ := D.tri
  rw [ite_eq_left rfl] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The bounds for the other entries. -/
theorem Data.off (D : Data z x e h A) {l m : Fin 3} (hlm : l ≠ m) : x - 1 / 50 ≤ A l m ∧ A l m ≤ x + 1 / 50 ∧ 377 / 500 ≤ A l m ∧ A l m ≤ 1657 / 2000 := by
  have h1 := abs_le.1 (D.near l m)
  obtain ⟨t1, t2, t3⟩ := D.tri
  rw [ite_eq_right hlm] at h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem Data.pdiag (D : Data z x e h A) (l : Fin 3) : Products e h (A l l) (231 / 1000) (1547 / 5000) := products (b := A l l) D.e0 D.e1 D.h1 (by norm_num) (D.diag l).2.2.1 (D.diag l).2.2.2
theorem Data.poff (D : Data z x e h A) {l m : Fin 3} (hlm : l ≠ m) : Products e h (A l m) (377 / 500) (1657 / 2000) := products (b := A l m) D.e0 D.e1 D.h1 (by norm_num) (D.off hlm).2.2.1 (D.off hlm).2.2.2
theorem Data.pone (D : Data z x e h A) : Products e h 1 1 1 := products (b := 1) D.e0 D.e1 D.h1 zero_le_one le_rfl le_rfl

/-- The slopes of the outer pentagon. -/
theorem outline (D : Data z x e h A) : Outline ((1 - e) * (1 + 51 / 20 * (2 * e))) (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (outX e h (A 2 2) (A 2 1) (A 2 0)) (outY e h (A 2 1) (A 2 0))
    (6 / 5 * (2 * e) * h) h := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have b0 := D.diag 2; have b1 := D.off (l := 2) (m := 1) (by decide); have b2 := D.off (l := 2) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  have pb0 := D.pdiag 2; have pb1 := D.poff (l := 2) (m := 1) (by decide); have pb2 := D.poff (l := 2) (m := 0) (by decide)
  have pc := products (b := 1 - A 2 1) (lo := 343 / 2000) (hi := 123 / 500) D.e0 D.e1 D.h1 (by norm_num) (by linarith) (by linarith)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold outX outY
  constructor <;> linarith

/-- Where the corner `A 1` of the outer copy is. -/
theorem corner_j (D : Data z x e h A) : 13 / 5 ≤ outX e h (A 1 2) (A 1 1) (A 1 0) ∧ 1 ≤ outY e h (A 1 1) (A 1 0) ∧ outY e h (A 1 1) (A 1 0) ≤ 27 / 20 := by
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
    RightTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h 0 0 1) (inY e h 0 1) ∧ UpperTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h 0 0 1) (inY e h 0 1) ∧
      LeftTest (6 / 5 * (2 * e) * h) h (inX e h 0 0 1) (inY e h 0 1) ∧ 1 ≤ inX e h 0 0 1 ∧ 1 ≤ inY e h 0 1 ∧ inY e h 0 1 ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone; have j0 := D.j0; have j1 := D.j1
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold RightTest UpperTest LeftTest outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 1` of the inner copy. The corner of the outer copy at this place is `A 1`. -/
theorem row_j (D : Data z x e h A) :
    RightTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h (A 1 0) (A 1 1) (A 1 2)) (inY e h (A 1 1) (A 1 2)) ∧ UpperTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h (A 1 0) (A 1 1) (A 1 2)) (inY e h (A 1 1) (A 1 2)) ∧
      LeftTest (6 / 5 * (2 * e) * h) h (inX e h (A 1 0) (A 1 1) (A 1 2)) (inY e h (A 1 1) (A 1 2)) ∧ 1 ≤ inX e h (A 1 0) (A 1 1) (A 1 2) ∧ 1 ≤ inY e h (A 1 1) (A 1 2) ∧ inY e h (A 1 1) (A 1 2) ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone; have j0 := D.j0; have j1 := D.j1
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  -- better bounds for `h * (1 - A 1 1)` and for `e ^ 2 * (A 1 0 - A 1 2)`
  have pc := products (b := 1 - A 1 1) (lo := 69 / 100) (hi := 77 / 100) D.e0 D.e1 D.h1 (by norm_num) (by linarith) (by linarith)
  have pd := mul_le_mul_of_nonneg_left (by linarith : -(1 / 25) ≤ A 1 0 - A 1 2) (mul_pos e0 e0).le
  -- `A 1 1` is not small if the two other entries are small
  have pe := mul_le_mul_of_nonneg_left (by linarith [T.1, T.2.1, T.2.2] : 227 / 100 ≤ A 1 0 + A 1 2 + 3 * A 1 1) e0.le
  have pf := mul_le_mul_of_nonneg_left (by linarith [T.1, T.2.1, T.2.2] : 23 / 25 ≤ A 1 0 + A 1 2 - 2 * A 1 1) e0.le
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold RightTest UpperTest LeftTest outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 2` of the inner copy. -/
theorem row_k (D : Data z x e h A) :
    RightTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h (A 2 0) (A 2 1) (A 2 2)) (inY e h (A 2 1) (A 2 2)) ∧ UpperTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h (A 2 0) (A 2 1) (A 2 2)) (inY e h (A 2 1) (A 2 2)) ∧
      LeftTest (6 / 5 * (2 * e) * h) h (inX e h (A 2 0) (A 2 1) (A 2 2)) (inY e h (A 2 1) (A 2 2)) ∧ 1 ≤ inX e h (A 2 0) (A 2 1) (A 2 2) ∧ 1 ≤ inY e h (A 2 1) (A 2 2) ∧ inY e h (A 2 1) (A 2 2) ≤ 2 := by
  have T := D.tri; have e0 := D.e0; have e1 := D.e1; have o := D.pone; have j0 := D.j0; have j1 := D.j1
  have a0 := D.off (l := 1) (m := 2) (by decide); have a1 := D.diag 1; have a2 := D.off (l := 1) (m := 0) (by decide)
  have pa0 := D.poff (l := 1) (m := 2) (by decide); have pa1 := D.pdiag 1; have pa2 := D.poff (l := 1) (m := 0) (by decide)
  have b0 := D.diag 2; have b1 := D.off (l := 2) (m := 1) (by decide); have b2 := D.off (l := 2) (m := 0) (by decide)
  have pb0 := D.pdiag 2; have pb1 := D.poff (l := 2) (m := 1) (by decide); have pb2 := D.poff (l := 2) (m := 0) (by decide)
  obtain ⟨t1, t2, t3⟩ := T
  clear D
  simp only [Products] at *
  casesm* _ ∧ _
  unfold RightTest UpperTest LeftTest outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 0` of the inner copy. -/
theorem row_i (D : Data z x e h A) :
    RightTest (outX e h (A 1 2) (A 1 1) (A 1 0)) (outY e h (A 1 1) (A 1 0)) (inX e h (A 0 0) (A 0 1) (A 0 2)) (inY e h (A 0 1) (A 0 2)) ∧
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
  unfold RightTest outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The point `A 0` of the inner copy, compared with the corner `A 2` of the outer copy. All terms have the factor `e`. -/
theorem row_i_corner (D : Data z x e h A) :
    UpperTest (outX e h (A 2 2) (A 2 1) (A 2 0)) (outY e h (A 2 1) (A 2 0)) (inX e h (A 0 0) (A 0 1) (A 0 2)) (inY e h (A 0 1) (A 0 2)) ∧
      LeftTest (outX e h (A 2 2) (A 2 1) (A 2 0)) (outY e h (A 2 1) (A 2 0)) (inX e h (A 0 0) (A 0 1) (A 0 2)) (inY e h (A 0 1) (A 0 2)) := by
  have e0 := D.e0; have e1 := D.e1
  obtain ⟨-, -, -, o1, o2⟩ := D.pone
  obtain ⟨t1, t2, t3⟩ := D.tri
  obtain ⟨u1, u2⟩ := abs_le.1 D.oa; obtain ⟨v1, v2⟩ := abs_le.1 D.oc; obtain ⟨w1, w2⟩ := abs_le.1 D.ob
  -- the length `h` times a small difference
  obtain ⟨g1, g2⟩ := abs_le.1 D.h1
  have h0 : 0 < h := by linarith
  have rh1 := mul_le_mul_of_nonneg_left v1 h0.le
  have rh2 := mul_le_mul_of_nonneg_left v2 h0.le
  have he := mul_le_mul_of_nonneg_left g2 e0.le
  -- the terms with `e ^ 2`
  have ee := mul_le_mul_of_nonneg_left e1 e0.le
  have e2 := mul_nonneg e0.le e0.le
  have k1 := mul_le_mul_of_nonneg_left (by linarith : -(1 / 100) ≤ A 0 0 - A 2 2) e2
  have k2 := mul_le_mul_of_nonneg_left (by linarith : A 0 0 - A 2 2 ≤ 1 / 100) e2
  have k3 := mul_le_mul_of_nonneg_left (by linarith : -(1 / 100) ≤ A 0 2 - A 2 0) e2
  have k4 := mul_le_mul_of_nonneg_left (by linarith : A 0 2 - A 2 0 ≤ 1 / 100) e2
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
  unfold UpperTest LeftTest outX outY inX inY
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- The first and the last side of the pentagon, for a point with `1 ≤ X` and `1 ≤ Y ≤ 2`. -/
theorem Data.low (D : Data z x e h A) {X Y : ℝ} (hX : 1 ≤ X) (h1 : 1 ≤ Y) (h2 : Y ≤ 2) :
    0 < area ![0, 0] ![(1 - e) * (1 + 51 / 20 * (2 * e)), 0] ![X, Y] ∧ 0 < area ![6 / 5 * (2 * e) * h, h] ![0, 0] ![X, Y] := by
  have e0 := D.e0; have e1 := D.e1; have hh := abs_le.1 D.h1
  constructor
  · have : 0 < (1 - e) * (1 + 51 / 20 * (2 * e)) := mul_pos (by linarith) (by linarith)
    have := mul_pos this (by linarith : 0 < Y)
    simpa [area] using this
  · have k : 0 < h * (X - 6 / 5 * (2 * e) * Y) := mul_pos (by linarith) (by nlinarith)
    have e : area ![6 / 5 * (2 * e) * h, h] ![0, 0] ![X, Y] = h * (X - 6 / 5 * (2 * e) * Y) := by simp [area]; ring
    rwa [e]

end

/-! ## The passage -/

/-- **A longer axis and a shorter one**, for the axes 0 and 2. The number `m` is the mean of their lengths. -/
theorem isRupert_of_longer_axis {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {z x e m : ℝ} {ℓ : Fin 3 → ℝ} (hm : 0 < m) (h0 : ℓ 0 = 1 + e) (h2 : ℓ 2 = 1 - e) (D : Data z x e (ℓ 1) q)
    (hp : ∀ i j, ⟪p i, p j⟫ = if i = j then (m * ℓ i) ^ 2 else 0) : IsRupert (solid p q 0) := by
  have e0 := D.e0; have e1 := D.e1; have hh := abs_le.1 D.h1
  have hℓ : ∀ k, 0 < ℓ k := by
    intro k; fin_cases k
    · change 0 < ℓ 0; linarith
    · change 0 < ℓ 1; linarith
    · change 0 < ℓ 2; linarith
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
  have Oa : pic (51 / 20) (6 / 5) 0 (2 * e) (fun k => c (.inl ()) (σ k)) = ![0, 0] := by simp [pic, c, coords]
  have Ob : pic (51 / 20) (6 / 5) 0 (2 * e) (fun k => c (.inr (.inl 2)) (σ k)) = ![(1 - e) * (1 + 51 / 20 * (2 * e)), 0] := by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2, h2]; ring
  have Oc : pic (51 / 20) (6 / 5) 0 (2 * e) (fun k => c (.inr (.inl 1)) (σ k)) = ![6 / 5 * (2 * e) * ℓ 1, ℓ 1] := by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2]
  have Oq : ∀ l, pic (51 / 20) (6 / 5) 0 (2 * e) (fun k => c (.inr (.inr l)) (σ k)) = ![outX e (ℓ 1) (q l 2) (q l 1) (q l 0), outY e (ℓ 1) (q l 1) (q l 0)] := fun l => by
    ext k; fin_cases k <;> simp [pic, c, coords, s0, s1, s2, h0, h2, outX, outY]
  have Ib : pic (51 / 20) (6 / 5) (-0) (-(2 * e)) (c (.inr (.inl 2))) + ![24 / 5 * (e * ℓ 1), 0] = ![inX e (ℓ 1) 0 0 1, inY e (ℓ 1) 0 1] := by
    ext k; fin_cases k <;> simp [pic, c, coords, h2, inX, inY]
  have Iq : ∀ l, pic (51 / 20) (6 / 5) (-0) (-(2 * e)) (c (.inr (.inr l))) + ![24 / 5 * (e * ℓ 1), 0] = ![inX e (ℓ 1) (q l 0) (q l 1) (q l 2), inY e (ℓ 1) (q l 1) (q l 2)] := fun l => by
    ext k; fin_cases k <;> simp [pic, c, coords, h0, h2, inX, inY]; ring
  have eh : 0 < e * ℓ 1 := mul_pos e0 (hℓ 1)
  have eh' : e * ℓ 1 ≤ e * (51 / 50) := mul_le_mul_of_nonneg_left (by linarith) e0.le
  have ee : e * e ≤ 1 / 50 * e := mul_le_mul_of_nonneg_right e1 e0.le
  have ee' : 0 < e * e := mul_pos e0 e0
  have Xb1 : 1 ≤ (1 - e) * (1 + 51 / 20 * (2 * e)) := by linarith
  have Xb2 : (1 - e) * (1 + 51 / 20 * (2 * e)) ≤ 11 / 10 := by linarith
  obtain ⟨oj1, oj2, oj3⟩ := corner_j D
  refine ContactSlide.isRupert_of_slide_pentagon (v := v) (f := f) (g := fun k => f (σ k)) (r := (m ^ 2)⁻¹) hf hg (a := .inl ()) (b := .inr (.inl 2)) (c := .inr (.inl 1)) (d := .inr (.inr 1)) (e := .inr (.inr 2))
    (a' := .inl ()) (b' := .inr (.inl 0)) (c' := .inr (.inl 1)) (cin := c) (cout := fun i k => c i (σ k)) hin (fun i k => hin i (σ k)) (by simp [c, coords]) (by simp [c, coords]) (by simp [c, coords])
    (by simp [c, coords, s1]) (by simp [c, coords, s2]) (by simp [c, coords, s2]) (by simpa [c, coords] using hℓ 1) (by simpa [c, coords, s1] using hℓ 1)
    (p := 51 / 20) (q := 6 / 5) (κ := 0) (t := 2 * e) (u := 24 / 5 * (e * ℓ 1)) (.inl (by norm_num)) (by simp [c, coords, s1]) (by simp [c, coords, s0, s1]; ring) (by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [c, coords, s0, h2]; linarith
  · simp [c, coords, h0]; linarith
  · simp [c, coords, s0, h0, h2]; linarith
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.right ⟨by linarith, by linarith⟩, O.right ⟨by linarith, by linarith⟩⟩
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.upper ⟨by linarith, by linarith⟩, O.upper ⟨by linarith, by linarith⟩, O.upper ⟨by linarith, by linarith⟩⟩
  · simp only [Oa, Ob, Oc, Oq]
    exact ⟨O.left ⟨by linarith, by linarith⟩, O.left ⟨by linarith, by linarith⟩⟩
  · intro i
    simp only [Oa, Ob, Oc, Oq]
    rcases i with - | l | l <;> intro i1 i2 i3
    · exact absurd rfl i1
    · fin_cases l
      · exact absurd rfl i2
      · exact absurd rfl i3
      · obtain ⟨r, u, l, a6, a7, a8⟩ := row_hidden D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        simp only [Fin.reduceFinMk, Ib]
        exact ⟨b1, O.right r, O.upper u, O.left l, b2⟩
    · simp only [Iq]
      fin_cases l
      · obtain ⟨r, a6, a7, a8⟩ := row_i D
        obtain ⟨u, l⟩ := row_i_corner D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        exact ⟨b1, O.right r, O.upper_i u, O.left_i l, b2⟩
      · obtain ⟨r, u, l, a6, a7, a8⟩ := row_j D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        exact ⟨b1, O.right r, O.upper u, O.left l, b2⟩
      · obtain ⟨r, u, l, a6, a7, a8⟩ := row_k D
        obtain ⟨b1, b2⟩ := D.low a6 a7 a8
        exact ⟨b1, O.right r, O.upper u, O.left l, b2⟩

end LongerAxis

namespace MinimalityExtra

open SlideCore (exists_perm exists_third solid_eq solid_perm)

theorem solid_zero (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : ({0, p 0, p 1, p 2} ∪ univ.image fun i => ∑ j, q i j • p j) = solid p q 0 := by
  rw [← solid_eq, zero_smul]

/-- `SolidWithADominantLengthDifferenceIsRupert` is true. -/
theorem solidWithADominantLengthDifferenceIsRupert : SolidWithADominantLengthDifferenceIsRupert := by
  intro p q z x L i j k hij hjk hik hL h1 h2 hp t1 t2 t3 hq oa ob oc j0 j1
  rw [solid_zero]
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_perm hij hjk hik
  rw [← solid_perm π]
  -- `m` is the mean of the two lengths
  obtain ⟨m, hm'⟩ : ∃ m, m = (L (π 0) + L (π 2)) / 2 := ⟨_, rfl⟩
  have hm : 0 < m := by linarith
  obtain ⟨e, he⟩ : ∃ e, e * m = (L (π 0) - L (π 2)) / 2 := ⟨_, div_mul_cancel₀ _ hm.ne'⟩
  have l0 : L (π 0) = (1 + e) * m := by linarith
  have l2 : L (π 2) = (1 - e) * m := by linarith
  have small : ∀ s, 2 * (L (π 0) + L (π 2)) * |s| ≤ L (π 0) - L (π 2) → |s| ≤ e / 2 := fun s hs => by
    refine le_of_mul_le_mul_right (a := m) ?_ hm
    rw [l0, l2] at hs; linarith
  refine LongerAxis.isRupert_of_longer_axis (z := z) (x := x) (e := e) (ℓ := fun a => L (π a) / m) hm ?_ ?_ ⟨⟨t1, t2, t3⟩, fun a b => ?_, ?_, ?_, ?_, small _ oa, small _ ob, small _ oc, ?_, ?_⟩ fun a b => ?_
  · rw [div_eq_iff hm.ne', l0]
  · rw [div_eq_iff hm.ne', l2]
  · simpa only [EmbeddingLike.apply_eq_iff_eq] using hq (π a) (π b)
  · refine pos_of_mul_pos_left (b := m) ?_ hm.le
    linarith
  · refine le_of_mul_le_mul_right (a := m) ?_ hm
    linarith
  · have g := abs_le.1 h2
    rw [abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add, div_le_iff₀ hm, ← sub_le_iff_le_add, le_div_iff₀ hm]
    constructor <;> linarith
  · refine le_of_mul_le_mul_right (a := m) ?_ hm
    rw [l0, l2] at j0; linarith
  · refine le_of_mul_le_mul_right (a := m) ?_ hm
    rw [l0, l2] at j1; linarith
  · rw [hp]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    rw [mul_div_cancel₀ _ hm.ne']

/-- `SolidNearTheSeptopertWithALongerAxisIsRupert` is true. -/
theorem solidNearTheSeptopertWithALongerAxisIsRupert : SolidNearTheSeptopertWithALongerAxisIsRupert := by
  intro p q z x L i j k hij hjk hik hL h1 h2 hp t1 t2 t3 hq hodd
  have si := Equiv.swap_apply_left i k
  have sk := Equiv.swap_apply_right i k
  have sj := Equiv.swap_apply_of_ne_of_ne hij.symm hjk
  have ji := abs_le.1 (hq j i); have jk := abs_le.1 (hq j k)
  rw [ite_eq_right hij.symm] at ji
  rw [ite_eq_right hjk] at jk
  have o := hodd j i
  rw [sj, si] at o
  have hS : 0 < L i + L k := by linarith
  rw [← abs_of_pos (by linarith : 0 < 2 * (L i + L k)), ← abs_mul] at o
  obtain ⟨o1, o2⟩ := abs_le.1 o
  -- the mean of the two entries, times the difference of the lengths
  have m1 := mul_le_mul_of_nonneg_left (by linarith : 3 / 2 ≤ q j i + q j k) (sub_pos.2 hL).le
  have m2 := mul_le_mul_of_nonneg_left (by linarith : q j i + q j k ≤ 2) (sub_pos.2 hL).le
  refine solidWithADominantLengthDifferenceIsRupert p q z x L i j k hij hjk hik hL h1 h2 hp t1 t2 t3 (fun a b => (hq a b).trans (by norm_num)) ?_ ?_ ?_ ?_ ?_
  · simpa only [si] using hodd i i
  · simpa only [si, sk] using hodd i k
  · simpa only [si, sj] using hodd i j
  · linarith
  · linarith

/-- `SeptopertWithUnequalAxesIsRupert` is true. -/
theorem septopertWithUnequalAxesIsRupert : SeptopertWithUnequalAxesIsRupert := by
  intro p z x L hL hne hp t1 t2 t3
  obtain ⟨i, hi⟩ := Finite.exists_max L
  obtain ⟨k, hk⟩ := Finite.exists_min L
  obtain ⟨a, b, hab⟩ := hne
  have hlt : L k < L i := by
    refine lt_of_not_ge fun h => hab ?_
    linarith [hi a, hi b, hk a, hk b]
  have hik : i ≠ k := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨j, hkj, hij⟩ := exists_third i k
  have h1 := hL i k
  refine solidNearTheSeptopertWithALongerAxisIsRupert p (fun k l => if k = l then z else x) z x L i j k hij hkj.symm hik hlt h1 ?_ hp t1 t2 t3 (fun a b => by rw [sub_self, abs_zero]; norm_num) fun l m => ?_
  · rw [abs_le]; constructor <;> linarith [hi j, hk j]
  · simp only [EmbeddingLike.apply_eq_iff_eq, sub_self, abs_zero, mul_zero]
    linarith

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

/-- The coordinates of the three lower vertices, in units of the axes. The errors are 1/50 on the diagonal. In the middle row, the exchange of the axes 0 and 2 changes the entries by 3/200, more than half of the relative difference 1/100 of the lengths. -/
noncomputable def wide : Fin 3 → Fin 3 → ℝ := ![![59 / 200, 161 / 200, 153 / 200], ![153 / 200, 51 / 200, 156 / 200], ![153 / 200, 161 / 200, 59 / 200]]

/-- An example for `SolidWithADominantLengthDifferenceIsRupert`, with `z = 55 / 200` and `x = 157 / 200`. -/
theorem wide_isRupert : IsRupert ({0, L 0 • SlideCore.axis 0, L 1 • SlideCore.axis 1, L 2 • SlideCore.axis 2} ∪ univ.image fun k => ∑ l, wide k l • L l • SlideCore.axis l) := by
  refine MinimalityExtra.solidWithADominantLengthDifferenceIsRupert (fun i => L i • SlideCore.axis i) wide (55 / 200) (157 / 200) L 0 1 2 (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num [L]
  · norm_num [L]
  · norm_num [L]
  · intro i j; fin_cases i <;> fin_cases j <;> simp only [real_inner_smul_left, real_inner_smul_right] <;> simp [L, SlideCore.axis, EuclideanSpace.inner_single_left] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [wide, abs_le]
  all_goals norm_num [L, wide]

end LongerAxis.Example
