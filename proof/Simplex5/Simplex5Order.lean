module

public import Simplex5.Simplex5Lift

/-!
# The order of the heights

We choose a sign for the heights, and an order of the two triangles, such that
the first triangle has the lower median, and its lower gap is at most the upper
gap of the second one (`Sorted`). The sum and the sum of squares of the three
heights of a triangle do not depend on their order. They are computed once
from coordinates, and all identities for the gaps follow from them.
-/

@[expose] public section

namespace Simplex5

/-- The gaps `x, y` between the sorted heights of the first triangle and `w, z`
of the second, for a unit vector with the squared components `r`, `s` in the
planes of the triangles and the component `f` along the axis. -/
structure Shape (x y w z r s f : ℝ) : Prop where
  x0 : 0 < x
  y0 : 0 < y
  w0 : 0 < w
  z0 : 0 < z
  r0 : 0 ≤ r
  s0 : 0 ≤ s
  unit : r + s + f ^ 2 = 1
  first : x ^ 2 + x * y + y ^ 2 = 9/4 * r
  second : w ^ 2 + w * z + z ^ 2 = 9/4 * s
  order : x ≤ z
  median : 0 ≤ (w - z - x + y) / 3 + f / 7

/-- The sorted labels `A, C, T` of one triangle and `B, Q, P` of the other. -/
structure Sorted (h : Fin 6 → ℝ) (A C T B Q P : Fin 6) : Prop where
  sAC : Same A C
  sAT : Same A T
  sBQ : Same B Q
  sBP : Same B P
  opp : ¬ Same A B
  AC : h A < h C
  CT : h C < h T
  BQ : h B < h Q
  QP : h Q < h P
  CQ : h C ≤ h Q
  shape : ∃ r s f : ℝ, Shape (h C - h A) (h T - h C) (h Q - h B) (h P - h Q) r s f ∧
    h Q - h C = ((h Q - h B) - (h P - h Q) - (h C - h A) + (h T - h C)) / 3 + f / 7

/-- Three labels of one triangle with increasing heights, with the mean `m` of
the heights and the squared component `r` in its plane. -/
structure OrderTri (h : Fin 6 → ℝ) (m r : ℝ) (A C T : Fin 6) : Prop where
  sAC : Same A C
  sAT : Same A T
  AC : h A < h C
  CT : h C < h T
  sum : h A + h C + h T = 3 * m
  sq : h A ^ 2 + h C ^ 2 + h T ^ 2 = 3 * m ^ 2 + 3/2 * r

open scoped Matrix

variable {h : Fin 6 → ℝ} {m n r s : ℝ} {A C T B Q P : Fin 6}

/-- Negated heights have the opposite order. -/
theorem OrderTri.neg (H : OrderTri h m r A C T) : OrderTri (fun i => -h i) (-m) r T C A where
  sAC := H.sAT.symm.trans H.sAC
  sAT := H.sAT.symm
  AC := neg_lt_neg H.CT
  CT := neg_lt_neg H.AC
  sum := by linarith [H.sum]
  sq := by linarith [H.sq]

/-- The identity between the gaps. -/
theorem OrderTri.gaps (H : OrderTri h m r A C T) :
    (h C - h A) ^ 2 + (h C - h A) * (h T - h C) + (h T - h C) ^ 2 = 9/4 * r := by
  linear_combination 3/2 * H.sq - (h A + h C + h T + 3 * m) / 2 * H.sum

/-- The height of the median. -/
theorem OrderTri.median (H : OrderTri h m r A C T) :
    h C = m + ((h C - h A) - (h T - h C)) / 3 := by
  linarith [H.sum]

/-- Three distinct heights can be sorted. -/
theorem order_sort {i j k : Fin 6} (ij : Same i j) (ik : Same i k) (hij : h i ≠ h j)
    (hik : h i ≠ h k) (hjk : h j ≠ h k) (sum : h i + h j + h k = 3 * m)
    (sq : h i ^ 2 + h j ^ 2 + h k ^ 2 = 3 * m ^ 2 + 3/2 * r) :
    ∃ A C T, Same i A ∧ OrderTri h m r A C T := by
  have ji := ij.symm
  have ki := ik.symm
  have jk := ji.trans ik
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hik with b | b <;>
    rcases lt_or_gt_of_ne hjk with c | c
  · exact ⟨i, j, k, Iff.rfl, ij, ik, a, c, sum, sq⟩
  · exact ⟨i, k, j, Iff.rfl, ik, ij, b, c, by linarith, by linarith⟩
  · exact absurd (a.trans c) b.not_gt
  · exact ⟨k, i, j, ik, ki, jk.symm, b, a, by linarith, by linarith⟩
  · exact ⟨j, i, k, ij, ji, jk, a, b, by linarith, by linarith⟩
  · exact absurd (b.trans c) a.not_gt
  · exact ⟨j, k, i, ij, jk, ji, c, b, by linarith, by linarith⟩
  · exact ⟨k, j, i, ik, jk.symm, ki, c, a, by linarith, by linarith⟩

/-- Two sorted triangles in the right order. -/
theorem order_sorted (H : OrderTri h m r A C T) (G : OrderTri h n s B Q P) (opp : ¬ Same A B)
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) (unit : r + s + (7 * (n - m)) ^ 2 = 1) (med : h C ≤ h Q)
    (le : h C - h A ≤ h P - h Q) : Sorted h A C T B Q P := by
  have e : h Q - h C = ((h Q - h B) - (h P - h Q) - (h C - h A) + (h T - h C)) / 3 +
      7 * (n - m) / 7 := by linarith [H.median, G.median]
  exact ⟨H.sAC, H.sAT, G.sAC, G.sAT, opp, H.AC, H.CT, G.AC, G.CT, med, r, s, 7 * (n - m),
    ⟨sub_pos.mpr H.AC, sub_pos.mpr H.CT, sub_pos.mpr G.AC, sub_pos.mpr G.CT, r0, s0, unit,
      H.gaps, G.gaps, le, e ▸ sub_nonneg.mpr med⟩, e⟩

/-- The choice of the sign. Negation and exchange of the triangles exchange
the outer gaps and keep the order of the medians. The difference `n - m` of
the two means is the same as before, with its sign. -/
theorem order_sign (H : OrderTri h m r A C T) (G : OrderTri h n s B Q P) (opp : ¬ Same A B)
    (r0 : 0 ≤ r) (s0 : 0 ≤ s) (unit : r + s + (7 * (n - m)) ^ 2 = 1) (med : h C ≤ h Q) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ A C T B Q P : Fin 6,
      Sorted (fun i => σ * h i) A C T B Q P := by
  rcases le_total (h C - h A) (h P - h Q) with le | le
  · refine ⟨1, .inl rfl, A, C, T, B, Q, P, ?_⟩
    simp only [one_mul]
    exact order_sorted H G opp r0 s0 unit med le
  · refine ⟨-1, .inr rfl, P, Q, B, T, C, A, ?_⟩
    simp only [neg_one_mul]
    exact order_sorted G.neg H.neg
      (fun e => opp (H.sAT.trans (e.symm.trans G.sAT.symm))) s0 r0
      (by linear_combination unit) (neg_le_neg med) (by linarith)

/-- Heights of the first triangle, from the coordinates. -/
theorem order_first (u : Fin 5 → ℝ) :
    height u 0 + height u 1 + height u 2 = 3 * (-u 4 / 14) ∧
    height u 0 ^ 2 + height u 1 ^ 2 + height u 2 ^ 2 =
      3 * (-u 4 / 14) ^ 2 + 3/2 * (u 0 ^ 2 + u 1 ^ 2) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [height, vertex, dotProduct, Fin.sum_univ_five]
  constructor
  · simp
    ring
  · simp
    linear_combination (u 1 ^ 2 / 2) * hs

/-- Heights of the second triangle. -/
theorem order_second (u : Fin 5 → ℝ) :
    height u 3 + height u 4 + height u 5 = 3 * (u 4 / 14) ∧
    height u 3 ^ 2 + height u 4 ^ 2 + height u 5 ^ 2 =
      3 * (u 4 / 14) ^ 2 + 3/2 * (u 2 ^ 2 + u 3 ^ 2) := by
  have hs : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [height, vertex, dotProduct, Fin.sum_univ_five]
  constructor
  · simp
    ring
  · simp
    linear_combination (u 3 ^ 2 / 2) * hs

/-- The sorted heights along a unit vector, if there are no ties within a triangle.
The sign `σ` is common to all heights. -/
theorem exists_sorted {u : Fin 5 → ℝ} (unit : u ⬝ᵥ u = 1)
    (ne : ∀ i j : Fin 6, i ≠ j → Same i j → height u i ≠ height u j) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ A C T B Q P : Fin 6,
      Sorted (fun i => σ * height u i) A C T B Q P := by
  simp only [dotProduct, Fin.sum_univ_five] at unit
  obtain ⟨a1, a2⟩ := order_first u
  obtain ⟨b1, b2⟩ := order_second u
  obtain ⟨A, C, T, sA, H⟩ := order_sort (by decide) (by decide) (ne 0 1 (by decide) (by decide))
    (ne 0 2 (by decide) (by decide)) (ne 1 2 (by decide) (by decide)) a1 a2
  obtain ⟨B, Q, P, sB, G⟩ := order_sort (by decide) (by decide) (ne 3 4 (by decide) (by decide))
    (ne 3 5 (by decide) (by decide)) (ne 4 5 (by decide) (by decide)) b1 b2
  have opp : ¬ Same A B := fun e =>
    absurd (sA.trans (e.trans sB.symm)) (by decide : ¬ Same 0 3)
  have r0 : 0 ≤ u 0 ^ 2 + u 1 ^ 2 := by positivity
  have s0 : 0 ≤ u 2 ^ 2 + u 3 ^ 2 := by positivity
  rcases le_total (height u C) (height u Q) with med | med
  · exact order_sign H G opp r0 s0 (by linear_combination unit) med
  · exact order_sign G H (fun e => opp e.symm) s0 r0 (by linear_combination unit) med

end Simplex5
