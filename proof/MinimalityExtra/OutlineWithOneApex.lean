module

public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.TripleOfOutlines

/-!
# Outlines of a bipyramid with one apex

Proofs of the statements in the section `OutlineWithOneApex` of `MinimalityExtra`. The notation is that of `OneBalancedVertex` and `OutlineOverASide`.

- `signs`: All turns of an outline have the same sign. `finish`: `TwoOutlinesWithOppositeTurnsAreLocallyRupert` for any outline and the quadrilateral around the vertex `0`.
- `face_turn`, `face_turn'`: The turn of a path at a corner next to an apex is given by the sign of a face.
- `crossing`, `middle`: The signs of the faces at the side `CD` follow from those at `BC` and `DE`, if `B` and `E` are on different sides of the line `PQ` on the screen.
- `strict`: The outlines `0 1 2 5` and `0 1 2 3 5`, if no face is seen from the side. `core`: The same if some faces are seen from the side.
- `explicit`: The views from `0` to `5` and from `1` to `6`.
- `twoOutlinesWithACommonViewAreLocallyRupert`: One view and two outlines.
- `normalize_to`: As `normalize`, for any conclusion.
- `common`: The view from `1` to `5` and the outlines `0 5 2 6`, `0 1 2 6`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.OutlineWithOneApex

open Minimality.TricappedViews (Side off off')
open EdgeViewOfABipyramid (near)
open PlaneThroughTwoEdges (outer_of)
open CentersOfABipyramid (Cen cen_of agree opposite)
open OneBalancedVertex TwoWideAngles OutlineOverASide
open PairOfOutlines (turn turn_smul turn_pos outline_map)

variable {A B C D E P Q a b c d e a' b' c' d' e' z v w : ℝ³} {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

/-! ### Turns -/

theorem turn_neg {k : ℕ} (r : Fin (k + 3) → Fin 7) (i : Fin (k + 3)) (z : ℝ³) : turn x r i (-z) = -turn x r i z := by
  rw [← neg_one_smul ℝ z, turn_smul, neg_one_mul]

theorem turn_comb {k : ℕ} (r : Fin (k + 3) → Fin 7) (i : Fin (k + 3)) (z v : ℝ³) (s : ℝ) : turn x r i (v + s • z) = turn x r i v + s * turn x r i z := by
  simp only [turn, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- All turns of an outline have the same sign. -/
theorem signs {k : ℕ} {r : Fin (k + 3) → Fin 7} (hr : Function.Injective r) (O : HasOutline x z r) (i : Fin (k + 3)) :
    (0 < turn x r i z → ∀ j, 0 < turn x r j z) ∧ (turn x r i z < 0 → ∀ j, turn x r j z < 0) := by
  obtain ⟨σ, hσ⟩ := PentagonOutline.turns_of_outline (k := k + 2) (by omega) hr O
  have pos := turn_pos hr hσ
  exact ⟨fun h j => pos_of_mul_pos_right (pos j) (pos_of_mul_pos_left (pos i) h.le).le, fun h j => neg_of_mul_pos_right (pos j) (neg_of_mul_pos_left (pos i) h.le).le⟩

/-- The quadrilateral with the diagonal `56` turns to the left, if the corner `i` is on the right side of the line `56`. -/
theorem quad_pos {i j : Fin 7} (hr : Function.Injective ![i, 5, j, 6]) (O : HasOutline x z ![i, 5, j, 6]) (h : br (x 5) (x 6) (x i) z < 0) (l : Fin 4) :
    0 < turn (k := 1) x ![i, 5, j, 6] l z := by
  refine (signs (k := 1) hr O 3).1 ?_ l
  change 0 < det3 (x i - x 6) (x 5 - x i) z
  have : det3 (x i - x 6) (x 5 - x i) z = -br (x 5) (x 6) (x i) z := by simp only [br, det3, PiLp.sub_apply]; ring
  rw [this]; exact neg_pos.2 h

theorem face_turn {n : ℝ³} (hA : ⟪n, A - Q⟫ = 1) (hB : ⟪n, B - Q⟫ = 1) (hP : ⟪n, P - Q⟫ = 1) (X : ℝ³) : det3 (A - P) (B - A) X = br P Q A (B - Q) * ⟪n, X⟫ := by
  have sp : ∀ X Y : ℝ³, ⟪n, X - Y⟫ = ⟪n, X - Q⟫ - ⟪n, Y - Q⟫ := fun X Y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have k := parallel (n := n) (x := A - P) (y := B - A) (g := P - Q) (w := X) (by rw [sp, hA, hP, sub_self]) (by rw [sp, hB, hA, sub_self])
  rw [hP, mul_one] at k
  rw [k]; congr 1
  simp only [br, det3, PiLp.sub_apply]; ring

theorem face_turn' {n : ℝ³} (hA : ⟪n, A - Q⟫ = 1) (hB : ⟪n, B - Q⟫ = 1) (hP : ⟪n, P - Q⟫ = 1) (X : ℝ³) : det3 (B - A) (P - B) X = br P Q A (B - Q) * ⟪n, X⟫ := by
  rw [← face_turn hA hB hP]; simp only [det3, PiLp.sub_apply]; ring

/-- Two outlines: any outline in the view `v`, and the quadrilateral around `0` near the view `w`. -/
theorem finish {k : ℕ} {r : Fin (k + 3) → Fin 7} (hr : Function.Injective r) (F : Faces x U V) (G : Good x U V) (O : HasOutline x v r) (i : Fin (k + 3)) (neg : turn x r i v < 0)
    (tw : ∀ i, 0 ≤ turn x r i w) (w0 : w ≠ 0) (hw : w ∈ closure {w | Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) w})
    (c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i v) (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have inj : Function.Injective (![4, 5, 1, 6] : Fin 4 → Fin 7) := by decide
  have R := G
  refine twoOutlinesWithOppositeTurnsAreLocallyRupert 7 k 1 x r ![4, 5, 1, 6] v (-w) hr inj O (fun j => ?_) (neg_ne_zero.2 w0) ?_ L
  · change 0 ≤ turn x r j v * turn x r j (-w)
    rw [turn_neg]
    exact mul_nonneg_of_nonpos_of_nonpos ((signs hr O i).2 neg j).le (neg_nonpos.2 (tw j))
  · refine map_mem_closure continuous_neg hw fun w' K => ?_
    have K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) w' := K
    refine ⟨outline_of (F.cen0 K).neg, fun j => ?_⟩
    change turn (k := 1) x ![4, 5, 1, 6] j v * turn (k := 1) x ![4, 5, 1, 6] j (-w') ≤ 0
    have h4 : br (x 5) (x 6) (x 4) w' < 0 := by
      obtain ⟨m, m0, h⟩ := R.j5
      by_contra! k
      linarith [h w', mul_nonneg m0.le k, K.a, K.e]
    rw [turn_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (c j) (neg_nonpos.2 (quad_pos inj (outline_of (F.cen0 K)) h4 j).le)

/-! ### The faces in the middle -/

/-- The four vertices `B`, `C`, `D`, `E` are not alternately on the two sides of the line `PQ` on the screen. -/
theorem crossing (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hB : 0 ≤ br P Q B z) (hC : br P Q C z < 0) (hD : 0 < br P Q D z) (hE : br P Q E z ≤ 0) : False := by
  have k1 := br_inner (P := P) (Q := Q) (b + b') D E z
  have k2 := side_w R.s4 z
  have k3 := br_inner (P := P) (Q := Q) (d + d') B C z
  have k4 := side_w R.s2 z
  simp only [inner_add_left, R.s2.ug, R.s2.vg, R.s4.ug, R.s4.vg] at k1 k3
  have p1 := mul_pos hD (show 0 < 1 - (⟪b, E - Q⟫ + ⟪b', E - Q⟫) by linarith [R.s2.uD, R.s2.vD])
  have p2 := mul_nonneg (neg_nonneg.2 hE) (show 0 ≤ 1 - (⟪b, D - Q⟫ + ⟪b', D - Q⟫) by linarith [R.s2.uC, R.s2.vC])
  have p3 := mul_nonneg hB (show 0 ≤ 1 - (⟪d, C - Q⟫ + ⟪d', C - Q⟫) by linarith [R.s4.uE, R.s4.vE])
  have p4 := mul_pos (neg_pos.2 hC) (show 0 < 1 - (⟪d, B - Q⟫ + ⟪d', B - Q⟫) by linarith [R.s4.uD, R.s4.vD])
  have q1 : 0 < (⟪d, z⟫ + ⟪d', z⟫) - (⟪b, z⟫ + ⟪b', z⟫) := pos_of_mul_pos_right (a := br P Q D (E - Q)) (by linarith) R.o4.le
  have q2 : 0 < (⟪b, z⟫ + ⟪b', z⟫) - (⟪d, z⟫ + ⟪d', z⟫) := pos_of_mul_pos_right (a := br P Q B (C - Q)) (by linarith) R.o2.le
  linarith

/-- The number for a face at the side `CD` is not less than the numbers for both of its neighbors. -/
theorem middle {f g h : ℝ³} (R : Ring A B C D E P Q a b c d e a' b' c' d' e') (hB : 0 ≤ br P Q B z) (hE : br P Q E z ≤ 0) (J : Joint C P Q f g) (J' : Joint D P Q g h) :
    ⟪f, z⟫ ≤ ⟪g, z⟫ ∨ ⟪h, z⟫ ≤ ⟪g, z⟫ := by
  obtain ⟨m, p, j⟩ := J
  obtain ⟨m', p', j'⟩ := J'
  by_contra! k
  have k1 := j z
  have k2 := j' z
  refine crossing R hB ?_ ?_ hE
  · by_contra! l; linarith [mul_nonneg p.le l, k.1]
  · by_contra! l; linarith [mul_nonneg p'.le (neg_nonneg.2 l), k.2]

/-! ### The outlines `0 1 2 5` and `0 1 2 3 5` -/

/-- No face is seen from the side in the view `v`. The view `w` goes from `0` to a point of the edge `15`. -/
theorem strict (F : Faces x U V) (G : Good x U V) (K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hw : w = (1 - s) • (x 5 - x 0) + s • (x 1 - x 0))
    (w2 : 0 ≤ ⟪U 2, w⟫) (w3 : 0 ≤ ⟪U 3, w⟫) (w1' : 0 ≤ ⟪V 1, w⟫) (w2' : 0 ≤ ⟪V 2, w⟫) (w3' : 0 ≤ ⟪V 3, w⟫)
    (v0 : ⟪U 0, v⟫ < 0) (v1 : ⟪U 1, v⟫ < 0) (v3 : 0 < ⟪U 3, v⟫) (v4 : 0 < ⟪U 4, v⟫) (v0' : 0 < ⟪V 0, v⟫) (v1' : 0 < ⟪V 1, v⟫) (v2' : 0 < ⟪V 2, v⟫)
    (c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i v) (h : 0 < ⟪U 2, v⟫ ∨ ⟪U 2, v⟫ < 0 ∧ 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) w) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G
  have ew : ∀ n : ℝ³, ⟪n, w⟫ = (1 - s) * (⟪n, x 5 - x 6⟫ - ⟪n, x 0 - x 6⟫) + s * (⟪n, x 1 - x 6⟫ - ⟪n, x 0 - x 6⟫) := fun n => by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have w0 : ⟪U 0, w⟫ = 0 := by rw [ew, R.s1.ug, R.s1.uA, R.s1.uB]; ring
  have w1 : 0 < ⟪U 1, w⟫ := by rw [ew, R.s2.ug, R.s2.uA]; linarith [R.s2.uE]
  have w4 : ⟪U 4, w⟫ ≤ 0 := by rw [ew, R.s5.ug, R.s5.uB]; linarith [mul_nonneg s0 (sub_pos.2 R.s5.uC).le]
  have w0' : ⟪V 0, w⟫ ≤ 0 := by rw [ew, R.s1.vg, R.s1.vA, R.s1.vB]; linarith
  have w4' : ⟪V 4, w⟫ ≤ 0 := by rw [ew, R.s5.vg, R.s5.vB]; linarith [mul_nonneg s0 (neg_pos.2 R.s5.vC).le]
  have ne : w ≠ 0 := by rintro h; rw [h, inner_zero_right] at w1; exact w1.false
  have cl := limit K w4 w0.le w1.le w2 w3 w4' w0' w1' w2' w3'
  have fA := face_turn R.s1.uA R.s1.uB R.s1.ug
  have tA : 0 ≤ det3 (x 0 - x 5) (x 1 - x 0) w := by rw [fA, w0, mul_zero]
  have vA : det3 (x 0 - x 5) (x 1 - x 0) v < 0 := by rw [fA]; exact mul_neg_of_pos_of_neg R.o1 v0
  have tB : 0 ≤ det3 (x 1 - x 0) (x 2 - x 1) w := by
    obtain ⟨k, m, J⟩ := arm_of R.j2 R.k2
    obtain ⟨κ, κ0, e⟩ := turn_eq R.s1 R.s2 J R.o2
    rw [e, J.turn, w0]
    exact mul_nonneg κ0.le (by linarith [mul_nonneg (sub_pos.2 J.k1).le (neg_nonneg.2 w0')])
  have tP : ∀ Z : ℝ³, ⟪U 0, Z - x 6⟫ < 1 → 0 ≤ det3 (x 5 - Z) (x 0 - x 5) w := fun Z hZ => by
    have e1 : det3 (x 5 - Z) (x 0 - x 5) w = -(s * det3 (x 0 - x 5) (x 1 - x 0) (Z - x 5)) := by
      rw [hw]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have e2 : ⟪U 0, Z - x 5⟫ = ⟪U 0, Z - x 6⟫ - ⟪U 0, x 5 - x 6⟫ := by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    rw [e1, fA, e2, R.s1.ug, ← mul_neg, ← mul_neg, neg_sub]
    exact mul_nonneg s0 (mul_nonneg R.o1.le (sub_pos.2 hZ).le)
  have vn : v ≠ 0 := by rintro rfl; simp at v0
  rcases h with v2 | ⟨v2, tC⟩
  · have O : HasOutline x v ![0, 1, 2, 5] := ⟨vn, all4 (sd F.a0 F.b0 (mul_neg_of_neg_of_pos v0 v0')) (sd F.a1 F.b1 (mul_neg_of_neg_of_pos v1 v1'))
      (sd F.a1 F.a2 (mul_neg_of_neg_of_pos v1 v2)) (sd F.a4 F.a0 (mul_neg_of_pos_of_neg v4 v0))⟩
    exact finish (k := 1) (by decide) F G O 3 vA (all4 tB (by
      change 0 ≤ det3 (x 2 - x 1) (x 5 - x 2) w
      rw [face_turn' R.s2.uA R.s2.uB R.s2.ug]; exact mul_nonneg R.o2.le w1.le) (tP _ R.s1.uC) tA) ne cl c L
  · have O : HasOutline x v ![0, 1, 2, 3, 5] := ⟨vn, all5 (sd F.a0 F.b0 (mul_neg_of_neg_of_pos v0 v0')) (sd F.a1 F.b1 (mul_neg_of_neg_of_pos v1 v1'))
      (sd F.a2 F.b2 (mul_neg_of_neg_of_pos v2 v2')) (sd F.a2 F.a3 (mul_neg_of_neg_of_pos v2 v3)) (sd F.a4 F.a0 (mul_neg_of_pos_of_neg v4 v0))⟩
    exact finish (k := 2) (by decide) F G O 4 vA (all5 tB tC (by
      change 0 ≤ det3 (x 3 - x 2) (x 5 - x 3) w
      rw [face_turn' R.s3.uA R.s3.uB R.s3.ug]; exact mul_nonneg R.o3.le w2) (tP _ R.s1.uD) tA) ne cl c L

/-- Some faces may be seen from the side in the view `v`. The signs of the faces that are not mentioned follow from the others. -/
theorem core (F : Faces x U V) (G : Good x U V) (K : Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hw : w = (1 - s) • (x 5 - x 0) + s • (x 1 - x 0))
    (w3 : 0 ≤ ⟪U 3, w⟫) (w1' : 0 ≤ ⟪V 1, w⟫) (w3' : 0 ≤ ⟪V 3, w⟫) (v1 : ⟪U 1, v⟫ < 0) (v4 : 0 < ⟪U 4, v⟫) (v0' : 0 < ⟪V 0, v⟫)
    (c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i v) (h : 0 ≤ ⟪U 2, v⟫ ∨ 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) w) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G
  -- the other faces in the view `w`
  have ew : ∀ n : ℝ³, ⟪n, w⟫ = (1 - s) * (⟪n, x 5 - x 6⟫ - ⟪n, x 0 - x 6⟫) + s * (⟪n, x 1 - x 6⟫ - ⟪n, x 0 - x 6⟫) := fun n => by
    rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right, ← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  have wB : 0 ≤ br (x 5) (x 6) (x 1) w := by
    have : br (x 5) (x 6) (x 1) w = br (x 5) (x 6) (x 0) (x 1 - x 6) := by
      rw [hw]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this]; exact R.o1.le
  have wE : br (x 5) (x 6) (x 4) w ≤ 0 := by
    have w4 : ⟪U 4, w⟫ ≤ 0 := by
      rw [ew, R.s5.ug, R.s5.uB]
      linarith [mul_nonneg s0 (sub_pos.2 R.s5.uC).le]
    obtain ⟨m, m0, j⟩ := R.j5
    by_contra! k
    linarith [j w, mul_pos m0 k]
  have w1 : 0 ≤ ⟪U 1, w⟫ := by
    rw [ew, R.s2.ug, R.s2.uA]
    linarith [R.s2.uE]
  have w2 : 0 ≤ ⟪U 2, w⟫ := (middle R wB wE R.j3 R.j4).elim w1.trans w3.trans
  have w2' : 0 ≤ ⟪V 2, w⟫ := (middle R wB wE R.k3 R.k4).elim w1'.trans w3'.trans
  -- the other faces in the view `v`
  have vB : 0 ≤ br (x 5) (x 6) (x 1) v := by
    have : br (x 5) (x 6) (x 1) v = det3 (x 1 - x 5) (x 6 - x 1) v := by simp only [br, det3, PiLp.sub_apply]; ring
    rw [this]; exact c 1
  have vE : br (x 5) (x 6) (x 4) v ≤ 0 := by
    have : br (x 5) (x 6) (x 4) v = -det3 (x 4 - x 6) (x 5 - x 4) v := by simp only [br, det3, PiLp.sub_apply]; ring
    rw [this]; exact neg_nonpos.2 (c 3)
  have v0 : ⟪U 0, v⟫ ≤ 0 := by obtain ⟨m, m0, j⟩ := R.j2; linarith [j v, mul_nonneg m0.le vB]
  have v3 : 0 ≤ ⟪U 3, v⟫ := by obtain ⟨m, m0, j⟩ := R.j5; linarith [j v, mul_nonneg m0.le (neg_nonneg.2 vE)]
  have v1' : 0 ≤ ⟪V 1, v⟫ := by obtain ⟨m, m0, j⟩ := R.k2; linarith [j v, mul_nonneg m0.le vB]
  have v3' : 0 ≤ ⟪V 3, v⟫ := by
    have vA : br (x 5) (x 6) (x 0) v ≤ 0 := by
      obtain ⟨m, m0, j⟩ := R.j1
      by_contra! k
      linarith [j v, mul_pos m0 k]
    obtain ⟨m, m0, j⟩ := R.k1
    obtain ⟨m', m0', j'⟩ := R.k5
    linarith [j v, j' v, mul_nonneg m0.le (neg_nonneg.2 vA), mul_nonneg m0'.le (neg_nonneg.2 vE)]
  have v2' : 0 ≤ ⟪V 2, v⟫ := (middle R vB vE R.k3 R.k4).elim v1'.trans v3'.trans
  have ev : ∀ (ε : ℝ) (n : ℝ³), ⟪n, v + ε • z⟫ = ⟪n, v⟫ + ε * ⟪n, z⟫ := fun ε n => by rw [inner_add_right, real_inner_smul_right]
  have h4 : br (x 5) (x 6) (x 4) z < 0 := by
    obtain ⟨m, m0, h⟩ := R.j5
    by_contra! k
    linarith [h z, mul_nonneg m0.le k, K.a, K.e]
  have cz := quad_pos (by decide) (outline_of (F.cen0 K)) h4
  have key : ∀ f g : ℝ, 0 < f → (∀ ε, 0 < ε → 0 < f + ε * g → 0 < ⟪U 2, v + ε • z⟫ ∨ ⟪U 2, v + ε • z⟫ < 0 ∧ 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) w) →
      IsLocallyRupert (univ.image fun i => L (x i)) := fun f g f0 hf => by
    obtain ⟨ε, ε0, H⟩ := small ![-⟪U 1, v⟫, ⟪U 4, v⟫, ⟪V 0, v⟫, f] ![-⟪U 1, z⟫, ⟪U 4, z⟫, ⟪V 0, z⟫, g] (all4 (neg_pos.2 v1) v4 v0' f0)
    have H0 : 0 < -⟪U 1, v⟫ + ε * -⟪U 1, z⟫ := H 0
    have H1 : 0 < ⟪U 4, v⟫ + ε * ⟪U 4, z⟫ := H 1
    have H2 : 0 < ⟪V 0, v⟫ + ε * ⟪V 0, z⟫ := H 2
    have p : ∀ {n : ℝ³}, 0 ≤ ⟪n, v⟫ → 0 < ⟪n, z⟫ → 0 < ⟪n, v + ε • z⟫ := fun h h' => by rw [ev]; exact add_pos_of_nonneg_of_pos h (mul_pos ε0 h')
    exact strict (v := v + ε • z) F G K s0 s1 hw w2 w3 w1' w2' w3' (by rw [ev]; linarith [mul_pos ε0 (neg_pos.2 K.b)]) (by rw [ev]; linarith) (p v3 K.e) (by rw [ev]; exact H1)
      (by rw [ev]; exact H2) (p v1' K.c') (p v2' K.d') (fun i => by rw [turn_comb]; exact add_nonneg (c i) (mul_pos ε0 (cz i)).le) (hf ε ε0 (H 3)) L
  rcases le_or_gt 0 ⟪U 2, v⟫ with k | k
  · exact key 1 0 one_pos fun ε ε0 _ => .inl (by rw [ev]; exact add_pos_of_nonneg_of_pos k (mul_pos ε0 K.d))
  · exact key (-⟪U 2, v⟫) (-⟪U 2, z⟫) (neg_pos.2 k) fun ε _ h' => .inr ⟨by rw [ev]; linarith, h.resolve_left (not_le.2 k)⟩

/-- The turn of the pentagon at `2`, if the face `125` or `235` is hidden and the face below it is not. -/
theorem turn_two (G : Good x U V) (X : ℝ³) (h : ⟪U 1, X⟫ < 0 ∧ 0 ≤ ⟪V 1, X⟫ ∨ ⟪U 2, X⟫ < 0 ∧ 0 ≤ ⟪V 2, X⟫) : det3 (x 2 - x 1) (x 3 - x 2) X < 0 := by
  have R := G
  obtain ⟨k, m, J⟩ := arm_of R.j3 R.k3
  obtain ⟨κ, κ0, e⟩ := turn_eq R.s2 R.s3 J R.o3
  rw [e]
  refine mul_neg_of_pos_of_neg κ0 ?_
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [J.turn]; linarith [mul_pos J.k0 (neg_pos.2 h), mul_nonneg (sub_pos.2 J.k1).le h']
  · linarith [mul_pos J.k0 (neg_pos.2 h), mul_nonneg (sub_pos.2 J.k1).le h']

/-! ### The views from two vertices to the apexes -/

/-- The view `w` goes from `0` to `5`, and `v` is near the view from `1` to `6`. -/
theorem explicit (F : Faces x U V) (G : Good x U V) (o : 0 ≤ br (x 5) (x 6) (x 4) (x 1 - x 6)) (h1 : 0 ≤ ⟪V 1, x 5 - x 0⟫) (h3 : 0 ≤ ⟪V 3, x 5 - x 0⟫)
    (k4 : 0 < ⟪U 4, x 6 - x 1⟫)
    (h : 0 < ⟪U 2, x 6 - x 1⟫ ∨ (⟪U 2, x 6 - x 1⟫ = 0 ∧ 0 ≤ ⟪U 2, x 6 - x 4⟫) ∨ 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) (x 5 - x 0)) (L : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G
  have f : ∀ X Y, br (x 5) (x 6) X (x 5 - Y) = -br (x 5) (x 6) X (Y - x 6) := fun X Y => by simp only [br, det3, PiLp.sub_apply]; ring
  have h2 : 0 ≤ ⟪V 2, x 5 - x 0⟫ :=
    (middle R (by rw [f, br_anti, neg_neg]; exact R.o1.le) (by rw [f]; exact neg_nonpos.2 R.o5.le) R.k3 R.k4).elim h1.trans h3.trans
  have sp : ∀ n X : ℝ³, ⟪n, x 5 - X⟫ = ⟪n, x 5 - x 6⟫ - ⟪n, X - x 6⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have sq : ∀ n X : ℝ³, ⟪n, x 6 - X⟫ = -⟪n, X - x 6⟫ := fun n X => by rw [← inner_neg_right, neg_sub]
  -- the view around `0`
  obtain ⟨z, K⟩ : ∃ z, Cell (U 4) (U 0) (U 1) (U 2) (U 3) (V 4) (V 0) (V 1) (V 2) (V 3) z := by
    obtain ⟨ε, ε0, H⟩ := small ![1 - ⟪U 1, x 0 - x 6⟫, 1 - ⟪U 2, x 0 - x 6⟫, 1 - ⟪U 3, x 0 - x 6⟫, 1] (fun _ => -1)
      (all4 (sub_pos.2 R.s2.uE) (sub_pos.2 R.s3.uD) (sub_pos.2 R.s4.uC) one_pos)
    have H0 : 0 < 1 - ⟪U 1, x 0 - x 6⟫ + ε * -1 := H 0
    have H1 : 0 < 1 - ⟪U 2, x 0 - x 6⟫ + ε * -1 := H 1
    have H2 : 0 < 1 - ⟪U 3, x 0 - x 6⟫ + ε * -1 := H 2
    have H3 : 0 < 1 + ε * -1 := H 3
    have e : ∀ n : ℝ³, ⟪n, (x 5 - x 0) + ε • (x 6 - x 5)⟫ = ⟪n, x 5 - x 0⟫ - ε * ⟪n, x 5 - x 6⟫ := fun n => by
      rw [inner_add_right, real_inner_smul_right, ← neg_sub (x 5) (x 6), inner_neg_right]; ring
    refine ⟨(x 5 - x 0) + ε • (x 6 - x 5), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [sp, R.s5.ug, R.s5.uB]; linarith
    · rw [sp, R.s1.ug, R.s1.uA]; linarith
    · rw [sp, R.s2.ug]; linarith
    · rw [sp, R.s3.ug]; linarith
    · rw [sp, R.s4.ug]; linarith
    · rw [sp, R.s5.vg, R.s5.vB]; linarith
    · rw [sp, R.s1.vg, R.s1.vA]; linarith
    · rw [R.s2.vg]; linarith
    · rw [R.s3.vg]; linarith
    · rw [R.s4.vg]; linarith
  -- the view near that from `1` to `6`
  have key : ∀ f g : ℝ, 0 < f → (∀ r, 0 < r → 0 < f + r * g → 0 ≤ ⟪U 2, x 6 - x 1⟫ + r * ⟪U 2, x 6 - x 4⟫ ∨ 0 ≤ det3 (x 2 - x 1) (x 3 - x 2) (x 5 - x 0)) →
      IsLocallyRupert (univ.image fun i => L (x i)) := fun f g f0 hf => by
    obtain ⟨r, r0, H⟩ := small ![1, ⟪U 4, x 6 - x 1⟫, f] ![-⟪U 1, x 6 - x 4⟫, ⟪U 4, x 6 - x 4⟫, g] (fun i => by fin_cases i; exacts [one_pos, k4, f0])
    have H1 : 0 < 1 + r * -⟪U 1, x 6 - x 4⟫ := H 0
    have H3 : 0 < ⟪U 4, x 6 - x 1⟫ + r * ⟪U 4, x 6 - x 4⟫ := H 1
    obtain ⟨v, hv⟩ : ∃ v : ℝ³, v = (x 6 - x 1) + r • (x 6 - x 4) := ⟨_, rfl⟩
    have ev : ∀ n : ℝ³, ⟪n, v⟫ = ⟪n, x 6 - x 1⟫ + r * ⟪n, x 6 - x 4⟫ := fun n => by rw [hv, inner_add_right, real_inner_smul_right]
    refine core (v := v) (w := x 5 - x 0) (s := 0) F G K le_rfl zero_le_one (by module) (by rw [sp, R.s4.ug]; linarith [R.s4.uC]) h1 h3
      ?_ (by rw [ev]; exact H3) ?_ ?_ (by rw [ev]; exact hf r r0 (H 2)) L
    · rw [ev, sq _ (x 1), R.s2.uA]; linarith
    · rw [ev, sq, sq, R.s1.vB]; linarith [mul_pos r0 (neg_pos.2 R.s1.vE)]
    · refine all4 ?_ ?_ ?_ ?_
      · change 0 ≤ det3 (x 5 - x 4) (x 1 - x 5) v
        have : det3 (x 5 - x 4) (x 1 - x 5) v = (1 + r) * br (x 5) (x 6) (x 4) (x 1 - x 6) := by
          rw [hv]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact mul_nonneg (by linarith) o
      · change 0 ≤ det3 (x 1 - x 5) (x 6 - x 1) v
        have : det3 (x 1 - x 5) (x 6 - x 1) v = r * br (x 5) (x 6) (x 4) (x 1 - x 6) := by
          rw [hv]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact mul_nonneg r0.le o
      · change 0 ≤ det3 (x 6 - x 1) (x 4 - x 6) v
        have : det3 (x 6 - x 1) (x 4 - x 6) v = 0 := by
          rw [hv]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]
      · change 0 ≤ det3 (x 4 - x 6) (x 5 - x 4) v
        have : det3 (x 4 - x 6) (x 5 - x 4) v = br (x 5) (x 6) (x 4) (x 1 - x 6) := by
          rw [hv]; simp only [br, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this]; exact o
  rcases h with h | ⟨h, h'⟩ | h
  · exact key _ _ h fun r _ h => .inl h.le
  · exact key 1 0 one_pos fun r r0 _ => .inl (by rw [h, zero_add]; exact mul_nonneg r0.le h')
  · exact key 1 0 one_pos fun _ _ _ => .inr h

/-! ### One view and two outlines -/

theorem _root_.MinimalityExtra.twoOutlinesWithACommonViewAreLocallyRupert : TwoOutlinesWithACommonViewAreLocallyRupert := by
  intro n k l x r r' u z hr hr' b b' h h' A ne
  by_contra hL
  have h1 := TripleOfOutlines.product_nonneg (z := z) hr A hL h
  have sub : {u' | HasOutline x u' r' ∧ ∀ i, b' i u' * b' i z ≤ 0} ⊆ {u' | HasOutline x u' r' ∧ ∀ i, 0 ≤ turn x r' i u' * turn x r' i (-z)} := fun w hw => ⟨hw.1, fun i => by
    have := hw.2 i
    have e : turn x r' i (-z) = -turn x r' i z := by rw [← neg_one_smul ℝ z, turn_smul, neg_one_mul]
    rw [e, mul_neg]; exact neg_nonneg.2 this⟩
  have h2 := TripleOfOutlines.product_nonneg hr' A hL (closure_mono sub h')
  rw [map_neg, inner_neg_right, neg_nonneg] at h2
  exact ne (le_antisymm h2 h1)

/-! ### The orientation -/

/-- One may assume that the normals are normalized and that the orientation is positive, for any conclusion `C` that is true for `x` if it is true for `-x`. -/
theorem normalize_to {C : (Fin 7 → ℝ³) → Prop} {H : (Fin 7 → ℝ³) → (Fin 5 → ℝ³) → (Fin 5 → ℝ³) → Prop} (back : ∀ {x}, C (fun i => -x i) → C x)
    (scale : ∀ {x U V} {s t : Fin 5 → ℝ}, (∀ i, 0 < s i) → (∀ i, 0 < t i) → H x U V → H x (fun i => s i • U i) fun i => t i • V i)
    (neg : ∀ {x U V}, H x U V → H (fun i => -x i) (fun i => -U i) fun i => -V i) (key : ∀ {x U V}, Faces x U V → Good x U V → H x U V → C x) (F : Faces x U V) (h : H x U V) : C x := by
  have hU : ∀ i, 0 < ⟪U i, x 5 - x 6⟫ := all5 (off' F.a0 5 6) (off' F.a1 5 6) (off' F.a2 5 6) (off' F.a3 5 6) (off' F.a4 5 6)
  have hV : ∀ i, 0 < -⟪V i, x 5 - x 6⟫ := all5 (neg_pos.2 (off F.b0 5 6)) (neg_pos.2 (off F.b1 5 6)) (neg_pos.2 (off F.b2 5 6)) (neg_pos.2 (off F.b3 5 6)) (neg_pos.2 (off F.b4 5 6))
  have F' : Faces x (fun i => (⟪U i, x 5 - x 6⟫)⁻¹ • U i) fun i => (-⟪V i, x 5 - x 6⟫)⁻¹ • V i :=
    ⟨scale' (hU 0) F.a0, scale' (hU 1) F.a1, scale' (hU 2) F.a2, scale' (hU 3) F.a3, scale' (hU 4) F.a4,
      scale' (hV 0) F.b0, scale' (hV 1) F.b1, scale' (hV 2) F.b2, scale' (hV 3) F.b3, scale' (hV 4) F.b4⟩
  have h' := scale (fun i => inv_pos.2 (hU i)) (fun i => inv_pos.2 (hV i)) h
  rcases good_or F' (fun i => by rw [real_inner_smul_left, inv_mul_cancel₀ (hU i).ne']) (fun i => by rw [real_inner_smul_left, inv_neg, neg_mul, inv_mul_cancel₀ (neg_pos.1 (hV i)).ne]) with G | G
  · exact key F' G h'
  · exact back (key F'.neg G (neg h'))

/-! ### The view from `1` to `5` -/

/-- In the direction from `X` to `6`, the outlines `0 5 2 6` and `0 1 2 6` have opposite turns. Here `X` is `x 0` or `x 2`. -/
theorem common (F : Faces x U V) (G : Good x U V) (o : 0 ≤ br (x 5) (x 6) (x 0) (x 2 - x 6)) (h2 : 0 < ⟪V 2, x 5 - x 1⟫) (h4 : 0 < ⟪V 4, x 5 - x 1⟫) (L : ℝ³ ≃ₗ[ℝ] ℝ³) {X : ℝ³}
    (hX : X = x 0 ∨ X = x 2) (ne : ⟪L (x 5 - x 1), L (X - x 6)⟫ ≠ 0) : IsLocallyRupert (univ.image fun i => L (x i)) := by
  have R := G
  have f5 : ∀ X Y, br (x 5) (x 6) X (x 5 - Y) = -br (x 5) (x 6) X (Y - x 6) := fun X Y => by simp only [br, det3, PiLp.sub_apply]; ring
  have h3 : 0 < ⟪V 3, x 5 - x 1⟫ := (middle R.rot (by rw [f5, br_anti, neg_neg]; exact R.o2.le) (by rw [f5]; exact neg_nonpos.2 R.o1.le) R.k4 R.k5).elim h2.trans_le h4.trans_le
  have sp : ∀ n X : ℝ³, ⟪n, x 5 - X⟫ = ⟪n, x 5 - x 6⟫ - ⟪n, X - x 6⟫ := fun n X => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have g : ∀ n : ℝ³, ⟪n, x 6 - x 5⟫ = -⟪n, x 5 - x 6⟫ := fun n => by rw [← inner_neg_right, neg_sub]
  have n : ∀ {n w : ℝ³}, 0 < ⟪-n, w⟫ → ⟪n, w⟫ < 0 := fun h => by rwa [inner_neg_left, neg_pos] at h
  have u0 : ⟪U 0, x 5 - x 1⟫ = 0 := by rw [sp, R.s1.ug, R.s1.uB, sub_self]
  have u1 : ⟪U 1, x 5 - x 1⟫ = 0 := by rw [sp, R.s2.ug, R.s2.uA, sub_self]
  have v0 : 0 < ⟪-V 0, x 5 - x 1⟫ := by rw [inner_neg_left, sp, R.s1.vg, R.s1.vB]; norm_num
  have v1 : 0 < ⟪-V 1, x 5 - x 1⟫ := by rw [inner_neg_left, sp, R.s2.vg, R.s2.vA]; norm_num
  -- the outline around `1`
  have M : x 5 - x 1 ∈ closure {w | Cell (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4) w} := by
    refine near ![-U 0, -U 1, U 2, U 3, U 4, -V 0, -V 1, V 2, V 3, V 4] _ (x 6 - x 5) (fun i => ?_) fun w h =>
      ⟨n (h 0), n (h 1), h 2, h 3, h 4, n (h 5), n (h 6), h 7, h 8, h 9⟩
    fin_cases i
    exacts [.inr ⟨by change ⟪-U 0, _⟫ = 0; rw [inner_neg_left, u0, neg_zero], by change 0 < ⟪-U 0, _⟫; rw [inner_neg_left, g, R.s1.ug]; norm_num⟩,
      .inr ⟨by change ⟪-U 1, _⟫ = 0; rw [inner_neg_left, u1, neg_zero], by change 0 < ⟪-U 1, _⟫; rw [inner_neg_left, g, R.s2.ug]; norm_num⟩,
      .inl (by change 0 < ⟪U 2, _⟫; rw [sp, R.s3.ug]; linarith [R.s3.uE]), .inl (by change 0 < ⟪U 3, _⟫; rw [sp, R.s4.ug]; linarith [R.s4.uD]),
      .inl (by change 0 < ⟪U 4, _⟫; rw [sp, R.s5.ug]; linarith [R.s5.uC]), .inl v0, .inl v1, .inl h2, .inl h3, .inl h4]
  -- the outline without the apex `5`
  have M' : x 5 - x 1 ∈ closure {w | 0 < ⟪U 0, w⟫ ∧ 0 < ⟪U 1, w⟫ ∧ ⟪V 0, w⟫ < 0 ∧ ⟪V 1, w⟫ < 0 ∧ 0 < ⟪V 2, w⟫ ∧ 0 < ⟪V 4, w⟫} := by
    refine near ![U 0, U 1, -V 0, -V 1, V 2, V 4] _ (x 5 - x 6) (fun i => ?_) fun w h => ⟨h 0, h 1, n (h 2), n (h 3), h 4, h 5⟩
    fin_cases i
    exacts [.inr ⟨u0, by change 0 < ⟪U 0, _⟫; rw [R.s1.ug]; exact one_pos⟩, .inr ⟨u1, by change 0 < ⟪U 1, _⟫; rw [R.s2.ug]; exact one_pos⟩, .inl v0, .inl v1, .inl h2, .inl h4]
  have f : ∀ z, det3 (x 0 - x 6) (x 1 - x 0) z = -(br (x 5) (x 6) (x 0) (x 1 - x 6) * ⟪V 0, z⟫) := fun z => by
    have e : det3 (x 0 - x 6) (x 1 - x 0) z = det3 (x 0 - x 6) (x 1 - x 6) z := by simp only [det3, PiLp.sub_apply]; ring
    have k := br_inner (P := x 5) (Q := x 6) (V 0) (x 0) (x 1) z
    rw [R.s1.vA, R.s1.vB, R.s1.vg] at k
    rw [e]; linarith
  have e0 : 0 < det3 (x 0 - x 6) (x 1 - x 0) (x 2 - x 6) := by rw [f]; linarith [mul_pos R.o1 (neg_pos.2 R.s1.vC)]
  have inj : Function.Injective (![0, 5, 2, 6] : Fin 4 → Fin 7) := by decide
  have inj' : Function.Injective (![0, 1, 2, 6] : Fin 4 → Fin 7) := by decide
  -- the turns in the direction from `X` to `6`
  have t : ∀ i, 0 ≤ turn (k := 1) x ![0, 5, 2, 6] i (x 6 - X) := by
    have e : ∀ {p : ℝ}, (p = 0 ∨ p = br (x 5) (x 6) (x 0) (x 2 - x 6)) → 0 ≤ p := by rintro p (rfl | rfl); exacts [le_rfl, o]
    rcases hX with rfl | rfl
    · exact all4 (e (.inr (by change det3 (x 5 - x 0) (x 2 - x 5) (x 6 - x 0) = _; simp only [br, det3, PiLp.sub_apply]; ring)))
        (e (.inr (by change det3 (x 2 - x 5) (x 6 - x 2) (x 6 - x 0) = _; simp only [br, det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 0 - x 6) (x 5 - x 0) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
    · exact all4 (e (.inr (by change det3 (x 5 - x 0) (x 2 - x 5) (x 6 - x 2) = _; simp only [br, det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 2 - x 5) (x 6 - x 2) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inr (by change det3 (x 0 - x 6) (x 5 - x 0) (x 6 - x 2) = _; simp only [br, det3, PiLp.sub_apply]; ring)))
  have t' : ∀ i, turn (k := 1) x ![0, 1, 2, 6] i (x 6 - X) ≤ 0 := by
    have e : ∀ {p : ℝ}, (p = 0 ∨ p = -det3 (x 0 - x 6) (x 1 - x 0) (x 2 - x 6)) → p ≤ 0 := by rintro p (rfl | rfl); exacts [le_rfl, neg_nonpos.2 e0.le]
    rcases hX with rfl | rfl
    · exact all4 (e (.inr (by change det3 (x 1 - x 0) (x 2 - x 1) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inr (by change det3 (x 2 - x 1) (x 6 - x 2) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 0 - x 6) (x 1 - x 0) (x 6 - x 0) = _; simp only [det3, PiLp.sub_apply]; ring)))
    · exact all4 (e (.inr (by change det3 (x 1 - x 0) (x 2 - x 1) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 2 - x 1) (x 6 - x 2) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inl (by change det3 (x 6 - x 2) (x 0 - x 6) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
        (e (.inr (by change det3 (x 0 - x 6) (x 1 - x 0) (x 6 - x 2) = _; simp only [det3, PiLp.sub_apply]; ring)))
  refine twoOutlinesWithACommonViewAreLocallyRupert 7 1 1 x ![0, 5, 2, 6] ![0, 1, 2, 6] (x 5 - x 1) (x 6 - X) inj inj' (closure_mono (fun w K => ?_) M) (closure_mono (fun w h => ?_) M') L ?_
  · have K : Cell (U 0) (U 1) (U 2) (U 3) (U 4) (V 0) (V 1) (V 2) (V 3) (V 4) w := K
    have O := outline_of (F.cen1 K)
    have hA : br (x 5) (x 6) (x 0) w < 0 := by
      obtain ⟨m, m0, j⟩ := R.j1
      by_contra! k
      linarith [j w, mul_nonneg m0.le k, K.a, K.e]
    exact ⟨O, fun i => mul_nonneg (quad_pos inj O hA i).le (t i)⟩
  · obtain ⟨a0, a1, b0, b1, b2, b4⟩ := h
    have O : HasOutline x w ![0, 1, 2, 6] := ⟨by rintro rfl; simp at a0, all4 (sd F.a0 F.b0 (mul_neg_of_pos_of_neg a0 b0)) (sd F.a1 F.b1 (mul_neg_of_pos_of_neg a1 b1))
      (sd F.b1 F.b2 (mul_neg_of_neg_of_pos b1 b2)) (sd F.b4 F.b0 (mul_neg_of_pos_of_neg b4 b0))⟩
    have p : 0 < turn (k := 1) x ![0, 1, 2, 6] 3 w := by
      change 0 < det3 (x 0 - x 6) (x 1 - x 0) w
      rw [f]; linarith [mul_pos R.o1 (neg_pos.2 b0)]
    exact ⟨O, fun i => mul_nonpos_of_nonneg_of_nonpos ((signs (k := 1) inj' O 3).1 p i).le (t' i)⟩
  · rwa [← neg_sub X, map_neg, inner_neg_right, neg_ne_zero]

/-! ### The theorems -/

theorem nonpos_sm {n y : ℝ³} {r : ℝ} (h : 0 < r) (h' : ⟪n, y⟫ ≤ 0) : ⟪r • n, y⟫ ≤ 0 := by rw [sm]; exact mul_nonpos_of_nonneg_of_nonpos h.le h'
theorem neg_sm {n y : ℝ³} {r : ℝ} (h : 0 < r) (h' : ⟪n, y⟫ < 0) : ⟪r • n, y⟫ < 0 := by rw [sm]; exact mul_neg_of_pos_of_neg h h'

theorem det3_neg (X Y Z W T : ℝ³) : det3 (-X - -Y) (-Z - -W) (-T) = -det3 (X - Y) (Z - W) T := by simp only [det3, PiLp.sub_apply, PiLp.neg_apply]; ring

/-- In the view `z`, the quadrilateral around `0` turns to the left, if the face `015` is hidden. -/
theorem quad_view (F : Faces x U V) (G : Good x U V) (O : HasOutline x z ![4, 5, 1, 6]) (h : ⟪U 0, z⟫ < 0) (i : Fin 4) : 0 < turn (k := 1) x ![4, 5, 1, 6] i z := by
  have R := G
  have C := cen_of O
  have u4 : ⟪U 4, z⟫ < 0 := neg_of_mul_pos_left (agree C.u0 C.bp.symm C.dp.symm 0 F.a4 F.a0) h.le
  refine quad_pos (by decide) O ?_ i
  obtain ⟨m, m0, j⟩ := R.j5
  by_contra! k
  have u3 : ⟪U 3, z⟫ < 0 := by linarith [j z, mul_nonneg m0.le k]
  have := opposite F.inj C.neg.bp 3 0 F.a3 F.a4 (F0 := by rw [inner_neg_right]; exact neg_pos.2 u3)
  rw [inner_neg_right] at this
  linarith

/-- The hypotheses of `BipyramidWithAnOutlineWithOneApexIsLocallyRupert`. -/
structure Hyp (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (z v T : ℝ³) : Prop where
  O : HasOutline x z ![4, 5, 1, 6]
  z0 : ⟪U 0, z⟫ < 0
  v1 : ⟪U 1, v⟫ < 0
  v4 : 0 < ⟪U 4, v⟫
  v0' : 0 < ⟪V 0, v⟫
  c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i z * turn (k := 1) x ![4, 5, 1, 6] i v
  hT : T ∈ segment ℝ (x 5) (x 1)
  w3 : 0 ≤ ⟪U 3, T - x 0⟫
  w1' : 0 ≤ ⟪V 1, T - x 0⟫
  w3' : 0 ≤ ⟪V 3, T - x 0⟫
  t : 0 ≤ ⟪U 2, v⟫ ∨ det3 (x 2 - x 1) (x 3 - x 2) v * det3 (x 2 - x 1) (x 3 - x 2) (T - x 0) ≤ 0

theorem Hyp.scale {T : ℝ³} {s t : Fin 5 → ℝ} (s0 : ∀ i, 0 < s i) (t0 : ∀ i, 0 < t i) (H : Hyp x U V z v T) : Hyp x (fun i => s i • U i) (fun i => t i • V i) z v T :=
  ⟨H.O, neg_sm (s0 0) H.z0, neg_sm (s0 1) H.v1, pos_sm (s0 4) H.v4, pos_sm (t0 0) H.v0', H.c, H.hT, nonneg_sm (s0 3) H.w3, nonneg_sm (t0 1) H.w1', nonneg_sm (t0 3) H.w3',
    H.t.imp_left (nonneg_sm (s0 2))⟩

theorem Hyp.neg {T : ℝ³} (H : Hyp x U V z v T) : Hyp (fun i => -x i) (fun i => -U i) (fun i => -V i) (-z) (-v) (-T) := by
  have m : ∀ (i : Fin 4) (y : ℝ³), turn (k := 1) (fun i => -x i) ![4, 5, 1, 6] i (-y) = -turn (k := 1) x ![4, 5, 1, 6] i y := fun i y => det3_neg _ _ _ _ _
  refine ⟨outline_map (LinearEquiv.neg ℝ) H.O, ?_, ?_, ?_, ?_, fun i => by rw [m, m, neg_mul_neg]; exact H.c i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_neg_neg]; exact H.z0
  · rw [inner_neg_neg]; exact H.v1
  · rw [inner_neg_neg]; exact H.v4
  · rw [inner_neg_neg]; exact H.v0'
  · obtain ⟨p, q, hp, hq, pq, rfl⟩ := H.hT
    exact ⟨p, q, hp, hq, pq, by module⟩
  · rw [nn]; exact H.w3
  · rw [nn]; exact H.w1'
  · rw [nn]; exact H.w3'
  · rw [inner_neg_neg, det3_neg, show -T - -x 0 = -(T - x 0) by module, det3_neg, neg_mul_neg]; exact H.t

theorem _root_.MinimalityExtra.bipyramidWithAnOutlineWithOneApexIsLocallyRupert : BipyramidWithAnOutlineWithOneApexIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 r b t z v O z0 v1 v4 v0' c T hT w3 w1' w3' h L
  refine normalize (H := fun x U V => ∃ z v T, Hyp x U V z v T) (fun s0 t0 ⟨z, v, T, H⟩ => ⟨z, v, T, H.scale s0 t0⟩) (fun ⟨z, v, T, H⟩ => ⟨-z, -v, -T, H.neg⟩)
    (fun {x U V} F G ⟨z, v, T, H⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨z, v, T, O, z0, v1, v4, v0', c, hT, w3, w1', w3', h⟩ L
  obtain ⟨_, K⟩ := F.cell0 (cen_of H.O)
  have hT := H.hT
  rw [segment_eq_image] at hT
  obtain ⟨s, ⟨s0, s1⟩, e⟩ := hT
  have c : ∀ i, 0 ≤ turn (k := 1) x ![4, 5, 1, 6] i v := fun i => nonneg_of_mul_nonneg_right (H.c i) (quad_view F G H.O H.z0 i)
  refine core F G K s0 s1 (by rw [← e]; module) H.w3 H.w1' H.w3' H.v1 H.v4 H.v0' c (H.t.imp_right fun h => ?_) L
  have n := turn_two G v (.inl ⟨H.v1, by
    have : 0 ≤ br (x 5) (x 6) (x 1) v := by
      have e : br (x 5) (x 6) (x 1) v = det3 (x 1 - x 5) (x 6 - x 1) v := by simp only [br, det3, PiLp.sub_apply]; ring
      rw [e]; exact c 1
    obtain ⟨m, m0, j⟩ := G.k2
    linarith [j v, mul_nonneg m0.le this, H.v0']⟩)
  by_contra! k
  linarith [mul_pos_of_neg_of_neg n k]

theorem _root_.MinimalityExtra.bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert : BipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o t h h1 h3 k4 k L
  refine normalize (H := fun x U V => 0 ≤ O x 1 0 * O x 1 4 ∧ (0 ≤ ⟪V 1, x 5 - x 0⟫ ∧ 0 ≤ ⟪V 3, x 5 - x 0⟫) ∧ 0 < ⟪U 4, x 6 - x 1⟫ ∧
      (0 < ⟪U 2, x 6 - x 1⟫ ∨ (⟪U 2, x 6 - x 1⟫ = 0 ∧ 0 ≤ ⟪U 2, x 6 - x 4⟫) ∨ det3 (x 2 - x 1) (x 3 - x 2) (x 6 - x 1) * det3 (x 2 - x 1) (x 3 - x 2) (x 5 - x 0) ≤ 0))
    (fun s0 t0 ⟨h, ⟨h1, h3⟩, k4, k⟩ => ⟨h, ⟨nonneg_sm (t0 1) h1, nonneg_sm (t0 3) h3⟩, pos_sm (s0 4) k4,
      k.imp (pos_sm (s0 2)) (Or.imp_left fun k => ⟨by rw [sm, k.1, mul_zero], nonneg_sm (s0 2) k.2⟩)⟩)
    (fun {x U V} ⟨h, ⟨h1, h3⟩, k4, k⟩ => ⟨by rw [O_neg, O_neg, neg_mul_neg]; exact h, ⟨by rw [nn]; exact h1, by rw [nn]; exact h3⟩, by rw [nn]; exact k4, by
      rw [nn, nn, ← neg_sub' (x 6), ← neg_sub' (x 5), det3_neg, det3_neg, neg_mul_neg]; exact k⟩)
    (fun {x U V} F G ⟨h, ⟨h1, h3⟩, k4, k⟩ L => ?_) ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨h, ⟨h1, h3⟩, k4, k⟩ L
  have R := G
  refine explicit F G ?_ h1 h3 k4 (k.imp_right (Or.imp_right fun h => ?_)) L
  · rw [O, O, o_eq, o_eq, neg_mul_neg, br_anti (x 1) (x 0), br_anti (x 1) (x 4), neg_mul_neg] at h
    exact nonneg_of_mul_nonneg_right h G.o1
  · have sq : ∀ n X : ℝ³, ⟪n, x 6 - X⟫ = -⟪n, X - x 6⟫ := fun n X => by rw [← inner_neg_right, neg_sub]
    have n := turn_two G (x 6 - x 1) (.inl ⟨by rw [sq, R.s2.uA]; norm_num, by rw [sq, R.s2.vA, neg_zero]⟩)
    by_contra! k
    linarith [mul_pos_of_neg_of_neg n k]

theorem _root_.MinimalityExtra.bipyramidWithAnEdgeThatIsNotPerpendicularIsLocallyRupert : BipyramidWithAnEdgeThatIsNotPerpendicularIsLocallyRupert := by
  intro x U V a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 o h h2 h4
  refine normalize_to (C := fun x => ∀ L : ℝ³ ≃ₗ[ℝ] ℝ³, ⟪L (x 5 - x 1), L (x 0 - x 6)⟫ ≠ 0 ∨ ⟪L (x 5 - x 1), L (x 2 - x 6)⟫ ≠ 0 → IsLocallyRupert (univ.image fun i => L (x i)))
    (H := fun x _ V => 0 ≤ O x 0 1 * O x 0 2 ∧ 0 < ⟪V 2, x 5 - x 1⟫ ∧ 0 < ⟪V 4, x 5 - x 1⟫) (fun {x} h L k => ?_) (fun _ t0 ⟨h, h2, h4⟩ => ⟨h, pos_sm (t0 2) h2, pos_sm (t0 4) h4⟩)
    (fun {x U V} ⟨h, h2, h4⟩ => ⟨by rw [O_neg, O_neg, neg_mul_neg]; exact h, by rw [nn]; exact h2, by rw [nn]; exact h4⟩) (fun {x U V} F G ⟨h, h2, h4⟩ L k => ?_)
    ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4⟩ ⟨h, h2, h4⟩
  · have e : ∀ X Y : ℝ³, ((LinearEquiv.neg ℝ).trans L) (-X - -Y) = L (X - Y) := fun X Y => by
      rw [LinearEquiv.trans_apply, LinearEquiv.neg_apply]; congr 1; module
    simpa using h ((LinearEquiv.neg ℝ).trans L) (by rw [e, e, e]; exact k)
  · rw [O, O, o_eq, o_eq, neg_mul_neg] at h
    have o := nonneg_of_mul_nonneg_right h G.o1
    exact k.elim (common F G o h2 h4 L (.inl rfl)) (common F G o h2 h4 L (.inr rfl))

/-! ### Examples -/

local macro "face" d:ident : tactic => `(tactic| (intro j; fin_cases j <;> simp [$d:ident, PiLp.inner_apply, Fin.sum_univ_three, -inner_self_eq_norm_sq_to_K] <;> norm_num))

/-- The hypotheses of `BipyramidWithAnOutlineWithOneApexIsLocallyRupert` hold for this solid. -/
noncomputable def exA : Fin 7 → ℝ³ := ![!₂[2, 2, 0], !₂[2, -2, 0], !₂[0, -2, 0], !₂[-1, 0, 0], !₂[-1, 1, 0], !₂[0, 0, 2], !₂[0, 0, -1]]
/-- The outer normals of `exA` at the apex `5`. -/
noncomputable def exAU : Fin 5 → ℝ³ := ![!₂[1, 0, 1], !₂[0, -1, 1], !₂[-2, -1, 1], !₂[-2, 0, 1], !₂[-1, 3, 2]]
/-- The outer normals of `exA` at the apex `6`. -/
noncomputable def exAV : Fin 5 → ℝ³ := ![!₂[1, 0, -2], !₂[0, -1, -2], !₂[-2, -1, -2], !₂[-1, 0, -1], !₂[-1, 3, -4]]

theorem exA_faces : Faces exA exAU exAV := by
  refine ⟨outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 1 ?_, outer_of 4 ?_⟩ <;> simp only [exAU, exAV] <;> face exA

theorem exA_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exA i)) := by
  have F := exA_faces
  have K : Cell (exAU 4) (exAU 0) (exAU 1) (exAU 2) (exAU 3) (exAV 4) (exAV 0) (exAV 1) (exAV 2) (exAV 3) !₂[-4, -4, -1] := by
    constructor <;> simp [exAU, exAV, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  refine bipyramidWithAnOutlineWithOneApexIsLocallyRupert exA exAU exAV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 !₂[-4, -4, -1] !₂[-3, 3, -4] (outline_of (F.cen0 K)) K.b
    ?_ ?_ ?_ (fun i => ?_) !₂[1, -1, 1] ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ ?_ ?_ ?_ (.inr ?_) L
  on_goal 4 => fin_cases i
  on_goal 8 => ext i; fin_cases i
  all_goals simp [exA, exAU, exAV, det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- The hypotheses of `BipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert` hold for this solid, with the last of the three conditions. -/
noncomputable def exB : Fin 7 → ℝ³ := ![!₂[1, -1, 0], !₂[2, 2, -2], !₂[1, 2, -1], !₂[-1, 0, 0], !₂[-1, -1, 0], !₂[0, 0, 2], !₂[0, 0, -2]]
/-- The outer normals of `exB` at the apex `5`. -/
noncomputable def exBU : Fin 5 → ℝ³ := ![!₂[2, 0, 1], !₂[1, 1, 1], !₂[-4, 5, 2], !₂[-2, 0, 1], !₂[0, -2, 1]]
/-- The outer normals of `exB` at the apex `6`. -/
noncomputable def exBV : Fin 5 → ℝ³ := ![!₂[1, -1, -1], !₂[-1, 1, -1], !₂[-4, 3, -2], !₂[-2, 0, -1], !₂[0, -2, -1]]

theorem exB_faces : Faces exB exBU exBV := by
  refine ⟨outer_of 2 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 2 ?_, outer_of 2 ?_⟩ <;> simp only [exBU, exBV] <;> face exB

/-- The face `235` is hidden in the view from `1` to `6`. -/
theorem exB_hidden : ⟪exBU 2, exB 6 - exB 1⟫ < 0 := by simp [exB, exBU, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

theorem exB_isLocallyRupert (L : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => L (exB i)) := by
  have F := exB_faces
  refine bipyramidWithViewsFromNeighborsToTheApexesIsLocallyRupert exB exBU exBV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ ?_ ?_ (.inr (.inr ?_)) L <;>
    simp [exB, exBU, exBV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

/-- The hypotheses of `BipyramidWithAnEdgeThatIsNotPerpendicularIsLocallyRupert` hold for this solid. -/
noncomputable def exC : Fin 7 → ℝ³ := ![!₂[2, 0, 0], !₂[1, -2, 1], !₂[-1, -1, 0], !₂[-1, 1, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]
/-- The outer normals of `exC` at the apex `5`. -/
noncomputable def exCU : Fin 5 → ℝ³ := ![!₂[2, 1, 4], !₂[-2, -1, 3], !₂[-1, 0, 1], !₂[0, 1, 1], !₂[1, 2, 2]]
/-- The outer normals of `exC` at the apex `6`. -/
noncomputable def exCV : Fin 5 → ℝ³ := ![!₂[2, -3, -4], !₂[0, -1, -1], !₂[-1, 0, -1], !₂[0, 1, -1], !₂[1, 2, -2]]

theorem exC_faces : Faces exC exCU exCV := by
  refine ⟨outer_of 4 ?_, outer_of 3 ?_, outer_of 1 ?_, outer_of 1 ?_, outer_of 2 ?_, outer_of 4 ?_, outer_of 1 ?_, outer_of 1 ?_, outer_of 1 ?_, outer_of 2 ?_⟩ <;> simp only [exCU, exCV] <;> face exC

theorem exC_isLocallyRupert : IsLocallyRupert (univ.image exC) := by
  have F := exC_faces
  refine bipyramidWithAnEdgeThatIsNotPerpendicularIsLocallyRupert exC exCU exCV F.a0 F.a1 F.a2 F.a3 F.a4 F.b0 F.b1 F.b2 F.b3 F.b4 ?_ ?_ ?_ (LinearEquiv.refl ℝ ℝ³) (.inl ?_) <;>
    simp [exC, exCV, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.OutlineWithOneApex
