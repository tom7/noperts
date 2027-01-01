module

public import MinimalityExtra
public import MinimalityExtra.SymmetricBipyramid
public import MinimalityExtra.QuadrilateralTwoSides
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.PentagonalBipyramid.Statements1

/-!
# The five radii of a bipyramid over a pentagon

Proof of `BipyramidWithSplitRadiiLocally`. The ring is `0 1 2 3 4` and the apexes are `5` and `6`. We look perpendicular to the plane
`5 6 0`. There the vertices `1`, `2` are above this plane and `3`, `4` are below it, and `0`, `5`, `6` have the same height.

The outline of a generic view next to this one is not listed. We only use the relation `Rim x w i j`: the side `i j` of the shadow goes from `i`
to `j`, with all other points to the left. `C x w i` tells on which side of the line `56` the point `i` is, on the screen. A path of the outline enters `5`
from the negative side and leaves it to the positive side, and conversely for `6` (`Rim.to5` etc.). The rest is combinatorial:
* `unimodal_one`: `0`, `1`, `2` are on one side of the line `56` and `3`, `4` on the other. The tilt puts `0` above `5` and `6`.
* `unimodal_two`: `0` is on one side, and `1`, `2`, `3`, `4` are on the other. The tilt puts `0` between `5` and `6`. Which of them is on top depends on
  the outline: `2 3` must not be a side of the outline in the wrong direction (`apex_choice`).
In both cases at most one corner of the outline is higher than its two neighbors, for every generic view close to this tilt. So faces that are
edge-on at the first view do no harm.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.RadiiWall

open MinimalityExtra.SymmetricTricapped (Face Edge convexIndependent_of_vertex)
open MinimalityExtra.HalfTurn (bfs Diag not_edge_of_diag exists_coord)
open MinimalityExtra.SymmetricBipyramid (not_edge_apexes vertex lin_sub)
open Minimality.EdgeShadow Minimality.TwoSides
open Minimality.TricappedViews (inner3)

/-! ### Areas on the screen -/

/-- Twice the area of the image of the triangle `i j k` at the view `w`, with sign. -/
noncomputable def A (x : Fin 7 → ℝ³) (w : ℝ³) (i j k : Fin 7) : ℝ := Minimality.det3 (x j - x i) (x k - x i) w

/-- On which side of the line `56` is the image of `i`? -/
noncomputable def C (x : Fin 7 → ℝ³) (w : ℝ³) (i : Fin 7) : ℝ := A x w 6 5 i

/-- `i j` is a side of the shadow, with all other points to the left. -/
def Rim (x : Fin 7 → ℝ³) (w : ℝ³) (i j : Fin 7) : Prop := i ≠ j ∧ ∀ k, k ≠ i → k ≠ j → 0 < A x w i j k

variable {x : Fin 7 → ℝ³} {w : ℝ³}

theorem A_cyc (i j k : Fin 7) : A x w i j k = A x w j k i := by
  simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem A_swap (i j k : Fin 7) : A x w i j k = -A x w j i k := by
  simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem A_left (i j : Fin 7) : A x w i j i = 0 := by
  simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem A_right (i j : Fin 7) : A x w i j j = 0 := by
  simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem A_smul (r : ℝ) (i j k : Fin 7) : A x (r • w) i j k = r * A x w i j k := by
  simp only [A, Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

theorem A_sum (i a b c : Fin 7) : A x w i b c + A x w i c a + A x w i a b = A x w a b c := by
  simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem cramer (P Q R E w : ℝ³) : Minimality.det3 Q R w * Minimality.det3 E P w + Minimality.det3 R P w * Minimality.det3 E Q w +
    Minimality.det3 P Q w * Minimality.det3 E R w = 0 := by
  simp only [Minimality.det3_expand]; ring

theorem A_rel (i z a b c : Fin 7) : A x w i b c * A x w i z a + A x w i c a * A x w i z b + A x w i a b * A x w i z c = 0 :=
  cramer _ _ _ _ _

theorem C_sub (a i : Fin 7) : C x w a - C x w i = Minimality.det3 (x 5 - x 6) (x a - x i) w := by
  simp only [C, A, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem C_rel (i a b c : Fin 7) : A x w i b c * (C x w a - C x w i) + A x w i c a * (C x w b - C x w i) +
    A x w i a b * (C x w c - C x w i) = 0 := by
  simp only [C_sub]; exact cramer _ _ _ _ _

theorem C5 : C x w 5 = 0 := A_right _ _
theorem C6 : C x w 6 = 0 := A_left _ _

/-! ### Sides of the shadow -/

theorem Rim.nonneg {i j : Fin 7} (h : Rim x w i j) (k : Fin 7) : 0 ≤ A x w i j k := by
  by_cases h1 : k = i
  · rw [h1, A_left]
  by_cases h2 : k = j
  · rw [h2, A_right]
  exact (h.2 k h1 h2).le

theorem Rim.not_swap {i j : Fin 7} (h : Rim x w i j) (h' : Rim x w j i) : False := by
  obtain ⟨k, h1, h2⟩ := (by decide : ∀ i j : Fin 7, ∃ k, k ≠ i ∧ k ≠ j) i j
  have a := h.2 k h1 h2
  have b := h'.2 k h2 h1
  rw [A_swap] at a
  linarith

theorem Rim.pred_unique {a b c : Fin 7} (h : Rim x w a c) (h' : Rim x w b c) : a = b := by
  by_contra hne
  have a1 := h.2 b (Ne.symm hne) h'.1
  have a2 := h'.2 a hne h.1
  rw [A_cyc] at a1
  rw [A_swap] at a2
  linarith

theorem Rim.succ_unique {a b c : Fin 7} (h : Rim x w a b) (h' : Rim x w a c) : b = c := by
  by_contra hne
  have a1 := h.2 c h'.1.symm (Ne.symm hne)
  have a2 := h'.2 b h.1.symm hne
  rw [← A_cyc, A_swap] at a1
  linarith

/-- A point inside a triangle is not a corner of the shadow. -/
theorem not_rim_of_inside {i a b c : Fin 7} (h1 : 0 < A x w i b c) (h2 : 0 < A x w i c a) (h3 : 0 < A x w i a b) (z : Fin 7) :
    ¬ Rim x w i z := by
  intro h
  have r := A_rel (x := x) (w := w) i z a b c
  have p1 := mul_nonneg h1.le (h.nonneg a)
  have p2 := mul_nonneg h2.le (h.nonneg b)
  have p3 := mul_nonneg h3.le (h.nonneg c)
  have ai : a ≠ i := by rintro rfl; rw [A_left] at h2; exact lt_irrefl _ h2
  have bi : b ≠ i := by rintro rfl; rw [A_left] at h3; exact lt_irrefl _ h3
  have ab : a ≠ b := by rintro rfl; rw [A_right] at h3; exact lt_irrefl _ h3
  by_cases hz : a = z
  · have := mul_pos h2 (h.2 b bi (hz ▸ ab.symm)); linarith
  · have := mul_pos h1 (h.2 a ai hz); linarith

/-! ### Edges of the solid -/

/-- The function `y ↦ ⟪N, y⟫ - c`. -/
noncomputable def aff (N : ℝ³) (c : ℝ) : ℝ³ →ᵃ[ℝ] ℝ := (innerₗ ℝ³ N).toAffineMap - AffineMap.const ℝ ℝ³ c

theorem aff_apply (N y : ℝ³) (c : ℝ) : aff N c y = ⟪N, y⟫ - c := by simp [aff]

theorem edge_of_normal {N : ℝ³} {i j : Fin 7} (h : ∀ k, ⟪N, x k - x i⟫ ≤ 0) (hj : ⟪N, x j - x i⟫ = 0) (hl : ∃ l, ⟪N, x l - x i⟫ < 0) :
    Edge x i j := by
  have e : ∀ k, aff N ⟪N, x i⟫ (x k) = ⟪N, x k - x i⟫ := fun k => by rw [aff_apply, inner_sub_right]
  refine ⟨aff N ⟪N, x i⟫, fun k => by rw [e]; exact h k, by rw [e]; simp, by rw [e]; exact hj, ?_⟩
  obtain ⟨l, hl⟩ := hl
  exact ⟨l, by rwa [e]⟩

theorem det3_eq_inner (a b c : ℝ³) : Minimality.det3 a b c = ⟪cross c a, b⟫ := by
  simp [Minimality.det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem Rim.edge {i j : Fin 7} (h : Rim x w i j) : Edge x i j := by
  have e : ∀ k, ⟪-cross w (x j - x i), x k - x i⟫ = -A x w i j k := fun k => by rw [inner_neg_left, A, det3_eq_inner]
  refine edge_of_normal (N := -cross w (x j - x i)) (fun k => ?_) ?_ ?_
  · rw [e]; linarith [h.nonneg k]
  · rw [e, A_right, neg_zero]
  · obtain ⟨k, h1, h2⟩ := (by decide : ∀ i j : Fin 7, ∃ k, k ≠ i ∧ k ≠ j) i j
    exact ⟨k, by rw [e]; linarith [h.2 k h1 h2]⟩

theorem Edge.symm {i j : Fin 7} : Edge x i j → Edge x j i := fun ⟨φ, h, hi, hj, hl⟩ => ⟨φ, h, hj, hi, hl⟩

/-- Not all points are on one side of a plane through `5` and `6`. -/
theorem not_one_side (H : ∀ f ∈ bfs, Face x f) {N : ℝ³} (h5 : ⟪N, x 5 - x 6⟫ = 0) (h : ∀ k, 0 ≤ ⟪N, x k - x 6⟫) {l : Fin 7}
    (hl : 0 < ⟪N, x l - x 6⟫) : False := by
  refine not_edge_apexes H (Edge.symm (edge_of_normal (N := -N) (fun k => ?_) ?_ ⟨l, ?_⟩))
  · rw [inner_neg_left]; linarith [h k]
  · rw [inner_neg_left, h5, neg_zero]
  · rw [inner_neg_left]; linarith

theorem Rim.not_diag (H : ∀ f ∈ bfs, Face x f) {i j : Fin 7} (h : Rim x w i j) : ¬ Diag i j := fun hd => not_edge_of_diag H hd h.edge

theorem Rim.to5 (H : ∀ f ∈ bfs, Face x f) {a : Fin 7} (h : Rim x w a 5) : C x w a < 0 := by
  have ne : a ≠ 6 := by rintro rfl; exact not_edge_apexes H (Edge.symm h.edge)
  have := h.2 6 ne.symm (by decide)
  rw [A_cyc, A_swap] at this
  exact neg_pos.1 this

theorem Rim.from5 (H : ∀ f ∈ bfs, Face x f) {a : Fin 7} (h : Rim x w 5 a) : 0 < C x w a := by
  have ne : a ≠ 6 := by rintro rfl; exact not_edge_apexes H h.edge
  have := h.2 6 (by decide) ne.symm
  rwa [← A_cyc] at this

theorem Rim.to6 (H : ∀ f ∈ bfs, Face x f) {a : Fin 7} (h : Rim x w a 6) : 0 < C x w a := by
  have ne : a ≠ 5 := by rintro rfl; exact not_edge_apexes H h.edge
  have := h.2 5 ne.symm (by decide)
  rwa [A_cyc] at this

theorem Rim.from6 (H : ∀ f ∈ bfs, Face x f) {a : Fin 7} (h : Rim x w 6 a) : C x w a < 0 := by
  have ne : a ≠ 5 := by rintro rfl; exact not_edge_apexes H (Edge.symm h.edge)
  have := h.2 5 (by decide) ne.symm
  rw [← A_cyc, A_swap] at this
  exact neg_pos.1 this

/-- If both apexes are to the left of the edge `i j`, then `i j` is a side of the shadow. -/
theorem rim_of_apexes (H : ∀ f ∈ bfs, Face x f) {i j : Fin 7} (F5 : {i, j, 5} ∈ bfs) (F6 : {i, j, 6} ∈ bfs)
    (hd : i ≠ j ∧ i ≠ 5 ∧ i ≠ 6 ∧ j ≠ 5 ∧ j ≠ 6) (hx : Function.Injective x) (h5 : 0 < A x w i j 5) (h6 : 0 < A x w i j 6) : Rim x w i j := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hd
  obtain ⟨φ, p⟩ := H _ F5
  obtain ⟨ψ, q⟩ := H _ F6
  have pi := (p i).1 (by simp)
  have pj := (p j).1 (by simp)
  have p5 := (p 5).1 (by simp)
  have p6 := (p 6).2 (by simp [n3.symm, n5.symm])
  have qi := (q i).1 (by simp)
  have qj := (q j).1 (by simp)
  have q6 := (q 6).1 (by simp)
  have q5 := (q 5).2 (by simp [n2.symm, n4.symm])
  have hdet : Minimality.det3 (x j - x i) (x 5 - x i) (x 6 - x i) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have g1 := congrArg φ.linear hc
    have g2 := congrArg ψ.linear hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, lin_sub, pi, pj, p5, qi, qj, q6, sub_zero, mul_zero, zero_add, add_zero] at g1 g2
    have c2 := (mul_eq_zero.1 g1).resolve_right p6.ne
    have c1 := (mul_eq_zero.1 g2).resolve_right q5.ne
    rw [c1, c2, zero_smul, zero_smul, add_zero, add_zero] at hc
    have c0 := (smul_eq_zero.1 hc).resolve_right (sub_ne_zero.2 fun h => n1 (hx h).symm)
    intro k; fin_cases k
    exacts [c0, c1, c2]
  refine ⟨n1, fun k ki kj => ?_⟩
  by_cases k5 : k = 5
  · rwa [k5]
  by_cases k6 : k = 6
  · rwa [k6]
  obtain ⟨r, s, t, e⟩ := exists_coord hdet (x k - x i)
  have g1 := congrArg φ.linear e
  have g2 := congrArg ψ.linear e
  simp only [map_add, map_smul, smul_eq_mul, lin_sub, pi, pj, p5, qi, qj, q6, sub_zero, mul_zero, zero_add, add_zero] at g1 g2
  have pk := (p k).2 (by simp [ki, kj, k5])
  have qk := (q k).2 (by simp [ki, kj, k6])
  have ht : 0 < t := by by_contra hc; nlinarith only [p6, g1, pk, hc]
  have hs : 0 < s := by by_contra hc; nlinarith only [q5, g2, qk, hc]
  have : A x w i j k = s * A x w i j 5 + t * A x w i j 6 := by
    unfold A; rw [e]
    simp only [Minimality.det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this]; positivity

/-- If `1` and `2` are on the same side of the line `56`, and both are corners of the shadow, then they are neighbors. -/
theorem adjacent (H : ∀ f ∈ bfs, Face x f) (hx : Function.Injective x) (hg : A x w 1 2 5 ≠ 0 ∧ A x w 1 2 6 ≠ 0)
    (hC : 0 < C x w 1 * C x w 2) {y z : Fin 7} (h1 : Rim x w 1 y) (h2 : Rim x w 2 z) : Rim x w 1 2 ∨ Rim x w 2 1 := by
  have e1 : A x w 1 5 6 = -C x w 1 := by rw [A_cyc, A_swap]; rfl
  have e1' : A x w 1 6 5 = C x w 1 := by rw [A_cyc]; rfl
  have e2 : A x w 2 5 6 = -C x w 2 := by rw [A_cyc, A_swap]; rfl
  have e2' : A x w 2 6 5 = C x w 2 := by rw [A_cyc]; rfl
  have s5 : A x w 1 5 2 = -A x w 1 2 5 := by rw [A_cyc, A_cyc, A_swap]
  have s6 : A x w 1 6 2 = -A x w 1 2 6 := by rw [A_cyc, A_cyc, A_swap]
  have t5 : A x w 2 5 1 = A x w 1 2 5 := by rw [← A_cyc]
  have t6 : A x w 2 6 1 = A x w 1 2 6 := by rw [← A_cyc]
  have r5 : A x w 2 1 5 = -A x w 1 2 5 := A_swap _ _ _
  have r6 : A x w 2 1 6 = -A x w 1 2 6 := A_swap _ _ _
  rcases lt_or_gt_of_ne hg.1 with a | a <;> rcases lt_or_gt_of_ne hg.2 with b | b
  · exact .inr (rim_of_apexes H (by decide) (by decide) (by decide) hx (by linarith) (by linarith))
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hC with ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd h1 (not_rim_of_inside (a := 2) (b := 6) (c := 5) (by linarith) (by linarith) (by linarith) _)
    · exact absurd h2 (not_rim_of_inside (a := 1) (b := 5) (c := 6) (by linarith) (by linarith) (by linarith) _)
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos hC with ⟨c, d⟩ | ⟨c, d⟩
    · exact absurd h2 (not_rim_of_inside (a := 1) (b := 6) (c := 5) (by linarith) (by linarith) (by linarith) _)
    · exact absurd h1 (not_rim_of_inside (a := 2) (b := 5) (c := 6) (by linarith) (by linarith) (by linarith) _)
  · exact .inl (rim_of_apexes H (by decide) (by decide) (by decide) hx a b)

/-- If the outline comes to `0` from the other side of the line `56`, and goes back there, then `0` is the only corner on its side. -/
theorem alone {p q i : Fin 7} (h : Rim x w p 0) (h' : Rim x w 0 q) (hp : C x w p ≤ 0) (hq : C x w q ≤ 0) (h0 : 0 < C x w 0)
    (hi : 0 < C x w i) (i0 : i ≠ 0) (z : Fin 7) : ¬ Rim x w i z := by
  have ip : i ≠ p := by rintro rfl; linarith
  have iq : i ≠ q := by rintro rfl; linarith
  have qp : q ≠ p := by rintro rfl; exact h.not_swap h'
  have a1 : 0 < A x w i 0 q := by rw [A_cyc]; exact h'.2 i i0 iq
  have a3 : 0 < A x w i p 0 := by rw [A_cyc]; exact h.2 i ip i0
  have T := h.2 q qp h'.1.symm
  have s := A_sum (x := x) (w := w) i p 0 q
  have r := C_rel (x := x) (w := w) i p 0 q
  have e : A x w i q p * C x w 0 = A x w p 0 q * C x w i - A x w i 0 q * C x w p - A x w i p 0 * C x w q := by
    linear_combination r + C x w i * s
  have a2 : 0 < A x w i q p := by
    refine pos_of_mul_pos_left (b := C x w 0) ?_ h0.le
    rw [e]
    linarith [mul_pos T hi, mul_nonpos_of_nonneg_of_nonpos a1.le hp, mul_nonpos_of_nonneg_of_nonpos a3.le hq]
  exact not_rim_of_inside a1 a2 a3 z

/-! ### Unimodality -/

/-- At most one corner of the outline, `top`, is higher than both its neighbors. -/
def UnimodalHeights (x : Fin 7 → ℝ³) (w : ℝ³) (h : Fin 7 → ℝ) : Prop :=
  ∃ top, ∀ a b c, Rim x w a b → Rim x w b c → b ≠ top → h b < h a ∨ h b < h c

/-- Only `1` and `2` can be peaks, and they are neighbors. -/
theorem unimodal_pair {h : Fin 7 → ℝ} (h12 : h 1 ≠ h 2)
    (adj : ∀ y z, Rim x w 1 y → Rim x w 2 z → Rim x w 1 2 ∨ Rim x w 2 1)
    (o : ∀ a b c, Rim x w a b → Rim x w b c → b ≠ 1 → b ≠ 2 → h b < h a ∨ h b < h c) : UnimodalHeights x w h := by
  by_cases r1 : ∃ y, Rim x w 1 y
  swap
  · exact ⟨2, fun a b c p q hb => o a b c p q (by rintro rfl; exact r1 ⟨_, q⟩) hb⟩
  by_cases r2 : ∃ y, Rim x w 2 y
  swap
  · exact ⟨1, fun a b c p q hb => o a b c p q hb (by rintro rfl; exact r2 ⟨_, q⟩)⟩
  obtain ⟨y, r1⟩ := r1
  obtain ⟨z, r2⟩ := r2
  have ad := adj y z r1 r2
  rcases lt_or_gt_of_ne h12 with hl | hl
  · refine ⟨2, fun a b c p q hb => ?_⟩
    by_cases b1 : b = 1
    · subst b1
      rcases ad with r | r
      · right; rw [q.succ_unique r]; exact hl
      · left; rw [p.pred_unique r]; exact hl
    · exact o a b c p q b1 hb
  · refine ⟨1, fun a b c p q hb => ?_⟩
    by_cases b2 : b = 2
    · subst b2
      rcases ad with r | r
      · left; rw [p.pred_unique r]; exact hl
      · right; rw [q.succ_unique r]; exact hl
    · exact o a b c p q hb b2

theorem seven {P : Fin 7 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) : ∀ i, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6]

/-- The low vertices `3` and `4` are no peaks: One of the neighbors is another vertex. -/
theorem low_no_peak {h : Fin 7 → ℝ} (low : ∀ i, i ≠ 3 → i ≠ 4 → h 3 < h i ∧ h 4 < h i) {a b c : Fin 7} (p : Rim x w a b) (q : Rim x w b c)
    (hb : b = 3 ∨ b = 4) : h b < h a ∨ h b < h c := by
  have ac : a ≠ c := by rintro rfl; exact p.not_swap q
  have ab := p.1
  have bc := q.1
  rcases hb with rfl | rfl
  · by_cases a4 : a = 4
    · exact .inr (low c bc.symm fun h => ac (a4.trans h.symm)).1
    · exact .inl (low a ab a4).1
  · by_cases a3 : a = 3
    · exact .inr (low c (fun h => ac (a3.trans h.symm)) bc.symm).2
    · exact .inl (low a a3 ab).2

theorem unimodal_one (H : ∀ f ∈ bfs, Face x f) (hx : Function.Injective x) (hg : A x w 1 2 5 ≠ 0 ∧ A x w 1 2 6 ≠ 0) {h : Fin 7 → ℝ}
    (h12 : h 1 ≠ h 2) (c0 : 0 < C x w 0) (c1 : 0 < C x w 1) (c2 : 0 < C x w 2) (c3 : C x w 3 < 0) (c4 : C x w 4 < 0)
    (h1 : h 0 < h 1) (h2 : h 0 < h 2) (h5 : h 5 < h 0) (h6 : h 6 < h 0) (low : ∀ i, i ≠ 3 → i ≠ 4 → h 3 < h i ∧ h 4 < h i) : UnimodalHeights x w h := by
  have pos : ∀ i, 0 < C x w i → i = 0 ∨ i = 1 ∨ i = 2 := by
    refine seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h
    · simp
    · simp
    · simp
    · linarith
    · linarith
    · rw [C5] at h; linarith
    · rw [C6] at h; linarith
  have up : ∀ i, 0 < C x w i → h 5 < h i ∧ h 6 < h i := by
    intro i hi
    rcases pos i hi with rfl | rfl | rfl <;> constructor <;> linarith
  -- everything but `0`, `1`, `2`
  have o : ∀ a b c, Rim x w a b → Rim x w b c → b ≠ 0 → b ≠ 1 → b ≠ 2 → h b < h a ∨ h b < h c := by
    intro a b c p q b0 b1 b2
    revert b0 b1 b2 p q
    refine seven (P := fun b => Rim x w a b → Rim x w b c → b ≠ 0 → b ≠ 1 → b ≠ 2 → h b < h a ∨ h b < h c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro p q b0 b1 b2
    · exact absurd rfl b0
    · exact absurd rfl b1
    · exact absurd rfl b2
    · exact low_no_peak low p q (.inl rfl)
    · exact low_no_peak low p q (.inr rfl)
    · exact .inr (up c (q.from5 H)).1
    · exact .inl (up a (p.to6 H)).2
  by_cases h0 : ∃ a c, Rim x w a 0 ∧ Rim x w 0 c ∧ ¬ (h 0 < h a ∨ h 0 < h c)
  · obtain ⟨a, c, p, q, hn⟩ := h0
    push Not at hn
    have le : ∀ i, i ≠ 0 → h i ≤ h 0 → C x w i ≤ 0 := by
      intro i i0 hi
      by_contra hc
      rcases pos i (not_le.1 hc) with rfl | rfl | rfl
      · exact i0 rfl
      · linarith
      · linarith
    have al := fun i hi i0 z => alone p q (le a p.1 hn.1) (le c q.1.symm hn.2) c0 (i := i) hi i0 z
    refine ⟨0, fun a b c p q hb => o a b c p q hb ?_ ?_⟩
    · rintro rfl; exact al 1 c1 (by decide) _ q
    · rintro rfl; exact al 2 c2 (by decide) _ q
  · push Not at h0
    refine unimodal_pair h12 (fun y z => adjacent H hx hg (mul_pos c1 c2)) fun a b c p q b1 b2 => ?_
    by_cases b0 : b = 0
    · subst b0
      by_contra hn
      push Not at hn
      rcases h0 a c p q with h | h
      exacts [not_lt.2 hn.1 h, not_lt.2 hn.2 h]
    · exact o a b c p q b0 b1 b2

theorem unimodal_two (H : ∀ f ∈ bfs, Face x f) (hx : Function.Injective x) (hg : A x w 1 2 5 ≠ 0 ∧ A x w 1 2 6 ≠ 0) {h : Fin 7 → ℝ}
    (next : ∀ i j, Rim x w i j → ∃ k, Rim x w j k)
    (h12 : h 1 ≠ h 2) (c0 : 0 < C x w 0) (c1 : C x w 1 < 0) (c2 : C x w 2 < 0) (c3 : C x w 3 < 0) (c4 : C x w 4 < 0)
    (h23 : ¬ Rim x w 2 3) (h1 : h 5 < h 1) (h2 : h 5 < h 2) (h5 : h 0 < h 5) (h6 : h 6 < h 0)
    (low : ∀ i, i ≠ 3 → i ≠ 4 → h 3 < h i ∧ h 4 < h i) : UnimodalHeights x w h := by
  have pos : ∀ i, 0 < C x w i → i = 0 := by
    refine seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h
    · rfl
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [C5] at h; linarith
    · rw [C6] at h; linarith
  have o : ∀ a b c, Rim x w a b → Rim x w b c → b ≠ 0 → b ≠ 5 → b ≠ 1 → b ≠ 2 → h b < h a ∨ h b < h c := by
    intro a b c p q b0 b5 b1 b2
    revert b0 b1 b2 b5 p q
    refine seven (P := fun b => Rim x w a b → Rim x w b c → b ≠ 0 → b ≠ 5 → b ≠ 1 → b ≠ 2 → h b < h a ∨ h b < h c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro p q b0 b5 b1 b2
    · exact absurd rfl b0
    · exact absurd rfl b1
    · exact absurd rfl b2
    · exact low_no_peak low p q (.inl rfl)
    · exact low_no_peak low p q (.inr rfl)
    · exact absurd rfl b5
    · left; rw [pos a (p.to6 H)]; exact h6
  have five : ∀ a, Rim x w a 5 → Rim x w 5 0 := by
    intro a p
    obtain ⟨k, q⟩ := next _ _ p
    rwa [pos k (q.from5 H)] at q
  -- What comes before `0` and `5`?
  by_cases bad : ∃ s, (s = 3 ∨ s = 4) ∧ (Rim x w s 5 ∨ Rim x w s 0)
  · obtain ⟨s, hs, hb⟩ := bad
    have s12 : s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 5 := by rcases hs with rfl | rfl <;> decide
    have n5 : ∀ a, a = 1 ∨ a = 2 → ¬ Rim x w a 5 := by
      intro a ha p
      have e : a = s := by
        rcases hb with b | b
        · exact p.pred_unique b
        · exact absurd (b.pred_unique (five a p)) s12.2.2
      rcases ha with rfl | rfl
      exacts [s12.1 e.symm, s12.2.1 e.symm]
    have n0 : ∀ a, a = 1 ∨ a = 2 → ¬ Rim x w a 0 := by
      intro a ha p
      rcases hb with b | b
      · have := p.pred_unique (five s b)
        rcases ha with rfl | rfl <;> exact absurd this (by decide)
      · have := p.pred_unique b
        rcases ha with rfl | rfl
        exacts [s12.1 this.symm, s12.2.1 this.symm]
    have n6 : ∀ a, C x w a < 0 → ¬ Rim x w a 6 := fun a ha p => by linarith [p.to6 H]
    have two : ∀ z, Rim x w 2 z → z = 1 := by
      refine seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro p
      · exact absurd p (n0 2 (.inr rfl))
      · rfl
      · exact absurd rfl p.1
      · exact absurd p h23
      · exact absurd (by decide) (p.not_diag H)
      · exact absurd p (n5 2 (.inr rfl))
      · exact absurd p (n6 2 c2)
    have one : ∀ z, Rim x w 1 z → z = 2 := by
      refine seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro p
      · exact absurd p (n0 1 (.inl rfl))
      · exact absurd rfl p.1
      · rfl
      · exact absurd (by decide) (p.not_diag H)
      · exact absurd (by decide) (p.not_diag H)
      · exact absurd p (n5 1 (.inl rfl))
      · exact absurd p (n6 1 c1)
    have no2 : ∀ z, ¬ Rim x w 2 z := by
      intro z p
      have p := two z p ▸ p
      obtain ⟨k, q⟩ := next _ _ p
      exact p.not_swap (one k q ▸ q)
    have no1 : ∀ z, ¬ Rim x w 1 z := by
      intro z p
      have p := one z p ▸ p
      obtain ⟨k, q⟩ := next _ _ p
      exact no2 k q
    rcases hb with b | b
    · refine ⟨5, fun a b' c p q hb => ?_⟩
      by_cases b0 : b' = 0
      · subst b0; left; rw [p.pred_unique (five s b)]; exact h5
      · exact o a b' c p q b0 hb (by rintro rfl; exact no1 _ q) (by rintro rfl; exact no2 _ q)
    · refine ⟨0, fun a b' c p q hb => ?_⟩
      have b5 : b' ≠ 5 := by rintro rfl; exact s12.2.2 (b.pred_unique (five a p))
      exact o a b' c p q hb b5 (by rintro rfl; exact no1 _ q) (by rintro rfl; exact no2 _ q)
  · push Not at bad
    refine unimodal_pair h12 (fun y z => adjacent H hx hg (mul_pos_of_neg_of_neg c1 c2)) fun a b c p q b1 b2 => ?_
    by_cases b0 : b = 0
    · subst b0
      left
      revert p
      refine seven (P := fun a => Rim x w a 0 → h 0 < h a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a <;> intro p
      · exact absurd rfl p.1
      · linarith
      · linarith
      · exact absurd p (bad 3 (.inl rfl)).2
      · exact absurd p (bad 4 (.inr rfl)).2
      · exact h5
      · linarith [p.from6 H]
    by_cases b5 : b = 5
    · subst b5
      left
      have := p.to5 H
      revert p this
      refine seven (P := fun a => Rim x w a 5 → C x w a < 0 → h 5 < h a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a <;> intro p hC
      · linarith
      · exact h1
      · exact h2
      · exact absurd p (bad 3 (.inl rfl)).1
      · exact absurd p (bad 4 (.inr rfl)).1
      · exact absurd rfl p.1
      · rw [C6] at hC; linarith
    · exact o a b c p q b0 b5 b1 b2

/-! ### Generic views -/

theorem rimEdge_iff (hx : Function.Injective x) (i j : Fin 7) : RimEdge (univ.image x) w (x i) (x j) ↔ Rim x w i j := by
  constructor
  · rintro ⟨-, -, h1, h2⟩
    exact ⟨fun h => h1 (h ▸ rfl), fun k ki kj => h2 _ (by simp) (hx.ne ki) (hx.ne kj)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by simp, by simp, hx.ne h1, fun z hz zi zj => ?_⟩
    obtain ⟨k, -, rfl⟩ := mem_image.1 hz
    exact h2 k (fun h => zi (h ▸ rfl)) fun h => zj (h ▸ rfl)

theorem generic_image (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0) :
    ∀ a ∈ univ.image x, ∀ b ∈ univ.image x, ∀ c ∈ univ.image x, a ≠ b → a ≠ c → b ≠ c → Minimality.det3 (b - a) (c - a) w ≠ 0 := by
  intro a ha b hb c hc
  obtain ⟨i, -, rfl⟩ := mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := mem_image.1 hb
  obtain ⟨k, -, rfl⟩ := mem_image.1 hc
  exact fun h1 h2 h3 => hg i j k (fun h => h1 (h ▸ rfl)) (fun h => h2 (h ▸ rfl)) fun h => h3 (h ▸ rfl)

theorem generic_smul {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x (s • w) i j k ≠ 0 := by
  intro i j k h1 h2 h3
  rw [A_smul]
  exact mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) (hg i j k h1 h2 h3)

theorem next_of_generic (hx : Function.Injective x) (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0) (i j : Fin 7) (h : Rim x w i j) :
    ∃ k, Rim x w j k := by
  obtain ⟨z, hz⟩ := ((rimEdge_iff hx i j).2 h).exists_next (generic_image hg)
  obtain ⟨k, -, rfl⟩ := mem_image.1 hz.2.1
  exact ⟨k, (rimEdge_iff hx _ _).1 hz⟩

theorem motion_of_unimodal (hx : Function.Injective x) {s : ℝ} (hs : s = 1 ∨ s = -1) (hg : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0)
    (hh : UnimodalHeights x (s • w) fun i => ⟪x i, w⟫) : Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨top, ht⟩ := hh
  have hg' := generic_image (generic_smul hs hg)
  have hw : w ≠ 0 := by
    rintro rfl
    exact hg 0 1 2 (by decide) (by decide) (by decide) (by simp [A, Minimality.det3_expand])
  have m : ∀ i, x i ∈ univ.image x := fun i => by simp
  have d : ∀ {i j : Fin 7}, i ≠ j → x i ≠ x j := fun h => hx.ne h
  obtain ⟨p, q, hpq⟩ := exists_rimEdge hg' (m 0) (m 1) (m 2) (d (by decide)) (d (by decide)) (d (by decide))
  obtain ⟨i, -, rfl⟩ := mem_image.1 hpq.1
  obtain ⟨j, -, rfl⟩ := mem_image.1 hpq.2.1
  obtain ⟨k, h1, h2⟩ := (by decide : ∀ i j : Fin 7, ∃ k, k ≠ i ∧ k ≠ j) i j
  refine hasInwardMotion_of_localPeaks (top := x top) hs hw (generic_image hg) hpq (m k) (d h1) (d h2) ?_
  intro a b c p q hb
  obtain ⟨a, -, rfl⟩ := mem_image.1 p.1
  obtain ⟨b, -, rfl⟩ := mem_image.1 p.2.1
  obtain ⟨c, -, rfl⟩ := mem_image.1 q.2.1
  exact ht a b c ((rimEdge_iff hx _ _).1 p) ((rimEdge_iff hx _ _).1 q) fun h => hb (h ▸ rfl)

/-- A generic view next to `u`, tilted toward `v`. -/
theorem exists_view (H : ∀ f ∈ bfs, Face x f) (hx : Function.Injective x) (u v : ℝ³) :
    ∃ w, (∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0) ∧ (∀ i j, i ≠ j → ⟪x i, w⟫ ≠ ⟪x j, w⟫) ∧
      (∀ i j, (0 < ⟪x i - x j, u⟫ ∨ ⟪x i - x j, u⟫ = 0 ∧ 0 < ⟪x i - x j, v⟫) → ⟪x j, w⟫ < ⟪x i, w⟫) ∧
      ∀ i j k, 0 < A x u i j k → 0 < A x w i j k := by
  classical
  have hc : ConvexIndependent ℝ ((↑) : (univ.image x) → ℝ³) := by
    have : ConvexIndependent ℝ (Subtype.val : ((univ.image x : Finset ℝ³) : Set ℝ³) → ℝ³) := by
      rw [show ((univ.image x : Finset ℝ³) : Set ℝ³) = Set.range x by simp]
      exact (convexIndependent_of_vertex (vertex H)).range
    exact this
  have hne := cross_ne_zero_of_convexIndependent hc
  let M : Finset ℝ³ := (univ.image fun p : Fin 7 × Fin 7 => x p.1 - x p.2) ∪
    univ.image fun p : Fin 7 × Fin 7 × Fin 7 => Minimality.cross (x p.2.1 - x p.1) (x p.2.2 - x p.1)
  obtain ⟨w, h1, h2⟩ := exists_generic_view M u v
  have m1 : ∀ i j, x i - x j ∈ M := fun i j => mem_union_left _ (mem_image.2 ⟨(i, j), mem_univ _, rfl⟩)
  have m2 : ∀ i j k, Minimality.cross (x j - x i) (x k - x i) ∈ M := fun i j k => mem_union_right _ (mem_image.2 ⟨(i, j, k), mem_univ _, rfl⟩)
  refine ⟨w, fun i j k a b c => h2 _ (m2 i j k) (hne _ (by simp) _ (by simp) _ (by simp) (hx.ne a) (hx.ne b) (hx.ne c)), fun i j hij h => ?_,
    fun i j h => ?_, fun i j k h => h1 _ (m2 i j k) (.inl h)⟩
  · refine h2 _ (m1 i j) (sub_ne_zero.2 (hx.ne hij)) ?_
    rw [inner_sub_left, h, sub_self]
  · have := h1 _ (m1 i j) h
    rwa [inner_sub_left, sub_pos] at this

/-- A tilt with given values on two vectors. -/
theorem exists_tilt {a b u : ℝ³} (h : Minimality.det3 a b u ≠ 0) (s t : ℝ) : ∃ v : ℝ³, ⟪a, v⟫ = s ∧ ⟪b, v⟫ = t := by
  refine ⟨(s / Minimality.det3 a b u) • cross b u - (t / Minimality.det3 a b u) • cross a u, ?_, ?_⟩
  · have e1 : ⟪a, cross b u⟫ = Minimality.det3 a b u := by
      simp [Minimality.det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have e2 : ⟪a, cross a u⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, e1, e2]; field_simp; ring
  · have e1 : ⟪b, cross a u⟫ = -Minimality.det3 a b u := by
      simp [Minimality.det3_expand, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have e2 : ⟪b, cross b u⟫ = 0 := by simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, e1, e2]; field_simp; ring

/-- The view `u` perpendicular to the plane `5 6 0`. -/
structure Plane (x : Fin 7 → ℝ³) (u : ℝ³) (s : ℝ) : Prop where
  faces : ∀ f ∈ bfs, Face x f
  inj : Function.Injective x
  sign : s = 1 ∨ s = -1
  h5 : ⟪x 5 - x 6, u⟫ = 0
  h0 : ⟪x 0 - x 6, u⟫ = 0
  h1 : 0 < ⟪x 1 - x 6, u⟫
  h2 : 0 < ⟪x 2 - x 6, u⟫
  h3 : ⟪x 3 - x 6, u⟫ < 0
  h4 : ⟪x 4 - x 6, u⟫ < 0
  c0 : 0 < s * C x u 0

/-- What the tilted view knows. -/
theorem Plane.view {u : ℝ³} {s : ℝ} (P : Plane x u s) (t5 t0 : ℝ) : ∃ w, (∀ i j k, i ≠ j → i ≠ k → j ≠ k → A x w i j k ≠ 0) ∧
    (∀ i j k, 0 < s * A x u i j k → 0 < A x (s • w) i j k) ∧ (∀ i j k, s * A x u i j k < 0 → A x (s • w) i j k < 0) ∧ ⟪x 1, w⟫ ≠ ⟪x 2, w⟫ ∧
    (0 < t0 → ⟪x 6, w⟫ < ⟪x 0, w⟫) ∧ (t0 < t5 → ⟪x 0, w⟫ < ⟪x 5, w⟫) ∧ (t5 < t0 → ⟪x 5, w⟫ < ⟪x 0, w⟫) ∧
    (∀ i, i = 0 ∨ i = 5 ∨ i = 6 → ⟪x i, w⟫ < ⟪x 1, w⟫ ∧ ⟪x i, w⟫ < ⟪x 2, w⟫) ∧
    ∀ i, i ≠ 3 → i ≠ 4 → ⟪x 3, w⟫ < ⟪x i, w⟫ ∧ ⟪x 4, w⟫ < ⟪x i, w⟫ := by
  have hd : Minimality.det3 (x 5 - x 6) (x 0 - x 6) u ≠ 0 := by
    intro h; have := P.c0; rw [C, A, h, mul_zero] at this; exact lt_irrefl _ this
  obtain ⟨v, v5, v0⟩ := exists_tilt hd t5 t0
  obtain ⟨w, g, hne, ht, ha⟩ := exists_view P.faces P.inj u v
  have pos : ∀ i j k, 0 < s * A x u i j k → 0 < A x (s • w) i j k := by
    intro i j k h
    rw [A_smul]
    rcases P.sign with rfl | rfl
    · rw [one_mul] at h ⊢; exact ha i j k h
    · have := ha j i k (by rw [A_swap]; linarith)
      rw [A_swap]; linarith
  have d : ∀ i j, ⟪x i - x j, u⟫ = ⟪x i - x 6, u⟫ - ⟪x j - x 6, u⟫ := fun i j => by simp only [inner_sub_left]; ring
  have dv : ∀ i j, ⟪x i - x j, v⟫ = ⟪x i - x 6, v⟫ - ⟪x j - x 6, v⟫ := fun i j => by simp only [inner_sub_left]; ring
  have z6 : ⟪x 6 - x 6, u⟫ = 0 := by simp
  obtain ⟨-, -, -, h5, h0, h1, h2, h3, h4, -⟩ := P
  refine ⟨w, g, pos, fun i j k h => ?_, hne 1 2 (by decide), fun h => ht _ _ (.inr ⟨h0, by rwa [v0]⟩),
    fun h => ht _ _ (.inr ⟨by rw [d]; linarith, by rw [dv]; linarith⟩), fun h => ht _ _ (.inr ⟨by rw [d]; linarith, by rw [dv]; linarith⟩), ?_, ?_⟩
  · have := pos j i k (by rw [A_swap]; linarith)
    rw [A_swap] at this; linarith
  · rintro i (rfl | rfl | rfl) <;> constructor <;> refine ht _ _ (.inl ?_) <;> rw [d] <;> linarith
  · refine seven ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro i3 i4
    case refine_4 => exact absurd rfl i3
    case refine_5 => exact absurd rfl i4
    all_goals constructor <;> refine ht _ _ (.inl ?_) <;> rw [d] <;> linarith

/-- `0`, `1`, `2` are on one side of the line `56`, and `3`, `4` on the other. -/
theorem Plane.case_one {u : ℝ³} {s : ℝ} (P : Plane x u s) (c1 : 0 < s * C x u 1) (c2 : 0 < s * C x u 2) (c3 : s * C x u 3 < 0)
    (c4 : s * C x u 4 < 0) : Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨w, g, pos, neg, h12, h06, -, h05, up, low⟩ := P.view 0 1
  have g' := generic_smul P.sign g
  exact motion_of_unimodal P.inj P.sign g (unimodal_one P.faces P.inj ⟨g' _ _ _ (by decide) (by decide) (by decide), g' _ _ _ (by decide) (by decide) (by decide)⟩ h12
    (pos _ _ _ P.c0) (pos _ _ _ c1) (pos _ _ _ c2) (neg _ _ _ c3) (neg _ _ _ c4) (up 0 (by simp)).1 (up 0 (by simp)).2
    (h05 one_pos) (h06 one_pos) low)

/-- `0` is alone on its side of the line `56`. The apex `5` is put on top. -/
theorem Plane.case_two {u : ℝ³} {s : ℝ} (P : Plane x u s) (c1 : s * C x u 1 < 0) (c2 : s * C x u 2 < 0) (c3 : s * C x u 3 < 0)
    (c4 : s * C x u 4 < 0) (h : s * A x u 2 3 5 < 0 ∨ s * A x u 2 3 6 < 0) : Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨w, g, pos, neg, h12, h06, h05, -, up, low⟩ := P.view 2 1
  have g' := generic_smul P.sign g
  refine motion_of_unimodal P.inj P.sign g (unimodal_two P.faces P.inj ⟨g' _ _ _ (by decide) (by decide) (by decide), g' _ _ _ (by decide) (by decide) (by decide)⟩
    (next_of_generic P.inj g') h12 (pos _ _ _ P.c0) (neg _ _ _ c1) (neg _ _ _ c2) (neg _ _ _ c3) (neg _ _ _ c4) (fun r => ?_)
    (up 5 (by simp)).1 (up 5 (by simp)).2 (h05 one_lt_two) (h06 one_pos) low)
  rcases h with h | h
  · linarith [neg _ _ _ h, r.2 5 (by decide) (by decide)]
  · linarith [neg _ _ _ h, r.2 6 (by decide) (by decide)]

/-! ### Other names of the vertices -/

/-- Reflect the ring. -/
def mirrorRing : Equiv.Perm (Fin 7) := Equiv.swap 1 4 * Equiv.swap 2 3
/-- Exchange the apexes. -/
def swapApexes : Equiv.Perm (Fin 7) := Equiv.swap 5 6

theorem faces_comp {π : Equiv.Perm (Fin 7)} (hπ : ∀ f ∈ bfs, f.image π ∈ bfs) (H : ∀ f ∈ bfs, Face x f) : ∀ f ∈ bfs, Face (x ∘ π) f := by
  intro f hf
  obtain ⟨φ, h⟩ := H _ (hπ f hf)
  refine ⟨φ, fun i => ⟨fun hi => (h _).1 (mem_image_of_mem _ hi), fun hi => (h _).2 fun hc => hi ?_⟩⟩
  obtain ⟨j, hj, e⟩ := mem_image.1 hc
  exact π.injective e ▸ hj

theorem image_comp (π : Equiv.Perm (Fin 7)) : univ.image (x ∘ π) = univ.image x := by
  ext y; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨π.symm i, by simpa using h⟩⟩

theorem mirrorRing_faces : ∀ f ∈ bfs, f.image mirrorRing ∈ bfs := by decide +kernel

theorem swapApexes_faces : ∀ f ∈ bfs, f.image swapApexes ∈ bfs := by decide +kernel

theorem Plane.mirror {u : ℝ³} {s : ℝ} (P : Plane x u s) : Plane (x ∘ mirrorRing) (-u) (-s) := by
  have f : mirrorRing 0 = 0 ∧ mirrorRing 1 = 4 ∧ mirrorRing 2 = 3 ∧ mirrorRing 3 = 2 ∧ mirrorRing 4 = 1 ∧ mirrorRing 5 = 5 ∧ mirrorRing 6 = 6 := by decide
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := f
  refine ⟨faces_comp mirrorRing_faces P.faces, P.inj.comp mirrorRing.injective, by rcases P.sign with rfl | rfl <;> simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [Function.comp_apply, f0, f1, f2, f3, f4, f5, f6, inner_neg_right, neg_pos, neg_eq_zero, neg_lt_zero]
  exacts [P.h5, P.h0, P.h4, P.h3, P.h2, P.h1, by
    have := P.c0
    simp only [C, A, Function.comp_apply, f0, f5, f6, det3_neg_view] at this ⊢; linarith]

theorem Plane.exchange {u : ℝ³} {s : ℝ} (P : Plane x u s) : Plane (x ∘ swapApexes) u (-s) := by
  have f : swapApexes 0 = 0 ∧ swapApexes 1 = 1 ∧ swapApexes 2 = 2 ∧ swapApexes 3 = 3 ∧ swapApexes 4 = 4 ∧ swapApexes 5 = 6 ∧ swapApexes 6 = 5 := by decide
  obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := f
  obtain ⟨H, hx, hs, h5, h0, h1, h2, h3, h4, c0⟩ := P
  refine ⟨faces_comp swapApexes_faces H, hx.comp swapApexes.injective, by rcases hs with rfl | rfl <;> simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try simp only [Function.comp_apply, f0, f1, f2, f3, f4, f5, f6]
  case refine_7 =>
    have e : C (x ∘ swapApexes) u 0 = -C x u 0 := by
      simp only [C, A, Function.comp_apply, f0, f5, f6, Minimality.det3_expand, PiLp.sub_apply]; ring
    rw [e]; linarith
  all_goals simp only [inner_sub_left] at *; linarith

/-! ### The theorem -/

/-- The scalar product of two radii, by the cross product of the plane `5 6 0`. -/
theorem C_cross (s : ℝ) (i : Fin 7) (hL : ⟪x 5 - x 6, x 5 - x 6⟫ ≠ 0) :
    s * C x (s • cross (x 5 - x 6) (x 0 - x 6)) i = s * s * ⟪x 5 - x 6, x 5 - x 6⟫ *
      ⟪x 0 - x 6 - (⟪x 0 - x 6, x 5 - x 6⟫ / ⟪x 5 - x 6, x 5 - x 6⟫) • (x 5 - x 6),
        x i - x 6 - (⟪x i - x 6, x 5 - x 6⟫ / ⟪x 5 - x 6, x 5 - x 6⟫) • (x 5 - x 6)⟫ := by
  simp only [inner_sub_left (𝕜 := ℝ) (_ - _), inner_sub_right (𝕜 := ℝ) _ (_ - _), real_inner_smul_left, real_inner_smul_right]
  rw [C, A_smul, A]
  generalize x 5 - x 6 = L at *
  generalize x 0 - x 6 = R
  generalize x i - x 6 = Y
  have e : Minimality.det3 L Y (cross L R) = ⟪L, L⟫ * ⟪R, Y⟫ - ⟪R, L⟫ * ⟪Y, L⟫ := by
    simp only [Minimality.det3_expand, inner3]; simp [cross]; ring
  rw [e, real_inner_comm L Y]
  field_simp
  ring

theorem det3_radii (a X Y : ℝ³) (s t : ℝ) : MinimalityExtra.det3 a (X - s • a) (Y - t • a) = ⟪Y, cross a X⟫ := by
  simp [MinimalityExtra.det3, cross, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Two vectors `e` that look like a point at the view perpendicular to `L`, `R`. -/
theorem perp_of_dets {e L R P u : ℝ³} (hL : ⟪L, u⟫ = 0) (hR : ⟪R, u⟫ = 0) (h1 : Minimality.det3 e P u = 0) (h2 : Minimality.det3 e L u = 0)
    (hP : Minimality.det3 L P u ≠ 0) : ⟪e, L⟫ = 0 ∧ ⟪e, R⟫ = 0 := by
  have k : ∀ y : ℝ³, ⟪y, u⟫ = 0 → ⟪e, y⟫ * Minimality.det3 L P u = 0 := by
    intro y hy
    have : ⟪e, y⟫ * Minimality.det3 L P u = ⟪L, y⟫ * Minimality.det3 e P u - ⟪P, y⟫ * Minimality.det3 e L u + ⟪y, u⟫ * Minimality.det3 e L P := by
      simp [Minimality.det3_expand, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [this, h1, h2, hy]; ring
  exact ⟨(mul_eq_zero.1 (k L hL)).resolve_right hP, (mul_eq_zero.1 (k R hR)).resolve_right hP⟩

theorem Plane.motion {u : ℝ³} {s : ℝ} (P : Plane x u s) (c12 : 0 < s * C x u 1 ∧ 0 < s * C x u 2 ∨ s * C x u 1 < 0 ∧ s * C x u 2 < 0)
    (c34 : 0 < s * C x u 3 ∧ 0 < s * C x u 4 ∨ s * C x u 3 < 0 ∧ s * C x u 4 < 0)
    (hn : ¬ (⟪x 2 - x 3, x 5 - x 6⟫ = 0 ∧ ⟪x 2 - x 3, x 0 - x 6⟫ = 0)) : Minimality.HasInwardMotion (univ.image x) := by
  rcases c12 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases c34 with ⟨c3, c4⟩ | ⟨c3, c4⟩
  · -- all points on one side
    exfalso
    have e : ∀ i, ⟪s • cross u (x 5 - x 6), x i - x 6⟫ = s * C x u i := fun i => by
      rw [real_inner_smul_left, C, A, det3_eq_inner]
    refine not_one_side P.faces (N := s • cross u (x 5 - x 6)) (l := 0) ?_ (seven ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ <;> rw [e]
    · rw [C5, mul_zero]
    exacts [P.c0.le, c1.le, c2.le, c3.le, c4.le, by rw [C5, mul_zero], by rw [C6, mul_zero], P.c0]
  · exact P.case_one c1 c2 c3 c4
  · rw [← image_comp mirrorRing]
    have e : ∀ i, -s * C (x ∘ mirrorRing) (-u) i = s * C x u (mirrorRing i) := fun i => by
      rw [C, C, A, A, det3_neg_view]
      simp only [Function.comp_apply, show mirrorRing 5 = 5 by decide, show mirrorRing 6 = 6 by decide]; ring
    refine P.mirror.case_one ?_ ?_ ?_ ?_ <;> rw [e]
    exacts [c4, c3, c2, c1]
  · by_cases h : s * A x u 2 3 5 < 0 ∨ s * A x u 2 3 6 < 0
    · exact P.case_two c1 c2 c3 c4 h
    push Not at h
    have s0 : s ≠ 0 := by rcases P.sign with rfl | rfl <;> norm_num
    have h' : 0 < s * A x u 2 3 5 ∨ 0 < s * A x u 2 3 6 := by
      by_contra hc
      push Not at hc
      have z5 := (mul_eq_zero.1 (le_antisymm hc.1 h.1)).resolve_left s0
      have z6 := (mul_eq_zero.1 (le_antisymm hc.2 h.2)).resolve_left s0
      have c2' : C x u 2 ≠ 0 := by intro h; rw [h, mul_zero] at c2; exact lt_irrefl _ c2
      apply hn
      refine perp_of_dets (P := x 2 - x 6) P.h5 P.h0 ?_ ?_ c2'
      · rw [← z6]; simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring
      · have : Minimality.det3 (x 2 - x 3) (x 5 - x 6) u = A x u 2 3 6 - A x u 2 3 5 := by
          simp only [A, Minimality.det3_expand, PiLp.sub_apply]; ring
        rw [this, z5, z6, sub_zero]
    rw [← image_comp swapApexes]
    have f : swapApexes 0 = 0 ∧ swapApexes 1 = 1 ∧ swapApexes 2 = 2 ∧ swapApexes 3 = 3 ∧ swapApexes 4 = 4 ∧ swapApexes 5 = 6 ∧ swapApexes 6 = 5 := by decide
    obtain ⟨f0, f1, f2, f3, f4, f5, f6⟩ := f
    have e : ∀ i, swapApexes i = i → -s * C (x ∘ swapApexes) u i = s * C x u i := fun i hi => by
      simp only [C, A, Function.comp_apply, hi, f5, f6, Minimality.det3_expand, PiLp.sub_apply]; ring
    refine P.exchange.case_two ?_ ?_ ?_ ?_ ?_
    · rw [e 1 f1]; exact c1
    · rw [e 2 f2]; exact c2
    · rw [e 3 f3]; exact c3
    · rw [e 4 f4]; exact c4
    · simp only [A, Function.comp_apply, f2, f3, f5, f6] at h' ⊢
      rcases h' with h' | h'
      · right; linarith
      · left; linarith

theorem _root_.MinimalityExtra.bipyramidWithSplitRadiiLocally : BipyramidWithSplitRadiiLocally := by
  intro x hx H a r d12 d34 c12 c34 hn
  have H : ∀ f ∈ bfs, Face x f := H
  have hL : 0 < ⟪x 5 - x 6, x 5 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  simp only [r, a, det3_radii] at d12 d34
  set u := cross (x 5 - x 6) (x 0 - x 6) with hu
  have hc := fun s i => C_cross (x := x) s i hL.ne'
  rw [← hu] at hc
  have u5 : ⟪x 5 - x 6, u⟫ = 0 := by rw [hu]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have u0 : ⟪x 0 - x 6, u⟫ = 0 := by rw [hu]; simp [cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have r0 : 0 < ⟪r 0, r 0⟫ := by
    rw [real_inner_self_pos]; intro h; rw [h, inner_zero_left, zero_mul] at c12; exact lt_irrefl _ c12
  -- the sign for which `1` and `2` are above
  obtain ⟨s, hs, h1, h2⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * ⟪x 1 - x 6, u⟫ ∧ 0 < s * ⟪x 2 - x 6, u⟫ := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos d12 with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨1, .inl rfl, by linarith, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith, by linarith⟩
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h34 : s * ⟪x 3 - x 6, u⟫ < 0 ∧ s * ⟪x 4 - x 6, u⟫ < 0 := by
    have : 0 < (s * ⟪x 3 - x 6, u⟫) * (s * ⟪x 4 - x 6, u⟫) := by
      rw [show (s * ⟪x 3 - x 6, u⟫) * (s * ⟪x 4 - x 6, u⟫) = s * s * (⟪x 3 - x 6, u⟫ * ⟪x 4 - x 6, u⟫) by ring, ss, one_mul]; exact d34
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos this with ⟨p, q⟩ | h
    swap
    · exact h
    exfalso
    have e : ∀ i, ⟪s • u, x i - x 6⟫ = s * ⟪x i - x 6, u⟫ := fun i => by rw [real_inner_smul_left, real_inner_comm]
    refine not_one_side H (N := s • u) (l := 1) ?_ (seven ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ <;> rw [e]
    · rw [u5, mul_zero]
    exacts [by rw [u0, mul_zero], h1.le, h2.le, p.le, q.le, by rw [u5, mul_zero], by simp, h1]
  have P : Plane x (s • u) s := by
    refine ⟨H, hx, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [real_inner_smul_right]
    · rw [u5, mul_zero]
    · rw [u0, mul_zero]
    exacts [h1, h2, h34.1, h34.2, by rw [hc, ss, one_mul]; exact mul_pos hL r0]
  refine (P.motion ?_ ?_ hn).isLocallyRupert
  · simp only [hc, ss, one_mul]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos c12 with ⟨p, q⟩ | ⟨p, q⟩
    · exact .inl ⟨mul_pos hL p, mul_pos hL q⟩
    · exact .inr ⟨mul_neg_of_pos_of_neg hL p, mul_neg_of_pos_of_neg hL q⟩
  · simp only [hc, ss, one_mul]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos c34 with ⟨p, q⟩ | ⟨p, q⟩
    · exact .inl ⟨mul_pos hL p, mul_pos hL q⟩
    · exact .inr ⟨mul_neg_of_pos_of_neg hL p, mul_neg_of_pos_of_neg hL q⟩

end MinimalityExtra.RadiiWall
