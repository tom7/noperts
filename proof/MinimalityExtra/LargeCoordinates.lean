module

public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.PairOfOutlines

/-!
# A tip and two triangles with coefficients larger than one

The solid is `tipAndTwoTriangles p q`, as in `CyclicTriangle.lean`. Some of the coefficients outside the diagonal can be `1` or larger.

- `side_rev`, `side_near`, `outline_of_sides`: sides that are given by a visible and a hidden face. After a small tilt they form an outline (`HasOutline`).
- `row`: `ConsecutiveCornersOfAnOutline` for a view next to a given view. The outline is given by the signs of the faces, so no area has to be computed at the view.
- `Model`: the solid with the outer normals of its ten faces.
- `View`, `View.signs`, `not_both`, `exists_tilt`, `View.outlines`: any view with the outline `p j`, `p k`, `A j`, `A k`, and the two outlines next to it. `View.hill`, `hill_general`: one hill.
- `Between`, `Between.view`, `edge_view`: examples of such views, between two edge views or along one edge.
- `crossing`, `high_diagonal`: one inequality for the coefficients decides which diagonal of the outline is higher. Then one comparison of heights is enough.
- `right_angles`, `three_large`, `row_and_column`, `full_row`: right angles at the tip.
- `cyc_shape`: a cyclic matrix with `0 < d < a, b` and `1 < d + a + b` always gives the nine faces.
- `sum_rows`, `of_rows`: one inequality for the three cyclic orders of the indices. The sum has a sign for all lengths and angles.
- `pentagon_row`, `cyclic_turned`: the outline with five corners. `quad_row`, `exists_view`, `cyclic_aux`: the outline with four corners.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargeCoordinates

open MinimalityExtra.TipPiercing

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {p : Fin 3 → ℝ³} {u v w m : ℝ³} {z d a b : ℝ} {r : Fin 3 → ℝ}

/-! ## Outlines from faces -/

/-- The same side, seen from behind. -/
theorem side_rev {i j : Fin 7} (h : Side x (-u) (-v) j i) : Side x u v i j := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := h
  simp only [inner_neg_right] at h1 h2
  refine ⟨G, F, S', S, hG, hF, by rw [Finset.inter_comm, hS, Finset.pair_comm], ?_, ?_, ?_⟩
  · have : det3 G F (x j - x i) = det3 F G (x i - x j) := by simp only [det3, PiLp.sub_apply]; ring
    rw [this]; exact hd
  · rcases h2 with h | ⟨h, h'⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  · rcases h1 with h | ⟨h, h'⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩

theorem pos_near {N : ℝ³} (h : 0 < ⟪N, u⟫ ∨ ⟪N, u⟫ = 0 ∧ 0 < ⟪N, v⟫) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < ⟪N, u + s • v⟫ := by
  rcases h with h | ⟨h, h'⟩
  · have c : Continuous fun s : ℝ => ⟪N, u + s • v⟫ := by fun_prop
    exact nhdsWithin_le_nhds ((c.tendsto 0).eventually (lt_mem_nhds (by simpa using h)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    rw [inner_add_right, h, zero_add, real_inner_smul_right]
    exact mul_pos hs h'

/-- After a small tilt all faces next to a side are visible or hidden, and none is edge-on. -/
theorem side_near {i j : Fin 7} (h : Side x u v i j) : ∀ᶠ s : ℝ in 𝓝[>] 0, Side x (u + s • v) 0 i j := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := h
  have h3 : 0 < ⟪-G, u⟫ ∨ ⟪-G, u⟫ = 0 ∧ 0 < ⟪-G, v⟫ := by
    simp only [inner_neg_left]
    exact h2.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
  filter_upwards [pos_near h1, pos_near h3] with s s1 s2
  rw [inner_neg_left] at s2
  exact ⟨F, G, S, S', hF, hG, hS, hd, .inl s1, .inl (by linarith)⟩

theorem side_strict {i j : Fin 7} (h : Side x w 0 i j) : ∃ (F G : ℝ³) (S S' : Finset (Fin 7)), IsOuterNormal x S F ∧ IsOuterNormal x S' G ∧ S ∩ S' = {i, j} ∧ 0 < det3 F G (x j - x i) ∧
    0 < ⟪F, w⟫ ∧ ⟪G, w⟫ < 0 := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := h
  simp only [inner_zero_right, lt_irrefl, and_false, or_false] at h1 h2
  exact ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩

theorem outline_of_sides {k : ℕ} {l : Fin (k + 3) → Fin 7} (hs : ∀ i, Side x w 0 (l i) (l (i + 1))) : HasOutline (k := k + 2) x w l := by
  constructor
  · rintro rfl
    obtain ⟨F, G, S, S', -, -, -, -, h, -⟩ := side_strict (hs 0)
    simp at h
  · intro i
    obtain ⟨F, G, S, S', hF, hG, hS, -, h1, h2⟩ := side_strict (hs i)
    have mi : l i ∈ S ∩ S' := by rw [hS]; simp
    have mj : l (i + 1) ∈ S ∩ S' := by rw [hS]; simp
    rw [Finset.mem_inter] at mi mj
    refine ⟨(-⟪G, w⟫) • F + ⟪F, w⟫ • G, ?_, ?_, fun j j1 j2 => ?_⟩
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_eq hF mi.1 mj.1, inner_eq hG mi.2 mj.2]; ring
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have a1 := inner_le hF mi.1 j
      have a2 := inner_le hG mi.2 j
      have hj : j ∉ S ∩ S' := by rw [hS]; simp [j1, j2]
      rw [Finset.mem_inter, not_and_or] at hj
      rcases hj with hj | hj
      · linarith [mul_pos (neg_pos.2 h2) (neg_pos.2 (inner_lt hF mi.1 hj)), mul_nonneg h1.le (neg_nonneg.2 a2)]
      · linarith [mul_pos h1 (neg_pos.2 (inner_lt hG mi.2 hj)), mul_nonneg (neg_pos.2 h2).le (neg_nonneg.2 a1)]

/-- With this order of the two faces, the outline turns left. -/
theorem turn_nonneg {i j k : Fin 7} (h : Side x w 0 i j) : 0 ≤ det3 (x j - x i) (x k - x j) w := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := side_strict h
  have mi : i ∈ S ∩ S' := by rw [hS]; simp
  have mj : j ∈ S ∩ S' := by rw [hS]; simp
  rw [Finset.mem_inter] at mi mj
  have e := gram F G (x j - x i) (x j - x i) (x k - x j) w
  rw [inner_eq hF mi.1 mj.1, inner_eq hG mi.2 mj.2] at e
  have a1 := inner_le hF mj.1 k
  have a2 := inner_le hG mj.2 k
  have b1 := mul_nonneg (neg_nonneg.2 a1) (neg_pos.2 h2).le
  have b2 := mul_nonneg (neg_nonneg.2 a2) h1.le
  have b3 := mul_nonneg (real_inner_self_nonneg (x := x j - x i)) (add_nonneg b1 b2)
  refine nonneg_of_mul_nonneg_right ?_ hd
  rw [e]; linarith

/-- **Three consecutive corners, from faces.** The path `l` is the outline of the view `u` after a small tilt toward `v`. If it does not turn right at any corner in the view `z`, then `⟪u, z⟫` is not negative. -/
theorem row {k : ℕ} {l : Fin (k + 3) → Fin 7} (hl : Function.Injective l) (hs : ∀ i, Side x u v (l i) (l (i + 1))) {y : ℝ³}
    (hy : ∀ i, 0 ≤ det3 (x (l (i + 1)) - x (l i)) (x (l (i + 2)) - x (l (i + 1))) y) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪u, y⟫ := by
  refine (consecutiveCornersOfAnOutline 7 k x l hl hN y).2 u ?_
  have c : Tendsto (fun s : ℝ => u + s • v) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun s : ℝ => u + s • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto c ?_
  filter_upwards [eventually_all.2 fun i => side_near (hs i)] with s h
  exact ⟨outline_of_sides h, fun i => mul_nonneg (turn_nonneg (h i)) (hy i)⟩

theorem row4 {i j k l : Fin 7} (hn : Function.Injective ![i, j, k, l]) (h1 : Side x u v i j) (h2 : Side x u v j k) (h3 : Side x u v k l) (h4 : Side x u v l i) {y : ℝ³}
    (t1 : 0 ≤ det3 (x j - x i) (x k - x j) y) (t2 : 0 ≤ det3 (x k - x j) (x l - x k) y) (t3 : 0 ≤ det3 (x l - x k) (x i - x l) y) (t4 : 0 ≤ det3 (x i - x l) (x j - x i) y)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪u, y⟫ := by
  refine row (v := v) (k := 1) hn (fun n => ?_) (fun n => ?_) hN
  · fin_cases n
    exacts [h1, h2, h3, h4]
  · fin_cases n
    exacts [t1, t2, t3, t4]

theorem row5 {i j k l n : Fin 7} (hn : Function.Injective ![i, j, k, l, n]) (h1 : Side x u v i j) (h2 : Side x u v j k) (h3 : Side x u v k l) (h4 : Side x u v l n) (h5 : Side x u v n i) {y : ℝ³}
    (t1 : 0 ≤ det3 (x j - x i) (x k - x j) y) (t2 : 0 ≤ det3 (x k - x j) (x l - x k) y) (t3 : 0 ≤ det3 (x l - x k) (x n - x l) y) (t4 : 0 ≤ det3 (x n - x l) (x i - x n) y)
    (t5 : 0 ≤ det3 (x i - x n) (x j - x i) y) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : 0 ≤ ⟪u, y⟫ := by
  refine row (v := v) (k := 2) hn (fun n => ?_) (fun n => ?_) hN
  · fin_cases n
    exacts [h1, h2, h3, h4, h5]
  · fin_cases n
    exacts [t1, t2, t3, t4, t5]

/-- One hill on an outline with five corners `a`, …, `e`. The only possible peaks are neighbors. -/
theorem hill5 (hx : Function.Injective x) (hu : u ≠ 0) (a b c d e : Fin 7) (hn : Function.Injective ![a, b, c, d, e])
    (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d e) (h5 : Side x u v e a)
    (p1 : ⟪x a - x 6, u⟫ < ⟪x e - x 6, u⟫) (p2 : ⟪x a - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → ⟪x c - x 6, u⟫ ≤ ⟪x b - x 6, u⟫ → False)
    (p3 : ⟪x d - x 6, u⟫ ≤ ⟪x c - x 6, u⟫ → ⟪x d - x 6, u⟫ ≤ ⟪x e - x 6, u⟫ → False) : IsLocallyRupert (Finset.univ.image x) := by
  have q1 : ⟪x e, u⟫ ≤ ⟪x a, u⟫ → False := fun h => not_le.2 p1 ((heights _ _).1 h)
  simp only [← heights] at p2 p3
  refine rim (v := v) hx hu 5 (by norm_num) (![a, b, c, d, e] : Fin 5 → Fin 7) hn ?_ ?_
  · intro i; fin_cases i
    exacts [h1, h2, h3, h4, h5]
  · intro i j e1 e2 e3
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl e1
    | exact absurd rfl e2
    | exact absurd rfl e3
    | exact fun k1 k2 k3 k4 => q1 k1
    | exact fun k1 k2 k3 k4 => q1 k3
    | exact fun k1 k2 k3 k4 => p2 k1 k2
    | exact fun k1 k2 k3 k4 => p2 k3 k4
    | exact fun k1 k2 k3 k4 => p3 k2 k3
    | exact fun k1 k2 k3 k4 => p3 k4 k1

theorem det_lin (p q r : ℝ³) (a b c a' b' c' a'' b'' c'' : ℝ) : det3 (a • p + b • q + c • r) (a' • p + b' • q + c' • r) (a'' • p + b'' • q + c'' • r) =
    (a * (b' * c'' - c' * b'') - b * (a' * c'' - c' * a'') + c * (a' * b'' - b' * a'')) * det3 p q r := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The side from `x 3` to `x 4`. -/
theorem side34 (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hm : IsOuterNormal x {3, 4, 5} m) (nm : ⟪m, x 3 - x 6⟫ = 1) (u v : ℝ³)
    (a : 0 < ⟪m, u⟫ ∨ ⟪m, u⟫ = 0 ∧ 0 < ⟪m, v⟫) (b : ⟪g 2, u⟫ < 0 ∨ ⟪g 2, u⟫ = 0 ∧ ⟪g 2, v⟫ < 0) : Side x u v 3 4 := by
  have k : q 0 0 * q 1 1 < q 0 1 * q 1 0 := by
    obtain ⟨⟨R0, R1, R2⟩, ⟨c01, -⟩, ⟨c10, -⟩, -⟩ := H.excess
    obtain ⟨⟨p00, -, -⟩, ⟨-, p11, -⟩, -⟩ := H.pos
    generalize q 0 0 + q 0 1 + q 0 2 - 1 = r₀ at *
    generalize q 1 0 + q 1 1 + q 1 2 - 1 = r₁ at *
    have := mul_lt_mul'' c01 c10 (mul_pos R0 p11).le (mul_pos R1 p00).le
    exact lt_of_mul_lt_mul_left (by linarith : (r₀ * r₁) * (q 0 0 * q 1 1) < (r₀ * r₁) * (q 0 1 * q 1 0)) (mul_pos R0 R1).le
  have m2 := (less hm (i := 3) (j := 2) (by decide) (by decide)).trans_eq nm
  have g23 : ⟪g 2, x 3 - x 6⟫ = 1 := (same H.g2 (i := 2) (by decide) (by decide)).trans H.ng2
  refine ⟨_, _, _, _, hm, H.g2, by decide, ?_, a, b⟩
  refine orient (p := x 2 - x 6) (q := x 3 - x 6) (inner_eq hm (by decide) (by decide)) (inner_eq H.g2 (by decide) (by decide)) ?_
  have e2 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := by module
  have e3 : x 4 - x 3 = (q 1 0 - q 0 0) • (x 0 - x 6) + (q 1 1 - q 0 1) • (x 1 - x 6) + (q 1 2 - q 0 2) • (x 2 - x 6) := by
    rw [show x 4 - x 3 = (x 4 - x 6) - (x 3 - x 6) by abel, H.a0, H.a1]; module
  have e : det3 (x 2 - x 6) (x 3 - x 6) (x 4 - x 3) = (q 0 0 * q 1 1 - q 0 1 * q 1 0) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
    rw [e3, H.a0]
    nth_rewrite 1 [e2]
    rw [det_lin]; ring
  rw [e, g23, nm, H.ng2]
  exact mul_pos_of_neg_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) hD)

/-! ## The view between two edge views -/

/-- The point where the line from the tip to `A l` meets the plane of the other three vertices next to the tip. -/
noncomputable def P (q : Fin 3 → Fin 3 → ℝ) (l m : Fin 3) : ℝ := q l m / (∑ n, q l n - 1)

/-- The place of the view. The direction has the coordinates `r`. -/
structure Between (q : Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) (z : ℝ) (r : Fin 3 → ℝ) : Prop where
  z0 : 0 ≤ z
  z1 : z ≤ 1
  sum : r i + r j + r k = 1
  n0 : 0 ≤ r i
  m0 : r i ≤ P q i i
  l1 : (1 - z) * P q j j + z * P q k j ≤ r j
  m1 : r j ≤ P q i j
  l2 : (1 - z) * P q j k + z * P q k k ≤ r k
  m2 : r k ≤ P q i k
  tie : r i = P q i i ∨ r j = (1 - z) * P q j j + z * P q k j ∧ r k = (1 - z) * P q j k + z * P q k k

theorem mean_lt {c s t z y : ℝ} (z0 : 0 ≤ z) (z1 : z ≤ 1) (hs : c ≤ s) (ht : c < t) (h : (1 - z) * s + z * t ≤ y) : c ≤ y := by
  linarith [mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 hs), mul_nonneg z0 (sub_nonneg.2 ht.le)]

/-! ## The solid with its ten faces -/

/-- The solid with the outer normals of its ten faces, and the values of the normals at the three edges of the tip. -/
structure Model (x : Fin 7 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c h : Fin 3 → ℝ) (t f g : Fin 3 → ℝ³) (m : ℝ³) : Prop where
  solid : Solid x q t f g
  shape : Shape q n c
  det : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)
  top : IsOuterNormal x {3, 4, 5} m
  ntop : ⟪m, x 3 - x 6⟫ = 1
  gn : ∀ i, ⟪g i, x 0 - x 6⟫ = n i 0 ∧ ⟪g i, x 1 - x 6⟫ = n i 1 ∧ ⟪g i, x 2 - x 6⟫ = n i 2
  fn : ⟪f 0, x 0 - x 6⟫ = 1 - 1 / c 0 ∧ ⟪f 1, x 1 - x 6⟫ = 1 - 1 / c 1 ∧ ⟪f 2, x 2 - x 6⟫ = 1 - 1 / c 2
  mn : ⟪m, x 0 - x 6⟫ = h 0 ∧ ⟪m, x 1 - x 6⟫ = h 1 ∧ ⟪m, x 2 - x 6⟫ = h 2

theorem exists_model {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (hD : 0 < det3 (p 0) (p 1) (p 2)) :
    ∃ t f g m, Model (pts p q) q n c h t f g m := by
  obtain ⟨t, f, g, H, gn, fn⟩ := S.solid hD.ne'
  obtain ⟨m, h1, h2, h3⟩ := exists_top (h := h) (q := q) hD.ne' hh
  have x0 : pts p q 0 - pts p q 6 = p 0 := sub_zero _
  have x1 : pts p q 1 - pts p q 6 = p 1 := sub_zero _
  have x2 : pts p q 2 - pts p q 6 = p 2 := sub_zero _
  exact ⟨t, f, g, m, H, S, by rw [x0, x1, x2]; exact hD, h1, h2, fun i => by rw [x0, x1, x2]; exact ⟨gn i 0, gn i 1, gn i 2⟩, by rw [x0, x1, x2]; exact ⟨fn 0, fn 1, fn 2⟩,
    by rw [x0, x1, x2]; exact ⟨h3 0, h3 1, h3 2⟩⟩

theorem sum_three {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → ℝ) : ∑ l, F l = F i + F j + F k := by
  revert hij hjk hik; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

theorem Shape.R_pos {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) (l : Fin 3) : 0 < ∑ n, q l n - 1 :=
  pos_of_mul_pos_right (by rw [S.diag]; exact S.pos l l) (S.c_pos l).le

theorem Shape.P_diag {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) (l : Fin 3) : P q l l = c l := by
  rw [P, div_eq_iff (Shape.R_pos S l).ne', S.diag]

theorem Shape.P_lt {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) {l m : Fin 3} (h : m ≠ l) : P q m m < P q l m := by
  rw [Shape.P_diag S, P, lt_div_iff₀ (Shape.R_pos S l)]; exact S.off m l h

theorem P_pos {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) (l m : Fin 3) : 0 < P q l m := div_pos (S.pos l m) (Shape.R_pos S l)

theorem P_mul {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) (l m : Fin 3) : P q l m * (∑ n, q l n - 1) = q l m := div_mul_cancel₀ _ (Shape.R_pos S l).ne'

/-- The value of a plane `F` at the point where the line from the tip to `A l` meets the plane of the `p m`. -/
theorem plane {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → ℝ) (l : Fin 3) :
    (1 - F i) * P q l i + (1 - F j) * P q l j + (1 - F k) * P q l k = 1 + (1 - ∑ m, F m * q l m) / (∑ m, q l m - 1) := by
  have R := (Shape.R_pos S l).ne'
  have e : ∑ m, q l m = q l i + q l j + q l k := sum_three hij hjk hik _
  rw [P, P, P, sum_three hij hjk hik fun m => F m * q l m]
  field_simp
  rw [e]; ring

/-! ## Views with the outline `p j`, `p k`, `A j`, `A k` -/

/-- The signs of the faces in the direction `∑ l, r l • p l`. The next to last three say this for the faces `p i`, `A j`, `A k` and so on, and the last one for the face `A 0`, `A 1`, `A 2`. -/
structure View (n : Fin 3 → Fin 3 → ℝ) (c h : Fin 3 → ℝ) (i j k : Fin 3) (r : Fin 3 → ℝ) : Prop where
  n0 : 0 ≤ r i
  m0 : r i ≤ c i * ∑ l, r l
  m1 : c j * ∑ l, r l ≤ r j
  m2 : c k * ∑ l, r l ≤ r k
  g0 : ∑ l, n i l * r l ≤ 0
  g1 : 0 ≤ ∑ l, n j l * r l
  g2 : 0 ≤ ∑ l, n k l * r l
  top : 0 < ∑ l, h l * r l

theorem View.sum_pos {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (V : View n c h i j k r) (hc : ∀ l, 0 < c l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < ∑ l, r l := by
  obtain ⟨n0, m0, m1, m2, -, -, -, top⟩ := V
  have s0 : 0 ≤ ∑ l, r l := nonneg_of_mul_nonneg_right (n0.trans m0) (hc i)
  refine s0.lt_of_ne fun e => ?_
  rw [← e, mul_zero] at m0 m1 m2
  rw [sum_three hij hjk hik r] at e
  rw [sum_three hij hjk hik fun l => h l * r l, show r i = 0 by linarith, show r j = 0 by linarith, show r k = 0 by linarith] at top
  simp at top

theorem View.pos {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (V : View n c h i j k r) (hc : ∀ l, 0 < c l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : 0 < r j ∧ 0 < r k :=
  have s := V.sum_pos hc hij hjk hik
  ⟨(mul_pos (hc j) s).trans_le V.m1, (mul_pos (hc k) s).trans_le V.m2⟩

theorem View.perm {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} (V : View n c h (π 0) (π 1) (π 2) r) : View (fun i j => n (π i) (π j)) (c ∘ π) (h ∘ π) 0 1 2 (r ∘ π) := by
  have e : ∑ l, (r ∘ π) l = ∑ l, r l := Equiv.sum_comp π r
  have e' : ∀ F : Fin 3 → ℝ, ∑ l, F (π l) * (r ∘ π) l = ∑ l, F l * r l := fun F => Equiv.sum_comp π fun l => F l * r l
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := V
  exact ⟨h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4, by rw [e' (n (π 0))]; exact h5, by rw [e' (n (π 1))]; exact h6, by rw [e' (n (π 2))]; exact h7, (h8.trans_eq (e' h).symm)⟩

/-- A view between the directions from `p i` to `A j` and from `p i` to `A k`. -/
theorem Between.view {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (B : Between q i j k z r) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : View n c h i j k r := by
  obtain ⟨z0, z1, sum, b0, b0', l1, b1, l2, b2, tie⟩ := B
  have s : ∑ l, r l = 1 := (sum_three hij hjk hik r).trans sum
  have F0 : ∀ F : Fin 3 → ℝ, ∑ l, F l * r l = 1 - ((1 - F i) * r i + (1 - F j) * r j + (1 - F k) * r k) := fun F => by
    rw [sum_three hij hjk hik fun l => F l * r l]; linear_combination sum
  -- a point `A l` in the plane `F`
  have on : ∀ (F : Fin 3 → ℝ) l, ∑ m, F m * q l m = 1 → (1 - F i) * P q l i + (1 - F j) * P q l j + (1 - F k) * P q l k = 1 := fun F l e => by
    rw [plane S hij hjk hik, e, sub_self, zero_div, add_zero]
  have tot : ∀ l, P q l i + P q l j + P q l k = 1 + 1 / (∑ m, q l m - 1) := fun l => by simpa using plane S hij hjk hik (fun _ => 0) l
  have E := fun l => one_div_pos.2 (Shape.R_pos S l)
  have r1 : P q j j ≤ r j := mean_lt z0 z1 le_rfl (Shape.P_lt S hjk) l1
  have r2 : P q k k ≤ r k := mean_lt (z := 1 - z) (t := P q j k) (by linarith) (by linarith) le_rfl (Shape.P_lt S hjk.symm) (by linarith)
  have a1 := on (n i) j (S.face i j hij).2
  have a2 := on (n i) k (S.face i k hik).2
  have a3 := on (n j) i (S.face j i hij.symm).2
  have a4 := on (n k) i (S.face k i hik.symm).2
  have h0 := on h i (hh i).2
  have h1 := on h j (hh j).2
  have h2 := on h k (hh k).2
  rw [S.one] at a1 a2 a3 a4
  refine ⟨b0, by rw [s, ← Shape.P_diag S]; linarith, by rw [s, ← Shape.P_diag S]; linarith, by rw [s, ← Shape.P_diag S]; linarith, ?_, ?_, ?_, ?_⟩
  · rw [F0, S.one]
    linarith [mul_nonneg (sub_pos.2 (S.face i j hij).1).le (sub_nonneg.2 l1), mul_nonneg (sub_pos.2 (S.face i k hik).1).le (sub_nonneg.2 l2), congrArg ((1 - z) * ·) a1, congrArg (z * ·) a2]
  · rw [F0, S.one]
    linarith [mul_nonneg (sub_pos.2 (S.face j i hij.symm).1).le (sub_nonneg.2 b0'), mul_nonneg (sub_pos.2 (S.face j k hjk).1).le (sub_nonneg.2 b2)]
  · rw [F0, S.one]
    linarith [mul_nonneg (sub_pos.2 (S.face k i hik.symm).1).le (sub_nonneg.2 b0'), mul_nonneg (sub_pos.2 (S.face k j hjk.symm).1).le (sub_nonneg.2 b1)]
  · rw [F0]
    have hi := sub_pos.2 (hh i).1
    have hj := sub_pos.2 (hh j).1
    have hk := sub_pos.2 (hh k).1
    rcases tie with tie | ⟨tie1, tie2⟩
    · rw [tie]
      have := tot i
      have := E i
      rcases b1.lt_or_eq with b1 | b1
      · linarith [mul_pos hj (sub_pos.2 b1), mul_nonneg hk.le (sub_nonneg.2 b2)]
      · linarith [mul_pos hk (by linarith : 0 < P q i k - r k), congrArg ((1 - h j) * ·) b1]
    · have ri : r i = (1 - z) * P q j i + z * P q k i - ((1 - z) * (1 / (∑ m, q j m - 1)) + z * (1 / (∑ m, q k m - 1))) := by
        linear_combination sum - tie1 - tie2 - (1 - z) * tot j - z * tot k
      have m : 0 < (1 - z) * (1 / (∑ m, q j m - 1)) + z * (1 / (∑ m, q k m - 1)) := by
        rcases z1.lt_or_eq with z1 | z1
        · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (E j)) (mul_nonneg z0 (E k).le)
        · rw [z1]; linarith [E k]
      have e : 1 - ((1 - h i) * r i + (1 - h j) * r j + (1 - h k) * r k) = (1 - h i) * ((1 - z) * (1 / (∑ m, q j m - 1)) + z * (1 / (∑ m, q k m - 1))) := by
        rw [ri, tie1, tie2]; linear_combination -(1 - z) * h1 - z * h2
      rw [e]; exact mul_pos hi m

/-- The direction from `p i` to `A j`. The two conditions say that it is on the right side of the faces `p j`, `p k`, `A i` and `p j`, `A i`, `A k`. -/
theorem edge_view {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h1 : 1 ≤ q j i) (h2 : q j i - 1 ≤ c i * (∑ m, q j m - 1)) (h3 : n j i ≤ ∑ m, n j m * q j m) :
    View n c h i j k fun m => q j m - if m = i then 1 else 0 := by
  have s : ∑ m, (q j m - if m = i then 1 else 0) = ∑ m, q j m - 1 := by simp
  have e : ∀ F : Fin 3 → ℝ, ∑ m, F m * (q j m - if m = i then 1 else 0) = ∑ m, F m * q j m - F i := fun F => by simp [mul_sub]
  constructor
  · simp [h1]
  · rw [s]; simpa using h2
  · rw [s, S.diag]; simp [hij.symm]
  · rw [s]; simpa [hik.symm] using (S.off k j hjk.symm).le
  · rw [e, (S.face i j hij).2, S.one, sub_self]
  · rw [e]; linarith
  · rw [e, (S.face k j hjk.symm).2]; linarith [(S.face k i hik.symm).1]
  · rw [e, (hh j).2]; linarith [(hh i).1]

section
variable {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ}

/-- The signs of the faces, with normals. -/
theorem View.signs (V : View n c h 0 1 2 r) (M : Model x q n c h t f g m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) :
    (0 < r 1 ∧ 0 < r 2) ∧ (⟪t 0, u⟫ = -r 0 ∧ ⟪t 1, u⟫ < 0 ∧ ⟪t 2, u⟫ < 0) ∧ (0 ≤ ⟪f 0, u⟫ ∧ ⟪f 1, u⟫ ≤ 0 ∧ ⟪f 2, u⟫ ≤ 0) ∧ (⟪g 0, u⟫ ≤ 0 ∧ 0 ≤ ⟪g 1, u⟫ ∧ 0 ≤ ⟪g 2, u⟫) ∧ 0 < ⟪m, u⟫ := by
  obtain ⟨r1, r2⟩ := V.pos M.shape.c_pos (by decide) (by decide) (by decide)
  obtain ⟨H, S, -, -, -, gn, ⟨f0, f1, f2⟩, m0, m1, m2⟩ := M
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, t5, t6⟩ := H.tip
  obtain ⟨-, v1, v2, v3, v4, v5, v6, v7⟩ := V
  rw [Fin.sum_univ_three] at v1 v2 v3 v4 v5 v6 v7
  have dv : ∀ l, r l / c l * c l = r l := fun l => div_mul_cancel₀ _ (S.c_pos l).ne'
  have ev : ∀ i, ⟪g i, u⟫ = n i 0 * r 0 + n i 1 * r 1 + n i 2 * r 2 := fun i => by rw [hu, comb, (gn i).1, (gn i).2.1, (gn i).2.2]; ring
  refine ⟨⟨r1, r2⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hu, comb, H.nt0, t1, t2]; ring
  · rw [hu, comb, H.nt1, t3, t4]; linarith
  · rw [hu, comb, H.nt2, t5, t6]; linarith
  · rw [hu, comb, H.nf0, a1, f0]
    have := (div_le_iff₀' (S.c_pos 0)).2 v1
    linarith [show r 0 * (1 / c 0) = r 0 / c 0 by ring]
  · rw [hu, comb, H.nf1, a2, f1]
    have := (le_div_iff₀' (S.c_pos 1)).2 v2
    linarith [show r 1 * (1 / c 1) = r 1 / c 1 by ring]
  · rw [hu, comb, H.nf2, a3, f2]
    have := (le_div_iff₀' (S.c_pos 2)).2 v3
    linarith [show r 2 * (1 / c 2) = r 2 / c 2 by ring]
  · rw [ev]; exact v4
  · rw [ev]; exact v5
  · rw [ev]; exact v6
  · rw [hu, comb, m0, m1, m2]; linarith

theorem cramer (a b c u : ℝ³) : det3 a b c • u = det3 u b c • a + det3 a u c • b + det3 a b u • c := by
  ext l
  fin_cases l <;> simp [det3] <;> ring

/-- The faces `x 1`, `x 3`, `x 5` and `x 2`, `x 3`, `x 4` are opposite faces at the corner `x 3`. So they are not both edge-on if the other two faces at `x 3` have these signs. -/
theorem not_both (M : Model x q n c h t f g m) (h0 : 0 ≤ ⟪f 0, u⟫) (h1 : 0 < ⟪m, u⟫) : ¬ (⟪g 1, u⟫ = 0 ∧ ⟪g 2, u⟫ = 0) := by
  rintro ⟨e1, e2⟩
  obtain ⟨H, S, hD, hm, nm, -⟩ := M
  have D : det3 (x 1 - x 3) (x 5 - x 3) (x 3 - x 6) ≠ 0 := by
    have k : q 0 0 * q 2 2 < q 0 2 * q 2 0 := by
      have k1 := S.off 0 2 (by decide)
      have k2 := S.off 2 0 (by decide)
      have R0 := Shape.R_pos S 0
      have R2 := Shape.R_pos S 2
      have := mul_lt_mul'' k1 k2 (mul_pos (S.c_pos 0) R2).le (mul_pos (S.c_pos 2) R0).le
      rw [← S.diag 0, ← S.diag 2]; linarith
    have e1 : x 1 - x 3 = (-q 0 0) • (x 0 - x 6) + (1 - q 0 1) • (x 1 - x 6) + (-q 0 2) • (x 2 - x 6) := by rw [show x 1 - x 3 = (x 1 - x 6) - (x 3 - x 6) by abel, H.a0]; module
    have e2 : x 5 - x 3 = (q 2 0 - q 0 0) • (x 0 - x 6) + (q 2 1 - q 0 1) • (x 1 - x 6) + (q 2 2 - q 0 2) • (x 2 - x 6) := by rw [show x 5 - x 3 = (x 5 - x 6) - (x 3 - x 6) by abel, H.a0, H.a2]; module
    have e : det3 (x 1 - x 3) (x 5 - x 3) (x 3 - x 6) = (q 0 0 * q 2 2 - q 0 2 * q 2 0) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by
      rw [e1, e2, H.a0, det_lin]; ring
    rw [e]; exact mul_ne_zero (by linarith) hD.ne'
  have C := cramer (x 1 - x 3) (x 5 - x 3) (x 3 - x 6) u
  have g13 : ⟪g 1, x 3 - x 6⟫ = 1 := (same H.g1 (i := 1) (by decide) (by decide)).trans H.ng1
  have c1 := congrArg (⟪g 1, ·⟫) C
  simp only [inner_add_right, real_inner_smul_right, e1, g13, inner_eq H.g1 (i := 3) (j := 1) (by decide) (by decide), inner_eq H.g1 (i := 3) (j := 5) (by decide) (by decide)] at c1
  have c0 : det3 (x 1 - x 3) (x 5 - x 3) u = 0 := by linarith
  rw [c0, zero_smul, add_zero] at C
  have c2 := congrArg (⟪g 2, ·⟫) C
  have c3 := congrArg (⟪f 0, ·⟫) C
  have c4 := congrArg (⟪m, ·⟫) C
  simp only [inner_add_right, real_inner_smul_right, e2, inner_eq H.f0 (i := 3) (j := 1) (by decide) (by decide), inner_eq hm (i := 3) (j := 5) (by decide) (by decide)] at c2 c3 c4
  have i1 := inner_lt H.g2 (i := 3) (j := 1) (by decide) (by decide)
  have i2 := inner_lt H.g2 (i := 3) (j := 5) (by decide) (by decide)
  have i3 := inner_lt H.f0 (i := 3) (j := 5) (by decide) (by decide)
  have i4 := inner_lt hm (i := 3) (j := 1) (by decide) (by decide)
  generalize det3 (x 1 - x 3) (x 5 - x 3) (x 3 - x 6) = D at *
  generalize det3 u (x 5 - x 3) (x 3 - x 6) = α at *
  generalize det3 (x 1 - x 3) u (x 3 - x 6) = β at *
  rcases lt_or_gt_of_ne D with d | d
  · have hα : 0 < α := by
      by_contra! k
      linarith [mul_neg_of_neg_of_pos d h1, mul_nonneg (neg_nonneg.2 k) (neg_pos.2 i4).le]
    have hβ : 0 ≤ β := by
      by_contra! k
      linarith [mul_nonneg (neg_pos.2 d).le h0, mul_pos (neg_pos.2 k) (neg_pos.2 i3)]
    linarith [mul_pos hα (neg_pos.2 i1), mul_nonneg hβ (neg_pos.2 i2).le]
  · have hα : α < 0 := by
      by_contra! k
      linarith [mul_pos d h1, mul_nonneg k (neg_pos.2 i4).le]
    have hβ : β ≤ 0 := by
      by_contra! k
      linarith [mul_nonneg d.le h0, mul_pos k (neg_pos.2 i3)]
    linarith [mul_pos (neg_pos.2 hα) (neg_pos.2 i1), mul_nonneg (neg_nonneg.2 hβ) (neg_pos.2 i2).le]

/-- The tilt: All faces that are edge-on get the right sign. -/
theorem exists_tilt (H : Solid x q t f g) (h : ¬ (⟪g 1, u⟫ = 0 ∧ ⟪g 2, u⟫ = 0)) :
    ∃ w : ℝ³, 0 < ⟪t 0, w⟫ ∧ 0 < ⟪f 0, w⟫ ∧ ⟪f 1, w⟫ < 0 ∧ ⟪f 2, w⟫ < 0 ∧ ⟪g 0, w⟫ < 0 ∧ (⟪g 1, u⟫ = 0 → 0 < ⟪g 1, w⟫) ∧ (⟪g 2, u⟫ = 0 → 0 < ⟪g 2, w⟫) := by
  obtain ⟨⟨a1, a2, a3⟩, -, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨t1, t2⟩, -⟩ := H.tip
  have n01 := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have n02 := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
  have n10 := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  have n12 := (less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq H.ng1
  have n20 := (less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq H.ng2
  have n21 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  -- the tilt `-(α + β) p 0 + β p 1 + α p 2`
  have key : ∀ α β : ℝ, 0 < α → 0 < β → (⟪g 1, u⟫ = 0 → α * (1 - ⟪g 1, x 2 - x 6⟫) < (α + β) * (1 - ⟪g 1, x 0 - x 6⟫)) →
      (⟪g 2, u⟫ = 0 → β * (1 - ⟪g 2, x 1 - x 6⟫) < (α + β) * (1 - ⟪g 2, x 0 - x 6⟫)) →
      ∃ w : ℝ³, 0 < ⟪t 0, w⟫ ∧ 0 < ⟪f 0, w⟫ ∧ ⟪f 1, w⟫ < 0 ∧ ⟪f 2, w⟫ < 0 ∧ ⟪g 0, w⟫ < 0 ∧ (⟪g 1, u⟫ = 0 → 0 < ⟪g 1, w⟫) ∧ (⟪g 2, u⟫ = 0 → 0 < ⟪g 2, w⟫) := by
    intro α β hα hβ k1 k2
    refine ⟨(-(α + β)) • (x 0 - x 6) + β • (x 1 - x 6) + α • (x 2 - x 6), ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
    · rw [comb, H.nt0, t1, t2]; linarith
    · rw [comb, H.nf0, a1]; linarith [mul_pos (add_pos hα hβ) (sub_pos.2 c0)]
    · rw [comb, H.nf1, a2]; linarith [mul_pos hβ (sub_pos.2 c1)]
    · rw [comb, H.nf2, a3]; linarith [mul_pos hα (sub_pos.2 c2)]
    · rw [comb, H.ng0]; linarith [mul_pos hβ (sub_pos.2 n01), mul_pos hα (sub_pos.2 n02)]
    · rw [comb, H.ng1]; linarith [k1 h]
    · rw [comb, H.ng2]; linarith [k2 h]
  by_cases h1 : ⟪g 1, u⟫ = 0
  · refine key (1 - ⟪g 1, x 0 - x 6⟫) (1 - ⟪g 1, x 2 - x 6⟫) (by linarith) (by linarith) (fun _ => ?_) fun h2 => absurd ⟨h1, h2⟩ h
    linarith [mul_pos (sub_pos.2 n10) (sub_pos.2 n10)]
  · refine key (1 - ⟪g 2, x 1 - x 6⟫) (1 - ⟪g 2, x 0 - x 6⟫) (by linarith) (by linarith) (fun h2 => absurd h2 h1) fun _ => ?_
    linarith [mul_pos (sub_pos.2 n20) (sub_pos.2 n20)]

theorem lex_pos {A B : ℝ} (h : 0 ≤ A) (h' : A = 0 → 0 < B) : 0 < A ∨ A = 0 ∧ 0 < B := by
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h.symm, h' h.symm⟩

theorem lex_neg {A B : ℝ} (h : A ≤ 0) (h' : B < 0) : A < 0 ∨ A = 0 ∧ B < 0 := by
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h, h'⟩

/-- **The two outlines.** If the edge from the tip to `x 0` is not edge-on, the outline is `x 1`, `x 2`, `x 4`, `x 5`. Otherwise it also has the corner `x 6`, for the same tilt. -/
theorem View.outlines (V : View n c h 0 1 2 r) (M : Model x q n c h t f g m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) :
    ∃ w, Side x u w 2 4 ∧ Side x u w 4 5 ∧ Side x u w 5 1 ∧ (0 < r 0 → Side x u w 1 2) ∧ (r 0 = 0 → Side x u w 1 6 ∧ Side x u w 6 2) := by
  obtain ⟨-, ⟨t0, t1, t2⟩, ⟨f0, f1, f2⟩, ⟨g0, g1, g2⟩, m0⟩ := V.signs M hu
  have no := not_both M f0 m0
  obtain ⟨H, -, hD, hm, nm, -⟩ := M
  obtain ⟨w, w0, w1, w2, w3, w4, w5, w6⟩ := exists_tilt H no
  obtain ⟨-, -, -, -, m24, -⟩ := H.sides hD u w
  obtain ⟨-, -, -, -, -, -, m61, m26⟩ := H.sides hD (-u) (-w)
  obtain ⟨m12, m51, -⟩ := H.sides' hD u w
  obtain ⟨m45, -⟩ := H.sides_top hD hm nm u w
  refine ⟨w, m24 (lex_pos g2 w6) (lex_neg f1 w2), m45 (.inl m0) (lex_neg g0 w4), m51 (lex_pos g1 w5) (lex_neg f2 w3), fun h => m12 (lex_pos f0 fun _ => w1) (.inl (by linarith)), fun h => ⟨?_, ?_⟩⟩
  · refine side_rev (m61 (.inl ?_) (.inr ⟨?_, ?_⟩)) <;> rw [inner_neg_right] <;> linarith
  · refine side_rev (m26 (.inl ?_) (.inr ⟨?_, ?_⟩)) <;> rw [inner_neg_right] <;> linarith

/-- **One hill at a view with this outline.** -/
theorem View.hill (V : View n c h 0 1 2 r) (M : Model x q n c h t f g m) (hu : u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6)) (h1 : ⟪x 1 - x 6, u⟫ < ⟪x 5 - x 6, u⟫)
    (h2 : ⟪x 2 - x 6, u⟫ < ⟪x 4 - x 6, u⟫ ∨ ⟪x 5 - x 6, u⟫ < ⟪x 4 - x 6, u⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨r1, r2⟩, -, -, -, m0⟩ := V.signs M hu
  obtain ⟨w, s1, s2, s3, s4, s5⟩ := V.outlines M hu
  have H := M.solid
  have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at m0; exact lt_irrefl _ m0
  have p2 : ⟪x 4 - x 6, u⟫ ≤ ⟪x 2 - x 6, u⟫ → ⟪x 4 - x 6, u⟫ ≤ ⟪x 5 - x 6, u⟫ → False := fun a b => h2.elim (fun h => not_lt.2 a h) fun h => not_lt.2 b h
  rcases V.n0.lt_or_eq with h | h
  · exact rim4 H.injective hu0 1 2 4 5 (by decide) (s4 h) s1 s2 s3 (fun _ a _ _ => not_lt.2 a h1) fun _ a _ b => p2 a b
  · obtain ⟨s6, s7⟩ := s5 h.symm
    refine hill5 H.injective hu0 1 6 2 4 5 (by decide) s6 s7 s1 s2 s3 h1 (fun a b => ?_) p2
    rw [sub_self, inner_zero_left] at a b
    have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
    nth_rewrite 1 [hu] at U
    rw [comb', ← h] at U
    linarith [mul_nonneg r1.le (neg_nonneg.2 a), mul_nonneg r2.le (neg_nonneg.2 b)]

end

/-! ### The higher diagonal of the outline -/

/-- With this order of the two faces, the outline turns left, and not by zero. -/
theorem turn_pos {i j k : Fin 7} (h : Side x w 0 i j) (hi : k ≠ i) (hj : k ≠ j) : 0 < det3 (x j - x i) (x k - x j) w := by
  obtain ⟨F, G, S, S', hF, hG, hS, hd, h1, h2⟩ := side_strict h
  have mi : i ∈ S ∩ S' := by rw [hS]; simp
  have mj : j ∈ S ∩ S' := by rw [hS]; simp
  have mk : k ∉ S ∩ S' := by rw [hS]; simp [hi, hj]
  rw [Finset.mem_inter] at mi mj
  rw [Finset.mem_inter, not_and_or] at mk
  have e := gram F G (x j - x i) (x j - x i) (x k - x j) w
  rw [inner_eq hF mi.1 mj.1, inner_eq hG mi.2 mj.2] at e
  have a1 := inner_le hF mj.1 k
  have a2 := inner_le hG mj.2 k
  have b1 := mul_nonneg (neg_nonneg.2 a1) (neg_pos.2 h2).le
  have b2 := mul_nonneg (neg_nonneg.2 a2) h1.le
  have b3 : 0 < -⟪F, x k - x j⟫ * -⟪G, w⟫ + -⟪G, x k - x j⟫ * ⟪F, w⟫ := by
    rcases mk with mk | mk
    · exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.2 (inner_lt hF mj.1 mk)) (neg_pos.2 h2)) b2
    · exact add_pos_of_nonneg_of_pos b1 (mul_pos (neg_pos.2 (inner_lt hG mj.2 mk)) h1)
  have hne : x j - x i ≠ 0 := fun h0 => by rw [h0] at hd; simp [det3] at hd
  have b4 := mul_pos (real_inner_self_pos.2 hne) b3
  refine pos_of_mul_pos_right ?_ hd.le
  rw [e]; linarith

/-- The heights of four points. The left side compares the two diagonals at the point where they cross in the shadow. -/
theorem crossing (a b c d u : ℝ³) : det3 (d - c) (b - d) u * ⟪a, u⟫ + det3 (b - a) (d - b) u * ⟪c, u⟫ - det3 (d - c) (a - d) u * ⟪b, u⟫ - det3 (b - a) (c - b) u * ⟪d, u⟫ =
    -(det3 (b - a) (c - a) (d - a) * ⟪u, u⟫) := by
  simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  ring

/-- **The higher diagonal.** The outline next to `u` is `a`, `b`, `c`, `d`. If `b` is lower than `c`, and if the diagonal from `b` to `d` is not below the other one, then there is one hill. The last condition does not depend on `u`. -/
theorem high_diagonal (hx : Function.Injective x) {a b c d : Fin 7} (hn : Function.Injective ![a, b, c, d]) (h1 : Side x u v a b) (h2 : Side x u v b c) (h3 : Side x u v c d) (h4 : Side x u v d a)
    (hb : ⟪x b - x 6, u⟫ < ⟪x c - x 6, u⟫) (hd : 0 ≤ det3 (x b - x a) (x c - x a) (x d - x a)) : IsLocallyRupert (Finset.univ.image x) := by
  have near : ∀ᶠ s : ℝ in 𝓝[>] 0, ⟪x b - x 6, u + s • v⟫ < ⟪x c - x 6, u + s • v⟫ := by
    have := pos_near (N := x c - x b) (u := u) (v := v) (.inl (by rw [show x c - x b = (x c - x 6) - (x b - x 6) by abel, inner_sub_left]; linarith))
    filter_upwards [this] with s hs
    rw [show x c - x b = (x c - x 6) - (x b - x 6) by abel, inner_sub_left] at hs
    linarith
  obtain ⟨s, k1, k2, k3, k4, k5⟩ := (((side_near h1).and ((side_near h2).and ((side_near h3).and ((side_near h4).and near))))).exists
  have ne : ∀ i j : Fin 4, i ≠ j → ![a, b, c, d] i ≠ ![a, b, c, d] j := fun i j h => hn.ne h
  have T1 := turn_pos k3 (ne 1 2 (by decide)) (ne 1 3 (by decide))
  have T2 := turn_pos k1 (ne 3 0 (by decide)) (ne 3 1 (by decide))
  have T3 := turn_pos k3 (ne 0 2 (by decide)) (ne 0 3 (by decide))
  have T4 := turn_pos k1 (ne 2 0 (by decide)) (ne 2 1 (by decide))
  have hw : u + s • v ≠ 0 := fun h => by rw [h] at T1; simp [det3] at T1
  change 0 < det3 (x d - x c) (x b - x d) _ at T1
  change 0 < det3 (x b - x a) (x d - x b) _ at T2
  change 0 < det3 (x d - x c) (x a - x d) _ at T3
  change 0 < det3 (x b - x a) (x c - x b) _ at T4
  refine rim4 hx hw a b c d hn k1 k2 k3 k4 (fun i1 i2 i3 i4 => ?_) fun _ i2 _ _ => not_lt.2 i2 k5
  have C := crossing (x a - x 6) (x b - x 6) (x c - x 6) (x d - x 6) (u + s • v)
  have C' := crossing (x a - x 6) (x b - x 6) (x c - x 6) (x d - x 6) (u + s • v)
  simp only [sub_sub_sub_cancel_right] at C
  have S : det3 (x d - x c) (x b - x d) (u + s • v) + det3 (x b - x a) (x d - x b) (u + s • v) = det3 (x d - x c) (x a - x d) (u + s • v) + det3 (x b - x a) (x c - x b) (u + s • v) := by
    simp only [det3, PiLp.sub_apply]; ring
  have G := mul_nonneg hd (real_inner_self_nonneg (x := u + s • v))
  generalize det3 (x d - x c) (x b - x d) (u + s • v) = α at *
  generalize det3 (x b - x a) (x d - x b) (u + s • v) = β at *
  generalize det3 (x d - x c) (x a - x d) (u + s • v) = γ at *
  generalize det3 (x b - x a) (x c - x b) (u + s • v) = δ at *
  generalize ⟪x a - x 6, u + s • v⟫ = Ha at *
  generalize ⟪x b - x 6, u + s • v⟫ = Hb at *
  generalize ⟪x c - x 6, u + s • v⟫ = Hc at *
  generalize ⟪x d - x 6, u + s • v⟫ = Hd at *
  -- `(α + β) * (γ + δ)` times the difference of the heights at the crossing
  have e : (α + β) * (α * Ha + β * Hc - γ * Hb - δ * Hd) = γ * α * (Ha - Hb) + γ * β * (Hc - Hb) + δ * α * (Ha - Hd) + δ * β * (Hc - Hd) := by
    have : α = γ + δ - β := by linarith
    rw [this]; ring
  have p1 := mul_pos (mul_pos T3 T2) (sub_pos.2 k5)
  have p2 := mul_nonneg (mul_pos T3 T1).le (sub_nonneg.2 i1)
  have p3 := mul_nonneg (mul_pos T4 T1).le (sub_nonneg.2 i2)
  have p4 := mul_nonneg (mul_pos T4 T2).le (sub_nonneg.2 i4)
  have p5 : (α + β) * (α * Ha + β * Hc - γ * Hb - δ * Hd) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (add_pos T1 T2).le (by rw [C]; linarith)
  linarith

/-! ## All orders of the indices, and both orientations -/

theorem points_neg (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : pts (fun i => -p i) q = fun i => -pts p q i := by
  ext1 i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change ∑ j, q 0 j • -p j = -∑ j, q 0 j • p j; simp
  · change ∑ j, q 1 j • -p j = -∑ j, q 1 j • p j; simp
  · change ∑ j, q 2 j • -p j = -∑ j, q 2 j • p j; simp
  · change (0 : ℝ³) = -0; simp

/-- We can assume that the three edges at the tip have a positive determinant. -/
theorem of_det_pos {q : Fin 3 → Fin 3 → ℝ} (C : (Fin 3 → ℝ³) → Prop) (hC : ∀ p, C p → C fun i => -p i) (h : ∀ p, C p → 0 < det3 (p 0) (p 1) (p 2) → IsLocallyRupert (tipAndTwoTriangles p q))
    (hp : LinearIndependent ℝ p) (c : C p) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := DistortedTriangle.det3_ne_zero_of_distinct hp (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rcases lt_or_gt_of_ne hD with hD | hD
  · have := h (fun i => -p i) (hC p c) (by rw [det_neg]; linarith)
    rw [← image_pts, points_neg] at this
    rw [← image_pts]
    exact of_neg this
  · exact h p c hD

theorem P_perm (q : Fin 3 → Fin 3 → ℝ) (π : Equiv.Perm (Fin 3)) (l m : Fin 3) : P (fun i j => q (π i) (π j)) l m = P q (π l) (π m) := by
  rw [P, P, Equiv.sum_comp π fun j => q (π l) j]

/-- We can assume that the indices are `0`, `1`, `2` and that the three edges at the tip have a positive determinant. -/
theorem of_order {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (C : Equiv.Perm (Fin 3) → (Fin 3 → ℝ³) → Prop) (hC : ∀ π p, C π p → C π fun i => -p i) (h0 : ∀ π : Equiv.Perm (Fin 3), π 0 = i → π 1 = j → π 2 = k → C π (p ∘ π))
    (main : ∀ (π : Equiv.Perm (Fin 3)) (p' : Fin 3 → ℝ³), π 0 = i → π 1 = j → π 2 = k → C π p' → ∀ t f g m, Model (pts p' fun i j => q (π i) (π j)) (fun i j => q (π i) (π j)) (fun i j => n (π i) (π j)) (c ∘ π) (h ∘ π) t f g m →
      IsLocallyRupert (Finset.univ.image (pts p' fun i j => q (π i) (π j)))) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨π, e0, e1, e2⟩ := exists_perm hij hjk hik
  rw [← points_perm p q π]
  refine of_det_pos (C π) (hC π) (fun p' c' hD => ?_) (hp.comp _ π.injective) (h0 π e0 e1 e2)
  obtain ⟨t, f, g, m, M⟩ := exists_model (h := h ∘ π) (S.perm π) (fun i => ⟨(hh _).1, by rw [← (hh (π i)).2]; exact Equiv.sum_comp π fun j => h j * q (π i) j⟩) hD
  rw [← image_pts]
  exact main π p' e0 e1 e2 c' t f g m M

/-- One hill at a view with this outline, for all orders of the indices. -/
theorem hill_general {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (V : View n c h i j k r) (hu : u = ∑ l, r l • p l) (h1 : ⟪p j, u⟫ < ⟪∑ m, q k m • p m, u⟫)
    (h2 : ⟪p k, u⟫ < ⟪∑ m, q j m • p m, u⟫ ∨ ⟪∑ m, q k m • p m, u⟫ < ⟪∑ m, q j m • p m, u⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  refine of_order hp S hh hij hjk hik (fun π p' => ∀ u, u = ∑ l, (r ∘ π) l • p' l → ⟪p' 1, u⟫ < ⟪∑ m, q (π 2) (π m) • p' m, u⟫ ∧
    (⟪p' 2, u⟫ < ⟪∑ m, q (π 1) (π m) • p' m, u⟫ ∨ ⟪∑ m, q (π 2) (π m) • p' m, u⟫ < ⟪∑ m, q (π 1) (π m) • p' m, u⟫)) ?_ ?_ ?_
  · intro π p' h u hu
    have := h (-u) (by rw [hu]; simp)
    simpa only [smul_neg, Finset.sum_neg_distrib, inner_neg_left, inner_neg_right] using this
  · rintro π rfl rfl rfl u' hu'
    have e : u' = u := by rw [hu', hu]; exact Equiv.sum_comp π fun l => r l • p l
    have e' : ∀ i, ∑ m, q i (π m) • (p ∘ π) m = ∑ m, q i m • p m := fun i => Equiv.sum_comp π fun m => q i m • p m
    rw [e, e', e']
    exact ⟨h1, h2⟩
  · rintro π p' rfl rfl rfl hyp t f g m M
    have e : ∀ i, pts p' (fun i j => q (π i) (π j)) i - pts p' (fun i j => q (π i) (π j)) 6 = pts p' (fun i j => q (π i) (π j)) i := fun i => sub_zero _
    obtain ⟨h1, h2⟩ := hyp _ rfl
    refine V.perm.hill M (u := ∑ l, (r ∘ π) l • p' l) ?_ ?_ ?_
    · rw [e, e, e, Fin.sum_univ_three]; rfl
    · rw [e, e]; exact h1
    · rw [e, e, e]; exact h2

/-! ## Right angles at the tip -/

/-- The view exists if the interval condition holds. -/
theorem exists_between {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (R : ∀ l, 0 < ∑ n, q l n - 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h1 : (1 - z) * P q j j + z * P q k j ≤ P q i j) (h2 : (1 - z) * P q j k + z * P q k k ≤ P q i k)
    (h3 : (1 - z) * P q j j + z * P q k j + ((1 - z) * P q j k + z * P q k k) ≤ 1) (h0 : 0 < P q i i) : ∃ r, Between q i j k z r := by
  have sum : 1 < P q i i + P q i j + P q i k := by
    have e : P q i i + P q i j + P q i k = ∑ m, P q i m := by revert hij hjk hik; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
    rw [e]
    simp only [P]
    rw [← Finset.sum_div, lt_div_iff₀ (R i)]; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - z) * P q j j + z * P q k j := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E', E' = (1 - z) * P q j k + z * P q k k := ⟨_, rfl⟩
  rw [← hE] at h1 h3
  rw [← hE'] at h2 h3
  have mk : ∀ a b c : ℝ, a + b + c = 1 → 0 ≤ a → a ≤ P q i i → E ≤ b → b ≤ P q i j → E' ≤ c → c ≤ P q i k → (a = P q i i ∨ b = E ∧ c = E') → ∃ r, Between q i j k z r := by
    intro a b c g1 g2 g3 g4 g5 g6 g7 g8
    refine ⟨fun l => if l = i then a else if l = j then b else c, ?_⟩
    constructor <;> (try simp only [ite_true, hij.symm, hik.symm, hjk.symm, ite_false, ← hE, ← hE']) <;> assumption
  rcases le_total (1 - E - E') (P q i i) with h | h
  · exact mk (1 - E - E') E E' (by ring) (by linarith) h le_rfl h1 le_rfl h2 (.inr ⟨rfl, rfl⟩)
  · rcases le_total (P q i j) (1 - P q i i - E') with k | k
    · exact mk (P q i i) (P q i j) (1 - P q i i - P q i j) (by ring) h0.le le_rfl h1 le_rfl (by linarith) (by linarith) (.inl rfl)
    · exact mk (P q i i) (1 - P q i i - E') E' (by ring) h0.le le_rfl (by linarith) k le_rfl h2 (.inl rfl)

/-- With right angles at the tip, `A k` is higher than `p j` if `q k j` is at least `1`. -/
theorem higher {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (h0 : 0 ≤ r i) (h1 : 0 < r j) (h2 : 0 < r k) (hq : ∀ l m, 0 < q l m)
    (h : 1 ≤ q k j) (hu : u = ∑ l, r l • p l) : ⟪p j, u⟫ < ⟪∑ m, q k m • p m, u⟫ := by
  have e : ∀ l, ⟪p l, u⟫ = r l * ⟪p l, p l⟫ := fun l => by
    rw [hu, inner_sum, Finset.sum_eq_single l (fun m _ hm => by rw [real_inner_smul_right, hr l m hm.symm, mul_zero]) (by simp), real_inner_smul_right]
  have W : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (hp.ne_zero l)
  rw [sum_inner, sum_three hij hjk hik fun m => ⟪q k m • p m, u⟫]
  simp only [real_inner_smul_left, e]
  linarith [mul_nonneg (hq k i).le (mul_nonneg h0 (W i).le), mul_nonneg (sub_nonneg.2 h) (mul_pos h1 (W j)).le, mul_pos (hq k k) (mul_pos h2 (W k))]

/-- **Right angles at the tip, and a reciprocal pair of large coordinates.** -/
theorem right_angles {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j k) (q2 : 1 ≤ q k j) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h1 : (1 - z) * P q j j + z * P q k j ≤ P q i j) (h2 : (1 - z) * P q j k + z * P q k k ≤ P q i k)
    (h3 : (1 - z) * P q j j + z * P q k j + ((1 - z) * P q j k + z * P q k k) ≤ 1) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨r, B⟩ := exists_between hij hjk hik (Shape.R_pos S) z0 z1 h1 h2 h3 (P_pos S i i)
  have V := B.view S hh hij hjk hik
  obtain ⟨r1, r2⟩ := V.pos S.c_pos hij hjk hik
  exact hill_general hp S hh hij hjk hik V rfl (higher hij hjk hik hp hr B.n0 r1 r2 S.pos q2 rfl) (.inl (higher hik hjk.symm hij hp hr B.n0 r2 r1 S.pos q1 rfl))

/-- If `q j i` is at least `1`, the other two coordinates of the piercing point have a sum of at most `1`. -/
theorem two_le {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (S : Shape q n c) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) (h : 1 ≤ q l i) : P q l j + P q l k ≤ 1 := by
  have R := Shape.R_pos S l
  rw [P, P, ← add_div, div_le_one R, sum_three hij hjk hik fun n => q l n]
  linarith

/-- Three large coordinates, and one inequality. -/
theorem three_large {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k) (q3 : 1 ≤ q k j) (hq : 1 ≤ q k i ∨ P q j k ≤ P q i k) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  have s1 := two_le S hij hjk hik j q1
  rcases le_or_gt (P q j k) (P q i k) with h2 | h2
  · exact right_angles (z := 0) hp S hh hr hij hjk hik q2 q3 le_rfl zero_le_one (by linarith [Shape.P_lt S hij.symm]) (by linarith) (by linarith)
  · have s2 := two_le S hij hjk hik k (hq.resolve_right (not_le.2 h2))
    have o1 := Shape.P_lt S (l := i) (m := k) hik.symm
    have Q : 0 < P q j k - P q k k := by linarith
    obtain ⟨z, hz⟩ : ∃ z, z = (P q j k - P q i k) / (P q j k - P q k k) := ⟨_, rfl⟩
    have ez : z * (P q j k - P q k k) = P q j k - P q i k := by rw [hz, div_mul_cancel₀ _ Q.ne']
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) Q.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one Q]; linarith
    -- the plane of `p i`, `A j`, `A k`
    have pl : ∀ l, (1 - n i j) * P q l j + (1 - n i k) * P q l k = (∑ m, q l m - ∑ m, n i m * q l m) / (∑ m, q l m - 1) := fun l => by
      rw [P, P, sum_three hij hjk hik fun m => n i m * q l m, sum_three hij hjk hik fun m => q l m, S.one]; ring
    have pj := pl j
    have pk := pl k
    have pi := pl i
    rw [(S.face i j hij).2, div_self (Shape.R_pos S j).ne'] at pj
    rw [(S.face i k hik).2, div_self (Shape.R_pos S k).ne'] at pk
    have pi' : 1 < (1 - n i j) * P q i j + (1 - n i k) * P q i k := by
      rw [pi, lt_div_iff₀ (Shape.R_pos S i)]; linarith [S.below i]
    have e2 : (1 - z) * P q j k + z * P q k k = P q i k := by linarith
    have a1 := sub_pos.2 (S.face i j hij).1
    refine right_angles hp S hh hr hij hjk hik q2 q3 z0 z1 ?_ e2.le ?_
    · refine le_of_mul_le_mul_left ?_ a1
      have : (1 - n i j) * ((1 - z) * P q j j + z * P q k j) + (1 - n i k) * ((1 - z) * P q j k + z * P q k k) = 1 := by linear_combination (1 - z) * pj + z * pk
      rw [e2] at this
      linarith
    · linarith [mul_nonneg z0 (sub_nonneg.2 s2), mul_nonneg (sub_nonneg.2 z1) (sub_nonneg.2 s1)]

/-- **A full large row and a large entry in the other column**, seen along the edge from `p i` to `A j`. The last two conditions say that this direction is on the right side of the face `p j`, `A i`, `A k`. -/
theorem row_and_column {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k) (q3 : 1 ≤ q k j)
    (h1 : P q k i - P q i i ≤ P q i k - P q k k) (h2 : 1 ≤ P q i i + P q j j + P q i k) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  rcases le_or_gt (P q j k) (P q i k) with hlt | hlt
  · exact three_large hp S hh hr hij hjk hik q1 q2 q3 (.inr hlt)
  have R := Shape.R_pos S j
  have E := one_div_pos.2 R
  have tot : P q j i + P q j j + P q j k = 1 + 1 / (∑ m, q j m - 1) := by simpa using plane S hij hjk hik (fun _ => 0) j
  have e1 := plane S hij hjk hik (n j) i
  have e2 := plane S hij hjk hik (n j) k
  have e3 := plane S hij hjk hik (n j) j
  rw [(S.face j i hij.symm).2, S.one, sub_self, zero_div] at e1
  rw [(S.face j k hjk).2, S.one, sub_self, zero_div] at e2
  rw [S.one] at e3
  have al := sub_pos.2 (S.face j i hij.symm).1
  have be := sub_pos.2 (S.face j k hjk).1
  have X := sub_pos.2 (Shape.P_lt S (l := k) (m := i) hik)
  have ab : 1 - n j k ≤ 1 - n j i := by
    refine le_of_mul_le_mul_right ?_ X
    linarith [mul_nonneg be.le (sub_nonneg.2 h1)]
  obtain ⟨r, e⟩ : ∃ r : Fin 3 → ℝ, r = fun m => q j m - if m = i then 1 else 0 := ⟨_, rfl⟩
  have V : View n c h i j k r := by
    rw [e]
    refine edge_view S hh hij hjk hik q1 ?_ ?_
    · rw [← Shape.P_diag S]
      have a1 := P_mul S j j
      have a2 := P_mul S j k
      have a3 : ∑ m, q j m = q j i + q j j + q j k := sum_three hij hjk hik _
      linarith [mul_pos (by linarith : 0 < P q i i + P q j j + P q j k - 1) R]
    · have d' : (1 - ∑ m, n j m * q j m) / (∑ m, q j m - 1) ≤ (1 - n j i) / (∑ m, q j m - 1) := by
        have d : (1 - n j i) / (∑ m, q j m - 1) = (1 - n j i) * (1 / (∑ m, q j m - 1)) := by ring
        have k0 : 0 ≤ P q i i - (P q j i - 1 / (∑ m, q j m - 1)) := by linarith
        rw [d]
        linarith [mul_nonneg (sub_nonneg.2 ab) k0, mul_nonneg be.le (by linarith : 0 ≤ P q i i - (P q j i - 1 / (∑ m, q j m - 1)) - (P q j k - P q i k))]
      have := (div_le_div_iff_of_pos_right R).1 d'
      linarith
  obtain ⟨r1, r2⟩ := V.pos S.c_pos hij hjk hik
  exact hill_general hp S hh hij hjk hik V rfl (higher hij hjk hik hp hr V.n0 r1 r2 S.pos q3 rfl) (.inl (higher hik hjk.symm hij hp hr V.n0 r2 r1 S.pos q2 rfl))

/-- If `q i j` is smaller than `1`, the conditions of `row_and_column` are true. -/
theorem small_entry {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3} (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q3 : 1 ≤ q k j) (q4 : q i j < 1) :
    P q k i - P q i i ≤ P q i k - P q k k ∧ 1 ≤ P q i i + P q j j + P q i k := by
  have a := two_le S hij.symm hik hjk k q3
  have b : 1 < P q i i + P q i k := by
    have := Shape.R_pos S i
    rw [P, P, ← add_div, lt_div_iff₀ this, sum_three hij hjk hik fun m => q i m]; linarith
  constructor <;> linarith [P_pos S j j]

/-! ### Two large coordinates in one row -/

/-- `full_row` for the indices `0`, `1`, `2`. -/
theorem full_row_aux {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1) (M : Model (pts p q) q n c h t f g m)
    (q1 : 1 ≤ q 1 0) (q2 : 1 ≤ q 1 2) (h1 : P q 1 2 ≤ P q 0 2) (h2 : P q 2 0 ≤ P q 1 0) : IsLocallyRupert (Finset.univ.image (pts p q)) := by
  have S := M.shape
  have H := M.solid
  have hD := M.det
  have R1 := Shape.R_pos S 1
  have R2 := Shape.R_pos S 2
  have e3 : ∀ l, ∑ m, q l m = q l 0 + q l 1 + q l 2 := fun l => Fin.sum_univ_three _
  have h2' : q 2 0 * (∑ m, q 1 m - 1) ≤ q 1 0 * (∑ m, q 2 m - 1) := by rwa [P, P, div_le_div_iff₀ R2 R1] at h2
  have x0 : pts p q 0 - pts p q 6 = p 0 := sub_zero _
  have x1 : pts p q 1 - pts p q 6 = p 1 := sub_zero _
  have x2 : pts p q 2 - pts p q 6 = p 2 := sub_zero _
  have x4 : pts p q 4 - pts p q 6 = ∑ m, q 1 m • p m := sub_zero _
  have x5 : pts p q 5 - pts p q 6 = ∑ m, q 2 m • p m := sub_zero _
  rcases q1.lt_or_eq with q1' | q1'
  · -- the tip is not on the outline
    have s1 := two_le S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) 1 q1
    obtain ⟨r, B⟩ := exists_between (z := 0) (q := q) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (Shape.R_pos S) le_rfl zero_le_one (by linarith [Shape.P_lt S (l := 0) (m := 1) (by decide)]) (by linarith) (by linarith) (P_pos S 0 0)
    have V := B.view S hh (by decide) (by decide) (by decide)
    have r0 : 0 < r 0 := by
      rcases B.tie with e | ⟨e1, e2⟩
      · rw [e]; exact P_pos S 0 0
      · have : P q 1 1 + P q 1 2 < 1 := by
          rw [P, P, ← add_div, div_lt_one R1, e3]; linarith
        linarith [B.sum]
    obtain ⟨r1, r2⟩ := V.pos S.c_pos (by decide) (by decide) (by decide)
    obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
    obtain ⟨w, s2, s3, s4, s1, -⟩ := V.outlines M (u := u) (by rw [x0, x1, x2, hu, Fin.sum_univ_three])
    refine high_diagonal H.injective (a := 1) (b := 2) (c := 4) (d := 5) (by decide) (s1 r0) s2 s3 s4 ?_ ?_
    · rw [x2, x4]
      exact higher (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hp hr r0.le r2 r1 S.pos q2 hu
    · have e1 : pts p q 2 - pts p q 1 = (0 : ℝ) • (pts p q 0 - pts p q 6) + (-1 : ℝ) • (pts p q 1 - pts p q 6) + (1 : ℝ) • (pts p q 2 - pts p q 6) := by module
      have e2 : pts p q 4 - pts p q 1 = q 1 0 • (pts p q 0 - pts p q 6) + (q 1 1 - 1) • (pts p q 1 - pts p q 6) + q 1 2 • (pts p q 2 - pts p q 6) := by
        rw [show pts p q 4 - pts p q 1 = (pts p q 4 - pts p q 6) - (pts p q 1 - pts p q 6) by abel, H.a1]; module
      have e4 : pts p q 5 - pts p q 1 = q 2 0 • (pts p q 0 - pts p q 6) + (q 2 1 - 1) • (pts p q 1 - pts p q 6) + q 2 2 • (pts p q 2 - pts p q 6) := by
        rw [show pts p q 5 - pts p q 1 = (pts p q 5 - pts p q 6) - (pts p q 1 - pts p q 6) by abel, H.a2]; module
      rw [e1, e2, e4, det_lin]
      rw [e3, e3] at h2'
      exact mul_nonneg (by linarith) hD.le
  · -- the direction from `x 0` to `x 4`
    obtain ⟨r, hr'⟩ : ∃ r : Fin 3 → ℝ, r = fun m => q 1 m - if m = 0 then 1 else 0 := ⟨_, rfl⟩
    have r0 : r 0 = 0 := by rw [hr']; simp [← q1']
    have r1 : r 1 = q 1 1 := by rw [hr']; simp
    have r2 : r 2 = q 1 2 := by rw [hr']; simp
    have p11 := S.pos 1 1
    have p12 := S.pos 1 2
    have pl0 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 0
    have pl1 := plane S (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (n 1) 1
    rw [(S.face 1 0 (by decide)).2, S.one, sub_self, zero_div] at pl0
    rw [S.one] at pl1
    have a0 := mul_pos (sub_pos.2 (S.face 1 0 (by decide)).1) (P_pos S 0 0)
    have a2 := mul_nonneg (sub_pos.2 (S.face 1 2 (by decide)).1).le (sub_nonneg.2 h1)
    have key : n 1 0 < ∑ m, n 1 m * q 1 m := by
      have k : (1 - ∑ m, n 1 m * q 1 m) / (∑ m, q 1 m - 1) < (1 - n 1 0) / (∑ m, q 1 m - 1) := by
        have : (1 - n 1 0) * P q 1 0 = (1 - n 1 0) / (∑ m, q 1 m - 1) := by rw [P, ← q1']; ring
        linarith
      have := (div_lt_div_iff_of_pos_right R1).1 k
      linarith
    have V : View n c h 0 1 2 r := by
      rw [hr']
      exact edge_view S hh (by decide) (by decide) (by decide) q1 (by rw [← q1', sub_self]; exact (mul_pos (S.c_pos 0) R1).le) key.le
    obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, r l • p l := ⟨_, rfl⟩
    have hu' : u = r 0 • (pts p q 0 - pts p q 6) + r 1 • (pts p q 1 - pts p q 6) + r 2 • (pts p q 2 - pts p q 6) := by rw [x0, x1, x2, hu, Fin.sum_univ_three]
    have hu4 : u = pts p q 4 - pts p q 0 := by
      rw [hu', r0, r1, r2, show pts p q 4 - pts p q 0 = (pts p q 4 - pts p q 6) - (pts p q 0 - pts p q 6) by abel, H.a1, ← q1']; module
    -- the heights
    have e : ∀ l, ⟪p l, u⟫ = r l * ⟪p l, p l⟫ := fun l => by
      rw [hu, inner_sum, Finset.sum_eq_single l (fun m _ hm => by rw [real_inner_smul_right, hr l m hm.symm, mul_zero]) (by simp), real_inner_smul_right]
    have W : ∀ l, 0 < ⟪p l, p l⟫ := fun l => real_inner_self_pos.2 (hp.ne_zero l)
    have H0 : ⟪p 0, u⟫ = 0 := by rw [e, r0, zero_mul]
    have H1 : 0 < ⟪p 1, u⟫ := by rw [e, r1]; exact mul_pos p11 (W 1)
    have H2 : 0 < ⟪p 2, u⟫ := by rw [e, r2]; exact mul_pos p12 (W 2)
    have H5 : ⟪∑ m, q 2 m • p m, u⟫ = q 2 1 * ⟪p 1, u⟫ + q 2 2 * ⟪p 2, u⟫ := by
      rw [Fin.sum_univ_three, comb', H0, mul_zero, zero_add]
    rcases le_or_gt ⟪p 1, u⟫ ⟪p 2, u⟫ with k | k
    · refine V.hill M hu' ?_ (.inl ?_)
      · rw [x1, x5, H5]
        have big : 1 < q 2 1 + q 2 2 := by
          rw [e3, e3, ← q1'] at h2'
          linarith [mul_nonneg (S.pos 2 0).le (sub_nonneg.2 q2), mul_pos (S.pos 2 0) p11]
        linarith [mul_nonneg (S.pos 2 2).le (sub_nonneg.2 k), mul_pos (sub_pos.2 big) H1]
      · rw [x2, x4]
        exact higher (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hp hr V.n0 (by rw [r2]; exact p12) (by rw [r1]; exact p11) S.pos q2 hu
    · obtain ⟨-, ⟨t0, t1, -⟩, -⟩ := V.signs M hu'
      obtain ⟨⟨n1, -⟩, -⟩ := H.next
      obtain ⟨⟨t1', -⟩, -⟩ := H.tip
      obtain ⟨-, -, -, m20, -⟩ := H.sides hD u (pts p q 0 - pts p q 1)
      obtain ⟨m12, m51, m05, -⟩ := H.sides' hD u (pts p q 0 - pts p q 1)
      have hu0 : u ≠ 0 := fun h => by rw [h, inner_zero_right] at H1; exact lt_irrefl _ H1
      have flip : ∀ N : ℝ³, ⟪N, pts p q 0 - pts p q 1⟫ = -⟪N, pts p q 1 - pts p q 0⟫ := fun N => by rw [← inner_neg_right, neg_sub]
      have f0 : 0 < ⟪f 0, u⟫ := by rw [hu', comb, H.nf0, n1, r0, r1, r2]; linarith
      have f2 : ⟪f 2, u⟫ < 0 := by rw [hu4]; exact inner_lt H.f2 (by decide) (by decide)
      have g1 : 0 < ⟪g 1, u⟫ := by
        rw [hu', comb, (M.gn 1).1, (M.gn 1).2.1, (M.gn 1).2.2, r0, r1, r2]
        rw [Fin.sum_univ_three, ← q1'] at key
        linarith
      refine rim4 H.injective hu0 1 2 0 5 (by decide) (m12 (.inl f0) (.inr ⟨by rw [t0, r0, neg_zero], ?_⟩)) (m20 (.inr ⟨?_, ?_⟩) (.inl t1)) (m05 (.inr ⟨?_, ?_⟩) (.inl f2)) (m51 (.inl g1) (.inl f2)) ?_ ?_
      · rw [show pts p q 0 - pts p q 1 = (pts p q 0 - pts p q 6) - (pts p q 1 - pts p q 6) by abel, inner_sub_right, H.nt0, t1']; norm_num
      · rw [hu4]; exact inner_eq H.f1 (by decide) (by decide)
      · rw [flip]; exact neg_pos.2 (inner_lt H.f1 (by decide) (by decide))
      · rw [hu4]; exact inner_eq H.g0 (by decide) (by decide)
      · rw [flip]; exact neg_pos.2 (inner_lt H.g0 (by decide) (by decide))
      · intro _ _ i3 _
        rw [x2, x0] at i3
        linarith
      · intro i1 _ _ _
        rw [x1, x2] at i1
        linarith

/-- **Two large coordinates in one row.** The numbers `q j i` and `q j k` are at least `1`. The view is between two edge views, and `A j` is higher than `p k`. By `high_diagonal` this is enough if the tip is not on the outline. For `q j i = 1` the tip can be there. Then `A j` is hidden
behind `p i`, or almost, and there is another view next to this one with the outline `p j`, `p k`, `p i`, `A k`. -/
theorem full_row {n : Fin 3 → Fin 3 → ℝ} {c h : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c) (hh : ∀ i, h i < 1 ∧ ∑ m, h m * q i m = 1)
    (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (q1 : 1 ≤ q j i) (q2 : 1 ≤ q j k) (h1 : P q j k ≤ P q i k) (h2 : P q k i ≤ P q j i) :
    IsLocallyRupert (tipAndTwoTriangles p q) := by
  refine of_order hp S hh hij hjk hik (fun _ p' => LinearIndependent ℝ p' ∧ ∀ l m, l ≠ m → ⟪p' l, p' m⟫ = 0) ?_ (fun π _ _ _ => ⟨hp.comp _ π.injective, fun l m h => hr _ _ (π.injective.ne h)⟩) ?_
  · rintro - p' ⟨a, b⟩
    refine ⟨?_, fun l m h => by rw [inner_neg_neg]; exact b l m h⟩
    convert a.units_smul fun _ => (-1 : ℝˣ) using 1
    ext1 i
    simp
  · rintro π p' rfl rfl rfl ⟨hp', hr'⟩ t f g m M
    rw [← P_perm, ← P_perm] at h1 h2
    have hh' := fun i => (⟨(hh _).1, by rw [← (hh (π i)).2]; exact Equiv.sum_comp π fun j => h j * q (π i) j⟩ : (h ∘ π) i < 1 ∧ ∑ m, (h ∘ π) m * q (π i) (π m) = 1)
    exact full_row_aux hp' hr' hh' M q1 q2 h1 h2

/-! ## A cyclic second triangle -/

theorem sum_cyc (d a b : ℝ) (l : Fin 3) : ∑ n, TipPiercing.cyc d a b l n = d + a + b := by
  fin_cases l <;> simp [TipPiercing.cyc, Fin.sum_univ_three] <;> ring

/-- The faces of the solid with a cyclic matrix exist in all cases. -/
theorem cyc_shape (hd : 0 < d) (ha : d < a) (hb : d < b) (hR : 1 < d + a + b) : ∃ m n : ℝ, Shape (TipPiercing.cyc d a b) (TipPiercing.cyc 1 m n) (fun _ => d / (d + a + b - 1)) := by
  have R := sub_pos.2 hR
  have hΔ : 0 < a * b - d ^ 2 := by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]
  obtain ⟨m, hm⟩ : ∃ m, m = (a * (1 - a) - d * (1 - b)) / (a * b - d ^ 2) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (b * (1 - b) - d * (1 - a)) / (a * b - d ^ 2) := ⟨_, rfl⟩
  have hm' : m * (a * b - d ^ 2) = a * (1 - a) - d * (1 - b) := by rw [hm, div_mul_cancel₀ _ hΔ.ne']
  have hn' : n * (a * b - d ^ 2) = b * (1 - b) - d * (1 - a) := by rw [hn, div_mul_cancel₀ _ hΔ.ne']
  have e1 : b + d * m + a * n = 1 := mul_right_cancel₀ hΔ.ne' (by linear_combination d * hm' + a * hn')
  have e2 : a + b * m + d * n = 1 := mul_right_cancel₀ hΔ.ne' (by linear_combination b * hm' + d * hn')
  have m1 : m < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    rw [hm']; linarith [mul_pos (sub_pos.2 ha) R]
  have n1 : n < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    rw [hn']; linarith [mul_pos (sub_pos.2 hb) R]
  have e3 : d + a * m + b * n < 1 := by
    refine lt_of_mul_lt_mul_right (a := a * b - d ^ 2) ?_ hΔ.le
    have : (d + a * m + b * n) * (a * b - d ^ 2) = 1 * (a * b - d ^ 2) - (d + a + b - 1) * ((a - d) * (a - d) + (b - a) * (b - d)) := by linear_combination a * hm' + b * hn'
    have k : 0 < (a - d) * (a - d) + (b - a) * (b - d) := by nlinarith [mul_pos (sub_pos.2 ha) (sub_pos.2 hb), sq_nonneg (a - b)]
    linarith [mul_pos R k]
  refine ⟨m, n, ?_, fun _ => div_pos hd R, fun i => ?_, fun i l h => ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [TipPiercing.cyc] <;> linarith
  · rw [sum_cyc, div_mul_cancel₀ _ R.ne']; fin_cases i <;> rfl
  · rw [sum_cyc, div_mul_cancel₀ _ R.ne']
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | exact ha | exact hb
  · intro i; fin_cases i <;> rfl
  · intro i l h
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp only [TipPiercing.cyc, Fin.sum_univ_three]; refine ⟨?_, ?_⟩ <;> simp <;> linarith)
  · intro i; fin_cases i <;> simp [TipPiercing.cyc, Fin.sum_univ_three] <;> linarith

theorem cyc_top (hd : 0 < d) (ha : d < a) (hb : d < b) (hR : 1 < d + a + b) (i : Fin 3) : 1 / (d + a + b) < 1 ∧ ∑ m, 1 / (d + a + b) * TipPiercing.cyc d a b i m = 1 := by
  refine ⟨by rw [div_lt_one (by linarith)]; exact hR, ?_⟩
  rw [← Finset.mul_sum, sum_cyc, one_div, inv_mul_cancel₀ (by linarith)]

/-- The solid, with the outer normals of its ten faces. -/
theorem cyc_solid (hd : 0 < d) (ha : d < a) (hb : d < b) (hR : 1 < d + a + b) (hD : 0 < det3 (p 0) (p 1) (p 2)) :
    ∃ t f g m, Solid (pts p (TipPiercing.cyc d a b)) (TipPiercing.cyc d a b) t f g ∧ IsOuterNormal (pts p (TipPiercing.cyc d a b)) {3, 4, 5} m ∧ ⟪m, pts p (TipPiercing.cyc d a b) 3 - pts p (TipPiercing.cyc d a b) 6⟫ = 1 ∧
      ∀ i, ⟪m, p i⟫ = 1 / (d + a + b) := by
  obtain ⟨n, n', S⟩ := cyc_shape hd ha hb hR
  obtain ⟨t, f, g, H, -, -⟩ := S.solid hD.ne'
  obtain ⟨m, h1, h2, h3⟩ := exists_top (h := fun _ => 1 / (d + a + b)) (q := TipPiercing.cyc d a b) hD.ne' (cyc_top hd ha hb hR)
  exact ⟨t, f, g, m, H, h1, h2, h3⟩

theorem cyc_not (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b))) : ¬ IsLocallyRupert (tipAndTwoTriangles ![p 1, p 2, p 0] (TipPiercing.cyc d a b)) := by
  have e := points_perm p (TipPiercing.cyc d a b) (.ofBijective ![1, 2, 0] (by decide))
  have e1 : (fun i j => TipPiercing.cyc d a b (Equiv.ofBijective ![1, 2, 0] (by decide) i) (Equiv.ofBijective ![1, 2, 0] (by decide) j)) = TipPiercing.cyc d a b := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have e2 : p ∘ (Equiv.ofBijective ![1, 2, 0] (by decide) : Equiv.Perm (Fin 3)) = ![p 1, p 2, p 0] := by
    ext1 i; fin_cases i <;> rfl
  rw [e1, e2] at e
  rwa [e]

theorem cyc_det : det3 (![p 1, p 2, p 0] 0) (![p 1, p 2, p 0] 1) (![p 1, p 2, p 0] 2) = det3 (p 0) (p 1) (p 2) := by
  change det3 (p 1) (p 2) (p 0) = _
  simp only [det3]; ring

theorem sum_rows (p : Fin 3 → ℝ³) {u0 u1 u2 y0 y1 y2 : ℝ} (h : (u0 + u1 + u2) * (y0 + y1 + y2) = 0) :
    ⟪u0 • p 0 + u1 • p 1 + u2 • p 2, y0 • p 0 + y1 • p 1 + y2 • p 2⟫ + ⟪u0 • p 1 + u1 • p 2 + u2 • p 0, y0 • p 1 + y1 • p 2 + y2 • p 0⟫ +
      ⟪u0 • p 2 + u1 • p 0 + u2 • p 1, y0 • p 2 + y1 • p 0 + y2 • p 1⟫ =
    (u0 * y0 + u1 * y1 + u2 * y2) / 2 * (⟪p 0 - p 1, p 0 - p 1⟫ + ⟪p 1 - p 2, p 1 - p 2⟫ + ⟪p 0 - p 2, p 0 - p 2⟫) := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (p 0) (p 1), real_inner_comm (p 0) (p 2),
    real_inner_comm (p 1) (p 2)]
  linear_combination (⟪p 0, p 1⟫ + ⟪p 0, p 2⟫ + ⟪p 1, p 2⟫) * h

/-- **One inequality for three cyclic orders.** Suppose that a solid that is not locally Rupert satisfies one inequality `0 ≤ ⟪u, y⟫`, for each of the three cyclic orders. The sum of the three is a multiple of the sum of the three squared sides of the triangle. If the
factor is negative, this is impossible. -/
theorem of_rows (hp : LinearIndependent ℝ p) (C : (Fin 3 → ℝ³) → Prop) (c0 : C p) (cc : ∀ p, C p → C ![p 1, p 2, p 0]) (cn : ∀ p, C p → C fun i => -p i) {u0 u1 u2 y0 y1 y2 : ℝ} (h : (u0 + u1 + u2) * (y0 + y1 + y2) = 0)
    (hF : u0 * y0 + u1 * y1 + u2 * y2 < 0)
    (R : ∀ p, C p → 0 < det3 (p 0) (p 1) (p 2) → ¬ IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) → 0 ≤ ⟪u0 • p 0 + u1 • p 1 + u2 • p 2, y0 • p 0 + y1 • p 1 + y2 • p 2⟫) :
    IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
  refine of_det_pos C cn (fun p c hD => ?_) hp c0
  by_contra hN
  have r0 := R p c hD hN
  have r1 := R _ (cc _ c) (by rw [cyc_det]; exact hD) (cyc_not hN)
  have r2 := R _ (cc _ (cc _ c)) (by rw [cyc_det, cyc_det]; exact hD) (cyc_not (cyc_not hN))
  change 0 ≤ ⟪u0 • p 1 + u1 • p 2 + u2 • p 0, y0 • p 1 + y1 • p 2 + y2 • p 0⟫ at r1
  change 0 ≤ ⟪u0 • p 2 + u1 • p 0 + u2 • p 1, y0 • p 2 + y1 • p 0 + y2 • p 1⟫ at r2
  have s := sum_rows p h
  have ne : p 0 - p 1 ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h] at hD
    have : det3 (p 1) (p 1) (p 2) = 0 := by simp only [det3]; ring
    linarith
  have s1 := real_inner_self_pos.2 ne
  have s2 := real_inner_self_nonneg (x := p 1 - p 2)
  have s3 := real_inner_self_nonneg (x := p 0 - p 2)
  linarith [mul_pos (neg_pos.2 hF) (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s1 s2) s3)]

/-! ### The outline with five corners -/

/-- Next to the direction from `x 1` to `x 2` there is a view with the outline `x 6`, `x 0`, `x 4`, `x 3`, `x 2`. -/
theorem pentagon_row (hd : 0 < d) (ha : d < a) (hR : 1 < d + a + b) (hab : a < b) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b))) {y0 y1 y2 : ℝ}
    (t0 : 0 ≤ d * y2 - a * y1) (t1 : 0 ≤ (b - 1) * ((a - d) * y2 - (b - a) * y1) - d * ((d - b) * y2 - (b - a) * y0) + a * ((d - b) * y1 - (a - d) * y0))
    (t2 : 0 ≤ (d - b) * (-a * y2 - (1 - b) * y1) - (a - d) * (-d * y2 - (1 - b) * y0) + (b - a) * (-d * y1 + a * y0)) (t3 : 0 ≤ a * y0 - d * y1) (t4 : 0 ≤ -y1) :
    0 ≤ ⟪(0 : ℝ) • p 0 + (-1 : ℝ) • p 1 + (1 : ℝ) • p 2, y0 • p 0 + y1 • p 1 + y2 • p 2⟫ := by
  obtain ⟨t, f, g, m, H, hm, nm, vm⟩ := cyc_solid hd ha (by linarith : d < b) hR hD
  rw [← image_pts] at hN
  obtain ⟨x, hx⟩ : ∃ x, x = pts p (TipPiercing.cyc d a b) := ⟨_, rfl⟩
  have x0 : x 0 - x 6 = p 0 := by rw [hx]; exact sub_zero _
  have x1 : x 1 - x 6 = p 1 := by rw [hx]; exact sub_zero _
  have x2 : x 2 - x 6 = p 2 := by rw [hx]; exact sub_zero _
  rw [← hx] at H hm nm hN
  have a0 : x 3 - x 6 = d • p 0 + a • p 1 + b • p 2 := by rw [← x0, ← x1, ← x2]; exact H.a0
  have a1 : x 4 - x 6 = b • p 0 + d • p 1 + a • p 2 := by rw [← x0, ← x1, ← x2]; exact H.a1
  obtain ⟨-, ⟨d0, d1, d2⟩, ⟨c0, c1, c2⟩, -⟩ := H.next
  obtain ⟨⟨n1, n2, n3⟩, -⟩ := H.next
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := H.tip
  have n01 := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have n02 := (less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq H.ng0
  have n21 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have g01 : ⟪g 0, x 4 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
  have g02 : ⟪g 0, x 5 - x 6⟫ = 1 := (same H.g0 (i := 0) (by decide) (by decide)).trans H.ng0
  rw [H.a1, comb, H.ng0] at g01
  rw [H.a2, comb, H.ng0] at g02
  change b * 1 + d * ⟪g 0, x 1 - x 6⟫ + a * ⟪g 0, x 2 - x 6⟫ = 1 at g01
  change a * 1 + b * ⟪g 0, x 1 - x 6⟫ + d * ⟪g 0, x 2 - x 6⟫ = 1 at g02
  have vk : 0 < 1 / (d + a + b) := one_div_pos.2 (by linarith)
  -- the two faces at the side from `x 0` to `x 4`
  have g0u : ⟪g 0, x 2 - x 6⟫ < ⟪g 0, x 1 - x 6⟫ := by
    have e : (a - d) * (⟪g 0, x 1 - x 6⟫ - ⟪g 0, x 2 - x 6⟫) = (b - a) * (1 - ⟪g 0, x 1 - x 6⟫) := by linear_combination g02 - g01
    have := pos_of_mul_pos_right (e ▸ mul_pos (sub_pos.2 hab) (sub_pos.2 n01)) (sub_pos.2 ha).le
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u = (0 : ℝ) • (x 0 - x 6) + (-1 : ℝ) • (x 1 - x 6) + (1 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 : ℝ) • (x 0 - x 6) + (0 : ℝ) • (x 1 - x 6) + (-2 : ℝ) • (x 2 - x 6) := ⟨_, rfl⟩
  have hD' : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := by rw [x0, x1, x2]; exact hD
  obtain ⟨-, -, m32, -, -, -, -, m26⟩ := H.sides hD' u v
  obtain ⟨-, -, -, m60⟩ := H.sides' hD' u v
  obtain ⟨-, -, -, -, -, m40, -⟩ := H.sides hD' (-u) (-v)
  have s1 : Side x u v 6 0 := m60 (.inl (by rw [hu, comb, H.nt1, h3, h4]; norm_num)) (.inl (by rw [hu, comb, H.nt2, h5, h6]; norm_num))
  have s2 : Side x u v 0 4 := side_rev (m40 (.inl (by rw [inner_neg_right, hu, comb]; linarith)) (.inl (by rw [inner_neg_right, hu, comb, H.nf1]; linarith)))
  have s3 : Side x u v 4 3 := by
    refine side_rev (side34 H hD' hm nm (-u) (-v) (.inr ⟨?_, ?_⟩) (.inl ?_))
    · rw [inner_neg_right, hu, comb, x0, x1, x2, vm, vm, vm]; ring
    · rw [inner_neg_right, hv, comb, x0, x1, x2, vm, vm, vm]; linarith
    · rw [inner_neg_right, hu, comb, H.ng2]; linarith
  have s4 : Side x u v 3 2 := m32 (.inl (by rw [hu, comb, H.ng2]; linarith)) (.inr ⟨by rw [hu, comb, H.nf0, n1]; ring, by rw [hv, comb, H.nf0, n1]; linarith⟩)
  have s5 : Side x u v 2 6 := m26 (.inl (by rw [hu, comb, H.nt1, h3, h4]; norm_num)) (.inr ⟨by rw [hu, comb, H.nt0, h1, h2]; ring, by rw [hv, comb, H.nt0, h1, h2]; norm_num⟩)
  have e1 : x 0 - x 6 = (1 : ℝ) • p 0 + (0 : ℝ) • p 1 + (0 : ℝ) • p 2 := by rw [x0]; module
  have e2 : x 4 - x 0 = (b - 1) • p 0 + d • p 1 + a • p 2 := by rw [show x 4 - x 0 = (x 4 - x 6) - (x 0 - x 6) by abel, a1, x0]; module
  have e3 : x 3 - x 4 = (d - b) • p 0 + (a - d) • p 1 + (b - a) • p 2 := by rw [show x 3 - x 4 = (x 3 - x 6) - (x 4 - x 6) by abel, a1, a0]; module
  have e4 : x 2 - x 3 = (-d) • p 0 + (-a) • p 1 + (1 - b) • p 2 := by rw [show x 2 - x 3 = (x 2 - x 6) - (x 3 - x 6) by abel, a0, x2]; module
  have e5 : x 6 - x 2 = (0 : ℝ) • p 0 + (0 : ℝ) • p 1 + (-1 : ℝ) • p 2 := by rw [show x 6 - x 2 = -(x 2 - x 6) by abel, x2]; module
  have := row5 (y := y0 • p 0 + y1 • p 1 + y2 • p 2) (by decide) s1 s2 s3 s4 s5 (by rw [e1, e2, det_lin]; exact mul_nonneg (by linarith) hD.le) (by rw [e2, e3, det_lin]; exact mul_nonneg (by linarith) hD.le)
    (by rw [e3, e4, det_lin]; exact mul_nonneg (by linarith) hD.le) (by rw [e4, e5, det_lin]; exact mul_nonneg (by linarith) hD.le) (by rw [e5, e1, det_lin]; exact mul_nonneg (by linarith) hD.le) hN
  rwa [hu, x0, x1, x2] at this

/-- **A strongly turned second triangle, for all lengths and angles.** -/
theorem cyclic_turned (hp : LinearIndependent ℝ p) (hd : 0 < d) (ha : d < a) (hR : 1 < d + a + b) (hab : 2 * a < b + d) : IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
  have X := sub_pos.2 ha
  rcases le_or_gt (d * (b - a)) (a * (a - d)) with h | h
  · refine of_rows hp (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial) (u0 := 0) (u1 := -1) (u2 := 1) (y0 := b - d) (y1 := d - a) (y2 := a - b) (by ring) (by linarith)
      fun p _ hD hN => pentagon_row hd ha hR (by linarith) hD hN (by linarith) (le_of_eq (by ring)) (le_of_eq (by ring)) ?_ (by linarith)
    linarith [mul_pos (hd.trans ha) (by linarith : 0 < b - d), mul_pos hd X]
  · obtain ⟨K, hK⟩ : ∃ K, K = d * (b - a) - a * (a - d) := ⟨_, rfl⟩
    have K0 : 0 < K := by linarith
    -- the two turns without `s`
    obtain ⟨T, hT⟩ : ∃ T, T = (b - 1) * ((a - d) * (-a) - (b - a) * (-d)) - d * ((d - b) * (-a)) + a * ((d - b) * (-d)) := ⟨_, rfl⟩
    obtain ⟨T', hT'⟩ : ∃ T', T' = (d - b) * (-a * (-a) - (1 - b) * (-d)) - (a - d) * (-d * (-a)) + (b - a) * (-d * (-d)) := ⟨_, rfl⟩
    obtain ⟨s, s0, s1, s2⟩ : ∃ s, 0 ≤ s ∧ 0 ≤ T + s * K ∧ 0 ≤ T' + s * (a - d + K) := by
      have K1 : 0 < a - d + K := by linarith
      refine ⟨|T| / K + |T'| / (a - d + K), by positivity, ?_, ?_⟩
      · have e : (|T| / K + |T'| / (a - d + K)) * K = |T| + |T'| / (a - d + K) * K := by rw [add_mul, div_mul_cancel₀ _ K0.ne']
        have : 0 ≤ |T'| / (a - d + K) * K := by positivity
        rw [e]; linarith [neg_abs_le T]
      · have e : (|T| / K + |T'| / (a - d + K)) * (a - d + K) = |T| / K * (a - d + K) + |T'| := by rw [add_mul, div_mul_cancel₀ _ K1.ne']
        have : 0 ≤ |T| / K * (a - d + K) := by positivity
        rw [e]; linarith [neg_abs_le T']
    refine of_rows hp (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial) (u0 := 0) (u1 := -1) (u2 := 1) (y0 := s) (y1 := -d) (y2 := -a) (by ring) (by linarith)
      fun p _ hD hN => pentagon_row hd ha hR (by linarith) hD hN (le_of_eq (by ring)) ?_ ?_ ?_ (by linarith)
    · rw [hT, hK] at s1; linarith
    · rw [hT', hK] at s2; linarith
    · linarith [mul_nonneg (hd.trans ha).le s0, mul_pos hd hd]

/-! ### The outline with four corners -/

theorem P_cyc (d a b : ℝ) (l m : Fin 3) : P (TipPiercing.cyc d a b) l m = TipPiercing.cyc d a b l m / (d + a + b - 1) := by rw [P, sum_cyc]

/-- At the view with the coordinates `r`, `A 2` is not lower than `A 1`. The last condition says that there is no other corner, or that `x 1` is lower than `A 2`. -/
theorem quad_row (hd : 0 < d) (ha : d < a) (hab : a ≤ b) (hR : 1 < d + a + b) (hD : 0 < det3 (p 0) (p 1) (p 2)) (hN : ¬ IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)))
    (B : Between (TipPiercing.cyc d a b) 0 1 2 0 r) (h : 0 < r 0 ∨ ⟪p 1, r 0 • p 0 + r 1 • p 1 + r 2 • p 2⟫ < ⟪∑ m, TipPiercing.cyc d a b 2 m • p m, r 0 • p 0 + r 1 • p 1 + r 2 • p 2⟫) :
    0 ≤ ⟪r 0 • p 0 + r 1 • p 1 + r 2 • p 2, (a - b) • p 0 + (b - d) • p 1 + (d - a) • p 2⟫ := by
  obtain ⟨n, n', S⟩ := cyc_shape hd ha (by linarith : d < b) hR
  obtain ⟨t, f, g, m, M⟩ := exists_model (h := fun _ => 1 / (d + a + b)) S (cyc_top hd ha (by linarith : d < b) hR) hD
  have V := B.view S (cyc_top hd ha (by linarith : d < b) hR) (by decide) (by decide) (by decide)
  rw [← image_pts] at hN
  have sm := fun l => Fin.sum_univ_three fun m => TipPiercing.cyc d a b l m • p m
  obtain ⟨x, hx⟩ : ∃ x, x = pts p (TipPiercing.cyc d a b) := ⟨_, rfl⟩
  have x0 : x 0 - x 6 = p 0 := by rw [hx]; exact sub_zero _
  have x1 : x 1 - x 6 = p 1 := by rw [hx]; exact sub_zero _
  have x2 : x 2 - x 6 = p 2 := by rw [hx]; exact sub_zero _
  rw [← hx] at M hN
  have H := M.solid
  have a1 : x 4 - x 6 = b • p 0 + d • p 1 + a • p 2 := by rw [← x0, ← x1, ← x2]; exact H.a1
  have a2 : x 5 - x 6 = a • p 0 + b • p 1 + d • p 2 := by rw [← x0, ← x1, ← x2]; exact H.a2
  have e3 : x 5 - x 4 = (a - b) • p 0 + (b - d) • p 1 + (d - a) • p 2 := by rw [show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, a1, a2]; module
  obtain ⟨u, hu⟩ : ∃ u, u = r 0 • (x 0 - x 6) + r 1 • (x 1 - x 6) + r 2 • (x 2 - x 6) := ⟨_, rfl⟩
  have hu' := hu
  rw [x0, x1, x2] at hu'
  rw [← hu', ← e3]
  rcases h with h | h
  · obtain ⟨w, s2, s3, s4, s1, -⟩ := V.outlines M hu
    have e1 : x 2 - x 1 = (0 : ℝ) • p 0 + (-1 : ℝ) • p 1 + (1 : ℝ) • p 2 := by rw [show x 2 - x 1 = (x 2 - x 6) - (x 1 - x 6) by abel, x1, x2]; module
    have e2 : x 4 - x 2 = b • p 0 + d • p 1 + (a - 1) • p 2 := by rw [show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, a1, x2]; module
    have e4 : x 1 - x 5 = (-a) • p 0 + (1 - b) • p 1 + (-d) • p 2 := by rw [show x 1 - x 5 = (x 1 - x 6) - (x 5 - x 6) by abel, a2, x1]; module
    have L := mul_nonneg (sub_nonneg.2 hab) (sub_pos.2 hR).le
    exact row4 (by decide) (s1 h) s2 s3 s4 (by rw [e1, e2, e3, det_lin]; exact mul_nonneg (by linarith) hD.le) (by rw [e2, e3, det_lin]; exact mul_nonneg (le_of_eq (by ring)) hD.le)
      (by rw [e3, e4, det_lin]; exact mul_nonneg (le_of_eq (by ring)) hD.le) (by rw [e4, e1, e3, det_lin]; exact mul_nonneg (by linarith) hD.le) hN
  · by_contra! k
    have e5 : ∑ m, TipPiercing.cyc d a b 2 m • p m = x 5 - x 6 := by rw [sm, a2]; rfl
    rw [← hu', e5, ← x1] at h
    refine hN (V.hill M hu h (.inr ?_))
    rw [show x 5 - x 4 = (x 5 - x 6) - (x 4 - x 6) by abel, real_inner_comm, inner_sub_left] at k
    linarith

/-- The view of the outline with four corners, times `d + a + b - 1`. In each case the product with the side from `A 1` to `A 2` is not positive. -/
theorem exists_view (hd : 0 < d) (ha : d < a) (hab : a ≤ b) (hb : 1 ≤ b) (h : b + d ≤ 2 * a) (h1 : 1 + 2 * d ≤ a + b) (hne : ¬ (a + b = 1 + 2 * d ∧ b + d = 2 * a)) :
    ∃ r, Between (TipPiercing.cyc d a b) 0 1 2 0 r ∧ (1 < b → 0 < r 0) ∧ r 0 * (a - b) + r 1 * (b - d) + r 2 * (d - a) < 0 := by
  have R : 0 < d + a + b - 1 := by linarith
  have mk : ∀ r0 r1 r2 : ℝ, r0 + r1 + r2 = d + a + b - 1 → 0 ≤ r0 → r0 ≤ d → d ≤ r1 → r1 ≤ a → a ≤ r2 → r2 ≤ b → (r0 = d ∨ r1 = d ∧ r2 = a) → (1 < b → 0 < r0) →
      r0 * (a - b) + r1 * (b - d) + r2 * (d - a) < 0 → ∃ r, Between (TipPiercing.cyc d a b) 0 1 2 0 r ∧ (1 < b → 0 < r 0) ∧ r 0 * (a - b) + r 1 * (b - d) + r 2 * (d - a) < 0 := by
    intro r0 r1 r2 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
    refine ⟨![r0 / (d + a + b - 1), r1 / (d + a + b - 1), r2 / (d + a + b - 1)], ⟨le_rfl, zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => div_pos (g9 h) R, ?_⟩
    · change r0 / _ + r1 / _ + r2 / _ = 1
      rw [← add_div, ← add_div, g1, div_self R.ne']
    · exact div_nonneg g2 R.le
    · rw [P_cyc]; exact div_le_div_of_nonneg_right g3 R.le
    · rw [sub_zero, one_mul, zero_mul, add_zero, P_cyc]; exact div_le_div_of_nonneg_right g4 R.le
    · rw [P_cyc]; exact div_le_div_of_nonneg_right g5 R.le
    · rw [sub_zero, one_mul, zero_mul, add_zero, P_cyc]; exact div_le_div_of_nonneg_right g6 R.le
    · rw [P_cyc]; exact div_le_div_of_nonneg_right g7 R.le
    · rw [sub_zero, one_mul, zero_mul, add_zero, one_mul, zero_mul, add_zero, P_cyc, P_cyc, P_cyc]
      rcases g8 with g8 | ⟨g8, g8'⟩
      · left; change r0 / _ = d / _; rw [g8]
      · right; constructor
        · change r1 / _ = d / _; rw [g8]
        · change r2 / _ = a / _; rw [g8']
    · change r0 / _ * (a - b) + r1 / _ * (b - d) + r2 / _ * (d - a) < 0
      have : r0 / (d + a + b - 1) * (a - b) + r1 / (d + a + b - 1) * (b - d) + r2 / (d + a + b - 1) * (d - a) = (r0 * (a - b) + r1 * (b - d) + r2 * (d - a)) / (d + a + b - 1) := by ring
      rw [this]; exact div_neg_of_neg_of_pos g10 R
  have X := sub_pos.2 ha
  rcases le_or_gt b (1 + d) with hY | hY
  · refine mk (b - 1) d a (by ring) (by linarith) (by linarith) le_rfl ha.le le_rfl hab (.inr ⟨rfl, rfl⟩) (fun h => by linarith) ?_
    have e : (b - 1) * (a - b) + d * (b - d) + a * (d - a) = -((a - d) * (a + b - 1 - 2 * d) + (1 + d - b) * (2 * a - b - d)) := by ring
    rw [e, neg_lt_zero]
    rcases h1.lt_or_eq with k | k
    · exact add_pos_of_pos_of_nonneg (mul_pos X (by linarith)) (mul_nonneg (by linarith) (by linarith))
    · have k2 : 0 < 2 * a - b - d := by
        rcases h.lt_or_eq with h | h
        · linarith
        · exact absurd ⟨k.symm, h⟩ hne
      exact add_pos_of_nonneg_of_pos (mul_nonneg X.le (by linarith)) (mul_pos (by linarith) k2)
  · rcases le_or_gt a (1 + d) with hX | hX
    · refine mk d d (a + b - d - 1) (by ring) hd.le le_rfl le_rfl ha.le (by linarith) (by linarith) (.inl rfl) (fun _ => hd) ?_
      linarith [mul_pos X (by linarith : 0 < a + b - 1 - 2 * d)]
    · refine mk d (a - 1) b (by ring) hd.le le_rfl (by linarith) (by linarith) hab le_rfl (.inl rfl) (fun _ => hd) ?_
      linarith

/-- The cases that are closed by the other theorems. -/
theorem cyclic_aux (hp : LinearIndependent ℝ p) (C : (Fin 3 → ℝ³) → Prop) (c0 : C p) (cc : ∀ p, C p → C ![p 1, p 2, p 0]) (cn : ∀ p, C p → C fun i => -p i) (hd : 0 < d) (ha : d < a) (hab : a ≤ b) (hb : 1 ≤ b)
    (hC : ∀ p r, C p → 0 < det3 (p 0) (p 1) (p 2) → Between (TipPiercing.cyc d a b) 0 1 2 0 r → (1 < b → 0 < r 0) →
      0 < r 0 ∨ ⟪p 1, r 0 • p 0 + r 1 • p 1 + r 2 • p 2⟫ < ⟪∑ m, TipPiercing.cyc d a b 2 m • p m, r 0 • p 0 + r 1 • p 1 + r 2 • p 2⟫) : IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
  have hR : 1 < d + a + b := by linarith
  rcases lt_or_ge (2 * a) (b + d) with h | h
  · exact cyclic_turned hp hd ha hR h
  rcases lt_or_ge (a + b) (1 + 2 * d) with h1 | h1
  · -- the three strips
    refine of_det_pos (fun _ => True) (fun _ _ => trivial) (fun p _ hD => ?_) hp trivial
    obtain ⟨t, f, g, m, H, -⟩ := cyc_solid hd ha (by linarith : d < b) hR hD
    rw [← image_pts]
    refine H.triangle ?_
    change 1 < d / (d + a + b - 1) + d / (b + d + a - 1) + d / (a + b + d - 1)
    rw [show b + d + a - 1 = d + a + b - 1 by ring, show a + b + d - 1 = d + a + b - 1 by ring, ← add_div, ← add_div, lt_div_iff₀ (by linarith)]
    linarith
  by_cases h2 : a + b = 1 + 2 * d ∧ b + d = 2 * a
  · exact cyclic hp hd h2.1 (by linarith [h2.2]) (by linarith [h2.1, h2.2]) (by linarith [h2.1, h2.2])
  obtain ⟨r, B, r0, hF⟩ := exists_view hd ha hab hb h h1 h2
  exact of_rows hp C c0 cc cn (u0 := r 0) (u1 := r 1) (u2 := r 2) (y0 := a - b) (y1 := b - d) (y2 := d - a) (by ring) hF fun p c hD hN => quad_row hd ha hab hR hD hN B (hC p r c hD B r0)

/-- We can exchange `a` and `b`. -/
theorem cyc_swap (p : Fin 3 → ℝ³) (d a b : ℝ) : tipAndTwoTriangles (p ∘ Equiv.swap 1 2) (TipPiercing.cyc d b a) = tipAndTwoTriangles p (TipPiercing.cyc d a b) := by
  rw [← points_perm p _ (Equiv.swap 1 2)]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **A cyclic second triangle with a coordinate larger than `1`, for all lengths and angles.** -/
theorem cyclic_large (hp : LinearIndependent ℝ p) (hd : 0 < d) (ha : d < a) (hb : d < b) (h : 1 < a ∨ 1 < b) : IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
  have key : ∀ {p : Fin 3 → ℝ³} {a b : ℝ}, LinearIndependent ℝ p → d < a → a ≤ b → 1 < b → IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := fun hp ha hab h =>
    cyclic_aux hp (fun _ => True) trivial (fun _ _ => trivial) (fun _ _ => trivial) hd ha hab h.le fun _ _ _ _ _ r0 => .inl (r0 h)
  rcases le_total a b with k | k
  · exact key hp ha k (h.elim (fun h => by linarith) id)
  · rw [← cyc_swap]
    exact key (hp.comp _ (Equiv.injective _)) hb k (h.elim id fun h => by linarith)

/-- **A cyclic second triangle with a coordinate of at least `1`, and right angles at the tip.** -/
theorem cyclic_right (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) (hd : 0 < d) (ha : d < a) (hb : d < b) (h : 1 ≤ a ∨ 1 ≤ b) : IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
  have key : ∀ {p : Fin 3 → ℝ³} {a b : ℝ}, LinearIndependent ℝ p → (∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) → d < a → a ≤ b → 1 ≤ b → IsLocallyRupert (tipAndTwoTriangles p (TipPiercing.cyc d a b)) := by
    intro p a b hp hr ha hab h
    have hR : 1 < d + a + b := by linarith
    refine cyclic_aux hp (fun p => ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) hr (fun p c l m hlm => ?_) (fun p c l m hlm => by rw [inner_neg_neg]; exact c l m hlm) hd ha hab h fun p r c hD B _ => .inr ?_
    · fin_cases l <;> fin_cases m <;> first | exact absurd rfl hlm | exact c _ _ (by decide)
    · obtain ⟨n, n', S⟩ := cyc_shape hd ha (by linarith : d < b) hR
      have r1 : 0 < r 1 := (P_pos S 1 1).trans_le (by have := B.l1; linarith)
      have r2 : 0 < r 2 := (P_pos S 1 2).trans_le (by have := B.l2; linarith)
      have hp' : LinearIndependent ℝ p := by
        refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i hi => ?_) fun i j hij => c i j hij
        have : det3 (p 0) (p 1) (p 2) = 0 := by
          fin_cases i
          · have hi' : p 0 = 0 := hi
            simp [det3, hi']
          · have hi' : p 1 = 0 := hi
            simp [det3, hi']
          · have hi' : p 2 = 0 := hi
            simp [det3, hi']
        linarith
      exact higher (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) hp' c B.n0 r1 r2 S.pos h (Fin.sum_univ_three fun l => r l • p l).symm
  rcases le_total a b with k | k
  · exact key hp hr ha k (h.elim (fun h => by linarith) id)
  · rw [← cyc_swap]
    exact key (hp.comp _ (Equiv.injective _)) (fun l m h => hr _ _ ((Equiv.injective _).ne h)) hb k (h.elim id fun h => by linarith)

/-! ## The statements -/

theorem shape_of {n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} (h : HasFacesAroundTheTip q n c) : Shape q n c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem _root_.MinimalityExtra.quadrilateralViewWithOneHillIsLocallyRupert : QuadrilateralViewWithOneHillIsLocallyRupert := by
  intro p q b c H i j k r hp S hH hij hjk hik A u e1 e2 e3 e4 e5 e6 e7 e8 h1 h2
  exact hill_general hp (shape_of S) hH hij hjk hik ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ rfl h1 h2

theorem _root_.MinimalityExtra.rightAngledTipWithReciprocalLargePairIsLocallyRupert : RightAngledTipWithReciprocalLargePairIsLocallyRupert := by
  intro p q b c H i j k z hp S hH hr hij hjk hik q1 q2 z0 z1 a h1 h2 h3
  refine right_angles hp (shape_of S) hH hr hij hjk hik q1 q2 z0 z1 h1 h2 ?_
  have e : (1 - z) * (P q j j + P q j k) + z * (P q k j + P q k k) ≤ 1 := h3
  linarith

theorem _root_.MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert : RightAngledTipWithFullLargeRowIsLocallyRupert := by
  intro p q b c H i j k hp S hH hr hij hjk hik q1 q2 a h
  have S := shape_of S
  rcases h with ⟨h1, h2⟩ | ⟨q3, h | h | h | ⟨h1, h2⟩⟩
  · exact full_row hp S hH hr hij hjk hik q1 q2 h1 h2
  · exact three_large hp S hH hr hij hjk hik q1 q2 q3 (.inl h)
  · obtain ⟨h1, h2⟩ := small_entry S hij hjk hik q3 h
    exact row_and_column hp S hH hr hij hjk hik q1 q2 q3 h1 h2
  · exact three_large hp S hH hr hij hjk hik q1 q2 q3 (.inr h)
  · exact row_and_column hp S hH hr hij hjk hik q1 q2 q3 h1 h2

theorem _root_.MinimalityExtra.tipAndTurnedCyclicTriangleIsLocallyRupert : TipAndTurnedCyclicTriangleIsLocallyRupert :=
  fun _ _ _ _ hp hd ha hR h => cyclic_turned hp hd ha hR h

theorem _root_.MinimalityExtra.tipAndCyclicTriangleWithLargeCoefficientIsLocallyRupert : TipAndCyclicTriangleWithLargeCoefficientIsLocallyRupert :=
  fun _ _ _ _ hp hd ha hb h => cyclic_large hp hd ha hb h

theorem _root_.MinimalityExtra.rightAngledTipAndCyclicTriangleIsLocallyRupert : RightAngledTipAndCyclicTriangleIsLocallyRupert :=
  fun _ _ _ _ hp hr hd ha hb h => cyclic_right hp hr hd ha hb h

/-! ## Examples -/

/-- Three large coefficients. -/
noncomputable def threeLarge : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 7 / 8], ![1, 1 / 4, 1], ![3 / 4, 1, 1 / 4]]

theorem threeLarge_faces : HasFacesAroundTheTip threeLarge ![![1, 4 / 15, -(1 / 15)], ![-(2 / 19), 1, 6 / 19], ![-(1 / 22), 2 / 11, 1]] ![2 / 7, 1 / 5, 1 / 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [threeLarge]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [threeLarge, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [threeLarge, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [threeLarge, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [threeLarge, Fin.sum_univ_three]

theorem threeLarge_top (l : Fin 3) : (![36 / 109, 68 / 109, 56 / 109] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![36 / 109, 68 / 109, 56 / 109] : Fin 3 → ℝ) m * threeLarge l m = 1 := by
  fin_cases l <;> norm_num [threeLarge, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied, with `1 ≤ q k j` and `a j k ≤ a i k`. -/
theorem threeLarge_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p threeLarge) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp threeLarge_faces threeLarge_top hr (by decide) (by decide) (by decide) (by norm_num [threeLarge]) (by norm_num [threeLarge])
    (.inr ⟨by norm_num [threeLarge], .inr (.inr (.inl (by norm_num [threeLarge, Fin.sum_univ_three])))⟩)

/-- The tip is on the outline of the view, and only the first condition of `RightAngledTipWithFullLargeRowIsLocallyRupert` is true. -/
noncomputable def tipView : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 3 / 4, 1], ![1, 1 / 4, 1], ![1, 7 / 8, 1 / 2]]

theorem tipView_faces : HasFacesAroundTheTip tipView ![![1, 0, 0], ![0, 1, 1 / 4], ![0, 0, 1]] ![2 / 5, 1 / 5, 4 / 11] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [tipView]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [tipView, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [tipView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [tipView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [tipView, Fin.sum_univ_three]

theorem tipView_top (l : Fin 3) : (![2 / 5, 2 / 5, 1 / 2] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![2 / 5, 2 / 5, 1 / 2] : Fin 3 → ℝ) m * tipView l m = 1 := by
  fin_cases l <;> norm_num [tipView, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied, with the first condition. -/
theorem tipView_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p tipView) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp tipView_faces tipView_top hr (by decide) (by decide) (by decide) (by norm_num [tipView]) (by norm_num [tipView])
    (.inl ⟨by norm_num [tipView, Fin.sum_univ_three], by norm_num [tipView, Fin.sum_univ_three]⟩)

/-- Here the view is the direction from `p 0` to `A 1`. The coefficients `q 0 1` and `q 2 0` are smaller than `1`, and `a 1 2` is larger than `a 0 2`. -/
noncomputable def edgeView : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 7 / 8, 5 / 4], ![1, 1 / 4, 3 / 2], ![1 / 2, 5 / 4, 1 / 2]]

theorem edgeView_faces : HasFacesAroundTheTip edgeView ![![1, 3 / 7, -(1 / 14)], ![-1, 1, 1 / 2], ![-(1 / 2), 0, 1]] ![4 / 13, 1 / 7, 2 / 5] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [edgeView]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [edgeView, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [edgeView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [edgeView, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [edgeView, Fin.sum_univ_three]

theorem edgeView_top (l : Fin 3) : (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) l < 1 ∧ ∑ m, (![1 / 2, 1 / 2, 1 / 4] : Fin 3 → ℝ) m * edgeView l m = 1 := by
  fin_cases l <;> norm_num [edgeView, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithFullLargeRowIsLocallyRupert` can be satisfied, with `q i j < 1`. -/
theorem edgeView_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p edgeView) :=
  MinimalityExtra.rightAngledTipWithFullLargeRowIsLocallyRupert p _ _ _ _ 0 1 2 hp edgeView_faces edgeView_top hr (by decide) (by decide) (by decide) (by norm_num [edgeView]) (by norm_num [edgeView])
    (.inr ⟨by norm_num [edgeView], .inr (.inl (by norm_num [edgeView]))⟩)

/-- All six coefficients outside the diagonal are large. -/
noncomputable def sixLarge : Fin 3 → Fin 3 → ℝ := ![![1 / 2, 5 / 4, 5 / 4], ![5 / 4, 1 / 2, 5 / 4], ![5 / 4, 5 / 4, 1 / 2]]

theorem sixLarge_faces : HasFacesAroundTheTip sixLarge ![![1, -(1 / 7), -(1 / 7)], ![-(1 / 7), 1, -(1 / 7)], ![-(1 / 7), -(1 / 7), 1]] ![1 / 4, 1 / 4, 1 / 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [sixLarge]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [sixLarge, Fin.sum_univ_three]
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [sixLarge, Fin.sum_univ_three]
  · intro i; fin_cases i <;> rfl
  · intro i l h; fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | norm_num [sixLarge, Fin.sum_univ_three]
  · intro i; fin_cases i <;> norm_num [sixLarge, Fin.sum_univ_three]

theorem sixLarge_top (l : Fin 3) : (1 / 3 : ℝ) < 1 ∧ ∑ m, 1 / 3 * sixLarge l m = 1 := by
  fin_cases l <;> norm_num [sixLarge, Fin.sum_univ_three]

/-- The conditions of `RightAngledTipWithReciprocalLargePairIsLocallyRupert` can be satisfied. -/
theorem sixLarge_isLocallyRupert (hp : LinearIndependent ℝ p) (hr : ∀ l m, l ≠ m → ⟪p l, p m⟫ = 0) : IsLocallyRupert (tipAndTwoTriangles p sixLarge) := by
  refine MinimalityExtra.rightAngledTipWithReciprocalLargePairIsLocallyRupert p _ _ _ _ 0 1 2 (1 / 2) hp sixLarge_faces sixLarge_top hr (by decide) (by decide) (by decide) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_ ?_ <;>
    norm_num [sixLarge, Fin.sum_univ_three]

/-- The conditions of `QuadrilateralViewWithOneHillIsLocallyRupert` can be satisfied: here for three perpendicular edges of length `1`. -/
theorem sixLarge_view (hp : LinearIndependent ℝ p) (hr : ∀ l m, ⟪p l, p m⟫ = if l = m then 1 else 0) : IsLocallyRupert (tipAndTwoTriangles p sixLarge) := by
  have N : ∀ l, ‖p l‖ = 1 := fun l => by
    have := hr l l
    simp only [real_inner_self_eq_norm_sq, ite_true] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine MinimalityExtra.quadrilateralViewWithOneHillIsLocallyRupert p _ _ _ _ 0 1 2 ![2, 7, 7] hp sixLarge_faces sixLarge_top (by decide) (by decide) (by decide)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ?_) <;>
    norm_num [sixLarge, Fin.sum_univ_three, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hr, N]

end MinimalityExtra.LargeCoordinates
