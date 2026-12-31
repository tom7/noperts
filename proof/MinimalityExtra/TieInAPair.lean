module

public import MinimalityExtra.TieInAPairHeights
public import MinimalityExtra.ContactMirror

/-!
# An octahedron with one cap, and a pair of entries `1` and `b ≥ 1`

`e i j = coef q c i j` is the coefficient of `A i` at `P j`, if the common point of the three planes `B j`, `B k`, `A i` is the origin. Here `e i j = 1 ≤ e j i`. Let `I, J, K = P i, P j, P k` and `b = e j i`, `u, v = e i k, e j k`, `p, q = e k i, e k j`.

- `both_one`: for `b = 1` the solid is locally Rupert.
- `tie_edge`: for `u ≤ 1`, `p ≤ 1` it is locally Rupert if the edge `V` from `K` to `A i` has a positive product with `K`. `edge_low`: for all `p`, except if `A j` is not higher than `A i` and `A k` in the view `V`.
- `common_view`: for `1 < b` it has this positive product, or it is `Level`.
- `other_edge`: the view along the edge from `K` to `A j`.
- `cases_of_tie`: the solid is locally Rupert, or `Level`, or `TwoLarge`, or `Raised`.
- `tie_of_cross`: it is locally Rupert if `p (1 - v) ≤ b (1 - q)` and one of `p`, `v` is at most `1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries

variable {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3}

/-- The point `p l`, if the common point of the three planes is the origin. -/
noncomputable def fromApex (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (l : Fin 3) : ℝ³ := p l + (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m

/-- The numbers of the solid. -/
noncomputable def nums (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : Nums := ⟨coef q c i j, coef q c j i, coef q c i k, coef q c j k, coef q c k i, coef q c k j, c i, c j, c k⟩

/-- The three points in the order `i`, `j`, `k`. -/
noncomputable def three (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (i j k : Fin 3) : Fin 3 → ℝ³ := ![fromApex p c i, fromApex p c j, fromApex p c k]

/-- A point behind a face, in the values of the plane. -/
theorem level_below (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {F : Fin 3 → ℝ} (hF : ∑ m, F m * q i m < 1) : coef q c i j * ThreeLargeEntries.level c F j + coef q c i k * ThreeLargeEntries.level c F k < total c F := by
  have d := S.diag i
  have e : ∑ m, q i m = q i i + q i j + q i k := sum_three hij hjk hik _
  have w := mul_pos (sub_pos.2 hs) (sub_pos.2 hF)
  rw [sum_three hij hjk hik fun m => F m * q i m] at w
  rw [e] at d
  rw [SixVertices.coef, SixVertices.coef, ThreeLargeEntries.level, ThreeLargeEntries.level, total, sum_three hij hjk hik c, sum_three hij hjk hik fun m => F m * c m, e]
  rw [sum_three hij hjk hik c] at w
  linear_combination w + ((1 - (c i + c j + c k)) * F i + (F i * c i + F j * c j + F k * c k)) * d

theorem good (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : (nums q c i j k).Good := by
  have a := coef_pos S hij
  have b := coef_pos S hij.symm
  refine ⟨a, b, coef_pos S hik, coef_pos S hjk, coef_pos S hik.symm, coef_pos S hjk.symm, S.c_pos i, S.c_pos j, S.c_pos k, ?_, ?_, ?_⟩
  · rw [sum_three hij hjk hik c] at hs; exact hs
  · have s := mul_pos (sub_pos.2 hs) (Shape.R_pos S k)
    rw [coef_sum S hik.symm hij hjk.symm] at s
    exact sub_pos.1 s
  · obtain ⟨z, -, k2, k3⟩ := side_levels S hs hik.symm hij hjk.symm
    have w := mul_lt_mul_of_pos_left (level_below S hs hik.symm hij hjk.symm (S.below k)) (mul_pos a b)
    change coef q c k i * (1 - coef q c j k) * coef q c i j + coef q c k j * (1 - coef q c i k) * coef q c j i < coef q c i j * coef q c j i
    refine lt_of_mul_lt_mul_right ?_ z.le
    linear_combination w - coef q c k i * coef q c i j * k2 - coef q c k j * coef q c j i * k3

theorem behind (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) : coef q c j i * (1 - coef q c k j) < coef q c k i := by
  obtain ⟨z, -, j2, j3⟩ := side_levels S hs hij.symm hik hjk
  have J0 : ThreeLargeEntries.level c (n j) k = 0 := by
    rw [e1, sub_self, zero_mul] at j3
    exact (mul_eq_zero.1 j3).resolve_left (coef_pos S hik).ne'
  have w := mul_lt_mul_of_pos_left (level_below S hs hij.symm hik hjk (S.below j)) (coef_pos S hik.symm)
  rw [J0, mul_zero, add_zero] at w
  have T := level_row S hik.symm hij hjk.symm (S.face j k hjk).2
  rw [level_one (S.one j)] at T
  refine lt_of_mul_lt_mul_right ?_ z.le
  linear_combination w - coef q c j i * T

theorem three_det (hp : LinearIndependent ℝ p) (hc : ∀ l, 0 < c l) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : det3 (three p c i j k 0) (three p c i j k 1) (three p c i j k 2) ≠ 0 := by
  have D := DistortedTriangle.det3_ne_zero_of_distinct hp hij hjk hik
  obtain ⟨s, hs'⟩ : ∃ s, s = (1 - ∑ m, c m)⁻¹ := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs']; exact inv_pos.2 (sub_pos.2 hs)
  have e : det3 (three p c i j k 0) (three p c i j k 1) (three p c i j k 2) = (1 + s * (c i + c j + c k)) * det3 (p i) (p j) (p k) := by
    simp only [three, fromApex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ← hs', sum_vec hij hjk hik fun m => c m • p m, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact mul_ne_zero (by have := hc i; have := hc j; have := hc k; positivity) D

/-- From the origin at the common point back to the tip. -/
theorem back (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : IsLocallyRupert (univ.image (pt (nums q c i j k) (three p c i j k)))) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  obtain ⟨C, hC⟩ : ∃ C, C = (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m := ⟨_, rfl⟩
  have hP : ∀ l, fromApex p c l = p l + C := fun l => by rw [fromApex, hC]
  refine isLocallyRupert_of_isLocallyRupert_image_add C _ ?_
  have p0 : pt (nums q c i j k) (three p c i j k) 0 = C + p i := by simp [pt, vec, Nums.e, three, hP, add_comm]
  have p1 : pt (nums q c i j k) (three p c i j k) 1 = C + p j := by simp [pt, vec, Nums.e, three, hP, add_comm]
  have p2 : pt (nums q c i j k) (three p c i j k) 2 = C + p k := by simp [pt, vec, Nums.e, three, hP, add_comm]
  have p3 : pt (nums q c i j k) (three p c i j k) 3 = C + ∑ m, q i m • p m := by
    rw [add_comm, chart S hs hC hP hij hjk hik]; simp [pt, vec, Nums.e, three, nums]
  have p4 : pt (nums q c i j k) (three p c i j k) 4 = C + ∑ m, q j m • p m := by
    rw [add_comm, chart S hs hC hP hij.symm hik hjk]; simp [pt, vec, Nums.e, three, nums]
  have p5 : pt (nums q c i j k) (three p c i j k) 5 = C + ∑ m, q k m • p m := by
    rw [add_comm, chart S hs hC hP hik.symm hij hjk.symm]; simp [pt, vec, Nums.e, three, nums]
  have p6 : pt (nums q c i j k) (three p c i j k) 6 = C + 0 := by
    have e : (1 - ∑ m, c m) • C = ∑ m, c m • p m := by rw [hC, smul_inv_smul₀ (sub_pos.2 hs).ne']
    rw [sum_vec hij hjk hik fun m => c m • p m, sum_three hij hjk hik c] at e
    have e2 : pt (nums q c i j k) (three p c i j k) 6 = (c i • p i + c j • p j + c k • p k) + (c i + c j + c k) • C := by
      simp [pt, vec, Nums.e, three, nums, hP]; module
    rw [e2, ← e]; module
  have a3 : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by clear * - hij hjk hik; revert i j k; decide
  convert h using 1
  ext y
  simp only [tipAndTwoTriangles, mem_image, mem_union, mem_insert, mem_singleton, mem_univ, true_and]
  constructor
  · have B : ∀ l, ∃ a, pt (nums q c i j k) (three p c i j k) a = C + p l := fun l => by
      rcases a3 l with rfl | rfl | rfl
      exacts [⟨0, p0⟩, ⟨1, p1⟩, ⟨2, p2⟩]
    rintro ⟨a, (rfl | rfl | rfl | rfl) | ⟨l, rfl⟩, rfl⟩
    · exact ⟨6, p6⟩
    · exact B 0
    · exact B 1
    · exact B 2
    · rcases a3 l with rfl | rfl | rfl
      exacts [⟨3, p3⟩, ⟨4, p4⟩, ⟨5, p5⟩]
  · have B : ∀ l, p l = 0 ∨ p l = p 0 ∨ p l = p 1 ∨ p l = p 2 := fun l => by fin_cases l <;> simp
    rintro ⟨a, rfl⟩
    fin_cases a
    exacts [⟨_, .inl (B i), p0.symm⟩, ⟨_, .inl (B j), p1.symm⟩, ⟨_, .inl (B k), p2.symm⟩, ⟨_, .inr ⟨i, rfl⟩, p3.symm⟩, ⟨_, .inr ⟨j, rfl⟩, p4.symm⟩, ⟨_, .inr ⟨k, rfl⟩, p5.symm⟩, ⟨_, .inl (.inl rfl), p6.symm⟩]

/-! ## The view `K` -/

/-- The number that says which diagonal is in front in the view `K`: that of `K` and `A k`, or that of `P j` and `A j`. -/
noncomputable def cross (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : ℝ := coef q c k i * (1 - coef q c j k) - coef q c j i * (1 - coef q c k j)

section Tie

variable (hp : LinearIndependent ℝ p) (S : Shape q n c) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1)

include hp S hij hjk hik e1 in
/-- `front` for the solid. -/
theorem view_third (e2 : 1 ≤ coef q c j i) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) :
    let I := ⟪fromApex p c i, fromApex p c k⟫
    let J := ⟪fromApex p c j, fromApex p c k⟫
    let K := ⟪fromApex p c k, fromApex p c k⟫
    0 < cross q c i j k ∧ (coef q c j i * I + coef q c j k * K ≤ K ∧ J ≤ K ∧ coef q c j i * I + coef q c j k * K ≤ coef q c k i * I + coef q c k j * J ∧ J ≤ coef q c k i * I + coef q c k j * J) ∨
    cross q c i j k < 0 ∧ (coef q c k i * I + coef q c k j * J ≤ coef q c j i * I + coef q c j k * K ∧ K ≤ coef q c j i * I + coef q c j k * K ∧ coef q c k i * I + coef q c k j * J ≤ J ∧ K ≤ J) := by
  have hs := sum_lt S hij hjk hik e1.ge
  have F := front (three_det hp S.c_pos hs hij hjk hik) (good S hs hij hjk hik) e1 e2 (behind S hs hij hjk hik e1) fun h => hL (back S hs hij hjk hik h)
  simp only [Diag, pt1, pt2, pt4, pt5] at F
  exact F

include hp S hij hjk hik e1 in
/-- **Two entries `1`.** If `e i j = e j i = 1`, the solid is locally Rupert, for all lengths and angles. The view is the common point of the three planes from `P k`, with one of two opposite tilts. -/
theorem both_one (e2 : coef q c j i = 1) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hL
  have hs := sum_lt S hij hjk hik e1.ge
  have F := view_third hp S hij hjk hik e1 e2.ge hL
  have F' := view_third hp S hij.symm hik hjk e2 e1.ge hL
  have K := self_pos (three_det hp S.c_pos hs hij hjk hik)
  change 0 < ⟪fromApex p c k, fromApex p c k⟫ at K
  have G := good S hs hij hjk hik
  have hZ := behind S hs hij hjk hik e1
  have low := G.low
  have pq := G.pq
  have p0 := G.p
  have q0 := G.q
  have u0 := mul_pos G.u K
  have v0 := mul_pos G.v K
  simp only [nums] at low pq p0 q0 u0 v0
  simp only [e1, e2, one_mul, mul_one] at F F' low hZ
  rcases F with ⟨-, f1, f2, f3, f4⟩ | ⟨-, f1, f2, f3, f4⟩ <;> rcases F' with ⟨-, g1, g2, g3, g4⟩ | ⟨-, g1, g2, g3, g4⟩
  · exact no_top (b := 1) one_pos p0 q0 K (by rw [one_mul]; exact hZ) (by rw [mul_one]; exact low) (by rw [one_mul]; exact f1) g1 (by rw [one_mul]; exact f3) (by linarith)
  · linarith
  · linarith
  · have a := mul_le_mul_of_nonneg_left g4 p0.le
    have b := mul_le_mul_of_nonneg_left f4 q0.le
    rcases le_total ⟪fromApex p c i, fromApex p c k⟫ ⟪fromApex p c j, fromApex p c k⟫ with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h q0.le, mul_pos (sub_pos.2 pq) (K.trans_le g4)]
    · nlinarith [mul_le_mul_of_nonneg_left h p0.le, mul_pos (sub_pos.2 pq) (K.trans_le f4)]

/-- **The first case.** `A j` and `A k` have the same height in the view `K`, and the diagonal from `K` to `A k` is in front. -/
structure Level (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  front : 0 < cross q c i j k
  small : coef q c k j ≤ 1
  level : ⟪(coef q c k i • fromApex p c i + coef q c k j • fromApex p c j) - (coef q c j i • fromApex p c i + coef q c j k • fromApex p c k), fromApex p c k⟫ = 0
  le : coef q c k i * coef q c j k ≤ (1 - coef q c i k) * (coef q c k i - coef q c j i * (1 - coef q c k j))

include hp S hij hjk hik e1 in
/-- **The view `K`, if `1 < e j i`.** The edge from `K` to `A i` has a positive product with `K`, or the solid is `Level`. -/
theorem common_view (e2 : 1 < coef q c j i) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) :
    0 < ⟪fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ∨ Level p q c i j k := by
  by_contra! H
  obtain ⟨H, H'⟩ := H
  have hs := sum_lt S hij hjk hik e1.ge
  have hD := three_det hp S.c_pos hs hij hjk hik
  have G := good S hs hij hjk hik
  have hZ := behind S hs hij hjk hik e1
  have hL' : ¬ IsLocallyRupert (univ.image (pt (nums q c i j k) (three p c i j k))) := fun h => hL (back S hs hij hjk hik h)
  have K := self_pos hD
  change 0 < ⟪fromApex p c k, fromApex p c k⟫ at K
  have u0 := mul_pos G.u K
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm] at H
  have low := G.low
  simp only [nums, e1, one_mul, mul_one] at low u0
  rcases view_third hp S hij hjk hik e1 e2.le hL with ⟨A, f1, f2, f3, f4⟩ | ⟨A, f1, f2, f3, f4⟩
  · have no := no_top G.b G.p G.q K hZ low f1 (by linarith) f3
    simp only [nums] at no
    rcases lt_or_ge 1 (coef q c k j) with q1 | q1
    · have F := front_large hD G e1 e2 q1 hL'
      simp only [Diag, pt2, pt3, pt4, pt5] at F
      simp only [nums, three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, one_mul] at F
      rcases F with ⟨-, -, -, g⟩ | ⟨g1, g2, g3, g4⟩
      · exact no g
      · exact no (by linarith)
    · rcases f3.lt_or_eq with g | g
      · refine no ?_
        have F := front_five hD G e1 e2 hZ hL' (by rw [pt4, pt5]; exact g)
        rw [pt3, pt5] at F
        simp only [nums, three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, one_mul] at F
        exact F
      · refine H' ⟨A, q1, ?_, level_row' G.b G.q K hZ low f1 (by linarith) g f4⟩
        rw [inner_sub_left, inner_two, inner_two, g, sub_self]
  · linarith

/-! ## The edges from `K` to `A i` and to `A j` -/

/-- **The third case.** `A k` is in front, `e k i` is large, and `A j` is not higher than its neighbors `A k` and `A i` in the view along the edge from `K` to `A i`. -/
structure Raised (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  large : 1 < coef q c k i
  front : 0 < cross q c i j k
  left : ⟪coef q c j i • fromApex p c i + coef q c j k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ≤ ⟪coef q c k i • fromApex p c i + coef q c k j • fromApex p c j, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫
  right : ⟪coef q c j i • fromApex p c i + coef q c j k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ≤ ⟪fromApex p c j + coef q c i k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫

theorem far_large {N : Nums} (G : N.Good) (b1 : 1 ≤ N.b) (u1 : N.u ≤ 1) (f : Far N) : 1 < N.p := by
  unfold Far at f
  by_contra! h
  nlinarith [mul_nonneg (mul_pos G.a G.v).le (sub_nonneg.2 h), mul_nonneg (mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 u1)) G.q.le]

include hp S hij hjk hik e1 in
/-- **The view along the edge `V` from `K` to `A i`.** If the solid is not locally Rupert, then `e k i` is large, and `A j` is not higher than `A k` and `A i`. -/
theorem edge_low (e2 : 1 ≤ coef q c j i) (e3 : coef q c i k ≤ 1) (h : 0 < ⟪fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) :
    1 < coef q c k i ∧
    ⟪coef q c j i • fromApex p c i + coef q c j k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ≤ ⟪coef q c k i • fromApex p c i + coef q c k j • fromApex p c j, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ∧
    ⟪coef q c j i • fromApex p c i + coef q c j k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ ≤ ⟪fromApex p c j + coef q c i k • fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫ := by
  have hs := sum_lt S hij hjk hik e1.ge
  have G := good S hs hij hjk hik
  have eV : vec (three p c i j k) (edge (nums q c i j k)) = fromApex p c j - (1 - coef q c i k) • fromApex p c k := by
    simp only [vec, three, edge, nums, e1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have b0 : 0 < coef q c j i := one_pos.trans_le e2
  have E := edge_heights (t := 1) (three_det hp S.c_pos hs hij hjk hik) G e1.ge e2 e3 (fun h => hL (back S hs hij hjk hik h)) one_pos
    (by have := G.v; simp only [nums] at this ⊢; linarith) (.inl (by rw [eV]; exact h))
  have far := far_large G e2 e3 E.1
  rw [eV, pt3, pt4, pt5] at E
  simp only [nums, three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, e1, one_mul] at E
  refine ⟨far, ?_, ?_⟩
  · rw [inner_two, inner_two]; exact E.2.1
  · rw [inner_two, inner_add_left, real_inner_smul_left]; exact E.2.2

include hp S hij hjk hik e1 in
/-- **A tie, if `e k i ≤ 1`.** The condition is the sign of one product. -/
theorem tie_edge (e2 : 1 ≤ coef q c j i) (e3 : coef q c i k ≤ 1) (e5 : coef q c k i ≤ 1) (h : 0 < ⟪fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hL
  exact (edge_low hp S hij hjk hik e1 e2 e3 h hL).1.not_ge e5

include hp S hij hjk hik e1 in
/-- **The view along the edge from `K` to `A j`.** If `K` has the height of the origin in this view, a tilt toward the edge from `K` to `A i` decides. -/
theorem other_edge (e2 : 1 < coef q c j i) (e3 : coef q c i k ≤ 1) (e4 : coef q c j k ≤ 1) (e6 : coef q c k j ≤ 1) (h : 0 < ⟪fromApex p c k, fromApex p c j - (1 - coef q c i k) • fromApex p c k⟫)
    (h' : 0 ≤ ⟪fromApex p c k, coef q c j i • fromApex p c i - (1 - coef q c j k) • fromApex p c k⟫) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hL
  have hs := sum_lt S hij hjk hik e1.ge
  have G := good S hs hij.symm hik hjk
  have hD := three_det hp S.c_pos hs hij.symm hik hjk
  have K := self_pos hD
  change 0 < ⟪fromApex p c k, fromApex p c k⟫ at K
  have eV : vec (three p c j i k) (edge (nums q c j i k)) = coef q c j i • fromApex p c i - (1 - coef q c j k) • fromApex p c k := by
    simp only [vec, three, edge, nums, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  obtain ⟨t, t0, t1, t2⟩ : ∃ t, 0 < t ∧ 1 - coef q c i k < t ∧ t * ⟪fromApex p c k, fromApex p c k⟫ < ⟪fromApex p c k, fromApex p c j⟫ := by
    rw [inner_sub_right, real_inner_smul_right, sub_pos, ← lt_div_iff₀ K] at h
    obtain ⟨t, h1, h2⟩ := exists_between h
    exact ⟨t, (sub_nonneg.2 e3).trans_lt h1, h1, (lt_div_iff₀ K).1 h2⟩
  have E := edge_heights (t := t) hD G e2.le e1.ge e4 (fun h => hL (back S hs hij.symm hik hjk h)) t0 (by simp only [nums, e1, mul_one]; exact t1)
    (by rw [eV]; exact h'.lt_or_eq.imp id fun h => ⟨h.symm, e2, t2⟩)
  exact (far_large G e1.ge e4 E.1).not_ge e6

/-! ## The three cases -/

/-- **The second case.** Two large entries. -/
structure TwoLarge (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  large : 1 < coef q c k i
  large' : 1 < coef q c j k
  small : coef q c k j < 1

/-- In this case the diagonal from `P j` to `A j` is in front. -/
theorem TwoLarge.back (S : Shape q n c) (hij : i ≠ j) (T : TwoLarge q c i j k) : cross q c i j k < 0 := by
  have a := mul_pos (coef_pos S hij.symm) (sub_pos.2 T.small)
  have b := mul_pos (one_pos.trans T.large) (sub_pos.2 T.large')
  rw [cross]; linarith

include hp S hij hjk hik e1 in
/-- **The tie in a pair.** Suppose `e i j = 1 ≤ e j i`. The solid is locally Rupert, or `1 < e j i` and `e i k ≤ 1` and one of the three cases is true. -/
theorem cases_of_tie (e2 : 1 ≤ coef q c j i) (hL : ¬ IsLocallyRupert (tipAndTwoTriangles p q)) :
    1 < coef q c j i ∧ coef q c i k ≤ 1 ∧ (Level p q c i j k ∨ TwoLarge q c i j k ∨ Raised p q c i j k) := by
  have u1 : coef q c i k ≤ 1 := by
    by_contra! u
    rcases le_or_gt (coef q c k i) 1 with a | a
    · exact hL (every hp S hij hjk hik e1.ge e2 u.le (.inl e1) a (.inr (by rw [e1, sub_self, mul_zero]; exact mul_nonneg (by linarith) (by linarith)))).self
    · exact hL (ReciprocalPair.pair hp S hik u a)
  have b1 : 1 < coef q c j i := e2.lt_of_ne fun h => hL (both_one hp S hij hjk hik e1 h.symm)
  refine ⟨b1, u1, ?_⟩
  rcases common_view hp S hij hjk hik e1 b1 hL with h | h
  swap
  · exact .inl h
  right
  obtain ⟨p1, h1, h2⟩ := edge_low hp S hij hjk hik e1 e2 u1 h hL
  rcases lt_or_ge 1 (coef q c j k) with v1 | v1
  · left
    refine ⟨p1, v1, ?_⟩
    by_contra! q1
    rcases q1.lt_or_eq with q1 | q1
    · exact hL (ReciprocalPair.pair hp S hjk v1 q1)
    · exact hL (every hp S hjk.symm hij.symm hik.symm q1.le v1.le p1.le (.inl q1.symm) u1 (.inr (by rw [← q1, sub_self, mul_zero]; exact mul_nonneg (by linarith) (by linarith)))).self
  · right
    rcases view_third hp S hij hjk hik e1 e2 hL with ⟨A, -⟩ | ⟨A, -, f, -⟩
    · exact ⟨p1, A, h1, h2⟩
    · exfalso
      refine hL (other_edge hp S hij hjk hik e1 b1 u1 v1 ?_ h ?_)
      · by_contra! q1
        rw [cross] at A
        nlinarith [mul_nonneg (zero_le_one.trans p1.le) (sub_nonneg.2 v1), mul_pos (one_pos.trans b1) (sub_pos.2 q1)]
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
        linarith

include hp S hij hjk hik e1 in
/-- **A tie, for all lengths and angles**, if the diagonal from `K` to `A k` is not in front in the view `K`, and one of the entries `e k i`, `e j k` is at most `1`. -/
theorem tie_of_cross (e2 : 1 ≤ coef q c j i) (h : cross q c i j k ≤ 0) (h' : coef q c k i ≤ 1 ∨ coef q c j k ≤ 1) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  by_contra hL
  obtain ⟨-, -, L | T | R⟩ := cases_of_tie hp S hij hjk hik e1 e2 hL
  · exact h.not_gt L.front
  · exact h'.elim T.large.not_ge T.large'.not_ge
  · exact h.not_gt R.front

end Tie

/-! ## Examples -/

/-- An example for `both_one`: one pair of entries `1`, and four entries `3 / 4`. -/
theorem both_one_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 3 / 4, 3 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![3 / 4, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 2)) ∪ {∑ l, (1 / 4 : ℝ) • P l}) := by
  have hs : ∑ _l : Fin 3, (1 / 4 : ℝ) < 1 := by norm_num [Fin.sum_univ_three]
  have h0 : ∀ l : Fin 3, 0 < (![1, 3 / 4, 3 / 4] : Fin 3 → ℝ) l ∧ 0 < (![3 / 4, 1, 3 / 4] : Fin 3 → ℝ) l := fun l => by fin_cases l <;> norm_num
  have e := fun l m => coef_tipRows (b := ![1, 3 / 4, 3 / 4]) (g := ![3 / 4, 1, 3 / 4]) (c := fun _ => 1 / 4) hs.ne l m
  obtain ⟨⟨r01, -⟩, ⟨-, r10⟩, -, -⟩ := rows_six (b := (![1, 3 / 4, 3 / 4] : Fin 3 → ℝ)) (g := ![3 / 4, 1, 3 / 4])
  refine EdgeShadowRules.of_tip hs.ne (both_one (i := 0) (j := 1) (k := 2) (independent hP hs.ne)
    (shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) (fun l => ?_) (fun _ => by norm_num) hs)) (by decide) (by decide) (by decide) ?_ ?_)
  · fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail]
  · rw [e, r01]; rfl
  · rw [e, r10]; rfl

/-! ## The statements for six points -/

theorem sixPoints_from {P : Fin 3 → ℝ³} {c : Fin 3 → ℝ} (hs : ∑ m, c m ≠ 1) (l : Fin 3) : fromApex (fun l => P l - ∑ m, c m • P m) c l = P l := by
  have h : (1 - ∑ m, c m) ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have e : ∑ m, c m • (P m - ∑ n, c n • P n) = (1 - ∑ m, c m) • ∑ n, c n • P n := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul, one_smul]
  rw [fromApex, e, inv_smul_smul₀ h, sub_add_cancel]

/-- The entries of the six points. -/
theorem sixPoints_coef {b g c : Fin 3 → ℝ} (hs : ∑ m, c m ≠ 1) :
    (coef (tipRows b g c) c 0 1 = b 0 ∧ coef (tipRows b g c) c 0 2 = g 0) ∧ (coef (tipRows b g c) c 1 2 = b 1 ∧ coef (tipRows b g c) c 1 0 = g 1) ∧
      coef (tipRows b g c) c 2 0 = b 2 ∧ coef (tipRows b g c) c 2 1 = g 2 := by
  have e := fun l m => coef_tipRows (b := b) (g := g) (c := c) hs l m
  simp only [e]
  exact rows_six

theorem _root_.MinimalityExtra.sixVerticesWithATieInAPairAreLocallyRupert : SixVerticesWithATieInAPairAreLocallyRupert := by
  intro P b g c hP h0 hcl hc hs e1 e2 h
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  have hp := independent hP hs.ne
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have f1 := r01.trans e1
  refine EdgeShadowRules.of_tip hs.ne ?_
  rcases h with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact both_one hp S d01 d12 d02 f1 (r10.trans h)
  · by_contra hL
    have := (cases_of_tie hp S d01 d12 d02 f1 (r10.symm ▸ e2) hL).2.1
    rw [r02] at this
    exact h.not_ge this
  · refine tie_of_cross hp S d01 d12 d02 f1 (r10.symm ▸ e2) ?_ ?_
    · rw [cross, r20, r12, r10, r21]; linarith only [h]
    · rw [r20, r12]; exact h'
  · by_contra hL
    have u := (cases_of_tie hp S d01 d12 d02 f1 (r10.symm ▸ e2) hL).2.1
    refine hL (tie_edge hp S d01 d12 d02 f1 (r10.symm ▸ e2) u (r20.symm ▸ h) ?_)
    rw [sixPoints_from hs.ne, sixPoints_from hs.ne, r02]; exact h'

theorem _root_.MinimalityExtra.sixVerticesWithATieInAPairThatAreNotLocallyRupertAreInOneOfThreeCases :
    SixVerticesWithATieInAPairThatAreNotLocallyRupertAreInOneOfThreeCases := by
  intro P b g c hP h0 hcl hc hs e1 e2 hN
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  obtain ⟨c1, c2, c3⟩ := cases_of_tie (i := 0) (j := 1) (k := 2) (independent hP hs.ne) S (by decide) (by decide) (by decide) (r01.trans e1) (r10.symm ▸ e2)
    fun h => hN (EdgeShadowRules.of_tip hs.ne h)
  rw [r10] at c1
  rw [r02] at c2
  refine ⟨c1, c2, ?_⟩
  rcases c3 with L | T | R
  · obtain ⟨a1, a2, a3, a4⟩ := L
    simp only [cross, r02, r12, r10, r20, r21, sixPoints_from hs.ne] at a1 a2 a3 a4
    exact .inl ⟨a1, a2, a3, a4⟩
  · obtain ⟨a1, a2, a3⟩ := T
    rw [r20] at a1
    rw [r12] at a2
    rw [r21] at a3
    exact .inr (.inl ⟨a1, a2, a3⟩)
  · obtain ⟨a1, a2, a3, a4⟩ := R
    simp only [cross, r02, r12, r10, r20, r21, sixPoints_from hs.ne] at a1 a2 a3 a4
    exact .inr (.inr ⟨a1, a2, a3, a4⟩)

end MinimalityExtra.TiePair
