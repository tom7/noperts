module

public import MinimalityExtra.TieInAPairNearTip
public import MinimalityExtra.TieInAPairWedge
public import MinimalityExtra.TieInAPairViewK
public import MinimalityExtra.CappedOctahedron.Statements5

/-!
# A tie in a pair of entries is locally Rupert

`sixVerticesWithTieInPairLocally`, and for labels `tie_in_a_pair`. The proof is that of `tie_at_zero`, with `u = g 0`,
`b = g 1`, `v = b 1`, `p = b 2`, `q = g 2`, `t = c 1 / (1 - ∑ c)` and `A = p (1 - v) - b (1 - q)`:

- two more large entries `p`, `v`: `tie_two_large'`;
- else `0 < A`. For `1 < q`: `tie_high`. For `q ≤ 1` and `v (p - 1) ≤ q (1 - u) (b - 1)`: `tie_view_K`. Else `q < 1`: `tie_near`, `tie_far`; or
  `q = 1`: `tie_wedge`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TiePair

open MinimalityExtra.TipPiercing MinimalityExtra.LargeCoordinates MinimalityExtra.LargeEntry MinimalityExtra.SixVertices MinimalityExtra.ThreeLargeEntries
open MinimalityExtra.EdgeShadowRules

variable {P : Fin 3 → ℝ³} {b g c : Fin 3 → ℝ}

/-- The condition of `gate` with the opposite sign. -/
theorem gate_neg {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3} (S : Shape q n c) (hs : ∑ m, c m < 1) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (G : (coef q c k j - 1) * (coef q c j i - 1) * coef q c i k + (coef q c i j - 1) * coef q c j k * coef q c k i < 0) :
    n j i < ∑ m, n j m * q j m := by
  have z : ∀ l, coef q c l l = 0 := fun l => sub_eq_zero.2 (S.diag l).symm
  have s0 := sub_pos.2 hs
  have V := fun l => side_value (q := q) (n := n) (c := c) (i := j) l
  have T := fun l => sum_three hij hjk hik fun m => (1 - n j m) * coef q c l m
  have vi := V i
  have vj := V j
  have vk := V k
  rw [T, S.one, z, (S.face j i hij.symm).2] at vi
  rw [T, S.one, z] at vj
  rw [T, S.one, z, (S.face j k hjk).2] at vk
  have zk := sub_pos.2 (S.face j k hjk).1
  have Ek := coef_pos S hik
  have Ei := coef_pos S hik.symm
  have si := coef_sum S hij hjk hik
  have sj := coef_sum S hij.symm hik hjk
  have sk := coef_sum S hik.symm hij hjk.symm
  generalize 1 - ∑ m, c m * (1 - n j m) = Z at *
  have Z0 : 0 < Z := pos_of_mul_pos_right (a := ∑ m, q i m - 1) (by linarith [mul_pos zk Ek]) (Shape.R_pos S i).le
  obtain ⟨a, ha⟩ : ∃ a, a = (1 - ∑ m, c m) * (1 - n j k) - Z := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (1 - ∑ m, c m) * (1 - n j i) - Z := ⟨_, rfl⟩
  have ea : coef q c i k * a = (coef q c i j - 1) * Z := by rw [ha]; linear_combination -(1 - ∑ m, c m) * vi + Z * si
  have ed : coef q c k i * d = (coef q c k j - 1) * Z := by rw [hd]; linear_combination -(1 - ∑ m, c m) * vk + Z * sk
  have neg : d * (coef q c j i - 1) + a * coef q c j k < 0 := by
    refine neg_of_mul_neg_right (a := coef q c i k * coef q c k i) (lt_of_eq_of_lt ?_ (mul_neg_of_neg_of_pos G Z0)) (mul_pos Ek Ei).le
    linear_combination (coef q c i k * (coef q c j i - 1)) * ed + (coef q c k i * coef q c j k) * ea
  refine sub_neg.1 (neg_of_mul_neg_right (a := 1 - ∑ m, c m) (lt_of_eq_of_lt ?_ neg) s0.le)
  rw [ha, hd]
  linear_combination (1 - ∑ m, c m) * vj - Z * sj

/-- The solid in the form of a tip and two triangles. -/
private theorem tip_data (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1)
    (hL : ¬ IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l})) :
    Shape (tipRows b g c) (fun i => move c (sides b g i)) c ∧ LinearIndependent ℝ (fun l => P l - ∑ m, c m • P m) ∧
      ¬ IsLocallyRupert (tipAndTwoTriangles (fun l => P l - ∑ m, c m • P m) (tipRows b g c)) :=
  ⟨shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs), independent hP hs.ne, fun h => hL (EdgeShadowRules.of_tip hs.ne h)⟩

/-- **Two more large entries.** If `e 1 0 ≥ 1 = e 0 1`, `1 < b 1` and `1 < b 2`, the solid is locally Rupert. -/
theorem tie_two_large' (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1) (v1 : 1 < b 1) (p1 : 1 < b 2) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  rcases le_or_gt ((b 2 - 1) * (b 1 - 1)) (g 1 * g 2 * (1 - g 0)) with h | h
  · exact tie_two_large P b g c hP h0 hcl hc hs e1 e2 v1 h
  by_contra hL
  have u1 : g 0 ≤ 1 := (pair_cases P b g c hP h0 hcl hc hs e1 e2 hL).2.1
  obtain ⟨S, hp, hN⟩ := tip_data hP h0 hcl hc hs hL
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have key := six_rule hp S hN (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) (by rw [r20]; exact p1)
    (by rw [r12, r20, r01, r02, r21, r10, e1]; linarith)
  rw [r02, r10, r12, r01, e1, sub_self, mul_zero] at key
  exact absurd (mul_nonneg (h0 0).2.le (sub_nonneg.2 e2)) (not_le.2 key)

/-- **Three large entries `e 1 0`, `e 2 0`, `e 2 1`.** -/
theorem tie_high (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 < g 1) (p1 : 1 < b 2) (q1 : 1 < g 2) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  have u1 : g 0 ≤ 1 := (pair_cases P b g c hP h0 hcl hc hs e1 e2.le hL).2.1
  obtain ⟨S, hp, hN⟩ := tip_data hP h0 hcl hc hs hL
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have key := six_rule hp S hN (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) (by rw [r10]; exact e2)
    (by
      rw [r21, r10, r02, r01, e1, sub_self, zero_mul, zero_mul, add_zero]
      exact mul_pos (mul_pos (sub_pos.2 q1) (sub_pos.2 e2)) (h0 0).2)
  rw [r01, r20, r21, r02, e1, one_mul] at key
  have := mul_nonpos_of_nonneg_of_nonpos (h0 2).2.le (sub_nonpos.2 u1)
  linarith

/-- **A large tip coordinate.** With `t = c 1 / (1 - ∑ c)`: if `0 < b 2 (1 - b 1) - g 1 (1 - g 2)`, `g 2 < 1 < b 2` and `1 - q < t (p + q - 1)`, the
solid is locally Rupert. -/
theorem tie_far (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1) (p1 : 1 < b 2) (q1 : g 2 < 1)
    (A : 0 < b 2 * (1 - b 1) - g 1 * (1 - g 2)) (cell : 1 - g 2 < c 1 / (1 - ∑ l, c l) * (b 2 + g 2 - 1)) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  have u1 : g 0 ≤ 1 := (pair_cases P b g c hP h0 hcl hc hs e1 e2 hL).2.1
  obtain ⟨S, hp, hN⟩ := tip_data hP h0 hcl hc hs hL
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have d01 : (0 : Fin 3) ≠ 1 := by decide
  have d12 : (1 : Fin 3) ≠ 2 := by decide
  have d02 : (0 : Fin 3) ≠ 2 := by decide
  have W := sub_pos.2 hs
  have s2 := coef_sum S d02.symm d01 d12.symm
  have s0 := coef_sum S d01 d12 d02
  rw [r20, r21] at s2
  rw [r01, r02, e1, add_sub_cancel_left] at s0
  obtain ⟨R2, hR2⟩ : ∃ R, R = ∑ m, tipRows b g c 2 m - 1 := ⟨_, rfl⟩
  obtain ⟨R0, hR0⟩ : ∃ R, R = ∑ m, tipRows b g c 0 m - 1 := ⟨_, rfl⟩
  rw [← hR2] at s2
  rw [← hR0] at s0
  have q21 : tipRows b g c 2 1 = g 2 + c 1 * R2 := by
    rw [← r21, SixVertices.coef, hR2]; ring
  have q01 : tipRows b g c 0 1 = 1 + c 1 * R0 := by
    rw [← e1, ← r01, SixVertices.coef, hR0]; ring
  have tR : c 1 / (1 - ∑ l, c l) * (b 2 + g 2 - 1) = c 1 * R2 := by
    rw [← s2]; field_simp
  rw [tR] at cell
  have neg : (coef (tipRows b g c) c 0 2 - 1) * (coef (tipRows b g c) c 2 1 - 1) * coef (tipRows b g c) c 1 0 +
      (coef (tipRows b g c) c 1 2 - 1) * coef (tipRows b g c) c 2 0 * coef (tipRows b g c) c 0 1 < 0 := by
    rw [r02, r21, r10, r12, r20, r01, e1, mul_one]
    have x := mul_le_of_le_one_right (mul_nonneg (show 0 ≤ g 1 by linarith) (sub_nonneg.2 q1.le)) (show 1 - g 0 ≤ 1 by linarith [(h0 0).2])
    linarith
  have gn := gate_neg S hs (i := 1) (j := 2) (k := 0) d12 d02.symm d01.symm neg
  have key := (rules hp S hN (i := 1) (j := 2) (k := 0) d12 d02.symm d01.symm).2.1 (by rw [q21]; linarith) (by rw [q21, ← hR2]; linarith) gn
  rw [← hR2, ← hR0, q01, q21] at key
  have pos : 0 < (1 - ∑ l, c l) * (R2 - g 2 * R0) := by
    have e : (1 - ∑ l, c l) * (R2 - g 2 * R0) = b 2 - 1 + g 2 * (1 - g 0) := by linear_combination s2 - g 2 * s0
    rw [e]
    have := mul_nonneg (h0 2).2.le (sub_nonneg.2 u1)
    linarith
  have := pos_of_mul_pos_right pos W.le
  linarith

/-- **A small tip coordinate.** With `t = c 1 / (1 - ∑ c)`: if `0 < b 2 (1 - b 1) - g 1 (1 - g 2)` and `t (p + q - 1) ≤ 1 - q`, the solid is locally
Rupert. -/
theorem tie_near (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1)
    (A : 0 < b 2 * (1 - b 1) - g 1 * (1 - g 2)) (cell : c 1 / (1 - ∑ l, c l) * (b 2 + g 2 - 1) ≤ 1 - g 2) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  obtain ⟨G, D, hN, hZ, -⟩ := coordinates_of P b g c hP h0 hcl hc hs e1 hL
  refine near_core D G e1 e2 hZ A (t := c 1 / (1 - ∑ l, c l)) ?_ cell hN
  show c 1 / (1 - ∑ l, c l) * (1 - (c 0 + c 1 + c 2)) = c 1
  rw [← Fin.sum_univ_three c]
  exact div_mul_cancel₀ _ (sub_pos.2 hs).ne'

/-- **A third entry `1`.** If `g 2 = 1 < b 2`, `b 1 < 1` and `(1 - g 0) (g 1 - 1) ≤ b 1 (b 2 - 1)`, the solid is locally Rupert. -/
theorem tie_wedge (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1) (p1 : 1 < b 2) (q1 : g 2 = 1) (v1 : b 1 < 1)
    (cond : (1 - g 0) * (g 1 - 1) ≤ b 1 * (b 2 - 1)) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  have u1 : g 0 ≤ 1 := (pair_cases P b g c hP h0 hcl hc hs e1 e2 hL).2.1
  obtain ⟨G, D, hN, -, -⟩ := coordinates_of P b g c hP h0 hcl hc hs e1 hL
  exact wedge_core D G e1 e2 p1 u1 q1 v1 cond hN

/-- **A tie in the first pair of entries.** The six points are `P l` and `A l = b l • P (l + 1) + g l • P (l + 2)`, and the tip is `∑ l, c l • P l`.
The entry `b 0` is `1` and its mirror entry `g 1` is at least `1`. -/
theorem tie_at_zero (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) (hP : LinearIndependent ℝ P) (h0 : ∀ l, 0 < b l ∧ 0 < g l)
    (hcl : ∀ l, b l * b (l + 1) * (1 - b (l + 2)) + g l * g (l + 2) * (1 - g (l + 1)) < b (l + 1) * g (l + 2))
    (hc : ∀ l, 0 < c l) (hs : ∑ l, c l < 1) (e1 : b 0 = 1) (e2 : 1 ≤ g 1) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l}) := by
  by_contra hL
  obtain ⟨b1, u1, cs⟩ := pair_cases P b g c hP h0 hcl hc hs e1 e2 hL
  have main : 0 < b 2 * (1 - b 1) - g 1 * (1 - g 2) → (1 < g 2 → 1 < b 2) → False := by
    intro A large
    rcases le_or_gt (g 2) 1 with q | q
    swap
    · exact hL (tie_high P b g c hP h0 hcl hc hs e1 b1 (large q) q)
    obtain ⟨G, D, hN, hZ, -⟩ := coordinates_of P b g c hP h0 hcl hc hs e1 hL
    by_cases far : Far ⟨b 0, g 1, g 0, b 1, b 2, g 2, c 0, c 1, c 2⟩
    swap
    · exact hN (tie_view_K D G e1 e2 u1 q hZ A far)
    have p1 : 1 < b 2 := far_large G e2 u1 far
    rcases q.lt_or_eq with q | q
    · rcases le_or_gt (c 1 / (1 - ∑ l, c l) * (b 2 + g 2 - 1)) (1 - g 2) with h | h
      · exact hL (tie_near P b g c hP h0 hcl hc hs e1 e2 A h)
      · exact hL (tie_far P b g c hP h0 hcl hc hs e1 e2 p1 q A h)
    have v1 : b 1 < 1 := by
      rw [q, sub_self, mul_zero, sub_zero] at A
      exact sub_pos.1 (pos_of_mul_pos_right A (h0 2).1.le)
    unfold Far at far
    simp only [e1, q, one_mul, mul_one] at far
    exact hL (tie_wedge P b g c hP h0 hcl hc hs e1 e2 p1 q v1 (by linarith))
  rcases cs with ⟨q, A⟩ | ⟨v1, p1, -⟩ | ⟨p1, A⟩
  · exact main A fun h => absurd h q.not_gt
  · exact hL (tie_two_large' P b g c hP h0 hcl hc hs e1 e2 v1 p1)
  · exact main A fun _ => p1

/-! ## Any pair of entries -/

/-- The seven points in coordinates are the six points and the tip. -/
theorem image_coordinates (P : Fin 3 → ℝ³) (b g c : Fin 3 → ℝ) :
    univ.image (pt ⟨b 0, g 1, g 0, b 1, b 2, g 2, c 0, c 1, c 2⟩ P) =
      univ.image P ∪ univ.image (fun l => b l • P (l + 1) + g l • P (l + 2)) ∪ {∑ l, c l • P l} := by
  obtain ⟨N, hN⟩ : ∃ N : Nums, N = ⟨b 0, g 1, g 0, b 1, b 2, g 2, c 0, c 1, c 2⟩ := ⟨_, rfl⟩
  rw [← hN]
  have e0 : pt N P 0 = P 0 := by simp [pt, vec, Nums.e]
  have e1 : pt N P 1 = P 1 := by simp [pt, vec, Nums.e]
  have e2 : pt N P 2 = P 2 := by simp [pt, vec, Nums.e]
  have e3 : pt N P 3 = b 0 • P 1 + g 0 • P 2 := by simp [pt, vec, Nums.e, hN]
  have e4 : pt N P 4 = b 1 • P 2 + g 1 • P 0 := by simp [pt, vec, Nums.e, hN, add_comm]
  have e5 : pt N P 5 = b 2 • P 0 + g 2 • P 1 := by simp [pt, vec, Nums.e, hN]
  have e6 : pt N P 6 = ∑ l, c l • P l := by simp [pt, vec, Nums.e, hN, Fin.sum_univ_three]
  have U : (univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  have V : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have a1 : (1 : Fin 3) + 1 = 2 := rfl
  have a2 : (1 : Fin 3) + 2 = 0 := rfl
  have a3 : (2 : Fin 3) + 1 = 0 := rfl
  have a4 : (2 : Fin 3) + 2 = 1 := rfl
  rw [← e6, U, V]
  simp only [image_insert, image_singleton, e0, e1, e2, e3, e4, e5, zero_add, a1, a2, a3, a4]
  ext y
  simp only [mem_union, mem_insert, mem_singleton]
  tauto

/-- **A tie in any pair of entries.** For a tip and two triangles with labels `i`, `j`, `k`, the entries are the coefficients `coef q c i j`. If
`e i j = 1 ≤ e j i`, the solid is locally Rupert. -/
theorem tie_in_a_pair {p : Fin 3 → ℝ³} {q n : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3} (hp : LinearIndependent ℝ p) (S : Shape q n c)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (e1 : coef q c i j = 1) (e2 : 1 ≤ coef q c j i) : IsLocallyRupert (tipAndTwoTriangles p q) := by
  have hs := sum_lt S hij hjk hik e1.ge
  refine back S hs hij hjk hik ?_
  have I : LinearIndependent ℝ (three p c i j k) := by
    have e : three p c i j k = ![three p c i j k 0, three p c i j k 1, three p c i j k 2] := by
      funext l; fin_cases l <;> rfl
    rw [e]
    exact ParallelTriangles.linearIndependent_of_det3 (three_det hp S.c_pos hs hij hjk hik)
  have h := tie_at_zero (three p c i j k) ![coef q c i j, coef q c j k, coef q c k i] ![coef q c i k, coef q c j i, coef q c k j] ![c i, c j, c k] I
    (fun l => by fin_cases l <;> exact ⟨coef_pos S (by clear * - hij hjk hik; omega), coef_pos S (by clear * - hij hjk hik; omega)⟩)
    (fun l => by
      have F : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → coef q c i j * coef q c j k * (1 - coef q c k i) +
          coef q c i k * coef q c k j * (1 - coef q c j i) < coef q c j k * coef q c k j := fun hij hjk hik => by
        have h := (good S hs hjk hik.symm hij.symm).low
        simp only [nums] at h
        linear_combination h
      fin_cases l
      exacts [F hij hjk hik, F hjk hik.symm hij.symm, F hik.symm hij hjk.symm])
    (fun l => by fin_cases l <;> exact S.c_pos _)
    (by rw [Fin.sum_univ_three]; rw [sum_three hij hjk hik c] at hs; exact hs) e1 e2
  rw [← image_coordinates] at h
  exact h

theorem _root_.MinimalityExtra.sixVerticesWithTieInPairLocally : SixVerticesWithTieInPairLocally := by
  intro P b g c hP h0 hcl hc hs l h
  have S := shape_of (faces (fun l => (h0 l).1) (fun l => (h0 l).2) hcl hc hs)
  have hp := independent hP hs.ne
  obtain ⟨⟨r01, r02⟩, ⟨r12, r10⟩, r20, r21⟩ := sixPoints_coef (b := b) (g := g) hs.ne
  have E : coef (tipRows b g c) c l (l + 1) = b l ∧ coef (tipRows b g c) c (l + 1) l = g (l + 1) := by
    fin_cases l
    exacts [⟨r01, r10⟩, ⟨r12, r21⟩, ⟨r20, r02⟩]
  have d : ∀ l : Fin 3, l ≠ l + 1 ∧ l + 1 ≠ l + 2 ∧ l ≠ l + 2 := by decide
  obtain ⟨d1, d2, d3⟩ := d l
  refine EdgeShadowRules.of_tip hs.ne ?_
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact tie_in_a_pair hp S d1 d2 d3 (E.1.trans h1) (E.2.symm ▸ h2)
  · exact tie_in_a_pair hp S d1.symm d3 d2 (E.2.trans h1) (E.1.symm ▸ h2)

/-! ## Examples -/

/-- An example for `tie_two_large'`: `v = p = 5 / 4`. -/
theorem tie_two_large'_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 5 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 4, 1, 1 / 4] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 4, 1 / 4, 1 / 4] : Fin 3 → ℝ) l • P l}) :=
  tie_two_large' P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num) (by norm_num) (by norm_num)

/-- An example for `tie_high`. -/
theorem tie_high_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 1, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 4, 5 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 4, 1 / 4, 1 / 4] : Fin 3 → ℝ) l • P l}) :=
  tie_high P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num) (by norm_num) (by norm_num)

/-- An example for `tie_far`. -/
theorem tie_far_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 3 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 4, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 4, 1 / 4, 1 / 4] : Fin 3 → ℝ) l • P l}) :=
  tie_far P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Fin.sum_univ_three])

/-- An example for `tie_near`. -/
theorem tie_near_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 3 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 4, 1, 3 / 4] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 5, 1 / 10, 1 / 5] : Fin 3 → ℝ) l • P l}) :=
  tie_near P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num) (by norm_num)
    (by norm_num [Fin.sum_univ_three])

/-- An example for `tie_wedge`: `u = 1 / 2`, `b = 5 / 4`, `v = 3 / 4`, `p = 5 / 4`, `q = 1`. -/
theorem tie_wedge_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 3 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 2, 5 / 4, 1] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 4, 1 / 4, 1 / 4] : Fin 3 → ℝ) l • P l}) :=
  tie_wedge P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)

/-- An example for `tie_at_zero`. -/
theorem tie_at_zero_example {P : Fin 3 → ℝ³} (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (univ.image P ∪ univ.image (fun l => (![1, 3 / 4, 5 / 4] : Fin 3 → ℝ) l • P (l + 1) + (![1 / 2, 5 / 4, 1] : Fin 3 → ℝ) l • P (l + 2))
      ∪ {∑ l, (![1 / 4, 1 / 4, 1 / 4] : Fin 3 → ℝ) l • P l}) :=
  tie_at_zero P _ _ _ hP (fun l => by fin_cases l <;> norm_num) (fun l => by fin_cases l <;> norm_num [Matrix.vecHead, Matrix.vecTail])
    (fun l => by fin_cases l <;> norm_num) (by norm_num [Fin.sum_univ_three]) rfl (by norm_num)

end MinimalityExtra.TiePair
