module

public import MinimalityExtra.RightAngledTip
public import MinimalityExtra.LevelLine

/-!
# A level line next to a view along an edge

Proofs of `EdgeViewWithALevelLineIsLocallyRupert` and `EdgeViewOfRightAngledTipIsLocallyRupert`.

The seven points are the tip `x 6 = 0`, the three edges `p 0`, `p 1`, `p 2` at the tip, and three points with the coordinates `q 0`, `q 1`, `q 2` in this basis. The view is `p 2 - p 1 + e p 0`, with a small `e > 0`. The screen
coordinates are `v 0 + e v 1` and `v 1 + v 2`.

- `Corner`: the inequalities for `q` that follow from the faces, and those that are assumed.
- `first_convex`, `tip_left`: the shadow is convex at the vertex opposite to `p 1`, and the tip is on the correct side.
- `side`: the shadow is a pentagon with the corners `0`, `4`, `3`, `2`, `6`.
- `of_order`: the test for the order `0`, `1`, `2`. `exists_relabel`: the other orders.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeViewLevelLine

open ThreefoldEdge ThreefoldFace
open TipPiercing hiding comb
open RightAngledTip (cs)

/-! ## Inequalities for the coordinates -/

/-- The conditions on the coordinates. -/
structure Corner (q : Fin 3 → Fin 3 → ℝ) : Prop where
  pos : ∀ i j, 0 < q i j
  r0 : 0 < q 0 0 + q 0 1 + q 0 2 - 1
  r1 : 0 < q 1 0 + q 1 1 + q 1 2 - 1
  r2 : 0 < q 2 0 + q 2 1 + q 2 2 - 1
  /-- The vertices `4` and `5` are inside the face `1 2 3`. -/
  f1 : (1 - q 0 1 - q 0 2) * q 1 0 + (q 1 1 + q 1 2 - 1) * q 0 0 < 0
  f2 : (1 - q 0 1 - q 0 2) * q 2 0 + (q 2 1 + q 2 2 - 1) * q 0 0 < 0
  s : 0 < (q 1 0 - 1) * (q 0 1 + q 0 2) - (q 1 1 + q 1 2) * (q 0 0 - 1)
  w : q 1 0 < 1
  h : 1 < q 0 1 + q 0 2
  a : (1 - q 1 0) * (q 2 1 + q 2 2) < (1 - q 2 0) * (q 1 1 + q 1 2)
  b : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) < (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2)

/-- A face through two of the ends and one of the three other vertices. -/
theorem face_value {M m a b c d u v : ℝ} (hM : 0 < M) (ha : 0 < a) (e : a * m + b * M + c * M = M) (h : u * m + v * M + d * M < M) :
    (1 - b - c) * u + (v + d - 1) * a < 0 := by
  have h1 : a * (u * m + v * M + d * M) < a * M := mul_lt_mul_of_pos_left h ha
  have : ((1 - b - c) * u + (v + d - 1) * a) * M < 0 := by linear_combination h1 - u * e
  exact neg_of_mul_neg_left this hM.le

theorem face_sum {M m a b c : ℝ} (hM : 0 < M) (ha : 0 < a) (e : a * m + b * M + c * M = M) (h : m < M) : 0 < a + b + c - 1 := by
  have h1 : a * m < a * M := mul_lt_mul_of_pos_left h ha
  exact pos_of_mul_pos_left (show 0 < (a + b + c - 1) * M by linear_combination h1 - e) hM.le

/-- The shadow is convex at the vertex `4`. The numbers `g i` are the values of the normal of the face `0 4 5`. -/
theorem first_convex {a0 a1 a2 b0 b1 b2 c0 c1 c2 g0 g1 g2 : ℝ} (hg : 0 < g0) (e1 : b0 * g0 + b1 * g1 + b2 * g2 = g0) (e2 : c0 * g0 + c1 * g1 + c2 * g2 = g0)
    (h2 : g2 < g0) (h3 : a0 * g0 + a1 * g1 + a2 * g2 < g0) (r1 : 0 < b0 + b1 + b2 - 1)
    (x0 : (1 - b0 - b2) * a1 + (a0 + a2 - 1) * b1 < 0) (x2 : (1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1 < 0) (a : (1 - b0) * (c1 + c2) < (1 - c0) * (b1 + b2)) :
    0 < (b0 - 1) * (a1 + a2) - (b1 + b2) * (a0 - 1) := by
  obtain ⟨n0, hn0⟩ : ∃ n, n = b1 * c2 - b2 * c1 := ⟨_, rfl⟩
  obtain ⟨n1, hn1⟩ : ∃ n, n = b2 * (c0 - 1) - (b0 - 1) * c2 := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ n, n = (b0 - 1) * c1 - b1 * (c0 - 1) := ⟨_, rfl⟩
  have k1 : g0 * n1 = g1 * n0 := by rw [hn0, hn1]; linear_combination c2 * (-e1) + b2 * e2
  have k2 : g0 * n2 = g2 * n0 := by rw [hn0, hn2]; linear_combination c1 * e1 - b1 * e2
  have hn : n0 ≠ 0 := fun h => by
    have z2 : n2 = 0 := by simpa [h, hg.ne'] using k2
    have : (1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1 = n0 - n2 := by rw [hn0, hn2]; ring
    rw [h, z2] at this; linarith
  obtain ⟨S, hS⟩ : ∃ S, S = (b0 - 1) * (a1 + a2) - (b1 + b2) * (a0 - 1) := ⟨_, rfl⟩
  rw [← hS]
  have key : S * -((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * (n2 - n0) =
      (b0 + b1 + b2 - 1) * -((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * (n0 * (a0 - 1) + n1 * a1 + n2 * a2) +
        ((1 - c0) * (b1 + b2) - (1 - b0) * (c1 + c2)) * -((1 - b0 - b2) * a1 + (a0 + a2 - 1) * b1) * (n2 - n0) := by rw [hS, hn0, hn1, hn2]; ring
  have k3 : g0 * (n2 - n0) = -(g0 - g2) * n0 := by linear_combination k2
  have k4 : g0 * (n0 * (a0 - 1) + n1 * a1 + n2 * a2) = -(g0 - (a0 * g0 + a1 * g1 + a2 * g2)) * n0 := by linear_combination a1 * k1 + a2 * k2
  have key' : S * (-((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * (g0 - g2)) =
      (b0 + b1 + b2 - 1) * -((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * (g0 - (a0 * g0 + a1 * g1 + a2 * g2)) +
        ((1 - c0) * (b1 + b2) - (1 - b0) * (c1 + c2)) * -((1 - b0 - b2) * a1 + (a0 + a2 - 1) * b1) * (g0 - g2) := by
    refine mul_right_cancel₀ hn ?_
    linear_combination -g0 * key + S * -((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * k3 - (b0 + b1 + b2 - 1) * -((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * k4 -
      ((1 - c0) * (b1 + b2) - (1 - b0) * (c1 + c2)) * -((1 - b0 - b2) * a1 + (a0 + a2 - 1) * b1) * k3
  have y0 := neg_pos.2 x0
  have y2 := neg_pos.2 x2
  have y3 := sub_pos.2 h2
  have y4 := sub_pos.2 h3
  have y5 := sub_pos.2 a
  have : 0 < S * (-((1 - b0 - b2) * c1 + (c0 + c2 - 1) * b1) * (g0 - g2)) := by rw [key']; positivity
  exact pos_of_mul_pos_left this (by positivity)

variable {q : Fin 3 → Fin 3 → ℝ}

/-- The tip is on the left of the side from `4` to `3`. -/
theorem Corner.tip_left (H : Corner q) : 0 < q 1 0 * (q 0 1 + q 0 2) - q 0 0 * (q 1 1 + q 1 2) := by
  have f1 := H.f1
  have s := H.s
  have w := H.w
  have h := H.h
  rcases le_total (q 0 0) (q 1 0) with k | k
  · linarith
  · have h1 : (q 1 1 + q 1 2 - 1) * q 0 0 < (q 0 1 + q 0 2 - 1) * q 0 0 := by nlinarith [mul_le_mul_of_nonneg_left k (sub_pos.2 h).le]
    have h2 := lt_of_mul_lt_mul_right h1 (H.pos 0 0).le
    nlinarith [mul_nonneg (sub_nonneg.2 k) (add_pos (H.pos 1 1) (H.pos 1 2)).le, mul_pos (sub_pos.2 w) (sub_pos.2 h2)]

/-- The part of the screen determinant at `e = 0`. -/
def C0 (a b c : Fin 3 → ℝ) : ℝ := (b 0 - a 0) * ((c 1 - a 1) + (c 2 - a 2)) - ((b 1 - a 1) + (b 2 - a 2)) * (c 0 - a 0)

/-- The factor of `e` in the screen determinant. -/
def C1 (a b c : Fin 3 → ℝ) : ℝ := (b 1 - a 1) * ((c 1 - a 1) + (c 2 - a 2)) - ((b 1 - a 1) + (b 2 - a 2)) * (c 1 - a 1)

theorem screen (p : Fin 3 → ℝ³) (s e : ℝ) (a b c : Fin 3 → ℝ) :
    det3 (comb p b - comb p a) (comb p c - comb p a) (s • comb p ![e, -1, 1]) = s * det3 (p 0) (p 1) (p 2) * (C0 a b c + e * C1 a b c) := by
  simp [comb, det3, C0, C1]; ring

/-- The corners of the shadow. -/
def o : ℕ → Fin 7
  | 0 => 0
  | 1 => 4
  | 2 => 3
  | 3 => 2
  | 4 => 6
  | _ => 0

theorem side (H : Corner q) : ∀ i < 5, ∀ l, l ≠ o i → l ≠ o (i + 1) →
    0 < C0 (cs q (o i)) (cs q (o (i + 1))) (cs q l) ∨ C0 (cs q (o i)) (cs q (o (i + 1))) (cs q l) = 0 ∧ 0 < C1 (cs q (o i)) (cs q (o (i + 1))) (cs q l) := by
  have p := H.pos
  have p00 := p 0 0
  have p01 := p 0 1
  have p02 := p 0 2
  have p10 := p 1 0
  have p11 := p 1 1
  have p12 := p 1 2
  have p20 := p 2 0
  have p21 := p 2 1
  have p22 := p 2 2
  have r0 := H.r0
  have r1 := H.r1
  have r2 := H.r2
  have f1 := H.f1
  have f2 := H.f2
  have s := H.s
  have w := H.w
  have h := H.h
  have a := H.a
  have b := H.b
  have t := H.tip_left
  intro i hi l h1 h2
  interval_cases i <;> fin_cases l <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (left; simp [C0, o, cs]; done)
    | (left; simp [C0, o, cs]; linarith)
    | (right; simp [C0, C1, o, cs]; done)
    | (right; constructor <;> simp [C0, C1, o, cs] <;> linarith)

theorem eventually_pos {a b : ℝ} (h : 0 < a ∨ a = 0 ∧ 0 < b) : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < a + e * b := by
  rcases h with h | ⟨rfl, h⟩
  · have : Tendsto (fun e : ℝ => a + e * b) (𝓝[>] 0) (𝓝 (a + 0 * b)) := ((by fun_prop : Continuous fun e : ℝ => a + e * b).tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually (lt_mem_nhds (by simpa using h))
  · filter_upwards [self_mem_nhdsWithin] with e he
    rw [zero_add]; exact mul_pos he h

/-! ## The test for one order -/

/-- The faces of the solid at the tip and around it. -/
def Faces : Finset (Finset (Fin 7)) := {{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}}

variable {x : Fin 7 → ℝ³}

theorem value (hq : Coordinates x q) (m : ℝ³) (i : Fin 3) :
    ⟪m, ![x 3, x 4, x 5] i - x 6⟫ = q i 0 * ⟪m, x 0 - x 6⟫ + q i 1 * ⟪m, x 1 - x 6⟫ + q i 2 * ⟪m, x 2 - x 6⟫ := by
  rw [hq i, Fin.sum_univ_three]
  simp only [inner_add_right, real_inner_smul_right, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem lt_of {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i j : Fin 7} (hi : i ∈ s) (hj : j ∉ s) : ⟪m, x j - x 6⟫ < ⟪m, x i - x 6⟫ := by
  rw [inner_sub_right, inner_sub_right]; exact sub_lt_sub_right ((h i hi j).2 hj) _

theorem corner (hF : ∀ s ∈ Faces, ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) (w : q 1 0 < 1) (h : 1 < q 0 1 + q 0 2)
    (a : (1 - q 1 0) * (q 2 1 + q 2 2) < (1 - q 2 0) * (q 1 1 + q 1 2))
    (b : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) < (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2)) : Corner q := by
  have z (m : ℝ³) : ⟪m, x 6 - x 6⟫ = 0 := by rw [sub_self, inner_zero_right]
  have v0 (m : ℝ³) : ⟪m, x 3 - x 6⟫ = _ := value hq m 0
  have v1 (m : ℝ³) : ⟪m, x 4 - x 6⟫ = _ := value hq m 1
  have v2 (m : ℝ³) : ⟪m, x 5 - x 6⟫ = _ := value hq m 2
  have pos : ∀ i j, 0 < q i j := by
    have tip (j a b : Fin 3) (hab : ∀ l, l = j ∨ l = a ∨ l = b) (m : ℝ³) (ha : ⟪m, ![x 0, x 1, x 2] a - x 6⟫ = 0) (hb : ⟪m, ![x 0, x 1, x 2] b - x 6⟫ = 0) (hj : ⟪m, ![x 0, x 1, x 2] j - x 6⟫ < 0)
        (i : Fin 3) (hi : ⟪m, ![x 3, x 4, x 5] i - x 6⟫ < 0) : 0 < q i j := by
      have e : ⟪m, ![x 3, x 4, x 5] i - x 6⟫ = q i j * ⟪m, ![x 0, x 1, x 2] j - x 6⟫ := by
        rw [hq i, inner_sum]
        refine (Finset.sum_eq_single j (fun l _ hl => ?_) (by simp)).trans (real_inner_smul_right _ _ _)
        rw [real_inner_smul_right]
        rcases hab l with rfl | rfl | rfl
        exacts [absurd rfl hl, by rw [ha, mul_zero], by rw [hb, mul_zero]]
      rw [e] at hi
      exact pos_of_mul_neg_left hi hj.le
    obtain ⟨m0, k0⟩ := hF {1, 2, 6} (by decide)
    obtain ⟨m1, k1⟩ := hF {0, 2, 6} (by decide)
    obtain ⟨m2, k2⟩ := hF {0, 1, 6} (by decide)
    intro i j
    fin_cases j
    · refine tip 0 1 2 (by decide) m0 ((same k0 (i := 6) (by decide) (by decide)).trans (z _)) ((same k0 (i := 6) (by decide) (by decide)).trans (z _)) ((lt_of k0 (i := 6) (by decide) (by decide)).trans_eq (z _)) i ?_
      fin_cases i <;> exact (lt_of k0 (i := 6) (by decide) (by decide)).trans_eq (z _)
    · refine tip 1 0 2 (by decide) m1 ((same k1 (i := 6) (by decide) (by decide)).trans (z _)) ((same k1 (i := 6) (by decide) (by decide)).trans (z _)) ((lt_of k1 (i := 6) (by decide) (by decide)).trans_eq (z _)) i ?_
      fin_cases i <;> exact (lt_of k1 (i := 6) (by decide) (by decide)).trans_eq (z _)
    · refine tip 2 0 1 (by decide) m2 ((same k2 (i := 6) (by decide) (by decide)).trans (z _)) ((same k2 (i := 6) (by decide) (by decide)).trans (z _)) ((lt_of k2 (i := 6) (by decide) (by decide)).trans_eq (z _)) i ?_
      fin_cases i <;> exact (lt_of k2 (i := 6) (by decide) (by decide)).trans_eq (z _)
  obtain ⟨m, k⟩ := hF {1, 2, 3} (by decide)
  obtain ⟨n, l⟩ := hF {0, 2, 4} (by decide)
  obtain ⟨n', l'⟩ := hF {0, 1, 5} (by decide)
  obtain ⟨g, j⟩ := hF {0, 4, 5} (by decide)
  have k0 := lt_of k (i := 1) (j := 6) (by decide) (by decide)
  have k1 := lt_of k (i := 1) (j := 0) (by decide) (by decide)
  have k2 := same k (i := 1) (j := 2) (by decide) (by decide)
  have k3 := same k (i := 1) (j := 3) (by decide) (by decide)
  have k4 := lt_of k (i := 1) (j := 4) (by decide) (by decide)
  have k5 := lt_of k (i := 1) (j := 5) (by decide) (by decide)
  have l0 := lt_of l (i := 0) (j := 6) (by decide) (by decide)
  have l1 := lt_of l (i := 0) (j := 1) (by decide) (by decide)
  have l2 := same l (i := 0) (j := 2) (by decide) (by decide)
  have l3 := lt_of l (i := 0) (j := 3) (by decide) (by decide)
  have l4 := same l (i := 0) (j := 4) (by decide) (by decide)
  have l5 := lt_of l (i := 0) (j := 5) (by decide) (by decide)
  have l0' := lt_of l' (i := 0) (j := 6) (by decide) (by decide)
  have l1' := same l' (i := 0) (j := 1) (by decide) (by decide)
  have l2' := lt_of l' (i := 0) (j := 2) (by decide) (by decide)
  have l5' := same l' (i := 0) (j := 5) (by decide) (by decide)
  have j0 := lt_of j (i := 0) (j := 6) (by decide) (by decide)
  have j2 := lt_of j (i := 0) (j := 2) (by decide) (by decide)
  have j3 := lt_of j (i := 0) (j := 3) (by decide) (by decide)
  have j4 := same j (i := 0) (j := 4) (by decide) (by decide)
  have j5 := same j (i := 0) (j := 5) (by decide) (by decide)
  simp only [z, v0, v1, v2] at k0 k3 k4 k5 l0 l3 l4 l5 l0' l5' j0 j3 j4 j5
  rw [k2] at k3 k4 k5
  rw [l2] at l3 l4 l5
  rw [l1'] at l5'
  have r1 := face_sum (m := ⟪n, x 1 - x 6⟫) (b := q 1 0) (c := q 1 2) l0 (pos 1 1) (by linarith) l1
  have x0 := face_value (m := ⟪n, x 1 - x 6⟫) (b := q 1 0) (c := q 1 2) (u := q 0 1) (v := q 0 0) (d := q 0 2) l0 (pos 1 1) (by linarith) (by linarith)
  have x2 := face_value (m := ⟪n, x 1 - x 6⟫) (b := q 1 0) (c := q 1 2) (u := q 2 1) (v := q 2 0) (d := q 2 2) l0 (pos 1 1) (by linarith) (by linarith)
  exact {
    pos := pos
    r0 := face_sum k0 (pos 0 0) k3 k1
    r1 := by linarith
    r2 := by linarith [face_sum (m := ⟪n', x 2 - x 6⟫) (b := q 2 0) (c := q 2 1) l0' (pos 2 2) (by linarith) l2']
    f1 := face_value k0 (pos 0 0) k3 k4
    f2 := face_value k0 (pos 0 0) k3 k5
    s := first_convex j0 j4 j5 j2 j3 (by linarith) x0 x2 a
    w := w
    h := h
    a := a
    b := b }

theorem of_order (hF : ∀ s ∈ Faces, ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) (w : q 1 0 < 1) (h : 1 < q 0 1 + q 0 2)
    (a : (1 - q 1 0) * (q 2 1 + q 2 2) < (1 - q 2 0) * (q 1 1 + q 1 2))
    (b : (q 0 1 + q 0 2 - q 1 1 - q 1 2) * (q 2 0 - q 1 0) < (q 0 0 - q 1 0) * (q 2 1 + q 2 2 - q 1 1 - q 1 2))
    (h6 : ⟪x 2 - x 1, x 6 - x 0⟫ ≤ 0) (h2 : 0 < ⟪x 2 - x 1, x 2 - x 0⟫) (h3 : 0 < ⟪x 2 - x 1, x 3 - x 0⟫) (h4 : 0 < ⟪x 2 - x 1, x 4 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨_, _, _, S⟩ := exists_solid hF hq
  have inj := S.injective
  have H := corner hF hq w h a b
  have pts := RightAngledTip.points hq
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  rw [← hp] at pts
  have sub (i j : Fin 7) : x i - x j = comb p (cs q i) - comb p (cs q j) := by rw [← pts i, ← pts j]; abel
  have hD : det3 (p 0) (p 1) (p 2) ≠ 0 := by
    rw [hp]; exact S.det_ne
  obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s * det3 (p 0) (p 1) (p 2) ∧ s * s = 1 := by
    rcases hD.lt_or_gt with k | k
    · exact ⟨-1, by linarith, by norm_num⟩
    · exact ⟨1, by linarith, by norm_num⟩
  have hu (e : ℝ) : comb p ![e, -1, 1] = (x 2 - x 1) + e • (x 0 - x 6) := by
    rw [hp]; simp only [comb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
  have E1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i ∈ range 5, ∀ l : Fin 7, l ≠ o i → l ≠ o (i + 1) → 0 < C0 (cs q (o i)) (cs q (o (i + 1))) (cs q l) + e * C1 (cs q (o i)) (cs q (o (i + 1))) (cs q l) :=
    (eventually_all_finset _).2 fun i hi => eventually_all.2 fun l => by
      by_cases k1 : l = o i
      · exact .of_forall fun e k => absurd k1 k
      by_cases k2 : l = o (i + 1)
      · exact .of_forall fun e _ k => absurd k2 k
      exact (eventually_pos (side H i (mem_range.1 hi) l k1 k2)).mono fun e he _ _ => he
  have n0 : 0 < ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (inj.ne (by decide)))
  have E6 := eventually_pos (a := -⟪x 2 - x 1, x 6 - x 0⟫) (b := ⟪x 0 - x 6, x 0 - x 6⟫) ((neg_nonneg.2 h6).lt_or_eq.imp id fun k => ⟨k.symm, n0⟩)
  have E2 := eventually_pos (b := ⟪x 0 - x 6, x 2 - x 0⟫) (.inl h2)
  have E3 := eventually_pos (b := ⟪x 0 - x 6, x 3 - x 0⟫) (.inl h3)
  have E4 := eventually_pos (b := ⟪x 0 - x 6, x 4 - x 0⟫) (.inl h4)
  have E5 := eventually_pos (a := 1 - q 1 0) (b := -q 1 1) (.inl (sub_pos.2 w))
  obtain ⟨e, e1, e2, e3, e4, e5, e6⟩ := (E1.and (E2.and (E3.and (E4.and (E5.and E6))))).exists
  have ht (v : ℝ³) : -s * ⟪s • comb p ![e, -1, 1], v⟫ = -(⟪x 2 - x 1, v⟫ + e * ⟪x 0 - x 6, v⟫) := by
    rw [hu, real_inner_smul_left, inner_add_left, real_inner_smul_left]; linear_combination -(⟪x 2 - x 1, v⟫ + e * ⟪x 0 - x 6, v⟫) * hs2
  have scr (i j l : Fin 7) : det3 (x j - x i) (x l - x i) (s • comb p ![e, -1, 1]) =
      s * det3 (p 0) (p 1) (p 2) * (C0 (cs q i) (cs q j) (cs q l) + e * C1 (cs q i) (cs q j) (cs q l)) := by
    rw [sub, sub]; exact screen p s e (cs q i) (cs q j) (cs q l)
  refine levelLineOfRimIsLocallyRupert (univ.image x) (s • comb p ![e, -1, 1]) (-s) 5 3 (fun i => x (o i)) (by norm_num) (by norm_num) rfl
    (fun i _ => mem_image_of_mem x (mem_univ _)) (fun i hi j hj k => ?_) (fun i hi v hv k1 k2 => ?_) (fun i i1 i3 => ?_) (fun i i3 i5 => ?_) ?_ ?_
  · have k := inj k
    revert k
    interval_cases i <;> interval_cases j <;> simp [o]
  · obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    rw [scr]
    exact mul_pos hs (e1 i (mem_range.2 hi) l (fun h => k1 (by rw [h])) fun h => k2 (by rw [h]))
  · rw [ht]
    interval_cases i
    exacts [neg_neg_of_pos e4, neg_neg_of_pos e3, neg_neg_of_pos e2]
  · obtain rfl : i = 4 := by omega
    rw [ht]
    have : ⟪x 0 - x 6, x 6 - x 0⟫ = -⟪x 0 - x 6, x 0 - x 6⟫ := by rw [← inner_neg_right, neg_sub]
    change 0 < -(⟪x 2 - x 1, x 6 - x 0⟫ + e * ⟪x 0 - x 6, x 6 - x 0⟫)
    rw [this]; linarith
  · have : det3 (x 6 - x 2) (x 4 - x 0) (s • comb p ![e, -1, 1]) = -(s * det3 (p 0) (p 1) (p 2) * (1 - q 1 0 + e * -q 1 1)) := by
      rw [sub, sub]; simp [comb, det3, cs]; ring
    exact this.trans_le (neg_nonpos.2 (mul_pos hs e5).le)
  · have : det3 (x 6 - x 2) (x 6 - x 0) (s • comb p ![e, -1, 1]) = -(s * det3 (p 0) (p 1) (p 2)) := by
      rw [sub, sub]; simp [comb, det3, cs]; ring
    exact this.trans_le (neg_nonpos.2 hs.le)

/-! ## The other orders -/

/-- The new labels for the order `i`, `j`, `k`. -/
def relabel (i j k : Fin 3) : Fin 7 → Fin 7 := ![![0, 1, 2] i, ![0, 1, 2] j, ![0, 1, 2] k, ![3, 4, 5] i, ![3, 4, 5] j, ![3, 4, 5] k, 6]

theorem relabel_injective : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → Function.Injective (relabel i j k) := by decide

theorem relabel_faces : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ∀ s ∈ Faces, s.image (relabel i j k) ∈ Faces := by decide +kernel

theorem normal_relabel {f : Fin 7 → Fin 7} (hf : Function.Injective f) {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x (s.image f) m) : IsOuterNormal (x ∘ f) s m := fun i hi j =>
  ⟨fun hj => (h (f i) (mem_image_of_mem f hi) (f j)).1 (mem_image_of_mem f hj), fun hj => (h (f i) (mem_image_of_mem f hi) (f j)).2 fun k => hj ((hf.mem_finset_image).1 k)⟩

theorem test (hF : ∀ s ∈ Faces, ∃ m, IsOuterNormal x s m) (hq : Coordinates x q) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (w : q j i < 1) (h : 1 < q i j + q i k)
    (a : (1 - q j i) * (q k j + q k k) < (1 - q k i) * (q j j + q j k))
    (b : (q i j + q i k - q j j - q j k) * (q k i - q j i) < (q i i - q j i) * (q k j + q k k - q j j - q j k))
    (h6 : ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, x 6 - ![x 0, x 1, x 2] i⟫ ≤ 0)
    (h2 : 0 < ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] i⟫)
    (h3 : 0 < ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i⟫)
    (h4 : 0 < ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i⟫) : IsLocallyRupert (univ.image x) := by
  have hf := relabel_injective i j k hij hjk hik
  have b' (l : Fin 3) : x (![0, 1, 2] l) = ![x 0, x 1, x 2] l := by fin_cases l <;> rfl
  have a' (l : Fin 3) : x (![3, 4, 5] l) = ![x 3, x 4, x 5] l := by fin_cases l <;> rfl
  have e : univ.image (x ∘ relabel i j k) = univ.image x := by
    rw [← image_image, image_univ_of_surjective (Finite.surjective_of_injective hf)]
  rw [← e]
  have hq' (l : Fin 3) : ![x 3, x 4, x 5] l - x 6 = q l i • (![x 0, x 1, x 2] i - x 6) + q l j • (![x 0, x 1, x 2] j - x 6) + q l k • (![x 0, x 1, x 2] k - x 6) := by
    obtain ⟨σ, rfl, rfl, rfl⟩ := RightAngledTip.exists_perm i j k hij hjk hik
    exact (hq l).trans ((Equiv.sum_comp σ fun m => q l m • (![x 0, x 1, x 2] m - x 6)).symm.trans (Fin.sum_univ_three _))
  refine of_order (q := fun m n => q (![i, j, k] m) (![i, j, k] n)) (fun s hs => ?_) (fun l => ?_) w h a b ?_ ?_ ?_ ?_
  · obtain ⟨m, hm⟩ := hF _ (relabel_faces i j k hij hjk hik s hs)
    exact ⟨m, normal_relabel hf hm⟩
  · rw [Fin.sum_univ_three]
    fin_cases l
    · change x (![3, 4, 5] i) - x 6 = q i i • (x (![0, 1, 2] i) - x 6) + q i j • (x (![0, 1, 2] j) - x 6) + q i k • (x (![0, 1, 2] k) - x 6)
      simp only [a', b']; exact hq' i
    · change x (![3, 4, 5] j) - x 6 = q j i • (x (![0, 1, 2] i) - x 6) + q j j • (x (![0, 1, 2] j) - x 6) + q j k • (x (![0, 1, 2] k) - x 6)
      simp only [a', b']; exact hq' j
    · change x (![3, 4, 5] k) - x 6 = q k i • (x (![0, 1, 2] i) - x 6) + q k j • (x (![0, 1, 2] j) - x 6) + q k k • (x (![0, 1, 2] k) - x 6)
      simp only [a', b']; exact hq' k
  · change ⟪x (![0, 1, 2] k) - x (![0, 1, 2] j), x 6 - x (![0, 1, 2] i)⟫ ≤ 0
    simp only [b']; exact h6
  · change 0 < ⟪x (![0, 1, 2] k) - x (![0, 1, 2] j), x (![0, 1, 2] k) - x (![0, 1, 2] i)⟫
    simp only [b']; exact h2
  · change 0 < ⟪x (![0, 1, 2] k) - x (![0, 1, 2] j), x (![3, 4, 5] i) - x (![0, 1, 2] i)⟫
    simp only [a', b']; exact h3
  · change 0 < ⟪x (![0, 1, 2] k) - x (![0, 1, 2] j), x (![3, 4, 5] j) - x (![0, 1, 2] i)⟫
    simp only [a', b']; exact h4

/-- Checks the outer normal of a face of an explicit solid. -/
local macro "normal" : tactic => `(tactic| (intro i hi j; fin_cases i <;> fin_cases j <;> first
  | exact absurd hi (by decide)
  | exact ⟨fun _ => by simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num, fun h => absurd (by decide) h⟩
  | exact ⟨fun h => absurd h (by decide), fun _ => by simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num⟩))

theorem _root_.MinimalityExtra.edgeViewWithALevelLineIsLocallyRupert : EdgeViewWithALevelLineIsLocallyRupert := fun _ _ hF hq _ _ _ hij hjk hik w h a b ⟨h6, h2, h3, h4⟩ =>
  test hF hq hij hjk hik w h a b h6 h2 h3 h4

theorem _root_.MinimalityExtra.edgeViewOfRightAngledTipIsLocallyRupert : EdgeViewOfRightAngledTipIsLocallyRupert := by
  intro x q hF hq hp i j k hij hjk hik W hW w h a b h1 h2
  obtain ⟨_, _, _, S⟩ := exists_solid hF hq
  have hWk : 0 < W k := by
    rw [hW]
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_)) 2
    fin_cases k <;> exact S.injective.ne (by decide)
  have self (l : Fin 3) : ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ = W l := by rw [hW, real_inner_self_eq_norm_sq]
  have val (l m : Fin 3) : ⟪![x 0, x 1, x 2] m - x 6, ![x 3, x 4, x 5] l - x 6⟫ = W m * q l m := by
    rw [hq l, inner_sum]
    refine (Finset.sum_eq_single m (fun n _ hn => ?_) (by simp)).trans ?_
    · rw [real_inner_smul_right, hp m n hn.symm, mul_zero]
    · rw [real_inner_smul_right, self, mul_comm]
  have split (v : ℝ³) : ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, v - ![x 0, x 1, x 2] i⟫ = ⟪![x 0, x 1, x 2] k - x 6, v - x 6⟫ - ⟪![x 0, x 1, x 2] j - x 6, v - x 6⟫ := by
    have e : ⟪![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j, v - ![x 0, x 1, x 2] i⟫ = ⟪![x 0, x 1, x 2] k - x 6, v - x 6⟫ - ⟪![x 0, x 1, x 2] j - x 6, v - x 6⟫ -
        (⟪![x 0, x 1, x 2] k - x 6, ![x 0, x 1, x 2] i - x 6⟫ - ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] i - x 6⟫) := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [e, hp k i hik.symm, hp j i hij.symm, sub_zero, sub_zero]
  refine edgeViewWithALevelLineIsLocallyRupert x q hF hq i j k hij hjk hik w h a b ⟨?_, ?_, ?_, ?_⟩ <;> rw [split]
  · rw [sub_self, inner_zero_right, inner_zero_right, sub_zero]
  · rw [self, hp j k hjk, sub_zero]; exact hWk
  · rw [val, val]; exact sub_pos.2 h1
  · rw [val, val]; exact sub_pos.2 h2

/-- The example: a solid with right angles at the tip. The order is `2`, `1`, `0`. -/
example : IsLocallyRupert (univ.image ![!₂[(47 : ℝ), 0, 0], !₂[0, 46, 0], !₂[0, 0, 47], !₂[13, 36, 37], !₂[37, 13, 37], !₂[37, 36, 13], !₂[0, 0, 0]]) := by
  refine edgeViewOfRightAngledTipIsLocallyRupert _ ![![13 / 47, 36 / 46, 37 / 47], ![37 / 47, 13 / 46, 37 / 47], ![37 / 47, 36 / 46, 13 / 47]] (fun t ht => ?_) (fun i => ?_) (fun i j hij => ?_) 2 1 0 (by decide) (by decide) (by decide)
    ![47 ^ 2, 46 ^ 2, 47 ^ 2] (fun l => ?_) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨!₂[-1, 0, 0], by normal⟩
    · exact ⟨!₂[0, -1, 0], by normal⟩
    · exact ⟨!₂[0, 0, -1], by normal⟩
    · exact ⟨!₂[-1232, 611, 598], by normal⟩
    · exact ⟨!₂[13, -27, 13], by normal⟩
    · exact ⟨!₂[598, 611, -1232], by normal⟩
    · exact ⟨!₂[1163, 240, 230], by normal⟩
    · exact ⟨!₂[1, 5, 1], by normal⟩
    · exact ⟨!₂[230, 240, 1163], by normal⟩
  · ext l; fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | simp [PiLp.inner_apply, Fin.sum_univ_three]
  · fin_cases l <;> simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  all_goals norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end MinimalityExtra.EdgeViewLevelLine
