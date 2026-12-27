module

public import MinimalityExtra.SegmentView

/-!
# The exceptional altitude

Proof of `OneExceptionalAltitude`: For right angles at the tip, at most one of the six inequalities for the altitudes is false, and then the heights of the three edges over the plane of `x 3`, `x 4`, `x 5` have a strict order.

- `deficits`: an inequality between the coordinates of two of the vertices `x 3`, `x 4`, `x 5`. It uses only the equations of two faces.
- `second_vertex`, `deficits_third`, `products_order`: the third height is positive, and the order of two products with a third normal.
- `order_of_exception`: the order of the heights.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

/-! ## Two vertices of two faces -/

/-- **The deficits of two vertices.** The points `(d, x, y)` and `(r, s, h)` are in the planes with the normals `(β, 1, B)` and `(K, I, J)`, at the value 1. Suppose that `β < B < 1`, `J ≤ K < 1` and `I < 1`, and that `d h < r y`. Then `(1 - y) (r + s) < (1 - h) (d + x)`.

The proof is one identity: The difference of the two sides, times `1 - I`, is `(r y - d h) ((1 - β) (K - J) + (B - β) (1 - K) + (1 - B) (1 - I))`. -/
theorem deficits {d x y r s h β B I J K : ℝ} (g1 : x + y * B + d * β = 1) (g2 : s + h * B + r * β = 1) (k1 : d * K + x * I + y * J = 1) (k2 : r * K + s * I + h * J = 1)
    (m : d * h < r * y) (b : β < B) (b1 : B < 1) (hI : I < 1) (hK : K < 1) (o : J ≤ K) : (1 - y) * (r + s) < (1 - h) * (d + x) := by
  have e : (1 - I) * ((1 - h) * (d + x) - (1 - y) * (r + s)) = (r * y - d * h) * ((1 - β) * (K - J) + (B - β) * (1 - K) + (1 - B) * (1 - I)) := by
    linear_combination (1 - I) * ((1 - h) * g1 - (1 - y) * g2) - (1 - B) * (y * (k2 - I * g2) - h * (k1 - I * g1)) + (1 - β) * (r * (k1 - I * g1) - d * (k2 - I * g2))
  have p : 0 < (1 - I) * ((1 - h) * (d + x) - (1 - y) * (r + s)) := by
    rw [e]
    exact mul_pos (sub_pos.2 m) (by linarith [mul_nonneg (sub_pos.2 (b.trans b1)).le (sub_nonneg.2 o), mul_pos (sub_pos.2 b) (sub_pos.2 hK), mul_pos (sub_pos.2 b1) (sub_pos.2 hI)])
  exact sub_pos.1 (pos_of_mul_pos_right p (sub_pos.2 hI).le)

/-- An instance of the hypotheses of `deficits`. -/
example : ((1 : ℝ) - 4 / 5) * (1 / 2 + 1) < (1 - 1 / 2) * (2 / 5 + 4 / 5) := by
  refine deficits (β := -1 / 2) (B := 1 / 2) (I := 1 / 2) (J := 1 / 2) (K := 1 / 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- The heights of the edges in the exceptional case: `0 < J` and `h < y`. -/
theorem second_vertex {d x y r s h β B I J K : ℝ} (d0 : 0 < d) (x0 : 0 < x) (y0 : 0 < y) (y1 : y < 1) (g1 : x + y * B + d * β = 1) (g2 : s + h * B + r * β = 1) (k1 : d * K + x * I + y * J = 1) (k2 : r * K + s * I + h * J = 1)
    (m : d * h < r * y) (b0 : β < 0) (b1 : B < 1) (hI : I < 1) (hJ : J < 1) (hK : K < 1) (o : J ≤ K) (a : d + x < 1) : 0 < J ∧ h < y := by
  have J0 : 0 < J := by
    refine pos_of_mul_pos_right (a := y) ?_ y0.le
    linarith [mul_pos d0 (sub_pos.2 hK), mul_pos x0 (sub_pos.2 hI)]
  refine ⟨J0, ?_⟩
  have p : 0 < K - β * I := by
    refine pos_of_mul_pos_right (a := x) ?_ x0.le
    have e : x * (K - β * I) = K * (1 - y * B) + -β * (1 - y * J) := by linear_combination K * g1 - β * k1
    have c1 : y * B < 1 := by nlinarith only [y0, y1, b1]
    have c2 : y * J < 1 := by nlinarith only [y0, y1, hJ]
    rw [e]; exact add_pos (mul_pos (J0.trans_le o) (sub_pos.2 c1)) (mul_pos (neg_pos.2 b0) (sub_pos.2 c2))
  have e : (1 - I) * (y - h) = (K - β * I) * (r * y - d * h) := by linear_combination h * (k1 - I * g1) - y * (k2 - I * g2)
  exact sub_pos.1 (pos_of_mul_pos_right (e ▸ mul_pos p (sub_pos.2 m)) (sub_pos.2 hI).le)

/-- An instance of the hypotheses of `second_vertex`. -/
example : (0 : ℝ) < 50 / 77 ∧ (1 / 2 : ℝ) < 9 / 10 := by
  refine second_vertex (d := 3 / 10) (x := 17 / 50) (r := 49 / 150) (s := 107 / 150) (β := -1 / 2) (B := 9 / 10) (I := 50 / 77) (K := 50 / 77) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- **The deficits of the third vertex.** Here `S`, `S + E` and `S + D` are the sums of the first two coordinates of three points, and `y`, `z`, `h` are the third coordinates. -/
theorem deficits_third {S E D y z h : ℝ} (hS : 0 < S) (hE : 0 < E) (hD : 0 < D) (c : (y - h) * E ≤ (y - z) * D) (J : (1 - y) * (S + D) < (1 - h) * S) : (1 - y) * (S + E) < (1 - z) * S := by
  have a : 0 < D * ((1 - z) * S - (1 - y) * (S + E)) := by linarith [mul_le_mul_of_nonneg_right c hS.le, mul_pos hE (sub_pos.2 J)]
  exact sub_pos.1 (pos_of_mul_pos_right a hD.le)

/-- An instance of the hypotheses of `deficits_third`. -/
example : ((1 : ℝ) - 9 / 10) * (1 + 1) < (1 - 1 / 10) * 1 := by
  refine deficits_third (D := 1) (h := 1 / 2) ?_ ?_ ?_ ?_ ?_ <;> norm_num

/-- **The order of two products.** The points are `(d, x, y)`, `(p, e, z)` and `(r, s, h)`. The plane with the normal `(K, I, J)` contains all of them, the plane with the normal `(β, 1, B)` contains the first and the third one, and the plane with the normal `(v, w, 1)` contains the
first and the second one. If the first coordinate of `(K, I, J)` is the largest, then `w < v`. -/
theorem products_order {d x y p e z r s h β B I J K v w : ℝ} (g1 : x + y * B + d * β = 1) (g2 : s + h * B + r * β = 1) (k1 : d * K + x * I + y * J = 1) (k2 : r * K + s * I + h * J = 1) (k3 : p * K + e * I + z * J = 1)
    (r1 : y + d * v + x * w = 1) (r2 : z + p * v + e * w = 1) (m : d * h < r * y) (m' : d * e < x * p) (det : 0 < d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) (b : β < B) (b1 : B < 1) (hI : I < 1) (hK : K < 1) (o : J ≤ K) (o' : I ≤ K)
    (hS : 0 < d + x) (hE : d + x < p + e) (hD : d + x < r + s) : w < v := by
  have J := deficits g1 g2 k1 k2 m b b1 hI hK o
  have T := deficits_third (S := d + x) (E := p + e - (d + x)) (D := r + s - (d + x)) (y := y) (z := z) (h := h) hS (by linarith) (by linarith) (by
    have e : (y - z) * (r + s - (d + x)) - (y - h) * (p + e - (d + x)) = (K - I) * (d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) := by
      linear_combination (y * (p + e) - (d + x) * z) * k2 - (h * (p + e) - (r + s) * z) * k1 + (h * (d + x) - (r + s) * y) * k3
    linarith only [e, mul_nonneg (sub_nonneg.2 o') det.le]) (by linarith)
  have e : (1 - z) * (d + x) - (1 - y) * (d + x + (p + e - (d + x))) = (v - w) * (x * p - d * e) := by linear_combination (p + e) * r1 - (d + x) * r2
  exact sub_pos.1 (pos_of_mul_pos_left (e ▸ sub_pos.2 T) (sub_pos.2 m').le)

/-- An instance of the hypotheses of `products_order`. -/
example : (-1 / 4 : ℝ) < 1 := by
  refine products_order (d := 3 / 10) (x := 2 / 5) (y := 4 / 5) (p := 2 / 5) (e := 2 / 5) (z := 7 / 10) (r := 3 / 5) (s := 4 / 5) (h := 1 / 2) (β := -14 / 33) (B := 10 / 11) (I := 0) (J := 10 / 11) (K := 10 / 11)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- A diagonal product is smaller than the other one. -/
theorem minor (H : Solid x q t f g) : q i i * q j j < q i j * q j i := by
  have N := H.nums
  have := products_lt (N.height' hij hjk hik) (N.height' hij.symm hik hjk) (N.pos j j) (N.pos i i) (a := q j j) (b := q i j) (c := q j i)
    (d := q i i) (by linarith only [N.pierce' hij.symm hik hjk]) (by linarith [N.pierce' hij hjk hik])
  linarith

/-- **The order of the heights**, if the altitude in the face with the edges `i` and `j` is the exception. -/
theorem order_of_exception (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (a : q i i + q i j < 1) :
    0 < ⟪h, ![x 0, x 1, x 2] k - x 6⟫ ∧ ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] i - x 6⟫ ∧ ⟪h, ![x 0, x 1, x 2] i - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫ := by
  have N := H.nums
  have hN' := not_opens hN
  have hs := sum_le H.toCap hN'
  have wi := length_pos H hW i
  have wj := length_pos H hW j
  have hg : W i + W j * prod x g j i < 0 := by
    by_contra! c
    exact a.not_ge (altitude H hh hN' B hperp hW hij hjk hik c)
  have alt := (exception H hh hN' B (fun _ => rfl) hperp hW hij hjk hik hg).1
  have o := top_sign H hN B hperp hW hh n hjk hik.symm hij.symm hg
  have b0 : prod x g j i < 0 := by
    by_contra! c
    linarith [mul_nonneg wj.le c]
  have b1 := (N.not_both hij.symm hik hjk (B i j hij)).resolve_left b0.not_gt
  have g1 : q i j + q i k * prod x g j k + q i i * prod x g j i = 1 := by linarith only [N.row hij.symm hik hjk]
  have g2 : q k j + q k k * prod x g j k + q k i * prod x g j i = 1 := by linarith [N.row' hij.symm hik hjk]
  obtain ⟨k1, l1⟩ := top_values hij hjk hik H hh n
  obtain ⟨k3, l3⟩ := top_values hij.symm hik hjk H hh n
  obtain ⟨k2, l2⟩ := top_values hik.symm hij hjk.symm H hh n
  have m := minor hik hjk.symm hij H
  obtain ⟨J0, yh⟩ := second_vertex (N.pos i i) (N.pos i j) (N.pos i k) (B i k hik) g1 g2 k1 (by linarith only [k2])
    (by linarith) b0 (N.below j k hjk) l3 l2 l1 o.le a
  refine ⟨J0, o, ?_⟩
  by_contra! c
  have s1 := N.one hik.symm hij hjk.symm hs
  have b := products_order g1 g2 k1 (by linarith only [k2]) (by linarith only [k3]) (N.row hik.symm hij hjk.symm)
    (N.row' hik.symm hij hjk.symm) (by linarith) (minor hij hjk hik H) (order_det hij hjk hik H B hN hh) (b0.trans b1)
    (N.below j k hjk) l3 l1 o.le c
    (add_pos (N.pos i i) (N.pos i j)) (by linarith) (by linarith)
  refine close_limit hik.symm hij hjk.symm H hh n hN B hperp hW b.le c ?_
  -- the vertex `x (3 + k)`
  have e1 : 0 < -(W i + W j * prod x g j i) * q k i := mul_pos (neg_pos.2 hg) (N.pos k i)
  have e2 : 0 < W j * (q k k * (1 - prod x g j k) + (1 - q k k)) := mul_pos wj (add_pos (mul_pos (N.pos k k) (sub_pos.2 (N.below j k hjk))) (sub_pos.2 (N.diag_lt_one hik.symm hij hjk.symm hs (B i k hik) (B j k hjk))))
  linarith [congrArg (W j * ·) g2]

end Order

/-! ## The statement -/

/-- **At most one altitude is an exception.** The solid is as in `AltitudeOrException`, and it is not locally Rupert. Suppose that one of the six inequalities for the altitudes is false, `q i i + q i j < 1`. Let `k` be the third edge. Then the other five
inequalities are true, and the solid looks like this:
- The heights of `x 0`, `x 1`, `x 2` over the parallel plane of `x 3`, `x 4`, `x 5` through the tip are positive and have a strict order: `x k` is the lowest, then comes `x i`, and `x j` is the highest.
- The outer normal of the face with `x j` as the only vertex next to the tip has a negative product with the direction of the altitude from the tip in the face with the edges `i` and `j`, and `c j < c k * (1 - c k)`, as in `AltitudeOrException`.

Why: By `AltitudeOrException` `x k` is not higher than `x i`, and equal heights are excluded in the same way, with `ViewCloseToAnEdgeForCoordinatesBelowOne` for `t < 1` in place of the view along the edge. Suppose that `x j` is not higher than `x i`. The equations for the vertices
of two faces then give `(1 - q i k) * (q k i + q k j) < (1 - q k k) * (q i i + q i j)`. From this it follows that the outer normal of the face with `x k` as the only vertex next to the tip has a larger product with the edge `i` than with the edge `j`. So
`ViewCloseToAnEdgeForCoordinatesBelowOne` applies to the order `k`, `i`, `j`, with `t` close to `1`. The strict order of the heights determines `i` and `j`, so there is no second exception. -/
def OneExceptionalAltitude : Prop :=
  ∀ (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c W : Fin 3 → ℝ),
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m) →
    (∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) → (∀ i, R i = ∑ j, q i j - 1) → (∀ i, c i = q i i / R i) → (∀ i l, i ≠ l → q i l < 1) →
    (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) → (∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) → ¬ IsLocallyRupert (Finset.univ.image x) →
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q i i + q i j < 1 →
      (∀ l m, l ≠ m → l ≠ i ∨ m ≠ j → 1 ≤ q l l + q l m) ∧
      (∀ n, IsOuterNormal x {3, 4, 5} n → ⟪n, x 6⟫ < ⟪n, ![x 0, x 1, x 2] k⟫ ∧ ⟪n, ![x 0, x 1, x 2] k⟫ < ⟪n, ![x 0, x 1, x 2] i⟫ ∧ ⟪n, ![x 0, x 1, x 2] i⟫ < ⟪n, ![x 0, x 1, x 2] j⟫) ∧
      (∀ m, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) m → W j * ⟪m, ![x 0, x 1, x 2] i - x 6⟫ + W i * ⟪m, ![x 0, x 1, x 2] j - x 6⟫ < 0) ∧ c j < c k * (1 - c k)

theorem oneExceptionalAltitude : OneExceptionalAltitude := by
  intro x q R c W hF hq hR hc B hperp hW hN i j k hij hjk hik a
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨r, r0, hh, e⟩ := scale_top hn
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have O := fun {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) => order_of_exception hij hjk hik H hh e hN B hperp hW
  obtain ⟨m1, -, m3, -⟩ := (altitudeOrException x q R c W hF hq hR hc B hperp hW hN i j k hij hjk hik).resolve_left a.not_ge
  refine ⟨fun l m hlm h => ?_, fun n' hn' => ?_, m1, m3⟩
  · by_contra! a'
    have third : ∀ l m : Fin 3, l ≠ m → ∃ p, m ≠ p ∧ l ≠ p := by decide
    obtain ⟨p, hmp, hlp⟩ := third l m hlm
    obtain ⟨-, o1, o2⟩ := O hij hjk hik a
    obtain ⟨-, o3, o4⟩ := O hlm hmp hlp a'
    have cases : ∀ i j k l m p : Fin 3, i ≠ j → j ≠ k → i ≠ k → l ≠ m → m ≠ p → l ≠ p → (l ≠ i ∨ m ≠ j) → m = i ∨ (m = j ∧ l = k ∧ p = i) ∨ (m = k ∧ (l = i ∨ l = j)) := by decide
    rcases cases i j k l m p hij hjk hik hlm hmp hlp h with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · have : l = j ∨ p = j := (by decide : ∀ m j k l p : Fin 3, m ≠ j → j ≠ k → m ≠ k → l ≠ m → m ≠ p → l ≠ p → l = j ∨ p = j) m j k l p hij hjk hik hlm hmp hlp
      rcases this with rfl | rfl <;> linarith
    · linarith
    · linarith
    · linarith
  · obtain ⟨r, r0, hh, e⟩ := scale_top hn'
    obtain ⟨o0, o1, o2⟩ := order_of_exception hij hjk hik H hh e hN B hperp hW a
    rw [real_inner_smul_left] at o0 o1 o2
    rw [real_inner_smul_left] at o1 o2
    have p0 := pos_of_mul_pos_right o0 r0.le
    have p1 := lt_of_mul_lt_mul_left o1 r0.le
    have p2 := lt_of_mul_lt_mul_left o2 r0.le
    rw [inner_sub_right, sub_pos] at p0
    rw [inner_sub_right, inner_sub_right, sub_lt_sub_iff_right] at p1 p2
    exact ⟨p0, p1, p2⟩

/-! ## A solid with an exceptional altitude -/

/-- A solid for which the inequality for the altitude with `i = 2`, `j = 0` is false: `q 2 2 + q 2 0 = 17 / 25`. The lengths of the edges at the tip are 500, 700, 900. -/
noncomputable def exampleAltitude : Fin 7 → ℝ³ := ![!₂[500, 0, 0], !₂[0, 700, 0], !₂[0, 0, 900], !₂[320, 504, 684], !₂[460, 168, 792], !₂[300, 672, 72], !₂[0, 0, 0]]

/-- The coordinates of `exampleAltitude`. -/
noncomputable def exampleAltitudeCoordinates : Fin 3 → Fin 3 → ℝ := ![![16 / 25, 18 / 25, 19 / 25], ![23 / 25, 6 / 25, 22 / 25], ![3 / 5, 24 / 25, 2 / 25]]

local macro "values" : tactic => `(tactic| (intro j; fin_cases j <;> simp [exampleAltitude, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

theorem exampleAltitude_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleAltitude s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1 / 500, 0, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, -1 / 700, 0], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[0, 0, -1 / 900], TipPiercing.normal_of_values 0 (by values)⟩
  · exact ⟨!₂[-3 / 2000, 1 / 700, 1 / 900], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 500, -10 / 2100, 1 / 900], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 500, 1 / 700, -7 / 900], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[1 / 500, 18 / 30100, -1 / 38700], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[5 / 126500, 1 / 700, 89 / 227700], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[3 / 26500, 15 / 37100, 1 / 900], TipPiercing.normal_of_values 1 (by values)⟩
  · exact ⟨!₂[775 / 469500, 1450 / 1971900, 125 / 845100], TipPiercing.normal_of_values 1 (by values)⟩

theorem exampleAltitude_coordinates : Coordinates exampleAltitude exampleAltitudeCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleAltitude, exampleAltitudeCoordinates] <;> norm_num

theorem exampleAltitude_below : ∀ i l, i ≠ l → exampleAltitudeCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleAltitudeCoordinates]; norm_num)

theorem exampleAltitude_perp : ∀ i j, i ≠ j → ⟪![exampleAltitude 0, exampleAltitude 1, exampleAltitude 2] i - exampleAltitude 6, ![exampleAltitude 0, exampleAltitude 1, exampleAltitude 2] j - exampleAltitude 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleAltitude, PiLp.inner_apply, Fin.sum_univ_three]

theorem exampleAltitude_lengths : ∀ l, (![250000, 490000, 810000] : Fin 3 → ℝ) l = ‖![exampleAltitude 0, exampleAltitude 1, exampleAltitude 2] l - exampleAltitude 6‖ ^ 2 := by
  intro l
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases l <;> simp [exampleAltitude] <;> norm_num

/-- The edge `1` is higher over the plane of `x 3`, `x 4`, `x 5` than the edge `2`, so the solid is locally Rupert. -/
theorem exampleAltitude_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleAltitude) := by
  by_contra hN
  obtain ⟨-, h, -⟩ := oneExceptionalAltitude _ _ _ _ _ exampleAltitude_faces exampleAltitude_coordinates (fun _ => rfl) (fun _ => rfl) exampleAltitude_below exampleAltitude_perp exampleAltitude_lengths hN 2 0 1
    (by decide) (by decide) (by decide) (by simp [exampleAltitudeCoordinates]; norm_num)
  obtain ⟨m, hm⟩ := exampleAltitude_faces {3, 4, 5} (by decide)
  obtain ⟨-, h, -⟩ := h m hm
  have a := (hm 3 (by decide) 4).1 (by decide)
  have b := (hm 3 (by decide) 5).1 (by decide)
  have c := (hm 3 (by decide) 6).2 (by decide)
  simp [exampleAltitude, PiLp.inner_apply, Fin.sum_univ_three] at a b c h
  linarith

end MinimalityExtra.Below
