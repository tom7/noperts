module

public import MinimalityExtra.RightAngledTipBounds

/-!
# Coordinates below one

The solid is an octahedron with a cap, as in `MinimalityExtra.TipPiercing`: The tip is `x 6`, and `q i l` are the coordinates of `x 3`, `x 4`, `x 5` in the basis of the three edges at the tip. The number
`prod x g i l` is the product of the outer normal of the face that contains only the vertex `x i` of the triangle `x 0`, `x 1`, `x 2` with the edge from the tip to `x l`. The normal is scaled such that `prod x g i i = 1`.

If all these products are positive, then `q i l < 1` for `i ≠ l`. Here we collect what follows from `q i l < 1` alone. All statements are for an arbitrary order `i`, `j`, `k` of the three indices.

- `perm`, `Solid.perm`: the solid with the order `i`, `j`, `k`.
- `Nums`, `Solid.nums`: the inequalities between the numbers `q` and `prod x g` that say that the nine faces are faces.
- `Nums.not_both`: at most one of the two products of a normal is not positive.
- `Nums.share`: `1 - c i < q i l / R i`, where `R i = ∑ l, q i l - 1` and `c i = q i i / R i`.
- `Nums.two`, `Nums.one`, `Nums.diag_lt_one`: if the sum of the `c i` is at most 1, then `c i + c j < 1`, `1 < q i j + q i k` and `q i i < 1`.
- `Nums.top_pos`, `Nums.side_pos`: the products of the normals with two important directions are positive.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.Below

open TipPiercing RightAngledTipBounds

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The order of the indices -/

/-- The seven points in the order `i`, `j`, `k` of the three indices. -/
def perm (x : Fin 7 → ℝ³) (i j k : Fin 3) : Fin 7 → ℝ³ :=
  ![![x 0, x 1, x 2] i, ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k, ![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] k, x 6]

/-- A statement about the solid in the order `0`, `1`, `2` that is kept by the two generators holds for all orders. -/
theorem perm_induction {C : (Fin 7 → ℝ³) → (Fin 3 → Fin 3 → ℝ) → (Fin 3 → ℝ³) → (Fin 3 → ℝ³) → (Fin 3 → ℝ³) → Prop}
    (hs : ∀ {x q t f g}, C x q t f g → C (x ∘ ![1, 0, 2, 4, 3, 5, 6]) (fun i j => q (![1, 0, 2] i) (![1, 0, 2] j)) (t ∘ ![1, 0, 2]) (f ∘ ![1, 0, 2]) (g ∘ ![1, 0, 2]))
    (hc : ∀ {x q t f g}, C x q t f g → C (x ∘ ![1, 2, 0, 4, 5, 3, 6]) (fun i j => q (![1, 2, 0] i) (![1, 2, 0] j)) (t ∘ ![1, 2, 0]) (f ∘ ![1, 2, 0]) (g ∘ ![1, 2, 0]))
    (H : C x q t f g) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    C (perm x i j k) (fun l m => q (![i, j, k] l) (![i, j, k] m)) (t ∘ ![i, j, k]) (f ∘ ![i, j, k]) (g ∘ ![i, j, k]) := by
  have e : ∀ {y y' : Fin 7 → ℝ³} {r r' : Fin 3 → Fin 3 → ℝ} {t t' f f' g g' : Fin 3 → ℝ³}, C y r t f g → (∀ i, y i = y' i) → (∀ i j, r i j = r' i j) → (∀ i, t i = t' i) → (∀ i, f i = f' i) → (∀ i, g i = g' i) →
      C y' r' t' f' g' := fun h h1 h2 h3 h4 h5 => by
    rwa [← funext h1, ← funext fun i => funext (h2 i), ← funext h3, ← funext h4, ← funext h5]
  have c1 := hc H
  have c2 := hc c1
  fin_cases i <;> fin_cases j <;> fin_cases k <;> (try exact absurd rfl hij) <;> (try exact absurd rfl hjk) <;> (try exact absurd rfl hik)
  · exact e H (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  · exact e (hs c2) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  · exact e (hs H) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  · exact e c1 (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  · exact e c2 (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)
  · exact e (hs c1) (fun i => by fin_cases i <;> rfl) (fun i j => by fin_cases i <;> fin_cases j <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl) (fun i => by fin_cases i <;> rfl)

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

theorem _root_.MinimalityExtra.TipPiercing.Solid.perm (H : Solid x q t f g) : Solid (perm x i j k) (fun l m => q (![i, j, k] l) (![i, j, k] m)) (t ∘ ![i, j, k]) (f ∘ ![i, j, k]) (g ∘ ![i, j, k]) :=
  perm_induction (C := Solid) Solid.swap Solid.cycle H hij hjk hik

theorem opens_perm (h : Opens (perm x i j k)) : Opens x := by
  by_contra hN
  exact perm_induction (C := fun x _ _ _ _ => ¬ Opens x) (q := fun _ _ => 0) (t := fun _ => 0) (f := fun _ => 0) (g := fun _ => 0) not_swap' not_cycle' hN hij hjk hik h

theorem image_perm : Finset.univ.image (perm x i j k) = Finset.univ.image x :=
  perm_induction (C := fun y _ _ _ _ => Finset.univ.image y = Finset.univ.image x) (q := fun _ _ => 0) (t := fun _ => 0) (f := fun _ => 0) (g := fun _ => 0) (fun h => (image_comp _ (by decide)).trans h)
    (fun h => (image_comp _ (by decide)).trans h) rfl hij hjk hik

end Order

/-! ## The numbers -/

/-- The product of the normal of the face at `x i` away from the tip with the edge from the tip to `x l`. -/
noncomputable def prod (x : Fin 7 → ℝ³) (g : Fin 3 → ℝ³) (i l : Fin 3) : ℝ := ⟪g i, ![x 0, x 1, x 2] l - x 6⟫

/-- The coordinates `q` and the products `b` of a solid with nine faces. -/
structure Nums (q b : Fin 3 → Fin 3 → ℝ) : Prop where
  pos : ∀ i l, 0 < q i l
  height : ∀ i, 0 < ∑ l, q i l - 1
  /-- The line from the tip to `x (3 + l)` pierces the plane of `x 0`, `x 1`, `x 2` on the inner side of the face with `x (3 + i)` and without `x i`. -/
  pierce : ∀ i l, i ≠ l → q i i * (∑ m, q l m - 1) < q l i * (∑ m, q i m - 1)
  diag : ∀ i, b i i = 1
  /-- The other two vertices of the face. -/
  face : ∀ i l, i ≠ l → ∑ m, q l m * b i m = 1
  /-- The other vertices are below the face. -/
  below : ∀ i l, i ≠ l → b i l < 1
  opposite : ∀ i, ∑ m, q i m * b i m < 1

theorem nums_first (H : Solid x q t f g) : (0 < q 0 0 ∧ 0 < q 0 1 ∧ 0 < q 0 2) ∧ (0 < q 0 0 + q 0 1 + q 0 2 - 1 ∧ q 0 0 * (q 1 0 + q 1 1 + q 1 2 - 1) < q 1 0 * (q 0 0 + q 0 1 + q 0 2 - 1)) ∧
    (prod x g 0 0 = 1 ∧ q 1 0 * prod x g 0 0 + q 1 1 * prod x g 0 1 + q 1 2 * prod x g 0 2 = 1) ∧ prod x g 0 1 < 1 ∧ q 0 0 * prod x g 0 0 + q 0 1 * prod x g 0 1 + q 0 2 * prod x g 0 2 < 1 := by
  have a := (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans H.ng0
  have b := (less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq H.ng0
  have c := (less H.g0 (i := 0) (j := 3) (by decide) (by decide)).trans_eq H.ng0
  rw [H.a1, TipPiercing.comb] at a
  rw [H.a0, TipPiercing.comb] at c
  exact ⟨H.pos.1, ⟨H.excess.1.1, by linarith [H.excess.2.2.1.1]⟩, ⟨H.ng0, a⟩, b, c⟩

theorem _root_.MinimalityExtra.TipPiercing.Solid.nums (H : Solid x q t f g) : Nums q (prod x g) := by
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (0 < q i i ∧ 0 < q i j ∧ 0 < q i k) ∧ (0 < q i i + q i j + q i k - 1 ∧ q i i * (q j i + q j j + q j k - 1) < q j i * (q i i + q i j + q i k - 1)) ∧
      (prod x g i i = 1 ∧ q j i * prod x g i i + q j j * prod x g i j + q j k * prod x g i k = 1) ∧ prod x g i j < 1 ∧ q i i * prod x g i i + q i j * prod x g i j + q i k * prod x g i k < 1 :=
    fun i j k hij hjk hik => nums_first (H.perm hij hjk hik)
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k := by decide
  have others : ∀ i : Fin 3, ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k := by decide
  constructor
  · intro i l
    obtain ⟨j, k, hij, hjk, hik⟩ := others i
    have K := (key i j k hij hjk hik).1
    have three : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l = i ∨ l = j ∨ l = k := by decide
    rcases three i j k l hij hjk hik with rfl | rfl | rfl
    exacts [K.1, K.2.1, K.2.2]
  · intro i
    obtain ⟨j, k, hij, hjk, hik⟩ := others i
    rw [sum_three _ hij hjk hik]; exact (key i j k hij hjk hik).2.1.1
  · intro i j hij
    obtain ⟨k, hjk, hik⟩ := third i j hij
    rw [sum_three _ hij hjk hik, sum_three _ hij hjk hik]; exact (key i j k hij hjk hik).2.1.2
  · intro i
    obtain ⟨j, k, hij, hjk, hik⟩ := others i
    exact (key i j k hij hjk hik).2.2.1.1
  · intro i j hij
    obtain ⟨k, hjk, hik⟩ := third i j hij
    rw [sum_three _ hij hjk hik]; exact (key i j k hij hjk hik).2.2.1.2
  · intro i j hij
    obtain ⟨k, hjk, hik⟩ := third i j hij
    exact (key i j k hij hjk hik).2.2.2.1
  · intro i
    obtain ⟨j, k, hij, hjk, hik⟩ := others i
    rw [sum_three _ hij hjk hik]; exact (key i j k hij hjk hik).2.2.2.2

namespace Nums

variable {b : Fin 3 → Fin 3 → ℝ} (N : Nums q b) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include N hij hjk hik

/-- The equation for the vertex `x (3 + j)` of the face at `x i`. -/
theorem row : q j i + q j j * b i j + q j k * b i k = 1 := by
  have := N.face i j hij
  rwa [sum_three _ hij hjk hik, N.diag, mul_one] at this

theorem row' : q k i + q k j * b i j + q k k * b i k = 1 := by
  linarith [N.row hik hjk.symm hij]

theorem height' : 0 < q i i + q i j + q i k - 1 := by
  have := N.height i
  rwa [sum_three _ hij hjk hik] at this

theorem pierce' : q i i * (q j i + q j j + q j k - 1) < q j i * (q i i + q i j + q i k - 1) := by
  have := N.pierce i j hij
  rwa [sum_three _ hij hjk hik, sum_three _ hij hjk hik] at this

/-- **At most one product of a normal is not positive.** -/
theorem not_both (h : q j i < 1) : 0 < b i j ∨ 0 < b i k := by
  by_contra! c
  linarith [N.row hij hjk hik, mul_nonneg (N.pos j j).le (neg_nonneg.2 c.1), mul_nonneg (N.pos j k).le (neg_nonneg.2 c.2)]

omit N hij hjk hik in
/-- `1 - c i < q i j / R i`. -/
theorem share (h : q i k < 1) : (q i i + q i j + q i k - 1) - q i i < q i j := by linarith

/-- `c i + c j < 1`, if the sum of the three numbers is at most 1. -/
theorem two (hs : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1) :
    q i i * (q j i + q j j + q j k - 1) + q j j * (q i i + q i j + q i k - 1) < (q i i + q i j + q i k - 1) * (q j i + q j j + q j k - 1) := by
  have R0 := N.height i
  have R1 := N.height j
  have h2 := div_pos (N.pos k k) (N.height k)
  rw [sum_three _ hij hjk hik] at hs
  have h3 : q i i / (∑ m, q i m - 1) + q j j / (∑ m, q j m - 1) < 1 := by linarith
  rw [div_add_div _ _ R0.ne' R1.ne', div_lt_one (mul_pos R0 R1), sum_three _ hij hjk hik, sum_three _ hij hjk hik] at h3
  linarith

theorem one (hs : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1) : 1 < q i j + q i k := by
  have h := N.two hij hjk hik hs
  have R0 := N.height' hij hjk hik
  have R1 := N.height' hij.symm hik hjk
  have : 0 < (q j i + q j j + q j k - 1) * (q i j + q i k - 1) := by linarith [mul_pos (N.pos j j) R0]
  linarith [pos_of_mul_pos_right this (by linarith)]

theorem diag_aux (hs : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1) (h : q k i < 1) (hb : b i j ≤ 0) : q i i < 1 := by
  by_contra! c
  have r := N.row' hij hjk hik
  have o := N.opposite i
  rw [sum_three _ hij hjk hik, N.diag, mul_one] at o
  have p := N.pierce' hik.symm hij hjk.symm
  have K0 := N.one hik.symm hij hjk.symm hs
  have B0 := (N.not_both hik hjk.symm hij h).resolve_right hb.not_gt
  have e1 : -b i j * (q k i + q k j - 1) ≤ b i k * q k k := by
    linarith [mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 h.le)]
  have e2 : q k k * q i j < q i k * (q k i + q k j - 1) := by
    linarith [mul_nonneg (N.pos k k).le (sub_nonneg.2 c)]
  have e3 : 0 < (q k i + q k j - 1) * (b i k * q i k + b i j * q i j) := by
    linarith [mul_pos B0 (sub_pos.2 e2), mul_nonneg (N.pos i j).le (sub_nonneg.2 e1)]
  linarith [pos_of_mul_pos_right e3 (sub_pos.2 K0).le]

/-- **The coordinates `q i i` are below one, too.** -/
theorem diag_lt_one (hs : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1) (h1 : q j i < 1) (h2 : q k i < 1) : q i i < 1 := by
  rcases le_or_gt (b i j) 0 with c | c
  · exact N.diag_aux hij hjk hik hs h2 c
  rcases le_or_gt (b i k) 0 with d | d
  · exact N.diag_aux hik hjk.symm hij hs h1 d
  have o := N.opposite i
  rw [sum_three _ hij hjk hik, N.diag, mul_one] at o
  linarith [mul_pos (N.pos i j) c, mul_pos (N.pos i k) d]

/-- **Directions between two edges.** Take a direction with the coordinates `s`, `r` for the edges `i`, `j` at the tip, such that it is on the outer sides of the two faces next to the tip that contain only one of the vertices `x i`, `x j`. Then
its product with the normal at `x k` is positive. -/
theorem top_pos (h1 : q i k < 1) (h2 : q j k < 1) (hc : q i i * (q j i + q j j + q j k - 1) + q j j * (q i i + q i j + q i k - 1) < (q i i + q i j + q i k - 1) * (q j i + q j j + q j k - 1)) {s r : ℝ}
    (hs : q i i * (s + r) < (q i i + q i j + q i k - 1) * s) (hr : q j j * (s + r) < (q j i + q j j + q j k - 1) * r) : 0 < s * b k i + r * b k j := by
  have e1 := N.row hik.symm hij hjk.symm
  have e2 := N.row' hik.symm hij hjk.symm
  refine cone (a := q i i) (l := q i j + q i k - 1) (r := q j i + q j k - 1) (b := q j j) (by linarith) ?_ ?_ (by linarith) (by linarith)
  · linarith [mul_pos (sub_pos.2 h1) (sub_pos.2 (N.below k j hjk.symm))]
  · linarith [mul_pos (sub_pos.2 h2) (sub_pos.2 (N.below k i hik.symm))]

/-- **The direction through two piercing points.** It has the coordinates `ci` for the edge `i`, `ck` for `k`, and `1 - ci - ck` for `j`. Its product with the normal at `x i` is positive. -/
theorem side_pos (h1 : q j i < 1) (h2 : q k i < 1) {ci ck : ℝ} (hi : 0 ≤ ci) (hk : ck * (q k i + q k j + q k k - 1) = q k k) (hj : q j j ≤ (1 - ci - ck) * (q j i + q j j + q j k - 1)) :
    0 < ci + (1 - ci - ck) * b i j + ck * b i k := by
  have p1 : q j j * (q k i + q k j + q k k - 1) < q k j * (q j i + q j j + q j k - 1) := by linarith [N.pierce' hjk hik.symm hij.symm]
  have p2 : q k k * (q j i + q j j + q j k - 1) < q j k * (q k i + q k j + q k k - 1) := by linarith [N.pierce' hjk.symm hij.symm hik.symm]
  have Rj : 0 < q j i + q j j + q j k - 1 := by linarith [N.height' hij.symm hik hjk]
  have Rk : 0 < q k i + q k j + q k k - 1 := by linarith [N.height' hik.symm hij hjk.symm]
  have dj := N.pos j j
  have dk := N.pos k k
  have ck0 : 0 < ck := pos_of_mul_pos_left (by rw [hk]; exact dk) Rk.le
  have j0 : 0 < 1 - ci - ck := pos_of_mul_pos_left (dj.trans_le hj) Rj.le
  have k1 : ck * (q j i + q j j + q j k - 1) < q j k := by
    refine lt_of_mul_lt_mul_right (a := q k i + q k j + q k k - 1) ?_ Rk.le
    linarith [congrArg (· * (q j i + q j j + q j k - 1)) hk]
  have k2 : (1 - ci - ck) * (q k i + q k j + q k k - 1) < q k j := by
    linarith [mul_nonneg hi Rk.le]
  have := cone (a := q j j) (l := q j k) (r := q k j) (b := q k k) (A := b i j) (B := b i k) (s₀ := 1 - ci - ck) (s₁ := ck) ?_ (by linarith [N.row hij hjk hik]) (by linarith [N.row' hij hjk hik]) ?_ ?_
  · linarith
  · refine lt_of_mul_lt_mul_right (a := (q j i + q j j + q j k - 1) * (q k i + q k j + q k k - 1)) ?_ (mul_pos Rj Rk).le
    have := mul_lt_mul p1 p2.le (mul_pos dk Rj) (mul_pos (N.pos k j) Rj).le
    linarith
  · rw [← hk]; linarith [mul_pos ck0 (sub_pos.2 k2)]
  · linarith [mul_pos j0 (sub_pos.2 k1), mul_nonneg ck0.le (sub_nonneg.2 hj)]

/-- The products in the places `i, j` and `j, i` are not both negative and large. -/
theorem product_lt_one (h1 : q k k < 1) (hb : b i j ≤ 0) : b i j * b j i < 1 := by
  have r1 := N.row' hij hjk hik
  have r2 := N.row' hij.symm hik hjk
  have m : ∀ l, l ≠ k → q k k * b l k < 1 := fun l hl => by
    rcases le_or_gt (b l k) 0 with c | c
    · linarith [mul_nonneg (N.pos k k).le (neg_nonneg.2 c)]
    · linarith [mul_pos (sub_pos.2 h1) c, N.below l k hl]
  have a1 : -b i j * q k j < q k i := by linarith [m i hik]
  have a2 : -b j i * q k i < q k j := by linarith [m j hjk]
  have p : 0 < q k i * q k j := mul_pos (N.pos k i) (N.pos k j)
  have : (b i j * b j i) * (q k i * q k j) < 1 * (q k i * q k j) := by
    linarith [mul_le_mul_of_nonneg_left a2.le (mul_nonneg (neg_nonneg.2 hb) (N.pos k j).le), mul_lt_mul_of_pos_right a1 (N.pos k j), mul_pos (N.pos k j) (sub_pos.2 a1)]
  exact lt_of_mul_lt_mul_right this p.le

end Nums

/-- The sum of the three piercing numbers. -/
theorem sum_le (H : Cap x q t f) (hN : ¬ Opens x) : ∑ l, q l l / (∑ m, q l m - 1) ≤ 1 := by
  simpa only [Fin.sum_univ_three] using H.sum_le' hN

end MinimalityExtra.Below
