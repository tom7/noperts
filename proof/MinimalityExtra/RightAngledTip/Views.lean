module

public import MinimalityExtra.RightAngledTip.Inequalities
public import MinimalityExtra.RightAngledTip.FarVertex
public import MinimalityExtra.RightAngledTip.Heights

/-!
# A right-angled tip with one nonpositive product: the views

The solid is a `RightTip` with `b i j ≤ 0` and `0 < rise q W i k j`, for an order `i`, `j`, `k` of the edges at the tip. The letters are `(d, x, y) = q i`, `(p, e, z) = q j`, `(r, s, h) = q k`, each in the order `i`, `j`, `k`, and `w = W i / W j`, `t = W k / W j`.

- `first_segment`: a view from one vertex next to the tip to a point between another one and a lower vertex.
- `RightTip.higher`: `x k` is lower than `x j` over the plane of the three lower vertices. `RightTip.shape`: the numbers satisfy `Shape`.
- `RightTip.noStep`, `RightTip.close`: the views from `x j` to a point between `x k` and `x (3 + i)`, and the view close to the direction from `x j` to `x k`.
- `RightTip.facts`: the numbers satisfy `Numbers.Facts`.
- `RightTip.not_both`: the two products of the view from `x k` to `x (3 + j)` are not both positive.
- `RightTip.large`: the case `q i j ≤ q k j`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.NonpositiveProduct

open TipPiercing RightAngledTipBounds
open Below (prod top_values length_pos image_perm triangle_first)

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {W : Fin 3 → ℝ}

/-! ## Numbers: `Shape` -/

namespace Shape

variable {d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂ : ℝ} (S : Shape d x y p e z r s h b₀₁ b₀₂ b₁₀ b₁₂ H₀ H₁ H₂)
include S

/-- The minor of the rows `i` and `k`. -/
private theorem D_pos : 0 < r * y - d * h := by
  linarith [mul_pos (sub_pos.2 S.dr) (S.h0.trans S.hy), mul_pos S.d0 (sub_pos.2 S.hy)]

/-- `H₁ - H₂` and `1 - H₁`, times the determinant and `r - d`. -/
private theorem window {Δ : ℝ} (hΔ : Δ = d * (e * h - z * s) - x * (p * h - z * r) + y * (p * s - e * r)) :
    (H₁ - H₂) * Δ = (r - d) * (e - (1 - z)) - (r - p) * (x + y - 1) - (p - d) * (s + h - 1) ∧
    (r - d) * ((1 - H₁) * Δ) = (r * (x + y - 1) - d * (s + h - 1)) * ((r - d) * ((1 - y) - (1 - z)) + (p - d) * (y - h)) - (r * y - d * h) * ((r - d) * (e - (1 - z)) - (r - p) * (x + y - 1) - (p - d) * (s + h - 1)) := by
  have v1 := S.value₁
  have v2 := S.value₂
  rw [← hΔ] at v1 v2
  constructor
  · linear_combination v1 - v2
  · linear_combination (-(r - d)) * v1 + (r - d) * hΔ

end Shape

/-- The number `l` for `Letters.edge`. -/
private theorem exists_edge {a b c m : ℝ} (mc : m < c) (h : 0 < a - m * b) : ∃ l, m < l ∧ l < c ∧ 0 < a - l * b := by
  rcases le_or_gt b 0 with b0 | b0
  · obtain ⟨l, l1, l2⟩ := exists_between mc
    exact ⟨l, l1, l2, by linarith [mul_nonneg (sub_pos.2 l1).le (neg_nonneg.2 b0)]⟩
  · obtain ⟨l, l1, l2⟩ := exists_between (lt_min mc ((lt_div_iff₀ b0).2 (sub_pos.1 h)))
    exact ⟨l, l1, (lt_min_iff.1 l2).1, sub_pos.2 ((lt_div_iff₀ b0).1 (lt_min_iff.1 l2).2)⟩

/-! ## The views -/

/-- Two linear functions of `l`. The first one is negative at 0 and positive at 1, and the sum of both is not negative at 0 and positive at 1. Then both are positive somewhere. -/
private theorem crossing {p₀ p₁ s₀ s₁ : ℝ} (h0 : p₀ < 0) (h1 : 0 < p₁) (k0 : 0 ≤ s₀) (k1 : 0 < s₁) : ∃ l, 0 ≤ l ∧ l ≤ 1 ∧ 0 < (1 - l) * p₀ + l * p₁ ∧ (1 - l) * p₀ + l * p₁ < (1 - l) * s₀ + l * s₁ := by
  have w : 0 < p₁ - p₀ := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = -p₀ / (p₁ - p₀) := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ div_pos (neg_pos.2 h0) w
  have m1 : m < 1 := by rw [hm, div_lt_one w]; linarith
  have em : m * (p₁ - p₀) = -p₀ := by rw [hm]; field_simp
  obtain ⟨ε, e0, e1⟩ := exists_between (lt_min (sub_pos.2 m1) (div_pos (mul_pos m0 k1) w))
  have e2 := (lt_min_iff.1 e1).1
  have e3 := (lt_div_iff₀ w).1 (lt_min_iff.1 e1).2
  have e4 := mul_pos e0 w
  have v : (1 - (m + ε)) * p₀ + (m + ε) * p₁ = ε * (p₁ - p₀) := by linear_combination em
  refine ⟨m + ε, by linarith, by linarith, by rw [v]; exact e4, ?_⟩
  rw [v]
  linarith [mul_nonneg (by linarith : 0 ≤ 1 - (m + ε)) k0, mul_pos e0 k1]

section Order

variable {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include hij hjk hik

/-- The inner product of two vectors at a right-angled tip. -/
private theorem value {W : Fin 3 → ℝ} (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {u v : ℝ³} {a b c a' b' c' : ℝ}
    (hu : u = a • (![x 0, x 1, x 2] i - x 6) + b • (![x 0, x 1, x 2] j - x 6) + c • (![x 0, x 1, x 2] k - x 6)) (hv : v = a' • (![x 0, x 1, x 2] i - x 6) + b' • (![x 0, x 1, x 2] j - x 6) + c' • (![x 0, x 1, x 2] k - x 6)) :
    ⟪u, v⟫ = W i * a * a' + W j * b * b' + W k * c * c' := by
  have self : ∀ l, ⟪![x 0, x 1, x 2] l - x 6, ![x 0, x 1, x 2] l - x 6⟫ = W l := fun l => by rw [hW, real_inner_self_eq_norm_sq]
  rw [hu, hv, TipPiercing.comb', TipPiercing.comb, TipPiercing.comb, TipPiercing.comb, self, self, self, hperp i j hij, hperp i k hik, hperp j i hij.symm, hperp j k hjk, hperp k i hik.symm, hperp k j hjk.symm]
  ring

/-- **A view on the first segment**, from `x k` to a point between `x j` and `x (3 + i)`. The two products with the normals may be zero. -/
private theorem first_segment (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1)
    (g0 : 0 ≤ l * q i i + (1 - l + l * q i j) * prod x g i j + (l * q i k - 1) * prod x g i k)
    (h0 : 0 ≤ (1 - l) * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ + l - ⟪h, ![x 0, x 1, x 2] k - x 6⟫)
    (d1 : 0 < W i * (l * q i i) * (q j i - 1) + W j * (1 - l + l * q i j) * q j j + W k * (l * q i k - 1) * q j k)
    (d2 : 0 < W i * (l * q i i) * (q i i - q j i) + W j * (1 - l + l * q i j) * (q i j - q j j) + W k * (l * q i k - 1) * (q i k - q j k)) : IsLocallyRupert (Finset.univ.image x) := by
  have S := H.perm hij hjk hik
  have N := H.nums
  have a0 : ![x 3, x 4, x 5] i - x 6 = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + q i k • (![x 0, x 1, x 2] k - x 6) := S.a0
  have a1 : ![x 3, x 4, x 5] j - x 6 = q j i • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6) := S.a1
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - l) • (![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k) + l • (![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k) + (0 : ℝ) • (![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k) := ⟨_, rfl⟩
  have hv' : v = (l * q i i) • (![x 0, x 1, x 2] i - x 6) + (1 - l + l * q i j) • (![x 0, x 1, x 2] j - x 6) + (l * q i k - 1) • (![x 0, x 1, x 2] k - x 6) := by
    rw [hv, ← sub_sub_sub_cancel_right (![x 0, x 1, x 2] j) _ (x 6), ← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) _ (x 6), a0]; module
  have m0 := sub_nonneg.2 l1
  have top : q i i * ⟪h, ![x 0, x 1, x 2] i - x 6⟫ + q i j * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ + q i k * ⟪h, ![x 0, x 1, x 2] k - x 6⟫ = 1 := (top_values hij hjk hik H hh n).1
  have dg : prod x g i i = 1 := N.diag i
  rw [← image_perm hij hjk hik]
  refine triangle_first S (top_perm hh i j k hij hjk hik) (a := 1 - l) (b := l) (c := 0) m0 l0 le_rfl (by ring) hv ?_ ?_ ?_ (.inl rfl) (.inr ?_) ?_ ?_
  · change l * q i k + 0 * q j k < 1
    linarith [mul_le_of_le_one_left (N.pos i k).le l1, B i k hik]
  · change 0 ≤ ⟪g i, v⟫
    rw [hv', TipPiercing.comb]
    change 0 ≤ l * q i i * prod x g i i + (1 - l + l * q i j) * prod x g i j + (l * q i k - 1) * prod x g i k
    rw [dg]; linarith
  · rw [hv', TipPiercing.comb]
    have : l * (q i i * ⟪h, ![x 0, x 1, x 2] i - x 6⟫ + q i j * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ + q i k * ⟪h, ![x 0, x 1, x 2] k - x 6⟫) = l := by rw [top, mul_one]
    linarith
  · change 0 < ⟪![x 0, x 1, x 2] j - x 6, v⟫
    rw [value hij hjk hik hperp hW (a := 0) (b := 1) (c := 0) (by module) hv']
    have p : 0 < 1 - l + l * q i j := by
      rcases l0.lt_or_eq with p | p
      · exact add_pos_of_nonneg_of_pos m0 (mul_pos p (N.pos i j))
      · rw [← p]; norm_num
    linarith [mul_pos (length_pos H hW j) p]
  · change 0 < ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, v⟫
    rw [value hij hjk hik hperp hW (a := q j i - 1) (b := q j j) (c := q j k) (by rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] j) _ (x 6), a1]; module) hv']
    linarith
  · change 0 < ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, v⟫
    rw [value hij hjk hik hperp hW (a := q i i - q j i) (b := q i j - q j j) (c := q i k - q j k) (by rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) _ (x 6), a0, a1]; module) hv']
    linarith

/-- If `x k` is at least as high as `x j` over the base, then the solid is locally Rupert. Why: The view is close to the direction from `x j` to `x k`, or it is between this direction and the direction from `x j` to `x (3 + i)`. -/
theorem RightTip.higher (R : RightTip x q g W) (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (sign : prod x g i j ≤ 0) (up : 0 < rise q W i k j) : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫ := by
  by_contra! hH
  have L := R.letters
  have Wj := L.length j
  have b : 0 < prod x g i k := (H.nums.not_both hij hjk hik (L.below j i hij.symm)).resolve_left sign.not_gt
  have hHj : ⟪h, ![x 0, x 1, x 2] j - x 6⟫ < 1 := (top_values hij.symm hik hjk H hh n).2
  have k1 : W j * q i j ≤ W k * q i k := by
    by_contra! c
    exact Below.close_limit hik hjk.symm hij H hh n R.notRupert R.below R.perp R.lengths (by linarith) hH c
  have k2 := (Below.length_lt hij hjk hik H R.notRupert R.below R.perp R.lengths).1
  have k3 := (Below.length_lt hjk.symm hij.symm hik.symm H R.notRupert R.below R.perp R.lengths).2
  have x1 := L.below i j hij
  have x0 := L.pos i j
  have d0 := L.pos i i
  have up' : 0 < W i * q i i * (q k i - 1) + W k * q i k * q k k + W j * (q i j - 1) * q k j := by unfold rise at up; linarith
  have s1 : 0 < W i * q i i * (q i i - 1) + W k * q i k * q i k + W j * (q i j - 1) * q i j := by
    have c1 : W i * q i i < W j * (q i j + q i k - 1) := by linarith
    have c2 := L.altitude i j hij
    rcases le_or_gt 1 (q i i) with c | c
    · have := L.below i k hik
      have a1 := mul_nonneg (mul_pos (L.length i) d0).le (sub_nonneg.2 c)
      have a2 := mul_le_mul_of_nonneg_right k1 (L.pos i k).le
      have a3 := mul_pos (mul_pos Wj x0) (by linarith [L.excess i j k hij hjk hik] : 0 < q i j + q i k - 1)
      linarith
    · have a1 := mul_lt_mul_of_pos_right c1 (sub_pos.2 c)
      have a2 := mul_le_mul_of_nonneg_right k1 (L.pos i k).le
      have a3 := mul_le_mul_of_nonneg_left (by linarith : 1 - q i i ≤ q i j) (mul_pos Wj (by linarith [L.excess i j k hij hjk hik] : 0 < q i j + q i k - 1)).le
      linarith
  obtain ⟨l, l0, l1, c1, c2⟩ := crossing (sub_neg.2 k3) up' (sub_nonneg.2 k1) s1
  have m0 := sub_nonneg.2 l1
  have q1 : 0 ≤ 1 - l * q i j := by linarith [mul_le_of_le_one_left x0.le l1]
  refine R.notRupert (first_segment hik hjk.symm hij H hh n R.below R.perp R.lengths l0 l1 ?_ ?_ ?_ ?_)
  · have a1 := mul_nonneg l0 d0.le
    have a2 := mul_nonneg (add_nonneg m0 (mul_nonneg l0 (L.pos i k).le)) b.le
    have a3 := mul_nonneg q1 (neg_nonneg.2 sign)
    linarith
  · linarith [mul_nonneg m0 (sub_nonneg.2 hH), mul_nonneg l0 (sub_pos.2 hHj).le]
  · linarith
  · linarith

/-- The numbers satisfy the hypotheses of the lemmas above. -/
theorem RightTip.shape (R : RightTip x q g W) (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (n : ⟪h, x 3 - x 6⟫ = 1) (sign : prod x g i j ≤ 0) (o : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫) :
    Shape (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) (prod x g i j) (prod x g i k) (prod x g j i) (prod x g j k) ⟪h, ![x 0, x 1, x 2] i - x 6⟫ ⟪h, ![x 0, x 1, x 2] j - x 6⟫ ⟪h, ![x 0, x 1, x 2] k - x 6⟫ := by
  have L := R.letters
  have N := H.nums
  have hs := Below.sum_le H.toCap (not_opens R.notRupert)
  have T₀ := top_values hij hjk hik H hh n
  have T₁ := top_values hij.symm hik hjk H hh n
  have T₂ := top_values hik.symm hij hjk.symm H hh n
  have o₀ := N.opposite i
  have o₁ := N.opposite j
  rw [sum_three _ hij hjk hik, N.diag] at o₀ o₁
  have t02 := N.two hik hjk.symm hij hs
  have t12 := N.two hjk hik.symm hij.symm hs
  have p1 := N.pierce' hij hjk hik
  have p2 := N.pierce' hik hjk.symm hij
  have r1 := L.row j i k hij.symm hik hjk
  have r2 := L.row j k i hjk hik.symm hij.symm
  refine ⟨L.pos i i, L.pos j j, L.pos k k, L.pos j k, L.pos k j, L.below i j hij, L.below i k hik, L.below j i hij.symm, L.below j k hjk, L.below k i hik.symm, L.below k j hjk.symm,
    N.diag_lt_one hik.symm hij hjk.symm hs (L.below i k hik) (L.below j k hjk), L.altitude i j hij, L.altitude i k hik, L.altitude j k hjk, L.altitude k i hik.symm, L.altitude k j hjk.symm,
    by linarith [L.excess i j k hij hjk hik], by linarith [L.excess j i k hij.symm hik hjk], by linarith [L.excess k i j hik.symm hij hjk.symm], by linarith, by linarith, by linarith, by linarith,
    ?_, sign, by linarith, L.row i j k hij hjk hik, by linarith [L.row i k j hik hjk.symm hij], by linarith, by linarith, by linarith, L.normal j k hjk, T₀.1, by linarith [T₁.1], by linarith [T₂.1], T₁.2, o⟩
  rw [sum_three _ hij hjk hik] at hs
  simp only [sum_three _ hij hjk hik] at hs
  refine le_of_eq_of_le ?_ hs
  congr 1
  · congr 1
    · congr 1; ring
    · congr 1; ring
  · congr 1; ring

/-- The view close to the direction from `x i` to `x j` gives one of two bounds. Here they are written with the coordinates only: The first one is a bound for the product `b j i`, the second one is a bound for `b k i` by `b k j`. -/
private theorem Letters.branches {b : Fin 3 → Fin 3 → ℝ} (L : Letters q b W) {w : ℝ} (w0 : 0 < w) (hw : W i = w * W j) (D : 0 < q k i * q i k - q i i * q k k) (K : 0 < q i j * q j i - q i i * q j j) :
    q i j * (q i k * (1 - q k j) - q k k * (1 - q i j)) ≤ w * q i i * (q k i * q i k - q i i * q k k) ∨
      q i j * (q i j * (1 - q j k) - (1 - q i k) * q j j) ≤ w * q i i * (q j i * (1 - q i k) - q i i * (1 - q j k)) := by
  by_contra! c
  obtain ⟨c1, c2⟩ := c
  have x0 := L.pos i j
  have Wj := L.length j
  have r1 := L.row j i k hij.symm hik hjk
  have r2 := L.row j k i hjk hik.symm hij.symm
  have r3 := L.row k i j hik.symm hij hjk.symm
  have r4 := L.row k j i hjk.symm hij.symm hik.symm
  have b10 : b j i * (q k i * q i k - q i i * q k k) = q i k * (1 - q k j) - q k k * (1 - q i j) := by linear_combination (-q k k) * r1 + q i k * r2
  have b20 : b k i * (q i j * q j i - q i i * q j j) = q i j * (1 - q j k) - (1 - q i k) * q j j := by linear_combination (-q j j) * r3 + q i j * r4
  have b21 : b k j * (q i j * q j i - q i i * q j j) = q j i * (1 - q i k) - q i i * (1 - q j k) := by linear_combination q j i * r3 - q i i * r4
  have m0 : 0 < w * q i i / q i j := div_pos (mul_pos w0 (L.pos i i)) x0
  have m1 : w * q i i / q i j < b j i := by
    rw [div_lt_iff₀ x0]
    refine lt_of_mul_lt_mul_right (a := q k i * q i k - q i i * q k k) ?_ D.le
    have : b j i * q i j * (q k i * q i k - q i i * q k k) = q i j * (b j i * (q k i * q i k - q i i * q k k)) := by ring
    rw [this, b10]; exact c1
  have m2 : 0 < b k i - w * q i i / q i j * b k j := by
    refine pos_of_mul_pos_left (b := q i j * (q i j * q j i - q i i * q j j)) ?_ (mul_pos x0 K).le
    have : (b k i - w * q i i / q i j * b k j) * (q i j * (q i j * q j i - q i i * q j j)) = q i j * (b k i * (q i j * q j i - q i i * q j j)) - w * q i i * (b k j * (q i j * q j i - q i i * q j j)) := by field_simp
    rw [this, b20, b21]; linarith
  obtain ⟨l, l1, l2, l3⟩ := exists_edge m1 m2
  have l4 := L.edge k i j hik.symm hij hjk.symm l (m0.trans l1) (l2.trans (L.normal j i hij.symm)).le l3 (by
    rw [div_lt_iff₀ x0] at l1
    rw [hw]; linarith [mul_lt_mul_of_pos_right l1 Wj])
  linarith

/-- The views from `x j` to a point between `x k` and `x (3 + i)`. -/
theorem RightTip.noStep (R : RightTip x q g W) {t f : Fin 3 → ℝ³} (H : Solid x q t f g) {m : ℝ³} (hh : IsOuterNormal x {3, 4, 5} m) (n : ⟪m, x 3 - x 6⟫ = 1) (sign : prod x g i j ≤ 0) {w τ : ℝ} (hw : W i = w * W j) (hτ : W k = τ * W j)
    {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : (1 - l) * (⟪m, ![x 0, x 1, x 2] j - x 6⟫ - ⟪m, ![x 0, x 1, x 2] k - x 6⟫) ≤ l * (1 - ⟪m, ![x 0, x 1, x 2] j - x 6⟫))
    (h1 : 0 < (1 - l) * (τ * q k k - q k j) + l * (τ * q i k * q k k - (1 - q i j) * q k j - w * q i i * (1 - q k i))) :
    (1 - l) * (τ * (q i k - q k k) - (q i j - q k j)) - l * (w * q i i * (q k i - q i i) - τ * q i k * (q i k - q k k) + (1 - q i j) * (q i j - q k j)) ≤ 0 := by
  by_contra! h2
  have L := R.letters
  have Wj := L.length j
  have b : 0 < prod x g i k := (H.nums.not_both hij hjk hik (L.below j i hij.symm)).resolve_left sign.not_gt
  refine R.notRupert (first_segment hik hjk.symm hij H hh n R.below R.perp R.lengths l0 l1 ?_ (by linarith) ?_ ?_)
  · have a1 := mul_nonneg l0 (L.pos i i).le
    have a2 := mul_nonneg (add_nonneg (sub_nonneg.2 l1) (mul_nonneg l0 (L.pos i k).le)) b.le
    have a3 := mul_nonneg (by linarith [mul_le_of_le_one_left (L.pos i j).le l1, L.below i j hij] : 0 ≤ 1 - l * q i j) (neg_nonneg.2 sign)
    linarith
  · rw [hw, hτ]; linarith [mul_pos h1 Wj]
  · rw [hw, hτ]; linarith [mul_pos h2 Wj]

/-- The view close to the direction from `x j` to `x k`. -/
theorem RightTip.close (R : RightTip x q g W) {t f : Fin 3 → ℝ³} (H : Solid x q t f g) {m : ℝ³} (hh : IsOuterNormal x {3, 4, 5} m) (sign : prod x g i j ≤ 0) (o : ⟪m, ![x 0, x 1, x 2] k - x 6⟫ < ⟪m, ![x 0, x 1, x 2] j - x 6⟫) {τ : ℝ} (τ0 : 0 < τ) (hτ : W k = τ * W j)
    (c : 0 < ⟪m, ![x 0, x 1, x 2] j - x 6⟫) : q i j * ⟪m, ![x 0, x 1, x 2] k - x 6⟫ ≤ τ * q i k * ⟪m, ![x 0, x 1, x 2] j - x 6⟫ ∨ q k j * ⟪m, ![x 0, x 1, x 2] k - x 6⟫ ≤ τ * q k k * ⟪m, ![x 0, x 1, x 2] j - x 6⟫ := by
  by_contra! k1
  obtain ⟨k1, k2⟩ := k1
  have L := R.letters
  have Wj := L.length j
  have x0 := L.pos i j
  have s0 := L.pos k j
  have b : 0 < prod x g i k := (H.nums.not_both hij hjk hik (L.below j i hij.symm)).resolve_left sign.not_gt
  obtain ⟨u, u1, u2⟩ := exists_between (max_lt (b := τ * q i k / q i j) (c := τ * q k k / q k j) (a := ⟪m, ![x 0, x 1, x 2] k - x 6⟫ / ⟪m, ![x 0, x 1, x 2] j - x 6⟫) (by rw [div_lt_div_iff₀ x0 c]; linarith) (by rw [div_lt_div_iff₀ s0 c]; linarith))
  obtain ⟨u1, u3⟩ := max_lt_iff.1 u1
  have u0 : 0 < u := (div_pos (mul_pos τ0 (L.pos i k)) x0).trans u1
  rw [div_lt_iff₀ x0] at u1
  rw [div_lt_iff₀ s0] at u3
  rw [lt_div_iff₀ c] at u2
  have u4 : u ≤ 1 := by
    by_contra! c'
    linarith [mul_lt_mul_of_pos_right c' c]
  refine Below.close_right hik hjk.symm hij H hh R.notRupert R.below R.perp R.lengths (s := u) u0 u4 (by linarith [mul_nonneg u0.le (neg_nonneg.2 sign)]) ?_ (.inr ⟨?_, by linarith⟩)
  · rw [hτ]; linarith [mul_lt_mul_of_pos_right u3 Wj]
  · rw [hτ]; linarith [mul_lt_mul_of_pos_right u1 Wj]

/-- **From the solid to the numbers.** -/
theorem RightTip.facts (R : RightTip x q g W) (sign : prod x g i j ≤ 0) (up : 0 < rise q W i k j) (sx : q k j < q i j) {w τ : ℝ} (hw : W i = w * W j) (hτ : W k = τ * W j) :
    Numbers.Facts (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) w τ := by
  obtain ⟨t, f, H⟩ := R.solid
  obtain ⟨n, hn⟩ := R.faces {3, 4, 5} (by decide)
  obtain ⟨c, -, hh, e⟩ := Below.scale_top hn
  generalize c • n = m at hh e
  have L := R.letters
  have o := R.higher hij hjk hik H hh e sign up
  have S := R.shape hij hjk hik H hh e sign o
  have b := S.b_pos
  have Wj := L.length j
  have w0 : 0 < w := pos_of_mul_pos_left (hw ▸ L.length i) Wj.le
  have τ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ L.length k) Wj.le
  have down := L.view i k j hik hjk.symm hij (by linarith [mul_pos (L.pos i k) b, L.pos i i, mul_nonneg (sub_pos.2 S.x1).le (neg_nonneg.2 sign)]) up
  have P₁₂ := L.piercing j i k hij.symm hik hjk
  have P₂₁ := L.piercing k i j hik.symm hij hjk.symm
  have P₁₀ := L.piercing j k i hjk hik.symm hij.symm
  have P₀₁ := L.piercing i k j hik hjk.symm hij
  have P₀₂ := L.piercing i j k hij hjk hik
  have P₂₀ := L.piercing k j i hjk.symm hij.symm hik.symm
  unfold drop at down
  unfold rise at up
  rw [hw, hτ] at down up
  rw [hτ] at P₁₂ P₂₁
  rw [hw] at P₁₀ P₀₁
  rw [hw, hτ] at P₀₂ P₂₀
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = q i i * (q j j * q k k - q j k * q k j) - q i j * (q j i * q k k - q j k * q k i) + q i k * (q j i * q k j - q j j * q k i) := ⟨_, rfl⟩
  have Δ0 := S.det_pos
  rw [← hΔ] at Δ0
  obtain ⟨w1, w2⟩ := S.window hΔ
  have v1 := S.value₁
  have v2 := S.value₂
  rw [← hΔ] at v1 v2
  have ρ := sub_pos.2 S.dr
  have D := S.D_pos
  have XY := S.pierce₁
  have K : 0 < q i j * q j i - q i i * q j j := by
    have k1 : 0 < τ * ((q j i + q j k - 1) * (q i j + q i k - 1) - q i i * q j j) := by
      refine pos_of_mul_pos_left (b := W j) ?_ Wj.le
      linarith [mul_pos (mul_pos Wj S.e0) (add_pos S.d0 S.X0)]
    have k2 := pos_of_mul_pos_right k1 τ0.le
    have k3 : (q i j + q i k - 1) * (q j i + q j k - 1) < q i j * q j i := mul_lt_mul'' (by linarith [S.y1]) (by linarith [S.z1]) S.X0.le S.Y0.le
    linarith
  have ε0 : 0 < Numbers.epsR (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) := by unfold Numbers.epsR; linarith [S.slope]
  have hG : (q k i - q i i) * ((1 - ⟪m, ![x 0, x 1, x 2] j - x 6⟫) * Δ) = Numbers.gap (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) := by
    rw [w2]; unfold Numbers.gap Numbers.DB Numbers.U1R Numbers.epsR Numbers.DD; ring
  have hε : (⟪m, ![x 0, x 1, x 2] j - x 6⟫ - ⟪m, ![x 0, x 1, x 2] k - x 6⟫) * Δ = Numbers.epsR (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) := by
    rw [w1]; unfold Numbers.epsR; ring
  have G := mul_pos ρ (mul_pos (sub_pos.2 S.top) Δ0)
  rw [hG] at G
  refine {
    d_pos := S.d0, dp := S.dp, pr := S.pr, r_lt := S.r1, x_pos := L.pos i j, x_lt := S.x1, y_lt := S.y1, z_lt := S.z1, s_pos := S.s0, s_lt := S.s1, h_pos := S.h0, hy := S.hy, w_pos := w0, t_pos := τ0,
    da := by linarith [S.dx], db := by linarith [S.dy], hu := by linarith [S.hr], hv := by linarith [S.hs], eL := by linarith [S.ez], J_lt := by linarith [S.JX], Y_pos := by linarith [S.Y0], Z_pos := by linarith [S.Z0], D_pos := D,
    eps := by linarith [S.slope], sx := sx, P12 := le_of_mul_le_mul_right (by linarith) Wj, P21 := ?_, P10 := le_of_mul_le_mul_right (by linarith) Wj, S1 := lt_of_mul_lt_mul_right (by linarith) Wj.le, S2 := le_of_mul_le_mul_right (by linarith) Wj,
    alt := by linarith [L.altitude j i hij.symm], g1 := G, q4 := L.branches hij hjk hik w0 hw D K, cc := fun l hl l1 h => ?_, close := fun c => ?_,
    P01 := le_of_mul_le_mul_right (by linarith) Wj, P02 := le_of_mul_le_mul_right (by linarith) Wj, P20 := le_of_mul_le_mul_right (by linarith) Wj }
  · refine le_of_mul_le_mul_right ?_ Wj
    linarith
  · have l0 : 0 ≤ l := by
      by_contra! c
      linarith [mul_pos (mul_pos ρ ε0) (by linarith : 0 < 1 - l), mul_pos G (neg_pos.2 c)]
    obtain ⟨h1, h2⟩ := h
    unfold Numbers.SS at h1
    unfold Numbers.PP Numbers.QQ at h2
    rw [← hG, ← hε] at hl
    have := R.noStep hij hjk hik H hh e sign hw hτ l0 l1 (by
      refine le_of_mul_le_mul_right (a := (q k i - q i i) * Δ) ?_ (mul_pos ρ Δ0)
      linarith) (by linarith)
    linarith
  · rw [← v1] at c ⊢
    rw [← v2]
    rcases R.close hij hjk hik H hh sign o τ0 hτ (pos_of_mul_pos_left c Δ0.le) with a | a
    · left; linarith [mul_le_mul_of_nonneg_right a Δ0.le]
    · right; linarith [mul_le_mul_of_nonneg_right a Δ0.le]

/-- **The two products of the view from `x k` to `x (3 + j)`** are not both positive. -/
theorem RightTip.not_both (R : RightTip x q g W) (sign : prod x g i j ≤ 0) (up : 0 < rise q W i k j) {w τ : ℝ} (hw : W i = w * W j) (hτ : W k = τ * W j)
    (h1 : 0 < w * q j i * q i i - q j j * (1 - q i j) - τ * (1 - q j k) * q i k) (h2 : 0 < w * q j i * (q j i - q i i) - q j j * (q i j - q j j) - τ * (1 - q j k) * ((1 - q i k) - (1 - q j k))) : False := by
  obtain ⟨t, f, H⟩ := R.solid
  obtain ⟨n, hn⟩ := R.faces {3, 4, 5} (by decide)
  obtain ⟨c, -, hh, e⟩ := Below.scale_top hn
  generalize c • n = m at hh e
  have L := R.letters
  have S := R.shape hij hjk hik H hh e sign (R.higher hij hjk hik H hh e sign up)
  have Wj := L.length j
  have := L.view j i k hij.symm hik hjk (by linarith [S.guard]) (by unfold rise; rw [hw, hτ]; linarith [mul_pos h1 Wj])
  unfold drop at this
  rw [hw, hτ] at this
  linarith [mul_pos h2 Wj]

/-- **The case `q i j ≤ q k j`.** Suppose that the product of the normal at `x i` with the edge to `x j` is not positive, and that in the view from `x j` to `x (3 + i)` the vertex `x (3 + k)` is higher than `x i`. If `q i j ≤ q k j`, then the solid is locally Rupert. -/
theorem RightTip.large (R : RightTip x q g W) (sign : prod x g i j ≤ 0) (up : 0 < rise q W i k j) (xs : q i j ≤ q k j) : False := by
  obtain ⟨t, f, H⟩ := R.solid
  obtain ⟨n, hn⟩ := R.faces {3, 4, 5} (by decide)
  obtain ⟨c, -, hh, e⟩ := Below.scale_top hn
  generalize c • n = m at hh e
  have L := R.letters
  have o := R.higher hij hjk hik H hh e sign up
  have S := R.shape hij hjk hik H hh e sign o
  have b := S.b_pos
  have Wj := L.length j
  obtain ⟨w, hw⟩ : ∃ w, W i = w * W j := ⟨W i / W j, by field_simp⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, W k = τ * W j := ⟨W k / W j, by field_simp⟩
  have τ0 : 0 < τ := pos_of_mul_pos_left (hτ ▸ L.length k) Wj.le
  have down := L.view i k j hik hjk.symm hij (by linarith [mul_pos (L.pos i k) b, L.pos i i, mul_nonneg (sub_pos.2 S.x1).le (neg_nonneg.2 sign)]) up
  have P₁₂ := L.piercing j i k hij.symm hik hjk
  have P₂₁ := L.piercing k i j hik.symm hij hjk.symm
  have P₀₁ := L.piercing i k j hik hjk.symm hij
  unfold drop at down
  rw [hw, hτ] at down
  rw [hτ] at P₁₂ P₂₁
  rw [hw] at P₀₁
  -- the view close to an edge
  have close : 0 < ⟪m, ![x 0, x 1, x 2] j - x 6⟫ → q i j * ⟪m, ![x 0, x 1, x 2] k - x 6⟫ ≤ τ * q i k * ⟪m, ![x 0, x 1, x 2] j - x 6⟫ := fun c => by
    rcases R.close hij hjk hik H hh sign o τ0 hτ c with a | a
    · exact a
    rcases le_or_gt ⟪m, ![x 0, x 1, x 2] k - x 6⟫ 0 with n | n
    · linarith [mul_nonneg (L.pos i j).le (neg_nonneg.2 n), mul_pos (mul_pos τ0 (L.pos i k)) c]
    · linarith [mul_le_mul_of_nonneg_right xs n.le, mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left S.hy τ0) c]
  obtain ⟨α, F, M⟩ := S.mid (w := w) τ0 (le_of_mul_le_mul_right (by linarith) Wj) (le_of_mul_le_mul_right (by linarith) Wj) xs (le_of_mul_le_mul_right (by linarith) Wj)
  exact R.not_both hij hjk hik sign up hw hτ (S.first τ0 M) (by linarith [S.second τ0 M (le_of_mul_le_mul_right (by linarith) Wj) xs close])

end Order

end MinimalityExtra.NonpositiveProduct
