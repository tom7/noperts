module

public import MinimalityExtra.AllAltitudes
public import MinimalityExtra.ParallelTrianglesProducts

/-!
# Vertices over the feet of the altitudes

The solid has the type of the Septopert with all ten faces, right angles at the tip `x 6`, and coordinates `q i l < 1` for `i ≠ l`.

- `level_first`: a view next to the edge from `x 2` to `x 1`, for which the level of `x 0` separates the tip from the other corners of the outline. `level` is the same for all orders, without the last inequality.
- `twoSignsAndOneProductForCoordinatesBelowOne`: `TwoSignsForCoordinatesBelowOne` with `≤` in the first inequality.
- `products_eq`, `vertexOverTheFootOfAnAltitudeForCoordinatesBelowOne`: the case where the sum of the piercing numbers is 1.
- `corner_lt`, `isRupert_of_corner`, `oppositeRightAngledCornersAreRupertOrSymmetric`: The inner products of the edges to `x (3 + i)` and `x l` are equal for all `i ≠ l`.
- `side_value`, `top_value`, `compare`, `verticesOverTheFeetOfTheAltitudesOfNopert`: The products with the normals are computed, if `x 3`, `x 4`, `x 5` are over the feet of the altitudes.
- `exampleCorners`, `exampleFeet`: two solids for which the older statement does not apply.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.AltitudeFeet

open TipPiercing RightAngledTipBounds Below

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The view next to an edge of the triangle -/

/-- **The level line at `x 0`**, for the order `0`, `1`, `2`. The view is `(x 1 - x 6) - e (x 0 - x 6) - (1 + r e) (x 2 - x 6)` with a small `e > 0`. -/
theorem level_first (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (h01 : ⟪x 0 - x 6, x 1 - x 6⟫ = 0) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ = 0) (h12 : ⟪x 1 - x 6, x 2 - x 6⟫ = 0)
    {W₀ W₁ W₂ : ℝ} (hW0 : ⟪x 0 - x 6, x 0 - x 6⟫ = W₀) (hW1 : ⟪x 1 - x 6, x 1 - x 6⟫ = W₁) (hW2 : ⟪x 2 - x 6, x 2 - x 6⟫ = W₂) (w0 : 0 < W₀) (w2 : 0 < W₂)
    (b : ⟪g 0, x 2 - x 6⟫ < ⟪g 0, x 1 - x 6⟫) (hH : ⟪h, x 2 - x 6⟫ < ⟪h, x 1 - x 6⟫) (y : q 1 0 < 1) (k1 : W₁ * q 1 1 < W₂ * q 1 2) (E : W₁ * q 0 1 ≤ W₂ * q 0 2)
    (X : W₀ * q 0 0 * (1 - q 0 0) < W₂ * q 0 2 * (q 0 1 + q 0 2 - 1)) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨q00, q01, q02⟩, ⟨-, q11, -⟩, -⟩ := H.pos
  obtain ⟨⟨e1, e2, -⟩, ⟨d0, -, -⟩, ⟨-, e3, -⟩, -⟩ := H.next
  have p := mul_pos w2 q02
  obtain ⟨r, r1, r2⟩ : ∃ r, W₀ * (1 - q 0 0) / (W₂ * q 0 2) < r ∧ r < (q 0 1 + q 0 2 - 1) / q 0 0 := exists_between (by rw [div_lt_div_iff₀ p q00]; linarith)
  rw [div_lt_iff₀ p] at r1
  rw [lt_div_iff₀ q00] at r2
  have r3 : 0 < -r - ⟪f 0, x 0 - x 6⟫ := by
    refine pos_of_mul_pos_right (a := q 0 0) ?_ q00.le
    linarith
  have below : ⟪g 2, x 1 - x 6⟫ < 1 := (less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq H.ng2
  have a0 : ∀ u, ⟪x 3 - x 6, u⟫ = q 0 0 * ⟪x 0 - x 6, u⟫ + q 0 1 * ⟪x 1 - x 6, u⟫ + q 0 2 * ⟪x 2 - x 6, u⟫ := fun u => by rw [H.a0, comb']
  have a1 : ∀ u, ⟪x 4 - x 6, u⟫ = q 1 0 * ⟪x 0 - x 6, u⟫ + q 1 1 * ⟪x 1 - x 6, u⟫ + q 1 2 * ⟪x 2 - x 6, u⟫ := fun u => by rw [H.a1, comb']
  have F0 := soon (A := 0) (.inr ⟨rfl, r3⟩)
  have F1 := soon (A := 1 - ⟪f 1, x 1 - x 6⟫) (B := 1 + r) (.inl (sub_pos.2 e3))
  have G0 := soon (B := -1 - r * ⟪g 0, x 2 - x 6⟫) (.inl (sub_pos.2 b))
  have G2 := soon (B := ⟪g 2, x 0 - x 6⟫ + r) (.inl (sub_pos.2 below))
  have T := soon (B := -⟪h, x 0 - x 6⟫ - r * ⟪h, x 2 - x 6⟫) (.inl (sub_pos.2 hH))
  have P1 := soon (B := r * q 1 2 * W₂ + q 1 0 * W₀ - W₀) (.inl (sub_pos.2 k1))
  have P2 := soon (B := r * W₂ - W₀) (.inl w2)
  have P3 := soon (A := W₂ * q 0 2 - W₁ * q 0 1) (B := r * (W₂ * q 0 2) + q 0 0 * W₀ - W₀) ((sub_nonneg.2 E).lt_or_eq.imp id fun e => ⟨e.symm, by linarith⟩)
  have C := soon (A := 1) (B := r) (.inl one_pos)
  have Y := soon (B := -q 1 1) (.inl (sub_pos.2 y))
  obtain ⟨e, ⟨⟨⟨b1, b2⟩, b3, b4⟩, ⟨b5, b6⟩, b7, b8⟩, ⟨b9, b10⟩, b11⟩ := ((((F0.and F1).and (G0.and G2)).and ((T.and P1).and (P2.and P3))).and ((C.and Y).and self_mem_nhdsWithin)).exists
  have b11 : 0 < e := b11
  obtain ⟨z, hz⟩ : ∃ z, z = (-e) • (x 0 - x 6) + (1 : ℝ) • (x 1 - x 6) + (-(1 + e * r)) • (x 2 - x 6) := ⟨_, rfl⟩
  have v0 : ⟪x 0 - x 6, z⟫ = -e * W₀ := by rw [hz, TipPiercing.comb, hW0, h01, h02]; ring
  have v1 : ⟪x 1 - x 6, z⟫ = W₁ := by rw [hz, TipPiercing.comb, hW1, real_inner_comm, h01, h12]; ring
  have v2 : ⟪x 2 - x 6, z⟫ = -(1 + e * r) * W₂ := by rw [hz, TipPiercing.comb, hW2, real_inner_comm (x 0 - x 6), h02, real_inner_comm (x 1 - x 6), h12]; ring
  refine open_view H hh hz (neg_neg_of_pos b11) one_pos (neg_neg_of_pos b9) ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_⟩)
  · rw [hz, TipPiercing.comb, H.nf0, e1]; linarith
  · rw [hz, TipPiercing.comb, H.nf1, e2]; linarith
  · rw [hz, TipPiercing.comb, H.ng0]; linarith
  · rw [v0]; linarith [mul_pos b11 w0]
  · rw [a1, v0, v1, v2]; linarith
  · rw [v0, v2]; linarith
  · rw [hz, TipPiercing.comb, H.ng2]; linarith
  · rw [hz, TipPiercing.comb]; linarith
  · rw [a0, v0, v1, v2]; linarith
  · linarith

/-- **Two signs and the first inequality with `≤`.** -/
theorem level (H : Solid x q t f g) (hF : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) (hq : Coordinates x q)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (b : prod x g i k < prod x g i j) (hH : ⟪h, ![x 0, x 1, x 2] k - x 6⟫ < ⟪h, ![x 0, x 1, x 2] j - x 6⟫) (E : W j * q i j ≤ W k * q i k) : False := by
  have N := H.nums
  have hN' := not_opens hN
  have hs := sum_le H.toCap hN'
  have wi := length_pos H hW i
  have wk := length_pos H hW k
  have k1 := (length_lt hjk hik.symm hij.symm H hN B hperp hW).2
  have alt := altitudesForCoordinatesBelowOne x q hF hq B hperp hN i k hik
  have a := (lengths_general H B hN' (fun _ => rfl) hperp hW hij hjk hik).1
  have d := N.diag_lt_one hij hjk hik hs (B j i hij.symm) (B k i hik.symm)
  have R0 := N.height' hij hjk hik
  have cj := div_pos (N.pos j j) (N.height j)
  have X : W i * q i i * (1 - q i i) < W k * q i k * (q i j + q i k - 1) := by
    have a1 : W i * q i i < W k * (q i j + q i k - 1) := by
      have e := div_mul_cancel₀ (q i i) R0.ne'
      rw [sum_three (q i) hij hjk hik] at a
      have a2 := mul_le_mul_of_nonneg_right a R0.le
      have a3 := mul_pos (mul_pos wk cj) R0
      have e1 := congrArg (W i * ·) e
      have e2 := congrArg (W k * ·) e
      linarith
    have a4 := mul_lt_mul_of_pos_right a1 (sub_pos.2 d)
    have a5 := mul_nonneg (mul_pos wk (by linarith [N.one hij hjk hik hs] : 0 < q i j + q i k - 1)).le (by linarith : 0 ≤ q i k - (1 - q i i))
    linarith
  refine hN ?_
  rw [← image_perm hij hjk hik]
  exact level_first (H.perm hij hjk hik) (top_perm hh i j k hij hjk hik) (hperp i j hij) (hperp i k hik) (hperp j k hjk) (W₀ := W i) (W₁ := W j) (W₂ := W k) ((real_inner_self_eq_norm_sq _).trans (hW i).symm)
    ((real_inner_self_eq_norm_sq _).trans (hW j).symm) ((real_inner_self_eq_norm_sq _).trans (hW k).symm) wi wk b hH (B j i hij.symm) k1 E X

theorem _root_.MinimalityExtra.twoSignsAndOneProductForCoordinatesBelowOne : TwoSignsAndOneProductForCoordinatesBelowOne := by
  intro x q W hF hq B hperp hW i j k hij hjk hik m n hm hn sm sn C
  rcases C with C | C
  · by_contra hN
    obtain ⟨p, t, f, g, H, e⟩ := exists_solid_with (nine hF) hq i hm
    have d : ∀ y : ℝ³, ⟪y, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ = ⟪y, ![x 0, x 1, x 2] j - x 6⟫ - ⟪y, ![x 0, x 1, x 2] k - x 6⟫ := fun y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    rw [d] at sm sn
    refine level H hF hq hN B hperp hW hn hij hjk hik ?_ (sub_pos.1 sn) C
    rw [prod, prod, e, real_inner_smul_left, real_inner_smul_left]; exact mul_lt_mul_of_pos_left (sub_pos.1 sm) (inv_pos.2 p)
  · exact twoSignsForCoordinatesBelowOne x q W hF hq B hperp hW i j k hij hjk hik m n hm hn sm sn (.inr C)

/-! ## The sum of the piercing numbers is one -/

/-- If the sum of the piercing numbers is one, then the products `W l * c l` are equal. -/
theorem products_eq (H : Solid x q t f g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W c : Fin 3 → ℝ} (hc : ∀ i, c i = q i i / (∑ j, q i j - 1))
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (one : ∑ l, c l = 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : W j * c j = W k * c k := by
  have a := (lengths_general H B (not_opens hN) hc hperp hW hij.symm hik hjk).1
  have b := (lengths_general H B (not_opens hN) hc hperp hW hik.symm hij hjk.symm).1
  rw [sum_three c hij hjk hik] at one
  rw [show 1 - c j - c i = c k by linarith] at a
  rw [show 1 - c k - c i = c j by linarith] at b
  exact a.antisymm b

theorem foot_product {Wj Wk cj ck a b : ℝ} (e : Wj * cj = Wk * ck) (w : 0 < Wj) (j0 : 0 < cj) (k0 : 0 < ck) (h : a * ck ≤ b * cj) : Wj * a ≤ Wk * b := by
  refine le_of_mul_le_mul_right (a := cj * ck) ?_ (mul_pos j0 k0)
  have := mul_le_mul_of_nonneg_left h (mul_pos w j0).le
  linarith [congrArg (b * cj * ·) e]

theorem _root_.MinimalityExtra.vertexOverTheFootOfAnAltitudeForCoordinatesBelowOne : VertexOverTheFootOfAnAltitudeForCoordinatesBelowOne := by
  intro x q R c hF hq hR hc B hperp one i j k hij hjk hik m n hm hn sm sn C
  by_contra hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have hc' : ∀ i, c i = q i i / (∑ j, q i j - 1) := fun i => by rw [hc, hR]
  have c0 : ∀ l, 0 < c l := fun l => by rw [hc']; exact div_pos (H.nums.pos l l) (H.nums.height l)
  exact hN (twoSignsAndOneProductForCoordinatesBelowOne x q (fun l => ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) hF hq B hperp (fun _ => rfl) i j k hij hjk hik m n hm hn sm sn
    (.inl (foot_product (products_eq H hN B hc' hperp (fun _ => rfl) one hij hjk hik) (length_pos H (fun _ => rfl) j) (c0 j) (c0 k) C)))

/-! ## Two opposite right-angled corners -/

theorem ratio_lt {a b s r : ℝ} (e : s * a = r * b) (a0 : 0 < a) (s0 : 0 < s) (h : s < r) : b < a := by
  by_contra! c
  linarith [mul_lt_mul_of_pos_right h (a0.trans_le c), mul_le_mul_of_nonneg_left c s0.le]

/-- For `t j < t k`, both signs are right for the order `i`, `j`, `k`. -/
theorem corner_lt (H : Solid x q t f g) (hF : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) (hq : Coordinates x q)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (B : ∀ i l, i ≠ l → q i l < 1) {W : Fin 3 → ℝ} {D : ℝ}
    (hperp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - x 6‖ ^ 2) (hD : ∀ i l, i ≠ l → q i l * W l = D)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (c : q k j - q j j < q j k - q k k) : False := by
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨r, -, hh, e⟩ := scale_top hn
  generalize r • n = h at hh e
  have N := H.nums
  have eq : ∀ {i j k : Fin 3}, i ≠ k → j ≠ k → q i k = q j k := fun {i j k} h1 h2 => mul_right_cancel₀ (length_pos H hW k).ne' ((hD i k h1).trans (hD j k h2).symm)
  have e1 := eq hij hjk.symm
  have e2 := eq hik hjk
  have e3 := eq hij.symm hik.symm
  have pj : 0 < q k j - q j j := by
    refine pos_of_mul_pos_right (a := W j) ?_ (length_pos H hW j).le
    linarith [hD j k hjk, hD k j hjk.symm, (length_lt hjk hik.symm hij.symm H hN B hperp hW).2]
  have pi : 0 < q j i - q i i := by
    refine pos_of_mul_pos_right (a := W i) ?_ (length_pos H hW i).le
    linarith [hD i j hij, hD j i hij.symm, (length_lt hij hjk hik H hN B hperp hW).2]
  -- the normal at `x i`
  have r1 := N.row hij hjk hik
  have r2 := N.row' hij hjk hik
  have s1 : (q k j - q j j) * prod x g i j = (q j k - q k k) * prod x g i k := by linarith
  have b0 : 0 < prod x g i j := by
    by_contra! h
    have h' := (N.not_both hij hjk hik (B j i hij.symm)).resolve_left h.not_gt
    linarith [mul_pos (pj.trans c) h', mul_nonneg pj.le (neg_nonneg.2 h)]
  -- the normal of the last face
  have k0 := (top_values hij hjk hik H hh e).1
  have k1 := (top_values hij.symm hik hjk H hh e).1
  have k2 := (top_values hik.symm hij hjk.symm H hh e).1
  have s2 : (q k j - q j j) * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ = (q j k - q k k) * ⟪h, ![x 0, x 1, x 2] k - x 6⟫ := by rw [e3] at k1; linarith
  have s3 : (q k j - q j j) * ⟪h, ![x 0, x 1, x 2] j - x 6⟫ = (q j i - q i i) * ⟪h, ![x 0, x 1, x 2] i - x 6⟫ := by rw [e1, e2] at k0; linarith
  have h0 : 0 < ⟪h, ![x 0, x 1, x 2] j - x 6⟫ := by
    by_contra! u
    have u' := mul_nonneg pj.le (neg_nonneg.2 u)
    have a1 := nonneg_of_mul_nonneg_right (b := -⟪h, ![x 0, x 1, x 2] k - x 6⟫) (by linarith) (pj.trans c)
    have a2 := nonneg_of_mul_nonneg_right (b := -⟪h, ![x 0, x 1, x 2] i - x 6⟫) (by linarith) pi
    linarith [mul_nonneg (N.pos i i).le a2, mul_nonneg (N.pos i j).le (neg_nonneg.2 u), mul_nonneg (N.pos i k).le a1]
  exact level H hF hq hN B hperp hW hh hij hjk hik (ratio_lt s1 b0 pj c) (ratio_lt s2 h0 pj c) (by linarith [hD i j hij, hD i k hik])

/-- The solid with the tip `0` and two parallel triangles, moved to the tip `x 6`. -/
theorem isRupert_of_corner {h₀ h₁ h₂ m : ℝ} (a0 : x 3 - x 6 = (h₀ - m) • (x 0 - x 6) + h₁ • (x 1 - x 6) + h₂ • (x 2 - x 6)) (a1 : x 4 - x 6 = h₀ • (x 0 - x 6) + (h₁ - m) • (x 1 - x 6) + h₂ • (x 2 - x 6))
    (a2 : x 5 - x 6 = h₀ • (x 0 - x 6) + h₁ • (x 1 - x 6) + (h₂ - m) • (x 2 - x 6)) (h : IsRupert (ParallelTriangles.solid (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) h₀ h₁ h₂ m)) : IsRupert (Finset.univ.image x) := by
  have k := Noperts.isRupert_image_add (x 6) _ h
  rw [ParallelTriangles.solid, ← a0, ← a1, ← a2] at k
  simp only [Finset.image_insert, Finset.image_singleton, add_sub_cancel, add_zero] at k
  convert k using 1
  ext y
  constructor
  · intro hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    fin_cases l <;> simp
  · intro hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_image_of_mem x (Finset.mem_univ _)

theorem _root_.MinimalityExtra.oppositeRightAngledCornersAreRupertOrSymmetric : OppositeRightAngledCornersAreRupertOrSymmetric := by
  intro x q W D hF hq B hperp hW hD
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  have key : ¬ IsLocallyRupert (Finset.univ.image x) → ∀ i j, i ≠ j → q j i - q i i = q i j - q j j := fun hN i j hij => by
    obtain ⟨k, hjk, hik⟩ : ∃ k, j ≠ k ∧ i ≠ k := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, j ≠ k ∧ i ≠ k) i j hij
    rcases lt_trichotomy (q j i - q i i) (q i j - q j j) with c | c | c
    · exact (corner_lt H hF hq hN B hperp hW hD hik.symm hij hjk.symm c).elim
    · exact c
    · exact (corner_lt H hF hq hN B hperp hW hD hjk.symm hij.symm hik.symm c).elim
  refine ⟨fun ⟨i, j, hij, h⟩ => by_contra fun hN => h (key hN i j hij), fun hN => ?_⟩
  have hL : ¬ IsLocallyRupert (Finset.univ.image x) := fun h => hN h.isRupert
  have N := H.nums
  have eq : ∀ {i j k : Fin 3}, i ≠ k → j ≠ k → q i k = q j k := fun {i j k} h1 h2 => mul_right_cancel₀ (length_pos H hW k).ne' ((hD i k h1).trans (hD j k h2).symm)
  have m1 := key hL 0 1 (by decide)
  have m2 := key hL 0 2 (by decide)
  have c0 : q 1 0 = q 2 0 := eq (by decide) (by decide)
  have c1 : q 0 1 = q 2 1 := eq (by decide) (by decide)
  have c2 : q 0 2 = q 1 2 := eq (by decide) (by decide)
  have R := N.height' (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have m0 : 0 < q 1 0 - q 0 0 := by
    refine pos_of_mul_pos_right (a := W 0) ?_ (length_pos H hW 0).le
    linarith [hD 0 1 (by decide), hD 1 0 (by decide), (length_lt (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) H hL B hperp hW).2]
  have T := isRupert_of_corner (x := x) (h₀ := q 1 0) (h₁ := q 0 1) (h₂ := q 0 2) (m := q 1 0 - q 0 0) (by rw [H.a0, sub_sub_cancel]) (by rw [H.a1, m1, sub_sub_cancel, c2]) (by rw [H.a2, c0, m2, sub_sub_cancel, c1])
  obtain ⟨⟨h1, h2⟩, ⟨w1, w2⟩, -⟩ := ParallelTriangles.symmetric_of_not_isRupert H.det_ne m0 (h₀ := q 1 0) (h₁ := q 0 1) (h₂ := q 0 2) (by linarith [N.pos 0 0]) (by linarith [N.pos 1 1]) (by linarith [N.pos 2 2])
    (B 1 0 (by decide)) (B 0 1 (by decide)) (B 0 2 (by decide)) (by linarith) (fun h => hN (T h))
  have W0 : W 0 = ‖x 0 - x 6‖ ^ 2 := hW 0
  have W1 : W 1 = ‖x 1 - x 6‖ ^ 2 := hW 1
  have W2 : W 2 = ‖x 2 - x 6‖ ^ 2 := hW 2
  exact ⟨⟨by rw [W0, W1, w1], by rw [W1, W2, w2]⟩, by linarith, by linarith⟩

/-! ## Three vertices over the feet -/

/-- The product of the normal at `x i` with the edge to `x j`. The numbers `u`, `v` are the products with the edges to `x j`, `x k`, and `a`, `b` are the coordinates of `x (3 + j)`, `x (3 + k)` without the factor `c`. -/
theorem side_value {ci cj ck a b Rj Rk sj sk u v : ℝ} (one : ci + cj + ck = 1) (hj : sj = Rj * (1 - cj)) (hk : sk = Rk * (1 - ck)) (aj : sj = a * (1 - cj) - 1) (ak : sk = b * (1 - ck) - 1)
    (r1 : a * ci + Rj * cj * u + a * ck * v = 1) (r2 : b * ci + b * cj * u + Rk * ck * v = 1) : (1 - u) * cj * (1 + sj + sk) = sk ∧ (1 - v) * ck * (1 + sj + sk) = sj := by
  have n1 : cj * u = (1 + sj) * (ci + cj * u + ck * v) - (1 - cj) := by linear_combination -(1 - cj) * r1 - (ci + ck * v) * aj - cj * u * hj
  have n2 : ck * v = (1 + sk) * (ci + cj * u + ck * v) - (1 - ck) := by linear_combination -(1 - ck) * r2 - (ci + cj * u) * ak - ck * v * hk
  obtain ⟨z, hz⟩ : ∃ z, z = ci + cj * u + ck * v := ⟨_, rfl⟩
  rw [← hz] at n1 n2
  have hσ : z * (1 + sj + sk) = 1 := by linarith
  exact ⟨by linear_combination -(1 + sj + sk) * n1 - (1 + sj) * hσ, by linear_combination -(1 + sj + sk) * n2 - (1 + sk) * hσ⟩

/-- The products of the normal of `x 3`, `x 4`, `x 5` with the edges at the tip. -/
theorem top_value {ci cj ck a b d Ri Rj Rk si sj sk u v w : ℝ} (one : ci + cj + ck = 1) (hi : si = Ri * (1 - ci)) (hj : sj = Rj * (1 - cj)) (hk : sk = Rk * (1 - ck)) (ai : si = a * (1 - ci) - 1) (aj : sj = b * (1 - cj) - 1) (ak : sk = d * (1 - ck) - 1)
    (r0 : Ri * ci * u + a * cj * v + a * ck * w = 1) (r1 : b * ci * u + Rj * cj * v + b * ck * w = 1) (r2 : d * ci * u + d * cj * v + Rk * ck * w = 1) :
    (1 - v) * cj * (2 + si + sj + sk) = si + sk - sj ∧ (1 - w) * ck * (2 + si + sj + sk) = si + sj - sk := by
  have n0 : ci * u = (1 + si) * (ci * u + cj * v + ck * w) - (1 - ci) := by linear_combination -(1 - ci) * r0 - (cj * v + ck * w) * ai - ci * u * hi
  have n1 : cj * v = (1 + sj) * (ci * u + cj * v + ck * w) - (1 - cj) := by linear_combination -(1 - cj) * r1 - (ci * u + ck * w) * aj - cj * v * hj
  have n2 : ck * w = (1 + sk) * (ci * u + cj * v + ck * w) - (1 - ck) := by linear_combination -(1 - ck) * r2 - (ci * u + cj * v) * ak - ck * w * hk
  obtain ⟨z, hz⟩ : ∃ z, z = ci * u + cj * v + ck * w := ⟨_, rfl⟩
  rw [← hz] at n0 n1 n2
  have hσ : z * (2 + si + sj + sk) = 2 := by linarith
  exact ⟨by linear_combination -(2 + si + sj + sk) * n1 - (1 + sj) * hσ, by linear_combination -(2 + si + sj + sk) * n2 - (1 + sk) * hσ⟩

/-- Two numbers below one are compared by their distances from one. -/
theorem compare {u v a b c d T : ℝ} (h1 : (1 - u) * c * T = a) (h2 : (1 - v) * d * T = b) (c0 : 0 < c) (d0 : 0 < d) (T0 : 0 < T) (h : a * d < b * c) : v < u := by
  by_contra! k
  have := mul_le_mul_of_nonneg_right (sub_le_sub_left k 1) (mul_pos (mul_pos c0 d0) T0).le
  linarith [congrArg (· * d) h1, congrArg (· * c) h2]

theorem _root_.MinimalityExtra.verticesOverTheFeetOfTheAltitudesOfNopert : VerticesOverTheFeetOfTheAltitudesOfNopert := by
  intro x q R c s hF hq hR hc B hperp one feet hs hN
  obtain ⟨t, f, g, H⟩ := exists_solid (nine hF) hq
  obtain ⟨n, hn⟩ := hF {3, 4, 5} (by decide)
  obtain ⟨r, -, hh, e⟩ := scale_top hn
  generalize r • n = h at hh e
  have N := H.nums
  have R0 : ∀ l, 0 < R l := fun l => by rw [hR]; exact N.height l
  have c0 : ∀ l, 0 < c l := fun l => by rw [hc]; exact div_pos (N.pos l l) (R0 l)
  have diag : ∀ l, q l l = R l * c l := fun l => by rw [hc, mul_div_cancel₀ _ (R0 l).ne']
  have sum : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → c i + c j + c k = 1 := fun hij hjk hik => by rw [← sum_three c hij hjk hik]; exact one
  have hs' : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → s i = q i j + q i k - 1 := fun {i j k} hij hjk hik => by
    have := hR i
    rw [sum_three (q i) hij hjk hik] at this
    linarith [hs i, diag i]
  have s0 : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → 0 < s i := fun hij hjk hik => by
    rw [hs' hij hjk hik]; linarith [N.one hij hjk hik (sum_le H.toCap (not_opens hN))]
  have row : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → ∃ a, q i j = a * c j ∧ q i k = a * c k ∧ s i = a * (1 - c i) - 1 := fun {i j k} hij hjk hik => by
    have e1 : q i j = q i j / c j * c j := (div_mul_cancel₀ _ (c0 j).ne').symm
    have e2 : q i k = q i j / c j * c k := by rw [div_mul_eq_mul_div, feet i j k hij hjk hik, mul_div_cancel_right₀ _ (c0 j).ne']
    exact ⟨_, e1, e2, by linear_combination hs' hij hjk hik + e1 + e2 + q i j / c j * sum hij hjk hik⟩
  have A : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → s k * c k < s j * c j → c j * (s i + s j - s k) ≤ c k * (s i + s k - s j) := by
    intro i j k hij hjk hik h1
    by_contra! h2
    obtain ⟨a, a1, a2, a3⟩ := row hij hjk hik
    obtain ⟨b, b1, b2, b3⟩ := row hij.symm hik hjk
    obtain ⟨d, d1, d2, d3⟩ := row hik.symm hij hjk.symm
    have S := sum hij hjk hik
    have r1 := N.row hij hjk hik
    have r2 := N.row' hij hjk hik
    have k0 := (top_values hij hjk hik H hh e).1
    have k1 := (top_values hij.symm hik hjk H hh e).1
    have k2 := (top_values hik.symm hij hjk.symm H hh e).1
    rw [diag, b1, b2] at r1 k1
    rw [diag, d1, d2] at r2 k2
    rw [diag, a1, a2] at k0
    obtain ⟨v1, v2⟩ := side_value S (hs j) (hs k) b3 d3 r1 r2
    obtain ⟨w1, w2⟩ := top_value S (hs i) (hs j) (hs k) a3 b3 d3 k0 (by linarith) (by linarith)
    have pi := s0 hij hjk hik
    have pj := s0 hij.symm hik hjk
    have pk := s0 hik.symm hij hjk.symm
    have o1 := compare v1 v2 (c0 j) (c0 k) (by linarith) h1
    have o2 := compare w1 w2 (c0 j) (c0 k) (by linarith) (by linarith)
    have d : ∀ y : ℝ³, ⟪y, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ = ⟪y, ![x 0, x 1, x 2] j - x 6⟫ - ⟪y, ![x 0, x 1, x 2] k - x 6⟫ := fun y => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
    exact hN (vertexOverTheFootOfAnAltitudeForCoordinatesBelowOne x q R c hF hq hR hc B hperp one i j k hij hjk hik _ _ (side_normal H i) hh (by rw [d]; exact sub_pos.2 o1) (by rw [d]; exact sub_pos.2 o2) (feet i j k hij hjk hik).le)
  have third : ∀ j k : Fin 3, j ≠ k → ∃ i, i ≠ j ∧ i ≠ k := by decide
  have S : ∀ j k, c k ≤ c j → s k ≤ s j → c k = c j ∧ s k = s j := by
    intro j k h1 h2
    by_cases hjk : j = k
    · subst hjk; exact ⟨rfl, rfl⟩
    obtain ⟨i, hij, hik⟩ := third j k hjk
    have pi := s0 hij hjk hik
    have pj := s0 hij.symm hik hjk
    by_contra K
    have a1 := mul_nonneg pj.le (sub_nonneg.2 h1)
    have a2 := mul_nonneg (c0 k).le (sub_nonneg.2 h2)
    have a3 := mul_nonneg pi.le (sub_nonneg.2 h1)
    have a4 := mul_nonneg (c0 j).le (sub_nonneg.2 h2)
    rcases h1.lt_or_eq with l | l
    · have b1 := mul_pos pj (sub_pos.2 l)
      have b3 := mul_pos pi (sub_pos.2 l)
      linarith [A i j k hij hjk hik (by linarith)]
    · have b2 := mul_pos (c0 k) (sub_pos.2 (h2.lt_of_ne fun h => K ⟨l, h⟩))
      have b4 := mul_pos (c0 j) (sub_pos.2 (h2.lt_of_ne fun h => K ⟨l, h⟩))
      linarith [A i j k hij hjk hik (by linarith)]
  refine ⟨A, S, fun ⟨D, hD⟩ => ?_⟩
  have sD : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → s i = D * (1 - c i) - 1 := fun {i j k} hij hjk hik => by
    linear_combination hs' hij hjk hik + hD i j hij + hD i k hik + D * sum hij hjk hik
  have ge : ∀ j k, j ≠ k → c k ≤ c j := by
    intro j k hjk
    by_contra! l
    obtain ⟨i, hij, hik⟩ := third j k hjk
    have e1 := sD hij hjk hik
    have e2 := sD hij.symm hik hjk
    have e3 := sD hik.symm hij hjk.symm
    have o := sum hij hjk hik
    have b := B j i hij.symm
    rw [hD j i hij.symm] at b
    have l' := sub_pos.2 l
    have a1 := A i j k hij hjk hik (by
      have p := mul_pos l' (sub_pos.2 b)
      have : s j * c j - s k * c k = (c k - c j) * (1 - D * c i) := by rw [e2, e3]; linear_combination D * (c k - c j) * o
      linarith)
    have : c j * (s i + s j - s k) - c k * (s i + s k - s j) = c k - c j := by rw [e1, e2, e3]; linear_combination D * (c k - c j) * o
    linarith
  have c01 : c 0 = c 1 := (ge 1 0 (by decide)).antisymm (ge 0 1 (by decide))
  have c12 : c 1 = c 2 := (ge 2 1 (by decide)).antisymm (ge 1 2 (by decide))
  have one' := sum (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have x0 := (hs 0).symm.trans (sD (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
  have x1 := (hs 1).symm.trans (sD (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide))
  have x2 := (hs 2).symm.trans (sD (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide))
  rw [show c 0 = 1 / 3 by linarith] at x0
  rw [show c 1 = 1 / 3 by linarith] at x1
  rw [show c 2 = 1 / 3 by linarith] at x2
  exact ⟨⟨c01, c12⟩, by linarith, by linarith⟩

/-! ## Examples -/

/-- The tip is `0`, and `Q = (75, 75, 75)`. The vertices `x 3`, `x 4`, `x 5` have the distances 50, 51, 52 from `Q`. The conditions of `TwoSignsForCoordinatesBelowOne` fail for all six orders. -/
noncomputable def exampleCorners : Fin 7 → ℝ³ := ![!₂[100, 0, 0], !₂[0, 100, 0], !₂[0, 0, 100], !₂[25, 75, 75], !₂[75, 24, 75], !₂[75, 75, 23], !₂[0, 0, 0]]

/-- The coordinates of `exampleCorners`. -/
noncomputable def exampleCornersCoordinates : Fin 3 → Fin 3 → ℝ := ![![1 / 4, 3 / 4, 3 / 4], ![3 / 4, 6 / 25, 3 / 4], ![3 / 4, 3 / 4, 23 / 100]]

/-- The outer normals of the three faces with one vertex next to the tip. -/
theorem exampleCorners_side (l : Fin 3) : IsOuterNormal exampleCorners (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (![!₂[1 / 100, 13 / 5073, 17 / 6764], !₂[13 / 5050, 1 / 100, 1 / 404], !₂[17 / 6700, 1 / 402, 1 / 100]] l) := by
  fin_cases l
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exampleCorners_top : IsOuterNormal exampleCorners {3, 4, 5} !₂[442 / 75425, 52 / 9051, 17 / 3017] :=
  TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exampleCorners_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleCorners s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[-1 / 50, 1 / 100, 1 / 100], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 100, -1 / 48, 1 / 100], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 100, 1 / 100, -1 / 46], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨_, exampleCorners_side 0⟩
  · exact ⟨_, exampleCorners_side 1⟩
  · exact ⟨_, exampleCorners_side 2⟩
  · exact ⟨_, exampleCorners_top⟩

theorem exampleCorners_coordinates : Coordinates exampleCorners exampleCornersCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleCorners, exampleCornersCoordinates] <;> norm_num

theorem exampleCorners_below : ∀ i l, i ≠ l → exampleCornersCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCornersCoordinates]; norm_num)

theorem exampleCorners_perp : ∀ i j, i ≠ j → ⟪![exampleCorners 0, exampleCorners 1, exampleCorners 2] i - exampleCorners 6, ![exampleCorners 0, exampleCorners 1, exampleCorners 2] j - exampleCorners 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three]

theorem exampleCorners_lengths : ∀ l, (fun _ => 10000 : Fin 3 → ℝ) l = ‖![exampleCorners 0, exampleCorners 1, exampleCorners 2] l - exampleCorners 6‖ ^ 2 := by
  intro l
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases l <;> simp [exampleCorners] <;> norm_num

/-- `TwoSignsAndOneProductForCoordinatesBelowOne` applies to the order `0`, `1`, `2`, with equality in the first inequality. -/
theorem exampleCorners_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleCorners) :=
  twoSignsAndOneProductForCoordinatesBelowOne _ _ _ exampleCorners_faces exampleCorners_coordinates exampleCorners_below exampleCorners_perp exampleCorners_lengths 0 1 2 (by decide) (by decide) (by decide) _ _ (exampleCorners_side 0) exampleCorners_top
    (by simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three]; norm_num) (by simp [exampleCorners, PiLp.inner_apply, Fin.sum_univ_three]; norm_num) (.inl (by simp [exampleCornersCoordinates]))

/-- The same solid satisfies the hypotheses of `OppositeRightAngledCornersAreRupertOrSymmetric`, with `D = 7500`. -/
theorem exampleCorners_isLocallyRupert' : IsLocallyRupert (Finset.univ.image exampleCorners) :=
  (oppositeRightAngledCornersAreRupertOrSymmetric _ _ _ 7500 exampleCorners_faces exampleCorners_coordinates exampleCorners_below exampleCorners_perp exampleCorners_lengths (fun i l h => by
    fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleCornersCoordinates]; norm_num))).1 ⟨0, 1, by decide, by simp [exampleCornersCoordinates]; norm_num⟩

/-- The lengths of the edges at the tip are 14, 15, 16. The sum of the piercing numbers is 1, and `x 3`, `x 4`, `x 5` are over the feet of the altitudes of the triangle `x 0`, `x 1`, `x 2`. The conditions of `TwoSignsForCoordinatesBelowOne` fail for all six orders. -/
noncomputable def exampleFeet : Fin 7 → ℝ³ := ![!₂[14, 0, 0], !₂[0, 15, 0], !₂[0, 0, 16], !₂[399824640 / 127841623, 413952 / 37969, 388080 / 37969], !₂[443520 / 37969, 225365504 / 64357455, 388080 / 37969], !₂[443520 / 37969, 413952 / 37969, 234918495 / 63939796], !₂[0, 0, 0]]

/-- The coordinates of `exampleFeet`. -/
noncomputable def exampleFeetCoordinates : Fin 3 → Fin 3 → ℝ := ![![199912320 / 894891361, 137984 / 189845, 24255 / 37969], ![31680 / 37969, 225365504 / 965361825, 24255 / 37969], ![31680 / 37969, 137984 / 189845, 234918495 / 1023036736]]

/-- The outer normals of the three faces with one vertex next to the tip. -/
theorem exampleFeet_side (l : Fin 3) : IsOuterNormal exampleFeet (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (![!₂[1 / 14, 17766425 / 1614889472, 5295338 / 425800935], !₂[58205329 / 3511660800, 1 / 15, 14555654 / 672153825], !₂[1775963 / 77336640, 19371025 / 729828736, 1 / 16]] l) := by
  fin_cases l
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)
  · exact TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exampleFeet_top : IsOuterNormal exampleFeet {3, 4, 5} !₂[3367 / 97920, 8475 / 213248, 1684 / 37485] :=
  TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)

theorem exampleFeet_faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleFeet s m := by
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨!₂[-1, 0, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, -1, 0], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[0, 0, -1], TipPiercing.normal_of_values 0 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three])⟩
  · exact ⟨!₂[-3367 / 28800, 1 / 15, 1 / 16], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 14, -1695 / 12544, 1 / 16], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨!₂[1 / 14, 1 / 15, -1684 / 11025], TipPiercing.normal_of_values 1 (by intro j; fin_cases j <;> simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num)⟩
  · exact ⟨_, exampleFeet_side 0⟩
  · exact ⟨_, exampleFeet_side 1⟩
  · exact ⟨_, exampleFeet_side 2⟩
  · exact ⟨_, exampleFeet_top⟩

theorem exampleFeet_coordinates : Coordinates exampleFeet exampleFeetCoordinates := by
  intro i
  ext l
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> simp [exampleFeet, exampleFeetCoordinates] <;> norm_num

theorem exampleFeet_below : ∀ i l, i ≠ l → exampleFeetCoordinates i l < 1 := by
  intro i l h
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleFeetCoordinates]; norm_num)

theorem exampleFeet_perp : ∀ i j, i ≠ j → ⟪![exampleFeet 0, exampleFeet 1, exampleFeet 2] i - exampleFeet 6, ![exampleFeet 0, exampleFeet 1, exampleFeet 2] j - exampleFeet 6⟫ = 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three]

/-- The piercing numbers of `exampleFeet`. Their sum is 1. -/
noncomputable def exampleFeetPiercing : Fin 3 → ℝ := ![14400 / 37969, 12544 / 37969, 11025 / 37969]

/-- The heights of `x 3`, `x 4`, `x 5` over the plane of `x 0`, `x 1`, `x 2`, in units of the height of the tip. -/
noncomputable def exampleFeetHeights : Fin 3 → ℝ := ![69414 / 117845, 17966 / 25425, 106539 / 134720]

theorem exampleFeet_heights : ∀ i, exampleFeetHeights i = ∑ j, exampleFeetCoordinates i j - 1 := by
  intro i; rw [Fin.sum_univ_three]; fin_cases i <;> simp [exampleFeetHeights, exampleFeetCoordinates] <;> norm_num

theorem exampleFeet_piercing : ∀ i, exampleFeetPiercing i = exampleFeetCoordinates i i / exampleFeetHeights i := by
  intro i; fin_cases i <;> simp [exampleFeetPiercing, exampleFeetHeights, exampleFeetCoordinates] <;> norm_num

theorem exampleFeet_sum : ∑ l, exampleFeetPiercing l = 1 := by
  rw [Fin.sum_univ_three]; simp [exampleFeetPiercing]; norm_num

/-- `VertexOverTheFootOfAnAltitudeForCoordinatesBelowOne` applies to the order `0`, `2`, `1`. -/
theorem exampleFeet_isLocallyRupert : IsLocallyRupert (Finset.univ.image exampleFeet) :=
  vertexOverTheFootOfAnAltitudeForCoordinatesBelowOne _ _ _ _ exampleFeet_faces exampleFeet_coordinates exampleFeet_heights exampleFeet_piercing exampleFeet_below exampleFeet_perp exampleFeet_sum 0 2 1 (by decide) (by decide) (by decide) _ _
    (exampleFeet_side 0) exampleFeet_top (by simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three]; norm_num) (by simp [exampleFeet, PiLp.inner_apply, Fin.sum_univ_three]; norm_num)
    (by simp [exampleFeetCoordinates, exampleFeetPiercing]; norm_num)

/-- The solid satisfies all other hypotheses of `VerticesOverTheFeetOfTheAltitudesOfNopert`, also the one in the last part, with `D = 11 / 5`. But the piercing numbers are not equal. So this is a second proof that it is locally Rupert. -/
theorem exampleFeet_isLocallyRupert' : IsLocallyRupert (Finset.univ.image exampleFeet) := by
  by_contra hN
  have k := ((verticesOverTheFeetOfTheAltitudesOfNopert _ _ _ _ _ exampleFeet_faces exampleFeet_coordinates exampleFeet_heights exampleFeet_piercing exampleFeet_below exampleFeet_perp exampleFeet_sum (fun i j k hij hjk hik => by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp [exampleFeetCoordinates, exampleFeetPiercing]; norm_num)) (fun _ => rfl) hN).2.2 ⟨11 / 5, fun i l h => by
      fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp [exampleFeetCoordinates, exampleFeetPiercing]; norm_num)⟩).1.1
  simp [exampleFeetPiercing] at k

end MinimalityExtra.AltitudeFeet
