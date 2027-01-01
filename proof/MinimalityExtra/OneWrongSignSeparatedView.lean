module

public import MinimalityExtra.OneWrongSignNearTests
public import MinimalityExtra.OutlineSeparation
public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.RowsAtABaseEdge
public import MinimalityExtra.CappedOctahedron.Statements7

/-!
# One wrong sign for the type of the Septopert: the view next to an edge of the cap

Letters as in `OneWrongSignNearTests`: `P l = x l - x 6`, `Q a = x (3 + a) - x 6`. The direction is `W = Q k - P i`, the edge from `x i` to
`x (3 + k)`. The view is `W - e • P j - e c • P i` for small `e > 0`. Its outline is `x j, x (3 + k), x i, x (3 + j), x k, x 6`.

* `locally_of_four_heights`: `x j` is higher than `x (3 + k)`, and this is higher than the other corners.
* `locally_of_three_heights`: the same without the height of `x j`, with the product row as a hypothesis.
* `first_corner_row`, `first_corner_highest`: `x j` is the highest of these corners on the near side.
* `near_side_of_three_angles`: what is left on the near side.

The statements are in `MinimalityExtra/CappedOctahedron/Statements7.lean` and are proved at the end.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignSeparatedView

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignNearTests

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {t f g : Fin 3 → ℝ³} {i j k : Fin 3}

/-! ## The outline -/

/-- The direction on the screen in which the two ends of a side are the farthest points. -/
theorem side_direction {w : ℝ³} {m n : Fin 7} (h : Side x w 0 m n) :
    ∃ d : ℝ³, ⟪d, w⟫ = 0 ∧ ⟪d, x n - x m⟫ = 0 ∧ ∀ l, l ≠ m → l ≠ n → ⟪d, x l - x m⟫ < 0 := by
  obtain ⟨F, G, S, S', hF, hG, hS, -, h1, h2⟩ := h
  simp only [inner_zero_right, lt_irrefl, and_false, or_false] at h1 h2
  have mm : m ∈ S ∩ S' := by rw [hS]; simp
  have mn : n ∈ S ∩ S' := by rw [hS]; simp
  rw [Finset.mem_inter] at mm mn
  refine ⟨(-⟪G, w⟫) • F + ⟪F, w⟫ • G, ?_, ?_, fun l l1 l2 => ?_⟩
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_eq hF mm.1 mn.1, inner_eq hG mm.2 mn.2]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have a1 := inner_le hF mm.1 l
    have a2 := inner_le hG mm.2 l
    have hl : l ∉ S ∩ S' := by rw [hS]; simp [l1, l2]
    rw [Finset.mem_inter, not_and_or] at hl
    rcases hl with hl | hl
    · linarith only [mul_pos (neg_pos.2 h2) (neg_pos.2 (inner_lt hF mm.1 hl)), mul_nonneg h1.le (neg_nonneg.2 a2)]
    · linarith only [mul_pos h1 (neg_pos.2 (inner_lt hG mm.2 hl)), mul_nonneg (neg_pos.2 h2).le (neg_nonneg.2 a1)]

/-- The same for the other order of the two ends. -/
theorem side_direction_symm {w : ℝ³} {m n : Fin 7} (h : ∃ d : ℝ³, ⟪d, w⟫ = 0 ∧ ⟪d, x n - x m⟫ = 0 ∧ ∀ l, l ≠ m → l ≠ n → ⟪d, x l - x m⟫ < 0) :
    ∃ d : ℝ³, ⟪d, w⟫ = 0 ∧ ⟪d, x m - x n⟫ = 0 ∧ ∀ l, l ≠ n → l ≠ m → ⟪d, x l - x n⟫ < 0 := by
  obtain ⟨d, a, b, c⟩ := h
  simp only [inner_sub_right] at b c ⊢
  exact ⟨d, a, by linarith only [b], fun l l1 l2 => by linarith only [b, c l l2 l1]⟩

/-- The outline of the view, from the signs of the faces. -/
theorem outline (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) {u : ℝ³}
    (g0 : 0 < ⟪g 0, u⟫) (g1 : 0 < ⟪g 1, u⟫) (g2 : 0 < ⟪g 2, u⟫) (f1 : ⟪f 1, u⟫ < 0) (f2 : ⟪f 2, u⟫ < 0)
    (t0 : 0 < ⟪t 0, u⟫) (t1 : ⟪t 1, u⟫ < 0) (t2 : ⟪t 2, u⟫ < 0) : HasOutline x u (![1, 5, 0, 4, 2, 6] : Fin 6 → Fin 7) := by
  have u0 : u ≠ 0 := fun k => by rw [k, inner_zero_right] at g0; exact lt_irrefl _ g0
  obtain ⟨-, -, -, -, s24, s40, -, -⟩ := H.sides hD u 0
  obtain ⟨-, s51, s05, -⟩ := H.sides' hD u 0
  obtain ⟨-, -, -, -, -, -, s61, s26⟩ := H.sides hD (-u) 0
  have neg : ∀ {m n : Fin 7}, (∃ d : ℝ³, ⟪d, -u⟫ = 0 ∧ ⟪d, x n - x m⟫ = 0 ∧ ∀ l, l ≠ m → l ≠ n → ⟪d, x l - x m⟫ < 0) →
      ∃ d : ℝ³, ⟪d, u⟫ = 0 ∧ ⟪d, x n - x m⟫ = 0 ∧ ∀ l, l ≠ m → l ≠ n → ⟪d, x l - x m⟫ < 0 := by
    rintro m n ⟨d, a, b⟩
    exact ⟨d, by rwa [inner_neg_right, neg_eq_zero] at a, b⟩
  refine ⟨u0, fun i => ?_⟩
  fin_cases i
  · exact side_direction_symm (side_direction (s51 (.inl g1) (.inl f2)))
  · exact side_direction_symm (side_direction (s05 (.inl g0) (.inl f2)))
  · exact side_direction_symm (side_direction (s40 (.inl g0) (.inl f1)))
  · exact side_direction_symm (side_direction (s24 (.inl g2) (.inl f1)))
  · exact neg (side_direction (s26 (.inl (by rw [inner_neg_right]; exact neg_pos.2 t1)) (.inl (by rw [inner_neg_right]; exact neg_neg_iff_pos.2 t0))))
  · exact neg (side_direction (s61 (.inl (by rw [inner_neg_right]; exact neg_pos.2 t2)) (.inl (by rw [inner_neg_right]; exact neg_neg_iff_pos.2 t0))))

/-- The determinant with the second edge at the tip, in coordinates. -/
theorem det_middle (I J K : ℝ³) (a0 a1 a2 s0 s1 s2 : ℝ) :
    det3 (a0 • I + a1 • J + a2 • K) J (s0 • I + s1 • J + s2 • K) = (a0 * s2 - a2 * s0) * det3 I J K := by
  simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! ## The shape -/

/-- One negative product of a normal puts the four numbers of the outline in order. -/
theorem shape {b : Fin 3 → Fin 3 → ℝ} (N : Nums q b) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (ki : q k i < 1) (bij : b i j < 0) (bkj : 0 ≤ b k j) :
    1 - q k i < q k k ∧ (1 - q k i) * q j k < q k k * (1 - q j i) ∧ (1 - q k i) * (1 - q j k) < q k k * q j i ∧
      0 < q k i * b k i + q k j * b k j + q k k - b k i := by
  have r1 := N.row hij hjk hik
  have r2 := N.row' hij hjk hik
  have kj := N.pos k j
  have kk := N.pos k k
  have ji := N.pos j i
  have a : 1 - q k i < q k k := by
    have h1 := mul_pos kj (neg_pos.2 bij)
    have h2 := mul_pos kk (sub_pos.2 (N.below i k hik))
    linarith only [r2, h1, h2]
  refine ⟨a, ?_, ?_, ?_⟩
  · have h := mul_pos (neg_pos.2 bij) (sub_pos.2 (minor_pos N hjk))
    have e : q k k * (1 - q j i) - (1 - q k i) * q j k = -b i j * (q j k * q k j - q j j * q k k) := by
      linear_combination q j k * r2 - q k k * r1
    linarith only [h, e]
  · have p := N.pierce' hjk hik.symm hij.symm
    have s : 1 - q j k < q j i := by
      have h1 := mul_pos (N.pos j j) (sub_pos.2 a)
      have h2 : 0 < q k j * (q j i + q j k - 1) := by linarith only [p, h1]
      linarith only [pos_of_mul_pos_right h2 kj.le]
    exact (mul_lt_mul_of_pos_left s (sub_pos.2 ki)).trans (mul_lt_mul_of_pos_right a ji)
  · have h1 := mul_nonneg kj.le bkj
    have h2 := mul_pos (sub_pos.2 ki) (sub_pos.2 (N.below k i hik.symm))
    linarith only [a, h1, h2]

/-! ## The view -/

theorem four_heights_pos (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (ki : q 2 0 < 1)
    (n01 : ⟪g 0, x 1 - x 6⟫ < 0) (n21 : 0 ≤ ⟪g 2, x 1 - x 6⟫)
    (J : ⟪x 5 - x 0, x 5 - x 6⟫ < ⟪x 5 - x 0, x 1 - x 6⟫) (K : ⟪x 5 - x 0, x 2 - x 6⟫ < ⟪x 5 - x 0, x 5 - x 6⟫)
    (Y : ⟪x 5 - x 0, x 4 - x 6⟫ < ⟪x 5 - x 0, x 5 - x 6⟫) (T : 0 < ⟪x 5 - x 0, x 5 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨-, n2, n3⟩, -⟩ := H.next
  obtain ⟨a1, a2, a3, a4⟩ := shape (i := 0) (j := 1) (k := 2) H.nums (by decide) (by decide) (by decide) ki n01 n21
  replace a4 : 0 < q 2 0 * ⟪g 2, x 0 - x 6⟫ + q 2 1 * ⟪g 2, x 1 - x 6⟫ + q 2 2 - ⟪g 2, x 0 - x 6⟫ := a4
  have q22 := H.nums.pos 2 2
  have q21 := H.nums.pos 2 1
  obtain ⟨c, hc⟩ : ∃ c, c = -⟪g 0, x 1 - x 6⟫ / 2 := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; linarith only [n01]
  have W0 : ∀ m : ℝ³, ⟪m, x 5 - x 0⟫ = ⟪m, x 5 - x 6⟫ - ⟪m, x 0 - x 6⟫ := fun m => by rw [← inner_sub_right]; congr 1; abel
  -- the view at the distance `e`
  have U : ∀ (m : ℝ³) (e : ℝ), ⟪m, (x 5 - x 0) + e • (-(x 1 - x 6) - c • (x 0 - x 6))⟫
      = ⟪m, x 5 - x 0⟫ + e * (-⟪m, x 1 - x 6⟫ - c * ⟪m, x 0 - x 6⟫) := fun m e => by
    simp only [inner_add_right, inner_sub_right m (-_), inner_neg_right, real_inner_smul_right]
  have g1v := (less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq H.ng1
  have f1v := (less H.f1 (i := 0) (j := 5) (by decide) (by decide)).trans_eq n2
  have vg0 : ⟪g 0, x 5 - x 0⟫ = 0 := inner_eq H.g0 (by decide) (by decide)
  have vf2 : ⟪f 2, x 5 - x 0⟫ = 0 := inner_eq H.f2 (by decide) (by decide)
  have vg1 : 0 < ⟪g 1, x 5 - x 0⟫ := by
    rw [W0, (same H.g1 (i := 1) (j := 5) (by decide) (by decide)).trans H.ng1]; exact sub_pos.2 g1v
  have vg2 : 0 < ⟪g 2, x 5 - x 0⟫ := by rw [W0, H.a2, TipPiercing.comb, H.ng2, mul_one]; exact a4
  have vf1 : 0 < -⟪f 1, x 5 - x 0⟫ := by rw [W0, n2]; linarith only [f1v]
  have vt0 : 0 < ⟪t 0, x 5 - x 0⟫ := by rw [W0, H.a2, TipPiercing.comb, H.nt0, e1, e2]; linarith only [ki]
  have vt1 : 0 < -⟪t 1, x 5 - x 0⟫ := by rw [W0, H.a2, TipPiercing.comb, H.nt1, e3, e4]; linarith only [q21]
  have vt2 : 0 < -⟪t 2, x 5 - x 0⟫ := by rw [W0, H.a2, TipPiercing.comb, H.nt2, e5, e6]; linarith only [q22]
  have E1 := soon (A := ⟪g 0, x 5 - x 0⟫) (B := -⟪g 0, x 1 - x 6⟫ - c * ⟪g 0, x 0 - x 6⟫)
    (.inr ⟨vg0, by rw [H.ng0, hc]; linarith only [n01]⟩)
  have E2 := soon (B := -⟪g 1, x 1 - x 6⟫ - c * ⟪g 1, x 0 - x 6⟫) (.inl vg1)
  have E3 := soon (B := -⟪g 2, x 1 - x 6⟫ - c * ⟪g 2, x 0 - x 6⟫) (.inl vg2)
  have E4 := soon (B := -(-⟪f 1, x 1 - x 6⟫ - c * ⟪f 1, x 0 - x 6⟫)) (.inl vf1)
  have E5 := soon (A := -⟪f 2, x 5 - x 0⟫) (B := -(-⟪f 2, x 1 - x 6⟫ - c * ⟪f 2, x 0 - x 6⟫))
    (.inr ⟨by rw [vf2, neg_zero], by rw [n3, H.nf2]; linarith only [c0]⟩)
  have E6 := soon (B := -⟪t 0, x 1 - x 6⟫ - c * ⟪t 0, x 0 - x 6⟫) (.inl vt0)
  have E7 := soon (B := -(-⟪t 1, x 1 - x 6⟫ - c * ⟪t 1, x 0 - x 6⟫)) (.inl vt1)
  have E8 := soon (B := -(-⟪t 2, x 1 - x 6⟫ - c * ⟪t 2, x 0 - x 6⟫)) (.inl vt2)
  have up : ∀ m : ℝ³, 0 < ⟪m, x 5 - x 0⟫ → ∀ᶠ e in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < ⟪m, x 5 - x 0⟫ + e * (-⟪m, x 1 - x 6⟫ - c * ⟪m, x 0 - x 6⟫) := fun m h => soon (.inl h)
  have W1 : ∀ m n : ℝ³, ⟪m - n, x 5 - x 0⟫ = ⟪x 5 - x 0, m⟫ - ⟪x 5 - x 0, n⟫ := fun m n => by
    rw [inner_sub_left, real_inner_comm m, real_inner_comm n]
  have F1 := up ((x 1 - x 6) - (x 5 - x 6)) (by rw [W1]; exact sub_pos.2 J)
  have F2 := up ((x 5 - x 6) - (x 2 - x 6)) (by rw [W1]; exact sub_pos.2 K)
  have F3 := up ((x 5 - x 6) - (x 4 - x 6)) (by rw [W1]; exact sub_pos.2 Y)
  have F4 := up (x 5 - x 6) (by rw [real_inner_comm]; exact T)
  have F5 := up (x 5 - x 0) (real_inner_self_pos.2 (sub_ne_zero.2 (H.injective.ne (by decide))))
  have D1 := soon (A := q 2 2 * (1 - q 1 0) - (1 - q 2 0) * q 1 2) (B := -(c * q 1 2)) (.inl (sub_pos.2 a2))
  have D2 := soon (A := q 2 2 * q 1 0 - (1 - q 2 0) * (1 - q 1 2)) (B := -(c * (1 - q 1 2))) (.inl (sub_pos.2 a3))
  obtain ⟨e, h1, h2, h3, h4, h5, h6, h7, h8, k1, k2, k3, k4, k5, d1, d2, e0⟩ := (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and
    (F1.and (F2.and (F3.and (F4.and (F5.and (D1.and (D2.and self_mem_nhdsWithin))))))))))))))).exists
  replace e0 : 0 < e := e0
  have ec := mul_pos e0 c0
  obtain ⟨u, hu⟩ : ∃ u, u = (x 5 - x 0) + e • (-(x 1 - x 6) - c • (x 0 - x 6)) := ⟨_, rfl⟩
  have O : HasOutline x u (![1, 5, 0, 4, 2, 6] : Fin 6 → Fin 7) := by
    refine outline H hD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hu, U] <;> linarith only [h1, h2, h3, h4, h5, h6, h7, h8]
  have uc : u = (q 2 0 - 1 - e * c) • (x 0 - x 6) + (q 2 1 - e) • (x 1 - x 6) + q 2 2 • (x 2 - x 6) := by
    rw [hu, show x 5 - x 0 = (x 5 - x 6) - (x 0 - x 6) by abel, H.a2]; module
  have det : ∀ (S : ℝ³) (s0 s1 s2 : ℝ), S = s0 • (x 0 - x 6) + s1 • (x 1 - x 6) + s2 • (x 2 - x 6) →
      det3 u (x 1 - x 6) S = ((q 2 0 - 1 - e * c) * s2 - q 2 2 * s0) * det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6) := fun S s0 s1 s2 h => by
    rw [h, uc, det_middle]
  have v0 := det (x 1 - x 5) (-q 2 0) (1 - q 2 1) (-q 2 2) (by rw [show x 1 - x 5 = (x 1 - x 6) - (x 5 - x 6) by abel, H.a2]; module)
  have v1 := det (x 5 - x 0) (q 2 0 - 1) (q 2 1) (q 2 2) (by rw [show x 5 - x 0 = (x 5 - x 6) - (x 0 - x 6) by abel, H.a2]; module)
  have v2 := det (x 0 - x 4) (1 - q 1 0) (-q 1 1) (-q 1 2) (by rw [show x 0 - x 4 = (x 0 - x 6) - (x 4 - x 6) by abel, H.a1]; module)
  have v3 := det (x 4 - x 2) (q 1 0) (q 1 1) (q 1 2 - 1) (by rw [show x 4 - x 2 = (x 4 - x 6) - (x 2 - x 6) by abel, H.a1]; module)
  have v4 := det (x 2 - x 6) 0 0 1 (by module)
  have hi : ∀ m n : Fin 7, ⟪u, x m⟫ < ⟪u, x n⟫ ↔ 0 < ⟪(x n - x 6) - (x m - x 6), u⟫ := fun m n => by
    rw [sub_sub_sub_cancel_right, ← real_inner_comm (x n - x m) u, inner_sub_right, sub_pos]
  have t5 : 0 < ⟪(x 5 - x 6) - (x 0 - x 6), u⟫ := by rw [sub_sub_sub_cancel_right, hu, U]; exact k5
  have t6 : 0 < ⟪(x 5 - x 6) - (x 6 - x 6), u⟫ := by rw [sub_self, sub_zero, hu, U]; exact k4
  have zero_of : ∀ i : Fin 6, i < 1 → i = 0 := by decide
  refine OutlineSeparation.locally_of_farthest_corner (K := 5) (r := (![1, 5, 0, 4, 2, 6] : Fin 6 → Fin 7)) (u := u) (t := 1) (σ := 1)
    (by decide) O (by decide) (by decide) (fun i hi1 => ?_) (fun i h1 h2 => ?_) (fun i hi1 => ?_) (fun i hi1 => ?_)
  · obtain rfl : i = 0 := zero_of i hi1
    change 0 < 1 * det3 u (x 1 - x 6) (x 1 - x 5)
    rw [v0, one_mul]
    refine mul_pos ?_ hD
    linarith only [q22, mul_pos ec q22]
  · fin_cases i
    · exact absurd h1 (by decide)
    · change 1 * det3 u (x 1 - x 6) (x 5 - x 0) < 0
      rw [v1, one_mul]
      refine mul_neg_of_neg_of_pos ?_ hD
      linarith only [mul_pos ec q22]
    · change 1 * det3 u (x 1 - x 6) (x 0 - x 4) < 0
      rw [v2, one_mul]
      refine mul_neg_of_neg_of_pos ?_ hD
      linarith only [d1]
    · change 1 * det3 u (x 1 - x 6) (x 4 - x 2) < 0
      rw [v3, one_mul]
      refine mul_neg_of_neg_of_pos ?_ hD
      linarith only [d2]
    · change 1 * det3 u (x 1 - x 6) (x 2 - x 6) < 0
      rw [v4, one_mul]
      refine mul_neg_of_neg_of_pos ?_ hD
      linarith only [ki, ec]
    · exact absurd rfl h2
  · obtain rfl : i = 0 := zero_of i hi1
    change ⟪u, x 5⟫ < ⟪u, x 1⟫
    rw [hi, hu, U]; exact k1
  · fin_cases i
    · exact absurd hi1 (by decide)
    · exact absurd hi1 (by decide)
    · exact (hi 0 5).2 t5
    · change ⟪u, x 4⟫ < ⟪u, x 5⟫
      rw [hi, hu, U]; exact k3
    · change ⟪u, x 2⟫ < ⟪u, x 5⟫
      rw [hi, hu, U]; exact k2
    · exact (hi 6 5).2 t6

theorem four_heights (H : Solid x q t f g) (ki : q 2 0 < 1) (n01 : ⟪g 0, x 1 - x 6⟫ < 0) (n21 : 0 ≤ ⟪g 2, x 1 - x 6⟫)
    (J : ⟪x 5 - x 0, x 5 - x 6⟫ < ⟪x 5 - x 0, x 1 - x 6⟫) (K : ⟪x 5 - x 0, x 2 - x 6⟫ < ⟪x 5 - x 0, x 5 - x 6⟫)
    (Y : ⟪x 5 - x 0, x 4 - x 6⟫ < ⟪x 5 - x 0, x 5 - x 6⟫) (T : 0 < ⟪x 5 - x 0, x 5 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine Minimality.Frame.isLocallyRupert_neg _ ?_
    rw [Finset.image_image]
    change IsLocallyRupert (Finset.univ.image fun i => -x i)
    have e : ∀ m n : Fin 7, -x m - -x n = -(x m - x n) := fun m n => by abel
    refine four_heights_pos H.neg ?_ ki ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [e, det_neg]; linarith only [hD]
    all_goals simp only [e, inner_neg_neg]; assumption
  · exact four_heights_pos H hD ki n01 n21 J K Y T

/-- **Four heights along the edge from `x i` to `x (3 + k)`.** -/
theorem locally_of_four_heights (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (nij : ⟪G i, P x j⟫ < 0) (nkj : 0 ≤ ⟪G k, P x j⟫)
    (J : ⟪Q x k - P x i, Q x k⟫ < ⟪Q x k - P x i, P x j⟫) (K : ⟪Q x k - P x i, P x k⟫ < ⟪Q x k - P x i, Q x k⟫)
    (Y : ⟪Q x k - P x i, Q x j⟫ < ⟪Q x k - P x i, Q x k⟫) (T : 0 < ⟪Q x k - P x i, Q x k⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨t, f, H⟩ := solid_of S.faces S.coord S.normal S.one
  have H' := H.perm hij hjk hik
  have e : Q x k - P x i = perm x i j k 5 - perm x i j k 0 := (sub_sub_sub_cancel_right _ _ _)
  rw [e] at J K Y T
  rw [← image_perm (x := x) hij hjk hik]
  exact four_heights H' (S.below k i hik.symm) nij nkj J K Y T

/-! ## The corner `x j` is higher than `x (3 + k)` -/

/-- The edge from `x i` to `x (3 + k)` goes down from the height of the tip at `x i`. -/
theorem first_height_neg (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪Q x k - P x i, P x i⟫ < 0 := by
  have h1 := mul_pos (sub_pos.2 (S.below k i hik.symm)) (real_inner_self_pos.2 (S.edge_ne i))
  have h2 := mul_nonpos_of_nonneg_of_nonpos (S.nums.pos k j).le (S.acute hN j i hij.symm)
  have h3 := mul_nonpos_of_nonneg_of_nonpos (S.nums.pos k k).le (S.acute hN k i hik.symm)
  rw [Q_expand S k hij hjk hik]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  linarith only [h1, h2, h3]

/-- `a`, `b`, `-c` are the heights of `x j`, `x k`, `x i`. -/
theorem above_of_row {a b c xi xj xk zi zj zk n m : ℝ} (xk0 : 0 < xk) (zk0 : 0 < zk) (c0 : 0 < c) (n0 : 0 ≤ n) (a0 : 0 ≤ a)
    (minor : xi * zk < xk * zi) (rx : xi * n + xj + xk * m = 1) (rz : zi * n + zj + zk * m = 1) (N0 : xk * b ≤ (1 - xj) * a + xi * c) :
    -(zi * c) + zj * a + zk * b < a := by
  have h1 := mul_le_mul_of_nonneg_left N0 zk0.le
  have h2 := mul_pos (sub_pos.2 minor) (add_pos_of_nonneg_of_pos (mul_nonneg n0 a0) c0)
  have h : 0 < xk * (a - (-(zi * c) + zj * a + zk * b)) := by linear_combination h1 + h2 - a * zk * rx + a * xk * rz
  exact sub_pos.1 (pos_of_mul_pos_right h xk0.le)

theorem pos_of_row {a b c xi xj xk zi zj zk : ℝ} (xk0 : 0 < xk) (zj0 : 0 < zj) (zk0 : 0 < zk) (c0 : 0 < c) (xj1 : xj < 1)
    (minor : xi * zk < xk * zi) (N0 : xk * b ≤ (1 - xj) * a + xi * c) (T : 0 < -(zi * c) + zj * a + zk * b) : 0 < a := by
  have h1 := mul_le_mul_of_nonneg_left N0 zk0.le
  have h2 := mul_pos (sub_pos.2 minor) c0
  have h3 := mul_pos xk0 T
  have h4 : 0 < (xk * zj + zk * (1 - xj)) * a := by linarith only [h1, h2, h3]
  exact pos_of_mul_pos_right h4 (add_pos (mul_pos xk0 zj0) (mul_pos zk0 (sub_pos.2 xj1))).le

/-- The product row in the heights of the edges. -/
theorem row_heights (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) :
    q i k * ⟪Q x k - P x i, P x k⟫ ≤ (1 - q i j) * ⟪Q x k - P x i, P x j⟫ + q i i * -⟪Q x k - P x i, P x i⟫ := by
  rw [← neg_sub (Q x k), inner_neg_left, inner_sub_right _ (Q x i), Q_expand S i hij hjk hik, TipPiercing.comb] at N0
  linarith only [N0]

theorem third_height (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (w : ℝ³) :
    ⟪w, Q x k⟫ = -(q k i * -⟪w, P x i⟫) + q k j * ⟪w, P x j⟫ + q k k * ⟪w, P x k⟫ := by
  rw [Q_expand S k hij hjk hik, TipPiercing.comb]; ring

/-- The product row and a positive height of `x j` put `x j` above `x (3 + k)`. -/
theorem first_above_third (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nji : 0 ≤ ⟪G j, P x i⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) (a0 : 0 ≤ ⟪Q x k - P x i, P x j⟫) :
    ⟪Q x k - P x i, Q x k⟫ < ⟪Q x k - P x i, P x j⟫ := by
  have N := S.nums
  have rx := N.row hij.symm hik hjk
  have rz := N.row' hij.symm hik hjk
  have minor := minor_pos N hik
  rw [third_height S hij hjk hik]
  exact above_of_row (n := ⟪G j, P x i⟫) (m := ⟪G j, P x k⟫) (N.pos i k) (N.pos k k) (neg_pos.2 (first_height_neg S hN hij hjk hik)) nji a0 minor
    (by linear_combination rx) (by linear_combination rz) (row_heights S hij hjk hik N0)

/-- **Three heights along the edge from `x i` to `x (3 + k)`.** -/
theorem locally_of_three_heights (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (nij : ⟪G i, P x j⟫ < 0) (nji : 0 ≤ ⟪G j, P x i⟫)
    (nkj : 0 ≤ ⟪G k, P x j⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) (K : ⟪Q x k - P x i, P x k⟫ < ⟪Q x k - P x i, Q x k⟫)
    (Y : ⟪Q x k - P x i, Q x j⟫ < ⟪Q x k - P x i, Q x k⟫) (T : 0 < ⟪Q x k - P x i, Q x k⟫) : IsLocallyRupert (Finset.univ.image x) := by
  by_contra hN
  have N := S.nums
  have a0 := pos_of_row (N.pos i k) (N.pos k j) (N.pos k k) (neg_pos.2 (first_height_neg S hN hij hjk hik)) (S.below i j hij) (minor_pos N hik)
    (row_heights S hij hjk hik N0) (by rwa [← third_height S hij hjk hik])
  exact hN (locally_of_four_heights S hij hjk hik nij nkj (first_above_third S hN hij hjk hik nji N0 a0.le) K Y T)

/-! ## The corner `x j` is the highest -/

/-- Two rows with weights. `D`, `a`, `b`, `d`, `II` are `J · J`, `-I · J`, `-I · K`, `-J · K`, `I · I` for the edges `I`, `J`, `K` at the tip. -/
theorem weighted_rows {II D a b d g τ ρ γ Q p : ℝ} (g0 : 0 ≤ g) (τ0 : 0 ≤ τ) (ρ0 : 0 ≤ ρ) (γ0 : 0 ≤ γ) (Q0 : 0 ≤ Q) (D0 : 0 ≤ D) (a0 : 0 ≤ a)
    (d0 : 0 ≤ d) (Qτ : Q * τ ≤ 1) (dp : d ≤ p * D) (shape : 1 + p ≤ τ - ρ) (r1 : 0 ≤ (1 - γ) * D + (1 - ρ - γ) * a + γ * (b - d) - ρ * II)
    (r2 : 0 ≤ Q * (τ * D - d) - τ * a - b) : ρ * (g * II + (τ + g) * a + b) + D ≤ (τ + g) * D + g * a - d := by
  have h1 := mul_nonneg g0 r1
  have w : 0 ≤ ρ + g * γ := add_nonneg ρ0 (mul_nonneg g0 γ0)
  have h2 := mul_nonneg w r2
  have h3 := mul_nonneg (mul_nonneg w (sub_nonneg.2 Qτ)) D0
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg g0 γ0) (add_nonneg τ0 zero_le_one)) a0
  have h5 := mul_nonneg (add_nonneg (mul_nonneg g0 γ0) (mul_nonneg w Q0)) d0
  have h6 := mul_nonneg (sub_nonneg.2 shape) D0
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + dp

/-- The hypotheses of `weighted_rows` can hold. -/
example : ∃ II D a b d g τ ρ γ Q p : ℝ, 0 < g ∧ 0 < τ ∧ 0 < ρ ∧ 0 < γ ∧ 0 < Q ∧ 0 < D ∧ 0 ≤ a ∧ 0 ≤ d ∧ Q * τ ≤ 1 ∧ d ≤ p * D ∧ 1 + p ≤ τ - ρ ∧
    0 ≤ (1 - γ) * D + (1 - ρ - γ) * a + γ * (b - d) - ρ * II ∧ 0 ≤ Q * (τ * D - d) - τ * a - b :=
  ⟨1, 1, 0, 0, 0, 1 / 2, 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, by norm_num⟩

/-- The inequality between two piercing numbers, in the letters of `weighted_rows`. -/
theorem piercing_shape {xi xj xk τ c₁ c₂ ρ p : ℝ} (xi0 : 0 < xi) (xk0 : 0 < xk) (xk1 : xk ≤ 1) (one : 0 < xj + xk - 1)
    (c1 : c₁ * (xi + xj + xk - 1) = xi) (c2 : c₂ * (1 + τ) = 1) (τ0 : 0 < τ) (hρ : ρ * (xj + xk - 1) = xi) (hp : p * xk = xi + xj - 1)
    (m : xj * c₂ ≤ xk * (1 - c₂ - c₁)) : 1 + p ≤ τ - ρ := by
  have R : 0 < xi + xj + xk - 1 := by linarith only [xi0, one]
  have τ1 : 0 < 1 + τ := by linarith only [τ0]
  -- without the denominators
  have h1 : (xj + xk) * (xi + xj + xk - 1) ≤ xk * (1 + τ) * (xj + xk - 1) := by
    have h := mul_le_mul_of_nonneg_right m (mul_pos τ1 R).le
    linear_combination h + (xj + xk) * (xi + xj + xk - 1) * c2 * (-1) - xk * (1 + τ) * c1
  have h2 : (1 + p + ρ) * (xk * (xj + xk - 1)) ≤ τ * (xk * (xj + xk - 1)) := by
    have h3 := mul_nonneg (sub_nonneg.2 xk1) R.le
    have e : (1 + p + ρ) * (xk * (xj + xk - 1)) = (xi + xj + xk - 1) * (xj + xk - 1) + xi * xk := by
      linear_combination (xj + xk - 1) * hp + xk * hρ
    rw [e]
    linear_combination h1 + h3
  linarith only [le_of_mul_le_mul_right h2 (mul_pos xk0 one)]

/-- The two sums that are at least `1`. -/
theorem sum_ge_one (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nji : 0 ≤ ⟪G j, P x i⟫) : 1 ≤ q i i + q i j := by
  by_contra c
  exact hN (locallyForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below i j k hij hjk hik (not_le.1 c) (G j) (S.normal j) (.inl nji))

/-- `-J · K ≤ p J · J`, a row of the altitude in the face with the edges `I`, `J`. -/
theorem cut_first (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (nji : 0 ≤ ⟪G j, P x i⟫) {p : ℝ} (p0 : 0 ≤ p) (hp : q i i + q i j - 1 = p * q i k) : -⟪P x j, P x k⟫ ≤ p * ⟪P x j, P x j⟫ := by
  have R := rowR S hN (a := i) (b := j) (d := k) hij hjk hik (g := p) (.inl ⟨nji, hp⟩)
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  have s0 : 0 ≤ altitudeNumber q i k p :=
    le_max_of_le_left (div_nonneg (cpos i).le (by unfold piercingNumber; linarith only [csum, cpos i, cpos j, cpos k]))
  have h1 := mul_nonpos_of_nonneg_of_nonpos s0 (S.acute hN i k hik)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg s0 p0) (S.acute hN i j hij)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at R
  linarith only [R, h1, h2]

/-- The row `(J + s K) · (I + Q J) ≥ 0` with the smaller number `s = c / (1 - c)`. -/
theorem cut_second (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (njk : 0 ≤ ⟪G j, P x k⟫) {r : ℝ} (r0 : 0 ≤ r) (hr : q k k + q k j - 1 = r * q k i) :
    0 ≤ ⟪P x j, P x i⟫ + r * ⟪P x j, P x j⟫ + piercingNumber q k / (1 - piercingNumber q k) * (⟪P x k, P x i⟫ + r * ⟪P x j, P x k⟫) := by
  have R := rowR S hN (a := k) (b := j) (d := i) hjk.symm hij.symm hik.symm (g := r) (.inl ⟨njk, hr⟩)
  have h1 : ⟪P x k, P x i⟫ + r * ⟪P x j, P x k⟫ ≤ 0 :=
    add_nonpos (S.acute hN k i hik.symm) (mul_nonpos_of_nonneg_of_nonpos r0 (S.acute hN j k hjk))
  have h2 := mul_le_mul_of_nonpos_right (le_max_left (piercingNumber q k / (1 - piercingNumber q k))
    ((piercingNumber q k - piercingNumber q i * r) / (1 - piercingNumber q k - piercingNumber q i))) h1
  change altitudeNumber q k i r * _ ≤ _ at h2
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm (P x j) (P x k)] at R
  linarith only [R, h2]

/-- **The height of `x j` is large.** -/
theorem first_corner_row (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (le : ⟪G i, P x j⟫ ≤ ⟪G i, P x k⟫) (nji : 0 ≤ ⟪G j, P x i⟫) (njk : 0 ≤ ⟪G j, P x k⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫) :
    q i i / (q i j + q i k - 1) * -⟪Q x k - P x i, P x i⟫ + q k k * ⟪P x j, P x j⟫ ≤ ⟪Q x k - P x i, P x j⟫ := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have hs := sum_le H (not_opens hN)
  have Si : 0 < q i j + q i k - 1 := sub_pos.2 (N.one hij hjk hik hs)
  have Sk : 0 < q k i + q k j - 1 := sub_pos.2 (N.one hik.symm hij hjk.symm hs)
  have qii := N.pos i i
  have qik := N.pos i k
  have qki := N.pos k i
  have qkk := N.pos k k
  have ki1 : q k i < 1 := S.below k i hik.symm
  have kj1 : q k j < 1 := S.below k j hjk.symm
  have P1 := sum_ge_one S hN hij hjk hik nji
  have Q1 := sum_ge_one S hN hjk.symm hij.symm hik.symm njk
  obtain ⟨p, hp⟩ : ∃ p, p = (q i i + q i j - 1) / q i k := ⟨_, rfl⟩
  have pe : p * q i k = q i i + q i j - 1 := by rw [hp, div_mul_cancel₀ _ qik.ne']
  have p0 : 0 ≤ p := hp ▸ div_nonneg (by linarith only [P1]) qik.le
  obtain ⟨r, hr⟩ : ∃ r, r = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  have re : r * q k i = q k k + q k j - 1 := by rw [hr, div_mul_cancel₀ _ qki.ne']
  have r0 : 0 ≤ r := hr ▸ div_nonneg (by linarith only [Q1]) qki.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = q i i / (q i j + q i k - 1) := ⟨_, rfl⟩
  have ρe : ρ * (q i j + q i k - 1) = q i i := by rw [hρ, div_mul_cancel₀ _ Si.ne']
  have ρ0 : 0 < ρ := hρ ▸ div_pos qii Si
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (q k i + q k j - 1) / q k k := ⟨_, rfl⟩
  have τe : τ * q k k = q k i + q k j - 1 := by rw [hτ, div_mul_cancel₀ _ qkk.ne']
  have τ0 : 0 < τ := hτ ▸ div_pos Sk qkk
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  have ge : g * q k k = 1 - q k i := by rw [hg, div_mul_cancel₀ _ qkk.ne']
  have g0 : 0 < g := hg ▸ div_pos (sub_pos.2 ki1) qkk
  have Ri : 0 < q i i + q i j + q i k - 1 := by linarith only [Si, qii]
  have Rk : 0 < q k i + q k j + q k k - 1 := by linarith only [Sk, qkk]
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = piercingNumber q i := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c, c = piercingNumber q k := ⟨_, rfl⟩
  have c1e : c₁ * (q i i + q i j + q i k - 1) = q i i := by
    rw [hc₁, piercingNumber, sum_three' _ hij hjk hik, div_mul_cancel₀ _ Ri.ne']
  have c2e' : c₂ * (q k i + q k j + q k k - 1) = q k k := by
    rw [hc₂, piercingNumber, sum_three' _ hij hjk hik, div_mul_cancel₀ _ Rk.ne']
  have c2e : c₂ * (1 + τ) = 1 := by
    refine mul_right_cancel₀ qkk.ne' ?_
    linear_combination c₂ * τe + c2e'
  have c20 : 0 < c₂ := pos_of_mul_pos_left (by rw [c2e]; exact one_pos) (by linarith only [τ0])
  have c11 : (1 + ρ) * (1 - c₁) = 1 := by
    refine mul_right_cancel₀ (mul_pos Si Ri).ne' ?_
    linear_combination (q i i + q i j + q i k - 1) * (1 - c₁) * ρe - (q i i + q i j + q i k - 1) * c1e
  -- the inequality between the piercing numbers
  have m : q i j * c₂ ≤ q i k * (1 - c₂ - c₁) := by
    by_contra c
    refine hN (MinimalityExtra.BaseEdgeRows.base_edge_piercing x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm _ rfl
      (piercingNumber q) (fun _ => rfl) (G i) h (S.normal i) hh ?_ ?_ (by rw [← hc₁, ← hc₂]; exact not_le.1 c))
    · rw [← sub_sub_sub_cancel_right _ _ (x 6), inner_sub_right]; exact sub_nonpos.2 le
    · rw [← sub_sub_sub_cancel_right _ _ (x 6), inner_sub_right]; exact sub_nonpos.2 near
  have shape := piercing_shape qii qik (S.below i k hik).le Si c1e c2e τ0 ρe pe m
  have Qτ : r * τ ≤ 1 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos qki qkk)
    have h := mul_pos (sub_pos.2 kj1) Rk
    have e : r * τ * (q k i * q k k) = (q k k + q k j - 1) * (q k i + q k j - 1) := by rw [← re, ← τe]; ring
    rw [e]; linarith only [h]
  have dp := cut_first S hN hij hjk hik nji p0 pe.symm
  have R2 := cut_second S hN hij hjk hik njk r0 re.symm
  have R1 := rowPV S hN (a := i) (b := k) (d := j) hik hjk.symm hij
  rw [← hc₁, ← hc₂] at R1
  have se : piercingNumber q k / (1 - piercingNumber q k) * τ = 1 := by
    rw [← hc₂]
    have : (1 - c₂) = c₂ * τ := by linear_combination -c2e
    rw [this, div_mul_eq_mul_div, div_self (mul_pos c20 τ0).ne']
  generalize piercingNumber q k / (1 - piercingNumber q k) = s at R2 se
  simp only [inner_add_right, inner_sub_left, real_inner_smul_right, real_inner_comm (P x i) (P x j)] at R1
  simp only [real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k)] at R2
  have ρ1 : 0 ≤ 1 + ρ := by linarith only [ρ0]
  have key := weighted_rows (II := ⟪P x i, P x i⟫) (D := ⟪P x j, P x j⟫) (a := -⟪P x i, P x j⟫) (b := -⟪P x i, P x k⟫) (d := -⟪P x j, P x k⟫)
    (g := g) (τ := τ) (ρ := ρ) (γ := (1 + ρ) * c₂) (Q := r) (p := p) g0.le τ0.le ρ0.le (mul_nonneg ρ1 c20.le) r0 real_inner_self_nonneg
    (neg_nonneg.2 (S.acute hN i j hij)) (neg_nonneg.2 (S.acute hN j k hjk)) Qτ dp shape ?_ ?_
  · rw [← hρ, Q_expand S k hij hjk hik]
    have key' := mul_le_mul_of_nonneg_left key qkk.le
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k),
      real_inner_comm (P x j) (P x k)]
    linear_combination key' - (ρ * ⟪P x i, P x i⟫ + ⟪P x i, P x j⟫) * ge + (ρ * ⟪P x i, P x j⟫ + ⟪P x j, P x j⟫) * (τe + ge)
  · have h := mul_nonneg ρ1 R1
    linear_combination h + (⟪P x j, P x j⟫ - 2 * ⟪P x i, P x j⟫ + ⟪P x i, P x i⟫) * c11
  · have h := mul_nonneg τ0.le R2
    linear_combination h + (⟪P x i, P x k⟫ + r * ⟪P x j, P x k⟫) * se

/-- The heights of `x k` and `x (3 + j)` from that of `x j`. -/
theorem below_first {a b c xi xj xk yi yj yk n m : ℝ} (xi0 : 0 < xi) (xk0 : 0 < xk) (yk0 : 0 < yk) (c0 : 0 < c) (n0 : 0 ≤ n)
    (one : 0 < xj + xk - 1) (big : xi * c < (xj + xk - 1) * a) (N0 : xk * b ≤ (1 - xj) * a + xi * c)
    (rx : xi * n + xj + xk * m = 1) (face : yi * n + yj + yk * m < 1) (low : xi * (yj + yk - 1) < (xj + xk - 1) * yi) :
    b < a ∧ -(yi * c) + yj * a + yk * b < a := by
  have a0 : 0 < a := pos_of_mul_pos_right ((mul_pos xi0 c0).trans big) one.le
  refine ⟨lt_of_mul_lt_mul_left (by linarith only [big, N0]) xk0.le, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left N0 yk0.le
  have h2 := mul_pos xk0 (mul_pos (sub_pos.2 face) a0)
  refine sub_pos.1 (pos_of_mul_pos_right (a := xk) ?_ xk0.le)
  rcases le_or_gt 0 (xk * yi - yk * xi) with s | s
  · have h3 := mul_nonneg s (add_nonneg (mul_nonneg n0 a0.le) c0.le)
    linear_combination h1 + h2 + h3 - a * yk * rx
  · have h3 := mul_pos (neg_pos.2 s) (sub_pos.2 big)
    have h4 := mul_pos (mul_pos xk0 a0) (sub_pos.2 low)
    refine pos_of_mul_pos_right (a := xi) ?_ xi0.le
    have h5 := mul_le_mul_of_nonneg_left h1 xi0.le
    linear_combination h3 + h4 + h5

/-- **The corner `x j` is higher than the others**, on the near side. -/
theorem first_corner_highest (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (le : ⟪G i, P x j⟫ ≤ ⟪G i, P x k⟫) (nji : 0 ≤ ⟪G j, P x i⟫) (njk : 0 ≤ ⟪G j, P x k⟫) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (near : ⟪h, P x j⟫ ≤ ⟪h, P x k⟫) (N0 : 0 ≤ ⟪P x i - Q x k, Q x i - P x j⟫) :
    0 < ⟪Q x k - P x i, P x j⟫ ∧ ⟪Q x k - P x i, P x k⟫ < ⟪Q x k - P x i, P x j⟫ ∧
      ⟪Q x k - P x i, Q x j⟫ < ⟪Q x k - P x i, P x j⟫ ∧ ⟪Q x k - P x i, Q x k⟫ < ⟪Q x k - P x i, P x j⟫ := by
  have N := S.nums
  obtain ⟨t, f, H⟩ := S.cap
  have Si : 0 < q i j + q i k - 1 := sub_pos.2 (N.one hij hjk hik (sum_le H (not_opens hN)))
  have c0 := neg_pos.2 (first_height_neg S hN hij hjk hik)
  have row := first_corner_row S hN hij hjk hik le nji njk hh near
  have JJ := mul_pos (N.pos k k) (real_inner_self_pos.2 (S.edge_ne j))
  have a0 : 0 < ⟪Q x k - P x i, P x j⟫ := by
    have := mul_pos (div_pos (N.pos i i) Si) c0
    exact (add_pos this JJ).trans_le row
  have big : q i i * -⟪Q x k - P x i, P x i⟫ < (q i j + q i k - 1) * ⟪Q x k - P x i, P x j⟫ := by
    have h1 := mul_lt_mul_of_pos_left ((lt_add_of_pos_right _ JJ).trans_le row) Si
    rwa [← mul_assoc, mul_div_cancel₀ _ Si.ne'] at h1
  have rx := N.row hij.symm hik hjk
  have face := N.opposite j
  rw [sum_three' _ hij hjk hik, N.diag, mul_one] at face
  have low := N.pierce' hij hjk hik
  obtain ⟨h1, h2⟩ := below_first (n := ⟪G j, P x i⟫) (m := ⟪G j, P x k⟫) (yi := q j i) (yj := q j j) (yk := q j k) (N.pos i i) (N.pos i k) (N.pos j k)
    c0 nji Si big (row_heights S hij hjk hik N0) (by linear_combination rx) face (by linarith only [low])
  refine ⟨a0, h1, ?_, first_above_third S hN hij hjk hik nji N0 a0.le⟩
  rw [Q_expand S j hij hjk hik, TipPiercing.comb]
  linarith only [h2]

end OneWrongSignSeparatedView

open OneWrongSignSeparatedView OneWrongSignNearTests

theorem fourHeightsAlongACapEdgeLocally : FourHeightsAlongACapEdgeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik W nij nkj J K Y T
  exact locally_of_four_heights ⟨hf, hc, hb, hn, h1⟩ hij hjk hik nij nkj J K Y T

theorem threeHeightsAlongACapEdgeLocally : ThreeHeightsAlongACapEdgeLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik W nij nji nkj N0 K Y T
  exact locally_of_three_heights ⟨hf, hc, hb, hn, h1⟩ hij hjk hik nij nji nkj N0 K Y T

theorem highestCornerAlongCapEdgeOfNotLocally : HighestCornerAlongCapEdgeOfNotLocally := by
  intro x q hf P Q hc hb G hn h1 i j k hij hjk hik W h nij nik nji njk nki nkj hh near hN
  have S : TwoShears.Normals x q G := ⟨hf, hc, hb, hn, h1⟩
  have N0 := rowN S hN hij hjk hik nij nik nji njk nki nkj hh near
  exact ⟨first_corner_row S hN hij hjk hik (nij.trans nik.le) nji.le njk.le hh near,
    first_corner_highest S hN hij hjk hik (nij.trans nik.le) nji.le njk.le hh near N0⟩

/-- **What is left on the near side.** The three acute angles are equivalent to the whole near side with a strict wrong sign. -/
theorem nearSideOfThreeAcuteAngles : ThreeAcuteAnglesOfNotLocally ↔ OneWrongSignOnNearSideLocally := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · intro x q hf P Q hc hb G hn h1 i j k hij hjk hik h nij nik nji njk nki nkj hh near
    by_contra hN
    obtain ⟨K, Y, T⟩ := A x q hf hc hb G hn h1 i j k hij hjk hik h nij nik nji njk nki nkj hh near hN
    have S : TwoShears.Normals x q G := ⟨hf, hc, hb, hn, h1⟩
    exact hN (locally_of_three_heights S hij hjk hik nij nji.le nkj.le (rowN S hN hij hjk hik nij.le nik nji njk nki nkj hh near) K Y T)
  · intro x q hf P Q hc hb G hn h1 i j k hij hjk hik W h nij nik nji njk nki nkj hh near hN
    exact absurd (A x q hf hc hb G hn h1 i j k hij hjk hik h nij nik nji njk nki nkj hh near) hN

end MinimalityExtra
