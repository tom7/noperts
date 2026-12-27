module

public import MinimalityExtra.PiercingSumLower
public import MinimalityExtra.AllAltitudes

/-!
# The sum of the piercing numbers at a right-angled tip

The solids with the type of the Septopert, right angles at the tip `x 6`, and positive products of the outer normals with the edges at the tip. The numbers `c i` say where the lines from the tip to `x 3`, `x 4`, `x 5` pierce the plane of `x 0`, `x 1`, `x 2`.

- `Tip.numbers`, `Tip.guard_eq`, `Tip.view_eq`: the translation to the numbers of `MinimalityExtra.PiercingSumGuards`.
- `Tip.no_slide`: the test of `SixTestsForRightAnglesAtTheTip` in these numbers.
- `Tip.lt_sum`: the sum of the `c i` is larger than `2 / 5`. `MinimalityExtra.PiercingSumLarge` improves this to `3 / 4`.
- `Tip.rows`: the inequalities of `Rows`, if the sum is at most `3 / 4`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.PiercingSum

open Below TipPiercing RightAngledTipBounds

/-- The solids of this file: the type of the Septopert with all ten faces, positive products of the outer normals with the edges at the tip, and right angles there. -/
structure Tip (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (R c : Fin 3 → ℝ) : Prop where
  faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m
  coords : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)
  height : ∀ i, R i = ∑ j, q i j - 1
  pierce : ∀ i, c i = q i i / R i
  positive : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫
  perp : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ = 0
  not_rupert : ¬ IsLocallyRupert (Finset.univ.image x)

/-- The squared lengths of the edges at the tip. -/
noncomputable def len (x : Fin 7 → ℝ³) (l : Fin 3) : ℝ := ‖![x 0, x 1, x 2] l - x 6‖ ^ 2

/-- The numbers `(1 - q i j) / R i`. -/
noncomputable def gap (q : Fin 3 → Fin 3 → ℝ) (R : Fin 3 → ℝ) (i j : Fin 3) : ℝ := (1 - q i j) / R i

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {R c : Fin 3 → ℝ}

/-- One view with a guard, for a solid that is not locally Rupert. -/
theorem view_of_guard (T : Tip x q R c) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h0 : 0 < ⟪![x 0, x 1, x 2] i - x 6, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫)
    (h1 : 0 < ⟪![x 3, x 4, x 5] j - ![x 3, x 4, x 5] i, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫) : ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] j, ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k⟫ ≤ 0 := by
  obtain ⟨m, hm⟩ := T.faces {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  exact six (C := fun x _ => IsOuterNormal x {3, 4, 5} m → 0 < ⟪x 0 - x 6, x 4 - x 2⟫ → 0 < ⟪x 4 - x 3, x 4 - x 2⟫ → ⟪x 3 - x 1, x 4 - x 2⟫ ≤ 0)
    (fun {x} {_} {_} {_} {_} H P hN hh k0 k1 => by
      have e : ∀ a b, ⟪x a - x b, x 4 - x 2⟫ = ⟪x a - x 6, x 4 - x 2⟫ - ⟪x b - x 6, x 4 - x 2⟫ := fun a b => by rw [← inner_sub_left, sub_sub_sub_cancel_right]
      rw [e] at k1 ⊢
      exact sub_nonpos.2 (H.doubled P hN hh k0 (sub_pos.1 k1))) H (H.positive T.positive) T.not_rupert i j k hij hjk hik (top_perm hm i j k hij hjk hik) h0 h1

theorem Tip.height_pos (T : Tip x q R c) (i : Fin 3) : 0 < R i := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  rw [T.height]; exact H.nums.height i

theorem sum_vectors (F : Fin 3 → ℝ³) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ l, F l = F i + F j + F k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp; done) | (simp; abel)

section Order

variable (T : Tip x q R c) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
include T hij hjk hik

/-- The coordinates in terms of `R`, `c` and `gap`. -/
theorem Tip.numbers : q i i = R i * c i ∧ q i j = R i * (1 - c i + gap q R i k) ∧ q i j = 1 - R i * gap q R i j ∧ R i * (1 - c i + gap q R i k + gap q R i j) = 1 := by
  have h := T.height_pos i
  have s := T.height i
  rw [sum_three _ hij hjk hik] at s
  have a : R i * c i = q i i := by rw [T.pierce, mul_div_cancel₀ _ h.ne']
  have b : ∀ l, R i * gap q R i l = 1 - q i l := fun l => by rw [gap, mul_div_cancel₀ _ h.ne']
  have b1 := b j
  have b2 := b k
  exact ⟨a.symm, by linarith, by linarith, by linarith⟩

omit hij hjk hik in
theorem Tip.inner_basis (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b d a' b' d' : ℝ) :
    ⟪a • (![x 0, x 1, x 2] i - x 6) + b • (![x 0, x 1, x 2] j - x 6) + d • (![x 0, x 1, x 2] k - x 6), a' • (![x 0, x 1, x 2] i - x 6) + b' • (![x 0, x 1, x 2] j - x 6) + d' • (![x 0, x 1, x 2] k - x 6)⟫ =
      a * a' * len x i + b * b' * len x j + d * d' * len x k := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, T.perp i j hij, T.perp j i hij.symm, T.perp j k hjk, T.perp k j hjk.symm, T.perp i k hik, T.perp k i hik.symm, real_inner_self_eq_norm_sq, len]
  ring

theorem Tip.vectors : ![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j = (q i i - q j i) • (![x 0, x 1, x 2] i - x 6) + (q i j - q j j) • (![x 0, x 1, x 2] j - x 6) + (q i k - q j k) • (![x 0, x 1, x 2] k - x 6) ∧
    ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k = q i i • (![x 0, x 1, x 2] i - x 6) + q i j • (![x 0, x 1, x 2] j - x 6) + (q i k - 1) • (![x 0, x 1, x 2] k - x 6) ∧
    ![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i = (q j i - 1) • (![x 0, x 1, x 2] i - x 6) + q j j • (![x 0, x 1, x 2] j - x 6) + q j k • (![x 0, x 1, x 2] k - x 6) ∧
    ![x 0, x 1, x 2] j - x 6 = (0 : ℝ) • (![x 0, x 1, x 2] i - x 6) + (1 : ℝ) • (![x 0, x 1, x 2] j - x 6) + (0 : ℝ) • (![x 0, x 1, x 2] k - x 6) := by
  have a := T.coords i
  have b := T.coords j
  rw [sum_vectors _ hij hjk hik] at a b
  refine ⟨?_, ?_, ?_, by module⟩
  · rw [← sub_sub_sub_cancel_right _ _ (x 6), a, b]; module
  · rw [← sub_sub_sub_cancel_right _ _ (x 6), a]; module
  · rw [← sub_sub_sub_cancel_right _ _ (x 6), b]; module

/-- The geometric meaning of `guard`. -/
theorem Tip.guard_eq : ⟪![x 3, x 4, x 5] i - ![x 3, x 4, x 5] j, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ = R i ^ 2 * R j * guard c (len x) (gap q R) i j k := by
  obtain ⟨v1, v2, -, -⟩ := T.vectors hij hjk hik
  rw [v1, v2, T.inner_basis hij hjk hik, guard]
  obtain ⟨a1, a2, -, a4⟩ := T.numbers hij hjk hik
  obtain ⟨-, -, b3, -⟩ := T.numbers hik hjk.symm hij
  obtain ⟨c1, c2, -, c4⟩ := T.numbers hij.symm hik hjk
  obtain ⟨-, -, d3, -⟩ := T.numbers hjk hik.symm hij.symm
  rw [a1, a2, b3, c1, c2, d3]
  linear_combination -(R i ^ 2 * (len x i * c i ^ 2 + len x j * (1 - c i + gap q R i k) ^ 2 + len x k * gap q R i k ^ 2)) * c4 +
    R i * R j * (len x i * c i * (1 - c j + gap q R j k) + len x j * (1 - c i + gap q R i k) * c j + len x k * gap q R i k * gap q R j k) * a4

/-- The geometric meaning of `view`. -/
theorem Tip.view_eq : ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k⟫ = -(R i * R j * view c (len x) (gap q R) i j k) := by
  obtain ⟨-, v2, v3, -⟩ := T.vectors hij hjk hik
  rw [v3, v2, T.inner_basis hij hjk hik, view]
  obtain ⟨a1, a2, -, -⟩ := T.numbers hij hjk hik
  obtain ⟨-, -, b3, -⟩ := T.numbers hik hjk.symm hij
  obtain ⟨c1, -, c3, -⟩ := T.numbers hij.symm hik hjk
  obtain ⟨-, d2, -, -⟩ := T.numbers hjk hik.symm hij.symm
  rw [a1, a2, b3, c1, c3, d2]
  ring

omit hij hjk hik in
theorem Tip.coord_lt : q i j < 1 := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  exact (TipLengths.all_coordinates H (H.positive T.positive) i j).2

omit hij hjk hik in
theorem Tip.gap_pos : 0 < gap q R i j := div_pos (sub_pos.2 (T.coord_lt)) (T.height_pos i)

theorem Tip.view_nonneg (h : 0 < guard c (len x) (gap q R) i j k) : 0 ≤ view c (len x) (gap q R) i j k := by
  have r := T.height_pos i
  have r' := T.height_pos j
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  have key := view_of_guard T hij.symm hik hjk (by
      obtain ⟨-, v2, -, v4⟩ := T.vectors hij hjk hik
      have e := T.inner_basis hij hjk hik 0 1 0 (q i i) (q i j) (q i k - 1)
      rw [← v4] at e
      rw [v2, e]
      have := mul_pos (H.nums.pos i j) (length_pos H (W := len x) (fun _ => rfl) j)
      linarith) (by rw [T.guard_eq hij hjk hik]; positivity)
  rw [T.view_eq hij hjk hik] at key
  exact of_mul (mul_pos r r') (by linarith)

end Order

theorem Tip.length_pos (T : Tip x q R c) (l : Fin 3) : 0 < len x l := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  exact Below.length_pos H (fun _ => rfl) l

theorem Tip.gap_le (T : Tip x q R c) (i j : Fin 3) (h : i ≠ j) : gap q R i j ≤ c i := by
  rw [gap, T.pierce]
  exact div_le_div_of_nonneg_right (by linarith [altitudesForCoordinatesBelowOne x q T.faces T.coords (fun _ _ _ => T.coord_lt) T.perp T.not_rupert i j h]) (T.height_pos i).le

theorem Tip.lengths (T : Tip x q R c) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : len x i * c i ≤ len x k * (1 - c i - c j) :=
  (piercingNumbersAndLengthsForCoordinatesBelowOne x q R c (len x) (nine T.faces) T.coords T.height T.pierce (fun _ _ _ => T.coord_lt) T.perp (fun _ => rfl) T.not_rupert i j k hij hjk hik).1

/-- A product of an outer normal with an edge, by the rule of Cramer. -/
theorem Tip.normal (T : Tip x q R c) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : gap q R i k * c j < gap q R j k * (1 - c i + gap q R i k) := by
  obtain ⟨t, f, g, H⟩ := exists_solid (nine T.faces) T.coords
  have ri := T.height_pos i
  have rj := T.height_pos j
  have b0 : 0 < prod x g k i := by
    have h := T.positive _ (by fin_cases k <;> decide) (g k) (face_normal H k)
    rw [prod]
    fin_cases i
    exacts [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
  have e1 := H.nums.row hik.symm hij hjk.symm
  have e2 := H.nums.row hjk.symm hij.symm hik.symm
  obtain ⟨a1, a2, -, -⟩ := T.numbers hij hjk hik
  obtain ⟨-, -, b3, -⟩ := T.numbers hik hjk.symm hij
  obtain ⟨c1, c2, -, -⟩ := T.numbers hij.symm hik hjk
  obtain ⟨-, -, d3, -⟩ := T.numbers hjk hik.symm hij.symm
  rw [a1, a2, b3] at e1
  rw [c1, c2, d3] at e2
  have gi := T.gap_pos (i := i) (j := k)
  have gj := T.gap_pos (i := j) (j := k)
  have ci := gi.trans_le (T.gap_le i k hik)
  have cj := gj.trans_le (T.gap_le j k hjk)
  have two : 0 < 1 - c i - c j := pos_of_mul_pos_right ((mul_pos (T.length_pos i) ci).trans_le (T.lengths i j k hij hjk hik)) (T.length_pos k).le
  have det : 0 < (1 - c i + gap q R i k) * (1 - c j + gap q R j k) - c i * c j := by
    linarith [mul_pos gi gj, mul_pos gi (by linarith : 0 < 1 - c j), mul_pos gj (by linarith : 0 < 1 - c i)]
  have e1' : c i * prod x g k i + (1 - c i + gap q R i k) * prod x g k j = gap q R i k := mul_left_cancel₀ ri.ne' (by linarith)
  have e2' : (1 - c j + gap q R j k) * prod x g k i + c j * prod x g k j = gap q R j k := mul_left_cancel₀ rj.ne' (by linarith)
  have := mul_pos b0 det
  linear_combination this - c j * e1' + (1 - c i + gap q R i k) * e2'

/-- The slide of two sides does not succeed. -/
theorem Tip.no_slide (T : Tip x q R c) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (S : Slide c (len x) (gap q R) r i j k) : False := by
  obtain ⟨s1, s2, s3, s4⟩ := S
  obtain ⟨a1, a2, a3, -⟩ := T.numbers hij hjk hik
  obtain ⟨-, -, b3, -⟩ := T.numbers hik hjk.symm hij
  obtain ⟨c1, c2, -, -⟩ := T.numbers hij.symm hik hjk
  obtain ⟨-, -, d3, -⟩ := T.numbers hjk hik.symm hij.symm
  have ri := T.height_pos i
  have rj := T.height_pos j
  have wj := T.length_pos j
  obtain ⟨t, ht⟩ : ∃ t, t = r * len x i / len x j := ⟨_, rfl⟩
  have e : r * len x i = len x j * t := by rw [ht, mul_div_cancel₀ _ wj.ne']
  rw [e] at s1 s2 s3 s4
  have k1 : gap q R i k < 1 - c i + gap q R i k - t * c i := lt_of_mul_lt_mul_left (by linarith) wj.le
  have k2 : t * gap q R j k < t * (1 - c j + gap q R j k) - c j := lt_of_mul_lt_mul_left (by linarith) wj.le
  refine T.not_rupert (sixTestsForRightAnglesAtTheTip x q (nine T.faces) T.coords T.positive T.perp i j k hij hjk hik (len x) t r _ _ (fun _ => rfl) r0 r1 ht rfl rfl ?_ ?_ ?_ ?_)
  · rw [b3, a1, a2]; linarith [mul_lt_mul_of_pos_left k1 ri]
  · rw [d3, c1, c2]; linarith [mul_lt_mul_of_pos_left k2 rj]
  · rw [d3, c1, c2]; linarith [mul_lt_mul_of_pos_left s3 (mul_pos rj rj)]
  · have a5 : q i i + q i j - 1 = R i * (c i - gap q R i j) := by rw [a3, a1]; ring
    rw [a5, d3, b3, c1, c2, a1, a2]
    linarith [mul_lt_mul_of_pos_left s4 (mul_pos (mul_pos ri ri) (mul_pos rj rj))]

theorem Tip.lt_sum (T : Tip x q R c) : 2 / 5 < c 0 + c 1 + c 2 := by
  by_contra! S
  obtain ⟨i, j, k, hij, hjk, hik, l1, l2⟩ : ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ len x j ≤ len x i ∧ len x k ≤ len x j := by
    rcases le_total (len x 0) (len x 1) with a | a <;> rcases le_total (len x 1) (len x 2) with b | b <;> rcases le_total (len x 0) (len x 2) with d | d
    · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩
    · exact ⟨2, 1, 0, by decide, by decide, by decide, b, a⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, b, d⟩
    · exact ⟨1, 0, 2, by decide, by decide, by decide, a, d⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, d, a⟩
    · exact ⟨0, 2, 1, by decide, by decide, by decide, d, b⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, a, b⟩
  exact T.no_slide (by norm_num) (by norm_num) hij hjk hik (exists_slide T.length_pos (fun _ _ _ => T.gap_pos) T.gap_le S (fun _ _ _ a b d h => T.view_nonneg a b d h) hij hjk hik l1 l2)

/-- The inequalities of `Rows`. -/
theorem Tip.rows (T : Tip x q R c) (S : c 0 + c 1 + c 2 ≤ 3 / 4) : Rows c (len x) (gap q R) :=
  ⟨T.length_pos, fun _ _ _ => T.gap_pos, T.gap_le, T.lengths, T.normal, T.lt_sum.le, S⟩

end MinimalityExtra.PiercingSum
