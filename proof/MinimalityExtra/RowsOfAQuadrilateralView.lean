module

public import MinimalityExtra.TwoViewsWithAFreeNumber
public import MinimalityExtra.CappedOctahedron.Statements4

/-!
# Two linear rows from a quadrilateral view

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. Let `p l = x l - x 6` and
`x (3 + l) - x 6 = ∑ m, q l m • p m`, and let `i`, `j`, `k` be different.

- `height_row`: algebra, the height of `x j` is below the height of `x (3 + i)` in the direction `p i - a • p j`, for every `a ≥ 0`.
- `RowsOfAQuadrilateralViewWithAFreeNumber`, `LocallyByNegativeRowOfQuadrilateralView`: the two statements.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace RowsOfAQuadrilateralView

open TipPiercing Below AcuteBase OneWrongSign TwoViewsWithAFreeNumber

/-- **The height of `x j` is below the height of `x (3 + i)`.** `r`, `s`, `t` are the coordinates of `x (3 + i)`, the letters `X`, `Y` are
squared lengths, `U`, `V`, `W` negated scalar products at the tip, and `A` is the row of an altitude. -/
theorem height_row {r s t X Y U V W a : ℝ} (r0 : 0 ≤ r) (s1 : s < 1) (t0 : 0 ≤ t) (X0 : 0 < X) (Y0 : 0 < Y) (U0 : 0 ≤ U) (W0 : 0 ≤ W) (a0 : 0 ≤ a)
    (A : 0 ≤ (r + s - 1) * (X * Y - U ^ 2) - t * ((Y + U) * V + (X + U) * W)) :
    0 < r * X + (1 - s) * U - t * V + a * (r * U + (1 - s) * Y + t * W) := by
  have s0 : 0 < 1 - s := sub_pos.2 s1
  have h : 0 < r * X + (1 - s) * U - t * V := by
    refine pos_of_mul_pos_right (a := Y + U) ?_ (add_nonneg Y0.le U0)
    have k1 := mul_nonneg t0 (mul_nonneg (add_nonneg X0.le U0) W0)
    have k2 := mul_pos s0 (mul_pos X0 Y0)
    have k3 := mul_nonneg r0 (mul_nonneg X0.le U0)
    have k4 := mul_nonneg s0.le (mul_nonneg Y0.le U0)
    have k5 := mul_nonneg r0 (sq_nonneg U)
    linarith only [A, k1, k2, k3, k4, k5]
  exact add_pos_of_pos_of_nonneg h (mul_nonneg a0 (add_nonneg (add_nonneg (mul_nonneg r0 U0) (mul_nonneg s0.le Y0.le)) (mul_nonneg t0 W0)))

/-- An instance of the numbers of `height_row`. -/
example : (0 : ℝ) ≤ (1 / 2 + 1 / 2 - 1) * (1 * 1 - 0 ^ 2) - 1 / 2 * ((1 + 0) * 0 + (1 + 0) * 0) := by norm_num

theorem _root_.MinimalityExtra.rowsOfAQuadrilateralViewWithAFreeNumber : RowsOfAQuadrilateralViewWithAFreeNumber := by
  intro x q faces hq B hN i j k hij hjk hik G hG nj nk a a0 a1 a2
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  have eX : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] k = (![x 3, x 4, x 5] i - x 6) - p k := by
    rw [hp, sub_sub_sub_cancel_right]
  rw [eX]
  simp only [← hp] at nj nk a1 a2 ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = ![x 3, x 4, x 5] i - x 6 := ⟨_, rfl⟩
  rw [← hX]
  -- the views inside the interval
  have inner_views : ∀ b : ℝ, 0 < b → b * ⟪G j, p j⟫ ≤ ⟪G j, p i⟫ → b * ⟪G k, p j⟫ < ⟪G k, p i⟫ → 0 ≤ ⟪p i - b • p j, X - p k⟫ := by
    intro b b0 b1 b2
    by_contra! neg
    obtain ⟨A, -, X0, Y0, U0, -, W0⟩ := row_altitude x q faces hq B hN i j k hij hjk hik p hp (G j) (hG j) nj.le _ _ _ _ _ rfl rfl rfl rfl rfl
    obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten faces) hq
    have N := H.nums
    have c := hq i
    rw [sum_three' _ hij hjk hik] at c
    simp only [← hp, ← hX] at c
    have T := height_row (N.pos i i).le (B i j hij) (N.pos i k).le X0 Y0 U0 W0 b0.le A
    have e : ⟪p i - b • p j, X - p j⟫ = q i i * ⟪p i, p i⟫ + (1 - q i j) * -⟪p i, p j⟫ - q i k * -⟪p i, p k⟫
        + b * (q i i * -⟪p i, p j⟫ + (1 - q i j) * ⟪p j, p j⟫ + q i k * -⟪p j, p k⟫) := by
      rw [c]
      simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (p i) (p j)]
      ring
    rw [← e] at T
    refine hN (locallyByQuadrilateralViewWithFreeNumber x q (nine_of_ten faces) hq i j k hij hjk hik b 0 b0 le_rfl
      (p i - b • p j) (by rw [zero_smul, sub_zero, hp, hp]) G hG ?_ ?_ ?_ ?_)
    · rw [inner_sub_right, real_inner_smul_right]; exact sub_nonneg.2 b1
    · rw [inner_sub_right, real_inner_smul_right]; exact sub_pos.2 b2
    · rw [← hp, ← hX, real_inner_comm (p i - b • p j) (p j), real_inner_comm (p i - b • p j) X]
      rw [inner_sub_right] at T
      exact sub_pos.1 T
    · rw [← hp, ← hX, real_inner_comm (p i - b • p j) (p k), real_inner_comm (p i - b • p j) X]
      rw [inner_sub_right] at neg
      exact sub_neg.1 neg
  -- the ends, by continuity
  have gj : 0 < ⟪G j, p j⟫ := by
    rw [hp]; exact (MinimalityExtra.Below.exists_solid_with (nine_of_ten faces) hq j (hG j)).1
  obtain ⟨d, hd⟩ : ∃ d, d = |⟪G k, p j⟫| + 1 := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  obtain ⟨m, hm⟩ : ∃ m, m = min (⟪G j, p i⟫ / ⟪G j, p j⟫) (⟪G k, p i⟫ / (2 * d)) := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ lt_min (div_pos nj gj) (div_pos nk (mul_pos two_pos d0))
  have m1 : m * ⟪G j, p j⟫ ≤ ⟪G j, p i⟫ := (le_div_iff₀ gj).1 (hm ▸ min_le_left _ _)
  have m2 : m * ⟪G k, p j⟫ < ⟪G k, p i⟫ := by
    have h : m * (2 * d) ≤ ⟪G k, p i⟫ := (le_div_iff₀ (mul_pos two_pos d0)).1 (hm ▸ min_le_right _ _)
    have h' : m * ⟪G k, p j⟫ ≤ m * d := mul_le_mul_of_nonneg_left (by linarith only [hd, le_abs_self ⟪G k, p j⟫]) m0.le
    linarith only [h, h', mul_pos m0 d0]
  have Fm := inner_views m m0 m1 m2
  by_contra! Fa
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, ∀ b, F b = ⟪p i - b • p j, X - p k⟫ := ⟨_, fun _ => rfl⟩
  rw [← hF] at Fa Fm
  obtain ⟨D, hD⟩ : ∃ D, D = F m - F a := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith only [hD, Fm, Fa]
  obtain ⟨e, he⟩ : ∃ e, e = -F a / (D + 1) := ⟨_, rfl⟩
  have D1 : 0 < D + 1 := add_pos D0 one_pos
  have e0 : 0 < e := he ▸ div_pos (neg_pos.2 Fa) D1
  have e1 : e < 1 := by rw [he, div_lt_one D1]; linarith only [hD, Fm]
  have eD : e * (D + 1) = -F a := by rw [he, div_mul_cancel₀ _ D1.ne']
  have e1' : 0 < 1 - e := sub_pos.2 e1
  have lin : F ((1 - e) * a + e * m) = (1 - e) * F a + e * F m := by
    simp only [hF, inner_sub_left, real_inner_smul_left]; ring
  have := inner_views ((1 - e) * a + e * m) (add_pos_of_nonneg_of_pos (mul_nonneg e1'.le a0) (mul_pos e0 m0))
    (by
      have h1 := mul_le_mul_of_nonneg_left a1 e1'.le
      have h2 := mul_le_mul_of_nonneg_left m1 e0.le
      linear_combination h1 + h2)
    (by
      have h1 := mul_le_mul_of_nonneg_left a2 e1'.le
      have h2 := mul_lt_mul_of_pos_left m2 e0
      linear_combination h1 + h2)
  rw [← hF, lin] at this
  have : (1 - e) * F a + e * F m = -e := by linear_combination eD - e * hD
  linarith

theorem _root_.MinimalityExtra.locallyByNegativeRowOfQuadrilateralView : LocallyByNegativeRowOfQuadrilateralView := by
  intro x q faces hq B i j k hij hjk hik G hG nj nk a a0 a1 a2 neg
  by_contra hN
  exact not_le.2 neg (rowsOfAQuadrilateralViewWithAFreeNumber x q faces hq B hN i j k hij hjk hik G hG nj nk a a0 a1 a2)

/-! ## The example -/

/-- The solid of the example. -/
noncomputable def rowExample : Fin 7 → ℝ³ := ![!₂[27/10, 0, 0], !₂[0, 13/10, 0], !₂[0, 0, 1], !₂[27/200, 156/125, 19/20], !₂[2673/1000, 91/200, 7/10], !₂[2673/1000, 143/250, 3/5], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def rowExampleq : Fin 3 → Fin 3 → ℝ := ![![1/20, 24/25, 19/20], ![99/100, 7/20, 7/10], ![99/100, 11/25, 3/5]]

/-- Its normals of the faces with one of `x 0`, `x 1`, `x 2`. -/
noncomputable def rowExampleG : Fin 3 → ℝ³ := ![!₂[637/5000, 27/10000, 3159/1000000], !₂[1651/2500, 49167/20000, 10179/250000], !₂[7033/20000, 1863/20000, 3274479/1000000]]

theorem rowExample_normals (l : Fin 3) : IsOuterNormal rowExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (rowExampleG l) := by
  intro i hi j
  fin_cases l <;> fin_cases hi <;> fin_cases j <;> simp [rowExample, rowExampleG, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem rowExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal rowExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-13/10, 0, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[0, -27/10, 0], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[0, 0, -351/100], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[-1183/1000, 27/200, 351/2000], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[91/200, -1863/1000, 2457/2000], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[39/50, 81/50, -15093/10000], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact ⟨_, rowExample_normals 0⟩
  · exact ⟨_, rowExample_normals 1⟩
  · exact ⟨_, rowExample_normals 2⟩
  · refine ⟨!₂[2171/20000, 1269/5000, 148473/500000], fun i hi j => ?_⟩
    fin_cases hi <;> fin_cases j <;> simp [rowExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem rowExample_coordinates (i : Fin 3) : ![rowExample 3, rowExample 4, rowExample 5] i - rowExample 6 = ∑ j, rowExampleq i j • (![rowExample 0, rowExample 1, rowExample 2] j - rowExample 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [rowExample, rowExampleq, Fin.sum_univ_three] <;> norm_num

/-- All hypotheses of `LocallyByNegativeRowOfQuadrilateralView` hold, with `i = 0`, `j = 1`, `k = 2` and `a = 127/230`. -/
example : IsLocallyRupert (Finset.univ.image rowExample) := by
  refine locallyByNegativeRowOfQuadrilateralView rowExample rowExampleq rowExample_faces rowExample_coordinates ?_ 0 1 2
    (by decide) (by decide) (by decide) rowExampleG rowExample_normals ?_ ?_ (127/230) (by norm_num) ?_ ?_ ?_
  · intro i l h
    fin_cases i <;> fin_cases l <;> first
    | exact absurd rfl h
    | (simp [rowExampleq]; norm_num)
  all_goals simp [rowExample, rowExampleG, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end RowsOfAQuadrilateralView

end MinimalityExtra
