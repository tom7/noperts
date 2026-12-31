module

public import MinimalityExtra.OneWrongSignShapeBound
public import MinimalityExtra.PentagonFromABaseVertexToACapVertex

/-!
# One wrong sign for the type of the Septopert: a test with four rows

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. `P l = x l - x 6` and
`Q a = x (3 + a) - x 6`, with `Q a = ∑ b, q a b • P b`. For different `i`, `j`, `k` write `I, J, K = P i, P j, P k` and `E = (Q k - J) / q k i`.

- `key_row`: algebra, `(K + s J) · E ≥ 0` from the view through two piercing points and one row of an altitude.
- `ratio_pos`: algebra, `s > 0`.
- `four_rows_contradiction`: algebra, the two rows of the pentagons against the key row.
- `locallyRupertByFourRowsAtTheTip`: the statement `LocallyRupertByFourRowsAtTheTip` of `MinimalityExtra`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignFourRows

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignShapeBound

/-- **The key row.** `a`, `b`, `c` are `-I · J`, `-I · K`, `-J · K`, and `D`, `F` are `J · J`, `K · K`; `E = I + Q K + δ (K - J)`. The conclusion is
`(K + s J) · E ≥ 0`. -/
theorem key_row {α β Q δ s a b c D F : ℝ} (α0 : 0 ≤ α) (β0 : 0 < β) (Q0 : 0 ≤ Q) (δ0 : 0 ≤ δ) (s0 : 0 ≤ s) (hs : s * (1 - α - β) = β - α * Q)
    (b0 : 0 ≤ b) (c0 : 0 ≤ c) (view : 0 ≤ β * (-c - D) + α * (-b + a) + (1 - α - β) * (F + c)) (row : 0 ≤ -b + Q * F - s * a - s * Q * c) :
    0 ≤ (-b + Q * F + δ * (F + c)) + s * (-a - Q * c + δ * (-c - D)) := by
  have key : 0 ≤ β * (F + (1 - s) * c - s * D) := by
    have e : β * (F + (1 - s) * c - s * D) = s * (β * (-c - D) + α * (-b + a) + (1 - α - β) * (F + c)) + α * (-b + Q * F - s * a - s * Q * c)
        + α * (s + 1) * (b + Q * c) := by
      linear_combination (-(F + c)) * hs
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg s0 view) (mul_nonneg α0 row))
      (mul_nonneg (mul_nonneg α0 (add_nonneg s0 zero_le_one)) (add_nonneg b0 (mul_nonneg Q0 c0)))
  have W := mul_nonneg δ0 (nonneg_of_mul_nonneg_right key β0)
  linear_combination row + W

/-- **The number `s` of the four rows is positive.** `a`, `b`, `d` are `q j i`, `q j k`, `q j j`, and `c`, `e` are the piercing coefficients of `i`, `j`.
The row of the second pentagon gives `Q ≤ (b + d - 1) / a`. -/
theorem ratio_pos {a b d Q c e : ℝ} (a0 : 0 < a) (b1 : b < 1) (R : 0 < a + d + b - 1) (hc : c < 1 - e) (e0 : 0 < e) (c0 : 0 < c)
    (he : e = d / (a + d + b - 1)) (hQ : Q ≤ (b + d - 1) / a) : c * Q < e := by
  rcases le_or_gt Q 0 with h | h
  · exact (mul_nonpos_of_nonneg_of_nonpos c0.le h).trans_lt e0
  refine (mul_lt_mul_of_pos_right hc h).trans_le ((mul_le_mul_of_nonneg_left hQ (c0.trans hc).le).trans ?_)
  have er : 1 - e = (a + b - 1) / (a + d + b - 1) := by rw [he, one_sub_div R.ne']; ring_nf
  rw [er, he, div_mul_div_comm, div_le_div_iff₀ (mul_pos R a0) R]
  have k := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 b1.le) (mul_nonneg R.le R.le)
  linear_combination k

/-- **The two rows of the pentagons against the key row.** `p`, `n`, `r` are `I · E`, `-J · E`, `K · E`. -/
theorem four_rows_contradiction {u x z G l s d p n r : ℝ} (u0 : 0 ≤ u) (x0 : 0 ≤ x) (d0 : 0 ≤ d) (G0 : 0 ≤ G) (s0 : 0 < s) (n0 : 0 < n)
    (hd : d = (1 - G) * z) (shape : G * (x + s * l - u * z) < u * (s - z)) (key : s * n ≤ r) (rowO : r ≤ G * p + d * n) (rowT : u * p ≤ x * n + l * r) : False := by
  have lt : u * d + G * x < (u - G * l) * s := by
    rw [hd]
    linear_combination shape
  have pos : 0 < u - G * l :=
    pos_of_mul_pos_left ((add_nonneg (mul_nonneg u0 d0) (mul_nonneg G0 x0)).trans_lt lt) s0.le
  have h1 := mul_le_mul_of_nonneg_left rowO u0
  have h2 := mul_le_mul_of_nonneg_left rowT G0
  have h3 := mul_le_mul_of_nonneg_left key pos.le
  have h4 := mul_lt_mul_of_pos_right lt n0
  linarith only [h1, h2, h3, h4]

/-- Numbers that satisfy the hypotheses of `key_row`, and those of `four_rows_contradiction` apart from the last row. -/
example : (1 / 4 : ℝ) + 1 / 4 < 1 ∧ (1 / 2 : ℝ) * (1 - 1 / 4 - 1 / 4) = 1 / 4 - 1 / 4 * 0 ∧ (0 : ℝ) ≤ 1 / 4 * (-0 - 1) + 1 / 4 * (-0 + 0) + (1 - 1 / 4 - 1 / 4) * (1 + 0)
    ∧ (0 : ℝ) ≤ -0 + 0 * 1 - 1 / 2 * 0 - 1 / 2 * 0 * 0 ∧ (0 : ℝ) * (1 + 1 * 0 - 1 * 0) < 1 * (1 - 0) ∧ (1 : ℝ) * 1 ≤ 1 := by norm_num

theorem _root_.MinimalityExtra.locallyRupertByFourRowsAtTheTip : LocallyRupertByFourRowsAtTheTip := by
  intro x q faces hq below i j k hij hjk hik F H hF hH Fk Fj Hk m ⟨m1, al, rowA, rowO, shape⟩
  by_contra hN
  obtain ⟨M, hM⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (by fin_cases i <;> decide)
  obtain ⟨G, S, -, geF, -⟩ := signs faces hq below hij hjk hik hM hF hH
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have αβ : 0 < 1 - c i - c j := by linarith only [csum, ck]
  have qik := N.pos i k
  have qjk := N.pos j k
  have qki := N.pos k i
  -- the letters
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = q j j / (q j i + q j k - 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q j i) / q j k := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = m / q i k - 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (c j - c i * Q) / (1 - c i - c j) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = q j j / q j k := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (1 - q k j) / q k i := ⟨_, rfl⟩
  have main := shape c cv u X z g l Q s hu hX hz hg hl hQ hs
  have Rj : 0 < q j i + q j k - 1 := by
    have e : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
    have Rj' := e ▸ N.height j
    have h : c j < 1 := by linarith only [csum, ci, ck]
    rw [cv, e, div_lt_one Rj'] at h
    linarith only [h]
  have Fk' : 0 ≤ ⟪G j, P x k⟫ := geF _ Fk
  have Q0 : 0 ≤ Q := by
    refine hQ ▸ div_nonneg (sub_nonneg.2 ?_) qki.le
    by_contra t
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm (not_le.1 t) (G j)
      (S.normal j) (.inl Fk'))
  have s0 : 0 < s := by
    have e : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
    have qji := N.pos j i
    have Qle : Q ≤ (q j k + q j j - 1) / q j i := by
      rw [hQ, div_le_div_iff₀ qki qji]; linear_combination rowO
    rw [hs]
    exact div_pos (sub_pos.2 (ratio_pos qji (below j k hjk) (e ▸ N.height j) (by linarith only [csum, ck]) cj ci (by rw [cv, e]) Qle)) αβ
  have es : s * (1 - c i - c j) = c j - c i * Q := by rw [hs, div_mul_cancel₀ _ αβ.ne']
  -- the view through two piercing points and the row of an altitude
  have V := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten faces) hq
    (fun _ => rfl) cv below hN j i k hij.symm hik hjk _ rfl
  change ⟪P x j, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ ≤ ⟪P x k, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ at V
  have R := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q faces hq below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
      c cv H F hH hF Q (.inl ⟨Fk, by rw [hQ, div_mul_cancel₀ _ qki.ne']⟩) 0 (1 / s)
      (.inl (by rw [zero_mul]; exact ck.le)) (div_nonneg zero_le_one s0.le)
      (.inr (by rw [one_div_mul_eq_div, le_div_iff₀ s0]; exact (by linear_combination es)))).2
  change -⟪P x j, P x i⟫ + Q * -⟪P x k, P x j⟫ ≤ 1 / s * (Q * ⟪P x k, P x k⟫ - -⟪P x k, P x i⟫) at R
  rw [one_div_mul_eq_div, le_div_iff₀ s0] at R
  -- the two pentagons
  have T := pentagonFromABaseVertexToACapVertex x q faces hq i k j hik hjk.symm hij (below i k hik) (below k j hjk.symm)
    H hH _ rfl Hk m m1 al rowA
  have O := pentagonFromABaseVertexToACapVertexWithoutFactor x q faces hq k j i hjk.symm hij.symm hik.symm (below k j hjk.symm)
    (below j i hij.symm) F hF _ rfl Fj rowO
  replace T := T.resolve_right hN
  replace O := O.resolve_right hN
  -- the vector `E`
  obtain ⟨E, hE⟩ : ∃ E, E = P x i + Q • P x k + δ • (P x k - P x j) := ⟨_, rfl⟩
  have eQk : TwoShears.Q x k = q k i • E + P x j := by
    have a : q k i * Q = q k k + q k j - 1 := by rw [hQ, mul_div_cancel₀ _ qki.ne']
    have b : q k i * δ = 1 - q k j := by rw [hδ, mul_div_cancel₀ _ qki.ne']
    rw [Q_expand S k hik.symm hij hjk.symm, hE, smul_add, smul_add, smul_smul, smul_smul, a, b]
    module
  have eT : m • P x k - TwoShears.Q x i = q i k • (l • P x k - u • P x i - X • P x j) := by
    have a : q i k * u = q i i := by rw [hu, mul_div_cancel₀ _ qik.ne']
    have b : q i k * X = q i j := by rw [hX, mul_div_cancel₀ _ qik.ne']
    have e : q i k * l = m - q i k := by rw [hl, mul_sub, mul_div_cancel₀ _ qik.ne', mul_one]
    rw [Q_expand S i hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, a, b, e]
    module
  have eY : TwoShears.Q x j - P x i = (-q j k) • (g • P x i - d • P x j - P x k) := by
    have a : q j k * g = 1 - q j i := by rw [hg, mul_div_cancel₀ _ qjk.ne']
    have b : q j k * d = q j j := by rw [hd, mul_div_cancel₀ _ qjk.ne']
    rw [Q_expand S j hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, neg_mul, a, neg_mul, b]
    module
  have eOb : P x j - TwoShears.Q x k = (-q k i) • E := by rw [eQk]; module
  rw [← Q_sub_P] at T O
  change 0 ≤ ⟪TwoShears.Q x k - P x j, m • P x k - TwoShears.Q x i⟫ at T
  change 0 ≤ ⟪TwoShears.Q x j - P x i, P x j - TwoShears.Q x k⟫ at O
  rw [eT, eQk, add_sub_cancel_right, real_inner_smul_left, real_inner_smul_right] at T
  rw [eY, eOb, real_inner_smul_left, real_inner_smul_right] at O
  have T' := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right T qki) qik
  have O' : 0 ≤ ⟪g • P x i - d • P x j - P x k, E⟫ := by
    have h : 0 ≤ q j k * q k i * ⟪g • P x i - d • P x j - P x k, E⟫ := by linear_combination O
    exact nonneg_of_mul_nonneg_right h (mul_pos qjk qki)
  -- in the numbers of the tip
  have a0 := S.acute hN i j hij
  have b0 := S.acute hN i k hik
  have c0 := S.acute hN j k hjk
  have D0 : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
  have ji := real_inner_comm (P x i) (P x j)
  have ki := real_inner_comm (P x i) (P x k)
  have kj := real_inner_comm (P x j) (P x k)
  have eJ : ⟪P x j, E⟫ = ⟪P x i, P x j⟫ + Q * ⟪P x j, P x k⟫ + δ * (⟪P x j, P x k⟫ - ⟪P x j, P x j⟫) := by
    rw [hE]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ji]
  have eK : ⟪P x k, E⟫ = ⟪P x i, P x k⟫ + Q * ⟪P x k, P x k⟫ + δ * (⟪P x k, P x k⟫ - ⟪P x j, P x k⟫) := by
    rw [hE]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ki, kj]
  simp only [inner_sub_right, real_inner_smul_right, real_inner_comm (P x i) E, real_inner_comm (P x j) E, real_inner_comm (P x k) E] at T'
  simp only [inner_sub_left, real_inner_smul_left] at O'
  have δ0 : 0 < δ := hδ ▸ div_pos (sub_pos.2 (below k j hjk.symm)) qki
  have n0 : 0 < -⟪P x j, E⟫ := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos Q0 c0
    have h2 := mul_neg_of_pos_of_neg δ0 (show ⟪P x j, P x k⟫ - ⟪P x j, P x j⟫ < 0 by linarith only [c0, D0])
    linarith only [eJ, a0, h1, h2]
  simp only [inner_add_right, real_inner_smul_right, ji, ki, kj] at V R
  have view : 0 ≤ c j * (- -⟪P x j, P x k⟫ - ⟪P x j, P x j⟫) + c i * (- -⟪P x i, P x k⟫ + -⟪P x i, P x j⟫)
      + (1 - c i - c j) * (⟪P x k, P x k⟫ + -⟪P x j, P x k⟫) := by linear_combination V
  have row : 0 ≤ - -⟪P x i, P x k⟫ + Q * ⟪P x k, P x k⟫ - s * -⟪P x i, P x j⟫ - s * Q * -⟪P x j, P x k⟫ := by linear_combination R
  have key := key_row ci.le cj Q0 δ0.le s0.le (by linear_combination es) (neg_nonneg.2 b0) (neg_nonneg.2 c0) view row
  have key' : s * -⟪P x j, E⟫ ≤ ⟪P x k, E⟫ := by rw [eJ, eK]; linear_combination key
  have edg : d = (1 - g) * z := by
    have h1 := qjk.ne'
    have h2 := Rj.ne'
    rw [hd, hg, hz]
    field_simp
    ring
  have u0 : 0 ≤ u := hu ▸ (div_pos (N.pos i i) qik).le
  have X0 : 0 ≤ X := hX ▸ (div_pos (N.pos i j) qik).le
  have d0 : 0 ≤ d := hd ▸ (div_pos (N.pos j j) qjk).le
  have g0 : 0 ≤ g := hg ▸ (div_pos (sub_pos.2 (below j i hij.symm)) qjk).le
  refine four_rows_contradiction (p := ⟪P x i, E⟫) u0 X0 d0 g0 s0 n0 edg main key' ?_ ?_
  · linear_combination O'
  · linear_combination T'

/-! ## The example -/

/-- The solid of the example: right angles at the tip, one wrong sign (the normal of the face with only `x 3` next to the tip has a negative product with `x 1`). -/
noncomputable def exampleSolid : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[6/13, 11/13, 10/13], !₂[10/11, 34/55, 9/11], !₂[200/201, 66/67, 10/201], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def exampleq : Fin 3 → Fin 3 → ℝ := ![![6/13, 11/13, 10/13], ![10/11, 34/55, 9/11], ![200/201, 66/67, 10/201]]

theorem example_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
    : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal exampleSolid t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  have key : ∀ (s : Finset (Fin 7)) (n : ℝ³), (∀ i ∈ s, ∀ j, (j ∈ s → ⟪n, exampleSolid j⟫ = ⟪n, exampleSolid i⟫) ∧ (j ∉ s → ⟪n, exampleSolid j⟫ < ⟪n, exampleSolid i⟫))
      → ∃ m, IsOuterNormal exampleSolid s m :=
    fun _ n h => ⟨n, h⟩
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ !₂[-1, 0, 0] fun i hi j => ?_
  on_goal 2 => refine key _ !₂[0, -1, 0] fun i hi j => ?_
  on_goal 3 => refine key _ !₂[0, 0, -1] fun i hi j => ?_
  on_goal 4 => refine key _ !₂[-4, 3, 3] fun i hi j => ?_
  on_goal 5 => refine key _ !₂[17, -20, 17] fun i hi j => ?_
  on_goal 6 => refine key _ !₂[10, 10, -197] fun i hi j => ?_
  on_goal 7 => refine key _ !₂[8570, -5, 956] fun i hi j => ?_
  on_goal 8 => refine key _ !₂[5, 970, 191] fun i hi j => ?_
  on_goal 9 => refine key _ !₂[4, 45, 173] fun i hi j => ?_
  on_goal 10 => refine key _ !₂[22595, 50030, 26414] fun i hi j => ?_
  all_goals
    fin_cases hi <;> fin_cases j <;> simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem example_coordinates (i : Fin 3) : ![exampleSolid 3, exampleSolid 4, exampleSolid 5] i - exampleSolid 6
    = ∑ j, exampleq i j • (![exampleSolid 0, exampleSolid 1, exampleSolid 2] j - exampleSolid 6) := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [exampleSolid, exampleq, Fin.sum_univ_three]

theorem example_entries (i l : Fin 3) (_h : i ≠ l) : exampleq i l < 1 := by
  fin_cases i <;> fin_cases l <;> simp [exampleq] <;> norm_num

/-- The shape conditions, with `i = 0`, `j = 1`, `k = 2` and the factor `34 / 25`. -/
theorem example_conditions : FourRowShapeConditions exampleq 0 1 2 (34/25) := by
  refine ⟨by norm_num, by norm_num [exampleq], by norm_num [exampleq], by norm_num [exampleq], fun c cv u x z G l Q s hu hx hz hG hl hQ hs => ?_⟩
  subst hu hx hz hG hl hQ hs
  rw [cv, cv]
  simp [exampleq, Fin.sum_univ_three]
  norm_num

/-- All hypotheses of `LocallyRupertByFourRowsAtTheTip` hold for this solid. -/
theorem example_rupert : IsLocallyRupert (Finset.univ.image exampleSolid) := by
  have hF : IsOuterNormal exampleSolid {1, 3, 5} !₂[5, 970, 191] := by
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  have hH : IsOuterNormal exampleSolid {2, 3, 4} !₂[4, 45, 173] := by
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  refine locallyRupertByFourRowsAtTheTip exampleSolid exampleq example_faces example_coordinates example_entries 0 1 2 (by decide) (by decide) (by decide)
    _ _ hF hH ?_ ?_ ?_ (34/25) example_conditions
  all_goals simp [exampleSolid, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end OneWrongSignFourRows

end MinimalityExtra
