module

public import MinimalityExtra.OneWrongSign
public import MinimalityExtra.CappedOctahedron.Statements3

/-!
# Three tests for the type of the Septopert with normals of both signs

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q i l < 1` for `i ≠ l`. The letters are as in `MinimalityExtra.OneWrongSign`.

- `pierce_row`: the row of a view through two piercing points, in the letters of the Gram matrix.
- `oneQuadrilateral_rows`: the rows that the two tests with one quadrilateral share.
- `first_test`, `second_test`: the arithmetic.
- `oneQuadrilateralForOneWrongSign`, `oneQuadrilateralSecondTestOneSign`: the two tests. No view has to be found.
- `tenRowsNextToAnEdgeForOneWrongSign`: the view next to an edge, with any proof of the two inequalities from ten rows.
- one example shape for each test.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.OneWrongSign

open TipPiercing Below AcuteBase

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ}

/-- The vertex `x (3 + a)` in the basis of the edges at the tip, for the order `i`, `j`, `k`. -/
theorem cap_expand (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6) (a i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ![x 3, x 4, x 5] a - x 6 = q a i • p i + q a j • p j + q a k • p k := by
  rw [hq a, sum_three' _ hij hjk hik]; simp only [hp]

/-- **The row of a view through two piercing points**, in the letters of the Gram matrix. -/
theorem pierce_row (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (R c : Fin 3 → ℝ) (hR : ∀ l, R l = ∑ m, q l m - 1) (hc : ∀ l, c l = q l l / R l)
    (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6) (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (X Z U V W : ℝ) (hX : X = ⟪p i, p i⟫) (hZ : Z = ⟪p k, p k⟫) (hU : U = -⟪p i, p j⟫) (hV : V = -⟪p i, p k⟫) (hW : W = -⟪p j, p k⟫) :
    0 ≤ (1 - c j - c k) * X - c j * U + (1 - c j - c k - c k) * V + c j * W - c k * Z := by
  obtain ⟨u, hu⟩ : ∃ u, u = c k • p k + c j • p j + (1 - c k - c j) • p i := ⟨_, rfl⟩
  have h := MinimalityExtra.viewThroughTwoPiercingPointsBelowOne x q R c (nine_of_ten faces) hq hR hc B hN k j i hjk.symm hij.symm hik.symm u
    (by rw [hu, hp, hp, hp])
  rw [← hp, ← hp, hu] at h
  have eki : ⟪p k, p i⟫ = -V := by rw [real_inner_comm, hV, neg_neg]
  have ekj : ⟪p k, p j⟫ = -W := by rw [real_inner_comm, hW, neg_neg]
  have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have eik : ⟪p i, p k⟫ = -V := by rw [hV, neg_neg]
  simp only [inner_add_right, real_inner_smul_right, eki, ekj, eij, eik, ← hX, ← hZ] at h
  linarith only [h]

/-- The numbers of a solid that is not locally Rupert, which the three theorems need. -/
theorem wrongSign_numbers (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    {G : Fin 3 → ℝ³} (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) {n : Fin 3 → Fin 3 → ℝ} (hn : ∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) (one : ∀ l, n l l = 1)
    {R c : Fin 3 → ℝ} (hR : ∀ l, R l = ∑ m, q l m - 1) (hc : ∀ l, c l = q l l / R l) :
    (∀ l m, 0 < q l m) ∧ (∀ l, 0 < R l) ∧ (∀ l, 0 < c l) ∧ (∀ l, c l * R l = q l l) ∧ (∀ l m, l ≠ m → n l m < 1) := by
  obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hn]; exact one l)
  have N := H.nums
  have Rp : ∀ l, 0 < R l := fun l => by rw [hR]; exact N.height l
  refine ⟨N.pos, Rp, fun l => by rw [hc]; exact div_pos (N.pos l l) (Rp l), fun l => by rw [hc, div_mul_cancel₀ _ (Rp l).ne'], fun l m h => by rw [hn]; exact N.below l m h⟩

/-- The common part of the two tests with one quadrilateral: the Gram matrix, the sum of the quadrilateral row and the row through two piercing points, and the bounds from the altitude in the face with the edges `k` and `i`. -/
theorem oneQuadrilateral_rows (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x))
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    {G : Fin 3 → ℝ³} (hG : ∀ l, IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (G l)) {n : Fin 3 → Fin 3 → ℝ} (hn : ∀ l m, n l m = ⟪G l, ![x 0, x 1, x 2] m - x 6⟫) (one : ∀ l, n l l = 1)
    {R c : Fin 3 → ℝ} (hR : ∀ l, R l = ∑ m, q l m - 1) (hc : ∀ l, c l = q l l / R l)
    {b : ℝ} (b0 : 0 < b) (b1 : b ≤ n i k) (b2 : b * n j i ≤ n j k) (njk : 0 < n j k)
    (p : Fin 3 → ℝ³) (hp : ∀ l, p l = ![x 0, x 1, x 2] l - x 6)
    {X Y Z U V W : ℝ} (hX : X = ⟪p i, p i⟫) (hY : Y = ⟪p j, p j⟫) (hZ : Z = ⟪p k, p k⟫) (hU : U = -⟪p i, p j⟫) (hV : V = -⟪p i, p k⟫) (hW : W = -⟪p j, p k⟫) :
    0 < X ∧ 0 < Y ∧ 0 ≤ U ∧ 0 ≤ V ∧ 0 ≤ W ∧
    (b * q k i - R k * (1 - c j - c k)) * X + (b * (1 - q k j) + R k * c j) * U + (1 - q k j + q k k * (1 - b) + R k * c j) * V ≤ (1 - q k j + R k * c j) * W ∧
    U ≤ (q k k + q k i - 1) / q k j * X ∧ W ≤ (q k k + q k i - 1) / q k j * Z := by
  obtain ⟨pos, Rp, -, cR, -⟩ := wrongSign_numbers faces hq hG hn one hR hc
  have inn : ∀ l m, ⟪G l, p m⟫ = n l m := fun l m => by rw [hp, hn]
  have eji : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, hU, neg_neg]
  have eki : ⟪p k, p i⟫ = -V := by rw [real_inner_comm, hV, neg_neg]
  have ekj : ⟪p k, p j⟫ = -W := by rw [real_inner_comm, hW, neg_neg]
  have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have eik : ⟪p i, p k⟫ = -V := by rw [hV, neg_neg]
  have ejk : ⟪p j, p k⟫ = -W := by rw [hW, neg_neg]
  have R2 := (row x q (nine_of_ten faces) hq hN k j i hjk.symm hij.symm hik.symm b b0 G hG
    (by rw [← hp, inn]; exact njk) (by rw [← hp, inn]; exact b0.trans_le b1) (p k - b • p i) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [b2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [b1])).1
  rw [← hp, cap_expand hq p hp k i j k hij hjk hik] at R2
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eji, eki, ejk, eik, ← hX, ← hZ] at R2
  have P := pierce_row faces hq B hN R c hR hc p hp i j k hij hjk hik X Z U V W hX hZ hU hV hW
  obtain ⟨A, D, Z0, X0, V0, W0, U0⟩ := row_altitude x q faces hq B hN k i j hik.symm hij hjk.symm p hp (G i) (hG i)
    (by rw [inn]; exact b0.le.trans b1) _ _ _ _ _ rfl rfl rfl rfl rfl
  obtain ⟨-, -, -, Y0, -, -, -⟩ := row_altitude x q faces hq B hN k j i hjk.symm hij.symm hik.symm p hp (G j) (hG j)
    (by rw [inn]; exact njk.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [eki, ekj, eij, ← hX, ← hZ, neg_neg] at A D Z0 X0 V0 W0 U0
  rw [← hY] at Y0
  have l0 := pos k i
  have s0 := pos k j
  have D' : 0 < X * Z - V ^ 2 := by linarith only [D]
  have UD := row_altitude_short (l := q k j) (s := q k i) (t := q k k) (Y := X) (Z := Z) (U := U) (V := W) (W := V) s0 X0 U0 W0 V0 Z0 D (by linarith only [A])
  have WD := row_altitude_short (l := q k j) (s := q k i) (t := q k k) (Y := Z) (Z := X) (U := W) (V := U) (W := V) s0 Z0 W0 U0 V0 X0 D' (by linarith only [A])
  refine ⟨X0, Y0, U0, V0, W0, ?_, ?_, ?_⟩
  · have ck : c k * R k = q k k := cR k
    have Rk : R k = q k i + q k j + q k k - 1 := by rw [hR, sum_three' _ hij hjk hik]
    have h := mul_nonneg (Rp k).le P
    have e : R k * ((1 - c j - c k) * X - c j * U + (1 - c j - c k - c k) * V + c j * W - c k * Z)
        = R k * (1 - c j - c k) * X - R k * c j * U + (R k - R k * c j - 2 * q k k) * V + R k * c j * W - q k k * Z := by
      linear_combination (-(2 * V) - Z) * ck
    rw [e] at h
    have e' : (R k - R k * c j - 2 * q k k) * V = (q k i + q k j - q k k - 1 - R k * c j) * V := by
      rw [show R k - R k * c j - 2 * q k k = q k i + q k j - q k k - 1 - R k * c j by linear_combination Rk]
    rw [e'] at h
    linarith only [h, R2]
  · rw [div_mul_eq_mul_div, le_div_iff₀ s0, mul_comm U]; exact UD
  · rw [div_mul_eq_mul_div, le_div_iff₀ s0, mul_comm W]; exact WD

/-- The arithmetic of the first test. -/
theorem first_test {X Y U V W a cj ck D A P Q N g L : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (W0 : 0 ≤ W) (cj0 : 0 < cj) (ck0 : 0 ≤ ck) (Q0 : 0 ≤ Q) (N0 : 0 < N)
    (UD : U ≤ D * X) (main : A * X + P * U + Q * V ≤ N * W) (WY : W ≤ g * Y) (P2 : cj * Y ≤ a * X + (a - cj) * U - ck * V + ck * W)
    (hL : L = cj - ck * g) (L0 : 0 ≤ L) (T : 0 < L * A - N * g * a + min 0 (L * P - N * g * (a - cj)) * D) : False := by
  have g0 : 0 ≤ g := nonneg_of_mul_nonneg_left (W0.trans WY) Y0
  have LW : L * W ≤ g * (a * X + (a - cj) * U - ck * V) := by
    have h1 := mul_le_mul_of_nonneg_left WY cj0.le
    have h2 := mul_le_mul_of_nonneg_left P2 g0
    rw [hL]; linarith only [h1, h2]
  have s : (L * A - N * g * a) * X + (L * P - N * g * (a - cj)) * U + (L * Q + N * g * ck) * V ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left main L0
    have h2 := mul_le_mul_of_nonneg_left LW N0.le
    linarith only [h1, h2]
  have v := mul_nonneg (add_nonneg (mul_nonneg L0 Q0) (mul_nonneg (mul_nonneg N0.le g0) ck0)) V0
  have m1 := mul_le_mul_of_nonneg_right (min_le_right 0 (L * P - N * g * (a - cj))) U0
  have m2 := mul_le_mul_of_nonpos_left UD (min_le_left 0 (L * P - N * g * (a - cj)))
  have t := mul_pos T X0
  linarith only [s, v, m1, m2, t]

/-- The arithmetic of the second test. -/
theorem second_test {X U V W Z a cj ck D E A P Q N w : ℝ} (X0 : 0 < X) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (cj0 : 0 ≤ cj) (ck0 : 0 ≤ ck) (P0 : 0 ≤ P) (N0 : 0 ≤ N)
    (UD : U ≤ D * X) (VE : V ≤ E * X) (WD : W ≤ D * Z) (main : A * X + P * U + Q * V ≤ N * W) (P1 : ck * Z ≤ a * X - cj * U + (a - ck) * V + cj * W)
    (hw : w = ck - D * cj) (w0 : 0 ≤ w) (T : 0 < w * A - N * D * a + min 0 (w * Q - N * D * (a - ck)) * E) : False := by
  have D0 : 0 ≤ D := nonneg_of_mul_nonneg_left (U0.trans UD) X0
  have wW : w * W ≤ D * (a * X - cj * U + (a - ck) * V) := by
    have h1 := mul_le_mul_of_nonneg_left WD ck0
    have h2 := mul_le_mul_of_nonneg_left P1 D0
    rw [hw]; linarith only [h1, h2]
  have s : (w * A - N * D * a) * X + (w * P + N * D * cj) * U + (w * Q - N * D * (a - ck)) * V ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left main w0
    have h2 := mul_le_mul_of_nonneg_left wW N0
    linarith only [h1, h2]
  have u := mul_nonneg (add_nonneg (mul_nonneg w0 P0) (mul_nonneg (mul_nonneg N0 D0) cj0)) U0
  have m1 := mul_le_mul_of_nonneg_right (min_le_right 0 (w * Q - N * D * (a - ck))) V0
  have m2 := mul_le_mul_of_nonpos_left VE (min_le_left 0 (w * Q - N * D * (a - ck)))
  have t := mul_pos T X0
  linarith only [s, u, m1, m2, t]

theorem oneQuadrilateralForOneWrongSign : OneQuadrilateralForOneWrongSign := by
  intro x q faces hq B i j k hij hjk hik G hG n hn one R c hR hc b b0 b1 b2 njk a D A P N ha hD hA hP hNN g hg L hL L0 T
  by_contra hN
  subst ha hD hA hP hNN
  obtain ⟨pos, Rp, cp, -, nlt⟩ := wrongSign_numbers faces hq hG hn one hR hc
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = -⟪p j, p k⟫ := ⟨_, rfl⟩
  obtain ⟨X0, Y0, U0, V0, W0, main, UD, -⟩ := oneQuadrilateral_rows faces hq B hN i j k hij hjk hik hG hn one hR hc b0 b1 b2 njk p hp hX hY hZ hU hV hW
  have P2 := pierce_row faces hq B hN R c hR hc p hp i k j hik hjk.symm hij X Y V U W hX hY hV hU
    (by rw [hW, real_inner_comm])
  have ea : 1 - c k - c j = 1 - c j - c k := by ring
  rw [ea] at P2
  have inn : ∀ l m, ⟪G l, p m⟫ = n l m := fun l m => by rw [hp, hn]
  have WY : W ≤ g * Y := by
    have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
    have eji : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, eij]
    rcases hg with ⟨nij, e⟩ | ⟨nji, e⟩
    · obtain ⟨A', D', Y1, X1, U1, W1, V1⟩ := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp (G i) (hG i) (by rw [inn]; exact nij.le) _ _ _ _ _ rfl rfl rfl rfl rfl
      simp only [eji, ← hX, ← hY, ← hV, ← hW, neg_neg] at A' D' Y1 X1 U1 W1 V1
      have k1 := row_altitude_short (l := q j k) (s := q j i) (t := q j j) (Y := Y) (Z := X) (U := W) (V := V) (W := U) (pos j k) Y1 W1 V1 U1 X1 (by linarith only [D']) (by linarith only [A'])
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (pos j k), mul_comm W]; exact k1
    · obtain ⟨A', D', X1, Y1, U1, V1, W1⟩ := row_altitude x q faces hq B hN i j k hij hjk hik p hp (G j) (hG j) (by rw [inn]; exact nji.le) _ _ _ _ _ rfl rfl rfl rfl rfl
      simp only [← hX, ← hY, ← hU, ← hV, ← hW] at A' D' X1 Y1 U1 V1 W1
      have k1 := row_altitude_short (l := q i k) (s := q i j) (t := q i i) (Y := Y) (Z := X) (U := W) (V := V) (W := U) (pos i k) Y1 W1 V1 U1 X1 (by linarith only [D']) (by linarith only [A'])
      rw [e, div_mul_eq_mul_div, le_div_iff₀ (pos i k), mul_comm W]; exact k1
  have N0 : 0 < 1 - q k j + R k * c j := add_pos (sub_pos.2 (B k j hjk.symm)) (mul_pos (Rp k) (cp j))
  have bone : b < 1 := b1.trans_lt (nlt i k hik)
  have Q0 : 0 ≤ 1 - q k j + q k k * (1 - b) + R k * c j :=
    (add_pos (add_pos_of_pos_of_nonneg (sub_pos.2 (B k j hjk.symm)) (mul_nonneg (pos k k).le (sub_pos.2 bone).le)) (mul_pos (Rp k) (cp j))).le
  exact first_test X0 Y0 U0 V0 W0 (cp j) (cp k).le Q0 N0 UD main WY (by linarith only [P2]) hL L0 T

theorem oneQuadrilateralSecondTestOneSign : OneQuadrilateralSecondTestOneSign := by
  intro x q faces hq B i j k hij hjk hik G hG n hn one R c hR hc b b0 b1 b2 njk nij a D A P N ha hD hA hP hNN E Q w hE hQ hw w0 T
  by_contra hN
  subst ha hD hA hP hNN hE hQ
  obtain ⟨pos, Rp, cp, -, -⟩ := wrongSign_numbers faces hq hG hn one hR hc
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = -⟪p j, p k⟫ := ⟨_, rfl⟩
  obtain ⟨X0, Y0, U0, V0, W0, main, UD, WD⟩ := oneQuadrilateral_rows faces hq B hN i j k hij hjk hik hG hn one hR hc b0 b1 b2 njk p hp hX hY hZ hU hV hW
  have P1 := pierce_row faces hq B hN R c hR hc p hp i j k hij hjk hik X Z U V W hX hZ hU hV hW
  have inn : ∀ l m, ⟪G l, p m⟫ = n l m := fun l m => by rw [hp, hn]
  have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have eji : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, eij]
  obtain ⟨A', D', Y1, X1, U1, W1, V1⟩ := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp (G i) (hG i) (by rw [inn]; exact nij.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [eji, ← hX, ← hY, ← hV, ← hW, neg_neg] at A' D' Y1 X1 U1 W1 V1
  have k1 := row_altitude_short (l := q j k) (s := q j i) (t := q j j) (Y := X) (Z := Y) (U := V) (V := W) (W := U) (pos j k) X1 V1 W1 U1 Y1 D' (by linarith only [A'])
  have VE : V ≤ (q j j + q j i - 1) / q j k * X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pos j k), mul_comm V]; exact k1
  have N0 : 0 ≤ 1 - q k j + R k * c j := (add_pos (sub_pos.2 (B k j hjk.symm)) (mul_pos (Rp k) (cp j))).le
  have P0 : 0 ≤ b * (1 - q k j) + R k * c j := add_nonneg (mul_nonneg b0.le (sub_pos.2 (B k j hjk.symm)).le) (mul_pos (Rp k) (cp j)).le
  exact second_test X0 U0 V0 (cp j).le (cp k).le P0 N0 UD VE WD main (by linarith only [P1]) hw w0 T

theorem tenRowsNextToAnEdgeForOneWrongSign : TenRowsNextToAnEdgeForOneWrongSign := by
  intro x q faces hq B i j k hij hjk hik G hG n hn one R c hR hc b b0 b1 b2 L L0 L1 L2 M M0 M1 M2 τ μ τ0 τ1 hμ u hu h hh ni nj nk nh E D C hE hD hC cert
  by_contra hN
  obtain ⟨pos, Rp, -, -, -⟩ := wrongSign_numbers faces hq hG hn one hR hc
  obtain ⟨p, hp⟩ : ∃ p : Fin 3 → ℝ³, ∀ l, p l = ![x 0, x 1, x 2] l - x 6 := ⟨_, fun _ => rfl⟩
  have inn : ∀ l m, ⟪G l, p m⟫ = n l m := fun l m => by rw [hp, hn]
  rw [← hp, ← hp, ← hp] at hu
  have nik : 0 < n i k := b0.trans_le b1
  have nij : 0 < n i j := (mul_pos L0 nik).trans_le L2
  have njk : 0 < n j k := M0.trans_le M1
  have nkj : 0 < n k j := L0.trans_le L1
  have Rk : 0 < q k i + q k j - 1 := by
    obtain ⟨t, f, H⟩ := solid_of faces hq hG (fun l => by rw [← hn]; exact one l)
    have := Cap.one (H.perm hik.symm hij hjk.symm).toCap (not_perm hik.symm hij hjk.symm hN)
    exact sub_pos.2 this
  have tau : 0 < τ := pos_of_mul_pos_left ((sub_pos.2 (B k i hik.symm)).trans_le τ0) (pos k j).le
  have mu : 0 ≤ μ := by
    refine nonneg_of_mul_nonneg_left (b := q k i + q k j - 1) ?_ Rk
    rw [hμ]; exact mul_nonneg (pos k k).le (sub_nonneg.2 τ1)
  have J := height_pos x q faces hq B hN i j k hij hjk hik p hp (G i) (hG i) (by rw [inn]; exact nij.le) τ μ tau.le mu
    (by rw [hμ]; exact mul_le_of_le_one_right (pos k k).le (by linarith only [tau]))
  rw [← hu] at J
  obtain ⟨X, hX⟩ : ∃ X, X = ⟪p i, p i⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ⟪p j, p j⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ⟪p k, p k⟫ := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = -⟪p i, p j⟫ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = -⟪p i, p k⟫ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = -⟪p j, p k⟫ := ⟨_, rfl⟩
  have eji : ⟪p j, p i⟫ = -U := by rw [real_inner_comm, hU, neg_neg]
  have eki : ⟪p k, p i⟫ = -V := by rw [real_inner_comm, hV, neg_neg]
  have ekj : ⟪p k, p j⟫ = -W := by rw [real_inner_comm, hW, neg_neg]
  have eij : ⟪p i, p j⟫ = -U := by rw [hU, neg_neg]
  have eik : ⟪p i, p k⟫ = -V := by rw [hV, neg_neg]
  have ejk : ⟪p j, p k⟫ = -W := by rw [hW, neg_neg]
  obtain ⟨X0, Y0, U0, V0, W0, -, UD, -⟩ := oneQuadrilateral_rows faces hq B hN i j k hij hjk hik hG hn one hR hc b0 b1 b2 njk p hp hX hY hZ hU hV hW
  rw [← hD] at UD
  -- the altitudes
  obtain ⟨A1, D1, Y1, X1, U1, W1, V1⟩ := row_altitude x q faces hq B hN j i k hij.symm hik hjk p hp (G i) (hG i) (by rw [inn]; exact nij.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [eji, ← hX, ← hY, ← hV, ← hW, neg_neg] at A1 D1 Y1 X1 U1 W1 V1
  have k1 := row_altitude_short (l := q j k) (s := q j i) (t := q j j) (Y := X) (Z := Y) (U := V) (V := W) (W := U) (pos j k) X1 V1 W1 U1 Y1 D1 (by linarith only [A1])
  have R1 : 0 ≤ E * X - V := by
    rw [sub_nonneg, hE, div_mul_eq_mul_div, le_div_iff₀ (pos j k), mul_comm V]; exact k1
  obtain ⟨A3, D3, Z3, Y3, W3, -, -⟩ := row_altitude x q faces hq B hN k j i hjk.symm hij.symm hik.symm p hp (G j) (hG j) (by rw [inn]; exact njk.le) _ _ _ _ _ rfl rfl rfl rfl rfl
  simp only [eki, ekj, eji, ← hY, ← hZ, neg_neg] at A3 D3 Z3 Y3 W3
  have k3 := row_altitude_short (pos k i) Y0 U0 V0 W0 Z3 D3 A3
  have R3 : 0 ≤ C * Y - U := by
    rw [sub_nonneg, hC, div_mul_eq_mul_div, le_div_iff₀ (pos k i), mul_comm U]; exact k3
  -- the views through two piercing points
  have R4 := pierce_row faces hq B hN R c hR hc p hp j k i hjk hik.symm hij.symm Y X W U V hY hX (by rw [hW]) (by rw [hU, real_inner_comm]) (by rw [hV, real_inner_comm])
  have R5 := pierce_row faces hq B hN R c hR hc p hp i j k hij hjk hik X Z U V W hX hZ hU hV hW
  rw [show 1 - c k - c i = 1 - c i - c k by ring] at R4
  -- the quadrilaterals
  have Q6 := row x q (nine_of_ten faces) hq hN j i k hij.symm hik hjk L L0 G hG
    (by rw [← hp, inn]; exact nij) (by rw [← hp, inn]; exact nkj) (p j - L • p k) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [L2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [L1])
  have Q7 := row x q (nine_of_ten faces) hq hN k j i hjk.symm hij.symm hik.symm b b0 G hG
    (by rw [← hp, inn]; exact njk) (by rw [← hp, inn]; exact nik) (p k - b • p i) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [b2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [b1])
  have Q8 := row x q (nine_of_ten faces) hq hN k i j hik.symm hij hjk.symm M M0 G hG
    (by rw [← hp, inn]; exact nik) (by rw [← hp, inn]; exact njk) (p k - M • p j) (by rw [← hp, ← hp])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn]; linarith only [M2])
    (by rw [inner_sub_right, real_inner_smul_right, inn, inn, one]; linarith only [M1])
  have Aj := cap_expand hq p hp j i j k hij hjk hik
  have Ak := cap_expand hq p hp k i j k hij hjk hik
  have R6 : 0 ≤ q j j * Y - L * q j k * Z + (1 - q j i) * U - (1 - q j i) * L * V - (q j k - L * q j j) * W := by
    have r := Q6.1
    rw [← hp, Aj] at r
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eij, eik, ejk, ekj, ← hY, ← hZ] at r
    linarith only [r]
  have R7 : 0 ≤ q k k * Z - b * q k i * X - b * (1 - q k j) * U - (q k i - b * q k k) * V + (1 - q k j) * W := by
    have r := Q7.1
    rw [← hp, Ak] at r
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, eji, eki, ejk, eik, ← hX, ← hZ] at r
    linarith only [r]
  have R8 : 0 ≤ V - M * U := by
    have r := Q8.2
    rw [← hp] at r
    simp only [inner_sub_right, real_inner_smul_right, eij, eik] at r
    linarith only [r]
  have R9 : 0 ≤ U - L * V := by
    have r := Q6.2
    rw [← hp] at r
    simp only [inner_sub_right, real_inner_smul_right, eij, eik] at r
    linarith only [r]
  have R10 : 0 ≤ W - b * U := by
    have r := Q7.2
    rw [← hp] at r
    simp only [inner_sub_right, real_inner_smul_right, eji, ejk] at r
    linarith only [r]
  have Z0 := Z3
  obtain ⟨EK, FE⟩ := cert X Y Z U V W X0 Y0 Z0 U0 V0 W0 R1 (sub_nonneg.2 UD) R3 (by linarith only [R4]) R5 R6 R7 R8 R9 R10
  -- the heights
  have hI : ⟪p i, u⟫ = -τ * X - U - μ * V := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hX, eij, eik]; ring
  have hJ : ⟪p j, u⟫ = Y + τ * U - μ * W := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hY, eji, ejk]; ring
  have hK : ⟪p k, u⟫ = μ * Z + τ * V - W := by
    rw [hu]; simp only [inner_add_right, inner_sub_right, real_inner_smul_right, ← hZ, eki, ekj]; ring
  have hEj : ⟪![x 3, x 4, x 5] j - x 6, u⟫ = q j i * ⟪p i, u⟫ + q j j * ⟪p j, u⟫ + q j k * ⟪p k, u⟫ := by rw [Aj, TipPiercing.comb']
  have hF : ⟪![x 3, x 4, x 5] k - x 6, u⟫ = q k i * ⟪p i, u⟫ + q k j * ⟪p j, u⟫ + q k k * ⟪p k, u⟫ := by rw [Ak, TipPiercing.comb']
  refine hN (view x q faces hq i j k hij hjk hik (B k i hik.symm) τ μ τ0 τ1 hμ u (by rw [hu, hp, hp, hp]) G hG h hh ni nj nk nh (by rwa [← hp]) ?_ ?_)
  · rw [← hp, hEj, hI, hJ, hK]; linarith only [EK]
  · rw [hEj, hF, hI, hJ, hK]; linarith only [FE]

/-! ## Examples -/

/-- A shape of the type of the Septopert for both tests with one quadrilateral. The tip is at the origin, the angles at the tip are right angles, the edges at the tip have length one, and the rows of the coordinates are (.68, .46, .66); (.99, .08, .55); (.35, .91, .15). -/
noncomputable def oneQuadrilateralExample : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[68/100, 46/100, 66/100], !₂[99/100, 8/100, 55/100], !₂[35/100, 91/100, 15/100], !₂[0, 0, 0]]

/-- The coordinates of `x 3`, `x 4`, `x 5`. -/
noncomputable def oneQuadrilateralExampleq : Fin 3 → Fin 3 → ℝ := ![![68/100, 46/100, 66/100], ![99/100, 8/100, 55/100], ![35/100, 91/100, 15/100]]

/-- The outer normals of the faces next to the tip. -/
noncomputable def oneQuadrilateralExampleG : Fin 3 → ℝ³ := ![!₂[1, 712/977, -429/4885], !₂[-36/215, 1, 213/215], !₂[899/2005, 153/2005, 1]]

/-- Their products with the edges at the tip. -/
noncomputable def oneQuadrilateralExamplen : Fin 3 → Fin 3 → ℝ := ![![1, 712/977, -429/4885], ![-36/215, 1, 213/215], ![899/2005, 153/2005, 1]]

theorem oneQuadrilateralExample_normals (l : Fin 3) : IsOuterNormal oneQuadrilateralExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (oneQuadrilateralExampleG l) := by
  intro a ha b
  fin_cases l <;> fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, oneQuadrilateralExampleG, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem oneQuadrilateralExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal oneQuadrilateralExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-3/17, 1, 1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[4/27, -1, 4/27], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[15/26, 15/26, -1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact ⟨_, oneQuadrilateralExample_normals 0⟩
  · exact ⟨_, oneQuadrilateralExample_normals 1⟩
  · exact ⟨_, oneQuadrilateralExample_normals 2⟩
  · refine ⟨!₂[1, 648/811, 47/811], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [oneQuadrilateralExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem oneQuadrilateralExample_coordinates (a : Fin 3) : ![oneQuadrilateralExample 3, oneQuadrilateralExample 4, oneQuadrilateralExample 5] a - oneQuadrilateralExample 6 = ∑ b, oneQuadrilateralExampleq a b • (![oneQuadrilateralExample 0, oneQuadrilateralExample 1, oneQuadrilateralExample 2] b - oneQuadrilateralExample 6) := by
  ext k
  fin_cases a <;> fin_cases k <;> simp [oneQuadrilateralExample, oneQuadrilateralExampleq, Fin.sum_univ_three]

theorem oneQuadrilateralExample_products (l m : Fin 3) : oneQuadrilateralExamplen l m = ⟪oneQuadrilateralExampleG l, ![oneQuadrilateralExample 0, oneQuadrilateralExample 1, oneQuadrilateralExample 2] m - oneQuadrilateralExample 6⟫ := by
  fin_cases l <;> fin_cases m <;> simp [oneQuadrilateralExample, oneQuadrilateralExampleG, oneQuadrilateralExamplen, PiLp.inner_apply, Fin.sum_univ_three]

theorem oneQuadrilateralExample_below (a b : Fin 3) (h : a ≠ b) : oneQuadrilateralExampleq a b < 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (simp [oneQuadrilateralExampleq]; norm_num)

theorem oneQuadrilateralExample_one (l : Fin 3) : oneQuadrilateralExamplen l l = 1 := by
  fin_cases l <;> simp [oneQuadrilateralExamplen]

/-- The first test applies with `i = 2`, `j = 0`, `k = 1` and `B = .07`. -/
theorem oneQuadrilateralExample_isLocallyRupert : IsLocallyRupert (Finset.univ.image oneQuadrilateralExample) := by
  refine oneQuadrilateralForOneWrongSign oneQuadrilateralExample oneQuadrilateralExampleq oneQuadrilateralExample_faces oneQuadrilateralExample_coordinates oneQuadrilateralExample_below 2 0 1 (by decide) (by decide) (by decide) oneQuadrilateralExampleG oneQuadrilateralExample_normals oneQuadrilateralExamplen oneQuadrilateralExample_products oneQuadrilateralExample_one (fun l => ∑ m, oneQuadrilateralExampleq l m - 1) (fun l => oneQuadrilateralExampleq l l / (∑ m, oneQuadrilateralExampleq l m - 1)) (fun _ => rfl) (fun _ => rfl) (7/100) (by norm_num) ?_ ?_ ?_ _ _ _ _ _ rfl rfl rfl rfl rfl _ (.inl ⟨?_, rfl⟩) _ rfl ?_ ?_
  all_goals simp only [oneQuadrilateralExampleq, oneQuadrilateralExamplen, Fin.sum_univ_three, Matrix.cons_val]
  all_goals norm_num

/-- The second test applies to the same shape and the same order. -/
theorem oneQuadrilateralExample_isLocallyRupert_second : IsLocallyRupert (Finset.univ.image oneQuadrilateralExample) := by
  refine oneQuadrilateralSecondTestOneSign oneQuadrilateralExample oneQuadrilateralExampleq oneQuadrilateralExample_faces oneQuadrilateralExample_coordinates oneQuadrilateralExample_below 2 0 1 (by decide) (by decide) (by decide) oneQuadrilateralExampleG oneQuadrilateralExample_normals oneQuadrilateralExamplen oneQuadrilateralExample_products oneQuadrilateralExample_one (fun l => ∑ m, oneQuadrilateralExampleq l m - 1) (fun l => oneQuadrilateralExampleq l l / (∑ m, oneQuadrilateralExampleq l m - 1)) (fun _ => rfl) (fun _ => rfl) (7/100) (by norm_num) ?_ ?_ ?_ ?_ _ _ _ _ _ rfl rfl rfl rfl rfl _ _ _ rfl rfl rfl ?_ ?_
  all_goals simp only [oneQuadrilateralExampleq, oneQuadrilateralExamplen, Fin.sum_univ_three, Matrix.cons_val]
  all_goals norm_num

/-- A shape of the type of the Septopert for the test with ten rows. The tip is at the origin, the angles at the tip are right angles, the edges at the tip have length one, and the rows of the coordinates are (.23, .95, .57); (.23, .22, .88); (.78, .76, .10). -/
noncomputable def tenRowsExample : Fin 7 → ℝ³ := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[23/100, 95/100, 57/100], !₂[23/100, 22/100, 88/100], !₂[78/100, 76/100, 10/100], !₂[0, 0, 0]]

/-- The coordinates of `x 3`, `x 4`, `x 5`. -/
noncomputable def tenRowsExampleq : Fin 3 → Fin 3 → ℝ := ![![23/100, 95/100, 57/100], ![23/100, 22/100, 88/100], ![78/100, 76/100, 10/100]]

/-- The outer normals of the faces next to the tip. -/
noncomputable def tenRowsExampleG : Fin 3 → ℝ³ := ![!₂[1, 53/294, 122/147], !₂[659/2108, 1, -81/2108], !₂[194/1679, 31/73, 1]]

/-- Their products with the edges at the tip. -/
noncomputable def tenRowsExamplen : Fin 3 → Fin 3 → ℝ := ![![1, 53/294, 122/147], ![659/2108, 1, -81/2108], ![194/1679, 31/73, 1]]

theorem tenRowsExample_normals (l : Fin 3) : IsOuterNormal tenRowsExample (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] l) (tenRowsExampleG l) := by
  intro a ha b
  fin_cases l <;> fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, tenRowsExampleG, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem tenRowsExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal tenRowsExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨!₂[-1, 0, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, -1, 0], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[0, 0, -1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three]
  · refine ⟨!₂[-1, 23/52, 23/52], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[1, -1/2, 1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · refine ⟨!₂[5/27, 5/27, -1], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · exact ⟨_, tenRowsExample_normals 0⟩
  · exact ⟨_, tenRowsExample_normals 1⟩
  · exact ⟨_, tenRowsExample_normals 2⟩
  · refine ⟨!₂[1, 341/804, 803/804], fun a ha b => ?_⟩
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem tenRowsExample_coordinates (a : Fin 3) : ![tenRowsExample 3, tenRowsExample 4, tenRowsExample 5] a - tenRowsExample 6 = ∑ b, tenRowsExampleq a b • (![tenRowsExample 0, tenRowsExample 1, tenRowsExample 2] b - tenRowsExample 6) := by
  ext k
  fin_cases a <;> fin_cases k <;> simp [tenRowsExample, tenRowsExampleq, Fin.sum_univ_three]

theorem tenRowsExample_products (l m : Fin 3) : tenRowsExamplen l m = ⟪tenRowsExampleG l, ![tenRowsExample 0, tenRowsExample 1, tenRowsExample 2] m - tenRowsExample 6⟫ := by
  fin_cases l <;> fin_cases m <;> simp [tenRowsExample, tenRowsExampleG, tenRowsExamplen, PiLp.inner_apply, Fin.sum_univ_three]

theorem tenRowsExample_below (a b : Fin 3) (h : a ≠ b) : tenRowsExampleq a b < 1 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | (simp [tenRowsExampleq]; norm_num)

theorem tenRowsExample_one (l : Fin 3) : tenRowsExamplen l l = 1 := by
  fin_cases l <;> simp [tenRowsExamplen]

/-- The test applies with `i = 2`, `j = 0`, `k = 1`, `L = .27`, `B = .21`, `M = .18` and `τ = .55`. -/
theorem tenRowsExample_isLocallyRupert : IsLocallyRupert (Finset.univ.image tenRowsExample) := by
  refine tenRowsNextToAnEdgeForOneWrongSign tenRowsExample tenRowsExampleq tenRowsExample_faces tenRowsExample_coordinates tenRowsExample_below 2 0 1 (by decide) (by decide) (by decide) tenRowsExampleG tenRowsExample_normals tenRowsExamplen tenRowsExample_products tenRowsExample_one (fun l => ∑ m, tenRowsExampleq l m - 1) (fun l => tenRowsExampleq l l / (∑ m, tenRowsExampleq l m - 1)) (fun _ => rfl) (fun _ => rfl) (21/100) (by norm_num) ?_ ?_ (27/100) (by norm_num) ?_ ?_ (18/100) (by norm_num) ?_ ?_
    (55/100) (9/10) ?_ (by norm_num) ?_ _ rfl !₂[40200/48329, 550/1559, 40150/48329] ?_ ?_ ?_ ?_ ?_ _ _ _ rfl rfl rfl ?_
  case refine_9 =>
    intro a ha b
    fin_cases ha <;> fin_cases b <;> simp [tenRowsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  case refine_14 =>
    intro X Y Z U V W X0 Y0 Z0 U0 V0 W0 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10
    simp only [tenRowsExampleq, Fin.sum_univ_three, Matrix.cons_val] at R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 ⊢
    norm_num at R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 ⊢
    constructor <;> linarith only [X0, Y0, Z0, U0, V0, W0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10]
  all_goals simp only [tenRowsExampleq, tenRowsExamplen, Matrix.cons_val]
  all_goals (try simp [tenRowsExample, tenRowsExampleG, PiLp.inner_apply, Fin.sum_univ_three])
  all_goals norm_num

end MinimalityExtra.OneWrongSign
