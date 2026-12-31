module

public import MinimalityExtra.OneWrongSignFourRows

/-!
# One wrong sign for the type of the Septopert: three tests with four rows each

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces, and `q a b < 1` for `a ≠ b`. Let `P l = x l - x 6` and
`Q a = x (3 + a) - x 6 = ∑ b, q a b • P b`. For different `i`, `j`, `k` write `I, J, K = P i, P j, P k`. Let `F`, `M` be outer normals of the faces with only `x j`,
only `x k` next to the tip. The signs of products of `F`, `M` with vectors are the only further hypotheses on the solid.

Each test takes four inequalities that are linear in the Gram matrix of `I`, `J`, `K`, adds them with weights that depend only on `q` such that the squares
of two of the edges cancel, and shows that the sum is negative with the fourth inequality and `-I · J, -I · K, -J · K ≥ 0`.

- `budget_negative`: the common algebraic step.
- `three_pentagons_contradiction`, `two_pentagons_and_views_contradiction`, `two_pentagons_and_other_cut_contradiction`: the three weighted sums.
- `locallyRupertByThreePentagonsAndACut`, `locallyRupertByTwoPentagonsACutAndAPiercingView`, `locallyRupertByTwoPentagonsAPiercingViewAndACut`: the statements.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignThreeTests

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignShapeBound OneWrongSignFourRows

/-! ## Algebra -/

/-- **The budget.** -/
theorem budget_negative {Q s F0 Fa Fb Fc a b c F : ℝ} (Q0 : 0 ≤ Q) (s0 : 0 < s) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (F_pos : 0 < F)
    (budget : s * a + b + s * Q * c ≤ Q * F) (neg : NegativeOnTheBudget Q s F0 Fa Fb Fc) : F0 * F + Fa * a + Fb * b + Fc * c < 0 := by
  obtain ⟨h0, ha, hb, hc, hr⟩ := neg
  rcases Q0.eq_or_lt with h | Qp
  · subst h
    have sa := mul_nonneg s0.le a0
    have b' : b = 0 := by linarith only [budget, sa, b0]
    have a' : a = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [budget, b0] : s * a ≤ 0) s0) a0
    have h1 := mul_neg_of_neg_of_pos h0 F_pos
    have h2 := mul_nonpos_of_nonpos_of_nonneg (hr rfl) c0
    rw [a', b', mul_zero, mul_zero, add_zero, add_zero]
    linarith only [h1, h2]
  by_contra hE
  rw [not_lt] at hE
  have sQ := mul_pos s0 Qp
  have key : s * Q * (F0 * F + Fa * a + Fb * b + Fc * c) = s * F0 * (Q * F - s * a - b - s * Q * c) + (s * F0 + Q * Fa) * (s * a)
      + s * (F0 + Q * Fb) * b + (s * F0 + Fc) * (s * Q * c) := by ring
  have t0 := mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg s0 h0).le (by linarith only [budget] : 0 ≤ Q * F - s * a - b - s * Q * c)
  have t1 := mul_nonpos_of_nonpos_of_nonneg ha.le (mul_nonneg s0.le a0)
  have t2 := mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg s0 hb).le b0
  have t3 := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg sQ.le c0)
  have E := mul_nonneg sQ.le hE
  have a' : a = 0 := by
    have : (s * F0 + Q * Fa) * (s * a) = 0 := by linarith only [key, E, t0, t1, t2, t3]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha.ne)).resolve_left s0.ne'
  have b' : b = 0 := by
    have : s * (F0 + Q * Fb) * b = 0 := by linarith only [key, E, t0, t1, t2, t3]
    exact (mul_eq_zero.1 this).resolve_left (mul_neg_of_pos_of_neg s0 hb).ne
  have c' : c = 0 := by
    have : (s * F0 + Fc) * (s * Q * c) = 0 := by linarith only [key, E, t0, t1, t2, t3]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc.ne)).resolve_left sQ.ne'
  have : s * F0 * (Q * F - s * a - b - s * Q * c) = 0 := by linarith only [key, E, t0, t1, t2, t3]
  rw [a', b', c', mul_zero, mul_zero, sub_zero, sub_zero, sub_zero] at this
  exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg s0 h0) (mul_pos Qp F_pos)).ne this

/-- One instance of the hypotheses of `budget_negative`. -/
example : NegativeOnTheBudget 1 1 (-1) 0 0 0 ∧ (1 : ℝ) * 0 + 0 + 1 * 1 * 0 ≤ 1 * 1 := by
  unfold NegativeOnTheBudget; norm_num

/-! In the next three lemmas `U`, `D`, `F` are `I · I`, `J · J`, `K · K`, and `a`, `b`, `c` are `-I · J`, `-I · K`, `-J · K`. -/

/-- **The first sum.** -/
theorem three_pentagons_contradiction {u η w l e g t G d δ o Q s U D F a b c : ℝ} (u0 : 0 ≤ u) (η0 : 0 ≤ η) (l0 : 0 ≤ l) (g0 : 0 ≤ g) (t0 : 0 ≤ t)
    (G0 : 0 ≤ G) (d0 : 0 ≤ d) (δ0 : 0 ≤ δ) (T : 0 ≤ t * u - g * η) (Q0 : 0 ≤ Q) (s0 : 0 < s) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (F_pos : 0 < F)
    (budget : s * a + b + s * Q * c ≤ Q * F)
    (rowC : 0 ≤ -u * U + l * η * D + w * F + (u * l - η) * a + (1 - w * u) * b + (l + w * η) * c)
    (rowO : 0 ≤ G * U + d * δ * D - o * F + (G * δ + d) * a + (1 - G * o) * b + (d * o - δ) * c)
    (rowB : 0 ≤ g * U - l * t * D + e * F + (t - l * g) * a + (1 + e * g) * b + (l - e * t) * c)
    (neg : NegativeOnTheBudget Q s (-o * (l * (t * u - g * η)) + w * (l * t * G + g * d * δ) + e * (u * d * δ + l * η * G))
      ((G * δ + d) * (l * (t * u - g * η)) + (u * l - η) * (l * t * G + g * d * δ) + (t - l * g) * (u * d * δ + l * η * G))
      ((1 - G * o) * (l * (t * u - g * η)) + (1 - w * u) * (l * t * G + g * d * δ) + (1 + e * g) * (u * d * δ + l * η * G))
      ((d * o - δ) * (l * (t * u - g * η)) + (l + w * η) * (l * t * G + g * d * δ) + (l - e * t) * (u * d * δ + l * η * G))) : False := by
  have N := budget_negative Q0 s0 a0 b0 c0 F_pos budget neg
  have h1 := mul_nonneg (mul_nonneg l0 T) rowO
  have h2 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg l0 t0) G0) (mul_nonneg (mul_nonneg g0 d0) δ0)) rowC
  have h3 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg u0 d0) δ0) (mul_nonneg (mul_nonneg l0 η0) G0)) rowB
  refine absurd N (not_lt.2 (le_of_le_of_eq (add_nonneg (add_nonneg h1 h2) h3) ?_))
  ring

/-- **The second sum.** -/
theorem two_pentagons_and_views_contradiction {l e g t G d δ o H B Q s U D F a b c : ℝ} (l0 : 0 ≤ l) (g0 : 0 ≤ g) (t0 : 0 ≤ t) (G0 : 0 ≤ G)
    (d0 : 0 ≤ d) (δ0 : 0 ≤ δ) (H0 : 0 ≤ H) (T : 0 ≤ l * t - g * H) (Q0 : 0 ≤ Q) (s0 : 0 < s) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (F_pos : 0 < F)
    (budget : s * a + b + s * Q * c ≤ Q * F)
    (rowV : 0 ≤ H * D - U + (H - 1) * a + B * (b - c))
    (rowO : 0 ≤ G * U + d * δ * D - o * F + (G * δ + d) * a + (1 - G * o) * b + (d * o - δ) * c)
    (rowB : 0 ≤ g * U - l * t * D + e * F + (t - l * g) * a + (1 + e * g) * b + (l - e * t) * c)
    (neg : NegativeOnTheBudget Q s (-o * (l * t - g * H) + e * (d * δ + G * H))
      ((G * δ + d) * (l * t - g * H) + (H - 1) * (G * l * t + g * d * δ) + (t - l * g) * (d * δ + G * H))
      ((1 - G * o) * (l * t - g * H) + B * (G * l * t + g * d * δ) + (1 + e * g) * (d * δ + G * H))
      ((d * o - δ) * (l * t - g * H) - B * (G * l * t + g * d * δ) + (l - e * t) * (d * δ + G * H))) : False := by
  have N := budget_negative Q0 s0 a0 b0 c0 F_pos budget neg
  have h1 := mul_nonneg T rowO
  have h2 := mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg G0 l0) t0) (mul_nonneg (mul_nonneg g0 d0) δ0)) rowV
  have h3 := mul_nonneg (add_nonneg (mul_nonneg d0 δ0) (mul_nonneg G0 H0)) rowB
  refine absurd N (not_lt.2 (le_of_le_of_eq (add_nonneg (add_nonneg h1 h2) h3) ?_))
  ring

/-- **The third sum.** -/
theorem two_pentagons_and_other_cut_contradiction {u η w l e g t H B P r U D F a b c : ℝ} (η0 : 0 ≤ η) (w0 : 0 ≤ w) (e0 : 0 ≤ e) (t0 : 0 ≤ t)
    (P0 : 0 ≤ P) (r0 : 0 < r) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (U_pos : 0 < U)
    (budget : r * c + b + r * P * a ≤ P * U)
    (rowC : 0 ≤ -u * U + l * η * D + w * F + (u * l - η) * a + (1 - w * u) * b + (l + w * η) * c)
    (rowV : 0 ≤ H * U - F + (H - 1) * b + B * (c - a))
    (rowB : 0 ≤ g * U - l * t * D + e * F + (t - l * g) * a + (1 + e * g) * b + (l - e * t) * c)
    (neg : NegativeOnTheBudget P r (g * η - u * t + (t * w + η * e) * H) (t * l + η * l + η * t * w - η * e * t + (t * w + η * e) * B)
      (t + η - t * w * u + η * e * g + (t * w + η * e) * (H - 1)) (l * (u * t - g * η) - (t * w + η * e) * B)) : False := by
  have N := budget_negative P0 r0 c0 b0 a0 U_pos budget neg
  have h1 := mul_nonneg t0 rowC
  have h2 := mul_nonneg (add_nonneg (mul_nonneg t0 w0) (mul_nonneg η0 e0)) rowV
  have h3 := mul_nonneg η0 rowB
  refine absurd N (not_lt.2 (le_of_le_of_eq (add_nonneg (add_nonneg h1 h2) h3) ?_))
  ring

/-! ## The rows of the pentagons in the Gram matrix -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- The row of the pentagon along `x (3 + j) - x k` with the factor `m`. -/
theorem row_first (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {m : ℝ}
    (T : 0 ≤ ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] k, m • (![x 0, x 1, x 2] j - x 6) - (![x 3, x 4, x 5] i - x 6)⟫) :
    0 ≤ -(q i i / q i k) * ⟪P x i, P x i⟫ + q j j / q j i * ((m - q i j) / q i k) * ⟪P x j, P x j⟫ + (1 - q j k) / q j i * ⟪P x k, P x k⟫
      + (q i i / q i k * (q j j / q j i) - (m - q i j) / q i k) * -⟪P x i, P x j⟫ + (1 - (1 - q j k) / q j i * (q i i / q i k)) * -⟪P x i, P x k⟫
      + (q j j / q j i + (1 - q j k) / q j i * ((m - q i j) / q i k)) * -⟪P x j, P x k⟫ := by
  have N := S.nums
  have qik := N.pos i k
  have qji := N.pos j i
  have e1 : Q x j - P x k = q j i • (P x i + (q j j / q j i) • P x j - ((1 - q j k) / q j i) • P x k) := by
    rw [Q_expand S j hij hjk hik]
    match_scalars <;> field_simp
    ring
  have e2 : m • P x j - Q x i = q i k • ((-(q i i / q i k)) • P x i + ((m - q i j) / q i k) • P x j - P x k) := by
    rw [Q_expand S i hij hjk hik]
    match_scalars <;> field_simp
  rw [← Q_sub_P] at T
  change 0 ≤ ⟪Q x j - P x k, m • P x j - Q x i⟫ at T
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at T
  have T' := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right T qji) qik
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at T'
  linear_combination T'

/-- The row of the pentagon along `x (3 + j) - x i`. -/
theorem row_without_factor (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (T : 0 ≤ ⟪![x 3, x 4, x 5] j - ![x 0, x 1, x 2] i, (![x 0, x 1, x 2] j - x 6) - (![x 3, x 4, x 5] k - x 6)⟫) :
    0 ≤ (1 - q j i) / q j k * ⟪P x i, P x i⟫ + q j j / q j k * ((1 - q k j) / q k i) * ⟪P x j, P x j⟫ - q k k / q k i * ⟪P x k, P x k⟫
      + ((1 - q j i) / q j k * ((1 - q k j) / q k i) + q j j / q j k) * -⟪P x i, P x j⟫
      + (1 - (1 - q j i) / q j k * (q k k / q k i)) * -⟪P x i, P x k⟫
      + (q j j / q j k * (q k k / q k i) - (1 - q k j) / q k i) * -⟪P x j, P x k⟫ := by
  have N := S.nums
  have qjk := N.pos j k
  have qki := N.pos k i
  have e1 : Q x j - P x i = (-q j k) • (((1 - q j i) / q j k) • P x i - (q j j / q j k) • P x j - P x k) := by
    rw [Q_expand S j hij hjk hik]
    match_scalars <;> field_simp
    ring
  have e2 : P x j - Q x k = (-q k i) • (P x i - ((1 - q k j) / q k i) • P x j + (q k k / q k i) • P x k) := by
    rw [Q_expand S k hij hjk hik]
    match_scalars <;> field_simp
  rw [← Q_sub_P] at T
  change 0 ≤ ⟪Q x j - P x i, P x j - Q x k⟫ at T
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at T
  have T' := nonneg_of_mul_nonneg_right
    (show 0 ≤ q j k * q k i * ⟪((1 - q j i) / q j k) • P x i - (q j j / q j k) • P x j - P x k,
      P x i - ((1 - q k j) / q k i) • P x j + (q k k / q k i) • P x k⟫ by linear_combination T) (mul_pos qjk qki)
  simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at T'
  linear_combination T'

/-- The row of the pentagon along `x (3 + k) - x i` with the factor `n`. -/
theorem row_second (S : Normals x q G) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {n : ℝ}
    (T : 0 ≤ ⟪![x 3, x 4, x 5] k - ![x 0, x 1, x 2] i, n • (![x 0, x 1, x 2] k - x 6) - (![x 3, x 4, x 5] j - x 6)⟫) :
    0 ≤ (1 - q k i) / q k k * ⟪P x i, P x i⟫ - q j j / q j i * (q k j / q k k) * ⟪P x j, P x j⟫ + (n - q j k) / q j i * ⟪P x k, P x k⟫
      + (q k j / q k k - q j j / q j i * ((1 - q k i) / q k k)) * -⟪P x i, P x j⟫
      + (1 + (n - q j k) / q j i * ((1 - q k i) / q k k)) * -⟪P x i, P x k⟫
      + (q j j / q j i - (n - q j k) / q j i * (q k j / q k k)) * -⟪P x j, P x k⟫ := by
  have N := S.nums
  have qkk := N.pos k k
  have qji := N.pos j i
  have e1 : Q x k - P x i = (-q k k) • (((1 - q k i) / q k k) • P x i - (q k j / q k k) • P x j - P x k) := by
    rw [Q_expand S k hij hjk hik]
    match_scalars <;> field_simp
    ring
  have e2 : n • P x k - Q x j = (-q j i) • (P x i + (q j j / q j i) • P x j - ((n - q j k) / q j i) • P x k) := by
    rw [Q_expand S j hij hjk hik]
    match_scalars <;> field_simp
  rw [← Q_sub_P] at T
  change 0 ≤ ⟪Q x k - P x i, n • P x k - Q x j⟫ at T
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at T
  have T' := nonneg_of_mul_nonneg_right
    (show 0 ≤ q k k * q j i * ⟪((1 - q k i) / q k k) • P x i - (q k j / q k k) • P x j - P x k,
      P x i + (q j j / q j i) • P x j - ((n - q j k) / q j i) • P x k⟫ by linear_combination T) (mul_pos qkk qji)
  simp only [inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at T'
  linear_combination T'

/-! ## The cut -/

/-- **The cut** `(K + s J) · (I + Q K) ≥ 0`, with the facts about `s` that are used, from the row of an altitude. The normal `F` of the face with only `x j`
next to the tip has no negative product with `p k`. -/
theorem cut (faces : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
      : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6)) (below : ∀ i l, i ≠ l → q i l < 1)
    (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {F H : ℝ³}
    (hF : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) F) (hH : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) H)
    (Fk : 0 ≤ ⟪F, P x k⟫) (Ci : 0 ≤ cutNumber q i j k) :
    0 ≤ cutCoefficient q i j k ∧
      cutNumber q i j k * -⟪P x i, P x j⟫ + -⟪P x i, P x k⟫ + cutNumber q i j k * cutCoefficient q i j k * -⟪P x j, P x k⟫
        ≤ cutCoefficient q i j k * ⟪P x k, P x k⟫ ∨ cutNumber q i j k = 0 := by
  rcases Ci.eq_or_lt with h | s0
  · exact .inr h.symm
  have qki := S.nums.pos k i
  obtain ⟨cpos, csum⟩ : (∀ a, 0 < piercingNumber q a) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have αβ : 0 < 1 - piercingNumber q i - piercingNumber q j := by linarith only [csum, cpos k]
  have Q0 : 0 ≤ cutCoefficient q i j k := by
    refine div_nonneg (sub_nonneg.2 ?_) qki.le
    by_contra t
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm (not_le.1 t) F
      hF (.inl Fk))
  have es : cutNumber q i j k * (1 - piercingNumber q i - piercingNumber q j) = piercingNumber q j - piercingNumber q i * cutCoefficient q i j k := by
    unfold cutNumber; rw [div_mul_cancel₀ _ αβ.ne']
  have R := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q faces hq below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
      (piercingNumber q) (fun _ => rfl) H F hH hF (cutCoefficient q i j k) (.inl ⟨Fk, by unfold cutCoefficient; rw [div_mul_cancel₀ _ qki.ne']⟩) 0 (1 / cutNumber q i j k)
      (.inl (by rw [zero_mul]; exact (cpos k).le)) (div_nonneg zero_le_one s0.le)
      (.inr (by rw [one_div_mul_eq_div, le_div_iff₀ s0]; exact (by linear_combination es)))).2
  rw [one_div_mul_eq_div, le_div_iff₀ s0] at R
  refine .inl ⟨Q0, ?_⟩
  rw [real_inner_comm (P x i) (P x j), real_inner_comm (P x i) (P x k), real_inner_comm (P x j) (P x k)] at R
  linear_combination R

/-- The number `s` of the cut is positive, from the condition of the pentagon along `x (3 + j) - x i`. -/
theorem cutNumber_pos (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (rowO : PentagonRowConditionWithoutFactor q i j k) : 0 < cutNumber q i j k := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ : (∀ a, 0 < piercingNumber q a) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have e : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have Rj := e ▸ N.height j
  have h : piercingNumber q j < 1 := by linarith only [csum, cpos i, cpos k]
  rw [piercingNumber, e, div_lt_one Rj] at h
  have Qle : cutCoefficient q i j k ≤ (q j k + q j j - 1) / q j i := by
    unfold cutCoefficient PentagonRowConditionWithoutFactor at *
    rw [div_le_div_iff₀ (N.pos k i) (N.pos j i)]; linear_combination rowO
  unfold cutNumber
  refine div_pos (sub_pos.2 (ratio_pos (N.pos j i) (S.below j k hjk) Rj (by linarith only [csum, cpos k]) (cpos j) (cpos i)
    (by rw [piercingNumber, e]) Qle)) (by linarith only [csum, cpos k])

/-! ## The theorems -/

theorem _root_.MinimalityExtra.locallyRupertByThreePentagonsAndACut : LocallyRupertByThreePentagonsAndACut := by
  intro x q faces hq below i j k hij hjk hik F M hF hM Fk FO FC MB m n shape
  obtain ⟨⟨m1, mal, mA⟩, ⟨n1, nal, nA⟩, rowO, T, neg⟩ := shape
  by_contra hN
  obtain ⟨H, hH⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (by fin_cases i <;> decide)
  obtain ⟨G, S, -⟩ := signs faces hq below hij hjk hik hH hF hM
  have N := S.nums
  have C := (pentagonFromABaseVertexToACapVertex x q faces hq i j k hij hjk hik (below i j hij) (below j k hjk) F hF _ rfl FC m m1 mal mA).resolve_right hN
  have B := (pentagonFromABaseVertexToACapVertex x q faces hq j k i hjk hik.symm hij.symm (below j k hjk) (below k i hik.symm) M hM _ rfl MB
    n n1 nal nA).resolve_right hN
  have O := (pentagonFromABaseVertexToACapVertexWithoutFactor x q faces hq k j i hjk.symm hij.symm hik.symm (below k j hjk.symm)
    (below j i hij.symm) F hF _ rfl FO rowO).resolve_right hN
  have s0 := cutNumber_pos S hN hij hjk hik rowO
  obtain ⟨Q0, R⟩ := (cut faces hq below S hN hij hjk hik hF hM Fk s0.le).resolve_right s0.ne'
  have pos := fun a b => N.pos a b
  have one : ∀ a b, a ≠ b → 0 ≤ 1 - q a b := fun a b h => (sub_pos.2 (below a b h)).le
  exact three_pentagons_contradiction (div_nonneg (pos i i).le (pos i k).le)
    (div_nonneg (sub_nonneg.2 ((below i j hij).le.trans m1)) (pos i k).le) (div_nonneg (pos j j).le (pos j i).le)
    (div_nonneg (one k i hik.symm) (pos k k).le) (div_nonneg (pos k j).le (pos k k).le) (div_nonneg (one j i hij.symm) (pos j k).le)
    (div_nonneg (pos j j).le (pos j k).le) (div_nonneg (one k j hjk.symm) (pos k i).le) T Q0 s0 (neg_nonneg.2 (S.acute hN i j hij))
    (neg_nonneg.2 (S.acute hN i k hik)) (neg_nonneg.2 (S.acute hN j k hjk)) (real_inner_self_pos.2 (S.edge_ne k)) R
    (row_first S hij hjk hik C) (row_without_factor S hij hjk hik O) (row_second S hij hjk hik B) neg

theorem _root_.MinimalityExtra.locallyRupertByTwoPentagonsACutAndAPiercingView : LocallyRupertByTwoPentagonsACutAndAPiercingView := by
  intro x q faces hq below i j k hij hjk hik F M hF hM Fk FO MB n shape
  obtain ⟨⟨n1, nal, nA⟩, rowO, T, neg⟩ := shape
  by_contra hN
  obtain ⟨H, hH⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (by fin_cases i <;> decide)
  obtain ⟨G, S, -⟩ := signs faces hq below hij hjk hik hH hF hM
  have N := S.nums
  have B := (pentagonFromABaseVertexToACapVertex x q faces hq j k i hjk hik.symm hij.symm (below j k hjk) (below k i hik.symm) M hM _ rfl MB
    n n1 nal nA).resolve_right hN
  have O := (pentagonFromABaseVertexToACapVertexWithoutFactor x q faces hq k j i hjk.symm hij.symm hik.symm (below k j hjk.symm)
    (below j i hij.symm) F hF _ rfl FO rowO).resolve_right hN
  have s0 := cutNumber_pos S hN hij hjk hik rowO
  obtain ⟨Q0, R⟩ := (cut faces hq below S hN hij hjk hik hF hM Fk s0.le).resolve_right s0.ne'
  obtain ⟨cpos, csum⟩ : (∀ a, 0 < piercingNumber q a) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have V := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) (piercingNumber q) (nine_of_ten faces) hq
    (fun _ => rfl) (fun _ => rfl) below hN i k j hik hjk.symm hij _ rfl
  change ⟪P x i, piercingNumber q i • P x i + piercingNumber q k • P x k + (1 - piercingNumber q i - piercingNumber q k) • P x j⟫
    ≤ ⟪P x j, piercingNumber q i • P x i + piercingNumber q k • P x k + (1 - piercingNumber q i - piercingNumber q k) • P x j⟫ at V
  simp only [inner_add_right, real_inner_smul_right, real_inner_comm (P x i) (P x j)] at V
  have ci := cpos i
  have rowV : 0 ≤ (1 - piercingNumber q i - piercingNumber q k) / piercingNumber q i * ⟪P x j, P x j⟫ - ⟪P x i, P x i⟫
      + ((1 - piercingNumber q i - piercingNumber q k) / piercingNumber q i - 1) * -⟪P x i, P x j⟫
      + piercingNumber q k / piercingNumber q i * (-⟪P x i, P x k⟫ - -⟪P x j, P x k⟫) := by
    refine nonneg_of_mul_nonneg_right ?_ ci
    refine le_of_le_of_eq (sub_nonneg.2 V) ?_
    field_simp
    ring
  have pos := fun a b => N.pos a b
  have one : ∀ a b, a ≠ b → 0 ≤ 1 - q a b := fun a b h => (sub_pos.2 (below a b h)).le
  exact two_pentagons_and_views_contradiction (div_nonneg (pos j j).le (pos j i).le)
    (div_nonneg (one k i hik.symm) (pos k k).le) (div_nonneg (pos k j).le (pos k k).le) (div_nonneg (one j i hij.symm) (pos j k).le)
    (div_nonneg (pos j j).le (pos j k).le) (div_nonneg (one k j hjk.symm) (pos k i).le)
    (div_nonneg (by linarith only [csum, cpos j]) ci.le) T Q0 s0 (neg_nonneg.2 (S.acute hN i j hij))
    (neg_nonneg.2 (S.acute hN i k hik)) (neg_nonneg.2 (S.acute hN j k hjk)) (real_inner_self_pos.2 (S.edge_ne k)) R
    rowV (row_without_factor S hij hjk hik O) (row_second S hij hjk hik B) neg

theorem _root_.MinimalityExtra.locallyRupertByTwoPentagonsAPiercingViewAndACut : LocallyRupertByTwoPentagonsAPiercingViewAndACut := by
  intro x q faces hq below i j k hij hjk hik F M hF hM Fi FC MB m n shape
  obtain ⟨⟨m1, mal, mA⟩, ⟨n1, nal, nA⟩, neg⟩ := shape
  by_contra hN
  obtain ⟨H, hH⟩ := faces (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] i) (by fin_cases i <;> decide)
  obtain ⟨G, S, -⟩ := signs faces hq below hij hjk hik hH hF hM
  have N := S.nums
  have C := (pentagonFromABaseVertexToACapVertex x q faces hq i j k hij hjk hik (below i j hij) (below j k hjk) F hF _ rfl FC m m1 mal mA).resolve_right hN
  have B := (pentagonFromABaseVertexToACapVertex x q faces hq j k i hjk hik.symm hij.symm (below j k hjk) (below k i hik.symm) M hM _ rfl MB
    n n1 nal nA).resolve_right hN
  obtain ⟨cpos, csum⟩ : (∀ a, 0 < piercingNumber q a) ∧ piercingNumber q i + piercingNumber q j + piercingNumber q k ≤ 1 :=
    piercing S hN hij hjk hik
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have V := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) (piercingNumber q) (nine_of_ten faces) hq
    (fun _ => rfl) (fun _ => rfl) below hN k j i hjk.symm hij.symm hik.symm _ rfl
  change ⟪P x k, piercingNumber q k • P x k + piercingNumber q j • P x j + (1 - piercingNumber q k - piercingNumber q j) • P x i⟫
    ≤ ⟪P x i, piercingNumber q k • P x k + piercingNumber q j • P x j + (1 - piercingNumber q k - piercingNumber q j) • P x i⟫ at V
  simp only [inner_add_right, real_inner_smul_right, real_inner_comm (P x i) (P x k),
    real_inner_comm (P x j) (P x k)] at V
  have rowV : 0 ≤ (1 - piercingNumber q j - piercingNumber q k) / piercingNumber q k * ⟪P x i, P x i⟫ - ⟪P x k, P x k⟫
      + ((1 - piercingNumber q j - piercingNumber q k) / piercingNumber q k - 1) * -⟪P x i, P x k⟫
      + piercingNumber q j / piercingNumber q k * (-⟪P x j, P x k⟫ - -⟪P x i, P x j⟫) := by
    refine nonneg_of_mul_nonneg_right ?_ ck
    refine le_of_le_of_eq (sub_nonneg.2 V) ?_
    field_simp
    ring
  -- the cut with `i`, `k` exchanged
  have qik := N.pos i k
  have P0 : 0 ≤ cutCoefficient q k j i := by
    refine div_nonneg (sub_nonneg.2 ?_) qik.le
    by_contra t
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below i j k hij hjk hik (not_le.1 t) F
      hF (.inl Fi))
  have c1 : 0 < 1 - piercingNumber q j := by linarith only [csum, ci, ck]
  have z0 : 0 < piercingNumber q j / (1 - piercingNumber q j) := div_pos cj c1
  obtain ⟨r, hr⟩ : ∃ r, r = max (piercingNumber q j / (1 - piercingNumber q j)) (cutNumber q k j i) := ⟨_, rfl⟩
  rw [← hr] at neg
  have r0 : 0 < r := hr ▸ lt_max_of_lt_left z0
  have choice : 1 - piercingNumber q j ≤ 1 / r * piercingNumber q j ∨
      1 - piercingNumber q j - piercingNumber q k ≤ 1 / r * (piercingNumber q j - piercingNumber q k * cutCoefficient q k j i) := by
    simp only [one_div_mul_eq_div, le_div_iff₀ r0]
    rcases max_choice (piercingNumber q j / (1 - piercingNumber q j)) (cutNumber q k j i) with h | h <;> rw [← hr] at h
    · exact .inl (by rw [h, mul_div_cancel₀ _ c1.ne'])
    · have d : 0 < 1 - piercingNumber q k - piercingNumber q j := by linarith only [csum, ci]
      have es : cutNumber q k j i * (1 - piercingNumber q k - piercingNumber q j)
          = piercingNumber q j - piercingNumber q k * cutCoefficient q k j i := by
        unfold cutNumber; rw [div_mul_cancel₀ _ d.ne']
      exact .inr (by rw [h]; exact (by linear_combination es))
  have R := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q faces hq below hN i j k hij hjk hik (P x) (fun _ => rfl)
      (piercingNumber q) (fun _ => rfl) H F hH hF (cutCoefficient q k j i)
      (.inl ⟨Fi, by unfold cutCoefficient; rw [div_mul_cancel₀ _ qik.ne']⟩) 0 (1 / r)
      (.inl (by rw [zero_mul]; exact ci.le)) (div_nonneg zero_le_one r0.le) choice).2
  rw [one_div_mul_eq_div, le_div_iff₀ r0] at R
  have budget : r * -⟪P x j, P x k⟫ + -⟪P x i, P x k⟫ + r * cutCoefficient q k j i * -⟪P x i, P x j⟫
      ≤ cutCoefficient q k j i * ⟪P x i, P x i⟫ := by linear_combination R
  have pos := fun a b => N.pos a b
  have one : ∀ a b, a ≠ b → 0 ≤ 1 - q a b := fun a b h => (sub_pos.2 (below a b h)).le
  exact two_pentagons_and_other_cut_contradiction (div_nonneg (sub_nonneg.2 ((below i j hij).le.trans m1)) (pos i k).le)
    (div_nonneg (one j k hjk) (pos j i).le) (div_nonneg (sub_nonneg.2 ((below j k hjk).le.trans n1)) (pos j i).le)
    (div_nonneg (pos k j).le (pos k k).le) P0 r0 (neg_nonneg.2 (S.acute hN i j hij))
    (neg_nonneg.2 (S.acute hN i k hik)) (neg_nonneg.2 (S.acute hN j k hjk)) (real_inner_self_pos.2 (S.edge_ne i)) budget
    (row_first S hij hjk hik C) rowV (row_second S hij hjk hik B) neg

/-! The conditions on the coordinates hold for the examples of the three statements. -/

example : ShapeConditionsForThreePentagonsAndACut
    ![![5/14, 6/7, 5/7], ![100/107, 40/107, 100/107], ![100/101, 86/101, 20/101]] 0 1 2 1 (20/13) := by
  unfold ShapeConditionsForThreePentagonsAndACut PentagonRowConditions PentagonRowConditionWithoutFactor NegativeOnTheBudget cutNumber
    cutCoefficient piercingNumber
  simp [Fin.sum_univ_three]
  norm_num

example : ShapeConditionsForTwoPentagonsACutAndAPiercingView
    ![![5/14, 6/7, 5/7], ![100/107, 40/107, 100/107], ![100/101, 86/101, 20/101]] 0 1 2 (20/13) := by
  unfold ShapeConditionsForTwoPentagonsACutAndAPiercingView PentagonRowConditions PentagonRowConditionWithoutFactor
    NegativeOnTheBudget cutNumber cutCoefficient piercingNumber
  simp [Fin.sum_univ_three]
  norm_num

example : ShapeConditionsForTwoPentagonsAPiercingViewAndACut
    ![![1/10, 19/20, 9/20], ![19/20, 9/20, 9/10], ![19/20, 17/20, 3/5]] 0 1 2 1 (5/4) := by
  unfold ShapeConditionsForTwoPentagonsAPiercingViewAndACut PentagonRowConditions NegativeOnTheBudget cutNumber cutCoefficient
    piercingNumber
  simp [Fin.sum_univ_three]
  norm_num

end OneWrongSignThreeTests

end MinimalityExtra
