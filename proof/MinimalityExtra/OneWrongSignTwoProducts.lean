module

public import MinimalityExtra.OneWrongSignShapeBound

/-!
# One wrong sign for the type of the Septopert: two further shape inequalities

The solid is an octahedron with a cap `x 6` on the face `x 0`, `x 1`, `x 2`, with all ten faces. `P x l = x l - x 6` and
`Q x a = x (3 + a) - x 6`, with `Q x a = ∑ b, q a b • P x b`. For different `i`, `j`, `k` write `I, J, K = P x i, P x j, P x k`.

- `locallyRupertForTwoViewsOnTheSameSideAndAShapeInequality`: two views at a wrong sign and one shape inequality.
- `locallyRupertForAViewAtTheOtherCornerAndABoxInequality`: one view and one inequality between sums of positive parts.

For the second view inequality of each statement see `LocallyRupertForAViewAtADirectedCorner`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra

namespace OneWrongSignTwoProducts

open TipPiercing Below AcuteBase OneWrongSign TwoShears OneWrongSignTwoViews OneWrongSignShapeBound

/-! ## Algebra -/

/-- A determinant of the piercing inequalities of two rows. -/
theorem det_of_piercing {a b c d R S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (R0 : 0 < R) (S0 : 0 < S) (h1 : a * S < c * R) (h2 : b * R < d * S) :
    a * b < c * d := by
  have m := mul_lt_mul'' h1 h2 (mul_nonneg ha S0.le) (mul_nonneg hb R0.le)
  refine lt_of_mul_lt_mul_right (a := R * S) ?_ (mul_pos R0 S0).le
  linear_combination m

/-- **The order of two rows from one wrong sign.** `a`, `e` are the values of the normal at `x i` on `J`, `K`, and `f`, `h` those of the normal at `x k`
on `I`, `J`. The rows `j`, `k` of `q` are `(ji, jj, jk)` and `(ki, kj, kk)`. -/
theorem order_of_rows {ji jj jk ki kj kk a e f h : ℝ} (jj0 : 0 < jj) (jk0 : 0 < jk) (ji0 : 0 < ji) (ki0 : 0 < ki) (kj0 : 0 ≤ kj) (kk0 : 0 < kk)
    (ki1 : ki < 1) (two : 1 < ji + jk) (det : jj * kk < jk * kj) (a0 : a ≤ 0) (f0 : 0 ≤ f) (h0 : 0 ≤ h) (fij : ji + jj * a + jk * e = 1)
    (fik : ki + kj * a + kk * e = 1) (fkj : ji * f + jj * h + jk = 1) (ok : ki * f + kj * h + kk < 1) : ji < ki ∧ kk < jk := by
  have A : kk * (ji + jk - 1) ≤ jk * (ki + kk - 1) := by
    have m : 0 ≤ a * (jj * kk - jk * kj) := mul_nonneg_of_nonpos_of_nonpos a0 (by linarith only [det])
    have e' : a * (jj * kk - jk * kj) = (kk - jk) - (kk * ji - jk * ki) := by linear_combination kk * fij - jk * fik
    linear_combination m + e'
  have T0 : 0 < ji + jk - 1 := by linarith only [two]
  have S0 : 0 < ki + kk - 1 := pos_of_mul_pos_right ((mul_pos kk0 T0).trans_le A) jk0.le
  have ko : ji * kk < ki * jk := by
    by_contra! H
    have l : ki * jj < ji * kj := by
      refine lt_of_mul_lt_mul_right (a := jk) ?_ jk0.le
      have h1 := mul_lt_mul_of_pos_left det ji0
      have h2 := mul_le_mul_of_nonneg_left H jj0.le
      linear_combination h1 + h2
    have B : ji * (ki + kk - 1) < ki * (ji + jk - 1) := by
      have m := mul_nonneg h0 (sub_nonneg.2 l.le)
      have n := mul_lt_mul_of_pos_left ok ji0
      linear_combination m + n - ki * fkj
    have m := mul_lt_mul_of_pos_of_nonneg' B A (mul_pos kk0 T0) (mul_nonneg ki0.le T0.le)
    have : ji * kk < ki * jk := by
      refine lt_of_mul_lt_mul_right (a := (ki + kk - 1) * (ji + jk - 1)) ?_ (mul_pos S0 T0).le
      linear_combination m
    exact not_lt.2 H this
  have B : jk * (1 - ki) ≤ kk * (1 - ji) := by linear_combination A
  have d0 : ji < ki := by
    by_contra! H
    have h2 := mul_lt_mul_of_pos_left ko (sub_pos.2 ki1)
    have h3 := mul_le_mul_of_nonneg_left B ki0.le
    have h4 : ki * (kk * (1 - ji)) ≤ ji * (kk * (1 - ki)) := by
      have := mul_le_mul_of_nonneg_left H kk0.le
      linear_combination this
    linarith only [h2, h3, h4]
  refine ⟨d0, ?_⟩
  by_contra! H
  have e0 : 0 < e := by
    have m := mul_nonpos_of_nonneg_of_nonpos kj0 a0
    exact pos_of_mul_pos_right (show 0 < kk * e by linarith only [m, fik, ki1]) kk0.le
  have J : jj < kj := by
    by_contra! J
    have m := mul_nonneg_of_nonpos_of_nonpos a0 (sub_nonpos.2 J)
    have n := mul_nonneg e0.le (sub_nonneg.2 H)
    linarith only [m, n, fij, fik, d0]
  have m1 := mul_nonneg f0 (sub_nonneg.2 d0.le)
  have m2 := mul_nonneg h0 (sub_nonneg.2 J.le)
  linarith only [m1, m2, H, fkj, ok]

/-- The numbers of `order_of_rows` for the first example below. -/
example : (9 / 10 : ℝ) < 1 ∧ (1 : ℝ) < 1 / 2 + 3 / 4 ∧ (1 / 2 : ℝ) * (1 / 4) < 3 / 4 * (1 / 2) := by
  norm_num

/-- **A wrong sign and `α + γ < 1` give `q i i < q k i`.** The rows are divided by `q i k`. -/
theorem diagonal_below {u v x t g o a : ℝ} (u0 : 0 < u) (v0 : 0 ≤ v) (v1 : v < 1) (g0 : 0 ≤ g) (o0 : 0 < o) (ρ : u < (1 - v) * (t - g))
    (z : t * o < 1 + g * o) (a0 : a ≤ 0) (above : u + x * a + (g - t * a) < x + v) : u * g * o < x + v - u := by
  have ρ0 : 0 < t - g := pos_of_mul_pos_right (u0.trans ρ) (sub_pos.2 v1).le
  have uρ : u < t - g := by
    have := mul_nonneg v0 ρ0.le
    linarith only [ρ, this]
  have uo : u * o < 1 := by
    have := mul_lt_mul_of_pos_right uρ o0
    linear_combination this + z
  have y : 0 < x + v - u - g := by
    rcases le_or_gt x t with h | h
    · have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) a0
      linarith only [this, above]
    · linarith only [h, uρ, v0]
  have m := mul_le_mul_of_nonneg_left uo.le g0
  linear_combination y + m

/-- The numbers of `diagonal_below`. -/
example : (1 / 4 : ℝ) < (1 - 0) * (1 - 0) ∧ (1 : ℝ) * (1 / 2) < 1 + 0 * (1 / 2) ∧ (1 / 4 : ℝ) + 1 * 0 + (0 - 1 * 0) < 1 + 0 := by
  norm_num

/-- **The box.** `U` and `W` are `⟪I, I⟫` and `⟪K, K⟫`, and `a`, `b`, `d` are `-⟪I, J⟫`, `-⟪I, K⟫`, `-⟪J, K⟫`, all divided by `⟪J, J⟫`. -/
theorem box_contradiction {α β u v z χ P Q C r₁ r₂ U W a b d : ℝ} (αβ : 0 < 1 - α - β) (hα : α * (1 - v + u) = u)
    (hC : C = (1 + u - v) * (1 - α - β)) (le : C ≤ χ) (P0 : 0 ≤ P) (Q0 : 0 ≤ Q) (r10 : 0 < r₁) (r20 : 0 < r₂) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (d0 : 0 ≤ d) (A0 : 0 ≤ 1 + u - v) (viewI : 0 ≤ -α * (b + U) + β * (a - d) + (1 - α - β) * (W + b)) (viewJ : 0 ≤ α * (a - b) - β * (1 + d) + (1 - α - β) * (W + d))
    (row1 : d + r₁ * (b + P * a) ≤ P) (row2 : a + r₂ * (b + Q * d) ≤ Q)
    (view : 0 ≤ (u * U + v * a - b) + z * (u * a + v + d) - χ * (W - u * b + v * d))
    (box : ((C - χ) * β / (1 - α - β) + v * z) + Q * max 0 (1 - C + u * z - (C - χ) * α / (1 - α - β))
      + min (P / r₁) (Q / r₂) * max 0 (C - u - 1 + χ * u + (C - χ) * α / (1 - α - β))
      + P * max 0 ((C - χ) * β / (1 - α - β) + v * z + (1 - v) * (χ + z - 1)) < 0) : False := by
  have dP : d ≤ P := by
    have := mul_nonneg r10.le (add_nonneg b0 (mul_nonneg P0 a0))
    linarith only [this, row1]
  have aQ : a ≤ Q := by
    have := mul_nonneg r20.le (add_nonneg b0 (mul_nonneg Q0 d0))
    linarith only [this, row2]
  have bm : b ≤ min (P / r₁) (Q / r₂) := by
    refine le_min ?_ ?_
    · rw [le_div_iff₀ r10]
      have := mul_nonneg r10.le (mul_nonneg P0 a0)
      linear_combination this + row1 + d0
    · rw [le_div_iff₀ r20]
      have := mul_nonneg r20.le (mul_nonneg Q0 d0)
      linear_combination this + row2 + a0
  obtain ⟨A, hA⟩ : ∃ A, A = α / (1 - α - β) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = β / (1 - α - β) := ⟨_, rfl⟩
  have eA : A * (1 - α - β) = α := by rw [hA, div_mul_cancel₀ _ αβ.ne']
  have eB : B * (1 - α - β) = β := by rw [hB, div_mul_cancel₀ _ αβ.ne']
  have e1 : (C - χ) * β / (1 - α - β) = (C - χ) * B := by rw [hB, mul_div_assoc]
  have e2 : (C - χ) * α / (1 - α - β) = (C - χ) * A := by rw [hA, mul_div_assoc]
  rw [e1, e2] at box
  have rp : B * (1 + d) - A * (a - b) ≤ W + d := by
    refine le_of_mul_le_mul_left ?_ αβ
    linear_combination viewJ + (1 + d) * eB - (a - b) * eA
  have I : u * U + v * a - b ≤ C * (W + d) + (1 - C) * a + (C - u - 1) * b - (1 - v) * d := by
    have h := mul_le_mul_of_nonneg_left viewI A0
    have eu : (1 + u - v) * α = u := by linear_combination hα
    have eβ : (1 + u - v) * β = 1 - v - C := by linear_combination hC - eu
    have E : (1 + u - v) * (-α * (b + U) + β * (a - d) + (1 - α - β) * (W + b))
        = -u * (b + U) + (1 - v - C) * (a - d) + C * (W + b) := by
      linear_combination -(b + U) * eu + (a - d) * eβ - (W + b) * hC
    rw [mul_zero, E] at h
    linear_combination h
  have m := mul_le_mul_of_nonpos_left rp (sub_nonpos.2 le)
  have F : 0 ≤ ((C - χ) * B + v * z) + (1 - C + u * z - (C - χ) * A) * a + (C - u - 1 + χ * u + (C - χ) * A) * b
      + ((C - χ) * B + v * z + (1 - v) * (χ + z - 1)) * d := by
    linear_combination view + I + m
  have key : ∀ (c y Y : ℝ), 0 ≤ y → y ≤ Y → c * y ≤ Y * max 0 c := fun c y Y h1 h2 =>
    ((mul_le_mul_of_nonneg_right (le_max_right 0 c) h1).trans (mul_le_mul_of_nonneg_left h2 (le_max_left 0 c))).trans (mul_comm _ _).le
  have k1 := key (1 - C + u * z - (C - χ) * A) a Q a0 aQ
  have k2 := key (C - u - 1 + χ * u + (C - χ) * A) b _ b0 bm
  have k3 := key ((C - χ) * B + v * z + (1 - v) * (χ + z - 1)) d P d0 dP
  linarith only [F, k1, k2, k3, box]

/-! ## The solid -/

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {G : Fin 3 → ℝ³} {i j k : Fin 3}

/-- **The two views contradict the shape inequality.** -/
theorem two_views_same_side (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (jk : 0 ≤ ⟪G j, P x k⟫) (ki : 0 ≤ ⟪G k, P x i⟫) (kj : 0 ≤ ⟪G k, P x j⟫)
    (V : ⟪TwoShears.Q x k - P x i, TwoShears.Q x i - P x j⟫ ≤ 0)
    (W : ⟪TwoShears.Q x k - TwoShears.Q x j, TwoShears.Q x k - P x i⟫ ≤ 0) (shape : ShapeInequalityForTwoViewsOnTheSameSide q i j k) : False := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRj : ∑ b, q j b - 1 = q j i + q j j + q j k - 1 := by rw [sum_three' _ hij hjk hik]
  have eRk : ∑ b, q k b - 1 = q k i + q k j + q k k - 1 := by rw [sum_three' _ hij hjk hik]
  have Rj := eRj ▸ N.height j
  have Rk := eRk ▸ N.height k
  have qik := N.pos i k
  have qjj := N.pos j j
  have qkk := N.pos k k
  have qki := N.pos k i
  have e0 : 0 < 1 - c i - c k := by linarith only [csum, cpos j]
  have two : 1 ≤ q k k + q k j := by
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below k j i hjk.symm hij.symm hik.symm (not_le.1 s) (G j)
      (S.normal j) (.inl jk))
  have jik : 1 < q j i + q j k := by
    have h : c j < 1 := by linarith only [csum, cpos i, cpos k]
    rw [cv, eRj, div_lt_one Rj] at h
    linarith only [h]
  have pjk := N.pierce j k hjk
  have pkj := N.pierce k j hjk.symm
  rw [eRj, eRk] at pjk pkj
  have det : q j j * q k k < q j k * q k j := (det_of_piercing qjj.le qkk.le Rj Rk pjk pkj).trans_eq (mul_comm _ _)
  have fc : ∀ a b : Fin 3, a ≠ b → q b i * ⟪G a, P x i⟫ + q b j * ⟪G a, P x j⟫ + q b k * ⟪G a, P x k⟫ = 1 := fun a b h => by
    have h1 := N.face a b h
    rwa [sum_three' _ hij hjk hik] at h1
  have fij := fc i j hij
  have fik := fc i k hik
  have fkj := fc k j hjk.symm
  have ok := N.opposite k
  rw [sum_three' _ hij hjk hik] at ok
  simp only [S.one, mul_one] at fij fik fkj ok
  obtain ⟨d0, d2⟩ := order_of_rows qjj (N.pos j k) (N.pos j i) qki (N.pos k j).le qkk (S.below k i hik.symm) jik det ij ki kj fij fik fkj ok
  obtain ⟨s, hs⟩ : ∃ s, s = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ div_nonneg (by linarith only [two]) qki.le
  have es : s * q k i = q k k + q k j - 1 := by rw [hs, div_mul_cancel₀ _ qki.ne']
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  have g0 : 0 < g := hg ▸ div_pos (sub_pos.2 (S.below k i hik.symm)) qkk
  have u0 : 0 < u := hu ▸ div_pos (N.pos i i) qik
  obtain ⟨D, hD⟩ : ∃ D, D = (q k i - q j i) + u * (q j k - q k k) := ⟨_, rfl⟩
  have D0 : 0 < D := hD ▸ add_pos (sub_pos.2 d0) (mul_pos u0 (sub_pos.2 d2))
  obtain ⟨T, hT⟩ : ∃ T, T = ((q k j - q j j) - v * (q j k - q k k)) / D := ⟨_, rfl⟩
  have main := shape c cv s T hs (by rw [hT, hD, hu, hv])
  rw [← hg, ← ht] at main
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 - c k) / c k := ⟨_, rfl⟩
  have ρc : ρ * c k = 1 - c k := by rw [hρ, div_mul_cancel₀ _ (cpos k).ne']
  have etρ : t = g + ρ := by
    have h1 := qkk.ne'
    have h2 : q k i + q k j + q k k - 1 ≠ 0 := Rk.ne'
    rw [ht, hg, hρ, cv, eRk]
    field_simp
    ring
  have eV : TwoShears.Q x i - P x j = q i k • (u • P x i - v • P x j + P x k) := by
    have a : q i k * u = q i i := by rw [hu, mul_div_cancel₀ _ qik.ne']
    have b : q i k * v = 1 - q i j := by rw [hv, mul_div_cancel₀ _ qik.ne']
    rw [Q_expand S i hij hjk hik, smul_add, smul_sub, smul_smul, smul_smul, a, b]
    module
  have eZ : TwoShears.Q x k - P x i = (-q k k) • (g • P x i - t • P x j - P x k) := by
    have a : q k k * g = 1 - q k i := by rw [hg, mul_div_cancel₀ _ qkk.ne']
    have b : q k k * t = q k j := by rw [ht, mul_div_cancel₀ _ qkk.ne']
    rw [Q_expand S k hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, neg_mul, a, neg_mul, b]
    module
  have V0 : 0 ≤ ⟪u • P x i - v • P x j + P x k, g • P x i - t • P x j - P x k⟫ := by
    rw [eZ, eV, real_inner_smul_left, real_inner_smul_right, neg_mul, neg_nonpos, real_inner_comm] at V
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right V qkk) qik
  have W1 : 0 ≤ ⟪TwoShears.Q x k - TwoShears.Q x j, g • P x i - t • P x j - P x k⟫ := by
    rw [eZ, real_inner_smul_right, neg_mul, neg_nonpos] at W
    exact nonneg_of_mul_nonneg_right W qkk
  have M : 0 ≤ ⟪P x i + T • P x j, g • P x i - t • P x j - P x k⟫ := by
    have e : D • (P x i + T • P x j)
        = (TwoShears.Q x k - TwoShears.Q x j) + (q j k - q k k) • (u • P x i - v • P x j + P x k) := by
      have a : D * T = (q k j - q j j) - v * (q j k - q k k) := by rw [hT, mul_div_cancel₀ _ D0.ne']
      rw [smul_add, smul_smul, a, Q_expand S k hij hjk hik, Q_expand S j hij hjk hik, hD]
      module
    have h : 0 ≤ D * ⟪P x i + T • P x j, g • P x i - t • P x j - P x k⟫ := by
      rw [← real_inner_smul_left, e, inner_add_left, real_inner_smul_left]
      exact add_nonneg W1 (mul_nonneg (sub_pos.2 d2).le V0)
    exact nonneg_of_mul_nonneg_right h D0
  have view := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN i k j hik hjk.symm hij _ rfl
  have R1 := (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN k j i hjk.symm hij.symm hik.symm (P x) (fun _ => rfl)
      c cv (G k) (G j) (S.normal k) (S.normal j) s (.inl ⟨jk, es.ge⟩)
      (c k / (1 - c k)) ((1 - c j) / c j)
      (.inl (div_mul_cancel₀ _ (show 1 - c k ≠ 0 by
        exact (show 0 < 1 - c k by linarith only [e0, cpos i]).ne')).le)
      (div_nonneg (show 0 ≤ 1 - c j by linarith only [csum, cpos i, cpos k]) (cpos j).le)
      (.inl (div_mul_cancel₀ _ (cpos j).ne').ge)).1
  have ck1 : 0 < 1 - c k := by linarith only [e0, cpos i]
  have eA : ρ * (c k / (1 - c k)) = 1 := by
    have h1 := (cpos k).ne'
    have h2 := ck1.ne'
    rw [hρ]
    field_simp
  have R : 0 ≤ ⟪ρ • P x j + P x k, P x i + s • P x j⟫ := by
    have ρ0 : 0 ≤ ρ := hρ ▸ (div_pos ck1 (cpos k)).le
    have h := mul_le_mul_of_nonneg_left R1 ρ0
    rw [mul_add, ← mul_assoc ρ, eA, one_mul] at h
    have e : ⟪ρ • P x j + P x k, P x i + s • P x j⟫
        = ρ * ⟪P x i, P x j⟫ + ρ * s * ⟪P x j, P x j⟫ + ⟪P x k, P x i⟫ + s * ⟪P x k, P x j⟫ := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm (P x i) (P x j)]
      ring
    rw [e]
    rw [real_inner_comm (P x i) (P x j)] at h
    linear_combination h
  refine two_views_combination (P x i) (P x j) (P x k) t g s T ρ (c i) (c k) g0 s0 (cpos i) (cpos k) e0 ρc etρ main (S.edge_ne i) (S.edge_ne j)
    (S.acute hN i j hij) (S.acute hN i k hik) (S.acute hN j k hjk) M ?_ R
  rw [inner_sub_left, sub_nonneg]
  exact view

/-- **The view at the other corner contradicts the box inequality.** -/
theorem other_corner (S : Normals x q G) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (ij : ⟪G i, P x j⟫ ≤ 0) (ji : 0 ≤ ⟪G j, P x i⟫) (jk : 0 ≤ ⟪G j, P x k⟫)
    (V : 0 ≤ ⟪TwoShears.Q x i - P x j, TwoShears.Q x k - TwoShears.Q x i⟫) (box : BoxInequalityAtTheOtherCorner q i j k) : False := by
  have N := S.nums
  obtain ⟨cpos, csum⟩ := piercing S hN hij hjk hik
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, c = fun a => q a a / (∑ b, q a b - 1) := ⟨_, rfl⟩
  have cv : ∀ a, c a = q a a / (∑ b, q a b - 1) := fun a => by rw [hc]
  simp only [← cv] at csum cpos
  have eRi : ∑ b, q i b - 1 = q i i + q i j + q i k - 1 := by rw [sum_three' _ hij hjk hik]
  have Ri := eRi ▸ N.height i
  have qik := N.pos i k
  have qkk := N.pos k k
  have qki := N.pos k i
  have ci := cpos i
  have cj := cpos j
  have ck := cpos k
  have ci1 : 0 < 1 - c i := by linarith only [csum, cj, ck]
  have cj1 : c j ≤ 1 := by linarith only [csum, ci, ck]
  have ck1 : 0 < 1 - c k := by linarith only [csum, ci, cj]
  have αβ : 0 < 1 - c i - c j := by linarith only [csum, ck]
  have αγ : 0 < 1 - c i - c k := by linarith only [csum, cj]
  have two : ∀ a b d : Fin 3, a ≠ b → b ≠ d → a ≠ d → 0 ≤ ⟪G b, P x a⟫ → 1 ≤ q a a + q a b := by
    intro a b d h1 h2 h3 n
    by_contra s
    exact hN (locallyRupertForTwoCoordinatesWithSumBelowOne x q S.faces S.coord S.below a b d h1 h2 h3 (not_le.1 s) (G b) (S.normal b) (.inl n))
  have Pij := two i j k hij hjk hik ji
  have Pkj := two k j i hjk.symm hij.symm hik.symm jk
  obtain ⟨u, hu⟩ : ∃ u, u = q i i / q i k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - q i j) / q i k := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = q i j / q i k := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = (q i i + q i j - 1) / q i k := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = q k j / q k k := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (1 - q k i) / q k k := ⟨_, rfl⟩
  obtain ⟨o, ho⟩ : ∃ o, o = q k k / q k i := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (q k k + q k j - 1) / q k i := ⟨_, rfl⟩
  have eα : c i * (1 - v + u) = u := by
    have e : 1 - v + u = (q i i + q i j + q i k - 1) / q i k := by rw [hv, hu]; field_simp; ring
    rw [e, hu, cv, eRi]; field_simp
  have u0 : 0 < u := hu ▸ div_pos (N.pos i i) qik
  have v0 : 0 ≤ v := hv ▸ div_nonneg (sub_pos.2 (S.below i j hij)).le qik.le
  have v1 : v < 1 := by
    have h1 : 0 < 1 - v := by
      refine pos_of_mul_pos_right (a := c i) ?_ ci.le
      have h2 := mul_pos u0 ci1
      have e : c i * (1 - v) = u * (1 - c i) := by linear_combination eα
      rwa [e]
    linarith only [h1]
  have uv : v ≤ u := by rw [hv, hu]; exact div_le_div_of_nonneg_right (by linarith only [Pij]) qik.le
  have p0 : 0 ≤ p := hp ▸ div_nonneg (by linarith only [Pij]) qik.le
  have Q0 : 0 ≤ Q := hQ ▸ div_nonneg (by linarith only [Pkj]) qki.le
  have g0 : 0 ≤ g := hg ▸ div_nonneg (sub_pos.2 (S.below k i hik.symm)).le qkk.le
  have o0 : 0 < o := ho ▸ div_pos qkk qki
  -- the diagonal entry of row `i` is below the entry of row `k`
  have diag : q i i < q k i := by
    have fc : q k i * ⟪G i, P x i⟫ + q k j * ⟪G i, P x j⟫ + q k k * ⟪G i, P x k⟫ = 1 := by
      have h1 := N.face i k hik
      rwa [sum_three' _ hij hjk hik] at h1
    have op := N.opposite i
    rw [sum_three' _ hij hjk hik] at op
    simp only [S.one, mul_one] at fc op
    have en : ⟪G i, P x k⟫ = g - t * ⟪G i, P x j⟫ := by
      rw [hg, ht]; field_simp; linear_combination fc
    have eγ : c k * (1 + (t - g)) = 1 := by
      have e : 1 + (t - g) = (q k i + q k j + q k k - 1) / q k k := by rw [ht, hg]; field_simp; ring
      have h2 : q k i + q k j + q k k - 1 ≠ 0 := by
        have := N.height k
        rw [sum_three' _ hij hjk hik] at this
        exact this.ne'
      rw [e, cv, sum_three' _ hij hjk hik]; field_simp
    have ρ : u < (1 - v) * (t - g) := by
      have ρ1 : 0 < 1 + (t - g) := pos_of_mul_pos_right (show 0 < c k * (1 + (t - g)) by rw [eγ]; exact one_pos) ck.le
      have h := mul_pos (mul_pos αγ (show 0 < 1 - v + u by linarith only [v1, u0])) ρ1
      have e : (1 - c i - c k) * (1 - v + u) * (1 + (t - g)) = (1 - v) * (t - g) - u := by
        linear_combination -(1 + (t - g)) * eα - (1 - v + u) * eγ
      linarith only [h, e]
    have eto : t * o = q k j / q k i := by rw [ht, ho]; field_simp
    have ego : 1 + g * o = 1 / q k i := by rw [hg, ho]; field_simp; ring
    have z : t * o < 1 + g * o := by
      rw [eto, ego]; exact div_lt_div_of_pos_right (S.below k j hjk.symm) qki
    have above : u + X * ⟪G i, P x j⟫ + (g - t * ⟪G i, P x j⟫) < X + v := by
      have exv : X + v = 1 / q i k := by rw [hX, hv]; field_simp; ring
      rw [← en, exv, hu, hX, lt_div_iff₀ qik]
      have e : (q i i / q i k + q i j / q i k * ⟪G i, P x j⟫ + ⟪G i, P x k⟫) * q i k
          = q i i + q i j * ⟪G i, P x j⟫ + q i k * ⟪G i, P x k⟫ := by field_simp
      rw [e]; exact op
    have D := diagonal_below u0 v0 v1 g0 o0 ρ z ij above
    have m := mul_nonneg (mul_nonneg u0.le g0) o0.le
    have h : 0 < q i k * (X + v - u) := mul_pos qik (by linarith only [D, m])
    have e : q i k * (X + v - u) = 1 - q i i := by rw [hX, hv, hu]; field_simp; ring
    have D' : u * (g * o) < X + v - u := by linear_combination D
    have eg : g * o = (1 - q k i) / q k i := by rw [hg, ho]; field_simp
    rw [eg, hu] at D'
    have h' := mul_lt_mul_of_pos_left D' qik
    rw [← hu, e, hu] at h'
    have e' : q i k * (q i i / q i k * ((1 - q k i) / q k i)) = q i i * (1 - q k i) / q k i := by field_simp
    rw [e', div_lt_iff₀ qki] at h'
    linarith only [h']
  have dk : 0 < q k i - q i i := sub_pos.2 diag
  obtain ⟨z, hz⟩ : ∃ z, z = (q i j - q k j) / (q k i - q i i) := ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = (q i k - q k k) / (q k i - q i i) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (1 + u - v) * (1 - c i - c j) := ⟨_, rfl⟩
  obtain ⟨r₁, hr1⟩ : ∃ r, r = max (c i / (1 - c i)) ((c i - c k * p) / (1 - c i - c k)) := ⟨_, rfl⟩
  obtain ⟨r₂, hr2⟩ : ∃ r, r = max (c k / (1 - c k)) ((c k - c i * Q) / (1 - c i - c k)) := ⟨_, rfl⟩
  obtain ⟨le, neg⟩ := box c cv u v z χ p Q C r₁ r₂ hu hv hz hχ hp hQ hC hr1 hr2
  have r10 : 0 < r₁ := hr1 ▸ lt_of_lt_of_le (div_pos ci ci1) (le_max_left _ _)
  have r20 : 0 < r₂ := hr2 ▸ lt_of_lt_of_le (div_pos ck ck1) (le_max_left _ _)
  have adm1 : r₁ * (1 - c i) ≤ c i ∨ r₁ * (1 - c i - c k) ≤ c i - c k * p := by
    rcases max_choice (c i / (1 - c i)) ((c i - c k * p) / (1 - c i - c k)) with h | h <;> rw [hr1, h]
    exacts [.inl (div_mul_cancel₀ _ ci1.ne').le, .inr (div_mul_cancel₀ _ αγ.ne').le]
  have adm2 : r₂ * (1 - c k) ≤ c k ∨ r₂ * (1 - c k - c i) ≤ c k - c i * Q := by
    rcases max_choice (c k / (1 - c k)) ((c k - c i * Q) / (1 - c i - c k)) with h | h <;> rw [hr2, h]
    exacts [.inl (div_mul_cancel₀ _ ck1.ne').le, .inr (by rw [show 1 - c k - c i = 1 - c i - c k by ring, div_mul_cancel₀ _ αγ.ne'])]
  have cut : ∀ {a b d : Fin 3} (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d) (Γ A : ℝ), 0 ≤ ⟪G b, P x a⟫ → q a a + q a b - 1 ≤ Γ * q a d →
      A * (1 - c a) ≤ c a ∨ A * (1 - c a - c d) ≤ c a - c d * Γ → c b ≤ 1 →
      -⟪P x b, P x d⟫ + A * (-⟪P x a, P x d⟫ + Γ * -⟪P x a, P x b⟫) ≤ Γ * ⟪P x b, P x b⟫ := by
    intro a b d hab hbd had Γ A sign le' adm b1
    exact (twoCutsFromAnAltitudeForCoordinatesBelowOne x q S.faces S.coord S.below hN a b d hab hbd had (P x) (fun _ => rfl)
      c cv (G a) (G b) (S.normal a) (S.normal b) Γ (.inl ⟨sign, le'⟩) A ((1 - c b) / c b)
      adm (div_nonneg (sub_nonneg.2 b1) (cpos b).le) (.inl (div_mul_cancel₀ _ (cpos b).ne').ge)).1
  have R1 := cut hij hjk hik p r₁ ji (by rw [hp, div_mul_cancel₀ _ qik.ne']) adm1 cj1
  have R2 := cut hjk.symm hij.symm hik.symm Q r₂ jk (by rw [hQ, div_mul_cancel₀ _ qki.ne']) adm2 cj1
  -- the views through piercing points
  have vI := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN i j k hij hjk hik _ rfl
  have vJ := viewThroughTwoPiercingPointsForCoordinatesBelowOne x q (fun a => ∑ b, q a b - 1) c (nine_of_ten S.faces) S.coord
    (fun _ => rfl) cv S.below hN j i k hij.symm hik hjk _ rfl
  change ⟪P x i, c i • P x i + c j • P x j + (1 - c i - c j) • P x k⟫ ≤ ⟪P x k, c i • P x i + c j • P x j + (1 - c i - c j) • P x k⟫ at vI
  change ⟪P x j, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ ≤ ⟪P x k, c j • P x j + c i • P x i + (1 - c j - c i) • P x k⟫ at vJ
  have eV : TwoShears.Q x i - P x j = q i k • (u • P x i - v • P x j + P x k) := by
    have a : q i k * u = q i i := by rw [hu, mul_div_cancel₀ _ qik.ne']
    have b : q i k * v = 1 - q i j := by rw [hv, mul_div_cancel₀ _ qik.ne']
    rw [Q_expand S i hij hjk hik, smul_add, smul_sub, smul_smul, smul_smul, a, b]
    module
  have eW : TwoShears.Q x k - TwoShears.Q x i = (q k i - q i i) • (P x i - z • P x j - χ • P x k) := by
    have a : (q k i - q i i) * z = q i j - q k j := by rw [hz, mul_div_cancel₀ _ dk.ne']
    have b : (q k i - q i i) * χ = q i k - q k k := by rw [hχ, mul_div_cancel₀ _ dk.ne']
    rw [Q_expand S k hij hjk hik, Q_expand S i hij hjk hik, smul_sub, smul_sub, smul_smul, smul_smul, a, b]
    module
  have V0 : 0 ≤ ⟪u • P x i - v • P x j + P x k, P x i - z • P x j - χ • P x k⟫ := by
    rw [eW, eV, real_inner_smul_left, real_inner_smul_right] at V
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right V qik) dk
  -- in the numbers of the tip, divided by `⟪J, J⟫`
  have a0 := S.acute hN i j hij
  have b0 := S.acute hN i k hik
  have d0 := S.acute hN j k hjk
  have JJ0 : 0 < ⟪P x j, P x j⟫ := real_inner_self_pos.2 (S.edge_ne j)
  obtain ⟨n, hn⟩ : ∃ s, s = ⟪P x j, P x j⟫ := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ JJ0
  obtain ⟨U, hU⟩ : ∃ s, s = ⟪P x i, P x i⟫ / n := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ s, s = ⟪P x k, P x k⟫ / n := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ s, s = -⟪P x i, P x j⟫ / n := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ s, s = -⟪P x i, P x k⟫ / n := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ s, s = -⟪P x j, P x k⟫ / n := ⟨_, rfl⟩
  have ii' : ⟪P x i, P x i⟫ = U * n := by rw [hU, div_mul_cancel₀ _ n0.ne']
  have kk' : ⟪P x k, P x k⟫ = W * n := by rw [hW, div_mul_cancel₀ _ n0.ne']
  have ij' : ⟪P x i, P x j⟫ = -(a * n) := by rw [ha, div_mul_cancel₀ _ n0.ne', neg_neg]
  have ik' : ⟪P x i, P x k⟫ = -(b * n) := by rw [hb, div_mul_cancel₀ _ n0.ne', neg_neg]
  have jk' : ⟪P x j, P x k⟫ = -(d * n) := by rw [hd, div_mul_cancel₀ _ n0.ne', neg_neg]
  have a1 : 0 ≤ a := ha ▸ div_nonneg (neg_nonneg.2 a0) n0.le
  have b1 : 0 ≤ b := hb ▸ div_nonneg (neg_nonneg.2 b0) n0.le
  have d1 : 0 ≤ d := hd ▸ div_nonneg (neg_nonneg.2 d0) n0.le
  have ji' : ⟪P x j, P x i⟫ = -(a * n) := by rw [real_inner_comm, ij']
  have ki' : ⟪P x k, P x i⟫ = -(b * n) := by rw [real_inner_comm, ik']
  have kj' : ⟪P x k, P x j⟫ = -(d * n) := by rw [real_inner_comm, jk']
  simp only [inner_add_right, inner_add_left, inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    ij', ik', jk', ji', ki', kj', ← hn, ii', kk'] at vI vJ V0 R1 R2
  have viewI : 0 ≤ -c i * (b + U) + c j * (a - d) + (1 - c i - c j) * (W + b) :=
    nonneg_of_mul_nonneg_left (b := n) (by linear_combination vI) n0
  have viewJ : 0 ≤ c i * (a - b) - c j * (1 + d) + (1 - c i - c j) * (W + d) :=
    nonneg_of_mul_nonneg_left (b := n) (by linear_combination vJ) n0
  have row1 : d + r₁ * (b + p * a) ≤ p := le_of_mul_le_mul_right (by linear_combination R1) n0
  have row2 : a + r₂ * (b + Q * d) ≤ Q := le_of_mul_le_mul_right (by linear_combination R2) n0
  have view : 0 ≤ (u * U + v * a - b) + z * (u * a + v + d) - χ * (W - u * b + v * d) :=
    nonneg_of_mul_nonneg_left (b := n) (by linear_combination V0) n0
  exact box_contradiction αβ eα hC le p0 Q0 r10 r20 a1 b1 d1 (by linarith only [v1, u0]) viewI viewJ row1 row2 view neg

theorem _root_.MinimalityExtra.locallyRupertForTwoViewsOnTheSameSideAndAShapeInequality :
    LocallyRupertForTwoViewsOnTheSameSideAndAShapeInequality := by
  intro x q hF hq below i j k hij hjk hik F H M hF' hH hM ij jk ki kj V W shape
  by_contra hN
  obtain ⟨G, S, le, geH, geM⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact two_views_same_side S hN hij hjk hik (le _ ij) (geH _ jk) (geM _ ki) (geM _ kj)
    (by rw [Q_sub_P, Q_sub_P]; exact V) (by rw [Q_sub_P]; unfold TwoShears.Q; rw [sub_sub_sub_cancel_right]; exact W) shape

theorem _root_.MinimalityExtra.locallyRupertForAViewAtTheOtherCornerAndABoxInequality :
    LocallyRupertForAViewAtTheOtherCornerAndABoxInequality := by
  intro x q hF hq below i j k hij hjk hik F H hF' hH ij ji jk V box
  by_contra hN
  obtain ⟨M, hM⟩ := hF (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] k) (by fin_cases k <;> decide)
  obtain ⟨G, S, le, geH, -⟩ := signs hF hq below hij hjk hik hF' hH hM
  exact other_corner S hN hij hjk hik (le _ ij) (geH _ ji) (geH _ jk)
    (by rw [Q_sub_P]; unfold TwoShears.Q; rw [sub_sub_sub_cancel_right]; exact V) box

/-! ## The examples -/

/-- The solid of the example for two views on the same side. -/
noncomputable def twoViewsExample : Fin 7 → ℝ³ := ![!₂[4, 1, -3], !₂[0, 1, -1], !₂[0, -1, 2], !₂[2/5, 3/20, 9/20], !₂[14/5, 1/4, -4/5], !₂[18/5, 7/5, -14/5], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def twoViewsExampleq : Fin 3 → Fin 3 → ℝ := ![![2/20, 17/20, 16/20], ![14/20, 8/20, 17/20], ![18/20, 18/20, 8/20]]

theorem twoViewsExample_face126 : IsOuterNormal twoViewsExample {1, 2, 6} !₂[-1, 0, 0] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three]

theorem twoViewsExample_face026 : IsOuterNormal twoViewsExample {0, 2, 6} !₂[-1, -8, -4] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face016 : IsOuterNormal twoViewsExample {0, 1, 6} !₂[-1, -2, -2] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face123 : IsOuterNormal twoViewsExample {1, 2, 3} !₂[-7, 24, 16] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face024 : IsOuterNormal twoViewsExample {0, 2, 4} !₂[13, -56, -12] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face015 : IsOuterNormal twoViewsExample {0, 1, 5} !₂[-1, 0, -2] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face045 : IsOuterNormal twoViewsExample {0, 4, 5} !₂[103, 64, 78] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face135 : IsOuterNormal twoViewsExample {1, 3, 5} !₂[95, 594, 322] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face234 : IsOuterNormal twoViewsExample {2, 3, 4} !₂[513, 1288, 1088] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_face345 : IsOuterNormal twoViewsExample {3, 4, 5} !₂[495, 1520, 1072] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal twoViewsExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, twoViewsExample_face126⟩
  · exact ⟨_, twoViewsExample_face026⟩
  · exact ⟨_, twoViewsExample_face016⟩
  · exact ⟨_, twoViewsExample_face123⟩
  · exact ⟨_, twoViewsExample_face024⟩
  · exact ⟨_, twoViewsExample_face015⟩
  · exact ⟨_, twoViewsExample_face045⟩
  · exact ⟨_, twoViewsExample_face135⟩
  · exact ⟨_, twoViewsExample_face234⟩
  · exact ⟨_, twoViewsExample_face345⟩

theorem twoViewsExample_coordinates (i : Fin 3) : ![twoViewsExample 3, twoViewsExample 4, twoViewsExample 5] i - twoViewsExample 6 = ∑ j, twoViewsExampleq i j • (![twoViewsExample 0, twoViewsExample 1, twoViewsExample 2] j - twoViewsExample 6) := by
  ext m
  fin_cases i <;> fin_cases m <;> simp [twoViewsExample, twoViewsExampleq, Fin.sum_univ_three] <;> norm_num

theorem twoViewsExample_entries (i l : Fin 3) (_h : i ≠ l) : twoViewsExampleq i l < 1 := by
  fin_cases i <;> fin_cases l <;> simp [twoViewsExampleq] <;> norm_num

theorem twoViewsExample_shape : ShapeInequalityForTwoViewsOnTheSameSide twoViewsExampleq 0 1 2 := by
  intro c cv s T hs hT
  rw [cv, cv, hs, hT]
  simp [twoViewsExampleq, Fin.sum_univ_three]
  norm_num

/-- All hypotheses of `LocallyRupertForTwoViewsOnTheSameSideAndAShapeInequality` hold for this solid. -/
theorem twoViewsExample_rupert : IsLocallyRupert (Finset.univ.image twoViewsExample) := by
  refine MinimalityExtra.locallyRupertForTwoViewsOnTheSameSideAndAShapeInequality twoViewsExample twoViewsExampleq twoViewsExample_faces twoViewsExample_coordinates
    twoViewsExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ _ twoViewsExample_face045 twoViewsExample_face135 twoViewsExample_face234 ?_ ?_ ?_ ?_ ?_ ?_ twoViewsExample_shape
  all_goals simp [twoViewsExample, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

/-- The solid of the example for the view at the other corner. -/
noncomputable def boxExample : Fin 7 → ℝ³ := ![!₂[1, -1, -3], !₂[-3, 4, 3], !₂[0, 1, -1], !₂[-43/20, 39/10, 7/10], !₂[1/4, 7/10, -39/20], !₂[-27/20, 12/5, -3/4], !₂[0, 0, 0]]

/-- Its coordinates `q`. -/
noncomputable def boxExampleq : Fin 3 → Fin 3 → ℝ := ![![5/20, 16/20, 19/20], ![8/20, 1/20, 18/20], ![18/20, 15/20, 6/20]]

theorem boxExample_face126 : IsOuterNormal boxExample {1, 2, 6} !₂[7, 3, 3] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face026 : IsOuterNormal boxExample {0, 2, 6} !₂[4, 1, 1] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face016 : IsOuterNormal boxExample {0, 1, 6} !₂[-9, -6, -1] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face123 : IsOuterNormal boxExample {1, 2, 3} !₂[26, 14, 9] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face024 : IsOuterNormal boxExample {0, 2, 4} !₂[26, 9, 4] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face015 : IsOuterNormal boxExample {0, 1, 5} !₂[-183, -102, -37] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face045 : IsOuterNormal boxExample {0, 4, 5} !₂[-51, 156, -289] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face135 : IsOuterNormal boxExample {1, 3, 5} !₂[-1322, -243, -478] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face234 : IsOuterNormal boxExample {2, 3, 4} !₂[898, 647, 32] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_face345 : IsOuterNormal boxExample {3, 4, 5} !₂[133, 272, -208] := by
  intro i hi j
  fin_cases hi <;> fin_cases j <;> simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

theorem boxExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal boxExample t m := by
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, boxExample_face126⟩
  · exact ⟨_, boxExample_face026⟩
  · exact ⟨_, boxExample_face016⟩
  · exact ⟨_, boxExample_face123⟩
  · exact ⟨_, boxExample_face024⟩
  · exact ⟨_, boxExample_face015⟩
  · exact ⟨_, boxExample_face045⟩
  · exact ⟨_, boxExample_face135⟩
  · exact ⟨_, boxExample_face234⟩
  · exact ⟨_, boxExample_face345⟩

theorem boxExample_coordinates (i : Fin 3) : ![boxExample 3, boxExample 4, boxExample 5] i - boxExample 6 = ∑ j, boxExampleq i j • (![boxExample 0, boxExample 1, boxExample 2] j - boxExample 6) := by
  ext m
  fin_cases i <;> fin_cases m <;> simp [boxExample, boxExampleq, Fin.sum_univ_three] <;> norm_num

theorem boxExample_entries (i l : Fin 3) (_h : i ≠ l) : boxExampleq i l < 1 := by
  fin_cases i <;> fin_cases l <;> simp [boxExampleq] <;> norm_num

theorem boxExample_box : BoxInequalityAtTheOtherCorner boxExampleq 0 1 2 := by
  intro c cv u v z χ P Q C r₁ r₂ hu hv hz hχ hP hQ hC hr1 hr2
  subst hr1 hr2 hC
  simp only [cv]
  subst hu hv hz hχ hP hQ
  simp [boxExampleq, Fin.sum_univ_three]
  norm_num [max_def, min_def]

/-- All hypotheses of `LocallyRupertForAViewAtTheOtherCornerAndABoxInequality` hold for this solid. -/
theorem boxExample_rupert : IsLocallyRupert (Finset.univ.image boxExample) := by
  refine MinimalityExtra.locallyRupertForAViewAtTheOtherCornerAndABoxInequality boxExample boxExampleq boxExample_faces boxExample_coordinates
    boxExample_entries 0 1 2 (by decide) (by decide) (by decide) _ _ boxExample_face045 boxExample_face135 ?_ ?_ ?_ ?_ boxExample_box
  all_goals simp [boxExample, PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end OneWrongSignTwoProducts

end MinimalityExtra
