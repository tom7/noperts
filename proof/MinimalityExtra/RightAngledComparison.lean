module

public import MinimalityExtra.TipLengths

/-!
# The solid with a right-angled tip over the same base

- `baseOfSolidThatIsNotLocallyRupertIsAcute`: `strict` is the bound from the altitude, and `acute_aux` combines it with the view through two piercing points.
- `rightAngledTipForSolidThatIsNotLocallyRupertExists`: `exists_right` is the construction from the orthocenter.
- `boundsForAnArbitraryTipFromTheRightAngledTip`: `Tip` has the inequalities in the coordinates of the right-angled tip, and `diagonal_pos` is the sign of `q i i`.
- `solidWithTheRightAngledTipHasTheSameFaces`: `inside` is the argument with the distances from the plane of a face.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.RightAngledComparison

open TipPiercing

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-! ## The inequalities at the tip, for all orders -/

/-- The altitude bounds the product of two edges. -/
theorem strict (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) :
    -⟪x 0 - x 6, x 2 - x 6⟫ * (q 0 1 + q 0 2 - 1) < q 0 0 * ⟪x 0 - x 6, x 0 - x 6⟫ := by
  obtain ⟨h1, h2, h3⟩ := H.tips P hN
  obtain ⟨k, hD⟩ := H.row P hN
  have c := H.coordinates P hN
  have s := H.lt_one' P
  have p2 := H.pos.1.2.2
  have L0 : 0 ≤ ⟪x 0 - x 6, x 0 - x 6⟫ := real_inner_self_nonneg
  have L1 : 0 ≤ ⟪x 1 - x 6, x 1 - x 6⟫ := real_inner_self_nonneg
  generalize ⟪x 0 - x 6, x 0 - x 6⟫ = L₀ at *
  generalize ⟪x 1 - x 6, x 1 - x 6⟫ = L₁ at *
  generalize ⟪x 0 - x 6, x 1 - x 6⟫ = G₀₁ at *
  generalize ⟪x 0 - x 6, x 2 - x 6⟫ = G₀₂ at *
  generalize ⟪x 1 - x 6, x 2 - x 6⟫ = G₁₂ at *
  have L0' : 0 < L₀ := L0.lt_of_ne fun h => by rw [← h] at hD; linarith [sq_nonneg G₀₁]
  have L1' : 0 < L₁ - G₀₁ := by
    have : 0 < L₁ := L1.lt_of_ne fun h => by rw [← h] at hD; linarith [sq_nonneg G₀₁]
    linarith
  have a1 : 0 ≤ q 0 2 * ((L₀ - G₀₁) * -G₁₂) := mul_nonneg p2.le (mul_nonneg (by linarith) (by linarith))
  have a2 : (q 0 0 + q 0 1 - 1) * (L₀ * L₁ - G₀₁ ^ 2) ≤ (q 0 0 + q 0 1 - 1) * (L₀ * (L₁ - G₀₁)) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_nonneg L0 (neg_nonneg.2 h1), sq_nonneg G₀₁]) (by linarith)
  have a3 : q 0 2 * -G₀₂ ≤ (q 0 0 + q 0 1 - 1) * L₀ := le_of_mul_le_mul_right (by linarith) L1'
  linarith [mul_nonneg (neg_nonneg.2 h2) (sub_nonneg.2 s.le), mul_pos (sub_pos.2 s) L0']

/-- All inequalities at the tip that we use, in one order of the indices. -/
def One (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (0 < q 0 0 + q 0 1 + q 0 2 - 1 ∧ 0 < q 0 0 ∧ q 0 2 < 1) ∧ ⟪x 0 - x 6, x 1 - x 6⟫ ≤ 0 ∧ -⟪x 0 - x 6, x 2 - x 6⟫ * (q 0 1 + q 0 2 - 1) < q 0 0 * ⟪x 0 - x 6, x 0 - x 6⟫ ∧
    (q 2 2 / (q 2 0 + q 2 1 + q 2 2 - 1) < q 0 2 / (q 0 0 + q 0 1 + q 0 2 - 1) ∧ 1 - q 0 0 / (q 0 0 + q 0 1 + q 0 2 - 1) < q 0 2 / (q 0 0 + q 0 1 + q 0 2 - 1)) ∧
    ∀ (s r : ℝ) (u : ℝ³), u = s • (x 0 - x 6) + r • (x 1 - x 6) → ⟪u, x 0 - x 1⟫ = 0 → 0 < ⟪u, x 0 - x 6⟫ → 0 ≤ ⟪u, x 3 - x 0⟫

theorem one (H : Solid x q t f g) (P : Pos x g) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) : One x q := by
  obtain ⟨R0, -, -, c, d, -⟩ := H.bounds P hN
  exact ⟨⟨R0, H.pos.1.1, H.lt_one P⟩, (H.tips P hN).1, strict H P hN, ⟨c, d⟩, fun _ _ _ hu h h0 => H.altitude P hN hu h h0⟩

/-- The nine faces, the positive products, and that the solid is not locally Rupert. -/
structure Nopert (x : Fin 7 → ℝ³) : Prop where
  faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m
  positive : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, IsOuterNormal x t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, x i - x 6⟫
  not : ¬ IsLocallyRupert (Finset.univ.image x)

/-- The inequalities at the tip, for `p l = x l - x 6` and an order `i`, `j`, `k` of the indices. -/
structure Ineq (x : Fin 7 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → ℝ³) (i j k : Fin 3) : Prop where
  D0 : 0 < q i i + q i j + q i k - 1
  q0 : 0 < q i i
  q1 : q i k < 1
  tip : ⟪p i, p j⟫ ≤ 0
  strict : -⟪p i, p k⟫ * (q i j + q i k - 1) < q i i * ⟪p i, p i⟫
  c : q k k / (q k i + q k j + q k k - 1) < q i k / (q i i + q i j + q i k - 1)
  d : 1 - q i i / (q i i + q i j + q i k - 1) < q i k / (q i i + q i j + q i k - 1)
  alt : ∀ (s r : ℝ) (u : ℝ³), u = s • p i + r • p j → ⟪u, p i - p j⟫ = 0 → 0 < ⟪u, p i⟫ → 0 ≤ ⟪u, (![x 3, x 4, x 5] i - x 6) - p i⟫

theorem Nopert.ineq (N : Nopert x) (hq : Coordinates x q) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Ineq x q (fun l => ![x 0, x 1, x 2] l - x 6) i j k := by
  obtain ⟨t, f, g, H⟩ := exists_solid N.faces hq
  obtain ⟨⟨a, b, c⟩, d, e, ⟨h, l⟩, m⟩ := six (C := One) one H (H.positive N.positive) N.not i j k hij hjk hik
  refine ⟨a, b, c, d, e, h, l, fun s r u hu h1 h2 => ?_⟩
  have := m s r u hu ((congrArg (fun w => ⟪u, w⟫) (sub_sub_sub_cancel_right _ _ (x 6)).symm).trans h1) h2
  rwa [sub_sub_sub_cancel_right]

theorem Nopert.view (N : Nopert x) (hq : Coordinates x q) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) {D : Fin 3 → ℝ} (hD : ∀ i, D i = ∑ l, q i l - 1) :
    ⟪p i, (q i i / D i) • p i + (q j j / D j) • p j + (1 - q i i / D i - q j j / D j) • p k⟫ ≤ ⟪p k, (q i i / D i) • p i + (q j j / D j) • p j + (1 - q i i / D i - q j j / D j) • p k⟫ := by
  subst hp
  exact viewThroughTwoPiercingPointsOfSolidThatIsNotLocallyRupert x q D _ N.faces hq hD (fun _ => rfl) N.positive N.not i j k hij hjk hik _ rfl

theorem Nopert.sum_le (N : Nopert x) (hq : Coordinates x q) {D : Fin 3 → ℝ} (hD : ∀ i, D i = ∑ l, q i l - 1) : ∑ i, q i i / D i ≤ 1 := by
  obtain ⟨t, f, g, H⟩ := exists_solid N.faces hq
  simpa only [Fin.sum_univ_three, hD] using H.sum_le N.not

theorem Nopert.coordinates (N : Nopert x) : ∃ q, Coordinates x q :=
  exists_coordinates fun s hs => N.faces s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)

/-! ## The base is acute -/

/-- The computation: `G` are the products of the edges, `A = -G j k`. -/
theorem acute_aux {ci cj ck Lj Li Gij Gik Gjk : ℝ} (hi : 0 < ci) (hj : 0 < cj) (hk : 0 < ck) (hs : ci + cj + ck ≤ 1) (h1 : Gij ≤ 0) (h2 : Gik ≤ 0) (h : -Gjk * (1 - cj) < cj * Lj)
    (v : cj * Lj + ck * Gjk + (1 - cj - ck) * Gij ≤ cj * Gij + ck * Gik + (1 - cj - ck) * Li) : -Gjk < Li - Gij := by
  refine lt_of_mul_lt_mul_left (a := 1 - cj - ck) ?_ (by linarith)
  linarith [mul_nonneg hj.le (neg_nonneg.2 h1), mul_nonneg hk.le (neg_nonneg.2 h2)]

theorem Nopert.acute (N : Nopert x) {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    -⟪p j, p k⟫ < ⟪p i, p i⟫ - ⟪p i, p j⟫ ∧ ⟪p i, p k⟫ ≤ 0 := by
  obtain ⟨q, hq⟩ := N.coordinates
  obtain ⟨D, hD⟩ : ∃ D : Fin 3 → ℝ, ∀ i, D i = ∑ l, q i l - 1 := ⟨_, fun _ => rfl⟩
  have v := N.view hq hjk hik.symm hij.symm hp hD
  have s := N.sum_le hq hD
  have I1 := N.ineq hq hij hjk hik
  have I2 := N.ineq hq hij.symm hik hjk
  have I3 := N.ineq hq hik.symm hij hjk.symm
  rw [← hp] at I1 I2 I3
  have e1 : D i = q i i + q i j + q i k - 1 := by rw [hD, RightAngledTipBounds.sum_three _ hij hjk hik]
  have e2 : D j = q j j + q j i + q j k - 1 := by rw [hD, RightAngledTipBounds.sum_three _ hij.symm hik hjk]
  have e3 : D k = q k k + q k i + q k j - 1 := by rw [hD, RightAngledTipBounds.sum_three _ hik.symm hij hjk.symm]
  rw [RightAngledTipBounds.sum_three _ hij hjk hik] at s
  have d1 : 0 < D i := e1 ▸ I1.D0
  have d2 : 0 < D j := e2 ▸ I2.D0
  have d3 : 0 < D k := e3 ▸ I3.D0
  have t3 : ⟪p i, p k⟫ ≤ 0 := by rw [real_inner_comm]; exact I3.tip
  refine ⟨acute_aux (div_pos I1.q0 d1) (div_pos I2.q0 d2) (div_pos I3.q0 d3) s I1.tip t3 (Lj := ⟪p j, p j⟫) ?_ ?_, t3⟩
  · have l := I2.strict
    have e : 1 - q j j / D j = (q j i + q j k - 1) / D j := by rw [eq_div_iff d2.ne', sub_mul, div_mul_cancel₀ _ d2.ne', e2]; ring
    rw [e, ← mul_div_assoc, div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right l d2
  · rw [comb, comb, real_inner_comm (p i) (p j)] at v
    exact v

theorem _root_.MinimalityExtra.baseOfSolidThatIsNotLocallyRupertIsAcute : BaseOfSolidThatIsNotLocallyRupertIsAcute := by
  intro x h hp hN i j k hij hjk hik
  have N : Nopert x := ⟨h, hp, hN⟩
  obtain ⟨p, e⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  obtain ⟨a, b⟩ := N.acute e hij hjk hik
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [e]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [e]; exact (sub_sub_sub_cancel_right _ _ _).symm
  simp only [e', e2, inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j)]
  exact ⟨by linarith, by linarith⟩

/-! ## The right-angled tip -/

/-- The point over the orthocenter, for the sides `e` and `f` of the triangle and a normal `n` of its plane. -/
theorem exists_right {e f n : ℝ³} {W₀ W₁ W₂ : ℝ} (h0 : 0 < W₀) (h1 : 0 < W₁) (h2 : 0 < W₂) (hef : ⟪e, f⟫ = W₀) (hee : ⟪e, e⟫ = W₀ + W₁) (hff : ⟪f, f⟫ = W₀ + W₂) (hn : n ≠ 0) (he : ⟪n, e⟫ = 0) (hf : ⟪n, f⟫ = 0) :
    ∃ v : ℝ³, ⟪v, v - e⟫ = 0 ∧ ⟪v, v - f⟫ = 0 ∧ ⟪v - e, v - f⟫ = 0 ∧ 0 < ⟪n, v⟫ := by
  have hS : 0 < W₀ * W₁ + W₁ * W₂ + W₂ * W₀ := by positivity
  have n0 : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  obtain ⟨κ, κ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ^ 2 * ⟪n, n⟫ = W₀ * W₁ * W₂ / (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) := by
    refine ⟨√(W₀ * W₁ * W₂ / (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) / ⟪n, n⟫), Real.sqrt_pos.2 (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ n0.ne']
  obtain ⟨a, ha⟩ : ∃ a, a = W₀ * W₂ / (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = W₀ * W₁ / (W₀ * W₁ + W₁ * W₂ + W₂ * W₀) := ⟨_, rfl⟩
  have k1 : a * (W₀ + W₁) + b * W₀ = W₀ := by rw [ha, hb]; field_simp; ring
  have k2 : a * W₀ + b * (W₀ + W₂) = W₀ := by rw [ha, hb]; field_simp; ring
  have k3 : (a + b) * W₀ + κ ^ 2 * ⟪n, n⟫ = W₀ := by rw [ha, hb, hκ]; field_simp; ring
  have hfe : ⟪f, e⟫ = W₀ := by rw [real_inner_comm, hef]
  have he' : ⟪e, n⟫ = 0 := by rw [real_inner_comm, he]
  have hf' : ⟪f, n⟫ = 0 := by rw [real_inner_comm, hf]
  refine ⟨a • e + b • f + κ • n, ?_, ?_, ?_, ?_⟩
  all_goals simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hef, hfe, hee, hff, he, hf, he', hf']
  · linear_combination (a - 1) * k1 + b * k2 + k3
  · linear_combination a * k1 + (b - 1) * k2 + k3
  · linear_combination (a - 1) * k1 + (b - 1) * k2 + k3
  · linarith [mul_pos κ0 n0]

/-- Every vector is a combination of the three edges at the tip. -/
theorem expand_edges {p : Fin 3 → ℝ³} (hD : det3 (p 0) (p 1) (p 2) ≠ 0) (v : ℝ³) : ∃ c : Fin 3 → ℝ, v = c 0 • p 0 + c 1 • p 1 + c 2 • p 2 := by
  refine ⟨![(det3 (p 0) (p 1) (p 2))⁻¹ * det3 v (p 1) (p 2), (det3 (p 0) (p 1) (p 2))⁻¹ * det3 (p 0) v (p 2), (det3 (p 0) (p 1) (p 2))⁻¹ * det3 (p 0) (p 1) v], ?_⟩
  change v = (_ * _) • p 0 + (_ * _) • p 1 + (_ * _) • p 2
  rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← cramer, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- The coordinates of `x 3`, `x 4`, `x 5` for the new tip. -/
theorem new_coordinates {b : Fin 3 → ℝ³} {v a : ℝ³} {t Q : Fin 3 → ℝ} (hv : v = t 0 • b 0 + t 1 • b 1 + t 2 • b 2) (ha : a - v = Q 0 • (b 0 - v) + Q 1 • (b 1 - v) + Q 2 • (b 2 - v)) :
    a = (Q 0 - (Q 0 + Q 1 + Q 2 - 1) * t 0) • b 0 + (Q 1 - (Q 0 + Q 1 + Q 2 - 1) * t 1) • b 1 + (Q 2 - (Q 0 + Q 1 + Q 2 - 1) * t 2) • b 2 := by
  linear_combination (norm := module) ha - (Q 0 + Q 1 + Q 2 - 1) • hv

/-- The coordinates for the old tip. -/
theorem old_coordinates {b : Fin 3 → ℝ³} {v a : ℝ³} {t q : Fin 3 → ℝ} {D : ℝ} (hv : v = t 0 • b 0 + t 1 • b 1 + t 2 • b 2) (ha : a = q 0 • b 0 + q 1 • b 1 + q 2 • b 2) (hD : D * (1 - (t 0 + t 1 + t 2)) = q 0 + q 1 + q 2 - 1) :
    a - v = (q 0 + D * t 0) • (b 0 - v) + (q 1 + D * t 1) • (b 1 - v) + (q 2 + D * t 2) • (b 2 - v) := by
  linear_combination (norm := module) ha + D • hv - hD • v

theorem Nopert.exists_tip (N : Nopert x) : ∃ (O : ℝ³) (t : Fin 3 → ℝ), (∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) ∧ x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O) ∧ ∑ l, t l < 1 := by
  obtain ⟨q, hq⟩ := N.coordinates
  obtain ⟨τ, f, g, H⟩ := exists_solid N.faces hq
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6⟩ := H.tip
  have A := baseOfSolidThatIsNotLocallyRupertIsAcute x N.faces N.positive N.not
  have w0 := (A 0 1 2 (by decide) (by decide) (by decide)).2
  have w1 := (A 1 0 2 (by decide) (by decide) (by decide)).2
  have w2 := (A 2 0 1 (by decide) (by decide) (by decide)).2
  change 0 < ⟪x 1 - x 0, x 2 - x 0⟫ at w0
  change 0 < ⟪x 0 - x 1, x 2 - x 1⟫ at w1
  change 0 < ⟪x 0 - x 2, x 1 - x 2⟫ at w2
  obtain ⟨n, hn⟩ : ∃ n, n = τ 0 + τ 1 + τ 2 := ⟨_, rfl⟩
  have n0 : ⟪n, x 0 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt0, a3, a5]; norm_num
  have n1 : ⟪n, x 1 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt1, a1, a6]; norm_num
  have n2 : ⟪n, x 2 - x 6⟫ = -1 := by rw [hn, inner_add_left, inner_add_left, H.nt2, a2, a4]; norm_num
  have ne : n ≠ 0 := by rintro rfl; simp at n0
  obtain ⟨v, v1, v2, v3, v0⟩ := exists_right (e := x 1 - x 0) (f := x 2 - x 0) (n := n) w0 w1 w2 rfl
    (by simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1)]; ring)
    (by simp only [inner_sub_left, inner_sub_right, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2), real_inner_comm (x 1) (x 2)]; ring) ne
    (by rw [← sub_sub_sub_cancel_right (x 1) (x 0) (x 6), inner_sub_right, n0, n1, sub_self]) (by rw [← sub_sub_sub_cancel_right (x 2) (x 0) (x 6), inner_sub_right, n0, n2, sub_self])
  obtain ⟨c, hc⟩ := expand_edges (p := fun l => ![x 0, x 1, x 2] l - x 6) H.det_ne (x 0 + v - x 6)
  change _ = c 0 • (x 0 - x 6) + c 1 • (x 1 - x 6) + c 2 • (x 2 - x 6) at hc
  have s : c 0 + c 1 + c 2 < 1 := by
    have h1 : ⟪n, x 0 + v - x 6⟫ = -1 + ⟪n, v⟫ := by rw [add_sub_right_comm, inner_add_right, n0]
    rw [hc, comb, n0, n1, n2] at h1
    linarith
  have F0 : 0 < 1 - (c 0 + c 1 + c 2) := by linarith
  refine ⟨x 0 + v, fun l => -(c l / (1 - (c 0 + c 1 + c 2))), ?_, ?_, ?_⟩
  · have e0 : x 0 - (x 0 + v) = -v := by abel
    have e1 : x 1 - (x 0 + v) = -(v - (x 1 - x 0)) := by abel
    have e2 : x 2 - (x 0 + v) = -(v - (x 2 - x 0)) := by abel
    have o1 : ⟪x 0 - (x 0 + v), x 1 - (x 0 + v)⟫ = 0 := by rw [e0, e1, inner_neg_neg, v1]
    have o2 : ⟪x 0 - (x 0 + v), x 2 - (x 0 + v)⟫ = 0 := by rw [e0, e2, inner_neg_neg, v2]
    have o3 : ⟪x 1 - (x 0 + v), x 2 - (x 0 + v)⟫ = 0 := by rw [e1, e2, inner_neg_neg, v3]
    have o1' := (real_inner_comm _ _).trans o1
    have o2' := (real_inner_comm _ _).trans o2
    have o3' := (real_inner_comm _ _).trans o3
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  · rw [Fin.sum_univ_three]
    change x 6 - (x 0 + v) = -(c 0 / _) • (x 0 - (x 0 + v)) + -(c 1 / _) • (x 1 - (x 0 + v)) + -(c 2 / _) • (x 2 - (x 0 + v))
    obtain ⟨F, hF⟩ : ∃ F, F = (1 - (c 0 + c 1 + c 2))⁻¹ := ⟨_, rfl⟩
    have hF' : F * (1 - (c 0 + c 1 + c 2)) = 1 := by rw [hF, inv_mul_cancel₀ F0.ne']
    simp only [div_eq_mul_inv, ← hF]
    linear_combination (norm := module) (-F) • hc - hF' • (x 6 - (x 0 + v))
  · rw [Fin.sum_univ_three]
    have : -(c 0 / (1 - (c 0 + c 1 + c 2))) + -(c 1 / (1 - (c 0 + c 1 + c 2))) + -(c 2 / (1 - (c 0 + c 1 + c 2))) = 1 - 1 / (1 - (c 0 + c 1 + c 2)) := by field_simp; ring
    rw [this]
    linarith [one_div_pos.2 F0]

theorem Nopert.exists_new (N : Nopert x) {O : ℝ³} {t : Fin 3 → ℝ} (ht : x 6 - O = ∑ l, t l • (![x 0, x 1, x 2] l - O)) : ∃ q : Fin 3 → Fin 3 → ℝ, ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O) := by
  obtain ⟨Q, hQ⟩ := N.coordinates
  rw [Fin.sum_univ_three] at ht
  refine ⟨fun i l => Q i l - (Q i 0 + Q i 1 + Q i 2 - 1) * t l, fun i => ?_⟩
  have h := hQ i
  rw [Fin.sum_univ_three] at h ⊢
  exact new_coordinates (b := fun l => ![x 0, x 1, x 2] l - O) (v := x 6 - O) ht (by simpa only [sub_sub_sub_cancel_right] using h)

theorem _root_.MinimalityExtra.rightAngledTipForSolidThatIsNotLocallyRupertExists : RightAngledTipForSolidThatIsNotLocallyRupertExists := by
  intro x h hp hN
  have N : Nopert x := ⟨h, hp, hN⟩
  obtain ⟨O, t, h1, h2, h3⟩ := N.exists_tip
  obtain ⟨q, hq⟩ := N.exists_new h2
  exact ⟨O, t, q, h1, h2, h3, hq⟩

/-! ## The inequalities in the new coordinates -/

/-- The edges `b l` from the right-angled tip, the vector `v` from it to the old tip, and the coordinates `q`. The number `F` is the distance of the old tip from the base, over the one of the new tip. -/
structure Tip (x : Fin 7 → ℝ³) (O : ℝ³) (b : Fin 3 → ℝ³) (v : ℝ³) (t : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (R W : Fin 3 → ℝ) (F : ℝ) : Prop where
  nopert : Nopert x
  hb : b = fun l => ![x 0, x 1, x 2] l - O
  hv : v = x 6 - O
  right : ∀ i j, i ≠ j → ⟪b i, b j⟫ = 0
  sq : ∀ l, ⟪b l, b l⟫ = W l
  ht : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → v = t i • b i + t j • b j + t k • b k
  hF : ∀ {i j k}, i ≠ j → j ≠ k → i ≠ k → F = 1 - t i - t j - t k
  F0 : 0 < F
  hq : ∀ m {i j k}, i ≠ j → j ≠ k → i ≠ k → ![x 3, x 4, x 5] m - O = q m i • b i + q m j • b j + q m k • b k
  hR : ∀ m {i j k}, i ≠ j → j ≠ k → i ≠ k → R m = q m i + q m j + q m k - 1

section Tip

variable {O v : ℝ³} {b : Fin 3 → ℝ³} {τ R W : Fin 3 → ℝ} {F : ℝ} {i j k : Fin 3}

/-- The coordinates for the old tip. -/
noncomputable def old (q : Fin 3 → Fin 3 → ℝ) (τ R : Fin 3 → ℝ) (F : ℝ) : Fin 3 → Fin 3 → ℝ := fun i l => q i l + R i / F * τ l

theorem Tip.edges (T : Tip x O b v τ q R W F) : (fun l => ![x 0, x 1, x 2] l - x 6) = fun l => b l - v := by
  rw [T.hb, T.hv]; funext l; exact (sub_sub_sub_cancel_right _ _ _).symm

theorem Tip.coordinates (T : Tip x O b v τ q R W F) : Coordinates x (old q τ R F) := by
  intro i
  have e := congrFun T.edges
  simp only [Fin.sum_univ_three]
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  rw [e0, e1, e2, ← sub_sub_sub_cancel_right _ (x 6) O, ← T.hv]
  refine old_coordinates (D := R i / F) (T.ht (by decide) (by decide) (by decide)) (T.hq i (by decide) (by decide) (by decide)) ?_
  rw [← T.hR i (by decide) (by decide) (by decide), show 1 - (τ 0 + τ 1 + τ 2) = F by rw [T.hF (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)]; ring, div_mul_cancel₀ _ T.F0.ne']

theorem Tip.excess (T : Tip x O b v τ q R W F) (m : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : old q τ R F m i + old q τ R F m j + old q τ R F m k - 1 = R m / F := by
  have h1 := T.hR m hij hjk hik
  have h2 := T.hF hij hjk hik
  have h3 : R m / F * F = R m := div_mul_cancel₀ _ T.F0.ne'
  simp only [old]
  linear_combination -h1 - h3 + R m / F * h2

theorem Tip.excess' (T : Tip x O b v τ q R W F) (m : Fin 3) : R m / F = ∑ l, old q τ R F m l - 1 := by
  rw [Fin.sum_univ_three, T.excess m (by decide) (by decide) (by decide)]

theorem Tip.ineq (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Ineq x (old q τ R F) (fun l => b l - v) i j k := by
  rw [← T.edges]; exact T.nopert.ineq T.coordinates hij hjk hik

theorem others (i : Fin 3) : ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k := by revert i; decide

theorem third {i j : Fin 3} (h : i ≠ j) : ∃ k, j ≠ k ∧ i ≠ k := by revert i j; decide

theorem Tip.R0 (T : Tip x O b v τ q R W F) (m : Fin 3) : 0 < R m := by
  obtain ⟨j, k, h1, h2, h3⟩ := others m
  have h := (T.ineq h1 h2 h3).D0
  rw [T.excess m h1 h2 h3] at h
  exact (div_pos_iff_of_pos_right T.F0).1 h

/-- The quotients for the old and the new tip. -/
theorem Tip.quotient (T : Tip x O b v τ q R W F) (m l : Fin 3) : old q τ R F m l / (R m / F) = F * (q m l / R m) + τ l := by
  have := T.R0 m
  have := T.F0
  simp only [old]; field_simp

/-- The products with an edge. -/
theorem Tip.dot (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hik : i ≠ k) (r s z : ℝ) : ⟪r • b i + s • b j + z • b k, b i⟫ = W i * r := by
  rw [comb', T.sq, T.right j i hij.symm, T.right k i hik.symm]; ring

/-- `v` with an edge, and with itself. -/
theorem Tip.dot_v (T : Tip x O b v τ q R W F) (i : Fin 3) : ⟪v, b i⟫ = W i * τ i := by
  obtain ⟨j, k, h1, h2, h3⟩ := others i
  rw [T.ht h1 h2 h3, T.dot h1 h3]

theorem Tip.dot_vv (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ⟪v, v⟫ = W i * τ i ^ 2 + W j * τ j ^ 2 + W k * τ k ^ 2 := by
  have h : ⟪v, v⟫ = ⟪v, τ i • b i + τ j • b j + τ k • b k⟫ := congrArg (fun w => ⟪v, w⟫) (T.ht hij hjk hik)
  rw [h, comb, T.dot_v, T.dot_v, T.dot_v]; ring

theorem Tip.angle (T : Tip x O b v τ q R W F) (hij : i ≠ j) : ⟪v, v⟫ ≤ W i * τ i + W j * τ j := by
  obtain ⟨k, h1, h2⟩ := third hij
  have h := (T.ineq hij h1 h2).tip
  simp only [inner_sub_left, inner_sub_right] at h
  rw [T.right i j hij, T.dot_v, real_inner_comm, T.dot_v] at h
  linarith

/-- The lengths are positive, since the base is acute. -/
theorem Tip.W0 (T : Tip x O b v τ q R W F) (i : Fin 3) : 0 < W i := by
  obtain ⟨j, k, h1, h2, h3⟩ := others i
  have h := (baseOfSolidThatIsNotLocallyRupertIsAcute x T.nopert.faces T.nopert.positive T.nopert.not i j k h1 h2 h3).2
  have e : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = b l - b m := fun l m => by rw [T.hb]; exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [e, e, inner_sub_left, inner_sub_right, inner_sub_right, T.right j k h2, T.right j i h1.symm, T.right i k h3, T.sq] at h
  linarith

theorem Tip.sum_le (T : Tip x O b v τ q R W F) : ∑ i, q i i / R i ≤ 1 := by
  have h := T.nopert.sum_le T.coordinates T.excess'
  simp only [T.quotient, Fin.sum_univ_three] at h ⊢
  have e := T.hF (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  exact le_of_mul_le_mul_left (by linarith) T.F0

theorem Tip.view (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : W i * (q i i / R i) ≤ W k * (1 - q i i / R i - q j j / R j) := by
  have h := T.nopert.view T.coordinates hij hjk hik T.edges.symm T.excess'
  rw [T.quotient, T.quotient] at h
  generalize q i i / R i = c at *
  generalize q j j / R j = d at *
  have eF := T.hF hij hjk hik
  have e : (F * c + τ i) • (b i - v) + (F * d + τ j) • (b j - v) + (1 - (F * c + τ i) - (F * d + τ j)) • (b k - v) = (F * c) • b i + (F * d) • b j + (F * (1 - c - d)) • b k := by
    linear_combination (norm := module) (-1 : ℝ) • T.ht hij hjk hik - eF • b k
  rw [e, inner_sub_left, inner_sub_left] at h
  have h1 := T.dot hij hik (F * c) (F * d) (F * (1 - c - d))
  have h2 := T.dot hik.symm hjk.symm (F * (1 - c - d)) (F * c) (F * d)
  rw [real_inner_comm] at h1 h2
  rw [show (F * (1 - c - d)) • b k + (F * c) • b i + (F * d) • b j = (F * c) • b i + (F * d) • b j + (F * (1 - c - d)) • b k by abel] at h2
  rw [h1, h2] at h
  exact le_of_mul_le_mul_left (by linarith) T.F0

/-- The altitude in the face of the old tip and `x i`, `x j`. -/
theorem Tip.row (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : q i k * (W k * (W i + W j) * τ k) ≤ (R i - q i k) * (W i * W j * (F + τ k)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = (W j * (F + τ k)) • b i + (W i * (F + τ k)) • b j + (-((W i + W j) * τ k)) • b k := ⟨_, rfl⟩
  have eF := T.hF hij hjk hik
  have hi := T.W0 i
  have hj := T.W0 j
  have hk := T.W0 k
  have hF := T.F0
  have u1 : ⟪u, b i⟫ = W i * W j * (F + τ k) := by rw [hu, T.dot hij hik]; ring
  have u2 : ⟪u, b j⟫ = W i * W j * (F + τ k) := by rw [hu, add_comm (_ • b i) (_ • b j), T.dot hij.symm hjk]; ring
  have u3 : ⟪u, b k⟫ = W k * -((W i + W j) * τ k) := by
    have h := T.dot hik.symm hjk.symm (-((W i + W j) * τ k)) (W j * (F + τ k)) (W i * (F + τ k))
    rwa [show (-((W i + W j) * τ k)) • b k + (W j * (F + τ k)) • b i + (W i * (F + τ k)) • b j = u by rw [hu]; abel] at h
  have e : u = (W j * (F + τ k) + (W i + W j) * τ i) • (b i - v) + (W i * (F + τ k) + (W i + W j) * τ j) • (b j - v) := by
    linear_combination (norm := module) hu + (W i + W j) • T.ht hij hjk hik + ((W i + W j) * eF) • v
  have uv : ⟪u, b j - v⟫ = ⟪u, b i - v⟫ := by rw [inner_sub_right, inner_sub_right, u1, u2]
  have uu : ⟪u, u⟫ = (W i + W j) * ⟪u, b i - v⟫ := by
    have : ⟪u, u⟫ = ⟪u, (W j * (F + τ k) + (W i + W j) * τ i) • (b i - v) + (W i * (F + τ k) + (W i + W j) * τ j) • (b j - v)⟫ := congrArg (fun w => ⟪u, w⟫) e
    rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right, uv]
    linear_combination ((W i + W j) * ⟪u, b i - v⟫) * eF
  have u0 : 0 < ⟪u, u⟫ := by
    refine real_inner_self_pos.2 fun h => ?_
    rw [h, inner_zero_left] at u1 u3
    have a1 : F + τ k = 0 := (mul_eq_zero.1 u1.symm).resolve_left (by positivity)
    have a2 : (W i + W j) * τ k = 0 := neg_eq_zero.1 ((mul_eq_zero.1 u3.symm).resolve_left hk.ne')
    have a3 : τ k = 0 := (mul_eq_zero.1 a2).resolve_left (by positivity)
    linarith
  have up : 0 < ⟪u, b i - v⟫ := pos_of_mul_pos_right (uu ▸ u0) (by positivity)
  have h := (T.ineq hij hjk hik).alt _ _ u e (by rw [sub_sub_sub_cancel_right, inner_sub_right, u1, u2, sub_self]) up
  rw [← sub_sub_sub_cancel_right _ (x 6) O, ← T.hv, sub_sub_sub_cancel_right, T.hq i hij hjk hik, inner_sub_right, comb, u1, u2, u3] at h
  have := T.hR i hij hjk hik
  rw [this]
  linarith

/-- The coordinates for the old tip, with different indices, are less than 1. -/
theorem Tip.lt_one (T : Tip x O b v τ q R W F) (hik : i ≠ k) : q i k + R i / F * τ k < 1 := by
  obtain ⟨j, h1, h2⟩ := third hik
  exact (T.ineq h2 h1.symm hik).q1

theorem Tip.sum (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : F * (R i - q i k) + R i * τ j < F * q i i := by
  have h := (T.ineq hij hjk hik).d
  rw [T.excess i hij hjk hik, T.quotient, T.quotient] at h
  have R0 := T.R0 i
  have eF := T.hF hij hjk hik
  have e1 : q i i / R i * R i = q i i := div_mul_cancel₀ _ R0.ne'
  have e2 : q i k / R i * R i = q i k := div_mul_cancel₀ _ R0.ne'
  have := mul_lt_mul_of_pos_right h R0
  have e3 : (1 - (F * (q i i / R i) + τ i)) * R i = R i - F * q i i - τ i * R i := by linear_combination -F * e1
  have e4 : (F * (q i k / R i) + τ k) * R i = F * q i k + τ k * R i := by linear_combination F * e2
  rw [e3, e4] at this
  have e5 : F * R i = R i - τ i * R i - τ j * R i - τ k * R i := by rw [eF]; ring
  linarith

theorem Tip.next (T : Tip x O b v τ q R W F) (hik : i ≠ k) : q k k / R k < q i k / R i := by
  obtain ⟨j, h1, h2⟩ := third hik
  have h := (T.ineq h2 h1.symm hik).c
  rw [T.excess i h2 h1.symm hik, T.excess k h2 h1.symm hik, T.quotient, T.quotient] at h
  exact lt_of_mul_lt_mul_left (by linarith) T.F0.le

/-- The inequality for the angles, if one coordinate is `-b`: the other two are large. -/
theorem large {Wi Wj Wk a b c N : ℝ} (hi : 0 < Wi) (hj : 0 < Wj) (hk : 0 < Wk) (hb : 0 < b) (hN : N = Wi * a ^ 2 + Wj * b ^ 2 + Wk * c ^ 2) (h1 : N ≤ Wi * a - Wj * b) (h2 : N ≤ Wk * c - Wj * b) :
    0 < a ∧ 0 < c ∧ (1 + b) * (Wj * b) ≤ Wk * c * (1 - a - c) := by
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have E := mul_pos hj hb
  have a0 : 0 < a := pos_of_mul_pos_right (by linarith : 0 < Wi * a) hi.le
  have c0 : 0 < c := pos_of_mul_pos_right (by linarith : 0 < Wk * c) hk.le
  refine ⟨a0, c0, ?_⟩
  rcases le_total (Wk * c) (Wi * a) with h | h
  · have := mul_le_mul_of_nonneg_left h a0.le
    linarith
  · have k := mul_le_mul_of_nonneg_left h c0.le
    have k1 : (1 + b) * (Wj * b) ≤ Wi * a * (1 - a - c) := by linarith
    have k2 : 0 < 1 - a - c := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) k1) (by positivity)
    exact k1.trans (mul_le_mul_of_nonneg_right h k2.le)

/-- The sign of `q i i`, if the coordinate `j` of the tip is negative. Here `y = R i - q i k`. -/
theorem sign_neg {Wi Wj Wk a b c F R y N : ℝ} (hi : 0 < Wi) (hj : 0 < Wj) (hk : 0 < Wk) (hb : 0 < b) (hF : F = 1 - a + b - c) (hF0 : 0 < F) (hR : 0 < R) (hN : N = Wi * a ^ 2 + Wj * b ^ 2 + Wk * c ^ 2) (h1 : N ≤ Wi * a - Wj * b) (h2 : N ≤ Wk * c - Wj * b)
    (h : (R - y) * (Wk * (Wi + Wj) * c) ≤ y * (Wi * Wj * (F + c))) : R * b < F * y := by
  obtain ⟨a0, c0, l⟩ := large hi hj hk hb hN h1 h2
  have M0 : 0 < Wi * Wj * (F + c) + Wk * (Wi + Wj) * c := by positivity
  have K : b * (Wi * Wj * (F + c)) < Wk * (Wi + Wj) * c * (1 - a - c) := by
    have := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ Wi + Wj)
    have p1 : 0 < Wi * (Wj * b) * a := by positivity
    have p2 : 0 < Wj * (Wj * b) * (1 + b) := by positivity
    have e : F + c = 1 - a + b := by linarith
    rw [e]
    linarith
  refine lt_of_mul_lt_mul_right (a := Wi * Wj * (F + c) + Wk * (Wi + Wj) * c) ?_ M0.le
  have e : F - b = 1 - a - c := by linarith
  rw [← e] at K
  have k1 := mul_lt_mul_of_pos_left K hR
  have k2 := mul_le_mul_of_nonneg_left h hF0.le
  linarith

/-- The sign, if the coordinates `j` and `k` are not negative. -/
theorem sign_pos {Wi Wj Wk c F R y : ℝ} (hi : 0 < Wi) (hj : 0 < Wj) (hk : 0 < Wk) (hc : 0 ≤ c) (hF0 : 0 < F) (hR : 0 < R) (h : (R - y) * (Wk * (Wi + Wj) * c) ≤ y * (Wi * Wj * (F + c))) : 0 ≤ y := by
  by_contra! k
  have a1 : 0 ≤ (R - y) * (Wk * (Wi + Wj) * c) := mul_nonneg (by linarith) (by positivity)
  have a2 : y * (Wi * Wj * (F + c)) < 0 := mul_neg_of_neg_of_pos k (by positivity)
  linarith

theorem Tip.diagonal_neg (T : Tip x O b v τ q R W F) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : τ j < 0) : 0 < q i i := by
  have l := sign_neg (T.W0 i) (T.W0 j) (T.W0 k) (neg_pos.2 h) (a := τ i) (c := τ k) (F := F) (R := R i) (y := R i - q i k) (N := ⟪v, v⟫) (by rw [T.hF hij hjk hik]; ring) T.F0 (T.R0 i) (by rw [T.dot_vv hij hjk hik]; ring)
    (by linarith [T.angle hij]) (by linarith [T.angle hjk]) (by rw [sub_sub_cancel]; exact T.row hij hjk hik)
  exact pos_of_mul_pos_right (by linarith [T.sum hij hjk hik]) T.F0.le

theorem Tip.diagonal_pos (T : Tip x O b v τ q R W F) (i : Fin 3) : 0 < q i i := by
  obtain ⟨j, k, hij, hjk, hik⟩ := others i
  rcases lt_or_ge (τ j) 0 with h | h
  · exact T.diagonal_neg hij hjk hik h
  rcases lt_or_ge (τ k) 0 with h' | h'
  · exact T.diagonal_neg hik hjk.symm hij h'
  have l := sign_pos (T.W0 i) (T.W0 j) (T.W0 k) h' T.F0 (T.R0 i) (y := R i - q i k) (by rw [sub_sub_cancel]; exact T.row hij hjk hik)
  exact pos_of_mul_pos_right (by linarith [T.sum hij hjk hik, mul_nonneg T.F0.le l, mul_nonneg (T.R0 i).le h]) T.F0.le

theorem Tip.positive (T : Tip x O b v τ q R W F) (i l : Fin 3) : 0 < q i l := by
  by_cases h : i = l
  · subst h; exact T.diagonal_pos i
  · exact (div_pos_iff_of_pos_right (T.R0 i)).1 ((div_pos (T.diagonal_pos l) (T.R0 l)).trans (T.next h))

/-- The row for the altitude with quotients. -/
theorem row_quotient {Wi Wj Wk S F R y c : ℝ} (hi : 0 < Wi) (hj : 0 < Wj) (hF : 0 < F) (hR : 0 < R) (hS : S = Wi * Wj + Wj * Wk + Wk * Wi) (h : y * (Wk * (Wi + Wj) * c) ≤ (R - y) * (Wi * Wj * (F + c))) :
    y / R + (y / R * (S / (Wi * Wj)) - 1) * (c / F) ≤ 1 := by
  have e : 1 - (y / R + (y / R * (S / (Wi * Wj)) - 1) * (c / F)) = ((R - y) * (Wi * Wj * (F + c)) - y * (Wk * (Wi + Wj) * c)) / (R * F * (Wi * Wj)) := by rw [hS]; field_simp; ring
  have : 0 ≤ ((R - y) * (Wi * Wj * (F + c)) - y * (Wk * (Wi + Wj) * c)) / (R * F * (Wi * Wj)) := div_nonneg (by linarith) (by positivity)
  linarith

end Tip

theorem Nopert.tip (N : Nopert x) {O : ℝ³} {τ : Fin 3 → ℝ} {R W : Fin 3 → ℝ} (h1 : ∀ i j, i ≠ j → ⟪![x 0, x 1, x 2] i - O, ![x 0, x 1, x 2] j - O⟫ = 0) (h2 : x 6 - O = ∑ l, τ l • (![x 0, x 1, x 2] l - O)) (h3 : ∑ l, τ l < 1)
    (hq : ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, q i l • (![x 0, x 1, x 2] l - O)) (hR : ∀ i, R i = ∑ l, q i l - 1) (hW : ∀ l, W l = ‖![x 0, x 1, x 2] l - O‖ ^ 2) :
    Tip x O (fun l => ![x 0, x 1, x 2] l - O) (x 6 - O) τ q R W (1 - ∑ l, τ l) where
  nopert := N
  hb := rfl
  hv := rfl
  right := h1
  sq l := by rw [hW, real_inner_self_eq_norm_sq]
  ht hij hjk hik := by rw [h2, sum_vec _ hij hjk hik]
  hF hij hjk hik := by rw [RightAngledTipBounds.sum_three _ hij hjk hik]; ring
  F0 := sub_pos.2 h3
  hq m _ _ _ hij hjk hik := by rw [hq, sum_vec _ hij hjk hik]
  hR m _ _ _ hij hjk hik := by rw [hR, RightAngledTipBounds.sum_three _ hij hjk hik]
where
  sum_vec (a : Fin 3 → ℝ³) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ m, a m = a i + a j + a k := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)

theorem _root_.MinimalityExtra.boundsForAnArbitraryTipFromTheRightAngledTip : BoundsForAnArbitraryTipFromTheRightAngledTip := by
  intro x O τ q R W h hp hN h1 h2 h3 hq hR hW
  have T := Nopert.tip ⟨h, hp, hN⟩ h1 h2 h3 hq hR hW
  refine ⟨fun i => ⟨T.R0 i, T.positive i⟩, ⟨T.sum_le, fun i j k => T.view⟩, fun i j hij => ?_, fun i j k hij hjk hik => ⟨?_, ?_⟩⟩
  · have a := T.angle hij
    refine ⟨?_, fun hO => ?_⟩
    · rwa [T.dot_vv (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), ← Fin.sum_univ_three (fun l => W l * τ l ^ 2)] at a
    · by_contra! c
      have := real_inner_self_pos.2 (sub_ne_zero.2 hO)
      linarith [mul_nonneg (T.W0 i).le (neg_nonneg.2 c.1), mul_nonneg (T.W0 j).le (neg_nonneg.2 c.2)]
  · refine row_quotient (T.W0 i) (T.W0 j) T.F0 (T.R0 i) ?_ (T.row hij hjk hik)
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; done) | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; ring)
  · have := T.lt_one hik
    rw [mul_div_assoc', ← div_mul_eq_mul_div]
    linarith

/-! ## The faces -/

/-- The point `O` is on the inner side of a face without the tip. -/
theorem inside {B : Fin 3 → ℝ³} {A O m : ℝ³} {r : Fin 3 → ℝ} (h : A - O = ∑ l, r l • (B l - O)) (hr : ∀ l, 0 < r l) (hR : 0 < ∑ l, r l - 1) (hB : ∀ l, ⟪m, B l⟫ ≤ ⟪m, A⟫) (hl : ∃ l, ⟪m, B l⟫ < ⟪m, A⟫) : ⟪m, O⟫ < ⟪m, A⟫ := by
  have e := congrArg (fun w => ⟪m, w⟫) h
  simp only [inner_sum, real_inner_smul_right, inner_sub_right] at e
  have p : 0 < ∑ l, r l * (⟪m, A⟫ - ⟪m, B l⟫) := by
    obtain ⟨l, hl⟩ := hl
    exact Finset.sum_pos' (fun l _ => mul_nonneg (hr l).le (sub_nonneg.2 (hB l))) ⟨l, Finset.mem_univ l, mul_pos (hr l) (sub_pos.2 hl)⟩
  have k : (∑ l, r l - 1) * (⟪m, A⟫ - ⟪m, O⟫) = ∑ l, r l * (⟪m, A⟫ - ⟪m, B l⟫) := by
    simp only [Fin.sum_univ_three] at e ⊢
    linear_combination -e
  exact sub_pos.1 (pos_of_mul_pos_right (k ▸ p) hR.le)

/-- A face without the tip stays a face if the new tip is on its inner side. -/
theorem replace {s : Finset (Fin 7)} {m O : ℝ³} (h : IsOuterNormal x s m) (h6 : 6 ∉ s) (hO : ∀ i ∈ s, ⟪m, O⟫ < ⟪m, x i⟫) : IsOuterNormal (Function.update x 6 O) s m := by
  intro i hi j
  have i6 : i ≠ 6 := fun e => h6 (e ▸ hi)
  rw [Function.update_of_ne i6]
  by_cases hj : j = 6
  · subst hj
    rw [Function.update_self]
    exact ⟨fun k => absurd k h6, fun _ => hO i hi⟩
  · rw [Function.update_of_ne hj]
    exact h i hi j

theorem le_of_mem {s : Finset (Fin 7)} {m : ℝ³} (h : IsOuterNormal x s m) {i : Fin 7} (hi : i ∈ s) (j : Fin 7) : ⟪m, x j⟫ ≤ ⟪m, x i⟫ := by
  by_cases hj : j ∈ s
  · exact ((h i hi j).1 hj).le
  · exact ((h i hi j).2 hj).le

section Faces

variable {O v : ℝ³} {b : Fin 3 → ℝ³} {τ R W : Fin 3 → ℝ} {F : ℝ}

theorem Tip.keep (T : Tip x O b v τ q R W F) {s : Finset (Fin 7)} (h6 : 6 ∉ s) (hA : ∃ i : Fin 3, ![3, 4, 5] i ∈ s) (hB : ∃ l : Fin 3, ![0, 1, 2] l ∉ s) {m : ℝ³} (h : IsOuterNormal x s m) : IsOuterNormal (Function.update x 6 O) s m := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨l, hl⟩ := hB
  have e1 : ∀ i : Fin 3, x (![3, 4, 5] i) = ![x 3, x 4, x 5] i := fun i => by fin_cases i <;> rfl
  have e2 : ∀ i : Fin 3, x (![0, 1, 2] i) = ![x 0, x 1, x 2] i := fun i => by fin_cases i <;> rfl
  have k : ⟪m, O⟫ < ⟪m, x (![3, 4, 5] i)⟫ := by
    refine inside (B := ![x 0, x 1, x 2]) (r := q i) ?_ (T.positive i) ?_ (fun l => ?_) ⟨l, ?_⟩
    · rw [e1, Fin.sum_univ_three, T.hq i (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide), T.hb]
    · rw [Fin.sum_univ_three, ← T.hR i (by decide) (by decide) (by decide)]; exact T.R0 i
    · rw [← e2]; exact le_of_mem h hi _
    · rw [← e2]; exact (h _ hi _).2 hl
  exact replace h h6 fun j hj => k.trans_le (le_of_mem h hj _)

/-- The three faces at the new tip: The normal is the opposite edge, with a minus sign. -/
theorem Tip.at_tip (T : Tip x O b v τ q R W F) (i : Fin 3) {s : Finset (Fin 7)} (hs : ∀ l : Fin 7, l ∈ s ↔ l ≠ ![0, 1, 2] i ∧ l ≠ 3 ∧ l ≠ 4 ∧ l ≠ 5) : IsOuterNormal (Function.update x 6 O) s (-b i) := by
  have val : ∀ l, (l ∈ s → ⟪-b i, Function.update x 6 O l - O⟫ = 0) ∧ (l ∉ s → ⟪-b i, Function.update x 6 O l - O⟫ < 0) := by
    have near : ∀ l, ⟪-b i, ![x 0, x 1, x 2] l - O⟫ = if i = l then -W i else 0 := fun l => by
      rw [show ![x 0, x 1, x 2] l - O = b l by rw [T.hb], inner_neg_left]
      split_ifs with c
      · rw [← c, T.sq]
      · rw [T.right i l c, neg_zero]
    have far : ∀ l, ⟪-b i, ![x 3, x 4, x 5] l - O⟫ < 0 := fun l => by
      obtain ⟨j, k, h1, h2, h3⟩ := others i
      rw [T.hq l h1 h2 h3, inner_neg_left, real_inner_comm, T.dot h1 h3]
      exact neg_neg_of_pos (mul_pos (T.W0 i) (T.positive l i))
    have w := T.W0 i
    intro l
    rw [hs]
    fin_cases l
    · have := near 0; fin_cases i <;> simp_all [Function.update]
    · have := near 1; fin_cases i <;> simp_all [Function.update]
    · have := near 2; fin_cases i <;> simp_all [Function.update]
    · exact ⟨fun h => absurd rfl h.2.1, fun _ => far 0⟩
    · exact ⟨fun h => absurd rfl h.2.2.1, fun _ => far 1⟩
    · exact ⟨fun h => absurd rfl h.2.2.2, fun _ => far 2⟩
    · fin_cases i <;> simp [Function.update]
  intro a ha j
  have h1 := (val a).1 ha
  rw [inner_sub_right] at h1
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have h2 := (val j).1 hj
    rw [inner_sub_right] at h2; linarith
  · have h2 := (val j).2 hj
    rw [inner_sub_right] at h2; linarith

/-- If the coordinates of the old tip are not negative, a face of the new solid is one of the old solid, and the products of its normal with the edges only grow. -/
theorem Tip.products (T : Tip x O b v τ q R W F) (hτ : ∀ l, 0 ≤ τ l) {s : Finset (Fin 7)} (h6 : 6 ∉ s) {m : ℝ³} (h : IsOuterNormal (Function.update x 6 O) s m) (hp : IsOuterNormal x s m → ∀ l, 0 < ⟪m, ![x 0, x 1, x 2] l - x 6⟫) (l : Fin 3) :
    0 < ⟪m, ![x 0, x 1, x 2] l - O⟫ := by
  have F0 := T.F0
  have eF := T.hF (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have ev : ⟪m, x 6⟫ - ⟪m, O⟫ = τ 0 * (⟪m, x 0⟫ - ⟪m, O⟫) + τ 1 * (⟪m, x 1⟫ - ⟪m, O⟫) + τ 2 * (⟪m, x 2⟫ - ⟪m, O⟫) := by
    have := congrArg (fun w => ⟪m, w⟫) (T.ht (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    simp only [comb, T.hv, T.hb, inner_sub_right] at this
    exact this
  have old : IsOuterNormal x s m := by
    have k := replace (O := x 6) h h6 fun i hi => by
      have hO := (h i hi 6).2 h6
      rw [Function.update_self] at hO
      have b0 := le_of_mem h hi 0
      have b1 := le_of_mem h hi 1
      have b2 := le_of_mem h hi 2
      rw [Function.update_of_ne (by decide)] at b0 b1 b2
      have a0 := mul_le_mul_of_nonneg_left b0 (hτ 0)
      have a1 := mul_le_mul_of_nonneg_left b1 (hτ 1)
      have a2 := mul_le_mul_of_nonneg_left b2 (hτ 2)
      have a3 := mul_lt_mul_of_pos_left hO F0
      rw [eF] at a3
      linarith
    rwa [Function.update_idem, Function.update_eq_self] at k
  have P := hp old
  have p0 := P 0
  have p1 := P 1
  have p2 := P 2
  have pl := P l
  change 0 < ⟪m, x 0 - x 6⟫ at p0
  change 0 < ⟪m, x 1 - x 6⟫ at p1
  change 0 < ⟪m, x 2 - x 6⟫ at p2
  rw [inner_sub_right] at p0 p1 p2 pl ⊢
  have k : 0 ≤ ⟪m, x 6⟫ - ⟪m, O⟫ := by
    refine nonneg_of_mul_nonneg_right (a := F) ?_ F0
    have : F * (⟪m, x 6⟫ - ⟪m, O⟫) = τ 0 * (⟪m, x 0⟫ - ⟪m, x 6⟫) + τ 1 * (⟪m, x 1⟫ - ⟪m, x 6⟫) + τ 2 * (⟪m, x 2⟫ - ⟪m, x 6⟫) := by rw [eF]; linear_combination ev
    rw [this]
    have := mul_nonneg (hτ 0) p0.le
    have := mul_nonneg (hτ 1) p1.le
    have := mul_nonneg (hτ 2) p2.le
    linarith
  linarith

end Faces

set_option maxRecDepth 4000 in
theorem _root_.MinimalityExtra.solidWithTheRightAngledTipHasTheSameFaces : SolidWithTheRightAngledTipHasTheSameFaces := by
  intro x O τ h hp hN h1 h2 h3
  have N : Nopert x := ⟨h, hp, hN⟩
  obtain ⟨q, hq⟩ := N.exists_new h2
  have T := N.tip h1 h2 h3 hq (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, fun s hs m hm => ?_, fun hτ s hs m hm i hi => ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, T.at_tip 0 (by decide)⟩, ⟨_, T.at_tip 1 (by decide)⟩, ⟨_, T.at_tip 2 (by decide)⟩⟩
  · have k : ∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), 6 ∉ s ∧ (∃ i : Fin 3, ![3, 4, 5] i ∈ s) ∧ ∃ l : Fin 3, ![0, 1, 2] l ∉ s := by decide
    obtain ⟨k1, k2, k3⟩ := k s hs
    exact T.keep k1 k2 k3 hm
  · have k : ∀ s ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), 6 ∉ s := by decide
    have k1 := k s hs
    have r := T.products hτ k1 hm fun ho l => by
      have := hp s hs m ho
      fin_cases l
      exacts [this 0 (by decide), this 1 (by decide), this 2 (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [r 0, r 1, r 2]

/-! ## An example with a lower tip -/

/-- Checks a normal of a face of an explicit solid. -/
local macro "face" y:ident a:term:max b:term:max c:term:max h:term:max : tactic => `(tactic| (
  refine RightAngledTipBounds.normal_of_values $a $b $c $h fun j => ?_
  fin_cases j <;> simp [$y:ident, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num))

/-- A solid near the SeptopertM18 with a lower tip: The angles at the tip `x 6` are a little larger than 90 degrees. It is one of the solids of `SolidsAroundSeptopertClassicAreNotLocallyRupert`, for `x = 64 / 81`, `z = 22 / 81`, `c = 1 / 999`. -/
noncomputable def exampleLowerTip : Fin 7 → ℝ³ :=
  ![!₂[-1, 1 / 999, 1 / 999], !₂[1 / 999, -1, 1 / 999], !₂[1 / 999, 1 / 999, -1], !₂[-(21850 / 80919), -(63850 / 80919), -(63850 / 80919)], !₂[-(63850 / 80919), -(21850 / 80919), -(63850 / 80919)],
    !₂[-(63850 / 80919), -(63850 / 80919), -(21850 / 80919)], !₂[0, 0, 0]]

theorem exampleLowerTip_not_isLocallyRupert (h : SolidsAroundSeptopertClassicAreNotLocallyRupert) : ¬ IsLocallyRupert (Finset.univ.image exampleLowerTip) := by
  have k := h.1 (64 / 81) (22 / 81) (1 / 999) (.inr (by norm_num))
  have e := image_comp (x := ![!₂[0, 0, 0], !₂[-1, 1 / 999, 1 / 999], !₂[1 / 999, -1, 1 / 999], !₂[1 / 999, 1 / 999, -1], !₂[-(21850 / 80919), -(63850 / 80919), -(63850 / 80919)], !₂[-(63850 / 80919), -(21850 / 80919), -(63850 / 80919)],
    !₂[-(63850 / 80919), -(63850 / 80919), -(21850 / 80919)]]) ![1, 2, 3, 4, 5, 6, 0] (by decide)
  have e' : exampleLowerTip = (![!₂[0, 0, 0], !₂[-1, 1 / 999, 1 / 999], !₂[1 / 999, -1, 1 / 999], !₂[1 / 999, 1 / 999, -1], !₂[-(21850 / 80919), -(63850 / 80919), -(63850 / 80919)], !₂[-(63850 / 80919), -(21850 / 80919), -(63850 / 80919)],
    !₂[-(63850 / 80919), -(63850 / 80919), -(21850 / 80919)]] : Fin 7 → ℝ³) ∘ ![1, 2, 3, 4, 5, 6, 0] := by
    funext i; fin_cases i <;> rfl
  rw [e', e]
  convert k using 3
  funext i
  fin_cases i <;> ext l <;> fin_cases l <;> simp <;> norm_num

/-- The conditions of the four theorems can hold together, also if the tip is not the right-angled one. -/
theorem exampleLowerTip_nopert (h : SolidsAroundSeptopertClassicAreNotLocallyRupert) : Nopert exampleLowerTip := by
  refine ⟨?_, ?_, exampleLowerTip_not_isLocallyRupert h⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · face exampleLowerTip 998 1 1 0
    · face exampleLowerTip 1 998 1 0
    · face exampleLowerTip 1 1 998 0
    · face exampleLowerTip (23407569 / 10967000) (-(21909069 / 21934000)) (-(21909069 / 21934000)) 1
    · face exampleLowerTip (-(21909069 / 21934000)) (23407569 / 10967000) (-(21909069 / 21934000)) 1
    · face exampleLowerTip (-(21909069 / 21934000)) (-(21909069 / 21934000)) (23407569 / 10967000) 1
    · face exampleLowerTip (-(42888069 / 42871000)) (-(17051931 / 85742000)) (-(17051931 / 85742000)) 1
    · face exampleLowerTip (-(17051931 / 85742000)) (-(42888069 / 42871000)) (-(17051931 / 85742000)) 1
    · face exampleLowerTip (-(17051931 / 85742000)) (-(17051931 / 85742000)) (-(42888069 / 42871000)) 1
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
    · have h1 := (hm 0 (by decide) 4).1 (by decide)
      have h2 := (hm 0 (by decide) 5).1 (by decide)
      have h3 := (hm 0 (by decide) 6).2 (by decide)
      simp [exampleLowerTip, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 1 (by decide) 3).1 (by decide)
      have h2 := (hm 1 (by decide) 5).1 (by decide)
      have h3 := (hm 1 (by decide) 6).2 (by decide)
      simp [exampleLowerTip, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · have h1 := (hm 2 (by decide) 3).1 (by decide)
      have h2 := (hm 2 (by decide) 4).1 (by decide)
      have h3 := (hm 2 (by decide) 6).2 (by decide)
      simp [exampleLowerTip, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 h3 ⊢
      refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For `exampleLowerTip`, the right-angled tip is `(1, 1, 1) / 999`, and the three coordinates of the old tip are `1 / 1000`. -/
theorem exampleLowerTip_coordinates : (∀ i j, i ≠ j → ⟪![exampleLowerTip 0, exampleLowerTip 1, exampleLowerTip 2] i - !₂[1 / 999, 1 / 999, 1 / 999], ![exampleLowerTip 0, exampleLowerTip 1, exampleLowerTip 2] j - !₂[1 / 999, 1 / 999, 1 / 999]⟫ = 0) ∧
    exampleLowerTip 6 - !₂[1 / 999, 1 / 999, 1 / 999] = ∑ l, (1 / 1000 : ℝ) • (![exampleLowerTip 0, exampleLowerTip 1, exampleLowerTip 2] l - !₂[1 / 999, 1 / 999, 1 / 999]) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [exampleLowerTip, PiLp.inner_apply, Fin.sum_univ_three] at hij ⊢
  · ext l
    fin_cases l <;> simp [exampleLowerTip, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.RightAngledComparison
