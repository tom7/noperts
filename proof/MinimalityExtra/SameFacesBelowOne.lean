module

public import MinimalityExtra.AcuteBase
public import MinimalityExtra

/-!
# The right-angled solid has the same faces, if the coordinates are below one

- `guard`: the condition of `AltitudeForCoordinatesBelowOneAtAnyMetric` holds for one of the two faces at the tip next to an edge. This is a computation with four numbers.
- `altitude`: the altitude in this face.
- `row`: the same inequality in the coordinates of the right-angled point `O`.
- `Right`, `Right.diagonal`, `Right.positive`: the signs of these coordinates.
- `rightAngledSolidHasTheSameFacesForCoordinatesBelowOne`: the faces.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.SameFaces

open TipPiercing

variable {x : Fin 7 → ℝ³} {q r : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} {i j k : Fin 3}

theorem sum_three {M : Type*} [AddCommMonoid M] (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (F : Fin 3 → M) : ∑ l, F l = F i + F j + F k := by
  revert hij hjk hik; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> abel

/-- The numbers: `X` and `Y` are the two parts of the side from `x i` to `x j` at the foot of the altitude, `β` and `γ` are the values of the normal at `x i` and `x k`, and `Cj`, `Ck` are piercing numbers. -/
theorem guard {E a b d β γ X Y Cj Ck : ℝ} (e : E = a + b + d - 1) (E0 : 0 < E) (hC : Ck * E = d) (d0 : 0 < d) (b1 : b < 1) (on : β * a + b + γ * d = 1) (γ1 : γ < 1) (β1 : β < 1)
    (S : 0 < X + Y) (le : Ck ≤ Cj) (p : Cj * (X + Y) ≤ X) : 0 < Y * β + X := by
  have h1 : (1 - β) * a < E := by linarith [mul_pos d0 (sub_pos.2 γ1)]
  have h2 : (1 - β) * (E * (1 - Ck)) < (1 - β) * a := mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 β1)
  have h3 : (1 - β) * (1 - Ck) < 1 := lt_of_mul_lt_mul_left (a := E) (by linarith) E0.le
  have h4 : (1 - β) * (1 - Cj) < 1 := by linarith [mul_le_mul_of_nonneg_left le (sub_pos.2 β1).le]
  have h5 := mul_lt_mul_of_pos_right h4 S
  have h6 : (1 - β) * Y ≤ (1 - β) * ((1 - Cj) * (X + Y)) := mul_le_mul_of_nonneg_left (by linarith) (sub_pos.2 β1).le
  linarith

/-- The face that contains only `x j` of `x 0`, `x 1`, `x 2`. -/
theorem normal (H : Solid x q t f g) (j : Fin 3) : IsOuterNormal x (![{0, 4, 5}, {1, 3, 5}, {2, 3, 4}] j) (g j) ∧ ⟪g j, ![x 0, x 1, x 2] j - x 6⟫ = 1 ∧
    ∀ l, l ≠ j → ⟪g j, ![x 0, x 1, x 2] l - x 6⟫ < 1 ∧ ⟪g j, ![x 3, x 4, x 5] l - x 6⟫ = 1 := by
  have a0 := H.ng0
  have a1 := H.ng1
  have a2 := H.ng2
  fin_cases j
  · refine ⟨H.g0, a0, fun l hl => ?_⟩
    fin_cases l
    · exact absurd rfl hl
    · exact ⟨(less H.g0 (i := 0) (j := 1) (by decide) (by decide)).trans_eq a0, (same H.g0 (i := 0) (j := 4) (by decide) (by decide)).trans a0⟩
    · exact ⟨(less H.g0 (i := 0) (j := 2) (by decide) (by decide)).trans_eq a0, (same H.g0 (i := 0) (j := 5) (by decide) (by decide)).trans a0⟩
  · refine ⟨H.g1, a1, fun l hl => ?_⟩
    fin_cases l
    · exact ⟨(less H.g1 (i := 1) (j := 0) (by decide) (by decide)).trans_eq a1, (same H.g1 (i := 1) (j := 3) (by decide) (by decide)).trans a1⟩
    · exact absurd rfl hl
    · exact ⟨(less H.g1 (i := 1) (j := 2) (by decide) (by decide)).trans_eq a1, (same H.g1 (i := 1) (j := 5) (by decide) (by decide)).trans a1⟩
  · refine ⟨H.g2, a2, fun l hl => ?_⟩
    fin_cases l
    · exact ⟨(less H.g2 (i := 2) (j := 0) (by decide) (by decide)).trans_eq a2, (same H.g2 (i := 2) (j := 3) (by decide) (by decide)).trans a2⟩
    · exact ⟨(less H.g2 (i := 2) (j := 1) (by decide) (by decide)).trans_eq a2, (same H.g2 (i := 2) (j := 4) (by decide) (by decide)).trans a2⟩
    · exact absurd rfl hl

/-- The signs in the coordinates of the tip `x 6`. -/
theorem tip_signs (H : Solid x q t f g) : (∀ i, 0 < ∑ l, q i l - 1) ∧ (∀ i l, 0 < q i l) ∧ ∀ i l, i ≠ l → q i i / (∑ m, q i m - 1) * (∑ m, q l m - 1) < q l i := by
  obtain ⟨⟨R0, R1, R2⟩, ⟨c01, c02⟩, ⟨c10, c12⟩, c20, c21⟩ := H.excess
  obtain ⟨⟨p00, p01, p02⟩, ⟨p10, p11, p12⟩, p20, p21, p22⟩ := H.pos
  have R : ∀ i, 0 < ∑ l, q i l - 1 := fun i => by rw [Fin.sum_univ_three]; fin_cases i <;> assumption
  refine ⟨R, fun i l => by fin_cases i <;> fin_cases l <;> assumption, fun i l hil => ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ (R i), Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

/-- **The altitude in one of the two faces at an edge.** The index `j` is the one with the larger piercing number. -/
theorem altitude (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (le : q k k / (∑ l, q k l - 1) ≤ q j j / (∑ l, q j l - 1)) :
    0 ≤ ⟪![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i, ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ • (![x 0, x 1, x 2] i - x 6) +
      ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ • (![x 0, x 1, x 2] j - x 6)⟫ := by
  obtain ⟨t, f, g, H⟩ := exists_solid (MinimalityExtra.AcuteBase.nine_of_ten h) hq
  obtain ⟨R, P, -⟩ := tip_signs H
  obtain ⟨n1, n2, n3⟩ := normal H j
  refine altitudeForCoordinatesBelowOneAtAnyMetric x q h hq B hN i j hij _ _ rfl n1 ?_
  have p := piercingNumberAndSideForCoordinatesBelowOne x q _ _ h hq (fun _ => rfl) (fun _ => rfl) B hN j i hij.symm
  have ne : ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i ≠ 0 := by
    refine sub_ne_zero.2 ?_
    revert hij; fin_cases i <;> fin_cases j <;> intro hij <;> first | exact absurd rfl hij | exact H.injective.ne (by decide)
  have S := real_inner_self_pos.2 ne
  rw [← real_inner_self_eq_norm_sq] at p
  have on := (n3 k hjk.symm).2
  rw [hq k, inner_sum, sum_three hij hjk hik] at on
  simp only [real_inner_smul_right, n2] at on
  have XY : ⟪![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ =
      ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j⟫ + ⟪![x 0, x 1, x 2] j - x 6, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] i⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [XY] at p S
  have := guard (E := ∑ l, q k l - 1) (by rw [sum_three hij hjk hik fun l => q k l]) (R k) (div_mul_cancel₀ _ (R k).ne') (P k k) (B k j hjk.symm) (by linarith) (n3 k hjk.symm).1 (n3 i hij).1 S le p
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, n2]
  linarith

/-- The two sets of coordinates, for the perpendicular edges `b l` from `O` to `x 0`, `x 1`, `x 2`. -/
structure Right (q r : Fin 3 → Fin 3 → ℝ) (τ W : Fin 3 → ℝ) : Prop where
  E0 : ∀ i, 0 < ∑ l, q i l - 1
  W0 : ∀ i, 0 < W i
  τ0 : ∀ l, 0 ≤ τ l
  F0 : ∑ l, τ l < 1
  below : ∀ i l, i ≠ l → q i l < 1
  off : ∀ i l, i ≠ l → q i i / (∑ m, q i m - 1) * (∑ m, q l m - 1) < q l i
  coords : ∀ i l, r i l = q i l - (∑ m, q i m - 1) * τ l
  row : ∀ i, ∃ j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ r i k * (W k * (W i + W j) * τ k) ≤ (∑ l, r i l - 1 - r i k) * (W i * W j * (1 - ∑ l, τ l + τ k))

namespace Right

variable {τ W : Fin 3 → ℝ}

theorem excess (H : Right q r τ W) (i : Fin 3) : ∑ l, r i l - 1 = (1 - ∑ l, τ l) * (∑ l, q i l - 1) := by
  simp only [H.coords, Fin.sum_univ_three]; ring

theorem excess_pos (H : Right q r τ W) (i : Fin 3) : 0 < ∑ l, r i l - 1 := by
  rw [H.excess]; exact mul_pos (sub_pos.2 H.F0) (H.E0 i)

theorem lt_one (H : Right q r τ W) {i l : Fin 3} (h : i ≠ l) : r i l < 1 := by
  rw [H.coords]; linarith [H.below i l h, mul_nonneg (H.E0 i).le (H.τ0 l)]

theorem diagonal (H : Right q r τ W) (i : Fin 3) : 0 < r i i := by
  obtain ⟨j, k, hij, hjk, hik, h⟩ := H.row i
  have R := H.excess_pos i
  have p : 0 < W i * W j * (1 - ∑ l, τ l + τ k) := mul_pos (mul_pos (H.W0 i) (H.W0 j)) (by linarith [H.F0, H.τ0 k])
  have le : r i k ≤ ∑ l, r i l - 1 := by
    rcases le_or_gt (r i k) 0 with c | c
    · linarith
    · have := nonneg_of_mul_nonneg_left ((mul_nonneg c.le (mul_nonneg (mul_nonneg (H.W0 k).le (add_nonneg (H.W0 i).le (H.W0 j).le)) (H.τ0 k))).trans h) p
      linarith
  have := H.lt_one hij
  rw [sum_three hij hjk hik fun l => r i l] at le
  linarith

theorem tip_lt (H : Right q r τ W) (i : Fin 3) : τ i < q i i / (∑ l, q i l - 1) := by
  rw [lt_div_iff₀ (H.E0 i)]
  have := H.diagonal i
  rw [H.coords] at this; linarith

theorem positive (H : Right q r τ W) (i l : Fin 3) : 0 < r i l := by
  by_cases h : i = l
  · rw [← h]; exact H.diagonal i
  · rw [H.coords]
    linarith [H.off l i (Ne.symm h), mul_lt_mul_of_pos_right (H.tip_lt l) (H.E0 i)]

end Right

/-- The altitude in the coordinates of `O`. -/
theorem row {b : Fin 3 → ℝ³} {v a : ℝ³} {τ ρ : Fin 3 → ℝ} (hr : ∀ l m, l ≠ m → ⟪b l, b m⟫ = 0) (hv : v = ∑ l, τ l • b l) (ha : a = ∑ l, ρ l • b l) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h : 0 ≤ ⟪a - b i, ⟪b j - v, b j - b i⟫ • (b i - v) + ⟪b i - v, b i - b j⟫ • (b j - v)⟫) :
    ρ k * (⟪b k, b k⟫ * (⟪b i, b i⟫ + ⟪b j, b j⟫) * τ k) ≤ (∑ l, ρ l - 1 - ρ k) * (⟪b i, b i⟫ * ⟪b j, b j⟫ * (1 - ∑ l, τ l + τ k)) := by
  rw [sum_three hij hjk hik] at hv ha ⊢
  rw [sum_three hij hjk hik]
  have r1 := hr i j hij
  have r2 := hr j i hij.symm
  have r3 := hr i k hik
  have r4 := hr k i hik.symm
  have r5 := hr j k hjk
  have r6 := hr k j hjk.symm
  have e1 : ⟪b j - v, b j - b i⟫ = ⟪b j, b j⟫ * (1 - τ j) + ⟪b i, b i⟫ * τ i := by
    rw [hv]; simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, r1, r2, r4, r6]; ring
  have e2 : ⟪b i - v, b i - b j⟫ = ⟪b i, b i⟫ * (1 - τ i) + ⟪b j, b j⟫ * τ j := by
    rw [hv]; simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left, r1, r2, r4, r6]; ring
  rw [e1, e2, hv, ha] at h
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, r1, r2, r3, r4, r5, r6] at h
  linarith

theorem det_shift (a b c : ℝ³) (s t r : ℝ) : det3 (a - (s • a + t • b + r • c)) (b - (s • a + t • b + r • c)) (c - (s • a + t • b + r • c)) = (1 - (s + t + r)) * det3 a b c := by
  simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The three faces at `O`. -/
theorem at_right_tip {O : ℝ³} (hr : ∀ l m, l ≠ m → ⟪![x 0, x 1, x 2] l - O, ![x 0, x 1, x 2] m - O⟫ = 0) (W0 : ∀ l, 0 < ⟪![x 0, x 1, x 2] l - O, ![x 0, x 1, x 2] l - O⟫)
    (ha : ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, r i l • (![x 0, x 1, x 2] l - O)) (P : ∀ i l, 0 < r i l) (i : Fin 3) :
    IsOuterNormal (Function.update x 6 O) (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] i) (-(![x 0, x 1, x 2] i - O)) := by
  have near : ∀ l, i ≠ l → ⟪-(![x 0, x 1, x 2] i - O), ![x 0, x 1, x 2] l - O⟫ = 0 := fun l h => by rw [inner_neg_left, hr i l h, neg_zero]
  have own : ⟪-(![x 0, x 1, x 2] i - O), ![x 0, x 1, x 2] i - O⟫ < 0 := by rw [inner_neg_left]; exact neg_neg_of_pos (W0 i)
  have far : ∀ l, ⟪-(![x 0, x 1, x 2] i - O), ![x 3, x 4, x 5] l - O⟫ < 0 := fun l => by
    rw [ha, inner_neg_left, inner_sum, Finset.sum_eq_single i (fun m _ hm => by rw [real_inner_smul_right, hr i m hm.symm, mul_zero]) (by simp), real_inner_smul_right]
    exact neg_neg_of_pos (mul_pos (P l i) (W0 i))
  have f3 := far 0
  have f4 := far 1
  have f5 := far 2
  have val : ∀ l, (l ∈ (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] : Fin 3 → Finset (Fin 7)) i → ⟪-(![x 0, x 1, x 2] i - O), Function.update x 6 O l - O⟫ = 0) ∧
      (l ∉ (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] : Fin 3 → Finset (Fin 7)) i → ⟪-(![x 0, x 1, x 2] i - O), Function.update x 6 O l - O⟫ < 0) := by
    have z : ∀ y : ℝ³, ⟪y, Function.update x 6 O 6 - O⟫ = 0 := fun y => by rw [Function.update_self, sub_self, inner_zero_right]
    have u : ∀ l : Fin 7, l ≠ 6 → Function.update x 6 O l = x l := fun l h => Function.update_of_ne h _ _
    intro l
    by_cases hl : l = 6
    · subst hl
      exact ⟨fun _ => z _, fun h => absurd ((by decide : ∀ i : Fin 3, (6 : Fin 7) ∈ (![{1, 2, 6}, {0, 2, 6}, {0, 1, 6}] : Fin 3 → Finset (Fin 7)) i) i) h⟩
    rw [u l hl]
    fin_cases i
    · have n1 := near 1 (by decide)
      have n2 := near 2 (by decide)
      fin_cases l
      exacts [⟨fun h => absurd h (by decide), fun _ => own⟩, ⟨fun _ => n1, fun h => absurd (by decide) h⟩, ⟨fun _ => n2, fun h => absurd (by decide) h⟩, ⟨fun h => absurd h (by decide), fun _ => f3⟩,
        ⟨fun h => absurd h (by decide), fun _ => f4⟩, ⟨fun h => absurd h (by decide), fun _ => f5⟩, absurd rfl hl]
    · have n1 := near 0 (by decide)
      have n2 := near 2 (by decide)
      fin_cases l
      exacts [⟨fun _ => n1, fun h => absurd (by decide) h⟩, ⟨fun h => absurd h (by decide), fun _ => own⟩, ⟨fun _ => n2, fun h => absurd (by decide) h⟩, ⟨fun h => absurd h (by decide), fun _ => f3⟩,
        ⟨fun h => absurd h (by decide), fun _ => f4⟩, ⟨fun h => absurd h (by decide), fun _ => f5⟩, absurd rfl hl]
    · have n1 := near 0 (by decide)
      have n2 := near 1 (by decide)
      fin_cases l
      exacts [⟨fun _ => n1, fun h => absurd (by decide) h⟩, ⟨fun _ => n2, fun h => absurd (by decide) h⟩, ⟨fun h => absurd h (by decide), fun _ => own⟩, ⟨fun h => absurd h (by decide), fun _ => f3⟩,
        ⟨fun h => absurd h (by decide), fun _ => f4⟩, ⟨fun h => absurd h (by decide), fun _ => f5⟩, absurd rfl hl]
  intro a ha j
  have h1 := (val a).1 ha
  rw [inner_sub_right] at h1
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · have h2 := (val j).1 hj
    rw [inner_sub_right] at h2; linarith
  · have h2 := (val j).2 hj
    rw [inner_sub_right] at h2; linarith

/-- The inequalities for a solid that is not locally Rupert. -/
theorem right_of_not {O : ℝ³} {τ : Fin 3 → ℝ} (h : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m)
    (hq : Coordinates x q) (B : ∀ i l, i ≠ l → q i l < 1) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (hr : ∀ l m, l ≠ m → ⟪![x 0, x 1, x 2] l - O, ![x 0, x 1, x 2] m - O⟫ = 0)
    (hv : x 6 - O = ∑ l, τ l • (![x 0, x 1, x 2] l - O)) (τ0 : ∀ l, 0 ≤ τ l) (F0 : ∑ l, τ l < 1) (ha : ∀ i, ![x 3, x 4, x 5] i - O = ∑ l, r i l • (![x 0, x 1, x 2] l - O)) :
    Right q r τ fun l => ⟪![x 0, x 1, x 2] l - O, ![x 0, x 1, x 2] l - O⟫ := by
  obtain ⟨t, f, g, H⟩ := exists_solid (MinimalityExtra.AcuteBase.nine_of_ten h) hq
  obtain ⟨R, -, off⟩ := tip_signs H
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ³, b = fun l => ![x 0, x 1, x 2] l - O := ⟨_, rfl⟩
  have eb : ∀ l, ![x 0, x 1, x 2] l - O = b l := fun l => by rw [hb]
  simp only [eb] at hr hv ha ⊢
  have e6 : ∀ l, ![x 0, x 1, x 2] l - x 6 = b l - (x 6 - O) := fun l => by rw [← eb]; abel
  have D := H.det_ne
  have W0 : ∀ l, 0 < ⟪b l, b l⟫ := fun l => by
    refine real_inner_self_pos.2 fun h0 => D ?_
    rw [show x 0 - x 6 = _ from e6 0, show x 1 - x 6 = _ from e6 1, show x 2 - x 6 = _ from e6 2, hv, Fin.sum_univ_three, det_shift]
    have : det3 (b 0) (b 1) (b 2) = 0 := by fin_cases l <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0; simp [det3, h0])
    rw [this, mul_zero]
  have co : ∀ i l, r i l = q i l - (∑ m, q i m - 1) * τ l := fun i l => by
    have e : ∑ m, r i m • b m = ∑ m, (q i m - (∑ m, q i m - 1) * τ m) • b m := by
      have := hq i
      simp only [e6] at this
      rw [← ha, show ![x 3, x 4, x 5] i - O = (![x 3, x 4, x 5] i - x 6) + (x 6 - O) by abel, this]
      simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, mul_smul, ← Finset.smul_sum, ← Finset.sum_smul, ← hv]
      module
    have e' := congrArg (⟪·, b l⟫) e
    simp only [sum_inner, real_inner_smul_left] at e'
    rw [Finset.sum_eq_single l (fun m _ hm => by rw [hr m l hm, mul_zero]) (by simp), Finset.sum_eq_single l (fun m _ hm => by rw [hr m l hm, mul_zero]) (by simp)] at e'
    exact mul_right_cancel₀ (W0 l).ne' e'
  refine ⟨R, W0, τ0, F0, B, off, co, fun i => ?_⟩
  have key : ∀ j k, i ≠ j → j ≠ k → i ≠ k → q k k / (∑ l, q k l - 1) ≤ q j j / (∑ l, q j l - 1) →
      r i k * (⟪b k, b k⟫ * (⟪b i, b i⟫ + ⟪b j, b j⟫) * τ k) ≤ (∑ l, r i l - 1 - r i k) * (⟪b i, b i⟫ * ⟪b j, b j⟫ * (1 - ∑ l, τ l + τ k)) := fun j k hij hjk hik le => by
    have A := altitude h hq B hN hij hjk hik le
    have d : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = b l - b m := fun l m => by rw [← eb, ← eb]; abel
    rw [d, d, e6, e6, show ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i = (![x 3, x 4, x 5] i - O) - b i by rw [← eb]; abel] at A
    exact row hr hv (ha i) hij hjk hik A
  obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
  rcases le_total (q k k / (∑ l, q k l - 1)) (q j j / (∑ l, q j l - 1)) with c | c
  · exact ⟨j, k, hij, hjk, hik, key j k hij hjk hik c⟩
  · exact ⟨k, j, hik, hjk.symm, hij, key k j hik hjk.symm hij c⟩

set_option maxRecDepth 4000 in
theorem _root_.MinimalityExtra.rightAngledSolidHasTheSameFacesForCoordinatesBelowOne : RightAngledSolidHasTheSameFacesForCoordinatesBelowOne := by
  intro x O τ q r h hq B hN hr hv τ0 F0 ha
  have H := right_of_not h hq B hN hr hv τ0 F0 ha
  have T := at_right_tip hr H.W0 ha H.positive
  refine ⟨fun i => ⟨sub_pos.1 (H.excess_pos i), H.tip_lt i⟩, fun i l => ⟨H.positive i l, H.lt_one⟩, ?_, fun s hs m hm => ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, T 0⟩, ⟨_, T 1⟩, ⟨_, T 2⟩⟩
  · have k : ∀ s ∈ ({{1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), 6 ∉ s ∧ (∃ i : Fin 3, ![3, 4, 5] i ∈ s) ∧ ∃ l : Fin 3, ![0, 1, 2] l ∉ s := by decide
    obtain ⟨h6, ⟨i, hi⟩, l, hl⟩ := k s hs
    have e1 : x (![3, 4, 5] i) = ![x 3, x 4, x 5] i := by fin_cases i <;> rfl
    have e2 : ∀ i : Fin 3, x (![0, 1, 2] i) = ![x 0, x 1, x 2] i := fun i => by fin_cases i <;> rfl
    have a : ⟪m, O⟫ < ⟪m, x (![3, 4, 5] i)⟫ := by
      refine RightAngledComparison.inside (B := ![x 0, x 1, x 2]) (r := r i) ?_ (H.positive i) (H.excess_pos i) (fun l => ?_) ⟨l, ?_⟩
      · rw [e1]; exact ha i
      · rw [← e2]; exact RightAngledComparison.le_of_mem hm hi _
      · rw [← e2]; exact (hm _ hi _).2 hl
    exact RightAngledComparison.replace hm h6 fun j hj => a.trans_le (RightAngledComparison.le_of_mem hm hj _)

/-- All conditions of the theorem can hold together, for a solid near the SeptopertM18 with a lower tip. Here `t l = 1 / 1000`. -/
theorem exampleLowerTip_conditions (h : SolidsAroundSeptopertClassicAreNotLocallyRupert) :
    (∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal RightAngledComparison.exampleLowerTip s m) ∧
    (∃ q : Fin 3 → Fin 3 → ℝ, (∀ i, ![RightAngledComparison.exampleLowerTip 3, RightAngledComparison.exampleLowerTip 4, RightAngledComparison.exampleLowerTip 5] i - RightAngledComparison.exampleLowerTip 6 =
      ∑ j, q i j • (![RightAngledComparison.exampleLowerTip 0, RightAngledComparison.exampleLowerTip 1, RightAngledComparison.exampleLowerTip 2] j - RightAngledComparison.exampleLowerTip 6)) ∧ ∀ i l, i ≠ l → q i l < 1) ∧
    ¬ IsLocallyRupert (Finset.univ.image RightAngledComparison.exampleLowerTip) ∧
    ∃ r : Fin 3 → Fin 3 → ℝ, ∀ i, ![RightAngledComparison.exampleLowerTip 3, RightAngledComparison.exampleLowerTip 4, RightAngledComparison.exampleLowerTip 5] i - !₂[1 / 999, 1 / 999, 1 / 999] =
      ∑ l, r i l • (![RightAngledComparison.exampleLowerTip 0, RightAngledComparison.exampleLowerTip 1, RightAngledComparison.exampleLowerTip 2] l - !₂[1 / 999, 1 / 999, 1 / 999]) := by
  have c := (RightAngledComparison.exampleLowerTip_nopert h).1
  refine ⟨?_, ⟨![![22 / 81, 64 / 81, 64 / 81], ![64 / 81, 22 / 81, 64 / 81], ![64 / 81, 64 / 81, 22 / 81]], fun i => ?_, fun i l k => ?_⟩, RightAngledComparison.exampleLowerTip_not_isLocallyRupert h,
    ![![21931 / 81000, 63931 / 81000, 63931 / 81000], ![63931 / 81000, 21931 / 81000, 63931 / 81000], ![63931 / 81000, 63931 / 81000, 21931 / 81000]], fun i => ?_⟩
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at c ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := c
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, RightAngledTipBounds.normal_of_values (-1) (-1) (-1) (149550 / 80919) fun j => ?_⟩
    fin_cases j <;> simp [RightAngledComparison.exampleLowerTip, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · ext l
    fin_cases i <;> fin_cases l <;> simp [RightAngledComparison.exampleLowerTip, Fin.sum_univ_three] <;> norm_num
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl k | norm_num
  · ext l
    fin_cases i <;> fin_cases l <;> simp [RightAngledComparison.exampleLowerTip, Fin.sum_univ_three] <;> norm_num

end MinimalityExtra.SameFaces
