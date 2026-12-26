module

public import MinimalityExtra.TipPiercing

/-!
# One right angle at the tip forces three

Proofs of `ProductsAtTheTipOfSolidThatIsNotLocallyRupertAreComparable`, `OneRightAngleAtTheTipForcesThree` and `AnglesAtTheTipAreAllRightOrAllObtuse`. The solid is the one of `MinimalityExtra/TipPiercing.lean`.

- `Solid.slide_aux`: the view along `(x 0 - x 6) - r (x 2 - x 6)`, tilted away from `x 1`. The outline is the tip, `x 1`, `x 3`, `x 2`.
- `Solid.comparable`: the inequality for the products at the tip.
- `Solid.right`: an angle that is not obtuse makes the next one not obtuse.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TipPiercing

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

/-- **A view in the plane of `x 0`, `x 2`, `x 6`.** The vertex `x 1` is higher than the tip and `x 2` is lower. -/
theorem Solid.slide_aux (H : Solid x q t f g) (hD : 0 < det3 (x 0 - x 6) (x 1 - x 6) (x 2 - x 6)) (hs : 1 < q 0 1 + q 0 2) {r : ℝ} (hr : 0 < r) (h1 : r * ⟪g 1, x 2 - x 6⟫ < ⟪g 1, x 0 - x 6⟫)
    (h2 : r < ⟪g 2, x 0 - x 6⟫) (h02 : ⟪x 0 - x 6, x 2 - x 6⟫ ≤ 0) (h : r * ⟪x 1 - x 6, x 2 - x 6⟫ < ⟪x 0 - x 6, x 1 - x 6⟫) : IsLocallyRupert (Finset.univ.image x) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5, e6⟩ := H.tip
  obtain ⟨⟨n0, -, -⟩, ⟨d0, -, -⟩, -⟩ := H.next
  have p00 := H.pos.1.1
  have hf : ⟪f 0, x 0 - x 6⟫ < 0 := by
    by_contra! k
    linarith [mul_nonneg p00.le k]
  have L : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 fun h => by have := H.nt2; rw [h, inner_zero_right] at this; norm_num at this
  have a : ∀ m : ℝ³, ⟪m, (x 0 - x 6) - r • (x 2 - x 6)⟫ = ⟪m, x 0 - x 6⟫ - r * ⟪m, x 2 - x 6⟫ := fun m => by rw [inner_sub_right, real_inner_smul_right]
  have hu : (x 0 - x 6) - r • (x 2 - x 6) ≠ 0 := fun h => by
    have := a (t 0)
    rw [h, inner_zero_right, H.nt0, e2] at this; norm_num at this
  have c1 : 0 < ⟪x 1 - x 6, (x 0 - x 6) - r • (x 2 - x 6)⟫ := by rw [a, real_inner_comm]; linarith
  have c2 : ⟪x 2 - x 6, (x 0 - x 6) - r • (x 2 - x 6)⟫ < 0 := by rw [a, real_inner_comm]; linarith [mul_pos hr L]
  have v0 : ⟪t 0, (x 0 - x 6) - r • (x 2 - x 6)⟫ < 0 := by rw [a, H.nt0, e2]; norm_num
  have v1 : ⟪t 1, (x 0 - x 6) - r • (x 2 - x 6)⟫ = 0 := by rw [a, e3, e4]; ring
  have v2 : 0 < ⟪t 2, (x 0 - x 6) - r • (x 2 - x 6)⟫ := by rw [a, e5, H.nt2]; linarith
  have w0 : ⟪f 0, (x 0 - x 6) - r • (x 2 - x 6)⟫ < 0 := by rw [a, n0]; linarith
  have w1 : 0 < ⟪g 1, (x 0 - x 6) - r • (x 2 - x 6)⟫ := by rw [a]; linarith
  have w2 : 0 < ⟪g 2, (x 0 - x 6) - r • (x 2 - x 6)⟫ := by rw [a, H.ng2]; linarith
  obtain ⟨-, k1, k2, -, -, -, k3, k4⟩ := H.sides hD ((x 0 - x 6) - r • (x 2 - x 6)) (-(x 1 - x 6))
  refine rim4 (v := -(x 1 - x 6)) H.injective hu 6 1 3 2 (by decide) (k3 (.inl v2) (.inl v0)) (k1 (.inl w1) (.inl w0)) (k2 (.inl w2) (.inl w0))
    (k4 (.inr ⟨v1, by rw [inner_neg_right, H.nt1]; norm_num⟩) (.inl v0)) ?_ ?_
  · rw [sub_self, inner_zero_left]
    intro k _ _ _
    linarith
  · rw [sub_self, inner_zero_left]
    intro _ _ k _
    linarith

theorem Solid.slide (H : Solid x q t f g) (h1 : 0 < ⟪g 1, x 0 - x 6⟫) (h2 : 0 < ⟪g 2, x 0 - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {r : ℝ} (hr : 0 < r)
    (r1 : r * ⟪g 1, x 2 - x 6⟫ < ⟪g 1, x 0 - x 6⟫) (r2 : r < ⟪g 2, x 0 - x 6⟫) : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ r * ⟪x 1 - x 6, x 2 - x 6⟫ := by
  by_contra! h
  have hs := H.one hN
  have h02 := (H.tip_view hs h1 h2 hN).2
  rcases lt_or_gt_of_ne H.det_ne with hD | hD
  · refine hN (of_neg (H.neg.slide_aux ?_ hs hr ?_ ?_ ?_ ?_))
    · simp only [neg_sub', det_neg]; linarith
    · simpa only [neg_sub', inner_neg_neg] using r1
    · simpa only [neg_sub', inner_neg_neg] using r2
    · simpa only [neg_sub', inner_neg_neg] using h02
    · simpa only [neg_sub', inner_neg_neg] using h
  · exact hN (H.slide_aux hD hs hr r1 r2 h02 h)

/-- The products at the tip are comparable. -/
theorem Solid.comparable (H : Solid x q t f g) (h1 : 0 < ⟪g 1, x 0 - x 6⟫) (h2 : 0 < ⟪g 2, x 0 - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) {r : ℝ} (hr : 0 ≤ r)
    (r1 : r * ⟪g 1, x 2 - x 6⟫ ≤ ⟪g 1, x 0 - x 6⟫) (r2 : r ≤ ⟪g 2, x 0 - x 6⟫) : ⟪x 0 - x 6, x 1 - x 6⟫ ≤ r * ⟪x 1 - x 6, x 2 - x 6⟫ := by
  -- all numbers `s * r` with `0 < s < 1` are allowed
  have key : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ⟪x 0 - x 6, x 1 - x 6⟫ ≤ s * r * ⟪x 1 - x 6, x 2 - x 6⟫ := fun s hs => by
    rcases hr.eq_or_lt with rfl | hr
    · rw [mul_zero, zero_mul]; exact (H.tip_view (H.one hN) h1 h2 hN).1
    · refine H.slide h1 h2 hN (mul_pos hs.1 hr) ?_ ?_
      · linarith [mul_le_mul_of_nonneg_left r1 hs.1.le, mul_pos (sub_pos.2 hs.2) h1]
      · linarith [mul_pos (sub_pos.2 hs.2) hr]
  have hc : ContinuousWithinAt (fun s : ℝ => s * r * ⟪x 1 - x 6, x 2 - x 6⟫) (Set.Ioo 0 1) 1 := by fun_prop
  have h1' : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
  have := ContinuousWithinAt.closure_le h1' (continuousWithinAt_const (b := ⟪x 0 - x 6, x 1 - x 6⟫)) hc key
  simpa only [one_mul] using this

/-- If the angle between the edges to `x 0` and `x 1` is not obtuse, then the angle between the edges to `x 1` and `x 2` is not obtuse. -/
theorem Solid.right (H : Solid x q t f g) (h1 : 0 < ⟪g 1, x 0 - x 6⟫) (h2 : 0 < ⟪g 2, x 0 - x 6⟫) (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h : 0 ≤ ⟪x 0 - x 6, x 1 - x 6⟫) :
    0 ≤ ⟪x 1 - x 6, x 2 - x 6⟫ := by
  obtain ⟨r, hr, r1, r2, -⟩ := small (B₁ := -⟪g 1, x 2 - x 6⟫) (B₂ := -1) (B₃ := 0) h1 h2 one_pos
  exact nonneg_of_mul_nonneg_right (h.trans (H.slide h1 h2 hN hr (by linarith) (by linarith))) hr

theorem Solid.right_all (H : Solid x q t f g) (b01 : 0 < ⟪g 0, x 1 - x 6⟫) (b10 : 0 < ⟪g 1, x 0 - x 6⟫) (b20 : 0 < ⟪g 2, x 0 - x 6⟫) (b21 : 0 < ⟪g 2, x 1 - x 6⟫)
    (hN : ¬ IsLocallyRupert (Finset.univ.image x)) (h : 0 ≤ ⟪x 0 - x 6, x 1 - x 6⟫) :
    ⟪x 0 - x 6, x 1 - x 6⟫ = 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ = 0 := by
  have a := H.tip_view (H.one hN) b10 b20 hN
  have b : ⟪x 1 - x 6, x 2 - x 6⟫ ≤ 0 := (H.swap.tip_view (H.swap.one (not_swap hN)) b01 b21 (not_swap hN)).2
  have c : 0 ≤ ⟪x 0 - x 6, x 2 - x 6⟫ := H.swap.right b01 b21 (not_swap hN) (h.trans_eq (real_inner_comm _ _))
  exact ⟨le_antisymm a.1 h, le_antisymm a.2 c, le_antisymm b (H.right b10 b20 hN h)⟩

theorem _root_.MinimalityExtra.productsAtTheTipOfSolidThatIsNotLocallyRupertAreComparable : ProductsAtTheTipOfSolidThatIsNotLocallyRupertAreComparable := by
  intro x m₁ m₂ r h hm₁ hm₂ p₁ p₂ hN hr r1 r2
  have h' : ∀ s ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x s m := by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h ⊢
    obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨a0, a1, a2, a3, a4, a5, a6, ⟨_, hm₁⟩, _, hm₂⟩
  obtain ⟨q, hq⟩ := exists_coordinates (x := x) fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid h' hq
  have c₁ : 0 < ⟪m₁, x 1 - x 6⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hm₁ 1 (by decide) 6).2 (by decide))
  have c₂ : 0 < ⟪m₂, x 2 - x 6⟫ := by rw [inner_sub_right]; exact sub_pos.2 ((hm₂ 2 (by decide) 6).2 (by decide))
  have K : Solid x q t f ![g 0, ⟪m₁, x 1 - x 6⟫⁻¹ • m₁, ⟪m₂, x 2 - x 6⟫⁻¹ • m₂] :=
    ⟨H.toCap, H.g0, scale hm₁ (inv_pos.2 c₁), scale hm₂ (inv_pos.2 c₂), H.ng0, (real_inner_smul_left _ _ _).trans (inv_mul_cancel₀ c₁.ne'), (real_inner_smul_left _ _ _).trans (inv_mul_cancel₀ c₂.ne')⟩
  refine K.comparable ?_ ?_ hN hr ?_ ?_
  · change 0 < ⟪_ • m₁, _⟫
    rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 c₁) p₁
  · change 0 < ⟪_ • m₂, _⟫
    rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 c₂) p₂
  · change r * ⟪_ • m₁, _⟫ ≤ ⟪_ • m₁, _⟫
    rw [real_inner_smul_left, real_inner_smul_left, mul_left_comm]; exact mul_le_mul_of_nonneg_left r1 (inv_pos.2 c₁).le
  · change r ≤ ⟪_ • m₂, _⟫
    rw [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ c₂]; exact r2

theorem _root_.MinimalityExtra.oneRightAngleAtTheTipForcesThree : OneRightAngleAtTheTipForcesThree := by
  intro x h h0 h1 h2 hN
  obtain ⟨q, hq⟩ := exists_coordinates (x := x) fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  exact H.right_all (h0 _ H.g0) (h1 _ H.g1) (h2 _ H.g2).1 (h2 _ H.g2).2 hN

theorem _root_.MinimalityExtra.anglesAtTheTipAreAllRightOrAllObtuse : AnglesAtTheTipAreAllRightOrAllObtuse := by
  intro x h hp hN
  obtain ⟨q, hq⟩ := exists_coordinates (x := x) fun s hs => h s (by simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; tauto)
  obtain ⟨t, f, g, H⟩ := exists_solid h hq
  have P := H.positive hp
  have a := H.right_all P.b01 P.b10 P.b20 P.b21 hN
  have b : 0 ≤ ⟪x 1 - x 6, x 2 - x 6⟫ → ⟪x 1 - x 6, x 2 - x 6⟫ = 0 ∧ ⟪x 1 - x 6, x 0 - x 6⟫ = 0 ∧ ⟪x 2 - x 6, x 0 - x 6⟫ = 0 :=
    H.cycle.right_all P.cycle.b01 P.cycle.b10 P.cycle.b20 P.cycle.b21 (not_cycle hN)
  have c : 0 ≤ ⟪x 2 - x 6, x 0 - x 6⟫ → ⟪x 2 - x 6, x 0 - x 6⟫ = 0 ∧ ⟪x 2 - x 6, x 1 - x 6⟫ = 0 ∧ ⟪x 0 - x 6, x 1 - x 6⟫ = 0 :=
    H.cycle.cycle.right_all P.cycle.cycle.b01 P.cycle.cycle.b10 P.cycle.cycle.b20 P.cycle.cycle.b21 (not_cycle (not_cycle hN))
  rw [real_inner_comm (x 0 - x 6) (x 1 - x 6), real_inner_comm (x 0 - x 6) (x 2 - x 6)] at b
  rw [real_inner_comm (x 0 - x 6) (x 2 - x 6), real_inner_comm (x 1 - x 6) (x 2 - x 6)] at c
  have all : ∀ C : ℝ → Prop, C ⟪x 0 - x 6, x 1 - x 6⟫ → C ⟪x 0 - x 6, x 2 - x 6⟫ → C ⟪x 1 - x 6, x 2 - x 6⟫ →
      ∀ i j, i ≠ j → C ⟪![x 0, x 1, x 2] i - x 6, ![x 0, x 1, x 2] j - x 6⟫ := fun C k1 k2 k3 i j hij => by
    fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact k1
    | exact k2
    | exact k3
    | (rw [real_inner_comm]; first | exact k1 | exact k2 | exact k3)
  by_cases k : ⟪x 0 - x 6, x 1 - x 6⟫ < 0 ∧ ⟪x 0 - x 6, x 2 - x 6⟫ < 0 ∧ ⟪x 1 - x 6, x 2 - x 6⟫ < 0
  · exact .inr (all (· < 0) k.1 k.2.1 k.2.2)
  · refine .inl ?_
    have e : 0 ≤ ⟪x 0 - x 6, x 1 - x 6⟫ := by
      by_contra! k0
      by_cases k1 : 0 ≤ ⟪x 0 - x 6, x 2 - x 6⟫
      · exact k0.ne (c k1).2.2
      · by_cases k2 : 0 ≤ ⟪x 1 - x 6, x 2 - x 6⟫
        · exact k0.ne (b k2).2.1
        · exact k ⟨k0, not_le.1 k1, not_le.1 k2⟩
    exact all (· = 0) (a e).1 (a e).2.1 (a e).2.2

end MinimalityExtra.TipPiercing
