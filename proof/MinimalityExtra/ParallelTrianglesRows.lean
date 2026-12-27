module

public import MinimalityExtra.ParallelTrianglesPassages

/-!
# Two parallel triangles and a tip: all necessary conditions from views with one hill

The solid is `ParallelTriangles.solid a b c h₀ h₁ h₂ m`. The three products of `a`, `b`, `c` are `-t`, and `W₀ = ‖a‖² + t`, `W₁ = ‖b‖² + t`, `W₂ = ‖c‖² + t`.
All coordinates of a direction `α a + β b + γ c` are scaled so that `α + β + γ = R`, with `R = h₀ + h₁ + h₂ - m - 1`.

- `quad_row`: directions with an outline of four vertices `a`, `b`, `H - m a`, `c`. If there is no view with one hill, then `a` is the highest of `a`, `b`, `c`.
- `corner_row`: directions with the outline `0`, `a`, `H - m c`, `H - m a`, `c`, close to the direction where `b` and `H - m c` are at the same place.
- `equal_products`, `order_of_not_isRupert`: the first necessary conditions.
- `Rows`: all the conditions together. They hold for every solid that is not Rupert (`rows_of_not_isRupert`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Filter

namespace MinimalityExtra.ParallelTriangles

open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)

variable {a b c : ℝ³} {h₀ h₁ h₂ m t : ℝ}

/-! ## Reversal, equal products, and the order of the lengths -/

theorem solid_reverse (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : solid c b a h₂ h₁ h₀ m = solid a b c h₀ h₁ h₂ m := by
  rw [solid_rotate a c b, ← solid_swap, solid_rotate, solid_rotate]

/-- **No one hill: the products are equal and not positive, and `m ≥ 1 / 2`.** -/
theorem equal_products (hdet : det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    1 / 2 ≤ m ∧ ∃ t : ℝ, 0 ≤ t ∧ ⟪a, b⟫ = -t ∧ ⟪b, c⟫ = -t ∧ ⟪a, c⟫ = -t := by
  have M : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → Minimality.det3 a b c ≠ 0 :=
    fun h h' => h (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith only [h'])
  have hm2 : 1 / 2 ≤ m := by by_contra! h; exact hN (isRupert_of_small hdet hm h h0 h1 h2)
  have A : ∀ {a b c : ℝ³} {h₀ h₁ h₂ : ℝ}, det3 a b c ≠ 0 → m < h₀ → m < h₁ → m < h₂ → h₀ < 1 → h₂ < 1 → ¬ IsRupert (solid a b c h₀ h₁ h₂ m) → ⟪a, b⟫ ≤ 0 := by
    intro a b c h₀ h₁ h₂ hd h0 h1 h2 h0' h2' hN
    by_contra! h
    exact hN (isLocallyRupert_of_acute (M hd) hm h0 h1 h2 h0' h2' (by linarith) h).isRupert
  have hbc := det3_rotate hdet
  have hca := det3_rotate hbc
  have N1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have N2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have a1 := A hdet h0 h1 h2 h0' h2' hN
  have a2 := A hbc h1 h2 h0 h1' h0' N1
  have a3 := A hca h2 h0 h1 h2' h1' N2
  have B : ∀ {a b c : ℝ³} {h₀ h₁ h₂ : ℝ}, det3 a b c ≠ 0 → m < h₀ → m < h₁ → m < h₂ → ⟪a, b⟫ ≤ 0 → ¬ IsRupert (solid a b c h₀ h₁ h₂ m) →
      ⟪b, c⟫ ≤ ⟪a, c⟫ := by
    intro a b c h₀ h₁ h₂ hd h0 h1 h2 hp hN
    by_contra! h
    have ha : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun h => hd (by rw [h]; simp [det3])
    refine hN (isLocallyRupert_of_not_perp (M hd) hm h0 h1 h2 (by linarith) (by rw [inner_sub_right]; linarith) ?_).isRupert
    rw [inner_sub_right, real_inner_comm, real_inner_comm b c]; linarith
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm b c
  have s3 := real_inner_comm a c
  have b1 := B hdet h0 h1 h2 a1 hN
  have b2 := B hbc h1 h2 h0 a2 N1
  have b3 := B hca h2 h0 h1 a3 N2
  exact ⟨hm2, -⟪a, b⟫, by linarith, by linarith, by linarith, by linarith⟩

/-- Without a passage by a reflection, the longer vector has the smaller coefficient. -/
theorem order_of_not_isRupert (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂)
    (h0' : h₀ < 1) (h2' : h₂ < 1) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) (hab : ‖a‖ ≤ ‖b‖) (hne : ‖a‖ ≠ ‖b‖ ∨ h₀ ≠ h₁) :
    (h₀ + h₁ - m) * (‖b‖ ^ 2 - ‖a‖ ^ 2) < (h₀ - h₁) * ‖b - a‖ ^ 2 := by
  by_contra! h
  exact hN (isRupert_of_reflection hdet hc hab hm h0 h1 h2 h0' h2' h hne)

/-! ## An outline with four vertices -/

theorem quad_outline (hD : 0 < Minimality.det3 a b c) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h1' : h₁ < 1) (h2' : h₂ < 1)
    {α β γ : ℝ} (hs : α + β + γ = h₀ + h₁ + h₂ - m - 1) (hβ : 0 < β) (hγ : 0 < γ) (g1 : β < h₁ - m) (g2 : γ < h₂ - m) (v₂ : ℝ³) (p : ZMod 4)
    (r : ZMod 4 → ℝ³) (hr : r = ![(1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c, (h₀ - m) • a + h₁ • b + h₂ • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, α • a + β • b + γ • c⟫ ⟪r (i - 1) - r i, c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, α • a + β • b + γ • c⟫ ⟪r (i + 1) - r i, c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  obtain rfl : α = h₀ + h₁ + h₂ - m - 1 - β - γ := by linarith only [hs]
  have hR : 0 < h₀ + h₁ + h₂ - m - 1 := by linarith
  have m0 : 0 < m := by linarith
  have z0 := sub_pos.2 h0
  have z1 := sub_pos.2 h1
  have z2 := sub_pos.2 h2
  have r1 := sub_pos.2 h1'
  have r2 := sub_pos.2 h2'
  have p1 := sub_pos.2 g1
  have p2 := sub_pos.2 g2
  have hαz : 0 < h₀ + h₁ + h₂ - m - 1 - β - γ - (h₀ - m) := by linarith
  have hα : 0 < h₀ + h₁ + h₂ - m - 1 - β - γ := by linarith
  have hu : (h₀ + h₁ + h₂ - m - 1 - β - γ) • a + β • b + γ • c ≠ 0 := by
    have := ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 0) (x₁ := h₀ + h₁ + h₂ - m - 1 - β - γ) (y₁ := β) (z₁ := γ) (.inl (by linarith))
    simpa only [zero_smul, add_zero] using this
  have dv := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ (h₀ + h₁ + h₂ - m - 1 - β - γ) β γ)
  have a1 := mul_pos hR p1
  have a2 := mul_pos hR p2
  have a3 := mul_pos hR m0
  have a4 := mul_pos hR hαz
  have a5 := mul_pos (m0.trans h1) hαz
  have a6 := mul_pos (m0.trans h2) hαz
  have a7 := mul_pos z0 p1
  have a8 := mul_pos z0 p2
  have a9 := mul_pos z0 m0
  have b1 := mul_pos m0 a1
  have b2 := mul_pos m0 a2
  have b3 := mul_pos m0 a3
  have c1 := mul_pos (mul_pos m0 r1) hα
  have c2 := mul_pos (mul_pos m0 r1) hγ
  have c3 := mul_pos (mul_pos m0 (m0.trans h2)) hβ
  have c4 := mul_pos (mul_pos m0 z0) hβ
  have d1 := mul_pos (mul_pos m0 r2) hα
  have d2 := mul_pos (mul_pos m0 r2) hβ
  have d3 := mul_pos (mul_pos m0 (m0.trans h1)) hγ
  have d4 := mul_pos (mul_pos m0 z0) hγ
  refine hasInwardMotion_of_lexView _ _ c v₂ hu (k := 4) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid']
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, c1, c2, c3, c4, d1, d2, d3, d4, hR, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, c1, c2, c3, c4, d1, d2, d3, d4, hR, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · exact absurd h (hne 3)
    · exact absurd h (hne 2)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, c1, c2, c3, c4, d1, d2, d3, d4, hR, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, c1, c2, c3, c4, d1, d2, d3, d4, hR, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)

theorem quad_aux (hD : 0 < Minimality.det3 a b c) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h1' : h₁ < 1) (h2' : h₂ < 1)
    {α β γ : ℝ} (hs : α + β + γ = h₀ + h₁ + h₂ - m - 1) (hβ : 0 < β) (hγ : 0 < γ) (g1 : β < h₁ - m) (g2 : γ < h₂ - m)
    (hI : ⟪a, α • a + β • b + γ • c⟫ < ⟪b, α • a + β • b + γ • c⟫) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  set u := α • a + β • b + γ • c with hu
  -- the diagonal from `a` to the vertex opposite `a` is in front of the diagonal from `b` to `c`
  have key : (α - (h₀ - m)) * ⟪a, u⟫ + ((h₀ - m) * ⟪a, u⟫ + h₁ * ⟪b, u⟫ + h₂ * ⟪c, u⟫) = (h₁ - β) * ⟪b, u⟫ + (h₂ - γ) * ⟪c, u⟫ + ⟪u, u⟫ := by
    have e : ⟪u, u⟫ = α * ⟪a, u⟫ + β * ⟪b, u⟫ + γ * ⟪c, u⟫ := by
      nth_rewrite 1 [hu]
      simp only [inner_add_left, real_inner_smul_left]
    rw [e]; ring
  have hα : 0 < α - (h₀ - m) := by linarith only [hm, hs, g1, g2]
  have hu0 : 0 < ⟪u, u⟫ := by
    refine real_inner_self_pos.2 ?_
    have := ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 0) (x₁ := α) (y₁ := β) (z₁ := γ) (.inl (by linarith))
    simpa only [zero_smul, add_zero] using this
  obtain ⟨P, hP⟩ : ∃ P, P = (h₀ - m) * ⟪a, u⟫ + h₁ * ⟪b, u⟫ + h₂ * ⟪c, u⟫ := ⟨_, rfl⟩
  rw [← hP] at key
  let X := (h₀ - m) • a + h₁ • b + h₂ • c
  by_cases hPK : ⟪c, u⟫ < P ∨ ⟪c, u⟫ < ⟪a, u⟫
  · -- `c` and `a` have higher neighbors
    have k0 : ∀ w : ℝ³, LexPos3 ⟪((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), u⟫ ⟪((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), c⟫
          ⟪((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), w⟫ ∨
        LexPos3 ⟪((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), u⟫ ⟪((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), c⟫
          ⟪((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c), w⟫ := by
      intro w
      rcases hPK with h | h
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    rcases lex_total (ne_of_coord hD (x₀ := 0) (y₀ := 1) (z₀ := 0) (x₁ := h₀ - m) (y₁ := h₁) (z₁ := h₂) (.inl (by linarith))) u c with k | k
    · refine quad_outline hD hm h0 h1 h2 h1' h2' hs hβ hγ g1 g2 (((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi
      · exact k0 _
    · refine quad_outline hD hm h0 h1 h2 h1' h2' hs hβ hγ g1 g2 (((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)) 1 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
      · exact k0 _
  · obtain ⟨n1, n2⟩ := not_or.1 hPK
    have n1 := not_lt.1 n1
    have n2 := not_lt.1 n2
    have hPJ : ⟪b, u⟫ < P := by
      by_contra! h
      have e1 := mul_nonneg (show 0 ≤ h₁ - β by linarith) (show 0 ≤ ⟪b, u⟫ - max ⟪a, u⟫ P by linarith [max_le hI.le h])
      have e2 := mul_nonneg (show 0 ≤ h₂ - γ by linarith) (show 0 ≤ ⟪c, u⟫ - max ⟪a, u⟫ P by linarith [max_le n2 n1])
      have e3 := mul_nonneg hα.le (show 0 ≤ max ⟪a, u⟫ P - ⟪a, u⟫ by linarith [le_max_left ⟪a, u⟫ P])
      have e4 := le_max_right ⟪a, u⟫ P
      have e5 : (h₁ - β + (h₂ - γ)) * max ⟪a, u⟫ P = (α - (h₀ - m) + 1) * max ⟪a, u⟫ P := by congr 1; linarith only [hs]
      linarith
    rcases lex_total (ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 1) (x₁ := h₀ - m) (y₁ := h₁) (z₁ := h₂) (.inl (by linarith))) u c with k | k
    · refine quad_outline hD hm h0 h1 h2 h1' h2' hs hβ hγ g1 g2 (((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
    · refine quad_outline hD hm h0 h1 h2 h1' h2' hs hβ hγ g1 g2 (((h₀ - m) • a + h₁ • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 3 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi

/-- The heights of `a`, `b`, `c` in the direction `α a + β b + γ c`. -/
theorem heights (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (α β γ : ℝ) :
    ⟪a, α • a + β • b + γ • c⟫ = α * (‖a‖ ^ 2 + t) - t * (α + β + γ) ∧ ⟪b, α • a + β • b + γ • c⟫ = β * (‖b‖ ^ 2 + t) - t * (α + β + γ) ∧
    ⟪c, α • a + β • b + γ • c⟫ = γ * (‖c‖ ^ 2 + t) - t * (α + β + γ) := by
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hab, hbc, hac, ba, ca, cb]
  refine ⟨by ring, by ring, by ring⟩

/-- **The first row.** Look along `α a + β b + γ c` with `β` a little smaller than `h₁ - m` and `γ` a little smaller than `h₂ - m`. If `b` is higher than `a`, then there is only one hill, because the diagonal
from `a` is in front of the diagonal from `b` to `c`. The sign of `t` plays no role. -/
theorem quad_row (hD : Minimality.det3 a b c ≠ 0) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hN : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m)) :
    (h₁ - m) * (‖b‖ ^ 2 + t) ≤ (h₀ + m - 1) * (‖a‖ ^ 2 + t) := by
  by_contra! h
  refine hN ?_
  have hc : ContinuousAt (fun e : ℝ => (h₁ - m - e) * (‖b‖ ^ 2 + t) - (h₀ + m - 1 + 2 * e) * (‖a‖ ^ 2 + t)) 0 := by fun_prop
  have ev : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < (h₁ - m - e) * (‖b‖ ^ 2 + t) - (h₀ + m - 1 + 2 * e) * (‖a‖ ^ 2 + t) :=
    (hc.eventually (lt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e, he, he0, he1⟩ := (ev.and (Ioo_mem_nhdsGT (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))).exists
  have he2 := lt_min_iff.1 he1
  have hs : h₀ + m - 1 + 2 * e + (h₁ - m - e) + (h₂ - m - e) = h₀ + h₁ + h₂ - m - 1 := by ring
  rcases lt_or_gt_of_ne hD with hd | hd
  · refine isLocallyRupert_of_neg (quad_aux (by rw [det_neg]; linarith only [hd]) hm h0 h1 h2 h1' h2' hs (by linarith)
      (by linarith only [he2]) (by linarith) (by linarith) ?_)
    obtain ⟨k1, k2, -⟩ := heights (a := -a) (b := -b) (c := -c) (t := t) (by rw [inner_neg_neg, hab]) (by rw [inner_neg_neg, hbc]) (by rw [inner_neg_neg, hac])
      (h₀ + m - 1 + 2 * e) (h₁ - m - e) (h₂ - m - e)
    rw [k1, k2, norm_neg, norm_neg]; linarith only [he]
  · refine quad_aux hd hm h0 h1 h2 h1' h2' hs (by linarith) (by linarith) (by linarith) (by linarith) ?_
    obtain ⟨k1, k2, -⟩ := heights hab hbc hac (h₀ + m - 1 + 2 * e) (h₁ - m - e) (h₂ - m - e)
    rw [k1, k2]; linarith

/-! ## A doubled corner -/

theorem corner_outline (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hR : 1 + m < h₀ + h₁ + h₂) {α β γ : ℝ} (hs : α + β + γ = h₀ + h₁ + h₂ - m - 1) (gβ : β < -(1 - h₁)) (gγ : h₂ - m < γ) (gα : h₀ - m < α) (hα : 0 < α)
    (v₂ : ℝ³) (p : ZMod 5)
    (r : ZMod 5 → ℝ³) (hr : r = ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, h₀ • a + h₁ • b + (h₂ - m) • c,
      (h₀ - m) • a + h₁ • b + h₂ • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, α • a + β • b + γ • c⟫ ⟪r (i - 1) - r i, c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, α • a + β • b + γ • c⟫ ⟪r (i + 1) - r i, c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  obtain rfl : α = h₀ + h₁ + h₂ - m - 1 - β - γ := by linarith only [hs]
  have R0 : 0 < h₀ + h₁ + h₂ - m - 1 := by linarith
  have z1 := sub_pos.2 h1
  have z2 := sub_pos.2 h2
  have r0 := sub_pos.2 h0'
  have r2 := sub_pos.2 h2'
  have p0 := sub_pos.2 gα
  have p1 := sub_pos.2 gβ
  have p2 := sub_pos.2 gγ
  have hγ : 0 < γ := by linarith
  have hβ : 0 < -β := by linarith
  have h1p := hm.trans h1
  have h0p := hm.trans h0
  have h2p := hm.trans h2
  have hu : (h₀ + h₁ + h₂ - m - 1 - β - γ) • a + β • b + γ • c ≠ 0 := by
    have := ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 0) (x₁ := h₀ + h₁ + h₂ - m - 1 - β - γ) (y₁ := β) (z₁ := γ) (.inl (by linarith))
    simpa only [zero_smul, add_zero] using this
  have dv := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ (h₀ + h₁ + h₂ - m - 1 - β - γ) β γ)
  have a1 := mul_pos h1p hγ
  have a2 := mul_pos z2 hβ
  have a3 := mul_pos h2p hβ
  have a4 := mul_pos z1 hγ
  have a5 := mul_pos h1p hα
  have a6 := mul_pos h0p hβ
  have a7 := mul_pos z1 hα
  have a8 := mul_pos hm hβ
  have a9 := mul_pos (sub_pos.2 h0) hβ
  have b1 := mul_pos R0 h1p
  have b2 := mul_pos R0 hβ
  have b3 := mul_pos R0 p2
  have b4 := mul_pos R0 p0
  have b5 := mul_pos hm b1
  have b6 := mul_pos hm b2
  have b7 := mul_pos (mul_pos hm R0) hα
  have b8 := mul_pos (mul_pos hm R0) r0
  have b9 := mul_pos (mul_pos hm R0) p1
  have b10 := mul_pos (mul_pos hm R0) hm
  have b11 := mul_pos (mul_pos hm R0) hγ
  have b12 := mul_pos (mul_pos hm R0) r2
  refine hasInwardMotion_of_lexView _ _ c v₂ hu (k := 5) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid']
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hα, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hα, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, hα, hβ, hγ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)

theorem corner_aux (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hR : 1 + m < h₀ + h₁ + h₂) {α β γ : ℝ} (hs : α + β + γ = h₀ + h₁ + h₂ - m - 1) (gβ : β < -(1 - h₁)) (gγ : h₂ - m < γ) (gα : h₀ - m < α) (hα : 0 < α)
    (hI : 0 < ⟪a, α • a + β • b + γ • c⟫) (hIJ : ⟪c, α • a + β • b + γ • c⟫ < ⟪a, α • a + β • b + γ • c⟫)
    (hP : ⟪c, α • a + β • b + γ • c⟫ < (h₀ - m) * ⟪a, α • a + β • b + γ • c⟫ + h₁ * ⟪b, α • a + β • b + γ • c⟫ + h₂ * ⟪c, α • a + β • b + γ • c⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  have hmI := mul_pos hm (sub_pos.2 hIJ)
  rcases lex_total (ne_of_coord hD (x₀ := 1) (y₀ := 0) (z₀ := 0) (x₁ := h₀) (y₁ := h₁) (z₁ := h₂ - m) (.inr (.inr (by linarith)))) (α • a + β • b + γ • c) c with k | k
  · refine corner_outline hD hm h0 h1 h2 h0' h1' h2' hR hs gβ gγ gα hα ((h₀ • a + h₁ • b + (h₂ - m) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inr k
    · exact absurd rfl hi
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
  · refine corner_outline hD hm h0 h1 h2 h0' h1' h2' hR hs gβ gγ gα hα ((h₀ • a + h₁ • b + (h₂ - m) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 1 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact absurd rfl hi
    · exact .inl k
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))

/-- **The third row.** In the direction from `b` to `H - m c` these two vertices are at the same place, and the outline is `0`, `a`, this double corner, `H - m a`, `c`. A small tilt hides `b`.
If `H - m a` is higher than `c`, then one of the neighbors `a`, `H - m c` is the only peak. The hypotheses `hI`, `hIJ` say that `a` is higher than `0` and `c`. -/
theorem corner_row (hD : Minimality.det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hR : 1 + m < h₀ + h₁ + h₂) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t)
    (hI : t * (h₀ + h₁ + h₂ - m - 1) < h₀ * (‖a‖ ^ 2 + t)) (hIJ : (h₂ - m) * (‖c‖ ^ 2 + t) < h₀ * (‖a‖ ^ 2 + t))
    (hN : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m)) :
    h₀ * (h₀ - m) * (‖a‖ ^ 2 + t) ≤ (1 - h₂) * (h₂ - m) * (‖c‖ ^ 2 + t) + h₁ * (1 - h₁) * (‖b‖ ^ 2 + t) + t * (h₀ + h₁ + h₂ - m - 1) ^ 2 := by
  by_contra! h
  refine hN ?_
  obtain ⟨R, hRd⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  rw [← hRd] at hI h
  obtain ⟨A, hA⟩ : ∃ A, A = ‖a‖ ^ 2 + t := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖b‖ ^ 2 + t := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ‖c‖ ^ 2 + t := ⟨_, rfl⟩
  rw [← hA] at hI hIJ h
  rw [← hC] at hIJ h
  rw [← hB] at h
  have c1 : ContinuousAt (fun e : ℝ => h₀ * A - (h₂ - m + e) * C) 0 := by fun_prop
  have c2 : ContinuousAt (fun e : ℝ => (h₀ - m) * (h₀ * A - t * R) + h₁ * ((-(1 - h₁) - e) * B - t * R) + h₂ * ((h₂ - m + e) * C - t * R) - ((h₂ - m + e) * C - t * R)) 0 := by fun_prop
  have e1 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < h₀ * A - (h₂ - m + e) * C := (c1.eventually (lt_mem_nhds (by simpa using hIJ))).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < (h₀ - m) * (h₀ * A - t * R) + h₁ * ((-(1 - h₁) - e) * B - t * R) + h₂ * ((h₂ - m + e) * C - t * R) - ((h₂ - m + e) * C - t * R) := by
    refine (c2.eventually (lt_mem_nhds ?_)).filter_mono nhdsWithin_le_nhds
    have : (h₀ - m) * (h₀ * A - t * R) + h₁ * ((-(1 - h₁) - 0) * B - t * R) + h₂ * ((h₂ - m + 0) * C - t * R) - ((h₂ - m + 0) * C - t * R) =
        h₀ * (h₀ - m) * A - ((1 - h₂) * (h₂ - m) * C + h₁ * (1 - h₁) * B + t * R ^ 2) := by rw [hRd]; ring
    refine (sub_pos.2 h).trans_eq this.symm
  obtain ⟨e, ⟨k1, k2⟩, he⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have he : 0 < e := he
  have hs : h₀ + (-(1 - h₁) - e) + (h₂ - m + e) = h₀ + h₁ + h₂ - m - 1 := by ring
  rcases lt_or_gt_of_ne hD with hd | hd
  · obtain ⟨q1, q2, q3⟩ := heights (a := -a) (b := -b) (c := -c) (t := t) (by rw [inner_neg_neg, hab]) (by rw [inner_neg_neg, hbc]) (by rw [inner_neg_neg, hac])
      h₀ (-(1 - h₁) - e) (h₂ - m + e)
    rw [hs, ← hRd, norm_neg] at q1 q2 q3
    rw [← hA] at q1; rw [← hB] at q2; rw [← hC] at q3
    refine isLocallyRupert_of_neg (corner_aux (by rw [det_neg]; linarith) hm h0 h1 h2 h0' h1' h2' hR hs (by linarith) (by linarith)
      (by linarith only [hm]) (by linarith) ?_ ?_ ?_)
    · rw [q1]; linarith
    · rw [q1, q3]; linarith
    · rw [q1, q2, q3]; linarith
  · obtain ⟨q1, q2, q3⟩ := heights hab hbc hac h₀ (-(1 - h₁) - e) (h₂ - m + e)
    rw [hs, ← hRd] at q1 q2 q3
    rw [← hA] at q1; rw [← hB] at q2; rw [← hC] at q3
    refine corner_aux hd hm h0 h1 h2 h0' h1' h2' hR hs (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_ ?_
    · rw [q1]; linarith
    · rw [q1, q3]; linarith
    · rw [q1, q2, q3]; linarith

/-! ## All rows together -/

/-- The conditions for one order of the three indices. The numbers `Wᵢ` are the squared lengths plus `t`. -/
structure OrderedRows (h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ) : Prop where
  /-- From the outline with four vertices. -/
  q : (h₁ - m) * W₁ ≤ (h₀ + m - 1) * W₀
  /-- From the tie of the depths of `a` and `b`. -/
  k : t * (h₀ + h₁ + h₂ - m - 1) * (W₀ + W₁) ≤ (h₀ + h₁ - m - 1) * (W₀ * W₁)
  /-- From the doubled corner. -/
  e : h₀ * (h₀ - m) * W₀ ≤ (1 - h₁) * (h₁ - m) * W₁ + h₂ * (1 - h₂) * W₂ + t * (h₀ + h₁ + h₂ - m - 1) ^ 2
  /-- From the reflection: the longer vector has the smaller coefficient. -/
  o : W₀ < W₁ → (h₀ + h₁ - m) * (W₁ - W₀) < (h₀ - h₁) * (W₀ + W₁)
  /-- From the reflection: equal lengths have equal coefficients. -/
  o' : W₀ = W₁ → h₀ = h₁

/-- All the necessary conditions, for all six orders of the indices. -/
structure Rows (h₀ h₁ h₂ m t W₀ W₁ W₂ : ℝ) : Prop where
  hm : 1 / 2 ≤ m
  l0 : m < h₀
  l1 : m < h₁
  l2 : m < h₂
  u0 : h₀ < 1
  u1 : h₁ < 1
  u2 : h₂ < 1
  hR : 1 + m < h₀ + h₁ + h₂
  ht : 0 ≤ t
  w0 : t < W₀
  w1 : t < W₁
  w2 : t < W₂
  r012 : OrderedRows h₀ h₁ h₂ m t W₀ W₁ W₂
  r021 : OrderedRows h₀ h₂ h₁ m t W₀ W₂ W₁
  r102 : OrderedRows h₁ h₀ h₂ m t W₁ W₀ W₂
  r120 : OrderedRows h₁ h₂ h₀ m t W₁ W₂ W₀
  r201 : OrderedRows h₂ h₀ h₁ m t W₂ W₀ W₁
  r210 : OrderedRows h₂ h₁ h₀ m t W₂ W₁ W₀

/-- The first row gives the outline that the second one needs. -/
theorem tie_row (hdet : det3 a b c ≠ 0) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1) (ht : 0 ≤ t)
    (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hN : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m)) :
    t * (h₀ + h₁ + h₂ - m - 1) * (‖a‖ ^ 2 + t + (‖b‖ ^ 2 + t)) ≤ (h₀ + h₁ - m - 1) * ((‖a‖ ^ 2 + t) * (‖b‖ ^ 2 + t)) := by
  have hD : Minimality.det3 a b c ≠ 0 := fun h' => hdet (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith only [h'])
  have hD' : Minimality.det3 b a c ≠ 0 := fun h' => hD (by simp only [Minimality.det3_expand] at h' ⊢; linarith)
  have q1 := quad_row hD hm h0 h1 h2 h1' h2' hab hbc hac hN
  have q2 := quad_row hD' hm h1 h0 h2 h0' h2' (by rw [real_inner_comm, hab]) hac hbc (by rwa [solid_swap])
  have hsq := sq_lt hdet hab
  have ha : 0 < ‖a‖ ^ 2 := by by_contra! h; nlinarith only [hsq, h, sq_nonneg ‖b‖, sq_nonneg t]
  have hb : 0 < ‖b‖ ^ 2 := by by_contra! h; nlinarith only [hsq, h, sq_nonneg ‖a‖, sq_nonneg t]
  have e1 := mul_pos (sub_pos.2 h2) (show 0 < ‖a‖ ^ 2 + t by linarith)
  have e2 := mul_pos (sub_pos.2 h2) (show 0 < ‖b‖ ^ 2 + t by linarith)
  by_contra! hK
  exact hN (isLocallyRupert_of_tie hD (by linarith) h0 h1 h2 h2' ht hab hbc hac rfl rfl (by linarith) (by linarith) hK)

/-- The conditions for one order of the indices. -/
theorem orderedRows_of_not_isRupert (hdet : det3 a b c ≠ 0) (hm : 1 / 2 ≤ m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (ht : 0 ≤ t) (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    OrderedRows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t) := by
  have hNl : ¬ IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := fun h => hN h.isRupert
  have hD : Minimality.det3 a b c ≠ 0 := fun h' => hdet (by simp only [Minimality.det3_expand] at h'; simp only [det3]; linarith only [h'])
  have hba : ‖b - a‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * t := by rw [norm_sub_sq_real, real_inner_comm, hab]; ring
  have hc : ⟪a, c⟫ = ⟪b, c⟫ := by rw [hac, hbc]
  have hq := quad_row hD hm h0 h1 h2 h1' h2' hab hbc hac hNl
  have hk := tie_row hdet hm h0 h1 h2 h0' h1' h2' ht hab hbc hac hNl
  have hsq := sq_lt hdet hab
  have ha : 0 < ‖a‖ ^ 2 := by by_contra! h; nlinarith only [hsq, h, sq_nonneg ‖b‖, sq_nonneg t]
  have hb : 0 < ‖b‖ ^ 2 := by by_contra! h; nlinarith only [hsq, h, sq_nonneg ‖a‖, sq_nonneg t]
  have w0 : 0 < ‖a‖ ^ 2 + t := by linarith
  have w1 : 0 < ‖b‖ ^ 2 + t := by linarith
  refine ⟨hq, hk, ?_, fun h => ?_, fun h => ?_⟩
  · -- the doubled corner, with `b` and `c` exchanged
    have hD' : Minimality.det3 a c b ≠ 0 := fun h' => hD (by simp only [Minimality.det3_expand] at h' ⊢; linarith only [h'])
    have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
    have k1 : t * (h₀ + h₁ + h₂ - m - 1) < h₀ * (‖a‖ ^ 2 + t) := by
      refine lt_of_mul_lt_mul_right (a := ‖a‖ ^ 2 + t + (‖b‖ ^ 2 + t)) (hk.trans_lt ?_) (by linarith)
      have p1 := mul_pos (mul_pos w0 w1) (show 0 < m + 1 - h₁ by linarith)
      have p2 := mul_pos (show 0 < h₀ by linarith) (mul_pos w0 w0)
      linarith
    have k2 : (h₁ - m) * (‖b‖ ^ 2 + t) < h₀ * (‖a‖ ^ 2 + t) := by
      have := mul_pos (show 0 < 1 - m by linarith) w0
      linarith
    have := corner_row (h₀ := h₀) (h₁ := h₂) (h₂ := h₁) hD' (by linarith) h0 h2 h1 h0' h2' h1' (by linarith) hac cb hab (by linarith) k2
      (by rwa [← solid_rotate, solid_reverse])
    rw [show h₀ + h₂ + h₁ - m - 1 = h₀ + h₁ + h₂ - m - 1 by ring] at this
    linarith
  · have hlt : ‖a‖ < ‖b‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    have := order_of_not_isRupert hdet hc (by linarith) h0 h1 h2 h0' h2' hN hlt.le (.inl hlt.ne)
    rw [hba] at this; linarith
  · by_contra hne
    have he : ‖a‖ = ‖b‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
    have n0 : 0 < ‖b - a‖ ^ 2 := by rw [hba]; linarith
    rcases lt_or_gt_of_ne hne with h | h
    · have := order_of_not_isRupert hdet hc (by linarith) h0 h1 h2 h0' h2' hN he.le (.inr hne)
      rw [he] at this
      linarith [mul_pos (sub_pos.2 h) n0]
    · have := order_of_not_isRupert (det3_swap hdet) hc.symm (by linarith) h1 h0 h2 h1' h2' (by rwa [solid_swap]) he.ge (.inr (Ne.symm hne))
      rw [he, norm_sub_rev] at this
      linarith [mul_pos (sub_pos.2 h) n0]

/-- **Every solid with two parallel triangles and a tip that is not Rupert satisfies all the conditions.** -/
theorem rows_of_not_isRupert (hdet : det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h1' : h₁ < 1) (h2' : h₂ < 1)
    (hR : 1 + m < h₀ + h₁ + h₂) (hN : ¬ IsRupert (solid a b c h₀ h₁ h₂ m)) :
    ∃ t : ℝ, ⟪a, b⟫ = -t ∧ ⟪b, c⟫ = -t ∧ ⟪a, c⟫ = -t ∧ Rows h₀ h₁ h₂ m t (‖a‖ ^ 2 + t) (‖b‖ ^ 2 + t) (‖c‖ ^ 2 + t) := by
  obtain ⟨hm2, t, ht, hab, hbc, hac⟩ := equal_products hdet hm h0 h1 h2 h0' h1' h2' hN
  have ba : ⟪b, a⟫ = -t := by rw [real_inner_comm, hab]
  have ca : ⟪c, a⟫ = -t := by rw [real_inner_comm, hac]
  have cb : ⟪c, b⟫ = -t := by rw [real_inner_comm, hbc]
  have d1 := det3_rotate hdet
  have d2 := det3_rotate d1
  have n1 : ¬ IsRupert (solid b c a h₁ h₂ h₀ m) := by rwa [solid_rotate]
  have n2 : ¬ IsRupert (solid c a b h₂ h₀ h₁ m) := by rwa [solid_rotate, solid_rotate]
  have pos : ∀ {x y z : ℝ³}, det3 x y z ≠ 0 → t < ‖x‖ ^ 2 + t := fun {x y z} h => by
    have : 0 < ‖x‖ := norm_pos_iff.2 fun h' => h (by rw [h']; simp [det3])
    have : 0 < ‖x‖ ^ 2 := by positivity
    linarith
  exact ⟨t, hab, hbc, hac, hm2, h0, h1, h2, h0', h1', h2', hR, ht, pos hdet, pos d1, pos d2,
    orderedRows_of_not_isRupert hdet hm2 h0 h1 h2 h0' h1' h2' ht hab hbc hac hN,
    orderedRows_of_not_isRupert (det3_swap d2) hm2 h0 h2 h1 h0' h2' h1' ht hac cb hab (by rwa [solid_swap]),
    orderedRows_of_not_isRupert (det3_swap hdet) hm2 h1 h0 h2 h1' h0' h2' ht ba hac hbc (by rwa [solid_swap]),
    orderedRows_of_not_isRupert d1 hm2 h1 h2 h0 h1' h2' h0' ht hbc ca ba n1,
    orderedRows_of_not_isRupert d2 hm2 h2 h0 h1 h2' h0' h1' ht ca hab cb n2,
    orderedRows_of_not_isRupert (det3_swap d1) hm2 h2 h1 h0 h2' h1' h0' ht cb ba ca (by rwa [solid_swap])⟩

end MinimalityExtra.ParallelTriangles

end
