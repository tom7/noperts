module

public import MinimalityExtra.ParallelTriangles

/-!
# Views with one hill of a solid with two parallel triangles and a tip

The solid is `ParallelTriangles.solid a b c h₀ h₁ h₂ m`.

- `isLocallyRupert_of_acute`: if the angle between `a` and `b` is acute, look nearly along `b`.
- `isLocallyRupert_of_not_perp`: if `a - b` is not perpendicular to `c`, look nearly along the parallel chords. The heights of the vertices of the small triangle play no role.
- `isLocallyRupert_of_tie`: look along the direction in the plane of `a` and `b` where both have the same depth. If the vertex opposite `a` is lower, then a small tilt gives one hill.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.ParallelTriangles

open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)

variable {a b c : ℝ³} {h₀ h₁ h₂ m : ℝ}

/-- The seven vertices, all with three coefficients. -/
noncomputable def solid' (a b c : ℝ³) (h₀ h₁ h₂ m : ℝ) : Finset ℝ³ :=
  {(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, (h₀ - m) • a + h₁ • b + h₂ • c, h₀ • a + (h₁ - m) • b + h₂ • c, h₀ • a + h₁ • b + (h₂ - m) • c}

theorem solid'_eq : solid' a b c h₀ h₁ h₂ m = solid a b c h₀ h₁ h₂ m := by
  simp only [solid', solid, zero_smul, one_smul, add_zero, zero_add]

theorem det_coord (a b c : ℝ³) (x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ α β γ : ℝ) :
    Minimality.det3 ((x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c)) ((x₂ • a + y₂ • b + z₂ • c) - (x₀ • a + y₀ • b + z₀ • c)) (α • a + β • b + γ • c) =
      Minimality.det3 a b c * (((y₁ - y₀) * (z₂ - z₀) - (z₁ - z₀) * (y₂ - y₀)) * α + ((z₁ - z₀) * (x₂ - x₀) - (x₁ - x₀) * (z₂ - z₀)) * β +
        ((x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀)) * γ) := by
  simp only [Minimality.det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem inner_coord (a b c u : ℝ³) (x₀ y₀ z₀ x₁ y₁ z₁ : ℝ) :
    ⟪(x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c), u⟫ = (x₁ - x₀) * ⟪a, u⟫ + (y₁ - y₀) * ⟪b, u⟫ + (z₁ - z₀) * ⟪c, u⟫ := by
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left]; ring

/-- Two different points have different heights, after a suitable second tilt. -/
theorem lex_total {X Y : ℝ³} (h : X ≠ Y) (u v : ℝ³) :
    LexPos3 ⟪X - Y, u⟫ ⟪X - Y, v⟫ ⟪X - Y, X - Y⟫ ∨ LexPos3 ⟪Y - X, u⟫ ⟪Y - X, v⟫ ⟪Y - X, X - Y⟫ := by
  have h1 : ∀ w, ⟪Y - X, w⟫ = -⟪X - Y, w⟫ := fun w => by rw [← inner_neg_left, neg_sub]
  have h2 : 0 < ⟪X - Y, X - Y⟫ := real_inner_self_pos.2 (sub_ne_zero.2 h)
  rw [h1, h1, h1]
  unfold LexPos3
  rcases lt_trichotomy ⟪X - Y, u⟫ 0 with k | k | k
  · exact .inr (.inl (by linarith))
  · rcases lt_trichotomy ⟪X - Y, v⟫ 0 with k' | k' | k'
    · exact .inr (.inr ⟨by linarith, .inl (by linarith)⟩)
    · exact .inl (.inr ⟨k, .inr ⟨k', h2⟩⟩)
    · exact .inl (.inr ⟨k, .inl k'⟩)
  · exact .inl (.inl k)

theorem L0 {x y z : ℝ} (h : 0 < x) : LexPos3 x y z := Or.inl h
theorem L1 {x y z : ℝ} (h : x = 0) (h' : 0 < y) : LexPos3 x y z := Or.inr ⟨h, Or.inl h'⟩
theorem L2 {x y z : ℝ} (h : x = 0) (h' : y = 0) (h'' : 0 < z) : LexPos3 x y z := Or.inr ⟨h, Or.inr ⟨h', h''⟩⟩

theorem ne_of_coord (hD : 0 < Minimality.det3 a b c) {x₀ y₀ z₀ x₁ y₁ z₁ : ℝ} (h : x₁ - x₀ ≠ 0 ∨ y₁ - y₀ ≠ 0 ∨ z₁ - z₀ ≠ 0) :
    x₁ • a + y₁ • b + z₁ • c ≠ x₀ • a + y₀ • b + z₀ • c := by
  intro h'
  have h0 := fun p q r x y z => det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ (x₀ + x) (y₀ + y) (z₀ + z) p q r
  simp only [h', sub_self] at h0
  have e : ∀ p q : ℝ³, Minimality.det3 0 p q = 0 := fun p q => by simp only [Minimality.det3_expand, PiLp.zero_apply]; ring
  simp only [e] at h0
  have k0 := h0 0 0 1 0 1 0
  have k1 := h0 1 0 0 0 0 1
  have k2 := h0 0 1 0 1 0 0
  rcases h with h | h | h
  · exact h ((mul_eq_zero.1 (by linear_combination -k0)).resolve_left hD.ne')
  · exact h ((mul_eq_zero.1 (by linear_combination -k1)).resolve_left hD.ne')
  · exact h ((mul_eq_zero.1 (by linear_combination -k2)).resolve_left hD.ne')

theorem det_neg : Minimality.det3 (-a) (-b) (-c) = -Minimality.det3 a b c := by simp only [Minimality.det3_expand, PiLp.neg_apply]; ring

/-- Point reflection. -/
theorem isLocallyRupert_of_neg (h : IsLocallyRupert (solid (-a) (-b) (-c) h₀ h₁ h₂ m)) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  refine Minimality.Frame.isLocallyRupert_neg _ ?_
  convert h using 1
  simp only [solid, Finset.image_insert, Finset.image_singleton, smul_neg, neg_add, neg_zero]

/-! ## An acute angle at the tip -/

theorem acute_outline (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h2 : m < h₂) (h0' : h₀ < 1) (h2' : h₂ < 1) (hs : 1 < h₀ + h₂) (v₂ : ℝ³) (p : ZMod 4)
    (r : ZMod 4 → ℝ³) (hr : r = ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, h₀ • a + (h₁ - m) • b + h₂ • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, b⟫ ⟪r (i - 1) - r i, -(a + c)⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, b⟫ ⟪r (i + 1) - r i, -(a + c)⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have hu : b ≠ 0 := fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have w1 : b = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c := by module
  have w2 : -(a + c) = (-1 : ℝ) • a + (0 : ℝ) • b + (-1 : ℝ) • c := by module
  have q1 : 0 < m * h₀ := mul_pos hm (by linarith)
  have q2 : 0 < m * h₂ := mul_pos hm (by linarith)
  have q3 : 0 < m * m := mul_pos hm hm
  have q4 : 0 < m * (1 - h₀) := mul_pos hm (by linarith)
  have q5 : 0 < m * (1 - h₂) := mul_pos hm (by linarith)
  have dv := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ 0 1 0)
  have dt := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ (-1) 0 (-1))
  rw [← w1] at dv
  rw [← w2] at dt
  refine hasInwardMotion_of_lexView _ b (-(a + c)) v₂ hu (k := 4) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid']
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, q5, hm, h0, h2, hs])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, q5, hm, h0, h2, hs])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((dv _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, q5, hm, h0, h2, hs])).trans_eq (dt _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, q5, hm, h0, h2, hs])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, q5, hm, h0, h2, hs])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)

theorem acute_aux (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h2' : h₂ < 1) (hs : 1 < h₀ + h₂)
    (hP : 0 < ⟪a, b⟫) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  have hb : 0 < ⟪b, b⟫ := real_inner_self_pos.2 fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have hz := mul_pos (sub_pos.2 h1) hb
  have hcases : ⟪a, b⟫ < h₀ * ⟪a, b⟫ + (h₁ - m) * ⟪b, b⟫ + h₂ * ⟪c, b⟫ ∨ ⟪c, b⟫ < h₀ * ⟪a, b⟫ + (h₁ - m) * ⟪b, b⟫ + h₂ * ⟪c, b⟫ := by
    by_contra! h
    obtain ⟨k1, k2⟩ := h
    have k3 : h₂ * ⟪c, b⟫ < h₂ * ⟪a, b⟫ := by nlinarith [mul_pos (show 0 < h₀ + h₂ - 1 by linarith) hP]
    have k4 := lt_of_mul_lt_mul_left k3 (by linarith)
    have k5 : 0 < ⟪c, b⟫ := by
      by_contra! h
      nlinarith [mul_pos (show 0 < h₀ by linarith) hP, mul_nonneg_of_nonpos_of_nonpos h (show h₂ - 1 ≤ 0 by linarith)]
    nlinarith [mul_pos (show 0 < h₀ + h₂ - 1 by linarith) k5, mul_pos (show 0 < h₀ by linarith) (sub_pos.2 k4)]
  rcases hcases with h | h
  · rcases lex_total (ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 1) (x₁ := h₀) (y₁ := h₁ - m) (z₁ := h₂) (.inl (by linarith))) b (-(a + c)) with k | k
    · refine acute_outline hD hm h0 h2 h0' h2' hs ((h₀ • a + (h₁ - m) • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · refine acute_outline hD hm h0 h2 h0' h2' hs ((h₀ • a + (h₁ - m) • b + h₂ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 1 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
  · rcases lex_total (ne_of_coord hD (x₀ := 1) (y₀ := 0) (z₀ := 0) (x₁ := h₀) (y₁ := h₁ - m) (z₁ := h₂) (.inr (.inr (by linarith)))) b (-(a + c)) with k | k
    · refine acute_outline hD hm h0 h2 h0' h2' hs ((h₀ • a + (h₁ - m) • b + h₂ • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
    · refine acute_outline hD hm h0 h2 h0' h2' hs ((h₀ • a + (h₁ - m) • b + h₂ • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 3 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi

/-- **An acute angle at the tip.** Look nearly along `b`. The outline is `0`, `c`, the vertex opposite `b`, and `a`. -/
theorem isLocallyRupert_of_acute (hD : Minimality.det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h0' : h₀ < 1) (h2' : h₂ < 1)
    (hs : 1 < h₀ + h₂) (hP : 0 < ⟪a, b⟫) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  rcases lt_or_gt_of_ne hD with h | h
  · exact isLocallyRupert_of_neg (acute_aux (by rw [det_neg]; linarith) hm h0 h1 h2 h0' h2' hs (by rwa [inner_neg_neg]))
  · exact acute_aux h hm h0 h1 h2 h0' h2' hs hP

/-! ## The view along two parallel chords -/

theorem chords_outline (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (hm2 : m < h₂) (hs : 1 < h₀ + h₁) (v₂ : ℝ³) (p : ZMod 5)
    (r : ZMod 5 → ℝ³) (hr : r = ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, h₀ • a + h₁ • b + (h₂ - m) • c,
      (h₀ - m) • a + h₁ • b + h₂ • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, a - b⟫ ⟪r (i - 1) - r i, c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, a - b⟫ ⟪r (i + 1) - r i, c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have hu : a - b ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hD; simp only [Minimality.det3_expand] at hD; ring_nf at hD; exact lt_irrefl _ hD
  have q1 : 0 < m * (h₂ - m) := mul_pos hm (sub_pos.2 hm2)
  have q2 : 0 < m * (h₀ + h₁ + h₂ - m - 1) := mul_pos hm (by linarith)
  have q3 : 0 < m * (h₀ + h₁ - m) := mul_pos hm (by linarith)
  have q4 : 0 < m * m := mul_pos hm hm
  refine hasInwardMotion_of_lexView _ (a - b) c v₂ hu (k := 5) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid']
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, hm, h0, h1, hm2, hs])).trans_eq (AffineFamily.det_view a b c _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, hm, h0, h1, hm2, hs])).trans_eq (AffineFamily.det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((AffineFamily.det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, hm, h0, h1, hm2, hs])).trans_eq (AffineFamily.det_tilt a b c _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, hm, h0, h1, hm2, hs])).trans_eq (AffineFamily.det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((AffineFamily.det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by nlinarith only [q1, q2, q3, q4, hm, h0, h1, hm2, hs])).trans_eq (AffineFamily.det_tilt a b c _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)

theorem not_perp_aux (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) (hs : 1 < h₀ + h₁)
    (hA : 0 < ⟪a, a - b⟫) (hC : ⟪c, a - b⟫ < 0) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  have e1 := mul_pos hm hA
  have e2 := mul_pos hm (neg_pos.2 hC)
  rcases lex_total (ne_of_coord hD (x₀ := 1) (y₀ := 0) (z₀ := 0) (x₁ := h₀) (y₁ := h₁) (z₁ := h₂ - m) (.inr (.inr (by linarith)))) (a - b) c with k | k
  · refine chords_outline hD hm h0 h1 h2 hs ((h₀ • a + h₁ • b + (h₂ - m) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inr k
    · exact absurd rfl hi
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
  · refine chords_outline hD hm h0 h1 h2 hs ((h₀ • a + h₁ • b + (h₂ - m) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 1 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact absurd rfl hi
    · exact .inl k
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))

/-- **Two parallel chords and one hill.** Look nearly along `a - b`. The outline is `0`, `a`, `H - m c`, `H - m a`, `c`, and one of the neighbors `a`, `H - m c` is the only peak. -/
theorem isLocallyRupert_of_not_perp (hD : Minimality.det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) (hs : 1 < h₀ + h₁)
    (hA : 0 < ⟪a, a - b⟫) (hC : ⟪c, a - b⟫ < 0) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  rcases lt_or_gt_of_ne hD with h | h
  · have e : ∀ u v : ℝ³, ⟪-u, -v - -b⟫ = ⟪u, v - b⟫ := fun u v => by rw [show -v - -b = -(v - b) by abel, inner_neg_neg]
    exact isLocallyRupert_of_neg (not_perp_aux (by rw [det_neg]; linarith) hm h0 h1 h2 h2' hs (by rwa [e]) (by rwa [e]))
  · exact not_perp_aux h hm h0 h1 h2 h2' hs hA hC

/-! ## A tie of two depths -/

theorem tie_outline (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (g0 : (h₀ - m) * (α + β) < (h₀ + h₁ + h₂ - m - 1) * α) (g1 : (h₁ - m) * (α + β) < (h₀ + h₁ + h₂ - m - 1) * β) (v₂ : ℝ³) (p : ZMod 5)
    (r : ZMod 5 → ℝ³) (hr : r = ![(1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c, (h₀ - m) • a + h₁ • b + h₂ • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, h₀ • a + (h₁ - m) • b + h₂ • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, α • a + β • b⟫ ⟪r (i - 1) - r i, c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, α • a + β • b⟫ ⟪r (i + 1) - r i, c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  classical
  rw [← solid'_eq]
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have w1 : α • a + β • b = α • a + β • b + (0 : ℝ) • c := by module
  have w2 : c = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c := by module
  have hu : α • a + β • b ≠ 0 := by
    rw [w1]
    have := ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 0) (x₁ := α) (y₁ := β) (z₁ := 0) (.inl (by linarith))
    simpa only [zero_smul, add_zero] using this
  have dv := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ α β 0)
  have dt := fun x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ => (det_coord a b c x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ 0 0 1)
  rw [← w1] at dv
  rw [← w2] at dt
  have a1 := mul_pos hm hα
  have a2 := mul_pos hm hβ
  have a3 := mul_pos (sub_pos.2 h0) hα
  have a4 := mul_pos (sub_pos.2 h0) hβ
  have a5 := mul_pos (sub_pos.2 h1) hα
  have a6 := mul_pos (sub_pos.2 h1) hβ
  have a7 := mul_pos (sub_pos.2 h2) hα
  have a8 := mul_pos (sub_pos.2 h2) hβ
  have a9 := mul_pos (sub_pos.2 h2') hα
  have a10 := mul_pos (sub_pos.2 h2') hβ
  have b1 := mul_pos hm (sub_pos.2 g0)
  have b2 := mul_pos hm (sub_pos.2 g1)
  have b3 := mul_pos (sub_pos.2 h2) (sub_pos.2 g0)
  have b4 := mul_pos (sub_pos.2 h2) (sub_pos.2 g1)
  have b5 := mul_pos (sub_pos.2 h2') a1
  have b6 := mul_pos (sub_pos.2 h2') a2
  have b7 := mul_pos hm a1
  have b8 := mul_pos hm a2
  have b9 := mul_pos hm a7
  have b10 := mul_pos hm a8
  refine hasInwardMotion_of_lexView _ (α • a + β • b) c v₂ hu (k := 5) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid']
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, g0, g1, hα, hβ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid', Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, g0, g1, hα, hβ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((dv _ _ _ _ _ _ _ _ _).trans (by ring)) ((mul_pos hD (by linarith)).trans_eq (dt _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · exact absurd h (hne 3)
    · exact absurd h (hne 2)
    · exact absurd h (hne 4)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, g0, g1, hα, hβ])).trans_eq (dv _ _ _ _ _ _ _ _ _).symm)

theorem tie_aux (hD : 0 < Minimality.det3 a b c) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (g0 : (h₀ - m) * (α + β) < (h₀ + h₁ + h₂ - m - 1) * α) (g1 : (h₁ - m) * (α + β) < (h₀ + h₁ + h₂ - m - 1) * β)
    (hac : ⟪a, c⟫ = ⟪b, c⟫) (hE : ⟪a, α • a + β • b⟫ = ⟪b, α • a + β • b⟫)
    (hc : ⟪c, α • a + β • b⟫ < (h₀ - m) * ⟪a, α • a + β • b⟫ + h₁ * ⟪b, α • a + β • b⟫ + h₂ * ⟪c, α • a + β • b⟫)
    (hK : (h₀ - m) * ⟪a, α • a + β • b⟫ + h₁ * ⟪b, α • a + β • b⟫ + h₂ * ⟪c, α • a + β • b⟫ < ⟪b, α • a + β • b⟫) :
    IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  set w := α • a + β • b with hw
  let X := h₀ • a + (h₁ - m) • b + h₂ • c
  let Y := (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c
  let Z := (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c
  have hXY : X ≠ Y := ne_of_coord hD (.inr (.inr (by linarith)))
  have hYZ : Y ≠ Z := ne_of_coord hD (.inl (by norm_num))
  have p1 : 0 < ⟪X - Y, X - Y⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hXY)
  have p2 : 0 < ⟪Y - Z, Y - Z⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hYZ)
  obtain ⟨v₂, k1, k2⟩ : ∃ v₂ : ℝ³, 0 < ⟪Y - Z, v₂⟫ ∧ ⟪X - Y, v₂⟫ ≠ 0 := by
    by_cases h : ⟪X - Y, Y - Z⟫ = 0
    · refine ⟨(Y - Z) + (X - Y), ?_, ?_⟩
      · rw [inner_add_right, real_inner_comm (X - Y) (Y - Z), h, add_zero]; exact p2
      · rw [inner_add_right, h, zero_add]; exact p1.ne'
    · exact ⟨Y - Z, p2, h⟩
  have s1 : LexPos3 ⟪Y - Z, w⟫ ⟪Y - Z, c⟫ ⟪Y - Z, v₂⟫ := L2 (by rw [inner_coord]; linarith) (by rw [inner_coord]; linarith) k1
  have s2 : LexPos3 ⟪X - Y, w⟫ ⟪X - Y, c⟫ ⟪X - Y, v₂⟫ ∨ LexPos3 ⟪Y - X, w⟫ ⟪Y - X, c⟫ ⟪Y - X, v₂⟫ := by
    have h1 : ∀ w, ⟪Y - X, w⟫ = -⟪X - Y, w⟫ := fun w => by rw [← inner_neg_left, neg_sub]
    rw [h1, h1, h1]
    unfold LexPos3
    simp only [neg_pos, neg_eq_zero]
    rcases lt_trichotomy ⟪X - Y, w⟫ 0 with k | k | k <;> rcases lt_trichotomy ⟪X - Y, c⟫ 0 with k' | k' | k' <;> rcases lt_or_gt_of_ne k2 with k'' | k'' <;> tauto
  rcases s2 with k | k
  · refine tie_outline hD hm h0 h1 h2 h2' hα hβ g0 g1 v₂ 4 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inl k
    · exact .inl s1
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact absurd rfl hi
  · refine tie_outline hD hm h0 h1 h2 h2' hα hβ g0 g1 v₂ 0 _ rfl fun i hi => ?_
    fin_cases i
    · exact absurd rfl hi
    · exact .inl s1
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (inner_coord a b c _ _ _ _ _ _ _).symm))
    · exact .inr k

/-- For products `-t`, the vectors `a`, `b` satisfy the strict inequality of Cauchy and Schwarz. -/
theorem sq_lt (hdet : det3 a b c ≠ 0) {t : ℝ} (hab : ⟪a, b⟫ = -t) : t ^ 2 < ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
  have h1 := ContactPassage.inner_cross_self a b
  have h2 : 0 < ⟪cross a b, cross a b⟫ := real_inner_self_pos.2 fun h => hdet (by
    have h3 := congrArg (fun v : ℝ³ => v 0) h
    have h4 := congrArg (fun v : ℝ³ => v 1) h
    have h5 := congrArg (fun v : ℝ³ => v 2) h
    simp [cross] at h3 h4 h5
    simp only [det3]
    linear_combination c 0 * h3 + c 1 * h4 + c 2 * h5)
  rw [hab, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  nlinarith

/-- **A tie of two depths.** The three products of `a`, `b`, `c` are `-t` with `t ≥ 0`. Write `W₀ = ‖a‖² + t` and `W₁ = ‖b‖² + t`. Look along `W₁ a + W₀ b`. Then `a` and `b` have the same depth. If the vertex
opposite `a` is lower, then there is a view with one hill. The first two conditions determine the outline. -/
theorem isLocallyRupert_of_tie (hD : Minimality.det3 a b c ≠ 0) (hm : 0 < m) (h0 : m < h₀) (h1 : m < h₁) (h2 : m < h₂) (h2' : h₂ < 1) {t W₀ W₁ : ℝ} (ht : 0 ≤ t)
    (hab : ⟪a, b⟫ = -t) (hbc : ⟪b, c⟫ = -t) (hac : ⟪a, c⟫ = -t) (hW₀ : W₀ = ‖a‖ ^ 2 + t) (hW₁ : W₁ = ‖b‖ ^ 2 + t)
    (g0 : (h₀ - m) * (W₁ + W₀) < (h₀ + h₁ + h₂ - m - 1) * W₁) (g1 : (h₁ - m) * (W₁ + W₀) < (h₀ + h₁ + h₂ - m - 1) * W₀)
    (hK : (h₀ + h₁ - m - 1) * (W₀ * W₁) < t * (h₀ + h₁ + h₂ - m - 1) * (W₀ + W₁)) : IsLocallyRupert (solid a b c h₀ h₁ h₂ m) := by
  have hdet : det3 a b c ≠ 0 := fun h => hD (by simp only [Minimality.det3_expand]; simp only [det3] at h; linarith)
  have hE0 := sub_pos.2 (sq_lt hdet hab)
  have ha : 0 < ‖a‖ ^ 2 := by by_contra! h; nlinarith [sq_nonneg ‖b‖, sq_nonneg t]
  have hb : 0 < ‖b‖ ^ 2 := by by_contra! h; nlinarith [sq_nonneg ‖a‖, sq_nonneg t]
  have e1 : ⟪a, W₁ • a + W₀ • b⟫ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hab, hW₀, hW₁]; ring
  have e2 : ⟪b, W₁ • a + W₀ • b⟫ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm, hab, hW₀, hW₁]; ring
  have e3 : ⟪c, W₁ • a + W₀ • b⟫ = -(t * (W₀ + W₁)) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, hac, real_inner_comm, hbc]; ring
  have e4 : W₀ * W₁ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2 + t * (W₀ + W₁) := by rw [hW₀, hW₁]; ring
  have w0 : 0 < W₀ := by linarith
  have w1 : 0 < W₁ := by linarith
  have w2 : 0 ≤ t * (W₀ + W₁) := by positivity
  rw [e4] at hK
  have k1 : -(t * (W₀ + W₁)) < (h₀ - m) * (‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2) + h₁ * (‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2) + h₂ * -(t * (W₀ + W₁)) := by
    nlinarith [mul_pos (sub_pos.2 h0) hE0, mul_pos (hm.trans h1) hE0, mul_nonneg (sub_nonneg.2 h2'.le) w2]
  have k2 : (h₀ - m) * (‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2) + h₁ * (‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2) + h₂ * -(t * (W₀ + W₁)) < ‖a‖ ^ 2 * ‖b‖ ^ 2 - t ^ 2 := by
    linarith
  rcases lt_or_gt_of_ne hD with h | h
  · have e : W₁ • -a + W₀ • -b = -(W₁ • a + W₀ • b) := by module
    refine isLocallyRupert_of_neg (tie_aux (by rw [det_neg]; linarith) hm h0 h1 h2 h2' w1 w0 g0 g1 ?_ ?_ ?_ ?_)
    · rw [inner_neg_neg, inner_neg_neg, hac, hbc]
    · rw [e, inner_neg_neg, inner_neg_neg, e1, e2]
    · rw [e, inner_neg_neg, inner_neg_neg, inner_neg_neg, e1, e2, e3]; exact k1
    · rw [e, inner_neg_neg, inner_neg_neg, inner_neg_neg, e1, e2, e3]; exact k2
  · exact tie_aux h hm h0 h1 h2 h2' w1 w0 g0 g1 (by rw [hac, hbc]) (by rw [e1, e2]) (by rw [e1, e2, e3]; exact k1) (by rw [e1, e2, e3]; exact k2)

end MinimalityExtra.ParallelTriangles

end
