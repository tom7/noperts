module

public import MinimalityExtra.ParallelTrianglesProducts
public import MinimalityExtra.TriangularShadow

/-!
# A tip and two parallel triangles, the second one distorted

The solid has the tip `0`, the triangle `a`, `b`, `c`, and three more points in a plane parallel to `a`, `b`, `c`. In each column of the nine coefficients the diagonal one is the smallest.
The differences `b₀ - a₁`, `b₁ - a₂`, `b₂ - a₀` are zero if the sides of the two triangles are parallel. The orders `a b c`, `b c a`, `c a b` are treated by the same lemmas.

- `isLocallyRupert_of_large`: if the diagonal coefficients are large, then there is a view with the triangular shadow `a b c`.
- `inner_nonpos`: an acute angle at the tip gives a view with one hill, along an edge at the tip.
- `first_row`, `second_row`: two views with one hill, along `a - b` and along the side of the second triangle that belongs to `a` and `b`.
- `third_row`: a free view whose shadow is a pentagon, between these two directions, where `c` is as high as the tip.
- `undistorted`: if the three differences have one sign, then they are zero, or the solid is locally Rupert.
- `rows_of_matrix`, `undistorted_of_matrix`, `symmetric_of_matrix`: the same with a matrix of coefficients.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.TwistedTriangles

open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)
open ParallelTriangles (det_coord inner_coord lex_total ne_of_coord det_neg L0 L1)

variable {a b c : ℝ³} {R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂ l m : ℝ}

/-- The seven vertices, all with three coefficients. -/
noncomputable def solid (a b c : ℝ³) (d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂ : ℝ) : Finset ℝ³ :=
  {(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c,
    (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, d₀ • a + a₀ • b + b₀ • c, b₁ • a + d₁ • b + a₁ • c, a₂ • a + b₂ • b + d₂ • c}

/-- Point reflection. -/
theorem isLocallyRupert_of_neg (h : IsLocallyRupert (solid (-a) (-b) (-c) d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  classical
  refine Minimality.Frame.isLocallyRupert_neg _ ?_
  convert h using 1
  simp only [solid, Finset.image_insert, Finset.image_singleton, smul_neg, neg_add]

/-! ## The coefficients -/

/-- The conditions for the nine coefficients. -/
structure Coefficients (R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂ : ℝ) : Prop where
  R0 : 0 < R
  pd₀ : 0 < d₀
  pa₀ : 0 < a₀
  pb₀ : 0 < b₀
  pb₁ : 0 < b₁
  pd₁ : 0 < d₁
  pa₁ : 0 < a₁
  pa₂ : 0 < a₂
  pb₂ : 0 < b₂
  pd₂ : 0 < d₂
  s₀ : d₀ + a₀ + b₀ = 1 + R
  s₁ : b₁ + d₁ + a₁ = 1 + R
  s₂ : a₂ + b₂ + d₂ = 1 + R
  c01 : d₀ < b₁
  c02 : d₀ < a₂
  c10 : d₁ < a₀
  c12 : d₁ < b₂
  c20 : d₂ < b₀
  c21 : d₂ < a₁
  g012 : (1 - b₁) * d₂ < (1 - a₂) * a₁
  g021 : (1 - a₂) * d₁ < (1 - b₁) * b₂
  g102 : (1 - a₀) * d₂ < (1 - b₂) * b₀
  g120 : (1 - b₂) * d₀ < (1 - a₀) * a₂
  g201 : (1 - b₀) * d₁ < (1 - a₁) * a₀
  g210 : (1 - a₁) * d₀ < (1 - b₀) * b₁

/-- The second triangle has the opposite orientation. -/
theorem Coefficients.orientation (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) : 0 < (a₀ - d₁) * (a₁ - d₂) + (b₀ - a₁) * (b₂ - d₁) := by
  obtain ⟨R0, _, _, _, _, _, _, _, _, _, s0, s1, s2, c01, c02, c10, c12, c20, c21, _, _, _, _, _, _⟩ := H
  rcases le_total a₁ b₀ with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  · have e : 0 < (b₁ - d₀) * (b₀ - d₂) + (a₁ - b₀) * (a₂ - d₀) := add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg
      (by linarith only [h]) (by linarith only [c02]))
    obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
    obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
    obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
    linarith

theorem lt_one_aux {x y d e p q : ℝ} (hd : 0 < d) (he : 0 < e) (hp : d < p) (hq : e < q) (h1 : (1 - x) * d < (1 - y) * p) (h2 : (1 - y) * e < (1 - x) * q) : x < 1 := by
  by_contra! h
  have hy : 1 - y < 0 := by
    by_contra! k
    linarith only [h2, mul_nonneg k he.le, mul_nonneg (sub_nonneg.2 h) (he.trans hq).le]
  have k1 := mul_lt_mul_of_pos_right h1 (he.trans hq)
  have k2 := mul_lt_mul_of_pos_right h2 hd
  have k3 : d * e < p * q := mul_lt_mul'' hp hq hd.le he.le
  linarith only [k1, k2, mul_pos (neg_pos.2 hy) (sub_pos.2 k3)]

theorem Coefficients.b₀_lt (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) : b₀ < 1 := lt_one_aux H.pd₁ H.pd₀ H.c10 H.c01 H.g201 H.g210

theorem Coefficients.a₀_lt (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) : a₀ < 1 := lt_one_aux H.pd₂ H.pd₀ H.c20 H.c02 H.g102 H.g120

/-- Exchange the last two indices. -/
theorem Coefficients.swap (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) : Coefficients R d₀ b₀ a₀ a₂ d₂ b₂ b₁ a₁ d₁ := by
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  exact ⟨R0, h1, h3, h2, h7, h9, h8, h4, h6, h5, by linarith only [s0], by linarith, by linarith only [s1], c02, c01, c20, c21, c10, c12,
    g2, g1, g5, g6, g3, g4⟩

/-- In the direction of `a`, the third point of the small triangle is hidden behind the edge from the first one to `c`. -/
theorem Coefficients.hidden (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : d₀ < R) : (1 - b₀) * b₂ < a₀ * (1 - d₂) := by
  have hE := H.orientation
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  have hX : 0 < (1 - a₁) * a₀ - (1 - b₀) * d₁ := by linarith
  have hΔ : 0 < a₀ * b₁ - d₀ * d₁ := by
    linarith only [mul_pos (sub_pos.2 c10) (sub_pos.2 c01), mul_pos h5 (sub_pos.2 c01), mul_pos h1 (sub_pos.2 c10)]
  have key : (d₀ * ((1 - a₁) * a₀ - (1 - b₀) * d₁) + (R - d₀) * (a₀ * b₁ - d₀ * d₁)) * (a₀ * (1 - d₂) - (1 - b₀) * b₂) =
      a₀ * (((1 - a₁) * a₀ - (1 - b₀) * d₁) * R * (a₂ - d₀) + (R - d₀) * (R * ((a₀ - d₁) * (a₁ - d₂) + (b₀ - a₁) * (b₂ - d₁)))) := by
    obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith
    obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
    obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
    ring
  have p1 : 0 < d₀ * ((1 - a₁) * a₀ - (1 - b₀) * d₁) + (R - d₀) * (a₀ * b₁ - d₀ * d₁) := add_pos (mul_pos h1 hX) (mul_pos (sub_pos.2 hd) hΔ)
  have p2 := mul_pos h2 (add_pos (mul_pos (mul_pos hX R0) (sub_pos.2 c02)) (mul_pos (sub_pos.2 hd) (mul_pos R0 hE)))
  rw [← key] at p2
  exact sub_pos.1 (pos_of_mul_pos_right p2 p1.le)

/-! ## A triangular shadow -/

theorem weights {S x y z : ℝ} (hR : 0 < R) (hS : R < S) (h₀ : 0 < d₀) (h₁ : 0 < d₁) (h₂ : 0 < d₂) (hs : S = d₀ + d₁ + d₂) (h : x + y + z = 1 + R) (k₀ : d₀ ≤ x) (k₁ : d₁ ≤ y)
    (k₂ : d₂ ≤ z) : ∃ t α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      (x • a + y • b + z • c) + t • (d₀ • a + d₁ • b + d₂ • c) =
        α • ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) + β • ((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c) + γ • ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) := by
  obtain ⟨q, hq⟩ : ∃ q, q = R / S := ⟨_, rfl⟩
  have q1 : q < 1 := by rw [hq, div_lt_one (hR.trans hS)]; exact hS
  have q2 : q * (d₀ + d₁ + d₂) = R := by rw [hq, ← hs]; exact div_mul_cancel₀ _ (hR.trans hS).ne'
  have p : ∀ x y : ℝ, 0 < x → x ≤ y → 0 < y - q * x := fun x y hx hy => by linarith [mul_pos hx (sub_pos.2 q1)]
  refine ⟨-q, x - q * d₀, y - q * d₁, z - q * d₂, p _ _ h₀ k₀, p _ _ h₁ k₁, p _ _ h₂ k₂, by linarith, ?_⟩
  simp only [zero_smul, one_smul, add_zero, zero_add]
  module

/-- If the sum of the three small coefficients is larger than `R`, then there is a view with the triangular shadow `a`, `b`, `c`. -/
theorem isLocallyRupert_of_large (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : R < d₀ + d₁ + d₂) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  obtain ⟨R0, h1, _, _, _, h5, _, _, _, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, _, _, _, _, _, _⟩ := H
  have S0 : 0 < d₀ + d₁ + d₂ := by linarith
  refine triangularShadowIsLocallyRupert _ (Minimality.TriangularShadow.hasTriangularShadow_of_weights (u := d₀ • a + d₁ • b + d₂ • c)
    (a := (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) (b := (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c) (c := (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)
    (by simp [solid]) (by simp [solid]) (by simp [solid]) ?_ ?_)
  · rw [det_coord]
    refine mul_ne_zero hD (ne_of_gt (S0.trans_eq ?_))
    ring
  · intro v hv n1 n2 n3
    simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨(d₀ + d₁ + d₂)⁻¹, (d₀ + d₁ + d₂)⁻¹ * d₀, (d₀ + d₁ + d₂)⁻¹ * d₁, (d₀ + d₁ + d₂)⁻¹ * d₂, by positivity, by positivity, by positivity,
        by rw [← mul_add, ← mul_add, inv_mul_cancel₀ S0.ne'], ?_⟩
      simp only [zero_smul, one_smul, add_zero, zero_add, smul_add, smul_smul]
    · exact absurd rfl n1
    · exact absurd rfl n2
    · exact absurd rfl n3
    · exact weights R0 hd h1 h5 h9 rfl s0 le_rfl c10.le c20.le
    · exact weights R0 hd h1 h5 h9 rfl s1 c01.le le_rfl c21.le
    · exact weights R0 hd h1 h5 h9 rfl s2 c02.le c12.le le_rfl

/-! ## The angles at the tip -/

theorem LN {x y z : ℝ} (h : 0 ≤ x) (h' : 0 < y) : LexPos3 x y z := h.eq_or_lt.elim (fun e => L1 e.symm h') L0

theorem acute_outline (hD : 0 < Minimality.det3 a b c) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : d₀ < R) (v₂ : ℝ³) (p : ZMod 4) (r : ZMod 4 → ℝ³)
    (hr : r = ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c, d₀ • a + a₀ • b + b₀ • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c⟫ ⟪r (i - 1) - r i, (0 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c⟫ ⟪r (i + 1) - r i, (0 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have E1 := H.hidden hd
  have E2 := H.swap.hidden hd
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  have hu : (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c ≠ 0 := fun h => by
    simp only [one_smul, zero_smul, add_zero] at h; rw [h] at hD; simp [Minimality.det3_expand] at hD
  refine hasInwardMotion_of_lexView _ _ _ v₂ hu (k := 4) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid]
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [h1, h2, h3, s0, hd])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [h1, h2, h3, s0, hd])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by linarith only [h1, h2, h3, s0, hd])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 1)
    · exact absurd h (hne 3)
    · exact absurd h (hne 2)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [h1, h2, h3, h4, h5, h6, s0, hd, E1, E2, g1, g2, g3, g4, g5, g6])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
    · rw [h]
      fin_cases i <;> exact L0 ((mul_pos hD (by linarith only [h1, h2, h3, h7, h8, h9, s0, hd, E1, E2, g1, g2, g3, g4, g5, g6])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)

theorem acute_aux (hD : 0 < Minimality.det3 a b c) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : d₀ < R) (hP : 0 < ⟪a, b⟫) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  have ha : 0 < ⟪a, a⟫ := real_inner_self_pos.2 fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have hb1 := H.b₀_lt
  have hs : 1 < a₀ + b₀ := by linarith [H.s₀]
  have pd := mul_pos H.pd₀ ha
  have pa := H.pa₀
  have pb := H.pb₀
  have i1 : ⟪a, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c⟫ = ⟪a, a⟫ := by simp
  have i2 : ⟪b, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c⟫ = ⟪a, b⟫ := by simp [real_inner_comm]
  have i3 : ⟪c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c⟫ = ⟪a, c⟫ := by simp [real_inner_comm]
  have hcases : ⟪a, b⟫ < d₀ * ⟪a, a⟫ + a₀ * ⟪a, b⟫ + b₀ * ⟪a, c⟫ ∨ ⟪a, c⟫ < d₀ * ⟪a, a⟫ + a₀ * ⟪a, b⟫ + b₀ * ⟪a, c⟫ := by
    by_contra! h
    obtain ⟨k1, k2⟩ := h
    have k3 := mul_pos pa hP
    have k5 : 0 < ⟪a, c⟫ := by
      by_contra! h
      linarith only [pd, k2, k3, mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hb1.le)]
    rcases le_total ⟪a, b⟫ ⟪a, c⟫ with k | k
    · linarith only [pd, k1, mul_nonneg pb.le (sub_nonneg.2 k), mul_pos (sub_pos.2 hs) hP]
    · linarith only [pd, k2, mul_nonneg pa.le (sub_nonneg.2 k), mul_pos (sub_pos.2 hs) k5]
  have ic := fun x₀ y₀ z₀ x₁ y₁ z₁ => inner_coord a b c ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) x₀ y₀ z₀ x₁ y₁ z₁
  simp only [i1, i2, i3] at ic
  rcases hcases with h | h
  · rcases lex_total (ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 1) (x₁ := d₀) (y₁ := a₀) (z₁ := b₀) (.inl (by linarith [H.pd₀]))) ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)
      ((0 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c) with k | k
    · refine acute_outline hD H hd ((d₀ • a + a₀ • b + b₀ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
    · refine acute_outline hD H hd ((d₀ • a + a₀ • b + b₀ • c) - ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)) 3 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi
  · rcases lex_total (ne_of_coord hD (x₀ := 0) (y₀ := 1) (z₀ := 0) (x₁ := d₀) (y₁ := a₀) (z₁ := b₀) (.inl (by linarith [H.pd₀]))) ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)
      ((0 : ℝ) • a + (-1 : ℝ) • b + (-1 : ℝ) • c) with k | k
    · refine acute_outline hD H hd ((d₀ • a + a₀ • b + b₀ • c) - ((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact .inr k
      · exact absurd rfl hi
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
    · refine acute_outline hD H hd ((d₀ • a + a₀ • b + b₀ • c) - ((0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)) 1 _ rfl fun i hi => ?_
      fin_cases i
      · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
      · exact absurd rfl hi
      · exact .inl k
      · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))

/-- **No acute angle at the tip.** -/
theorem inner_nonpos (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : d₀ < R)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : ⟪a, b⟫ ≤ 0 := by
  by_contra! hP
  rcases lt_or_gt_of_ne hD with h | h
  · exact hN (isLocallyRupert_of_neg (acute_aux (by rw [det_neg]; linarith) H hd (by rwa [inner_neg_neg])))
  · exact hN (acute_aux h H hd hP)

/-! ## Views parallel to the planes of the triangles, with one hill -/

/-- The view is `m a - l b + (l - m) c`, with a small tilt toward `c`. The outline is `0`, `a`, the third and the first point of the small triangle, and `c`. -/
theorem chord_outline (hD : 0 < Minimality.det3 a b c) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd : d₂ < R) (hm : 0 < m) (hl : m ≤ l)
    (k1 : 0 < (a₂ - b₁) * l + (b₂ - d₁) * m) (k2 : (a₂ - b₁) * l + (b₂ - d₁) * m ≤ (a₂ - d₀) * l + (b₂ - a₀) * m) (v₂ : ℝ³) (p : ZMod 5) (r : ZMod 5 → ℝ³)
    (hr : r = ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, a₂ • a + b₂ • b + d₂ • c, d₀ • a + a₀ • b + b₀ • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c])
    (hp : ∀ i, i ≠ p → LexPos3 ⟪r (i - 1) - r i, m • a + (-l) • b + (l - m) • c⟫ ⟪r (i - 1) - r i, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c⟫ ⟪r (i - 1) - r i, v₂⟫ ∨
      LexPos3 ⟪r (i + 1) - r i, m • a + (-l) • b + (l - m) • c⟫ ⟪r (i + 1) - r i, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c⟫ ⟪r (i + 1) - r i, v₂⟫) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have hE := H.orientation
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  have l0 : 0 < l := hm.trans_le hl
  have hu : m • a + (-l) • b + (l - m) • c ≠ 0 := by
    have := ne_of_coord hD (x₀ := 0) (y₀ := 0) (z₀ := 0) (x₁ := m) (y₁ := -l) (z₁ := l - m) (.inl (by linarith))
    simpa only [zero_smul, add_zero] using this
  obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
  obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
  obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
  have q := sub_nonneg.2 hl
  have k3 := k1.trans_le k2
  have q1 := mul_pos R0 hm
  have q2 := mul_pos R0 l0
  have q3 := mul_pos R0 k3
  have q4 := mul_nonneg R0.le (sub_nonneg.2 k2)
  have q5 := mul_pos R0 k1
  have q6 := mul_nonneg R0.le q
  have r1 := mul_pos h9 l0
  have r2 := mul_nonneg h8.le q
  have r3 := mul_pos h3 l0
  have r4 := mul_nonneg h2.le q
  have r5 := mul_pos h6 l0
  have r6 := mul_nonneg h5.le q
  have t1 := mul_pos h1 l0
  have t2 := mul_pos h2 hm
  have t3 := mul_pos h4 l0
  have t4 := mul_pos h5 hm
  have t5 := mul_pos h7 l0
  have t6 := mul_pos h8 hm
  have w1 : d₀ * d₁ < b₁ * a₀ := mul_lt_mul'' c01 c10 h1.le h5.le
  refine hasInwardMotion_of_lexView _ _ _ v₂ hu (k := 5) (by norm_num) r ?_ ?_ ?_ ⟨p, hp⟩
  · subst hr; intro i; fin_cases i <;> simp [solid]
  · subst hr
    intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [hm, l0, k3, q1, q2, q3, r1, r2, r3, r4, t1, t2, t5, t6])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
  · subst hr
    intro y hy hne i
    simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [hm, l0, k3, q1, q2, q3, r1, r2, r3, r4, t1, t2, t5, t6])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
      | exact LN ((mul_nonneg hD.le (by linarith only [q, q6])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
          ((mul_pos hD (by linarith only [hd])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [hm, l0, k1, q5, r5, r6, t3, t4])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
      | exact LN ((mul_nonneg hD.le (by linarith only [q4])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
          ((mul_pos hD (by linarith only [hE, w1])).trans_eq (det_coord a b c _ _ _ _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)

/-- The first and the third point of the small triangle are not both peaks together with `a`. -/
theorem peaks {I J M : ℝ} (hI : 0 < I) (hM : 0 < M) (pa : 0 < a₀) (c02 : d₀ < a₂) (c20 : d₂ < b₀) (T : d₀ * b₂ < a₀ * a₂) (hh : (1 - b₀) * b₂ < a₀ * (1 - d₂)) (hJ : 0 < J) :
    d₀ * I - a₀ * J - b₀ * M < -M ∨ d₀ * I - a₀ * J - b₀ * M < a₂ * I - b₂ * J - d₂ * M := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  have p1 := mul_pos hI (sub_pos.2 c02)
  have p2 := mul_pos hM (sub_pos.2 c20)
  rcases le_total b₂ a₀ with h | h
  · have := mul_nonneg hJ.le (sub_nonneg.2 h); linarith
  · have e1 := mul_le_mul_of_nonneg_left h2 pa.le
    have e2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)
    have e3 := mul_pos hI (sub_pos.2 T)
    have e4 := mul_pos hM (sub_pos.2 hh)
    linarith

theorem chord_aux (hD : 0 < Minimality.det3 a b c) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd0 : d₀ < R) (hd : d₂ < R) (T : d₀ * b₂ < a₀ * a₂) (hm : 0 < m) (hl : m ≤ l)
    (k1 : 0 < (a₂ - b₁) * l + (b₂ - d₁) * m) (k2 : (a₂ - b₁) * l + (b₂ - d₁) * m ≤ (a₂ - d₀) * l + (b₂ - a₀) * m)
    (hI : 0 < m * ⟪a, a⟫ - l * ⟪a, b⟫ + (l - m) * ⟪a, c⟫) (hJ : m * ⟪a, b⟫ - l * ⟪b, b⟫ + (l - m) * ⟪b, c⟫ < 0) (hM : m * ⟪a, c⟫ - l * ⟪b, c⟫ + (l - m) * ⟪c, c⟫ < 0) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  have i1 : ⟪a, m • a + (-l) • b + (l - m) • c⟫ = m * ⟪a, a⟫ - l * ⟪a, b⟫ + (l - m) * ⟪a, c⟫ := by
    simp only [inner_add_right, real_inner_smul_right]; ring
  have i2 : ⟪b, m • a + (-l) • b + (l - m) • c⟫ = m * ⟪a, b⟫ - l * ⟪b, b⟫ + (l - m) * ⟪b, c⟫ := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm a b]; ring
  have i3 : ⟪c, m • a + (-l) • b + (l - m) • c⟫ = m * ⟪a, c⟫ - l * ⟪b, c⟫ + (l - m) * ⟪c, c⟫ := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm a c, real_inner_comm b c]; ring
  have pk := peaks hI (neg_pos.2 hM) H.pa₀ H.c02 H.c20 T (H.hidden hd0) (neg_pos.2 hJ)
  have ic := fun x₀ y₀ z₀ x₁ y₁ z₁ => inner_coord a b c (m • a + (-l) • b + (l - m) • c) x₀ y₀ z₀ x₁ y₁ z₁
  simp only [i1, i2, i3] at ic
  obtain ⟨I, eI⟩ : ∃ I, I = m * ⟪a, a⟫ - l * ⟪a, b⟫ + (l - m) * ⟪a, c⟫ := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = m * ⟪a, b⟫ - l * ⟪b, b⟫ + (l - m) * ⟪b, c⟫ := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M, M = m * ⟪a, c⟫ - l * ⟪b, c⟫ + (l - m) * ⟪c, c⟫ := ⟨_, rfl⟩
  simp only [← eI, ← eJ, ← eM] at hI hJ hM pk ic
  have x3 : ∀ v₂ : ℝ³, LexPos3 ⟪(a₂ • a + b₂ • b + d₂ • c) - (d₀ • a + a₀ • b + b₀ • c), m • a + (-l) • b + (l - m) • c⟫
        ⟪(a₂ • a + b₂ • b + d₂ • c) - (d₀ • a + a₀ • b + b₀ • c), (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c⟫ ⟪(a₂ • a + b₂ • b + d₂ • c) - (d₀ • a + a₀ • b + b₀ • c), v₂⟫ ∨
      LexPos3 ⟪((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) - (d₀ • a + a₀ • b + b₀ • c), m • a + (-l) • b + (l - m) • c⟫
        ⟪((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) - (d₀ • a + a₀ • b + b₀ • c), (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c⟫
        ⟪((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) - (d₀ • a + a₀ • b + b₀ • c), v₂⟫ := fun v₂ => by
    rcases pk with h | h
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith only [h]) (ic _ _ _ _ _ _).symm))
    · exact .inl (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
  rcases lex_total (ne_of_coord hD (x₀ := 1) (y₀ := 0) (z₀ := 0) (x₁ := a₂) (y₁ := b₂) (z₁ := d₂) (.inr (.inl (by linarith [H.pb₂])))) (m • a + (-l) • b + (l - m) • c)
      ((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) with k | k
  · refine chord_outline hD H hd hm hl k1 k2 ((a₂ • a + b₂ • b + d₂ • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 2 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
    · exact .inr k
    · exact absurd rfl hi
    · exact x3 _
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
  · refine chord_outline hD H hd hm hl k1 k2 ((a₂ • a + b₂ • b + d₂ • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) 1 _ rfl fun i hi => ?_
    fin_cases i
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))
    · exact absurd rfl hi
    · exact .inl k
    · exact x3 _
    · exact .inr (L0 (lt_of_lt_of_eq (by linarith) (ic _ _ _ _ _ _).symm))

/-- **The height of `c`.** In the direction `m a - l b + (l - m) c`, the vertex `c` is not lower than the tip. -/
theorem chord_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hd0 : d₀ < R) (hd : d₂ < R) (T : d₀ * b₂ < a₀ * a₂) (hm : 0 < m) (hl : m ≤ l)
    (k1 : 0 < (a₂ - b₁) * l + (b₂ - d₁) * m) (k2 : (a₂ - b₁) * l + (b₂ - d₁) * m ≤ (a₂ - d₀) * l + (b₂ - a₀) * m)
    (hI : 0 < m * ⟪a, a⟫ - l * ⟪a, b⟫ + (l - m) * ⟪a, c⟫) (hJ : m * ⟪a, b⟫ - l * ⟪b, b⟫ + (l - m) * ⟪b, c⟫ < 0)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : 0 ≤ m * ⟪a, c⟫ - l * ⟪b, c⟫ + (l - m) * ⟪c, c⟫ := by
  by_contra! hM
  rcases lt_or_gt_of_ne hD with h | h
  · exact hN (isLocallyRupert_of_neg (chord_aux (by rw [det_neg]; linarith) H hd0 hd T hm hl k1 k2 (by simpa only [inner_neg_neg] using hI) (by simpa only [inner_neg_neg] using hJ)
      (by simpa only [inner_neg_neg] using hM)))
  · exact hN (chord_aux h H hd0 hd T hm hl k1 k2 hI hJ hM)

/-! ## The free pentagon -/

/-- The view is `-l a + (l - m) b + m c`, tilted toward `-b` and then much less toward `c`. In this direction `c` is as high as the tip. The outline is `0`, `b`, the third and the first point of the small triangle, and `c`. -/
theorem pentagon_aux (hD : Minimality.det3 a b c < 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₀ * b₂ < a₀ * a₂) (hm : 0 ≤ m) (hl : 0 < l)
    (hml : m * (b₁ - d₀) ≤ (b₀ - a₁) * l) (hbc : ⟪b, c⟫ ≤ 0) (hc : -l * ⟪a, c⟫ + (l - m) * ⟪b, c⟫ + m * ⟪c, c⟫ = 0)
    (hI : -l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫ < 0) (hJ : 0 < -l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫)
    (hR : 0 < a₂ * (-l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫) + b₂ * (-l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫)) :
    IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) := by
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have hE := H.orientation
  have hb1 := H.b₀_lt
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  have cc : 0 < ⟪c, c⟫ := real_inner_self_pos.2 fun h => by rw [h] at hD; simp [Minimality.det3_expand] at hD
  have i1 : ⟪a, (-l) • a + (l - m) • b + m • c⟫ = -l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫ := by
    simp only [inner_add_right, real_inner_smul_right]
  have i2 : ⟪b, (-l) • a + (l - m) • b + m • c⟫ = -l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫ := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm a b]
  have i3 : ⟪c, (-l) • a + (l - m) • b + m • c⟫ = 0 := by
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm a c, real_inner_comm b c]; exact hc
  have ht' : ∀ x y z : ℝ, ⟪x • a + y • b + z • c, (-l) • a + (l - m) • b + m • c⟫ =
      x * (-l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫) + y * (-l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫) := fun x y z => by
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, i1, i2, i3, mul_zero, add_zero]
  obtain ⟨I, eI⟩ : ∃ I, I = -l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫ := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = -l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫ := ⟨_, rfl⟩
  simp only [← eI, ← eJ] at hI hJ hR ht'
  have hR' : 0 < d₀ * I + a₀ * J := by
    refine pos_of_mul_pos_right (a := b₂) ?_ h8.le
    have e1 := mul_pos h2 hR
    have e2 := mul_pos (neg_pos.2 hI) (sub_pos.2 T)
    linarith only [e1, e2]
  have hlam : 0 < b₁ - d₀ := sub_pos.2 c01
  -- the order on the screen
  have y1 : 0 < l * (b₀ - d₂) - m * (a₂ - d₀) := by
    refine pos_of_mul_pos_right (a := b₁ - d₀) ?_ hlam.le
    have e1 := mul_le_mul_of_nonneg_right hml (sub_pos.2 c02).le
    have e2 := mul_pos hl hE
    obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
    obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
    obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
    linarith only [e1, e2]
  have y2 : 0 < l * (1 - b₀) - m * d₀ := by
    refine pos_of_mul_pos_right (a := b₁ - d₀) ?_ hlam.le
    have e1 := mul_le_mul_of_nonneg_right hml h1.le
    have e2 := mul_pos hl (sub_pos.2 g6)
    linarith only [e1, e2]
  have y3 : 0 < l * (a₁ - d₂) - m * (a₂ - b₁) := by
    rcases le_total a₂ b₁ with h | h
    · have e1 := mul_pos hl (sub_pos.2 c21)
      have e2 := mul_nonneg hm (sub_nonneg.2 h)
      linarith only [e1, e2]
    · refine pos_of_mul_pos_right (a := b₁ - d₀) ?_ hlam.le
      have e1 := mul_le_mul_of_nonneg_right hml (sub_nonneg.2 h)
      have e2 := mul_pos hl hE
      obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
      obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
      obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
      linarith only [e1, e2]
  have hlm : 0 < l - m := by
    refine pos_of_mul_pos_right (a := b₁ - d₀) ?_ hlam.le
    have e2 := mul_pos hl (sub_pos.2 c10)
    obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
    obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
    linarith only [e2, hml]
  have q1 := mul_pos R0 hl
  have q2 := mul_nonneg R0.le hm
  have q3 := mul_pos R0 y1
  have q4 := mul_pos R0 y3
  have q5 := mul_nonneg R0.le (sub_nonneg.2 hml)
  have q6 := mul_pos R0 hlm
  have r1 := mul_pos h9 hl
  have r2 := mul_nonneg h7.le hm
  have r3 := mul_pos h3 hl
  have r4 := mul_nonneg h1.le hm
  have r5 := mul_pos h6 hl
  have r6 := mul_nonneg h4.le hm
  have t1 := mul_pos h2 hl
  have t2 := mul_pos h1 hlm
  have t3 := mul_pos h5 hl
  have t4 := mul_pos h4 hlm
  have t5 := mul_pos h8 hl
  have t6 := mul_pos h7 hlm
  refine Minimality.FreePentagon.hasInwardMotion_of_pentagon_next (u := (-l) • a + (l - m) • b + m • c) (v := (0 : ℝ) • a + (-1 : ℝ) • b + (0 : ℝ) • c)
    (w := (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) (T := (0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) (B := (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c)
    (F := a₂ • a + b₂ • b + d₂ • c) (D := d₀ • a + a₀ • b + b₀ • c) (L := (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c)
    (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  iterate 5
    · intro x hx n1 n2
      obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith only [s0]
      obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith only [s1]
      obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith only [s2]
      simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl n1
      | exact absurd rfl n2
      | (simp only [det_coord]
         first
         | exact L0 (mul_pos_of_neg_of_neg hD (by linarith only [hl, hlm, y1, y2, y3, q1, q3, q4, q6, r1, r2, r3, r4, r5, r6, t1, t2, t3, t4, t5, t6]))
         | exact LN (mul_nonneg_of_nonpos_of_nonpos hD.le (by linarith only [hm, q2, q5])) (mul_pos_of_neg_of_neg hD (by linarith only [h9, hE, g6]))
         | exact (mul_nonneg_of_nonpos_of_nonpos hD.le (by linarith only [hm, q2, q5])).eq_or_lt.elim (fun e => .inr ⟨e.symm, .inr ⟨by ring, mul_pos_of_neg_of_neg hD (by linarith only)⟩⟩) L0)
  · rw [det_coord]; exact mul_pos_of_neg_of_neg hD (by linarith)
  · rw [det_coord, det_coord]; exact mul_lt_mul_of_neg_left (by linarith) hD
  · rw [det_coord, det_coord]; exact mul_lt_mul_of_neg_left (by linarith) hD
  · simp only [inner_coord, i3]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm a c, real_inner_comm b c]
    rcases hbc.eq_or_lt with h | h
    · rw [h]; exact .inr ⟨by ring, .inr ⟨by ring, by linarith⟩⟩
    · exact L1 (by ring) (by linarith)
  · rw [ht', ht']; linarith only [hJ]
  · rw [ht', ht']; linarith
  · rw [ht', ht']; linarith
  · simpa only [zero_smul, one_smul, add_zero, zero_add, sub_zero] using hbc

/-- **The heights of `a` and `b`,** in the direction where `c` is as high as the tip. -/
theorem pentagon_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₀ * b₂ < a₀ * a₂) (hm : 0 ≤ m) (hl : 0 < l)
    (hml : m * (b₁ - d₀) ≤ (b₀ - a₁) * l) (hbc : ⟪b, c⟫ ≤ 0) (hc : -l * ⟪a, c⟫ + (l - m) * ⟪b, c⟫ + m * ⟪c, c⟫ = 0)
    (hI : -l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫ < 0) (hJ : 0 < -l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) :
    b₂ * (-l * ⟪a, b⟫ + (l - m) * ⟪b, b⟫ + m * ⟪b, c⟫) ≤ a₂ * -(-l * ⟪a, a⟫ + (l - m) * ⟪a, b⟫ + m * ⟪a, c⟫) := by
  by_contra! h
  rcases lt_or_gt_of_ne hD with hd | hd
  · exact hN (pentagon_aux hd H hab T hm hl hml hbc hc hI hJ (by linarith))
  · refine hN (isLocallyRupert_of_neg (pentagon_aux (l := l) (m := m) (by rw [det_neg]; linarith) H hab T hm hl hml ?_ ?_ ?_ ?_ ?_)) <;> simp only [inner_neg_neg]
    exacts [hbc, hc, hI, hJ, by linarith]

/-! ## The rows -/

theorem solid_swap₀₁ : solid b a c d₁ b₁ a₁ a₀ d₀ b₀ b₂ a₂ d₂ = solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂ := by
  simp only [solid, add_comm (_ • b) (_ • a)]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem solid_swap₁₂ : solid a c b d₀ b₀ a₀ a₂ d₂ b₂ b₁ a₁ d₁ = solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂ := by
  simp only [solid, add_right_comm _ (_ • c) (_ • b)]
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem det_swap₀₁ (h : Minimality.det3 a b c ≠ 0) : Minimality.det3 b a c ≠ 0 := fun h0 => h (by simp only [Minimality.det3_expand] at h0 ⊢; linarith)

theorem det_swap₁₂ (h : Minimality.det3 a b c ≠ 0) : Minimality.det3 a c b ≠ 0 := fun h0 => h (by simp only [Minimality.det3_expand] at h0 ⊢; linarith)

/-- Exchange the first two indices. -/
theorem Coefficients.swap₀₁ (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) : Coefficients R d₁ b₁ a₁ a₀ d₀ b₀ b₂ a₂ d₂ := by
  obtain ⟨R0, h1, h2, h3, h4, h5, h6, h7, h8, h9, s0, s1, s2, c01, c02, c10, c12, c20, c21, g1, g2, g3, g4, g5, g6⟩ := H
  exact ⟨R0, h5, h4, h6, h2, h1, h3, h8, h7, h9, by linarith, by linarith only [s0], by linarith, c10, c12, c01, c02, c21, c20, g3, g4, g1,
    g2, g6, g5⟩

/-- The smallest coefficients are not large. -/
theorem small (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) :
    d₀ < R ∧ d₁ < R ∧ d₂ < R := by
  have h : d₀ + d₁ + d₂ ≤ R := not_lt.1 fun h => hN (isLocallyRupert_of_large hD H h)
  have h1 := H.pd₀
  have h2 := H.pd₁
  have h3 := H.pd₂
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The three angles at the tip are not acute.** -/
theorem inners_nonpos (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) :
    ⟪a, b⟫ ≤ 0 ∧ ⟪a, c⟫ ≤ 0 ∧ ⟪b, c⟫ ≤ 0 := by
  obtain ⟨k0, k1, _⟩ := small hD H hN
  exact ⟨inner_nonpos hD H k0 hN, inner_nonpos (det_swap₁₂ hD) H.swap k0 (by rwa [solid_swap₁₂]),
    inner_nonpos (det_swap₁₂ (det_swap₀₁ hD)) H.swap₀₁.swap k1 (by rwa [solid_swap₁₂, solid_swap₀₁])⟩

theorem self_pos (hD : Minimality.det3 a b c ≠ 0) : 0 < ⟪a, a⟫ ∧ 0 < ⟪b, b⟫ ∧ 0 < ⟪c, c⟫ := by
  refine ⟨?_, ?_, ?_⟩ <;> refine real_inner_self_pos.2 fun h => hD ?_ <;> rw [h] <;> simp [Minimality.det3_expand]

/-- **The first inequality.** Look nearly from `b` to `a`. -/
theorem first_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₀ * b₂ < a₀ * a₂)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : ⟪b, c⟫ ≤ ⟪a, c⟫ := by
  obtain ⟨k0, _, k2⟩ := small hD H hN
  obtain ⟨n1, _, _⟩ := inners_nonpos hD H hN
  obtain ⟨p1, p2, _⟩ := self_pos hD
  have := chord_row (l := 1) (m := 1) hD H k0 k2 T one_pos le_rfl (by linarith [H.s₁, H.s₂, H.c21]) (by linarith only [hab, H.s₀, H.s₁])
    (by linarith) (by linarith) hN
  linarith

/-- **The second inequality.** Look nearly along the side of the small triangle that belongs to `a` and `b`. -/
theorem second_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₁ * a₂ < b₁ * b₂)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : (⟪a, c⟫ - ⟪b, c⟫) * (b₁ - d₀) ≤ (b₀ - a₁) * (⟪c, c⟫ - ⟪b, c⟫) := by
  obtain ⟨_, k1, k2⟩ := small hD H hN
  obtain ⟨n1, n2, n3⟩ := inners_nonpos hD H hN
  obtain ⟨p1, p2, p3⟩ := self_pos hD
  have hE := H.orientation
  have s0 := H.s₀
  have s1 := H.s₁
  have s2 := H.s₂
  have hm : 0 < a₀ - d₁ := sub_pos.2 H.c10
  have hl : 0 < b₁ - d₀ := sub_pos.2 H.c01
  have e : b₁ - d₀ - (a₀ - d₁) = b₀ - a₁ := by linarith only [s0, s1]
  have ba := real_inner_comm a b
  by_contra! hM
  have hI : 0 < (a₀ - d₁) * ⟪b, b⟫ - (b₁ - d₀) * ⟪b, a⟫ + (b₀ - a₁) * ⟪b, c⟫ := by
    have y0 : 0 < ⟪c, c⟫ - ⟪b, c⟫ := by linarith
    have cs := real_inner_mul_inner_self_le b c
    refine pos_of_mul_pos_right (a := ⟪c, c⟫ - ⟪b, c⟫) ?_ y0.le
    have x1 : (b₀ - a₁) * (⟪c, c⟫ - ⟪b, c⟫) < (b₁ - d₀) * -⟪b, c⟫ := by linarith only [hM, mul_nonneg hl.le (neg_nonneg.2 n2)]
    have x2 := mul_le_mul_of_nonneg_right x1.le (neg_nonneg.2 n3)
    have x3 := mul_pos (sub_pos.2 x1) p2
    have x4 := mul_nonneg hl.le (sub_nonneg.2 cs)
    have x5 := mul_nonneg y0.le (mul_nonneg hl.le (neg_nonneg.2 n1))
    rw [ba]
    have : (⟪c, c⟫ - ⟪b, c⟫) * ((a₀ - d₁) * ⟪b, b⟫ - (b₁ - d₀) * ⟪a, b⟫ + (b₀ - a₁) * ⟪b, c⟫) =
        ((b₁ - d₀) * -⟪b, c⟫ - (b₀ - a₁) * (⟪c, c⟫ - ⟪b, c⟫)) * ⟪b, b⟫ + (b₁ - d₀) * (⟪b, b⟫ * ⟪c, c⟫ - ⟪b, c⟫ * ⟪b, c⟫) +
          (⟪c, c⟫ - ⟪b, c⟫) * ((b₁ - d₀) * -⟪a, b⟫) + ((b₁ - d₀) * -⟪b, c⟫ * -⟪b, c⟫ - (b₀ - a₁) * (⟪c, c⟫ - ⟪b, c⟫) * -⟪b, c⟫) := by
      rw [← e]; ring
    rw [this]; linarith
  have hJ : (a₀ - d₁) * ⟪b, a⟫ - (b₁ - d₀) * ⟪a, a⟫ + (b₀ - a₁) * ⟪a, c⟫ < 0 := by
    rw [ba]
    linarith [mul_nonneg hm.le (neg_nonneg.2 n1), mul_pos hl p1, mul_nonneg (sub_nonneg.2 hab) (neg_nonneg.2 n2)]
  have := chord_row (l := b₁ - d₀) (m := a₀ - d₁) (det_swap₀₁ hD) H.swap₀₁ k1 k2 T hm (by linarith) (by
      obtain rfl : b₀ = 1 + R - d₀ - a₀ := by linarith
      obtain rfl : a₁ = 1 + R - b₁ - d₁ := by linarith
      obtain rfl : d₂ = 1 + R - a₂ - b₂ := by linarith
      linarith) (by linarith) (by rw [e]; exact hI) (by rw [e]; exact hJ) (by rwa [solid_swap₀₁])
  rw [e, show a₀ - d₁ = b₁ - d₀ - (b₀ - a₁) by linarith only [s0, s1]] at this
  linarith

theorem inner_sq_lt (hD : Minimality.det3 a b c ≠ 0) : ⟪b, c⟫ ^ 2 < ⟪b, b⟫ * ⟪c, c⟫ := by
  have h : MinimalityExtra.det3 b c a ≠ 0 := fun h' => hD (by simp only [Minimality.det3_expand]; simp only [MinimalityExtra.det3] at h'; linarith)
  have := ParallelTriangles.sq_lt h (t := -⟪b, c⟫) (by ring)
  rwa [neg_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at this

/-- **The third inequality.** The numbers `n₀`, `n₁`, `n₂` are the coefficients of the vector that has the inner product `1` with `a`, `b`, and `c`. -/
theorem third_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₀ * b₂ < a₀ * a₂) (T' : d₁ * a₂ < b₁ * b₂)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) {n₀ n₁ n₂ : ℝ} (e₀ : n₀ * ⟪a, a⟫ + n₁ * ⟪a, b⟫ + n₂ * ⟪a, c⟫ = 1)
    (e₁ : n₀ * ⟪a, b⟫ + n₁ * ⟪b, b⟫ + n₂ * ⟪b, c⟫ = 1) (e₂ : n₀ * ⟪a, c⟫ + n₁ * ⟪b, c⟫ + n₂ * ⟪c, c⟫ = 1) : b₂ * n₀ ≤ a₂ * n₁ := by
  have r1 := first_row hD H hab T hN
  have r2 := second_row hD H hab T' hN
  obtain ⟨m1, m2, m3⟩ := inners_nonpos hD H hN
  obtain ⟨p1, p2, p3⟩ := self_pos hD
  have cs := inner_sq_lt hD
  have hl : 0 < ⟪c, c⟫ - ⟪b, c⟫ := by linarith only [r1, m2, p3]
  have hlm : 0 < ⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫) := by linarith only [m2, p3]
  have hI : -(⟪c, c⟫ - ⟪b, c⟫) * ⟪a, a⟫ + (⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫)) * ⟪a, b⟫ + (⟪a, c⟫ - ⟪b, c⟫) * ⟪a, c⟫ < 0 := by
    linarith only [mul_pos hl p1, mul_nonneg hlm.le (neg_nonneg.2 m1), mul_nonneg (sub_nonneg.2 r1) (neg_nonneg.2 m2)]
  have hJ : 0 < -(⟪c, c⟫ - ⟪b, c⟫) * ⟪a, b⟫ + (⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫)) * ⟪b, b⟫ + (⟪a, c⟫ - ⟪b, c⟫) * ⟪b, c⟫ := by
    linarith [mul_nonneg hl.le (neg_nonneg.2 m1), mul_nonneg (neg_nonneg.2 m2) (show 0 ≤ ⟪b, b⟫ - ⟪b, c⟫ by linarith only [r1, m2, p2])]
  have r3 := pentagon_row hD H hab T (sub_nonneg.2 r1) hl r2 m3 (by ring) hI hJ hN
  obtain ⟨I, eI⟩ : ∃ I, I = -(⟪c, c⟫ - ⟪b, c⟫) * ⟪a, a⟫ + (⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫)) * ⟪a, b⟫ + (⟪a, c⟫ - ⟪b, c⟫) * ⟪a, c⟫ := ⟨_, rfl⟩
  obtain ⟨J, eJ⟩ : ∃ J, J = -(⟪c, c⟫ - ⟪b, c⟫) * ⟪a, b⟫ + (⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫)) * ⟪b, b⟫ + (⟪a, c⟫ - ⟪b, c⟫) * ⟪b, c⟫ := ⟨_, rfl⟩
  have key : n₀ * I + n₁ * J = 0 := by
    rw [eI, eJ]
    linear_combination -(⟪c, c⟫ - ⟪b, c⟫) * e₀ + (⟪c, c⟫ - ⟪b, c⟫ - (⟪a, c⟫ - ⟪b, c⟫)) * e₁ + (⟪a, c⟫ - ⟪b, c⟫) * e₂
  rw [← eI, ← eJ] at r3
  rw [← eI] at hI
  rw [← eJ] at hJ
  have hn : 0 ≤ n₁ := by
    by_contra! h
    have h0 : n₀ < 0 := by
      by_contra! h'
      linarith [mul_nonneg h' (neg_nonneg.2 hI.le), mul_pos (neg_pos.2 h) hJ]
    have q1 : 0 ≤ n₀ * (n₀ * ⟪a, a⟫ + n₁ * ⟪a, b⟫) + n₁ * (n₀ * ⟪a, b⟫ + n₁ * ⟪b, b⟫) := by
      refine (real_inner_self_nonneg (x := n₀ • a + n₁ • b)).trans_eq ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm a b]; ring
    have q2 : 0 ≤ n₀ * (n₀ * ⟪a, a⟫ + n₁ * ⟪a, b⟫ + n₂ * ⟪a, c⟫) + n₁ * (n₀ * ⟪a, b⟫ + n₁ * ⟪b, b⟫ + n₂ * ⟪b, c⟫) + n₂ * (n₀ * ⟪a, c⟫ + n₁ * ⟪b, c⟫ + n₂ * ⟪c, c⟫) := by
      refine (real_inner_self_nonneg (x := n₀ • a + n₁ • b + n₂ • c)).trans_eq ?_
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]; ring
    rw [e₀, e₁, e₂] at q2
    rcases le_total 0 n₂ with h2 | h2
    · rw [show n₀ * ⟪a, a⟫ + n₁ * ⟪a, b⟫ = 1 - n₂ * ⟪a, c⟫ by linarith only [e₀], show n₀ * ⟪a, b⟫ + n₁ * ⟪b, b⟫ = 1 - n₂ * ⟪b,
        c⟫ by linarith only [e₁]] at q1
      linarith [mul_nonneg h2 (mul_nonneg (neg_nonneg.2 h0.le) (neg_nonneg.2 m2)), mul_nonneg h2 (mul_nonneg (neg_nonneg.2 h.le) (neg_nonneg.2 m3))]
    · linarith
  refine le_of_mul_le_mul_right ?_ (neg_pos.2 hI)
  linarith [mul_le_mul_of_nonneg_right r3 hn, congrArg (b₂ * ·) key]

/-! ## Three deviations of one sign -/

/-- The third inequality if `a - b` is perpendicular to `c`. -/
theorem weight_row (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (hab : a₁ ≤ b₀) (T : d₀ * b₂ < a₀ * a₂) (h : ⟪a, c⟫ = ⟪b, c⟫)
    (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) : b₂ * (⟪b, b⟫ - ⟪a, b⟫) ≤ a₂ * (⟪a, a⟫ - ⟪a, b⟫) := by
  obtain ⟨m1, _, m3⟩ := inners_nonpos hD H hN
  obtain ⟨p1, p2, _⟩ := self_pos hD
  have := pentagon_row (l := 1) (m := 0) hD H hab T le_rfl one_pos (by linarith only [hab]) m3 (by linarith) (by linarith) (by linarith) hN
  linarith

/-- **Three deviations of one sign.** If there is no locally Rupert passage, then the small triangle is not distorted. -/
theorem undistorted (hD : Minimality.det3 a b c ≠ 0) (H : Coefficients R d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂) (h₀ : a₁ ≤ b₀) (h₁ : a₂ ≤ b₁) (h₂ : a₀ ≤ b₂)
    (T₀ : d₀ * b₂ < a₀ * a₂) (T₁ : d₁ * b₀ < a₁ * a₀) (T₂ : d₂ * b₁ < a₂ * a₁) (hN : ¬ IsLocallyRupert (solid a b c d₀ a₀ b₀ b₁ d₁ a₁ a₂ b₂ d₂)) :
    a₁ = b₀ ∧ a₂ = b₁ ∧ a₀ = b₂ := by
  have D1 := det_swap₁₂ (det_swap₀₁ hD)
  have D2 := det_swap₁₂ (det_swap₀₁ D1)
  have H1 := H.swap₀₁.swap
  have H2 := H1.swap₀₁.swap
  have N1 : ¬ IsLocallyRupert (solid b c a d₁ a₁ b₁ b₂ d₂ a₂ a₀ b₀ d₀) := by rwa [solid_swap₁₂, solid_swap₀₁]
  have N2 : ¬ IsLocallyRupert (solid c a b d₂ a₂ b₂ b₀ d₀ a₀ a₁ b₁ d₁) := by rwa [solid_swap₁₂, solid_swap₀₁]
  have r0 := first_row hD H h₀ T₀ hN
  have r1 := first_row D1 H1 h₁ T₁ N1
  have r2 := first_row D2 H2 h₂ T₂ N2
  have ca := real_inner_comm a c
  have cb := real_inner_comm b c
  have ba := real_inner_comm a b
  have w0 := weight_row hD H h₀ T₀ (by linarith) hN
  have w1 := weight_row D1 H1 h₁ T₁ (by linarith) N1
  have w2 := weight_row D2 H2 h₂ T₂ (by linarith) N2
  obtain ⟨m1, m2, m3⟩ := inners_nonpos hD H hN
  obtain ⟨p1, p2, p3⟩ := self_pos hD
  obtain ⟨x, ex⟩ : ∃ x, x = ⟪a, a⟫ - ⟪a, b⟫ := ⟨_, rfl⟩
  obtain ⟨y, ey⟩ : ∃ y, y = ⟪b, b⟫ - ⟪a, b⟫ := ⟨_, rfl⟩
  obtain ⟨z, ez⟩ : ∃ z, z = ⟪c, c⟫ - ⟪a, b⟫ := ⟨_, rfl⟩
  rw [← ex, ← ey] at w0
  rw [show ⟪c, c⟫ - ⟪b, c⟫ = z by linarith, show ⟪b, b⟫ - ⟪b, c⟫ = y by linarith] at w1
  rw [show ⟪a, a⟫ - ⟪c, a⟫ = x by linarith, show ⟪c, c⟫ - ⟪c, a⟫ = z by linarith] at w2
  have x0 : 0 < x := by linarith
  have y0 : 0 < y := by linarith
  have z0 : 0 < z := by linarith
  have q1 := H.pa₀
  have q2 := H.pa₁
  have q3 := H.pa₂
  have q4 := H.pb₀
  have q5 := H.pb₁
  have q6 := H.pb₂
  have hp : b₂ * b₀ * b₁ ≤ a₂ * a₀ * a₁ := by
    refine le_of_mul_le_mul_right (a := x * y * z) ?_ (by positivity)
    have := mul_le_mul (mul_le_mul w0 w1 (by positivity) (by positivity)) w2 (by positivity) (by positivity)
    linarith
  refine ⟨h₀.antisymm (not_lt.1 fun h => hp.not_gt ?_), h₁.antisymm (not_lt.1 fun h => hp.not_gt ?_), h₂.antisymm (not_lt.1 fun h => hp.not_gt ?_)⟩
  · calc a₂ * a₀ * a₁ < a₂ * a₀ * b₀ := mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ b₁ * b₂ * b₀ := by gcongr
      _ = b₂ * b₀ * b₁ := by ring
  · calc a₂ * a₀ * a₁ = a₀ * a₁ * a₂ := by ring
      _ < a₀ * a₁ * b₁ := mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ b₂ * b₀ * b₁ := by gcongr
  · calc a₂ * a₀ * a₁ = a₂ * a₁ * a₀ := by ring
      _ < a₂ * a₁ * b₂ := mul_lt_mul_of_pos_left h (by positivity)
      _ ≤ b₁ * b₀ * b₂ := by gcongr
      _ = b₂ * b₀ * b₁ := by ring

/-- An example with a distorted triangle. -/
theorem example_coefficients : Coefficients (9 / 10) (3 / 10) (75 / 100) (85 / 100) (85 / 100) (3 / 10) (75 / 100) (75 / 100) (85 / 100) (3 / 10) := by
  constructor <;> norm_num

/-! ## The coefficients as a matrix -/

section Matrix

variable {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {i j k : Fin 3}

theorem sum_eq {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik | rfl | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)

theorem cases_eq (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (l : Fin 3) : l = i ∨ l = j ∨ l = k := by omega

theorem solid_eq (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    solid (p i) (p j) (p k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) = {0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j := by
  have c := cases_eq hij hjk hik
  have e : ∀ l, ∑ m, q l m • p m = q l i • p i + q l j • p j + q l k • p k := fun l => sum_eq _ hij hjk hik
  have e' : ({0, p 0, p 1, p 2} : Finset ℝ³) = {0} ∪ Finset.univ.image p := by
    ext v; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ]
    simp [eq_comm]
  rw [e']
  simp only [e, solid, zero_smul, one_smul, add_zero, zero_add]
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h | h | h | h | h | h)
    exacts [.inl (.inl h), .inl (.inr ⟨i, h.symm⟩), .inl (.inr ⟨j, h.symm⟩), .inl (.inr ⟨k, h.symm⟩), .inr ⟨i, h.symm⟩, .inr ⟨j, h.symm⟩, .inr ⟨k, h.symm⟩]
  · rintro ((h | ⟨l, h⟩) | ⟨l, h⟩)
    · exact .inl h
    · rcases c l with rfl | rfl | rfl <;> simp [h]
    · rcases c l with rfl | rfl | rfl <;> simp [h]

theorem det_ne (hli : LinearIndependent ℝ p) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : Minimality.det3 (p i) (p j) (p k) ≠ 0 := by
  have h' := ContactMirror.det3_ne_zero (by convert hli using 1; funext i; fin_cases i <;> rfl)
  have h : Minimality.det3 (p 0) (p 1) (p 2) ≠ 0 := fun h0 => h' (by simp only [Minimality.det3_expand] at h0; simp only [MinimalityExtra.det3]; exact h0)
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  first
  | exact absurd rfl hij
  | exact absurd rfl hjk
  | exact absurd rfl hik
  | exact h
  | exact det_swap₀₁ h
  | exact det_swap₁₂ h
  | exact det_swap₁₂ (det_swap₀₁ h)
  | exact det_swap₀₁ (det_swap₁₂ h)
  | exact det_swap₀₁ (det_swap₁₂ (det_swap₀₁ h))

/-- The conditions for the matrix: positive entries, the diagonal entry is the smallest one in its column, the row sums are equal and larger than `1`, and the shadow along each `p j` is a quadrilateral. -/
def Conditions (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < q i i) ∧ (∀ i j, i ≠ j → q j j < q i j) ∧ 1 < ∑ j, q 0 j ∧ (∀ i j, ∑ l, q i l = ∑ l, q j l) ∧
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i)

/-- The diagonal entry is the smallest one in its column, if it is not larger than the other entries of its row and the other conditions hold. -/
theorem diag_lt (h0 : ∀ i, 0 < q i i) (h1 : ∀ i j, i ≠ j → q i i < q i j ∧ q i j < 1)
    (h : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → q k k * (1 - q j i) < q j k * (1 - q k i) ∧ q i i * q k j < q i j * q k i) (hij : i ≠ j) : q j j < q i j := by
  obtain ⟨l, hl, hl'⟩ : ∃ l, l ≠ i ∧ l ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have p := fun i j (k : i ≠ j) => (h0 i).trans (h1 i j k).1
  rcases le_total (q i l) (q j l) with k | k
  · have a := (h l i j hl hij hl').1
    by_contra! c
    linarith [mul_le_mul_of_nonneg_right c (sub_nonneg.2 (h1 j l hl'.symm).2.le), mul_le_mul_of_nonneg_left (sub_le_sub_left k 1) (h0 j).le]
  · have a := (h j l i hl'.symm hl hij.symm).2
    by_contra! c
    linarith [mul_le_mul_of_nonneg_left k (h0 j).le, mul_le_mul_of_nonneg_right c (p j l hl'.symm).le]

theorem Conditions.coefficients (H : Conditions q) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    Coefficients (∑ m, q 0 m - 1) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) := by
  obtain ⟨h0, hd, h1, hs, hg⟩ := H
  have o : ∀ l m, l ≠ m → 0 < q l m := fun l m h => (h0 m).trans (hd l m h)
  have s : ∀ l, q l i + q l j + q l k = 1 + (∑ m, q 0 m - 1) := fun l => by rw [← sum_eq (q l) hij hjk hik, hs l 0]; ring
  have g : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → (1 - q j i) * q k k < (1 - q k i) * q j k := fun i j k a b c => by linarith [hg i j k a b c]
  exact ⟨by linarith, h0 i, o _ _ hij, o _ _ hik, o _ _ hij.symm, h0 j, o _ _ hjk, o _ _ hik.symm, o _ _ hjk.symm, h0 k, s i, by linarith [s j], s k,
    hd _ _ hij.symm, hd _ _ hik.symm, hd _ _ hij, hd _ _ hjk.symm, hd _ _ hik, hd _ _ hjk, g i j k hij hjk hik, g i k j hik hjk.symm hij, g j i k hij.symm hik hjk,
    g j k i hjk hik.symm hij.symm, g k i j hik.symm hij hjk.symm, g k j i hjk.symm hij.symm hik.symm⟩

/-- The three inequalities. -/
theorem rows_of_matrix (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (H : Conditions q) (T : q i i * q k j < q i j * q k i) (T' : q j j * q k i < q j i * q k j)
    (hD : q j k ≤ q i k) (hN : ¬ IsLocallyRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j)) :
    0 ≤ ⟪p i, p k⟫ - ⟪p j, p k⟫ ∧ (⟪p i, p k⟫ - ⟪p j, p k⟫) * (q j i - q i i) ≤ (q i k - q j k) * (‖p k‖ ^ 2 - ⟪p j, p k⟫) ∧
      ∀ n : Fin 3 → ℝ, (∀ l, ⟪∑ m, n m • p m, p l⟫ = 1) → q k j * n i ≤ q k i * n j := by
  have C := H.coefficients hij hjk hik
  have D := det_ne hli hij hjk hik
  rw [← solid_eq p q hij hjk hik] at hN
  refine ⟨sub_nonneg.2 (first_row D C hD T hN), ?_, fun n hn => ?_⟩
  · rw [← real_inner_self_eq_norm_sq]; exact second_row D C hD T' hN
  · have e : ∀ l, n i * ⟪p i, p l⟫ + n j * ⟪p j, p l⟫ + n k * ⟪p k, p l⟫ = 1 := fun l => by
      rw [← hn l, sum_eq _ hij hjk hik]; simp only [inner_add_left, real_inner_smul_left]
    refine third_row D C hD T T' hN (n₂ := n k) ?_ ?_ ?_
    · have := e i; rwa [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k)] at this
    · have := e j; rwa [real_inner_comm (p j) (p k)] at this
    · exact e k

/-- Three deviations of one sign. -/
theorem undistorted_of_matrix (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (H : Conditions q)
    (T₀ : q i i * q k j < q i j * q k i) (T₁ : q j j * q i k < q j k * q i j) (T₂ : q k k * q j i < q k i * q j k)
    (h₀ : q j k ≤ q i k) (h₁ : q k i ≤ q j i) (h₂ : q i j ≤ q k j) (hN : ¬ IsLocallyRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j)) :
    q j k = q i k ∧ q k i = q j i ∧ q i j = q k j := by
  rw [← solid_eq p q hij hjk hik] at hN
  exact undistorted (det_ne hli hij hjk hik) (H.coefficients hij hjk hik) h₀ h₁ h₂ T₀ T₁ T₂ hN

/-- Three deviations of one sign: uniqueness. -/
theorem symmetric_of_matrix (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hli : LinearIndependent ℝ p) (H : Conditions q)
    (T₀ : q i i * q k j < q i j * q k i) (T₁ : q j j * q i k < q j k * q i j) (T₂ : q k k * q j i < q k i * q j k)
    (h₀ : q j k ≤ q i k) (h₁ : q k i ≤ q j i) (h₂ : q i j ≤ q k j) (hN : ¬ IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun i => ∑ j, q i j • p j)) :
    (∃ x z, ∀ l m, q l m = if l = m then z else x) ∧ (‖p i‖ = ‖p j‖ ∧ ‖p j‖ = ‖p k‖) ∧ ⟪p i, p j⟫ = ⟪p j, p k⟫ ∧ ⟪p j, p k⟫ = ⟪p i, p k⟫ := by
  obtain ⟨e0, e1, e2⟩ := undistorted_of_matrix hij hjk hik hli H T₀ T₁ T₂ h₀ h₁ h₂ fun h => hN h.isRupert
  have C := H.coefficients hij hjk hik
  have b1 := C.b₀_lt
  have b2 := C.a₀_lt
  have b3 := C.swap₀₁.a₀_lt
  have hD := det_ne hli hij hjk hik
  have hdet : MinimalityExtra.det3 (p i) (p j) (p k) ≠ 0 :=
    fun h => hD (by simp only [Minimality.det3_expand]; simp only [MinimalityExtra.det3] at h; linarith only [h])
  obtain ⟨R0, x0, x1, x2, x3, x4, x5, x6, x7, x8, s0, s1, s2, c01, c02, c10, c12, c20, c21, _, _, _, _, _, _⟩ := C
  rw [← solid_eq p q hij hjk hik] at hN
  have E : solid (p i) (p j) (p k) (q i i) (q i j) (q i k) (q j i) (q j j) (q j k) (q k i) (q k j) (q k k) = ParallelTriangles.solid (p i) (p j) (p k) (q j i) (q i j) (q i k) (q j i - q i i) := by
    rw [← ParallelTriangles.solid'_eq]
    simp only [solid, ParallelTriangles.solid']
    rw [show q j i - (q j i - q i i) = q i i by ring, show q i j - (q j i - q i i) = q j j by linarith only [h₀, e0, s0, s1],
      show q i k - (q j i - q i i) = q k k by linarith only [h₁, h₂, e1, e2, s0, s2], e0, e1, e2]
  rw [E] at hN
  obtain ⟨⟨r1, r2⟩, r3⟩ := ParallelTriangles.symmetric_of_not_isRupert hdet (by linarith) (by linarith) (by linarith) (by linarith) b3 b2 b1 (by linarith) hN
  refine ⟨⟨q i j, q i i, fun l m => ?_⟩, r3⟩
  rcases cases_eq hij hjk hik l with rfl | rfl | rfl <;> rcases cases_eq hij hjk hik m with rfl | rfl | rfl <;>
    simp only [hij, hjk, hik, hij.symm, hjk.symm, hik.symm, ite_true,
      ite_false] <;> linarith only [r2, r1, h₀, e0, s0, s1, h₁, e1, h₂, e2, s2]

end Matrix

end MinimalityExtra.TwistedTriangles

end
