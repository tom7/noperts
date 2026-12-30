module

public import MinimalityExtra.SkewMirror
public import MinimalityExtra.AffineFamily
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# All affine images of the family of the Septopert

The solid has the vertices `0`, `a`, `b`, `c` and `z a + x b + x c`, `x a + z b + x c`, `x a + x b + z c`, where `a`, `b`, `c` is any basis of the space, `0 < z < x` and `1 < 2 x + z`.

- `isLocallyRupert_of_tilt`: the view next to `a - b`, if `c` is not perpendicular to `a - b`.
- `isRupert_of_length`: the skew mirror that exchanges `a` and `b`, if `c` is perpendicular to `a - b` and the lengths of `a` and `b` are different.
- `affineSeptopertFamilyIsRupertOrSymmetric`: together.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace SkewFamily

open ContactPassage ContactMirror AffineFamily
open MinimalityExtra.LexView (LexPos3 hasInwardMotion_of_lexView)

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

variable {a b c : ℝ³} {x z : ℝ}

/-! ## Different products -/

theorem det_tilt' (a b c : ℝ³) (k x₀ y₀ z₀ x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    Minimality.det3 ((x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c)) ((x₂ • a + y₂ • b + z₂ • c) - (x₀ • a + y₀ • b + z₀ • c)) (c - k • a) =
      Minimality.det3 a b c * (((x₁ - x₀) * (y₂ - y₀) - (y₁ - y₀) * (x₂ - x₀)) - k * ((y₁ - y₀) * (z₂ - z₀) - (z₁ - z₀) * (y₂ - y₀))) := by
  simp only [Minimality.det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The slope of the tilt. -/
theorem exists_slope (hz : 0 < z) (h1 : 1 < 2 * x + z) : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ 0 < 2 * x - 1 + k * z := by
  obtain ⟨k, k1, k2⟩ := exists_between (show max 0 ((1 - 2 * x) / z) < 1 from max_lt one_pos ((div_lt_one hz).2 (by linarith)))
  rw [max_lt_iff, div_lt_iff₀ hz] at k1
  exact ⟨k, k1.1, k2, by linarith [k1.2]⟩

/-- The corners of the outline, in the view next to `a - b`. -/
noncomputable def rim (a b c : ℝ³) (x z : ℝ) : ZMod 5 → ℝ³ :=
  ![(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, x • a + x • b + z • c, z • a + x • b + x • c, (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c]

/-- The outline of the view next to `a - b`, tilted toward `c - k a`. The second tilt `v` is arbitrary. -/
theorem outline (hD : 0 < Minimality.det3 a b c) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) {k : ℝ} (k0 : 0 < k) (k1 : k < 1) (k2 : 0 < 2 * x - 1 + k * z)
    (hu : a - b ≠ 0) (v : ℝ³)
    (huni : ∃ p : ZMod 5, ∀ i : ZMod 5, i ≠ p →
      LexPos3 (⟪rim a b c x z (i - 1) - rim a b c x z i, a - b⟫) (⟪rim a b c x z (i - 1) - rim a b c x z i, c - k • a⟫) (⟪rim a b c x z (i - 1) - rim a b c x z i, v⟫) ∨
      LexPos3 (⟪rim a b c x z (i + 1) - rim a b c x z i, a - b⟫) (⟪rim a b c x z (i + 1) - rim a b c x z i, c - k • a⟫) (⟪rim a b c x z (i + 1) - rim a b c x z i, v⟫)) :
    IsLocallyRupert {(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, z • a + x • b + x • c, x • a + z • b + x • c, x • a + x • b + z • c} := by
  classical
  refine Minimality.HasInwardMotion.isLocallyRupert ?_
  have L0 : ∀ {x y z : ℝ}, 0 < x → LexPos3 x y z := fun h => Or.inl h
  have L1 : ∀ {x y z : ℝ}, x = 0 → 0 < y → LexPos3 x y z := fun h h' => Or.inr ⟨h, Or.inl h'⟩
  have q0 : 0 < x - z := sub_pos.2 hzx
  have q1 : 0 < (x - z) * (2 * x + z - 1) := mul_pos q0 (by linarith)
  have q2 : 0 < (x - z) * (x - z) * (1 - k) := mul_pos (mul_pos q0 q0) (by linarith)
  have q3 : 0 < (x - z) * (x + z - (1 - x) * k) := by
    refine mul_pos q0 ?_
    rcases le_or_gt x 1 with h | h
    · linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 k1.le)]
    · linarith [mul_pos (sub_pos.2 h) k0]
  refine hasInwardMotion_of_lexView _ (a - b) (c - k • a) v hu (k := 5) (by norm_num) (rim a b c x z) ?_ ?_ ?_ huni
  · intro i; fin_cases i <;> simp [rim]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
    exact L0 ((mul_pos hD (by linarith only [hz, hzx, h1, q0, q1])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
  · intro y hy hne i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [hz, hzx, h1, q0, q1])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by linarith only [k2])).trans_eq (det_tilt' a b c k _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 4)
    · exact absurd h (hne 3)
    · rw [h]
      fin_cases i <;> first
      | exact L0 ((mul_pos hD (by linarith only [hz, hzx, h1, q0, q1])).trans_eq (det_view a b c _ _ _ _ _ _ _ _ _).symm)
      | exact L1 ((det_view a b c _ _ _ _ _ _ _ _ _).trans (by ring))
          ((mul_pos hD (by linarith only [q2, q3])).trans_eq (det_tilt' a b c k _ _ _ _ _ _ _ _ _).symm)
    · exact absurd h (hne 2)

/-- Two different points have different heights after a suitable second tilt. -/
theorem lex_total {s u v : ℝ³} (hs : s ≠ 0) : LexPos3 ⟪s, u⟫ ⟪s, v⟫ ⟪s, s⟫ ∨ LexPos3 ⟪-s, u⟫ ⟪-s, v⟫ ⟪-s, s⟫ := by
  have h := real_inner_self_pos.2 hs
  simp only [inner_neg_left, LexPos3, Left.neg_pos_iff, neg_eq_zero]
  rcases lt_trichotomy ⟪s, u⟫ 0 with h1 | h1 | h1
  · exact .inr (.inl h1)
  · rcases lt_trichotomy ⟪s, v⟫ 0 with h2 | h2 | h2
    · exact .inr (.inr ⟨h1, .inl h2⟩)
    · exact .inl (.inr ⟨h1, .inr ⟨h2, h⟩⟩)
    · exact .inl (.inr ⟨h1, .inl h2⟩)
  · exact .inl (.inl h1)

theorem isLocallyRupert_of_tilt_aux (hD : 0 < Minimality.det3 a b c) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hC : ⟪c, a - b⟫ < 0) :
    IsLocallyRupert {(0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c, (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c,
      (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c, z • a + x • b + x • c, x • a + z • b + x • c, x • a + x • b + z • c} := by
  have hu : a - b ≠ 0 := fun h => by rw [h, inner_zero_right] at hC; exact lt_irrefl _ hC
  have hBA : ⟪b, a - b⟫ < ⟪a, a - b⟫ := by
    have := real_inner_self_pos.2 hu
    rw [inner_sub_left] at this
    linarith
  obtain ⟨k, k0, k1, k2⟩ := exists_slope hz h1
  have hx : 0 < x := hz.trans hzx
  have up : ∀ {x₀ y₀ z₀ x₁ y₁ z₁ s t : ℝ}, 0 < (x₁ - x₀) * ⟪a, a - b⟫ + (y₁ - y₀) * ⟪b, a - b⟫ + (z₁ - z₀) * ⟪c, a - b⟫ →
      LexPos3 ⟪(x₁ • a + y₁ • b + z₁ • c) - (x₀ • a + y₀ • b + z₀ • c), a - b⟫ s t := fun h => .inl (h.trans_eq (inner_view a b c _ _ _ _ _ _ _).symm)
  rcases lt_or_ge 0 ⟪a, a - b⟫ with hA | hA
  · -- the peak is `1` or `2`
    have hs : rim a b c x z 1 - rim a b c x z 2 ≠ 0 := fun h => by
      have h2 := det_view a b c 1 0 0 x x z 0 0 1
      have h3 : (x • a + x • b + z • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) = 0 := by rw [← neg_eq_zero, neg_sub]; exact h
      rw [h3] at h2
      have h4 : Minimality.det3 0 (((0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c)) (a - b) = 0 := by
        rw [Minimality.det3_expand]; simp
      rw [h4] at h2
      linarith [mul_pos hD (show 0 < (x - 1 + (x - 0)) * (1 - 0) - (z - 0) * (0 - 1 + (0 - 0)) by linarith)]
    have e3 := mul_pos (sub_pos.2 hzx) (show 0 < ⟪a, a - b⟫ - ⟪c, a - b⟫ by linarith)
    refine outline hD hz hzx h1 k0 k1 k2 hu (rim a b c x z 1 - rim a b c x z 2) ?_
    rcases lex_total (u := a - b) (v := c - k • a) hs with h | h
    · refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      · exact .inr (up (by linarith))
      · exact absurd rfl hi
      · exact .inl h
      · exact .inl (up (by linarith))
      · exact .inr (up (by linarith))
    · rw [neg_sub] at h
      refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      · exact .inr (up (by linarith))
      · exact .inr h
      · exact absurd rfl hi
      · exact .inl (up (by linarith))
      · exact .inr (up (by linarith))
  · -- the peak is `0` or `1`
    have hs : rim a b c x z 0 - rim a b c x z 1 ≠ 0 := fun h => by
      have h3 : a = 0 := by
        have h4 : ((0 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) - ((1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c) = 0 := h
        simpa using h4
      rw [h3, Minimality.det3_expand] at hD
      simp at hD
    have p1 := mul_pos hx (sub_pos.2 hBA)
    have p2 := mul_nonneg (show 0 ≤ 2 * x + z - 1 by linarith) (neg_nonneg.2 hA)
    have p3 := mul_pos (show 0 < 2 * x + z - 1 by linarith) (neg_pos.2 hC)
    -- the other three corners
    have h2 : LexPos3 ⟪rim a b c x z 1 - rim a b c x z 2, a - b⟫ ⟪rim a b c x z 1 - rim a b c x z 2, c - k • a⟫ ⟪rim a b c x z 1 - rim a b c x z 2, rim a b c x z 0 - rim a b c x z 1⟫ ∨
        LexPos3 ⟪rim a b c x z 3 - rim a b c x z 2, a - b⟫ ⟪rim a b c x z 3 - rim a b c x z 2, c - k • a⟫ ⟪rim a b c x z 3 - rim a b c x z 2, rim a b c x z 0 - rim a b c x z 1⟫ := by
      rcases le_or_gt ⟪c, a - b⟫ ⟪a, a - b⟫ with h | h
      · exact .inl (up (by linarith [mul_nonneg hz.le (sub_nonneg.2 h)]))
      · exact .inr (up (by linarith [mul_pos (sub_pos.2 hzx) (sub_pos.2 h)]))
    have h3 : LexPos3 ⟪rim a b c x z 2 - rim a b c x z 3, a - b⟫ ⟪rim a b c x z 2 - rim a b c x z 3, c - k • a⟫ ⟪rim a b c x z 2 - rim a b c x z 3, rim a b c x z 0 - rim a b c x z 1⟫ ∨
        LexPos3 ⟪rim a b c x z 4 - rim a b c x z 3, a - b⟫ ⟪rim a b c x z 4 - rim a b c x z 3, c - k • a⟫ ⟪rim a b c x z 4 - rim a b c x z 3, rim a b c x z 0 - rim a b c x z 1⟫ := by
      rcases lt_or_ge ⟪c, a - b⟫ ⟪a, a - b⟫ with h | h
      · exact .inl (up (by linarith [mul_pos (sub_pos.2 hzx) (sub_pos.2 h)]))
      · exact .inr (up (by linarith [mul_nonneg hx.le (sub_nonneg.2 h), mul_nonneg hz.le (sub_nonneg.2 h)]))
    refine outline hD hz hzx h1 k0 k1 k2 hu (rim a b c x z 0 - rim a b c x z 1) ?_
    rcases lex_total (u := a - b) (v := c - k • a) hs with h | h
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact .inl h
      · exact h2
      · exact h3
      · exact .inr (up (by linarith))
    · rw [neg_sub] at h
      refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      · exact .inr h
      · exact absurd rfl hi
      · exact h2
      · exact h3
      · exact .inr (up (by linarith))

/-- **Different products.** If `c` is not perpendicular to `a - b`, then the solid is locally Rupert. -/
theorem isLocallyRupert_of_tilt (hD : Minimality.det3 a b c ≠ 0) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hC : ⟪c, a - b⟫ < 0) :
    IsLocallyRupert (solid a b c x z) := by
  rcases lt_or_gt_of_ne hD with h | h
  · have := isLocallyRupert_of_tilt_aux (a := -a) (b := -b) (c := -c)
      (by rw [show Minimality.det3 (-a) (-b) (-c) = -Minimality.det3 a b c by simp only [Minimality.det3_expand, PiLp.neg_apply]; ring]; linarith)
      hz hzx h1 (by rw [show -a - -b = -(a - b) by abel, inner_neg_neg]; exact hC)
    refine Minimality.Frame.isLocallyRupert_neg _ ?_
    convert this using 1
    simp only [solid, Finset.image_insert, Finset.image_singleton, zero_smul, one_smul, smul_neg, neg_add, neg_zero, add_zero, zero_add]
  · simpa only [solid, zero_smul, one_smul, add_zero, zero_add] using isLocallyRupert_of_tilt_aux h hz hzx h1 hC

theorem products_eq (hD : Minimality.det3 a b c ≠ 0) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hN : ¬ IsLocallyRupert (solid a b c x z)) :
    ⟪a, c⟫ = ⟪b, c⟫ := by
  have e : ⟪c, a - b⟫ = ⟪a, c⟫ - ⟪b, c⟫ := by rw [inner_sub_right, real_inner_comm a c, real_inner_comm b c]
  rcases lt_trichotomy ⟪c, a - b⟫ 0 with hC | hC | hC
  · exact absurd (isLocallyRupert_of_tilt hD hz hzx h1 hC) hN
  · linarith only [e, hC]
  · refine absurd ?_ hN
    rw [← solid_swap]
    refine isLocallyRupert_of_tilt (fun h0 => hD ?_) hz hzx h1 (by rw [← neg_sub, inner_neg_right]; linarith)
    simp only [Minimality.det3_expand] at h0 ⊢; linarith

/-! ## Different lengths -/

/-- The coordinates of the vertices. -/
def ca (x z : ℝ) : Fin 7 → ℝ := ![0, 1, 0, 0, z, x, x]
/-- The coordinates of the vertices. -/
def cb (x z : ℝ) : Fin 7 → ℝ := ![0, 0, 1, 0, x, z, x]
/-- The coordinates of the vertices. -/
def cc (x z : ℝ) : Fin 7 → ℝ := ![0, 0, 0, 1, x, x, z]
/-- The heights over the plane perpendicular to `c`, with `r = ⟪a, c⟫ = ⟪b, c⟫` and `l = ⟪c, c⟫`. -/
def ht (x z r l : ℝ) (i : Fin 7) : ℝ := (ca x z i + cb x z i) * r + cc x z i * l
/-- The mirror. -/
def sw : Fin 7 → Fin 7 := ![0, 2, 1, 3, 5, 4, 6]

theorem ca_sw (i : Fin 7) : ca x z (sw i) = cb x z i := by fin_cases i <;> rfl
theorem cb_sw (i : Fin 7) : cb x z (sw i) = ca x z i := by fin_cases i <;> rfl
theorem cc_sw (i : Fin 7) : cc x z (sw i) = cc x z i := by fin_cases i <;> rfl
theorem ht_sw (r l : ℝ) (i : Fin 7) : ht x z r l (sw i) = ht x z r l i := by
  rw [ht, ht, ca_sw, cb_sw, cc_sw, add_comm (cb x z i)]

/-- The segment from `i` to `j` changes its length. -/
def Changes (x z : ℝ) (i j : Fin 7) : Prop := (ca x z i - ca x z j) ^ 2 ≠ (cb x z i - cb x z j) ^ 2

theorem Changes.symm {i j : Fin 7} (h : Changes x z i j) : Changes x z j i := by
  unfold Changes at *
  rwa [← neg_sub, neg_sq, ← neg_sub (cb x z i), neg_sq]

/-- A pair of mirror images at one end: One of the two segments to the other end changes its length. -/
theorem changes_of_pair {r l : ℝ} (hz : 0 < z) (hzx : z < x) (hl : 0 < l) {i j : Fin 7} (hi : sw i ≠ i) (hij : l ≤ |ht x z r l i - ht x z r l j|) :
    Changes x z i j ∨ Changes x z (sw i) j := by
  have n0 : ¬ l ≤ |(0 : ℝ)| := by rw [abs_zero]; exact not_le.2 hl
  -- `x + z = 1` is impossible if the ends are in the two pairs
  have n1 : l ≤ |r - ((x + z) * r + x * l)| → x + z ≠ 1 := fun h h2 => by
    rw [show r - ((x + z) * r + x * l) = -(x * l) by rw [h2]; ring, abs_neg, abs_of_pos (mul_pos (hz.trans hzx) hl)] at h
    linarith [mul_pos hz hl, show x * l + z * l = l by rw [← add_mul, h2, one_mul]]
  -- `x = 1 / 2` is impossible if one end is `(x, x, z)`
  have n2 : l ≤ |r - (2 * x * r + z * l)| → 2 * x ≠ 1 := fun h h2 => by
    rw [show r - (2 * x * r + z * l) = -(z * l) by rw [h2]; ring, abs_neg, abs_of_pos (mul_pos hz hl)] at h
    linarith [mul_pos (show 0 < 1 - z by linarith) hl]
  have s1 : x + z ≠ 1 → (1 - z) ^ 2 ≠ x ^ 2 := fun h h2 => by
    have : (1 - z - x) * (1 - z + x) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h (by linarith)
    · have h4 : x = z - 1 := by linarith
      linarith
  have s2 : 2 * x ≠ 1 → (1 - x) ^ 2 ≠ x ^ 2 := fun h h2 => h (by linear_combination -h2)
  have s3 : z ^ 2 ≠ x ^ 2 := (pow_lt_pow_left₀ hzx hz.le two_ne_zero).ne
  have s4 : (z - x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
  have same : ht x z r l i ≠ ht x z r l j := fun h => n0 (by rwa [h, sub_self] at hij)
  have pair : ∀ i j : Fin 7, ht x z r l i = r → ht x z r l j = (x + z) * r + x * l → l ≤ |ht x z r l i - ht x z r l j| → x + z ≠ 1 := fun i j h h' h2 => n1 (by rwa [h, h'] at h2)
  have tip : ∀ i j : Fin 7, ht x z r l i = r → ht x z r l j = 2 * x * r + z * l → l ≤ |ht x z r l i - ht x z r l j| → 2 * x ≠ 1 := fun i j h h' h2 => n2 (by rwa [h, h'] at h2)
  have H1 : ht x z r l 1 = r := by simp [ht, ca, cb, cc]
  have H2 : ht x z r l 2 = r := by simp [ht, ca, cb, cc]
  have H4 : ht x z r l 4 = (x + z) * r + x * l := by change (z + x) * r + x * l = _; ring
  have H5 : ht x z r l 5 = (x + z) * r + x * l := by simp [ht, ca, cb, cc]
  have H6 : ht x z r l 6 = 2 * x * r + z * l := by change (x + x) * r + z * l = _; ring
  have hij' := hij
  rw [abs_sub_comm] at hij'
  fin_cases i
  · exact absurd rfl hi
  · fin_cases j
    · exact .inl (by simp [Changes, ca, cb])
    · exact absurd rfl same
    · exact absurd (H1.trans H2.symm) same
    · exact .inl (by simp [Changes, ca, cb])
    · exact .inl fun h => s1 (pair 1 4 H1 H4 hij) (by simp [ca, cb] at h; linarith)
    · exact .inr fun h => s1 (pair 1 5 H1 H5 hij) (by simp [ca, cb, sw] at h; linarith)
    · exact .inl fun h => s2 (tip 1 6 H1 H6 hij) (by simp [ca, cb] at h; linarith)
  · fin_cases j
    · exact .inl (by simp [Changes, ca, cb])
    · exact absurd (H2.trans H1.symm) same
    · exact absurd rfl same
    · exact .inl (by simp [Changes, ca, cb])
    · exact .inr fun h => s1 (pair 2 4 H2 H4 hij) (by simp [ca, cb, sw] at h; linarith)
    · exact .inl fun h => s1 (pair 2 5 H2 H5 hij) (by simp [ca, cb] at h; linarith)
    · exact .inl fun h => s2 (tip 2 6 H2 H6 hij) (by simp [ca, cb] at h; linarith)
  · exact absurd rfl hi
  · fin_cases j
    · exact .inl fun h => s3 (by simpa [ca, cb] using h)
    · exact .inl fun h => s1 (pair 1 4 H1 H4 hij') (by simp [ca, cb] at h; linarith)
    · exact .inr fun h => s1 (pair 2 4 H2 H4 hij') (by simp [ca, cb, sw] at h; linarith)
    · exact .inl fun h => s3 (by simpa [ca, cb] using h)
    · exact absurd rfl same
    · exact absurd (H4.trans H5.symm) same
    · exact .inl fun h => s4 (by simpa [ca, cb] using h)
  · fin_cases j
    · exact .inl fun h => s3 (by simpa [ca, cb] using h.symm)
    · exact .inr fun h => s1 (pair 1 5 H1 H5 hij') (by simp [ca, cb, sw] at h; linarith)
    · exact .inl fun h => s1 (pair 2 5 H2 H5 hij') (by simp [ca, cb] at h; linarith)
    · exact .inl fun h => s3 (by simpa [ca, cb] using h.symm)
    · exact absurd (H5.trans H4.symm) same
    · exact absurd rfl same
    · exact .inl fun h => s4 (by simpa [ca, cb] using h.symm)
  · exact absurd rfl hi

/-- Two of the three vertices `0`, `c`, `(x, x, z)` with the same height are not at the top or bottom. -/
theorem not_level {r l : ℝ} (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hl : 0 < l) {i j : Fin 7} (hi : sw i = i) (hj : sw j = j) (hij : i ≠ j)
    (h : ht x z r l i = ht x z r l j) : (∃ k, ht x z r l k < ht x z r l i) ∧ ∃ k, ht x z r l i < ht x z r l k := by
  have hx : 0 < x := hz.trans hzx
  have H0 : ht x z r l 0 = 0 := by simp [ht, ca, cb, cc]
  have H1 : ht x z r l 1 = r := by simp [ht, ca, cb, cc]
  have H3 : ht x z r l 3 = l := by simp [ht, ca, cb, cc]
  have H4 : ht x z r l 4 = (x + z) * r + x * l := by change (z + x) * r + x * l = _; ring
  have H6 : ht x z r l 6 = 2 * x * r + z * l := by change (x + x) * r + z * l = _; ring
  have c06 : 2 * x * r + z * l = 0 → r < 0 := fun h => by
    by_contra hr
    linarith [mul_nonneg hx.le (not_lt.1 hr), mul_pos hz hl]
  have c36 : 2 * x * r + z * l = l → l < (x + z) * r + x * l := fun h => by
    have h2 : 2 * x * ((x + z) * r + x * l - l) = (x - z) * (2 * x + z - 1) * l := by linear_combination (x + z) * h
    have h3 := mul_pos (mul_pos (sub_pos.2 hzx) (show 0 < 2 * x + z - 1 by linarith)) hl
    rw [← h2] at h3
    linarith [pos_of_mul_pos_right h3 (by positivity)]
  have cases : ∀ i : Fin 7, sw i = i → i = 0 ∨ i = 3 ∨ i = 6 := by decide
  rcases cases i hi with rfl | rfl | rfl <;> rcases cases j hj with rfl | rfl | rfl
  · exact absurd rfl hij
  · rw [H0, H3] at h; exact absurd h hl.ne
  · rw [H0, H6] at h
    exact ⟨⟨1, by rw [H0, H1]; exact c06 h.symm⟩, 3, by rw [H0, H3]; exact hl⟩
  · rw [H0, H3] at h; exact absurd h hl.ne'
  · exact absurd rfl hij
  · rw [H3, H6] at h
    exact ⟨⟨0, by rw [H0, H3]; exact hl⟩, 4, by rw [H3, H4]; exact c36 h.symm⟩
  · rw [H0, H6] at h
    exact ⟨⟨1, by rw [H6, H1, h]; exact c06 h⟩, 3, by rw [H6, H3, h]; exact hl⟩
  · rw [H3, H6] at h
    exact ⟨⟨0, by rw [H0, H6, h]; exact hl⟩, 4, by rw [H6, H4, h]; exact c36 h⟩
  · exact absurd rfl hij

/-- The top and the bottom: a segment that changes its length, or two single vertices. -/
theorem top_and_bottom {r l : ℝ} (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hl : 0 < l) {i j : Fin 7}
    (hij : ∀ k, ht x z r l j ≤ ht x z r l k ∧ ht x z r l k ≤ ht x z r l i) :
    (∃ i' j', ht x z r l i' = ht x z r l i ∧ ht x z r l j' = ht x z r l j ∧ Changes x z i' j') ∨
      ∀ k, (ht x z r l k = ht x z r l i → k = i) ∧ (ht x z r l k = ht x z r l j → k = j) := by
  have hr : l ≤ ht x z r l i - ht x z r l j := by
    have H0 : ht x z r l 0 = 0 := by simp [ht, ca, cb, cc]
    have H3 : ht x z r l 3 = l := by simp [ht, ca, cb, cc]
    linarith [(hij 0).1, (hij 3).2]
  by_cases ht1 : ∃ k, sw k ≠ k ∧ ht x z r l k = ht x z r l i
  · obtain ⟨k, k1, k2⟩ := ht1
    rcases changes_of_pair (j := j) (r := r) hz hzx hl k1 (by rw [k2]; exact hr.trans (le_abs_self _)) with h | h
    · exact .inl ⟨k, j, k2, rfl, h⟩
    · exact .inl ⟨sw k, j, by rw [ht_sw, k2], rfl, h⟩
  by_cases ht2 : ∃ k, sw k ≠ k ∧ ht x z r l k = ht x z r l j
  · obtain ⟨k, k1, k2⟩ := ht2
    rcases changes_of_pair (j := i) (r := r) hz hzx hl k1 (by rw [k2, abs_sub_comm]; exact hr.trans (le_abs_self _)) with h | h
    · exact .inl ⟨i, k, rfl, k2, h.symm⟩
    · exact .inl ⟨i, sw k, rfl, by rw [ht_sw, k2], h.symm⟩
  push Not at ht1 ht2
  have t1 : ∀ k, ht x z r l k = ht x z r l i → sw k = k := fun k h => by by_contra h2; exact ht1 k h2 h
  have t2 : ∀ k, ht x z r l k = ht x z r l j → sw k = k := fun k h => by by_contra h2; exact ht2 k h2 h
  refine .inr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hk
    obtain ⟨-, m, hm⟩ := not_level hz hzx h1 hl (t1 k h) (t1 i rfl) hk h
    linarith [(hij m).2]
  · by_contra hk
    obtain ⟨⟨m, hm⟩, -⟩ := not_level hz hzx h1 hl (t2 k h) (t2 j rfl) hk h
    linarith [(hij m).1]

/-- The vertices with their numbers. -/
noncomputable def pt (a b c : ℝ³) (x z : ℝ) (i : Fin 7) : ℝ³ := ca x z i • a + cb x z i • b + cc x z i • c

theorem pt_mem (i : Fin 7) : pt a b c x z i ∈ solid a b c x z := by
  fin_cases i <;> simp [pt, solid, ca, cb, cc]

theorem exists_pt {y : ℝ³} (hy : y ∈ solid a b c x z) : ∃ i, y = pt a b c x z i := by
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, by simp [pt, ca, cb, cc]⟩, ⟨1, by simp [pt, ca, cb, cc]⟩, ⟨2, by simp [pt, ca, cb, cc]⟩, ⟨3, by simp [pt, ca, cb, cc]⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]

/-- **Different lengths.** If `c` is perpendicular to `a - b`, and `a`, `b` do not have the same length, then the solid is Rupert. -/
theorem isRupert_of_length (hdet : det3 a b c ≠ 0) (hc : ⟪a, c⟫ = ⟪b, c⟫) (hab : ⟪a, a⟫ ≠ ⟪b, b⟫) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) :
    IsRupert (solid a b c x z) := by
  have hc0 : c ≠ 0 := fun h => hdet (by rw [h]; simp [det3])
  have hl := real_inner_self_pos.2 hc0
  -- the normal of the mirror
  obtain ⟨n, na, nb, nc⟩ : ∃ n : ℝ³, ⟪n, a⟫ = 1 ∧ ⟪n, b⟫ = -1 ∧ ⟪n, c⟫ = 0 := by
    have e1 : ⟪cross b c - cross c a, a⟫ = det3 a b c := by coords
    have e2 : ⟪cross b c - cross c a, b⟫ = -det3 a b c := by coords
    have e3 : ⟪cross b c - cross c a, c⟫ = 0 := by coords
    refine ⟨(det3 a b c)⁻¹ • (cross b c - cross c a), ?_, ?_, ?_⟩ <;> rw [real_inner_smul_left]
    · rw [e1, inv_mul_cancel₀ hdet]
    · rw [e2, mul_neg, inv_mul_cancel₀ hdet]
    · rw [e3, mul_zero]
  have hR : ∀ i, pt a b c x z i - (⟪n, pt a b c x z i⟫ - 0) • (a - b) = pt a b c x z (sw i) := fun i => by
    rw [pt, pt, ca_sw, cb_sw, cc_sw, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, na, nb, nc]; module
  have hh : ∀ i, ⟪c, pt a b c x z i⟫ = ht x z ⟪a, c⟫ ⟪c, c⟫ i := fun i => by
    rw [pt, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm a c, real_inner_comm b c, ← hc, ht]; ring
  have hlen : ∀ i j, ‖pt a b c x z (sw i) - pt a b c x z (sw j)‖ ^ 2 - ‖pt a b c x z i - pt a b c x z j‖ ^ 2 =
      ((cb x z i - cb x z j) ^ 2 - (ca x z i - ca x z j) ^ 2) * (⟪a, a⟫ - ⟪b, b⟫) := fun i j => by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [pt, ca_sw, cb_sw, cc_sw, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm a b, real_inner_comm a c, real_inner_comm b c, ← hc]; ring
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (Fin 7)).exists_max_image (ht x z ⟪a, c⟫ ⟪c, c⟫) ⟨0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := (Finset.univ : Finset (Fin 7)).exists_min_image (ht x z ⟪a, c⟫ ⟪c, c⟫) ⟨0, Finset.mem_univ _⟩
  have hij : ∀ k, ht x z ⟪a, c⟫ ⟪c, c⟫ j ≤ ht x z ⟪a, c⟫ ⟪c, c⟫ k ∧ ht x z ⟪a, c⟫ ⟪c, c⟫ k ≤ ht x z ⟪a, c⟫ ⟪c, c⟫ i :=
    fun k => ⟨hj k (Finset.mem_univ _), hi k (Finset.mem_univ _)⟩
  have hV : (interior (convexHull ℝ (solid a b c x z : Set ℝ³))).Nonempty :=
    interior_nonempty (a := 0) (b := a) (c := b) (d := c) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simp [solid]) (by simpa using hdet)
  have main := fun p hp q hq => solidWithASkewMirrorIsRupert (solid a b c x z) n (a - b) c 0 hV (by rw [inner_sub_right, na, nb]; norm_num)
    (by
      rintro ⟨r, hr⟩
      have h2 : ⟪n, a + b⟫ = 0 := by rw [inner_add_right, na, nb]; norm_num
      have h3 : ⟪n, a - b⟫ = 2 := by rw [inner_sub_right, na, nb]; norm_num
      have h4 : ⟪a - b, a + b⟫ = ⟪a, a⟫ - ⟪b, b⟫ := by rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm a b]; ring
      rw [hr, real_inner_smul_left, h4] at h2
      rcases mul_eq_zero.1 h2 with h | h
      · rw [hr, h, zero_smul, inner_zero_left] at h3; norm_num at h3
      · exact hab (sub_eq_zero.1 h))
    hc0 nc (by rw [inner_sub_left, hc, sub_self])
    (by intro y hy; obtain ⟨k, rfl⟩ := exists_pt hy; beta_reduce; rw [hR]; exact pt_mem _) p hp q hq
  rcases top_and_bottom hz hzx h1 hl hij with ⟨i', j', e1, e2, hch⟩ | hs
  · refine main _ (pt_mem i') _ (pt_mem j') (fun y hy => ?_) (.inr (.inl fun h => ?_))
    · obtain ⟨k, rfl⟩ := exists_pt hy
      rw [hh, hh, hh, e1, e2]; exact hij k
    · beta_reduce at h
      rw [hR, hR] at h
      have h2 := hlen i' j'
      rw [h, sub_self] at h2
      rcases mul_eq_zero.1 h2.symm with h3 | h3
      · exact hch (sub_eq_zero.1 h3).symm
      · exact hab (sub_eq_zero.1 h3)
  · refine main _ (pt_mem i) _ (pt_mem j) (fun y hy => ?_) (.inl fun y hy => ?_)
    · obtain ⟨k, rfl⟩ := exists_pt hy
      rw [hh, hh, hh]; exact hij k
    · obtain ⟨k, rfl⟩ := exists_pt hy
      rw [hh, hh, hh]
      exact ⟨fun h => by rw [(hs k).1 h], fun h => by rw [(hs k).2 h]⟩

/-! ## Together -/

theorem symmetric_of_not_isRupert (hli : LinearIndependent ℝ ![a, b, c]) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z) (hN : ¬ IsRupert (solid a b c x z)) :
    (‖a‖ = ‖b‖ ∧ ‖b‖ = ‖c‖) ∧ ⟪a, b⟫ = ⟪b, c⟫ ∧ ⟪b, c⟫ = ⟪a, c⟫ := by
  have rot : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → det3 b c a ≠ 0 := fun h h0 => h (by simp only [det3] at h0 ⊢; linarith only [h0])
  have key : ∀ {a b c : ℝ³}, det3 a b c ≠ 0 → ¬ IsRupert (solid a b c x z) → ⟪a, c⟫ = ⟪b, c⟫ ∧ ‖a‖ = ‖b‖ := by
    intro a b c hd hN
    have hd' : Minimality.det3 a b c ≠ 0 := fun h0 => hd (by simp only [Minimality.det3_expand] at h0; simp only [det3]; linarith only [h0])
    have hp := products_eq hd' hz hzx h1 fun hL => hN hL.isRupert
    refine ⟨hp, ?_⟩
    by_contra h
    refine hN (isRupert_of_length hd hp (fun h2 => h ?_) hz hzx h1)
    rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at h2
  have hd := det3_ne_zero hli
  have k1 := key hd hN
  have k2 := key (rot hd) (by rwa [solid_rotate])
  have k3 := key (rot (rot hd)) (by rwa [solid_rotate, solid_rotate])
  have s1 := real_inner_comm a b
  have s2 := real_inner_comm a c
  have s3 := real_inner_comm b c
  exact ⟨⟨k1.2, k2.2⟩, by linarith only [s1, s2, k1.1, k2.1], k1.1.symm⟩

theorem symmetric_of_affine_map (e : Fin 3 → ℝ³) (x z : ℝ) (f : ℝ³ ≃ᵃ[ℝ] ℝ³) (hli : LinearIndependent ℝ e) (hz : 0 < z) (hzx : z < x) (h1 : 1 < 2 * x + z)
    (hN : ¬ IsRupert ((solid (e 0) (e 1) (e 2) x z).image f)) :
    (dist (f (e 0)) (f 0) = dist (f (e 1)) (f 0) ∧ dist (f (e 1)) (f 0) = dist (f (e 2)) (f 0)) ∧
      dist (f (e 0)) (f (e 1)) = dist (f (e 1)) (f (e 2)) ∧ dist (f (e 1)) (f (e 2)) = dist (f (e 0)) (f (e 2)) := by
  have hfe : ∀ y, f y = f 0 + f.linear y := fun y => by
    have := f.map_vadd 0 y
    rw [vadd_eq_add, add_zero, vadd_eq_add, add_comm] at this
    exact this
  have hp : ∀ i, f.linear (e i) = f (e i) - f 0 := fun i => by rw [hfe (e i)]; abel
  have hL : LinearIndependent ℝ ![f.linear (e 0), f.linear (e 1), f.linear (e 2)] := by
    have := hli.map' f.linear.toLinearMap f.linear.ker
    convert this using 1
    funext i; fin_cases i <;> rfl
  obtain ⟨⟨n1, n2⟩, i1, i2⟩ := symmetric_of_not_isRupert hL hz hzx h1 fun hR => hN (by
    have e1 : (solid (e 0) (e 1) (e 2) x z).image f =
        (solid (f.linear (e 0)) (f.linear (e 1)) (f.linear (e 2)) x z).image fun y => f 0 + y := by
      simp only [solid, Finset.image_insert, Finset.image_singleton, add_zero]
      rw [hfe (e 0), hfe (e 1), hfe (e 2), hfe (z • e 0 + x • e 1 + x • e 2), hfe (x • e 0 + z • e 1 + x • e 2), hfe (x • e 0 + x • e 1 + z • e 2)]
      simp only [map_add, map_smul]
    rw [e1]
    exact Noperts.isRupert_image_add _ _ hR)
  have d1 : ∀ i j, dist (f (e i)) (f (e j)) = ‖f.linear (e i) - f.linear (e j)‖ := fun i j => by rw [dist_eq_norm, hp, hp]; congr 1; abel
  have d2 : ∀ i, dist (f (e i)) (f 0) = ‖f.linear (e i)‖ := fun i => by rw [dist_eq_norm, hp]
  rw [d1, d1, d1, d2, d2, d2]
  refine ⟨⟨n1, n2⟩, ?_, ?_⟩ <;> rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real]
  · rw [i1, n1, n2]
  · rw [i2, n1]

/-- An example far from the symmetric solids, with `x + z < 1`: the lengths are `1`, `1`, `3`, at right angles. -/
theorem example_long : IsRupert (solid !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 3] (2 / 5) (3 / 10)) := by
  have hli : LinearIndependent ℝ ![(!₂[1, 0, 0] : ℝ³), !₂[0, 1, 0], !₂[0, 0, 3]] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e0 := congrArg (fun v : ℝ³ => v 0) hg
    have e1 := congrArg (fun v : ℝ³ => v 1) hg
    have e2 := congrArg (fun v : ℝ³ => v 2) hg
    simp [Fin.sum_univ_three] at e0 e1 e2
    intro i; fin_cases i <;> assumption
  by_contra hN
  have h := (symmetric_of_not_isRupert hli (by norm_num) (by norm_num) (by norm_num) hN).1.2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three] at h
  norm_num at h

end SkewFamily

theorem affineSeptopertFamilyIsRupertOrSymmetric : AffineSeptopertFamilyIsRupertOrSymmetric :=
  fun p _ _ hli hz hzx h1 hN => SkewFamily.symmetric_of_not_isRupert (by convert hli using 1; funext i; fin_cases i <;> rfl) hz hzx h1 hN

theorem affineMapOfSeptopertFamilyIsRupertOrSymmetric : AffineMapOfSeptopertFamilyIsRupertOrSymmetric :=
  fun e x z f hli hz hzx h1 hN => SkewFamily.symmetric_of_affine_map e x z f hli hz hzx h1 hN

end MinimalityExtra

end
