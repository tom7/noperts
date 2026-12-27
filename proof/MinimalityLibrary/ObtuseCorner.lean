module

public import MathlibSubset
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Algebra.Order.Star.Real

/-!
# Expressions that are negative at every corner without an acute angle

Take linearly independent vectors, for example the edges at a corner of a solid, such that no angle between two of them is acute. Their inner
products `G i j` are a positive definite matrix, and `G i j ≤ 0` for `i ≠ j`. Which linear combinations `∑ i, ∑ j, M i j * G i j` of the inner
products are negative for all such `G`? The answer is a test for the coefficients (`forall_sum_neg_iff`):
- no entry of `M` on the diagonal is positive, and at least one is negative, and
- for each pair `i ≠ j`, the entry `M i j` is not negative, or its square is at most `M i i * M j j`.

So we can see from the coefficients alone that an expression is negative, whatever the lengths and the angles are.

**When to use it.** A view that gives no passage gives an inequality `0 ≤ ∑ i, ∑ j, M i j * G i j`, where `M` depends on the shape and `G` on the
lengths and angles. If a sum of such inequalities, with factors that are not negative, passes the test, they contradict each other. The test is
exact, so if it fails, there is a corner without an acute angle for which this sum is no contradiction, and one needs other factors or views.

* `sum_neg`: if the coefficients pass the test, the expression is negative. This is the direction for applications.
* `neg_at_obtuse_corner`: the same for the three edges at a corner in space, with six coefficients.
* `forall_sum_neg_iff`: the test is exact, for any number of vectors.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Matrix

namespace MinimalityLibrary.ObtuseCorner

variable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}

/-- **The test is sufficient.** With `u i = √(-M i i)`, the sum is at most `-∑ i, ∑ j, u i * G i j * u j`, term by term, and `G` is positive
definite. -/
theorem sum_neg {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hoff : ∀ i j, i ≠ j → G i j ≤ 0)
    (hd : ∀ i, M i i ≤ 0) (hneg : ∃ i, M i i < 0) (hp : ∀ i j, i ≠ j → 0 ≤ M i j ∨ M i j ^ 2 ≤ M i i * M j j) :
    ∑ i, ∑ j, M i j * G i j < 0 := by
  obtain ⟨k, hk⟩ := hneg
  let u : Fin n → ℝ := fun i => √(-M i i)
  have hu : u ≠ 0 := fun h => (Real.sqrt_pos.2 (neg_pos.2 hk)).ne' (congrFun h k)
  have hpos : 0 < ∑ i, ∑ j, u i * (G i j * u j) := by
    simpa [dotProduct, mulVec, mul_sum] using hG.dotProduct_mulVec_pos hu
  have hle : ∀ i j, M i j * G i j ≤ -(u i * (G i j * u j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : u i * u i = -M i i := Real.mul_self_sqrt (neg_nonneg.2 (hd i))
      linear_combination G i i * this
    · have hM : -(u i * u j) ≤ M i j := by
        rcases hp i j hij with h | h
        · exact (neg_nonpos.2 (by positivity)).trans h
        · rw [← Real.sqrt_mul (neg_nonneg.2 (hd i)), neg_mul_neg]
          exact Real.neg_sqrt_le_of_sq_le h
      linarith only [mul_le_mul_of_nonpos_right hM (hoff i j hij)]
  calc ∑ i, ∑ j, M i j * G i j ≤ ∑ i, ∑ j, -(u i * (G i j * u j)) := sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
    _ < 0 := by simpa only [sum_neg_distrib, neg_neg_iff_pos, neg_lt_zero] using hpos

/-- Suppose that the expression is negative for all `G`. Let `x` be a vector in which the product of two different entries is never
positive. Then the matrices `1 + K • x xᵀ` with `K ≥ 0` have no positive entry off the diagonal. The number `K` can be large, so
`∑ i, ∑ j, M i j * (x i * x j)` is not positive. -/
theorem sum_nonpos_of_signs (h : ∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef → (∀ i j, i ≠ j → G i j ≤ 0) → ∑ i, ∑ j, M i j * G i j < 0)
    {x : Fin n → ℝ} (hx : ∀ i j, i ≠ j → x i * x j ≤ 0) : ∑ i, ∑ j, M i j * (x i * x j) ≤ 0 := by
  by_contra! hS
  set S := ∑ i, ∑ j, M i j * (x i * x j)
  set T := ∑ i, ∑ j, M i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j
  have hK : 0 ≤ |T| / S := by positivity
  have hpd : ((1 : Matrix (Fin n) (Fin n) ℝ) + (|T| / S) • vecMulVec x x).PosDef :=
    PosDef.one.add_posSemidef (PosSemidef.smul (by simpa using posSemidef_vecMulVec_self_star x) hK)
  have hlt := h _ hpd fun i j hij => by
    simpa [one_apply_ne hij, vecMulVec_apply] using mul_nonpos_of_nonneg_of_nonpos hK (hx i j hij)
  have e : ∑ i, ∑ j, M i j * ((1 : Matrix (Fin n) (Fin n) ℝ) + (|T| / S) • vecMulVec x x) i j = T + |T| / S * S := by
    simp only [T, S, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e, div_mul_cancel₀ _ hS.ne'] at hlt
  linarith only [hlt, neg_abs_le T]

/-- A vector with one entry `s`, and zeros otherwise: The product of two different entries is zero. -/
theorem single_mul_single {k l : Fin n} (hkl : k ≠ l) (i : Fin n) (s : ℝ) : (Pi.single i s : Fin n → ℝ) k * (Pi.single i s : Fin n → ℝ) l = 0 := by
  by_cases hk : k = i
  · rw [Pi.single_eq_of_ne (fun hl => hkl (hk.trans hl.symm)), mul_zero]
  · rw [Pi.single_eq_of_ne hk, zero_mul]

/-- The sum for a vector with the entries `s` and `-t` at two places. -/
theorem sum_pair (hM : M.IsSymm) (i j : Fin n) (s t : ℝ) :
    ∑ k, ∑ l, M k l * ((Pi.single i s - Pi.single j t : Fin n → ℝ) k * (Pi.single i s - Pi.single j t : Fin n → ℝ) l) =
      s ^ 2 * M i i + t ^ 2 * M j j - 2 * (s * t) * M i j := by
  have e : ∀ (f : Fin n → ℝ) (a : ℝ), ∑ k, f k * ((Pi.single i s - Pi.single j t : Fin n → ℝ) k * a) = (f i * s - f j * t) * a := by
    intro f a
    simp only [Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul]
    simp [Pi.single_apply]
  rw [sum_comm]
  simp only [e]
  simp only [mul_comm (_ - _) ((Pi.single i s - Pi.single j t : Fin n → ℝ) _)]
  have := e (fun l => M i l * s - M j l * t) 1
  simp only [mul_one] at this
  rw [sum_congr rfl fun l _ => mul_comm _ (M i l * s - M j l * t), this, hM.apply i j]
  ring

/-- **The six coefficients at a corner in space.** The vectors `a`, `b`, `c` are the edges at a corner, and no angle between two of them is
acute. The test is about one coefficient on the diagonal or about one pair at a time. The factor 4 is there because each product of two
different edges occurs only once in the expression. -/
theorem neg_at_obtuse_corner {a b c : EuclideanSpace ℝ (Fin 3)} (hli : LinearIndependent ℝ ![a, b, c])
    (hab : ⟪a, b⟫ ≤ 0) (hac : ⟪a, c⟫ ≤ 0) (hbc : ⟪b, c⟫ ≤ 0)
    {maa mbb mcc mab mac mbc : ℝ} (ha : maa ≤ 0) (hb : mbb ≤ 0) (hc : mcc ≤ 0) (hneg : maa < 0 ∨ mbb < 0 ∨ mcc < 0)
    (pab : 0 ≤ mab ∨ mab ^ 2 ≤ 4 * maa * mbb) (pac : 0 ≤ mac ∨ mac ^ 2 ≤ 4 * maa * mcc) (pbc : 0 ≤ mbc ∨ mbc ^ 2 ≤ 4 * mbb * mcc) :
    maa * ⟪a, a⟫ + mbb * ⟪b, b⟫ + mcc * ⟪c, c⟫ + mab * ⟪a, b⟫ + mac * ⟪a, c⟫ + mbc * ⟪b, c⟫ < 0 := by
  have half : ∀ {m p q : ℝ}, 0 ≤ m ∨ m ^ 2 ≤ 4 * p * q → (0 ≤ m / 2 ∨ (m / 2) ^ 2 ≤ p * q) ∧ (0 ≤ m / 2 ∨ (m / 2) ^ 2 ≤ q * p) := by
    rintro m p q (h | h)
    · exact ⟨Or.inl (by linarith only [h]), Or.inl (by linarith only [h])⟩
    · exact ⟨Or.inr (by linarith only [h]), Or.inr (by linarith only [h])⟩
  have h := sum_neg (M := !![maa, mab / 2, mac / 2; mab / 2, mbb, mbc / 2; mac / 2, mbc / 2, mcc]) (posDef_gram_of_linearIndependent (𝕜 := ℝ) hli)
    (by simp [Fin.forall_fin_succ, real_inner_comm, hab, hac, hbc])
    (by simp [Fin.forall_fin_succ, ha, hb, hc])
    (by simpa [Fin.exists_fin_succ] using hneg)
    (by simpa [Fin.forall_fin_succ] using ⟨⟨(half pab).1, (half pac).1⟩, ⟨(half pab).2, (half pbc).1⟩, (half pac).2, (half pbc).2⟩)
  simp only [Fin.sum_univ_three, gram_apply, of_apply, cons_val_zero, cons_val_one, Matrix.cons_val, real_inner_comm a, real_inner_comm b c] at h
  linarith only [h]

/-- **The test is exact.** The expression with the symmetric coefficients `M` is negative for all positive definite `G` without a positive entry
off the diagonal if and only if `M` passes the test.

Why: Let `u i` be the square root of `- M i i`. The second condition says that `M i j` is at least `- u i * u j`. Since `G i j` is not positive,
the sum is at most `- ∑ i, ∑ j, u i * u j * G i j`, and this is minus the squared length of a vector that is not zero. In the other direction, take
the unit matrix and add a large multiple of `x i * x j`, where `x` has one entry that is not zero, or two with different signs. -/
theorem forall_sum_neg_iff (hM : M.IsSymm) :
    (∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef → (∀ i j, i ≠ j → G i j ≤ 0) → ∑ i, ∑ j, M i j * G i j < 0) ↔
      (∀ i, M i i ≤ 0) ∧ (∃ i, M i i < 0) ∧ ∀ i j, i ≠ j → 0 ≤ M i j ∨ M i j ^ 2 ≤ M i i * M j j := by
  refine ⟨fun h => ?_, fun ⟨hd, hneg, hp⟩ G hG hoff => sum_neg hG hoff hd hneg hp⟩
  have pair : ∀ i j, i ≠ j → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s ^ 2 * M i i + t ^ 2 * M j j - 2 * (s * t) * M i j ≤ 0 := by
    intro i j hij s t hs ht
    rw [← sum_pair hM]
    refine sum_nonpos_of_signs h fun k l hkl => ?_
    have nonneg : ∀ (i : Fin n) {s : ℝ}, 0 ≤ s → 0 ≤ (Pi.single i s : Fin n → ℝ) := fun i s hs => Pi.single_nonneg.2 hs
    simp only [Pi.sub_apply]
    linarith only [single_mul_single hkl i s, single_mul_single hkl j t, mul_nonneg (nonneg i hs k) (nonneg j ht l),
      mul_nonneg (nonneg j ht k) (nonneg i hs l)]
  have hd : ∀ i, M i i ≤ 0 := by
    intro i
    have := sum_nonpos_of_signs h (x := Pi.single i 1) fun k l hkl => (single_mul_single hkl i 1).le
    simpa [Pi.single_apply] using this
  refine ⟨hd, ?_, fun i j hij => ?_⟩
  · -- the unit matrix
    have := h 1 PosDef.one fun i j hij => (one_apply_ne hij).le
    by_contra! hc
    refine this.not_ge (sum_nonneg fun i _ => ?_)
    simpa [Matrix.one_apply] using hc i
  · by_contra! hc
    obtain ⟨hm, hs⟩ := hc
    rcases (hd i).lt_or_eq with hi | hi
    · -- `s = -M i j` and `t = -M i i`
      have := pair i j hij (-M i j) (-M i i) (neg_nonneg.2 hm.le) (neg_nonneg.2 hi.le)
      have e := mul_neg_of_neg_of_pos hi (sub_pos.2 hs)
      linarith only [this, e]
    · -- the entry on the diagonal is zero, so a large `s` and `t = 1` are enough
      have := pair i j hij ((1 - M j j) / -M i j) 1 (div_nonneg (by linarith only [hd j]) (neg_nonneg.2 hm.le)) zero_le_one
      have e : (1 - M j j) / -M i j * 1 * M i j = -(1 - M j j) := by
        rw [mul_one, div_neg, neg_mul, div_mul_cancel₀ _ hm.ne]
      rw [hi, mul_zero, mul_assoc 2, e] at this
      linarith only [this, hd j]

end MinimalityLibrary.ObtuseCorner
