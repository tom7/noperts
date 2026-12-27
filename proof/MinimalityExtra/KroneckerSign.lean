module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-!
# Signs of the coefficients of a polynomial from one large integer

Let `p` be a polynomial in several variables with integer coefficients of absolute value less than `2 ^ (b - 1)`. Substitute powers of `2 ^ b` for the variables, such
that different monomials of `p` become different powers. Then the value of `p` is one integer, and its digits in the base `2 ^ b` are the coefficients of `p`, if none of
these digits has its highest bit. This can be read off from one bitwise conjunction, so the calculation is a few operations with large integers.

* `Rep`: a real number is the value of a polynomial, homogeneous for a grading, with the given value at the powers of the base and a bound for the coefficients. The
  definition is closed under `0`, `+`, `-`, `*`.
* `Rep.nonneg`, `Rep.monomial_le`, `Rep.eq_zero`: what the digits say about the real number.
-/

@[expose] public section

namespace KroneckerSign

open MvPolynomial

/-! ### Digits -/

section digits

/-- The number with the digits `1` at the places `0, ..., L - 1`. -/
theorem ones_eq {b : ℕ} (hb : 0 < b) (L : ℕ) : (2 ^ (b * L) - 1) / (2 ^ b - 1) = ∑ i ∈ Finset.range L, (2 ^ b) ^ i := by
  have h2 : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) two_pos hb
  rw [Nat.geomSum_eq h2, pow_mul]

theorem ones_lt {B : ℕ} (hB : 2 ≤ B) (k : ℕ) : ∑ i ∈ Finset.range k, B ^ i < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; nlinarith [Nat.pow_pos (n := k) (show 0 < B by omega)]

/-- If a number has no bit in common with the mask, then the digit `k` is less than half of the base. -/
theorem digit_lt_of_mask {b L N k : ℕ} (hb : 0 < b) (h : Nat.land N (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))) = 0) (hk : k < L) :
    N / 2 ^ (b * k) % 2 ^ b < 2 ^ (b - 1) := by
  have hB : 2 ^ b = 2 ^ (b - 1) * 2 := by rw [← pow_succ]; congr 1; omega
  have h2 : 2 ≤ 2 ^ b := by simpa using Nat.pow_le_pow_right (n := 2) two_pos hb
  have hc : 0 < 2 ^ (b - 1) := by positivity
  have ht : (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))).testBit (b * k + (b - 1)) = true := by
    obtain ⟨j, rfl⟩ : ∃ j, L = k + (j + 1) := ⟨L - k - 1, by omega⟩
    rw [ones_eq hb, Finset.sum_range_add, Finset.sum_range_succ', Nat.testBit_eq_decide_div_mod_eq, show 2 ^ (b * k + (b - 1)) = (2 ^ b) ^ k * 2 ^ (b - 1) by rw [pow_add, pow_mul]]
    have hl := ones_lt h2 k
    have e : 2 ^ (b - 1) * (∑ i ∈ Finset.range k, (2 ^ b) ^ i + (∑ i ∈ Finset.range j, (2 ^ b) ^ (k + (i + 1)) + (2 ^ b) ^ (k + 0))) =
        2 ^ (b - 1) * (∑ i ∈ Finset.range k, (2 ^ b) ^ i) + (2 ^ b) ^ k * 2 ^ (b - 1) * (1 + 2 * (2 ^ (b - 1) * ∑ i ∈ Finset.range j, (2 ^ b) ^ i)) := by
      have : ∑ i ∈ Finset.range j, (2 ^ b) ^ (k + (i + 1)) = (2 ^ b) ^ k * (2 ^ (b - 1) * 2) * ∑ i ∈ Finset.range j, (2 ^ b) ^ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hB]; ring
      rw [this]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hl hc)]
    simp [Nat.add_mod]
  have hf : N.testBit (b * k + (b - 1)) = false := by
    have h0 : (N &&& (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1)))).testBit (b * k + (b - 1)) = false := by
      rw [show N &&& (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))) = 0 from h]; simp
    rw [Nat.testBit_and, ht, Bool.and_true] at h0
    exact h0
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul, decide_eq_false_iff_not] at hf
  rw [hB]
  have h3 : N / 2 ^ (b * k) % (2 ^ (b - 1) * 2) / 2 ^ (b - 1) = 0 := by
    rw [Nat.mod_mul_right_div_self]; omega
  exact (Nat.div_eq_zero_iff_lt hc).1 h3

/-- A block of digits that does not vanish has a digit that does not vanish. -/
theorem exists_digit {B x n : ℕ} (h : x % B ^ n ≠ 0) : ∃ k < n, x / B ^ k % B ≠ 0 := by
  induction n with
  | zero => simp [Nat.mod_one] at h
  | succ n ih =>
    by_cases h0 : x % B ^ n = 0
    · refine ⟨n, by omega, fun h1 => h ?_⟩
      rw [Nat.mod_pow_succ, h0, h1]; simp
    · obtain ⟨k, hk, hk'⟩ := ih h0
      exact ⟨k, by omega, hk'⟩

/-- A polynomial in one variable with small coefficients is given by the digits of its value at the base. -/
theorem coeff_eq_digit {c : ℕ} (hc : 0 < c) (k : ℕ) : ∀ (q : Polynomial ℤ) (N : ℕ), (∀ j, |q.coeff j| < c) → q.eval ((2 * c : ℕ) : ℤ) = N →
    (∀ j, N / (2 * c) ^ j % (2 * c) < c) → q.coeff k = ((N / (2 * c) ^ k % (2 * c) : ℕ) : ℤ) := by
  have key : ∀ (q : Polynomial ℤ) (N : ℕ), (∀ j, |q.coeff j| < c) → q.eval ((2 * c : ℕ) : ℤ) = N → (∀ j, N / (2 * c) ^ j % (2 * c) < c) →
      q.coeff 0 = ((N % (2 * c) : ℕ) : ℤ) ∧ q.divX.eval ((2 * c : ℕ) : ℤ) = ((N / (2 * c) : ℕ) : ℤ) := by
    intro q N hq he hN
    have e := congrArg (Polynomial.eval ((2 * c : ℕ) : ℤ)) (Polynomial.divX_mul_X_add q)
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, he] at e
    have h0 := abs_lt.1 (hq 0)
    have h1 := hN 0
    rw [pow_zero, Nat.div_one] at h1
    have h2 : ((2 * c : ℕ) : ℤ) * ((N / (2 * c) : ℕ) : ℤ) + ((N % (2 * c) : ℕ) : ℤ) = N := by exact_mod_cast Nat.div_add_mod N (2 * c)
    have h3 : (0 : ℤ) ≤ ((N % (2 * c) : ℕ) : ℤ) := by positivity
    have h4 : ((N % (2 * c) : ℕ) : ℤ) < c := by exact_mod_cast h1
    generalize ((N % (2 * c) : ℕ) : ℤ) = r at *
    generalize ((N / (2 * c) : ℕ) : ℤ) = s at *
    generalize Polynomial.eval ((2 * c : ℕ) : ℤ) q.divX = t at *
    push_cast at e h2
    have h5 : t = s := by
      have h6 : 2 * (c : ℤ) * (t - s) = r - q.coeff 0 := by linear_combination e - h2
      have hc' : (0 : ℤ) < c := by exact_mod_cast hc
      have l1 : t - s < 1 := by by_contra hh; nlinarith only [h0, h4, e, h2, hh]
      have l2 : -1 < t - s := by by_contra hh; nlinarith only [hc, h0, h3, e, h2, hh]
      omega
    exact ⟨by subst h5; linarith, h5⟩
  induction k with
  | zero => intro q N hq he hN; rw [(key q N hq he hN).1, pow_zero, Nat.div_one]
  | succ k ih =>
    intro q N hq he hN
    have e : ∀ j, N / (2 * c) ^ (j + 1) = N / (2 * c) / (2 * c) ^ j := fun j => by rw [pow_succ', Nat.div_div_eq_div_mul]
    rw [← Polynomial.coeff_divX, ih q.divX (N / (2 * c)) (fun j => by rw [Polynomial.coeff_divX]; exact hq _) (key q N hq he hN).2
      (fun j => by rw [← e]; exact hN _), e]

end digits

/-! ### Values of polynomials -/

variable {σ M : Type*} [AddCommMonoid M]

/-- The real number `a` is the value at `ρ` of a polynomial with integer coefficients, homogeneous of degree `m` for the grading `wt`, whose value at the powers
`B ^ kk i` is `z`. The sum of the absolute values of its coefficients is at most `n`. -/
def Rep (wt : σ → M) (kk : σ → ℕ) (B : ℕ) (ρ : σ → ℝ) (m : M) (a : ℝ) (z : ℤ) (n : ℕ) : Prop :=
  ∃ p P : MvPolynomial σ ℤ, IsWeightedHomogeneous wt p m ∧ (∀ e, |p.coeff e| ≤ P.coeff e) ∧ eval (fun _ => 1) P = (n : ℤ) ∧
    eval (fun i => (B : ℤ) ^ kk i) p = z ∧ aeval ρ p = a

variable {wt : σ → M} {kk : σ → ℕ} {B : ℕ} {ρ : σ → ℝ} {m m' : M} {a a' : ℝ} {z z' : ℤ} {n n' : ℕ}

theorem Rep.zero (m : M) : Rep wt kk B ρ m 0 0 0 := ⟨0, 0, isWeightedHomogeneous_zero _ _ _, by simp, by simp, by simp, by simp⟩

/-- The variables. -/
theorem Rep.var (i : σ) : Rep wt kk B ρ (wt i) (ρ i) ((B : ℤ) ^ kk i) 1 :=
  ⟨X i, X i, isWeightedHomogeneous_X _ _ _, fun e => by classical rw [coeff_X]; split_ifs <;> simp, by simp, by simp, by simp⟩

/-- Multiples of a representation by an integer. -/
theorem Rep.smul (c : ℤ) (h : Rep wt kk B ρ m a z n) : Rep wt kk B ρ m (c * a) (c * z) (c.natAbs * n) := by
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨C c * p, C |c| * P, ?_, fun e => ?_, ?_, by simp [h4], by simp [h5]⟩
  · simpa using (isWeightedHomogeneous_C wt c).mul h1
  · rw [coeff_C_mul, coeff_C_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (h2 e) (abs_nonneg _)
  · simp [h3]

theorem Rep.add (h : Rep wt kk B ρ m a z n) (h' : Rep wt kk B ρ m a' z' n') : Rep wt kk B ρ m (a + a') (z + z') (n + n') := by
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨q, Q, k1, k2, k3, k4, k5⟩ := h'
  refine ⟨p + q, P + Q, h1.add k1, fun e => ?_, by simp [h3, k3], by simp [h4, k4], by simp [h5, k5]⟩
  rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp, show (P + Q).coeff e = P.coeff e + Q.coeff e by simp]; exact (abs_add_le _ _).trans (add_le_add (h2 e) (k2 e))

theorem Rep.sub (h : Rep wt kk B ρ m a z n) (h' : Rep wt kk B ρ m a' z' n') : Rep wt kk B ρ m (a - a') (z - z') (n + n') := by
  have := h.add (h'.smul (-1))
  simpa [← sub_eq_add_neg] using this

theorem Rep.mul (h : Rep wt kk B ρ m a z n) (h' : Rep wt kk B ρ m' a' z' n') : Rep wt kk B ρ (m + m') (a * a') (z * z') (n * n') := by
  classical
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨q, Q, k1, k2, k3, k4, k5⟩ := h'
  refine ⟨p * q, P * Q, h1.mul k1, fun e => ?_, by simp [h3, k3], by simp [h4, k4], by simp [h5, k5]⟩
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]; exact mul_le_mul (h2 _) (k2 _) (abs_nonneg _) ((abs_nonneg _).trans (h2 _))

/-! ### Signs -/

/-- Different monomials of degree `m` become different powers of the base. -/
def Separates [Fintype σ] (wt : σ → M) (kk : σ → ℕ) (m : M) : Prop :=
  ∀ d d' : σ →₀ ℕ, Finsupp.weight wt d = m → Finsupp.weight wt d' = m → ∑ i, d i * kk i = ∑ i, d' i * kk i → d = d'

/-- All digits in the base `2 ^ b` are less than half of the base. -/
def SmallDigits (b N : ℕ) : Prop := ∀ k, N / 2 ^ (b * k) % 2 ^ b < 2 ^ (b - 1)

theorem smallDigits_zero (b : ℕ) : SmallDigits b 0 := fun k => by simp

/-- The test for small digits: one bitwise conjunction with a mask. -/
theorem smallDigits_of_mask {b L N : ℕ} (hb : 0 < b) (hN : N < 2 ^ (b * L)) (h : Nat.land N (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))) = 0) :
    SmallDigits b N := by
  intro k
  rcases lt_or_ge k L with hk | hk
  · exact digit_lt_of_mask hb h hk
  · rw [Nat.div_eq_of_lt (hN.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left b hk)))]; simp

variable [Fintype σ]

/-- The real number is a combination of monomials whose coefficients are digits of the value. -/
theorem Rep.digits {b N : ℕ} (hb : 0 < b) (hs : Separates wt kk m) (h : Rep wt kk (2 ^ b) ρ m a (N : ℤ) n) (hn : n < 2 ^ (b - 1)) (hN : SmallDigits b N) :
    ∃ S : Finset (σ →₀ ℕ), a = ∑ d ∈ S, ((N / 2 ^ (b * ∑ i, d i * kk i) % 2 ^ b : ℕ) : ℝ) * ∏ i, ρ i ^ d i ∧ (∀ d ∈ S, Finsupp.weight wt d = m) ∧
      ∀ k, N / 2 ^ (b * k) % 2 ^ b ≠ 0 → ∃ d ∈ S, ∑ i, d i * kk i = k := by
  classical
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  have hB : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  let f : (σ →₀ ℕ) → ℕ := fun d => ∑ i, d i * kk i
  let q : Polynomial ℤ := ∑ d ∈ p.support, Polynomial.monomial (f d) (p.coeff d)
  have hw : ∀ d ∈ p.support, Finsupp.weight wt d = m := fun d hd => h1 (mem_support_iff.1 hd)
  have hq : ∀ d ∈ p.support, q.coeff (f d) = p.coeff d := by
    intro d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single d (fun d' hd' hne => ite_eq_right fun he => hne (hs _ _ (hw _ hd') (hw _ hd) he.symm)) (fun h => absurd hd h), ite_eq_left rfl]
  have hq0 : ∀ k, q.coeff k ≠ 0 → ∃ d ∈ p.support, f d = k := by
    intro k hk
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply] at hk
    obtain ⟨d, hd, hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    exact ⟨d, hd, by by_contra hh; exact hd' (ite_eq_right (Ne.symm hh))⟩
  have hP : ∀ d, 0 ≤ P.coeff d := fun d => (abs_nonneg _).trans (h2 d)
  have hle : ∀ d, P.coeff d ≤ n := by
    intro d
    rw [← h3, eval_eq']
    by_cases hd : d ∈ P.support
    · have := Finset.single_le_sum (f := fun d => P.coeff d * ∏ i, (1 : ℤ) ^ d i) (fun d _ => by simpa using hP d) hd
      simpa using this
    · rw [notMem_support_iff.1 hd]; exact Finset.sum_nonneg fun d _ => by simpa using hP d
  have hsmall : ∀ k, |q.coeff k| < ((2 ^ (b - 1) : ℕ) : ℤ) := by
    intro k
    by_cases hk : q.coeff k = 0
    · rw [hk]; simp
    · obtain ⟨d, hd, rfl⟩ := hq0 k hk
      rw [hq d hd]
      exact ((h2 d).trans (hle d)).trans_lt (by exact_mod_cast hn)
  have he : q.eval ((2 * 2 ^ (b - 1) : ℕ) : ℤ) = N := by
    rw [← h4, eval_eq', ← hB]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [f, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm]
  have hd : ∀ k, q.coeff k = ((N / 2 ^ (b * k) % 2 ^ b : ℕ) : ℤ) := by
    intro k
    have := coeff_eq_digit (by positivity) k q N hsmall he fun j => by rw [← hB, ← pow_mul]; exact hN j
    rwa [← hB, ← pow_mul] at this
  refine ⟨p.support, ?_, hw, fun k hk => hq0 k (by rw [hd]; exact_mod_cast hk)⟩
  rw [← h5, aeval_def, eval₂_eq']
  refine Finset.sum_congr rfl fun d hd' => ?_
  rw [← hq d hd', hd]; simp only [f, eq_intCast, Int.cast_natCast]

variable {b N : ℕ}

/-- If the digits are small, the number is not negative. -/
theorem Rep.nonneg (hb : 0 < b) (hs : Separates wt kk m) (h : Rep wt kk (2 ^ b) ρ m a (N : ℤ) n) (hn : n < 2 ^ (b - 1)) (hN : SmallDigits b N)
    (hρ : ∀ i, 0 ≤ ρ i) : 0 ≤ a := by
  obtain ⟨S, e, -, -⟩ := h.digits hb hs hn hN
  rw [e]; exact Finset.sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _)

/-- If a block of digits does not vanish, the number is at least as large as a monomial that belongs to this block. -/
theorem Rep.monomial_le (hb : 0 < b) (hs : Separates wt kk m) (h : Rep wt kk (2 ^ b) ρ m a (N : ℤ) n) (hn : n < 2 ^ (b - 1)) (hN : SmallDigits b N)
    (hρ : ∀ i, 0 ≤ ρ i) {s l : ℕ} (hl : N / 2 ^ (b * s) % 2 ^ (b * l) ≠ 0) :
    ∃ d : σ →₀ ℕ, Finsupp.weight wt d = m ∧ s ≤ ∑ i, d i * kk i ∧ ∑ i, d i * kk i < s + l ∧ ∏ i, ρ i ^ d i ≤ a := by
  obtain ⟨S, e, hw, hS⟩ := h.digits hb hs hn hN
  rw [pow_mul 2 b l] at hl
  obtain ⟨k, hk, hk'⟩ := exists_digit hl
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, ← mul_add] at hk'
  obtain ⟨d, hd, hd'⟩ := hS _ hk'
  refine ⟨d, hw d hd, by omega, by omega, ?_⟩
  have hp : ∀ d : σ →₀ ℕ, 0 ≤ ∏ i, ρ i ^ d i := fun d => Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _
  have h1 := Finset.single_le_sum (f := fun d : σ →₀ ℕ => ((N / 2 ^ (b * ∑ i, d i * kk i) % 2 ^ b : ℕ) : ℝ) * ∏ i, ρ i ^ d i)
    (fun d _ => mul_nonneg (Nat.cast_nonneg _) (hp d)) hd
  rw [← e] at h1
  refine le_trans ?_ h1
  have h2 : (1 : ℝ) ≤ ((N / 2 ^ (b * ∑ i, d i * kk i) % 2 ^ b : ℕ) : ℝ) := by
    rw [hd']; exact_mod_cast Nat.one_le_iff_ne_zero.2 hk'
  exact le_mul_of_one_le_left (hp d) h2

/-- If the value is `0`, the number is `0`. -/
theorem Rep.eq_zero (hb : 0 < b) (hs : Separates wt kk m) (h : Rep wt kk (2 ^ b) ρ m a 0 n) (hn : n < 2 ^ (b - 1)) : a = 0 := by
  obtain ⟨S, e, -, -⟩ := Rep.digits (N := 0) hb hs (by simpa using h) hn (smallDigits_zero b)
  simpa using e

end KroneckerSign
