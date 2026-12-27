module

public import Mathlib

/-!
# Certificates for systems of inequalities on a box

A row is a linear form in three nonnegative weights `W₀`, `W₁`, `W₂`. Its coefficients are polynomials with integer coefficients in some variables, and the variables are in a box. To show that all rows cannot be nonnegative at the same time, we divide the box into smaller boxes. On each of them we
give multipliers. A multiplier is a nonnegative constant plus nonnegative multiples of the distances to the ends of the box. The sum of the rows with these multipliers has only nonpositive Bernstein coefficients, for each of the three weights.

The Bernstein coefficients are found as follows. The variable `z i` with the ends `a / D`, `b / D` is `(a + b * y) / (D * (1 + y))` with a new variable `0 ≤ y`. After the multiplication with the denominators, the coefficients of the polynomial in the new variables are the Bernstein coefficients up to positive factors.
We write the polynomial as a difference of two polynomials `P - N` whose coefficients are natural numbers, and compare the coefficients. The new variables are replaced by powers of one large number `X`, so `P` and `N` are two natural numbers, and the coefficients are their digits in the base `X`. The sum of all coefficients is less than `X`, so
there is no carry. The kernel needs only a few operations with large numbers.

- `Term`, `Row`: the polynomials and the rows.
- `Term.pair`: the pair `P`, `N`, over any semiring. `Term.pair_sub`: `P - N` is the value of the polynomial times the denominators. `Term.pair_map`: the pair and homomorphisms.
- `coeff_le`: from the digits to the coefficients.
- `Term.nonpos_of_check`: the test for the sign of one polynomial on a box.
- `Cover`: a division of a box, with the multipliers. `Cover.sound`: If the test succeeds, then nonnegative rows give `∑ l, W l * T l ≤ 0`, where the target `T` is a row, too. If the target is positive, this is a contradiction.
-/

@[expose] public section

namespace MinimalityExtra.BoxCertificate

/-! ## Polynomials -/

/-- A polynomial with integer coefficients in the variables `z 0`, `z 1`, ... -/
inductive Term where
  | num (n : ℕ)
  | var (i : ℕ)
  | add (s t : Term)
  | sub (s t : Term)
  | mul (s t : Term)

/-- The product of the first `n` numbers `U i ^ e i`. -/
def pad {A : Type*} [CommSemiring A] (U : ℕ → A) (e : ℕ → ℕ) : ℕ → A
  | 0 => 1
  | n + 1 => pad U e n * U n ^ e n

section Pad

variable {A B : Type*} [CommSemiring A] [CommSemiring B] (U : ℕ → A)

theorem pad_mul (e f : ℕ → ℕ) (n : ℕ) : pad U e n * pad U f n = pad U (fun i => e i + f i) n := by
  induction n with
  | zero => simp [pad]
  | succ n h => simp only [pad, pow_add, ← h]; ring

theorem pad_sub {e f : ℕ → ℕ} (h : ∀ i, e i ≤ f i) (n : ℕ) : pad U (fun i => f i - e i) n * pad U e n = pad U f n := by
  rw [pad_mul]; exact congrArg (pad U · n) (funext fun i => Nat.sub_add_cancel (h i))

theorem pad_single (i n : ℕ) : pad U (fun j => if j = i then 1 else 0) n = if i < n then U i else 1 := by
  induction n with
  | zero => simp [pad]
  | succ n h =>
    rw [pad, h]
    rcases lt_trichotomy i n with k | k | k
    · simp [k, k.ne', k.trans (Nat.lt_succ_self n)]
    · simp [k]
    · simp [k.not_gt, k.ne, show ¬ i < n + 1 by omega]

theorem pad_zero (n : ℕ) : pad U (fun _ => 0) n = 1 := by
  induction n with
  | zero => rfl
  | succ n h => simp [pad, h]

theorem pad_map (φ : A →+* B) (e : ℕ → ℕ) (n : ℕ) : pad (fun i => φ (U i)) e n = φ (pad U e n) := by
  induction n with
  | zero => simp [pad]
  | succ n h => simp [pad, h]

end Pad

namespace Term

instance : Add Term := ⟨add⟩
instance : Sub Term := ⟨sub⟩
instance : Mul Term := ⟨mul⟩

/-- The value at the point `z`. -/
def val (z : ℕ → ℝ) : Term → ℝ
  | num n => n
  | var i => z i
  | add s t => s.val z + t.val z
  | sub s t => s.val z - t.val z
  | mul s t => s.val z * t.val z

section Val

variable (z : ℕ → ℝ) (s t : Term)

@[simp] theorem val_num (n : ℕ) : (num n).val z = n := rfl
@[simp] theorem val_var (i : ℕ) : (var i).val z = z i := rfl
@[simp] theorem val_add : (s + t).val z = s.val z + t.val z := rfl
@[simp] theorem val_sub : (s - t).val z = s.val z - t.val z := rfl
@[simp] theorem val_mul : (s * t).val z = s.val z * t.val z := rfl

end Val

/-- A bound for the degree in the variable `i`. -/
def deg : Term → ℕ → ℕ
  | num _, _ => 0
  | var j, i => if i = j then 1 else 0
  | add s t, i => max (s.deg i) (t.deg i)
  | sub s t, i => max (s.deg i) (t.deg i)
  | mul s t, i => s.deg i + t.deg i

/-- The numerator, as a difference of two numbers. The variable `z i` is `L i / U i`, and `n` is the number of variables. -/
def pair {A : Type*} [CommSemiring A] (U L : ℕ → A) (n : ℕ) : Term → A × A
  | num m => (m, 0)
  | var i => (L i, 0)
  | add s t =>
    (pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * (s.pair U L n).1 + pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * (t.pair U L n).1,
      pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * (s.pair U L n).2 + pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * (t.pair U L n).2)
  | sub s t =>
    (pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * (s.pair U L n).1 + pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * (t.pair U L n).2,
      pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * (s.pair U L n).2 + pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * (t.pair U L n).1)
  | mul s t => ((s.pair U L n).1 * (t.pair U L n).1 + (s.pair U L n).2 * (t.pair U L n).2, (s.pair U L n).1 * (t.pair U L n).2 + (s.pair U L n).2 * (t.pair U L n).1)

theorem pair_sub {U L z : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, U i * z i = L i) (h' : ∀ i, n ≤ i → z i = L i) (t : Term) : (t.pair U L n).1 - (t.pair U L n).2 = pad U t.deg n * t.val z := by
  have e1 : ∀ s t : Term, pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * pad U s.deg n = pad U (fun i => max (s.deg i) (t.deg i)) n := fun s t => pad_sub U (fun i => le_max_left _ _) n
  have e2 : ∀ s t : Term, pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * pad U t.deg n = pad U (fun i => max (s.deg i) (t.deg i)) n := fun s t => pad_sub U (fun i => le_max_right _ _) n
  induction t with
  | num m =>
    have : pad U (num m).deg n = 1 := pad_zero U n
    simp [pair, val, this]
  | var i =>
    have : pad U (var i).deg n = if i < n then U i else 1 := pad_single U i n
    rw [this]
    split_ifs with k
    · simp [pair, val, h i k]
    · simp [pair, val, h' i (not_lt.1 k)]
  | add s t hs ht =>
    have : pad U (add s t).deg n = pad U (fun i => max (s.deg i) (t.deg i)) n := rfl
    simp only [pair, val, this]
    linear_combination pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * hs + pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * ht + s.val z * e1 s t + t.val z * e2 s t
  | sub s t hs ht =>
    have : pad U (sub s t).deg n = pad U (fun i => max (s.deg i) (t.deg i)) n := rfl
    simp only [pair, val, this]
    linear_combination pad U (fun i => max (s.deg i) (t.deg i) - s.deg i) n * hs - pad U (fun i => max (s.deg i) (t.deg i) - t.deg i) n * ht + s.val z * e1 s t - t.val z * e2 s t
  | mul s t hs ht =>
    have : pad U (mul s t).deg n = pad U s.deg n * pad U t.deg n := (pad_mul U _ _ n).symm
    simp only [pair, val, this]
    linear_combination ((t.pair U L n).1 - (t.pair U L n).2) * hs + pad U s.deg n * s.val z * ht

theorem pair_map {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (U L : ℕ → A) (n : ℕ) (t : Term) : t.pair (fun i => φ (U i)) (fun i => φ (L i)) n = (φ (t.pair U L n).1, φ (t.pair U L n).2) := by
  induction t with
  | num m => simp [pair]
  | var i => simp [pair]
  | add s t hs ht => simp only [pair, hs, ht, pad_map, map_add, map_mul]
  | sub s t hs ht => simp only [pair, hs, ht, pad_map, map_add, map_mul]
  | mul s t hs ht => simp only [pair, hs, ht, map_add, map_mul]

theorem pair_congr {A : Type*} [CommSemiring A] {U U' L L' : ℕ → A} {n : ℕ} (hU : ∀ i < n, U i = U' i) (hL : ∀ i, L i = L' i) (t : Term) : t.pair U L n = t.pair U' L' n := by
  have P : ∀ e k, k ≤ n → pad U e k = pad U' e k := fun e k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k h => intro hk; rw [pad, pad, h (Nat.le_of_succ_le hk), hU k hk]
  have P' : ∀ e, pad U e n = pad U' e n := fun e => P e n le_rfl
  induction t with
  | num m => rfl
  | var i => simp only [pair, hL]
  | add s t hs ht => simp only [pair, hs, ht, P']
  | sub s t hs ht => simp only [pair, hs, ht, P']
  | mul s t hs ht => simp only [pair, hs, ht]

theorem continuous_val (t : Term) : Continuous fun z : ℕ → ℝ => t.val z := by
  induction t with
  | num n => exact continuous_const
  | var i => exact continuous_apply i
  | add s t hs ht => exact hs.add ht
  | sub s t hs ht => exact hs.sub ht
  | mul s t hs ht => exact hs.mul ht

end Term

/-! ## Digits -/

/-- The weights of the digits: `z i` with degree at most `d i` is replaced by the power `weight d i`. -/
def weight (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => weight d i * (d i + 1)

theorem sum_lt_weight {d m : ℕ → ℕ} : ∀ n, (∀ i < n, m i ≤ d i) → ∑ i ∈ Finset.range n, m i * weight d i < weight d n
  | 0, _ => by simp [weight]
  | n + 1, h => by
    rw [Finset.sum_range_succ, weight]
    have a := sum_lt_weight n fun i hi => h i (hi.trans (Nat.lt_succ_self n))
    have b := Nat.mul_le_mul_right (weight d n) (h n (Nat.lt_succ_self n))
    linarith [mul_comm (d n) (weight d n)]

theorem weight_injective {d m m' : ℕ → ℕ} : ∀ n, (∀ i < n, m i ≤ d i) → (∀ i < n, m' i ≤ d i) → ∑ i ∈ Finset.range n, m i * weight d i = ∑ i ∈ Finset.range n, m' i * weight d i → ∀ i < n, m i = m' i
  | 0, _, _, _ => by simp
  | n + 1, h, h', e => by
    have k := fun i (hi : i < n) => h i (hi.trans (Nat.lt_succ_self n))
    have k' := fun i (hi : i < n) => h' i (hi.trans (Nat.lt_succ_self n))
    have a := sum_lt_weight n k
    have a' := sum_lt_weight n k'
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at e
    have w := (Nat.zero_le _).trans_lt a
    have q : m n = m' n := by
      have := congrArg (· / weight d n) e
      simpa [Nat.add_mul_div_right _ _ w, Nat.div_eq_of_lt a, Nat.div_eq_of_lt a'] using this
    rw [q] at e
    have r := weight_injective n k k' (Nat.add_right_cancel e)
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with j | rfl
    exacts [r i j, q]

/-- The digits of `P` in the base `X` are at most the digits of `N`. There are at most `k` digits. -/
def digitsLe (X : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, P, _ => Nat.beq P 0
  | k + 1, P, N => Nat.ble (P % X) (N % X) && digitsLe X k (P / X) (N / X)

theorem digitsLe_coeff {X : ℕ} : ∀ (k : ℕ) (p q : Polynomial ℕ), (∀ i, p.coeff i < X) → (∀ i, q.coeff i < X) → digitsLe X k (p.eval X) (q.eval X) = true → ∀ i, p.coeff i ≤ q.coeff i
  | 0, p, q, hp, _, h, i => by
    have e : p.eval X = 0 := Nat.eq_of_beq_eq_true h
    rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_eq_zero_iff] at e
    by_cases hi : i ∈ p.support
    · have := e i hi
      rw [Nat.mul_eq_zero] at this
      rcases this with k | k
      · simp [k]
      · exact absurd (pow_eq_zero_iff (fun h0 => by simp [h0] at k) |>.1 k) ((Nat.zero_le _).trans_lt (hp 0)).ne'
    · simp [Polynomial.notMem_support_iff.1 hi]
  | k + 1, p, q, hp, hq, h, i => by
    have e : ∀ p : Polynomial ℕ, (∀ i, p.coeff i < X) → p.eval X % X = p.coeff 0 ∧ p.eval X / X = p.divX.eval X := fun p hp => by
      have a : p.eval X = p.coeff 0 + X * p.divX.eval X := by
        conv_lhs => rw [← Polynomial.divX_mul_X_add p]
        simp [mul_comm, add_comm]
      have X0 := (Nat.zero_le _).trans_lt (hp 0)
      exact ⟨by rw [a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0)], by rw [a, Nat.add_mul_div_left _ _ X0, Nat.div_eq_of_lt (hp 0), zero_add]⟩
    rw [digitsLe, Bool.and_eq_true, (e p hp).1, (e p hp).2, (e q hq).1, (e q hq).2] at h
    cases i with
    | zero => exact Nat.le_of_ble_eq_true h.1
    | succ i =>
      have := digitsLe_coeff k p.divX q.divX (fun i => by rw [Polynomial.coeff_divX]; exact hp _) (fun i => by rw [Polynomial.coeff_divX]; exact hq _) h.2 i
      simpa only [Polynomial.coeff_divX] using this

section Several

open MvPolynomial

variable {n : ℕ} {d : ℕ → ℕ}

/-- All variables are replaced by powers of one variable. -/
noncomputable def single (n : ℕ) (d : ℕ → ℕ) : MvPolynomial (Fin n) ℕ →+* Polynomial ℕ := (aeval fun i : Fin n => (Polynomial.X : Polynomial ℕ) ^ weight d i : MvPolynomial (Fin n) ℕ →ₐ[ℕ] Polynomial ℕ)

theorem coeff_single (f : MvPolynomial (Fin n) ℕ) (k : ℕ) : (single n d f).coeff k = ∑ m ∈ f.support, if k = ∑ i, m i * weight d i then f.coeff m else 0 := by
  have : single n d f = ∑ m ∈ f.support, Polynomial.C (f.coeff m) * Polynomial.X ^ ∑ i, m i * weight d i := by
    rw [single, RingHom.coe_coe, aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  rw [this, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => by rw [Polynomial.coeff_C_mul_X_pow]

/-- **From the digits to the coefficients.** -/
theorem coeff_le {f g : MvPolynomial (Fin n) ℕ} (hf : ∀ i, f.degreeOf i ≤ d i) (hg : ∀ i, g.degreeOf i ≤ d i) (h : ∀ k, (single n d f).coeff k ≤ (single n d g).coeff k) (m : Fin n →₀ ℕ) : f.coeff m ≤ g.coeff m := by
  by_cases hm : m ∈ f.support
  swap
  · rw [notMem_support_iff.1 hm]; exact Nat.zero_le _
  have a := h (∑ i, m i * weight d i)
  rw [coeff_single, coeff_single] at a
  have b := Finset.single_le_sum (f := fun m' : Fin n →₀ ℕ => if ∑ i, m i * weight d i = ∑ i, m' i * weight d i then f.coeff m' else 0) (fun _ _ => Nat.zero_le _) hm
  simp only [ite_true] at b
  refine b.trans (a.trans ?_)
  have ext : ∀ m' ∈ g.support, ∑ i, m i * weight d i = ∑ i, m' i * weight d i → m = m' := fun m' hm' e => by
    have r : ∀ m : Fin n →₀ ℕ, ∑ i, m i * weight d i = ∑ i ∈ Finset.range n, (if h : i < n then m ⟨i, h⟩ else 0) * weight d i := fun m => by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => by simp
    rw [r, r] at e
    have c : ∀ {f : MvPolynomial (Fin n) ℕ}, (∀ i, f.degreeOf i ≤ d i) → ∀ m ∈ f.support, ∀ i < n, (if h : i < n then m ⟨i, h⟩ else 0) ≤ d i := fun hf m hm i hi => by
      rw [dite_eq_left hi]; exact (monomial_le_degreeOf ⟨i, hi⟩ hm).trans (hf ⟨i, hi⟩)
    ext i
    simpa using weight_injective n (c hf m hm) (c hg m' hm') e i i.2
  calc _ ≤ ∑ m' ∈ g.support, if m = m' then g.coeff m' else 0 := Finset.sum_le_sum fun m' hm' => by
        split_ifs with p q
        exacts [le_rfl, absurd (ext m' hm' p) q, Nat.zero_le _, le_rfl]
    _ ≤ g.coeff m := by rw [Finset.sum_ite_eq]; split_ifs <;> simp

theorem eval_le {f g : MvPolynomial (Fin n) ℕ} (h : ∀ m, f.coeff m ≤ g.coeff m) {y : Fin n → ℝ} (hy : ∀ i, 0 ≤ y i) : aeval y f ≤ aeval y g := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq']
  have P : ∀ m : Fin n →₀ ℕ, 0 ≤ ∏ i, y i ^ m i := fun m => Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _
  have s : f.support ⊆ g.support := fun m hm => by
    rw [mem_support_iff] at hm ⊢
    exact fun e => hm (Nat.le_zero.1 ((h m).trans_eq e))
  refine (Finset.sum_le_sum fun m _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg s fun m _ _ => mul_nonneg ?_ (P m))
  · exact mul_le_mul_of_nonneg_right (by simpa using h m) (P m)
  · simp

theorem coeff_le_sum (p : Polynomial ℕ) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  by_cases h : i ∈ p.support
  · simpa using Finset.single_le_sum (f := fun i => p.coeff i * 1 ^ i) (fun _ _ => Nat.zero_le _) h
  · simp [Polynomial.notMem_support_iff.1 h]

theorem degreeOf_pad {U : ℕ → MvPolynomial (Fin n) ℕ} {j : Fin n} (hU : ∀ i, (U i).degreeOf j ≤ if (j : ℕ) = i then 1 else 0) (e : ℕ → ℕ) (k : ℕ) : (pad U e k).degreeOf j ≤ e j := by
  have : ∀ k, (pad U e k).degreeOf j ≤ if (j : ℕ) < k then e j else 0 := fun k => by
    induction k with
    | zero => exact (degreeOf_C (1 : ℕ) j).le.trans (Nat.zero_le _)
    | succ k h =>
      have a := (degreeOf_mul_le j (pad U e k) (U k ^ e k)).trans (add_le_add h ((degreeOf_pow_le j (U k) (e k)).trans (Nat.mul_le_mul_left _ (hU k))))
      refine a.trans ?_
      rcases lt_trichotomy (j : ℕ) k with q | q | q
      · simp [q, q.ne, q.trans (Nat.lt_succ_self k)]
      · simp [q]
      · simp [q.not_gt, q.ne', show ¬ (j : ℕ) < k + 1 by omega]
  refine (this k).trans ?_
  split_ifs <;> simp

theorem Term.degreeOf_pair {U L : ℕ → MvPolynomial (Fin n) ℕ} {j : Fin n} (hU : ∀ i, (U i).degreeOf j ≤ if (j : ℕ) = i then 1 else 0) (hL : ∀ i, (L i).degreeOf j ≤ if (j : ℕ) = i then 1 else 0) (k : ℕ) (t : Term) :
    (t.pair U L k).1.degreeOf j ≤ t.deg j ∧ (t.pair U L k).2.degreeOf j ≤ t.deg j := by
  have z : (0 : MvPolynomial (Fin n) ℕ).degreeOf j = 0 := degreeOf_zero j
  have A : ∀ {a b c d : MvPolynomial (Fin n) ℕ} {e f g h M : ℕ}, a.degreeOf j ≤ e → b.degreeOf j ≤ f → c.degreeOf j ≤ g → d.degreeOf j ≤ h → e + f ≤ M → g + h ≤ M → (a * b + c * d).degreeOf j ≤ M := fun ha hb hc hd h1 h2 =>
    (degreeOf_add_le j _ _).trans (max_le ((degreeOf_mul_le j _ _).trans ((add_le_add ha hb).trans h1)) ((degreeOf_mul_le j _ _).trans ((add_le_add hc hd).trans h2)))
  have l : ∀ a b : ℕ, max a b - a + a ≤ max a b := fun a b => (Nat.sub_add_cancel (le_max_left a b)).le
  have r : ∀ a b : ℕ, max a b - b + b ≤ max a b := fun a b => (Nat.sub_add_cancel (le_max_right a b)).le
  induction t with
  | num m => exact ⟨by rw [pair, show ((m : ℕ) : MvPolynomial (Fin n) ℕ) = C m by simp, degreeOf_C]; exact Nat.zero_le _, by simp [pair, z]⟩
  | var i => exact ⟨hL i, by simp [pair, z]⟩
  | add s t hs ht => exact ⟨A (degreeOf_pad hU _ _) hs.1 (degreeOf_pad hU _ _) ht.1 (l _ _) (r _ _), A (degreeOf_pad hU _ _) hs.2 (degreeOf_pad hU _ _) ht.2 (l _ _) (r _ _)⟩
  | sub s t hs ht => exact ⟨A (degreeOf_pad hU _ _) hs.1 (degreeOf_pad hU _ _) ht.2 (l _ _) (r _ _), A (degreeOf_pad hU _ _) hs.2 (degreeOf_pad hU _ _) ht.1 (l _ _) (r _ _)⟩
  | mul s t hs ht => exact ⟨A hs.1 ht.1 hs.2 ht.2 le_rfl le_rfl, A hs.1 ht.2 hs.2 ht.1 le_rfl le_rfl⟩

end Several

/-! ## The test on one box -/

/-- The denominators, for the new variables `y`. -/
def den {A : Type*} [CommSemiring A] (D : ℕ) (y : ℕ → A) (i : ℕ) : A := D * (1 + y i)

/-- The numerators of the variables. The ends of the box are the numbers in `B`, divided by `D`. -/
def numer {A : Type*} [CommSemiring A] (B : List (ℕ × ℕ)) (y : ℕ → A) (i : ℕ) : A := (B.getD i (0, 0)).1 + (B.getD i (0, 0)).2 * y i

/-- The comparison of the digits. -/
def comparePair (X k : ℕ) (a : ℕ × ℕ) : Bool := digitsLe X k a.1 a.2

/-- The test for the base `X`. -/
def Term.checkBase (D : ℕ) (B : List (ℕ × ℕ)) (t : Term) (X : ℕ) : Bool :=
  comparePair X (weight t.deg B.length) (t.pair (den D fun i => X ^ weight t.deg i) (numer B fun i => X ^ weight t.deg i) B.length)

/-- A number that is larger than both. -/
def above (a : ℕ × ℕ) : ℕ := a.1 + a.2 + 1

/-- The test: all Bernstein coefficients of `t` on the box `B` are nonpositive. -/
def Term.check (D : ℕ) (B : List (ℕ × ℕ)) (t : Term) : Bool :=
  t.checkBase D B (above (t.pair (den D fun _ => 1) (numer B fun _ => 1) B.length))

theorem Term.pair_le {D : ℕ} {B : List (ℕ × ℕ)} {t : Term} (h : t.check D B = true) {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) :
    (t.pair (den D y) (numer B y) B.length).1 ≤ (t.pair (den D y) (numer B y) B.length).2 := by
  let Y : ℕ → MvPolynomial (Fin B.length) ℕ := fun i => if h : i < B.length then MvPolynomial.X ⟨i, h⟩ else 0
  have hY : ∀ i (h : i < B.length), Y i = MvPolynomial.X ⟨i, h⟩ := fun i h => dite_eq_left h
  have M : ∀ {A : Type} [CommSemiring A] (φ : MvPolynomial (Fin B.length) ℕ →+* A) (v : ℕ → A), (∀ i (h : i < B.length), φ (MvPolynomial.X ⟨i, h⟩) = v i) →
      t.pair (den D v) (numer B v) B.length = (φ (t.pair (den D Y) (numer B Y) B.length).1, φ (t.pair (den D Y) (numer B Y) B.length).2) := fun φ v hv => by
    rw [← Term.pair_map]
    refine Term.pair_congr (fun i hi => ?_) (fun i => ?_) t
    · simp [den, hY i hi, hv i hi]
    · rcases lt_or_ge i B.length with hi | hi
      · simp [numer, hY i hi, hv i hi]
      · simp only [numer, List.getD_eq_default _ _ hi]; simp
  have D1 : ∀ (j : Fin B.length) (i : ℕ), (Y i).degreeOf j ≤ if (j : ℕ) = i then 1 else 0 := fun j i => by
    classical
    by_cases hi : i < B.length
    · rw [hY i hi, MvPolynomial.degreeOf_X]
      simp only [Fin.ext_iff]; exact le_rfl
    · simp [Y, hi]
  have cst : ∀ (j : Fin B.length) (k : ℕ), (k : MvPolynomial (Fin B.length) ℕ).degreeOf j = 0 := fun j k => by
    rw [show (k : MvPolynomial (Fin B.length) ℕ) = MvPolynomial.C k by simp, MvPolynomial.degreeOf_C]
  have aff : ∀ (j : Fin B.length) (a b i : ℕ), ((a : MvPolynomial (Fin B.length) ℕ) + b * Y i).degreeOf j ≤ if (j : ℕ) = i then 1 else 0 := fun j a b i =>
    (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ((cst j a).le.trans (Nat.zero_le _)) ((MvPolynomial.degreeOf_mul_le j _ _).trans (by rw [cst, zero_add]; exact D1 j i)))
  have G := fun j => Term.degreeOf_pair (U := den D Y) (L := numer B Y) (j := j)
    (fun i => by have := aff j D D i; rwa [show (D : MvPolynomial (Fin B.length) ℕ) + D * Y i = den D Y i by rw [den]; ring] at this) (fun i => aff j _ _ i) B.length t
  have S : ∀ X : ℕ, t.pair (den D fun i => X ^ weight t.deg i) (numer B fun i => X ^ weight t.deg i) B.length =
      ((single B.length t.deg (t.pair (den D Y) (numer B Y) B.length).1).eval X, (single B.length t.deg (t.pair (den D Y) (numer B Y) B.length).2).eval X) := fun X =>
    M ((Polynomial.evalRingHom X).comp (single B.length t.deg)) _ fun i hi => by simp [single]
  have S1 := S 1
  simp only [one_pow] at S1
  rw [Term.check, S1, Term.checkBase, S] at h
  have C := digitsLe_coeff _ _ _ (fun i => (coeff_le_sum _ i).trans_lt (by rw [above]; omega)) (fun i => (coeff_le_sum _ i).trans_lt (by rw [above]; omega)) h
  rw [M (MvPolynomial.aeval fun i : Fin B.length => y i : MvPolynomial (Fin B.length) ℕ →ₐ[ℕ] ℝ).toRingHom y fun i hi => by simp]
  exact eval_le (coeff_le (fun j => (G j).1) (fun j => (G j).2) C) fun i => hy i

/-- **The test for the sign.** -/
theorem Term.nonpos_of_check {D : ℕ} (hD : 0 < D) {B : List (ℕ × ℕ)} {t : Term} (h : t.check D B = true) {z σ : ℕ → ℝ} (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1)
    (hz : ∀ i, D * z i = (B.getD i (0, 0)).1 + ((B.getD i (0, 0)).2 - (B.getD i (0, 0)).1) * σ i) : t.val z ≤ 0 := by
  have D0 : (0 : ℝ) < D := Nat.cast_pos.2 hD
  let Z : ℝ → ℕ → ℝ := fun τ i => ((B.getD i (0, 0)).1 + ((B.getD i (0, 0)).2 - (B.getD i (0, 0)).1) * (τ * σ i)) / D
  have c : Continuous fun τ => t.val (Z τ) := t.continuous_val.comp (continuous_pi fun i => by fun_prop)
  have e : Z 1 = z := funext fun i => by simp only [Z, one_mul]; rw [← hz, mul_div_cancel_left₀ _ D0.ne']
  rw [← e]
  refine le_of_tendsto (c.continuousWithinAt (s := Set.Iio 1) (x := 1)) (Filter.mem_of_superset (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) fun τ hτ => ?_)
  have u : ∀ i, 0 ≤ τ * σ i ∧ 0 < 1 - τ * σ i := fun i => ⟨mul_nonneg hτ.1.le (hσ i).1, by nlinarith [hτ.1, hτ.2, (hσ i).1, (hσ i).2]⟩
  let y : ℕ → ℝ := fun i => τ * σ i / (1 - τ * σ i)
  have hy : ∀ i, 0 ≤ y i := fun i => div_nonneg (u i).1 (u i).2.le
  have k := t.pair_sub (U := den D y) (L := numer B y) (z := Z τ) (n := B.length) (fun i _ => by
      have := (u i).2.ne'
      simp only [den, numer, Z, y]; field_simp; ring) (fun i hi => by simp only [Z, numer, List.getD_eq_default _ _ hi]; simp)
  have p : 0 < pad (den D y) t.deg B.length := by
    generalize B.length = n
    induction n with
    | zero => exact one_pos
    | succ n h => exact mul_pos h (pow_pos (mul_pos D0 (add_pos_of_pos_of_nonneg one_pos (hy n))) _)
  exact nonpos_of_mul_nonpos_right (k.symm.trans_le (sub_nonpos.2 (Term.pair_le h hy))) p

/-! ## Rows -/

/-- The coefficients of the three weights. -/
abbrev Row := Fin 3 → Term

/-- The value of a row at the point `z` with the weights `W`. -/
def Row.val (r : Row) (z : ℕ → ℝ) (W : Fin 3 → ℝ) : ℝ := W 0 * (r 0).val z + W 1 * (r 1).val z + W 2 * (r 2).val z

/-- The multipliers of some rows. For each of them, the index of the row, a constant, and for each variable the multiples of the distances to the lower end and to the upper end of the box. -/
abbrev Multipliers := List (ℕ × ℕ × List (ℕ × ℕ))

/-- The sum `c * t + r`. -/
def plus (c : ℕ) (t r : Term) : Term := if c = 0 then r else .num c * t + r

theorem val_plus (c : ℕ) (t r : Term) (z : ℕ → ℝ) : (plus c t r).val z = c * t.val z + r.val z := by
  rw [plus]; split_ifs with h <;> simp [h]

/-- One multiplier. The variables of the box `B` are counted from `j`. -/
def multiplier (D k : ℕ) : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) → Term
  | b :: B, j, a :: L => plus a.1 (.num D * .var j - .num b.1) (plus a.2 (.num b.2 - .num D * .var j) (multiplier D k B (j + 1) L))
  | _, _, _ => .num k

/-- The coefficient of the weight `l` in the sum of the rows with the multipliers. -/
def total (D : ℕ) (B : List (ℕ × ℕ)) (rows : List Row) (l : Fin 3) : Multipliers → Term
  | [] => .num 0
  | (i, k, L) :: M =>
    match (rows.getD i fun _ => .num 0) l with
    | .num 0 => total D B rows l M
    | r => r * multiplier D k B 0 L + total D B rows l M

/-- The test on one box. -/
def checkBox (D : ℕ) (B : List (ℕ × ℕ)) (rows : List Row) (T : Row) (K : ℕ) (M : Multipliers) (l : Fin 3) : Bool := (Term.num K * total D B rows l M + T l).check D B

/-- The point `z` is in the box `B`, whose ends are divided by `D`. -/
def InBox (D : ℕ) : List (ℕ × ℕ) → List ℝ → Prop
  | [], [] => True
  | b :: B, z :: Z => (b.1 ≤ D * z ∧ D * z ≤ b.2) ∧ InBox D B Z
  | _, _ => False

theorem InBox.coordinates {D : ℕ} : ∀ {B : List (ℕ × ℕ)} {z : List ℝ}, InBox D B z →
    ∃ σ : ℕ → ℝ, (∀ i, 0 ≤ σ i ∧ σ i ≤ 1) ∧ ∀ i, D * z.getD i 0 = (B.getD i (0, 0)).1 + ((B.getD i (0, 0)).2 - (B.getD i (0, 0)).1) * σ i
  | [], [], _ => ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => by simp⟩
  | b :: B, z :: Z, ⟨⟨h1, h2⟩, h⟩ => by
    obtain ⟨σ, s1, s2⟩ := InBox.coordinates h
    obtain ⟨τ, t0, t1, t2⟩ : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1 ∧ D * z = b.1 + (b.2 - b.1) * τ := by
      rcases (h1.trans h2).eq_or_lt with e | e
      · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
      · have e' := sub_pos.2 e
        exact ⟨(D * z - b.1) / (b.2 - b.1), div_nonneg (by linarith) e'.le, (div_le_one e').2 (by linarith), by rw [mul_div_cancel₀ _ e'.ne']; ring⟩
    refine ⟨fun i => i.casesOn τ σ, fun i => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact ⟨t0, t1⟩
      | succ i => exact s1 i
    · cases i with
      | zero => simpa using t2
      | succ i => simpa using s2 i
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem multiplier_nonneg {D k : ℕ} {z : ℕ → ℝ} : ∀ {B : List (ℕ × ℕ)} {Z : List ℝ} (j : ℕ) (L : List (ℕ × ℕ)), InBox D B Z → (∀ i, i < Z.length → z (j + i) = Z.getD i 0) → 0 ≤ (multiplier D k B j L).val z
  | [], _, _, _, _, _ => Nat.cast_nonneg k
  | _ :: _, _, _, [], _, _ => Nat.cast_nonneg k
  | b :: B, x :: Z, j, a :: L, ⟨⟨h1, h2⟩, h⟩, e => by
    have e0 : z j = x := by simpa using e 0 (by simp)
    have r := multiplier_nonneg (k := k) (z := z) (j + 1) L h fun i hi => by
      have := e (i + 1) (by simpa using hi)
      rw [add_right_comm, add_assoc]; simpa using this
    simp only [multiplier, val_plus, Term.val_sub, Term.val_mul, Term.val_num, Term.val_var, e0]
    have a1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a.1) (sub_nonneg.2 h1)
    have a2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) a.2) (sub_nonneg.2 h2)
    linarith
  | _ :: _, [], _, _ :: _, h, _ => h.elim

variable {D : ℕ} {rows : List Row} {T : Row} {z : List ℝ} {W : Fin 3 → ℝ}

theorem val_total (B : List (ℕ × ℕ)) (l : Fin 3) (i k : ℕ) (L : List (ℕ × ℕ)) (M : Multipliers) (z : ℕ → ℝ) :
    (total D B rows l ((i, k, L) :: M)).val z = ((rows.getD i fun _ => .num 0) l).val z * (multiplier D k B 0 L).val z + (total D B rows l M).val z := by
  rw [total]
  split
  · next h => rw [h]; simp
  · simp

/-- The sum of the rows is nonnegative. -/
theorem sum_nonneg {B : List (ℕ × ℕ)} (hz : InBox D B z) (hr : ∀ r ∈ rows, 0 ≤ r.val (fun i => z.getD i 0) W) (M : Multipliers) :
    0 ≤ W 0 * (total D B rows 0 M).val (fun i => z.getD i 0) + W 1 * (total D B rows 1 M).val (fun i => z.getD i 0) + W 2 * (total D B rows 2 M).val (fun i => z.getD i 0) := by
  induction M with
  | nil => simp [total]
  | cons m M ih =>
    obtain ⟨i, k, L⟩ := m
    have r : 0 ≤ (rows.getD i fun _ => .num 0).val (fun i => z.getD i 0) W := by
      rcases lt_or_ge i rows.length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact hr _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]; simp [Row.val]
    have := mul_nonneg r (multiplier_nonneg (k := k) (z := fun i => z.getD i 0) 0 L hz fun i _ => by rw [zero_add])
    rw [Row.val] at this
    simp only [val_total]
    linarith

theorem sound_box (hD : 0 < D) (hW : ∀ l, 0 ≤ W l) {B : List (ℕ × ℕ)} {K : ℕ} {M : Multipliers} (hc : ∀ l, checkBox D B rows T K M l = true) (hz : InBox D B z)
    (hr : ∀ r ∈ rows, 0 ≤ r.val (fun i => z.getD i 0) W) : T.val (fun i => z.getD i 0) W ≤ 0 := by
  obtain ⟨σ, s1, s2⟩ := hz.coordinates
  have key := fun l => Term.nonpos_of_check hD (hc l) s1 s2
  simp only [Term.val_add, Term.val_mul, Term.val_num] at key
  have S := mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sum_nonneg (W := W) hz hr M)
  rw [Row.val]
  linarith [mul_nonpos_of_nonneg_of_nonpos (hW 0) (key 0), mul_nonpos_of_nonneg_of_nonpos (hW 1) (key 1), mul_nonpos_of_nonneg_of_nonpos (hW 2) (key 2)]

/-! ## Divided boxes -/

/-- A division of a box, with the multipliers for each part. `cut i m u v` divides the box at `z i = m / D`. -/
inductive Cover where
  | leaf (M : Multipliers)
  | cut (i m : ℕ) (u v : Cover)

/-- The test for all parts. The number `K` is a factor for the sum of the rows. -/
def Cover.check (D K : ℕ) (rows : List Row) (T : Row) : Cover → List (ℕ × ℕ) → Bool
  | leaf M, B => checkBox D B rows T K M 0 && checkBox D B rows T K M 1 && checkBox D B rows T K M 2
  | cut i m u v, B => u.check D K rows T (B.set i ((B.getD i (0, 0)).1, m)) && v.check D K rows T (B.set i (m, (B.getD i (0, 0)).2))

theorem InBox.cut {m : ℕ} : ∀ {B : List (ℕ × ℕ)} {z : List ℝ} (i : ℕ), InBox D B z → InBox D (B.set i ((B.getD i (0, 0)).1, m)) z ∨ InBox D (B.set i (m, (B.getD i (0, 0)).2)) z
  | [], [], _, _ => .inl trivial
  | b :: B, z :: Z, 0, ⟨h, k⟩ => (le_total (D * z) m).imp (fun e => ⟨⟨h.1, e⟩, k⟩) fun e => ⟨⟨e, h.2⟩, k⟩
  | b :: B, z :: Z, i + 1, ⟨h, k⟩ => (InBox.cut i k).imp (fun e => ⟨h, by simpa using e⟩) fun e => ⟨h, by simpa using e⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- **The certificate.** If the test succeeds, the point is in the box, and all rows are nonnegative, then the target is not positive. -/
theorem Cover.sound (hD : 0 < D) (hW : ∀ l, 0 ≤ W l) {K : ℕ} (C : Cover) {B : List (ℕ × ℕ)} (hc : C.check D K rows T B = true) (hz : InBox D B z) (hr : ∀ r ∈ rows, 0 ≤ r.val (fun i => z.getD i 0) W) :
    T.val (fun i => z.getD i 0) W ≤ 0 := by
  induction C generalizing B with
  | leaf M =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    exact sound_box hD hW (fun l => by fin_cases l; exacts [hc.1.1, hc.1.2, hc.2]) hz hr
  | cut i m u v hu hv =>
    simp only [Cover.check, Bool.and_eq_true] at hc
    exact (hz.cut (m := m) i).elim (hu hc.1) (hv hc.2)

end MinimalityExtra.BoxCertificate
