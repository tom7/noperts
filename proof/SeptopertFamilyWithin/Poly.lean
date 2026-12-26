module

public import MathlibSubset
public import Mathlib.Algebra.MvPolynomial.Eval
public import SeptopertFamilyWithin.Digits

/-!
# Polynomials as numbers

The checker computes with polynomials in `pᵢ = (1 + tᵢ) / 2` and `mᵢ = (1 - tᵢ) / 2`, for `i < 3`.  Its numbers are the values at `mᵢ = 1`, `p₀ = 2 ^ 176`,
`p₁ = p₀ ^ 4` and `p₂ = p₁ ^ 4` (`num`).  If the polynomial has the degree `n ≤ 3` in each pair `pᵢ`, `mᵢ`, its coefficients are the digits of this number.  So
if no digit is negative, the polynomial is nonnegative on the cube (`val_nonneg`).
-/

@[expose] public section

namespace NearSept.Within
open MvPolynomial

/-- Polynomials in `pᵢ = (i, true)` and `mᵢ = (i, false)`. -/
abbrev Pol := MvPolynomial (Fin 3 × Bool) ℤ

/-- The number of a polynomial. -/
noncomputable def num : Pol →+* ℤ := eval fun v => if v.2 then (2 ^ 176) ^ 4 ^ (v.1 : ℕ) else 1

/-- The value of a polynomial at the point `t` of the cube. -/
noncomputable def val (t : Fin 3 → ℝ) : Pol →+* ℝ := eval₂Hom (Int.castRingHom ℝ) fun v => if v.2 then (1 + t v.1) / 2 else (1 - t v.1) / 2

/-! ## Degrees and sizes -/

/-- `P` has the degree `n` in each pair of variables, and the sum of the absolute values of its coefficients is at most `b`. -/
structure Bd (n : ℕ) (b : ℤ) (P : Pol) : Prop where
  deg : ∀ e ∈ P.support, ∀ i, e (i, true) + e (i, false) = n
  le : ∑ e ∈ P.support, |P.coeff e| ≤ b

theorem sum_coeff {P : Pol} {S : Finset (Fin 3 × Bool →₀ ℕ)} (h : P.support ⊆ S) : ∑ e ∈ P.support, |P.coeff e| = ∑ e ∈ S, |P.coeff e| :=
  Finset.sum_subset h fun e _ he => by rw [notMem_support_iff.mp he, abs_zero]

variable {n n' : ℕ} {b b' : ℤ} {P Q : Pol}

theorem Bd.nonneg (h : Bd n b P) : 0 ≤ b := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h.le

theorem Bd.mono (h : Bd n b P) (hb : b ≤ b') : Bd n b' P := ⟨h.deg, h.le.trans hb⟩

theorem Bd.zero (hb : 0 ≤ b) : Bd n b 0 := ⟨by simp, by simpa⟩

theorem Bd.add (h : Bd n b P) (h' : Bd n b' Q) : Bd n (b + b') (P + Q) := by
  classical
  refine ⟨fun e he => (Finset.mem_union.mp (support_add he)).elim (h.deg e) (h'.deg e), ?_⟩
  rw [sum_coeff support_add]
  calc _ ≤ ∑ e ∈ P.support ∪ Q.support, (|P.coeff e| + |Q.coeff e|) := Finset.sum_le_sum fun e _ => by rw [show (P + Q).coeff e = P.coeff e + Q.coeff e by simp]; exact abs_add_le _ _
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_coeff Finset.subset_union_left, ← sum_coeff Finset.subset_union_right]
    _ ≤ _ := add_le_add h.le h'.le

theorem Bd.neg (h : Bd n b P) : Bd n b (-P) := by
  refine ⟨fun e he => h.deg e (by rwa [support_neg] at he), ?_⟩
  simpa only [support_neg, coeff_neg, abs_neg] using h.le

theorem Bd.sub (h : Bd n b P) (h' : Bd n b' Q) : Bd n (b + b') (P - Q) := sub_eq_add_neg P Q ▸ h.add h'.neg

theorem Bd.sum {ι : Type*} {s : Finset ι} {f : ι → Pol} {c : ι → ℤ} (h : ∀ i ∈ s, Bd n (c i) (f i)) : Bd n (∑ i ∈ s, c i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bd.monomial {e : Fin 3 × Bool →₀ ℕ} {c : ℤ} (h : ∀ i, e (i, true) + e (i, false) = n) : Bd n |c| (monomial e c) := by
  classical
  refine ⟨fun e' he => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (support_monomial_subset he)]; exact h
  · rw [sum_coeff support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem Bd.mul (h : Bd n b P) (h' : Bd n' b' Q) : Bd (n + n') (b * b') (P * Q) := by
  have e : P * Q = ∑ e ∈ P.support, ∑ e' ∈ Q.support, MvPolynomial.monomial (e + e') (P.coeff e * Q.coeff e') := by
    conv_lhs => rw [as_sum P, as_sum Q, Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [e]
  refine (Bd.sum (c := fun e => ∑ e' ∈ Q.support, |P.coeff e| * |Q.coeff e'|) fun e he => .sum fun e' he' => ?_).mono ?_
  · rw [← abs_mul]
    refine .monomial fun i => ?_
    have := h.deg e he i; have := h'.deg e' he' i
    simp only [Finsupp.add_apply]; omega
  · rw [← Finset.sum_mul_sum]
    exact mul_le_mul h.le h'.le (Finset.sum_nonneg fun _ _ => abs_nonneg _) h.nonneg

theorem Bd.const (c : ℤ) : Bd 0 |c| (C c) := .monomial fun _ => rfl

theorem Bd.smul (h : Bd n b P) (c : ℤ) : Bd n (|c| * b) (C c * P) := by simpa using (Bd.const c).mul h

/-! ## Digits -/

/-- The place of a monomial. -/
def place (e : Fin 3 × Bool →₀ ℕ) : ℕ := e (0, true) + 4 * e (1, true) + 16 * e (2, true)

/-- The digit at the place `m`. -/
noncomputable def digit (P : Pol) (m : ℕ) : ℤ := ∑ e ∈ P.support with place e = m, P.coeff e

theorem abs_digit_le (h : Bd n b P) (m : ℕ) : |digit P m| ≤ b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans h.le)

theorem place_lt (h : Bd n b P) (hn : n ≤ 3) {e : Fin 3 × Bool →₀ ℕ} (he : e ∈ P.support) : place e < 64 := by
  have := h.deg e he 0; have := h.deg e he 1; have := h.deg e he 2
  unfold place; omega

/-- A sum over the monomials, ordered by their places. -/
theorem sum_places (h : Bd n b P) (hn : n ≤ 3) {R : Type*} [CommRing R] (f : ℕ → R) :
    ∑ e ∈ P.support, (P.coeff e : R) * f (place e) = ∑ m ∈ Finset.range 64, (digit P m : R) * f m := by
  rw [← Finset.sum_fiberwise_of_maps_to fun e he => Finset.mem_range.mpr (place_lt h hn he)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [digit, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]

theorem pz_range (f : ℕ → ℤ) : ∀ k, pz f (List.range k) = ∑ m ∈ Finset.range k, f m * (2 ^ 176) ^ m
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, pz_append, pz_range f k, Finset.sum_range_succ, List.length_range, pow_mul]
    simp only [pz]; ring

theorem num_eq (h : Bd n b P) (hn : n ≤ 3) : num P = pz (digit P) (List.range 64) := by
  have := sum_places h hn fun m => ((2 : ℤ) ^ 176) ^ m
  simp only [Int.cast_id] at this
  rw [pz_range, ← this, num, eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, one_pow, mul_one, place]
  generalize (2 : ℤ) ^ 176 = B
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  norm_num

/-- If all digits are nonnegative, the polynomial is nonnegative on the cube. -/
theorem val_nonneg (h : Bd n b P) (hn : n ≤ 3) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (h0 : ∀ m < 64, 0 ≤ digit P m) : 0 ≤ val t P := by
  have hp : ∀ i, 0 ≤ (1 + t i) / 2 := fun i => by have := (abs_le.mp (ht i)).1; linarith
  have hm : ∀ i, 0 ≤ (1 - t i) / 2 := fun i => by have := (abs_le.mp (ht i)).2; linarith
  let g (i : Fin 3) (k : ℕ) : ℝ := ((1 + t i) / 2) ^ k * ((1 - t i) / 2) ^ (n - k)
  have e : val t P = ∑ e ∈ P.support, (P.coeff e : ℝ) * (g 0 (place e % 4) * g 1 (place e / 4 % 4) * g 2 (place e / 16)) := by
    rw [val, coe_eval₂Hom, eval₂_eq']
    refine Finset.sum_congr rfl fun e he => ?_
    have h0 := h.deg e he 0; have h1 := h.deg e he 1; have h2 := h.deg e he 2
    rw [show place e % 4 = e (0, true) by unfold place; omega, show place e / 4 % 4 = e (1, true) by unfold place; omega,
      show place e / 16 = e (2, true) by unfold place; omega, Fintype.prod_prod_type, Fin.prod_univ_three]
    simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, g, show n - e (0, true) = e (0, false) by omega,
      show n - e (1, true) = e (1, false) by omega, show n - e (2, true) = e (2, false) by omega]
    rfl
  rw [e, sum_places h hn fun m => g 0 (m % 4) * g 1 (m / 4 % 4) * g 2 (m / 16)]
  have hg : ∀ i k, 0 ≤ g i k := fun i k => mul_nonneg (pow_nonneg (hp i) _) (pow_nonneg (hm i) _)
  exact Finset.sum_nonneg fun m hm => mul_nonneg (by exact_mod_cast h0 m (Finset.mem_range.mp hm)) (mul_nonneg (mul_nonneg (hg _ _) (hg _ _)) (hg _ _))

end NearSept.Within
