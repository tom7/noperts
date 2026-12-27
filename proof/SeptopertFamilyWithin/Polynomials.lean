module

public import MathlibSubset
public import Mathlib.Algebra.MvPolynomial.Eval
public import SeptopertFamilyWithin.Digits

/-!
# Polynomials as numbers
The polynomials have the variables `pᵢ = (1 + tᵢ) / 2` and `mᵢ = (1 - tᵢ) / 2`, for `i < 3`. The number of a polynomial (`num`) is its value at `mᵢ = 1`,
`p₀ = 2 ^ 176`, `p₁ = p₀ ^ 4` and `p₂ = p₁ ^ 4`. If the polynomial has the degree `n ≤ 3` in each pair `pᵢ`, `mᵢ`, its coefficients are the digits of this
number. So if no digit is negative, the polynomial is nonnegative for `|tᵢ| ≤ 1` (`value_nonneg`).

`packed f L` is one number for several polynomials, and `packed_nonneg` is the test of all of them at once.
-/

@[expose] public section

namespace NearSept.Within
open MvPolynomial

/-- Polynomials in `pᵢ = (i, true)` and `mᵢ = (i, false)`. -/
abbrev Poly := MvPolynomial (Fin 3 × Bool) ℤ

/-- The number of a polynomial. -/
noncomputable def num : Poly →+* ℤ := eval fun v => if v.2 then (2 ^ 176) ^ 4 ^ (v.1 : ℕ) else 1

/-- The value of a polynomial at the parameters `t`. -/
noncomputable def value (t : Fin 3 → ℝ) : Poly →+* ℝ := eval₂Hom (Int.castRingHom ℝ) fun v => if v.2 then (1 + t v.1) / 2 else (1 - t v.1) / 2

/-! ## Degrees and sizes -/

/-- `P` has the degree `n` in each pair of variables, and the sum of the absolute values of its coefficients is at most `b`. -/
structure Bounded (n : ℕ) (b : ℤ) (P : Poly) : Prop where
  deg : ∀ e ∈ P.support, ∀ i, e (i, true) + e (i, false) = n
  le : ∑ e ∈ P.support, |P.coeff e| ≤ b

theorem sum_coeff {P : Poly} {S : Finset (Fin 3 × Bool →₀ ℕ)} (h : P.support ⊆ S) : ∑ e ∈ P.support, |P.coeff e| = ∑ e ∈ S, |P.coeff e| :=
  Finset.sum_subset h fun e _ he => by rw [notMem_support_iff.mp he, abs_zero]

variable {n n' : ℕ} {b b' : ℤ} {P Q : Poly}

theorem Bounded.nonneg (h : Bounded n b P) : 0 ≤ b := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h.le

theorem Bounded.mono (h : Bounded n b P) (hb : b ≤ b') : Bounded n b' P := ⟨h.deg, h.le.trans hb⟩

theorem Bounded.zero (hb : 0 ≤ b) : Bounded n b 0 := ⟨by simp, by simpa⟩

theorem Bounded.add (h : Bounded n b P) (h' : Bounded n b' Q) : Bounded n (b + b') (P + Q) := by
  classical
  refine ⟨fun e he => (Finset.mem_union.mp (support_add he)).elim (h.deg e) (h'.deg e), ?_⟩
  rw [sum_coeff support_add]
  calc _ ≤ ∑ e ∈ P.support ∪ Q.support, (|P.coeff e| + |Q.coeff e|) :=
    Finset.sum_le_sum fun e _ => by rw [show (P + Q).coeff e = P.coeff e + Q.coeff e by simp]; exact abs_add_le _ _
    _ = _ := by rw [Finset.sum_add_distrib, ← sum_coeff Finset.subset_union_left, ← sum_coeff Finset.subset_union_right]
    _ ≤ _ := add_le_add h.le h'.le

theorem Bounded.neg (h : Bounded n b P) : Bounded n b (-P) := by
  refine ⟨fun e he => h.deg e (by rwa [support_neg] at he), ?_⟩
  simpa only [support_neg, AddMonoidAlgebra.coeff_neg, neg_apply, abs_neg] using h.le

theorem Bounded.sub (h : Bounded n b P) (h' : Bounded n b' Q) : Bounded n (b + b') (P - Q) := sub_eq_add_neg P Q ▸ h.add h'.neg

theorem Bounded.sum {ι : Type*} {s : Finset ι} {f : ι → Poly} {c : ι → ℤ} (h : ∀ i ∈ s, Bounded n (c i) (f i)) : Bounded n (∑ i ∈ s, c i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .zero le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded.monomial {e : Fin 3 × Bool →₀ ℕ} {c : ℤ} (h : ∀ i, e (i, true) + e (i, false) = n) : Bounded n |c| (monomial e c) := by
  classical
  refine ⟨fun e' he => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (support_monomial_subset he)]; exact h
  · rw [sum_coeff support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem Bounded.mul (h : Bounded n b P) (h' : Bounded n' b' Q) : Bounded (n + n') (b * b') (P * Q) := by
  have e : P * Q = ∑ e ∈ P.support, ∑ e' ∈ Q.support, MvPolynomial.monomial (e + e') (P.coeff e * Q.coeff e') := by
    conv_lhs => rw [as_sum P, as_sum Q, Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [e]
  refine (Bounded.sum (c := fun e => ∑ e' ∈ Q.support, |P.coeff e| * |Q.coeff e'|) fun e he => .sum fun e' he' => ?_).mono ?_
  · rw [← abs_mul]
    refine .monomial fun i => ?_
    have := h.deg e he i; have := h'.deg e' he' i
    simp only [add_apply]; omega
  · rw [← Finset.sum_mul_sum]
    exact mul_le_mul h.le h'.le (Finset.sum_nonneg fun _ _ => abs_nonneg _) h.nonneg

theorem Bounded.const (c : ℤ) : Bounded 0 |c| (C c) := .monomial fun _ => rfl

theorem Bounded.smul (h : Bounded n b P) (c : ℤ) : Bounded n (|c| * b) (C c * P) := by simpa using (Bounded.const c).mul h

/-! ## Digits -/

/-- The place of the digit for a monomial. -/
def place (e : Fin 3 × Bool →₀ ℕ) : ℕ := e (0, true) + 4 * e (1, true) + 16 * e (2, true)

/-- The digit at the place `m`. -/
noncomputable def digit (P : Poly) (m : ℕ) : ℤ := ∑ e ∈ P.support with place e = m, P.coeff e

theorem abs_digit_le (h : Bounded n b P) (m : ℕ) : |digit P m| ≤ b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _).trans h.le)

theorem place_lt (h : Bounded n b P) (hn : n ≤ 3) {e : Fin 3 × Bool →₀ ℕ} (he : e ∈ P.support) : place e < 64 := by
  have := h.deg e he 0; have := h.deg e he 1; have := h.deg e he 2
  unfold place; omega

/-- A sum over the monomials, ordered by their places. -/
theorem sum_places (h : Bounded n b P) (hn : n ≤ 3) {R : Type*} [CommRing R] (f : ℕ → R) :
    ∑ e ∈ P.support, (P.coeff e : R) * f (place e) = ∑ m ∈ Finset.range 64, (digit P m : R) * f m := by
  rw [← Finset.sum_fiberwise_of_maps_to fun e he => Finset.mem_range.mpr (place_lt h hn he)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [digit, Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]

theorem digitNum_range (f : ℕ → ℤ) : ∀ k, digitNum 176 f (List.range k) = ∑ m ∈ Finset.range k, f m * (2 ^ 176) ^ m
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, digitNum_append, digitNum_range f k, Finset.sum_range_succ, List.length_range, pow_mul]
    simp only [digitNum]; ring

theorem num_eq (h : Bounded n b P) (hn : n ≤ 3) : num P = digitNum 176 (digit P) (List.range 64) := by
  have := sum_places h hn fun m => ((2 : ℤ) ^ 176) ^ m
  simp only [Int.cast_id] at this
  rw [digitNum_range, ← this, num, eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_prod_type, Fin.prod_univ_three]
  simp only [Fintype.prod_bool, ite_true, Bool.false_eq_true, ite_false, one_pow, mul_one, place]
  generalize (2 : ℤ) ^ 176 = B
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  norm_num

/-- If all digits are nonnegative, the polynomial is nonnegative for `|tᵢ| ≤ 1`. -/
theorem value_nonneg (h : Bounded n b P) (hn : n ≤ 3) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) (h0 : ∀ m < 64, 0 ≤ digit P m) : 0 ≤ value t P := by
  have hp : ∀ i, 0 ≤ (1 + t i) / 2 := fun i => by have := (abs_le.mp (ht i)).1; linarith
  have hm : ∀ i, 0 ≤ (1 - t i) / 2 := fun i => by have := (abs_le.mp (ht i)).2; linarith
  let g (i : Fin 3) (k : ℕ) : ℝ := ((1 + t i) / 2) ^ k * ((1 - t i) / 2) ^ (n - k)
  have e : value t P = ∑ e ∈ P.support, (P.coeff e : ℝ) * (g 0 (place e % 4) * g 1 (place e / 4 % 4) * g 2 (place e / 16)) := by
    rw [value, coe_eval₂Hom, eval₂_eq']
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

/-! ## Several polynomials in one number -/

section
variable {α : Type} {f g : α → Poly}

/-- The number with the polynomials `f a`, for `a` in the list, in the base `2 ^ 11264`. The last one is the lowest. -/
noncomputable def packed (f : α → Poly) : List α → ℤ
  | [] => 0
  | a :: L => packed f L + 2 ^ (11264 * L.length) * num (f a)

theorem packed_add : ∀ L : List α, packed (fun a => f a + g a) L = packed f L + packed g L
  | [] => rfl
  | a :: L => by rw [packed, packed, packed, packed_add L, map_add]; ring

theorem packed_mul (P : Poly) : ∀ L : List α, packed (fun a => P * f a) L = num P * packed f L
  | [] => (mul_zero _).symm
  | a :: L => by rw [packed, packed, packed_mul P L, map_mul]; ring

/-- The digits of such a number: a polynomial and a place, from the lowest to the highest. -/
def digitPlaces : List α → List (α × ℕ)
  | [] => []
  | a :: L => digitPlaces L ++ (List.range 64).map (a, ·)

theorem digitPlaces_length : ∀ L : List α, (digitPlaces L).length = 64 * L.length
  | [] => rfl
  | a :: L => by rw [digitPlaces, List.length_append, digitPlaces_length L, List.length_map, List.length_range, List.length_cons]; ring

theorem mem_digitPlaces {a : α} {m : ℕ} (hm : m < 64) : ∀ {L : List α}, a ∈ L → (a, m) ∈ digitPlaces L
  | b :: L, h => by
    rw [digitPlaces, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (List.mem_map_of_mem (List.mem_range.mpr hm))
    · exact .inl (mem_digitPlaces hm h)

theorem of_mem_digitPlaces {x : α × ℕ} : ∀ {L : List α}, x ∈ digitPlaces L → x.1 ∈ L
  | b :: L, h => by
    rw [digitPlaces, List.mem_append] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (of_mem_digitPlaces h)
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons_self

theorem packed_eq {n : ℕ} {b : ℤ} (hn : n ≤ 3) : ∀ {L : List α}, (∀ a ∈ L, Bounded n b (f a)) → packed f L = digitNum 176 (fun x => digit (f x.1) x.2)
    (digitPlaces L)
  | [], _ => rfl
  | a :: L, h => by
    rw [packed, digitPlaces, digitNum_append, digitNum_map, digitPlaces_length, packed_eq hn fun b hb => h b (List.mem_cons_of_mem _ hb),
      num_eq (h a List.mem_cons_self) hn,
      show 176 * (64 * L.length) = 11264 * L.length by ring]

theorem digitNum_ones {β : Type} (b : ℕ) : ∀ L : List β, (2 ^ b - 1) * digitNum b (fun _ => 1) L = 2 ^ (b * L.length) - 1
  | [] => rfl
  | a :: L => by
    have ih := digitNum_ones b L
    have h1 := Nat.one_le_two_pow (n := b)
    have h2 := Nat.one_le_two_pow (n := b * L.length)
    rw [List.length_cons, Nat.mul_succ, pow_add, digitNum]
    have h3 : 1 ≤ 2 ^ (b * L.length) * 2 ^ b := Nat.mul_pos h2 h1
    zify [h1, h2, h3] at ih ⊢
    linear_combination (2 : ℤ) ^ b * ih

theorem signBits_eq (L : List α) : signBits L.length = 2 ^ 175 * digitNum 176 (fun _ => 1) (digitPlaces L) := by
  have h := digitNum_ones 176 (digitPlaces L)
  rw [digitPlaces_length, show 176 * (64 * L.length) = 11264 * L.length by ring] at h
  change (2 ^ (11264 * L.length) - 1) / (2 ^ 176 - 1) * 2 ^ 175 = _
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num), mul_comm]

/-- **The test of the digits.** If all polynomials are bounded and the number has none of the digits `signBits`, then all polynomials are nonnegative. -/
theorem packed_nonneg {n : ℕ} {b : ℤ} (hn : n ≤ 3) (hb : b < 2 ^ 175) {L : List α} (h : ∀ a ∈ L, Bounded n b (f a)) {V : ℕ} (hV : (V : ℤ) = packed f L)
    (h0 : V &&& signBits L.length = 0) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : ∀ a ∈ L, 0 ≤ value t (f a) := fun a ha =>
  value_nonneg (h a ha) hn ht fun _ hm => digits_nonneg_of_signBits (f := fun x : α × ℕ => digit (f x.1) x.2)
    (fun x hx => (abs_digit_le (h x.1 (of_mem_digitPlaces hx)) x.2).trans_lt hb) (hV.trans (packed_eq hn h)) (signBits_eq L ▸ h0) _ (mem_digitPlaces hm ha)

/-- The test for one polynomial. -/
theorem num_nonneg {n : ℕ} {b : ℤ} (hn : n ≤ 3) (hb : b < 2 ^ 175) {P : Poly} (h : Bounded n b P) {V : ℕ} (hV : (V : ℤ) = num P)
    (h0 : V &&& signBits 1 = 0) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : 0 ≤ value t P :=
  packed_nonneg (f := fun _ : Unit => P) (L := [()]) hn hb (fun _ _ => h) (hV.trans (by simp [packed])) h0 ht () (List.mem_singleton_self _)
end

end NearSept.Within
