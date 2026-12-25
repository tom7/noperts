module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic
public import CompactSeptopert.Lanes
public import CompactSeptopert.LocalCheck

@[expose] public section

/-!
# Polynomials with nonnegative coefficients, tested by one value

`coeff_nonneg_of_pos`: if the coefficients of a polynomial in five variables are less than `2 ^ (b - 1)`, and its value at suitable powers of `2` passes the test
`pos`, then no coefficient is negative.
-/

namespace CompactSeptopert.Local

open MvPolynomial CompactSeptopert.Kernel

set_option exponentiation.threshold 100000

abbrev P5 := MvPolynomial (Fin 5) ℤ

/-! ### The sum of the absolute values of the coefficients -/

noncomputable def nrm (p : P5) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem nrm_eq {p : P5} {S : Finset (Fin 5 →₀ ℕ)} (h : p.support ⊆ S) : nrm p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm]; rfl

theorem natAbs_coeff_le (p : P5) (m : Fin 5 →₀ ℕ) : (p.coeff m).natAbs ≤ nrm p := by
  by_cases h : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => (p.coeff m).natAbs) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h]; exact Nat.zero_le _

theorem nrm_zero : nrm 0 = 0 := by simp [nrm]

theorem nrm_add_le (p q : P5) : nrm (p + q) ≤ nrm p + nrm q := by
  classical
  rw [nrm_eq (support_add (p := p) (q := q)), nrm_eq (p := p) Finset.subset_union_left, nrm_eq (p := q) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [show (p + q).coeff m = p.coeff m + q.coeff m from rfl]; exact Int.natAbs_add_le _ _

theorem nrm_neg (p : P5) : nrm (-p) = nrm p := by
  unfold nrm; rw [support_neg]; exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem nrm_sum_le {ι : Type*} (S : Finset ι) (f : ι → P5) : nrm (∑ i ∈ S, f i) ≤ ∑ i ∈ S, nrm (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [nrm_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (nrm_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem nrm_monomial_mul_le (m : Fin 5 →₀ ℕ) (a : ℤ) (q : P5) : nrm (monomial m a * q) ≤ a.natAbs * nrm q := by
  classical
  have hs : (monomial m a * q).support ⊆ q.support.image (m + ·) := by
    intro k hk
    have h := support_mul _ _ hk
    obtain ⟨x, hx, z, hz, rfl⟩ := Finset.mem_add.mp h
    have := Finset.mem_singleton.mp (support_monomial_subset hx)
    exact Finset.mem_image.mpr ⟨z, hz, by rw [this]⟩
  rw [nrm_eq hs, Finset.sum_image fun x _ z _ h => add_left_cancel h, nrm, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by rw [coeff_monomial_mul, Int.natAbs_mul]

theorem nrm_mul_le (p q : P5) : nrm (p * q) ≤ nrm p * nrm q := by
  conv_lhs => rw [as_sum p, Finset.sum_mul]
  refine (nrm_sum_le _ _).trans ?_
  rw [nrm, Finset.sum_mul]
  exact Finset.sum_le_sum fun m _ => nrm_monomial_mul_le _ _ _

theorem nrm_monomial_le (m : Fin 5 →₀ ℕ) (a : ℤ) : nrm (monomial m a : P5) ≤ a.natAbs := by
  classical
  rw [nrm_eq (support_monomial_subset), Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem nrm_C_le (a : ℤ) : nrm (C a) ≤ a.natAbs := nrm_monomial_le 0 a

theorem nrm_X_le (i : Fin 5) : nrm (X i : P5) ≤ 1 := nrm_monomial_le _ 1

/-! ### The digits -/

theorem pos_iff {T : ℕ} {N : ℤ} (h : pos T N = true) : ∃ m : ℕ, N + T = m ∧ m &&& T = T := by
  unfold pos at h
  have e : Int.add N (Int.ofNat T) = N + T := rfl
  rw [e] at h
  revert h
  cases h' : N + (T : ℤ) with
  | ofNat m => intro h; exact ⟨m, rfl, Nat.eq_of_beq_eq_true h⟩
  | negSucc m => intro h; exact absurd h (by simp)

theorem mask_eq {b : ℕ} (hb : 0 < b) (M : ℕ) : mask b M = pk b M (fun _ => 2 ^ (b - 1)) := by
  have h2 : 1 < 2 ^ b := Nat.one_lt_two_pow hb.ne'
  have h : ∀ M, pk b M (fun _ => 1) * (2 ^ b - 1) = 2 ^ (b * M) - 1 := by
    intro M
    induction M with
    | zero => simp [pk]
    | succ M ih =>
      rw [pk, add_mul, mul_assoc, ih, Nat.mul_succ, pow_add, one_mul, Nat.mul_sub, mul_one, mul_comm (2 ^ (b * M))]
      have : 2 ^ b ≤ 2 ^ b * 2 ^ (b * M) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      omega
  show 2 ^ (b - 1) * ((2 ^ (b * M) - 1) / (2 ^ b - 1)) = _
  rw [← h M, Nat.mul_div_cancel _ (by omega), mul_comm, pk_mul]
  simp

/-- The place of the digit for the exponents `m`. -/
def plc (d : Deg) (m : Fin 5 →₀ ℕ) : ℕ :=
  m 0 + (d.x0 + 1) * (m 1 + (d.x1 + 1) * (m 2 + (d.x2 + 1) * (m 3 + (d.x3 + 1) * m 4)))

theorem mixed {S a a' r r' : ℕ} (h : a < S) (h' : a' < S) (e : a + S * r = a' + S * r') : a = a' ∧ r = r' := by
  have h1 := congrArg (· % S) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at h1
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel e)⟩

theorem mixed_lt {S R a r : ℕ} (h : a < S) (h' : r < R) : a + S * r < S * R := by
  calc a + S * r < S + S * r := by omega
    _ = S * (r + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h'

theorem plc_inj {d : Deg} {m m' : Fin 5 →₀ ℕ} (h : ∀ i : Fin 5, m i ≤ d.at i) (h' : ∀ i : Fin 5, m' i ≤ d.at i) (e : plc d m = plc d m') : m = m' := by
  obtain ⟨e0, e⟩ := mixed (Nat.lt_succ_of_le (h 0)) (Nat.lt_succ_of_le (h' 0)) e
  obtain ⟨e1, e⟩ := mixed (Nat.lt_succ_of_le (h 1)) (Nat.lt_succ_of_le (h' 1)) e
  obtain ⟨e2, e⟩ := mixed (Nat.lt_succ_of_le (h 2)) (Nat.lt_succ_of_le (h' 2)) e
  obtain ⟨e3, e4⟩ := mixed (Nat.lt_succ_of_le (h 3)) (Nat.lt_succ_of_le (h' 3)) e
  ext i; fin_cases i <;> assumption

theorem plc_lt {d : Deg} {m : Fin 5 →₀ ℕ} (h : ∀ i : Fin 5, m i ≤ d.at i) : plc d m < d.size := by
  have e : d.size = (d.x0 + 1) * ((d.x1 + 1) * ((d.x2 + 1) * ((d.x3 + 1) * (d.x4 + 1)))) := by
    show (d.x0 + 1) * (d.x1 + 1) * (d.x2 + 1) * (d.x3 + 1) * (d.x4 + 1) = _; ring
  rw [e]
  exact mixed_lt (Nat.lt_succ_of_le (h 0)) (mixed_lt (Nat.lt_succ_of_le (h 1)) (mixed_lt (Nat.lt_succ_of_le (h 2)) (mixed_lt (Nat.lt_succ_of_le (h 3))
    (Nat.lt_succ_of_le (h 4)))))

theorem eval_ys (b : ℕ) (d : Deg) (p : P5) : eval (fun i : Fin 5 => (ys b d).at i) p = ∑ m ∈ p.support, p.coeff m * (2 ^ b) ^ plc d m := by
  rw [eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [Fin.prod_univ_five]
  show ((2 ^ b : ℕ) : ℤ) ^ m 0 * ((2 ^ (b * (d.x0 + 1)) : ℕ) : ℤ) ^ m 1 * ((2 ^ (b * ((d.x0 + 1) * (d.x1 + 1))) : ℕ) : ℤ) ^ m 2 *
    ((2 ^ (b * ((d.x0 + 1) * (d.x1 + 1) * (d.x2 + 1))) : ℕ) : ℤ) ^ m 3 *
    ((2 ^ (b * ((d.x0 + 1) * (d.x1 + 1) * (d.x2 + 1) * (d.x3 + 1))) : ℕ) : ℤ) ^ m 4 = _
  push_cast
  simp only [← pow_mul, ← pow_add]
  congr 1
  unfold plc; ring

/-- **The test.** -/
theorem coeff_nonneg_of_pos {b : ℕ} (hb : 0 < b) {d : Deg} {p : P5} (hd : ∀ i : Fin 5, p.degreeOf i ≤ d.at i) (hn : nrm p < 2 ^ (b - 1))
    (h : pos (mask b d.size) (eval (fun i : Fin 5 => (ys b d).at i) p) = true) (m : Fin 5 →₀ ℕ) : 0 ≤ p.coeff m := by
  classical
  have hsup : ∀ m ∈ p.support, ∀ i : Fin 5, m i ≤ d.at i := fun m hm i => (degreeOf_le_iff.mp (hd i)) m hm
  set G : ℕ → ℤ := fun k => ∑ m ∈ p.support with plc d m = k, p.coeff m with hG
  have h2 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  have bG : ∀ k, |G k| < 2 ^ (b - 1) := by
    intro k
    have h1 : (G k).natAbs ≤ nrm p := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have : ((G k).natAbs : ℤ) < 2 ^ (b - 1) := by exact_mod_cast h1.trans_lt hn
    rwa [Int.natCast_natAbs] at this
  obtain ⟨M, hM, hT⟩ := pos_iff h
  rw [mask_eq hb] at hM hT
  have ev : eval (fun i : Fin 5 => (ys b d).at i) p = ∑ k ∈ Finset.range d.size, ((2 : ℤ) ^ b) ^ k * G k := by
    rw [eval_ys, ← Finset.sum_fiberwise_of_maps_to (s := p.support) (t := Finset.range d.size) (g := plc d)
      (fun m hm => Finset.mem_range.mpr (plc_lt (hsup m hm)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]; ring
  have hpk : M = pk b d.size (fun k => (G k + 2 ^ (b - 1)).toNat) := by
    apply Nat.cast_injective (R := ℤ)
    rw [← hM, ev, pk_cast, pk_cast, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (abs_lt.mp (bG k)).1
    rw [Int.toNat_of_nonneg (by linarith)]; push_cast; ring
  have bd : ∀ k < d.size, (G k + 2 ^ (b - 1)).toNat < 2 ^ b := by
    intro k _
    have := abs_lt.mp (bG k)
    have e : (((G k + 2 ^ (b - 1)).toNat : ℕ) : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg (by linarith), h2]; push_cast; linarith
    exact_mod_cast e
  have bt : ∀ k < d.size, 2 ^ (b - 1) < 2 ^ b := fun _ _ => by rw [h2]; have := Nat.two_pow_pos (b - 1); omega
  rw [hpk, pk_land bd bt] at hT
  have hk := pk_inj (fun k hk => Nat.and_lt_two_pow _ (bt k hk)) bt hT
  by_cases hm : m ∈ p.support
  · have h3 := hk _ (plc_lt (hsup m hm))
    have h4 : 2 ^ (b - 1) ≤ (G (plc d m) + 2 ^ (b - 1)).toNat := by rw [← h3]; exact Nat.and_le_left
    have h5 : G (plc d m) = p.coeff m := by
      rw [hG]; dsimp only
      refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.mpr ⟨hm, rfl⟩) ?_
      intro m' hm' hne
      obtain ⟨h6, h7⟩ := Finset.mem_filter.mp hm'
      exact absurd (plc_inj (hsup m' h6) (hsup m hm) h7) hne
    have h6 : ((2 ^ (b - 1) : ℕ) : ℤ) ≤ ((G (plc d m) + 2 ^ (b - 1)).toNat : ℕ) := by exact_mod_cast h4
    rw [Int.toNat_of_nonneg (by linarith [(abs_lt.mp (bG (plc d m))).1]), h5] at h6
    push_cast at h6; linarith
  · rw [notMem_support_iff.mp hm]

theorem aeval_nonneg {p : P5} (h : ∀ m, 0 ≤ p.coeff m) {y : Fin 5 → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ aeval y p := by
  rw [aeval_def, eval₂_eq']
  exact Finset.sum_nonneg fun m _ => mul_nonneg (by simpa using h m) (Finset.prod_nonneg fun i _ => pow_nonneg (hy i) _)

end CompactSeptopert.Local

end
