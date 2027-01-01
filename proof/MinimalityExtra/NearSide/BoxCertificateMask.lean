module

public import MinimalityExtra.BoxCertificate
public import MinimalityExtra.KroneckerSign

/-!
# A faster test for the sign of a polynomial on a box

The test of `BoxCertificate` compares the digits of two large numbers one by one. Here all digits are compared at once, with one bitwise conjunction, as in
`KroneckerSign`. This is for polynomials with many coefficients.

* `Term.test`: all Bernstein coefficients of the polynomial on the box are nonpositive. `Term.nonpos_of_test`: what the test says.
* `Halves`: a division of a box. `Halves.sound`: the test for all parts.
-/

@[expose] public section

namespace MinimalityExtra.BoxCertificate

/-- The comparison of all digits in the base `2 ^ b`, for `L` digits and the sum `s` of all of them. -/
def maskPair (b L s : ℕ) (a : ℕ × ℕ) : Bool :=
  Nat.ble 1 b && Nat.ble (s + 1) (2 ^ (b - 1)) && Nat.ble a.1 a.2 && Nat.ble (a.2 - a.1 + 1) (2 ^ (b * L)) &&
    Nat.beq (Nat.land (a.2 - a.1) (2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1)))) 0

theorem coeff_le_of_mask {b L : ℕ} (p q : Polynomial ℕ) (h : maskPair b L (p.eval 1 + q.eval 1) (p.eval (2 ^ b), q.eval (2 ^ b)) = true) (i : ℕ) :
    p.coeff i ≤ q.coeff i := by
  simp only [maskPair, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have b0 : 0 < b := Nat.le_of_ble_eq_true h1
  have s := Nat.le_of_ble_eq_true h2
  have le := Nat.le_of_ble_eq_true h3
  have lt := Nat.le_of_ble_eq_true h4
  have m := Nat.eq_of_beq_eq_true h5
  have hB : 2 * 2 ^ (b - 1) = 2 ^ b := by rw [← pow_succ']; congr 1; omega
  have cp := coeff_le_sum p
  have cq := coeff_le_sum q
  let r : Polynomial ℤ := q.map (Nat.castRingHom ℤ) - p.map (Nat.castRingHom ℤ)
  have rc : ∀ j, r.coeff j = (q.coeff j : ℤ) - p.coeff j := fun j => by simp [r]
  have E := KroneckerSign.coeff_eq_digit (c := 2 ^ (b - 1)) (by positivity) i r (q.eval (2 ^ b) - p.eval (2 ^ b)) (fun j => by
      rw [rc, abs_lt]
      have a1 := cp j
      have a2 := cq j
      generalize 2 ^ (b - 1) = c at s ⊢
      constructor <;> omega) (by
      rw [hB, Nat.cast_sub le]
      simp only [r, Polynomial.eval_sub, Polynomial.eval_natCast_map, eq_natCast, Nat.cast_id]) (fun j => by
      rw [hB]
      rcases lt_or_ge j L with k | k
      · rw [← pow_mul]; exact KroneckerSign.digit_lt_of_mask b0 m k
      · rw [Nat.div_eq_of_lt, Nat.zero_mod]
        · positivity
        · rw [← pow_mul]
          exact (Nat.lt_of_succ_le lt).trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ k)))
  rw [rc] at E
  have : (0 : ℤ) ≤ (q.coeff i : ℤ) - p.coeff i := E ▸ Int.natCast_nonneg _
  omega

/-- The test for the base `2 ^ b`, where `s` is the sum of all coefficients. -/
def Term.testBase (D : ℕ) (B : List (ℕ × ℕ)) (t : Term) (b s : ℕ) : Bool :=
  maskPair b (weight t.deg B.length) s (t.pair (den D fun i => (2 ^ b) ^ weight t.deg i) (numer B fun i => (2 ^ b) ^ weight t.deg i) B.length)

/-- The sum of both numbers. -/
def both (a : ℕ × ℕ) : ℕ := a.1 + a.2

/-- The test: all Bernstein coefficients of `t` on the box `B` are nonpositive. -/
def Term.test (D : ℕ) (B : List (ℕ × ℕ)) (t : Term) : Bool :=
  (fun s => t.testBase D B (Nat.log2 s + 2) s) (both (t.pair (den D fun _ => 1) (numer B fun _ => 1) B.length))

theorem Term.pair_le_of_test {D : ℕ} {B : List (ℕ × ℕ)} {t : Term} (h : t.test D B = true) {y : ℕ → ℝ} (hy : ∀ i, 0 ≤ y i) :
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
  simp only [Term.test, S1, both, Term.testBase] at h
  rw [S] at h
  have C := coeff_le_of_mask _ _ h
  rw [M (MvPolynomial.aeval fun i : Fin B.length => y i : MvPolynomial (Fin B.length) ℕ →ₐ[ℕ] ℝ).toRingHom y fun i hi => by simp]
  exact eval_le (coeff_le (fun j => (G j).1) (fun j => (G j).2) C) fun i => hy i

/-- **The test for the sign.** -/
theorem Term.nonpos_of_test {D : ℕ} (hD : 0 < D) {B : List (ℕ × ℕ)} {t : Term} (h : t.test D B = true) {z σ : ℕ → ℝ} (hσ : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1)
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
  exact nonpos_of_mul_nonpos_right (k.symm.trans_le (sub_nonpos.2 (Term.pair_le_of_test h hy))) p

/-- A division of a box. `cut i u v` divides the box in the middle of the range of `z i`. -/
inductive Halves where
  | leaf
  | cut (i : ℕ) (u v : Halves)

/-- The middle of a range. -/
def middle (a : ℕ × ℕ) : ℕ := (a.1 + a.2) / 2

/-- The test for all parts. -/
def Halves.test (D : ℕ) (t : Term) : Halves → List (ℕ × ℕ) → Bool
  | leaf, B => t.test D B
  | cut i u v, B => u.test D t (B.set i ((B.getD i (0, 0)).1, middle (B.getD i (0, 0)))) && v.test D t (B.set i (middle (B.getD i (0, 0)), (B.getD i (0, 0)).2))

theorem Halves.sound {D : ℕ} (hD : 0 < D) {t : Term} (C : Halves) {B : List (ℕ × ℕ)} {z : List ℝ} (hc : C.test D t B = true) (hz : InBox D B z) :
    t.val (fun i => z.getD i 0) ≤ 0 := by
  induction C generalizing B with
  | leaf =>
    obtain ⟨σ, s1, s2⟩ := hz.coordinates
    exact Term.nonpos_of_test hD hc s1 s2
  | cut i u v hu hv =>
    simp only [Halves.test, Bool.and_eq_true] at hc
    exact (hz.cut i).elim (hu hc.1) (hv hc.2)

end MinimalityExtra.BoxCertificate
