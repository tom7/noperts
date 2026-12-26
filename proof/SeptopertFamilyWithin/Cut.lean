module

public import MathlibSubset
public import SeptopertFamilyWithin.CutSteps

/-!
# A cut of a cone

`cutCone_spec`: if the test of a cut succeeds, then the tests for both parts succeed for lists of rays that generate the two parts.

A new ray is necessary for each pair of adjacent rays on different sides of the hyperplane (`coneRays_of_side`, from `DoubleDescription`). `Sorted` is the state
of the program after the rays are sorted; it is symmetric in the two sides, so each statement is proved for one side only.
-/

@[expose] public section

namespace NearSept.Within
open DoubleDescription NearSept.Cube

attribute [local instance] Classical.propDecidable


-- for `2 ^ 1152`
set_option exponentiation.threshold 2000

/-! ## The value of a form -/

/-- The digit `i` of a number in the base `2 ^ 16`. -/
def formDigit (D i : ℕ) : ℕ := (D >>> (16 * i)) % 65536

/-- The linear form with the number `D`. -/
def decodedForm (D : ℕ) : Int6 := ⟨(formDigit D 0 : ℤ) - 32768, (formDigit D 1 : ℤ) - 32768, (formDigit D 2 : ℤ) - 32768, (formDigit D 3 : ℤ) - 32768,
    (formDigit D 4 : ℤ) - 32768, (formDigit D 5 : ℤ) - 32768⟩

/-- The first result of `decodeForm`. -/
def formFactor (D : ℕ) : ℕ := 32768 + 2 ^ 192 * (formDigit D 5 + 2 ^ 192 *
    (formDigit D 4 + 2 ^ 192 * (formDigit D 3 + 2 ^ 192 * (formDigit D 2 + 2 ^ 192 * (formDigit D 1 + 2 ^ 192 * formDigit D 0)))))

/-- The second result of `decodeForm`. -/
def formShift (D : ℕ) : ℕ := (formDigit D 0 + formDigit D 1 + formDigit D 2 + formDigit D 3 + formDigit D 4 + formDigit D 5 + 32768) * 2 ^ 60

theorem decodeForm_eq (D : ℕ) (k : ℕ → ℕ → Bool) : decodeForm D k = k (formFactor D) (formShift D) := by
  have h0 : D.mod 65536 = formDigit D 0 := by rw [formDigit, Nat.mul_zero, Nat.shiftRight_zero]; rfl
  have h1 : (D.shiftRight 16).mod 65536 = formDigit D 1 := rfl
  have h2 : (D.shiftRight 32).mod 65536 = formDigit D 2 := rfl
  have h3 : (D.shiftRight 48).mod 65536 = formDigit D 3 := rfl
  have h4 : (D.shiftRight 64).mod 65536 = formDigit D 4 := rfl
  have h5 : (D.shiftRight 80).mod 65536 = formDigit D 5 := rfl
  have sh : ∀ a b : ℕ, a.shiftLeft b = a * 2 ^ b := Nat.shiftLeft_eq
  unfold decodeForm
  simp only [letNat_eq, h0, h1, h2, h3, h4, h5, sh, Nat.add_eq, Nat.mul_eq, formFactor, formShift]
  congr 1
  ring

theorem add_mul_lt {a b n : ℕ} (ha : a < 2 ^ 192) (hb : b < 2 ^ n) : a + 2 ^ 192 * b < 2 ^ (192 + n) := by
  rw [pow_add]
  calc _ < 2 ^ 192 * (b + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem mul_sevenDigits (B p0 p1 p2 p3 p4 p5 p6 a b c d e f g : ℕ) :
    (p0 + B * (p1 + B * (p2 + B * (p3 + B * (p4 + B * (p5 + B * p6)))))) * (g + B * (f + B * (e + B * (d + B * (c + B * (b + B * a)))))) =
    B ^ 6 * (B * ((p1 * a + p2 * b + p3 * c + p4 * d + p5 * e + p6 * f) + B * ((p2 * a + p3 * b + p4 * c + p5 * d + p6 * e) +
      B * ((p3 * a + p4 * b + p5 * c + p6 * d) + B * ((p4 * a + p5 * b + p6 * c) + B * ((p5 * a + p6 * b) + B * (p6 * a)))))) +
      (p0 * a + p1 * b + p2 * c + p3 * d + p4 * e + p5 * f + p6 * g)) +
    (p0 * g + B * ((p0 * f + p1 * g) + B * ((p0 * e + p1 * f + p2 * g) + B * ((p0 * d + p1 * e + p2 * f + p3 * g) +
      B * ((p0 * c + p1 * d + p2 * e + p3 * f + p4 * g) + B * (p0 * b + p1 * c + p2 * d + p3 * e + p4 * f + p5 * g)))))) := by ring

theorem formValue_eq {K : List Int6} {r : Ray} (h : GoodRay K r) (D : ℕ) : formValue (formFactor D) (formShift D) r = (decodedForm D).dot (rayVec r) := by
  have hp := rayDigit_expand h.lt
  have hf : ∀ i, formDigit D i < 2 ^ 16 := fun i => Nat.mod_lt _ (by norm_num)
  have m : ∀ i < 7, ∀ j, rayDigit r.num i * formDigit D j < 2 ^ 78 := fun i hi j => by
    have := Nat.mul_lt_mul'' (h.digit_lt i hi) (hf j)
    rwa [← pow_add] at this
  have m' : ∀ i < 7, rayDigit r.num i * 32768 < 2 ^ 78 := fun i hi => by have := h.digit_lt i hi; omega
  have hs := h.sum
  unfold formValue
  have key : (r.num * formFactor D) >>> 1152 % 2 ^ 192 = rayDigit r.num 0 * formDigit D 0 + rayDigit r.num 1 * formDigit D 1 + rayDigit r.num 2 *
    formDigit D 2 + rayDigit r.num 3 * formDigit D 3 +
      rayDigit r.num 4 * formDigit D 4 + rayDigit r.num 5 * formDigit D 5 + rayDigit r.num 6 * 32768 := by
    have m0 := m 0 (by omega); have m1 := m 1 (by omega); have m2 := m 2 (by omega); have m3 := m 3 (by omega)
    have m4 := m 4 (by omega); have m5 := m 5 (by omega)
    have n0 := m' 0 (by omega); have n1 := m' 1 (by omega); have n2 := m' 2 (by omega); have n3 := m' 3 (by omega)
    have n4 := m' 4 (by omega); have n5 := m' 5 (by omega); have n6 := m' 6 (by omega)
    have e : (2 : ℕ) ^ 1152 = (2 ^ 192) ^ 6 := by rw [← pow_mul]
    have hp' := congrArg (· * formFactor D) hp
    rw [hp', formFactor, mul_sevenDigits, Nat.shiftRight_eq_div_pow, e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt, add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt]
    · have := m0 0; have := m1 1; have := m2 2; have := m3 3; have := m4 4; have := m5 5
      omega
    · have e2 : ((2 : ℕ) ^ 192) ^ 6 = 2 ^ (192 + (192 + (192 + (192 + (192 + 192))))) :=
        (pow_mul 2 192 6).symm.trans (congrArg (fun n : ℕ => 2 ^ n) (by norm_num))
      rw [e2]
      clear hp e hp'
      refine add_mul_lt ?_ (add_mul_lt ?_ (add_mul_lt ?_ (add_mul_lt ?_ (add_mul_lt ?_ ?_))))
      · exact n0.trans (by norm_num)
      · have := m0 5; omega
      · have := m0 4; have := m1 5; omega
      · have := m0 3; have := m1 4; have := m2 5; omega
      · have := m0 2; have := m1 3; have := m2 4; have := m3 5; omega
      · have := m0 1; have := m1 2; have := m2 3; have := m3 4; have := m4 5; omega
  rw [key]
  simp only [decodedForm, rayVec, Int6.dot, coord, formShift] at hs ⊢
  push_cast
  linear_combination 32768 * hs

/-! ## One side of the cut -/

/-- `r` is the ray between `p` and `q`, on the hyperplane `a = 0`. -/
def IsRayBetween (a : Int6) (p q r : Ray) : Prop := ∃ g : ℕ, 0 < g ∧
  (∀ k < 6, (g : ℤ) * coord r k = -(a.dot (rayVec q)) * coord p k + a.dot (rayVec p) * coord q k) ∧ r.num < 2 ^ 1344 ∧ (∀ i < 7, rayDigit r.num i < 2 ^ 62) ∧
    coord r 0 + coord r 1 + coord r 2 + coord r 3 + coord r 4 + coord r 5 + coord r 6 = 0 ∧
    |coord r 0| + |coord r 1| + |coord r 2| + |coord r 3| + |coord r 4| + |coord r 5| ≤ r.size ∧ r.nonzero = (p.nonzero ||| q.nonzero) * 2

theorem dot_neg (a v : Int6) : a.neg.dot v = -a.dot v := by simp only [Int6.dot, Int6.neg]; ring

theorem IsRayBetween.symm {a : Int6} {p q r : Ray} (h : IsRayBetween a p q r) : IsRayBetween a.neg q p r := by
  obtain ⟨g, h0, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨g, h0, fun k hk => by rw [h1 k hk, dot_neg, dot_neg]; ring, h2, h3, h4, h5, by rw [h6, Nat.or_comm]⟩

theorem IsRayBetween.vec {a : Int6} {p q r : Ray} (h : IsRayBetween a p q r) :
    ∃ c : ℝ, 0 < c ∧ (rayVec r).vec = c • mix a.form (rayVec p).vec (rayVec q).vec := by
  obtain ⟨g, h0, h, -⟩ := h
  have h0' : (0 : ℝ) < g := by exact_mod_cast h0
  refine ⟨(g : ℝ)⁻¹, by positivity, ?_⟩
  rw [eq_inv_smul_iff₀ h0'.ne']
  have E : ∀ k < 6, (g : ℝ) * coord r k = -(a.dot (rayVec q) : ℝ) * coord p k + a.dot (rayVec p) * coord q k := fun k hk => by exact_mod_cast h k hk
  funext i
  simp only [mix, Int6.form_vec, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  generalize a.dot (rayVec p) = α at E ⊢
  generalize a.dot (rayVec q) = β at E ⊢
  fin_cases i <;> simp [Int6.vec, rayVec]
  · linarith [E 0 (by omega)]
  · linarith [E 1 (by omega)]
  · linarith [E 2 (by omega)]
  · linarith [E 3 (by omega)]
  · linarith [E 4 (by omega)]
  · linarith [E 5 (by omega)]

/-- No other ray lies in the smallest face that contains `p` and `q`: one more ray with all walls of both would be in the smallest face of `p` or of `q`. -/
def Adjacent (K : List Int6) (R : List Ray) (p q : Ray) : Prop := ∀ k ∈ R, k.nonzero ||| (p.nonzero ||| q.nonzero) = p.nonzero ||| q.nonzero →
  Below (wallForms K) (rayVec p).vec (rayVec k).vec ∨ Below (wallForms K) (rayVec q).vec (rayVec k).vec

theorem Adjacent.symm {K : List Int6} {R : List Ray} {p q : Ray} (h : Adjacent K R p q) : Adjacent K R q p :=
  fun k hk e => (h k hk (by rwa [Nat.or_comm p.nonzero])).symm

/-- The ray `r` with the digit for a new wall. -/
def withWall (a : Int6) (r : Ray) : Ray := ⟨r.num, r.size, r.nonzero * 2 + if a.dot (rayVec r) = 0 then 0 else 1⟩

theorem nonzeroWalls_cons (a : Int6) (K : List Int6) (v : Int6) : nonzeroWalls (a :: K) v = nonzeroWalls K v * 2 + if a.dot v = 0 then 0 else 1 := by
  rw [nonzeroWalls, wallBits, Nat.bit_val, ← nonzeroWalls]
  by_cases h : a.dot v = 0 <;> simp [h, mul_comm]

/-- One part of a cut: `R'` has the rays of `R` with `0 ≤ a`, and a new ray for each pair of adjacent rays on different sides. -/
theorem coneRays_of_side {K : List Int6} {R R' : List Ray} (hG : ConeRays K R) {a : Int6}
    (hirr : ∀ r ∈ R, ∀ s ∈ R, Below (wallForms K) (rayVec r).vec (rayVec s).vec → Below (wallForms K) (rayVec s).vec (rayVec r).vec)
    (h1 : ∀ r ∈ R', (∃ s ∈ R, 0 ≤ a.dot (rayVec s) ∧ r = withWall a s) ∨ ∃ p ∈ R, ∃ q ∈ R, 0 < a.dot (rayVec p) ∧ a.dot (rayVec q) < 0 ∧ IsRayBetween a p q r)
    (h2 : ∀ s ∈ R, 0 ≤ a.dot (rayVec s) → withWall a s ∈ R')
    (h3 : ∀ p ∈ R, ∀ q ∈ R, 0 < a.dot (rayVec p) → a.dot (rayVec q) < 0 → Adjacent K R p q → ∃ r ∈ R', IsRayBetween a p q r) : ConeRays (a :: K) R' := by
  have hsat : ∀ r ∈ R, Sat (wallForms K) (rayVec r).vec := fun r hr => hG.gen.sat _ ⟨r, hr, rfl⟩
  have pos : ∀ r : Ray, 0 < a.form (rayVec r).vec ↔ 0 < a.dot (rayVec r) := fun r => by rw [Int6.form_vec]; norm_cast
  have neg : ∀ r : Ray, a.form (rayVec r).vec < 0 ↔ a.dot (rayVec r) < 0 := fun r => by rw [Int6.form_vec]; norm_cast
  constructor
  · rw [wallForms_cons]
    refine hG.gen.clip ?_ ?_ ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩ h
      exact hirr r hr s hs h
    · rintro _ ⟨r, hr, rfl⟩
      rw [sat_insert]
      rcases h1 r hr with ⟨s, hs, h0, rfl⟩ | ⟨p, hp, q, hq, h4, h5, h⟩
      · exact ⟨by rw [Int6.form_vec]; exact_mod_cast h0, hsat s hs⟩
      · obtain ⟨c, hc, e⟩ := h.vec
        rw [e]
        refine ⟨by rw [map_smul, mix_zero, smul_zero], fun h hh => ?_⟩
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg hc.le (mix_sat (hsat p hp) (hsat q hq) ((pos p).mpr h4) ((neg q).mpr h5) h hh)
    · rintro _ ⟨r, hr, rfl⟩ h0
      rw [Int6.form_vec] at h0
      exact ⟨_, h2 r hr (by exact_mod_cast h0), rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h4 h5 hadj
      suffices H : _ by
        obtain ⟨r, hr, h⟩ := h3 p hp q hq ((pos p).mp h4) ((neg q).mp h5) H
        obtain ⟨c, hc, e⟩ := h.vec
        exact ⟨c, hc, r, hr, e⟩
      intro k hk h6
      refine (hadj _ ⟨k, hk, rfl⟩ fun f hf e e' => ?_).imp (·.1) (·.1)
      obtain ⟨h, hh, rfl⟩ := mem_wallForms.mp hf
      rw [(hG.good k hk).nonzero, (hG.good p hp).nonzero, (hG.good q hq).nonzero, nonzeroWalls, nonzeroWalls, nonzeroWalls, wallBits_lor, wallBits_sub] at h6
      rw [Int6.form_vec] at e e' ⊢
      have := h6 h hh
      norm_cast at e e' ⊢
      simp only [e, e', ne_eq, not_true_eq_false, decide_false, Bool.or_self, decide_eq_true_eq] at this
      by_contra H; exact absurd (this H) (by decide)
  · intro r hr
    rcases h1 r hr with ⟨s, hs, h0, rfl⟩ | ⟨p, hp, q, hq, h4, h5, h⟩
    · have g := hG.good s hs
      exact ⟨g.lt, g.digit_lt, g.sum, g.size, by rw [nonzeroWalls_cons, withWall, g.nonzero]; rfl⟩
    · obtain ⟨c, hc, e⟩ := h.vec
      obtain ⟨-, -, -, k1, k2, k3, k4, k5⟩ := h
      refine ⟨k1, k2, k3, k4, ?_⟩
      have h0 : a.dot (rayVec r) = 0 := by
        have : a.form (rayVec r).vec = 0 := by rw [e, map_smul, mix_zero, smul_zero]
        rw [Int6.form_vec] at this
        exact_mod_cast this
      rw [k5, nonzeroWalls_cons, h0, (hG.good p hp).nonzero, (hG.good q hq).nonzero, nonzeroWalls, nonzeroWalls, nonzeroWalls, wallBits_lor, ite_eq_left rfl,
        add_zero]
      congr 1
      refine wallBits_inj.mpr fun h hh => ?_
      have t := mix_tight (hsat p hp) (hsat q hq) ((pos p).mpr h4) ((neg q).mpr h5) (mem_wallForms.mpr ⟨h, hh, rfl⟩)
      have t' : h.dot (rayVec r) = 0 ↔ h.dot (rayVec p) = 0 ∧ h.dot (rayVec q) = 0 := by
        have t2 : h.form (rayVec r).vec = 0 ↔ h.form (mix a.form (rayVec p).vec (rayVec q).vec) = 0 := by
          rw [e, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc.ne']
        rw [t, Int6.form_vec, Int6.form_vec, Int6.form_vec] at t2
        exact_mod_cast t2
      by_cases e1 : h.dot (rayVec p) = 0 <;> by_cases e2 : h.dot (rayVec q) = 0 <;> simp [t', e1, e2]

/-! ## The rays, sorted by the sign of the form -/

theorem HasPlace.mem {t d : ℕ} {R : List Ray} {i : SignedRay} (h : HasPlace t d R i) : i.ray ∈ R := by
  obtain ⟨k, hk, e, -⟩ := h; exact e ▸ List.getElem_mem hk

theorem HasPlace.lt {d : ℕ} {R : List Ray} {i : SignedRay} (h : HasPlace 0 d R i) : i.place < (d + 1) * R.length := by
  obtain ⟨k, hk, -, e⟩ := h
  have := Nat.mul_le_mul_left (d + 1) (Nat.succ_le_of_lt hk)
  rw [Nat.mul_succ] at this
  omega

theorem HasPlace.ray_eq {d : ℕ} {R : List Ray} {i j : SignedRay} (h : HasPlace 0 d R i) (h' : HasPlace 0 d R j) (e : i.place = j.place) : i.ray = j.ray := by
  obtain ⟨k, _, e1, e2⟩ := h
  obtain ⟨l, _, e3, e4⟩ := h'
  rw [e2, e4] at e
  cases Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d) (Nat.add_left_cancel (Nat.add_right_cancel e))
  rw [e1, e3]

/-- The lists `P`, `N` and `Z` have the rays of `R` on which the form `a` is positive, negative and zero, with the absolute values of the form and with
their places. -/
structure Sorted (a : Int6) (d : ℕ) (R : List Ray) (P N Z : List SignedRay) : Prop where
  pos : ∀ i, i ∈ P ↔ HasPlace 0 d R i ∧ 0 < i.value ∧ a.dot (rayVec i.ray) = i.value
  neg : ∀ i, i ∈ N ↔ HasPlace 0 d R i ∧ 0 < i.value ∧ a.dot (rayVec i.ray) = -i.value
  zero : ∀ i, i ∈ Z ↔ HasPlace 0 d R i ∧ i.value = 0 ∧ a.dot (rayVec i.ray) = 0

namespace Sorted
variable {a : Int6} {d : ℕ} {R : List Ray} {P N Z : List SignedRay} (h : Sorted a d R P N Z)
include h

theorem symm : Sorted a.neg d R N P Z :=
  ⟨fun i => by rw [h.neg, dot_neg, neg_eq_iff_eq_neg], fun i => by rw [h.pos, dot_neg, neg_inj], fun i => by rw [h.zero, dot_neg, neg_eq_zero]⟩

theorem exists_pos {k : ℕ} (hk : k < R.length) (h0 : 0 < a.dot (rayVec R[k])) : ∃ i ∈ P, i.ray = R[k] ∧ i.place = (d + 1) * k + d :=
  ⟨⟨R[k], (a.dot (rayVec R[k])).toNat, (d + 1) * k + d⟩, (h.pos _).mpr ⟨⟨k, hk, rfl, by rw [zero_add]⟩, by simpa using h0, by simp only; omega⟩, rfl, rfl⟩

theorem exists_zero {k : ℕ} (hk : k < R.length) (h0 : a.dot (rayVec R[k]) = 0) : ∃ i ∈ Z, i.ray = R[k] ∧ i.place = (d + 1) * k + d :=
  ⟨⟨R[k], 0, (d + 1) * k + d⟩, (h.zero _).mpr ⟨⟨k, hk, rfl, by rw [zero_add]⟩, rfl, h0⟩, rfl, rfl⟩

theorem hasPlace {i : SignedRay} (hi : i ∈ N ++ P ++ Z) : HasPlace 0 d R i := by
  simp only [List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  exacts [((h.neg i).mp hi).1, ((h.pos i).mp hi).1, ((h.zero i).mp hi).1]

theorem exists_ray {k : ℕ} (hk : k < R.length) : ∃ i ∈ N ++ P ++ Z, i.ray = R[k] ∧ i.place = (d + 1) * k + d := by
  simp only [List.mem_append]
  rcases lt_trichotomy (a.dot (rayVec R[k])) 0 with h0 | h0 | h0
  · obtain ⟨i, hi, h⟩ := h.symm.exists_pos hk (by rw [dot_neg]; omega); exact ⟨i, .inl (.inl hi), h⟩
  · obtain ⟨i, hi, h⟩ := h.exists_zero hk h0; exact ⟨i, .inr hi, h⟩
  · obtain ⟨i, hi, h⟩ := h.exists_pos hk h0; exact ⟨i, .inl (.inr hi), h⟩

theorem place_ne {i j : SignedRay} (hi : i ∈ P) (hj : j ∈ N) : i.place ≠ j.place := fun e => by
  obtain ⟨h1, h2, h3⟩ := (h.pos i).mp hi
  obtain ⟨h4, h5, h6⟩ := (h.neg j).mp hj
  rw [h1.ray_eq h4 e] at h3
  omega

theorem places_lt {i j : SignedRay} (hi : i ∈ P) (hj : j ∈ N) : 2 ^ i.place + 2 ^ j.place < 2 ^ ((d + 1) * R.length) := by
  rw [two_pow_or (h.place_ne hi hj)]
  exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by norm_num) ((h.pos i).mp hi).1.lt) (Nat.pow_lt_pow_right (by norm_num) ((h.neg j).mp hj).1.lt)

theorem cone_part {K : List Int6} (hG : ConeRays K R) (hirr : ∀ r ∈ R, ∀ s ∈ R, Below (wallForms K) (rayVec r).vec (rayVec s).vec → Below (wallForms K)
    (rayVec s).vec (rayVec r).vec)
    {A : List Ray} (h1 : ∀ r ∈ A, ∃ i ∈ P, ∃ j ∈ N, IsRayBetween a i.ray j.ray r)
    (h2 : ∀ i ∈ P, ∀ j ∈ N, Adjacent K R i.ray j.ray → ∃ r ∈ A, IsRayBetween a i.ray j.ray r) {t : List Ray → Bool}
    (ht : (addWall 1 P A fun A => addWall 0 Z A t) = true) : ∃ R', t R' = true ∧ ConeRays (a :: K) R' := by
  obtain ⟨A₁, k1, k2⟩ := addWall_spec _ _ ht
  obtain ⟨A₂, k3, k4⟩ := addWall_spec _ _ k1
  refine ⟨A₂, k3, coneRays_of_side hG hirr (fun r hr => ?_) (fun s hs h0 => ?_) (fun p hp q hq hp0 hq0 H => ?_)⟩
  · rw [k4, k2] at hr
    rcases hr with (hr | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · obtain ⟨i, hi, j, hj, hr⟩ := h1 r hr
      obtain ⟨m1, m2, m3⟩ := (h.pos i).mp hi
      obtain ⟨n1, n2, n3⟩ := (h.neg j).mp hj
      exact .inr ⟨i.ray, m1.mem, j.ray, n1.mem, by omega, by omega, hr⟩
    · obtain ⟨m1, m2, m3⟩ := (h.pos i).mp hi
      exact .inl ⟨i.ray, m1.mem, by omega, by rw [withWall, ite_eq_right (by omega)]⟩
    · obtain ⟨m1, -, m3⟩ := (h.zero i).mp hi
      exact .inl ⟨i.ray, m1.mem, by omega, by rw [withWall, ite_eq_left m3]⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    rw [k4, k2, withWall]
    rcases h0.eq_or_lt with h0 | h0
    · obtain ⟨i, hi, e, -⟩ := h.exists_zero hk h0.symm
      exact .inr ⟨i, hi, by rw [e, ite_eq_left h0.symm]⟩
    · obtain ⟨i, hi, e, -⟩ := h.exists_pos hk h0
      exact .inl (.inr ⟨i, hi, by rw [e, ite_eq_right h0.ne']⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨i, hi, e, -⟩ := h.exists_pos hk hp0
    obtain ⟨j, hj, e', -⟩ := h.symm.exists_pos hl (by rw [dot_neg]; omega)
    rw [← e, ← e'] at H ⊢
    obtain ⟨r, hr, h8⟩ := h2 i hi j hj H
    exact ⟨r, by rw [k4, k2]; exact .inl (.inl hr), h8⟩

/-- After the test `noRayInFace`, the smallest face of a ray contains only this ray. -/
theorem of_noRayInFace (hn : ∀ r ∈ R, r.nonzero < 2 ^ d) (ht : noRayInFace (wallTable d R) (rayDigits ((d + 1) * R.length + 1) (N ++ P ++ Z)) = true) :
    ∀ i ∈ N ++ P ++ Z, ∀ k (hk : k < R.length), R[k].nonzero ||| i.ray.nonzero = i.ray.nonzero ↔ (d + 1) * k + d = i.place := by
  have hT : 2 ^ ((d + 1) * R.length) < 2 ^ ((d + 1) * R.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1 := Nat.eq_of_beq_eq_true ht
  simp only [rayDigits] at h1
  rw [raysInFace_eq (v := fun i => i.ray.nonzero) hn fun i hi => hn _ (h.hasPlace hi).mem] at h1
  have h2 := digitNum_inj (fun i _ => faceDigits_lt.trans hT) (fun i hi => (Nat.pow_lt_pow_right (by norm_num) (h.hasPlace hi).lt).trans hT) h1
  intro i hi k hk
  rw [← faceDigits_testBit hk, h2 i hi, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
end Sorted

/-! ## Adjacent rays -/

/-- The digit for the rays `i` and `j` in the number from which `newRays` reads the pairs. It is not 0 if and only if `i` and `j` are the only rays in the
smallest face of both. -/
def pairDigit (d : ℕ) (R : List Ray) (i j : SignedRay) : ℕ :=
  (2 ^ ((d + 1) * R.length) - (faceDigits d R (j.ray.nonzero ||| i.ray.nonzero) ^^^ (2 ^ i.place + 2 ^ j.place))) &&& 2 ^ ((d + 1) * R.length)

theorem pairDigits_eq {d : ℕ} {R : List Ray} {i : SignedRay} {N : List SignedRay} (hn : ∀ r ∈ R, r.nonzero < 2 ^ d) (hi : i.ray ∈ R) (hN : ∀ j ∈ N, j.ray ∈ R)
    (hs : ∀ j ∈ N, 2 ^ i.place + 2 ^ j.place < 2 ^ ((d + 1) * R.length)) :
    let S := rayDigits ((d + 1) * R.length + 1) N
    Nat.land ((S.ones.shiftLeft (wallTable d R).width).sub (Nat.xor ((wallTable d R).raysInFace S.ones (Nat.lor S.nonzero (i.ray.nonzero.mul S.ones)))
      ((S.ones.shiftLeft i.place).add S.places))) (S.ones.shiftLeft (wallTable d R).width) = digitNum ((d + 1) * R.length + 1) (pairDigit d R i) N := by
  have hT : 2 ^ ((d + 1) * R.length) < 2 ^ ((d + 1) * R.length + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hd : 2 ^ d ≤ 2 ^ ((d + 1) * R.length) := Nat.pow_le_pow_right (by norm_num)
    ((Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ (List.length_pos_of_mem hi)))
  have hni := hn _ hi
  have hnj : ∀ j ∈ N, j.ray.nonzero < 2 ^ d := fun j hj => hn _ (hN j hj)
  have hf : ∀ j ∈ N, faceDigits d R (j.ray.nonzero ||| i.ray.nonzero) ^^^ (2 ^ i.place + 2 ^ j.place) < 2 ^ ((d + 1) * R.length) :=
    fun j hj => Nat.xor_lt_two_pow faceDigits_lt (hs j hj)
  change (digitNum _ (fun _ => 1) N <<< _ - ((wallTable d R).raysInFace (digitNum _ (fun _ => 1) N) (digitNum _ (fun i => i.ray.nonzero) N |||
    i.ray.nonzero * digitNum _ (fun _ => 1) N) ^^^ (digitNum _ (fun _ => 1) N <<< i.place + digitNum _ (fun i => 2 ^ i.place) N))) &&&
    digitNum _ (fun _ => 1) N <<< _ = _
  rw [digitNum_mul i.ray.nonzero, digitNum_lor (fun j hj => by have := hnj j hj; omega) (fun j hj => by omega)]
  simp only [mul_one]
  rw [raysInFace_eq hn (fun j hj => Nat.or_lt_two_pow (hnj j hj) hni), Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ i.place),
    mul_comm _ (2 ^ (wallTable d R).width),
    digitNum_mul, digitNum_mul, digitNum_add]
  simp only [mul_one, wallTable]
  rw [digitNum_xor (fun j hj => faceDigits_lt.trans hT) (fun j hj => (hs j hj).trans hT), digitNum_sub (fun j hj => (hf j hj).le),
    digitNum_land (fun j hj => by omega) (fun _ _ => hT)]
  rfl

/-! ## The cut -/

/-- **A cut.** The lists of rays for the two parts generate the two cones. -/
theorem cutCone_spec {K : List Int6} {R : List Ray} (hG : ConeRays K R) {D : ℕ} {s t : List Ray → Bool} (h : cutCone D K.length R s t = true) :
    (∃ R', s R' = true ∧ ConeRays ((decodedForm D).neg :: K) R') ∧ ∃ R', t R' = true ∧ ConeRays (decodedForm D :: K) R' := by
  unfold cutCone at h
  rw [decodeForm_eq] at h
  obtain ⟨P, N, Z, h, hP, hN, hZ⟩ := sortRays_spec R _ _ _ _ _ _ h
  have hv : ∀ i, HasPlace 0 K.length R i → formValue (formFactor D) (formShift D) i.ray = (decodedForm D).dot (rayVec i.ray) :=
    fun i hi => formValue_eq (hG.good _ hi.mem) D
  have hS : Sorted (decodedForm D) K.length R P N Z :=
    ⟨fun i => (hP i).trans (by rw [or_iff_right List.not_mem_nil]; exact and_congr_right fun hi => by rw [hv i hi]),
      fun i => (hN i).trans (by rw [or_iff_right List.not_mem_nil]; exact and_congr_right fun hi => by rw [hv i hi]),
      fun i => (hZ i).trans (by rw [or_iff_right List.not_mem_nil]; exact and_congr_right fun hi => by rw [hv i hi])⟩
  simp only [zero_add, pow_zero, one_mul, letNat_eq] at h
  change addRayDigits ((K.length + 1) * R.length + 1) N (((K.length + 1) * R.length + 1) * ([] : List SignedRay).length)
    (rayDigits ((K.length + 1) * R.length + 1) []) _ = true at h
  simp only [addRayDigits_eq, List.nil_append, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hn : ∀ r ∈ R, r.nonzero < 2 ^ K.length := fun r hr => (hG.good r hr).nonzero ▸ nonzeroWalls_lt _ _
  have hsub : ∀ r ∈ R, ∀ s ∈ R, s.nonzero ||| r.nonzero = r.nonzero ↔ Below (wallForms K) (rayVec r).vec (rayVec s).vec := fun r hr s hs => by
    rw [(hG.good r hr).nonzero, (hG.good s hs).nonzero, nonzeroWalls_sub]
  have face := hS.of_noRayInFace hn h1
  have hirr : ∀ r ∈ R, ∀ s ∈ R, Below (wallForms K) (rayVec r).vec (rayVec s).vec → Below (wallForms K) (rayVec s).vec (rayVec r).vec := by
    intro r hr s hs hb
    rw [← hsub r hr s hs] at hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨i, hi, e, e'⟩ := hS.exists_ray hk
    rw [← e, face i hi l hl, e'] at hb
    cases Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_right_cancel hb)
    exact fun _ _ h => h
  have hw : ∀ i ∈ P, ∀ j ∈ N, Adjacent K R i.ray j.ray → pairDigit K.length R i j ≠ 0 := fun i hi j hj H => by
    have mi : i ∈ N ++ P ++ Z := by simp [hi]
    have mj : j ∈ N ++ P ++ Z := by simp [hj]
    have e : faceDigits K.length R (j.ray.nonzero ||| i.ray.nonzero) = 2 ^ i.place + 2 ^ j.place := by
      refine faceDigits_two (hS.place_ne hi hj) (fun k hk => ?_) ?_ ?_
      · rw [← face i mi k hk, ← face j mj k hk, Nat.or_comm j.ray.nonzero]
        constructor
        · intro h8
          exact (H _ (List.getElem_mem hk) h8).imp (hsub _ (hS.hasPlace mi).mem _ (List.getElem_mem hk)).mpr
            (hsub _ (hS.hasPlace mj).mem _ (List.getElem_mem hk)).mpr
        · rintro (h8 | h8)
          · rw [← Nat.or_assoc, h8]
          · rw [Nat.or_comm i.ray.nonzero, ← Nat.or_assoc, h8]
      · obtain ⟨k, hk, -, e⟩ := hS.hasPlace mi; exact ⟨k, hk, by omega⟩
      · obtain ⟨k, hk, -, e⟩ := hS.hasPlace mj; exact ⟨k, hk, by omega⟩
    simp only [pairDigit, e, Nat.xor_self, Nat.sub_zero, Nat.and_self]
    exact (Nat.two_pow_pos _).ne'
  obtain ⟨A, h5, -, h6, h7⟩ := newRays_spec (w := pairDigit K.length R) P []
    (fun i hi => pairDigits_eq hn ((hS.pos i).mp hi).1.mem (fun j hj => ((hS.neg j).mp hj).1.mem) fun j hj => hS.places_lt hi hj)
    (fun i _ j _ => Nat.and_lt_two_pow _ (Nat.pow_lt_pow_right (by norm_num) (by omega))) h2
  simp only [List.not_mem_nil, false_or] at h6
  rw [Bool.and_eq_true] at h5
  have new : ∀ i ∈ P, ∀ j ∈ N, ∀ r, IsNewRay i j r → IsRayBetween (decodedForm D) i.ray j.ray r := fun i hi j hj r hr => by
    obtain ⟨m1, -, m3⟩ := (hS.pos i).mp hi
    obtain ⟨n1, -, n3⟩ := (hS.neg j).mp hj
    obtain ⟨g, k0, k1, k2⟩ := hr.spec (hG.good _ m1.mem) (hG.good _ n1.mem)
    exact ⟨g, k0, fun k hk => by rw [k1 k hk, m3, n3]; ring, k2⟩
  constructor
  · refine hS.symm.cone_part hG hirr (fun r hr => ?_) (fun j hj i hi H => ?_) h5.1
    · obtain ⟨i, hi, j, hj, h⟩ := h6 r hr
      exact ⟨j, hj, i, hi, (new i hi j hj r h).symm⟩
    · obtain ⟨r, hr, h⟩ := h7 i hi j hj (hw i hi j hj H.symm)
      exact ⟨r, hr, (new i hi j hj r h).symm⟩
  · refine hS.cone_part hG hirr (fun r hr => ?_) (fun i hi j hj H => ?_) h5.2
    · obtain ⟨i, hi, j, hj, h⟩ := h6 r hr
      exact ⟨i, hi, j, hj, new i hi j hj r h⟩
    · obtain ⟨r, hr, h⟩ := h7 i hi j hj (hw i hi j hj H)
      exact ⟨r, hr, new i hi j hj r h⟩

end NearSept.Within
