module

public import MathlibSubset
public import MinimalityExtra.DoubleDescription
public import MinimalityExtra.FamilyCubeBounds
public import SeptopertFamilyWithin.Digits

/-!
# Cones and their rays

A cone in the space of the displacements is a list `K` of walls: linear forms with integer coefficients (`Int6`). `wallForms K` is the same as a set of linear
forms, for `DoubleDescription`. `wallBits p K` is the number whose binary digits say which walls of `K` have the property `p`.

`GoodRay K r`: the numbers of the ray `r` are correct for the cone `K`. `ConeRays K R`: the rays `R` generate the cone `K`.
-/

@[expose] public section

namespace NearSept.Cube

/-- The displacement as a real vector. -/
def Int6.vec (v : Int6) : Fin 6 → ℝ := ![v.a, v.b, v.c, v.d, v.e, v.f]

theorem Int6.form_vec (h v : Int6) : h.form v.vec = (h.dot v : ℤ) := by
  rw [form_apply]; simp [vec, dot]

theorem Int6.form_neg (h : Int6) (x : Fin 6 → ℝ) : h.neg.form x = -h.form x := by
  rw [form_apply, form_apply]; simp only [neg]; push_cast; ring

end NearSept.Cube

namespace NearSept.Within
open DoubleDescription NearSept.Cube
attribute [local instance] Classical.propDecidable

/-- The walls as a set of linear forms. -/
noncomputable def wallForms (K : List Int6) : Finset ((Fin 6 → ℝ) →ₗ[ℝ] ℝ) := (K.map Int6.form).toFinset

theorem mem_wallForms {K : List Int6} {f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ} : f ∈ wallForms K ↔ ∃ h ∈ K, h.form = f := by simp [wallForms]

theorem wallForms_cons (a : Int6) (K : List Int6) : wallForms (a :: K) = insert a.form (wallForms K) := by simp [wallForms]

theorem sat_wallForms {K : List Int6} {x : Fin 6 → ℝ} : Sat (wallForms K) x ↔ ∀ h ∈ K, 0 ≤ h.form x := by
  simp [Sat, mem_wallForms]

theorem nonneg_cons {K : List Int6} {a : Int6} {x : Fin 6 → ℝ} (h : ∀ h ∈ K, 0 ≤ h.form x) (ha : 0 ≤ a.form x) :
    ∀ h ∈ a :: K, 0 ≤ h.form x := List.forall_mem_cons.mpr ⟨ha, h⟩

theorem below_wallForms {K : List Int6} {u v : Int6} :
    Below (wallForms K) u.vec v.vec ↔ ∀ h ∈ K, h.dot u = 0 → h.dot v = 0 := by
  simp [Below, mem_wallForms, Int6.form_vec]

/-- The number whose binary digits say which walls have the property `p`. The last wall has the lowest digit. -/
def wallBits (p : Int6 → Bool) : List Int6 → ℕ
  | [] => 0
  | h :: K => Nat.bit (p h) (wallBits p K)

theorem wallBits_inj {p q : Int6 → Bool} : ∀ {K}, wallBits p K = wallBits q K ↔ ∀ h ∈ K, p h = q h
  | [] => by simp [wallBits]
  | h :: K => by
    rw [wallBits, wallBits, List.forall_mem_cons, ← wallBits_inj (K := K), Nat.bit_val, Nat.bit_val]
    cases p h <;> cases q h <;> simp <;> omega

theorem wallBits_lor (p q : Int6 → Bool) : ∀ K, wallBits p K ||| wallBits q K = wallBits (fun h => p h || q h) K
  | [] => by simp [wallBits]
  | h :: K => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [wallBits, wallBits, wallBits, ← wallBits_lor p q K]
    cases i <;> simp [Nat.testBit_or, Nat.testBit_bit_succ]

theorem wallBits_lt (p : Int6 → Bool) : ∀ K, wallBits p K < 2 ^ K.length
  | [] => by simp [wallBits]
  | h :: K => by
    have := wallBits_lt p K
    rw [wallBits, Nat.bit_val, List.length_cons, pow_succ]
    cases p h <;> simp <;> omega

theorem wallBits_sub {p q : Int6 → Bool} {K : List Int6} : wallBits p K ||| wallBits q K = wallBits q K ↔ ∀ h ∈ K, p h = true → q h = true := by
  rw [wallBits_lor, wallBits_inj]
  refine forall₂_congr fun h _ => ?_
  cases p h <;> cases q h <;> simp

-- for `2 ^ 1344`
set_option exponentiation.threshold 2000

/-! ## Rays -/

/-- The coordinates of a ray, and minus their sum. -/
def coord (r : Ray) (i : ℕ) : ℤ := (rayDigit r.num i : ℤ) - 2 ^ 60

/-- The ray as a displacement. -/
def rayVec (r : Ray) : Int6 := ⟨coord r 0, coord r 1, coord r 2, coord r 3, coord r 4, coord r 5⟩

/-- The number whose binary digits say which walls are not zero on `v`. -/
def nonzeroWalls (K : List Int6) (v : Int6) : ℕ := wallBits (fun h => decide (h.dot v ≠ 0)) K

theorem nonzeroWalls_lt (K : List Int6) (v : Int6) : nonzeroWalls K v < 2 ^ K.length := wallBits_lt _ _

theorem nonzeroWalls_sub {K : List Int6} {u v : Int6} : nonzeroWalls K u ||| nonzeroWalls K v = nonzeroWalls K v ↔ Below (wallForms K) v.vec u.vec := by
  rw [nonzeroWalls, nonzeroWalls, wallBits_sub, below_wallForms]
  refine forall₂_congr fun h _ => ?_
  simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
  exact not_imp_not

/-- The numbers of a ray are correct. -/
structure GoodRay (K : List Int6) (r : Ray) : Prop where
  lt : r.num < 2 ^ 1344
  digit_lt : ∀ i < 7, rayDigit r.num i < 2 ^ 62
  sum : coord r 0 + coord r 1 + coord r 2 + coord r 3 + coord r 4 + coord r 5 + coord r 6 = 0
  size : |coord r 0| + |coord r 1| + |coord r 2| + |coord r 3| + |coord r 4| + |coord r 5| ≤ r.size
  nonzero : r.nonzero = nonzeroWalls K (rayVec r)

/-- The rays as a set of real vectors. -/
def rayVectors (R : List Ray) : Set (Fin 6 → ℝ) := {x | ∃ r ∈ R, (rayVec r).vec = x}

/-- The rays generate the cone. -/
structure ConeRays (K : List Int6) (R : List Ray) : Prop where
  gen : Generates (wallForms K) (rayVectors R)
  good : ∀ r ∈ R, GoodRay K r


theorem rayDigit_eq (p i : ℕ) : rayDigit p i = p / 2 ^ (192 * i) % 2 ^ 192 := by
  change p >>> (192 * i) % 2 ^ 192 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem rayDigit_expand {p : ℕ} (h : p < 2 ^ 1344) : p = rayDigit p 0 + 2 ^ 192 *
    (rayDigit p 1 + 2 ^ 192 * (rayDigit p 2 + 2 ^ 192 * (rayDigit p 3 + 2 ^ 192 * (rayDigit p 4 +
    2 ^ 192 * (rayDigit p 5 + 2 ^ 192 * rayDigit p 6))))) := by
  have step : ∀ i, p / 2 ^ (192 * i) = rayDigit p i + 2 ^ 192 * (p / 2 ^ (192 * (i + 1))) := fun i => by
    rw [rayDigit_eq, Nat.mul_succ, pow_add, ← Nat.div_div_eq_div_mul]; exact (Nat.mod_add_div _ _).symm
  have h7 : p / 2 ^ (192 * 7) = 0 := Nat.div_eq_of_lt h
  have h0 := step 0
  rw [Nat.mul_zero, pow_zero, Nat.div_one] at h0
  have h6 := step 6
  rw [h7, Nat.mul_zero, add_zero] at h6
  rw [← h6, ← step 5, ← step 4, ← step 3, ← step 2, ← step 1]
  exact h0

theorem offset_eq : offset = 2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 + 2 ^ 192 * (2 ^ 60 +
    2 ^ 192 * 2 ^ 60))))) := by decide +kernel

theorem rayDigit_maxNum : ∀ i < 7, rayDigit maxNum i = 2 ^ 62 - 1 := by decide +kernel

theorem le_maxNum {p : ℕ} (h : p ||| maxNum = maxNum) : p < 2 ^ 1344 ∧ ∀ i < 7, rayDigit p i < 2 ^ 62 := by
  have h1 : p ≤ maxNum := h ▸ Nat.left_le_or
  refine ⟨h1.trans_lt (by decide +kernel), fun i hi => ?_⟩
  have h2 : rayDigit p i ||| rayDigit maxNum i = rayDigit maxNum i := by
    change p >>> (192 * i) % 2 ^ 192 ||| maxNum >>> (192 * i) % 2 ^ 192 = maxNum >>> (192 * i) % 2 ^ 192
    rw [← Nat.or_mod_two_pow, ← Nat.shiftRight_or_distrib, h]
  have h3 : rayDigit p i ≤ rayDigit maxNum i := h2 ▸ Nat.left_le_or
  rw [rayDigit_maxNum i hi] at h3
  omega

/-- The number with seven digits in the base `2 ^ 192`, which can be negative. -/
def sevenDigits (a b c d e f g : ℤ) : ℤ := a + 2 ^ 192 * (b + 2 ^ 192 * (c + 2 ^ 192 * (d + 2 ^ 192 * (e + 2 ^ 192 * (f + 2 ^ 192 * g)))))

theorem num_eq_sevenDigits {r : Ray} (h : r.num < 2 ^ 1344) : (r.num : ℤ) = sevenDigits (coord r 0) (coord r 1) (coord r 2) (coord r 3) (coord r 4)
    (coord r 5) (coord r 6) + offset := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (rayDigit_expand h)
  rw [h1, offset_eq]
  simp only [sevenDigits, coord]; push_cast; ring

theorem sevenDigits_step {a b : ℤ} (h : |a| < 2 ^ 191) (e : a + 2 ^ 192 * b = 0) : a = 0 ∧ b = 0 := by
  rw [abs_lt] at h; constructor <;> omega

theorem sevenDigits_eq_zero {a b c d e f g : ℤ} (h0 : |a| < 2 ^ 191) (h1 : |b| < 2 ^ 191) (h2 : |c| < 2 ^ 191) (h3 : |d| < 2 ^ 191) (h4 : |e| < 2 ^ 191)
    (h5 : |f| < 2 ^ 191) (h : sevenDigits a b c d e f g = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  obtain ⟨ha, h⟩ := sevenDigits_step h0 h
  obtain ⟨hb, h⟩ := sevenDigits_step h1 h
  obtain ⟨hc, h⟩ := sevenDigits_step h2 h
  obtain ⟨hd, h⟩ := sevenDigits_step h3 h
  obtain ⟨he, h⟩ := sevenDigits_step h4 h
  obtain ⟨hf, h⟩ := sevenDigits_step h5 h
  exact ⟨ha, hb, hc, hd, he, hf, h⟩

end NearSept.Within
