module

public import MathlibSubset
public import Mathlib.LinearAlgebra.CrossProduct
public import MinimalityExtra.FamilyCubeBounds
public import SeptopertFamilyWithin.Polynomials

/-!
# The values of signed numbers

`toInt u` is the integer that stands for the signed number `u`, and `toIntVec v` are the three integers for a vector. The program computes the number of a
polynomial (`num`) from `basis`: `affinePoly` is the polynomial of an affine function of the parameters.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube
open scoped Matrix

theorem letNat_true {n : ℕ} {k : ℕ → Bool} (h : letNat n k = true) : ∃ m, m = n ∧ k m = true := ⟨n, rfl, by rwa [letNat_eq] at h⟩

theorem letSigned_eq {α : Type} (u : SignedNat) (k : SignedNat → α) : letSigned u k = k u := by rw [letSigned, letNat_eq, letNat_eq]

theorem letVector_eq {α : Type} (u : SignedVector) (k : SignedVector → α) : letVector u k = k u := by rw [letVector, letSigned_eq, letSigned_eq, letSigned_eq]

/-! ## Signed numbers -/

/-- The integer that a signed number stands for. -/
def toInt (D : SignedNat) : ℤ := (D.plus : ℤ) - D.minus

theorem toInt_add (u v : SignedNat) : toInt (u.add v) = toInt u + toInt v := by
  change ((u.plus + v.plus : ℕ) : ℤ) - ((u.minus + v.minus : ℕ) : ℤ) = _
  unfold toInt; push_cast; ring

theorem toInt_neg (u : SignedNat) : toInt u.neg = -toInt u := by
  change (u.minus : ℤ) - (u.plus : ℤ) = _
  unfold toInt; ring

theorem toInt_zero : toInt .zero = 0 := rfl

theorem toInt_mul (u v : SignedNat) : toInt (u.mul v) = toInt u * toInt v := by
  change ((u.plus * v.plus + u.minus * v.minus : ℕ) : ℤ) - ((u.plus * v.minus + u.minus * v.plus : ℕ) : ℤ) = _
  unfold toInt; push_cast; ring

theorem toInt_ofInt (n : ℤ) : toInt (.ofInt n) = n := by
  change ((n.toNat : ℕ) : ℤ) - (((-n).toNat : ℕ) : ℤ) = n
  omega

theorem toInt_nat (n : ℕ) : toInt ⟨n, 0⟩ = n := by simp [toInt]

theorem toInt_shift (u : SignedNat) (t : ℕ) : toInt (u.shift t) = 2 ^ t * toInt u := by
  change ((u.plus <<< t : ℕ) : ℤ) - ((u.minus <<< t : ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; unfold toInt; push_cast; ring

theorem toInt_sq (u : SignedNat) : (u.sq : ℤ) = toInt u ^ 2 := by
  have h : (u.abs : ℤ) = |toInt u| := by
    simp only [SignedNat.abs, letNat_eq]
    change ((u.plus - u.minus + (u.minus - u.plus) : ℕ) : ℤ) = _
    unfold toInt
    rcases le_total u.plus u.minus with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [SignedNat.sq, letNat_eq]
  change ((u.abs * u.abs : ℕ) : ℤ) = _
  rw [Nat.cast_mul, h, ← sq, sq_abs]

/-! ## Vectors -/

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem map_dotProduct (φ : R →+* S) (u v : Fin 3 → R) : φ (dotProduct u v) = dotProduct (fun i => φ (u i)) fun i => φ (v i) := by simp [Matrix.vec3_dotProduct]

theorem map_crossProduct (φ : R →+* S) (u v : Fin 3 → R) : (fun i => φ (crossProduct u v i)) = crossProduct (fun i => φ (u i)) fun i => φ (v i) := by
  funext i; fin_cases i <;> simp [cross_apply]

end

/-- The integers that a vector stands for. -/
def toIntVec (u : SignedVector) : Fin 3 → ℤ := ![toInt u.x, toInt u.y, toInt u.z]

theorem toIntVec_add (u v : SignedVector) : toIntVec (u.add v) = toIntVec u + toIntVec v := by
  funext i; fin_cases i <;> simp [toIntVec, SignedVector.add, toInt_add]

theorem toIntVec_sub (u v : SignedVector) : toIntVec (u.sub v) = toIntVec u - toIntVec v := by
  funext i; fin_cases i <;> simp [toIntVec, SignedVector.sub, toInt_add, toInt_neg, sub_eq_add_neg]

theorem toIntVec_zero : toIntVec .zero = 0 := by
  funext i; fin_cases i <;> simp [toIntVec, SignedVector.zero, toInt_zero]

theorem toIntVec_smul (a : SignedNat) (u : SignedVector) : toIntVec (.smul a u) = toInt a • toIntVec u := by
  funext i; fin_cases i <;> simp [toIntVec, SignedVector.smul, toInt_mul]

theorem toIntVec_shift (u : SignedVector) (t : ℕ) : toIntVec (u.shift t) = (2 ^ t : ℤ) • toIntVec u := by
  funext i; fin_cases i <;> simp only [toIntVec, SignedVector.shift, toInt_shift, Pi.smul_apply, smul_eq_mul] <;> rfl

theorem toInt_dot (u v : SignedVector) : toInt (u.dot v) = dotProduct (toIntVec u) (toIntVec v) := by
  simp [toIntVec, SignedVector.dot, toInt_add, toInt_mul, add_assoc]

theorem toIntVec_cross (u v : SignedVector) : toIntVec (u.cross v) = crossProduct (toIntVec u) (toIntVec v) := by
  funext i; fin_cases i <;> simp [toIntVec, SignedVector.cross, toInt_add, toInt_mul, toInt_neg, cross_apply, sub_eq_add_neg]

theorem toIntVec_sq (u : SignedVector) : (u.sq : ℤ) = dotProduct (toIntVec u) (toIntVec u) := by
  change ((u.x.sq + u.y.sq + u.z.sq : ℕ) : ℤ) = _
  push_cast
  rw [toInt_sq, toInt_sq, toInt_sq]
  simp [toIntVec]; ring

/-! ## Affine functions of the parameters -/

open MvPolynomial in
/-- The polynomial of degree 1 with the value 1. -/
noncomputable def onePoly : Poly := (X (0, true) + X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) + X (2, false))

open MvPolynomial in
/-- The polynomials of degree 1 with the values `t 0`, `t 1`, `t 2`. -/
noncomputable def paramPoly : Fin 3 → Poly :=
  ![(X (0, true) - X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) + X (2, false)),
    (X (0, true) + X (0, false)) * (X (1, true) - X (1, false)) * (X (2, true) + X (2, false)),
    (X (0, true) + X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) - X (2, false))]

/-- The polynomial of degree 1 with the value `c + x t₀ + y t₁ + z t₂`. -/
noncomputable def affinePoly (c x y z : ℤ) : Poly := (c : Poly) * onePoly + (x : Poly) * paramPoly 0 + (y : Poly) * paramPoly 1 + (z : Poly) * paramPoly 2

theorem value_X (t : Fin 3 → ℝ) (i : Fin 3) (b : Bool) : value t (MvPolynomial.X (i, b)) = if b then (1 + t i) / 2 else (1 - t i) / 2 := by
  simp [value]

theorem num_X (i : Fin 3) (b : Bool) : num (MvPolynomial.X (i, b)) = if b then (2 ^ 176) ^ 4 ^ (i : ℕ) else 1 := by
  simp only [num, MvPolynomial.eval_X]

theorem value_one (t : Fin 3 → ℝ) : value t onePoly = 1 := by
  simp only [onePoly, map_mul, map_add, value_X]; simp; ring

theorem value_affine (t : Fin 3 → ℝ) (c x y z : ℤ) : value t (affinePoly c x y z) = c + x * t 0 + y * t 1 + z * t 2 := by
  simp only [affinePoly, paramPoly, onePoly, map_mul, map_add, map_sub, map_intCast, value_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp; ring

open MvPolynomial in
theorem bounded_affine {c x y z B : ℤ} (h : |c| + |x| + |y| + |z| ≤ B) : Bounded 1 (8 * B) (affinePoly c x y z) := by
  have e : affinePoly c x y z = ∑ a : Bool, ∑ b : Bool, ∑ d : Bool, MvPolynomial.monomial
      (Finsupp.single ((0, a) : Fin 3 × Bool) 1 + Finsupp.single (1, b) 1 + Finsupp.single (2, d) 1)
      (c + (if a then x else -x) + (if b then y else -y) + (if d then z else -z)) := by
    simp only [Fintype.sum_bool, monomial_add_single, ← C_mul_X_pow_eq_monomial, affinePoly, onePoly, paramPoly, map_add, Int.cast_neg, Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Matrix.cons_val, ite_true, Bool.false_eq_true, ite_false, pow_one, eq_intCast]
    ring
  rw [e]
  refine (Bounded.sum (c := fun _ => ∑ _ : Bool, ∑ _ : Bool, B) fun a _ => .sum fun b _ => .sum fun d _ => (Bounded.monomial fun i => ?_).mono ?_).mono
    (by simp; linarith)
  · fin_cases i <;> cases a <;> cases b <;> cases d <;> simp
  · refine le_trans ?_ h
    have flip : ∀ (s : Bool) (v : ℤ), |if s then v else -v| = |v| := fun s v => by cases s <;> simp
    rw [← flip a x, ← flip b y, ← flip d z]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)

/-- The polynomial of an affine function. -/
noncomputable def Affine.poly (u : Affine) : Poly := affinePoly (toInt u.const) (toInt u.x) (toInt u.y) (toInt u.z)

set_option exponentiation.threshold 3000 in
theorem toInt_basis : toInt basis.one = num onePoly ∧ toInt basis.x = num (paramPoly 0) ∧ toInt basis.y = num (paramPoly 1) ∧ toInt basis.z = num
    (paramPoly 2) := by
  have h1 : (2 : ℕ) ^ 704 = (2 ^ 176) ^ 4 := by rw [← pow_mul]
  have h2 : (2 : ℕ) ^ 2816 = (2 ^ 176) ^ 16 := by rw [← pow_mul]
  unfold basis
  rw [h1, h2]
  simp only [toInt]
  generalize e : (2 : ℕ) ^ 176 = B
  have e' : (2 : ℤ) ^ 176 = B := by exact_mod_cast e
  simp only [onePoly, paramPoly, map_mul, map_add, map_sub, num_X, e', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

theorem basis_one : (basis.one.plus : ℤ) = num onePoly := toInt_basis.1 ▸ (sub_zero _).symm

theorem toInt_num (u : Affine) : toInt (u.num basis) = num u.poly := by
  obtain ⟨h0, h1, h2, h3⟩ := toInt_basis
  simp only [Affine.num, toInt_add, toInt_mul, h0, h1, h2, h3, Affine.poly, affinePoly, map_add, map_mul, map_intCast, Int.cast_id]

end NearSept.Within
