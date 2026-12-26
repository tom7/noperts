module

public import MathlibSubset
public import MinimalityExtra.FamilyCubeBounds
public import SeptopertFamilyWithin.Poly

/-!
# The values of the numbers of the checker

`zz u` is the integer that stands for the signed number `u`, and `z3 v` are the three integers for a vector.  The polynomials of the checker are `num P` for the
affine functions `aff` of the parameters, and products of them.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-! ## The order of evaluation -/

theorem fN_true {n : ℕ} {k : ℕ → Bool} (h : fN n k = true) : ∃ m, m = n ∧ k m = true := ⟨n, rfl, by rwa [fN_eq] at h⟩

theorem fD_eq {α : Type} (u : Df) (k : Df → α) : fD u k = k u := by rw [fD, fN_eq, fN_eq]

theorem fD3_eq {α : Type} (u : D3) (k : D3 → α) : fD3 u k = k u := by rw [fD3, fD_eq, fD_eq, fD_eq]

/-! ## Signed numbers -/

/-- The value of a difference. -/
def zz (D : Df) : ℤ := (D.p : ℤ) - D.m

theorem zz_add (u v : Df) : zz (u.add v) = zz u + zz v := by
  change ((u.p + v.p : ℕ) : ℤ) - ((u.m + v.m : ℕ) : ℤ) = _
  unfold zz; push_cast; ring

theorem zz_neg (u : Df) : zz u.neg = -zz u := by
  change (u.m : ℤ) - (u.p : ℤ) = _
  unfold zz; ring

theorem zz_zero : zz .zero = 0 := rfl

theorem zz_mul (u v : Df) : zz (u.mul v) = zz u * zz v := by
  change ((u.p * v.p + u.m * v.m : ℕ) : ℤ) - ((u.p * v.m + u.m * v.p : ℕ) : ℤ) = _
  unfold zz; push_cast; ring

theorem zz_ofInt (n : ℤ) : zz (.ofInt n) = n := by
  change ((n.toNat : ℕ) : ℤ) - (((-n).toNat : ℕ) : ℤ) = n
  omega

theorem zz_nat (n : ℕ) : zz ⟨n, 0⟩ = n := by simp [zz]

theorem zz_at (u : Df) (t : ℕ) : zz (u.at t) = 2 ^ t * zz u := by
  change ((u.p <<< t : ℕ) : ℤ) - ((u.m <<< t : ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; unfold zz; push_cast; ring

theorem zz_sq (u : Df) : (u.sq : ℤ) = zz u ^ 2 := by
  have h : (u.abs : ℤ) = |zz u| := by
    simp only [Df.abs, fN_eq]
    change ((u.p - u.m + (u.m - u.p) : ℕ) : ℤ) = _
    unfold zz
    rcases le_total u.p u.m with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [Df.sq, fN_eq]
  change ((u.abs * u.abs : ℕ) : ℤ) = _
  rw [Nat.cast_mul, h, ← sq, sq_abs]

/-! ## Vectors -/

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- The cross product. -/
def crs (u v : Fin 3 → R) : Fin 3 → R := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The inner product. -/
def dt (u v : Fin 3 → R) : R := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem map_dt (φ : R →+* S) (u v : Fin 3 → R) : φ (dt u v) = dt (fun i => φ (u i)) fun i => φ (v i) := by simp [dt]

theorem map_crs (φ : R →+* S) (u v : Fin 3 → R) : (fun i => φ (crs u v i)) = crs (fun i => φ (u i)) fun i => φ (v i) := by
  funext i; fin_cases i <;> simp [crs]

end

/-- The values of a vector. -/
def z3 (u : D3) : Fin 3 → ℤ := ![zz u.x, zz u.y, zz u.z]

theorem z3_add (u v : D3) : z3 (u.add v) = z3 u + z3 v := by
  funext i; fin_cases i <;> simp [z3, D3.add, zz_add]

theorem z3_sub (u v : D3) : z3 (u.sub v) = z3 u - z3 v := by
  funext i; fin_cases i <;> simp [z3, D3.sub, zz_add, zz_neg, sub_eq_add_neg]

theorem z3_zero : z3 .zero = 0 := by
  funext i; fin_cases i <;> simp [z3, D3.zero, zz_zero]

theorem z3_smul (a : Df) (u : D3) : z3 (.smul a u) = zz a • z3 u := by
  funext i; fin_cases i <;> simp [z3, D3.smul, zz_mul]

theorem z3_at (u : D3) (t : ℕ) : z3 (u.at t) = (2 ^ t : ℤ) • z3 u := by
  funext i; fin_cases i <;> simp only [z3, D3.at, zz_at, Pi.smul_apply, smul_eq_mul] <;> rfl

theorem zz_dot (u v : D3) : zz (u.dot v) = dt (z3 u) (z3 v) := by simp [z3, D3.dot, zz_add, zz_mul, dt]

theorem z3_cross (u v : D3) : z3 (u.cross v) = crs (z3 u) (z3 v) := by
  funext i; fin_cases i <;> simp [z3, D3.cross, zz_add, zz_mul, zz_neg, crs, sub_eq_add_neg]

theorem z3_sq (u : D3) : (u.sq : ℤ) = dt (z3 u) (z3 u) := by
  change ((u.x.sq + u.y.sq + u.z.sq : ℕ) : ℤ) = _
  push_cast
  rw [zz_sq, zz_sq, zz_sq]
  simp [z3, dt]; ring

/-! ## Roots -/

theorem le_newton (n : ℕ) {g : ℕ} (hg : 0 < g) : n ≤ (((g.add (n.div g)).div 2).add 1) ^ 2 := by
  change n ≤ ((g + n / g) / 2 + 1) ^ 2
  have h1 : n < g * (n / g + 1) := Nat.lt_mul_div_succ n hg
  have h2 : g + (n / g + 1) ≤ 2 * ((g + n / g) / 2 + 1) := by omega
  generalize n / g + 1 = q at *
  generalize (g + n / g) / 2 + 1 = r at *
  nlinarith [sq_nonneg ((g : ℤ) - q), Nat.mul_self_le_mul_self h2, four_mul_le_sq_add g q]

theorem le_rootUp (n : ℕ) : n ≤ rootUp n ^ 2 := by
  simp only [rootUp, fN_eq]
  exact le_newton n (Nat.succ_pos _)

/-! ## Affine functions of the parameters -/

open MvPolynomial in
/-- The polynomial of degree 1 with the value 1. -/
noncomputable def one : Pol := (X (0, true) + X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) + X (2, false))

open MvPolynomial in
/-- The polynomials of degree 1 with the values `t 0`, `t 1`, `t 2`. -/
noncomputable def par : Fin 3 → Pol :=
  ![(X (0, true) - X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) + X (2, false)),
    (X (0, true) + X (0, false)) * (X (1, true) - X (1, false)) * (X (2, true) + X (2, false)),
    (X (0, true) + X (0, false)) * (X (1, true) + X (1, false)) * (X (2, true) - X (2, false))]

/-- The polynomial of degree 1 with the value `c + x t₀ + y t₁ + z t₂`. -/
noncomputable def aff (c x y z : ℤ) : Pol := (c : Pol) * one + (x : Pol) * par 0 + (y : Pol) * par 1 + (z : Pol) * par 2

theorem val_X (t : Fin 3 → ℝ) (i : Fin 3) (b : Bool) : val t (MvPolynomial.X (i, b)) = if b then (1 + t i) / 2 else (1 - t i) / 2 := by
  simp [val]

theorem num_X (i : Fin 3) (b : Bool) : num (MvPolynomial.X (i, b)) = if b then (2 ^ 176) ^ 4 ^ (i : ℕ) else 1 := by
  simp only [num, MvPolynomial.eval_X]

theorem val_one (t : Fin 3 → ℝ) : val t one = 1 := by
  simp only [one, map_mul, map_add, val_X]; simp; ring

theorem val_aff (t : Fin 3 → ℝ) (c x y z : ℤ) : val t (aff c x y z) = c + x * t 0 + y * t 1 + z * t 2 := by
  simp only [aff, par, one, map_mul, map_add, map_sub, map_intCast, val_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp; ring

open MvPolynomial in
theorem bd_aff {c x y z B : ℤ} (h : |c| + |x| + |y| + |z| ≤ B) : Bd 1 (8 * B) (aff c x y z) := by
  have e : aff c x y z = ∑ a : Bool, ∑ b : Bool, ∑ d : Bool, MvPolynomial.monomial
      (Finsupp.single ((0, a) : Fin 3 × Bool) 1 + Finsupp.single (1, b) 1 + Finsupp.single (2, d) 1)
      (c + (if a then x else -x) + (if b then y else -y) + (if d then z else -z)) := by
    simp only [Fintype.sum_bool, monomial_add_single, ← C_mul_X_pow_eq_monomial, aff, one, par, map_add, Int.cast_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, ite_true, Bool.false_eq_true, ite_false, pow_one, eq_intCast]
    ring
  rw [e]
  refine (Bd.sum (c := fun _ => ∑ _ : Bool, ∑ _ : Bool, B) fun a _ => .sum fun b _ => .sum fun d _ => (Bd.monomial fun i => ?_).mono ?_).mono (by simp; linarith)
  · fin_cases i <;> cases a <;> cases b <;> cases d <;> simp
  · refine le_trans ?_ h
    have flip : ∀ (s : Bool) (v : ℤ), |if s then v else -v| = |v| := fun s v => by cases s <;> simp
    rw [← flip a x, ← flip b y, ← flip d z]
    exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)

/-- The polynomial of an affine function of the checker. -/
noncomputable def Af.pol (u : Af) : Pol := aff (zz u.c) (zz u.x) (zz u.y) (zz u.z)

set_option exponentiation.threshold 3000 in
theorem zz_bas : zz bas.o = num one ∧ zz bas.x = num (par 0) ∧ zz bas.y = num (par 1) ∧ zz bas.z = num (par 2) := by
  have h1 : (2 : ℕ) ^ 704 = (2 ^ 176) ^ 4 := by rw [← pow_mul]
  have h2 : (2 : ℕ) ^ 2816 = (2 ^ 176) ^ 16 := by rw [← pow_mul]
  unfold bas
  rw [h1, h2]
  simp only [zz]
  generalize e : (2 : ℕ) ^ 176 = B
  have e' : (2 : ℤ) ^ 176 = B := by exact_mod_cast e
  simp only [one, par, map_mul, map_add, map_sub, num_X, e', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

theorem bas_o : (bas.o.p : ℤ) = num one := zz_bas.1 ▸ (sub_zero _).symm

theorem zz_pack (u : Af) : zz (u.pack bas) = num u.pol := by
  obtain ⟨h0, h1, h2, h3⟩ := zz_bas
  simp only [Af.pack, zz_add, zz_mul, h0, h1, h2, h3, Af.pol, aff, map_add, map_mul, map_intCast, Int.cast_id]

end NearSept.Within
