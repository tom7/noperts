module

public import MinimalityExtra.KroneckerSign
public import Mathlib.Tactic

/-!
# A fast checker for positivity certificates of polynomials

**What is proved.**  Let `T` and `g₁, ..., gₛ` be polynomials in `x₀, x₁, ...` with integer coefficients, let
`m₁, ..., mₛ` be polynomials with natural coefficients, and let `n` be a natural number.  If all coefficients of
`(n + 1) * T - ∑ mⱼ * gⱼ` are nonnegative, then `0 ≤ T` at every point with nonnegative coordinates
at which all `gⱼ` are nonnegative (`nonneg_of_check`).  Such multipliers `mⱼ` are found by linear programming.

**Format.**
* `T` and the `gⱼ` are expressions of the type `PE`: variables `X i`, `1`, natural numbers `PE.nat n`, `+`, `-`,
  `*` and powers `PE.pow a n`.  They do not have to be expanded; a subexpression that has a name (a definition) is
  evaluated only once.
* A certificate `Cert` is a list of pairs `(gⱼ, mⱼ)`.  The multiplier `mⱼ` is a list of pairs `(code, coefficient)`,
  and the monomial `x₀ ^ e₀ * x₁ ^ e₁ * ...` has the code `e₀ + r * e₁ + r ^ 2 * e₂ + ...`.  The monomials should be
  sorted by their codes (this is only important for the speed).
* `check r d b T n c = true` is the test.  Here `r` is the base of the codes; `d` is a list with a bound for the
  degree in each variable (its length is the number of variables), valid for `T` and for all products `mⱼ * gⱼ`; and
  `b` is a number of bits, such that the coefficients are less than `2 ^ (b - 1)`.  The bounds for the
  degrees and coefficients are calculated from the expressions without cancellation.
  If `d` or `b` is too small, the test fails.

There is a small example at the end of the file.

**Method.**  No polynomial is expanded.  The variables are replaced by powers of `2 ^ b`, such that different monomials
in the box `d` become different powers (Kronecker substitution).  Then the polynomial becomes one integer `V`, with
the coefficients as its digits, and the signs of all coefficients are tested by one bitwise conjunction.  The kernel
does this with a few hundred operations with large natural numbers.  `V` has `b * ∏ (dᵢ + 1)` bits; some millions
of bits take about a second.
-/

@[expose] public section

namespace PosCert

open MvPolynomial KroneckerSign

/-! ### Expressions -/

/-- Polynomial expressions. -/
inductive PE where
  | X (i : ℕ) : PE
  | one : PE
  | nat (n : ℕ) : PE
  | add (a b : PE) : PE
  | sub (a b : PE) : PE
  | mul (a b : PE) : PE
  | pow (a : PE) (n : ℕ) : PE

namespace PE

instance : Add PE := ⟨add⟩
instance : Sub PE := ⟨sub⟩
instance : Mul PE := ⟨mul⟩
instance : One PE := ⟨one⟩

/-- The value of an expression at the point `x₀, x₁, ...`. -/
def eval (xs : List ℝ) : PE → ℝ
  | X i => xs.getD i 0
  | one => 1
  | nat n => n
  | add a b => a.eval xs + b.eval xs
  | sub a b => a.eval xs - b.eval xs
  | mul a b => a.eval xs * b.eval xs
  | pow a n => a.eval xs ^ n

@[simp] theorem eval_add (xs a b) : (a + b : PE).eval xs = a.eval xs + b.eval xs := rfl
@[simp] theorem eval_sub (xs a b) : (a - b : PE).eval xs = a.eval xs - b.eval xs := rfl
@[simp] theorem eval_one (xs) : (1 : PE).eval xs = 1 := rfl
@[simp] theorem eval_mul (xs a b) : (a * b : PE).eval xs = a.eval xs * b.eval xs := rfl

end PE

/-- A certificate: generators with their multipliers. -/
abbrev Cert := List (PE × List (ℕ × ℕ))

/-- All generators are nonnegative at the point. -/
def Good (xs : List ℝ) : Cert → Prop
  | [] => True
  | (g, _) :: t => 0 ≤ g.eval xs ∧ Good xs t

/-! ### The calculation

The definitions use recursors and the functions `Nat.add`, `Nat.mul`, ... directly, since the kernel evaluates them. -/

/-- An integer, given by its sign and its absolute value. -/
inductive Sg where
  | p (n : ℕ) : Sg
  | m (n : ℕ) : Sg

namespace Sg

/-- The integer. -/
def val : Sg → ℤ
  | p n => n
  | m n => -n

/-- The difference of two natural numbers. -/
noncomputable def diff (x y : ℕ) : Sg := cond (Nat.ble y x) (p (Nat.sub x y)) (m (Nat.sub y x))

/-- The sum. -/
noncomputable def add (a b : Sg) : Sg :=
  Sg.rec (fun x => Sg.rec (fun y => p (Nat.add x y)) (fun y => diff x y) b)
    (fun x => Sg.rec (fun y => diff y x) (fun y => m (Nat.add x y)) b) a

/-- The negative. -/
noncomputable def neg (a : Sg) : Sg := Sg.rec m p a

/-- The product. -/
noncomputable def mul (a b : Sg) : Sg :=
  Sg.rec (fun x => Sg.rec (fun y => p (Nat.mul x y)) (fun y => m (Nat.mul x y)) b)
    (fun x => Sg.rec (fun y => m (Nat.mul x y)) (fun y => p (Nat.mul x y)) b) a

/-- Multiplication by `2 ^ s`. -/
noncomputable def shl (s : ℕ) (a : Sg) : Sg := Sg.rec (fun x => p (Nat.shiftLeft x s)) (fun x => m (Nat.shiftLeft x s)) a

/-- The power. -/
noncomputable def pow (a : Sg) (n : ℕ) : Sg := Nat.rec (p 1) (fun _ ih => ih.mul a) n

theorem val_diff (x y : ℕ) : (diff x y).val = x - y := by
  unfold diff
  cases h : Nat.ble y x
  · have : ¬ y ≤ x := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    change -((y - x : ℕ) : ℤ) = _
    omega
  · have := Nat.le_of_ble_eq_true h
    change ((x - y : ℕ) : ℤ) = _
    omega

theorem val_add (a b : Sg) : (add a b).val = a.val + b.val := by
  cases a <;> cases b
  · exact Int.natCast_add _ _
  · exact val_diff _ _
  · exact (val_diff _ _).trans (by simp only [val]; ring)
  · change -((_ + _ : ℕ) : ℤ) = _
    simp only [val]; push_cast; ring

theorem val_neg (a : Sg) : (neg a).val = -a.val := by
  cases a
  · rfl
  · exact (neg_neg _).symm

theorem val_mul (a b : Sg) : (mul a b).val = a.val * b.val := by
  cases a <;> cases b
  · exact Int.natCast_mul _ _
  · change -((_ * _ : ℕ) : ℤ) = _
    simp only [val]; push_cast; ring
  · change -((_ * _ : ℕ) : ℤ) = _
    simp only [val]; push_cast; ring
  · change ((_ * _ : ℕ) : ℤ) = _
    simp only [val]; push_cast; ring

theorem val_shl (s : ℕ) (a : Sg) : (shl s a).val = a.val * 2 ^ s := by
  cases a
  · change ((_ <<< s : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq]; simp only [val]; push_cast; ring
  · change -((_ <<< s : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq]; simp only [val]; push_cast; ring

theorem val_pow (a : Sg) (n : ℕ) : (pow a n).val = a.val ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact Nat.cast_one
  | succ n ih => rw [pow_succ, ← ih]; exact val_mul _ _

end Sg

/-- The weights of the variables: `1`, `d₀ + 1`, `(d₀ + 1) (d₁ + 1)`, ... -/
noncomputable def wt (d : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih i => Nat.rec 1 (fun j _ => Nat.mul (Nat.succ a) (ih j)) i) d

/-- The number of monomials in the box. -/
noncomputable def size (d : List ℕ) : ℕ := List.rec 1 (fun a _ ih => Nat.mul (Nat.succ a) ih) d

/-- The place of the monomial with the code `k`. -/
noncomputable def place (r : ℕ) (d : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun a _ ih k => Nat.add (Nat.mod k r) (Nat.mul (Nat.succ a) (ih (Nat.div k r)))) d

namespace PE

/-- The value at the powers of the base `2 ^ b`. -/
noncomputable def val (b : ℕ) (d : List ℕ) (e : PE) : Sg :=
  PE.rec (fun i => .p (Nat.shiftLeft 1 (Nat.mul b (wt d i)))) (.p 1) (fun n => .p n) (fun _ _ a b => a.add b)
    (fun _ _ a b => a.add b.neg) (fun _ _ a b => a.mul b) (fun _ n a => a.pow n) e

/-- A bound for the sum of the absolute values of the coefficients. -/
noncomputable def norm (e : PE) : ℕ :=
  PE.rec (fun _ => 1) 1 (fun n => n) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.add a b)
    (fun _ _ a b => Nat.mul a b) (fun _ n a => Nat.pow a n) e

/-- A bound for the degree in the variable `x i`. -/
noncomputable def deg (i : ℕ) (e : PE) : ℕ :=
  PE.rec (fun j => cond (Nat.beq j i) 1 0) 0 (fun _ => 0) (fun _ _ a b => cond (Nat.ble a b) b a)
    (fun _ _ a b => cond (Nat.ble a b) b a) (fun _ _ a b => Nat.add a b) (fun _ n a => Nat.mul n a) e

/-- All variables are among the first `n` ones. -/
noncomputable def wf (n : ℕ) (e : PE) : Bool :=
  PE.rec (fun i => Nat.blt i n) true (fun _ => true) (fun _ _ a b => cond a b false) (fun _ _ a b => cond a b false)
    (fun _ _ a b => cond a b false) (fun _ _ a => a) e

end PE

/-- What remains of the box `d` after multiplication by `g`; the first variable of `d` has the number `i`. A variable whose degree
is too large gives `none`. -/
noncomputable def rest (g : PE) (d : List ℕ) : ℕ → Option (List ℕ) :=
  List.rec (fun _ => some []) (fun a _ ih i => cond (Nat.ble (g.deg i) a)
    (Option.rec none (fun l => some (Nat.sub a (g.deg i) :: l)) (ih (Nat.succ i))) none) d

/-- The exponents in the code `k` are at most those in `s`. -/
noncomputable def inBox (r : ℕ) (s : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun a _ ih k => cond (Nat.ble (Nat.mod k r) a) (ih (Nat.div k r)) false) s

/-- All monomials of a multiplier are in the box `s`. -/
noncomputable def allIn (r : ℕ) (s : List ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec true (fun a _ ih => cond (inBox r s a.1) ih false) l

/-- The sum of the coefficients of a multiplier. -/
noncomputable def csum (l : List (ℕ × ℕ)) : ℕ := List.rec 0 (fun a _ ih => Nat.add a.2 ih) l

/-- The sum of `v` at the place `p` and `w` at the place `q`, as one number `u` at a place `s`, given to the continuation `K`. -/
noncomputable def merge {R : Type} (b p v q w : ℕ) (K : ℕ → ℕ → R) : R :=
  cond (Nat.ble p q) (K p (Nat.add v (Nat.shiftLeft w (Nat.mul b (Nat.sub q p)))))
    (K q (Nat.add w (Nat.shiftLeft v (Nat.mul b (Nat.sub p q)))))

/-- The sum of the first `2 ^ n` terms of a multiplier at the powers of the base `2 ^ b`, by bisection.  The result is
given to the continuation `K` as a number `v` at a place `p`, together with the remaining terms. -/
noncomputable def bisect {R : Type} (b r : ℕ) (d : List ℕ) (n : ℕ) :
    List (ℕ × ℕ) → (ℕ → ℕ → List (ℕ × ℕ) → R) → R :=
  Nat.rec (fun l K => List.rec (K 0 0 []) (fun a t _ => K (place r d a.1) a.2 t) l)
    (fun _ ih l K => ih l fun p v t => List.rec (K p v [])
      (fun a t' _ => ih (a :: t') fun q w t'' => merge b p v q w fun s u => K s u t'') t) n

/-- The sum of the terms of a multiplier, one by one. -/
noncomputable def lsum (b r : ℕ) (d : List ℕ) (l : List (ℕ × ℕ)) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.shiftLeft a.2 (Nat.mul b (place r d a.1))) ih) l

/-- The product of the number `g` with the value of a multiplier.  The first `2 ^ 24` terms are added by bisection, the
others one by one. -/
noncomputable def term (b r : ℕ) (d : List ℕ) (g : Sg) (l : List (ℕ × ℕ)) : Sg :=
  bisect b r d 24 l fun p v t => ((g.mul (.p v)).shl (Nat.mul b p)).add (g.mul (.p (lsum b r d t)))

/-- The value of `∑ m * g`. -/
noncomputable def total (b r : ℕ) (d : List ℕ) (c : Cert) : Sg :=
  List.rec (.p 0) (fun a _ ih => (term b r d (a.1.val b d) a.2).add ih) c

/-- A bound for the coefficients of `∑ m * g`. -/
noncomputable def tnorm (c : Cert) : ℕ :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.mul a.1.norm (csum a.2)) ih) c

/-- The products `m * g` are in the box `d`. -/
noncomputable def boxes (r : ℕ) (d : List ℕ) (c : Cert) : Bool :=
  List.rec true (fun a _ ih => cond (a.1.wf d.length)
    (cond (Option.rec false (fun s => allIn r s a.2) (rest a.1 d 0)) ih false) false) c

/-- The integer is nonnegative, and none of its `L` digits in the base `2 ^ b` has its highest bit. -/
noncomputable def digits (b L : ℕ) (v : Sg) : Bool :=
  Sg.rec (fun V => cond (Nat.blt V (Nat.pow (Nat.pow 2 b) L))
    (Nat.beq (Nat.land V (Nat.mul (Nat.pow 2 (Nat.sub b 1))
      (Nat.div (Nat.sub (Nat.pow (Nat.pow 2 b) L) 1) (Nat.sub (Nat.pow 2 b) 1)))) 0) false) (fun _ => false) v

/-- The test of a certificate for `0 ≤ T`; `n + 1` is the common denominator of the multipliers. The format is
explained at the beginning of the file. -/
noncomputable def check (r : ℕ) (d : List ℕ) (b : ℕ) (T : PE) (n : ℕ) (c : Cert) : Bool :=
  cond (Nat.blt 0 b) (cond (T.wf d.length) (cond (Option.rec false (fun _ => true) (rest T d 0))
    (cond (Nat.blt (Nat.add (Nat.mul T.norm (Nat.succ n)) (tnorm c)) (Nat.pow 2 (Nat.sub b 1))) (cond (boxes r d c)
      (digits b (size d) (((T.val b d).mul (.p (Nat.succ n))).add (total b r d c).neg))
      false) false) false) false) false

/-! ### Correctness -/

theorem getD_eq_get {α : Type} {l : List α} {i : ℕ} (h : i < l.length) {a : α} : l.getD i a = l.get ⟨i, h⟩ := by
  simp [List.getD, h]

theorem cond_true {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a
  · cases h
  · exact ⟨rfl, h⟩

/-- The real number `a` is the value at `ρ` of a polynomial with integer coefficients, with degrees at most `e i`, whose
value at the powers `B ^ w i` is `z`.  The sum of the absolute values of its coefficients is at most `N`. -/
def BoxRep {k : ℕ} (w : Fin k → ℕ) (B : ℕ) (ρ : Fin k → ℝ) (e : Fin k → ℕ) (a : ℝ) (z : ℤ) (N : ℕ) : Prop :=
  ∃ p P : MvPolynomial (Fin k) ℤ, (∀ i, p.degreeOf i ≤ e i) ∧ (∀ m, |p.coeff m| ≤ P.coeff m) ∧
    MvPolynomial.eval (fun _ => 1) P = (N : ℤ) ∧ MvPolynomial.eval (fun i => (B : ℤ) ^ w i) p = z ∧ aeval ρ p = a

section rep

variable {k : ℕ} {w : Fin k → ℕ} {B : ℕ} {ρ : Fin k → ℝ} {e e' : Fin k → ℕ} {a a' : ℝ} {z z' : ℤ} {N N' : ℕ}

theorem BoxRep.mono (h : BoxRep w B ρ e a z N) (he : ∀ i, e i ≤ e' i) : BoxRep w B ρ e' a z N := by
  obtain ⟨p, P, h1, h⟩ := h
  exact ⟨p, P, fun i => (h1 i).trans (he i), h⟩

theorem BoxRep.monomial (m : Fin k →₀ ℕ) (c : ℕ) :
    BoxRep w B ρ m (c * ∏ i, ρ i ^ m i) (c * (B : ℤ) ^ ∑ i, m i * w i) c := by
  classical
  refine ⟨MvPolynomial.monomial m c, MvPolynomial.monomial m c, fun i => ?_, fun m' => ?_, ?_, ?_, ?_⟩
  · refine degreeOf_le_iff.2 fun m' hm' => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset hm')]
  · rw [coeff_monomial]; split_ifs <;> simp
  · simp [eval_monomial]
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm (w _)]
  · rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]; simp

theorem BoxRep.nat (c : ℕ) : BoxRep w B ρ (fun _ => 0) c c c := by
  have h := BoxRep.monomial (w := w) (B := B) (ρ := ρ) 0 c
  simp only [FunLike.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, zero_mul, Finset.sum_const_zero] at h
  exact h

theorem BoxRep.zero : BoxRep w B ρ e 0 0 0 := by
  have h := BoxRep.nat (w := w) (B := B) (ρ := ρ) 0
  rw [Nat.cast_zero, Nat.cast_zero] at h
  exact h.mono fun i => Nat.zero_le _

theorem BoxRep.var (i : Fin k) : BoxRep w B ρ (fun j => if i = j then 1 else 0) (ρ i) ((B : ℤ) ^ w i) 1 := by
  classical
  have h := BoxRep.monomial (w := w) (B := B) (ρ := ρ) (Finsupp.single i 1) 1
  have e1 : ∏ j, ρ j ^ (Finsupp.single i 1 : Fin k →₀ ℕ) j = ρ i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  have e2 : ∑ j, (Finsupp.single i 1 : Fin k →₀ ℕ) j * w j = w i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]; simp
  rw [e1, e2, Nat.cast_one, Nat.cast_one, one_mul, one_mul] at h
  exact h.mono fun j => le_of_eq (by simp [Finsupp.single_apply, eq_comm])

theorem BoxRep.neg (h : BoxRep w B ρ e a z N) : BoxRep w B ρ e (-a) (-z) N := by
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨-p, P, fun i => ?_, fun m => ?_, h3, by simp [h4], by simp [h5]⟩
  · rw [degreeOf_neg]; exact h1 i
  · rw [show (-p).coeff m = -p.coeff m by simp, abs_neg]; exact h2 m

theorem BoxRep.add (h : BoxRep w B ρ e a z N) (h' : BoxRep w B ρ e' a' z' N') :
    BoxRep w B ρ (fun i => max (e i) (e' i)) (a + a') (z + z') (N + N') := by
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨q, Q, k1, k2, k3, k4, k5⟩ := h'
  refine ⟨p + q, P + Q, fun i => (degreeOf_add_le _ _ _).trans (max_le_max (h1 i) (k1 i)), fun m => ?_,
    by simp [h3, k3], by simp [h4, k4], by simp [h5, k5]⟩
  rw [show (p + q).coeff m = p.coeff m + q.coeff m by simp, show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]; exact (abs_add_le _ _).trans (add_le_add (h2 m) (k2 m))

theorem BoxRep.mul (h : BoxRep w B ρ e a z N) (h' : BoxRep w B ρ e' a' z' N') :
    BoxRep w B ρ (fun i => e i + e' i) (a * a') (z * z') (N * N') := by
  classical
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨q, Q, k1, k2, k3, k4, k5⟩ := h'
  refine ⟨p * q, P * Q, fun i => (degreeOf_mul_le _ _ _).trans (add_le_add (h1 i) (k1 i)), fun m => ?_,
    by simp [h3, k3], by simp [h4, k4], by simp [h5, k5]⟩
  rw [coeff_mul, coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [abs_mul]; exact mul_le_mul (h2 _) (k2 _) (abs_nonneg _) ((abs_nonneg _).trans (h2 _))

theorem BoxRep.pow (h : BoxRep w B ρ e a z N) (n : ℕ) : BoxRep w B ρ (fun i => n * e i) (a ^ n) (z ^ n) (N ^ n) := by
  induction n with
  | zero => simpa using BoxRep.nat (w := w) (B := B) (ρ := ρ) 1
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    exact (ih.mul h).mono fun i => by rw [Nat.succ_mul]

/-- If different monomials in the box have different places and all digits of the value are less than half of the
base, then the number is not negative. -/
theorem BoxRep.nonneg {b V : ℕ} (hb : 0 < b)
    (hs : ∀ m m' : Fin k →₀ ℕ, (∀ i, m i ≤ e i) → (∀ i, m' i ≤ e i) → ∑ i, m i * w i = ∑ i, m' i * w i → m = m')
    (h : BoxRep w (2 ^ b) ρ e a (V : ℤ) N) (hN : N < 2 ^ (b - 1)) (hV : SmallDigits b V) (hρ : ∀ i, 0 ≤ ρ i) : 0 ≤ a := by
  classical
  obtain ⟨p, P, h1, h2, h3, h4, h5⟩ := h
  have hB : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
  let f : (Fin k →₀ ℕ) → ℕ := fun m => ∑ i, m i * w i
  let q : Polynomial ℤ := ∑ m ∈ p.support, Polynomial.monomial (f m) (p.coeff m)
  have hw : ∀ m ∈ p.support, ∀ i, m i ≤ e i := fun m hm i => degreeOf_le_iff.1 (h1 i) m hm
  have hq : ∀ m ∈ p.support, q.coeff (f m) = p.coeff m := by
    intro m hm
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_eq_single m (fun m' hm' hne => ite_eq_right fun he => hne (hs _ _ (hw _ hm') (hw _ hm) he.symm))
      (fun h => absurd hm h), ite_eq_left rfl]
  have hP : ∀ m, 0 ≤ P.coeff m := fun m => (abs_nonneg _).trans (h2 m)
  have hle : ∀ m, P.coeff m ≤ N := by
    intro m
    rw [← h3, eval_eq']
    by_cases hm : m ∈ P.support
    · have := Finset.single_le_sum (f := fun m => P.coeff m * ∏ i, (1 : ℤ) ^ m i) (fun m _ => by simpa using hP m) hm
      simpa using this
    · rw [notMem_support_iff.1 hm]; exact Finset.sum_nonneg fun m _ => by simpa using hP m
  have hsmall : ∀ j, |q.coeff j| < ((2 ^ (b - 1) : ℕ) : ℤ) := by
    intro j
    by_cases hj : ∃ m ∈ p.support, f m = j
    · obtain ⟨m, hm, rfl⟩ := hj
      rw [hq m hm]
      exact ((h2 m).trans (hle m)).trans_lt (by exact_mod_cast hN)
    · have : q.coeff j = 0 := by
        simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
        exact Finset.sum_eq_zero fun m hm => ite_eq_right fun h => hj ⟨m, hm, h.symm⟩
      rw [this]; simp
  have he : q.eval ((2 * 2 ^ (b - 1) : ℕ) : ℤ) = V := by
    rw [← h4, eval_eq', ← hB]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [f, ← pow_mul, Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [← h5, aeval_def, eval₂_eq']
  refine Finset.sum_nonneg fun m hm => mul_nonneg ?_ (Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _)
  have := coeff_eq_digit (by positivity) (f m) q V hsmall he fun j => by rw [← hB, ← pow_mul]; exact hV j
  rw [← hq m hm, this]; exact Int.cast_nonneg (Int.natCast_nonneg _)

end rep

/-- Different monomials in the box have different places. -/
theorem wt_inj : ∀ (d : List ℕ) (m m' : Fin d.length → ℕ), (∀ i, m i ≤ d.get i) → (∀ i, m' i ≤ d.get i) →
    ∑ i, m i * wt d i = ∑ i, m' i * wt d i → m = m' := by
  intro d
  induction d with
  | nil => intro m m' _ _ _; funext i; exact i.elim0
  | cons a d ih =>
    intro m m' h h' e
    have key : ∀ m : Fin (a :: d).length → ℕ, ∑ i, m i * wt (a :: d) i = m 0 + (a + 1) * ∑ i : Fin d.length, m i.succ * wt d i := by
      intro m
      refine (Fin.sum_univ_succ (n := d.length) fun i => m i * wt (a :: d) i).trans ?_
      rw [Finset.mul_sum]
      congr 1
      · exact mul_one _
      · refine Finset.sum_congr rfl fun i _ => ?_
        change m i.succ * ((a + 1) * wt d i) = _
        ring
    rw [key, key] at e
    have h0 : m 0 < a + 1 := Nat.lt_succ_of_le (h 0)
    have h0' : m' 0 < a + 1 := Nat.lt_succ_of_le (h' 0)
    have e0 : m 0 = m' 0 := by
      have := congrArg (· % (a + 1)) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h0'] using this
    have e1 := ih (fun i => m i.succ) (fun i => m' i.succ) (fun i => h i.succ) (fun i => h' i.succ)
      (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) (by rw [e0] at e; exact Nat.add_left_cancel e))
    funext i
    refine Fin.cases e0 (fun j => congrFun e1 j) i

/-- The exponents of the monomial with the code `k`. -/
def expo (r k i : ℕ) : ℕ := k / r ^ i % r

theorem expo_succ (r k i : ℕ) : expo r k (i + 1) = expo r (k / r) i := by
  rw [expo, expo, pow_succ', Nat.div_div_eq_div_mul]

theorem place_eq (r : ℕ) (d : List ℕ) : ∀ k, place r d k = ∑ i : Fin d.length, expo r k i * wt d i := by
  induction d with
  | nil => intro k; rfl
  | cons a d ih =>
    intro k
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := d.length) fun i => expo r k i * wt (a :: d) i).symm
    change k % r + (a + 1) * place r d (k / r) = _
    rw [ih, Finset.mul_sum]
    congr 1
    · simp only [expo, Fin.val_zero, pow_zero, Nat.div_one]; exact (mul_one _).symm
    · refine Finset.sum_congr rfl fun i _ => ?_
      change _ = expo r k (i + 1) * ((a + 1) * wt d i)
      rw [expo_succ]; ring

theorem inBox_le {r : ℕ} (s : List ℕ) : ∀ k, inBox r s k = true → ∀ i : Fin s.length, expo r k i ≤ s.get i := by
  induction s with
  | nil => intro k _ i; exact i.elim0
  | cons a s ih =>
    intro k h i
    obtain ⟨h1, h2⟩ := cond_true (show cond (Nat.ble (k % r) a) (inBox r s (k / r)) false = true from h)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [expo] using Nat.le_of_ble_eq_true h1
    · change expo r k (j + 1) ≤ _
      rw [expo_succ]; exact ih _ h2 j

theorem rest_le {g : PE} (d : List ℕ) : ∀ i s, rest g d i = some s →
    s.length = d.length ∧ ∀ j, j < d.length → g.deg (i + j) + s.getD j 0 ≤ d.getD j 0 := by
  induction d with
  | nil => intro i s h; cases h; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | cons a d ih =>
    intro i s h
    change cond (Nat.ble (g.deg i) a) (Option.rec none (fun l => some (Nat.sub a (g.deg i) :: l)) (rest g d (i + 1))) none = some s at h
    cases h1 : Nat.ble (g.deg i) a <;> rw [h1] at h
    · cases h
    · have h1 := Nat.le_of_ble_eq_true h1
      cases h2 : rest g d (i + 1) with
      | none => rw [h2] at h; cases h
      | some l =>
        rw [h2] at h
        obtain rfl : (a - g.deg i) :: l = s := Option.some.inj h
        obtain ⟨h3, h4⟩ := ih _ _ h2
        refine ⟨by simp [h3], fun j hj => ?_⟩
        cases j with
        | zero => simp only [List.getD_cons_zero, add_zero]; omega
        | succ j =>
          have := h4 j (by simpa using hj)
          simp only [List.getD_cons_succ]
          rwa [show i + (j + 1) = i + 1 + j by omega]

theorem bmax (x y : ℕ) : cond (Nat.ble x y) y x = max x y := by
  cases h : Nat.ble x y
  · have : ¬ x ≤ y := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    exact (max_eq_left (le_of_not_ge this)).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm

/-- The polynomial of an expression. -/
theorem PE.rep {b : ℕ} {d : List ℕ} {xs : List ℝ} {e : PE} (h : e.wf d.length = true) :
    BoxRep (fun i : Fin d.length => wt d i) (2 ^ b) (fun i => xs.getD i 0) (fun i => e.deg i) (e.eval xs) (e.val b d).val e.norm := by
  induction e with
  | X i =>
    have hi : i < d.length := by simpa [Nat.blt_eq] using (show Nat.blt i d.length = true from h)
    have := BoxRep.var (w := fun i : Fin d.length => wt d i) (B := 2 ^ b) (ρ := fun i => xs.getD i 0) ⟨i, hi⟩
    have e : (((1 <<< (b * wt d i) : ℕ)) : ℤ) = ((2 ^ b : ℕ) : ℤ) ^ wt d i := by
      rw [Nat.shiftLeft_eq, one_mul, pow_mul]; push_cast; rfl
    change BoxRep _ _ _ _ _ ((1 <<< (b * wt d i) : ℕ) : ℤ) 1
    rw [e]
    refine this.mono fun j => ?_
    change _ ≤ cond (Nat.beq i j) 1 0
    by_cases hj : i = j
    · rw [show Nat.beq i j = true by simpa using hj]; split_ifs <;> simp
    · rw [ite_eq_right (fun hh => hj (congrArg Fin.val hh))]; exact Nat.zero_le _
  | one =>
    have := BoxRep.nat (w := fun i : Fin d.length => wt d i) (B := 2 ^ b) (ρ := fun i => xs.getD i 0) 1
    rwa [Nat.cast_one] at this
  | nat n => exact BoxRep.nat n
  | add a b iha ihb =>
    obtain ⟨h1, h2⟩ := cond_true h
    have := (iha h1).add (ihb h2)
    rw [← Sg.val_add] at this
    exact this.mono fun i => (bmax _ _).ge
  | sub a b iha ihb =>
    obtain ⟨h1, h2⟩ := cond_true h
    have := (iha h1).add (ihb h2).neg
    rw [← Sg.val_neg, ← Sg.val_add, ← sub_eq_add_neg] at this
    exact this.mono fun i => (bmax _ _).ge
  | mul a b iha ihb =>
    obtain ⟨h1, h2⟩ := cond_true h
    have := (iha h1).mul (ihb h2)
    rwa [← Sg.val_mul] at this
  | pow a n iha =>
    have := (iha h).pow n
    rwa [← Sg.val_pow] at this

/-! The value of a multiplier. -/

theorem lsum_cons (b r : ℕ) (d : List ℕ) (a : ℕ × ℕ) (l) : lsum b r d (a :: l) = a.2 * 2 ^ (b * place r d a.1) + lsum b r d l :=
  congrArg (· + _) (Nat.shiftLeft_eq _ _)

theorem merge_spec {R : Type} (b p v q w : ℕ) : ∃ s u, u * 2 ^ (b * s) = v * 2 ^ (b * p) + w * 2 ^ (b * q) ∧
    ∀ K : ℕ → ℕ → R, merge b p v q w K = K s u := by
  have key : ∀ {p q : ℕ} (v w : ℕ), p ≤ q → (v + w <<< (b * (q - p))) * 2 ^ (b * p) = v * 2 ^ (b * p) + w * 2 ^ (b * q) := by
    intro p q v w h
    rw [Nat.shiftLeft_eq, add_mul, mul_assoc, ← pow_add, ← mul_add, Nat.sub_add_cancel h]
  unfold merge
  cases h : Nat.ble p q
  · have h' : q ≤ p := by
      by_contra hh
      rw [Nat.ble_eq_true_of_le (by omega)] at h; cases h
    exact ⟨q, _, (key w v h').trans (add_comm _ _), fun K => rfl⟩
  · exact ⟨p, _, key v w (Nat.le_of_ble_eq_true h), fun K => rfl⟩

theorem bisect_spec {R : Type} (b r : ℕ) (d : List ℕ) (n : ℕ) : ∀ l : List (ℕ × ℕ), ∃ p v t,
    v * 2 ^ (b * p) + lsum b r d t = lsum b r d l ∧ ∀ K : ℕ → ℕ → List (ℕ × ℕ) → R, bisect b r d n l K = K p v t := by
  induction n with
  | zero =>
    intro l
    cases l with
    | nil => exact ⟨0, 0, [], by simp, fun K => rfl⟩
    | cons a t => exact ⟨place r d a.1, a.2, t, (lsum_cons b r d a t).symm, fun K => rfl⟩
  | succ n ih =>
    intro l
    obtain ⟨p, v, t, e, h⟩ := ih l
    have h' : ∀ K : ℕ → ℕ → List (ℕ × ℕ) → R, bisect b r d (n + 1) l K = List.rec (K p v [])
      (fun a t' _ => bisect b r d n (a :: t') fun q w t'' => merge b p v q w fun s u => K s u t'') t := fun K => h _
    cases t with
    | nil => exact ⟨p, v, [], e, h'⟩
    | cons a t' =>
      obtain ⟨q, w, t'', e2, h2⟩ := ih (a :: t')
      obtain ⟨s, u, e3, h3⟩ := merge_spec (R := R) b p v q w
      refine ⟨s, u, t'', by rw [e3, ← e, ← e2, add_assoc], fun K => ?_⟩
      rw [h']; exact (h2 _).trans (h3 _)

theorem term_eq (b r : ℕ) (d : List ℕ) (g : Sg) (l : List (ℕ × ℕ)) : (term b r d g l).val = g.val * (lsum b r d l : ℕ) := by
  obtain ⟨p, v, t, e, h⟩ := bisect_spec (R := Sg) b r d 24 l
  refine (congrArg Sg.val (h _)).trans ?_
  rw [Sg.val_add, Sg.val_shl, Sg.val_mul, Sg.val_mul, ← e, Nat.mul_eq]
  simp only [Sg.val]; push_cast; ring

/-- The polynomial of a multiplier. -/
theorem mrep {b r : ℕ} {d s : List ℕ} {ρ : Fin d.length → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hs : s.length = d.length) {l : List (ℕ × ℕ)}
    (h : allIn r s l = true) : ∃ a : ℝ, 0 ≤ a ∧
      BoxRep (fun i : Fin d.length => wt d i) (2 ^ b) ρ (fun i => s.getD i 0) a (lsum b r d l : ℕ) (csum l) := by
  induction l with
  | nil => exact ⟨0, le_rfl, BoxRep.zero⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := cond_true (show cond (inBox r s a.1) (allIn r s l) false = true from h)
    obtain ⟨x, hx, hr⟩ := ih h2
    have hm := BoxRep.monomial (w := fun i : Fin d.length => wt d i) (B := 2 ^ b) (ρ := ρ)
      (Finsupp.equivFunOnFinite.symm fun i : Fin d.length => expo r a.1 i) a.2
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hm
    rw [← place_eq] at hm
    have hm' := (hm.mono (e' := fun i => s.getD i 0) fun i => by
      have hi : (i : ℕ) < s.length := hs.symm ▸ i.2
      have := inBox_le s a.1 h1 ⟨i, hi⟩
      rw [getD_eq_get hi]
      exact this).add hr
    refine ⟨a.2 * ∏ i : Fin d.length, ρ i ^ expo r a.1 i + x,
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _)) hx, ?_⟩
    have e : ((lsum b r d (a :: l) : ℕ) : ℤ) = a.2 * ((2 ^ b : ℕ) : ℤ) ^ place r d a.1 + (lsum b r d l : ℕ) := by
      rw [lsum_cons, pow_mul]; push_cast; ring
    rw [e]
    exact hm'.mono fun i => (max_self _).le

theorem total_rep {b r : ℕ} {d : List ℕ} {xs : List ℝ} (hρ : ∀ i : Fin d.length, 0 ≤ xs.getD i 0) {c : Cert}
    (hg : Good xs c) (h : boxes r d c = true) : ∃ a : ℝ, 0 ≤ a ∧
      BoxRep (fun i : Fin d.length => wt d i) (2 ^ b) (fun i => xs.getD i 0) (fun i => d.getD i 0) a (total b r d c).val (tnorm c) := by
  induction c with
  | nil => exact ⟨0, le_rfl, BoxRep.zero⟩
  | cons g c ih =>
    obtain ⟨h1, h2⟩ := cond_true (show cond (g.1.wf d.length)
      (cond (Option.rec false (fun s => allIn r s g.2) (rest g.1 d 0)) (boxes r d c) false) false = true from h)
    obtain ⟨h2, h3⟩ := cond_true h2
    obtain ⟨x, hx, hr⟩ := ih hg.2 h3
    cases h4 : rest g.1 d 0 with
    | none => rw [h4] at h2; cases h2
    | some s =>
      rw [h4] at h2
      obtain ⟨h5, h6⟩ := rest_le d 0 s h4
      obtain ⟨y, hy, hm⟩ := mrep (b := b) hρ h5 h2
      have key := (((PE.rep (b := b) (xs := xs) h1).mul hm).mono (e' := fun i => d.getD i 0) fun i => by
        simpa using h6 i i.2).add hr
      refine ⟨_, add_nonneg (mul_nonneg hg.1 hy) hx, ?_⟩
      have e : (total b r d (g :: c)).val = (g.1.val b d).val * (lsum b r d g.2 : ℕ) + (total b r d c).val := by
        rw [← term_eq b r d]
        exact Sg.val_add _ _
      rw [e]
      exact key.mono fun i => (max_self _).le

/-- A certificate that passes the test proves the inequality. -/
theorem nonneg_of_check {r b n : ℕ} {d : List ℕ} {T : PE} {c : Cert} (h : check r d b T n c = true) {xs : List ℝ}
    (hn : xs.length = d.length) (hx : ∀ x ∈ xs, 0 ≤ x) (hg : Good xs c) : 0 ≤ T.eval xs := by
  obtain ⟨hb, h⟩ := cond_true h
  obtain ⟨h1, h⟩ := cond_true h
  obtain ⟨h2, h⟩ := cond_true h
  obtain ⟨h3, h⟩ := cond_true h
  obtain ⟨h4, h⟩ := cond_true h
  have hb : 0 < b := by simpa [Nat.blt_eq] using hb
  have h3 : T.norm * (n + 1) + tnorm c < 2 ^ (b - 1) := by simpa [Nat.blt_eq] using h3
  have hρ : ∀ i : Fin d.length, 0 ≤ xs.getD i 0 := fun i => by
    rw [getD_eq_get (hn.symm ▸ i.2)]; exact hx _ (List.get_mem _ _)
  obtain ⟨a, ha, hr⟩ := total_rep (b := b) hρ hg h4
  cases h5 : rest T d 0 with
  | none => rw [h5] at h2; cases h2
  | some s =>
    obtain ⟨-, h6⟩ := rest_le d 0 s h5
    have key := (((PE.rep (b := b) (xs := xs) h1).mul (BoxRep.nat (n + 1))).mono (e' := fun i => d.getD i 0) fun i => by
      have := h6 i i.2
      rw [zero_add] at this
      exact (Nat.le_add_right _ _).trans this).add hr.neg
    have key := key.mono (e' := fun i => d.getD i 0) fun i => (max_self _).le
    have e : ((T.val b d).mul (.p (n + 1))).val = (T.val b d).val * ((n + 1 : ℕ) : ℤ) := Sg.val_mul _ _
    rw [← e, ← Sg.val_neg, ← Sg.val_add] at key
    change digits b (size d) (((T.val b d).mul (.p (n + 1))).add (total b r d c).neg) = true at h
    cases hv : ((T.val b d).mul (.p (n + 1))).add (total b r d c).neg with
    | m V => rw [hv] at h; cases h
    | p V =>
      rw [hv] at h key
      obtain ⟨h7, h8⟩ := cond_true h
      have h7 : V < 2 ^ (b * size d) := by rw [pow_mul]; simpa [Nat.blt_eq] using h7
      have h8 : Nat.land V (2 ^ (b - 1) * ((2 ^ (b * size d) - 1) / (2 ^ b - 1))) = 0 := by
        rw [pow_mul]; exact Nat.eq_of_beq_eq_true h8
      have := key.nonneg hb (fun m m' hm hm' e => DFunLike.coe_injective (wt_inj d m m'
          (fun i => by have := hm i; rwa [getD_eq_get i.2] at this)
          (fun i => by have := hm' i; rwa [getD_eq_get i.2] at this) e))
        h3 (smallDigits_of_mask hb h7 h8) hρ
      have hp : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      exact nonneg_of_mul_nonneg_left (by linarith) hp

/-- An example with one variable: if `0 ≤ x ≤ 1`, then `x + x ^ 2 ≤ 2`, since `2 - x - x ^ 2 = (2 + x) (1 - x)`. The multiplier `2 + x`
has the codes `0` and `1` with the coefficients `2` and `1`. The degree is at most `2`, and `8` bits are enough. -/
example {x : ℝ} (h0 : 0 ≤ x) (h1 : 0 ≤ 1 - x) : 0 ≤ 2 - x - x ^ 2 := by
  have h : check 16 [2] 8 (.nat 2 - .X 0 - .pow (.X 0) 2) 0 [(1 - .X 0, [(0, 2), (1, 1)])] = true := by decide +kernel
  exact nonneg_of_check h (xs := [x]) rfl (by simpa using h0) ⟨h1, trivial⟩

end PosCert
