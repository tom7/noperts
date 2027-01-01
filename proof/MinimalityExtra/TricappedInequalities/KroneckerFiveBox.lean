module

public import MinimalityExtra.KroneckerSign
public import Mathlib.Tactic

/-!
# Signs of polynomials in five variables on closed dyadic boxes

The same method as for four variables: the Bernstein coefficients of a polynomial on a box are the digits of one large integer. Here the test is only
for `0 ≤`, so it holds on the closed box. The variable `x i` in the box `m i / p i ≤ x i ≤ (m i + 1) / p i` is `(m i * v i + (m i + 1) * u i) / p i`
    with
`u i + v i = 1`. The polynomial is made homogeneous in every pair `u i, v i`, without expanding it,
    and then `v i` is replaced by `1` and `u i` by a power of `2 ^ b`.

* `Pol ι`: polynomials with variables `ι`, as expressions. `Pol.val`: the value.
* `Tree.sound`: divisions of the unit cube; at each leaf one of the given polynomials is not negative.
* `Fr`: fractions whose denominator is a power of a fixed polynomial `s`. `Pol.fr`: the substitution of fractions. `Pol.fr_val`: its value.
-/

@[expose] public section

namespace KroneckerFiveBox

open KroneckerSign MvPolynomial

/-- The names of the five variables. -/
inductive Ix where
  | a | b | c | d | e
deriving DecidableEq, Fintype

/-- Five numbers, one for each variable. -/
structure Five where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

/-- The entry with a given name. -/
def Five.get (q : Five) : Ix → ℕ
  | .a => q.a
  | .b => q.b
  | .c => q.c
  | .d => q.d
  | .e => q.e

/-- Polynomials with integer coefficients, as expressions. -/
inductive Pol (ι : Type) where
  | num (n : ℕ)
  | var (i : ι)
  | add (s t : Pol ι)
  | sub (s t : Pol ι)
  | mul (s t : Pol ι)

namespace Pol

variable {ι : Type}

instance : Add (Pol ι) := ⟨add⟩
instance : Sub (Pol ι) := ⟨sub⟩
instance : Mul (Pol ι) := ⟨mul⟩

/-- The value at a point. -/
def val (x : ι → ℝ) : Pol ι → ℝ
  | num n => n
  | var i => x i
  | add s t => s.val x + t.val x
  | sub s t => s.val x - t.val x
  | mul s t => s.val x * t.val x

theorem val_add (x : ι → ℝ) (s t : Pol ι) : (s + t).val x = s.val x + t.val x := rfl
theorem val_sub (x : ι → ℝ) (s t : Pol ι) : (s - t).val x = s.val x - t.val x := rfl
theorem val_mul (x : ι → ℝ) (s t : Pol ι) : (s * t).val x = s.val x * t.val x := rfl
theorem val_num (x : ι → ℝ) (n : ℕ) : (num n : Pol ι).val x = n := rfl
theorem val_var (x : ι → ℝ) (i : ι) : (var i).val x = x i := rfl

/-- The larger one of two numbers. -/
def sup (m n : ℕ) : ℕ := bif Nat.ble m n then n else m

theorem sup_eq (m n : ℕ) : sup m n = max m n := by
  unfold sup
  cases h : Nat.ble m n
  · rw [max_eq_left]
    · rfl
    · by_contra hh
      rw [Nat.ble_eq_true_of_le (by omega)] at h
      exact absurd h (by simp)
  · rw [max_eq_right (Nat.le_of_ble_eq_true h)]
    rfl

theorem sup_comm (m n : ℕ) : sup m n = sup n m := by rw [sup_eq, sup_eq, max_comm]
theorem sub_add_sup (m n : ℕ) : sup m n - m + m = sup m n := Nat.sub_add_cancel (by rw [sup_eq]; exact le_max_left _ _)

/-- The larger numbers. -/
def sups (m n : Five) : Five := ⟨sup m.a n.a, sup m.b n.b, sup m.c n.c, sup m.d n.d, sup m.e n.e⟩

/-- Bounds for the degrees. -/
def deg : Pol Ix → Five
  | num _ => ⟨0, 0, 0, 0, 0⟩
  | var .a => ⟨1, 0, 0, 0, 0⟩
  | var .b => ⟨0, 1, 0, 0, 0⟩
  | var .c => ⟨0, 0, 1, 0, 0⟩
  | var .d => ⟨0, 0, 0, 1, 0⟩
  | var .e => ⟨0, 0, 0, 0, 1⟩
  | add s t => sups s.deg t.deg
  | sub s t => sups s.deg t.deg
  | mul s t => ⟨s.deg.a + t.deg.a, s.deg.b + t.deg.b, s.deg.c + t.deg.c, s.deg.d + t.deg.d, s.deg.e + t.deg.e⟩

/-- The product of the numbers `o i ^ (sup m i - m i)`. -/
def pad (o m n : Five) : ℕ :=
  o.a ^ (sup m.a n.a - m.a) * o.b ^ (sup m.b n.b - m.b) * (o.c ^ (sup m.c n.c - m.c) * (o.d ^ (sup m.d n.d - m.d) * o.e ^ (sup m.e n.e - m.e)))

/-- The homogeneous polynomial: `o i` is in the place of `1`, and `x i` in the place of the variable. -/
def ev (o x : Five) : Pol Ix → ℤ
  | num n => .ofNat n
  | var i => .ofNat (x.get i)
  | add s t => Int.add (Int.mul (.ofNat (pad o s.deg t.deg)) (s.ev o x)) (Int.mul (.ofNat (pad o t.deg s.deg)) (t.ev o x))
  | sub s t => Int.sub (Int.mul (.ofNat (pad o s.deg t.deg)) (s.ev o x)) (Int.mul (.ofNat (pad o t.deg s.deg)) (t.ev o x))
  | mul s t => Int.mul (s.ev o x) (t.ev o x)

/-- A bound for the sum of the coefficients. -/
def bound (o x : Five) : Pol Ix → ℕ
  | num n => n
  | var i => x.get i
  | add s t => pad o s.deg t.deg * s.bound o x + pad o t.deg s.deg * t.bound o x
  | sub s t => pad o s.deg t.deg * s.bound o x + pad o t.deg s.deg * t.bound o x
  | mul s t => s.bound o x * t.bound o x

end Pol

/-- A box: the numbers `m i` and `p i`. -/
structure Box where
  m : Five
  p : Five

/-- The numbers in the place of `1`, for `v i = 1` and given `u i`. -/
def Box.one (B : Box) (u : Five) : Five := ⟨B.p.a * (1 + u.a), B.p.b * (1 + u.b), B.p.c * (1 + u.c), B.p.d * (1 + u.d), B.p.e * (1 + u.e)⟩

/-- The numbers in the place of the variables. -/
def Box.pt (B : Box) (u : Five) : Five :=
  ⟨B.m.a + (B.m.a + 1) * u.a, B.m.b + (B.m.b + 1) * u.b, B.m.c + (B.m.c + 1) * u.c, B.m.d + (B.m.d + 1) * u.d, B.m.e + (B.m.e + 1) * u.e⟩

/-- The powers of the base. -/
def powers (n : Five) (b : ℕ) : Five :=
  ⟨2 ^ b, 2 ^ (b * (n.a + 1)), 2 ^ (b * ((n.a + 1) * (n.b + 1))), 2 ^ (b * ((n.a + 1) * (n.b + 1) * (n.c + 1))),
    2 ^ (b * ((n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1)))⟩

/-- The mask for the highest bits of the digits. -/
def mask (b L : ℕ) : ℕ := 2 ^ (b - 1) * ((2 ^ (b * L) - 1) / (2 ^ b - 1))

/-! ### Lists as polynomials in the fifth power

The digits of the integer for `u e = 2 ^ (b * L)` are divided in blocks of length `L`: the blocks are the coefficients of a polynomial in `u e`. So
    the numbers in the
calculation are shorter. -/

/-- The sum. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => Int.add a b :: addL l m

/-- The product with a number. -/
def smulL (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: l => Int.mul c a :: smulL c l

/-- The product. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: l, m => addL (smulL a m) (.ofNat 0 :: mulL l m)

/-- The product with `(p + p X) ^ k`. -/
def padL (p : ℕ) : ℕ → List ℤ → List ℤ
  | 0, l => l
  | k + 1, l => padL p k (mulL [.ofNat p, .ofNat p] l)

/-- The product with the numbers `o i ^ (sup m i - m i)` for the first four variables. -/
def pad4 (o m n : Five) : ℕ :=
  o.a ^ (Pol.sup m.a n.a - m.a) * o.b ^ (Pol.sup m.b n.b - m.b) * (o.c ^ (Pol.sup m.c n.c - m.c) * o.d ^ (Pol.sup m.d n.d - m.d))

/-- The homogeneous polynomial as a polynomial in `u e`. Here `p` and `m` belong to the variable `e`. -/
def evL (o x : Five) (p m : ℕ) : Pol Ix → List ℤ
  | .num n => [.ofNat n]
  | .var .e => [.ofNat m, .ofNat (m + 1)]
  | .var i => [.ofNat (x.get i)]
  | .add s t => addL (padL p (Pol.sup s.deg.e t.deg.e - s.deg.e) (smulL (.ofNat (pad4 o s.deg t.deg)) (evL o x p m s)))
      (padL p (Pol.sup t.deg.e s.deg.e - t.deg.e) (smulL (.ofNat (pad4 o t.deg s.deg)) (evL o x p m t)))
  | .sub s t => addL (padL p (Pol.sup s.deg.e t.deg.e - s.deg.e) (smulL (.ofNat (pad4 o s.deg t.deg)) (evL o x p m s)))
      (padL p (Pol.sup t.deg.e s.deg.e - t.deg.e) (smulL (.negSucc 0) (smulL (.ofNat (pad4 o t.deg s.deg)) (evL o x p m t))))
  | .mul s t => mulL (evL o x p m s) (evL o x p m t)

/-- The numbers are not negative, and their digits are small. -/
def small (b L : ℕ) : List ℤ → Bool
  | [] => true
  | .ofNat N :: l => Nat.ble (N + 1) (2 ^ (b * L)) && Nat.beq (Nat.land N (mask b L)) 0 && small b L l
  | .negSucc _ :: _ => false

/-- The length of a block. -/
def block (n : Five) : ℕ := (n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1)

/-- The powers of the base for the first four variables. -/
def powers4 (n : Five) (b : ℕ) : Five :=
  ⟨2 ^ b, 2 ^ (b * (n.a + 1)), 2 ^ (b * ((n.a + 1) * (n.b + 1))), 2 ^ (b * ((n.a + 1) * (n.b + 1) * (n.c + 1))), 0⟩

/-- The test with `b` bits. -/
def nonnegAux (B : Box) (t : Pol Ix) (n : Five) (b : ℕ) : Bool :=
  Nat.ble (t.bound (B.one ⟨1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1⟩) + 1) (2 ^ (b - 1)) && Nat.ble 1 b &&
    small b (block n) (evL (B.one (powers4 n b)) (B.pt (powers4 n b)) B.p.e B.m.e t)

/-- The test for a polynomial. -/
def nonneg (B : Box) (t : Pol Ix) : Bool := nonnegAux B t t.deg (Nat.log2 (t.bound (B.one ⟨1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1⟩)) + 2)

/-- Divisions of a box. The number at a leaf says which polynomial is not negative. -/
inductive Tree where
  | L (k : ℕ)
  | N (i : Ix) (s t : Tree)

/-- The lower half. -/
def Box.lo (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a, B.m.b, B.m.c, B.m.d, B.m.e⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d, B.p.e⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b, B.m.c, B.m.d, B.m.e⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d, B.p.e⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c, B.m.d, B.m.e⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d, B.p.e⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d, B.p.e⟩⟩
  | .e => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, 2 * B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, 2 * B.p.e⟩⟩

/-- The upper half. -/
def Box.hi (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a + 1, B.m.b, B.m.c, B.m.d, B.m.e⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d, B.p.e⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b + 1, B.m.c, B.m.d, B.m.e⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d, B.p.e⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c + 1, B.m.d, B.m.e⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d, B.p.e⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d + 1, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d, B.p.e⟩⟩
  | .e => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, 2 * B.m.e + 1⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, 2 * B.p.e⟩⟩

/-- The entry of a list. For numbers that are too large it is a polynomial that is negative. -/
def pick : List (Pol Ix) → ℕ → Pol Ix
  | [], _ => .sub (.num 0) (.num 1)
  | h :: _, 0 => h
  | _ :: t, k + 1 => pick t k

/-- The test for all leaves. -/
def Tree.check (gs : List (Pol Ix)) : Tree → Box → Bool
  | L k, B => nonneg B (pick gs k)
  | N i s t, B => s.check gs (B.lo i) && t.check gs (B.hi i)

/-! ## The homogeneous polynomial over the real numbers -/

theorem Ix.sum {M : Type*} [AddCommMonoid M] (f : Ix → M) : ∑ i, f i = f .a + f .b + f .c + f .d + f .e := by
  rw [show (Finset.univ : Finset Ix) = {Ix.a, Ix.b, Ix.c, Ix.d, Ix.e} from rfl, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- The grading: one degree for each pair `u i, v i`. -/
def wt (x : Ix × Bool) : Ix → ℕ := Pi.single x.1 1

/-- The exponents: `v i` is replaced by `1`. -/
def expo (w : Ix → ℕ) (x : Ix × Bool) : ℕ := bif x.2 then w x.1 else 0

open Pol (sup sups)

/-- The product of the powers. -/
def padR (o : Ix → ℝ) (m n : Five) : ℝ :=
  o .a ^ (sup m.a n.a - m.a) * o .b ^ (sup m.b n.b - m.b) * (o .c ^ (sup m.c n.c - m.c) * (o .d ^ (sup m.d n.d - m.d) * o .e ^ (sup m.e n.e - m.e)))

/-- The homogeneous polynomial. -/
def evR (o x : Ix → ℝ) : Pol Ix → ℝ
  | .num n => n
  | .var i => x i
  | .add s t => padR o s.deg t.deg * evR o x s + padR o t.deg s.deg * evR o x t
  | .sub s t => padR o s.deg t.deg * evR o x s - padR o t.deg s.deg * evR o x t
  | .mul s t => evR o x s * evR o x t

/-- The product of the powers with given exponents. -/
def full (o : Ix → ℝ) (m : Five) : ℝ := o .a ^ m.a * o .b ^ m.b * (o .c ^ m.c * (o .d ^ m.d * o .e ^ m.e))

theorem full_sup (o : Ix → ℝ) (m n : Five) : padR o m n * full o m = full o (sups m n) := by
  have e : ∀ (x : ℝ) (m n : ℕ), x ^ sup m n = x ^ (sup m n - m) * x ^ m := fun x m n => by rw [← pow_add, Pol.sub_add_sup]
  simp only [full, padR, sups]
  rw [e _ m.a, e _ m.b, e _ m.c, e _ m.d, e _ m.e]; ring

theorem full_sup' (o : Ix → ℝ) (m n : Five) : padR o n m * full o n = full o (sups m n) := by
  rw [full_sup]; simp only [sups, Pol.sup_comm]

theorem evR_eq {o x y : Ix → ℝ} (h : ∀ i, x i = o i * y i) (t : Pol Ix) : evR o x t = full o t.deg * t.val y := by
  induction t with
  | num n => simp [evR, full, Pol.deg, Pol.val]
  | var i => cases i <;> simp [evR, full, Pol.deg, Pol.val, h]
  | add s t hs ht =>
    rw [evR, hs, ht, Pol.val, show (Pol.add s t).deg = sups s.deg t.deg from rfl]
    linear_combination s.val y * full_sup o s.deg t.deg + t.val y * full_sup' o s.deg t.deg
  | sub s t hs ht =>
    rw [evR, hs, ht, Pol.val, show (Pol.sub s t).deg = sups s.deg t.deg from rfl]
    linear_combination s.val y * full_sup o s.deg t.deg - t.val y * full_sup' o s.deg t.deg
  | mul s t hs ht =>
    rw [evR, hs, ht, Pol.val,
      show (Pol.mul s t).deg = ⟨s.deg.a + t.deg.a, s.deg.b + t.deg.b, s.deg.c + t.deg.c, s.deg.d + t.deg.d, s.deg.e + t.deg.e⟩ from rfl]
    simp only [full, pow_add]; ring

/-! ## The representation by an integer -/

section Rep

variable {kk : Ix × Bool → ℕ} {B : ℕ} {ρ : Ix × Bool → ℝ}

theorem rep_congr {m m' : Ix → ℕ} {a a' : ℝ} {z z' : ℤ} {n n' : ℕ} (h : Rep wt kk B ρ m a z n) (e1 : ∀ i,
    m' i = m i) (e2 : a' = a) (e3 : z' = z) (e4 : n' = n) :
    Rep wt kk B ρ m' a' z' n' := by
  rw [funext e1, e2, e3, e4]; exact h

theorem rep_num (n : ℕ) : Rep wt kk B ρ 0 (n : ℝ) (n : ℤ) n :=
  ⟨C (n : ℤ), C (n : ℤ), isWeightedHomogeneous_C wt _, fun e => by classical rw [coeff_C]; split_ifs <;> simp, by simp, by simp, by simp⟩

theorem rep_pow {m : Ix → ℕ} {x : ℝ} {z n : ℕ} (h : Rep wt kk B ρ m x (z : ℤ) n) (k : ℕ) : Rep wt kk B ρ (k • m) (x ^ k) ((z ^ k : ℕ) : ℤ) (n ^ k) :=
    by
  induction k with
  | zero => simpa using rep_num (kk := kk) (B := B) (ρ := ρ) 1
  | succ k ih =>
    have := ih.mul h
    rw [succ_nsmul, pow_succ, pow_succ, pow_succ, Nat.cast_mul]; exact this

variable {oR xR : Ix → ℝ} {o x ob xb : Five}

theorem rep_pad (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (m n : Five) :
    Rep wt kk B ρ (fun i => sup (m.get i) (n.get i) - m.get i) (padR oR m n) ((Pol.pad o m n : ℕ) : ℤ) (Pol.pad ob m n) := by
  have := ((rep_pow (ho .a) (sup m.a n.a - m.a)).mul (rep_pow (ho .b) (sup m.b n.b - m.b))).mul
    ((rep_pow (ho .c) (sup m.c n.c - m.c)).mul ((rep_pow (ho .d) (sup m.d n.d - m.d)).mul (rep_pow (ho .e) (sup m.e n.e - m.e))))
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul] at this
  refine rep_congr this (fun i => ?_) rfl rfl rfl
  cases i <;> simp [Five.get]

theorem rep_ev (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (hx : ∀ i,
    Rep wt kk B ρ (Pi.single i 1) (xR i) (x.get i : ℤ) (xb.get i))
    (t : Pol Ix) : Rep wt kk B ρ t.deg.get (evR oR xR t) (t.ev o x) (t.bound ob xb) := by
  have e1 : ∀ m n : Five, (fun i => sup (m.get i) (n.get i) - m.get i) + m.get = (sups m n).get := fun m n => by
    funext i
    cases i <;> exact Pol.sub_add_sup _ _
  have e2 : ∀ m n : Five, (fun i => sup (n.get i) (m.get i) - n.get i) + n.get = (sups m n).get := fun m n => by
    rw [e1]; simp only [sups, Pol.sup_comm]
  induction t with
  | num n =>
    exact rep_congr (rep_num n) (fun i => by cases i <;> rfl) rfl rfl rfl
  | var i =>
    exact rep_congr (hx i) (fun j => by cases i <;> cases j <;> rfl) rfl rfl rfl
  | add s t hs ht =>
    have a := (rep_pad ho s.deg t.deg).mul hs
    have b := (rep_pad ho t.deg s.deg).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.add b
  | sub s t hs ht =>
    have a := (rep_pad ho s.deg t.deg).mul hs
    have b := (rep_pad ho t.deg s.deg).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.sub b
  | mul s t hs ht =>
    exact rep_congr (hs.mul ht) (fun i => by cases i <;> rfl) rfl rfl rfl

end Rep

/-! ## Different monomials have different places -/

/-- The places of the variables. -/
def place (n : Five) : Ix → ℕ
  | .a => 1
  | .b => n.a + 1
  | .c => (n.a + 1) * (n.b + 1)
  | .d => (n.a + 1) * (n.b + 1) * (n.c + 1)
  | .e => (n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1)

theorem radix {A x y x' y' : ℕ} (h : x < A) (h' : x' < A) (e : x + A * y = x' + A * y') : x = x' ∧ y = y' := by
  have a := congrArg (· % A) e
  have b := congrArg (· / A) e
  have A0 : 0 < A := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h'] at a
  simp only [Nat.add_mul_div_left _ _ A0, Nat.div_eq_of_lt h, Nat.div_eq_of_lt h', zero_add] at b
  exact ⟨a, b⟩

theorem weight_apply (d : Ix × Bool →₀ ℕ) (i : Ix) : Finsupp.weight wt d i = d (i, true) + d (i, false) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, wt, smul_eq_mul, Ix.sum]
  cases i <;> simp

theorem separates (n : Five) : Separates wt (expo (place n)) n.get := by
  intro d d' hd hd' e
  have k : ∀ i, d (i, true) + d (i, false) = n.get i := fun i => by rw [← weight_apply, hd]
  have k' : ∀ i, d' (i, true) + d' (i, false) = n.get i := fun i => by rw [← weight_apply, hd']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Ix.sum, expo, place, Bool.cond_true, Bool.cond_false, mul_zero, add_zero, mul_one] at e
  have l : ∀ i, d (i, true) < n.get i + 1 := fun i => by have := k i; omega
  have l' : ∀ i, d' (i, true) < n.get i + 1 := fun i => by have := k' i; omega
  obtain ⟨a, e⟩ := radix (A := n.a + 1) (y := d (.b, true) + (n.b + 1) * (d (.c, true) + (n.c + 1) * (d (.d, true) + (n.d + 1) * d (.e, true))))
    (y' := d' (.b, true) + (n.b + 1) * (d' (.c, true) + (n.c + 1) * (d' (.d, true) + (n.d + 1) * d' (.e, true)))) (l .a) (l' .a) (by linarith)
  obtain ⟨b, e⟩ := radix (l .b) (l' .b) e
  obtain ⟨c, e⟩ := radix (l .c) (l' .c) e
  obtain ⟨g, e⟩ := radix (l .d) (l' .d) e
  have u : ∀ i, d (i, true) = d' (i, true) := fun i => by cases i; exacts [a, b, c, g, e]
  ext ⟨i, x⟩
  cases x
  · have := k i; have := k' i; have := u i; omega
  · exact u i

/-! ## The test is correct -/

/-- The point is in the closed box. -/
def Box.Mem (B : Box) (x : Ix → ℝ) : Prop := ∀ i, 0 < B.p.get i ∧ (B.m.get i : ℝ) ≤ B.p.get i * x i ∧ B.p.get i * x i ≤ B.m.get i + 1

/-- The numbers `u i`, `v i`. -/
def point (u v : Ix → ℝ) (x : Ix × Bool) : ℝ := bif x.2 then u x.1 else v x.1

theorem rep_box (B : Box) (n : Five) (b : ℕ) (u v : Ix → ℝ) (t : Pol Ix) :
    Rep wt (expo (place n)) (2 ^ b) (point u v) t.deg.get (evR (fun i => B.p.get i * (v i + u i)) (fun i =>
        B.m.get i * v i + (B.m.get i + 1) * u i) t)
      (t.ev (B.one (powers n b)) (B.pt (powers n b))) (t.bound (B.one ⟨1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1⟩)) := by
  have hu : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (u i) (((powers n b).get i : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, true)
    refine rep_congr this (fun _ => rfl) rfl ?_ rfl
    cases i <;> simp [expo, place, powers, Five.get, pow_mul]
  have hv : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (v i) ((1 : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, false)
    exact rep_congr this (fun _ => rfl) rfl (by simp [expo]) rfl
  refine rep_ev (fun i => ?_) (fun i => ?_) t
  · have := ((hv i).add (hu i)).smul (B.p.get i)
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.one, Five.get]
    · cases i <;> simp [Box.one, Five.get]
  · have := ((hv i).smul (B.m.get i)).add ((hu i).smul ((B.m.get i + 1 : ℕ) : ℤ))
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.pt, Five.get]
    · cases i <;> simp only [Box.pt, Five.get, Int.natAbs_natCast, mul_one]

/-- The value of a list. -/
def valL (X : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + X * valL X l

theorem valL_add (X : ℤ) : ∀ l m, valL X (addL l m) = valL X l + valL X m
  | [], m => by simp [addL, valL]
  | a :: l, [] => by simp [addL, valL]
  | a :: l, b :: m => by
    rw [addL, valL, valL, valL, valL_add X l m, show Int.add a b = a + b from rfl]; ring

theorem valL_smul (X c : ℤ) : ∀ l, valL X (smulL c l) = c * valL X l
  | [] => by simp [smulL, valL]
  | a :: l => by rw [smulL, valL, valL, valL_smul X c l, show Int.mul c a = c * a from rfl]; ring

theorem valL_mul (X : ℤ) : ∀ l m, valL X (mulL l m) = valL X l * valL X m
  | [], m => by simp [mulL, valL]
  | a :: l, m => by
    rw [mulL, valL_add, valL_smul, valL, valL, valL_mul X l m, show Int.ofNat 0 = 0 from rfl]; ring

theorem valL_pad (X : ℤ) (p : ℕ) : ∀ k l, valL X (padL p k l) = (p * (1 + X)) ^ k * valL X l
  | 0, l => by simp [padL]
  | k + 1, l => by
    rw [padL, valL_pad X p k, valL_mul, pow_succ]; simp only [valL, Int.ofNat_eq_natCast]; ring

theorem pad_eq (o m n : Five) : Pol.pad o m n = pad4 o m n * o.e ^ (sup m.e n.e - m.e) := by
  unfold Pol.pad pad4; ring

/-- The list has the right value. -/
theorem valL_ev {o x o' x' : Five} {p m X : ℕ} (ho : o'.a = o.a ∧ o'.b = o.b ∧ o'.c = o.c ∧ o'.d = o.d ∧ o'.e = p * (1 + X))
    (hx : x'.a = x.a ∧ x'.b = x.b ∧ x'.c = x.c ∧ x'.d = x.d ∧ x'.e = m + (m + 1) * X) (t : Pol Ix) : valL X (evL o x p m t) = t.ev o' x' := by
  have h4 : ∀ m n, pad4 o' m n = pad4 o m n := fun m n => by unfold pad4; rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1]
  have hP : ∀ m n, ((Pol.pad o' m n : ℕ) : ℤ) = pad4 o m n * ((p : ℤ) * (1 + X)) ^ (sup m.e n.e - m.e) := fun m n => by
    rw [pad_eq, h4, ho.2.2.2.2]; push_cast; rfl
  induction t with
  | num n => simp [evL, Pol.ev, valL]
  | var i => 
    cases i <;> simp only [evL, Pol.ev, valL, Five.get, hx, Int.ofNat_eq_natCast, mul_zero, add_zero]
    push_cast; ring
  | add s t hs ht =>
    change _ = ((Pol.pad o' s.deg t.deg : ℕ) : ℤ) * s.ev o' x' + ((Pol.pad o' t.deg s.deg : ℕ) : ℤ) * t.ev o' x'
    rw [evL, valL_add, valL_pad, valL_pad, valL_smul, valL_smul, hs, ht, hP, hP, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; ring
  | sub s t hs ht =>
    change _ = ((Pol.pad o' s.deg t.deg : ℕ) : ℤ) * s.ev o' x' - ((Pol.pad o' t.deg s.deg : ℕ) : ℤ) * t.ev o' x'
    rw [evL, valL_add, valL_pad, valL_pad, valL_smul, valL_smul, valL_smul, hs, ht, hP, hP, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
      show Int.negSucc 0 = -1 from rfl]; ring
  | mul s t hs ht =>
    change _ = s.ev o' x' * t.ev o' x'
    rw [evL, valL_mul, hs, ht]

/-- The digits of a number that is given by its blocks. -/
theorem smallDigits_block {b L M N : ℕ} (hM : M < 2 ^ (b * L)) (h : SmallDigits b M) (h' : SmallDigits b N) : SmallDigits b (M + 2 ^ (b * L) * N) :=
    by
  intro k
  rcases lt_or_ge k L with hk | hk
  · obtain ⟨j, rfl⟩ : ∃ j, L = k + (j + 1) := ⟨L - k - 1, by omega⟩
    have e : M + 2 ^ (b * (k + (j + 1))) * N = M + 2 ^ (b * k) * (2 ^ b * (2 ^ (b * j) * N)) := by
      rw [show b * (k + (j + 1)) = b * k + (b + b * j) by ring, pow_add, pow_add]; ring
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    exact h k
  · obtain ⟨j, rfl⟩ : ∃ j, k = L + j := ⟨k - L, by omega⟩
    rw [mul_add, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hM, zero_add]
    exact h' j

theorem small_sound {b L : ℕ} (hb : 0 < b) : ∀ l : List ℤ, small b L l = true → ∃ N : ℕ, valL ((2 ^ (b * L) : ℕ) : ℤ) l = N ∧ SmallDigits b N
  | [], _ => ⟨0, rfl, smallDigits_zero b⟩
  | .ofNat M :: l, h => by
    simp only [small, Bool.and_eq_true] at h
    obtain ⟨N, e, hN⟩ := small_sound hb l h.2
    have hM := Nat.le_of_ble_eq_true h.1.1
    refine ⟨M + 2 ^ (b * L) * N, ?_, smallDigits_block hM (smallDigits_of_mask hb hM (Nat.eq_of_beq_eq_true h.1.2)) hN⟩
    rw [valL, e]; push_cast; rfl
  | .negSucc _ :: _, h => absurd h (by simp [small])

/-- **The test for a box.** -/
theorem nonneg_sound {B : Box} {t : Pol Ix} (h : nonneg B t = true) {x : Ix → ℝ} (hx : B.Mem x) : 0 ≤ t.val x := by
  unfold nonneg at h
  generalize Nat.log2 _ + 2 = b at h
  simp only [nonnegAux, Bool.and_eq_true] at h
  obtain ⟨⟨h2, h1⟩, h4⟩ := h
  have hb : 0 < b := Nat.le_of_ble_eq_true h1
  have h2 : t.bound (B.one ⟨1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1⟩) < 2 ^ (b - 1) := Nat.le_of_ble_eq_true h2
  have r := rep_box B t.deg b (fun i => B.p.get i * x i - B.m.get i) (fun i => B.m.get i + 1 - B.p.get i * x i) t
  rw [evR_eq (y := x) (fun i => by ring)] at r
  have P : 0 < full (fun i => (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i))) t.deg := by
    have : ∀ i, (0 : ℝ) < (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i)) := fun i => by
      have : (0 : ℝ) < B.p.get i := Nat.cast_pos.2 (hx i).1
      ring_nf; exact this
    exact mul_pos (mul_pos (pow_pos (this _) _) (pow_pos (this _) _)) (mul_pos (pow_pos (this _) _) (mul_pos (pow_pos (this _) _) (pow_pos (this _)
        _)))
  obtain ⟨N, e, hN⟩ := small_sound hb _ h4
  have e' : t.ev (B.one (powers t.deg b)) (B.pt (powers t.deg b)) = N :=
    (valL_ev (X := 2 ^ (b * block t.deg)) (o := B.one (powers4 t.deg b)) (x := B.pt (powers4 t.deg b)) (o' := B.one (powers t.deg b))
      (x' := B.pt (powers t.deg b)) (p := B.p.e) (m := B.m.e)
      ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ t).symm.trans e
  rw [e'] at r
  refine nonneg_of_mul_nonneg_right (Rep.nonneg hb (separates _) r h2 hN ?_) P
  rintro ⟨i, _ | _⟩
  · have := (hx i).2.2; simp only [point, Bool.cond_false]; linarith
  · have := (hx i).2.1; simp only [point, Bool.cond_true]; linarith

theorem Box.Mem.split {B : Box} {x : Ix → ℝ} (h : B.Mem x) (i : Ix) : (B.lo i).Mem x ∨ (B.hi i).Mem x := by
  have key : ∀ {m p : ℕ} {y : ℝ}, 0 < p ∧ (m : ℝ) ≤ p * y ∧ p * y ≤ m + 1 →
      (0 < 2 * p ∧ ((2 * m : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y ≤ (2 * m : ℕ) + 1) ∨
      (0 < 2 * p ∧ ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y ≤ (2 * m + 1 : ℕ) + 1) := fun {m p y} ⟨h1, h2, h3⟩ => by
    push_cast
    rcases le_total (2 * (p * y)) (2 * m + 1 : ℝ) with k | k
    · left; exact ⟨by omega, by linarith, by linarith⟩
    · right; exact ⟨by omega, by linarith, by linarith⟩
  refine (key (h i)).imp (fun k j => ?_) fun k j => ?_
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d | exact h .e
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d | exact h .e

/-- **The test for a division of a box.** At every point one of the polynomials is not negative. -/
theorem Tree.sound {gs : List (Pol Ix)} {x : Ix → ℝ} : ∀ (T : Tree) (B : Box), T.check gs B = true → B.Mem x → ∃ k, 0 ≤ (pick gs k).val x
  | L k, _, h, hx => ⟨k, nonneg_sound h hx⟩
  | N i s t, B, h, hx => by
    simp only [Tree.check, Bool.and_eq_true] at h
    exact (hx.split i).elim (Tree.sound s _ h.1) (Tree.sound t _ h.2)

/-! ## Fractions -/

/-- The fraction `n / s ^ k`. -/
structure Fr where
  n : Pol Ix
  k : ℕ

/-- The product with a power. -/
def mulPow (s : Pol Ix) : ℕ → Pol Ix → Pol Ix
  | 0, t => t
  | k + 1, t => .mul s (mulPow s k t)

/-- The fraction has the value `v` at the point. -/
def Fr.Is (s : Pol Ix) (x : Ix → ℝ) (f : Fr) (v : ℝ) : Prop := f.n.val x = s.val x ^ f.k * v

/-- The sum. -/
def Fr.add (s : Pol Ix) (f g : Fr) : Fr := ⟨.add (mulPow s (sup f.k g.k - f.k) f.n) (mulPow s (sup g.k f.k - g.k) g.n), sup f.k g.k⟩
/-- The difference. -/
def Fr.sub (s : Pol Ix) (f g : Fr) : Fr := ⟨.sub (mulPow s (sup f.k g.k - f.k) f.n) (mulPow s (sup g.k f.k - g.k) g.n), sup f.k g.k⟩
/-- The product. -/
def Fr.mul (f g : Fr) : Fr := ⟨.mul f.n g.n, f.k + g.k⟩

/-- The substitution of fractions in a polynomial. -/
def Pol.fr {ι : Type} (s : Pol Ix) (σ : ι → Fr) : Pol ι → Fr
  | num n => ⟨num n, 0⟩
  | var i => σ i
  | add f g => Fr.add s (fr s σ f) (fr s σ g)
  | sub f g => Fr.sub s (fr s σ f) (fr s σ g)
  | mul f g => Fr.mul (fr s σ f) (fr s σ g)

theorem mulPow_val (s : Pol Ix) (x : Ix → ℝ) (k : ℕ) (t : Pol Ix) : (mulPow s k t).val x = s.val x ^ k * t.val x := by
  induction k with
  | zero => simp [mulPow]
  | succ k ih => rw [mulPow, Pol.val, ih, pow_succ]; ring

theorem Pol.fr_val {ι : Type} {s : Pol Ix} {x : Ix → ℝ} {σ : ι → Fr} {y : ι → ℝ} (h : ∀ i, (σ i).Is s x (y i)) (t : Pol ι) :
    (fr s σ t).Is s x (t.val y) := by
  have e : ∀ m n : ℕ, s.val x ^ sup m n = s.val x ^ (sup m n - m) * s.val x ^ m := fun m n => by rw [← pow_add, sub_add_sup]
  induction t with
  | num n => simp [fr, Fr.Is, val]
  | var i => exact h i
  | add f g hf hg =>
    unfold Fr.Is at hf hg ⊢
    rw [fr, Fr.add, val, mulPow_val, mulPow_val, hf, hg, val]
    linear_combination (-f.val y) * e (fr s σ f).k (fr s σ g).k - g.val y * (congrArg (s.val x ^ ·) (sup_comm (fr s σ f).k (fr s σ g).k) |>.trans (e _
        _))
  | sub f g hf hg =>
    unfold Fr.Is at hf hg ⊢
    rw [fr, Fr.sub, val, mulPow_val, mulPow_val, hf, hg, val]
    linear_combination (-f.val y) * e (fr s σ f).k (fr s σ g).k + g.val y * (congrArg (s.val x ^ ·) (sup_comm (fr s σ f).k (fr s σ g).k) |>.trans (e _
        _))
  | mul f g hf hg =>
    unfold Fr.Is at hf hg ⊢
    rw [fr, Fr.mul, val, hf, hg, val, pow_add]; ring

/-- The sign of a fraction. -/
theorem Fr.Is.nonneg {s : Pol Ix} {x : Ix → ℝ} {f : Fr} {v : ℝ} (h : f.Is s x v) (s0 : 0 < s.val x) (h0 : 0 ≤ f.n.val x) : 0 ≤ v := by
  rw [h] at h0
  exact nonneg_of_mul_nonneg_right h0 (pow_pos s0 _)

end KroneckerFiveBox
