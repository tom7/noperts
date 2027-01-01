module

public import MinimalityExtra.TricappedInequalities.KroneckerFiveBox

/-!
# Signs of polynomials in six variables on closed dyadic boxes

The method of `KroneckerFiveBox` for six variables: the Bernstein coefficients of a polynomial on a box are the digits of a list of large integers.

* `BoxTree.sound`: divisions of the unit cube; at each leaf a given polynomial is not negative.
* `Fr`: fractions `n * p ^ e / s ^ k`, where `p ^ e` is a monomial in the first four variables with integer exponents, and `s` is a fixed polynomial.
  `fr`: the substitution of such fractions in a polynomial. `fr_val`: its value.
-/

@[expose] public section

namespace KroneckerSixBox

open KroneckerSign MvPolynomial
open KroneckerFiveBox (Pol addL smulL mulL padL small valL)
open KroneckerFiveBox.Pol (sup val sup_eq sup_comm sub_add_sup)

/-- The names of the six variables. -/
inductive Ix where
  | a | b | c | d | r | e
deriving DecidableEq, Fintype

/-- Six numbers, one for each variable. -/
structure Six where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  r : ℕ
  e : ℕ

/-- The entry with a given name. -/
def Six.get (q : Six) : Ix → ℕ
  | .a => q.a
  | .b => q.b
  | .c => q.c
  | .d => q.d
  | .r => q.r
  | .e => q.e

/-- The larger numbers. -/
def sups (m n : Six) : Six := ⟨sup m.a n.a, sup m.b n.b, sup m.c n.c, sup m.d n.d, sup m.r n.r, sup m.e n.e⟩

/-- Bounds for the degrees. -/
def deg : Pol Ix → Six
  | .num _ => ⟨0, 0, 0, 0, 0, 0⟩
  | .var .a => ⟨1, 0, 0, 0, 0, 0⟩
  | .var .b => ⟨0, 1, 0, 0, 0, 0⟩
  | .var .c => ⟨0, 0, 1, 0, 0, 0⟩
  | .var .d => ⟨0, 0, 0, 1, 0, 0⟩
  | .var .r => ⟨0, 0, 0, 0, 1, 0⟩
  | .var .e => ⟨0, 0, 0, 0, 0, 1⟩
  | .add s t => sups (deg s) (deg t)
  | .sub s t => sups (deg s) (deg t)
  | .mul s t => ⟨(deg s).a + (deg t).a, (deg s).b + (deg t).b, (deg s).c + (deg t).c, (deg s).d + (deg t).d, (deg s).r + (deg t).r,
      (deg s).e + (deg t).e⟩

/-- The product of the numbers `o i ^ (sup m i - m i)` for the first five variables. -/
def pad5 (o m n : Six) : ℕ :=
  o.a ^ (sup m.a n.a - m.a) * o.b ^ (sup m.b n.b - m.b) * (o.c ^ (sup m.c n.c - m.c) * (o.d ^ (sup m.d n.d - m.d) * o.r ^ (sup m.r n.r - m.r)))

/-- The product of the numbers `o i ^ (sup m i - m i)`. -/
def pad (o m n : Six) : ℕ := pad5 o m n * o.e ^ (sup m.e n.e - m.e)

/-- The homogeneous polynomial: `o i` is in the place of `1`, and `x i` in the place of the variable. -/
def ev (o x : Six) : Pol Ix → ℤ
  | .num n => .ofNat n
  | .var i => .ofNat (x.get i)
  | .add s t => Int.add (Int.mul (.ofNat (pad o (deg s) (deg t))) (ev o x s)) (Int.mul (.ofNat (pad o (deg t) (deg s))) (ev o x t))
  | .sub s t => Int.sub (Int.mul (.ofNat (pad o (deg s) (deg t))) (ev o x s)) (Int.mul (.ofNat (pad o (deg t) (deg s))) (ev o x t))
  | .mul s t => Int.mul (ev o x s) (ev o x t)

/-- A bound for the sum of the coefficients. -/
def bound (o x : Six) : Pol Ix → ℕ
  | .num n => n
  | .var i => x.get i
  | .add s t => pad o (deg s) (deg t) * bound o x s + pad o (deg t) (deg s) * bound o x t
  | .sub s t => pad o (deg s) (deg t) * bound o x s + pad o (deg t) (deg s) * bound o x t
  | .mul s t => bound o x s * bound o x t

/-- A box: the numbers `m i` and `p i`. -/
structure Box where
  m : Six
  p : Six

/-- The numbers in the place of `1`, for `v i = 1` and given `u i`. -/
def Box.one (B : Box) (u : Six) : Six :=
  ⟨B.p.a * (1 + u.a), B.p.b * (1 + u.b), B.p.c * (1 + u.c), B.p.d * (1 + u.d), B.p.r * (1 + u.r), B.p.e * (1 + u.e)⟩

/-- The numbers in the place of the variables. -/
def Box.pt (B : Box) (u : Six) : Six :=
  ⟨B.m.a + (B.m.a + 1) * u.a, B.m.b + (B.m.b + 1) * u.b, B.m.c + (B.m.c + 1) * u.c, B.m.d + (B.m.d + 1) * u.d, B.m.r + (B.m.r + 1) * u.r,
    B.m.e + (B.m.e + 1) * u.e⟩

/-- The homogeneous polynomial as a polynomial in `u e`. Here `p` and `m` belong to the variable `e`. -/
def evL (o x : Six) (p m : ℕ) : Pol Ix → List ℤ
  | .num n => [.ofNat n]
  | .var .e => [.ofNat m, .ofNat (m + 1)]
  | .var i => [.ofNat (x.get i)]
  | .add s t => addL (padL p (sup (deg s).e (deg t).e - (deg s).e) (smulL (.ofNat (pad5 o (deg s) (deg t))) (evL o x p m s)))
      (padL p (sup (deg t).e (deg s).e - (deg t).e) (smulL (.ofNat (pad5 o (deg t) (deg s))) (evL o x p m t)))
  | .sub s t => addL (padL p (sup (deg s).e (deg t).e - (deg s).e) (smulL (.ofNat (pad5 o (deg s) (deg t))) (evL o x p m s)))
      (padL p (sup (deg t).e (deg s).e - (deg t).e) (smulL (.negSucc 0) (smulL (.ofNat (pad5 o (deg t) (deg s))) (evL o x p m t))))
  | .mul s t => mulL (evL o x p m s) (evL o x p m t)

/-- The places of the variables. -/
def place (n : Six) : Ix → ℕ
  | .a => 1
  | .b => n.a + 1
  | .c => (n.a + 1) * (n.b + 1)
  | .d => (n.a + 1) * (n.b + 1) * (n.c + 1)
  | .r => (n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1)
  | .e => (n.a + 1) * (n.b + 1) * (n.c + 1) * (n.d + 1) * (n.r + 1)

/-- The powers of the base. -/
def powers (n : Six) (b : ℕ) : Six :=
  ⟨2 ^ b, 2 ^ (b * place n .b), 2 ^ (b * place n .c), 2 ^ (b * place n .d), 2 ^ (b * place n .r), 2 ^ (b * place n .e)⟩

/-- The powers of the base for the first five variables. -/
def powers5 (n : Six) (b : ℕ) : Six :=
  ⟨2 ^ b, 2 ^ (b * place n .b), 2 ^ (b * place n .c), 2 ^ (b * place n .d), 2 ^ (b * place n .r), 0⟩

/-- The test with `b` bits. -/
def nonnegAux (B : Box) (t : Pol Ix) (n : Six) (b : ℕ) : Bool :=
  Nat.ble (bound (B.one ⟨1, 1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1, 1⟩) t + 1) (2 ^ (b - 1)) && Nat.ble 1 b &&
    small b (place n .e) (evL (B.one (powers5 n b)) (B.pt (powers5 n b)) B.p.e B.m.e t)

/-- The test for a polynomial. -/
def nonneg (B : Box) (t : Pol Ix) : Bool := nonnegAux B t (deg t) (Nat.log2 (bound (B.one ⟨1, 1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1, 1⟩) t) + 2)

/-! ## The homogeneous polynomial over the real numbers -/

theorem Ix.sum {M : Type*} [AddCommMonoid M] (f : Ix → M) : ∑ i, f i = f .a + f .b + f .c + f .d + f .r + f .e := by
  rw [show (Finset.univ : Finset Ix) = {Ix.a, Ix.b, Ix.c, Ix.d, Ix.r, Ix.e} from rfl, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [add_assoc]

/-- The grading: one degree for each pair `u i, v i`. -/
def wt (x : Ix × Bool) : Ix → ℕ := Pi.single x.1 1

/-- The exponents: `v i` is replaced by `1`. -/
def expo (w : Ix → ℕ) (x : Ix × Bool) : ℕ := bif x.2 then w x.1 else 0

/-- The product of the powers. -/
def padR (o : Ix → ℝ) (m n : Six) : ℝ :=
  o .a ^ (sup m.a n.a - m.a) * o .b ^ (sup m.b n.b - m.b) * (o .c ^ (sup m.c n.c - m.c) * (o .d ^ (sup m.d n.d - m.d) * o .r ^ (sup m.r n.r - m.r))) *
    o .e ^ (sup m.e n.e - m.e)

/-- The homogeneous polynomial. -/
def evR (o x : Ix → ℝ) : Pol Ix → ℝ
  | .num n => n
  | .var i => x i
  | .add s t => padR o (deg s) (deg t) * evR o x s + padR o (deg t) (deg s) * evR o x t
  | .sub s t => padR o (deg s) (deg t) * evR o x s - padR o (deg t) (deg s) * evR o x t
  | .mul s t => evR o x s * evR o x t

/-- The product of the powers with given exponents. -/
def full (o : Ix → ℝ) (m : Six) : ℝ := o .a ^ m.a * o .b ^ m.b * (o .c ^ m.c * (o .d ^ m.d * o .r ^ m.r)) * o .e ^ m.e

theorem full_sup (o : Ix → ℝ) (m n : Six) : padR o m n * full o m = full o (sups m n) := by
  have e : ∀ (x : ℝ) (m n : ℕ), x ^ sup m n = x ^ (sup m n - m) * x ^ m := fun x m n => by rw [← pow_add, sub_add_sup]
  simp only [full, padR, sups]
  rw [e _ m.a, e _ m.b, e _ m.c, e _ m.d, e _ m.r, e _ m.e]; ring

theorem full_sup' (o : Ix → ℝ) (m n : Six) : padR o n m * full o n = full o (sups m n) := by
  rw [full_sup]; simp only [sups, sup_comm]

theorem evR_eq {o x y : Ix → ℝ} (h : ∀ i, x i = o i * y i) (t : Pol Ix) : evR o x t = full o (deg t) * t.val y := by
  induction t with
  | num n => simp [evR, full, deg, val]
  | var i => cases i <;> simp [evR, full, deg, val, h]
  | add s t hs ht =>
    rw [evR, hs, ht, val, show deg (Pol.add s t) = sups (deg s) (deg t) from rfl]
    linear_combination s.val y * full_sup o (deg s) (deg t) + t.val y * full_sup' o (deg s) (deg t)
  | sub s t hs ht =>
    rw [evR, hs, ht, val, show deg (Pol.sub s t) = sups (deg s) (deg t) from rfl]
    linear_combination s.val y * full_sup o (deg s) (deg t) - t.val y * full_sup' o (deg s) (deg t)
  | mul s t hs ht =>
    rw [evR, hs, ht, val, show deg (Pol.mul s t) = ⟨(deg s).a + (deg t).a, (deg s).b + (deg t).b, (deg s).c + (deg t).c, (deg s).d + (deg t).d,
      (deg s).r + (deg t).r, (deg s).e + (deg t).e⟩ from rfl]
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

theorem rep_pow {m : Ix → ℕ} {x : ℝ} {z n : ℕ} (h : Rep wt kk B ρ m x (z : ℤ) n) (k : ℕ) :
    Rep wt kk B ρ (k • m) (x ^ k) ((z ^ k : ℕ) : ℤ) (n ^ k) := by
  induction k with
  | zero => simpa using rep_num (kk := kk) (B := B) (ρ := ρ) 1
  | succ k ih =>
    have := ih.mul h
    rw [succ_nsmul, pow_succ, pow_succ, pow_succ, Nat.cast_mul]; exact this

variable {oR xR : Ix → ℝ} {o x ob xb : Six}

theorem rep_pad (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (m n : Six) :
    Rep wt kk B ρ (fun i => sup (m.get i) (n.get i) - m.get i) (padR oR m n) ((pad o m n : ℕ) : ℤ) (pad ob m n) := by
  have := (((rep_pow (ho .a) (sup m.a n.a - m.a)).mul (rep_pow (ho .b) (sup m.b n.b - m.b))).mul
    ((rep_pow (ho .c) (sup m.c n.c - m.c)).mul ((rep_pow (ho .d) (sup m.d n.d - m.d)).mul (rep_pow (ho .r) (sup m.r n.r - m.r))))).mul
    (rep_pow (ho .e) (sup m.e n.e - m.e))
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul] at this
  refine rep_congr this (fun i => ?_) rfl rfl rfl
  cases i <;> simp [Six.get]

theorem rep_ev (ho : ∀ i, Rep wt kk B ρ (Pi.single i 1) (oR i) (o.get i : ℤ) (ob.get i)) (hx : ∀ i,
    Rep wt kk B ρ (Pi.single i 1) (xR i) (x.get i : ℤ) (xb.get i))
    (t : Pol Ix) : Rep wt kk B ρ (deg t).get (evR oR xR t) (ev o x t) (bound ob xb t) := by
  have e1 : ∀ m n : Six, (fun i => sup (m.get i) (n.get i) - m.get i) + m.get = (sups m n).get := fun m n => by
    funext i
    cases i <;> exact sub_add_sup _ _
  have e2 : ∀ m n : Six, (fun i => sup (n.get i) (m.get i) - n.get i) + n.get = (sups m n).get := fun m n => by
    rw [e1]; simp only [sups, sup_comm]
  induction t with
  | num n =>
    exact rep_congr (rep_num n) (fun i => by cases i <;> rfl) rfl rfl rfl
  | var i =>
    exact rep_congr (hx i) (fun j => by cases i <;> cases j <;> rfl) rfl rfl rfl
  | add s t hs ht =>
    have a := (rep_pad ho (deg s) (deg t)).mul hs
    have b := (rep_pad ho (deg t) (deg s)).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.add b
  | sub s t hs ht =>
    have a := (rep_pad ho (deg s) (deg t)).mul hs
    have b := (rep_pad ho (deg t) (deg s)).mul ht
    rw [e1] at a; rw [e2] at b
    exact a.sub b
  | mul s t hs ht =>
    exact rep_congr (hs.mul ht) (fun i => by cases i <;> rfl) rfl rfl rfl

end Rep

/-! ## Different monomials have different places -/

theorem weight_apply (d : Ix × Bool →₀ ℕ) (i : Ix) : Finsupp.weight wt d i = d (i, true) + d (i, false) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, wt, smul_eq_mul, Ix.sum]
  cases i <;> simp

theorem separates (n : Six) : Separates wt (expo (place n)) n.get := by
  intro d d' hd hd' e
  have k : ∀ i, d (i, true) + d (i, false) = n.get i := fun i => by rw [← weight_apply, hd]
  have k' : ∀ i, d' (i, true) + d' (i, false) = n.get i := fun i => by rw [← weight_apply, hd']
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Ix.sum, expo, place, Bool.cond_true, Bool.cond_false, mul_zero, add_zero, mul_one] at e
  have l : ∀ i, d (i, true) < n.get i + 1 := fun i => by have := k i; omega
  have l' : ∀ i, d' (i, true) < n.get i + 1 := fun i => by have := k' i; omega
  obtain ⟨a, e⟩ := KroneckerFiveBox.radix (A := n.a + 1)
    (y := d (.b, true) + (n.b + 1) * (d (.c, true) + (n.c + 1) * (d (.d, true) + (n.d + 1) * (d (.r, true) + (n.r + 1) * d (.e, true)))))
    (y' := d' (.b, true) + (n.b + 1) * (d' (.c, true) + (n.c + 1) * (d' (.d, true) + (n.d + 1) * (d' (.r, true) + (n.r + 1) * d' (.e, true)))))
    (l .a) (l' .a) (by linarith)
  obtain ⟨b, e⟩ := KroneckerFiveBox.radix (l .b) (l' .b) e
  obtain ⟨c, e⟩ := KroneckerFiveBox.radix (l .c) (l' .c) e
  obtain ⟨g, e⟩ := KroneckerFiveBox.radix (l .d) (l' .d) e
  obtain ⟨r, e⟩ := KroneckerFiveBox.radix (l .r) (l' .r) e
  have u : ∀ i, d (i, true) = d' (i, true) := fun i => by cases i; exacts [a, b, c, g, r, e]
  ext ⟨i, x⟩
  cases x
  · have := k i; have := k' i; have := u i; omega
  · exact u i

/-! ## The test is correct -/

/-- The point is in the closed box. -/
def Box.Mem (B : Box) (x : Ix → ℝ) : Prop := ∀ i, 0 < B.p.get i ∧ (B.m.get i : ℝ) ≤ B.p.get i * x i ∧ B.p.get i * x i ≤ B.m.get i + 1

/-- The numbers `u i`, `v i`. -/
def point (u v : Ix → ℝ) (x : Ix × Bool) : ℝ := bif x.2 then u x.1 else v x.1

theorem rep_box (B : Box) (n : Six) (b : ℕ) (u v : Ix → ℝ) (t : Pol Ix) :
    Rep wt (expo (place n)) (2 ^ b) (point u v) (deg t).get (evR (fun i => B.p.get i * (v i + u i)) (fun i =>
        B.m.get i * v i + (B.m.get i + 1) * u i) t)
      (ev (B.one (powers n b)) (B.pt (powers n b)) t) (bound (B.one ⟨1, 1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1, 1⟩) t) := by
  have hu : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (u i) (((powers n b).get i : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, true)
    refine rep_congr this (fun _ => rfl) rfl ?_ rfl
    cases i <;> simp [expo, place, powers, Six.get, pow_mul]
  have hv : ∀ i, Rep wt (expo (place n)) (2 ^ b) (point u v) (Pi.single i 1) (v i) ((1 : ℕ) : ℤ) 1 := fun i => by
    have := Rep.var (wt := wt) (kk := expo (place n)) (B := 2 ^ b) (ρ := point u v) (i, false)
    exact rep_congr this (fun _ => rfl) rfl (by simp [expo]) rfl
  refine rep_ev (fun i => ?_) (fun i => ?_) t
  · have := ((hv i).add (hu i)).smul (B.p.get i)
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.one, Six.get]
    · cases i <;> simp [Box.one, Six.get]
  · have := ((hv i).smul (B.m.get i)).add ((hu i).smul ((B.m.get i + 1 : ℕ) : ℤ))
    refine rep_congr this (fun _ => rfl) ?_ ?_ ?_
    · simp
    · cases i <;> simp [Box.pt, Six.get]
    · cases i <;> simp only [Box.pt, Six.get, Int.natAbs_natCast, mul_one]

open KroneckerFiveBox in
/-- The list has the right value. -/
theorem valL_ev {o x o' x' : Six} {p m X : ℕ} (ho : o'.a = o.a ∧ o'.b = o.b ∧ o'.c = o.c ∧ o'.d = o.d ∧ o'.r = o.r ∧ o'.e = p * (1 + X))
    (hx : x'.a = x.a ∧ x'.b = x.b ∧ x'.c = x.c ∧ x'.d = x.d ∧ x'.r = x.r ∧ x'.e = m + (m + 1) * X) (t : Pol Ix) :
    valL X (evL o x p m t) = ev o' x' t := by
  have h5 : ∀ m n, pad5 o' m n = pad5 o m n := fun m n => by unfold pad5; rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1]
  have hP : ∀ m n, ((pad o' m n : ℕ) : ℤ) = pad5 o m n * ((p : ℤ) * (1 + X)) ^ (sup m.e n.e - m.e) := fun m n => by
    rw [pad, h5, ho.2.2.2.2.2]; push_cast; rfl
  induction t with
  | num n => simp [evL, ev, valL]
  | var i =>
    cases i <;> simp only [evL, ev, valL, Six.get, hx, Int.ofNat_eq_natCast, mul_zero, add_zero]
    push_cast; ring
  | add s t hs ht =>
    change _ = ((pad o' (deg s) (deg t) : ℕ) : ℤ) * ev o' x' s + ((pad o' (deg t) (deg s) : ℕ) : ℤ) * ev o' x' t
    rw [evL, valL_add, valL_pad, valL_pad, valL_smul, valL_smul, hs, ht, hP, hP, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; ring
  | sub s t hs ht =>
    change _ = ((pad o' (deg s) (deg t) : ℕ) : ℤ) * ev o' x' s - ((pad o' (deg t) (deg s) : ℕ) : ℤ) * ev o' x' t
    rw [evL, valL_add, valL_pad, valL_pad, valL_smul, valL_smul, valL_smul, hs, ht, hP, hP, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
      show Int.negSucc 0 = -1 from rfl]; ring
  | mul s t hs ht =>
    change _ = ev o' x' s * ev o' x' t
    rw [evL, valL_mul, hs, ht]

/-- **The test for a box.** -/
theorem nonneg_sound {B : Box} {t : Pol Ix} (h : nonneg B t = true) {x : Ix → ℝ} (hx : B.Mem x) : 0 ≤ t.val x := by
  unfold nonneg at h
  generalize Nat.log2 _ + 2 = b at h
  simp only [nonnegAux, Bool.and_eq_true] at h
  obtain ⟨⟨h2, h1⟩, h4⟩ := h
  have hb : 0 < b := Nat.le_of_ble_eq_true h1
  have h2 : bound (B.one ⟨1, 1, 1, 1, 1, 1⟩) (B.pt ⟨1, 1, 1, 1, 1, 1⟩) t < 2 ^ (b - 1) := Nat.le_of_ble_eq_true h2
  have r := rep_box B (deg t) b (fun i => B.p.get i * x i - B.m.get i) (fun i => B.m.get i + 1 - B.p.get i * x i) t
  rw [evR_eq (y := x) (fun i => by ring)] at r
  have P : 0 < full (fun i => (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i))) (deg t) := by
    have : ∀ i, (0 : ℝ) < (B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i)) := fun i => by
      have : (0 : ℝ) < B.p.get i := Nat.cast_pos.2 (hx i).1
      ring_nf; exact this
    have q : ∀ i (k : ℕ), (0 : ℝ) < ((B.p.get i : ℝ) * (B.m.get i + 1 - B.p.get i * x i + (B.p.get i * x i - B.m.get i))) ^ k :=
      fun i k => pow_pos (this i) k
    exact mul_pos (mul_pos (mul_pos (q _ _) (q _ _)) (mul_pos (q _ _) (mul_pos (q _ _) (q _ _)))) (q _ _)
  obtain ⟨N, e, hN⟩ := KroneckerFiveBox.small_sound hb _ h4
  have e' : ev (B.one (powers (deg t) b)) (B.pt (powers (deg t) b)) t = N :=
    (valL_ev (X := 2 ^ (b * place (deg t) .e)) (o := B.one (powers5 (deg t) b)) (x := B.pt (powers5 (deg t) b)) (o' := B.one (powers (deg t) b))
      (x' := B.pt (powers (deg t) b)) (p := B.p.e) (m := B.m.e)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ t).symm.trans e
  rw [e'] at r
  refine nonneg_of_mul_nonneg_right (Rep.nonneg hb (separates _) r h2 hN ?_) P
  rintro ⟨i, _ | _⟩
  · have := (hx i).2.2; simp only [point, Bool.cond_false]; linarith
  · have := (hx i).2.1; simp only [point, Bool.cond_true]; linarith

/-- The lower half. -/
def Box.lo (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a, B.m.b, B.m.c, B.m.d, B.m.r, B.m.e⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b, B.m.c, B.m.d, B.m.r, B.m.e⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c, B.m.d, B.m.r, B.m.e⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d, B.m.r, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d, B.p.r, B.p.e⟩⟩
  | .r => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, 2 * B.m.r, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, 2 * B.p.r, B.p.e⟩⟩
  | .e => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, B.m.r, 2 * B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, B.p.r, 2 * B.p.e⟩⟩

/-- The upper half. -/
def Box.hi (B : Box) : Ix → Box
  | .a => ⟨⟨2 * B.m.a + 1, B.m.b, B.m.c, B.m.d, B.m.r, B.m.e⟩, ⟨2 * B.p.a, B.p.b, B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .b => ⟨⟨B.m.a, 2 * B.m.b + 1, B.m.c, B.m.d, B.m.r, B.m.e⟩, ⟨B.p.a, 2 * B.p.b, B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .c => ⟨⟨B.m.a, B.m.b, 2 * B.m.c + 1, B.m.d, B.m.r, B.m.e⟩, ⟨B.p.a, B.p.b, 2 * B.p.c, B.p.d, B.p.r, B.p.e⟩⟩
  | .d => ⟨⟨B.m.a, B.m.b, B.m.c, 2 * B.m.d + 1, B.m.r, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, 2 * B.p.d, B.p.r, B.p.e⟩⟩
  | .r => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, 2 * B.m.r + 1, B.m.e⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, 2 * B.p.r, B.p.e⟩⟩
  | .e => ⟨⟨B.m.a, B.m.b, B.m.c, B.m.d, B.m.r, 2 * B.m.e + 1⟩, ⟨B.p.a, B.p.b, B.p.c, B.p.d, B.p.r, 2 * B.p.e⟩⟩

theorem Box.Mem.split {B : Box} {x : Ix → ℝ} (h : B.Mem x) (i : Ix) : (B.lo i).Mem x ∨ (B.hi i).Mem x := by
  have key : ∀ {m p : ℕ} {y : ℝ}, 0 < p ∧ (m : ℝ) ≤ p * y ∧ p * y ≤ m + 1 →
      (0 < 2 * p ∧ ((2 * m : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y ≤ (2 * m : ℕ) + 1) ∨
      (0 < 2 * p ∧ ((2 * m + 1 : ℕ) : ℝ) ≤ (2 * p : ℕ) * y ∧ (2 * p : ℕ) * y ≤ (2 * m + 1 : ℕ) + 1) := fun {m p y} ⟨h1, h2, h3⟩ => by
    push_cast
    rcases le_total (2 * (p * y)) (2 * m + 1 : ℝ) with k | k
    · left; exact ⟨by omega, by linarith, by linarith⟩
    · right; exact ⟨by omega, by linarith, by linarith⟩
  refine (key (h i)).imp (fun k j => ?_) fun k j => ?_
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d | exact h .r | exact h .e
  · cases i <;> cases j <;> first | exact k | exact h .a | exact h .b | exact h .c | exact h .d | exact h .r | exact h .e

/-- Divisions of a box. The entry at a leaf is a name. -/
inductive BoxTree (α : Type) where
  | L (k : α)
  | N (i : Ix) (s t : BoxTree α)

/-- The boxes at the leaves, with their names. -/
def BoxTree.leaves {α : Type} : BoxTree α → Box → List (Box × α)
  | L k, B => [(B, k)]
  | N i s t, B => s.leaves (B.lo i) ++ t.leaves (B.hi i)

/-- **Divisions of a box.** What holds at every leaf holds in the box. -/
theorem BoxTree.sound {α : Type} {x : Ix → ℝ} {p : Prop} : ∀ (T : BoxTree α) (B : Box), (∀ l ∈ T.leaves B, l.1.Mem x → p) → B.Mem x → p
  | L _, _, h, hx => h _ (List.mem_singleton.2 rfl) hx
  | N i s t, _, h, hx => (hx.split i).elim (BoxTree.sound s _ fun l hl => h l (List.mem_append_left _ hl))
      (BoxTree.sound t _ fun l hl => h l (List.mem_append_right _ hl))

/-- The unit cube. -/
def Box.unit : Box := ⟨⟨0, 0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 1, 1⟩⟩

theorem Box.unit_mem {x : Ix → ℝ} (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1) : Box.unit.Mem x := fun i => by
  have := h i
  cases i <;> simpa [Box.unit, Six.get] using this

/-! ## Fractions -/

/-- The fraction `n * a ^ a * b ^ b * c ^ c * d ^ d / s ^ k`, with integer exponents of the first four variables. -/
structure Fr where
  n : Pol Ix
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  k : ℕ

/-- The product with a power. -/
def mulPow (s : Pol Ix) : ℕ → Pol Ix → Pol Ix
  | 0, t => t
  | k + 1, t => .mul s (mulPow s k t)

theorem mulPow_val (s : Pol Ix) (x : Ix → ℝ) (k : ℕ) (t : Pol Ix) : (mulPow s k t).val x = s.val x ^ k * t.val x := by
  induction k with
  | zero => simp [mulPow]
  | succ k ih => rw [mulPow, val, ih, pow_succ]; ring

/-- The smaller one of two integers. -/
def inf (m n : ℤ) : ℤ := m - ((m - n).toNat : ℤ)

/-- The product of a polynomial with the powers that are needed for smaller exponents. -/
def Fr.up (s : Pol Ix) (f g : Fr) : Pol Ix :=
  mulPow s (sup f.k g.k - f.k) (mulPow (.var .a) (f.a - g.a).toNat (mulPow (.var .b) (f.b - g.b).toNat (mulPow (.var .c) (f.c - g.c).toNat
    (mulPow (.var .d) (f.d - g.d).toNat f.n))))

/-- The sum. -/
def Fr.add (s : Pol Ix) (f g : Fr) : Fr := ⟨.add (f.up s g) (g.up s f), inf f.a g.a, inf f.b g.b, inf f.c g.c, inf f.d g.d, sup f.k g.k⟩
/-- The difference. -/
def Fr.sub (s : Pol Ix) (f g : Fr) : Fr := ⟨.sub (f.up s g) (g.up s f), inf f.a g.a, inf f.b g.b, inf f.c g.c, inf f.d g.d, sup f.k g.k⟩
/-- The product. -/
def Fr.mul (f g : Fr) : Fr := ⟨.mul f.n g.n, f.a + g.a, f.b + g.b, f.c + g.c, f.d + g.d, f.k + g.k⟩

/-- The substitution of fractions in a polynomial. -/
def fr {ι : Type} (s : Pol Ix) (σ : ι → Fr) : Pol ι → Fr
  | .num n => ⟨.num n, 0, 0, 0, 0, 0⟩
  | .var i => σ i
  | .add f g => Fr.add s (fr s σ f) (fr s σ g)
  | .sub f g => Fr.sub s (fr s σ f) (fr s σ g)
  | .mul f g => Fr.mul (fr s σ f) (fr s σ g)

/-- The product of the powers of the variables. -/
noncomputable def mono (x : Ix → ℝ) (a b c d : ℤ) : ℝ := x .a ^ a * x .b ^ b * (x .c ^ c * x .d ^ d)

/-- The fraction has the value `v` at the point. -/
def Fr.Is (s : Pol Ix) (x : Ix → ℝ) (f : Fr) (v : ℝ) : Prop := s.val x ^ f.k * v = f.n.val x * mono x f.a f.b f.c f.d

section

variable {s : Pol Ix} {x : Ix → ℝ}

theorem inf_comm (m n : ℤ) : inf m n = inf n m := by unfold inf; omega

theorem zpow_inf {y : ℝ} (hy : y ≠ 0) (m n : ℤ) : y ^ m = y ^ (m - n).toNat * y ^ inf m n := by
  rw [← zpow_natCast, ← zpow_add₀ hy]; congr 1; unfold inf; omega

theorem Fr.up_val (h0 : ∀ i, i ≠ .r → i ≠ .e → x i ≠ 0) (f g : Fr) {v : ℝ} (h : f.Is s x v) :
    (f.up s g).val x * mono x (inf f.a g.a) (inf f.b g.b) (inf f.c g.c) (inf f.d g.d) = s.val x ^ sup f.k g.k * v := by
  have e : s.val x ^ sup f.k g.k = s.val x ^ (sup f.k g.k - f.k) * s.val x ^ f.k := by rw [← pow_add, sub_add_sup]
  unfold Fr.Is at h
  rw [e, mul_assoc, h]
  simp only [Fr.up, mulPow_val, mono, val]
  rw [zpow_inf (h0 .a (by decide) (by decide)) f.a g.a, zpow_inf (h0 .b (by decide) (by decide)) f.b g.b,
    zpow_inf (h0 .c (by decide) (by decide)) f.c g.c, zpow_inf (h0 .d (by decide) (by decide)) f.d g.d]
  ring

theorem Fr.Is.sub (h0 : ∀ i, i ≠ .r → i ≠ .e → x i ≠ 0) {f g : Fr} {v w : ℝ} (hf : f.Is s x v) (hg : g.Is s x w) : (Fr.sub s f g).Is s x (v - w) := by
  have a := Fr.up_val h0 f g hf
  have b := Fr.up_val h0 g f hg
  rw [inf_comm g.a, inf_comm g.b, inf_comm g.c, inf_comm g.d, KroneckerFiveBox.Pol.sup_comm g.k] at b
  unfold Fr.Is; rw [Fr.sub, val]; linear_combination b - a

theorem Fr.Is.add (h0 : ∀ i, i ≠ .r → i ≠ .e → x i ≠ 0) {f g : Fr} {v w : ℝ} (hf : f.Is s x v) (hg : g.Is s x w) : (Fr.add s f g).Is s x (v + w) := by
  have a := Fr.up_val h0 f g hf
  have b := Fr.up_val h0 g f hg
  rw [inf_comm g.a, inf_comm g.b, inf_comm g.c, inf_comm g.d, KroneckerFiveBox.Pol.sup_comm g.k] at b
  unfold Fr.Is; rw [Fr.add, val]; linear_combination -b - a

theorem Fr.Is.mul (h0 : ∀ i, i ≠ .r → i ≠ .e → x i ≠ 0) {f g : Fr} {v w : ℝ} (hf : f.Is s x v) (hg : g.Is s x w) : (Fr.mul f g).Is s x (v * w) := by
  unfold Fr.Is at hf hg ⊢
  have e : mono x (f.a + g.a) (f.b + g.b) (f.c + g.c) (f.d + g.d) = mono x f.a f.b f.c f.d * mono x g.a g.b g.c g.d := by
    unfold mono
    rw [zpow_add₀ (h0 .a (by decide) (by decide)), zpow_add₀ (h0 .b (by decide) (by decide)), zpow_add₀ (h0 .c (by decide) (by decide)),
      zpow_add₀ (h0 .d (by decide) (by decide))]
    ring
  rw [Fr.mul, val]; simp only
  rw [e, pow_add]
  linear_combination (s.val x ^ g.k * w) * hf + (f.n.val x * mono x f.a f.b f.c f.d) * hg

theorem fr_val (h0 : ∀ i, i ≠ .r → i ≠ .e → x i ≠ 0) {ι : Type} {σ : ι → Fr} {y : ι → ℝ} (h : ∀ i, (σ i).Is s x (y i)) (t : Pol ι) :
    (fr s σ t).Is s x (t.val y) := by
  induction t with
  | num n => simp [fr, Fr.Is, val, mono]
  | var i => exact h i
  | add f g hf hg => exact hf.add h0 hg
  | sub f g hf hg => exact hf.sub h0 hg
  | mul f g hf hg => exact hf.mul h0 hg

/-- The sign of a fraction. -/
theorem Fr.Is.nonneg {f : Fr} {v : ℝ} (h : f.Is s x v) (s0 : 0 < s.val x) (h0 : ∀ i, i ≠ .r → i ≠ .e → 0 < x i) (hn : 0 ≤ f.n.val x) : 0 ≤ v := by
  have m : 0 < mono x f.a f.b f.c f.d :=
    mul_pos (mul_pos (zpow_pos (h0 .a (by decide) (by decide)) _) (zpow_pos (h0 .b (by decide) (by decide)) _))
      (mul_pos (zpow_pos (h0 .c (by decide) (by decide)) _) (zpow_pos (h0 .d (by decide) (by decide)) _))
  exact nonneg_of_mul_nonneg_right (h ▸ mul_nonneg hn m.le) (pow_pos s0 _)

end

end KroneckerSixBox
