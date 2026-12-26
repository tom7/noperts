module

public import Compact.PolyBox

@[expose] public section

/-!
# Systems of polynomial inequalities on a box, by a certificate

`Tree.sound`: polynomials `g₁, …, gₙ` in at most five variables are never all `≤ 0` at a point of a box where `p > 0`. The certificate is a tree of
bisections of the box with numbers `λᵢ ≥ 0` at each leaf, for which `∑ λᵢ gᵢ - p ≥ 0` on the box of the leaf: the kernel computes the Bernstein coefficients,
all at once as the digits of one large integer (see `Compact/PolyEval.lean`).

The polynomials are written as `Expr`: a formula for all types with `+`, `-`, `*` and numerals gives the expression and the real number (`Expr.val_add`, …).
-/

namespace Minimality.BoxCert

open Compact.Local

/-- A polynomial in the variables `var 0`, …, `var 4`. -/
inductive Expr where
  | num (n : ℕ)
  | var (i : Fin 5)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

namespace Expr

instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨sub⟩
instance : Mul Expr := ⟨mul⟩
instance (n : ℕ) : OfNat Expr n := ⟨num n⟩

/-- The value at `x`. -/
def val (x : V5 ℝ) : Expr → ℝ
  | num n => n
  | var i => x.at i
  | add a b => a.val x + b.val x
  | sub a b => a.val x - b.val x
  | mul a b => a.val x * b.val x

@[simp] theorem val_add (x : V5 ℝ) (a b : Expr) : (a + b).val x = a.val x + b.val x := rfl
@[simp] theorem val_sub (x : V5 ℝ) (a b : Expr) : (a - b).val x = a.val x - b.val x := rfl
@[simp] theorem val_mul (x : V5 ℝ) (a b : Expr) : (a * b).val x = a.val x * b.val x := rfl
@[simp] theorem val_num (x : V5 ℝ) (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : Expr).val x = OfNat.ofNat n := rfl
@[simp] theorem val_one (x : V5 ℝ) : (1 : Expr).val x = 1 := Nat.cast_one

/-- The larger degree, for each variable. -/
def sup (d e : Deg) : Deg := ⟨Nat.max d.x0 e.x0, Nat.max d.x1 e.x1, Nat.max d.x2 e.x2, Nat.max d.x3 e.x3, Nat.max d.x4 e.x4⟩

/-- The degree in each variable. -/
def deg : Expr → Deg
  | num _ => ⟨0, 0, 0, 0, 0⟩
  | var i => Deg.u i 1
  | add a b => sup a.deg b.deg
  | sub a b => sup a.deg b.deg
  | mul a b => a.deg.add b.deg

/-- A bound for the sum of the absolute values of the coefficients. -/
def bound : Expr → ℕ
  | num n => n
  | var _ => 1
  | add a b => Nat.add a.bound b.bound
  | sub a b => Nat.add a.bound b.bound
  | mul a b => Nat.mul a.bound b.bound

/-- The value at `xᵢ / wᵢ` times the powers of `w` for the degree. -/
def ev (x w : V5 ℤ) : Expr → ℤ
  | num n => Int.ofNat n
  | var i => x.at i
  | add a b => Int.add (Int.mul (wt x w ((sup a.deg b.deg).sub a.deg)) (a.ev x w)) (Int.mul (wt x w ((sup a.deg b.deg).sub b.deg)) (b.ev x w))
  | sub a b => Int.sub (Int.mul (wt x w ((sup a.deg b.deg).sub a.deg)) (a.ev x w)) (Int.mul (wt x w ((sup a.deg b.deg).sub b.deg)) (b.ev x w))
  | mul a b => Int.mul (a.ev x w) (b.ev x w)

theorem le_sup_left (d e : Deg) : d.le (sup d e) = true := by simp [Deg.le, sup]
theorem le_sup_right (d e : Deg) : e.le (sup d e) = true := by simp [Deg.le, sup]

/-- The large integer of an expression stands for its value. -/
theorem rep (K : Ctx) : ∀ e : Expr, Rep K e.deg e.bound (e.ev K.P K.Q) (e.val K.x)
  | num n => by
    have h := (Rep.one (K := K)).smul n
    rw [show Int.mul (n : ℤ) 1 = n from Int.mul_one _, Int.natAbs_natCast, mul_one, mul_one, Int.cast_natCast] at h
    exact h
  | var i => by
    have h := Rep.pt (K := K) i
    have e : (pts K.lo K.hi K.Y).at i = K.lo.at i + K.hi.at i * K.Y.at i := by fin_cases i <;> rfl
    show Rep K (Deg.u i 1) 1 ((pts K.lo K.hi K.Y).at i) (K.x.at i)
    rw [e]; exact h
  | add a b => ((rep K a).pad (le_sup_left _ _)).add ((rep K b).pad (le_sup_right _ _))
  | sub a b => ((rep K a).pad (le_sup_left _ _)).sub ((rep K b).pad (le_sup_right _ _))
  | mul a b => (rep K a).mul (rep K b)

theorem cts_val : ∀ e : Expr, Cts fun x => e.val x
  | num _ => fun _ _ => continuous_const
  | var i => fun x z => by simp only [val]; fin_cases i <;> simp only [V5.at, seg] <;> fun_prop
  | add a b => fun x z => (cts_val a x z).add (cts_val b x z)
  | sub a b => fun x z => (cts_val a x z).sub (cts_val b x z)
  | mul a b => fun x z => (cts_val a x z).mul (cts_val b x z)

end Expr

/-- The points `x` with `lo i ≤ den i * x i ≤ hi i`. -/
structure Box where
  (den : V5 ℕ)
  (lo hi : V5 ℤ)

namespace Box

/-- A bound for the numbers of the box, for each variable. -/
def size (B : Box) : V5 ℕ :=
  let f i := Nat.max (B.den.at i) (Nat.max (B.lo.at i).natAbs (B.hi.at i).natAbs)
  ⟨f 0, f 1, f 2, f 3, f 4⟩

theorem size_at (B : Box) (i : Fin 5) : B.size.at i = max (B.den.at i) (max (B.lo.at i).natAbs (B.hi.at i).natAbs) := by
  fin_cases i <;> rfl

/-- The half of the box with the smaller `x i`. -/
def left (B : Box) (i : ℕ) : Box := ⟨B.den.put i (2 * B.den.at i), B.lo.put i (2 * B.lo.at i), B.hi.put i (B.lo.at i + B.hi.at i)⟩
/-- The half of the box with the larger `x i`. -/
def right (B : Box) (i : ℕ) : Box := ⟨B.den.put i (2 * B.den.at i), B.lo.put i (B.lo.at i + B.hi.at i), B.hi.put i (2 * B.hi.at i)⟩

/-- The point is in the box. -/
def Mem (B : Box) (x : V5 ℝ) : Prop := In B.den B.lo B.hi x

theorem at_put {α : Type} (v : V5 α) (i j : Fin 5) (a : α) : (v.put i a).at j = if i = j then a else v.at j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem mem_or {B : Box} {x : V5 ℝ} (h : B.Mem x) (i : Fin 5) : (B.left i).Mem x ∨ (B.right i).Mem x := by
  rcases le_total (2 * (B.den.at i : ℝ) * x.at i) (B.lo.at i + B.hi.at i) with h1 | h1
  · left; intro j
    have hj := h j
    simp only [left, at_put]; split_ifs with e
    · subst e; push_cast; constructor <;> linarith
    · exact hj
  · right; intro j
    have hj := h j
    simp only [right, at_put]; split_ifs with e
    · subst e; push_cast; constructor <;> linarith
    · exact hj

/-- `e ≥ 0` on the box: the test. -/
def nonneg (B : Box) (e : Expr) : Bool :=
  let b := width (e.bound * mu B.size e.deg)
  let y := ys b e.deg
  (Nat.blt 0 B.den.x0 && Nat.blt 0 B.den.x1 && Nat.blt 0 B.den.x2 && Nat.blt 0 B.den.x3 && Nat.blt 0 B.den.x4) &&
    pos (mask b e.deg.size) (e.ev (pts B.lo B.hi y) (wts B.den y))

theorem nonneg_sound {B : Box} {e : Expr} (h : B.nonneg e = true) {x : V5 ℝ} (hx : B.Mem x) : 0 ≤ e.val x := by
  simp only [nonneg, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, hp⟩ := h
  have hd : ∀ i : Fin 5, 0 < B.den.at i := fun i => by fin_cases i <;> assumption
  refine closed_of_half (Expr.cts_val e) hd (fun x hx => ?_) hx
  let K : Ctx :=
    { lo := B.lo, hi := B.hi, den := B.den, B := B.size, Y := ys (width (e.bound * mu B.size e.deg)) e.deg, x := x
      y := ⟨yOf B.den.x0 B.lo.x0 B.hi.x0 x.x0, yOf B.den.x1 B.lo.x1 B.hi.x1 x.x1, yOf B.den.x2 B.lo.x2 B.hi.x2 x.x2,
        yOf B.den.x3 B.lo.x3 B.hi.x3 x.x3, yOf B.den.x4 B.lo.x4 B.hi.x4 x.x4⟩
      hx := fun i => by have := (yOf_spec (hx i).1 (hx i).2).1; fin_cases i <;> exact this
      hy := fun i => by have := (yOf_spec (hx i).1 (hx i).2).2; fin_cases i <;> exact this
      hl := fun i => by rw [size_at]; omega
      hh := fun i => by rw [size_at]; omega
      hd := hd
      hB := fun i => by rw [size_at]; omega }
  refine (Expr.rep K e).nonneg (d' := e.deg) (Nat.succ_pos _) (Deg.le_refl _) rfl ?_ hp
  rw [Ctx.m_eq]
  exact Nat.lt_log2_self

end Box

/-- `∑ λᵢ gᵢ`, without the terms where `λᵢ = 0`. -/
def comb : List ℕ → List Expr → Expr → Expr
  | 0 :: l, _ :: g, e => comb l g e
  | n :: l, a :: g, e => .add (.mul (.num n) a) (comb l g e)
  | _, _, e => e

theorem comb_le {x : V5 ℝ} : ∀ (l : List ℕ) (g : List Expr) (e : Expr), (∀ a ∈ g, a.val x ≤ 0) → (comb l g e).val x ≤ e.val x
  | [], g, e, _ => by cases g <;> exact le_rfl
  | n :: l, [], e, _ => by cases n <;> exact le_rfl
  | 0 :: l, a :: g, e, h => comb_le l g e fun b hb => h b (List.mem_cons_of_mem _ hb)
  | (n + 1) :: l, a :: g, e, h => by
    have h1 := comb_le l g e fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (n + 1)) (h a List.mem_cons_self)
    show ((n + 1 : ℕ) : ℝ) * a.val x + _ ≤ _
    linarith

/-- The certificate: bisect the box in the variable `i`, or the numbers `λᵢ`. -/
inductive Tree where
  | split (i : Fin 5) (l r : Tree)
  | leaf (l : List ℕ)

/-- `∑ λᵢ gᵢ - p ≥ 0` at each leaf. -/
def Tree.check (g : List Expr) (p : Expr) : Tree → Box → Bool
  | .split i l r, B => l.check g p (B.left i) && r.check g p (B.right i)
  | .leaf l, B => B.nonneg (comb l g (0 - p))

/-- **The certificate is correct.** -/
theorem Tree.sound {g : List Expr} {p : Expr} {x : V5 ℝ} (hg : ∀ a ∈ g, a.val x ≤ 0) :
    ∀ (T : Tree) (B : Box), T.check g p B = true → B.Mem x → p.val x ≤ 0
  | .split i l r, B, h, hx => by
    rw [check, Bool.and_eq_true] at h
    exact (Box.mem_or hx i).elim (sound hg l _ h.1) (sound hg r _ h.2)
  | .leaf l, B, h, hx => by
    have h1 := (Box.nonneg_sound h hx).trans (comb_le l g _ hg)
    have h2 : (0 - p : Expr).val x = 0 - p.val x := by show ((0 : ℕ) : ℝ) - _ = _; rw [Nat.cast_zero]
    linarith

/-- The box `[0, 1]⁵`. -/
def unit : Box := ⟨⟨1, 1, 1, 1, 1⟩, ⟨0, 0, 0, 0, 0⟩, ⟨1, 1, 1, 1, 1⟩⟩

end Minimality.BoxCert

end
