module

public import Pipeline.KCapDecode

@[expose] public section

/-!
# Polynomials in one parameter as exact scalars

A certificate for a one-parameter family of solids has entries that are polynomials in the parameter `w`.
Here `w` runs over an interval `[A, B]` that starts at (or near) a root of a monic cubic
`m = w³ - 3 w² - w - 1`, the minimal polynomial of the square of the tribonacci constant, and only parameters
with `m(w) ≥ 0` are allowed.

The lower bound `lo` of a polynomial `p` is good at a double level:  If `m` does not divide `p`, it is interval
arithmetic on `[A, B]`.  If `p = m q`, then `p ≥ 0` as soon as the lower bound of `q` is nonnegative.
So a quantity that vanishes at the snub cube and grows along the curve has lower bound `0`.
-/

namespace Noperts.Pipeline.KCap.Curve

/-- A polynomial in `w` with rational coefficients, constant term first. -/
structure WQ where
  c : List ℚ
deriving DecidableEq, Inhabited

namespace WQ

def evalL : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a :: l, w => a + w * evalL l w

noncomputable def eval (x : WQ) (w : ℝ) : ℝ := evalL x.c w

/-- Removes zero leading coefficients. -/
def trim : List ℚ → List ℚ
  | [] => []
  | a :: l => match trim l with
    | [] => if a = 0 then [] else [a]
    | b :: t => a :: b :: t

theorem evalL_trim (w : ℝ) : ∀ l, evalL (trim l) w = evalL l w
  | [] => rfl
  | a :: l => by
    have ih := evalL_trim w l
    unfold trim
    split
    · next h =>
      rw [h] at ih
      split_ifs with ha
      · simp [evalL, ← ih, ha]
      · simp [evalL, ← ih]
    · next b t h => rw [h] at ih; simp only [evalL] at ih ⊢; rw [ih]

def addL : List ℚ → List ℚ → List ℚ
  | [], m => m
  | l, [] => l
  | a :: l, b :: m => (a + b) :: addL l m

theorem evalL_addL (w : ℝ) : ∀ l m, evalL (addL l m) w = evalL l w + evalL m w
  | [], m => by simp [addL, evalL]
  | a :: l, [] => by simp [addL, evalL]
  | a :: l, b :: m => by simp only [addL, evalL, evalL_addL w l m]; push_cast; ring

def scaleL (q : ℚ) (l : List ℚ) : List ℚ := l.map (q * ·)

theorem evalL_scaleL (w : ℝ) (q : ℚ) : ∀ l, evalL (scaleL q l) w = q * evalL l w
  | [] => by simp [scaleL, evalL]
  | a :: l => by
    have := evalL_scaleL w q l
    simp only [scaleL, List.map_cons, evalL] at this ⊢
    rw [this]; push_cast; ring

def mulL : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => addL (scaleL a m) (0 :: mulL l m)

theorem evalL_mulL (w : ℝ) : ∀ l m, evalL (mulL l m) w = evalL l w * evalL m w
  | [], m => by simp [mulL, evalL]
  | a :: l, m => by
    simp only [mulL, evalL_addL, evalL_scaleL, evalL, evalL_mulL w l m]; push_cast; ring

/-- Division by the cubic `m`: `(q, r0, r1, r2)` with `p = m q + r0 + r1 w + r2 w²`. -/
def divM : List ℚ → List ℚ × ℚ × ℚ × ℚ
  | [] => ([], 0, 0, 0)
  | a :: l => let (q, r0, r1, r2) := divM l; (r2 :: q, a + r2, r0 + r2, r1 + 3 * r2)

noncomputable def mR (w : ℝ) : ℝ := w ^ 3 - 3 * w ^ 2 - w - 1

theorem evalL_divM (w : ℝ) : ∀ l, evalL l w =
    mR w * evalL (divM l).1 w + (divM l).2.1 + (divM l).2.2.1 * w + (divM l).2.2.2 * w ^ 2
  | [] => by simp [divM, evalL]
  | a :: l => by
    have := evalL_divM w l
    simp only [divM, evalL]
    rw [this]; push_cast; simp only [mR]; ring

/-- Interval Horner on `[A, B]`, `0 ≤ A`. -/
def range (A B : ℚ) : List ℚ → ℚ × ℚ
  | [] => (0, 0)
  | a :: l => let (lo, hi) := range A B l
    (a + (if 0 ≤ lo then A * lo else B * lo), a + (if 0 ≤ hi then B * hi else A * hi))

theorem range_mem {A B : ℚ} {w : ℝ} (hA : 0 ≤ A) (h1 : (A : ℝ) ≤ w) (h2 : w ≤ B) :
    ∀ l, ((range A B l).1 : ℝ) ≤ evalL l w ∧ evalL l w ≤ ((range A B l).2 : ℝ)
  | [] => by simp [range, evalL]
  | a :: l => by
    obtain ⟨i1, i2⟩ := range_mem hA h1 h2 l
    have hA' : (0 : ℝ) ≤ A := by exact_mod_cast hA
    have hw : 0 ≤ w := hA'.trans h1
    simp only [range, evalL]
    constructor
    · split_ifs with h
      · have h' : (0 : ℝ) ≤ (range A B l).1 := by exact_mod_cast h
        push_cast; nlinarith [mul_le_mul_of_nonneg_left i1 hw, mul_le_mul_of_nonneg_right h1 h']
      · have h' : ((range A B l).1 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
        push_cast; nlinarith [mul_le_mul_of_nonneg_left i1 hw, mul_le_mul_of_nonpos_right h2 h']
    · split_ifs with h
      · have h' : (0 : ℝ) ≤ (range A B l).2 := by exact_mod_cast h
        push_cast; nlinarith [mul_le_mul_of_nonneg_left i2 hw, mul_le_mul_of_nonneg_right h2 h']
      · have h' : ((range A B l).2 : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
        push_cast; nlinarith [mul_le_mul_of_nonneg_left i2 hw, mul_le_mul_of_nonpos_right h1 h']

/-- The lower bound. -/
def loL (A B : ℚ) (l : List ℚ) : ℚ :=
  let d := divM l
  if d.2.1 = 0 ∧ d.2.2.1 = 0 ∧ d.2.2.2 = 0 ∧ 0 ≤ (range A B d.1).1 then 0 else (range A B l).1

theorem loL_le {A B : ℚ} {w : ℝ} (hA : 0 ≤ A) (h1 : (A : ℝ) ≤ w) (h2 : w ≤ B) (hm : 0 ≤ mR w)
    (l : List ℚ) : (loL A B l : ℝ) ≤ evalL l w := by
  simp only [loL]
  split_ifs with h
  · obtain ⟨h0, h1', h2', h3⟩ := h
    rw [evalL_divM w l, h0, h1', h2']
    have h3' : (0 : ℝ) ≤ (range A B (divM l).1).1 := by exact_mod_cast h3
    have := h3'.trans (range_mem hA h1 h2 (divM l).1).1
    have := mul_nonneg hm this
    push_cast; linarith
  · exact (range_mem hA h1 h2 l).1

end WQ

/-- The ends of the parameter interval, `2⁻³³` apart. -/
def wA : ℚ := 7264885143 / 2147483648
def wB : ℚ := 29059540573 / 8589934592

/-- The parameters: in `[wA, wB]` and not below the square of the tribonacci constant. -/
def Good (w : ℝ) : Prop := (wA : ℝ) ≤ w ∧ w ≤ wB ∧ 0 ≤ WQ.mR w

instance : ExactScalarOps WQ where
  zero := ⟨[]⟩
  one := ⟨[1]⟩
  add a b := ⟨WQ.trim (WQ.addL a.c b.c)⟩
  mul a b := ⟨WQ.trim (WQ.mulL a.c b.c)⟩
  scale q a := ⟨WQ.trim (WQ.scaleL q a.c)⟩
  isZero a := a.c.isEmpty
  lo a := WQ.loL wA wB a.c

/-- The value at a good parameter. -/
@[reducible] noncomputable def valAt {w : ℝ} (hw : Good w) : ExactScalarVal WQ where
  val a := a.eval w
  val_zero := by simp [ExactScalarOps.zero, WQ.eval, WQ.evalL]
  val_one := by simp [ExactScalarOps.one, WQ.eval, WQ.evalL]
  val_add a b := by simp only [ExactScalarOps.add, WQ.eval, WQ.evalL_trim, WQ.evalL_addL]
  val_mul a b := by simp only [ExactScalarOps.mul, WQ.eval, WQ.evalL_trim, WQ.evalL_mulL]
  val_scale q a := by simp only [ExactScalarOps.scale, WQ.eval, WQ.evalL_trim, WQ.evalL_scaleL]
  val_of_isZero a h := by
    have : a.c = [] := by simpa [ExactScalarOps.isZero] using h
    simp [WQ.eval, this, WQ.evalL]
  lo_le_val a := WQ.loL_le (by norm_num [wA]) hw.1 hw.2.1 hw.2.2 a.c

end Noperts.Pipeline.KCap.Curve
