module

public import Nopert

@[expose] public section

/-!
# Arithmetic in `ℤ[√5]`

Integer pairs for the numbers `re + im √5`, vectors of them, and their signs, for checks in the kernel.
-/

namespace DeltoidalHexecontahedron.Deformation

/-- The number `re + im √5`. -/
structure Z5 where
  re : ℤ
  im : ℤ
deriving DecidableEq

/-- Vectors over `ℤ[√5]`. -/
abbrev ZV := Fin 3 → Z5

namespace Z5
def neg (a : Z5) : Z5 := ⟨-a.re, -a.im⟩
def sub (a b : Z5) : Z5 := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : Z5) : Z5 := ⟨a.re * b.re + 5 * (a.im * b.im), a.re * b.im + a.im * b.re⟩
/-- The number is positive. -/
def pos (a : Z5) : Bool :=
  if 0 ≤ a.re then
    if 0 ≤ a.im then decide (a.re ≠ 0) || decide (a.im ≠ 0) else decide (5 * (a.im * a.im) < a.re * a.re)
  else decide (0 < a.im) && decide (a.re * a.re < 5 * (a.im * a.im))
/-- The real value. -/
noncomputable def val (a : Z5) : ℝ := a.re + a.im * √5
end Z5

open Z5

theorem h55 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
theorem h5 : (0 : ℝ) < √5 := by positivity

theorem val_neg (a : Z5) : (neg a).val = -a.val := by simp [neg, val]; ring
theorem val_sub (a b : Z5) : (sub a b).val = a.val - b.val := by simp [sub, val]; ring
theorem val_mul (a b : Z5) : (mul a b).val = a.val * b.val := by
  simp only [mul, val]; push_cast; linear_combination (-(a.im : ℝ) * b.im) * h55

theorem val_pos {a : Z5} (h : a.pos = true) : 0 < a.val := by
  have h1 := h5
  have h2 := h55
  unfold pos at h
  unfold val
  split_ifs at h with h3 h4
  · have h3' : (0 : ℝ) ≤ a.re := by exact_mod_cast h3
    have h4' : (0 : ℝ) ≤ a.im := by exact_mod_cast h4
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have : (0 : ℝ) < a.re := lt_of_le_of_ne h3' (by exact_mod_cast h.symm)
      positivity
    · have : (0 : ℝ) < a.im := lt_of_le_of_ne h4' (by exact_mod_cast h.symm)
      positivity
  · have h3' : (0 : ℝ) ≤ a.re := by exact_mod_cast h3
    have h : 5 * ((a.im : ℝ) * a.im) < a.re * a.re := by exact_mod_cast of_decide_eq_true h
    have : -(a.im * √5) < (a.re : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 h3' ?_
      linear_combination h + (a.im : ℝ) ^ 2 * h2
    linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h4 : (0 : ℝ) < a.im := by exact_mod_cast h.1
    have h : (a.re : ℝ) * a.re < 5 * ((a.im : ℝ) * a.im) := by exact_mod_cast h.2
    have : -(a.re : ℝ) < a.im * √5 := by
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      linear_combination h - (a.im : ℝ) ^ 2 * h2
    linarith

def dotZ (a b : ZV) : Z5 :=
  ⟨(a 0).re * (b 0).re + (a 1).re * (b 1).re + (a 2).re * (b 2).re +
      5 * ((a 0).im * (b 0).im + (a 1).im * (b 1).im + (a 2).im * (b 2).im),
    (a 0).re * (b 0).im + (a 1).re * (b 1).im + (a 2).re * (b 2).im +
      ((a 0).im * (b 0).re + (a 1).im * (b 1).re + (a 2).im * (b 2).re)⟩

def crossZ (a b : ZV) : ZV :=
  ![sub (mul (a 1) (b 2)) (mul (a 2) (b 1)), sub (mul (a 2) (b 0)) (mul (a 0) (b 2)),
    sub (mul (a 0) (b 1)) (mul (a 1) (b 0))]

def veq (a b : ZV) : Bool := decide (a 0 = b 0) && decide (a 1 = b 1) && decide (a 2 = b 2)

theorem eq_of_veq {a b : ZV} (h : veq a b = true) : a = b := by
  simp only [veq, Bool.and_eq_true, decide_eq_true_eq] at h
  funext i
  fin_cases i
  exacts [h.1.1, h.1.2, h.2]

/-- The inner product, written out. -/
def dotR (a b : ℝ³) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

def crossR (a b : ℝ³) : ℝ³ := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The real vector. -/
noncomputable def rv (a : ZV) : ℝ³ := WithLp.toLp 2 fun i => (a i).val

theorem dotR_add (a b c : ℝ³) : dotR a (b + c) = dotR a b + dotR a c := by simp [dotR]; ring
theorem dotR_smul (a b : ℝ³) (t : ℝ) : dotR a (t • b) = t * dotR a b := by simp [dotR]; ring
theorem dotR_sub (a b c : ℝ³) : dotR a (b - c) = dotR a b - dotR a c := by simp [dotR]; ring
theorem continuous_dotR (a : ℝ³) : Continuous (dotR a) := by unfold dotR; fun_prop

theorem val_dotZ (a b : ZV) : (dotZ a b).val = dotR (rv a) (rv b) := by
  simp only [dotZ, dotR, rv, val]
  push_cast
  linear_combination (-(((a 0).im : ℝ) * (b 0).im + (a 1).im * (b 1).im + (a 2).im * (b 2).im)) * h55

theorem rv_crossZ (a b : ZV) : rv (crossZ a b) = crossR (rv a) (rv b) := by
  ext i
  fin_cases i <;> simp [rv, crossZ, crossR, val_sub, val_mul]

/-- The number, or its negative. -/
def flip (b : Bool) (a : Z5) : Z5 := if b then neg a else a

theorem val_flip (b : Bool) (a : Z5) : (flip b a).val = (if b then -1 else 1) * a.val := by
  cases b <;> simp [flip, val_neg]

end DeltoidalHexecontahedron.Deformation

end
