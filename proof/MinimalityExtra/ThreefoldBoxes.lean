module

public import MinimalityExtra
public import MinimalityExtra.EdgeShadowLevel
public import MinimalityExtra.LinearDepth

/-!
# Solids with seven faces and a threefold axis

Take three planes `⟪eᵢ, x⟫ + z / h = 1` that a third of a turn permutes, three planes `⟪fᵢ, x⟫ - β z / h = g q / m`, and the plane `z = 0`.
If each of the solids below has a strictly inward motion on a box of parameters, one witness (a view and a motion, affine in the parameters)
shows this for the whole box. The first part has the arithmetic: polynomials of degree at most 3 in four variables of absolute value at most 1,
with integer coefficients in units of `2 ^ (-44)`, and a bound for the error.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ThreefoldBoxes

/-! ### Polynomials -/

/-- Polynomials in `n` variables with integer coefficients, as nested lists. -/
def Po : ℕ → Type
  | 0 => ℤ
  | n + 1 => List (Po n)

section Lists
variable {α : Type}

def addL (f : α → α → α) : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => f a b :: addL f p q

def sumL (f : α → ℤ) : List α → ℤ
  | [] => 0
  | a :: p => f a + sumL f p

noncomputable def evalL (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => f a + x * evalL f x p

/-- The product of a coefficient and a polynomial, up to degree `d`, and a bound for the rest. -/
def smulL (f : ℕ → α → α → α × ℤ) (N : α → ℤ) : ℕ → α → List α → List α × ℤ
  | _, _, [] => ([], 0)
  | 0, a, b :: q => let u := f 0 a b; ([u.1], u.2 + N a * sumL N q)
  | d + 1, a, b :: q => let u := f (d + 1) a b; let w := smulL f N d a q; (u.1 :: w.1, u.2 + w.2)

def mulL (f : ℕ → α → α → α × ℤ) (N : α → ℤ) (g : α → α → α) (o : α) : ℕ → List α → List α → List α × ℤ
  | _, [], _ => ([], 0)
  | 0, a :: p, q => let s := smulL f N 0 a q; (s.1, s.2 + sumL N p * sumL N q)
  | d + 1, a :: p, q => let s := smulL f N (d + 1) a q; let w := mulL f N g o d p q; (addL g s.1 (o :: w.1), s.2 + w.2)

def upL (f : ℕ → α → ℤ) : ℕ → ℕ → ℕ → List α → ℤ
  | _, _, _, [] => 0
  | c₀, c₁, c₂, a :: p => f c₀ a + upL f c₁ c₂ c₁ p

variable {e : α → ℝ} {N : α → ℤ} {x : ℝ}

theorem evalL_addL {g : α → α → α} (h : ∀ a b, e (g a b) = e a + e b) (p q : List α) :
    evalL e x (addL g p q) = evalL e x p + evalL e x q := by
  induction p generalizing q with
  | nil => simp [addL, evalL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, evalL]
    | cons b q => simp only [addL, evalL, h, ih]; ring

theorem abs_evalL_le (hx : |x| ≤ 1) (h : ∀ a, |e a| ≤ N a) (p : List α) : |evalL e x p| ≤ sumL N p := by
  induction p with
  | nil => simp [evalL, sumL]
  | cons a p ih =>
    simp only [evalL, sumL, Int.cast_add]
    have h1 := abs_add_le (e a) (x * evalL e x p)
    have h2 : |x * evalL e x p| ≤ 1 * |evalL e x p| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    linarith [h a]

theorem abs_mul_le {u v : ℝ} {U V : ℤ} (hu : |u| ≤ U) (hv : |v| ≤ V) : |u * v| ≤ ((U * V : ℤ) : ℝ) := by
  rw [abs_mul]; push_cast; exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

theorem shift_le {u v : ℝ} (hx : |x| ≤ 1) (h : |u| ≤ v) : |x * u| ≤ v := by
  rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg x]

theorem smulL_sound {f : ℕ → α → α → α × ℤ} (hx : |x| ≤ 1) (hN : ∀ a, |e a| ≤ N a)
    (hf : ∀ d a b, |e (f d a b).1 - e a * e b| ≤ (f d a b).2) (d : ℕ) (a : α) (q : List α) :
    |evalL e x (smulL f N d a q).1 - e a * evalL e x q| ≤ (smulL f N d a q).2 := by
  induction q generalizing d with
  | nil => cases d <;> simp [smulL, evalL]
  | cons b q ih =>
    cases d with
    | zero =>
      simp only [smulL, evalL, mul_zero, add_zero, Int.cast_add]
      have h1 := shift_le hx (abs_mul_le (hN a) (abs_evalL_le hx hN q))
      rw [show e (f 0 a b).1 - e a * (e b + x * evalL e x q) =
        (e (f 0 a b).1 - e a * e b) - x * (e a * evalL e x q) by ring]
      exact (abs_sub _ _).trans (add_le_add (hf 0 a b) h1)
    | succ d =>
      simp only [smulL, evalL, Int.cast_add]
      rw [show e (f (d + 1) a b).1 + x * evalL e x (smulL f N d a q).1 - e a * (e b + x * evalL e x q) =
        (e (f (d + 1) a b).1 - e a * e b) + x * (evalL e x (smulL f N d a q).1 - e a * evalL e x q) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hf _ a b) (shift_le hx (ih d)))

theorem mulL_sound {f : ℕ → α → α → α × ℤ} {g : α → α → α} {o : α} (hx : |x| ≤ 1) (hN : ∀ a, |e a| ≤ N a)
    (hf : ∀ d a b, |e (f d a b).1 - e a * e b| ≤ (f d a b).2) (hg : ∀ a b, e (g a b) = e a + e b) (ho : e o = 0)
    (d : ℕ) (p q : List α) :
    |evalL e x (mulL f N g o d p q).1 - evalL e x p * evalL e x q| ≤ (mulL f N g o d p q).2 := by
  induction p generalizing d with
  | nil => cases d <;> simp [mulL, evalL]
  | cons a p ih =>
    cases d with
    | zero =>
      simp only [mulL, evalL, Int.cast_add]
      have h1 := shift_le hx (abs_mul_le (abs_evalL_le hx hN p) (abs_evalL_le hx hN q))
      rw [show evalL e x (smulL f N 0 a q).1 - (e a + x * evalL e x p) * evalL e x q =
        (evalL e x (smulL f N 0 a q).1 - e a * evalL e x q) - x * (evalL e x p * evalL e x q) by ring]
      exact (abs_sub _ _).trans (add_le_add (smulL_sound hx hN hf 0 a q) h1)
    | succ d =>
      simp only [mulL, evalL, Int.cast_add, evalL_addL hg, ho]
      rw [show evalL e x (smulL f N (d + 1) a q).1 + (0 + x * evalL e x (mulL f N g o d p q).1) -
          (e a + x * evalL e x p) * evalL e x q =
        (evalL e x (smulL f N (d + 1) a q).1 - e a * evalL e x q) +
          x * (evalL e x (mulL f N g o d p q).1 - evalL e x p * evalL e x q) by ring]
      exact (abs_add_le _ _).trans (add_le_add (smulL_sound hx hN hf _ a q) (shift_le hx (ih d)))

/-- What is known about a monomial: it is 1, or an even power, or anything of absolute value at most 1. -/
def Good : ℕ → ℝ → Prop
  | 0, m => m = 1
  | 1, m => 0 ≤ m ∧ m ≤ 1
  | _ + 2, m => |m| ≤ 1

theorem Good.sq {c : ℕ} {m : ℝ} (hc : c ≠ 0) (hx : |x| ≤ 1) (h : Good c m) : Good c (m * x * x) := by
  have hx2 : x * x ≤ 1 := by nlinarith [abs_mul_abs_self x, abs_nonneg x]
  match c, h with
  | 1, h => exact ⟨by have := mul_nonneg h.1 (mul_self_nonneg x); linarith [mul_assoc m x x],
      by rw [mul_assoc]; nlinarith [h.1, h.2, mul_self_nonneg x]⟩
  | c + 2, h =>
    simp only [Good] at h ⊢
    rw [mul_assoc, abs_mul, abs_of_nonneg (mul_self_nonneg x)]
    nlinarith [abs_nonneg m, mul_self_nonneg x]

theorem upL_sound {f : ℕ → α → ℤ} (hx : |x| ≤ 1) (hf : ∀ c a m, Good c m → m * e a ≤ f c a) (p : List α) :
    ∀ (c₀ c₁ c₂ : ℕ) (m : ℝ), c₁ ≠ 0 → c₂ ≠ 0 → Good c₀ m → Good c₁ (m * x) → Good c₂ (m * x * x) →
      m * evalL e x p ≤ upL f c₀ c₁ c₂ p := by
  induction p with
  | nil => intros; simp [evalL, upL]
  | cons a p ih =>
    intro c₀ c₁ c₂ m h1 h2 g0 g1 g2
    have := ih c₁ c₂ c₁ (m * x) h2 h1 g1 g2 (g1.sq h1 hx)
    simp only [evalL, upL, Int.cast_add]
    linarith [hf c₀ a m g0, mul_assoc m x (evalL e x p)]
end Lists

namespace Po

def add : (n : ℕ) → Po n → Po n → Po n
  | 0 => fun a b => Int.add a b
  | n + 1 => addL (add n)

def neg : (n : ℕ) → Po n → Po n
  | 0 => fun a => Int.neg a
  | n + 1 => List.map (neg n)

def zero : (n : ℕ) → Po n
  | 0 => (0 : ℤ)
  | _ + 1 => []

/-- The sum of the absolute values of the coefficients. -/
def norm : (n : ℕ) → Po n → ℤ
  | 0 => fun a => (Int.natAbs a : ℤ)
  | n + 1 => sumL (norm n)

def count : (n : ℕ) → Po n → ℤ
  | 0 => fun _ => 1
  | n + 1 => sumL (count n)

/-- A polynomial without variables is an integer. -/
def toZ (a : Po 0) : ℤ := a

/-- The unit of the coefficients is `1 / B`. -/
def B : ℤ := 17592186044416

def round : (n : ℕ) → Po n → Po n
  | 0 => fun a => Int.fdiv a B
  | n + 1 => List.map (round n)

def mul : (n : ℕ) → ℕ → Po n → Po n → Po n × ℤ
  | 0 => fun _ a b => (Int.mul a b, 0)
  | n + 1 => mulL (mul n) (norm n) (add n) (zero n)

def evenFlag : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 2

/-- An upper bound for a monomial times a polynomial. -/
def up : (n : ℕ) → ℕ → Po n → ℤ
  | 0 => fun c (a : ℤ) => match c with
    | 0 => a
    | 1 => max a 0
    | _ + 2 => (Int.natAbs a : ℤ)
  | n + 1 => fun c => upL (up n) c 2 (evenFlag c)

noncomputable def eval (t : ℕ → ℝ) : (n : ℕ) → Po n → ℝ
  | 0 => fun (a : ℤ) => (a : ℝ)
  | n + 1 => evalL (eval t n) (t n)

variable {t : ℕ → ℝ}

theorem eval_add : ∀ (n : ℕ) (a b : Po n), eval t n (add n a b) = eval t n a + eval t n b
  | 0, a, b => Int.cast_add (R := ℝ) (toZ a) (toZ b)
  | n + 1, a, b => evalL_addL (eval_add n) a b

theorem eval_neg : ∀ (n : ℕ) (a : Po n), eval t n (neg n a) = -eval t n a
  | 0, a => Int.cast_neg (R := ℝ) (toZ a)
  | n + 1, a => by
    change evalL (eval t n) (t n) (List.map (neg n) a) = -evalL (eval t n) (t n) a
    induction (a : List (Po n)) with
    | nil => simp [evalL]
    | cons b p ih => simp only [List.map, evalL, ih, eval_neg n b]; ring

theorem eval_zero : ∀ n : ℕ, eval t n (zero n) = 0
  | 0 => Int.cast_zero (R := ℝ)
  | _ + 1 => rfl

variable (ht : ∀ i, |t i| ≤ 1)
include ht

theorem abs_eval_le : ∀ (n : ℕ) (a : Po n), |eval t n a| ≤ norm n a
  | 0, a => by
    change |((toZ a : ℤ) : ℝ)| ≤ (((Int.natAbs (toZ a) : ℕ) : ℤ) : ℝ)
    rw [Int.natCast_natAbs, Int.cast_abs]
  | n + 1, a => abs_evalL_le (ht n) (abs_eval_le n) a

theorem mul_sound : ∀ (n d : ℕ) (a b : Po n), |eval t n (mul n d a b).1 - eval t n a * eval t n b| ≤ (mul n d a b).2
  | 0, _, a, b => by
    change |((Int.mul (toZ a) (toZ b) : ℤ) : ℝ) - ((toZ a : ℤ) : ℝ) * ((toZ b : ℤ) : ℝ)| ≤ ((0 : ℤ) : ℝ)
    rw [show (Int.mul (toZ a) (toZ b) : ℤ) = toZ a * toZ b from rfl]; push_cast; simp
  | n + 1, d, a, b => mulL_sound (ht n) (abs_eval_le ht n) (mul_sound n) (eval_add n) (eval_zero n) d a b

theorem round_sound : ∀ (n : ℕ) (a : Po n), |eval t n a - eval t n (round n a) * B| ≤ count n a * B
  | 0, a => by
    change |((toZ a : ℤ) : ℝ) - ((Int.fdiv (toZ a) B : ℤ) : ℝ) * B| ≤ ((1 : ℤ) : ℝ) * B
    have hB : (0 : ℤ) < B := by decide
    have h1 := Int.mul_fdiv_add_fmod (toZ a) B
    have h2 := Int.fmod_nonneg_of_pos (toZ a) hB
    have h3 := Int.fmod_lt_of_pos (toZ a) hB
    have h4 : ((toZ a : ℤ) : ℝ) - ((Int.fdiv (toZ a) B : ℤ) : ℝ) * B = ((Int.fmod (toZ a) B : ℤ) : ℝ) := by
      rw [← Int.cast_mul, ← Int.cast_sub]; congr 1; linarith
    rw [h4, ← Int.cast_abs, ← Int.cast_mul, Int.cast_le, abs_of_nonneg h2]; linarith
  | n + 1, a => by
    change |evalL (eval t n) (t n) a - evalL (eval t n) (t n) (List.map (round n) a) * B| ≤ (sumL (count n) a : ℤ) * B
    induction (a : List (Po n)) with
    | nil => simp [evalL, sumL]
    | cons b p ih =>
      simp only [List.map, evalL, sumL, Int.cast_add]
      rw [show eval t n b + t n * evalL (eval t n) (t n) p -
          (eval t n (round n b) + t n * evalL (eval t n) (t n) (List.map (round n) p)) * (B : ℝ) =
        (eval t n b - eval t n (round n b) * B) + t n * (evalL (eval t n) (t n) p -
          evalL (eval t n) (t n) (List.map (round n) p) * B) by ring, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (round_sound n b) (shift_le (ht n) ih))

theorem up_sound : ∀ (n c : ℕ) (a : Po n) (m : ℝ), Good c m → m * eval t n a ≤ up n c a
  | 0, c, a, m, h => by
    match c, h with
    | 0, h =>
      change m * ((toZ a : ℤ) : ℝ) ≤ ((toZ a : ℤ) : ℝ)
      rw [show m = 1 from h, one_mul]
    | 1, h =>
      change m * ((toZ a : ℤ) : ℝ) ≤ ((max (toZ a) 0 : ℤ) : ℝ)
      rw [Int.cast_max, Int.cast_zero]
      rcases le_total ((toZ a : ℤ) : ℝ) 0 with h0 | h0
      · exact (mul_nonpos_of_nonneg_of_nonpos h.1 h0).trans (le_max_right _ _)
      · exact (mul_le_of_le_one_left h0 h.2).trans (le_max_left _ _)
    | c + 2, h =>
      change m * ((toZ a : ℤ) : ℝ) ≤ (((Int.natAbs (toZ a) : ℕ) : ℤ) : ℝ)
      rw [Int.natCast_natAbs, Int.cast_abs]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h)
  | n + 1, c, a, m, h => by
    refine upL_sound (ht n) (fun c a m => up_sound n c a m) a c 2 (evenFlag c) m (by decide) ?_ h ?_ ?_
    · match c with
      | 0 => decide
      | 1 => decide
      | _ + 2 => simp [evenFlag]
    · have hm : |m| ≤ 1 := by
        match c, h with
        | 0, h => rw [show m = 1 from h]; simp
        | 1, h => exact abs_le.2 ⟨by linarith [h.1], h.2⟩
        | _ + 2, h => exact h
      change |m * t n| ≤ 1
      rw [mul_comm]; exact shift_le (ht n) hm
    · match c, h with
      | 0, h => exact Good.sq (c := 1) one_ne_zero (ht n) ⟨by rw [show m = 1 from h]; norm_num, (show m = 1 from h).le⟩
      | 1, h => exact Good.sq (c := 1) one_ne_zero (ht n) h
      | _ + 2, h => exact Good.sq (c := 2) two_ne_zero (ht n) h
end Po

/-! ### Polynomials with an error -/

/-- A polynomial in four variables, and a bound for the error, both in units of `2 ^ (-44)`. -/
structure TM where
  p : Po 4
  r : ℤ

namespace TM
open Po

def mul (S T : TM) : TM :=
  let u := Po.mul 4 3 S.p T.p
  let hi := u.2 + S.r * Po.norm 4 T.p + Po.norm 4 S.p * T.r + S.r * T.r
  ⟨Po.round 4 u.1, Int.fdiv hi B + 1 + Po.count 4 u.1⟩

instance : Add TM := ⟨fun S T => ⟨Po.add 4 S.p T.p, S.r + T.r⟩⟩
instance : Sub TM := ⟨fun S T => ⟨Po.add 4 S.p (Po.neg 4 T.p), S.r + T.r⟩⟩
instance : Mul TM := ⟨mul⟩
def const (n : ℤ) : Po 4 := [[[[n]]]]
instance : IntCast TM := ⟨fun n => ⟨const (n * B), 0⟩⟩

/-- `c + h₀ t₀ + h₁ t₁ + h₂ t₂ + h₃ t₃` -/
def affP (c h₀ h₁ h₂ h₃ : ℤ) : Po 4 := [[[[c, h₀], [h₁]], [[h₂]]], [[[h₃]]]]
def aff (c h₀ h₁ h₂ h₃ : ℤ) : TM := ⟨affP c h₀ h₁ h₂ h₃, 0⟩

def isNeg (T : TM) : Bool := decide (Po.up 4 0 T.p + T.r < 0)

/-- The number `x` is enclosed by `T` at the point `t`. -/
def Rel (t : ℕ → ℝ) (T : TM) (x : ℝ) : Prop := |eval t 4 T.p - x * B| ≤ T.r

variable {t : ℕ → ℝ} {S T : TM} {x y : ℝ}

theorem Rel.add (hS : Rel t S x) (hT : Rel t T y) : Rel t (S + T) (x + y) := by
  change |eval t 4 (Po.add 4 S.p T.p) - (x + y) * B| ≤ ((S.r + T.r : ℤ) : ℝ)
  rw [eval_add, Int.cast_add, show eval t 4 S.p + eval t 4 T.p - (x + y) * (B : ℝ) =
    (eval t 4 S.p - x * B) + (eval t 4 T.p - y * B) by ring]
  exact (abs_add_le _ _).trans (add_le_add hS hT)

theorem Rel.sub (hS : Rel t S x) (hT : Rel t T y) : Rel t (S - T) (x - y) := by
  change |eval t 4 (Po.add 4 S.p (Po.neg 4 T.p)) - (x - y) * B| ≤ ((S.r + T.r : ℤ) : ℝ)
  rw [eval_add, eval_neg, Int.cast_add, show eval t 4 S.p + -eval t 4 T.p - (x - y) * (B : ℝ) =
    (eval t 4 S.p - x * B) - (eval t 4 T.p - y * B) by ring]
  exact (abs_sub _ _).trans (add_le_add hS hT)

theorem Rel.int (n : ℤ) : Rel t (n : TM) (n : ℝ) := by
  change |eval t 4 (const (n * B)) - (n : ℝ) * B| ≤ ((0 : ℤ) : ℝ)
  simp [const, eval, evalL]

theorem Rel.aff (c h₀ h₁ h₂ h₃ : ℤ) :
    Rel t (aff c h₀ h₁ h₂ h₃) ((c + h₀ * t 0 + h₁ * t 1 + h₂ * t 2 + h₃ * t 3) / B) := by
  change |eval t 4 (affP c h₀ h₁ h₂ h₃) - _ * (B : ℝ)| ≤ ((0 : ℤ) : ℝ)
  have hB : (B : ℝ) ≠ 0 := by norm_num [B]
  rw [div_mul_cancel₀ _ hB]
  simp only [affP, eval, evalL, Int.cast_zero, abs_nonpos_iff]; ring

theorem Rel.mul (ht : ∀ i, |t i| ≤ 1) (hS : Rel t S x) (hT : Rel t T y) : Rel t (S * T) (x * y) := by
  have hB : (0 : ℝ) < B := by norm_num [B]
  set u := Po.mul 4 3 S.p T.p with hu
  set hi : ℤ := u.2 + S.r * Po.norm 4 T.p + Po.norm 4 S.p * T.r + S.r * T.r with hhi
  change |eval t 4 (Po.round 4 u.1) - x * y * B| ≤ ((Int.fdiv hi B + 1 + Po.count 4 u.1 : ℤ) : ℝ)
  have h1 : |eval t 4 u.1 - eval t 4 S.p * eval t 4 T.p| ≤ u.2 := mul_sound ht 4 3 S.p T.p
  have h2 := round_sound ht 4 u.1
  have h3 := abs_mul_le hS (abs_eval_le ht 4 T.p)
  have h4 := abs_mul_le (abs_eval_le ht 4 S.p) hT
  have h5 := abs_mul_le hS hT
  have h6 : (hi : ℝ) ≤ ((Int.fdiv hi B + 1 : ℤ) : ℝ) * B := by
    have hB' : (0 : ℤ) < B := by decide
    have := Int.mul_fdiv_add_fmod hi B
    have := Int.fmod_lt_of_pos hi hB'
    rw [← Int.cast_mul, Int.cast_le]; linarith
  rw [hhi] at h6
  push_cast at h3 h4 h5 h6 ⊢
  refine le_of_mul_le_mul_right ?_ hB
  rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB]
  rw [abs_le] at h1 h2 h3 h4 h5 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

theorem Rel.neg_of_isNeg (ht : ∀ i, |t i| ≤ 1) (hT : Rel t T x) (h : T.isNeg = true) : x < 0 := by
  have hB : (0 : ℝ) < B := by norm_num [B]
  have h1 := up_sound ht 4 0 T.p 1 rfl
  have h2 : ((Po.up 4 0 T.p + T.r : ℤ) : ℝ) < 0 := by exact_mod_cast of_decide_eq_true h
  have h3 := (abs_le.1 hT).1
  push_cast at h2
  by_contra h4
  nlinarith [mul_nonneg (not_lt.1 h4) hB.le]
end TM

/-! ### The solid and the rows -/

section Rows
variable {R : Type} [Add R] [Sub R] [Mul R] [IntCast R]

/-- The parameters `a`, `b`, `ρ`, `s` and some polynomials in them. -/
structure Par (R : Type) where
  (a b ρ s m q h g β : R)

def mkPar (a b ρ s : R) : Par R :=
  let m := ((2 : ℤ) : R) - s
  let q := ((1 : ℤ) : R) - s + s * s
  ⟨a, b, ρ, s, m, q, b * m + a * q, ρ * a, ρ * b⟩

/-- The view, the turn and the shift. -/
structure Wit (R : Type) where
  (u₀ u₁ u₂ w₀ w₁ r t₀ t₁ t₂ : R)

def twice (x : R) : R := x + x

/-- Twice the values of the outer normals at `e₀`, `e₁` and the axis. -/
def cov (P : Par R) : ℕ → R × R × R
  | 0 => (twice P.ρ, ((0 : ℤ) : R) - P.ρ, ((2 : ℤ) : R))
  | 1 => (((0 : ℤ) : R) - P.ρ, twice P.ρ, ((2 : ℤ) : R))
  | 2 => (((0 : ℤ) : R) - P.ρ, ((0 : ℤ) : R) - P.ρ, ((2 : ℤ) : R))
  | 3 => (((1 : ℤ) : R) - twice P.s, ((1 : ℤ) : R) + P.s, ((0 : ℤ) : R) - twice P.b)
  | 4 => (P.s - ((2 : ℤ) : R), ((1 : ℤ) : R) - twice P.s, ((0 : ℤ) : R) - twice P.b)
  | 5 => (((1 : ℤ) : R) + P.s, P.s - ((2 : ℤ) : R), ((0 : ℤ) : R) - twice P.b)
  | _ => (((0 : ℤ) : R), ((0 : ℤ) : R), ((-2 : ℤ) : R))

/-- The vertices, with a common denominator as the fourth coordinate. -/
def vert (P : Par R) : ℕ → R × R × R × R
  | 0 => (((0 : ℤ) : R), ((0 : ℤ) : R), ((1 : ℤ) : R), ((1 : ℤ) : R))
  | 1 => (((0 : ℤ) : R) - twice (P.a * P.s), twice (P.a - P.a * P.s), ((0 : ℤ) : R), P.m)
  | 2 => (twice (P.a * P.s - P.a), ((0 : ℤ) : R) - twice P.a, ((0 : ℤ) : R), P.m)
  | 3 => (twice P.a, twice (P.a * P.s), ((0 : ℤ) : R), P.m)
  | 4 => (((0 : ℤ) : R) - twice (P.h * P.s), twice (P.h - P.h * P.s), (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 5 => (twice (P.h * P.s - P.h), ((0 : ℤ) : R) - twice P.h, (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 6 => (twice P.h, twice (P.h * P.s), (((1 : ℤ) : R) - P.g) * (P.q * P.m), P.m * (P.q + P.β * P.m))
  | 7 => (twice P.h, twice P.h, P.m * P.m - P.g * P.q, P.m * (P.m + P.β))
  | 8 => (((0 : ℤ) : R) - twice P.h, ((0 : ℤ) : R), P.m * P.m - P.g * P.q, P.m * (P.m + P.β))
  | _ => (((0 : ℤ) : R), ((0 : ℤ) : R) - twice P.h, P.m * P.m - P.g * P.q, P.m * (P.m + P.β))

/-- The three faces of a vertex. -/
def faces : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 2)
  | 1 => (3, 4, 6)
  | 2 => (4, 5, 6)
  | 3 => (5, 3, 6)
  | 4 => (3, 4, 1)
  | 5 => (4, 5, 2)
  | 6 => (5, 3, 0)
  | 7 => (0, 1, 3)
  | 8 => (1, 2, 4)
  | _ => (2, 0, 5)

/-- The rate at which the view moves away from the plane of a face. -/
def wall (P : Par R) (W : Wit R) (f : ℕ) : R := (cov P f).1 * W.u₀ + (cov P f).2.1 * W.u₁ + (cov P f).2.2 * W.u₂

/-- The velocity of a vertex, times twice its denominator. -/
def vel (l : R) (W : Wit R) (X : R × R × R × R) : R × R × R :=
  let z := l * X.2.2.1
  (twice (z * W.w₀ + W.r * (X.1 - twice X.2.1) + X.2.2.2 * W.t₀),
    twice (z * W.w₁ + W.r * (twice X.1 - X.2.1) + X.2.2.2 * W.t₁),
    twice (X.2.2.2 * W.t₂) - (((1 : ℤ) : R) - l) * (W.w₀ * (twice X.1 - X.2.1) + W.w₁ * (twice X.2.1 - X.1)))

def pair (N M : R × R × R) : R := N.1 * M.1 + N.2.1 * M.2.1 + N.2.2 * M.2.2
end Rows

/-- The row of two faces `f`, `g` at a vertex: `true` if both are on the same side. -/
def rowOK (i j : Bool) (p q m n : TM) : Bool :=
  if i = j then true else if i then (p * n - q * m).isNeg else (q * m - p * n).isNeg

def vertOK (P : Par TM) (l : TM) (W : Wit TM) (fr : ℕ → Bool) (v : ℕ) : Bool :=
  let F := faces v
  if fr F.1 = fr F.2.1 ∧ fr F.2.1 = fr F.2.2 then true else
    let M := vel l W (vert P v)
    let p₁ := wall P W F.1
    let p₂ := wall P W F.2.1
    let p₃ := wall P W F.2.2
    let m₁ := pair (cov P F.1) M
    let m₂ := pair (cov P F.2.1) M
    let m₃ := pair (cov P F.2.2) M
    rowOK (fr F.1) (fr F.2.1) p₁ p₂ m₁ m₂ && (rowOK (fr F.2.1) (fr F.2.2) p₂ p₃ m₂ m₃ && rowOK (fr F.1) (fr F.2.2) p₁ p₃ m₁ m₃)

def wallOK (P : Par TM) (W : Wit TM) (fr : ℕ → Bool) (f : ℕ) : Bool :=
  if fr f then ((((0 : ℤ) : TM)) - wall P W f).isNeg else (wall P W f).isNeg

/-- Some view has the front faces `fr` and a strictly inward motion: the inequalities. -/
def Free (P : Par ℝ) (l : ℝ) (W : Wit ℝ) (fr : ℕ → Bool) : Prop :=
  (∀ f < 7, if fr f then 0 < wall P W f else wall P W f < 0) ∧
  ∀ v < 10, ∀ f g : ℕ, (f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2) →
    (g = (faces v).1 ∨ g = (faces v).2.1 ∨ g = (faces v).2.2) → fr f = true → fr g = false →
    wall P W f * pair (cov P g) (vel l W (vert P v)) - wall P W g * pair (cov P f) (vel l W (vert P v)) < 0

namespace TM
variable {t : ℕ → ℝ}

structure RelP (t : ℕ → ℝ) (P : Par TM) (Q : Par ℝ) : Prop where
  a : Rel t P.a Q.a
  b : Rel t P.b Q.b
  ρ : Rel t P.ρ Q.ρ
  s : Rel t P.s Q.s
  m : Rel t P.m Q.m
  q : Rel t P.q Q.q
  h : Rel t P.h Q.h
  g : Rel t P.g Q.g
  β : Rel t P.β Q.β

structure RelW (t : ℕ → ℝ) (P : Wit TM) (Q : Wit ℝ) : Prop where
  u₀ : Rel t P.u₀ Q.u₀
  u₁ : Rel t P.u₁ Q.u₁
  u₂ : Rel t P.u₂ Q.u₂
  w₀ : Rel t P.w₀ Q.w₀
  w₁ : Rel t P.w₁ Q.w₁
  r : Rel t P.r Q.r
  t₀ : Rel t P.t₀ Q.t₀
  t₁ : Rel t P.t₁ Q.t₁
  t₂ : Rel t P.t₂ Q.t₂

def Rel3 (t : ℕ → ℝ) (X : TM × TM × TM) (Y : ℝ × ℝ × ℝ) : Prop := Rel t X.1 Y.1 ∧ Rel t X.2.1 Y.2.1 ∧ Rel t X.2.2 Y.2.2
def Rel4 (t : ℕ → ℝ) (X : TM × TM × TM × TM) (Y : ℝ × ℝ × ℝ × ℝ) : Prop := Rel t X.1 Y.1 ∧ Rel3 t X.2 Y.2

theorem Rel.twice {S : TM} {x : ℝ} (h : Rel t S x) : Rel t (ThreefoldBoxes.twice S) (ThreefoldBoxes.twice x) := h.add h

macro "rel" : tactic => `(tactic| with_reducible repeat' first
  | assumption | exact Rel.int _ | apply Rel.twice | apply Rel.add | apply Rel.sub | apply Rel.mul)

variable (ht : ∀ i, |t i| ≤ 1)
include ht

theorem relP {a b ρ s : TM} {a' b' ρ' s' : ℝ} (ha : Rel t a a') (hb : Rel t b b') (hρ : Rel t ρ ρ') (hs : Rel t s s') :
    RelP t (mkPar a b ρ s) (mkPar a' b' ρ' s') := by
  constructor <;> (simp only [mkPar]; rel)

theorem relCov {P : Par TM} {Q : Par ℝ} (h : RelP t P Q) (f : ℕ) : Rel3 t (cov P f) (cov Q f) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  unfold cov
  split <;> (refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> rel)

theorem relVert {P : Par TM} {Q : Par ℝ} (h : RelP t P Q) (v : ℕ) : Rel4 t (vert P v) (vert Q v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h
  unfold vert
  split <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rel)

theorem relWall {P : Par TM} {Q : Par ℝ} {W : Wit TM} {X : Wit ℝ} (h : RelP t P Q) (hW : RelW t W X) (f : ℕ) :
    Rel t (wall P W f) (wall Q X f) :=
  have hc := relCov ht h f
  ((hc.1.mul ht hW.u₀).add (hc.2.1.mul ht hW.u₁)).add (hc.2.2.mul ht hW.u₂)

theorem relVel {l : TM} {l' : ℝ} {W : Wit TM} {X : Wit ℝ} {Y : TM × TM × TM × TM} {Z : ℝ × ℝ × ℝ × ℝ}
    (hl : Rel t l l') (hW : RelW t W X) (h : Rel4 t Y Z) : Rel3 t (vel l W Y) (vel l' X Z) :=
  have hz := hl.mul ht h.2.2.1
  have hx := h.1
  have hy := h.2.1
  have hw := h.2.2.2
  ⟨(((hz.mul ht hW.w₀).add (hW.r.mul ht (hx.sub hy.twice))).add (hw.mul ht hW.t₀)).twice,
    (((hz.mul ht hW.w₁).add (hW.r.mul ht (hx.twice.sub hy))).add (hw.mul ht hW.t₁)).twice,
    (hw.mul ht hW.t₂).twice.sub (((Rel.int 1).sub hl).mul ht
      ((hW.w₀.mul ht (hx.twice.sub hy)).add (hW.w₁.mul ht (hy.twice.sub hx))))⟩

theorem relPair {N M : TM × TM × TM} {N' M' : ℝ × ℝ × ℝ} (h : Rel3 t N N') (h' : Rel3 t M M') :
    Rel t (pair N M) (pair N' M') :=
  ((h.1.mul ht h'.1).add (h.2.1.mul ht h'.2.1)).add (h.2.2.mul ht h'.2.2)

theorem rowOK_sound {i j : Bool} {p q m n : TM} {p' q' m' n' : ℝ} (hp : Rel t p p') (hq : Rel t q q') (hm : Rel t m m')
    (hn : Rel t n n') (h : rowOK i j p q m n = true) :
    (i = true → j = false → p' * n' - q' * m' < 0) ∧ (j = true → i = false → q' * m' - p' * n' < 0) := by
  constructor
  · rintro rfl rfl
    exact Rel.neg_of_isNeg ht ((hp.mul ht hn).sub (hq.mul ht hm)) (by simpa [rowOK] using h)
  · rintro rfl rfl
    exact Rel.neg_of_isNeg ht ((hq.mul ht hm).sub (hp.mul ht hn)) (by simpa [rowOK] using h)

theorem free_of_check {P : Par TM} {Q : Par ℝ} {l : TM} {l' : ℝ} {W : Wit TM} {X : Wit ℝ} {fr : ℕ → Bool} (h : RelP t P Q)
    (hl : Rel t l l') (hW : RelW t W X) (h1 : ∀ f < 7, wallOK P W fr f = true) (h2 : ∀ v < 10, vertOK P l W fr v = true) :
    Free Q l' X fr := by
  refine ⟨fun f hf => ?_, fun v hv f g hf hg hfr hgr => ?_⟩
  · have h3 := h1 f hf
    have h4 := relWall ht h hW f
    unfold wallOK at h3
    split at h3
    · rename_i h5; simp only [h5, ite_true]
      have := Rel.neg_of_isNeg ht ((Rel.int 0).sub h4) h3
      push_cast at this; linarith
    · rename_i h5; simp only [h5]
      exact Rel.neg_of_isNeg ht h4 h3
  · have h3 := h2 v hv
    have hM := relVel ht hl hW (relVert ht h v)
    have hw := relWall ht h hW
    have hp := fun f => relPair ht (relCov ht h f) hM
    unfold vertOK at h3
    dsimp only at h3
    split at h3
    · rename_i h5
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl <;> simp_all
    · simp only [Bool.and_eq_true] at h3
      obtain ⟨r1, r2, r3⟩ := h3
      have r1 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r1
      have r2 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r2
      have r3 := rowOK_sound ht (hw _) (hw _) (hp _) (hp _) r3
      rcases hf with rfl | rfl | rfl <;> rcases hg with rfl | rfl | rfl
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact r1.1 hfr hgr
      · exact r3.1 hfr hgr
      · exact r1.2 hfr hgr
      · rw [hfr] at hgr; exact absurd hgr (by decide)
      · exact r2.1 hfr hgr
      · exact r3.2 hfr hgr
      · exact r2.2 hfr hgr
      · rw [hfr] at hgr; exact absurd hgr (by decide)
end TM

/-! ### Solids with three faces at each vertex -/

section Simple
variable {ι κ : Type} [Fintype ι]

/-- The number of a motion against a normal of the shadow, from the rows of a front and a back face. -/
theorem neg_of_rows {p m α : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) (hα : ∀ i, 0 ≤ α i) (h0 : α 0 * p 0 + α 1 * p 1 + α 2 * p 2 = 0)
    (hne : ∃ i, α i ≠ 0) (h : ∀ i j, 0 < p i → p j < 0 → p i * m j - p j * m i < 0) :
    α 0 * m 0 + α 1 * m 1 + α 2 * m 2 < 0 := by
  have key : ∀ i j k : Fin 3, 0 < p i → p j < 0 → p k < 0 → α i * p i + α j * p j + α k * p k = 0 → (α i ≠ 0 ∨ α j ≠ 0 ∨ α k ≠ 0) →
      α i * m i + α j * m j + α k * m k < 0 := by
    intro i j k hi hj hk hs hn
    have h1 := h i j hi hj
    have h2 := h i k hi hk
    have hpos : 0 < α j + α k := by
      rcases (add_nonneg (hα j) (hα k)).lt_or_eq with h3 | h3
      · exact h3
      · have hj0 : α j = 0 := by linarith [hα j, hα k]
        have hk0 : α k = 0 := by linarith [hα j, hα k]
        rw [hj0, hk0] at hs
        have : α i = 0 := by simpa [hi.ne'] using hs
        exact absurd hn (by simp only [this, hj0, hk0, ne_eq, not_true_eq_false, or_self, not_false_eq_true])
    have h3 : p i * (α i * m i + α j * m j + α k * m k) = α j * (p i * m j - p j * m i) + α k * (p i * m k - p k * m i) := by
      linear_combination m i * hs
    have h4 : α j * (p i * m j - p j * m i) + α k * (p i * m k - p k * m i) < 0 := by
      rcases (hα j).lt_or_eq with h5 | h5
      · nlinarith [mul_pos h5 (neg_pos.2 h1), mul_nonneg (hα k) (neg_pos.2 h2).le]
      · have : 0 < α k := by linarith
        nlinarith [mul_pos this (neg_pos.2 h2), mul_nonneg (hα j) (neg_pos.2 h1).le]
    by_contra h5
    nlinarith [mul_nonneg hi.le (not_lt.1 h5)]
  have key' : ∀ i j k : Fin 3, p i < 0 → 0 < p j → 0 < p k → α i * p i + α j * p j + α k * p k = 0 → (α i ≠ 0 ∨ α j ≠ 0 ∨ α k ≠ 0) →
      α i * m i + α j * m j + α k * m k < 0 := by
    intro i j k hi hj hk hs hn
    have h1 := h j i hj hi
    have h2 := h k i hk hi
    have hpos : 0 < α j + α k := by
      rcases (add_nonneg (hα j) (hα k)).lt_or_eq with h3 | h3
      · exact h3
      · have hj0 : α j = 0 := by linarith [hα j, hα k]
        have hk0 : α k = 0 := by linarith [hα j, hα k]
        rw [hj0, hk0] at hs
        have : α i = 0 := by simpa [hi.ne] using hs
        exact absurd hn (by simp only [this, hj0, hk0, ne_eq, not_true_eq_false, or_self, not_false_eq_true])
    have h3 : -p i * (α i * m i + α j * m j + α k * m k) = α j * (p j * m i - p i * m j) + α k * (p k * m i - p i * m k) := by
      linear_combination (-m i) * hs
    have h4 : α j * (p j * m i - p i * m j) + α k * (p k * m i - p i * m k) < 0 := by
      rcases (hα j).lt_or_eq with h5 | h5
      · nlinarith [mul_pos h5 (neg_pos.2 h1), mul_nonneg (hα k) (neg_pos.2 h2).le]
      · have : 0 < α k := by linarith
        nlinarith [mul_pos this (neg_pos.2 h2), mul_nonneg (hα j) (neg_pos.2 h1).le]
    by_contra h5
    nlinarith [mul_nonneg (neg_pos.2 hi).le (not_lt.1 h5)]
  have hn : α 0 ≠ 0 ∨ α 1 ≠ 0 ∨ α 2 ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    fin_cases i <;> simp_all
  have hz : ∀ σ : ℝ, (∀ i, 0 < σ * p i) → False := fun σ hσ => by
    have h1 : α 0 * (σ * p 0) + α 1 * (σ * p 1) + α 2 * (σ * p 2) = 0 := by linear_combination σ * h0
    have a0 := mul_nonneg (hα 0) (hσ 0).le
    have a1 := mul_nonneg (hα 1) (hσ 1).le
    have a2 := mul_nonneg (hα 2) (hσ 2).le
    rcases hn with h2 | h2 | h2
    · linarith [mul_pos ((hα 0).lt_of_ne' h2) (hσ 0)]
    · linarith [mul_pos ((hα 1).lt_of_ne' h2) (hσ 1)]
    · linarith [mul_pos ((hα 2).lt_of_ne' h2) (hσ 2)]
  rcases (hp 0).lt_or_gt with h1 | h1 <;> rcases (hp 1).lt_or_gt with h2 | h2 <;> rcases (hp 2).lt_or_gt with h3 | h3
  · exact (hz (-1) fun i => by fin_cases i <;> simp <;> assumption).elim
  · linarith [key 2 0 1 h3 h1 h2 (by linarith) (by tauto)]
  · linarith [key 1 0 2 h2 h1 h3 (by linarith) (by tauto)]
  · exact key' 0 1 2 h1 h2 h3 h0 hn
  · exact key 0 1 2 h1 h2 h3 h0 hn
  · linarith [key' 1 0 2 h2 h1 h3 (by linarith) (by tauto)]
  · linarith [key' 2 0 1 h3 h1 h2 (by linarith) (by tauto)]
  · exact (hz 1 fun i => by fin_cases i <;> simp <;> assumption).elim

/-- The points `P v` and the half-spaces `⟪n f, x⟫ ≤ c f`: each point is on three planes, and on two of them lies a point that is not on the third. -/
structure Simple (n : κ → ℝ³) (c : κ → ℝ) (P : ι → ℝ³) (fc : ι → Fin 3 → κ) (nb : ι → Fin 3 → ι) : Prop where
  le : ∀ f v, ⟪n f, P v⟫ ≤ c f
  on : ∀ v i, ⟪n (fc v i), P v⟫ = c (fc v i)
  nbOn : ∀ v i j, i ≠ j → ⟪n (fc v i), P (nb v j)⟫ = c (fc v i)
  nbLt : ∀ v i, ⟪n (fc v i), P (nb v i)⟫ < c (fc v i)

namespace Simple
variable {n : κ → ℝ³} {c : κ → ℝ} {P : ι → ℝ³} {fc : ι → Fin 3 → κ} {nb : ι → Fin 3 → ι} (S : Simple n c P fc nb)
include S

omit [Fintype ι] in
theorem dual (v : ι) (i j : Fin 3) : (i ≠ j → ⟪n (fc v i), P (nb v j) - P v⟫ = 0) ∧ ⟪n (fc v i), P (nb v i) - P v⟫ < 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [inner_sub_right, S.nbOn v i j h, S.on, sub_self]
  · rw [inner_sub_right, S.on]; linarith [S.nbLt v i]

omit [Fintype ι] in
/-- The three edges at a vertex span the space. -/
theorem eq_zero (v : ι) {x : ℝ³} (h : ∀ i, ⟪x, P (nb v i) - P v⟫ = 0) : x = 0 := by
  have li : LinearIndependent ℝ (fun i => P (nb v i) - P v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (fun y => ⟪n (fc v i), y⟫) hg
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(S.dual v i j).1 hj.symm, mul_zero]) (by simp)] at h1
    exact (mul_eq_zero.1 h1).resolve_right (S.dual v i i).2.ne
  have hs := li.span_eq_top_of_card_eq_finrank (by simp)
  refine ext_inner_right ℝ fun y => ?_
  rw [inner_zero_left]
  have hy : y ∈ Submodule.span ℝ (Set.range fun i => P (nb v i) - P v) := by rw [hs]; trivial
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => simp
  | add y z _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul r y _ h1 => rw [inner_smul_right, h1, mul_zero]

omit [Fintype ι] in
/-- A linear form that is largest at a vertex is a combination of the three normals there. -/
theorem cone (v : ι) {x : ℝ³} (h : ∀ w, ⟪x, P w⟫ ≤ ⟪x, P v⟫) :
    ∃ α : Fin 3 → ℝ, (∀ i, 0 ≤ α i) ∧ x = α 0 • n (fc v 0) + α 1 • n (fc v 1) + α 2 • n (fc v 2) := by
  refine ⟨fun i => ⟪x, P (nb v i) - P v⟫ / ⟪n (fc v i), P (nb v i) - P v⟫, fun i => ?_, ?_⟩
  · refine div_nonneg_of_nonpos ?_ (S.dual v i i).2.le
    rw [inner_sub_right]; linarith [h (nb v i)]
  · refine sub_eq_zero.1 (S.eq_zero v fun i => ?_)
    have hd := fun j => (S.dual v j i).1
    have hn := fun j => (S.dual v j j).2.ne
    simp only [inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    fin_cases i
    · have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hn 0
      simp only [Fin.zero_eta] at *; rw [h1, h2]; field_simp; ring
    · have h1 := hd 0 (by decide); have h2 := hd 2 (by decide); have h3 := hn 1
      simp only [Fin.mk_one] at *; rw [h1, h2]; field_simp; ring
    · have h1 := hd 0 (by decide); have h2 := hd 1 (by decide); have h3 := hn 2
      simp only [Fin.reduceFinMk] at *; rw [h1, h2]; field_simp; ring

/-- The solid with the vertices `P v` is the intersection of the half-spaces. -/
theorem hull_eq [Nonempty ι] : convexHull ℝ (Set.range P) = {x | ∀ f, ⟪n f, x⟫ ≤ c f} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨v, rfl⟩ f; exact S.le f v
    · intro x hx y hy a b ha hb hab f
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      calc a * ⟪n f, x⟫ + b * ⟪n f, y⟫ ≤ a * c f + b * c f :=
            add_le_add (mul_le_mul_of_nonneg_left (hx f) ha) (mul_le_mul_of_nonneg_left (hy f) hb)
        _ = c f := by rw [← add_mul, hab, one_mul]
  · intro x hx
    by_contra hx'
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ (Set.range P))
      ((Set.finite_range P).isClosed_convexHull ℝ) hx'
    set y := (InnerProductSpace.toDual ℝ ℝ³).symm φ with hy
    have hφ : ∀ z, φ z = ⟪y, z⟫ := fun z => by rw [hy, InnerProductSpace.toDual_symm_apply]
    obtain ⟨v, hv⟩ := Finite.exists_max fun v => ⟪y, P v⟫
    obtain ⟨α, hα, hyα⟩ := S.cone v hv
    have h3 := h1 _ (subset_convexHull ℝ _ ⟨v, rfl⟩)
    have h4 := h3.trans h2
    rw [hφ, hφ, hyα] at h4
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, S.on] at h4
    linarith [mul_le_mul_of_nonneg_left (hx (fc v 0)) (hα 0), mul_le_mul_of_nonneg_left (hx (fc v 1)) (hα 1),
      mul_le_mul_of_nonneg_left (hx (fc v 2)) (hα 2)]

/-- A solid given by the half-spaces has exactly the vertices `P v`. -/
theorem range_eq [Nonempty ι] {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (h : convexHull ℝ (V : Set ℝ³) = {x | ∀ f, ⟪n f, x⟫ ≤ c f}) : (V : Set ℝ³) = Set.range P := by
  have hh := h.trans S.hull_eq.symm
  have hsub : Set.range P ⊆ (V : Set ℝ³) := by
    rintro _ ⟨v, rfl⟩
    refine extremePoints_convexHull_subset (𝕜 := ℝ) ?_
    rw [h, mem_extremePoints_iff_left]
    refine ⟨fun f => S.le f v, fun x hx y hy hxy => ?_⟩
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have hz : ∀ i, ⟪n (fc v i), x⟫ = c (fc v i) := fun i => by
      have h1 := S.on v i
      rw [← he, inner_add_right, inner_smul_right, inner_smul_right] at h1
      have h2 := mul_le_mul_of_nonneg_left (hy (fc v i)) hb.le
      have h3 : a * c (fc v i) + b * c (fc v i) = c (fc v i) := by rw [← add_mul, hab, one_mul]
      exact le_antisymm (hx _) (le_of_mul_le_mul_left (by linarith) ha)
    have hD : ∀ i, ⟪n (fc v i), x - P v⟫ = 0 := fun i => by rw [inner_sub_right, hz, S.on, sub_self]
    obtain ⟨w, hw⟩ := Finite.exists_max fun w => ⟪x - P v, P w⟫
    have li : LinearIndependent ℝ (fun i => n (fc v i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h1 := congrArg (fun y => ⟪y, P (nb v i) - P v⟫) hg
      simp only [sum_inner, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at h1
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [(S.dual v j i).1 hj, mul_zero]) (by simp)] at h1
      exact (mul_eq_zero.1 h1).resolve_right (S.dual v i i).2.ne
    have hs := li.span_eq_top_of_card_eq_finrank (by simp)
    refine sub_eq_zero.1 (ext_inner_left ℝ fun y => ?_)
    rw [inner_zero_right]
    have hy : y ∈ Submodule.span ℝ (Set.range fun i => n (fc v i)) := by rw [hs]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hD i
    | zero => simp
    | add y z _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul r y _ h1 => rw [inner_smul_left, h1, mul_zero]
  refine Set.Subset.antisymm (fun x hx => ?_) hsub
  by_contra hx'
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 hV x hx ?_
  have h1 : Set.range P ⊆ (V : Set ℝ³) \ {x} := fun y hy => ⟨hsub hy, fun e => hx' (by rw [← Set.mem_singleton_iff.1 e]; exact hy)⟩
  exact convexHull_mono h1 (hh ▸ subset_convexHull ℝ _ hx)

/-- **The rows are enough.** A view `u` sees each face from the front or from the back. If at each vertex, for each front face `f` and each back face `g`,
the motion satisfies the row of `f` and `g`, then it moves the shadow strictly inside itself. -/
theorem hasInwardMotion [Nonempty ι] {V : Finset ℝ³} (hV : (V : Set ℝ³) = Set.range P) {u ω τ : ℝ³} (hu : ∀ f, ⟪n f, u⟫ ≠ 0)
    (h : ∀ v i j, 0 < ⟪n (fc v i), u⟫ → ⟪n (fc v j), u⟫ < 0 →
      ⟪n (fc v i), u⟫ * ⟪n (fc v j), Minimality.cross ω (P v) + τ⟫ - ⟪n (fc v j), u⟫ * ⟪n (fc v i), Minimality.cross ω (P v) + τ⟫ < 0) :
    Minimality.HasInwardMotion V := by
  have hP : ∀ v, P v ∈ V := fun v => by rw [← Finset.mem_coe, hV]; exact ⟨v, rfl⟩
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (fc v 0) (inner_zero_right _)
  have hdet : ∃ i j, Minimality.det3 (P (nb v i) - P v) (P (nb v j) - P v) u ≠ 0 := by
    by_contra hc
    push Not at hc
    -- the three edges would lie in planes through `u`, two at a time
    have h1 : ∀ i, Minimality.cross (P (nb v i) - P v) u = 0 := fun i => S.eq_zero v fun j => by
      have := hc i j
      simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real] at this ⊢
      simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
      linarith
    have h2 : ∀ i, ⟪u, u⟫ • (P (nb v i) - P v) = ⟪P (nb v i) - P v, u⟫ • u := fun i => by
      have e0 := congrArg (fun x : ℝ³ => x 0) (h1 i)
      have e1 := congrArg (fun x : ℝ³ => x 1) (h1 i)
      have e2 := congrArg (fun x : ℝ³ => x 2) (h1 i)
      simp only [Minimality.cross, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at e0 e1 e2
      generalize P (nb v i) - P v = e at *
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination u 1 * e2 - u 2 * e1
      · linear_combination u 2 * e0 - u 0 * e2
      · linear_combination u 0 * e1 - u 1 * e0
    have h3 := congrArg (fun x => ⟪n (fc v 0), x⟫) (h2 1)
    simp only [inner_smul_right, (S.dual v 0 1).1 (by decide), mul_zero] at h3
    have h4 := (mul_eq_zero.1 h3.symm).resolve_right (hu _)
    have h5 := congrArg (fun x => ⟪n (fc v 1), x⟫) (h2 1)
    simp only [inner_smul_right, h4, zero_mul] at h5
    exact (mul_ne_zero (inner_self_ne_zero.2 hu0) (S.dual v 1 1).2.ne) h5
  obtain ⟨i, j, hij⟩ := hdet
  refine Minimality.EdgeShadow.hasInwardMotion_of_normals (ω := ω) (τ := τ) hu0 (hP v) (hP (nb v i)) (hP (nb v j)) hij ?_
  intro x hx θ hθ hθu hmax
  rw [← Finset.mem_coe, hV] at hx
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨α, hα, e⟩ := S.cone w fun w' => hmax _ (hP w')
  have h1 := neg_of_rows (p := fun i => ⟪n (fc w i), u⟫) (m := fun i => ⟪n (fc w i), Minimality.cross ω (P w) + τ⟫) (α := α)
    (fun i => hu _) hα (by rw [← hθu, e]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]) (by
      by_contra hc
      push Not at hc
      rw [e, hc 0, hc 1, hc 2] at hθ
      simp at hθ) (h w)
  rw [e]
  simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real] using h1

/-- A solid with only one front face in some view is locally Rupert, by the theorem on a face that hides the rest. -/
theorem isLocallyRupert_of_oneFront [Finite κ] [Nonempty ι] {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hVP : (V : Set ℝ³) = Set.range P)
    (hcard : 3 ≤ V.card) {d : ℝ³} (o : κ) (ho : 0 < ⟪n o, d⟫) (hf : ∀ f, f ≠ o → ⟪n f, d⟫ < 0) : IsLocallyRupert V := by
  refine faceThatHidesTheRestIsLocallyRupert V (n o) d (c o) hV hcard ho.ne' fun v hv => ?_
  have hv' : v ∈ Set.range P := by rw [← hVP]; exact hv
  obtain ⟨w, rfl⟩ := hv'
  rcases (S.le o w).lt_or_eq with hlt | heq
  swap
  · exact Or.inl heq
  right
  let T : ℝ³ → ℝ := fun x => (c o - ⟪n o, x⟫) / ⟪n o, d⟫
  have hTc : Continuous T := by fun_prop
  rw [mem_interior]
  refine ⟨{x | ∀ f, f ≠ o → ⟪n f, x + T x • d⟫ < c f}, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨T x, ?_⟩
    have ho' : ⟪n o, x + T x • d⟫ = c o := by
      rw [inner_add_right, inner_smul_right, div_mul_cancel₀ _ ho.ne']; ring
    have hmem : x + T x • d ∈ convexHull ℝ (V : Set ℝ³) := by
      rw [hVP, S.hull_eq]
      intro f
      by_cases hfo : f = o
      · rw [hfo, ho']
      · exact (hx f hfo).le
    rw [Finset.mem_convexHull'] at hmem
    obtain ⟨a, ha, ha1, hax⟩ := hmem
    have hle : ∀ y ∈ V, ⟪n o, y⟫ ≤ c o := fun y hy => by
      have : y ∈ Set.range P := by rw [← hVP]; exact hy
      obtain ⟨z, rfl⟩ := this; exact S.le o z
    have hz : ∑ y ∈ V, a y * (c o - ⟪n o, y⟫) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ha1]
      rw [one_mul, ← ho', ← hax, inner_sum]; simp only [inner_smul_right, sub_self]
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (ha y hy) (sub_nonneg.2 (hle y hy))).1 hz
    rw [← hax]
    classical
    rw [← Finset.sum_filter_of_ne (p := fun y => ⟪n o, y⟫ = c o)]
    · refine (convex_convexHull ℝ _).sum_mem (fun y hy => ha y (Finset.mem_filter.1 hy).1) ?_ fun y hy =>
        subset_convexHull ℝ _ (Finset.mem_filter.1 hy)
      rw [← ha1]
      refine Finset.sum_filter_of_ne fun y hy hne => ?_
      rcases mul_eq_zero.1 (hz' y hy) with h1 | h1
      · exact absurd h1 hne
      · linarith
    · intro y hy hne
      rcases mul_eq_zero.1 (hz' y hy) with h1 | h1
      · exact absurd (by rw [h1, zero_smul]) hne
      · linarith
  · have : {x | ∀ f, f ≠ o → ⟪n f, x + T x • d⟫ < c f} = ⋂ f, {x | f ≠ o → ⟪n f, x + T x • d⟫ < c f} := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun f => ?_
    by_cases hfo : f = o
    · simp [hfo]
    · simp only [ne_eq, hfo, not_false_eq_true, forall_const]
      exact isOpen_lt (by fun_prop) continuous_const
  · intro f hfo
    rw [inner_add_right, inner_smul_right]
    have hT : 0 < T (P w) := div_pos (by linarith) ho
    nlinarith [S.le f w, mul_pos hT (neg_pos.2 (hf f hfo))]
end Simple
end Simple

/-! ### The ten vertices -/

section Solid

/-- The point `x₀ e₀ + x₁ e₁` of the plane, scaled by `r`, at the height `h z`. -/
noncomputable def pl (r h x₀ x₁ z : ℝ) : ℝ³ := !₂[r * (x₀ - x₁ / 2), r * (√3 / 2 * x₁), h * z]

noncomputable def nrm (r h : ℝ) (N : ℝ × ℝ × ℝ) : ℝ³ :=
  pl (1 / r) (1 / h) ((2 * N.1 + N.2.1) / 3) ((N.1 + 2 * N.2.1) / 3) (N.2.2 / 2)

noncomputable def pt (r h : ℝ) (X : ℝ × ℝ × ℝ × ℝ) : ℝ³ := pl r h (X.1 / X.2.2.2) (X.2.1 / X.2.2.2) (X.2.2.1 / X.2.2.2)

theorem sqrt3 : √3 * √3 = (3 : ℝ) := Real.mul_self_sqrt (by norm_num)

theorem inner_nrm {r h : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) (N : ℝ × ℝ × ℝ) (x₀ x₁ z : ℝ) :
    ⟪nrm r h N, pl r h x₀ x₁ z⟫ = (N.1 * x₀ + N.2.1 * x₁ + N.2.2 * z) / 2 := by
  simp only [nrm, pl, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  linear_combination (x₁ * (N.1 + 2 * N.2.1)) * sqrt3

theorem inner_nrm' (r h : ℝ) (N : ℝ × ℝ × ℝ) (x : ℝ³) :
    ⟪nrm r h N, x⟫ = 1 / r * (N.1 / 2 * x 0 + √3 / 2 * ((N.1 + 2 * N.2.1) / 3) * x 1) + 1 / h * (N.2.2 / 2 * x 2) := by
  simp only [nrm, pl, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The turn of a witness. -/
noncomputable def turn (r h l : ℝ) (W : Wit ℝ) : ℝ³ :=
  !₂[-(r * l / h * (√3 / 2 * W.w₁)), r * l / h * (W.w₀ - W.w₁ / 2), √3 * W.r]

theorem velocity {r h l : ℝ} (hr : r ≠ 0) (hh : h ≠ 0) (hl : r * r * l = h * h * (1 - l)) (W : Wit ℝ) (X : ℝ × ℝ × ℝ × ℝ) (hX : X.2.2.2 ≠ 0) :
    Minimality.cross (turn r h l W) (pt r h X) + pl r h W.t₀ W.t₁ W.t₂ =
      pl r h ((vel l W X).1 / (2 * X.2.2.2)) ((vel l W X).2.1 / (2 * X.2.2.2)) ((vel l W X).2.2 / (2 * X.2.2.2)) := by
  have hl' : 1 - l = r * r * l / (h * h) := by field_simp; linarith
  ext i
  fin_cases i <;> simp only [Minimality.cross, turn, pt, pl, vel, twice, PiLp.add_apply, PiLp.toLp_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_one, hl']
  · field_simp; linear_combination (-2 * X.2.1 * W.r) * sqrt3
  · field_simp; ring
  · field_simp; linear_combination (-(X.2.1 * W.w₁ * l * r ^ 2)) * sqrt3

noncomputable def con (P : Par ℝ) (f : ℕ) : ℝ := if f < 3 then 1 else if f < 6 then P.a * P.q / P.m else 0

/-- The distance of a vertex from the plane of a face, up to a positive factor. -/
noncomputable def slack (P : Par ℝ) (f v : ℕ) : ℝ :=
  let i := (v + 2) % 3
  let j := (v + 1) % 3
  if v = 0 then if f < 3 then 0 else if f < 6 then P.h / P.m else 1
  else if v < 4 then
    if f = j then P.m + P.g * (1 - 2 * P.s) else if f = i then P.m + P.g * (1 + P.s) else if f < 3 then P.m * (1 - P.g)
    else if f = j + 3 then 3 * (P.a * P.q) else 0
  else if v < 7 then
    if f = j then 3 * (P.ρ * P.h * (1 - P.s)) else if f = i then 3 * (P.ρ * P.h) else if f = j + 3 then 3 * (P.q * P.h)
    else if f = 6 then (1 - P.g) * (P.q * P.m) else 0
  else
    if f = j then 3 * (P.ρ * P.h) else if f = j + 3 then 3 * (P.h * (1 - P.s)) else if f = i + 3 then 0 else if f < 3 then 0
    else if f = 6 then P.m * P.m - P.g * P.q else 3 * P.h

structure Range (a' b' r' s' h' : ℝ) : Prop where
  a : 0 < a'
  b : 0 < b'
  r : 0 < r'
  s : 0 ≤ s'
  s1 : s' < 1
  g : r' * a' < 1
  h : 0 < h'

variable {a b r s h : ℝ}

theorem Range.facts (H : Range a b r s h) : 0 < (mkPar a b r s).m ∧ 0 < (mkPar a b r s).q ∧ 0 < (mkPar a b r s).h ∧
    0 < 1 - (mkPar a b r s).g ∧ 0 < (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * s) ∧
    0 < (mkPar a b r s).m * (mkPar a b r s).m - (mkPar a b r s).g * (mkPar a b r s).q ∧ 0 < (mkPar a b r s).g ∧ 0 < (mkPar a b r s).β := by
  obtain ⟨ha, hb, hr, hs, hs1, hg, hh⟩ := H
  have hm : 0 < 2 - s := by linarith
  have hq : 0 < 1 - s + s * s := by nlinarith
  have hg0 := mul_pos hr ha
  simp only [mkPar, Int.cast_ofNat, Int.cast_one]
  refine ⟨hm, hq, by positivity, by linarith, ?_, ?_, hg0, mul_pos hr hb⟩
  · rcases le_total 0 (1 - 2 * s) with h1 | h1
    · linarith [mul_nonneg hg0.le h1]
    · nlinarith
  · nlinarith

theorem slack_eq (H : Range a b r s h) (f : Fin 7) (v : Fin 10) :
    let P := mkPar a b r s
    let N := cov P f
    let X := vert P v
    con P f * X.2.2.2 - (N.1 * X.1 + N.2.1 * X.2.1 + N.2.2 * X.2.2.1) / 2 = slack P f v := by
  have hm : 2 - s ≠ 0 := by linarith [H.s1]
  fin_cases f <;> fin_cases v <;> simp [con, slack, cov, vert, mkPar, twice] <;> field_simp <;> ring

theorem vert_pos (H : Range a b r s h) (v : Fin 10) : 0 < (vert (mkPar a b r s) v).2.2.2 := by
  obtain ⟨hm, hq, -, -, -, -, -, hβ⟩ := H.facts
  fin_cases v <;> simp only [vert, Int.cast_one, zero_lt_one] <;> positivity

def OnFace (f v : ℕ) : Prop := f = (faces v).1 ∨ f = (faces v).2.1 ∨ f = (faces v).2.2
instance (f v : ℕ) : Decidable (OnFace f v) := by unfold OnFace; infer_instance

theorem slack_zero (P : Par ℝ) (f : Fin 7) (v : Fin 10) (h : OnFace f v) : slack P f v = 0 := by
  fin_cases f <;> fin_cases v <;> first | (exact absurd h (by decide)) | simp [slack]

theorem slack_pos (H : Range a b r s h) (f : Fin 7) (v : Fin 10) (hf : ¬ OnFace f v) : 0 < slack (mkPar a b r s) f v := by
  obtain ⟨hm, hq, hh, hg, h1, h2, hg0, -⟩ := H.facts
  have hs1 : 0 < 1 - (mkPar a b r s).s := sub_pos.2 H.s1
  have hs0 : 0 ≤ (mkPar a b r s).s := H.s
  have ha : 0 < (mkPar a b r s).a := H.a
  have hr : 0 < (mkPar a b r s).ρ := H.r
  replace h1 : 0 < (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * (mkPar a b r s).s) := h1
  generalize mkPar a b r s = P at *
  fin_cases f <;> fin_cases v <;> first | (exact absurd (by decide) hf) | (simp [slack] <;> first | assumption | positivity | linarith)

def faceTable : Fin 10 → Fin 3 → Fin 7 :=
  ![![0, 1, 2], ![3, 4, 6], ![4, 5, 6], ![5, 3, 6], ![3, 4, 1], ![4, 5, 2], ![5, 3, 0], ![0, 1, 3], ![1, 2, 4], ![2, 0, 5]]

/-- The other end of the edge at `v` that leaves the `i`-th face of `v`. -/
def nextTable : Fin 10 → Fin 3 → Fin 10 :=
  ![![8, 9, 7], ![2, 3, 4], ![3, 1, 5], ![1, 2, 6], ![8, 7, 1], ![9, 8, 2], ![7, 9, 3], ![4, 6, 0], ![5, 4, 0], ![6, 5, 0]]

noncomputable def normal (a b r s h : ℝ) (f : Fin 7) : ℝ³ := nrm r h (cov (mkPar a b r s) f)
noncomputable def vertex (a b r s h : ℝ) (v : Fin 10) : ℝ³ := pt r h (vert (mkPar a b r s) v)

theorem inner_vertex (H : Range a b r s h) (f : Fin 7) (v : Fin 10) :
    ⟪normal a b r s h f, vertex a b r s h v⟫ =
      con (mkPar a b r s) f - slack (mkPar a b r s) f v / (vert (mkPar a b r s) v).2.2.2 := by
  have hW := (vert_pos H v).ne'
  rw [normal, vertex, pt, inner_nrm H.r.ne' H.h.ne', ← slack_eq H f v]
  field_simp; ring

theorem simple (H : Range a b r s h) :
    Simple (normal a b r s h) (fun f => con (mkPar a b r s) f) (vertex a b r s h) faceTable nextTable := by
  have h0 : ∀ (f : Fin 7) (v : Fin 10), OnFace f v → ⟪normal a b r s h f, vertex a b r s h v⟫ = con (mkPar a b r s) f := fun f v hf => by
    rw [inner_vertex H, slack_zero _ f v hf, zero_div, sub_zero]
  have h1 : ∀ (f : Fin 7) (v : Fin 10), ¬ OnFace f v → ⟪normal a b r s h f, vertex a b r s h v⟫ < con (mkPar a b r s) f := fun f v hf => by
    rw [inner_vertex H]; exact sub_lt_self _ (div_pos (slack_pos H f v hf) (vert_pos H v))
  refine ⟨fun f v => ?_, fun v i => h0 _ _ ?_, fun v i j hij => h0 _ _ ?_, fun v i => h1 _ _ ?_⟩
  · by_cases hf : OnFace f v
    · exact (h0 f v hf).le
    · exact (h1 f v hf).le
  · revert v i; decide
  · revert v i j; decide
  · revert v i; decide

/-- The rows of a witness give a strictly inward motion. -/
theorem hasInwardMotion_of_free (H : Range a b r s h) {l : ℝ} (hl : r * r * l = h * h * (1 - l)) {W : Wit ℝ} {fr : ℕ → Bool}
    (hF : Free (mkPar a b r s) l W fr) {V : Finset ℝ³} (hV : (V : Set ℝ³) = Set.range (vertex a b r s h)) : Minimality.HasInwardMotion V := by
  have hw : ∀ f : Fin 7, ⟪normal a b r s h f, pl r h W.u₀ W.u₁ W.u₂⟫ = wall (mkPar a b r s) W f / 2 := fun f => by
    rw [normal, inner_nrm H.r.ne' H.h.ne', wall]
  have hm : ∀ (f : Fin 7) (v : Fin 10), ⟪normal a b r s h f, Minimality.cross (turn r h l W) (vertex a b r s h v) + pl r h W.t₀ W.t₁ W.t₂⟫ =
      pair (cov (mkPar a b r s) f) (vel l W (vert (mkPar a b r s) v)) / (4 * (vert (mkPar a b r s) v).2.2.2) := fun f v => by
    have hX := (vert_pos H v).ne'
    rw [normal, vertex, velocity H.r.ne' H.h.ne' hl W _ hX, inner_nrm H.r.ne' H.h.ne', pair]
    field_simp; ring
  refine (simple H).hasInwardMotion hV (u := pl r h W.u₀ W.u₁ W.u₂) (ω := turn r h l W) (τ := pl r h W.t₀ W.t₁ W.t₂) (fun f => ?_) fun v i j hi hj => ?_
  · have h1 := hF.1 f f.2
    rw [hw]
    split at h1
    · exact (half_pos h1).ne'
    · exact (div_neg_of_neg_of_pos h1 two_pos).ne
  · rw [hw] at hi hj
    have ti : fr (faceTable v i) = true := by
      by_contra hc
      have h1 := hF.1 (faceTable v i) (Fin.is_lt _)
      simp only [hc] at h1
      simp only [Bool.false_eq_true, ite_false] at h1; linarith
    have tj : fr (faceTable v j) = false := by
      by_contra hc
      have h1 := hF.1 (faceTable v j) (Fin.is_lt _)
      simp only [Bool.not_eq_false] at hc
      simp only [hc, ite_true] at h1; linarith
    have hon : ∀ (v : Fin 10) (i : Fin 3), OnFace (faceTable v i) v := by decide
    have h1 := hF.2 v v.2 _ _ (hon v i) (hon v j) ti tj
    rw [hw, hw, hm, hm]
    have hX := vert_pos H v
    have h2 : ∀ p q x y z : ℝ, z ≠ 0 → p / 2 * (y / (4 * z)) - q / 2 * (x / (4 * z)) = (p * y - q * x) / (8 * z) := by
      intro p q x y z hz; field_simp; ring
    rw [h2 _ _ _ _ _ hX.ne']
    exact div_neg_of_neg_of_pos h1 (by positivity)

/-- Three directions that a third of a turn permutes. -/
noncomputable def third : Fin 3 → ℝ³ := ![!₂[1, 0, 0], !₂[-1 / 2, √3 / 2, 0], !₂[-1 / 2, -(√3 / 2), 0]]

/-- The solid with the seven faces. -/
def sevenFaces (g β s h : ℝ) : Set ℝ³ :=
  {x | 0 ≤ x 2 ∧ ∀ i : Fin 3, ⟪third i, x⟫ + x 2 / h ≤ 1 ∧
    ⟪s • third (i + 1) - (1 - s) • third (i + 2), x⟫ - β * (x 2 / h) ≤ g * (1 - s + s * s) / (2 - s)}

theorem sevenFaces_eq (H : Range a b r s h) :
    sevenFaces (r * a) (r * b) s h = {x | ∀ f : Fin 7, ⟪normal a b r s h f, x⟫ ≤ con (mkPar a b r s) f} := by
  have hr := H.r
  have hh := H.h
  have hm : 0 < 2 - s := by linarith [H.s1]
  ext x
  simp only [sevenFaces, Set.mem_ofPred_eq]
  have q0 : ⟪normal a b r s h 0, x⟫ = ⟪third 0, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q1 : ⟪normal a b r s h 1, x⟫ = ⟪third 1, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q2 : ⟪normal a b r s h 2, x⟫ = ⟪third 2, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p0 : r * ⟪normal a b r s h 3, x⟫ = ⟪s • third 1 - (1 - s) • third 2, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p1 : r * ⟪normal a b r s h 4, x⟫ = ⟪s • third 2 - (1 - s) • third 0, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p2 : r * ⟪normal a b r s h 5, x⟫ = ⟪s • third 0 - (1 - s) • third 1, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have t0 : ⟪normal a b r s h 6, x⟫ = -(x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov]; field_simp
  have hc : ∀ y : ℝ, y ≤ a * (1 - s + s * s) / (2 - s) ↔ r * y ≤ r * a * (1 - s + s * s) / (2 - s) := fun y => by
    rw [show r * a * (1 - s + s * s) / (2 - s) = r * (a * (1 - s + s * s) / (2 - s)) by ring, mul_le_mul_iff_right₀ hr]
  have hz : 0 ≤ x 2 ↔ -(x 2 / h) ≤ 0 := by
    refine ⟨fun h1 => neg_nonpos.2 (div_nonneg h1 hh.le), fun h1 => ?_⟩
    have := mul_nonneg (neg_nonpos.1 h1) hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  have c0 : ∀ f : Fin 7, f.1 < 3 → con (mkPar a b r s) f = 1 := fun f hf => by simp [con, hf]
  have c1 : ∀ f : Fin 7, 3 ≤ f.1 → f.1 < 6 → con (mkPar a b r s) f = a * (1 - s + s * s) / (2 - s) := fun f h1 h2 => by
    simp [con, not_lt.2 h1, h2, mkPar]
  have c2 : con (mkPar a b r s) (6 : Fin 7) = 0 := by simp [con]
  constructor
  · rintro ⟨h1, h2⟩ f
    fin_cases f
    · exact (q0.trans_le (h2 0).1).trans_eq (c0 0 (by decide)).symm
    · exact (q1.trans_le (h2 1).1).trans_eq (c0 1 (by decide)).symm
    · exact (q2.trans_le (h2 2).1).trans_eq (c0 2 (by decide)).symm
    · exact ((hc _).2 (p0.trans_le (h2 0).2)).trans_eq (c1 3 (by decide) (by decide)).symm
    · exact ((hc _).2 (p1.trans_le (h2 1).2)).trans_eq (c1 4 (by decide) (by decide)).symm
    · exact ((hc _).2 (p2.trans_le (h2 2).2)).trans_eq (c1 5 (by decide) (by decide)).symm
    · exact (t0.trans_le (hz.1 h1)).trans_eq c2.symm
  · intro H
    refine ⟨hz.2 (t0.symm.trans_le ((H 6).trans_eq c2)), fun i => ?_⟩
    fin_cases i
    · exact ⟨q0.symm.trans_le ((H 0).trans_eq (c0 0 (by decide))), p0.symm.trans_le ((hc _).1 ((H 3).trans_eq (c1 3 (by decide) (by decide))))⟩
    · exact ⟨q1.symm.trans_le ((H 1).trans_eq (c0 1 (by decide))), p1.symm.trans_le ((hc _).1 ((H 4).trans_eq (c1 4 (by decide) (by decide))))⟩
    · exact ⟨q2.symm.trans_le ((H 2).trans_eq (c0 2 (by decide))), p2.symm.trans_le ((hc _).1 ((H 5).trans_eq (c1 5 (by decide) (by decide))))⟩

/-- If the lower faces lean outwards enough, one of the upper faces hides the rest. -/
theorem isLocallyRupert_of_steep {g β s h : ℝ} (hg : 0 < g) (hg1 : g < 1) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) (hβ : 1 + s < β)
    {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) : IsLocallyRupert V := by
  have H : Range g β 1 s h := ⟨hg, by linarith, one_pos, hs, hs1, by linarith, hh⟩
  have S := simple H
  have hE := sevenFaces_eq H
  rw [one_mul, one_mul] at hE
  have hR := S.range_eq hV (hS.trans hE)
  have hmem : ∀ v, vertex g β 1 s h v ∈ V := fun v => by rw [← Finset.mem_coe, hR]; exact ⟨v, rfl⟩
  have hne : ∀ (f : Fin 7) (v w : Fin 10), OnFace f v → ¬ OnFace f w → vertex g β 1 s h v ≠ vertex g β 1 s h w := fun f v w h1 h2 e => by
    have h3 := inner_vertex H f v
    rw [e, inner_vertex H f w, slack_zero _ f v h1, zero_div] at h3
    linarith [div_pos (slack_pos H f w h2) (vert_pos H w)]
  have hcard : 3 ≤ V.card := Finset.two_lt_card.2 ⟨_, hmem 0, _, hmem 1, _, hmem 2, hne 0 0 1 (by decide) (by decide),
    hne 0 0 2 (by decide) (by decide), hne 3 1 2 (by decide) (by decide)⟩
  set μ : ℝ := 1 + β / (1 + s) with hμ
  have hs0 : 0 < 1 + s := by linarith
  have h1 : 1 < β / (1 + s) := (one_lt_div hs0).2 hβ
  have h2 : β / (1 + s) * (1 + s) = β := div_mul_cancel₀ _ hs0.ne'
  have h3 : μ * (1 + s) < 2 * β := by rw [hμ]; nlinarith
  have hμ2 : 2 < μ := by linarith
  refine S.isLocallyRupert_of_oneFront hV hR hcard (d := pl 1 h μ 0 1) 0 ?_ fun f hf => ?_
  · rw [normal, inner_nrm one_ne_zero hh.ne']
    simp [cov, mkPar, twice]; linarith
  · rw [normal, inner_nrm one_ne_zero hh.ne']
    fin_cases f
    · exact absurd rfl hf
    all_goals simp [cov, mkPar, twice]
    all_goals nlinarith
end Solid

/-! ### Boxes of parameters -/

/-- Center and half width of a box in four variables, in units of `2 ^ (-44)`. -/
structure Box where
  (c₀ c₁ c₂ c₃ h₀ h₁ h₂ h₃ : ℤ)

inductive Tree
  | split (d : ℕ) (l r : Tree)
  | inside
  | leaf (k : ℕ) (x : Array ℤ)

namespace Box

def even (b : Box) : ℕ → Bool
  | 0 => b.h₀ % 2 == 0
  | 1 => b.h₁ % 2 == 0
  | 2 => b.h₂ % 2 == 0
  | _ => b.h₃ % 2 == 0

/-- The lower (`σ = -1`) or upper (`σ = 1`) half. -/
def half (b : Box) (σ : ℤ) : ℕ → Box
  | 0 => { b with c₀ := b.c₀ + σ * (b.h₀ / 2), h₀ := b.h₀ / 2 }
  | 1 => { b with c₁ := b.c₁ + σ * (b.h₁ / 2), h₁ := b.h₁ / 2 }
  | 2 => { b with c₂ := b.c₂ + σ * (b.h₂ / 2), h₂ := b.h₂ / 2 }
  | _ => { b with c₃ := b.c₃ + σ * (b.h₃ / 2), h₃ := b.h₃ / 2 }

def Mem (b : Box) (g B' s l : ℝ) : Prop :=
  |g * Po.B - b.c₀| ≤ b.h₀ ∧ |B' * Po.B - b.c₁| ≤ b.h₁ ∧ |s * Po.B - b.c₂| ≤ b.h₂ ∧ |l * Po.B - b.c₃| ≤ b.h₃

theorem half_or {x : ℝ} {c h : ℤ} (he : (h % 2 == 0) = true) (hx : |x - c| ≤ h) :
    |x - (c + -1 * (h / 2) : ℤ)| ≤ (h / 2 : ℤ) ∨ |x - (c + 1 * (h / 2) : ℤ)| ≤ (h / 2 : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = 2 * k := ⟨h / 2, by have := beq_iff_eq.1 he; omega⟩
  rw [show 2 * k / 2 = k by omega]
  push_cast at hx ⊢
  rw [abs_le] at hx
  rcases le_total x c with h1 | h1
  · left; rw [abs_le]; constructor <;> linarith
  · right; rw [abs_le]; constructor <;> linarith

theorem mem_half {b : Box} {d : ℕ} {g B' s l : ℝ} (he : b.even d = true) (hb : b.Mem g B' s l) :
    (b.half (-1) d).Mem g B' s l ∨ (b.half 1 d).Mem g B' s l := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  match d with
  | 0 => exact (half_or he h0).imp (fun h => ⟨h, h1, h2, h3⟩) fun h => ⟨h, h1, h2, h3⟩
  | 1 => exact (half_or he h1).imp (fun h => ⟨h0, h, h2, h3⟩) fun h => ⟨h0, h, h2, h3⟩
  | 2 => exact (half_or he h2).imp (fun h => ⟨h0, h1, h, h3⟩) fun h => ⟨h0, h1, h, h3⟩
  | _ + 3 => exact (half_or he h3).imp (fun h => ⟨h0, h1, h2, h⟩) fun h => ⟨h0, h1, h2, h⟩
end Box

open TM

/-- The parameters of the two charts. -/
def par {R : Type} [Add R] [Sub R] [Mul R] [IntCast R] (first : Bool) (x y s : R) : Par R :=
  if first then mkPar x (y * (((1 : ℤ) : R) + s)) ((1 : ℤ) : R) s else mkPar (((1 : ℤ) : R) - y) y x s

/-- The front faces of the five kinds of views. -/
def front : ℕ → ℕ → Bool
  | 0, f => f == 3 || f == 6
  | 1, f => f == 0 || f == 5
  | 2, f => f == 0 || f == 1 || f == 3
  | 3, f => f == 0 || f == 1 || f == 2
  | _, f => f == 3 || f == 4 || f == 6

def wit (x : Array ℤ) (j : ℕ) : TM := aff (x.getD j 0) (x.getD (9 + j) 0) (x.getD (18 + j) 0) (x.getD (27 + j) 0) (x.getD (36 + j) 0)

def leafOK (first : Bool) (b : Box) (k : ℕ) (x : Array ℤ) : Bool :=
  let P := par first (⟨[[[[b.c₀, b.h₀]]]], 0⟩ : TM) ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩
  let l : TM := ⟨[[[[b.c₃]]], [[[b.h₃]]]], 0⟩
  let W : Wit TM := ⟨wit x 0, wit x 1, wit x 2, wit x 3, wit x 4, wit x 5, wit x 6, wit x 7, wit x 8⟩
  (List.range 7).all (wallOK P W (front k)) && (List.range 10).all (vertOK P l W (front k))

/-- The same witness on a half of the box. -/
def halfWit (x : Array ℤ) (σ : ℤ) (d : ℕ) : Array ℤ :=
  Array.ofFn (n := 45) fun i => if i.1 < 9 then x.getD i.1 0 + σ * (x.getD (9 * (d + 1) + i.1) 0 / 2)
    else if i.1 / 9 = d + 1 then x.getD i.1 0 / 2 else x.getD i.1 0

def leafCheck (first : Bool) : ℕ → Box → ℕ → Array ℤ → Bool
  | 0, b, k, x => leafOK first b k x
  | n + 1, b, k, x => leafOK first b k x ||
    (let d := (11 - n) % 4
     b.even d && (leafCheck first n (b.half (-1) d) k (halfWit x (-1) d) && leafCheck first n (b.half 1 d) k (halfWit x 1 d)))

def check (first : Bool) : Tree → Box → Bool
  | .split d t₁ t₂, b => b.even d && (check first t₁ (b.half (-1) d) && check first t₂ (b.half 1 d))
  | .inside, b => first && decide (8 * ((b.c₀ + b.h₀) * Po.B + (b.c₁ + b.h₁) * (Po.B + (b.c₂ + b.h₂))) ≤ 3 * (Po.B * Po.B))
  | .leaf k x, b => leafCheck first 12 b k x

def HasWitness (first : Bool) (g B' s l : ℝ) : Prop := ∃ (W : Wit ℝ) (fr : ℕ → Bool), Free (par first g B' s) l W fr

theorem leafOK_sound {first : Bool} {b : Box} {k : ℕ} {x : Array ℤ} {g B' s l : ℝ} (hb : b.Mem g B' s l) (h : leafOK first b k x = true) :
    HasWitness first g B' s l := by
  have hB : (0 : ℝ) < Po.B := by norm_num [Po.B]
  have ex : ∀ {y : ℝ} {c h : ℤ}, |y * Po.B - c| ≤ h → ∃ t : ℝ, |t| ≤ 1 ∧ y * Po.B = c + h * t := by
    intro y c h hy
    rcases ((abs_nonneg _).trans hy).lt_or_eq with h0 | h0
    · refine ⟨(y * Po.B - c) / h, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h0]; exact (div_le_one h0).2 hy
    · rw [← h0] at hy
      exact ⟨0, by simp, by linarith [abs_nonpos_iff.1 hy]⟩
  obtain ⟨h0, h1, h2, h3⟩ := hb
  obtain ⟨t0, a0, e0⟩ := ex h0
  obtain ⟨t1, a1, e1⟩ := ex h1
  obtain ⟨t2, a2, e2⟩ := ex h2
  obtain ⟨t3, a3, e3⟩ := ex h3
  let t : ℕ → ℝ := fun i => match i with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | _ => 0
  have ht : ∀ i, |t i| ≤ 1 := by
    intro i
    match i with
    | 0 => exact a0
    | 1 => exact a1
    | 2 => exact a2
    | 3 => exact a3
    | _ + 4 => simp [t]
  have r0 : TM.Rel t ⟨[[[[b.c₀, b.h₀]]]], 0⟩ g := by simp [TM.Rel, Po.eval, evalL, t, e0]; ring_nf
  have r1 : TM.Rel t ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ B' := by simp [TM.Rel, Po.eval, evalL, t, e1]; ring_nf
  have r2 : TM.Rel t ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩ s := by simp [TM.Rel, Po.eval, evalL, t, e2]; ring_nf
  have r3 : TM.Rel t ⟨[[[[b.c₃]]], [[[b.h₃]]]], 0⟩ l := by simp [TM.Rel, Po.eval, evalL, t, e3]; ring_nf
  have hP : RelP t (par first ⟨[[[[b.c₀, b.h₀]]]], 0⟩ ⟨[[[[b.c₁], [b.h₁]]]], 0⟩ ⟨[[[[b.c₂]], [[b.h₂]]]], 0⟩) (par first g B' s) := by
    cases first
    · exact relP ht ((Rel.int 1).sub r1) r1 r0 r2
    · exact relP ht r0 (r1.mul ht ((Rel.int 1).add r2)) (Rel.int 1) r2
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  exact ⟨⟨_, _, _, _, _, _, _, _, _⟩, front k, free_of_check ht hP r3
    ⟨Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff .., Rel.aff ..⟩ h.1 h.2⟩

theorem leafCheck_sound {first : Bool} {k : ℕ} {g B' s l : ℝ} : ∀ (n : ℕ) (b : Box) (x : Array ℤ), b.Mem g B' s l →
    leafCheck first n b k x = true → HasWitness first g B' s l
  | 0, _, _, hb, h => leafOK_sound hb h
  | n + 1, b, x, hb, h => by
    simp only [leafCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨he, h1, h2⟩
    · exact leafOK_sound hb h
    · rcases Box.mem_half he hb with h3 | h3
      · exact leafCheck_sound n _ _ h3 h1
      · exact leafCheck_sound n _ _ h3 h2

theorem check_sound {first : Bool} {g B' s l : ℝ} (hB' : 0 ≤ B') (hs : 0 ≤ s) : ∀ (T : Tree) (b : Box), b.Mem g B' s l →
    check first T b = true → (first = true ∧ g + B' * (1 + s) ≤ 3 / 8) ∨ HasWitness first g B' s l
  | .split d t₁ t₂, b, hb, h => by
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨he, h1, h2⟩ := h
    rcases Box.mem_half he hb with h3 | h3
    · exact check_sound hB' hs t₁ _ h3 h1
    · exact check_sound hB' hs t₂ _ h3 h2
  | .leaf k x, b, hb, h => Or.inr (leafCheck_sound 12 b x hb h)
  | .inside, b, hb, h => by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    refine Or.inl ⟨h.1, ?_⟩
    have hB : (0 : ℝ) < Po.B := by norm_num [Po.B]
    have h1 : (8 * ((b.c₀ + b.h₀) * Po.B + (b.c₁ + b.h₁) * (Po.B + (b.c₂ + b.h₂))) : ℝ) ≤ 3 * (Po.B * Po.B) := by exact_mod_cast h.2
    have e0 := (abs_le.1 hb.1).2
    have e1 := (abs_le.1 hb.2.1).2
    have e2 := (abs_le.1 hb.2.2.1).2
    have h2 : B' * Po.B * (Po.B + s * Po.B) ≤ (b.c₁ + b.h₁) * (Po.B + (b.c₂ + b.h₂)) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by nlinarith [mul_nonneg hB' hB.le])
    have h3 := mul_le_mul_of_nonneg_right (show g * Po.B ≤ b.c₀ + b.h₀ by linarith) hB.le
    refine le_of_mul_le_mul_right ?_ (mul_pos hB hB)
    nlinarith

/-- All parameters of the first chart, and the first with `0 ≤ g + β ≤ 3 / 8` of the second. -/
def root (first : Bool) : Box :=
  let u := 8796093022208
  if first then ⟨u, u, u, u, u, u, u, u⟩ else ⟨3298534883328, u, u, u, 3298534883328, u, u, u⟩

theorem mem_root_true {x y s l : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    (root true).Mem x y s l := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [root, Po.B, ite_true]; push_cast; rw [abs_le]; constructor <;> linarith)

theorem mem_root_false {x y s l : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 3 / 8) (hy : 0 ≤ y) (hy1 : y ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hl : 0 ≤ l)
    (hl1 : l ≤ 1) : (root false).Mem x y s l := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [root, Po.B, Bool.false_eq_true, ite_false]; push_cast; rw [abs_le]; constructor <;> linarith)

/-- There are a view and a motion for all parameters of a chart. In the first chart this is not needed for the small solids of the second one. -/
def HasWitnesses (first : Bool) : Prop :=
  ∀ x y s l : ℝ, 0 ≤ x → x ≤ (if first then 1 else 3 / 8) → 0 ≤ y → y ≤ 1 → 0 ≤ s → s ≤ 1 → 0 ≤ l → l ≤ 1 →
    (first = true ∧ x + y * (1 + s) ≤ 3 / 8) ∨ HasWitness first x y s l

theorem hasWitnesses_of_check {first : Bool} {T : Tree} (h : check first T (root first) = true) : HasWitnesses first := by
  intro x y s l hx hx1 hy hy1 hs hs1 hl hl1
  refine check_sound hy hs T _ ?_ h
  cases first
  · exact mem_root_false hx hx1 hy hy1 hs hs1 hl hl1
  · exact mem_root_true hx hx1 hy hy1 hs hs1 hl hl1

/-- **Seven faces and a threefold axis.** The solid `0 ≤ z` between three planes that go down and three planes that go up, each three permuted by a
third of a turn, for all heights `h`. The number `s` is the angle between the two triangles, `s = 0` for solids with a mirror.
Because of `g < 1` the face `z = 0` is a triangle. For `g > 1` it can be a hexagon (a tetrahedron with three corners cut off); for those
solids see `MinimalityExtra.ThreefoldHexagon`. -/
def SevenFacesWithThreefoldAxisIsLocallyRupert : Prop :=
  ∀ (V : Finset ℝ³) (g β s h : ℝ), 0 < g → g < 1 → 0 < β → 0 ≤ s → s < 1 → 0 < h → ConvexIndependent ℝ ((↑) : V → ℝ³) →
    convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h → IsLocallyRupert V

/-- If there are witnesses in both charts, then all the solids are locally Rupert. -/
theorem isLocallyRupert_of_witnesses (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) : SevenFacesWithThreefoldAxisIsLocallyRupert := by
  intro V g β s h hg hg1 hβ hs hs1 hh hV hS
  have hs0 : 0 < 1 + s := by linarith
  rcases lt_or_ge (1 + s) β with hst | hst
  · exact isLocallyRupert_of_steep hg hg1 hs hs1 hh hst hV hS
  have fin : ∀ {a b r l : ℝ} {W : Wit ℝ} {fr : ℕ → Bool}, Range a b r s h → r * a = g → r * b = β → r * r * l = h * h * (1 - l) →
      Free (mkPar a b r s) l W fr → IsLocallyRupert V := by
    intro a b r l W fr H e1 e2 hl hF
    have hE := sevenFaces_eq H
    rw [e1, e2] at hE
    exact (hasInwardMotion_of_free H hl hF ((simple H).range_eq hV (hS.trans hE))).isLocallyRupert
  have hc := h₁ g (β / (1 + s)) s (h * h / (1 + h * h)) hg.le hg1.le (by positivity) ((div_le_one hs0).2 hst) hs hs1.le (by positivity)
    ((div_le_one (by positivity)).2 (by linarith))
  rw [div_mul_cancel₀ _ hs0.ne'] at hc
  rcases hc with ⟨-, hsm⟩ | ⟨W, fr, hF⟩
  · set r := g + β with hr
    have hr0 : 0 < r := by linarith
    have hc := h₂ r (β / r) s (h * h / (r * r + h * h)) hr0.le hsm (by positivity) ((div_le_one hr0).2 (by linarith)) hs hs1.le (by positivity)
      ((div_le_one (by positivity)).2 (by nlinarith))
    rcases hc with ⟨hc, -⟩ | ⟨W, fr, hF⟩
    · exact absurd hc (by decide)
    · have e1 : r * (1 - β / r) = g := by field_simp; linarith
      simp only [par, Bool.false_eq_true, ite_false, Int.cast_one] at hF
      refine fin ⟨?_, by positivity, hr0, hs, hs1, by rw [e1]; exact hg1, hh⟩ e1 (by field_simp) (by field_simp; ring) hF
      exact pos_of_mul_pos_right (by rw [e1]; exact hg) hr0.le
  · simp only [par, ite_true, Int.cast_one, div_mul_cancel₀ _ hs0.ne'] at hF
    exact fin ⟨hg, hβ, one_pos, hs, hs1, by linarith, hh⟩ (one_mul _) (one_mul _) (by field_simp; ring) hF

/-- If the checker accepts two trees, one for each chart, then all the solids are locally Rupert. -/
theorem isLocallyRupert_of_check {T₁ T₂ : Tree} (h₁ : check true T₁ (root true) = true) (h₂ : check false T₂ (root false) = true) :
    SevenFacesWithThreefoldAxisIsLocallyRupert :=
  isLocallyRupert_of_witnesses (hasWitnesses_of_check h₁) (hasWitnesses_of_check h₂)

/-- The solids exist: for all parameters there is a finite set of vertices, and it has ten elements at the points `vertex g β 1 s h`. -/
theorem exists_vertices {g β s h : ℝ} (hg : 0 < g) (hg1 : g < 1) (hβ : 0 < β) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) :
    ∃ V : Finset ℝ³, ConvexIndependent ℝ ((↑) : V → ℝ³) ∧ convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h ∧
      (V : Set ℝ³) = Set.range (vertex g β 1 s h) := by
  have H : Range g β 1 s h := ⟨hg, hβ, one_pos, hs, hs1, by linarith, hh⟩
  have hE := sevenFaces_eq H
  rw [one_mul, one_mul] at hE
  have hfin := Set.finite_range (vertex g β 1 s h)
  set K := convexHull ℝ (Set.range (vertex g β 1 s h)) with hK
  have hsub : K.extremePoints ℝ ⊆ Set.range (vertex g β 1 s h) := extremePoints_convexHull_subset
  have hf := hfin.subset hsub
  have h1 : ConvexIndependent ℝ ((↑) : hf.toFinset → ℝ³) := by
    have := (convex_convexHull ℝ (Set.range (vertex g β 1 s h))).convexIndependent_extremePoints
    rw [← hK, ← hf.coe_toFinset] at this
    exact this
  have h2 : convexHull ℝ (hf.toFinset : Set ℝ³) = sevenFaces g β s h := by
    rw [hf.coe_toFinset, hE, ← (simple H).hull_eq, ← hK, ← (hf.isClosed_convexHull ℝ).closure_eq]
    exact closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
  exact ⟨hf.toFinset, h1, h2, (simple H).range_eq h1 (h2.trans hE)⟩

end MinimalityExtra.ThreefoldBoxes
