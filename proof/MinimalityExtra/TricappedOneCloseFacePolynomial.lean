module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

/-!
# A polynomial in five letters that is nonnegative in the positive orthant

The polynomial has 1,790 monomials, all with positive coefficients. They are not written out: the polynomial is
evaluated by the kernel in nested coefficient lists, and the list evaluation is proved to respect sums and products.

* `form`: the polynomial, over any type with `+`, `-`, `*`.
* `form_nonneg`: it is nonnegative for nonnegative letters.
-/

@[expose] public section

namespace Minimality.OneClose.Positive

/-- A polynomial in one letter over `α`: the coefficients, constant term first. -/
structure Coeffs (α : Type) where
  l : List α

namespace Coeffs

variable {α : Type}

def addL [Add α] : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

def mulL [Add α] [Mul α] (zero : α) : List α → List α → List α
  | [], _ => []
  | a :: p, q => addL (q.map (a * ·)) (zero :: mulL zero p q)

instance [Add α] : Add (Coeffs α) := ⟨fun p q => ⟨addL p.l q.l⟩⟩
instance [Neg α] : Neg (Coeffs α) := ⟨fun p => ⟨p.l.map (-·)⟩⟩
instance [Add α] [Neg α] : Sub (Coeffs α) := ⟨fun p q => p + -q⟩
instance [Add α] [Mul α] [Zero α] : Mul (Coeffs α) := ⟨fun p q => ⟨mulL 0 p.l q.l⟩⟩
instance : Zero (Coeffs α) := ⟨⟨[]⟩⟩

/-- A constant. -/
def C (a : α) : Coeffs α := ⟨[a]⟩
/-- The letter. -/
def X [Zero α] (one : α) : Coeffs α := ⟨[0, one]⟩

/-- `e` respects the operations. -/
structure IsHom [Add α] [Neg α] [Mul α] [Zero α] (e : α → ℝ) : Prop where
  zero : e 0 = 0
  add : ∀ a b, e (a + b) = e a + e b
  neg : ∀ a, e (-a) = -e a
  mul : ∀ a b, e (a * b) = e a * e b

/-- The value at `x`, the coefficients valued by `e`. -/
def ev (e : α → ℝ) (x : ℝ) (p : Coeffs α) : ℝ := p.l.foldr (fun a r => e a + x * r) 0

variable [Add α] [Neg α] [Mul α] [Zero α] {e : α → ℝ} (h : IsHom e) (x : ℝ)
include h

theorem ev_addL (p q : List α) : ev e x ⟨addL p q⟩ = ev e x ⟨p⟩ + ev e x ⟨q⟩ := by
  induction p generalizing q with
  | nil => simp [ev, addL]
  | cons a p ih =>
    cases q with
    | nil => simp [ev, addL]
    | cons b q =>
      have := ih q
      simp only [ev, addL, List.foldr_cons] at this ⊢
      rw [this, h.add]; ring

theorem ev_scale (a : α) (q : List α) : ev e x ⟨q.map (a * ·)⟩ = e a * ev e x ⟨q⟩ := by
  induction q with
  | nil => simp [ev]
  | cons b q ih =>
    simp only [ev, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, h.mul]; ring

theorem ev_mulL (p q : List α) : ev e x ⟨mulL 0 p q⟩ = ev e x ⟨p⟩ * ev e x ⟨q⟩ := by
  induction p with
  | nil => simp [ev, mulL]
  | cons a p ih =>
    have c : ev e x ⟨0 :: mulL 0 p q⟩ = x * ev e x ⟨mulL 0 p q⟩ := by
      simp [ev, h.zero]
    rw [mulL, ev_addL h, ev_scale h, c, ih]
    have : ev e x ⟨a :: p⟩ = e a + x * ev e x ⟨p⟩ := rfl
    rw [this]; ring

theorem ev_neg (p : List α) : ev e x ⟨p.map (-·)⟩ = -ev e x ⟨p⟩ := by
  induction p with
  | nil => simp [ev]
  | cons b q ih =>
    simp only [ev, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, h.neg]; ring

theorem isHom : IsHom (ev e x) where
  zero := rfl
  add p q := ev_addL h x p.l q.l
  neg p := ev_neg h x p.l
  mul p q := ev_mulL h x p.l q.l

omit [Add α] [Neg α] [Mul α] [Zero α] h in
theorem ev_C (a : α) : ev e x (C a) = e a := by simp [ev, C]

theorem ev_X (one : α) (h1 : e one = 1) : ev e x (X one) = x := by
  simp [ev, X, h.zero, h1]

omit [Add α] [Neg α] [Mul α] [Zero α] h in
theorem ev_nonneg {pos : α → Bool} (he : ∀ a, pos a = true → 0 ≤ e a) (hx : 0 ≤ x) (p : Coeffs α)
    (hp : p.l.all pos = true) : 0 ≤ ev e x p := by
  obtain ⟨l⟩ := p
  induction l with
  | nil => simp [ev]
  | cons a q ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    exact add_nonneg (he a hp.1) (mul_nonneg hx (ih hp.2))

end Coeffs

/-- The polynomial `(g + 1) u p(1) + s (g + 1) Q(1) - 2 (s + y)²` in the letters `v, h, s, y, w`. -/
def form {α : Type} [Add α] [Sub α] [Mul α] (one v h s y w : α) : α :=
  let m := one + y + w
  let C := one + v
  let g := m + v
  let A := g + h + s
  let u := m * A
  let R := g + s + y * A
  let Z := s + y * A
  let M := A + one + y * A
  let k := u - h
  let l := k - C
  let L := u + v * h
  let i := A * g + y * (A + one) * v
  let f := g + one
  let B := y * v * (u - one)
  let J := y * (u * (u + m) - (u - v))
  let t := g * (R + i) - B
  let p := f * y * A * (L * i - g * C * R) - Z * ((A * C + k) * i + g * C * (y * A * (u + m - one) - (A + one) * R))
  let q := ((L - C) * f * M - (R + one) * l) * t - f * (f * C * M + l) * B - f * (R * C + L) * J
  u * f * p + s * q - (s + y) * (s + y) - (s + y) * (s + y)

theorem map_form {α β : Type} [Add α] [Sub α] [Mul α] [Add β] [Sub β] [Mul β] (e : α → β)
    (ha : ∀ a b, e (a + b) = e a + e b) (hs : ∀ a b, e (a - b) = e a - e b) (hm : ∀ a b, e (a * b) = e a * e b)
    (one v h s y w : α) : e (form one v h s y w) = form (e one) (e v) (e h) (e s) (e y) (e w) := by
  simp only [form, ha, hs, hm]

abbrev R1 := Coeffs ℤ
abbrev R2 := Coeffs R1
abbrev R3 := Coeffs R2
abbrev R4 := Coeffs R3
abbrev R5 := Coeffs R4

open Coeffs

def pos1 (p : R1) : Bool := p.l.all fun a => decide (0 ≤ a)
def pos2 (p : R2) : Bool := p.l.all pos1
def pos3 (p : R3) : Bool := p.l.all pos2
def pos4 (p : R4) : Bool := p.l.all pos3
def pos5 (p : R5) : Bool := p.l.all pos4

/-- `form` in the nested coefficient lists. -/
def formL : R5 :=
  form (C (C (C (C (C 1))))) (X (C (C (C (C 1))))) (C (X (C (C (C 1))))) (C (C (X (C (C 1))))) (C (C (C (X (C 1)))))
    (C (C (C (C (X 1)))))

theorem formL_pos : pos5 formL = true := by decide +kernel

theorem form_nonneg {v h s y w : ℝ} (hv : 0 ≤ v) (hh : 0 ≤ h) (hs : 0 ≤ s) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    0 ≤ form 1 v h s y w := by
  have H0 : IsHom (fun a : ℤ => (a : ℝ)) :=
    ⟨Int.cast_zero, fun a b => Int.cast_add a b, fun a => Int.cast_neg a, fun a b => Int.cast_mul a b⟩
  have H1 := isHom H0 w
  have H2 := isHom H1 y
  have H3 := isHom H2 s
  have H4 := isHom H3 h
  have H5 := isHom H4 v
  have N1 : ∀ p, pos1 p = true → 0 ≤ ev (fun a : ℤ => (a : ℝ)) w p := fun p hp =>
    ev_nonneg w (fun a ha => Int.cast_nonneg (of_decide_eq_true ha)) hw p hp
  have N2 := fun p (hp : pos2 p = true) => ev_nonneg y N1 hy p hp
  have N3 := fun p (hp : pos3 p = true) => ev_nonneg s N2 hs p hp
  have N4 := fun p (hp : pos4 p = true) => ev_nonneg h N3 hh p hp
  have N5 := ev_nonneg v N4 hv formL (formL_pos)
  refine N5.trans_eq ?_
  unfold formL
  rw [map_form _ H5.add (fun a b => ?_) H5.mul]
  · simp only [ev_C, ev_X, H0, H1, H2, H3, H4, Int.cast_one]
  · change ev _ v (a + -b) = _
    rw [H5.add, H5.neg, sub_eq_add_neg]

end Minimality.OneClose.Positive
