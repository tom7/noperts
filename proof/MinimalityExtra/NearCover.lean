module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# No fit near the trivial poses: the statement and the certificates

A polytope is seen from the direction `u`. A second copy is turned by the rotation with the Cayley vector `x` and shifted, and we ask
whether its shadow lies in the shadow of the first copy. An edge between the faces with the outer normals `n₁` and `n₂` is on the rim if
`n₁ · u ≥ 0 ≥ n₂ · u`. Then `m = c × u`, where `c` is a positive multiple of `n₁ × n₂`, is a nonnegative combination of `n₁` and `n₂`, and each
end point `P` of the edge is extreme in the screen direction `m`. So a fit implies `m · (x × P + x × (x × P) + τ) ≤ 0`, where the
shift `τ` is the same for all these *rows* (`rowv`).

A certificate multiplies the rows by loads `≥ 0` that depend linearly on `u` in a triangle of views and do not depend on `x` in
a cone of axes. The loads satisfy `∑ load · c = κ u`, so the shift cancels. What remains is quadratic in `u`. Its polar coefficients are
certified to be positive for all `x` of the cone with `0 < |x| ≤ 1 / R`. No constant is lost by linearization: the term of second order
in `x` is part of the test.

The test for the kernel is in `MinimalityExtra.NearPack`. This file has the statement (`Good`) and the real algebra.
-/

@[expose] public section

namespace MinimalityExtra.NearCover

/-! ### Vectors and matrices -/

abbrev V3 := ℤ × ℤ × ℤ

/-- A 3 × 3 matrix. -/
structure Mt (R : Type) where
  (a b c d e f g h i : R)

def dot (a b : V3) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2
def neg (a : V3) : V3 := (-a.1, -a.2.1, -a.2.2)
def comb (B G : ℕ) (a b : V3) : V3 := (B * a.1 + G * b.1, B * a.2.1 + G * b.2.1, B * a.2.2 + G * b.2.2)

/-- A row: two outer normals, the direction `c` of the edge, and an end point. -/
structure Rw where
  (n₁ n₂ c P : V3)

/-- The matrix with the columns `N_j × u`. -/
def cx (u : V3) (N : Mt ℤ) : Mt ℤ :=
  ⟨N.d * u.2.2 - N.g * u.2.1, N.e * u.2.2 - N.h * u.2.1, N.f * u.2.2 - N.i * u.2.1,
   N.g * u.1 - N.a * u.2.2, N.h * u.1 - N.b * u.2.2, N.i * u.1 - N.c * u.2.2,
   N.a * u.2.1 - N.d * u.1, N.b * u.2.1 - N.e * u.1, N.c * u.2.1 - N.f * u.1⟩

def add (M N : Mt ℤ) : Mt ℤ :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d, M.e + N.e, M.f + N.f, M.g + N.g, M.h + N.h, M.i + N.i⟩

/-- The linear part of the form of `M` at `w`. -/
def lin (M : Mt ℤ) (w : V3) : ℤ := w.1 * (M.h - M.f) + w.2.1 * (M.c - M.g) + w.2.2 * (M.d - M.b)

/-- The polar form of twice the quadratic part. -/
def quad (M : Mt ℤ) (v w : V3) : ℤ :=
  v.1 * (M.a * w.1 + M.b * w.2.1 + M.c * w.2.2) + v.2.1 * (M.d * w.1 + M.e * w.2.1 + M.f * w.2.2) +
    v.2.2 * (M.g * w.1 + M.h * w.2.1 + M.i * w.2.2) +
  (w.1 * (M.a * v.1 + M.b * v.2.1 + M.c * v.2.2) + w.2.1 * (M.d * v.1 + M.e * v.2.1 + M.f * v.2.2) +
    w.2.2 * (M.g * v.1 + M.h * v.2.1 + M.i * v.2.2)) - 2 * dot v w * (M.a + M.e + M.i)

/-- The form of `M` is positive at all `x` in the cone of `w₁`, `w₂`, `w₃` whose coordinates have sum at most `1 / H`. -/
def tst (H : ℕ) (w₁ w₂ w₃ : V3) (M : Mt ℤ) : Bool :=
  let f₁ := lin M w₁
  let f₂ := lin M w₂
  let f₃ := lin M w₃
  decide (0 ≤ f₁) && decide (0 ≤ f₂) && decide (0 ≤ f₃) &&
  decide (0 < H * (f₁ + f₁) + quad M w₁ w₁) && decide (0 < H * (f₂ + f₂) + quad M w₂ w₂) &&
  decide (0 < H * (f₃ + f₃) + quad M w₃ w₃) && decide (0 < H * (f₁ + f₂) + quad M w₁ w₂) &&
  decide (0 < H * (f₁ + f₃) + quad M w₁ w₃) && decide (0 < H * (f₂ + f₃) + quad M w₂ w₃)

/-- The kernel substitutes arguments without evaluating them. `fz x k` evaluates the integer `x` first and then calls `k`. -/
def fn {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

def fz {α : Type} (x : ℤ) (k : ℤ → α) : α :=
  match x with
  | .ofNat n => fn n fun n => k (.ofNat n)
  | .negSucc n => fn n fun n => k (.negSucc n)

theorem fn_eq {α : Type} (n : ℕ) (k : ℕ → α) : fn n k = k n := by cases n <;> rfl
theorem fz_eq {α : Type} (x : ℤ) (k : ℤ → α) : fz x k = k x := by cases x <;> simp only [fz, fn_eq]

def fv {α : Type} (v : V3) (k : V3 → α) : α := fz v.1 fun a => fz v.2.1 fun b => fz v.2.2 fun c => k (a, b, c)
theorem fv_eq {α : Type} (v : V3) (k : V3 → α) : fv v k = k v := by simp only [fv, fz_eq]

/-- The fixed data: the bound `R`, all rows, and the views that are treated separately. -/
structure Dat where
  (R : ℕ)
  (tab : List Rw)
  (pts : List V3)

def noRow : Rw := ⟨(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)⟩

/-! ### The statement -/

/-- The product of an integer vector and a real vector. -/
def rdot (a : V3) (u : ℝ × ℝ × ℝ) : ℝ := a.1 * u.1 + a.2.1 * u.2.1 + a.2.2 * u.2.2

/-- `(c × u) · (x × P + x × (x × P) + τ)`. -/
def rowv (c P : V3) (u x τ : ℝ × ℝ × ℝ) : ℝ :=
  let m₁ := c.2.1 * u.2.2 - c.2.2 * u.2.1
  let m₂ := c.2.2 * u.1 - c.1 * u.2.2
  let m₃ := c.1 * u.2.1 - c.2.1 * u.1
  let y₁ := x.2.1 * P.2.2 - x.2.2 * P.2.1
  let y₂ := x.2.2 * P.1 - x.1 * P.2.2
  let y₃ := x.1 * P.2.1 - x.2.1 * P.1
  m₁ * (y₁ + (x.2.1 * y₃ - x.2.2 * y₂) + τ.1) + m₂ * (y₂ + (x.2.2 * y₁ - x.1 * y₃) + τ.2.1) +
    m₃ * (y₃ + (x.1 * y₂ - x.2.1 * y₁) + τ.2.2)

/-- No motion with `0 < |x| ≤ 1 / R` satisfies all rows of the view `u`. -/
def NoFit (D : Dat) (u : ℝ × ℝ × ℝ) : Prop :=
  ∀ x τ : ℝ × ℝ × ℝ, x ≠ 0 → (D.R : ℝ) ^ 2 * (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) ≤ 1 →
    ¬ ∀ r ∈ D.tab, 0 ≤ rdot r.n₁ u → rdot r.n₂ u ≤ 0 → rowv r.c r.P u x τ ≤ 0

/-- All views in the half-spaces `hs` have no fit. -/
def Good (D : Dat) (hs : List V3) : Prop :=
  ∀ u : ℝ × ℝ × ℝ, u ≠ 0 → (∀ g ∈ hs, 0 ≤ rdot g u) → NoFit D u

/-! ### Real forms -/

/-- The form of the matrix `M` at `x`: twice `x · v(M) + xᵀ M x - |x|² tr M`. -/
def frm (M : Mt ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  x.1 * (M.h - M.f) + x.2.1 * (M.c - M.g) + x.2.2 * (M.d - M.b) +
  (x.1 * (M.a * x.1 + M.b * x.2.1 + M.c * x.2.2) + x.2.1 * (M.d * x.1 + M.e * x.2.1 + M.f * x.2.2) +
    x.2.2 * (M.g * x.1 + M.h * x.2.1 + M.i * x.2.2)) - (x.1 ^ 2 + x.2.1 ^ 2 + x.2.2 ^ 2) * (M.a + M.e + M.i)

def cM (M : Mt ℤ) : Mt ℝ := ⟨M.a, M.b, M.c, M.d, M.e, M.f, M.g, M.h, M.i⟩

/-- The point with the coordinates `p`, `q`, `r`. -/
def pt (a b c : V3) (p q r : ℝ) : ℝ × ℝ × ℝ :=
  (p * a.1 + q * b.1 + r * c.1, p * a.2.1 + q * b.2.1 + r * c.2.1, p * a.2.2 + q * b.2.2 + r * c.2.2)

theorem abstract_pos {f₁ f₂ f₃ q₁₁ q₂₂ q₃₃ q₁₂ q₁₃ q₂₃ H p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 < p + q + r) (hH : H * (p + q + r) ≤ 1) (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂) (h₃ : 0 ≤ f₃)
    (t₁₁ : 0 < H * (f₁ + f₁) + q₁₁) (t₂₂ : 0 < H * (f₂ + f₂) + q₂₂) (t₃₃ : 0 < H * (f₃ + f₃) + q₃₃)
    (t₁₂ : 0 < H * (f₁ + f₂) + q₁₂) (t₁₃ : 0 < H * (f₁ + f₃) + q₁₃) (t₂₃ : 0 < H * (f₂ + f₃) + q₂₃) :
    0 < 2 * (p * f₁ + q * f₂ + r * f₃) +
      (p ^ 2 * q₁₁ + q ^ 2 * q₂₂ + r ^ 2 * q₃₃ + 2 * (p * q * q₁₂ + p * r * q₁₃ + q * r * q₂₃)) := by
  have hF : 0 ≤ p * f₁ + q * f₂ + r * f₃ := by positivity
  have h := mul_le_mul_of_nonneg_right hH hF
  have key : 0 < p ^ 2 * (H * (f₁ + f₁) + q₁₁) + q ^ 2 * (H * (f₂ + f₂) + q₂₂) + r ^ 2 * (H * (f₃ + f₃) + q₃₃) := by
    rcases hp.eq_or_lt with rfl | hp
    · rcases hq.eq_or_lt with rfl | hq
      · have : 0 < r := by linarith
        positivity
      · positivity
    · positivity
  have a := mul_nonneg (mul_nonneg hp hq) t₁₂.le
  have b := mul_nonneg (mul_nonneg hp hr) t₁₃.le
  have c := mul_nonneg (mul_nonneg hq hr) t₂₃.le
  linarith only [h, key, a, b, c]

theorem frm_pos {H : ℕ} {w₁ w₂ w₃ : V3} {M : Mt ℤ} (h : tst H w₁ w₂ w₃ M = true) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 < p + q + r) (hH : H * (p + q + r) ≤ 1) : 0 < frm (cM M) (pt w₁ w₂ w₃ p q r) := by
  simp only [tst, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, t₁₁⟩, t₂₂⟩, t₃₃⟩, t₁₂⟩, t₁₃⟩, t₂₃⟩ := h
  have := abstract_pos (f₁ := (lin M w₁ : ℤ)) (f₂ := (lin M w₂ : ℤ)) (f₃ := (lin M w₃ : ℤ)) (q₁₁ := (quad M w₁ w₁ : ℤ))
    (q₂₂ := (quad M w₂ w₂ : ℤ)) (q₃₃ := (quad M w₃ w₃ : ℤ)) (q₁₂ := (quad M w₁ w₂ : ℤ)) (q₁₃ := (quad M w₁ w₃ : ℤ))
    (q₂₃ := (quad M w₂ w₃ : ℤ)) hp hq hr hs hH (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    (by exact_mod_cast t₁₁) (by exact_mod_cast t₂₂) (by exact_mod_cast t₃₃) (by exact_mod_cast t₁₂) (by exact_mod_cast t₁₃)
    (by exact_mod_cast t₂₃)
  have e : 2 * frm (cM M) (pt w₁ w₂ w₃ p q r) = 2 * (p * ((lin M w₁ : ℤ) : ℝ) + q * (lin M w₂ : ℤ) + r * (lin M w₃ : ℤ)) +
      (p ^ 2 * (quad M w₁ w₁ : ℤ) + q ^ 2 * (quad M w₂ w₂ : ℤ) + r ^ 2 * (quad M w₃ w₃ : ℤ) +
        2 * (p * q * (quad M w₁ w₂ : ℤ) + p * r * (quad M w₁ w₃ : ℤ) + q * r * (quad M w₂ w₃ : ℤ))) := by
    simp only [frm, cM, pt, lin, quad, dot]
    push_cast
    ring
  linarith

/-- The form of `∑ load • c Pᵀ`, crossed with `u`, plus the term of the shift. -/
def tot (N : Mt ℝ) (C : ℝ × ℝ × ℝ) (u x τ : ℝ × ℝ × ℝ) : ℝ :=
  frm ⟨N.d * u.2.2 - N.g * u.2.1, N.e * u.2.2 - N.h * u.2.1, N.f * u.2.2 - N.i * u.2.1,
    N.g * u.1 - N.a * u.2.2, N.h * u.1 - N.b * u.2.2, N.i * u.1 - N.c * u.2.2,
    N.a * u.2.1 - N.d * u.1, N.b * u.2.1 - N.e * u.1, N.c * u.2.1 - N.f * u.1⟩ x +
  ((C.2.1 * u.2.2 - C.2.2 * u.2.1) * τ.1 + (C.2.2 * u.1 - C.1 * u.2.2) * τ.2.1 + (C.1 * u.2.1 - C.2.1 * u.1) * τ.2.2)

/-- `p A + q B + r C` -/
def cmb (p q r : ℝ) (A B C : Mt ℤ) : Mt ℝ :=
  ⟨p * A.a + q * B.a + r * C.a, p * A.b + q * B.b + r * C.b, p * A.c + q * B.c + r * C.c,
   p * A.d + q * B.d + r * C.d, p * A.e + q * B.e + r * C.e, p * A.f + q * B.f + r * C.f,
   p * A.g + q * B.g + r * C.g, p * A.h + q * B.h + r * C.h, p * A.i + q * B.i + r * C.i⟩

theorem size_bound {g w₁ w₂ w₃ : V3} {d H R : ℕ} (hd : 0 < d) (h₁ : (d : ℤ) ≤ dot g w₁) (h₂ : (d : ℤ) ≤ dot g w₂)
    (h₃ : (d : ℤ) ≤ dot g w₃) (hH : (H : ℤ) * H * dot g g ≤ d * d * (R * R)) {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hx : (R : ℝ) ^ 2 * ((pt w₁ w₂ w₃ p q r).1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.2 ^ 2) ≤ 1) :
    H * (p + q + r) ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁' : (d : ℝ) ≤ (dot g w₁ : ℤ) := by exact_mod_cast h₁
  have h₂' : (d : ℝ) ≤ (dot g w₂ : ℤ) := by exact_mod_cast h₂
  have h₃' : (d : ℝ) ≤ (dot g w₃ : ℤ) := by exact_mod_cast h₃
  have hH' : (H : ℝ) * H * (dot g g : ℤ) ≤ d * d * (R * R) := by exact_mod_cast hH
  generalize hX : pt w₁ w₂ w₃ p q r = X at hx
  have e : rdot g X = p * (dot g w₁ : ℤ) + q * (dot g w₂ : ℤ) + r * (dot g w₃ : ℤ) := by
    rw [← hX]; simp only [rdot, pt, dot]; push_cast; ring
  have a : d * (p + q + r) ≤ rdot g X := by
    rw [e]; linarith only [mul_le_mul_of_nonneg_left h₁' hp, mul_le_mul_of_nonneg_left h₂' hq, mul_le_mul_of_nonneg_left h₃' hr]
  have cs : rdot g X ^ 2 ≤ (dot g g : ℤ) * (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2) := by
    simp only [rdot, dot]; push_cast
    linarith only [sq_nonneg ((g.1 : ℝ) * X.2.1 - g.2.1 * X.1), sq_nonneg ((g.1 : ℝ) * X.2.2 - g.2.2 * X.1),
      sq_nonneg ((g.2.1 : ℝ) * X.2.2 - g.2.2 * X.2.1)]
  have hX0 : 0 ≤ X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2 := by positivity
  have b : (H * rdot g X) ^ 2 ≤ (d : ℝ) ^ 2 := by
    calc (H * rdot g X) ^ 2 = H ^ 2 * rdot g X ^ 2 := by ring
      _ ≤ H ^ 2 * ((dot g g : ℤ) * (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2)) := by gcongr
      _ = (H * H * (dot g g : ℤ)) * (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2) := by ring
      _ ≤ (d * d * (R * R)) * (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2) := by gcongr
      _ = d ^ 2 * (R ^ 2 * (X.1 ^ 2 + X.2.1 ^ 2 + X.2.2 ^ 2)) := by ring
      _ ≤ d ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have b' := abs_le_of_sq_le_sq' b hd'.le
  have : d * (H * (p + q + r)) ≤ d * 1 := by
    have := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) H)
    linarith [b'.2]
  exact le_of_mul_le_mul_left this hd'

theorem six_pos {p q r A B C E F G : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 < p + q + r) (hA : 0 ≤ A)
    (hA' : 0 < A ∨ 0 < q + r) (hB : 0 < B) (hC : 0 < C) (hE : 0 < E) (hF : 0 < F) (hG : 0 < G) :
    0 < p ^ 2 * A + q ^ 2 * B + r ^ 2 * C + p * q * E + p * r * F + q * r * G := by
  rcases hq.eq_or_lt with rfl | hq
  · rcases hr.eq_or_lt with rfl | hr
    · have hp : 0 < p := by linarith
      have : 0 < A := hA'.resolve_right (by simp)
      positivity
    · positivity
  · positivity

/-- The combination at `u = p a + q b + r c` in terms of the polar coefficients. -/
theorem tot_eq (A B C : Mt ℤ) (a b c : V3) (p q r : ℝ) (x : ℝ × ℝ × ℝ) :
    tot (cmb p q r A B C) (0, 0, 0) (pt a b c p q r) x (0, 0, 0) =
      p ^ 2 * frm (cM (cx a A)) x + q ^ 2 * frm (cM (cx b B)) x + r ^ 2 * frm (cM (cx c C)) x +
      p * q * frm (cM (add (cx a B) (cx b A))) x + p * r * frm (cM (add (cx a C) (cx c A))) x +
      q * r * frm (cM (add (cx b C) (cx c B))) x := by
  simp only [tot, frm, cmb, pt, cM, add, cx]
  push_cast
  ring

/-! ### Soundness -/

variable {D : Dat}

/-- What the tree of cones proves: no `x` in the cone. -/
def ConeOk (D : Dat) (rs : List Rw) (u : ℝ × ℝ × ℝ) (w₁ w₂ w₃ : V3) : Prop :=
  ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → ∀ τ : ℝ × ℝ × ℝ,
    (D.R : ℝ) ^ 2 * ((pt w₁ w₂ w₃ p q r).1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.1 ^ 2 + (pt w₁ w₂ w₃ p q r).2.2 ^ 2) ≤ 1 →
    ¬ ∀ s ∈ rs, rowv s.c s.P u (pt w₁ w₂ w₃ p q r) τ ≤ 0

theorem pt_rot (a b c : V3) (p q r : ℝ) : pt a b c p q r = pt b c a q r p := by
  simp only [pt, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring

theorem pt_left {B G : ℕ} (hG : 0 < G) (a b c : V3) (p q r : ℝ) :
    pt a b c p q r = pt a b (comb B G b c) p (q - B * r / G) (r / G) := by
  have : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  simp only [pt, comb, Prod.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem pt_right {B G : ℕ} (hB : 0 < B) (a b c : V3) (p q r : ℝ) :
    pt a b c p q r = pt a (comb B G b c) c p (q / B) (r - G * q / B) := by
  have : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  simp only [pt, comb, Prod.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A property of all points of a triangle follows from the two parts. -/
theorem split_cases {B G : ℕ} (hB : 0 < B) (hG : 0 < G) {a b c : V3} {Q : ℝ × ℝ × ℝ → Prop}
    (hl : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → Q (pt a b (comb B G b c) p q r))
    (hr : ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → Q (pt a (comb B G b c) c p q r)) :
    ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → Q (pt a b c p q r) := by
  intro p q r h1 h2 h3 h4
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hG' : (0 : ℝ) < G := by exact_mod_cast hG
  rcases le_total (B * r) (G * q) with h | h
  · rw [pt_left (B := B) hG]
    have e : 0 ≤ q - B * r / G := by rw [sub_nonneg, div_le_iff₀ hG']; linarith
    have e' : 0 ≤ r / G := by positivity
    refine hl _ _ _ h1 e e' ?_
    rcases h3.eq_or_lt with rfl | h3
    · simpa using h4
    · have : 0 < r / G := by positivity
      linarith
  · rw [pt_right (G := G) hB]
    have e : 0 ≤ r - G * q / B := by rw [sub_nonneg, div_le_iff₀ hB']; linarith
    have e' : 0 ≤ q / B := by positivity
    refine hr _ _ _ h1 e' e ?_
    rcases h2.eq_or_lt with rfl | h2
    · simpa using h4
    · have : 0 < q / B := by positivity
      linarith

theorem rdot_pt (g a b c : V3) (p q r : ℝ) :
    rdot g (pt a b c p q r) = p * (dot g a : ℤ) + q * (dot g b : ℤ) + r * (dot g c : ℤ) := by
  simp only [rdot, pt, dot]; push_cast; ring

/-- Every nonzero vector lies in one of the eight octants. -/
theorem octant {Q : ℝ × ℝ × ℝ → Prop}
    (h : ∀ s₁ ∈ ({1024, -1024} : Set ℤ), ∀ s₂ ∈ ({1024, -1024} : Set ℤ), ∀ s₃ ∈ ({1024, -1024} : Set ℤ),
      ∀ p q r : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 < p + q + r → Q (pt (s₁, 0, 0) (0, s₂, 0) (0, 0, s₃) p q r)) :
    ∀ x : ℝ × ℝ × ℝ, x ≠ 0 → Q x := by
  have one : ∀ y : ℝ, ∃ s ∈ ({1024, -1024} : Set ℤ), ∃ p : ℝ, 0 ≤ p ∧ p * s = y := by
    intro y
    rcases le_total 0 y with hy | hy
    · exact ⟨1024, by simp, y / 1024, by positivity, by push_cast; ring⟩
    · exact ⟨-1024, by simp, -y / 1024, by linarith, by push_cast; ring⟩
  rintro ⟨x, y, z⟩ hx
  obtain ⟨s₁, m₁, p, hp, rfl⟩ := one x
  obtain ⟨s₂, m₂, q, hq, rfl⟩ := one y
  obtain ⟨s₃, m₃, r, hr, rfl⟩ := one z
  have hs : 0 < p + q + r := by
    rcases (add_nonneg (add_nonneg hp hq) hr).eq_or_lt with h0 | h0
    · refine absurd ?_ hx
      have a : p = 0 := by linarith
      have b : q = 0 := by linarith
      have c : r = 0 := by linarith
      simp [a, b, c]
    · exact h0
  convert h s₁ m₁ s₂ m₂ s₃ m₃ p q r hp hq hr hs using 1
  simp [pt]

/-- Three vectors `g` that are dual to `a`, `b`, `c` up to positive factors: a point is known by its products with the `g`. -/
theorem eq_pt {g₁ g₂ g₃ a b c : V3} (h₁₁ : 0 < dot g₁ a) (h₁₂ : dot g₁ b = 0) (h₁₃ : dot g₁ c = 0) (h₂₁ : dot g₂ a = 0)
    (h₂₂ : 0 < dot g₂ b) (h₂₃ : dot g₂ c = 0) (h₃₁ : dot g₃ a = 0) (h₃₂ : dot g₃ b = 0) (h₃₃ : 0 < dot g₃ c) (u : ℝ × ℝ × ℝ) :
    u = pt a b c (rdot g₁ u / (dot g₁ a : ℤ)) (rdot g₂ u / (dot g₂ b : ℤ)) (rdot g₃ u / (dot g₃ c : ℤ)) := by
  have p₁ : (0 : ℝ) < (dot g₁ a : ℤ) := by exact_mod_cast h₁₁
  have p₂ : (0 : ℝ) < (dot g₂ b : ℤ) := by exact_mod_cast h₂₂
  have p₃ : (0 : ℝ) < (dot g₃ c : ℤ) := by exact_mod_cast h₃₃
  generalize hv : pt a b c (rdot g₁ u / (dot g₁ a : ℤ)) (rdot g₂ u / (dot g₂ b : ℤ)) (rdot g₃ u / (dot g₃ c : ℤ)) = v
  have e₁ : rdot g₁ v = rdot g₁ u := by rw [← hv, rdot_pt, h₁₂, h₁₃]; field_simp; push_cast; ring
  have e₂ : rdot g₂ v = rdot g₂ u := by rw [← hv, rdot_pt, h₂₁, h₂₃]; field_simp; push_cast; ring
  have e₃ : rdot g₃ v = rdot g₃ u := by rw [← hv, rdot_pt, h₃₁, h₃₂]; field_simp; push_cast; ring
  have hd : dot g₁ (g₂.2.1 * g₃.2.2 - g₂.2.2 * g₃.2.1, g₂.2.2 * g₃.1 - g₂.1 * g₃.2.2, g₂.1 * g₃.2.1 - g₂.2.1 * g₃.1) ≠ 0 := by
    intro h0
    have : dot g₁ a * dot g₂ b * dot g₃ c = 0 := by
      have k : dot g₁ (g₂.2.1 * g₃.2.2 - g₂.2.2 * g₃.2.1, g₂.2.2 * g₃.1 - g₂.1 * g₃.2.2, g₂.1 * g₃.2.1 - g₂.2.1 * g₃.1) *
          dot a (b.2.1 * c.2.2 - b.2.2 * c.2.1, b.2.2 * c.1 - b.1 * c.2.2, b.1 * c.2.1 - b.2.1 * c.1) =
          dot g₁ a * (dot g₂ b * dot g₃ c - dot g₂ c * dot g₃ b) - dot g₁ b * (dot g₂ a * dot g₃ c - dot g₂ c * dot g₃ a) +
          dot g₁ c * (dot g₂ a * dot g₃ b - dot g₂ b * dot g₃ a) := by simp only [dot]; ring
      rw [h0, h₁₂, h₁₃, h₂₃] at k
      linear_combination -k
    have : 0 < dot g₁ a * dot g₂ b * dot g₃ c := by positivity
    omega
  have hd' : ((dot g₁ (g₂.2.1 * g₃.2.2 - g₂.2.2 * g₃.2.1, g₂.2.2 * g₃.1 - g₂.1 * g₃.2.2, g₂.1 * g₃.2.1 - g₂.2.1 * g₃.1) : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast hd
  obtain ⟨u₁, u₂, u₃⟩ := u
  obtain ⟨v₁, v₂, v₃⟩ := v
  simp only [rdot] at e₁ e₂ e₃
  simp only [dot] at hd'
  push_cast at hd'
  simp only [Prod.mk.injEq]
  refine ⟨mul_left_cancel₀ hd' ?_, mul_left_cancel₀ hd' ?_, mul_left_cancel₀ hd' ?_⟩
  · linear_combination -((g₂.2.1 : ℝ) * g₃.2.2 - g₂.2.2 * g₃.2.1) * e₁ - ((g₃.2.1 : ℝ) * g₁.2.2 - g₃.2.2 * g₁.2.1) * e₂ -
      ((g₁.2.1 : ℝ) * g₂.2.2 - g₁.2.2 * g₂.2.1) * e₃
  · linear_combination -((g₂.2.2 : ℝ) * g₃.1 - g₂.1 * g₃.2.2) * e₁ - ((g₃.2.2 : ℝ) * g₁.1 - g₃.1 * g₁.2.2) * e₂ -
      ((g₁.2.2 : ℝ) * g₂.1 - g₁.1 * g₂.2.2) * e₃
  · linear_combination -((g₂.1 : ℝ) * g₃.2.1 - g₂.2.1 * g₃.1) * e₁ - ((g₃.1 : ℝ) * g₁.2.1 - g₃.2.1 * g₁.1) * e₂ -
      ((g₁.1 : ℝ) * g₂.2.1 - g₁.2.1 * g₂.1) * e₃

/-- Division of a region by a plane. -/
theorem good_split (z : V3) {hs : List V3} (h₁ : Good D (z :: hs)) (h₂ : Good D (neg z :: hs)) : Good D hs := by
  intro u hu h
  rcases le_total 0 (rdot z u) with hz | hz
  · exact h₁ u hu (List.forall_mem_cons.mpr ⟨hz, h⟩)
  · refine h₂ u hu (List.forall_mem_cons.mpr ⟨?_, h⟩)
    have : rdot (neg z) u = -rdot z u := by simp only [rdot, neg]; push_cast; ring
    rw [this]; linarith

theorem rdot_getD {hs : List V3} {u : ℝ × ℝ × ℝ} (h : ∀ g ∈ hs, 0 ≤ rdot g u) (i : ℕ) : 0 ≤ rdot (hs.getD i (0, 0, 0)) u := by
  by_cases hi : i < hs.length
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (not_lt.mp hi)]; simp [rdot]

end MinimalityExtra.NearCover
