module

public import Mathlib

@[expose] public section

namespace Minimality.AstraA4

/-! ## (a) hole1 identity and the bound (1) -/

/-- depth of `x4 - x0 = (-D, b, c)` at the view `w = (1,o,0)` against the Gram matrix with diagonal
`(g,X,Y)` and off-diagonals `(-i,-j,-k)` (order 01, 02, 12). -/
def hole1 (g X Y i j k D b c o : ℝ) : ℝ :=
  -D * (g * 1 + (-i) * o + 0) + b * ((-i) * 1 + X * o + (-k) * 0) + c * ((-j) * 1 + (-k) * o + Y * 0)

def Fv (g i j D b c : ℝ) : ℝ := D * g + b * i + c * j
def Ev (X i k D b c : ℝ) : ℝ := b * X + D * i - c * k

/-- bound (1), unnormalized: `C F >= D E + c(b-D) i + c C j + c D k` from the hole row
`b X <= C g + (C-b) i`, where `C = c - D`. -/
theorem bound1 {g X i j k D b c : ℝ} (hD : 0 < D)
    (hrow : b * X ≤ (c - D) * g + ((c - D) - b) * i) :
    D * Ev X i k D b c + c * (b - D) * i + c * (c - D) * j + c * D * k ≤
      (c - D) * Fv g i j D b c := by
  simp only [Ev, Fv]
  nlinarith [mul_le_mul_of_nonneg_left hrow hD.le]

/-! ## (b) reduction (2) of the M depth test -/

noncomputable def L52 (d e f T : ℝ) : ℝ := (d * T + 1 - e) / f
noncomputable def L65 (d e f T : ℝ) : ℝ := (e - d * T) / (1 - f)
noncomputable def L45 (a b c d e f T : ℝ) : ℝ := ((a - d) * T + e - b) / (c - f)

/-- depths at `M`: `z0 = -T, z1 = 0, z2 = 1, z6 = y`, `z4`, `z5`. -/
def z4 (a b c T y : ℝ) : ℝ := -a * T + b + c * y
def z5 (d e f T y : ℝ) : ℝ := -d * T + e + f * y

/-! ## (c) R4: `F1a < tau Dd` gives the six strict rows -/

def cd3 (u0 u1 u2 v0 v1 v2 w0 w1 w2 : ℝ) : ℝ :=
  (u1 * v2 - u2 * v1) * w0 + (u2 * v0 - u0 * v2) * w1 + (u0 * v1 - u1 * v0) * w2

def xi0 (p a d : ℝ) : Fin 7 → ℝ := ![1, 0, 0, p, a, d, 0]
def xi1 (q b e : ℝ) : Fin 7 → ℝ := ![0, 0, 1, q, b, e, 0]
def xi2 (r c f : ℝ) : Fin 7 → ℝ := ![0, 0, 0, r, c, f, 1]

def crimF (X0 X1 X2 : Fin 7 → ℝ) (w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  cd3 (X0 B - X0 A) (X1 B - X1 A) (X2 B - X2 A) (X0 m - X0 A) (X1 m - X1 A) (X2 m - X2 A) w0 w1 w2

def cr (p q r a b c d e f w0 w1 w2 : ℝ) (A B m : Fin 7) : ℝ :=
  crimF (xi0 p a d) (xi1 q b e) (xi2 r c f) w0 w1 w2 A B m

/-- same shape as `Minimality.Cell1E9EP.crow`, with `Dd`, `F1a` abstract reals. -/
def crow (p q r a b c d e f o Dd F1a : ℝ) (A B m : Fin 7) : ℝ :=
  cr p q r a b c d e f 1 o 0 A B m * Dd + cr p q r a b c d e f 0 (-1) 1 A B m * F1a

section vals
variable (p q r a b c d e f o Z : ℝ)
end vals

theorem tau_pos {o m n : ℝ} (ho : 0 < o) (hom : 1 < o * m) (hm : 0 < m) (hn : 0 < n) :
    0 < min ((o * m - 1) / (m + 1)) ((1 + o) / (n + 1)) := by
  apply lt_min
  · apply div_pos <;> linarith
  · apply div_pos <;> linarith

end Minimality.AstraA4
