module

public import Minimality.HeadRowsB
public import Minimality.K02General
public import Minimality.TailRowsB

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.TailLeafA241

open scoped Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows

/-! ## Real-variable layer (p q r = x3, a b c = x4, d e f = x5) -/

/-- `F1 = d r - f p`. -/
def F1r (p _q r _a _b _c d _e f : ℝ) : ℝ := d * r - f * p
/-- `F0 = (e-1) r - f (q-1) + F1`. -/
def F0r (p q r a b c d e f : ℝ) : ℝ := (e - 1) * r - f * (q - 1) + F1r p q r a b c d e f
/-- `F6 = d (q+r-1) - p (e+f-1)`. -/
def F6r (p q r d e f : ℝ) : ℝ := d * (q + r - 1) - p * (e + f - 1)
/-- `rho3 = n_E x n_G`. -/
def r3x (p q r a b c d e f : ℝ) : ℝ :=
  (a + b + c - 1) * F1r p q r a b c d e f - (a + c - 1) * F6r p q r d e f
def r3y (p q r a b c d e f : ℝ) : ℝ := b * (F0r p q r a b c d e f - F6r p q r d e f)
def r3z (p q r a b c d e f : ℝ) : ℝ :=
  (a + c - 1) * F0r p q r a b c d e f - (a + b + c - 1) * F1r p q r a b c d e f

/-- Multipliers of A241 (u = a-p, v = q-b, w = r-c, K1 = w(e-1)+f v, W = q+r-1). -/
def mu1 (p q r a b c d e f : ℝ) : ℝ :=
  p * r3y p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
  + (q + r - 1) * r3x p q r a b c d e f * (r - c) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
  - (q + r - 1) * r3y p q r a b c d e f * (a - p) * F1r p q r a b c d e f
def mu2 (p q r a b c d e f : ℝ) : ℝ :=
  f * (q - b) * (r3x p q r a b c d e f * (q - b) * (F0r p q r a b c d e f - F1r p q r a b c d e f)
    + r3y p q r a b c d e f * (a - p) * (F6r p q r d e f - F1r p q r a b c d e f))
def mu3 (p q r a b c d e f : ℝ) : ℝ :=
  f * (p * (q - b) ^ 2 * (F0r p q r a b c d e f - F1r p q r a b c d e f)
    - (q + r - 1) * (a - p) * ((r - c) * (F6r p q r d e f - F1r p q r a b c d e f)
      + (q - b) * F1r p q r a b c d e f))
def mu4 (p q r a b c d e f : ℝ) : ℝ :=
  (q + r - 1) * r3x p q r a b c d e f * ((r - c) * (e - 1) + f * (q - b))
  + p * r3y p q r a b c d e f * (q - b) * (e - 1)
  - (q + r - 1) * r3y p q r a b c d e f * d * (a - p)

/-- Row vectors `sigma_k`, `rho_k` (rows E2s, C0234A, C0526, C0234T) and multipliers. -/
def sgm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![d, e - 1, f], ![1, -1, 0], ![-1, 0, 1], ![p - a, q - b, r - c]]
def rhm (p q r a b c d e f : ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![a - p, b - q, c - r], ![p, q + r - 1, 0],
    ![r3x p q r a b c d e f, r3y p q r a b c d e f, r3z p q r a b c d e f],
    ![F1r p q r a b c d e f, F0r p q r a b c d e f - F1r p q r a b c d e f, 0]]
def mus (p q r a b c d e f : ℝ) : Fin 4 → ℝ :=
  ![mu1 p q r a b c d e f, mu2 p q r a b c d e f, mu3 p q r a b c d e f, mu4 p q r a b c d e f]

def No (p q r a b c d e f : ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, mus p q r a b c d e f k * (sgm p q r a b c d e f k i * rhm p q r a b c d e f k j
    + sgm p q r a b c d e f k j * rhm p q r a b c d e f k i)

/-- A row `(G sigma) . rho` for symmetric `G`, as a linear form in the Gram entries. -/
def row (s0 s1 s2 r0 r1 r2 g00 g11 g22 g01 g02 g12 : ℝ) : ℝ :=
  s0 * r0 * g00 + s1 * r1 * g11 + s2 * r2 * g22 + (s0 * r1 + s1 * r0) * g01
    + (s0 * r2 + s2 * r0) * g02 + (s1 * r2 + s2 * r1) * g12

/-! ## Y layer -/

section Ylayer
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

end Ylayer

/-! ## Satisfiability: the exact shape `s205B205_001401` (closers.shapes) -/

noncomputable def Y0 : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 0, 0], ![0, 1, 0],
    ![24605436879/62500000000, 91930257929/15625000000, 655638651753/250000000000],
    ![937697/1000000, 600429/500000, 472653/500000],
    ![24119/50000, 46591/12500, 154101/200000], ![0, 0, 1]]

/-! ## Corollary: mu1, mu2, mu4 follow from mu3 -/

section drop
variable (p q r a b c d e f : ℝ)

end drop

end Minimality.TailLeafA241
