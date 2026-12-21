module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

/-!
# A114b: Gram-dictionary identities for Astra A114 sec. 1 and sec. 3 (claim 4, `V = 0`, `e <= q`)

Pure real algebra, no geometry.  Gram of `(A, B, C)`: `<A,A> = g`, `<A,B> = -i`, `<A,C> = -j`, `<B,B> = X`,
`<B,C> = -k`, `<C,C> = Y`;  `W = (p, m, h)` in the basis `A, B, C`; `E = C - B`, `I = A - B`.
Hypotheses: `hE : |E|^2 = 1`, `hWE : W.E = 0`, `hWI : W.I = 0`.
`theta = I.E`, `sigma = 1 - theta`, `R0 = |I|^2 - theta`, `Z = p + m + h`, `D = h sigma - p R0`.
-/

namespace Minimality.A114b

section Dict
variable {g i j X Y k p m h : ℝ}

/-- (3), first line -/
theorem dict_Xk (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0) :
    (p + m + h) * (X + k) = p * (i - j + k + X) + h := by
  linear_combination (-1) * hWE + h * hE

theorem dict_ji (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0) :
    (p + m + h) * (j - i) = h * (1 - (i - j + k + X)) - m * (i - j + k + X) := by
  linear_combination (-1) * hWE + h * hE

theorem dict_ki (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (p + m + h) * (k - i) = h * (1 - (i - j + k + X)) - p * (g + i + j - k) := by
  linear_combination hWI - hWE + h * hE

theorem dict_Yj (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (p + m + h) * (Y + j) = (p + m + h) * (1 - (i - j + k + X))
      - (h * (1 - (i - j + k + X)) - p * (g + i + j - k)) := by
  linear_combination (p + m + h) * hE - hWI + hWE - h * hE

theorem dict_Xi (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (p + m + h) * (X + i) = p * (g + 2 * i + X) + h * (i - j + k + X) := by
  linear_combination (-1) * hWI

theorem dict_gj (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (p + m + h) * (g + j) = (m + h) * (g + i + j - k) + h * (1 - (i - j + k + X)) := by
  linear_combination hWI - hWE + h * hE

end Dict

/-! depths of `T5 = x3 - B = (p, m - l, h + l)` (`l = lambda`), A114 sec. 3a table -/
section T5
variable {g i j X Y k p m h l : ℝ}

theorem t5_z0 (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (p + m + h) * (p * g - (m - l) * i - (h + l) * j)
      = (p * (p * g - m * i - h * j) + m * (-p * i + m * X - h * k) + h * (-p * j - m * k + h * Y))
        + l * (m * (i - j + k + X) - h * (1 - (i - j + k + X))) := by
  have e := dict_ji hE hWE
  linear_combination (m + h) * hWI - h * hWE - l * e

theorem t5_z6z0 (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (-p * j - (m - l) * k + (h + l) * Y) - (p * g - (m - l) * i - (h + l) * j)
      = l * (1 - (i - j + k + X)) := by
  linear_combination hWE - hWI + l * hE

theorem t5_z2z0 (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    (-p * i + (m - l) * X - (h + l) * k) - (p * g - (m - l) * i - (h + l) * j)
      = -(l * (i - j + k + X)) := by
  linear_combination (-1) * hWI

/-- `z3 - z2 = |T5|^2 = Q + l^2` -/
theorem t5_z3z2 (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0) :
    (p * (p * g - (m - l) * i - (h + l) * j) + (m + 1 - l) * (-p * i + (m - l) * X - (h + l) * k)
      + (h + l) * (-p * j - (m - l) * k + (h + l) * Y)) - (-p * i + (m - l) * X - (h + l) * k)
      = (p * (p * g - m * i - h * j) + m * (-p * i + m * X - h * k) + h * (-p * j - m * k + h * Y)) + l ^ 2 := by
  linear_combination 2 * l * hWE + l ^ 2 * hE

end T5

end Minimality.A114b
