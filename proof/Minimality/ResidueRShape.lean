module

public import Minimality.TailResidueU47Lex
public import Minimality.ResidueRWindow

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.ResidueRShape

open scoped Matrix RealInnerProductSpace
open Minimality Minimality.TailK2Wire Minimality.TailK2Close Minimality.TailSplit Minimality.MidAssembly Minimality.ResidueRWindow
  Minimality.T24 Minimality.T24.Cell Minimality.T24.SAT Minimality.T24.ResidueRows Minimality.H21

/-! ### Pure real-algebra cores.  x3 = (p,q,r), x4 = (a,b,c), x5 = (d,e,f). -/
section Core
variable {p q r a b c d e f s t o4 o5 : ℝ}

/-- L695a core: `bU = (a+c-1)(e-1) - b(d+f) > 0` from `gdet < 0`, `C1 <= 0`. -/
theorem bU_pos_core (qa : p - 1 = s * (a - 1) + t * (d - 1)) (qb : q = s * b + t * e)
    (qc : r = s * c + t * f) (e4 : a + c - o4 * b = 1) (e5 : d + e - o5 * f = 1)
    (hb : 0 < b) (hf : 0 < f) (hs : 0 < s) (ht : 0 < t) (ho4 : 0 < o4) (ho5 : 0 < o5)
    (hg : b * (p + r) - (q - 1) * (a - 1 + c) < 0)
    (hC : (q - 1) * (d + f) - (p + r) * (e - 1) ≤ 0) :
    0 < (a + c - 1) * (e - 1) - b * (d + f) := by
  have hp : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp qb qc
  have hE : 0 < d + e + f - 1 := by nlinarith [mul_pos ho5 hf]
  have hA : 0 < a + c - 1 := by nlinarith [mul_pos ho4 hb]
  have key : (t * (d + e + f - 1) + s * ((a + c - 1) + b)) * ((a + c - 1) * (e - 1) - b * (d + f))
      = (d + e + f - 1) * (-(b * ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f))
          - (a + c - 1) * ((s * b + t * e) - 1)))
        + ((a + c - 1) + b) * (-(((s * b + t * e) - 1) * (d + f)
          - ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f)) * (e - 1))) := by ring
  have hpos : 0 < t * (d + e + f - 1) + s * ((a + c - 1) + b) := by positivity
  have hR : 0 < (d + e + f - 1) * (-(b * ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f))
          - (a + c - 1) * ((s * b + t * e) - 1)))
        + ((a + c - 1) + b) * (-(((s * b + t * e) - 1) * (d + f)
          - ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f)) * (e - 1))) := by
    have h1 : 0 < d + e + f - 1 := hE
    have h2 : 0 < -(b * ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f))
          - (a + c - 1) * ((s * b + t * e) - 1)) := by linarith
    have h3 : 0 ≤ -(((s * b + t * e) - 1) * (d + f)
          - ((1 + s * (a - 1) + t * (d - 1)) + (s * c + t * f)) * (e - 1)) := by linarith
    have h4 : 0 < (a + c - 1) + b := by linarith
    nlinarith [mul_pos h1 h2, mul_nonneg h4.le h3]
  rw [← key] at hR
  exact (mul_pos_iff_of_pos_left hpos).1 hR

/-- L695b core: `h5 = (b+c-1)d - a(e+f-1) < 0`. -/
theorem h5_neg_core (e5 : d + e - o5 * f = 1) (hbU : 0 < (a + c - 1) * (e - 1) - b * (d + f))
    (hc1 : c ≤ 1) (ha : 0 < a) (hb : 0 < b) (hf : 0 < f) (ho5 : 0 < o5) :
    (b + c - 1) * d - a * (e + f - 1) < 0 := by
  have h1 : 0 < d + e - 1 := by nlinarith [mul_pos ho5 hf]
  nlinarith [mul_nonneg (sub_nonneg.2 hc1) h1.le, mul_pos hf (add_pos ha hb)]

/-- L695c core: `H5 = b d - a e < 0` (`D = a(1-r) - p(1-c) > 0`, `s + t > 1`, `a + c > 1`). -/
theorem H5_neg_core (qa : p - 1 = s * (a - 1) + t * (d - 1)) (qc : r = s * c + t * f)
    (hh5 : (b + c - 1) * d - a * (e + f - 1) < 0) (hD : 0 < a * (1 - r) - p * (1 - c))
    (hst : 1 < s + t) (hA : 0 < a + c - 1) (ht : 0 < t) :
    b * d - a * e < 0 := by
  have hp : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp qc
  have hX : t * (a * (1 - f) - d * (1 - c)) > 0 := by
    have : t * (a * (1 - f) - d * (1 - c))
        = (a * (1 - (s * c + t * f)) - (1 + s * (a - 1) + t * (d - 1)) * (1 - c))
          + (s + t - 1) * (a + c - 1) := by ring
    rw [this]; nlinarith [mul_pos (sub_pos.2 hst) hA]
  have hX' : 0 < a * (1 - f) - d * (1 - c) := (mul_pos_iff_of_pos_left ht).1 hX
  nlinarith

/-- L695d core: `H3 = b p - a q < 0` from `p < a`, `b <= q`. -/
theorem H3_neg_core (hpa : p < a) (hbq : b ≤ q) (ha : 0 < a) (hb : 0 < b) :
    b * p - a * q < 0 := by
  nlinarith [mul_pos hb (sub_pos.2 hpa), mul_nonneg ha.le (sub_nonneg.2 hbq)]

end Core

/-! ### Wrappers on the residue-R hypotheses (frame coordinates) -/
section Frame
variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

theorem bU_pos (B : Basis x) (h : YCham x s t o3 o4 o5) (hT : Tail x) (hK : ¬ CellK2 x)
    (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2) :
    0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 1 - 1) - Yf x 4 1 * (Yf x 5 0 + Yf x 5 2) := by
  have hC := (notCellK2_iff B hpa hcr h.pc4 h.pa3).1 hK
  have hg : gdet x < 0 := hT
  rw [gdet_unfold B] at hg
  rw [c1cell_unfold B] at hC
  exact bU_pos_core h.qa h.qb h.qc h.e4 h.e5 h.pb4 h.pc5 h.ps h.pt h.po4 h.po5 hg hC

theorem h5_neg (B : Basis x) (h : YCham x s t o3 o4 o5) (hT : Tail x) (hK : ¬ CellK2 x)
    (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2) (hr1 : Yf x 3 2 < 1) :
    (Yf x 4 1 + Yf x 4 2 - 1) * Yf x 5 0
      - Yf x 4 0 * (Yf x 5 1 + Yf x 5 2 - 1) < 0 :=
  h5_neg_core h.e5 (bU_pos B h hT hK hpa hcr) (by linarith) h.pa4 h.pb4 h.pc5 h.po5

theorem H5_neg (B : Basis x) (h : YCham x s t o3 o4 o5) (hT : Tail x) (hK : ¬ CellK2 x)
    (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2) (hr1 : Yf x 3 2 < 1)
    (hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hst : 1 < s + t) :
    Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 < 0 :=
  H5_neg_core h.qa h.qc (h5_neg B h hT hK hpa hcr hr1) hD hst
    (by nlinarith [mul_pos h.po4 h.pb4, h.e4]) h.pt

/-- same, with `D > 0` read off class C. -/
theorem H5_neg_of_classC {F : S0xFac 9 s0x_S24 x} (B : Basis x) (H : Facts (Yf x) s t)
    (h : YCham x s t o3 o4 o5) (hT : Tail x) (hK : ¬ CellK2 x) (hCl : ClassC x F)
    (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2) (hst : 1 < s + t) :
    Yf x 4 1 * Yf x 5 0 - Yf x 4 0 * Yf x 5 1 < 0 := by
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hCl.hD; rwa [Dcls_eq H] at this
  exact H5_neg B h hT hK hpa hcr (r_lt_one_of_classC hCl) hD hst

theorem H3_neg (h : YCham x s t o3 o4 o5) (hpa : Yf x 3 0 < Yf x 4 0)
    (hbq : Yf x 4 1 ≤ Yf x 3 1) :
    Yf x 4 1 * Yf x 3 0 - Yf x 4 0 * Yf x 3 1 < 0 :=
  H3_neg_core hpa hbq h.pa4 h.pb4

end Frame

end Minimality.ResidueRShape
