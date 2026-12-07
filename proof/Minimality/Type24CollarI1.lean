/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Collar i = 1 is empty (OB1-LEVEL-WALLS sec. 16)

One polynomial identity (`collar_i1_identity`, every symmetric `G`) with manifestly nonnegative multipliers in
the five slacks `P R T B C` shows that the rows FA, FD, L1_1-, L2_1, L2_3 and `|x3 - x2|^2 > 0` cannot hold
together on the collar (`collar_i1_empty`).  `fa_factor`, `fd_factor` relate the pivot rows FA, FD
(`rho^T G sigma`; `pairG G (pivC rho sigma) = - rho^T G sigma`) to the bilinear forms RA, RD by the factors
`-(s/t) D mu0` and `D mr`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
namespace Minimality.T24.CollarI1

/-- Bilinear form `<u, v>_G = sum_{a,b} u_a G_ab v_b`. -/
noncomputable def ipG (G : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ℝ := ∑ a, ∑ b, u a * G a b * v b

/-- Multipliers of the collar i = 1 identity (slacks `P R T B C`, `mq = 1 + R - T`). -/
noncomputable def mA (P R T _B C : ℝ) : ℝ := 1 + C * (P + (1 + R - T))
noncomputable def mD (P _R T B _C : ℝ) : ℝ := B * (P + T) + T
noncomputable def m23 (P R T B C : ℝ) : ℝ := B * (1 + R) * mA P R T B C
noncomputable def m2 (P R T B C : ℝ) : ℝ := P * (B * C * (P + T) + C * (P + R + 1) + 1)
noncomputable def m3 (P R T B C : ℝ) : ℝ := mD P R T B C * (1 + C * (1 + R - T))
noncomputable def m1 (P R T B C : ℝ) : ℝ :=
  B*C*P*(P+2*R+2+(1+R-T)) + B*C*R^2 + 2*B*C*R + B*C + 2*B*P + B*R + B*T + B + C*P*R + C*P + C*R^2
    + 2*C*R + C + R + T + 1
noncomputable def m21 (P R T B C : ℝ) : ℝ :=
  B*C*(P*(R+1+(1+R-T)) + (R+1-T/2)^2 + 3*T^2/4) + B*(P+R+1) + C*T*(R+1) + T

/-- The identity of OB1-LEVEL-WALLS sec. 16, for every symmetric `G`:
`p = x3-x2, q = x4-x2, r = x6-x2`, `w = x0 - x2 = -P p + (1+R-T) q - R r`, `B = b3-1`, `C = c4-1`. -/
theorem collar_i1_identity (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (p q r w : Fin 3 → ℝ) (P R T B C : ℝ)
    (hw : w = (-P) • p + (1 + R - T) • q + (-R) • r) :
    mA P R T B C * ipG G (p + B • r) (w - r)
      + mD P R T B C * ipG G (C • w + q - (1 + C) • r) (p - q)
      + m1 P R T B C * ipG G (q - r) (-p)
      + m21 P R T B C * ipG G (-q) (r - p)
      + m23 P R T B C * ipG G r (r - p)
      + m2 P R T B C * ipG G p p + m3 P R T B C * ipG G q q = 0 := by
  subst hw
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [ipG, Fin.sum_univ_three]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  rw [h10, h20, h21]
  simp only [mA, mD, m1, m21, m23, m2, m3]
  ring

theorem ipG_neg_right (G : Fin 3 → Fin 3 → ℝ) (u v : Fin 3 → ℝ) : ipG G u (-v) = - ipG G u v := by
  simp only [ipG, Fin.sum_univ_three, Pi.neg_apply]; ring

/-- No class-i=1 point on the collar: the five rows and `|p|^2 > 0` are contradictory.
`hL11` is `L1_1 <= 0` (`<x4-x6, x3-x2> <= 0`), i.e. the row `R1 = <x4-x6, x2-x3> >= 0`. -/
theorem collar_i1_core (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (p q r w : Fin 3 → ℝ) (P R T B C : ℝ)
    (hw : w = (-P) • p + (1 + R - T) • q + (-R) • r)
    (hpp : 0 < ipG G p p) (hqq : 0 ≤ ipG G q q)
    (hFA : 0 ≤ ipG G (p + B • r) (w - r))
    (hFD : 0 ≤ ipG G (C • w + q - (1 + C) • r) (p - q))
    (hL11 : ipG G (q - r) p ≤ 0) (hL21 : 0 ≤ ipG G (-q) (r - p)) (hL23 : 0 ≤ ipG G r (r - p))
    (hP : 0 < P) (hq : 0 < 1 + R - T) (hR : 0 ≤ R) (hT : 0 ≤ T) (hB : 0 ≤ B) (hC : 0 ≤ C) : False := by
  have hid := collar_i1_identity G hs p q r w P R T B C hw
  rw [ipG_neg_right] at hid
  have h1 : 0 ≤ - ipG G (q - r) p := by linarith
  have hA : 0 < mA P R T B C := by unfold mA; positivity
  have hD : 0 ≤ mD P R T B C := by unfold mD; positivity
  have h23 : 0 ≤ m23 P R T B C := by unfold m23 mA; positivity
  have h2 : 0 < m2 P R T B C := by unfold m2; positivity
  have h3 : 0 ≤ m3 P R T B C := by unfold m3 mD; positivity
  have h1' : 0 ≤ m1 P R T B C := by unfold m1; positivity
  have h21 : 0 ≤ m21 P R T B C := by unfold m21; positivity
  have := mul_nonneg hA.le hFA
  have := mul_nonneg hD hFD
  have := mul_nonneg h1' h1
  have := mul_nonneg h21 hL21
  have := mul_nonneg h23 hL23
  have := mul_pos h2 hpp
  have := mul_nonneg h3 hqq
  nlinarith


/-! ### Frame coordinates (x1 = 0, x0 = e1, x2 = e2, x6 = e3) -/

/-- `G`-pairing of the pivot triple: `pairG`-style value `rho^T G sigma`. -/
noncomputable def crossV (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- frame points of the collar shape; `x5` from `t x5 = t x0 + (x3 - x0) - s (x4 - x0)`. -/
noncomputable def collarPt (a3 b3 c3 a4 b4 c4 s t : ℝ) : Fin 7 → Fin 3 → ℝ := fun i =>
  match i with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![a3, b3, c3]
  | 4 => ![a4, b4, c4]
  | 5 => fun k => (![1, 0, 0] : Fin 3 → ℝ) k + (((![a3, b3, c3] : Fin 3 → ℝ) k - (![1, 0, 0] : Fin 3 → ℝ) k)
      - s * ((![a4, b4, c4] : Fin 3 → ℝ) k - (![1, 0, 0] : Fin 3 → ℝ) k)) / t
  | 6 => ![0, 0, 1]

noncomputable def nV (Y : Fin 7 → Fin 3 → ℝ) (a b v : Fin 7) : Fin 3 → ℝ :=
  crossV (Y b - Y a) (Y v - Y a)

/-- FA triple `cy0536:R(36.2x60.1)+:-(+N360xN605)` (rows.py). -/
noncomputable def rhoFA (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 3 6 2) (nV Y 6 0 1)
noncomputable def sigFA (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := -(crossV (nV Y 3 6 0) (nV Y 6 0 5))
/-- FD triple `cy0234:R(02.1x40.6)-:-(+N234xN340)`. -/
noncomputable def rhoFD (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := -(crossV (nV Y 0 2 1) (nV Y 4 0 6))
noncomputable def sigFD (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := -(crossV (nV Y 2 3 4) (nV Y 3 4 0))

/-- `RA = <p + B r, x0 - x6>_G`. -/
noncomputable def RA (G : Fin 3 → Fin 3 → ℝ) (a3 b3 c3 : ℝ) : ℝ :=
  ipG G (![a3, b3 - 1, c3] + (b3 - 1) • ![0, -1, 1]) (![1, 0, -1])
/-- `RD = <C (x0-x2) + q - (1+C) r, x3 - x4>_G`. -/
noncomputable def RD (G : Fin 3 → Fin 3 → ℝ) (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ :=
  ipG G ((c4 - 1) • ![1, -1, 0] + ![a4, b4 - 1, c4] - c4 • ![0, -1, 1])
    (![a3 - a4, b3 - b4, c3 - c4])

theorem fa_factor (G : Fin 3 → Fin 3 → ℝ)
    (a3 b3 c3 a4 b4 c4 s t : ℝ) (ht : t ≠ 0) :
    ipG G (rhoFA (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFA (collarPt a3 b3 c3 a4 b4 c4 s t))
      = -(s / t) * (a3*b4 - a4*b3 - b3*c4 + b3 + b4*c3 - b4) * RA G a3 b3 c3 := by
  simp only [ipG, rhoFA, sigFA, nV, crossV, collarPt, RA]
  simp [Fin.sum_univ_three]
  field_simp
  ring

theorem fd_factor (G : Fin 3 → Fin 3 → ℝ)
    (a3 b3 c3 a4 b4 c4 s t : ℝ) :
    ipG G (rhoFD (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFD (collarPt a3 b3 c3 a4 b4 c4 s t))
      = (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) * RD G a3 b3 c3 a4 b4 c4 := by
  simp only [ipG, rhoFD, sigFD, nV, crossV, collarPt, RD]
  simp [Fin.sum_univ_three]
  ring


/-- `D = det (x3-x2, x4-x2, x6-x2)` in frame coordinates. -/
noncomputable def Dfr (a3 b3 c3 a4 b4 c4 : ℝ) : ℝ := a3*b4 + a3*c4 - a3 - a4*b3 - a4*c3 + a4

/-- **Collar i = 1 is empty.**  Frame coordinates `x1 = 0, x0 = e1, x2 = e2, x6 = e3`,
`x3 = (a3,b3,c3)`, `x4 = (a4,b4,c4)`, `x5 = x0 + ((x3-x0) - s (x4-x0))/t`.  `G` symmetric, `|x3-x2|^2 > 0`,
`|x4-x2|^2 >= 0`.  Rows: FA, FD >= 0, L1_1 <= 0 (`<x4-x6, x3-x2> <= 0`), L2_1, L2_3 >= 0.
Shape facts (numerators of the barycentric coordinates of x0 in x2 x3 x4 x6, `D < 0`, `g1 >= 0`). -/
theorem collar_i1_empty (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
    (a3 b3 c3 a4 b4 c4 s t : ℝ) (hs0 : 0 < s) (ht : 0 < t)
    (hpp : 0 < ipG G ![a3, b3 - 1, c3] ![a3, b3 - 1, c3])
    (hqq : 0 ≤ ipG G ![a4, b4 - 1, c4] ![a4, b4 - 1, c4])
    (hFA : 0 ≤ ipG G (rhoFA (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFA (collarPt a3 b3 c3 a4 b4 c4 s t)))
    (hFD : 0 ≤ ipG G (rhoFD (collarPt a3 b3 c3 a4 b4 c4 s t)) (sigFD (collarPt a3 b3 c3 a4 b4 c4 s t)))
    (hL11 : ipG G (![a4, b4 - 1, c4] - ![0, -1, 1]) ![a3, b3 - 1, c3] ≤ 0)
    (hL21 : 0 ≤ ipG G (-![a4, b4 - 1, c4]) (![0, -1, 1] - ![a3, b3 - 1, c3]))
    (hL23 : 0 ≤ ipG G ![0, -1, 1] (![0, -1, 1] - ![a3, b3 - 1, c3]))
    (hD : Dfr a3 b3 c3 a4 b4 c4 < 0)
    (hNp : 0 < a4 + b4 + c4 - 1) (hNq : 0 < a3 + b3 + c3 - 1)
    (hNr : 0 < a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4)
    (hg1 : 0 ≤ (b3 - 1) * (a4 + c4 - 1) - b4 * (a3 + c3))
    (hB : 1 ≤ b3) (hC : 1 ≤ c4) : False := by
  set D := Dfr a3 b3 c3 a4 b4 c4 with hDdef
  have hD' : 0 < -D := by linarith
  have hDne : D ≠ 0 := hD.ne
  set P := (a4 + b4 + c4 - 1) / (-D) with hPd
  set R := (a3*c4 - a4*c3 + b3*c4 - b4*c3 + c3 - c4) / (-D) with hRd
  set mq := (a3 + b3 + c3 - 1) / (-D) with hmq
  set T := 1 + R - mq with hTd
  have hP : 0 < P := div_pos hNp hD'
  have hR : 0 ≤ R := (div_pos hNr hD').le
  have hq : 0 < 1 + R - T := by rw [hTd]; have := div_pos hNq hD'; linarith
  have hT : 0 ≤ T := by
    have : T = ((b3 - 1) * (a4 + c4 - 1) - b4 * (a3 + c3)) / (-D) := by
      rw [hTd, hRd, hmq]; field_simp; rw [hDdef, Dfr]; ring
    rw [this]; exact div_nonneg hg1 hD'.le
  have hw : (![1, -1, 0] : Fin 3 → ℝ) = (-P) • ![a3, b3 - 1, c3] + (1 + R - T) • ![a4, b4 - 1, c4]
      + (-R) • ![0, -1, 1] := by
    have h1 : 1 + R - T = mq := by rw [hTd]; ring
    rw [h1, hPd, hRd, hmq]
    have hD2 : -D ≠ 0 := hD'.ne'
    ext k; fin_cases k <;> simp <;> field_simp <;> rw [hDdef, Dfr] <;> ring
  -- RA, RD nonneg from the factors
  have hRA : 0 ≤ RA G a3 b3 c3 := by
    rw [fa_factor G a3 b3 c3 a4 b4 c4 s t ht.ne'] at hFA
    have hnum : a3*b4 - a4*b3 - b3*c4 + b3 + b4*c3 - b4 < 0 := by
      have : a3*b4 - a4*b3 - b3*c4 + b3 + b4*c3 - b4
          = -(a4 + b4 + c4 - 1) - ((b3 - 1) * (a4 + c4 - 1) - b4 * (a3 + c3)) := by ring
      linarith
    have hf : 0 < -(s / t) * (a3*b4 - a4*b3 - b3*c4 + b3 + b4*c3 - b4) := by
      have := div_pos hs0 ht
      nlinarith
    exact nonneg_of_mul_nonneg_right hFA hf
  have hRD : 0 ≤ RD G a3 b3 c3 a4 b4 c4 := by
    rw [fd_factor G a3 b3 c3 a4 b4 c4 s t] at hFD
    exact nonneg_of_mul_nonneg_right hFD hNr
  refine collar_i1_core G hs ![a3, b3 - 1, c3] ![a4, b4 - 1, c4] ![0, -1, 1] ![1, -1, 0] P R T (b3 - 1) (c4 - 1)
    hw hpp hqq ?_ ?_ hL11 hL21 hL23 hP hq hR hT (by linarith) (by linarith)
  · unfold RA at hRA
    convert hRA using 2; ext k; fin_cases k <;> simp
  · unfold RD at hRD
    convert hRD using 2 <;> (ext k; fin_cases k <;> simp)

end Minimality.T24.CollarI1
