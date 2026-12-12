module

public import Minimality.TailK2Wire
public import Minimality.Type24Chamber

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.ResidueRWindow

open scoped Matrix
open Minimality Minimality.TailK2Wire Minimality.TailK2Close Minimality.TailSplit Minimality.MidAssembly
  Minimality.T24 Minimality.T24.Cell

/-! ### Scalar layer (frame coordinates x3 = (p,q,r), x4 = (a,b,c), x5 = (d,e,f)) -/

section Scalar
variable {p q r a b c d e f s t o4 : ℝ}

theorem k0034_eq_s (qb : q = s * b + t * e) :
    e + q * t - 2 * e * t = e * (1 - t) ^ 2 + s * t * b := by
  linear_combination t * qb

theorem gdet_eq_s (qa : p - 1 = s * (a - 1) + t * (d - 1)) (qb : q = s * b + t * e)
    (qc : r = s * c + t * f) (e4 : a + c - o4 * b = 1) :
    b * (p + r) - (q - 1) * (a - 1 + c)
      = -b * (t * (o4 * e + 1 - d - f) - 1 - o4) := by
  linear_combination (b * s - (q - 1)) * e4 + b * qa + b * qc - o4 * b * qb

theorem c1_eq_s (qa : p - 1 = s * (a - 1) + t * (d - 1)) (qb : q = s * b + t * e)
    (qc : r = s * c + t * f) (e4 : a + c - o4 * b = 1) :
    (q - 1) * (d + f) - (p + r) * (e - 1)
      = (t - 1) * (d + e + f - 1) - s * b * (o4 * (e - 1) - d - f) := by
  linear_combination (d + f) * qb - (e - 1) * qa - (e - 1) * qc - (e - 1) * s * e4

end Scalar

/-! ### Frame layer -/

section Frame
variable {x : Fin 7 → ℝ³} {s t o3 o4 o5 : ℝ}

/-- `ChamR` read off the frame `Yf x`. -/
abbrev YCham (x : Fin 7 → ℝ³) (s t o3 o4 o5 : ℝ) : Prop :=
  ChamR (Yf x 3 0) (Yf x 3 1) (Yf x 3 2) (Yf x 4 0) (Yf x 4 1) (Yf x 4 2)
    (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) s t o3 o4 o5

/-- frame points `Y0 = e0, Y1 = 0, Y2 = e1, Y6 = e2` (`ResidueRows.Facts` gives these) -/
structure Basis (x : Fin 7 → ℝ³) : Prop where
  h0 : Yf x 0 = ![1, 0, 0]
  h1 : Yf x 1 = ![0, 0, 0]
  h2 : Yf x 2 = ![0, 1, 0]
  h6 : Yf x 6 = ![0, 0, 1]

theorem gdet_unfold (B : Basis x) :
    gdet x = Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 3 1 - 1) * (Yf x 4 0 - 1 + Yf x 4 2) := by
  unfold gdet
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Yf, B.h0, B.h2, B.h6] at *
  simp
  ring

theorem acell_unfold (B : Basis x) : Acell x = Yf x 4 0 * Yf x 3 2 - Yf x 3 0 * Yf x 4 2 := by
  unfold Acell
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Yf, B.h1, B.h2] at *
  simp
  ring

theorem c1cell_unfold (B : Basis x) :
    C1cell x = (Yf x 3 1 - 1) * (Yf x 5 0 + Yf x 5 2)
      - (Yf x 3 0 + Yf x 3 2) * (Yf x 5 1 - 1) := by
  unfold C1cell
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Yf, B.h0, B.h2, B.h6] at *
  simp
  ring

/-- `K0034` identity (uses only `qb`). -/
theorem k0034_eq (h : YCham x s t o3 o4 o5) :
    Yf x 5 1 + Yf x 3 1 * t - 2 * Yf x 5 1 * t
      = Yf x 5 1 * (1 - t) ^ 2 + s * t * Yf x 4 1 := k0034_eq_s h.qb

theorem gdet_eq_o4 (B : Basis x) (h : YCham x s t o3 o4 o5) :
    gdet x = -Yf x 4 1 * (t * (o4 * Yf x 5 1 + 1 - Yf x 5 0 - Yf x 5 2) - 1 - o4) := by
  rw [gdet_unfold B]; exact gdet_eq_s h.qa h.qb h.qc h.e4

theorem c1cell_eq (B : Basis x) (h : YCham x s t o3 o4 o5) :
    C1cell x = (t - 1) * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)
      - s * Yf x 4 1 * (o4 * (Yf x 5 1 - 1) - Yf x 5 0 - Yf x 5 2) := by
  rw [c1cell_unfold B]; exact c1_eq_s h.qa h.qb h.qc h.e4

theorem c1cell_sub_gdet (B : Basis x) (h : YCham x s t o3 o4 o5) :
    C1cell x - s * gdet x = (t - 1) * ((Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)
      + s * Yf x 4 1 * (o4 * Yf x 5 1 + 1 - Yf x 5 0 - Yf x 5 2)) := by
  rw [c1cell_eq B h, gdet_eq_o4 B h]; ring

/-- `Acell > 0` from `p < a`, `c <= r`, `0 < c`, `0 < p` (no chamber needed). -/
theorem acell_pos (B : Basis x) (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2)
    (hc : 0 < Yf x 4 2) (hp : 0 < Yf x 3 0) : 0 < Acell x := by
  rw [acell_unfold B]
  nlinarith [mul_pos hp (lt_of_lt_of_le hc hcr), mul_le_mul_of_nonneg_left hcr hp.le,
    mul_pos (sub_pos.2 hpa) (lt_of_lt_of_le hc hcr)]

theorem notCellK2_iff (B : Basis x) (hpa : Yf x 3 0 < Yf x 4 0) (hcr : Yf x 4 2 ≤ Yf x 3 2)
    (hc : 0 < Yf x 4 2) (hp : 0 < Yf x 3 0) : ¬ CellK2 x ↔ C1cell x ≤ 0 := by
  have hA := acell_pos B hpa hcr hc hp
  constructor
  · intro h; by_contra h'; exact h ⟨hA, not_le.1 h'⟩
  · intro h hk; exact absurd hk.hC1 (not_lt.2 h)

/-- At `t = 1` on the tail, cell K2 fails (no `Acell` hypothesis needed). -/
theorem notCellK2_of_t1 (B : Basis x) (h : YCham x s t o3 o4 o5) (hT : Tail x) (ht : t = 1)
    (hs : 0 < s) : ¬ CellK2 x := by
  intro hk
  have h1 := c1cell_sub_gdet B h
  have hg : gdet x < 0 := hT
  subst ht
  have := hk.hC1
  nlinarith [mul_pos hs (neg_pos.2 hg)]

/-- On the tail with `C1cell <= 0`: the window. -/
theorem t_window (B : Basis x) (h : YCham x s t o3 o4 o5) (hT : Tail x) (hC : C1cell x ≤ 0) :
    1 + o4 < t * (o4 * Yf x 5 1 + 1 - Yf x 5 0 - Yf x 5 2) ∧
    (t - 1) * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1)
      ≤ s * Yf x 4 1 * (o4 * (Yf x 5 1 - 1) - Yf x 5 0 - Yf x 5 2) := by
  constructor
  · have hg : gdet x < 0 := hT
    rw [gdet_eq_o4 B h] at hg
    have hb := h.pb4
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hb.le (sub_nonneg.2 hn)]
  · have := c1cell_eq B h
    linarith

end Frame

end Minimality.ResidueRWindow
