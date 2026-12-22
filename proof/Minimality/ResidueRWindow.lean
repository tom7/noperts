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

end Frame

end Minimality.ResidueRWindow
