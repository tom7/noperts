module

public import Minimality.Type29.NeedleMotion
public import Minimality.Type29.G10ChainB

@[expose] public section

set_option autoImplicit false

/-! # `h` is bounded below in the region `k < 1`, `10 ≤ g` of type 29 -/

namespace G10.Motion
open G10.Par
variable {P : Par}

/-- The row `0 ≤ (O - A)·P`, in terms of the components orthogonal to `Y`. -/
theorem row_OA (H : Hyp P) : (P.k - P.q) * P.Mp + (P.k - P.h) * (P.Lp - P.Mp) ≤
    ((1 - P.δ - P.h * P.x + P.h * P.w) - (P.k * P.w - P.q * P.x - P.f)) * P.w := by
  have := H.hOAP
  simp [Par.gram, Par.Ov, Par.Av, Par.Pv, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simp only [Par.Mp, Par.Lp]
  linarith

/-- The row `0 ≤ (A - Z)·(k O - h A)`, in terms of the components orthogonal to `Y`. -/
theorem row_AZOA (H : Hyp P) : (P.m * P.x + P.n * P.w) *
      (P.k * (1 - P.δ - P.h * P.x + P.h * P.w) - P.h * (P.k * P.w - P.q * P.x - P.f)) ≤
    P.h * (P.k - P.q) * (P.m * P.Np + P.n * P.Mp) := by
  have := H.hAZOA
  simp [Par.gram, Par.Ov, Par.Av, Par.Zv, Matrix.cons_val_zero, Matrix.cons_val_one, Par.q] at this
  simp only [Par.Mp, Par.Np, Par.n, Par.q]
  linarith

/-- `k (M / N) ≤ h`, with the components of `F` and `P` orthogonal to `Y`. -/
theorem kMp_le_hNp (H : Hyp P) (hz : P.z ≤ 1 / 10) : P.k * P.Mp ≤ P.h * P.Np := by
  obtain ⟨hNp, hMp, -⟩ := Stub.transv_pos H
  obtain ⟨hlm, hmk, hD0, -⟩ := Stub.lm_k H
  have hYp : P.Yp ≤ 1 := by
    have := (Stub3.a_Yp H hz).1
    have := Stub.y_lt1 H
    linarith
  have hMN : P.Mp ≤ P.Np := by
    unfold Par.Yp at hYp; exact (div_le_one hNp).1 hYp
  have hML : P.Mp ≤ P.Lp := by
    have h1 := Stub.alpha_pos H
    have hM := Stub.M_pos H
    have h2 : P.M < P.L := by
      unfold Par.alpha at h1
      exact (one_lt_div hM).1 (by linarith)
    have := mul_nonneg (Stub.w_pos H).le (sub_nonneg.2 H.hwx)
    simp only [Par.Mp, Par.Lp]; linarith
  exact Minimality.H29.NeedleMotion.h_lower (D := P.k - P.q) rfl
    (by simp only [Par.D, Par.d] at hD0; simp only [Par.q]; linarith) H.hhk.le H.hh0 hMN hML (Stub.w_pos H) H.hwx
    (H.hl0.trans hlm) (by simp only [Par.n]; linarith [H.hk1]) (Stub3.a_27 H hz).2.1.le hMp (row_OA H) (row_AZOA H)

/-- In this region `h > 0.436`: the point `O` is not close to `Y`. -/
theorem h_gt (H : Hyp P) (hz : P.z ≤ 1 / 10) : 436 / 1000 < P.h := by
  obtain ⟨hNp, -, -⟩ := Stub.transv_pos H
  obtain ⟨-, hk, hy⟩ := Stub3.a_n H hz
  have h1 := (Stub3.a_Yp H hz).2
  have h2 : 4602 / 10000 < P.Yp := by linarith
  have h3 : P.k * P.Yp ≤ P.h := by
    unfold Par.Yp
    rw [← mul_div_assoc]; exact (div_le_iff₀ hNp).2 (kMp_le_hNp H hz)
  nlinarith

end G10.Motion
