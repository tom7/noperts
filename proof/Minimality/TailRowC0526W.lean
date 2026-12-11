module

public import Minimality.TailRowsEG

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Minimality.TailRowC0526W

open scoped Matrix
open Finset Filter Minimality Minimality.CornerEQ Minimality.TailRowsE
  Minimality.TailRow2346 Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.TailRowsEG

/-- On `Facts Y s t` with `t < 1` and `dg Y < 0`, the boundary `dF Y 4 = dF Y 6` is empty:
`(dF Y 0 - dF Y 6) * (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det = dF Y 6 * dg Y`
when `dF Y 4 = dF Y 6`, forcing `0 < dg Y` from `H.e2`, `H.f6`, `H.a2`, and `t < 1`. -/
theorem f6_lt_f4_of_le {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 ≤ dF Y 4) :
    dF Y 6 < dF Y 4 := by
  rcases hF.lt_or_eq with hlt | heq
  · exact hlt
  · obtain ⟨e30, e31, e32⟩ := x3coords H
    have hid : (dF Y 0 - dF Y 6) * (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det =
        dF Y 6 * dg Y + (dF Y 4 - dF Y 6) *
          (s * (Y 4 0 + Y 4 1 + Y 4 2 - 1) + t * (Y 5 0 + Y 5 1 + Y 5 2 - 1)) := by
      simp only [dF, dg, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6, e30, e31, e32]
      ring
    have h04 : dF Y 0 - dF Y 4 = (1 - t) * dA2 Y := by
      simp only [dF, dA2, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, e30, e31, e32]
      ring
    have hF06 : 0 < dF Y 0 - dF Y 6 := by
      have hp : 0 < (1 - t) * dA2 Y := mul_pos (sub_pos.mpr ht1) H.a2
      linarith [h04, heq]
    have hpos : 0 < (dF Y 0 - dF Y 6) * (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det :=
      mul_pos hF06 H.e2
    have hneg : dF Y 6 * dg Y < 0 := mul_neg_of_pos_of_neg H.f6 hg
    rw [← heq, sub_self, zero_mul, add_zero] at hid
    linarith

/-- Weak `c0526` cell-cone closure (`dF Y 6 ≤ dF Y 4`). -/
theorem rho3_closure_c0526_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 ≤ dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0) :
    (∃ q₀, q₀ ∈ cellSet (Finset.univ.image Y) (yC3 Y)) ∧
      rho3 Y ∈ closure (cellSet (Finset.univ.image Y) (yC3 Y)) :=
  rho3_closure_c0526 H ht1 hg (f6_lt_f4_of_le H ht1 hg hF) h3c h3d

/-- Tail conv-pair row (3) with weak `dF Y 6 ≤ dF Y 4`: cycle `(x0, x5, x2, x6)`, `σ = x6 - x0`. -/
theorem c0526_of_not_rupert_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 ≤ dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 6 - Y 0)) ⬝ᵥ rho3 Y :=
  c0526_of_not_rupert H ht1 hg (f6_lt_f4_of_le H ht1 hg hF) h3c h3d E hE hnot

/-- Variant of `c0526_of_not_rupert_weak` with `σ = x5 - x0`. -/
theorem c0526_of_not_rupert5_weak {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (ht1 : t < 1) (hg : dg Y < 0) (hF : dF Y 6 ≤ dF Y 4)
    (h3c : 0 < (-dBk Y 2) * dF Y 1 - A4 Y * dF Y 6)
    (h3d : 0 < dA6 Y * (dF Y 0 - dF Y 1) - Y 4 1 * dF Y 0)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ ((Eᵀ * E) *ᵥ (Y 5 - Y 0)) ⬝ᵥ rho3 Y :=
  c0526_of_not_rupert5 H ht1 hg (f6_lt_f4_of_le H ht1 hg hF) h3c h3d E hE hnot

end Minimality.TailRowC0526W
