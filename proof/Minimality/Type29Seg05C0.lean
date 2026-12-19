module

public import Minimality.Type29CapSegmentScreen

@[expose] public section

open scoped RealInnerProductSpace
open Minimality.H21 Minimality.H29S

namespace Minimality.H29

/-- Astra A158 sec. 2: h2 (C0 - A2) = A2 F + (-b2) P4. -/
theorem seg05_C0_identity (a0 a2 b0 b2 h0 h2 : ℝ) :
    h2 * (((-a2)*b0-(-a0)*b2) - (-a2)) =
      (-a2) * (h2*(b0-1)-b2*h0) + (-b2) * ((-a0)*h2-(-a2)*h0) := by ring

/-- C0 > A2 from K1a (hF5), b2<0, h2>0 and the 124 facing F>0. -/
theorem seg05_C0_gt_A2 {a0 a2 b0 b2 h0 h2 : ℝ} (hh2 : 0 < h2) (hb2 : b2 < 0)
    (hF5 : 0 < h0 * a2 - h2 * a0) (hA : 0 < -a2)
    (hF : 0 < h2*(b0-1)-b2*h0) :
    -a2 < (-a2)*b0-(-a0)*b2 := by
  have hP : 0 < (-a0)*h2-(-a2)*h0 := by linarith only [hF5]
  have h := seg05_C0_identity a0 a2 b0 b2 h0 h2
  have : 0 < h2 * (((-a2)*b0-(-a0)*b2) - (-a2)) := by
    rw [h]; exact add_pos (mul_pos hA hF) (mul_pos (neg_pos.mpr hb2) hP)
  have := (pos_iff_pos_of_mul_pos this).mp hh2
  linarith only [this]

theorem Chamber29Remaining.segment05_1235_low25' {x : Fin 7 → ℝ³} {N : NF29 x}
    (h : Chamber29Remaining N)
    (h4 : 0 < ⟪(s0x_fac29 N.facets).N 4, x 5 - x 0⟫)
    (h6 : 0 < ⟪(s0x_fac29 N.facets).N 6, x 5 - x 0⟫)
    (h7 : 0 < ⟪(s0x_fac29 N.facets).N 7, x 5 - x 0⟫) :
    let z := fun i : Fin 7 => ⟪x i, x 5 - x 0⟫
    z 2 ≤ z 1 ∧ z 5 ≤ z 1 ∧ z 2 ≤ z 3 ∧ z 5 ≤ z 3 := by
  have hF := ((capSegment05_facings_iff N).mp ⟨h4, h6, h7⟩).1
  exact h.segment05_1235_low25 h4 h6 h7
    (seg05_C0_gt_A2 N.hh2 N.hb2 N.hF5 (neg_pos.mpr h.1.1) hF).le

end Minimality.H29
