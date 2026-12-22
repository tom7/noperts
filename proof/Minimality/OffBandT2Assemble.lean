module

public import Minimality.OffBandT2Wire
public import Minimality.OffBandT2Cert

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Assemble

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven Minimality.T24.M4
  Minimality.TailEVT Minimality.OffBandView36 Minimality.OffBandDepths Minimality.OffBandShape
  Minimality.OffBandTies Minimality.OffBandT2Guards Minimality.OffBandT2Rows
  Minimality.OffBandFreeRows Minimality.OffBandT2Wire Minimality.OffBandT2Cert

/-- Shape coordinates of a frame `Y`: `x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`. -/
def shY (Y : Fin 7 → Fin 3 → ℝ) : Sh :=
  ⟨Y 3 0, Y 3 1, Y 3 2, Y 4 0, Y 4 1, Y 4 2, Y 5 0, Y 5 1, Y 5 2⟩

/-- All ten `T2F` fields from `Facts`, `s > 1`, `q > 1`, `a + c > 1` and the tail determinant. -/
theorem t2f_of_facts {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hs1 : 1 < s)
    (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) : T2F (shY Y) := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hs1p : 0 < s - 1 := sub_pos.2 hs1
  have ef1 : (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1) =
      Y 5 0 * Y 3 2 - Y 5 2 * Y 3 0 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY1, H.hY2]
    simp; ring
  have ed5 : (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det =
      Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY2, H.hY6]
    simp; ring
  have eg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  have f1 := H.f1
  have d5 := H.d5
  rw [ef1] at f1
  rw [ed5] at d5
  rw [eg] at hg
  refine ⟨H.p30, by show 0 < Y 3 1 + Y 3 2 - 1; linarith [H.p32], H.p32, H.p41, ?_, ?_,
    by show 0 ≤ Y 4 0 + Y 4 2 - 1; linarith, f1, d5.le, ?_⟩
  · show Y 4 1 ≤ Y 3 1
    rw [e31]; nlinarith [mul_pos hs1p H.p41, mul_pos H.ht H.p51]
  · show Y 4 2 ≤ Y 3 2
    rw [e32]; nlinarith [mul_pos hs1p H.p42, mul_pos H.ht H.p52]
  · show 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1
    nlinarith [mul_pos H.p32 H.p41, mul_pos H.p32 (sub_pos.2 hA4)]

theorem gam_eq (Y : Fin 7 → Fin 3 → ℝ) : gam (shY Y) = gam46 Y := by
  simp only [gam, gam46, shY]

end Minimality.OffBandT2Assemble
