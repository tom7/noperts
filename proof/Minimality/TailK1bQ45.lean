module

public import Minimality.TailK1bClosed
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions

@[expose] public section

namespace Minimality.TailK1bQ45

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.Frame Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK1bCert
  Minimality.TailK1Facts Minimality.TailK1bClosed

theorem frame_rows {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t) :
    frameY x 1 0 2 6 3 0 = 1 + s * (frameY x 1 0 2 6 4 0 - 1) + t * (frameY x 1 0 2 6 5 0 - 1) ∧
    frameY x 1 0 2 6 3 2 = s * frameY x 1 0 2 6 4 2 + t * frameY x 1 0 2 6 5 2 := by
  have hx := H.hx3
  have e0 := congrFun hx 0
  have e2 := congrFun hx 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at e0 e2
  simp at e0 e2
  constructor <;> linarith

end Minimality.TailK1bQ45
