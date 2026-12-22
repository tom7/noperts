module

public import Minimality.TailSplit
public import Minimality.TailLam2Neg
public import Minimality.Sym24Transport
public import Minimality.M4Sym24
public import Minimality.TailK1cTies
public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC
public import Minimality.TailK1aClose
public import Minimality.SeamT1Pos
public import Minimality.HeadLeafR
public import Minimality.RDispatch24
public import Minimality.Type24Regions
public import Minimality.TailK2Closed
public import Minimality.TailClassC

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace Minimality.TailMirror

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.T24.SAT Minimality.T24
  Minimality.T24.Sym Minimality.T24.Z0 Minimality.TailLam2Neg Minimality.TailSplit
  Minimality.MidAssembly Minimality.TailWire Minimality.T24.ResidueRows Minimality.TailK2Wire Minimality.TailK2Close Minimality.TailFlipFacet Minimality.T24.Stmt
  Minimality.MidG0SeamS Minimality.Frame Minimality.TailClassC Minimality.T24.Corner Minimality.TailK1Facts

theorem not_facetCellF_sym {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : ¬ FacetCellF F) :
    ¬ FacetCellF (sym24 F) := fun hc => h (facetCellF_sym F hc)

/-- (3) The mirror `g`-determinant, in frame coordinates `Y = frameY x 1 0 2 6`
(`gdet (x ∘ pi24) = det[x2-x0, x5-x0, x3-x6]` read in frame coordinates; frame form
`f (p + q) - (r - 1)(d + e - 1)` not expanded here). -/
theorem gdet_comp_pi24 {x : Fin 7 → ℝ³} (hdet : (frameE x 1 0 2 6).det ≠ 0) :
    gdet (x ∘ pi24) =
      (Matrix.of ![frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 5 - frameY x 1 0 2 6 0,
        frameY x 1 0 2 6 3 - frameY x 1 0 2 6 6]).det := by
  have hf : frameY (x ∘ pi24) 1 0 2 6 = fun j => frameY x 1 0 2 6 (pi24 j) ∘ sg :=
    funext (frameY_pi24 hdet)
  unfold gdet
  rw [hf]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Function.comp_apply]
  have e4 : pi24 4 = 5 := rfl
  have e0 : pi24 0 = 0 := rfl
  have e6 : pi24 6 = 2 := rfl
  have e3 : pi24 3 = 3 := rfl
  have e2 : pi24 2 = 6 := rfl
  simp [e4, e0, e6, e3, e2, TailLam2Neg.sg, Equiv.swap_apply_def]
  ring

end Minimality.TailMirror
