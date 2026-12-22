module

public import Minimality.FootView012b
public import Minimality.HeadMirrorMid
public import Minimality.TailR0Cells
public import Minimality.GenQuad
public import Minimality.HeadDiagW

namespace Minimality.FootView012c

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.TailK2Close Minimality.MidAssembly
open Minimality.HeadCE1Proof Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame
open Minimality.FootView012 Minimality.FootView012b Minimality.HeadDiagW
open Minimality.T24.TailCerts

/-! ### 1. Named sub-step obligations (where `FootView012` defs are opaque across modules) -/

/-! ### 2. Sub-step (3): Full proof of `LC012Fail x F → HeadCE1Exc2 x F` from head facts -/

/-- `b3 x = Yf x 3 1`. -/
public theorem b3_eq_yf31 (x : Fin 7 → ℝ³) : b3 x = Yf x 3 1 := rfl

/-- `b3 (x ∘ pi24) = Yf x 3 2` when `frameE` is invertible. -/
public theorem b3_pi24_eq_yf32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    b3 (x ∘ pi24) = Yf x 3 2 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h3 := frame_eq (x ∘ pi24) 1 0 2 6 hE' 3
  have h3x := frame_eq x 1 0 2 6 hE 3
  have hp0 : pi24 0 = 0 := rfl
  have hp1 : pi24 1 = 1 := rfl
  have hp2 : pi24 2 = 6 := rfl
  have hp6 : pi24 6 = 2 := rfl
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      emb (frameE x 1 0 2 6) (Yf x 3) := by
    rw [← sub_eq_iff_eq_add'.mpr h3, ← sub_eq_iff_eq_add'.mpr h3x]
    rfl
  have hcol : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) 3) =
      emb (frameE x 1 0 2 6) ![Yf (x ∘ pi24) 3 0, Yf (x ∘ pi24) 3 2, Yf (x ∘ pi24) 3 1] := by
    ext j
    simp only [emb_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE,
      Matrix.of_apply, Function.comp_apply]
    change (x (pi24 0) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 0 +
        (x (pi24 2) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 1 +
        (x (pi24 6) - x (pi24 1)).ofLp j * Yf (x ∘ pi24) 3 2 =
      (x 0 - x 1).ofLp j * Yf (x ∘ pi24) 3 0 +
        (x 2 - x 1).ofLp j * Yf (x ∘ pi24) 3 2 +
        (x 6 - x 1).ofLp j * Yf (x ∘ pi24) 3 1
    rw [hp0, hp1, hp2, hp6]
    ring
  rw [hcol] at hemb
  have hinj := emb_injective hE hemb
  have h1 := congrFun hinj 2
  simpa [b3, Yf, Matrix.cons_val] using h1

/-! ### 3. Sub-steps (4) & (5): `v012_bridge_head`, `HeadCE1Rup5`, and `headSelf2_of_5` -/

end Minimality.FootView012c
