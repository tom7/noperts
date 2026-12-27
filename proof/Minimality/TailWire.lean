module

public import Minimality.EdgeTiltBD
public import Minimality.EdgeViewLink
public import MathlibSubset
public import Minimality.RDispatch24
public import Minimality.ResidueRows
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false

/-!
# Type 24: the face `016` at the direction from `3` to `2`

`facB_iff`: its sign says on which side of `1` the coordinate `q` of vertex `3` is.
-/

namespace Minimality.TailWire

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.EdgeTilt Minimality.Frame
  Minimality.T24 Minimality.T24.SAT Minimality.T24.M4
  Minimality.T24.TailCerts Minimality.T24.ResidueRows

/-! ### W3: Four facet-sign lemmas (`facB`, `facE`, `facC`, `facA`) -/

/-- **W3a**: Facet `B` (`1 = {0, 1, 6}`) faces strictly up at `x 2 - x 3` iff `1 < Y 3 1`. -/
theorem facB_iff {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪F.N 1, x 2 - x 3⟫ ↔ 1 < frameY x 1 0 2 6 3 1 := by
  have hE := frameE_det_ne_of_fac F
  have h3 := frameY_eq_obl hE 3
  have hb3 : frameY x 1 0 2 6 3 1 = oblX2 x 3 := by rw [h3]; simp
  have ev3 := fac_eval F 1 3
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at ev3
  have hid : ⟪F.N 1, x 2 - x 3⟫ = (oblX2 x 3 - 1) * (-F.f 1 (x 2)) := by
    rw [F.inner_sub, ev3]; ring
  have hpos : 0 < -F.f 1 (x 2) := neg_pos.mpr (F.neg 1 2 (by decide))
  rw [hb3, hid, mul_pos_iff_of_pos_right hpos, sub_pos]

end Minimality.TailWire
