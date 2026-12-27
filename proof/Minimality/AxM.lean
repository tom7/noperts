module

public import MathlibSubset
public import Minimality.G10Core3
public import Minimality.G13Corner6
public import Minimality.LCCell
public import Minimality.OffBandShape
public import Minimality.LamZeroRows
public import Minimality.TailLamPos
public import Minimality.PStarPivot36
public import Minimality.TailK2Close
public import Minimality.TailK2Wire
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1

/-!
# AxM: the `Ax.m` SplitAny closer at `u4 = x4 - x0` (module port of `Cell1E2V.e2v_fail'`)

View `w ε = (x4 - x0) + ε (x1 - x0)`, rim `2-1-6-4-3-5`, base `1 -> 6`, apex `5`, facets `126, 235, 236, 346` up,
`012, 016, 025, 0345, 046` down.  Oblique coordinates `x3 = (p, q, r)`, `x4 = (a, b, c)`, `x5 = (d, e, f)`.
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.AxM

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.Cell2LC Minimality.H24K.SAT

variable {x : Fin 7 → ℝ³}

/-! ### Heights above the base `1 -> 6` -/

/-! ### Facet signs at `x4 - x0` -/

/-! ### `Ax.m` -/

/-! ### `235` up at `x4 - x0` from `σ6 ≤ 0` -/

/-- Lemma M in oblique coordinates (`0`- and `2`-components). -/
theorem lemM (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧
      oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5 := by
  have H := T24.ResidueRows.facts_of_fac F hs ht hx3
  have h0 := congrFun H.hx3 0
  have h1 := congrFun H.hx3 1
  rw [H.hY0] at h0 h1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  obtain ⟨a30, a31, -⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨a40, a41, -⟩ := TailK1aClose.yf_obl F 4
  obtain ⟨a50, a51, -⟩ := TailK1aClose.yf_obl F 5
  simp only [TailK2Close.Yf] at a30 a31 a40 a41 a50 a51
  rw [a30, a40, a50] at h0
  rw [a31, a41, a51] at h1
  exact ⟨by simpa using h0, by simpa using h1⟩

/-- The key metric-free quantity `Q* = (1 - a) e - b (1 - d)` (`o2` is `Q* > 0`, `o3 = (1 - t) Q*`,
`o1 = Q* + (a + b - 1)`); `Q* = -det24⁻¹ det (x4 - x0, x5 - x0, x6 - x1)`. -/
noncomputable def Qs (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX2 x 5 - oblX2 x 4 * (1 - oblX0 x 5)

/-! ### Consumer form on the R16 tie slice with `σ6 < 0` -/

end Minimality.AxM
