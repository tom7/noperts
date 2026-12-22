module

public import Minimality.Type24SplitFamily
public import Minimality.TailK1aClose
public import Minimality.ResidueRows
public import Minimality.LCCell
public import Minimality.R16Lex
public import Minimality.HEnd
public import Minimality.Type24OffOB1J64
public import Minimality.G13Letter635
public import Minimality.A582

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

/-- `t < 1` iff `235` up at `u4` (`x3, x5 ∈ 235`): `(1 - t) (-f6(x0)) = s <N6, x4 - x0>`. -/
theorem t_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h6 : 0 < ⟪F.N 6, x 4 - x 0⟫) : t < 1 := by
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [← F.hN 6 (x 3) (x 0), ← F.hN 6 (x 5) (x 0), F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  have h0 := F.neg 6 0 (by decide)
  nlinarith [mul_pos hs h6]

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
