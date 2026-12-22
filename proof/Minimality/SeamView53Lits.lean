module

public import Minimality.SeamRouteFrame

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2
  Minimality.SeamRoute3 Minimality.MidAssembly Minimality.MidG0SeamS Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.T24.M4 Minimality.Frame

namespace Minimality.Seam337

/-! ### Vector identities (no frame) -/

/-- Pluecker: `d0 = T346 - c2`. -/
theorem d0_split (x : Fin 7 → ℝ³) :
    det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) =
      det3 (x 4 - x 3) (x 6 - x 3) (x 3 - x 5) - det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

/-! ### Frame form -/

theorem T346_frame {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 (x 4 - x 3) (x 6 - x 3) (x 3 - x 5) = Delta x * (-((s + t - 1) * A6 a b c d e f)) := by
  have D := Minimality.SeamRoute2.det3_frame (cvf a b c d e f s t) (cvf_dec h4 h5 hx3) 4 3 6 3 3 5
  rw [D]; congr 1; simp [cvf]; unfold A6; ring

/-! ### The three literals -/

theorem d0_of {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hD : 0 < Delta x)
    (hA6 : 0 < A6 a b c d e f) (hst : 0 < s + t - 1)
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) :
    det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0 := by
  rw [d0_split, T346_frame h4 h5 hx3]
  have := mul_pos hD (mul_pos hst hA6)
  nlinarith

/-- Real algebra: `a + c - 1 > 0` from `A6 > 0`. -/
theorem A4_pos {a b c d e f : ℝ} (hA6 : 0 < A6 a b c d e f) (hb : 0 < b) (he : 0 < e)
    (hd : 1 ≤ d) (hf : 0 < f) : 0 < a + c - 1 := by
  unfold A6 at hA6
  have h1 : 0 < b * (d + f - 1) := mul_pos hb (by linarith)
  have h2 : 0 < (a + c - 1) * e := by linarith
  exact pos_of_mul_pos_left h2 he.le

/-! ### Satisfiability on the seam `g = 0` (shape `s208seamR6P104_015426` of the w312 sample) -/

noncomputable def xg : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[126651099047895271/127145893750000000, 16736227666329849/14784406250000000, 2093280767582809467/635729468750000000], !₂[33421/50000, 17057/250000, 637017/250000], !₂[1151013/1000000, 108317/250000, 4471/25000], !₂[0, 0, 1]]
noncomputable def Ng : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[178840, 178840, -584281], !₂[338183324910564, -137557236836019, 47691067125639], !₂[17057, -554122, 17057], !₂[-1, 0, 0], !₂[1201338936883887273243724, 2296141963369164321711871, -455488741754643858564451], !₂[-2177209088484992974, 633255495239476355, 633255495239476355], !₂[-1014633385094511493, 6066128838559178, 437827903830113507]]
noncomputable def cg : Fin 9 → ℝ := ![0, 0, 178840, 338183324910564, 17057, 0, 2296141963369164321711871, 633255495239476355, 437827903830113507]

end Minimality.Seam337

