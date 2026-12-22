module

public import Minimality.Type24HiddenCone
public import Minimality.RimCellClosed
public import Minimality.RDispatch24
public import Minimality.Type24SAT.Geo.Top
public import Minimality.Type24Z0

@[expose] public section

/-!
# EO: the meridian view `M_42 = N_4 × N_2` of the type-24 hidden-cap cover

Formalization of `EOSpec.lean` in module form (Hydrogen Task EO):
- `viewM42` (`FacetCellF` moved to Type24Z0.lean)
- Cells `M1, M2, M3`, cycles `cycM1..cycM3`, injectivity `injM1..injM3`
- `(i)` `m42_n4`, `m42_n2`, `m42_signs`, `m42_not_both`
- `(ii)` `m42_cellLe_M1..M3`, `tilt_pp`, `tilt_mp`, `tilt_pm`, `m42_cellAt_M1..M3`
- `(iii)` `Crit`, `isRupert_m42_M1..M3`, `isRupert_m42`
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.EO

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC Minimality.T24.Z0

variable {x : Fin 7 → ℝ³}

/-! ## The view -/

/-! ## Cells and cycles -/

def cM1 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]

/-! ## (i) The region lemmas (exact sign statements at the single view `M_42`) -/

private lemma fac_eval (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) = F.f t (x 1) + oblX0 x v * (F.f t (x 0) - F.f t (x 1)) +
      oblX2 x v * (F.f t (x 2) - F.f t (x 1)) + oblX6 x v * (F.f t (x 6) - F.f t (x 1)) := by
  have hv : x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
    have := (Minimality.T24.M4.type24OfFac F).rep v
    rw [sub_eq_iff_eq_add]; rw [this]; abel
  have hi := congrArg (fun w => ⟪F.N t, w⟫) hv
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at hi
  linarith

private lemma n4_edge_b (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hf4 := fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at hf4
  have e4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by
    dsimp [omega4]; field_simp [hb4.ne']
  apply mul_left_cancel₀ hb4.ne'; linear_combination -hf4 + F.f 4 (x 1) * e4

private lemma n2_edge_c (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hf5 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at hf5
  have e5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
    dsimp [omega5]; field_simp [hc5.ne']
  apply mul_left_cancel₀ hc5.ne'; linear_combination -hf5 + F.f 2 (x 1) * e5

private lemma n7_edge_a (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf3 := fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at hf3
  have e3 : oblX2 x 3 + oblX6 x 3 - 1 = omega3 x * oblX0 x 3 := by
    dsimp [omega3]; field_simp [ha3.ne']
  apply mul_left_cancel₀ ha3.ne'; linear_combination -hf3 + F.f 7 (x 1) * e3

/-! ## (ii) Closed-cell points and cell points -/

/-! ## (iii) The leaves (proved from (i), (ii) and `isRupert_of_closedCell_q4`) -/

end Minimality.T24.EO
