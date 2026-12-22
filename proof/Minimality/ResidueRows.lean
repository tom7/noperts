module

public import Minimality.Type24CollarWire
public import Minimality.Type24CollarI1T

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open scoped RealInnerProductSpace
open Finset Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.T24 Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarWire
  Minimality.T24.CollarI1T Minimality.T24.CollarI1 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.Split Minimality.H21 Minimality.CoverOB1.K836Cell

namespace Minimality.T24.ResidueRows

/-- the hexagon `0 4 6 2 3 5` -/
def c6 : ZMod 6 → Fin 7 := ![0, 4, 6, 2, 3, 5]

theorem zmod6_cases : ∀ i : ZMod 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide

/-- The metric-free facts on the frame points `Y = frameY x 1 0 2 6` of a type-24 shape
(all consequences of `S0xFac 9 s0x_S24`, `hx3`, `s,t > 0`; each one is a tree lemma). -/
structure Facts (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hY0 : Y 0 = ![1, 0, 0]
  hY1 : Y 1 = ![0, 0, 0]
  hY2 : Y 2 = ![0, 1, 0]
  hY6 : Y 6 = ![0, 0, 1]
  hx3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)
  hs : 0 < s
  ht : 0 < t
  hst : 0 < s + t - 1
  p30 : 0 < Y 3 0
  p31 : 0 < Y 3 1
  p32 : 0 < Y 3 2
  p40 : 0 < Y 4 0
  p41 : 0 < Y 4 1
  p42 : 0 < Y 4 2
  p50 : 0 < Y 5 0
  p51 : 0 < Y 5 1
  p52 : 0 < Y 5 2
  a1 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det
  a2 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det
  a6 : 0 < (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det
  b1 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 1 - Y 0]).det < 0
  b2 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 2 - Y 0]).det < 0
  b3 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 0]).det < 0
  b5 : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 5 - Y 0]).det < 0
  c1 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det < 0
  c3 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det < 0
  c4 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 4 - Y 0]).det < 0
  c6 : (Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det < 0
  d0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det
  d1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 1 - Y 2]).det
  d4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det
  d5 : 0 < (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det
  e0 : 0 < (Matrix.of ![Y 6 - Y 4, Y 0 - Y 4, Y 6 - Y 3]).det
  e1 : 0 < (Matrix.of ![Y 6 - Y 4, Y 1 - Y 4, Y 6 - Y 3]).det
  e2 : 0 < (Matrix.of ![Y 6 - Y 4, Y 2 - Y 4, Y 6 - Y 3]).det
  e5 : 0 < (Matrix.of ![Y 6 - Y 4, Y 5 - Y 4, Y 6 - Y 3]).det
  f0 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 0 - Y 2]).det * (-1)
  f1 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 1 - Y 2]).det * (-1)
  f4 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 4 - Y 2]).det * (-1)
  f6 : 0 < (Matrix.of ![Y 3 - Y 2, Y 5 - Y 2, Y 6 - Y 2]).det * (-1)

/-- expansion of all determinants over the normalised frame -/
macro "dexp" : tactic => `(tactic| simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Facts.hY0 _, Facts.hY1 _, Facts.hY2 _, Facts.hY6 _] at *)

theorem Facts.h345 {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) :
    (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 3 - Y 0]).det = 0 := by
  rw [H.hx3]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem c6_eval : c6 0 = 0 ∧ c6 1 = 4 ∧ c6 2 = 6 ∧ c6 3 = 2 ∧ c6 4 = 3 ∧ c6 5 = 5 := by decide
theorem z6a1 : ((0:ZMod 6)+1 = 1) ∧ ((1:ZMod 6)+1 = 2) ∧ ((2:ZMod 6)+1 = 3) ∧ ((3:ZMod 6)+1 = 4) ∧
    ((4:ZMod 6)+1 = 5) ∧ ((5:ZMod 6)+1 = 0) := by decide
theorem z6a2 : ((0:ZMod 6)+2 = 2) ∧ ((1:ZMod 6)+2 = 3) ∧ ((2:ZMod 6)+2 = 4) ∧ ((3:ZMod 6)+2 = 5) ∧
    ((4:ZMod 6)+2 = 0) ∧ ((5:ZMod 6)+2 = 1) := by decide

set_option hygiene false in
macro "zs" l:Lean.Parser.Tactic.location : tactic => `(tactic| simp only [z6a1.1, z6a1.2.1, z6a1.2.2.1,
  z6a1.2.2.2.1, z6a1.2.2.2.2.1, z6a1.2.2.2.2.2, z6a2.1, z6a2.2.1, z6a2.2.2.1, z6a2.2.2.2.1, z6a2.2.2.2.2.1,
  z6a2.2.2.2.2.2, c6_eval.1, c6_eval.2.1, c6_eval.2.2.1, c6_eval.2.2.2.1, c6_eval.2.2.2.2.1,
  c6_eval.2.2.2.2.2] $l:location)

theorem det_smul3 (e v d : Fin 3 → ℝ) (c : ℝ) :
    (Matrix.of ![e, v, c • d]).det = c * (Matrix.of ![e, v, d]).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem facts_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : Facts (frameY x 1 0 2 6) s t := by
  have hE := frameE_det_ne_of_fac F
  exact {
    hY0 := frameY_0 hE, hY1 := frameY_1, hY2 := frameY_2 hE, hY6 := frameY_6 hE
    hx3 := frameY_hx3 hx3, hs := hs, ht := ht, hst := s_add_t_gt_one F hx3
    p30 := coord_pos_2 F 3 (by decide), p31 := coord_pos_1 F 3 (by decide), p32 := coord_pos_0 F 3 (by decide)
    p40 := coord_pos_2 F 4 (by decide), p41 := coord_pos_1 F 4 (by decide), p42 := coord_pos_0 F 4 (by decide)
    p50 := coord_pos_2 F 5 (by decide), p51 := coord_pos_1 F 5 (by decide), p52 := coord_pos_0 F 5 (by decide)
    a1 := d0345_pos F 1 (by decide), a2 := d0345_pos F 2 (by decide), a6 := d0345_pos F 6 (by decide)
    b1 := d046_neg F 1 (by decide), b2 := d046_neg F 2 (by decide), b3 := d046_neg F 3 (by decide),
    b5 := d046_neg F 5 (by decide)
    c1 := d025_neg F 1 (by decide), c3 := d025_neg F 3 (by decide), c4 := d025_neg F 4 (by decide),
    c6 := d025_neg F 6 (by decide)
    d0 := d236_pos F 0 (by decide), d1 := d236_pos F 1 (by decide), d4 := d236_pos F 4 (by decide),
    d5 := d236_pos F 5 (by decide)
    e0 := d346_pos F 0 (by decide), e1 := d346_pos F 1 (by decide), e2 := d346_pos F 2 (by decide),
    e5 := d346_pos F 5 (by decide)
    f0 := d235_pos_of_r418 F 0 (by decide), f1 := d235_pos_of_r418 F 1 (by decide),
    f4 := d235_pos_of_r418 F 4 (by decide), f6 := d235_pos_of_r418 F 6 (by decide) }

end Minimality.T24.ResidueRows

