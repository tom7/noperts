module

public import MathlibSubset
public import Minimality.LeafBJE
public import Minimality.LeafBUV10

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Tie

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.O38Pencil Minimality.A100
open Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.A65 Minimality.A66 Minimality.A70 Minimality.T24.Corner Minimality.LeafB Minimality.LeafBP3
  Minimality.LeafB.P4b Minimality.FootView012 Minimality.FootView012b Minimality.LeafB.UV10

variable {x : Fin 7 → ℝ³}

/-! ### rims `02346`, `0234`, `0236`, `02364` -/

def rm02346 : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
private theorem rm02346_inj : Function.Injective rm02346 := by decide
private theorem rm02346_cyc : S0xCycUD s0x_S24 rm02346 ({2, 3, 4, 6} : Finset (Fin 9)) {0, 1, 5, 7, 8} := by decide +kernel
private theorem rm02346_ok : cnfRU 5 [[(4,0)], [(0,1)], [(1,2)], [(4,3)]] = true := by decide +kernel

def rm0234 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
private theorem rm0234_inj : Function.Injective rm0234 := by decide
private theorem rm0234_cyc : S0xCycUD s0x_S24 rm0234 ({2, 3, 6} : Finset (Fin 9)) {0, 1, 4, 5, 7, 8} := by decide +kernel
private theorem rm0234_ok : cnfRU 4 [[(0,1)], [(1,2)], [(0,3)]] = true := by decide +kernel

def rm0236 : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
private theorem rm0236_inj : Function.Injective rm0236 := by decide
private theorem rm0236_cyc : S0xCycUD s0x_S24 rm0236 ({2, 3, 4, 6, 8} : Finset (Fin 9)) {0, 1, 5, 7} := by decide +kernel
private theorem rm0236_ok : cnfRU 4 [[(0,1)], [(1,2)]] = true := by decide +kernel

/-! ### the easy facets on the tie line: primary `l A + u B` (C coefficient 0), secondary `a A + b B + C`

Facets `0, 1, 2, 3, 5` have a fixed sign at every primary direction `l A + u B`, `l, u > 0` (`n0` ties and is
resolved by the C coefficient of the secondary). -/

/-! ### values on the tie line (Gram form) -/

/-- depth difference `z2 - z0` of the primary `l A + u B`: `(u - l)(...)`; at `Z.W = 0` both are equal -/
private theorem tie_dep20 (x : Fin 7 → ℝ³) (l u : ℝ) :
    ⟪x 2 - x 0, dirv x l u 0⟫ = l * (Gm x 0 1 - Gm x 0 0) + u * (Gm x 1 1 - Gm x 0 1) := by
  rw [dsub, gA, gB]; ring

/-- the tie parameters: `l0 = (X + i)/L0`, `u0 = (g + i)/L0`, `L0 = g + X + 2 i` (`i = -Gm01`) give `z2 = z0` -/
private theorem tie_zdiff {g X i l u : ℝ} (hl : l = (X + i) / (g + X + 2 * i)) (hu : u = (g + i) / (g + X + 2 * i)) : l * (-i - g) + u * (X - -i) = 0 := by
  subst hl hu
  field_simp
  ring

/-! ### the tie primary `W0 = l0 A + u0 B` -/

/-- `L0 = g + X + 2 i = Z.Z` -/
noncomputable def L0 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 + Gm x 1 1 + 2 * (-Gm x 0 1)
/-- `l0 = (X + i)/L0`, the `A` coefficient of `W(0)` -/
noncomputable def l0 (x : Fin 7 → ℝ³) : ℝ := (Gm x 1 1 + -Gm x 0 1) / L0 x
/-- `u0 = (g + i)/L0`, the `B` coefficient of `W(0)` -/
noncomputable def u0 (x : Fin 7 → ℝ³) : ℝ := (Gm x 0 0 + -Gm x 0 1) / L0 x
/-- `W(0)` -/
noncomputable def W0 (x : Fin 7 → ℝ³) : ℝ³ := dirv x (l0 x) (u0 x) 0

theorem L0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 < L0 x := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  unfold L0; linarith

private theorem l0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 < l0 x := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  exact div_pos (by linarith) (L0_pos hL)

private theorem u0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 < u0 x := by
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  exact div_pos (by linarith) (L0_pos hL)

/-- depths `z0 = z2` on the tie line -/
private theorem W0_tie {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪x 2 - x 0, W0 x⟫ = 0 := by
  have hL0 := L0_pos hL
  unfold W0; rw [tie_dep20]; unfold l0 u0
  have := @tie_zdiff (Gm x 0 0) (Gm x 1 1) (-Gm x 0 1) _ _ rfl rfl
  unfold L0 at this ⊢
  linear_combination this

/-- `z0(W0) = (gX - i^2)/L0` -/
private theorem W0_z0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    ⟪x 0 - x 1, W0 x⟫ = (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x := by
  have hL0 := L0_pos hL
  unfold W0; rw [gA]; unfold l0 u0; field_simp; ring

private theorem W0_z2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    ⟪x 2 - x 1, W0 x⟫ = (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x := by
  have h := W0_tie hL
  rw [dsub] at h
  have := W0_z0 hL
  rw [dep10] at *
  linarith only [dep10 (x := x) (W0 x) 2 0, h, this]

private theorem W0_z6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    ⟪x 6 - x 1, W0 x⟫ = -(((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2)) / L0 x) := by
  have hL0 := L0_pos hL
  unfold W0; rw [gC]; unfold l0 u0; field_simp; ring

/-- `z3 > z2` at `W0` (A145 (6), the strict 012 cap at 3) -/
private theorem W0_z3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 < ⟪x 3 - x 2, W0 x⟫ := by
  have hL0 := L0_pos hL
  have hcap := cap3 hL
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have e : ⟪x 3 - x 2, W0 x⟫ = ⟪x 3 - x 1, W0 x⟫ - ⟪x 2 - x 1, W0 x⟫ := by rw [← inner_sub_left]; congr 1; abel
  have g3 : ⟪x 3 - x 1, W0 x⟫ = Yf x 3 0 * ⟪x 0 - x 1, W0 x⟫ + Yf x 3 1 * ⟪x 2 - x 1, W0 x⟫ +
      Yf x 3 2 * ⟪x 6 - x 1, W0 x⟫ := gV F 3 _ _ _
  rw [e, g3, W0_z0 hL, W0_z2 hL, W0_z6 hL]
  have key : Yf x 3 0 * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x) + Yf x 3 1 * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x)
      + Yf x 3 2 * (-(((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2)) / L0 x))
      - (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x =
      ((Yf x 3 0 + Yf x 3 1 - 1) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)
        - Yf x 3 2 * ((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2))) / L0 x := by
    field_simp; ring
  rw [key]
  exact div_pos (by linarith) hL0

/-- `n7(W0) = f7(x1) (w l0 - u0)`, so `n7(W0) <= 0` is the A81 row `g + i <= w (X + i)` -/
private theorem W0_n7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, W0 x⟫ = F.f 7 (x 1) * (omega3 x * l0 x - u0 x) := by
  unfold W0; rw [fdir, p3_fac7, F.zero 7 2 (by decide)]; ring

/-- `z6 < z0` at `W0` -/
private theorem W0_z6_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪x 0 - x 6, W0 x⟫ > 0 := by
  have hL0 := L0_pos hL
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have hgm : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := (FootView012b.v012_pos_of_ob1 F hL.cr.1).2.2.1
  have e : ⟪x 0 - x 6, W0 x⟫ = ⟪x 0 - x 1, W0 x⟫ - ⟪x 6 - x 1, W0 x⟫ := by rw [← inner_sub_left]; congr 1; abel
  rw [e, W0_z0 hL, W0_z6 hL]
  have : 0 ≤ ((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2)) / L0 x :=
    div_nonneg (by linarith only [mul_nonneg (add_nonneg g11.le i0) j0, mul_nonneg (add_nonneg g00.le i0) k0, g11, i0, j0, g00, k0]) hL0.le
  have := div_pos hgm hL0
  linarith

/-- `z4 >= z0` at `W0` (A145 (6): the weak 012 cap at 4) -/
private theorem W0_z4 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 ≤ ⟪x 4 - x 0, W0 x⟫ := by
  have hL0 := L0_pos hL
  have hc := LeafB.JE.cap4v hL.cr hL.r1
  have ob4 := TailK1aClose.yf_obl F 4
  have e : ⟪x 4 - x 0, W0 x⟫ = ⟪x 4 - x 1, W0 x⟫ - ⟪x 0 - x 1, W0 x⟫ := by rw [← inner_sub_left]; congr 1; abel
  have g4 : ⟪x 4 - x 1, W0 x⟫ = Yf x 4 0 * ⟪x 0 - x 1, W0 x⟫ + Yf x 4 1 * ⟪x 2 - x 1, W0 x⟫ +
      Yf x 4 2 * ⟪x 6 - x 1, W0 x⟫ := gV F 4 _ _ _
  rw [e, g4, W0_z0 hL, W0_z2 hL, W0_z6 hL, ob4.1, ob4.2.1, ob4.2.2]
  have key : oblX0 x 4 * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x) + oblX2 x 4 * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x)
      + oblX6 x 4 * (-(((Gm x 1 1 + -Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 + -Gm x 0 1) * (-Gm x 1 2)) / L0 x))
      - (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) / L0 x =
      ((oblX2 x 4 - (1 - oblX0 x 4)) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)
        - oblX6 x 4 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2))) / L0 x := by
    field_simp; ring
  rw [key]
  exact div_nonneg (by linarith) hL0.le

/-! ### lbTie2: strict `n7(W0) < 0` and the row (1) in the `n4 > 0` rim `02346` -/

/-- strict `n7(W0) < 0` from the A20 row (slack `(1+w) f J / C5`, `J = X + i - j + k > 0`). -/
theorem W0_n7_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 7, W0 x⟫ < 0 := by
  have hL0 := L0_pos hL
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  obtain ⟨hC5, hA20⟩ := LeafB.a20row hL.cr hL.q1 hL.r1 hL.res
  have hgs := (A46b.gram_strict F hL.cr hL.q1 hL.r1).1
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hL.cr).1
  have hJ : 0 < Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2 := by linarith
  have hpos : 0 < (1 + omega3 x) * oblX6 x 5 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) :=
    mul_pos (mul_pos (by linarith) hf) hJ
  have key : 0 < omega3 x * (Gm x 1 1 + -Gm x 0 1) - (Gm x 0 0 + -Gm x 0 1) := by
    have : 0 < (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * (omega3 x * (Gm x 1 1 + -Gm x 0 1) - (Gm x 0 0 + -Gm x 0 1)) := by
      linarith only [hA20, hpos]
    exact pos_of_mul_pos_right this hC5.le
  rw [W0_n7]
  have hn := F.neg 7 1 (by decide)
  have : 0 < omega3 x * l0 x - u0 x := by
    unfold l0 u0; rw [← mul_div_assoc, ← sub_div]
    exact div_pos key hL0
  nlinarith only [hn, this]

/-! ### lbTie3: Gram helpers -/

theorem ddot (x : Fin 7 → ℝ³) (a b c a' b' c' : ℝ) :
    ⟪dirv x a b c, dirv x a' b' c'⟫ =
      a * (a' * Gm x 0 0 + b' * Gm x 0 1 + c' * Gm x 0 2) + b * (a' * Gm x 0 1 + b' * Gm x 1 1 + c' * Gm x 1 2) +
        c * (a' * Gm x 0 2 + b' * Gm x 1 2 + c' * Gm x 2 2) := by
  have h : dirv x a b c = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) := rfl
  rw [h]
  simp only [inner_add_left, real_inner_smul_left]
  rw [gA, gB, gC]

private theorem xv_dirv (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = dirv x (oblX0 x v) (oblX2 x v) (oblX6 x v) := coord_eq F v

theorem xv_sub0 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 0 = dirv x (oblX0 x v - 1) (oblX2 x v) (oblX6 x v) := by
  have h := xv_dirv F v
  unfold dirv at h ⊢
  have : x v - x 0 = (x v - x 1) - (x 0 - x 1) := by abel
  rw [this, h]; module

private theorem xv_sub2 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 2 = dirv x (oblX0 x v) (oblX2 x v - 1) (oblX6 x v) := by
  have h := xv_dirv F v
  unfold dirv at h ⊢
  have : x v - x 2 = (x v - x 1) - (x 2 - x 1) := by abel
  rw [this, h]; module

private theorem z_sub0 (x : Fin 7 → ℝ³) : x 2 - x 0 = dirv x (-1) 1 0 := by unfold dirv; module
private theorem A_dirv (x : Fin 7 → ℝ³) : x 0 - x 1 = dirv x 1 0 0 := by unfold dirv; module

private theorem inner_dirv_right (x : Fin 7 → ℝ³) (T : ℝ³) (a b c : ℝ) :
    ⟪T, dirv x a b c⟫ = a * ⟪T, x 0 - x 1⟫ + b * ⟪T, x 2 - x 1⟫ + c * ⟪T, x 6 - x 1⟫ := by
  unfold dirv; simp only [inner_add_right, real_inner_smul_right]

noncomputable def mA (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 0 - x 1⟫
noncomputable def mB (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 2 - x 1⟫
noncomputable def mC (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 6 - x 1⟫

private theorem mdot (x : Fin 7 → ℝ³) (a b c : ℝ) : ⟪x 4 - x 0, dirv x a b c⟫ = a * mA x + b * mB x + c * mC x :=
  inner_dirv_right x _ a b c

private theorem lt3_of {b d1 d2 : ℝ³} {v w : Fin 7}
    (h : LexPos3 ⟪x w - x v, b⟫ ⟪x w - x v, d1⟫ ⟪x w - x v, d2⟫) :
    LexLt3 (zt x b d1 d2 v) (zt x b d1 d2 w) := by
  simp only [inner_sub_left] at h; exact h

/-! facet functionals on `dirv` -/

private theorem f0_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) : ⟪F.N 0, dirv x a b c⟫ = c * F.f 0 (x 6) := by
  rw [fdir, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]; ring

private theorem f1_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) : ⟪F.N 1, dirv x a b c⟫ = b * F.f 1 (x 2) := by
  rw [fdir, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring

private theorem f5_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) : ⟪F.N 5, dirv x a b c⟫ = a * F.f 5 (x 0) := by
  rw [fdir, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring

private theorem f2_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 2, dirv x a b c⟫ = (a + b) * (-F.f 2 (x 1)) + c * (F.f 2 (x 6) - F.f 2 (x 1)) := by
  rw [fdir, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring

theorem f4_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 4, dirv x a b c⟫ = (a + c) * (-F.f 4 (x 1)) + b * (F.f 4 (x 2) - F.f 4 (x 1)) := by
  rw [fdir, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; ring

theorem f8_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 8, dirv x a b c⟫ = a * (F.f 8 (x 0) - F.f 8 (x 1)) + b * (F.f 8 (x 2) - F.f 8 (x 1)) + c * (-F.f 8 (x 1)) := by
  rw [fdir, F.zero 8 6 (by decide)]; ring

private theorem f3_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 3, dirv x a b c⟫ = UV10.fa F 3 * (a + b * Uq F + c * Vq F) := by
  rw [fdir]
  have h1 := Uq_eq F
  have h2 := Vq_eq F
  simp only [UV10.fa, UV10.fb, UV10.fc] at h1 h2 ⊢
  linear_combination (-b) * h1 + (-c) * h2

private theorem f7_dirv (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 7, dirv x a b c⟫ = F.f 7 (x 1) * (omega3 x * a - b - c) := by
  rw [fdir, p3_fac7, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring

theorem facet_rel (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) (hv : v ∈ s0x_S24 t) :
    -F.f t (x 1) = oblX0 x v * UV10.fa F t + oblX2 x v * UV10.fb F t + oblX6 x v * UV10.fc F t := by
  have h := congrArg (fun w : ℝ³ => ⟪F.N t, w⟫) (coord_eq F v)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  rw [F.zero t v hv] at h
  unfold UV10.fa UV10.fb UV10.fc; linarith

private theorem frame3 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v ∈ s0x_S24 3) :
    oblX0 x v + oblX2 x v * Uq F + oblX6 x v * Vq F = 1 := by
  have h := facet_rel F 3 v hv
  have hfa : UV10.fa F 3 = -F.f 3 (x 1) := by unfold UV10.fa; rw [F.zero 3 0 (by decide)]; ring
  have hp := fa3_pos F
  rw [← Uq_eq F, ← Vq_eq F] at h
  apply mul_right_cancel₀ hp.ne'
  linear_combination (-1 : ℝ) * h - hfa

theorem alpha_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    0 < 1 - oblX0 x 4 := by
  have Tt := M4.type24OfFac F
  have e4 := frame3 F 4 (by decide)
  have e3 := frame3 F 3 (by decide)
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have hp := hL.p1
  by_contra h
  push Not at h
  have hU0 : Uq F ≤ 0 := by
    by_contra hh; push Not at hh
    linarith only [mul_pos hb hh, mul_nonneg hc.le hV, e4, h, hb, hh, hc, hV]
  have hV0 : Vq F ≤ 0 := by
    by_contra hh; push Not at hh
    linarith only [e4, h, mul_pos hc hh, mul_nonneg hb.le hU]
  have hU1 : Uq F = 0 := le_antisymm hU0 hU
  have hV1 : Vq F = 0 := le_antisymm hV0 hV
  rw [hU1, hV1] at e3
  linarith

theorem mA_neg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    mA x < 0 := by
  have hα := alpha_pos hL hU hV
  have Tt := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  unfold mA
  rw [xv_sub0 F 4, A_dirv, ddot]
  linarith only [mul_pos hα g00, mul_nonneg hb.le i0, mul_nonneg hc.le j0, hα, g00, hb, i0, hc, j0]

theorem mB_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    0 < mB x := by
  have hl := l0_pos hL
  have hu := u0_pos hL
  have hA := mA_neg hL hU hV
  have z4 := W0_z4 hL
  unfold W0 at z4
  rw [mdot] at z4
  nlinarith only [mul_pos hl (neg_pos.2 hA), z4, hl, hA, hu]

theorem mC_gt_mB {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : mB x < mC x := by
  have hB4 := (Minimality.HB.hB_of_core hL.cr hL.q1 hL.r1).1
  have h := A46b.rho_pos F hL.cr hL.q1 hL.r1 hL.res hB4
  have e : x 2 - x 6 = dirv x 0 1 (-1) := by unfold dirv; module
  rw [e, mdot] at h
  linarith

private theorem Dg5_eq (F : S0xFac 9 s0x_S24 x) :
    Dg5 x = oblX0 x 5 * mA x + (oblX2 x 5 - 1) * mB x + oblX6 x 5 * mC x := by
  unfold Dg5
  rw [xv_sub2 F 5, real_inner_comm (x 4 - x 0), mdot]

theorem W0_n6_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : 0 < ⟪F.N 6, W0 x⟫ := by
  have hl := l0_pos hL
  have hu := u0_pos hL
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hmA := mA_neg hL hU hV
  have hmB := mB_pos hL hU hV
  have hmC := mC_gt_mB hL
  have z4 := W0_z4 hL
  unfold W0 at z4
  rw [mdot] at z4
  have R := facet_rel F 6 5 (by decide)
  have hb6 : UV10.fb F 6 = -F.f 6 (x 1) := by unfold UV10.fb; rw [F.zero 6 2 (by decide)]; ring
  have hκ : 0 < UV10.fb F 6 := by rw [hb6]; linarith [F.neg 6 1 (by decide)]
  have hc0 : 0 ≤ UV10.fc F 6 := by have := hL.j6; rw [F.inner_sub] at this; exact this
  have hc1 : UV10.fc F 6 < UV10.fb F 6 := by unfold UV10.fc; rw [hb6]; linarith [F.neg 6 6 (by decide)]
  have hD := Dg5_eq F
  have R2 : UV10.fb F 6 = oblX0 x 5 * UV10.fa F 6 + oblX2 x 5 * UV10.fb F 6 + oblX6 x 5 * UV10.fc F 6 := by linarith [R, hb6]
  have hW : ⟪F.N 6, W0 x⟫ = l0 x * UV10.fa F 6 + u0 x * UV10.fb F 6 := by
    unfold W0; rw [fdir]; simp only [UV10.fa, UV10.fb]; ring
  have hΦC : mB x * UV10.fc F 6 - UV10.fb F 6 * mC x < 0 := by
    linarith only [mul_lt_mul_of_pos_left hc1 hmB, mul_pos hκ (sub_pos.2 hmC), hc1, hmB, hκ, hmC]
  have hdΦ : oblX0 x 5 * (mB x * UV10.fa F 6 - UV10.fb F 6 * mA x) =
      -UV10.fb F 6 * Dg5 x - oblX6 x 5 * (mB x * UV10.fc F 6 - UV10.fb F 6 * mC x) := by
    linear_combination (-(mB x)) * R2 + (UV10.fb F 6) * hD
  have hpos : 0 < oblX0 x 5 * (mB x * UV10.fa F 6 - UV10.fb F 6 * mA x) := by
    rw [hdΦ]; linarith only [mul_nonneg hκ.le (neg_nonneg.2 hD5), mul_pos hf (neg_pos.2 hΦC), hκ, hD5, hf, hΦC]
  have hΦA : 0 < mB x * UV10.fa F 6 - UV10.fb F 6 * mA x := by
    by_contra hh; push Not at hh
    linarith only [mul_nonneg hd.le (neg_nonneg.2 hh), hpos, hd, hh]
  have key : 0 < mB x * (l0 x * UV10.fa F 6 + u0 x * UV10.fb F 6) := by
    linarith only [mul_pos hl hΦA, mul_nonneg hκ.le z4, hl, hΦA, hκ, z4]
  rw [hW]
  by_contra hh; push Not at hh
  linarith only [mul_nonneg hmB.le (neg_nonneg.2 hh), key, hmB, hh]

private theorem Z_B (x : Fin 7 → ℝ³) : ⟪x 2 - x 0, dirv x 0 1 0⟫ = Gm x 1 1 + -Gm x 0 1 := by
  rw [z_sub0, ddot]; ring

/-! ### three-level rim lemmas -/

theorem rim02346_false3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d1 d2 : ℝ³)
    (f2 : LexPos3 ⟪F.N 2, b⟫ ⟪F.N 2, d1⟫ ⟪F.N 2, d2⟫)
    (f3 : LexPos3 ⟪F.N 3, b⟫ ⟪F.N 3, d1⟫ ⟪F.N 3, d2⟫)
    (f4 : LexPos3 ⟪F.N 4, b⟫ ⟪F.N 4, d1⟫ ⟪F.N 4, d2⟫)
    (f6 : LexPos3 ⟪F.N 6, b⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (g0 : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫))
    (g1 : LexPos3 (-⟪F.N 1, b⟫) (-⟪F.N 1, d1⟫) (-⟪F.N 1, d2⟫))
    (g5 : LexPos3 (-⟪F.N 5, b⟫) (-⟪F.N 5, d1⟫) (-⟪F.N 5, d2⟫))
    (g7 : LexPos3 (-⟪F.N 7, b⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫))
    (g8 : LexPos3 (-⟪F.N 8, b⟫) (-⟪F.N 8, d1⟫) (-⟪F.N 8, d2⟫))
    (z60 : LexPos3 ⟪x 0 - x 6, b⟫ ⟪x 0 - x 6, d1⟫ ⟪x 0 - x 6, d2⟫)
    (z02 : LexPos3 ⟪x 2 - x 0, b⟫ ⟪x 2 - x 0, d1⟫ ⟪x 2 - x 0, d2⟫)
    (z23 : LexPos3 ⟪x 3 - x 2, b⟫ ⟪x 3 - x 2, d1⟫ ⟪x 3 - x 2, d2⟫)
    (z64 : LexPos3 ⟪x 4 - x 6, b⟫ ⟪x 4 - x 6, d1⟫ ⟪x 4 - x 6, d2⟫) : False := by
  have hU : ∀ t ∈ ({2, 3, 4, 6} : Finset (Fin 9)), LP F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [f2, f3, f4, f6]
  have hD : ∀ t ∈ ({0, 1, 5, 7, 8} : Finset (Fin 9)), LN F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [g0, g1, g5, g7, g8]
  exact cr.2.1.1.2.2.2.1 (lexAny_core F b d1 d2 (k := 5) rm02346 (by norm_num) rm02346_inj _ _ rm02346_cyc hU hD
    [[(4,0)], [(0,1)], [(1,2)], [(4,3)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨lt3_of z60, lt3_of z02, lt3_of z23, lt3_of z64⟩)
    rm02346_ok)

theorem rim0234_false3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d1 d2 : ℝ³)
    (f2 : LexPos3 ⟪F.N 2, b⟫ ⟪F.N 2, d1⟫ ⟪F.N 2, d2⟫)
    (f3 : LexPos3 ⟪F.N 3, b⟫ ⟪F.N 3, d1⟫ ⟪F.N 3, d2⟫)
    (f6 : LexPos3 ⟪F.N 6, b⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (g0 : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫))
    (g1 : LexPos3 (-⟪F.N 1, b⟫) (-⟪F.N 1, d1⟫) (-⟪F.N 1, d2⟫))
    (g4 : LexPos3 (-⟪F.N 4, b⟫) (-⟪F.N 4, d1⟫) (-⟪F.N 4, d2⟫))
    (g5 : LexPos3 (-⟪F.N 5, b⟫) (-⟪F.N 5, d1⟫) (-⟪F.N 5, d2⟫))
    (g7 : LexPos3 (-⟪F.N 7, b⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫))
    (g8 : LexPos3 (-⟪F.N 8, b⟫) (-⟪F.N 8, d1⟫) (-⟪F.N 8, d2⟫))
    (z02 : LexPos3 ⟪x 2 - x 0, b⟫ ⟪x 2 - x 0, d1⟫ ⟪x 2 - x 0, d2⟫)
    (z23 : LexPos3 ⟪x 3 - x 2, b⟫ ⟪x 3 - x 2, d1⟫ ⟪x 3 - x 2, d2⟫)
    (z04 : LexPos3 ⟪x 4 - x 0, b⟫ ⟪x 4 - x 0, d1⟫ ⟪x 4 - x 0, d2⟫) : False := by
  have hU : ∀ t ∈ ({2, 3, 6} : Finset (Fin 9)), LP F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    exacts [f2, f3, f6]
  have hD : ∀ t ∈ ({0, 1, 4, 5, 7, 8} : Finset (Fin 9)), LN F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g0, g1, g4, g5, g7, g8]
  exact cr.2.1.1.2.2.2.1 (lexAny_core F b d1 d2 (k := 4) rm0234 (by norm_num) rm0234_inj _ _ rm0234_cyc hU hD
    [[(0,1)], [(1,2)], [(0,3)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨lt3_of z02, lt3_of z23, lt3_of z04⟩)
    rm0234_ok)

theorem rim0236_false3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (b d1 d2 : ℝ³)
    (f2 : LexPos3 ⟪F.N 2, b⟫ ⟪F.N 2, d1⟫ ⟪F.N 2, d2⟫)
    (f3 : LexPos3 ⟪F.N 3, b⟫ ⟪F.N 3, d1⟫ ⟪F.N 3, d2⟫)
    (f4 : LexPos3 ⟪F.N 4, b⟫ ⟪F.N 4, d1⟫ ⟪F.N 4, d2⟫)
    (f6 : LexPos3 ⟪F.N 6, b⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (f8 : LexPos3 ⟪F.N 8, b⟫ ⟪F.N 8, d1⟫ ⟪F.N 8, d2⟫)
    (g0 : LexPos3 (-⟪F.N 0, b⟫) (-⟪F.N 0, d1⟫) (-⟪F.N 0, d2⟫))
    (g1 : LexPos3 (-⟪F.N 1, b⟫) (-⟪F.N 1, d1⟫) (-⟪F.N 1, d2⟫))
    (g5 : LexPos3 (-⟪F.N 5, b⟫) (-⟪F.N 5, d1⟫) (-⟪F.N 5, d2⟫))
    (g7 : LexPos3 (-⟪F.N 7, b⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫))
    (z02 : LexPos3 ⟪x 2 - x 0, b⟫ ⟪x 2 - x 0, d1⟫ ⟪x 2 - x 0, d2⟫)
    (z23 : LexPos3 ⟪x 3 - x 2, b⟫ ⟪x 3 - x 2, d1⟫ ⟪x 3 - x 2, d2⟫) : False := by
  have hU : ∀ t ∈ ({2, 3, 4, 6, 8} : Finset (Fin 9)), LP F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [f2, f3, f4, f6, f8]
  have hD : ∀ t ∈ ({0, 1, 5, 7} : Finset (Fin 9)), LN F b d1 d2 t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [g0, g1, g5, g7]
  exact cr.2.1.1.2.2.2.1 (lexAny_core F b d1 d2 (k := 4) rm0236 (by norm_num) rm0236_inj _ _ rm0236_cyc hU hD
    [[(0,1)], [(1,2)]]
    (by
      simp only [CnfP, AllP, AnyP]
      exact ⟨lt3_of z02, lt3_of z23⟩)
    rm0236_ok)

/-! ### W0 facet signs -/

theorem W0_def (x : Fin 7 → ℝ³) : W0 x = dirv x (l0 x) (u0 x) 0 := rfl

private theorem W0_P2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : 0 < ⟪F.N 2, W0 x⟫ := by
  have hl := l0_pos hL
  have hu := u0_pos hL
  rw [W0_def, f2_dirv]
  nlinarith [mul_pos (add_pos hl hu) (neg_pos.2 (F.neg 2 1 (by decide)))]

private theorem W0_P3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) : 0 < ⟪F.N 3, W0 x⟫ := by
  have hl := l0_pos hL
  have hu := u0_pos hL
  rw [W0_def, f3_dirv]
  exact mul_pos (fa3_pos F) (by linarith only [mul_nonneg hu.le hU, hl, hu, hU])

private theorem W0_N1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 1, W0 x⟫ < 0 := by
  rw [W0_def, f1_dirv]
  exact mul_neg_of_pos_of_neg (u0_pos hL) (F.neg 1 2 (by decide))

private theorem W0_N5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 5, W0 x⟫ < 0 := by
  rw [W0_def, f5_dirv]
  exact mul_neg_of_pos_of_neg (l0_pos hL) (F.neg 5 0 (by decide))

private theorem hV_comb {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (p q : ℝ)
    (hp : 0 ≤ l0 x * p + u0 x * q) :
    0 ≤ (Gm x 1 1 + -Gm x 0 1) * p + (Gm x 0 0 + -Gm x 0 1) * q := by
  have hL0 := L0_pos hL
  have e1 : l0 x * L0 x = Gm x 1 1 + -Gm x 0 1 := by unfold l0; exact div_mul_cancel₀ _ hL0.ne'
  have e2 : u0 x * L0 x = Gm x 0 0 + -Gm x 0 1 := by unfold u0; exact div_mul_cancel₀ _ hL0.ne'
  have : (Gm x 1 1 + -Gm x 0 1) * p + (Gm x 0 0 + -Gm x 0 1) * q = L0 x * (l0 x * p + u0 x * q) := by
    rw [← e1, ← e2]; ring
  rw [this]; exact mul_nonneg hL0.le hp

private theorem row1_W0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : 0 ≤ ⟪F.N 8, W0 x⟫ := by
  by_contra hn8
  push Not at hn8
  have hl := l0_pos hL
  have hu := u0_pos hL
  have h6 := W0_n6_pos hL hU hV hD5
  have z4 := W0_z4 hL
  have z6 := W0_z6_lt hL
  have z3 := W0_z3 hL
  have hmB := mB_pos hL hU hV
  have n7 := W0_n7_lt hL
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have hk4 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have f2 : LexPos3 ⟪F.N 2, W0 x⟫ ⟪F.N 2, dirv x 0 1 0⟫ ⟪F.N 2, dirv x 0 0 1⟫ := Or.inl (W0_P2 hL)
  have f3 : LexPos3 ⟪F.N 3, W0 x⟫ ⟪F.N 3, dirv x 0 1 0⟫ ⟪F.N 3, dirv x 0 0 1⟫ := Or.inl (W0_P3 hL hU)
  have f6 : LexPos3 ⟪F.N 6, W0 x⟫ ⟪F.N 6, dirv x 0 1 0⟫ ⟪F.N 6, dirv x 0 0 1⟫ := Or.inl h6
  have g0 : LexPos3 (-⟪F.N 0, W0 x⟫) (-⟪F.N 0, dirv x 0 1 0⟫) (-⟪F.N 0, dirv x 0 0 1⟫) := by
    refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [W0_def, f0_dirv]; ring
    · rw [f0_dirv]; ring
    · rw [f0_dirv]; linarith [F.neg 0 6 (by decide)]
  have g1 : LexPos3 (-⟪F.N 1, W0 x⟫) (-⟪F.N 1, dirv x 0 1 0⟫) (-⟪F.N 1, dirv x 0 0 1⟫) :=
    Or.inl (neg_pos.2 (W0_N1 hL))
  have g5 : LexPos3 (-⟪F.N 5, W0 x⟫) (-⟪F.N 5, dirv x 0 1 0⟫) (-⟪F.N 5, dirv x 0 0 1⟫) :=
    Or.inl (neg_pos.2 (W0_N5 hL))
  have g7 : LexPos3 (-⟪F.N 7, W0 x⟫) (-⟪F.N 7, dirv x 0 1 0⟫) (-⟪F.N 7, dirv x 0 0 1⟫) :=
    Or.inl (neg_pos.2 n7)
  have g8 : LexPos3 (-⟪F.N 8, W0 x⟫) (-⟪F.N 8, dirv x 0 1 0⟫) (-⟪F.N 8, dirv x 0 0 1⟫) :=
    Or.inl (neg_pos.2 hn8)
  have z60 : LexPos3 ⟪x 0 - x 6, W0 x⟫ ⟪x 0 - x 6, dirv x 0 1 0⟫ ⟪x 0 - x 6, dirv x 0 0 1⟫ := Or.inl z6
  have z02 : LexPos3 ⟪x 2 - x 0, W0 x⟫ ⟪x 2 - x 0, dirv x 0 1 0⟫ ⟪x 2 - x 0, dirv x 0 0 1⟫ :=
    Or.inr ⟨W0_tie hL, Or.inl (by rw [Z_B]; linarith)⟩
  have z23 : LexPos3 ⟪x 3 - x 2, W0 x⟫ ⟪x 3 - x 2, dirv x 0 1 0⟫ ⟪x 3 - x 2, dirv x 0 0 1⟫ := Or.inl z3
  have e64 : ⟪x 4 - x 6, W0 x⟫ = ⟪x 4 - x 0, W0 x⟫ + ⟪x 0 - x 6, W0 x⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have z64 : LexPos3 ⟪x 4 - x 6, W0 x⟫ ⟪x 4 - x 6, dirv x 0 1 0⟫ ⟪x 4 - x 6, dirv x 0 0 1⟫ :=
    Or.inl (by rw [e64]; linarith)
  by_cases h4 : 0 < ⟪F.N 4, W0 x⟫
  · exact rim02346_false3 F hL.cr (W0 x) (dirv x 0 1 0) (dirv x 0 0 1) f2 f3 (Or.inl h4) f6 g0 g1 g5 g7 g8
      z60 z02 z23 z64
  · push Not at h4
    have g4 : LexPos3 (-⟪F.N 4, W0 x⟫) (-⟪F.N 4, dirv x 0 1 0⟫) (-⟪F.N 4, dirv x 0 0 1⟫) := by
      rcases h4.lt_or_eq with h | h
      · exact Or.inl (neg_pos.2 h)
      · refine Or.inr ⟨by rw [h]; ring, Or.inl ?_⟩
        have h' := h
        rw [W0_def, f4_dirv] at h'
        rw [f4_dirv]
        by_contra hh
        push Not at hh
        linarith only [mul_pos hl hk4,
          mul_nonneg hu.le (show 0 ≤ F.f 4 (x 2) - F.f 4 (x 1) by linarith only [hh]), hh, h', hl, hk4,
          hu]
    have z04 : LexPos3 ⟪x 4 - x 0, W0 x⟫ ⟪x 4 - x 0, dirv x 0 1 0⟫ ⟪x 4 - x 0, dirv x 0 0 1⟫ := by
      rcases z4.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, Or.inl (by rw [mdot]; linarith)⟩
    exact rim0234_false3 F hL.cr (W0 x) (dirv x 0 1 0) (dirv x 0 0 1) f2 f3 f6 g0 g1 g4 g5 g7 g8 z02 z23 z04

/-! ### the foot `R*` of the facet-2 normal on the `012` plane -/

noncomputable def lam (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, x 2 - x 0⟫ / L0 x
noncomputable def Rs (x : Fin 7 → ℝ³) : ℝ³ := (x 5 - x 0) - lam x • (x 2 - x 0)

theorem Rs_dirv (F : S0xFac 9 s0x_S24 x) :
    Rs x = dirv x (oblX0 x 5 - 1 + lam x) (oblX2 x 5 - lam x) (oblX6 x 5) := by
  unfold Rs; rw [xv_sub0 F 5, z_sub0]; unfold dirv; module

private theorem ZZ (x : Fin 7 → ℝ³) : ⟪x 2 - x 0, x 2 - x 0⟫ = L0 x := by
  rw [z_sub0, ddot]; unfold L0; ring

theorem NZ (F : S0xFac 9 s0x_S24 x) :
    ⟪x 5 - x 0, x 2 - x 0⟫ = (oblX0 x 5 - 1) * (-Gm x 0 0 + Gm x 0 1) + oblX2 x 5 * (-Gm x 0 1 + Gm x 1 1) +
      oblX6 x 5 * (-Gm x 0 2 + Gm x 1 2) := by
  rw [xv_sub0 F 5, z_sub0, ddot]; ring

private theorem Rs_tie (hL0 : 0 < L0 x) : ⟪x 2 - x 0, Rs x⟫ = 0 := by
  unfold Rs
  rw [inner_sub_right, real_inner_smul_right, ZZ, real_inner_comm (x 5 - x 0) (x 2 - x 0)]
  unfold lam
  rw [div_mul_cancel₀ _ hL0.ne']; ring

theorem lam_ge {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    oblX2 x 5 + oblX6 x 5 + omega3 x * (1 - oblX0 x 5) ≤ (1 + omega3 x) * lam x := by
  have hL0 := L0_pos hL
  obtain ⟨hC5, hA20⟩ := LeafB.a20row hL.cr hL.q1 hL.r1 hL.res
  have hNZ := NZ F
  have hlam : lam x * L0 x = ⟪x 5 - x 0, x 2 - x 0⟫ := by unfold lam; exact div_mul_cancel₀ _ hL0.ne'
  have key : (oblX2 x 5 + oblX6 x 5 + omega3 x * (1 - oblX0 x 5)) * L0 x ≤
      (1 + omega3 x) * ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [hNZ]; unfold L0; linear_combination hA20
  have e2 : (1 + omega3 x) * lam x * L0 x = (1 + omega3 x) * ⟪x 5 - x 0, x 2 - x 0⟫ := by
    rw [mul_assoc, hlam]
  by_contra hh
  push Not at hh
  linarith only [mul_pos hL0 (sub_pos.2 hh), key, e2, hL0, hh]

theorem Rs_tie_gram {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    -1 * ((oblX0 x 5 - 1 + lam x) * Gm x 0 0 + (oblX2 x 5 - lam x) * Gm x 0 1 + oblX6 x 5 * Gm x 0 2) +
      1 * ((oblX0 x 5 - 1 + lam x) * Gm x 0 1 + (oblX2 x 5 - lam x) * Gm x 1 1 + oblX6 x 5 * Gm x 1 2) +
        0 * ((oblX0 x 5 - 1 + lam x) * Gm x 0 2 + (oblX2 x 5 - lam x) * Gm x 1 2 + oblX6 x 5 * Gm x 2 2) = 0 := by
  have h := Rs_tie (x := x) (L0_pos hL)
  rw [Rs_dirv F, z_sub0, ddot] at h
  exact h

theorem Rs_uv {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) :
    0 < oblX0 x 5 - 1 + lam x ∧ 0 < oblX2 x 5 - lam x := by
  have hlg := lam_ge hL
  obtain ⟨hC5, -⟩ := LeafB.a20row hL.cr hL.q1 hL.r1 hL.res
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hL.cr).1
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have htie := Rs_tie_gram hL
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have hwj := A46.cap_first hL.cr hL.q1 hL.r1 e3
  have hgs := (A46b.gram_strict F hL.cr hL.q1 hL.r1).1
  have hu : 0 < oblX0 x 5 - 1 + lam x := by
    by_contra hh
    push Not at hh
    linarith only [mul_nonneg (add_pos one_pos hw).le (neg_nonneg.2 hh), hlg, hC5, hw, hh]
  refine ⟨hu, ?_⟩
  have hs : 0 ≤ omega3 x * (oblX0 x 5 - 1 + lam x) - (oblX2 x 5 - lam x) - oblX6 x 5 := by linarith only [hlg]
  by_contra hv
  push Not at hv
  linarith only [mul_nonneg hf.le k0, mul_nonneg j0 hs,
    mul_pos (show 0 < Gm x 0 0 + -Gm x 0 1 - omega3 x * (-Gm x 0 2) by linarith only [i0, hwj]) hu,
    mul_nonneg (show 0 ≤ (Gm x 1 1 + -Gm x 0 1) - (-Gm x 0 2) by linarith only [hj]) (neg_nonneg.2 hv),
    htie, hf, k0, j0, hs, i0, hwj, hu, hj, hv]

private theorem Rs_N7 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 7, Rs x⟫ ≤ 0 := by
  have hlg := lam_ge hL
  rw [Rs_dirv F, f7_dirv]
  have hs : 0 ≤ omega3 x * (oblX0 x 5 - 1 + lam x) - (oblX2 x 5 - lam x) - oblX6 x 5 := by nlinarith
  have := mul_nonneg (neg_nonneg.2 (F.neg 7 1 (by decide)).le) hs
  nlinarith

theorem Rs_M_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    0 < ⟪x 4 - x 0, Rs x⟫ := by
  obtain ⟨huu, hvv⟩ := Rs_uv hL
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have htie := Rs_tie_gram hL
  have hmB := mB_pos hL hU hV
  have hmC := mC_gt_mB hL
  have z4 := W0_z4 hL
  rw [W0_def, mdot] at z4
  have hmV := hV_comb hL (mA x) (mB x) (by linarith)
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have hgs := (A46b.gram_strict F hL.cr hL.q1 hL.r1).1
  have hh : 0 < Gm x 1 1 + -Gm x 0 1 := by linarith
  rw [Rs_dirv F, mdot]
  have key : (Gm x 1 1 + -Gm x 0 1) * ((oblX0 x 5 - 1 + lam x) * mA x + (oblX2 x 5 - lam x) * mB x + oblX6 x 5 * mC x) =
      (oblX0 x 5 - 1 + lam x) * ((Gm x 1 1 + -Gm x 0 1) * mA x + (Gm x 0 0 + -Gm x 0 1) * mB x) +
        oblX6 x 5 * ((Gm x 1 1 + -Gm x 0 1) * (mC x - mB x) +
          (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) * mB x) := by
    linear_combination (mB x) * htie
  have hJ : 0 < Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2 := by linarith
  have pos : 0 < (Gm x 1 1 + -Gm x 0 1) * ((oblX0 x 5 - 1 + lam x) * mA x + (oblX2 x 5 - lam x) * mB x + oblX6 x 5 * mC x) := by
    rw [key]
    linarith only [mul_nonneg huu.le hmV,
      mul_pos hf (add_pos (mul_pos hh (sub_pos.2 hmC)) (mul_pos hJ hmB)), huu, hmV, hf, hh, hmC, hJ,
      hmB]
  by_contra hh2
  push Not at hh2
  linarith only [mul_nonneg hh.le (neg_nonneg.2 hh2), pos, hh, hh2]

/-! ### row (3): `n4(R*) <= 0` -/

private theorem Rs_N2 {F : S0xFac 9 s0x_S24 x} : ⟪F.N 2, Rs x⟫ = 0 := by
  unfold Rs
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 2 5 (by decide),
    F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  ring

private theorem Rs_N3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    0 < ⟪F.N 3, Rs x⟫ := by
  obtain ⟨huu, hvv⟩ := Rs_uv hL
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  rw [Rs_dirv F, f3_dirv]
  exact mul_pos (fa3_pos F) (by linarith only [mul_nonneg hvv.le hU, mul_nonneg hf.le hV, huu, hvv, hU, hf, hV])

private theorem Rs_N0' (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, Rs x⟫ < 0 := by
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  rw [Rs_dirv F, f0_dirv]
  exact mul_neg_of_pos_of_neg hf (F.neg 0 6 (by decide))

private theorem Rs_N1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 1, Rs x⟫ < 0 := by
  rw [Rs_dirv F, f1_dirv]
  exact mul_neg_of_pos_of_neg (Rs_uv hL).2 (F.neg 1 2 (by decide))

private theorem Rs_N5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) : ⟪F.N 5, Rs x⟫ < 0 := by
  rw [Rs_dirv F, f5_dirv]
  exact mul_neg_of_pos_of_neg (Rs_uv hL).1 (F.neg 5 0 (by decide))

theorem lam_lt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : lam x < 1 := by
  have hM := Rs_M_pos hL hU hV
  rw [Rs_dirv F, mdot] at hM
  have hD := Dg5_eq F
  have hmA := mA_neg hL hU hV
  have hmB := mB_pos hL hU hV
  by_contra hh
  push Not at hh
  linarith only [mul_nonneg (sub_nonneg.2 hh) (show 0 ≤ mB x - mA x by linarith), hmA, hmB,
    hD5, hM, hD, hh]

private theorem Rs_N6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : 0 < ⟪F.N 6, Rs x⟫ := by
  have hlam := lam_lt hL hU hV hD5
  have e : Rs x = (x 5 - x 2) + (1 - lam x) • (x 2 - x 0) := by unfold Rs; module
  rw [e, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 6 5 (by decide),
    F.zero 6 2 (by decide)]
  linarith only [mul_pos (sub_pos.2 hlam) (neg_pos.2 (F.neg 6 0 (by decide)))]

private theorem Rs_N8 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : 0 < ⟪F.N 8, Rs x⟫ := by
  obtain ⟨huu, hvv⟩ := Rs_uv hL
  have hf : 0 < oblX6 x 5 := (M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have htie := Rs_tie_gram hL
  have hn8 := row1_W0 hL hU hV hD5
  rw [W0_def, f8_dirv] at hn8
  have hmV := hV_comb hL (F.f 8 (x 0) - F.f 8 (x 1)) (F.f 8 (x 2) - F.f 8 (x 1)) (by linarith)
  have hb8 : 0 ≤ F.f 8 (x 2) - F.f 8 (x 1) := by have := hL.j8; rw [F.inner_sub] at this; exact this
  have hc8 : 0 < -F.f 8 (x 1) := by linarith [F.neg 8 1 (by decide)]
  have hbc : F.f 8 (x 2) - F.f 8 (x 1) < -F.f 8 (x 1) := by linarith [F.neg 8 2 (by decide)]
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
  have hgs := (A46b.gram_strict F hL.cr hL.q1 hL.r1).1
  have hh : 0 < Gm x 1 1 + -Gm x 0 1 := by linarith
  have hJ : 0 < Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2 := by linarith
  rw [Rs_dirv F, f8_dirv]
  have key : (Gm x 1 1 + -Gm x 0 1) * ((oblX0 x 5 - 1 + lam x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (oblX2 x 5 - lam x) * (F.f 8 (x 2) - F.f 8 (x 1)) + oblX6 x 5 * (-F.f 8 (x 1))) =
      (oblX0 x 5 - 1 + lam x) * ((Gm x 1 1 + -Gm x 0 1) * (F.f 8 (x 0) - F.f 8 (x 1)) +
        (Gm x 0 0 + -Gm x 0 1) * (F.f 8 (x 2) - F.f 8 (x 1))) +
      oblX6 x 5 * ((Gm x 1 1 + -Gm x 0 1) * (-F.f 8 (x 1)) +
        (-Gm x 1 2 - -Gm x 0 2) * (F.f 8 (x 2) - F.f 8 (x 1))) := by
    linear_combination (F.f 8 (x 2) - F.f 8 (x 1)) * htie
  have hq : 0 < (Gm x 1 1 + -Gm x 0 1) * (-F.f 8 (x 1)) +
      (-Gm x 1 2 - -Gm x 0 2) * (F.f 8 (x 2) - F.f 8 (x 1)) := by
    rcases le_total 0 (-Gm x 1 2 - -Gm x 0 2) with hkj | hkj
    · linarith [mul_pos hh hc8, mul_nonneg hkj hb8]
    · linarith [mul_pos hJ hc8, mul_nonneg (neg_nonneg.2 hkj) (sub_pos.2 hbc).le]
  have pos : 0 < (Gm x 1 1 + -Gm x 0 1) * ((oblX0 x 5 - 1 + lam x) * (F.f 8 (x 0) - F.f 8 (x 1)) +
      (oblX2 x 5 - lam x) * (F.f 8 (x 2) - F.f 8 (x 1)) + oblX6 x 5 * (-F.f 8 (x 1))) := by
    rw [key]; exact add_pos_of_nonneg_of_pos (mul_nonneg huu.le hmV) (mul_pos hf hq)
  by_contra hh2
  push Not at hh2
  have := mul_nonneg hh.le (neg_nonneg.2 hh2)
  linarith

private theorem Rs_z23 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F) :
    0 < ⟪x 3 - x 2, Rs x⟫ := by
  have hL0 := L0_pos hL
  have hs := hL.cr.2.2.2.2.1
  have ht := hL.cr.2.2.2.2.2.1
  have hx3 := hL.cr.2.2.2.2.2.2.1
  have hMR := Rs_M_pos hL hU hV
  have hN : x 5 - x 0 = Rs x + lam x • (x 2 - x 0) := by unfold Rs; module
  have e1 : ⟪x 3 - x 2, Rs x⟫ = ⟪x 3 - x 0, Rs x⟫ - ⟪x 2 - x 0, Rs x⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e2 : ⟪x 3 - x 0, Rs x⟫ = s * ⟪x 4 - x 0, Rs x⟫ + t * ⟪x 5 - x 0, Rs x⟫ := by
    rw [hx3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e3 : ⟪x 5 - x 0, Rs x⟫ = ⟪Rs x, Rs x⟫ := by
    rw [hN, inner_add_left, real_inner_smul_left, Rs_tie hL0]; ring
  have hRR : 0 < ⟪Rs x, Rs x⟫ := by
    refine lt_of_le_of_ne real_inner_self_nonneg (fun h => ?_)
    have h0 : Rs x = 0 := inner_self_eq_zero.1 h.symm
    have := Rs_N0' F
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  rw [e1, Rs_tie hL0, e2, e3]
  linarith only [mul_pos hs hMR, mul_pos ht hRR, hs, hMR, ht, hRR]

private theorem row3_Rs {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) (hU : 0 ≤ Uq F) (hV : 0 ≤ Vq F)
    (hD5 : Dg5 x ≤ 0) : ⟪F.N 4, Rs x⟫ ≤ 0 := by
  by_contra h4
  push Not at h4
  have hL0 := L0_pos hL
  have hl := l0_pos hL
  have hu := u0_pos hL
  have n7 := W0_n7_lt hL
  have hB := (Z_B x).symm ▸ (show 0 < Gm x 1 1 + -Gm x 0 1 by
    obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3, hwi, hrow1, hj, hiY, hpq⟩ := A81.ingredients F hL.cr hL.q1 hL.r1
    linarith)
  have f2 : LexPos3 ⟪F.N 2, Rs x⟫ ⟪F.N 2, W0 x⟫ ⟪F.N 2, dirv x 0 1 0⟫ := Or.inr ⟨Rs_N2, Or.inl (W0_P2 hL)⟩
  have f3 : LexPos3 ⟪F.N 3, Rs x⟫ ⟪F.N 3, W0 x⟫ ⟪F.N 3, dirv x 0 1 0⟫ := Or.inl (Rs_N3 hL hU hV)
  have f4 : LexPos3 ⟪F.N 4, Rs x⟫ ⟪F.N 4, W0 x⟫ ⟪F.N 4, dirv x 0 1 0⟫ := Or.inl h4
  have f6 : LexPos3 ⟪F.N 6, Rs x⟫ ⟪F.N 6, W0 x⟫ ⟪F.N 6, dirv x 0 1 0⟫ := Or.inl (Rs_N6 hL hU hV hD5)
  have f8 : LexPos3 ⟪F.N 8, Rs x⟫ ⟪F.N 8, W0 x⟫ ⟪F.N 8, dirv x 0 1 0⟫ := Or.inl (Rs_N8 hL hU hV hD5)
  have g0 : LexPos3 (-⟪F.N 0, Rs x⟫) (-⟪F.N 0, W0 x⟫) (-⟪F.N 0, dirv x 0 1 0⟫) := Or.inl (neg_pos.2 (Rs_N0' F))
  have g1 : LexPos3 (-⟪F.N 1, Rs x⟫) (-⟪F.N 1, W0 x⟫) (-⟪F.N 1, dirv x 0 1 0⟫) := Or.inl (neg_pos.2 (Rs_N1 hL))
  have g5 : LexPos3 (-⟪F.N 5, Rs x⟫) (-⟪F.N 5, W0 x⟫) (-⟪F.N 5, dirv x 0 1 0⟫) := Or.inl (neg_pos.2 (Rs_N5 hL))
  have g7 : LexPos3 (-⟪F.N 7, Rs x⟫) (-⟪F.N 7, W0 x⟫) (-⟪F.N 7, dirv x 0 1 0⟫) := by
    rcases (Rs_N7 hL).lt_or_eq with h | h
    · exact Or.inl (neg_pos.2 h)
    · exact Or.inr ⟨by rw [h]; ring, Or.inl (neg_pos.2 n7)⟩
  have z02 : LexPos3 ⟪x 2 - x 0, Rs x⟫ ⟪x 2 - x 0, W0 x⟫ ⟪x 2 - x 0, dirv x 0 1 0⟫ :=
    Or.inr ⟨Rs_tie hL0, Or.inr ⟨W0_tie hL, hB⟩⟩
  have z23 : LexPos3 ⟪x 3 - x 2, Rs x⟫ ⟪x 3 - x 2, W0 x⟫ ⟪x 3 - x 2, dirv x 0 1 0⟫ := Or.inl (Rs_z23 hL hU hV)
  exact rim0236_false3 F hL.cr (Rs x) (W0 x) (dirv x 0 1 0) f2 f3 f4 f6 f8 g0 g1 g5 g7 z02 z23

/-! ### row (3c): strict `n4(W0) < 0` -/

/-! ### the four rows on `UVCtx` (each needs only `Dg5 <= 0`; no `Dg4 > 0`, no `Ng2 <= Pg`) -/

/-- row (1): `n8(W0) >= 0` (`hI8 + lJ8 >= 0`) -/
theorem row1_uv {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) (hD5 : Dg5 x ≤ 0) :
    0 ≤ ⟪F.N 8, W0 x⟫ := row1_W0 h.1 h.2.2.2.1 h.2.2.2.2 hD5

/-- row (3): `n4(R*) <= 0` -/
theorem row3_uv {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) (hD5 : Dg5 x ≤ 0) :
    ⟪F.N 4, Rs x⟫ ≤ 0 := row3_Rs h.1 h.2.2.2.1 h.2.2.2.2 hD5

end Minimality.LeafB.Tie
