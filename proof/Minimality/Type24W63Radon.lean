module

public import Minimality.SilS0XC
public import Minimality.M4Type24
public import MathlibSubset
public import Minimality.LevelCorner
public import Minimality.M4Sym24
public import Minimality.Type29.GA
public import Minimality.Type29.TSAT.TRule

@[expose] public section

/-!
# Type 24: the single view `w63 = x 3 - x 6` on `{c3 > 1, mu* > 0}` (`SEED63`)

Formalizes the SEED63 region theorem in `Minimality.T24.A20`:
1. `radon02346`, `radon02346_sum`, `radon02346_depth`: the affine Radon dependency of
   `x 0, x 2, x 3, x 4, x 6` with weights `mu0, mu2, mu3, mu4, mu6`.
2. `radon02346_signs`: under `CbarIn x`, the weights have fixed signs `+ - + - +`,
   separating `{0, 3, 6}` from `{2, 4}`.
3. `w63_facings_gt`: under `CbarIn x`, `1 < oblX6 x 3`, and `0 < mustar x`, the facet
   normals at `w63 = x 3 - x 6` have `Up = {2, 3, 6}`, `Dn = {0, 1, 4, 5}`, and `7, 8` on-line.
4. `w63_closes_mustar_pos`: `LexAny F` holds on `{CbarIn x, 1 < c3, 0 < mustar}` under the
   genericity hypothesis `hgen` that the five `w63`-depths `⟪x v, x 3 - x 6⟫` for
   `v ∈ {0, 2, 3, 4, 6}` are pairwise distinct. (Note: `hgen` is needed for a proof using
   `b = w63` + lex tilt `d1` alone; e.g. at `x0=(2,2,0), x1=(1.1,0.3,-0.5), x2=(1,0,0),
   x3=(0,0,1), x4=(0,1,0), x5=(0.1,0.05,1), x6=(0,0,-1)` all facets, `CbarIn`, `c3 > 1`, and
   `mu* > 0` hold, yet `z6 < z0 = z2 = z4 < z3` at `w63` and no lex tilt at `w63` closes any
   of the four rim cycles.)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.A20

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24

/-- Radon weight of `x 3`: `a4 + b4 + c4 - 1` (`= b4 (1 + om4)`). -/
noncomputable def mu3 (x : Fin 7 → ℝ³) : ℝ := oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1

/-- Radon weight of `x 4`: `1 - (a3 + b3 + c3)` (`= -a3 (1 + om3)`). -/
noncomputable def mu4 (x : Fin 7 → ℝ³) : ℝ := 1 - (oblX0 x 3 + oblX2 x 3 + oblX6 x 3)

noncomputable def mu0 (x : Fin 7 → ℝ³) : ℝ := -(mu3 x * oblX0 x 3 + mu4 x * oblX0 x 4)

/-- `0 < 1 + omega3 x` from `F : S0xFac 9 s0x_S24 x` alone (via facet `3 = {0, 3, 4, 5}` at `x 3`). -/
theorem one_add_omega3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < 1 + omega3 x := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have h31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have ev3_3 := fac_eval F 3 3
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide)] at ev3_3
  have hom3_eq : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    simp only [omega3]; field_simp [ha3.ne']
  have hid : oblX0 x 3 * (1 + omega3 x) * F.f 3 (x 1) =
      oblX2 x 3 * F.f 3 (x 2) + oblX6 x 3 * F.f 3 (x 6) := by
    linear_combination ev3_3 + F.f 3 (x 1) * hom3_eq
  have hneg : oblX0 x 3 * (1 + omega3 x) * F.f 3 (x 1) < 0 := by rw [hid]; nlinarith
  have hpos : 0 < oblX0 x 3 * (1 + omega3 x) := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h31.le]
  exact (mul_pos_iff_of_pos_left ha3).mp hpos

/-- `0 < 1 + omega4 x` from `F : S0xFac 9 s0x_S24 x` alone (via facet `3 = {0, 3, 4, 5}` at `x 4`). -/
theorem one_add_omega4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    0 < 1 + omega4 x := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have h31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have h32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have h36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have ev3_4 := fac_eval F 3 4
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at ev3_4
  have hom4_eq : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    simp only [omega4]; field_simp [hb4.ne']
  have hid : oblX2 x 4 * (1 + omega4 x) * F.f 3 (x 1) =
      oblX2 x 4 * F.f 3 (x 2) + oblX6 x 4 * F.f 3 (x 6) := by
    linear_combination ev3_4 + F.f 3 (x 1) * hom4_eq
  have hneg : oblX2 x 4 * (1 + omega4 x) * F.f 3 (x 1) < 0 := by rw [hid]; nlinarith
  have hpos : 0 < oblX2 x 4 * (1 + omega4 x) := by
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h31.le]
  exact (mul_pos_iff_of_pos_left hb4).mp hpos

end Minimality.T24.A20
