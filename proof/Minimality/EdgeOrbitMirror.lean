module

public import Minimality.EdgeOrbit
public import Minimality.A20OrbitMirror
public import Minimality.Sym24Transport
public import Minimality.M4Sym24
public import Minimality.RDispatch24

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.Split
open Minimality.T24.Kenobi Minimality.H24K.SAT Minimality.LexCell Minimality.A584
open Minimality.T24.Sym Minimality.EdgeOrbit Minimality.T24

namespace Minimality.EdgeOrbitMirror

variable {x : Fin 7 → ℝ³}

/-- the mirrored letter `V` at the original point -/
noncomputable def VVm (x : Fin 7 → ℝ³) : ℝ :=
  (1 - oblX0 x 4) * oblX2 x 5 - (1 - oblX0 x 5) * oblX2 x 4

theorem VV_pi24 (x : Fin 7 → ℝ³) : VV (x ∘ pi24) = VVm x := by
  unfold VV VVm
  simp only [oblX0_comp_pi24, oblX6_comp_pi24, pi24_4, pi24_5]

/-- **(1)** the edge-orbit closer from the mirrored hypotheses, stated at the original point
(`x4 <-> x5`, `x2 <-> x6`, `s <-> t`; view `N = x4 - x0`). -/
theorem edge_orbit_any_mirror (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (ht1 : t < 1)
    (hst : 0 < s + t - 1)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hd : oblX0 x 4 < 1) (hω : 0 < omega3 x) (he : 0 < oblX6 x 4) (hf : 0 < oblX2 x 4)
    (hV : 0 < VVm x) (hFV : 1 - oblX0 x 4 < oblX2 x 4 + VVm x)
    (hE : ⟪x 1, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫) (hB : ⟪x 1, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫)
    (h64 : ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫) (h40 : ⟪x 0, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫)
    (h5 : ⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ ∨ ⟪x 6, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  have hM' : (x ∘ pi24) 3 - (x ∘ pi24) 0 = t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) +
      s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    simp only [Function.comp_apply, pi24_0, pi24_3, pi24_4, pi24_5]
    rw [hM, add_comm]
  have := edge_orbit_any (sym24 F) (s := t) (t := s) ht hs ht1 (by linarith) hM'
    (by simpa [oblX0_comp_pi24] using hd) (by rw [omega3_comp_pi24]; exact hω)
    (by simpa [oblX2_comp_pi24] using he) (by simpa [oblX6_comp_pi24] using hf)
    (by rw [VV_pi24]; exact hV)
    (by rw [VV_pi24]; simpa [oblX0_comp_pi24, oblX6_comp_pi24] using hFV)
    (by simpa using hE) (by simpa using hB) (by simpa using h64) (by simpa using h40)
    (by simpa using h5)
  rcases this with h | h
  · exact Or.inl (lexAny_sym F h)
  · exact Or.inr (splitAny24_sym F h)



/-! ### (2) discharge lemmas -/

theorem apex_x2_pos (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : v ∉ ({0, 1, 6} : Finset (Fin 7))) :
    0 < oblX2 x v := (Minimality.T24.M4.type24OfFac F).X2_pos hv

theorem apex_x6_pos (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : v ∉ ({0, 1, 2} : Finset (Fin 7))) :
    0 < oblX6 x v := (Minimality.T24.M4.type24OfFac F).X6_pos hv

/-- `omega3 > 0` from `CbarIn`. -/
theorem omega3_pos_of_cbar (hC : CbarIn x) : 0 < omega3 x := hC.1

/-- **`F > 0`**: `<x1 - x0, xv - x0> > 0` for an apex with `oblX0 xv < 1`, `X2, X6 > 0`, from `OB1`. -/
theorem apex_inner_pos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {v : Fin 7} (hv : oblX0 x v < 1)
    (hb : 0 < oblX2 x v) (hc : 0 < oblX6 x v) : 0 < ⟪x 1 - x 0, x v - x 0⟫ := by
  have T := Minimality.T24.M4.type24OfFac F
  have hrep : x v - x 0 = (oblX0 x v - 1) • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) +
      oblX6 x v • (x 6 - x 1) := by
    have h1 := T.rep v
    have h2 := T.rep 0
    rw [T.oblX0_zero', Type24.oblX2_zero' (x := x), Type24.oblX6_zero (x := x)] at h2
    calc x v - x 0 = (x 1 + oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1)) -
          (x 1 + (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1)) := by
          rw [← h1, ← h2]
      _ = _ := by module
  have hx := Minimality.H24.SAT.inj_of_fac F
  have h01 : (x 0 - x 1) ≠ 0 := sub_ne_zero.2 (hx.ne (by decide))
  have pos := real_inner_self_pos.2 h01
  have o1 := hO.1
  have o2 := hO.2.1
  have e : x 1 - x 0 = -(x 0 - x 1) := by abel
  rw [e, hrep, inner_neg_left, inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_pos (sub_pos.2 hv) pos, mul_nonneg hb.le (neg_nonneg.2 o1),
    mul_nonneg hc.le (neg_nonneg.2 o2)]

/-- **`z0 < zw`** (`w = x4` or `x5`) from `F > 0`, `z1 < zm < zw` (`m = x6` or `x2`) (no `D >= 0` needed). -/
theorem z0_lt_of_rows {N : ℝ³} {w m : ℝ³} (hF : 0 < ⟪x 1 - x 0, N⟫) (hB : ⟪x 1, N⟫ < ⟪m, N⟫)
    (h64 : ⟪m, N⟫ < ⟪w, N⟫) : ⟪x 0, N⟫ < ⟪w, N⟫ := by
  rw [inner_sub_left] at hF
  linarith

/-! ### (3) combined statement -/

/-- Orientation A (`N = x5 - x0`): the non-metric region facts and depth rows (no `z0 < z4`). -/
def OrientA (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  s < 1 ∧ oblX0 x 5 < 1 ∧ 0 < VV x ∧ 1 - oblX0 x 5 < oblX6 x 5 + VV x ∧
  ⟪x 1, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ ∧
  ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ ∧
  (⟪x 4, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫)

/-- Orientation B (`N = x4 - x0`), the mirror of `OrientA`. -/
def OrientB (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  t < 1 ∧ oblX0 x 4 < 1 ∧ 0 < VVm x ∧ 1 - oblX0 x 4 < oblX2 x 4 + VVm x ∧
  ⟪x 1, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ ∧ ⟪x 1, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ ∧
  ⟪x 2, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ ∧
  (⟪x 5, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫ ∨ ⟪x 6, x 4 - x 0⟫ < ⟪x 4, x 4 - x 0⟫)

theorem edge_orbit_orientA (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : OrientA x s) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  obtain ⟨hs1, hd, hV, hFV, hE, hB, h64, h5⟩ := h
  have he := apex_x2_pos F (v := 5) (by decide)
  have hf := apex_x6_pos F (v := 5) (by decide)
  have hF := apex_inner_pos F hO hd he hf
  exact edge_orbit_any F hs ht hs1 (by linarith) hM hd hC.1 he hf hV hFV hE hB h64
    (z0_lt_of_rows hF hB h64) h5

theorem edge_orbit_orientB (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : OrientB x t) :
    Gen.LexAny F ∨ Gen.SplitAny F := by
  obtain ⟨ht1, hd, hV, hFV, hE, hB, h64, h5⟩ := h
  have he := apex_x6_pos F (v := 4) (by decide)
  have hf := apex_x2_pos F (v := 4) (by decide)
  have hF := apex_inner_pos F hO hd hf he
  exact edge_orbit_any_mirror F hs ht ht1 (by linarith) hM hd hC.1 he hf hV hFV hE hB h64
    (z0_lt_of_rows hF hB h64) h5

/-- **(3)** Cell-1 hypotheses (`OB1`, `CbarIn`, Lemma-M decomposition) and the region facts and depth
rows in either orientation give `LexAny ∨ SplitAny`. -/
theorem cell1_edge_orbit (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hM : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : OrientA x s ∨ OrientB x t) :
    Gen.LexAny F ∨ Gen.SplitAny F :=
  h.elim (edge_orbit_orientA F hO hC hs ht hst hM) (edge_orbit_orientB F hO hC hs ht hst hM)

end Minimality.EdgeOrbitMirror
