module

public import Minimality.Cell3
public import Minimality.Cell2CrownA
public import Minimality.Type24VVFree
public import Minimality.E9Lex
public import Minimality.E1Endpoint
public import Minimality.ChainTails3
public import Minimality.G13Q
public import Minimality.Type24WallFoot126
public import Minimality.Type24BeltCell
public import Minimality.Chamber24
public import Minimality.G13Corner3
public import Minimality.G13TieC
public import Minimality.G13Final
public import Minimality.G13Tie
public import Minimality.BoxV012
public import Minimality.G10Corner
public import Minimality.FootView012b
public import Minimality.G10Core3
public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.TailWire
public import Minimality.Type24Chamber
public import Minimality.Type24ViewGen
public import Minimality.RCell24
public import Minimality.ViewP

@[expose] public section

set_option autoImplicit false

/-!
# A8: the G11b branch is empty on `CoreRestDomain`

* `crown_le`: for `r = oblX6 x 3 ≤ 1`, the 4-rim `0-2-6-4` depths at `u = capView x 1 ω3 0` are a crown
  (copy of `Cell1Wire.e9p_fail` for `r < 1`; the new endpoint `r = 1` is the lex view `x3 - x6, x3 - x2, x2 - x0`
  on `VVFree.cV`).
* `not_crown26`: the crown `z2, z4 ≤ z6` is impossible (OB1, CbarIn; no `r` hypothesis).
* `n7V_nonpos`: `CoreRestDomain`, `r ≤ 1` ⟹ `⟪N7, V012⟫ ≤ 0`.
-/

namespace Minimality.A8

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.LexCell
  Minimality.T24.Sym Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close

open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-- `f2` at `capView x 1 o 0` (copy of `Cell1Wire.f2_capv`). -/
private theorem f2_capv (F : S0xFac 9 s0x_S24 x) (o : ℝ) :
    ⟪F.N 2, capView x 1 o 0⟫ = -(1 + o) * F.f 2 (x 1) := by
  rw [T24.Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring

/-- `r < 1` half: copy of `Cell1Wire.e9p_fail` (Cell1Wire is not a module). -/
private theorem crown_lt (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (h34 : 1 < omega3 x * omega4 x) (hr : oblX6 x 3 < 1) :
    (⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫) ∨
    (⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫) := by
  have T := T24.M4.type24OfFac F
  set cv := capView x 1 (omega3 x) 0 with hcv
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have h1r : 0 < 1 - oblX6 x 3 := by linarith
  set t := oblX6 x 3 / (1 - oblX6 x 3) with ht_def
  have ht : 0 < t := div_pos hr0 h1r
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  have key : (1 - oblX6 x 3) • ((x 3 - x 2) + t • (x 3 - x 6)) = oblX0 x 3 • cv := by
    have htr : (1 - oblX6 x 3) * t = oblX6 x 3 := by rw [ht_def]; field_simp
    rw [smul_add, smul_smul, htr, hcv, capView, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      hw, T.rep 3]
    module
  set κ := oblX0 x 3 / (1 - oblX6 x 3) with hκ
  have hκp : 0 < κ := div_pos hp h1r
  have hbv : (x 3 - x 2) + t • (x 3 - x 6) = κ • cv := by
    rw [hκ, div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ h1r.ne', one_smul]
  have sc : ∀ y : ℝ³, ⟪y, (x 3 - x 2) + t • (x 3 - x 6)⟫ = κ * ⟪y, cv⟫ := fun y => by
    rw [hbv, real_inner_smul_right]
  have le_iff : ∀ i j : Fin 7, ⟪x i, (x 3 - x 2) + t • (x 3 - x 6)⟫ ≤ ⟪x j, (x 3 - x 2) + t • (x 3 - x 6)⟫ ↔
      ⟪x i, cv⟫ ≤ ⟪x j, cv⟫ := fun i j => by
    rw [sc, sc]; exact mul_le_mul_iff_of_pos_left hκp
  have n0 : ⟪F.N 0, (x 3 - x 2) + t • (x 3 - x 6)⟫ = 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.zero 0 2 (by decide)]; ring
  have n1 : ⟪F.N 1, (x 3 - x 2) + t • (x 3 - x 6)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide),
      F.zero 1 6 (by decide)]
    have := F.neg 1 2 (by decide)
    have : omega3 x * F.f 1 (x 2) < 0 := mul_neg_of_pos_of_neg h3 this
    nlinarith only [hκp, this]
  have n4 : ⟪F.N 4, (x 3 - x 2) + t • (x 3 - x 6)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide), WallFoot126.f4_rel F]
    have := F.neg 4 1 (by decide)
    have : 0 < (omega3 x * omega4 x - 1) * -F.f 4 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith only [hκp, this]
  have n2 : 0 < ⟪F.N 2, (x 3 - x 2) + t • (x 3 - x 6)⟫ := by
    rw [sc, hcv, f2_capv]
    have := F.neg 2 1 (by decide)
    have : 0 < (1 + omega3 x) * -F.f 2 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith only [hκp, this]
  by_contra hcon
  simp only [not_or] at hcon
  refine hL (E9Lex.lexAny_of_e9_mirror F t ht _ rfl n0 n1 n4 n2 ?_ ?_)
  · simp only [le_iff]; exact hcon.1
  · simp only [le_iff]; exact hcon.2

/-- At `r = 1`: `x3 - x6 = p • u`. -/
private theorem b_eq_pu (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 = 1) :
    x 3 - x 6 = oblX0 x 3 • capView x 1 (omega3 x) 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  rw [hr] at hw
  rw [capView, smul_add, smul_add, smul_smul, smul_smul, hw, T.rep 3, hr]
  module

/-- **The endpoint `r = 1`**: the crown at `u`, from the lex view `(x3 - x6, x3 - x2, x2 - x0)` on the
4-rim `cV = 0-2-6-4` with up set `{2,3,6,7,8}` and down set `{0,1,4,5}`. -/
private theorem crown_eq (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (hr : oblX6 x 3 = 1) :
    (⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫) ∨
    (⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫) := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  set cv := capView x 1 (omega3 x) 0 with hcv
  set b := x 3 - x 6 with hb
  have hbu : b = oblX0 x 3 • cv := b_eq_pu F hr
  have sc : ∀ y : ℝ³, ⟪y, b⟫ = oblX0 x 3 * ⟪y, cv⟫ := fun y => by rw [hbu, real_inner_smul_right]
  have le_iff : ∀ i j : Fin 7, ⟪x i, b⟫ ≤ ⟪x j, b⟫ ↔ ⟪x i, cv⟫ ≤ ⟪x j, cv⟫ := fun i j => by
    rw [sc, sc]; exact mul_le_mul_iff_of_pos_left hp
  -- facet signs at `b`
  have n0 : ⟪F.N 0, b⟫ = 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide),
      F.zero 0 2 (by decide)]; ring
  have n1 : ⟪F.N 1, b⟫ < 0 := by
    rw [hb, F.inner_sub, F.zero 1 6 (by decide), sub_zero]; exact F.neg 1 3 (by decide)
  have n2 : 0 < ⟪F.N 2, b⟫ := by
    rw [sc, hcv, f2_capv]
    have := F.neg 2 1 (by decide)
    have : 0 < (1 + omega3 x) * -F.f 2 (x 1) := mul_pos (by linarith) (by linarith)
    linarith only [mul_pos hp this]
  have n3 : 0 < ⟪F.N 3, b⟫ := by
    rw [hb, F.inner_sub, F.zero 3 3 (by decide), zero_sub, neg_pos]; exact F.neg 3 6 (by decide)
  have n4 : ⟪F.N 4, b⟫ < 0 := by
    rw [hb, F.inner_sub, F.zero 4 6 (by decide), sub_zero]; exact F.neg 4 3 (by decide)
  have n5 : ⟪F.N 5, b⟫ < 0 := by
    rw [hb, F.inner_sub, F.zero 5 6 (by decide), sub_zero]; exact F.neg 5 3 (by decide)
  have n6 : 0 < ⟪F.N 6, b⟫ := by
    rw [hb, F.inner_sub, F.zero 6 3 (by decide), zero_sub, neg_pos]; exact F.neg 6 6 (by decide)
  have n7 : ⟪F.N 7, b⟫ = 0 := by
    rw [hb, F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_self]
  have n8 : ⟪F.N 8, b⟫ = 0 := by
    rw [hb, F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_self]
  -- tilt `d1 = x3 - x2`
  have d0 : ⟪F.N 0, x 3 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]; exact F.neg 0 3 (by decide)
  have d7 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_self]
  have d8 : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub, neg_pos]; exact F.neg 8 2 (by decide)
  -- tilt `d2 = x2 - x0`
  have e7 : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub, neg_pos]; exact F.neg 7 0 (by decide)
  by_contra hcon
  simp only [not_or] at hcon
  have hA : ¬ (⟪x 2, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 2, b⟫ ≤ ⟪x 6, b⟫ ∧ ⟪x 4, b⟫ ≤ ⟪x 0, b⟫ ∧ ⟪x 4, b⟫ ≤ ⟪x 6, b⟫) := by
    simp only [le_iff]; exact hcon.1
  have hB : ¬ (⟪x 0, b⟫ ≤ ⟪x 2, b⟫ ∧ ⟪x 0, b⟫ ≤ ⟪x 4, b⟫ ∧ ⟪x 6, b⟫ ≤ ⟪x 2, b⟫ ∧ ⟪x 6, b⟫ ≤ ⟪x 4, b⟫) := by
    simp only [le_iff]; exact hcon.2
  have hrob : RobUni (fun i => ⟪x (VVFree.cV i), b⟫) :=
    E1Endpoint.robUni_four_of_pairs (by simpa [VVFree.cV] using hA) (by simpa [VVFree.cV] using hB)
  refine hL (VVFree.lexAny_of_lexView F (by norm_num) VVFree.cV_inj VVFree.cV_cyc b (x 3 - x 2) (x 2 - x 0)
    ?_ ?_ hrob)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl n2
    · exact Or.inl n3
    · exact Or.inl n6
    · exact Or.inr ⟨n7, Or.inr ⟨d7, e7⟩⟩
    · exact Or.inr ⟨n8, Or.inl d8⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨by rw [n0, neg_zero], Or.inl (by linarith)⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)

/-- The crown for `r ≤ 1`. -/
theorem crown_le (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
    (h34 : 1 < omega3 x * omega4 x) (hr : oblX6 x 3 ≤ 1) :
    (⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 0, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫) ∨
    (⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 6, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫) := by
  rcases lt_or_eq_of_le hr with h | h
  · exact crown_lt F hL h3 h34 h
  · exact crown_eq F hL h3 h

/-- **No `z2, z4 ≤ z6` crown at `u`** (OB1 and CbarIn only, any `r`). -/
theorem not_crown26 (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h3 : 0 < omega3 x)
    (h34 : 1 < omega3 x * omega4 x)
    (h26 : ⟪x 2, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫)
    (h46 : ⟪x 4, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 6, capView x 1 (omega3 x) 0⟫) : False := by
  have T := T24.M4.type24OfFac F
  have ha : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hw4 : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by
    have := hb.ne'; unfold omega4; field_simp
  set u := capView x 1 (omega3 x) 0 with hu
  set w := omega3 x with hw
  set a := oblX0 x 4
  set b := oblX2 x 4
  set c := oblX6 x 4
  have d4 := C2E9.depth_rel F u 4
  have eu : u = (x 0 - x 1) + w • (x 2 - x 1) := by rw [hu, capView]; module
  have huu : ⟪u, u⟫ = (⟪x 0, u⟫ - ⟪x 1, u⟫) + w * (⟪x 2, u⟫ - ⟪x 1, u⟫) := by
    have e := congrArg (fun v => ⟪v, u⟫) eu
    simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at e
    linarith
  have hne : u ≠ 0 := by
    intro h0
    have := f2_capv F w
    rw [← hu, h0, inner_zero_right] at this
    have h2 := F.neg 2 1 (by decide)
    nlinarith only [h3, this, h2]
  have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hne
  have hz6 : ⟪x 6, u⟫ - ⟪x 1, u⟫ ≤ 0 := by
    have e : ⟪x 6, u⟫ - ⟪x 1, u⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ + w * ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rw [← inner_sub_left, eu, inner_add_right, real_inner_smul_right,
        real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1)]
    rw [e]
    have := mul_nonpos_of_nonneg_of_nonpos h3.le hO.2.2
    linarith [hO.2.1]
  -- `x4` strictly off facet 7 (236): `b + c - 1 < a w`
  have hf7 : b + c - 1 < a * w := by
    have ev := T24.M4.fac_eval F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), T24.Belt.f7_rel F] at ev
    have hn := F.neg 7 4 (by decide)
    have hk := F.neg 7 1 (by decide)
    have : F.f 7 (x 1) * (1 + a * w - b - c) < 0 := by rw [ev] at hn; linarith
    by_contra hh
    linarith only [ev, hn, mul_nonneg_of_nonpos_of_nonpos hk.le (show 1 + a * w - b - c ≤ 0 by linarith)]
  -- `w w4 > 1`: `b < w (a + c - 1)`
  have hww : b < w * (a + c - 1) := by
    rw [← hw4]; linarith only [mul_lt_mul_of_pos_left h34 hb]
  have hbaw : b < a * w := by
    by_contra hh
    push Not at hh
    have hc1 : c < 1 := by linarith
    linarith only [hww, hh, mul_pos h3 (show 0 < 1 - c by linarith)]
  have e46 : (⟪x 4, u⟫ - ⟪x 1, u⟫) - (⟪x 6, u⟫ - ⟪x 1, u⟫) = a * ⟪u, u⟫ +
      (b - a * w) * ((⟪x 2, u⟫ - ⟪x 1, u⟫) - (⟪x 6, u⟫ - ⟪x 1, u⟫)) +
      (b + c - 1 - a * w) * (⟪x 6, u⟫ - ⟪x 1, u⟫) := by
    rw [d4, huu]; ring
  have t1 : 0 ≤ (b - a * w) * ((⟪x 2, u⟫ - ⟪x 1, u⟫) - (⟪x 6, u⟫ - ⟪x 1, u⟫)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have t2 : 0 ≤ (b + c - 1 - a * w) * (⟪x 6, u⟫ - ⟪x 1, u⟫) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hz6
  have t0 : 0 < a * ⟪u, u⟫ := mul_pos ha hpos
  linarith

/-- `Yf x 3 2 = oblX6 x 3`. -/
theorem yf32_eq (F : S0xFac 9 s0x_S24 x) : Yf x 3 2 = oblX6 x 3 := by
  have hob := T24.TailCerts.frameY_eq_obl (T24.TailCerts.frameE_det_ne_of_fac F) 3
  simp [Yf, hob]

/-- `CoreRestDomain`, `r ≤ 1` ⟹ `z0 ≤ z2` at `u` and `z0 ≤ z4`. -/
theorem z0_le_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) :
    ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have h34 := ChainTails3.omega34_gt_one hC
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  rw [yf32_eq F] at hr
  rcases crown_le F hL hC.1 h34 hr with h | h
  · exact (not_crown26 F hCR.1 hC.1 h34 h.2.1 h.2.2.2).elim
  · exact ⟨h.1, h.2.1⟩

/-- `CoreRestDomain`, `r ≤ 1` ⟹ `⟪N7, V012⟫ ≤ 0` (endpoint `r = 1` included). -/
theorem n7V_nonpos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : ⟪F.N 7, V012 x⟫ ≤ 0 :=
  (C2CrownA.n7_V012_nonpos_iff F).2 (z0_le_of_r_le hCR hr).1

/-! ### Package (2): `C → r ≤ 1 → L1 ∧ 1 ≤ h4 ∧ 1 < h3 ∧ 1 < h5` -/

/-- `CoreRestDomain` ⟹ `⟪N4, V012⟫ ≤ 0` (via `G13b1` and `G13Tie.here2`). -/
theorem n4V_nonpos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ⟪F.N 4, V012 x⟫ ≤ 0 := by
  by_contra h
  push Not at h
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hch := T24.chamber24_of_hole hCR
  have h7 := G13Corner3Proof.n7_neg_of_n4_pos F hch hCR.1 h
  have hb : G13Assembly2.G13b1 x F := ⟨h, h7⟩
  exact G13Tie.here2 hCR hb (G13TieCProof.g13TieC_core F hCR hR hb)
    (G13FinalProof.g13Props_of_b1 F hCR hR hb) hR

/-- `CoreRestDomain`, `r ≤ 1` ⟹ `BoxL1`. -/
theorem boxL1_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : BoxL1 x F :=
  ⟨n4V_nonpos hCR, n7V_nonpos hCR hr⟩

/-- `CoreRestDomain`, `r ≤ 1` ⟹ `1 ≤ h4` (strict `N7` sign: `BoxV012Proof.h4_ge_one`; tie `N7·V = 0`:
`V = A u` and `z0 ≤ z4`). -/
private theorem h4_ge_one_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : 1 ≤ h012 x 4 := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  rcases (n7V_nonpos hCR hr).lt_or_eq with h | h
  · exact BoxV012Proof.h4_ge_one F hCR hR (n4V_nonpos hCR) (Or.inl h)
  · have hz := z0_le_of_r_le hCR hr
    have e7 := C2CrownA.n7_V012_eq_bE9 F
    rw [h] at e7
    have hk := F.neg 7 1 (by decide)
    have hz02 : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ = 0 := by
      rcases mul_eq_zero.1 e7.symm with h' | h'
      · exact absurd h' hk.ne
      · exact h'
    obtain ⟨hA, hB, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
    have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
    have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
    have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
    have hu : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ =
        omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
      rw [← inner_sub_left, g00, g01, g11]
      simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero, inner_sub_left, inner_sub_right,
        inner_add_right, real_inner_smul_right, real_inner_comm]
      ring
    have hBw : Gm x 0 0 - Gm x 0 1 = omega3 x * (Gm x 1 1 - Gm x 0 1) := by linarith
    have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • capView x 1 (omega3 x) 0 := by
      rw [V012_eq, hBw, capView]; module
    have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
    obtain ⟨h0, -, -⟩ := FootView012b.h012_026 F hMpos.ne'
    rw [h012_eq_def] at h0 ⊢
    rw [div_eq_one_iff_eq hMpos.ne'] at h0
    have hle : ⟪x 0 - x 1, V012 x⟫ ≤ ⟪x 4 - x 1, V012 x⟫ := by
      rw [hV, real_inner_smul_right, real_inner_smul_right]
      apply mul_le_mul_of_nonneg_left _ hA.le
      simp only [inner_sub_left]; linarith [hz.2]
    rw [le_div_iff₀ hMpos]; linarith

/-- **The package `pkg2`**: `C → r ≤ 1 → L1 ∧ 1 ≤ h4 ∧ 1 < h3 ∧ 1 < h5`. -/
theorem pkg2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) :
    BoxL1 x F ∧ 1 ≤ h012 x 4 ∧ 1 < h012 x 3 ∧ 1 < h012 x 5 := by
  have h4 := h4_ge_one_of_r_le hCR hr
  have h3 := BoxV012Proof.h3_gt_one F hCR h4
  exact ⟨boxL1_of_r_le hCR hr, h4, h3, G10Corner.h5_gt_one_of_h3 F hCR h3.le⟩

end Minimality.A8
