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
public import Minimality.ChainTails4
public import Minimality.ChainTails2
public import Minimality.MirrorSym
public import Minimality.G10Core5
public import Minimality.G10Core3
public import Minimality.FootView126
public import Minimality.FootView025
public import Minimality.G12Letter
public import Minimality.G12CellSplitW
public import Minimality.G12CellCApex0
public import Minimality.G12Dichotomy
public import Minimality.G13Corner7
public import Minimality.G13Corner8
public import Minimality.G13Kill
public import Minimality.G13MixLetterOK
public import Minimality.G13Corner4
public import Minimality.G13Corner6
public import Minimality.W7Circle
public import Minimality.W7Mid
public import Minimality.G10Core2
public import Minimality.TailLam2Neg
public import Minimality.TailSplit
public import Minimality.TailWire
public import Minimality.TailK2Wire
public import Minimality.TailClassALits
public import Minimality.TailTies
public import Minimality.Type24Chamber
public import Minimality.TriView246
public import Minimality.Type24ViewCell
public import Minimality.RCell24
public import Minimality.ViewP
public import Minimality.ResidueRWindow
public import Minimality.G10Cells2
public import Minimality.G12CellC
public import Minimality.G12CellC2

@[expose] public section

set_option autoImplicit false

/-!
# A8 (Astra, w727/astraA8.md) section 1: the G11b branch is empty on `CoreRestDomain`

* `crown_le`: for `r = oblX6 x 3 ≤ 1`, the 4-rim `0-2-6-4` depths at `u = capView x 1 ω3 0` are a crown
  (copy of `Cell1Wire.e9p_fail` for `r < 1`; the new endpoint `r = 1` is the lex view `x3 - x6, x3 - x2, x2 - x0`
  on `VVFree.cV`).
* `not_crown26`: the crown `z2, z4 ≤ z6` is impossible (OB1, CbarIn; no `r` hypothesis).
* `n7V_nonpos`: `CoreRestDomain`, `r ≤ 1` ⟹ `⟪N7, V012⟫ ≤ 0`.
* `n7_pos_pos_false`: `CoreRestDomain` with `0 < ⟪N7, V012⟫` at `x` and at the mirror is impossible
  (so `BoxL2 ∧ BoxR2` is empty), hence `P11bT3Small` and `ChainTailG11b_rem7` hold.
* `Open58NoG11b`, `type24_open_of_open58NoG11b`: the sufficient statement without both G11b Props.
-/

namespace Minimality.A8

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.LexCell
  Minimality.T24.Sym Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close

open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-- `f2` at `capView x 1 o 0` (copy of `Cell1Wire.f2_capv`). -/
theorem f2_capv (F : S0xFac 9 s0x_S24 x) (o : ℝ) :
    ⟪F.N 2, capView x 1 o 0⟫ = -(1 + o) * F.f 2 (x 1) := by
  rw [T24.Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; ring

/-- `r < 1` half: copy of `Cell1Wire.e9p_fail` (Cell1Wire is not a module). -/
theorem crown_lt (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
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
    nlinarith
  have n4 : ⟪F.N 4, (x 3 - x 2) + t • (x 3 - x 6)⟫ < 0 := by
    rw [sc, hcv, T24.Belt.inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide), WallFoot126.f4_rel F]
    have := F.neg 4 1 (by decide)
    have : 0 < (omega3 x * omega4 x - 1) * -F.f 4 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  have n2 : 0 < ⟪F.N 2, (x 3 - x 2) + t • (x 3 - x 6)⟫ := by
    rw [sc, hcv, f2_capv]
    have := F.neg 2 1 (by decide)
    have : 0 < (1 + omega3 x) * -F.f 2 (x 1) := mul_pos (by linarith) (by linarith)
    nlinarith
  by_contra hcon
  simp only [not_or] at hcon
  refine hL (E9Lex.lexAny_of_e9_mirror F t ht _ rfl n0 n1 n4 n2 ?_ ?_)
  · simp only [le_iff]; exact hcon.1
  · simp only [le_iff]; exact hcon.2

/-- At `r = 1`: `x3 - x6 = p • u`. -/
theorem b_eq_pu (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 = 1) :
    x 3 - x 6 = oblX0 x 3 • capView x 1 (omega3 x) 0 := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hw : oblX0 x 3 * omega3 x = oblX2 x 3 + oblX6 x 3 - 1 := by
    unfold omega3; field_simp
  rw [hr] at hw
  rw [capView, smul_add, smul_add, smul_smul, smul_smul, hw, T.rep 3, hr]
  module

/-- **The endpoint `r = 1`** (A8 §1): the crown at `u`, from the lex view `(x3 - x6, x3 - x2, x2 - x0)` on the
4-rim `cV = 0-2-6-4` with up set `{2,3,6,7,8}` and down set `{0,1,4,5}`. -/
theorem crown_eq (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h3 : 0 < omega3 x)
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
    nlinarith [mul_pos hp this]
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

/-- **No `z2, z4 ≤ z6` crown at `u`** (A8 §1; OB1 and CbarIn only, any `r`). -/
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
    nlinarith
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
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hk.le (show 1 + a * w - b - c ≤ 0 by linarith)]
  -- `w w4 > 1`: `b < w (a + c - 1)`
  have hww : b < w * (a + c - 1) := by
    rw [← hw4]; nlinarith [mul_lt_mul_of_pos_left h34 hb]
  have hbaw : b < a * w := by
    by_contra hh
    push Not at hh
    have hc1 : c < 1 := by linarith
    nlinarith [mul_pos h3 (show 0 < 1 - c by linarith)]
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

/-- **A8 (1)**: `CoreRestDomain`, `r ≤ 1` ⟹ `z0 ≤ z2` at `u` and `z0 ≤ z4`. -/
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

/-- **A8**: `CoreRestDomain`, `r ≤ 1` ⟹ `⟪N7, V012⟫ ≤ 0` (endpoint `r = 1` included). -/
theorem n7V_nonpos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : ⟪F.N 7, V012 x⟫ ≤ 0 :=
  (C2CrownA.n7_V012_nonpos_iff F).2 (z0_le_of_r_le hCR hr).1

/-- `0 < ⟪N7, V012⟫` forces `r > 1`. -/
theorem r_gt_of_n7_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h7 : 0 < ⟪F.N 7, V012 x⟫) : 1 < Yf x 3 2 := by
  by_contra h
  exact absurd (n7V_nonpos hCR (not_lt.1 h)) (not_le.2 h7)

/-- Mirror: `0 < ⟪N7', V012'⟫` forces `q > 1`. -/
theorem q_gt_of_n7'_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h7 : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) : 1 < Yf x 3 1 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have h := r_gt_of_n7_pos hCR' h7
  rwa [(G13Q.yf_pi24_swapQ F 3 3 rfl).2.2] at h

/-- **A8 §1**: the two strict `N7` signs (at `x` and at the mirror) are incompatible on `CoreRestDomain`. -/
theorem n7_pos_pos_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h7 : 0 < ⟪F.N 7, V012 x⟫) (h7' : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫) : False := by
  rcases Cell3.coreRest_q_le_or_r_le hCR with hq | hr
  · exact absurd hq (not_le.2 (q_gt_of_n7'_pos hCR h7'))
  · exact absurd hr (not_le.2 (r_gt_of_n7_pos hCR h7))

/-- `BoxL2 ∧ BoxR2` is empty on `CoreRestDomain`. -/
theorem boxL2_boxR2_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) : False :=
  n7_pos_pos_false hCR hL2.2 hR2.2

/-- **`P11bT3Small` is proved.** -/
theorem p11bT3Small : OpenFiftyEight.P11bT3Small := by
  intro x F s t hCR _ hL2 hR2
  exact (boxL2_boxR2_false hCR hL2 hR2).elim

/-- **`ChainTailG11b_rem7` is proved** (no G11b residue). -/
theorem g11b_closed : ChainTails12.ChainTailG11b_rem7 := by
  intro x F s t hCR _ hL2 hR2
  exact (boxL2_boxR2_false hCR hL2 hR2).elim

/-- The sufficient statement without both G11b Props. -/
def Open58NoG11b : Prop :=
  (OpenFiftyEight.P10Rem2 ∧ OpenFiftyEight.P10OpenSym) ∧
  (OpenFiftyEight.P12CellA ∧ OpenFiftyEight.P12CellB ∧ OpenFiftyEight.P12CellC) ∧
  (OpenFiftyEight.P13MixL ∧ OpenFiftyEight.P13TieTie)

theorem type24_open_of_open58NoG11b (h : Open58NoG11b) :
    Minimality.ChainTails6.ChainTailG10DU_leaf2 ∧ Minimality.ChainTails12.ChainTailG11b_rem7 ∧
      (Minimality.ChainTails9.ChainTailG12_12a_rem6 ∧ Minimality.ChainTails9.ChainTailG12_12b_rem4) ∧
      Minimality.ChainTails6.ChainTailG13_leaf2 := by
  obtain ⟨⟨a1, a2⟩, ⟨c1, c2, c3⟩, ⟨d1, d2⟩⟩ := h
  have g12 := Minimality.G12Letter.g12_pieces_of_cells (Minimality.G12CellSplitW.g12CellA_of_splitW c1)
    (Minimality.G12CellSplitW.g12CellB_of_splitW c2) (Minimality.G12CellCApex0.g12CellC_of_split3 c3)
  have g13 := Minimality.G13MixLetterOK.g13_corners_of_res22 d1 d2
  exact ⟨Minimality.G10Corner.chainTailG10DU_leaf2_of_cell
      (Minimality.G10RN7.g10DURN7Cell_of_rem2 (Minimality.G10RN7Kill.g10RN7Rem2_of_rem3
        (Minimality.G11bN3Close.g10RN7Rem3_of_rem4 a1))) a2,
    g11b_closed, g12,
    Minimality.G13Corner9Proof.chainTailG13_leaf2_of_props13' g12.1 g12.2 g13.1 g13.2.1 g13.2.2⟩

/-- `Open58` implies the new statement (it is weaker). -/
theorem open58NoG11b_of_open58 (h : OpenFiftyEight.Open58) : Open58NoG11b :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

/-! ### Package (2): `C → r ≤ 1 → L1 ∧ 1 ≤ h4 ∧ 1 < h3 ∧ 1 < h5` -/

/-- **A8**: `CoreRestDomain` ⟹ `⟪N4, V012⟫ ≤ 0` (via `G13b1` and `G13Tie.here2`; no `G13Hyp`). -/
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

/-- **A8**: `CoreRestDomain`, `r ≤ 1` ⟹ `1 ≤ h4` (strict `N7` sign: `BoxV012Proof.h4_ge_one`; tie `N7·V = 0`:
`V = A u` and `z0 ≤ z4`). -/
theorem h4_ge_one_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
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

/-- **A8 package (2)**: `C → r ≤ 1 → L1 ∧ 1 ≤ h4 ∧ 1 < h3 ∧ 1 < h5`. -/
theorem pkg2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) :
    BoxL1 x F ∧ 1 ≤ h012 x 4 ∧ 1 < h012 x 3 ∧ 1 < h012 x 5 := by
  have h4 := h4_ge_one_of_r_le hCR hr
  have h3 := BoxV012Proof.h3_gt_one F hCR h4
  exact ⟨boxL1_of_r_le hCR hr, h4, h3, G10Corner.h5_gt_one_of_h3 F hCR h3.le⟩

/-! ### A8 §2: G10 -/

section G10
open Minimality.FootView126 Minimality.FootView025 Minimality.G10Core5 Minimality.ChainTails3
  Minimality.G13Assembly2

/-- Left orientation of `G10DULeafAnte` (`⟪N2, V126⟫ ≤ 0`). -/
theorem leafAnte_left {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h2 : ⟪F.N 2, V126 x⟫ ≤ 0) :
    ⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F) ∧
      0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧
      ((H3_num x ≤ 0 ∨ H4_num x ≤ 0) ∨
       (0 < S5_num x ∧ 0 < H3_num x ∧ 0 < H4_num x ∧
        (0 ≤ ⟪F.N 7, V025 x⟫ ∨ (⟪F.N 7, V025 x⟫ < 0 ∧ (0 < ⟪F.N 4, V025 x⟫ ∨ LC025Tie x F))))) := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hR
  have hC := cbarIn_of_coreRestDomain hCR
  have hf : 0 < Yf x 5 2 := G11bN3Close.n3c_f5_pos F
  have hf1 := ChainAssembly.g9_016_up F hCR.1 hCR'.1 hf (n4V_nonpos hCR')
  have hf5 := ChainTails2.g9a_126_up_at_V5 F hCR.1 hC hf h2
  have h025 : LC025Fail x F ∨ LC025Tie x F := by
    rcases G0c_lc025_or_fail hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hCR.2.1.1.2.1 hf1 hf5
      with h | h | h | h
    · exact absurd h hCR.2.2.1
    · exact absurd h hCR.2.1.1.2.2.2.1
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨h2, h025, hf1, hf5, ?_⟩
  by_cases hH : H3_num x ≤ 0 ∨ H4_num x ≤ 0
  · exact Or.inl hH
  push Not at hH
  right
  have hS5 : 0 < S5_num x := by
    by_contra h
    push Not at h
    linarith [(ChainTails4.g13_dual F hCR.1 hC h).1, hH.1]
  refine ⟨hS5, hH.1, hH.2, ?_⟩
  by_cases h7 : 0 ≤ ⟪F.N 7, V025 x⟫
  · exact Or.inl h7
  push Not at h7
  refine Or.inr ⟨h7, ?_⟩
  by_cases hT : LC025Tie x F
  · exact Or.inr hT
  rcases lt_trichotomy ⟪F.N 4, V025 x⟫ 0 with h4 | h4 | h4
  · exact (ChainTails4.v025_026_contra hCR hf1 hf5 h4 h7 hT).elim
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact Or.inl h4

/-- **A8 (3)**: `G10DULeafAnte` follows from `CoreRestDomain` alone. -/
theorem leafAnte_of_coreRest {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    G10DULeafAnte x F := by
  have hC := cbarIn_of_coreRestDomain hCR
  by_cases h2 : ⟪F.N 2, V126 x⟫ ≤ 0
  · exact Or.inl (leafAnte_left hCR h2)
  · have h4 : ⟪F.N 4, V126 x⟫ ≤ 0 := by
      by_contra h4
      exact lc126_uu_empty F hCR.1 hC ⟨not_le.1 h2, not_le.1 h4⟩
    have hCR' := coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
    have h2' : ⟪(sym24 F).N 2, V126 (x ∘ pi24)⟫ ≤ 0 := by
      rw [MirrorSym.lc126_atoms]; exact h4
    have L := leafAnte_left hCR' h2'
    rw [MirrorSym.s5_mirror F] at L
    exact Or.inr ⟨h4, L.2⟩

/-- **A8 (3) package**: `C → ¬FacetCellF F' ∧ (LC126Fail ∨ LC126Tie) ∧ G10DULeafAnte`. -/
theorem pkg3 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    ¬ Minimality.T24.Z0.FacetCellF (sym24 F) ∧ (LC126Fail x F ∨ LC126Tie x F) ∧ G10DULeafAnte x F := by
  have hCR' := coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  refine ⟨hCR'.2.1.1.2.1, ?_, leafAnte_of_coreRest hCR⟩
  exact (lc126_or_fail_core hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1).resolve_left hCR.2.2.1

/-- `P10OpenSym` in its small form: the box conditions and the two shape disjunctions only. -/
def P10OpenSymSmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → (Yf x 3 1 ≤ 1 ∨ 1 < Yf x 5 0) → (Yf x 3 2 ≤ 1 ∨ 1 < Yf x 4 0) → False

theorem p10OpenSym_iff : OpenFiftyEight.P10OpenSym ↔ P10OpenSymSmall := by
  constructor
  · intro h x F s t hCR hL hR hq hr
    obtain ⟨hFC, h126, hA⟩ := pkg3 hCR
    exact G10DUWire.notRupert_of_coreRest hCR (h x F s t hCR hFC hL hR h126 hA hq hr)
  · intro h x F s t hCR _ hL hR _ _ hq hr
    exact (h x F s t hCR hL hR hq hr).elim

/-- **A8 (4) core**: `C, L1a, R1a, r > 1, a ≤ 1` ⟹ `RN7`. -/
theorem rn7_of_rem {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1a x F) (hRa : BoxR1a x F) (hr : 1 < Yf x 3 2) (ha : Yf x 4 0 ≤ 1) :
    G13Corner3Proof.RN7 x F := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hR
  have hR' := G10DUWire.notRupert_of_coreRest hCR'
  have hq : Yf x 3 1 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_right (not_le.2 hr)
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨y50, y51, y52⟩ := G13Q.yf_pi24_swapQ F 5 4 rfl
  have P' := pkg2 hCR' (by rw [y32]; exact hq)
  have h4 : h012 x 4 < 1 := by
    by_contra h4
    push Not at h4
    have hR1' : BoxR1 (x ∘ pi24) (sym24 F) :=
      (MirrorSym.mirror_mirror_iff (fun y G => BoxL1 y G) F).2 hL.1
    have h4' : 1 ≤ h012 ((x ∘ pi24) ∘ pi24) 4 := by rw [G10Core3.comp_pi24_pi24]; exact h4
    exact hR' (cell_core_weak (sym24 F) hCR' hRa.1 hR1' (by rw [y31]; exact hr) (by rw [y50]; exact ha)
      P'.2.2.2 h4')
  rcases G10Corner.corner_status F hCR hL with h | h | h | h
  · exact absurd h hR
  · exact absurd (BoxV012Proof.h4_ge_one F hCR hR hL.1.1 h) (not_le.2 h4)
  · exact h
  · exact absurd h.2.2.2.2.2.2.2.2.1 (not_le.2 h4)

/-- `P10Rem2` in its small form. -/
def P10Rem2Small : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 → False

/-- **A8 (4)**: `P10Rem2 ↔ Empty(L1a ∧ R1a ∧ r > 1 ∧ a ≤ 1)`. -/
theorem p10Rem2_iff : OpenFiftyEight.P10Rem2 ↔ P10Rem2Small := by
  constructor
  · intro h x F s t hCR hL hR hr ha
    have hC := G10RN7.g10DURN7Cell_of_rem2 (G10RN7Kill.g10RN7Rem2_of_rem3 (G11bN3Close.g10RN7Rem3_of_rem4 h))
    exact G10DUWire.notRupert_of_coreRest hCR (hC x F s t hCR hL hR (rn7_of_rem hCR hL hR hr ha) hr ha)
  · intro h x F s t hCR hL hR _ hr ha _ _ _ _ _
    exact (h x F s t hCR hL hR hr ha).elim

/-- Both G10 Props together: `Empty(L1a ∧ R1a)`. -/
def P10Small : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → False

theorem p10_iff : (OpenFiftyEight.P10Rem2 ∧ OpenFiftyEight.P10OpenSym) ↔ P10Small := by
  rw [p10Rem2_iff, p10OpenSym_iff]
  constructor
  · rintro ⟨h1, h2⟩ x F s t hCR hL hR
    by_cases c1 : 1 < Yf x 3 2 ∧ Yf x 4 0 ≤ 1
    · exact h1 x F s t hCR hL hR c1.1 c1.2
    by_cases c2 : 1 < Yf x 3 1 ∧ Yf x 5 0 ≤ 1
    · have hCR' := coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
      obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
      obtain ⟨y40, y41, y42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
      have hR' : BoxR1a (x ∘ pi24) (sym24 F) :=
        (MirrorSym.mirror_mirror_iff (fun y G => BoxL1a y G) F).2 hL
      exact h1 _ _ _ _ hCR' hR hR' (by rw [y32]; exact c2.1) (by rw [y40]; exact c2.2)
    push Not at c1 c2
    refine h2 x F s t hCR hL hR ?_ ?_
    · by_cases hq : Yf x 3 1 ≤ 1
      · exact Or.inl hq
      · exact Or.inr (c2 (not_le.1 hq))
    · by_cases hr : Yf x 3 2 ≤ 1
      · exact Or.inl hr
      · exact Or.inr (c1 (not_le.1 hr))
  · intro h
    exact ⟨fun x F s t hCR hL hR _ _ => h x F s t hCR hL hR,
      fun x F s t hCR hL hR _ _ => h x F s t hCR hL hR⟩

end G10

/-! ### A8 §3: G12 -/

section G12
open Minimality.G13Assembly2 Minimality.ChainTails3

/-- **A8 §3**: `C ∧ R2` gives the G12 context, both `¬ LetterOK`, `q > 1`, `r ≤ 1`, `gdet x < 0`. -/
theorem g12_of_R2 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hR2 : BoxR2 x F) :
    G12Dichotomy.G12Ctx x F s t ∧ ¬ G13Corner7Proof.LetterOK x F ∧
      ¬ G13Corner7Proof.LetterOK (x ∘ pi24) (sym24 F) ∧ 1 < Yf x 3 1 ∧ Yf x 3 2 ≤ 1 ∧
      MidAssembly.gdet x < 0 := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hq := q_gt_of_n7'_pos hCR hR2.2
  have hr : Yf x 3 2 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_left (not_le.2 hq)
  refine ⟨⟨hCR, (pkg3 hCR).1, boxL1_of_r_le hCR hr, hR2⟩,
    fun h => hR (G13Corner7Proof.rupert_of_letterOK hCR h),
    fun h => hR (G12Letter.rupert_of_letterOK_mirror hCR h), hq, hr, ?_⟩
  by_contra h
  exact hR (Cell3.piece1 hCR hq (not_lt.1 h))

def P12CellASmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxR2 x F → 1 < omega3 x → False

def P12CellBSmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxR2 x F → omega3 x ≤ 1 → 0 < H3_num (x ∘ pi24) → False

def P12CellCSmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxR2 x F → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 → False

theorem p12CellA_iff : OpenFiftyEight.P12CellA ↔ P12CellASmall := by
  constructor
  · intro h x F s t hCR hR2 hw
    obtain ⟨hG, h1, h2, -⟩ := g12_of_R2 hCR hR2
    exact G10DUWire.notRupert_of_coreRest hCR (G12CellSplitW.g12CellA_of_splitW h x F s t hG h1 h2 hw)
  · intro h x F s t hG _ _ hw
    exact (h x F s t hG.1 hG.2.2.2 hw).elim

theorem p12CellB_iff : OpenFiftyEight.P12CellB ↔ P12CellBSmall := by
  constructor
  · intro h x F s t hCR hR2 hw hH
    obtain ⟨hG, h1, h2, -⟩ := g12_of_R2 hCR hR2
    exact G10DUWire.notRupert_of_coreRest hCR (G12CellSplitW.g12CellB_of_splitW h x F s t hG h1 h2 hw hH)
  · intro h x F s t hG _ _ hw hH
    exact (h x F s t hG.1 hG.2.2.2 hw hH).elim

theorem p12CellC_iff : OpenFiftyEight.P12CellC ↔ P12CellCSmall := by
  constructor
  · intro h x F s t hCR hR2 hw hH
    obtain ⟨hG, h1, h2, -⟩ := g12_of_R2 hCR hR2
    exact G10DUWire.notRupert_of_coreRest hCR (G12CellCApex0.g12CellC_of_split3 h x F s t hG h1 h2 hw hH)
  · intro h x F s t hG _ _ hw hH
    exact (h x F s t hG.1 hG.2.2.2 hw hH).elim

end G12

/-! ### A8 §3: G13 -/

section G13
open Minimality.G13Assembly2 Minimality.FootView126 Minimality.ChainTails3 Minimality.ChainTails4
  Minimality.FootView012b

/-- `G13Hyp` from `C` and its box-disjunction field. -/
theorem g13Hyp_of {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hbox : (BoxL3 x F ∧ ⟪F.N 7, V012 x⟫ < 0 ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
     (BoxR3 x F ∧ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ < 0 ∧
      ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
     (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
     (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0))) :
    G13Hyp x F s t := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hR
  have hC := cbarIn_of_coreRestDomain hCR
  have hC' := cbarIn_of_coreRestDomain hCR'
  have d := ChainTails4.g13_dual F hCR.1 hC
  have d' : S4'_num x ≤ 0 → H3_num (x ∘ pi24) < 0 ∧ H4_num (x ∘ pi24) < 0 ∧ 0 < c1_025 (x ∘ pi24) := by
    intro h
    exact ChainTails4.g13_dual (sym24 F) hCR'.1 hC' (by rw [MirrorSym.s5_mirror F]; exact h)
  have r3 := r3_empty F hCR.1 hC
  have l012 : LC012Fail x F ∨ LC012Tie x F :=
    ((lc012_or_fail_core hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hCR.2.1.1.2.1).resolve_left
      hCR.2.2.1).resolve_left hCR.2.1.1.2.2.2.1
  have l012' : LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F) :=
    ((lc012_or_fail_core hCR'.1 hCR'.2.2.2.2.1 hCR'.2.2.2.2.2.1 hCR'.2.2.2.2.2.2.1
      hCR'.2.1.1.2.1).resolve_left hCR'.2.2.1).resolve_left hCR'.2.1.1.2.2.2.1
  refine ⟨hCR, (pkg3 hCR).1, r3, O4O5_gt_bf F hC, d, d', ?_, ?_, hbox, l012, l012', (pkg3 hCR).2.1⟩
  · rintro ⟨h5, h4⟩
    refine ⟨(d h5).2.2, ?_⟩
    have := (d' h4).2.2
    rwa [MirrorSym.c1_mirror F] at this
  · rintro ⟨h5, h4⟩
    rcases r3 with h | h | h
    · exact absurd h (not_le.2 h5)
    · exact absurd h (not_le.2 h4)
    · exact h

/-- **A8 §3 (G13, left)**: `C ∧ L1b` ⟹ `H4 ≤ 0`, `LC012Tie`, `B1LCorner8`, and `G13Hyp`. -/
theorem g13_of_L1b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hL : BoxL1b x F) :
    G13Hyp x F s t ∧ H4_num x ≤ 0 ∧ LC012Tie x F ∧ G13Corner8Proof.B1LCorner8 x F := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have h4 := G13TieCProof.h4_le_one F hCR hL.2
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
  have hH4 : H4_num x ≤ 0 := by
    rw [BoxV012Proof.h4num_eq F hMpos.ne']
    exact mul_nonpos_of_nonneg_of_nonpos hMpos.le (by linarith)
  have hT : LC012Tie x F := by
    by_contra hnT
    rcases lc012_or_fail_core hCR.1 hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hCR.2.1.1.2.1
      with h | h | h | h
    · exact hCR.2.2.1 h
    · exact hCR.2.1.1.2.2.2.1 h
    · exact G13Kill.boxL1b_fail_false_of_core F hCR hL hnT h
    · exact hnT h
  have hB : G13Corner8Proof.B1LCorner8 x F := by
    by_contra hc
    exact hR (G13Corner8Proof.b1l_closed8 F hCR hL hc)
  exact ⟨g13Hyp_of hCR (Or.inr (Or.inr (Or.inl ⟨hL, Or.inr hH4⟩))), hH4, hT, hB⟩

def P13MixLSmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1b x F → BoxR1a x F → False

def P13TieTieSmall : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1b x F → BoxR1b x F → False

theorem p13MixL_iff : OpenFiftyEight.P13MixL ↔ P13MixLSmall := by
  constructor
  · intro h x F s t hCR hL hRa
    obtain ⟨hh, hH4, hT, hB⟩ := g13_of_L1b hCR hL
    exact G13MixLetterOK.g13MixL_open9_of_res2 h x F s t hh hL (Or.inr hH4) hT hB hRa
  · intro h x F s t hh hL _ _ _ hRa
    exact (h x F s t hh.1 hL hRa).elim

theorem p13TieTie_iff : OpenFiftyEight.P13TieTie ↔ P13TieTieSmall := by
  constructor
  · intro h x F s t hCR hL hRb
    obtain ⟨hh, hH4, hT, hB⟩ := g13_of_L1b hCR hL
    have hCR' := coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
    obtain ⟨-, -, -, hB'⟩ := g13_of_L1b hCR' hRb
    exact G13MixLetterOK.g13TieTie_open9_L_of_res2 h x F s t hh hL hRb hB hB' ⟨Or.inr hH4, hT⟩
  · intro h x F s t hh hL hRb _ _ _
    exact (h x F s t hh.1 hL hRb).elim

end G13

/-! ### The sufficient statement in small form -/

/-- `Open58NoG11b` in small form: five emptiness statements on `CoreRestDomain`. -/
def Open58Small : Prop :=
  P10Small ∧ (P12CellASmall ∧ P12CellBSmall ∧ P12CellCSmall) ∧ (P13MixLSmall ∧ P13TieTieSmall)

theorem open58NoG11b_iff_small : Open58NoG11b ↔ Open58Small := by
  unfold Open58NoG11b Open58Small
  rw [p10_iff, p12CellA_iff, p12CellB_iff, p12CellC_iff, p13MixL_iff, p13TieTie_iff]

/-! ### A8 §2 box simplification: `L1a ↔ N7·V ≤ 0 ∧ a + b > 1` on `C` -/

section Box
open Minimality.ChainTails3

/-- Lemma-M decomposition in frame coordinates (copy of the private `G13Carbon.yfLemmaM`). -/
theorem yfLemmaM (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Yf x 3 0 = s * Yf x 4 0 + t * Yf x 5 0 + (1 - s - t) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧
    Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have hY0 : Yf x 0 = ![1, 0, 0] := T24.TailCerts.frameY_0 hE
  have hy3 : Yf x 3 = s • (Yf x 4 - Yf x 0) + t • (Yf x 5 - Yf x 0) + Yf x 0 := by
    have hsub : x 3 - x 1 = s • ((x 4 - x 1) - (x 0 - x 1)) + t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1) := by
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      have := congrArg (· + (x 0 - x 1)) hx3
      simpa [sub_add_sub_cancel'] using this
    ext k
    have hlin : (frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (x 3 - x 1)) k =
        ((frameE x 1 0 2 6)⁻¹.mulVec (WithLp.ofLp (s • ((x 4 - x 1) - (x 0 - x 1)) +
          t • ((x 5 - x 1) - (x 0 - x 1)) + (x 0 - x 1)))) k := by
      rw [hsub]
    simp only [Yf, frameY, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at hlin ⊢
    exact hlin
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun hy3 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_zero] at this
    linarith
  · have := congrFun hy3 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_one,
      Matrix.cons_val_zero] at this
    linarith
  · have := congrFun hy3 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hY0, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at this
    linarith

/-- `d + e > 1` on `CbarIn` (`ω5 > 0`). -/
theorem de_gt_one (F : S0xFac 9 s0x_S24 x) (hC : T24.CbarIn x) : 1 < Yf x 5 0 + Yf x 5 1 := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have hob5 := T24.TailCerts.frameY_eq_obl hE 5
  have hf : 0 < Yf x 5 2 := G11bN3Close.n3c_f5_pos F
  have e : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob5]
  have h5 := hC.2.2.1
  rw [e] at h5
  have := (div_pos_iff_of_pos_right hf).1 h5
  linarith

/-- **A8 §2**: on `CoreRestDomain`, `BoxL1a ↔ ⟪N7, V012⟫ ≤ 0 ∧ a + b > 1`. -/
theorem boxL1a_iff {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    BoxL1a x F ↔ ⟪F.N 7, V012 x⟫ ≤ 0 ∧ 1 < Yf x 4 0 + Yf x 4 1 := by
  constructor
  · rintro ⟨⟨-, h7⟩, hab, -⟩
    exact ⟨h7, hab⟩
  · rintro ⟨h7, hab⟩
    refine ⟨⟨n4V_nonpos hCR, h7⟩, hab, ?_⟩
    obtain ⟨e0, e1, -⟩ := yfLemmaM F hCR.2.2.2.2.2.2.1
    have hde := de_gt_one F (cbarIn_of_coreRestDomain hCR)
    have hs := hCR.2.2.2.2.1
    have ht := hCR.2.2.2.2.2.1
    nlinarith [mul_pos hs (show 0 < Yf x 4 0 + Yf x 4 1 - 1 by linarith),
      mul_pos ht (show 0 < Yf x 5 0 + Yf x 5 1 - 1 by linarith)]

/-- Mirror: `BoxR1a ↔ ⟪N7', V012'⟫ ≤ 0 ∧ d + f > 1`. -/
theorem boxR1a_iff {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    BoxR1a x F ↔ ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ ≤ 0 ∧ 1 < Yf x 5 0 + Yf x 5 2 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨y40, y41, -⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  unfold BoxR1a
  rw [boxL1a_iff hCR', y40, y41]

/-- On `C ∧ r ≤ 1`: `BoxL1a ↔ a + b > 1`. -/
theorem boxL1a_iff_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : BoxL1a x F ↔ 1 < Yf x 4 0 + Yf x 4 1 := by
  rw [boxL1a_iff hCR]
  exact ⟨fun h => h.2, fun h => ⟨n7V_nonpos hCR hr, h⟩⟩

/-- On `C ∧ q ≤ 1`: `BoxR1a ↔ d + f > 1`. -/
theorem boxR1a_iff_of_q_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) : BoxR1a x F ↔ 1 < Yf x 5 0 + Yf x 5 2 := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  rw [boxR1a_iff hCR]
  exact ⟨fun h => h.2, fun h => ⟨n7V_nonpos hCR' (by rw [y32]; exact hq), h⟩⟩

end Box

/-! ### A8 (5): `C ∧ L1b → (r > 1 ∧ RN7) ∨ (r ≤ 1 ∧ FlatL)` -/

section Flat
open Minimality.G13Assembly2 Minimality.G10Core5

/-- `FlatL`: `a + b = 1`, `G02 = G12 = 0`. -/
def FlatL (x : Fin 7 → ℝ³) : Prop := Yf x 4 0 + Yf x 4 1 = 1 ∧ Gm x 0 2 = 0 ∧ Gm x 1 2 = 0

/-- `FlatR`: `d + f = 1`, `G01 = G12 = 0`. -/
def FlatR (x : Fin 7 → ℝ³) : Prop := Yf x 5 0 + Yf x 5 2 = 1 ∧ Gm x 0 1 = 0 ∧ Gm x 1 2 = 0

theorem flatR_iff_mirror (F : S0xFac 9 s0x_S24 x) : FlatL (x ∘ pi24) ↔ FlatR x := by
  obtain ⟨y40, y41, -⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, Minimality.CoverOB1.frameGram, pi24]
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by
    simp [Gm, Minimality.CoverOB1.frameGram, pi24, real_inner_comm]
  unfold FlatL FlatR
  rw [y40, y41, hg02, hg12]

/-- `C ∧ L1b → RN7 ∨ RH4Slice` (first projections of `B1LCorner8`). -/
theorem rn7_or_slice {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hL : BoxL1b x F) :
    G13Corner3Proof.RN7 x F ∨ G13Corner4Proof.RH4Slice x F := by
  obtain ⟨-, -, -, hB⟩ := g13_of_L1b hCR hL
  rcases hB.1.1 with h | h
  · exact Or.inl h.1.1.1
  · exact Or.inr h.1.1

/-- **A8 (5)**. -/
theorem flat5 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hL : BoxL1b x F) :
    (1 < Yf x 3 2 ∧ G13Corner3Proof.RN7 x F) ∨ (Yf x 3 2 ≤ 1 ∧ FlatL x) := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  rcases rn7_or_slice hCR hL with h | h
  · left
    refine ⟨?_, h⟩
    by_contra hr
    exact absurd (pkg2 hCR (not_lt.1 hr)).2.1 (not_le.2 h.2.2.2.2.2.2.2.2)
  · by_cases hr : Yf x 3 2 ≤ 1
    · exact Or.inr ⟨hr, h.1, h.2.1, h.2.2.1⟩
    exfalso
    push Not at hr
    have hCR' := coreRest_mirror hCR hR
    have hR' := G10DUWire.notRupert_of_coreRest hCR'
    have hq : Yf x 3 1 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_right (not_le.2 hr)
    obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
    obtain ⟨y50, -, -⟩ := G13Q.yf_pi24_swapQ F 5 4 rfl
    have P' := pkg2 hCR' (by rw [y32]; exact hq)
    have hR1' : BoxR1 (x ∘ pi24) (sym24 F) :=
      (MirrorSym.mirror_mirror_iff (fun y G => BoxL1 y G) F).2 hL.1
    have hb : 0 < Yf x 4 1 := by
      have hE := T24.TailCerts.frameE_det_ne_of_fac F
      have hob := T24.TailCerts.frameY_eq_obl hE 4
      rw [show Yf x 4 1 = oblX2 x 4 by simp [Yf, hob]]
      exact (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
    have ha : Yf x 4 0 ≤ 1 := by linarith [h.1]
    -- `h4 = 1` on the slice (`μ = 0`)
    obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
    have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
    have hmu : mu012 x = 0 := by rw [mu012_eq, h.2.1, h.2.2.1]; simp
    have h4 : 1 ≤ h012 ((x ∘ pi24) ∘ pi24) 4 := by
      rw [G10Core3.comp_pi24_pi24, h012_eq F hMpos.ne', hmu, h.1]; simp
    exact hR' (cell_core_weak (sym24 F) hCR' P'.1 hR1' (by rw [y31]; exact hr) (by rw [y50]; exact ha)
      P'.2.2.2 h4)

/-- **A8 corollary of (5)**: `C ∧ L1b ∧ R1b → FlatL ∨ FlatR`. -/
theorem flatL_or_flatR {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1b x F) (hRb : BoxR1b x F) : FlatL x ∨ FlatR x := by
  have hCR' := coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  rcases flat5 hCR hL with ⟨hr, -⟩ | ⟨-, hf⟩
  · rcases flat5 hCR' hRb with ⟨hq, -⟩ | ⟨-, hf'⟩
    · rw [y32] at hq
      rcases Cell3.coreRest_q_le_or_r_le hCR with h | h
      · exact absurd h (not_le.2 hq)
      · exact absurd h (not_le.2 hr)
    · exact Or.inr ((flatR_iff_mirror F).1 hf')
  · exact Or.inl hf

/-- In particular the tie-tie corner needs `G12 = 0` and (`G02 = 0` or `G01 = 0`). -/
theorem tieTie_gram_zero {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1b x F) (hRb : BoxR1b x F) : Gm x 1 2 = 0 ∧ (Gm x 0 2 = 0 ∨ Gm x 0 1 = 0) := by
  rcases flatL_or_flatR hCR hL hRb with h | h
  · exact ⟨h.2.2, Or.inl h.2.1⟩
  · exact ⟨h.2.2, Or.inr h.2.1⟩

end Flat

/-! ### A8 §4: sign cuts -/

section Cuts

/-- **A8 §4**: `C ∧ q > 1 ⟹ gdet x < 0` (`Cell3.piece1`). -/
theorem gdet_neg_of_q {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : 1 < Yf x 3 1) : MidAssembly.gdet x < 0 := by
  by_contra h
  exact G10DUWire.notRupert_of_coreRest hCR (Cell3.piece1 hCR hq (not_lt.1 h))

/-- **A8 §4**: `C ∧ r > 1 ⟹ gdet (x ∘ pi24) < 0` (`Cell3.piece2`). -/
theorem gdet'_neg_of_r {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) : MidAssembly.gdet (x ∘ pi24) < 0 := by
  by_contra h
  exact G10DUWire.notRupert_of_coreRest hCR (Cell3.piece2 hCR hr (not_lt.1 h))

/-- `gdet x = b (p + r) - (q - 1)(a + c - 1)`. -/
theorem gdet_yf (F : S0xFac 9 s0x_S24 x) :
    MidAssembly.gdet x = Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 3 1 - 1) * (Yf x 4 0 - 1 + Yf x 4 2) := by
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  exact ResidueRWindow.gdet_unfold ⟨T24.TailCerts.frameY_0 hE, T24.TailCerts.frameY_1,
    T24.TailCerts.frameY_2 hE, T24.TailCerts.frameY_6 hE⟩

/-- **A8 §4**: `C ∧ q > 1 ⟹ t4 < t6` (equivalent to `gdet x < 0`). -/
theorem t4_lt_t6 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : 1 < Yf x 3 1) : W7Circle.t4 x < W7Circle.t6 x := by
  have hg := gdet_neg_of_q hCR hq
  rw [gdet_yf F] at hg
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  have hob3 := T24.TailCerts.frameY_eq_obl hE 3
  have hob4 := T24.TailCerts.frameY_eq_obl hE 4
  have hp : 0 < Yf x 3 0 := G11bN3Close.n3c_p3_pos F
  have hb : 0 < Yf x 4 1 := by
    rw [show Yf x 4 1 = oblX2 x 4 by simp [Yf, hob4]]
    exact (T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob3]
  have ho4 : omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by simp [omega4, Yf, hob4]
  have e3 : Yf x 3 0 * omega3 x = Yf x 3 1 + Yf x 3 2 - 1 := by rw [ho3]; field_simp
  have e4 : Yf x 4 1 * omega4 x = Yf x 4 0 + Yf x 4 2 - 1 := by rw [ho4]; field_simp
  have h4 : 0 < 1 + omega4 x := by linarith [hC.2.1]
  rw [W7Circle.t4, W7Circle.t6, div_lt_div_iff₀ h4 hp]
  have key : Yf x 4 1 * ((Yf x 3 1 - 1) * (1 + omega4 x) - (1 + omega3 x) * Yf x 3 0) =
      -(Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 3 1 - 1) * (Yf x 4 0 - 1 + Yf x 4 2)) := by
    linear_combination (Yf x 3 1 - 1) * e4 - Yf x 4 1 * e3
  have : 0 < Yf x 4 1 * ((Yf x 3 1 - 1) * (1 + omega4 x) - (1 + omega3 x) * Yf x 3 0) := by
    rw [key]; linarith
  have := pos_of_mul_pos_right this hb.le
  linarith

/-- **A8 §4**: `C ∧ q > 1 ⟹ tstar = t4` and `(x5 - x0)·w7(t4) ≤ 0` (`cell_dgt1_rupert`). -/
theorem z5_le_z0_of_q {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : 1 < Yf x 3 1) :
    G10Core2.tstar x = W7Circle.t4 x ∧ W7Mid.zt x (W7Circle.t4 x) 5 ≤ W7Mid.zt x (W7Circle.t4 x) 0 := by
  have ht : G10Core2.tstar x = W7Circle.t4 x := min_eq_left (t4_lt_t6 hCR hq).le
  refine ⟨ht, ?_⟩
  rw [← ht]
  by_contra h
  exact G10DUWire.notRupert_of_coreRest hCR
    (G10Core5.cell_dgt1_rupert F hCR hq (G10Cells2.hpos_of_hole F hCR) (not_le.1 h))

/-- **A8 §4**: `λ = LamD (Yf) ≥ 0` on all of `CoreRestDomain` (`TailLam2Neg.tail_lam_neg_rupert'`). -/
theorem lamD_nonneg {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) :
    0 ≤ TailFlipFacet.LamD (frameY x 1 0 2 6) := by
  by_contra h
  exact G10DUWire.notRupert_of_coreRest hCR (TailLam2Neg.tail_lam_neg_rupert' F hCR.2.2.2.2.1
    hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 h) hCR.2.1.1.2.1)

end Cuts

/-! ### A8 §4: tail restrictions for `q > 1`, `r < 1` -/

section Tail

/-- **A8 §4**: on `C`, `q > 1`, `r < 1`: `D ≥ 0`, `D = 0 → p ≤ a`, and not cell K2 (`¬ (J > 0 ∧ K > 0)`),
with `D = a(1 - r) - p(1 - c)` and `J = r a - p c`. -/
theorem tail_cuts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : 1 < Yf x 3 1) (hr : Yf x 3 2 < 1) :
    0 ≤ Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) ∧
    (Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) = 0 → Yf x 3 0 ≤ Yf x 4 0) ∧
    ¬ (0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 ∧ 0 < TailK2Wire.C1cell x) := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have C := TailSplit.tailCtx_of hCR (gdet_neg_of_q hCR hq)
  have hfac : 0 < ⟪F.N 0, x 3 - x 6⟫ := (TailWire.facA_iff F).2 hr
  have hL : 0 ≤ TailFlipFacet.LamD (Yf x) := lamD_nonneg hCR
  have eD := TailK2Wire.Dcls_eq C.facts
  have eA := TailK2Wire.Acell_eq C.facts
  have hD : 0 ≤ TailK2Wire.Dcls x := by
    by_contra h
    exact hR (TailClassALits.isRupert_tailA' C ⟨hfac, not_le.1 h⟩ hL)
  refine ⟨eD ▸ hD, fun h0 => ?_, fun ⟨hJ, hK⟩ => ?_⟩
  · by_contra hap
    exact hR (TailTies.isRupert_tailA0' C ⟨hfac, (eD.trans h0).le⟩ (not_le.1 hap) hL)
  · exact hR (TailTies.tailK2_closed0' C ⟨hfac, hD⟩ ⟨eA ▸ hJ, hK⟩)

end Tail

/-! ### A8 §3: a common closed subregion of the three G12 cells -/

section G12Sub

/-- **A8 §3**: on `C ∧ R2`, the mirror signs `N3'·u' > 0` and `(y3 - y2)·u' < 0` (`u' = wvec y`, `y = x ∘ pi24`)
are incompatible (`G12CellC2.rupert_of_condsB` at the mirror; no `w ≤ 1`, no `H3'` hypothesis). -/
theorem g12_sub_closed {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hR2 : BoxR2 x F)
    (h3 : 0 < ⟪(sym24 F).N 3, G12CellC.wvec (x ∘ pi24)⟫)
    (h32 : ⟪(x ∘ pi24) 3, G12CellC.wvec (x ∘ pi24)⟫ < ⟪(x ∘ pi24) 2, G12CellC.wvec (x ∘ pi24)⟫) : False := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  have hq := q_gt_of_n7'_pos hCR hR2.2
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hS := G12CellC.inner_x3_x2 (sym24 F)
  have hc : G12CellC2.CellCCondsB (x ∘ pi24) (sym24 F) :=
    ⟨by linarith, Or.inl ⟨by rw [y32]; exact hq, h3⟩⟩
  exact G10DUWire.notRupert_of_coreRest hCR' (G12CellC2.rupert_of_condsB (sym24 F)
    (T24.chamber24_of_hole hCR') hCR'.1 (ChainTails3.cbarIn_of_coreRestDomain hCR') hR2 hc)

end G12Sub

/-! ### `P10Rem2` without the `N7'` half of `R1a` -/

/-- `P10Rem2Small` with `BoxR1a` replaced by `d + f > 1`. -/
def P10Rem2Smaller : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → 1 < Yf x 5 0 + Yf x 5 2 → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 → False

theorem p10Rem2Small_iff : P10Rem2Small ↔ P10Rem2Smaller := by
  constructor
  · intro h x F s t hCR hL hdf hr ha
    have hq : Yf x 3 1 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_right (not_le.2 hr)
    exact h x F s t hCR hL ((boxR1a_iff_of_q_le hCR hq).2 hdf) hr ha
  · intro h x F s t hCR hL hR hr ha
    exact h x F s t hCR hL ((boxR1a_iff hCR).1 hR).2 hr ha

end Minimality.A8
