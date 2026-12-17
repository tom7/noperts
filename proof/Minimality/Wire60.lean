module

public import Minimality.A11
public import Minimality.A20OrbitMirror
public import Minimality.T246B
public import Minimality.B17E5

@[expose] public section

set_option autoImplicit false

/-!
# wire60: the type-24 root `A8.Open58Small` wired down to named leaf Props (Tom 12-17)

Split (every leaf below is a `def ... : Prop`; `open58Small_of_wire` is proved from them, no sorry):

* `A11.open58Small_of`: `CrownARgt1Empty`, `P10SmallQR`, `P13MixLQR`, `P13TieTieQR`.
* Cell 1 (`q, r ≤ 1`, box `B` = `L1a ∧ R1a` / `L1b ∧ R1a` / `L1b ∧ R1b`; on `q, r ≤ 1` these are
  `a + b > 1 ∧ d + f > 1` / `FlatL ∧ d + f > 1` / `FlatL ∧ FlatR`, `boxes_qr`): `HoleRows` holds on all of
  `C ∧ q, r ≤ 1` (`holeRows_of_qr`: rows 0, 1 are `A8.z0_le_of_r_le`, rows 4, 5 its mirror), then
  `Residue236` -> A20 endpoint (3) / mirror (4) -> leaf `Res236W`;  `¬ Residue236 ∧ Nondeg236` -> `U36g` with
  `r ≤ 1` (`sig6neg_rupert11_le`: `r < 1` is not needed);  `¬ Residue236 ∧ ¬ Nondeg236` -> leaf `Tie236W`.
  No boundary leaf `q = 1` / `r = 1` remains.
* Crown (`C ∧ q ≤ 1 < r`): strict `z2 < z0` (= `BoxL2`) -> B17 F5 sector A -> `T246B.t246m_close` -> leaves
  `CrownStrictNoT246` (its hypotheses fail), `CrownStrictT246Bad` (one of its 11 bad sign patterns), both with the
  B17E5 survivors (48), (35);
  non-strict (`z0 = z2`, = `BoxL1`) -> `BoxR1` (from `q ≤ 1`) -> four box corners (`CrownNS`); on `L1a ∧ R1a ∧ a > 1`
  the Cell-2 assembly `C2A9.cell2_rupert_mod3` with the existing leaves `C2K0.C2ResK0R`, `A11.C2ResTie`.
-/

namespace Minimality.Wire60

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.LexCell
  Minimality.T24.Sym Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close Minimality.MidAssembly Minimality.CoverOB1 Minimality.T24.Kenobi
  Minimality.Split Minimality.LCCell Minimality.Cell2LC

open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-- A box predicate (a property of the point `(x, F)`). -/
abbrev BoxP : Type := ∀ x : Fin 7 → ℝ³, S0xFac 9 s0x_S24 x → Prop

/-- `L1a ∧ R1a` (`P10`). -/
def P10B : BoxP := fun x F => BoxL1a x F ∧ BoxR1a x F
/-- `L1b ∧ R1a` (`P13MixL`). -/
def MixB : BoxP := fun x F => BoxL1b x F ∧ BoxR1a x F
/-- `L1b ∧ R1b` (`P13TieTie`). -/
def TTB : BoxP := fun x F => BoxL1b x F ∧ BoxR1b x F

/-! ## Cell 1 (`q, r ≤ 1`) -/

theorem yq (F : S0xFac 9 s0x_S24 x) : Yf x 3 1 = oblX2 x 3 := (TailK1aClose.yf_obl F 3).2.1
theorem yr (F : S0xFac 9 s0x_S24 x) : Yf x 3 2 = oblX6 x 3 := (TailK1aClose.yf_obl F 3).2.2

/-! ### `U36g` with `r ≤ 1`

`U36g.sig6_V236` uses `r < 1` only for `lam < 1`, which already follows from `lam < r ≤ 1`. -/

/-- `U36g.sig6_V236` with `r ≤ 1`. -/
theorem sig6_V236_le (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x) (hq : oblX2 x 3 ≤ 1)
    (hr : oblX6 x 3 ≤ 1) : U36g.Sig6 F := by
  obtain ⟨c1, c2⟩ := U36g.lam_bounds F hO hR
  have c0 : 0 < footLam (x 2) (x 6) (x 3) := by linarith
  have c3 : footLam (x 2) (x 6) (x 3) < 1 := by linarith
  exact ⟨U36g.n0_V236 F c2, U36f.n1_V236 F c1, U36f.n5_V236 F, U36f.n3_V236 F c0 c3, U36f.n6_V236 F c0,
    U36g.n8_V236 F c3⟩

/-- `U36g.sig6neg_rupert11` with `r ≤ 1`. -/
theorem sig6neg_rupert11_le (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hR : LC126Red.HoleRows x)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hnd : U36g.Nondeg236 F) (hres : ¬ U36g.Residue236 F) :
    LCTriAny F := by
  have hS := sig6_V236_le F hO hR (by rw [← yq F]; exact hq) (by rw [← yr F]; exact hr)
  obtain ⟨d2, d4, n64, n60, n65, n40, n45, n05⟩ := hnd
  rcases lt_or_gt_of_ne d2 with h2 | h2 <;> rcases lt_or_gt_of_ne d4 with h4 | h4
  · exact U36g.q1_close hS h2 h4 n60
  · exact U36g.q3_close hS h2 h4 n64 n60 n40
  · exact U36g.q2_close hS h2 h4 n60 n65 n05
  · exact U36g.q4_close hS h2 h4 n64 n60 n65 n40 n45 n05 (fun hA => hres ⟨h2, h4, hA⟩)

/-! ### `HoleRows` on all of `C ∧ q, r ≤ 1` (no `Cell1Wire`): rows 0, 1 are `z0 ≤ z2`, `z0 ≤ z4` at `b'`
(`A8.z0_le_of_r_le`), rows 4, 5 the same at the mirror. -/

/-- Rows 0 and 1 of `HoleRows` from `OB1`, `CbarIn`, `¬ LexAny` and `r ≤ 1` (via `A8.crown_le`, `A8.not_crown26`). -/
theorem holeRows01 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL : ¬ Gen.LexAny F)
    (hr : Yf x 3 2 ≤ 1) :
    0 ≤ -Gm x 0 0 + omega3 x * Gm x 1 1 + (omega3 x - 1) * (-Gm x 0 1) ∧
    0 ≤ (Yf x 4 0 - 1) * Gm x 0 0 + Yf x 4 1 * omega3 x * Gm x 1 1 +
      ((1 - Yf x 4 0) * omega3 x - Yf x 4 1) * (-Gm x 0 1) - Yf x 4 2 * (-Gm x 0 2) -
      Yf x 4 2 * omega3 x * (-Gm x 1 2) := by
  have h34 := ChainTails3.omega34_gt_one hC
  obtain ⟨h2, h4⟩ : ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 2, capView x 1 (omega3 x) 0⟫ ∧
      ⟪x 0, capView x 1 (omega3 x) 0⟫ ≤ ⟪x 4, capView x 1 (omega3 x) 0⟫ := by
    rcases A8.crown_le F hL hC.1 h34 (by rw [← A8.yf32_eq F]; exact hr) with h | h
    · exact (A8.not_crown26 F hO hC.1 h34 h.2.1 h.2.2.2).elim
    · exact ⟨h.1, h.2.1⟩
  have eb : capView x 1 (omega3 x) 0 = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [capView, one_smul, zero_smul, add_zero]
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  obtain ⟨y40, y41, y42⟩ := TailK1aClose.yf_obl F 4
  have hrep := Cell2LC.hrep x F 4
  have c1 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c3 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  have k2 : ⟪x 2, capView x 1 (omega3 x) 0⟫ - ⟪x 0, capView x 1 (omega3 x) 0⟫ =
      -Gm x 0 0 + omega3 x * Gm x 1 1 + (omega3 x - 1) * (-Gm x 0 1) := by
    rw [← inner_sub_left, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, eb, g00, g01, g11]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_right, c1]
    ring
  have k4 : ⟪x 4, capView x 1 (omega3 x) 0⟫ - ⟪x 0, capView x 1 (omega3 x) 0⟫ =
      (Yf x 4 0 - 1) * Gm x 0 0 + Yf x 4 1 * omega3 x * Gm x 1 1 +
      ((1 - Yf x 4 0) * omega3 x - Yf x 4 1) * (-Gm x 0 1) - Yf x 4 2 * (-Gm x 0 2) -
      Yf x 4 2 * omega3 x * (-Gm x 1 2) := by
    rw [← inner_sub_left, show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, hrep, eb, g00, g01, g11, g02, g12,
      y40, y41, y42]
    simp only [inner_sub_left, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_smul_left, c1, c2,
      c3]
    ring
  exact ⟨by linarith, by linarith⟩

/-- **`HoleRows` from `OB1`, `CbarIn`, `¬ LexAny`, `q, r ≤ 1`** (all four rows, boundaries included; no
`Cell1Wire`). -/
theorem holeRows_of (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL : ¬ Gen.LexAny F)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : LC126Red.HoleRows x := by
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  obtain ⟨r0, r1⟩ := holeRows01 F hO hC hL hr
  obtain ⟨r4, r5⟩ := holeRows01 (sym24 F) (A20Mirror.ob1_comp_pi24 hO) ((cbarIn_comp_pi24 x).2 hC)
    (fun h => hL (Sym.lexAny_sym F h)) (by rw [y32]; exact hq)
  obtain ⟨c40, c41, c42⟩ := G13Q.yf_pi24_swapQ F 4 5 rfl
  have hω : omega3 (x ∘ pi24) = omega3 x := omega3_comp_pi24 x
  have g00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := by simp [Gm, frameGram, pi24]
  have g11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := by simp [Gm, frameGram, pi24]
  have g01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := by simp [Gm, frameGram, pi24]
  have g02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := by simp [Gm, frameGram, pi24]
  have g12 : Gm (x ∘ pi24) 1 2 = Gm x 1 2 := by simp [Gm, frameGram, pi24, real_inner_comm]
  rw [hω, g00, g11, g01] at r4
  rw [hω, g00, g11, g01, g02, g12, c40, c41, c42] at r5
  exact ⟨r0, r1, r4, by linarith⟩

/-- `HoleRows` on `C ∧ q, r ≤ 1`. -/
theorem holeRows_of_qr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : LC126Red.HoleRows x :=
  holeRows_of F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR) hCR.2.1.1.2.2.2.1 hq hr

/-- **Leaf**: the ties at `V236` outside `Residue236`, `q, r ≤ 1`. -/
def Tie236W (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F → ¬ U36g.Nondeg236 F → False

/-- **Leaf**: `Residue236` with both A20 endpoints failing, `q, r ≤ 1`. -/
def Res236W (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ → False

/-- **Cell 1 for a box `B`**: `C ∧ B ∧ q, r ≤ 1` is empty given the two leaves. -/
theorem cell1_of (B : BoxP) (hT : Tie236W B) (hRes : Res236W B) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hB : B x F) (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : False := by
  have hHR := holeRows_of_qr hCR hq hr
  have hO : OB1 x := hCR.1
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← yr F]; exact hr
  by_cases hR : U36g.Residue236 F
  · by_cases e3 : ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫
    · exact hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e3)
    by_cases e4 : ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫
    · exact hLx (A20Mirror.a20_lexAny_mirror' F hO hHR hq' ho hR.1 hR.2.1 e4)
    exact hRes x F s t hCR hB hq hr hR e3 e4
  · by_cases hnd : U36g.Nondeg236 F
    · exact hCR.2.2.1 (sig6neg_rupert11_le F hO hHR hq hr hnd hR)
    · exact hT x F s t hCR hB hq hr hR hnd

theorem p10SmallQR_of (hT : Tie236W P10B) (hRes : Res236W P10B) : A11.P10SmallQR :=
  fun _ _ _ _ hCR hL hR hq hr => cell1_of P10B hT hRes hCR ⟨hL, hR⟩ hq hr

theorem p13MixLQR_of (hT : Tie236W MixB) (hRes : Res236W MixB) : A11.P13MixLQR :=
  fun _ _ _ _ hCR hL hR hq hr => cell1_of MixB hT hRes hCR ⟨hL, hR⟩ hq hr

theorem p13TieTieQR_of (hT : Tie236W TTB) (hRes : Res236W TTB) : A11.P13TieTieQR :=
  fun _ _ _ _ hCR hL hR hq hr => cell1_of TTB hT hRes hCR ⟨hL, hR⟩ hq hr

/-! ## Crown leaves (`C ∧ q ≤ 1 < r`) -/

/-- B17 F5 sector A at `F5 = x5 - x0`: `N5, N8 < 0 < N7` and `RobUni` of the rim `2-5-3-6`. -/
def F5SectorA (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 5, x 5 - x 0⟫ < 0 ∧ ⟪F.N 8, x 5 - x 0⟫ < 0 ∧ 0 < ⟪F.N 7, x 5 - x 0⟫ ∧
    RobUni (fun i : ZMod 4 => ⟪x (![2, 5, 3, 6] i), x 5 - x 0⟫)

/-- Intermediate (split further by `T246B`): the strict crown (`z2 < z0`, i.e. `BoxL2`) outside B17 F5 sector A. -/
def CrownStrictNoF5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ → C2Asm.CrownA x → ¬ F5SectorA x F → False

/-- The hypotheses of `T246B.t246m_close` beyond `OB1`, `CbarIn`, `BoxL2` (view `bM x`, normal of plane `256`). -/
def T246Cond (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  FootView126.h126 x 5 < 1 ∧ -Gm x 0 2 ≤ Gm x 1 1 - Gm x 0 1 - Gm x 1 2 ∧ ⟪F.N 6, T246B.bM x⟫ < 0 ∧
    ⟪x 4 - x 6, T246B.bM x⟫ ≠ 0 ∧ ⟪F.N 2, T246B.bM x⟫ ≠ 0 ∧ ⟪F.N 3, T246B.bM x⟫ ≠ 0 ∧
    ⟪F.N 4, T246B.bM x⟫ ≠ 0 ∧ ⟪F.N 8, T246B.bM x⟫ ≠ 0

/-- B17 survivor (48) of the E5 split (`B17.b17_e5`, holds on all of `C ∧ BoxL2`). -/
def Surv48 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 ≤ ⟪F.N 8, x 2 - x 0⟫ ∨ (⟪x 1, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ ∧ ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 5, x 2 - x 0⟫)

/-- B17 survivor (35) of the V36 edge view (`B17.b17_v36`, holds on all of `C ∧ BoxL2`). -/
def Surv35 (x : Fin 7 → ℝ³) : Prop :=
  0 ≤ ⟪x 4 - x 0, x 3 - x 6⟫ ∨ ⟪x 4 - x 0, x 3 - x 6⟫ ≤ ⟪x 6 - x 0, x 3 - x 6⟫

/-- **Leaf**: strict crown, F5 sector A fails, the `T246B` hypotheses fail (B17 survivors (48), (35)). -/
def CrownStrictNoT246 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ → C2Asm.CrownA x → ¬ F5SectorA x F → ¬ T246Cond x F → Surv48 x F →
    Surv35 x → False

/-- **Leaf**: strict crown, F5 sector A fails, `T246B` applies but lands in one of the 11 bad sign patterns. -/
def CrownStrictT246Bad : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ → C2Asm.CrownA x → ¬ F5SectorA x F → T246Cond x F →
    T246M.T246mBad (sym24 F) (T246B.bM x) → Surv48 x F → Surv35 x → False

/-- **Leaf family**: the non-strict crown (`¬ z2 < z0`) inside a box corner `B`. -/
def CrownNS (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    ¬ ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ → C2Asm.CrownA x → B x F → False

/-- The non-strict half of `CrownARgt1Empty` (stated exactly). -/
def CrownARgt1NonStrict : Prop := CrownNS (fun _ _ => True)

/-- `L1a ∧ R1a ∧ a ≤ 1` (the `P10Rem2` corner). -/
def Rem2B : BoxP := fun x F => BoxL1a x F ∧ BoxR1a x F ∧ Yf x 4 0 ≤ 1
/-- `L1a ∧ R1b`. -/
def MixRB : BoxP := fun x F => BoxL1a x F ∧ BoxR1b x F

/-! ## Crown wiring -/

theorem strict_of_noF5 (h : CrownStrictNoF5) : A11.CrownARgt1Strict := by
  intro x F s t hCR hq hr hk h2 h20 hA
  by_cases hF : F5SectorA x F
  · exact hCR.2.1.1.2.2.2.1 (B17.f5_sectorA_lexAny F hF.1 hF.2.1 hF.2.2.1 hF.2.2.2)
  · exact h x F s t hCR hq hr hk h2 h20 hA hF

/-- The strict crown is `BoxL2`. -/
theorem boxL2_of_strict {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (h20 : ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫) : BoxL2 x F :=
  ⟨A8.n4V_nonpos hCR, lt_of_not_ge fun h => absurd ((C2CrownA.n7_V012_nonpos_iff F).1 h) (not_le.2 h20)⟩

theorem noF5_of (hN : CrownStrictNoT246) (hB : CrownStrictT246Bad) : CrownStrictNoF5 := by
  intro x F s t hCR hq hr hk h2 h20 hA hF
  have hb := boxL2_of_strict hCR h20
  have s48 : Surv48 x F := B17.b17_e5 hCR hb
  have s35 : Surv35 x := B17.b17_v36 hCR hb
  by_cases hT : T246Cond x F
  · obtain ⟨hh, hj, f6, t4, n2, n3, n4, n8⟩ := hT
    rcases T246B.t246m_close F hCR.1 (ChainTails3.cbarIn_of_coreRestDomain hCR) hb
      hh hj f6 t4 n2 n3 n4 n8 with hL | hBad
    · exact hCR.2.1.1.2.2.2.1 (Sym.lexAny_sym F hL)
    · exact hB x F s t hCR hq hr hk h2 h20 hA hF ⟨hh, hj, f6, t4, n2, n3, n4, n8⟩ hBad s48 s35
  · exact hN x F s t hCR hq hr hk h2 h20 hA hF hT s48 s35

theorem empty_of_strict_nonstrict (hS : A11.CrownARgt1Strict) (hN : CrownARgt1NonStrict) :
    A11.CrownARgt1Empty := by
  intro x F s t hCR hq hr hk h2 hA
  by_cases h20 : ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫
  · exact hS x F s t hCR hq hr hk h2 h20 hA
  · exact hN x F s t hCR hq hr hk h2 h20 hA trivial

/-- The non-strict crown lies in `BoxL1` (tie `z0 = z2`) and, from `q ≤ 1`, in `BoxR1`. -/
theorem boxes_of_ns {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (h20 : ¬ ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫) : BoxL1 x F ∧ BoxR1 x F := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  refine ⟨⟨A8.n4V_nonpos hCR, (C2CrownA.n7_V012_nonpos_iff F).2 (not_lt.1 h20)⟩, ?_⟩
  exact ⟨A8.n4V_nonpos hCR', A8.n7V_nonpos hCR' (by rw [y32]; exact hq)⟩

/-- **Non-strict crown** from the four box corners; `L1a ∧ R1a ∧ a > 1` by the Cell-2 assembly. -/
theorem nonstrict_of (hK0 : C2K0.C2ResK0R) (hTie : A11.C2ResTie) (hRem : CrownNS Rem2B)
    (hMR : CrownNS MixRB) (hML : CrownNS MixB) (hTT : CrownNS TTB) : CrownARgt1NonStrict := by
  intro x F s t hCR hq hr hk h2 h20 hA _
  obtain ⟨hL1, hR1⟩ := boxes_of_ns hCR hq h20
  have hRes := (A11.c2ResTie_iff.1 hTie)
  by_cases hLa : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
  · have hL : BoxL1a x F := ⟨hL1, hLa⟩
    by_cases hRa : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧ 1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
    · have hR : BoxR1a x F := ⟨hR1, hRa⟩
      by_cases ha : 1 < Yf x 4 0
      · obtain ⟨hFC, h126, hAnte⟩ := A8.pkg3 hCR
        exact G10DUWire.notRupert_of_coreRest hCR
          (C2A9.cell2_rupert_mod3 ⟨C2K0.c2ResK0_of_R hK0, hRes.1, hRes.2⟩ x F s t hCR hFC hL hR h126 hAnte
            (Or.inl hq) (Or.inr ha) hq hr)
      · exact hRem x F s t hCR hq hr hk h2 h20 hA ⟨hL, hR, not_lt.1 ha⟩
    · exact hMR x F s t hCR hq hr hk h2 h20 hA ⟨hL, hR1, hRa⟩
  · have hL : BoxL1b x F := ⟨hL1, hLa⟩
    by_cases hRa : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧ 1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
    · exact hML x F s t hCR hq hr hk h2 h20 hA ⟨hL, hR1, hRa⟩
    · exact hTT x F s t hCR hq hr hk h2 h20 hA ⟨hL, hR1, hRa⟩

/-! ## The reduction theorem -/

/-- **wire60**: the type-24 root `A8.Open58Small` from 14 named leaves (six Cell-1, eight crown; `C2K0.C2ResK0R`
and `A11.C2ResTie` are existing Props). -/
theorem open58Small_of_wire
    -- Cell 1 (`q, r ≤ 1`)
    (hT10 : Tie236W P10B) (hTMix : Tie236W MixB) (hTTT : Tie236W TTB)
    (hR10 : Res236W P10B) (hRMix : Res236W MixB) (hRTT : Res236W TTB)
    -- crown, strict (`BoxL2`)
    (hSN : CrownStrictNoT246) (hSB : CrownStrictT246Bad)
    -- crown, non-strict (`BoxL1 ∧ r > 1`)
    (hK0 : C2K0.C2ResK0R) (hTie : A11.C2ResTie) (hRem : CrownNS Rem2B) (hMR : CrownNS MixRB)
    (hML : CrownNS MixB) (hTT : CrownNS TTB) :
    A8.Open58Small :=
  A11.open58Small_of (empty_of_strict_nonstrict (strict_of_noF5 (noF5_of hSN hSB)) (nonstrict_of hK0 hTie hRem hMR hML hTT))
    (p10SmallQR_of hT10 hR10) (p13MixLQR_of hTMix hRMix) (p13TieTieQR_of hTTT hRTT)

/-! ## Equivalent forms of the leaves (for the report) -/

/-- On `C ∧ r ≤ 1`: `BoxL1b ↔ FlatL` (`a + b = 1`, `G02 = G12 = 0`), a special position. -/
theorem boxL1b_iff_flatL {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : BoxL1b x F ↔ A8.FlatL x := by
  constructor
  · intro hL
    rcases A8.flat5 hCR hL with ⟨h1, -⟩ | ⟨-, hf⟩
    · exact absurd hr (not_le.2 h1)
    · exact hf
  · intro hf
    refine ⟨A8.boxL1_of_r_le hCR hr, fun h => ?_⟩
    linarith [hf.1, h.1]

/-- On `C ∧ q ≤ 1`: `BoxR1b ↔ FlatR` (`d + f = 1`, `G01 = G12 = 0`). -/
theorem boxR1b_iff_flatR {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) : BoxR1b x F ↔ A8.FlatR x := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  exact (boxL1b_iff_flatL hCR' (by rw [y32]; exact hq)).trans (A8.flatR_iff_mirror F)

/-- On `C ∧ q, r ≤ 1` the three Cell-1 boxes are `a + b > 1 ∧ d + f > 1`, `FlatL ∧ d + f > 1`, `FlatL ∧ FlatR`. -/
theorem boxes_qr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    (P10B x F ↔ 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 5 0 + Yf x 5 2) ∧
    (MixB x F ↔ A8.FlatL x ∧ 1 < Yf x 5 0 + Yf x 5 2) ∧ (TTB x F ↔ A8.FlatL x ∧ A8.FlatR x) := by
  refine ⟨and_congr (A8.boxL1a_iff_of_r_le hCR hr) (A8.boxR1a_iff_of_q_le hCR hq),
    and_congr (boxL1b_iff_flatL hCR hr) (A8.boxR1a_iff_of_q_le hCR hq),
    and_congr (boxL1b_iff_flatL hCR hr) (boxR1b_iff_flatR hCR hq)⟩

/-- `C ∧ B ∧ r > 1` is empty (the plain form of a non-strict crown corner). -/
def RGt1Empty (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F → 1 < Yf x 3 2 → False

/-- For a corner inside `BoxL1`, the crown hypotheses are automatic: `CrownNS B ↔ RGt1Empty B`. -/
theorem crownNS_iff (B : BoxP) (hB : ∀ x F, B x F → BoxL1 x F) : CrownNS B ↔ RGt1Empty B := by
  constructor
  · intro h x F s t hCR hb hr
    obtain ⟨hq, hk, h2, hA, -⟩ := A11.crown_data_of_rgt1 hCR hr
    exact h x F s t hCR hq hr hk h2
      (fun h20 => absurd ((C2CrownA.n7_V012_nonpos_iff F).1 (hB x F hb).2) (not_le.2 h20)) hA hb
  · intro h x F s t hCR _ hr _ _ _ _ hb
    exact h x F s t hCR hb hr

theorem crownNS_rem2_iff : CrownNS Rem2B ↔ A8.P10Rem2Small := by
  rw [crownNS_iff Rem2B (fun _ _ hb => hb.1.1)]
  exact ⟨fun h x F s t hCR hL hR hr ha => h x F s t hCR ⟨hL, hR, ha⟩ hr,
    fun h x F s t hCR hb hr => h x F s t hCR hb.1 hb.2.1 hr hb.2.2⟩

theorem crownNS_mixR_iff : CrownNS MixRB ↔ RGt1Empty MixRB := crownNS_iff MixRB (fun _ _ hb => hb.1.1)
theorem crownNS_mixL_iff : CrownNS MixB ↔ RGt1Empty MixB := crownNS_iff MixB (fun _ _ hb => hb.1.1)
theorem crownNS_tt_iff : CrownNS TTB ↔ RGt1Empty TTB := crownNS_iff TTB (fun _ _ hb => hb.1.1)

/-- On `C ∧ q, r ≤ 1` the boxes are automatic: `BoxL1 ∧ BoxR1`, so the four corners `P10B`, `MixB`, `MixRB`
(`L1a ∧ R1b`), `TTB` cover. -/
theorem cover_qr {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : P10B x F ∨ MixB x F ∨ MixRB x F ∨ TTB x F := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, -, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hL1 : BoxL1 x F := A8.boxL1_of_r_le hCR hr
  have hR1 : BoxR1 x F := A8.boxL1_of_r_le hCR' (by rw [y32]; exact hq)
  by_cases hLa : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1 <;>
    by_cases hRa : 1 < Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ∧ 1 < Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1
  · exact Or.inl ⟨⟨hL1, hLa⟩, ⟨hR1, hRa⟩⟩
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hL1, hLa⟩, ⟨hR1, hRa⟩⟩))
  · exact Or.inr (Or.inl ⟨⟨hL1, hLa⟩, ⟨hR1, hRa⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨⟨hL1, hLa⟩, ⟨hR1, hRa⟩⟩))

/-- The box-free tie leaf is exactly the four per-box tie leaves (the `MixRB` one is not needed by the root). -/
theorem tie_boxfree_iff : Tie236W (fun _ _ => True) ↔
    Tie236W P10B ∧ Tie236W MixB ∧ Tie236W MixRB ∧ Tie236W TTB := by
  constructor
  · intro h
    exact ⟨fun x F s t hCR _ => h x F s t hCR trivial, fun x F s t hCR _ => h x F s t hCR trivial,
      fun x F s t hCR _ => h x F s t hCR trivial, fun x F s t hCR _ => h x F s t hCR trivial⟩
  · rintro ⟨h1, h2, h3, h4⟩ x F s t hCR _ hq hr
    rcases cover_qr hCR hq hr with hb | hb | hb | hb
    · exact h1 x F s t hCR hb hq hr
    · exact h2 x F s t hCR hb hq hr
    · exact h3 x F s t hCR hb hq hr
    · exact h4 x F s t hCR hb hq hr

/-- The same for the residue leaf. -/
theorem res_boxfree_iff : Res236W (fun _ _ => True) ↔
    Res236W P10B ∧ Res236W MixB ∧ Res236W MixRB ∧ Res236W TTB := by
  constructor
  · intro h
    exact ⟨fun x F s t hCR _ => h x F s t hCR trivial, fun x F s t hCR _ => h x F s t hCR trivial,
      fun x F s t hCR _ => h x F s t hCR trivial, fun x F s t hCR _ => h x F s t hCR trivial⟩
  · rintro ⟨h1, h2, h3, h4⟩ x F s t hCR _ hq hr
    rcases cover_qr hCR hq hr with hb | hb | hb | hb
    · exact h1 x F s t hCR hb hq hr
    · exact h2 x F s t hCR hb hq hr
    · exact h3 x F s t hCR hb hq hr
    · exact h4 x F s t hCR hb hq hr

/-! ### Monotonicity in the box and the box-free corollary -/

theorem tie_mono {B B' : BoxP} (h : ∀ x F, B x F → B' x F) (hT : Tie236W B') : Tie236W B :=
  fun x F s t hCR hb => hT x F s t hCR (h x F hb)

theorem res_mono {B B' : BoxP} (h : ∀ x F, B x F → B' x F) (hR : Res236W B') : Res236W B :=
  fun x F s t hCR hb => hR x F s t hCR (h x F hb)

/-- **wire60, box-free Cell-1 leaves** (the form the `Residue236` / tie work actually addresses). -/
theorem open58Small_of_wire_boxfree (hT : Tie236W (fun _ _ => True)) (hR : Res236W (fun _ _ => True))
    (hSN : CrownStrictNoT246) (hSB : CrownStrictT246Bad)
    (hK0 : C2K0.C2ResK0R) (hTie : A11.C2ResTie) (hRem : A8.P10Rem2Small) (hMR : RGt1Empty MixRB)
    (hML : RGt1Empty MixB) (hTT : RGt1Empty TTB) : A8.Open58Small :=
  open58Small_of_wire (tie_mono (fun _ _ _ => trivial) hT) (tie_mono (fun _ _ _ => trivial) hT)
    (tie_mono (fun _ _ _ => trivial) hT) (res_mono (fun _ _ _ => trivial) hR) (res_mono (fun _ _ _ => trivial) hR)
    (res_mono (fun _ _ _ => trivial) hR) hSN hSB hK0 hTie (crownNS_rem2_iff.2 hRem) (crownNS_mixR_iff.2 hMR)
    (crownNS_mixL_iff.2 hML) (crownNS_tt_iff.2 hTT)

end Minimality.Wire60
