module

public import Minimality.A20OrbitMirror
public import Minimality.A8
public import Minimality.Cell3
public import Minimality.Type24ChamberAssembly

@[expose] public section

set_option autoImplicit false

/-!
# Type 24 on `OB1`: what is left with vertex `3` in the box `q, r ≤ 1`

In the frame with origin `1` and axes to `0`, `2`, `6`, vertex `3` is `(p, q, r)`.  `Cell3.coreRest_qr_le` shows `q ≤ 1` and `r ≤ 1` for a solid without
an inward motion.  Then `HoleRows` holds (`holeRows_of_qr`), and the solid is either in `Residue236`, where the views `A20` and their mirror images leave
`Res236W`, or not (`OffRes236W`).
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

/-- **Leaf**: everything outside `Residue236`, `q, r ≤ 1`. -/
def OffRes236W (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → ¬ U36g.Residue236 F → False

/-- **Leaf**: `Residue236` with both A20 endpoints failing, `q, r ≤ 1`. -/
def Res236W (B : BoxP) : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → B x F →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ → False

/-- **Cell 1 for a box `B`**: `C ∧ B ∧ q, r ≤ 1` is empty given the two leaves. -/
private theorem cell1_of (B : BoxP) (hT : OffRes236W B) (hRes : Res236W B) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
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
  · exact hT x F s t hCR hB hq hr hR

/-- **The root of type 24 on `OB1`**: `CoreRest` from the two leaves with `q, r ≤ 1`.  If `q > 1` or `r > 1`, there is an inward motion
(`Cell3.coreRest_qr_le`). -/
theorem coreRest_of_wire (hT : OffRes236W (fun _ _ => True)) (hR : Res236W (fun _ _ => True)) : T24.ChamberAssembly.CoreRest := by
  intro x F hO hH hL hF s t hs ht hx3 hnR
  have hCR : CoreRestDomain x F s t := ⟨hO, hH, hL, hF, hs, ht, hx3, hnR⟩
  obtain ⟨hq, hr⟩ := Cell3.coreRest_qr_le hCR
  exact (cell1_of _ hT hR hCR trivial hq hr).elim

end Minimality.Wire60
