module

public import Minimality.A8
public import Minimality.Cell2Asm
public import Minimality.C2A9
public import Minimality.C2K0
public import Minimality.OffBandShape

@[expose] public section

set_option autoImplicit false

/-!
# A11 (Astra, w727/astraA11.md) section 3: the single missing crown lemma and its payoff

* `CrownARgt1Empty`: crown A at `b' = bE9 x` is impossible on `CoreRestDomain` with `q ≤ 1 < r`, `κ ≥ 0`,
  `N2·(x6 - x3) > 0` (OPEN; a named Prop).  `CrownARgt1Strict`: the same with `z2 < z0` (milestone).
* `crown_data_of_rgt1`: `C ∧ r > 1 ⟹ q ≤ 1 ∧ κ ≥ 0 ∧ N2·(x6 - x3) > 0 ∧ CrownA ∧ (N7·V > 0 → z2 < z0)`
  (A11 (1) and §3: `L2` by the `N7` sign, `L1a` by the `p + q > 1` crown-B exclusion, `L1b` by `A8.flat5` + `RN7`).
* `coreRest_qr_le`: `CrownARgt1Empty ⟹ C ⟹ q ≤ 1 ∧ r ≤ 1`.
* `boxR2_false`, `p12_of_strict`: `CrownARgt1Strict ⟹` all three P12 conjuncts.
* `c2Res_of_empty`: `CrownARgt1Empty ⟹ C2ResK0R ∧ C2ResTieQ1 ∧ C2ResTieE5`, `P10Rem2Small`.
* `open58Small_of`: `CrownARgt1Empty` + the three `q, r ≤ 1` statements ⟹ `A8.Open58Small`.
-/

namespace Minimality.A11

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.LexCell
  Minimality.T24.Sym Minimality.T24.Corner Minimality.ChainAssembly Minimality.FootView012
  Minimality.Frame Minimality.TailK2Close Minimality.MidAssembly

open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-! ### The named open statement -/

/-- **A11 §3 (open)**: crown A on `C`, `q ≤ 1 < r`, `κ ≥ 0`, `N2·(x6 - x3) > 0` is empty. -/
def CrownARgt1Empty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    C2Asm.CrownA x → False

/-- **A11 §3 milestone (open)**: `CrownARgt1Empty` restricted to `z2 < z0`. -/
def CrownARgt1Strict : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → 1 < Yf x 3 2 → 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ → 0 < ⟪F.N 2, x 6 - x 3⟫ →
    ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ → C2Asm.CrownA x → False

theorem strict_of_empty (h : CrownARgt1Empty) : CrownARgt1Strict :=
  fun x F s t hCR hq hr hk h2 _ hA => h x F s t hCR hq hr hk h2 hA

/-! ### Crown B is impossible when `p + q > 1` (the crown-B part of `C2Asm.cell2_ctx`, no box, no `gdet`) -/

theorem crownB_false_pq (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : 1 < oblX6 x 3) (hq : oblX2 x 3 ≤ 1)
    (hpq : 1 < oblX0 x 3 + oblX2 x 3) (hk : 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫) (hB : C2Asm.CrownB x) : False := by
  have ho := C2E9.omega3_pos_of_r F hr
  rcases le_or_gt (oblX6 x 4) (oblX6 x 3) with hcr | hcr
  · exact C2Asm.crownB_false_cle F ho hk hcr hB
  obtain ⟨hbq, hpa⟩ := C2A9.shape_1b F hk hcr hq hpq
  have hz6 := C2Asm.z6_le_z1 hO ho
  by_cases hz0 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 1, C2E9.bE9 x⟫
  · have := K1Switch.z4_lt_z3_of_z0_nonpos F ho hbq.le hcr hz0 hz6 (Or.inr (Or.inl hbq))
    linarith [hB.2.2.2]
  push Not at hz0
  have hz0' : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by linarith
  by_cases hy : 0 ≤ oblX6 x 3 * (1 - oblX2 x 4) - oblX6 x 4 * (1 - oblX2 x 3)
  · exact C2Asm.crownB_false_y9' F hq hy hz0' hB
  push Not at hy
  have hq1 : oblX2 x 3 < 1 := by
    rcases hq.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hy hbq
      nlinarith
  exact C2E9.crownB_false_1b F hy.le hbq hq1 hpa hz0' (sub_nonpos.2 hz6) hB

/-! ### `RN7` lies in crown A -/

/-- `RN7` (`N7·V = 0`, `h3 ≥ 1 > h4`) gives `z0 = z2`, `z4 < z0 ≤ z3` at `bE9`, hence crown A. -/
theorem crownA_of_rn7 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hRN : G13Corner3Proof.RN7 x F) :
    C2Asm.CrownA x := by
  obtain ⟨-, h7, -, -, -, -, -, h3, h4⟩ := hRN
  have e7 := C2CrownA.n7_V012_eq_bE9 F
  rw [h7] at e7
  have hk := F.neg 7 1 (by decide)
  have hz02 : ⟪x 2, C2E9.bE9 x⟫ - ⟪x 0, C2E9.bE9 x⟫ = 0 := by
    rcases mul_eq_zero.1 e7.symm with h' | h'
    · exact absurd h' hk.ne
    · exact h'
  obtain ⟨hA, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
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
  have hV : V012 x = (Gm x 1 1 - Gm x 0 1) • C2E9.bE9 x := by
    rw [V012_eq, hBw, C2E9.bE9, capView]; module
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
  obtain ⟨h0, -, -⟩ := FootView012b.h012_026 F hMpos.ne'
  rw [h012_eq_def, div_eq_one_iff_eq hMpos.ne'] at h0
  rw [h012_eq_def, le_div_iff₀ hMpos] at h3
  rw [h012_eq_def, div_lt_one hMpos] at h4
  have i3 : ⟪x 0 - x 1, V012 x⟫ ≤ ⟪x 3 - x 1, V012 x⟫ := by linarith
  have i4 : ⟪x 4 - x 1, V012 x⟫ < ⟪x 0 - x 1, V012 x⟫ := by linarith
  rw [hV, real_inner_smul_right, real_inner_smul_right] at i3 i4
  have i3' := le_of_mul_le_mul_left i3 hA
  have i4' := lt_of_mul_lt_mul_left i4 hA.le
  simp only [inner_sub_left] at i3' i4'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### A11 (1) and §3: every `r > 1` point of `C` is in the common crown -/

/-- **A11 (1) + §3**: `C ∧ r > 1 ⟹ q ≤ 1 ∧ κ ≥ 0 ∧ N2·(x6 - x3) > 0 ∧ CrownA ∧ (L2 sign → z2 < z0)`. -/
theorem crown_data_of_rgt1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) :
    Yf x 3 1 ≤ 1 ∧ 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ ∧ 0 < ⟪F.N 2, x 6 - x 3⟫ ∧ C2Asm.CrownA x ∧
      (0 < ⟪F.N 7, V012 x⟫ → ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫) := by
  have hq : Yf x 3 1 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_right (not_le.2 hr)
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hH := hCR.2.1
  have hLx : ¬ Gen.LexAny F := hH.1.2.2.2.1
  have hFCF : ¬ T24.Z0.FacetCellF F := hH.1.2.1
  have hO : OB1 x := hCR.1
  have hk : 0 ≤ ⟪F.N 3, C2E9.bE9 x⟫ := by
    by_contra hk
    push Not at hk
    obtain ⟨-, hfr⟩ := C2Asm.nocell_bq_fr F hCR.2.2.2.2.1 hCR.2.2.2.2.2.1 hCR.2.2.2.2.2.2.1 hFCF
    exact K1Switch.k1_switch_hl F hH.1 hr' hk hfr (C2Asm.c_lt_r_of_k1 F hk hFCF)
  have h2 := OffBandShape.n2u_pos F (A8.gdet'_neg_of_r hCR hr)
  have hAB : C2Asm.CrownA x ∨ C2Asm.CrownB x := by
    rcases hk.lt_or_eq with hk | hk
    · exact C2E9.e9p0234_fail_r F hLx hr' hk
    · exact C2K0.crown_k0 F hLx hr' hk.symm
  have hstrict : 0 < ⟪F.N 7, V012 x⟫ → ⟪x 2, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ := by
    intro h7
    by_contra h
    push Not at h
    exact absurd ((C2CrownA.n7_V012_nonpos_iff F).2 h) (not_le.2 h7)
  refine ⟨hq, hk, h2, ?_, hstrict⟩
  by_cases h7 : 0 < ⟪F.N 7, V012 x⟫
  · rcases hAB with hA | hB
    · exact hA
    · exact absurd ((C2CrownA.n7_V012_nonpos_iff F).2 hB.1) (not_le.2 h7)
  have hL1 : BoxL1 x F := ⟨A8.n4V_nonpos hCR, not_lt.1 h7⟩
  by_cases hab : 1 < Yf x 4 0 + Yf x 4 1 ∧ 1 < Yf x 3 0 + Yf x 3 1
  · rcases hAB with hA | hB
    · exact hA
    · have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hab.2
      exact (crownB_false_pq F hO hr' hq' hpq hk hB).elim
  · rcases A8.flat5 hCR ⟨hL1, hab⟩ with ⟨-, hRN⟩ | ⟨hr1, -⟩
    · exact crownA_of_rn7 F hO hRN
    · exact absurd hr1 (not_le.2 hr)

/-! ### (a) `CrownARgt1Empty ⟹ q, r ≤ 1` on `C` -/

theorem coreRest_r_le (hE : CrownARgt1Empty) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : Yf x 3 2 ≤ 1 := by
  by_contra hr
  push Not at hr
  obtain ⟨hq, hk, h2, hA, -⟩ := crown_data_of_rgt1 hCR hr
  exact hE x F s t hCR hq hr hk h2 hA

/-- **A11 §3 payoff (a)**. -/
theorem coreRest_qr_le (hE : CrownARgt1Empty) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : Yf x 3 1 ≤ 1 ∧ Yf x 3 2 ≤ 1 := by
  refine ⟨?_, coreRest_r_le hE hCR⟩
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have h := coreRest_r_le hE hCR'
  rwa [(G13Q.yf_pi24_swapQ F 3 3 rfl).2.2] at h

/-! ### (b) `CrownARgt1Strict ⟹` the three P12 conjuncts -/

/-- `L2` is empty under the strict milestone. -/
theorem boxL2_false (hS : CrownARgt1Strict) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hL2 : BoxL2 x F) : False := by
  have hr := A8.r_gt_of_n7_pos hCR hL2.2
  obtain ⟨hq, hk, h2, hA, hs⟩ := crown_data_of_rgt1 hCR hr
  exact hS x F s t hCR hq hr hk h2 (hs hL2.2) hA

/-- `R2` is empty under the strict milestone (`L2` at the mirror). -/
theorem boxR2_false (hS : CrownARgt1Strict) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) (hR2 : BoxR2 x F) : False :=
  boxL2_false hS (G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)) hR2

/-- **A11 §3 payoff (b)**. -/
theorem p12_of_strict (hS : CrownARgt1Strict) :
    A8.P12CellASmall ∧ A8.P12CellBSmall ∧ A8.P12CellCSmall :=
  ⟨fun _ _ _ _ hCR hR2 _ => boxR2_false hS hCR hR2, fun _ _ _ _ hCR hR2 _ _ => boxR2_false hS hCR hR2,
    fun _ _ _ _ hCR hR2 _ _ => boxR2_false hS hCR hR2⟩

/-! ### (c) `CrownARgt1Empty ⟹` the Cell-2 residues and `P10Rem2Small` -/

theorem c2Ctx_false (hE : CrownARgt1Empty) {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t) :
    False :=
  absurd (coreRest_r_le hE C.1) (not_le.2 C.2.2.2.2.2.2.2.1)

/-- **A11 §3 payoff (c)**: the three named Cell-2 residues. -/
theorem c2Res_of_empty (hE : CrownARgt1Empty) :
    C2K0.C2ResK0R ∧ C2Asm.C2ResTieQ1 ∧ C2Asm.C2ResTieE5 :=
  ⟨fun _ _ _ _ C _ _ _ _ _ _ => (c2Ctx_false hE C).elim,
    fun _ _ _ _ C _ _ _ => (c2Ctx_false hE C).elim,
    fun _ _ _ _ C _ _ _ _ => (c2Ctx_false hE C).elim⟩

theorem p10Rem2_of_empty (hE : CrownARgt1Empty) : A8.P10Rem2Small :=
  fun _ _ _ _ hCR _ _ hr _ => absurd (coreRest_r_le hE hCR) (not_le.2 hr)

/-! ### What remains: the `q, r ≤ 1` parts of `P10Small`, `P13MixLSmall`, `P13TieTieSmall` -/

def P10SmallQR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → False

def P13MixLQR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1b x F → BoxR1a x F → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → False

def P13TieTieQR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1b x F → BoxR1b x F → Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → False

/-- **A11 §3**: `CrownARgt1Empty` and the three `q, r ≤ 1` statements give `A8.Open58Small`. -/
theorem open58Small_of (hE : CrownARgt1Empty) (h10 : P10SmallQR) (hM : P13MixLQR) (hT : P13TieTieQR) :
    A8.Open58Small :=
  ⟨fun x F s t hCR hL hR => h10 x F s t hCR hL hR (coreRest_qr_le hE hCR).1 (coreRest_qr_le hE hCR).2,
    p12_of_strict (strict_of_empty hE),
    fun x F s t hCR hL hR => hM x F s t hCR hL hR (coreRest_qr_le hE hCR).1 (coreRest_qr_le hE hCR).2,
    fun x F s t hCR hL hR => hT x F s t hCR hL hR (coreRest_qr_le hE hCR).1 (coreRest_qr_le hE hCR).2⟩

/-- The `q, r ≤ 1` statements are also necessary (they are special cases). -/
theorem open58Small_iff (hE : CrownARgt1Empty) :
    A8.Open58Small ↔ P10SmallQR ∧ P13MixLQR ∧ P13TieTieQR := by
  constructor
  · rintro ⟨h10, -, hM, hT⟩
    exact ⟨fun x F s t hCR hL hR _ _ => h10 x F s t hCR hL hR, fun x F s t hCR hL hR _ _ => hM x F s t hCR hL hR,
      fun x F s t hCR hL hR _ _ => hT x F s t hCR hL hR⟩
  · rintro ⟨h10, hM, hT⟩
    exact open58Small_of hE h10 hM hT

/-! ## Job 2 (A11 §1a-§1b): the Cell-2 compositions -/

theorem strict_iff_boxL2 : CrownARgt1Strict ↔
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → ¬ BoxL2 x F := by
  constructor
  · intro hS x F s t hCR hL2
    exact boxL2_false hS hCR hL2
  · intro h x F s t hCR _ _ _ _ h20 _
    refine h x F s t hCR ⟨A8.n4V_nonpos hCR, ?_⟩
    by_contra h7
    exact absurd ((C2CrownA.n7_V012_nonpos_iff F).1 (not_lt.1 h7)) (not_le.2 h20)

/-- `CrownARgt1Empty` is exactly `r ≤ 1` on `C`. -/
theorem empty_iff_r_le : CrownARgt1Empty ↔
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t → Yf x 3 2 ≤ 1 := by
  constructor
  · intro hE x F s t hCR
    exact coreRest_r_le hE hCR
  · intro h x F s t hCR _ hr _ _ _
    exact absurd (h x F s t hCR) (not_le.2 hr)

/-- **A11 (2)**: `C ∧ r > 1 ∧ L1a ⟹ z0 = z2, z4 ≤ z0 ≤ z3, z4 < z3, z1 < z0, z6 < z1` at `bE9` (`κ = 0` included). -/
theorem tie_rows_of_L1a {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hL : BoxL1a x F) :
    ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫ ∧ ⟪x 4, C2E9.bE9 x⟫ ≤ ⟪x 0, C2E9.bE9 x⟫ ∧
    ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ ∧ ⟪x 4, C2E9.bE9 x⟫ < ⟪x 3, C2E9.bE9 x⟫ ∧
    ⟪x 1, C2E9.bE9 x⟫ < ⟪x 0, C2E9.bE9 x⟫ ∧ ⟪x 6, C2E9.bE9 x⟫ < ⟪x 1, C2E9.bE9 x⟫ := by
  obtain ⟨-, -, -, hA, -⟩ := crown_data_of_rgt1 hCR hr
  obtain ⟨-, -, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have ho := C2E9.omega3_pos_of_r F hr'
  have htie := le_antisymm ((C2CrownA.n7_V012_nonpos_iff F).1 hL.1.2) hA.1
  have hz0 : 0 < ⟪x 0, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ := by
    by_contra hz
    push Not at hz
    exact C2E9.crownA_false_of_z0_nonpos F ho hz hA.1
  have h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫ := by rw [htie]; exact hA.2.1
  exact ⟨htie, hA.2.2.1, h03, C2CrownA.tie_z4_lt_z3 F htie hA.2.2.1 h03 hz0, by linarith,
    C2CrownA.tie_z6_lt F htie hA.2.2.1 (C2CrownA.ab_of_boxL1a F hL) hz0⟩

/-- Algebraic core of the `q = 1` endpoint of `z6 < z2` at `e = x2 - x0` (A11 §1b): weak inequality from the tie
and `z0 ≤ z3`; equality forces `G01 = G12 = 0`, `G02 = -G11`, `G00 = ω G11`, and then the mirror tie-04 row
`⟪x5 - x0, x3 - x2⟫ = 0` contradicts the Cauchy-Schwarz bound for `e0, e6`. -/
theorem z62_alg_q1 (e0 e2 e6 : ℝ³) (p q r w d e f : ℝ) (hq1 : q = 1) (hp : 0 < p) (hf : 0 < f) (hw0 : 0 < w)
    (hw : w * p = q + r - 1) (h01 : ⟪e0, e2⟫ ≤ 0) (h26 : ⟪e2, e6⟫ ≤ 0)
    (hcs : 0 < ⟪e0, e0⟫ * ⟪e6, e6⟫ - ⟪e0, e6⟫ ^ 2)
    (htie : ⟪e2 - e0, e0 + w • e2⟫ = 0) (h30 : 0 ≤ ⟪(p • e0 + q • e2 + r • e6) - e0, e0 + w • e2⟫)
    (h04 : ⟪(d • e0 + e • e2 + f • e6) - e0, (p • e0 + q • e2 + r • e6) - e2⟫ = 0) :
    ⟪e6, e2 - e0⟫ < ⟪e2, e2 - e0⟫ := by
  subst hq1
  have hr : r = w * p := by linarith
  subst hr
  have c02 := real_inner_comm e0 e2
  have c06 := real_inner_comm e0 e6
  have c26 := real_inner_comm e2 e6
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, c02, c06, c26] at htie h30 h04 ⊢
  have ha : ⟪e0, e0⟫ = ⟪e0, e2⟫ + w * ⟪e2, e2⟫ - w * ⟪e0, e2⟫ := by linarith
  rw [ha] at h30
  have hpA : 0 ≤ p * (⟪e0, e2⟫ + w * ⟪e2, e2⟫ + w * ⟪e0, e6⟫ + w ^ 2 * ⟪e2, e6⟫) := by nlinarith [h30]
  have hA : 0 ≤ ⟪e0, e2⟫ + w * ⟪e2, e2⟫ + w * ⟪e0, e6⟫ + w ^ 2 * ⟪e2, e6⟫ := by
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hp (neg_pos.2 hn)]
  by_contra hlt
  push Not at hlt
  have key : w * (⟪e2, e2⟫ - ⟪e0, e2⟫ - ⟪e2, e6⟫ + ⟪e0, e6⟫) =
      (⟪e0, e2⟫ + w * ⟪e2, e2⟫ + w * ⟪e0, e6⟫ + w ^ 2 * ⟪e2, e6⟫) + (-⟪e0, e2⟫) * (1 + w) +
        (-⟪e2, e6⟫) * (w * (1 + w)) := by ring
  have hneg : w * (⟪e2, e2⟫ - ⟪e0, e2⟫ - ⟪e2, e6⟫ + ⟪e0, e6⟫) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw0.le (by linarith)
  have t1 : 0 ≤ (-⟪e0, e2⟫) * (1 + w) := mul_nonneg (by linarith) (by linarith)
  have t2 : 0 ≤ (-⟪e2, e6⟫) * (w * (1 + w)) := mul_nonneg (by linarith) (by positivity)
  have hb : ⟪e0, e2⟫ = 0 := by
    have : (-⟪e0, e2⟫) * (1 + w) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hk : ⟪e2, e6⟫ = 0 := by
    have : (-⟪e2, e6⟫) * (w * (1 + w)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · nlinarith
  have hsum : w * (⟪e2, e2⟫ + ⟪e0, e6⟫) = 0 := by
    have : ⟪e0, e2⟫ + w * ⟪e2, e2⟫ + w * ⟪e0, e6⟫ + w ^ 2 * ⟪e2, e6⟫ = 0 := by linarith
    rw [hb, hk] at this
    linear_combination this
  have hg : ⟪e0, e6⟫ = -⟪e2, e2⟫ := by
    rcases mul_eq_zero.1 hsum with h | h
    · linarith
    · linarith
  have ha' : ⟪e0, e0⟫ = w * ⟪e2, e2⟫ := by rw [ha, hb]; ring
  rw [ha', hb, hk, hg] at h04
  rw [ha', hg] at hcs
  have h04' : p * f * (w * ⟪e6, e6⟫ - ⟪e2, e2⟫) = 0 := by linear_combination h04
  have hY : w * ⟪e6, e6⟫ - ⟪e2, e2⟫ = 0 := by
    rcases mul_eq_zero.1 h04' with h | h
    · exact absurd h (mul_pos hp hf).ne'
    · exact h
  have : w * ⟪e2, e2⟫ * ⟪e6, e6⟫ - (-⟪e2, e2⟫) ^ 2 = ⟪e2, e2⟫ * (w * ⟪e6, e6⟫ - ⟪e2, e2⟫) := by ring
  rw [this, hY, mul_zero] at hcs
  exact lt_irrefl 0 hcs

/-- The `q = 1` endpoint at `x`, given the mirror tie-04 row `⟪x0, x3 - x2⟫ = ⟪x5, x3 - x2⟫`. -/
theorem z6_lt_z2_e_q1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hq : oblX2 x 3 = 1)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫)
    (h04 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫) : ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hf : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hr : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hw := C2E36.omega3_mul_X0 F
  have ho : 0 < omega3 x := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  have hrep3 := Minimality.Cell2LC.hrep x F 3
  have hrep5 := Minimality.Cell2LC.hrep x F 5
  have eb : C2E9.bE9 x = (x 0 - x 1) + omega3 x • (x 2 - x 1) := by
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero]
  have h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := hO.1
  have h26 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := hO.2.2
  have key := z62_alg_q1 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (omega3 x)
    (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) hq hp hf ho hw h01 h26 (C2K0.cs06 F) ?_ ?_ ?_
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    rw [e1, inner_sub_left, inner_sub_left] at key
    linarith
  · have e1 : x 2 - x 1 - (x 0 - x 1) = x 2 - x 0 := by abel
    rw [e1, ← eb, inner_sub_left, htie, sub_self]
  · have e1 : oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) - (x 0 - x 1) =
        x 3 - x 0 := by rw [← hrep3]; abel
    rw [e1, ← eb, inner_sub_left]
    linarith
  · have e5 : oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) - (x 0 - x 1) =
        x 5 - x 0 := by rw [← hrep5]; abel
    have e3 : oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) - (x 2 - x 1) =
        x 3 - x 2 := by rw [← hrep3]; abel
    rw [e5, e3, inner_sub_left]
    linarith

/-- **A11 §1b endpoint**: on `C` with `q = 1`, the tie and `z0 ≤ z3` at `bE9` give `z6 < z2` at `e = x2 - x0`
(the mirror `TailFacetTieWeak` endpoint supplies the tie-04 row; no `r > 1`, no `p + q > 1`). -/
theorem z6_lt_z2_e_q1' {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hq : oblX2 x 3 = 1)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hC' := ChainTails3.cbarIn_of_coreRestDomain hCR'
  have hL' : ¬ Gen.LexAny (sym24 F) := hCR'.2.1.1.2.2.2.1
  have hc3' : oblX6 (x ∘ pi24) 3 = 1 := by
    obtain ⟨-, y31, -⟩ := TailK1aClose.yf_obl F 3
    obtain ⟨-, -, y32'⟩ := TailK1aClose.yf_obl (sym24 F) 3
    rw [← y32', (G13Q.yf_pi24_swapQ F 3 3 rfl).2.2, y31, hq]
  have h16 := TailFacetTieWeak.h16_of_ob1 (sym24 F) hCR'.1 hc3'
  have h04 : ⟪x 0, x 3 - x 2⟫ = ⟪x 5, x 3 - x 2⟫ := by
    by_contra hne
    exact hL' (TailFacetTieWeak.c3eq1_closed_weak (sym24 F) hC' hc3' h16 (fun h => hne h.1))
  exact z6_lt_z2_e_q1 F hCR.1 hq htie h03 h04

/-- **A11 (3)**: `z3(E) < z6(E) < z2(E)` on `C`, `r > 1`, `q ≤ 1`, `p + q > 1`, tie, `z0 ≤ z3`. -/
theorem tie_e_rows {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < oblX6 x 3)
    (hq : oblX2 x 3 ≤ 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    ⟪x 3, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ ∧ ⟪x 6, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  rcases hq.lt_or_eq with hq1 | hq1
  · exact ⟨C2Up025.z3_lt_z6_e F hCR.1 hr hq1 hpq htie h03, C2Up025.z6_lt_z2_e F hCR.1 hr hq1 hpq htie h03⟩
  · have h62 := z6_lt_z2_e_q1' hCR hq1 htie h03
    have e3 := C2Up025.z3_sub_z6 F htie
    refine ⟨?_, h62⟩
    have : (oblX6 x 3 - 1) * (⟪x 6, x 2 - x 0⟫ - ⟪x 2, x 2 - x 0⟫) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by linarith)
    linarith

/-- **A11 §1b**: on the tie slice of `C`, `E5Res` is impossible (`q = 1` included). -/
theorem not_e5Res {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : 1 < oblX6 x 3)
    (hq : oblX2 x 3 ≤ 1) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    ¬ C2Up025.E5Res x F := by
  rintro ⟨h346, h2⟩
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  obtain ⟨h36, h62⟩ := tie_e_rows hCR hr hq hpq htie h03
  have h12 := C2Up025.z1_lt_z2_e F hCR.1
  apply hL
  rcases lt_or_ge ⟪x 6, x 2 - x 0⟫ ⟪x 1, x 2 - x 0⟫ with h61 | h16
  · rcases lt_or_ge ⟪x 3, x 2 - x 0⟫ ⟪x 5, x 2 - x 0⟫ with h35 | h53
    · exact C2Up025.e5_P1' F h346 h61 h12 h35
    · exact C2Up025.e5_P1 F h346 h36 h61 (by linarith)
  · exact C2Up025.e5_P2 F h346 (h2 h16) h36 (C2Up025.z0_lt_z1_e F hCR.1)

/-- The merged tie residue (no `q` split, no `E5Res` hypothesis). -/
def C2ResTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), C2Asm.C2Ctx x F s t →
    0 < ⟪F.N 3, C2E9.bE9 x⟫ → C2CrownA.Cell2TieRes x → IsRupert (univ.image x)

/-- **A11 §1b absorption**: `C2ResTieQ1 ∧ C2ResTieE5 ↔ C2ResTie`. -/
theorem c2ResTie_iff : C2ResTie ↔ C2Asm.C2ResTieQ1 ∧ C2Asm.C2ResTieE5 := by
  constructor
  · intro h
    exact ⟨fun x F s t C hk hres _ => h x F s t C hk hres, fun x F s t C hk hres _ _ => h x F s t C hk hres⟩
  · rintro ⟨h1, h2⟩ x F s t C hk hres
    obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
    have hq : oblX2 x 3 ≤ 1 := by rw [← y31]; exact C.2.2.2.2.2.2.1
    have hr : 1 < oblX6 x 3 := by rw [← y32]; exact C.2.2.2.2.2.2.2.1
    have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact C.2.2.1.2.2
    have hE := not_e5Res C.1 hr hq hpq hres.1 hres.2.2.2.2.1
    rcases hq.lt_or_eq with hq1 | hq1
    · exact h2 x F s t C hk hres hq1 hE
    · exact h1 x F s t C hk hres hq1


/-! ## Job 2 (A11 §1c): `C ∧ L1a ∧ r > 1 ⟹ RN7` with the strict beta sign -/

/-- On the tie `z0 = z2` at `bE9`, `V012 = A • bE9` (`A = G11 - G01`). -/
theorem v012_eq_of_tie (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) :
    V012 x = (Gm x 1 1 - Gm x 0 1) • C2E9.bE9 x := by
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
  rw [V012_eq, hBw, C2E9.bE9, capView]; module

/-- On the tie, `z0 ≤ z3` at `bE9` gives `h3 ≥ 1`. -/
theorem h3_ge_of_tie (F : S0xFac 9 s0x_S24 x) (hO : OB1 x)
    (htie : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 2, C2E9.bE9 x⟫) (h03 : ⟪x 0, C2E9.bE9 x⟫ ≤ ⟪x 3, C2E9.bE9 x⟫) :
    1 ≤ h012 x 3 := by
  obtain ⟨hA, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
  obtain ⟨h0, -, -⟩ := FootView012b.h012_026 F hMpos.ne'
  rw [h012_eq_def, div_eq_one_iff_eq hMpos.ne'] at h0
  rw [h012_eq_def, le_div_iff₀ hMpos]
  have hV := v012_eq_of_tie htie
  have : ⟪x 0 - x 1, V012 x⟫ ≤ ⟪x 3 - x 1, V012 x⟫ := by
    rw [hV, real_inner_smul_right, real_inner_smul_right]
    apply mul_le_mul_of_nonneg_left _ hA.le
    simp only [inner_sub_left]; linarith
  linarith

/-- **A11 (4)**: `C ∧ L1a ∧ r > 1 ⟹ RN7 ∧ N7·(-N0) > 0` (no bound on `a`, `c`, `d`; `κ = 0` included). -/
theorem rn7_of_L1a {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hL : BoxL1a x F) :
    G13Corner3Proof.RN7 x F ∧ 0 < ⟪F.N 7, -F.N 0⟫ := by
  obtain ⟨htie, -, h03, -, -, -⟩ := tie_rows_of_L1a hCR hr hL
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hq : Yf x 3 1 ≤ 1 := (Cell3.coreRest_q_le_or_r_le hCR).resolve_right (not_le.2 hr)
  have hq' : oblX2 x 3 ≤ 1 := by rw [← y31]; exact hq
  have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hL.2.2
  have h7 : ⟪F.N 7, V012 x⟫ = 0 := by rw [C2CrownA.n7_V012_eq_bE9 F, htie, sub_self, mul_zero]
  have h3 := h3_ge_of_tie F hCR.1 htie h03
  have h5 := G10Corner.h5_gt_one_of_h3 F hCR h3
  have hch := T24.chamber24_of_hole hCR
  have hτ := G13Corner4Proof.tau025_pos F hch hCR.1 h5
  obtain ⟨ρ, hρ, hV⟩ := G13Corner8Proof.v025_eq_neg_smul F hCR h5
  have hW := G13Corner4Proof.n7_W F h7
  have h62 := (tie_e_rows hCR hr' hq' hpq htie h03).2
  have hn7 := C2Tie.n7_V025_tie F htie
  obtain ⟨-, -, y52⟩ := TailK1aClose.yf_obl F 5
  have hf : 0 < Yf x 5 2 := by rw [y52]; exact (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have hk7 := F.neg 7 1 (by decide)
  have ho := C2E9.omega3_pos_of_r F hr'
  have a : 0 < Yf x 5 2 * (-F.f 7 (x 1)) * (1 + omega3 x) :=
    mul_pos (mul_pos hf (neg_pos.2 hk7)) (by linarith)
  have b : ⟪x 2 - x 0, x 6 - x 2⟫ < 0 := by rw [real_inner_comm, inner_sub_left]; linarith
  have hneg : ⟪F.N 7, Minimality.FootView025.V025 x⟫ < 0 := by
    have e : -(Yf x 5 2) * F.f 7 (x 1) * (1 + omega3 x) * ⟪x 2 - x 0, x 6 - x 2⟫ =
        (Yf x 5 2 * (-F.f 7 (x 1)) * (1 + omega3 x)) * ⟪x 2 - x 0, x 6 - x 2⟫ := by ring
    rw [hn7, e]; exact mul_neg_of_pos_of_neg a b
  rw [hV, real_inner_smul_right, hW] at hneg
  have hb : 0 < ⟪F.N 7, -F.N 0⟫ := by
    by_contra hn
    push Not at hn
    have t1 := mul_nonpos_of_nonneg_of_nonpos hτ.le hn
    have t2 := mul_nonneg_of_nonpos_of_nonpos hρ.le t1
    linarith
  refine ⟨?_, hb⟩
  rcases G10Corner.corner_status F hCR hL with h | h | h | h
  · exact absurd h (G10DUWire.notRupert_of_coreRest hCR)
  · rcases h with h | h
    · rw [h7] at h; exact absurd h (lt_irrefl 0)
    · exact absurd h.2 (not_lt.2 hb.le)
  · exact h
  · exact absurd h.2.2.2.2.2.2.1 (not_le.2 hr)

/-! ## Job 2 (A11 §2d endpoint): `r = 1` is impossible on `C ∧ L1b` -/

theorem r_ne_one_of_L1b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hL : BoxL1b x F) : Yf x 3 2 ≠ 1 := by
  intro hr1
  rcases A8.rn7_or_slice hCR hL with h | h
  · exact absurd (A8.pkg2 hCR hr1.le).2.1 (not_le.2 h.2.2.2.2.2.2.2.2)
  obtain ⟨hab, hg02, hg12, -, h7, -⟩ := h
  have e7 := C2CrownA.n7_V012_eq_bE9 F
  have hk7 := F.neg 7 1 (by decide)
  have h02 : ⟪x 0, C2E9.bE9 x⟫ < ⟪x 2, C2E9.bE9 x⟫ := by
    rw [e7] at h7
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hk7.le (sub_nonpos.2 hn)]
  obtain ⟨-, -, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := TailK1aClose.yf_obl F 4
  have hc3 : oblX6 x 3 = 1 := by rw [← y32]; exact hr1
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have h16 := TailFacetTieWeak.h16_of_ob1 F hCR.1 hc3
  have h04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ := by
    by_contra hne
    exact hLx (TailFacetTieWeak.c3eq1_closed_weak F hC hc3 h16 (fun h => hne h.1))
  have hbp : x 3 - x 6 = oblX0 x 3 • C2E9.bE9 x := A8.b_eq_pu F hc3
  have T := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  rw [hbp, real_inner_smul_right, real_inner_smul_right] at h04
  have h04' : ⟪x 0, C2E9.bE9 x⟫ = ⟪x 4, C2E9.bE9 x⟫ := mul_left_cancel₀ hp.ne' h04
  have d4 := C2E9.depth_rel F (C2E9.bE9 x) 4
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have z6 : ⟪x 6, C2E9.bE9 x⟫ - ⟪x 1, C2E9.bE9 x⟫ = 0 := by
    rw [← inner_sub_left]
    simp only [C2E9.bE9, capView, one_smul, zero_smul, add_zero, inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), real_inner_comm (x 2 - x 1) (x 6 - x 1), ← g02, ← g12, hg02,
      hg12]
    ring
  rw [z6, mul_zero, add_zero] at d4
  have hab' : oblX0 x 4 = 1 - oblX2 x 4 := by rw [← y40, ← y41]; linarith
  rw [hab'] at d4
  nlinarith [mul_pos hb4 (sub_pos.2 h02)]

/-! ## Job 2 (A11 §1c): the Cell-2 residues inherit `Surv4` -/

/-- **A11 §1c**: `C ∧ L1a ∧ R1a ∧ r > 1 ⟹ Surv4` (no `a ≤ 1`). -/
theorem surv4_of_L1a {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : 1 < Yf x 3 2) (hL : BoxL1a x F) (hR : BoxR1a x F) : G11bN3Close.Surv4 x F := by
  have hRN := (rn7_of_L1a hCR hr hL).1
  exact G11bN3Close.surv4_of_surv F hCR hRN (G10RN7Kill.surv_of_not_letterOK F hCR hR hRN
    (fun h => G10DUWire.notRupert_of_coreRest hCR (G13Corner7Proof.rupert_of_letterOK hCR h)))

/-- **A11 test 1/2**: every `C2Ctx` point (in particular the antecedents of `C2ResK0R`, `C2ResTieQ1`, `C2ResTieE5`)
satisfies `RN7`, `N7·(-N0) > 0`, `Surv4` and `¬ E5Res`. -/
theorem c2Ctx_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t) :
    G13Corner3Proof.RN7 x F ∧ 0 < ⟪F.N 7, -F.N 0⟫ ∧ G11bN3Close.Surv4 x F ∧ ¬ C2Up025.E5Res x F := by
  have hCR := C.1
  have hL := C.2.2.1
  have hr := C.2.2.2.2.2.2.2.1
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hq : oblX2 x 3 ≤ 1 := by rw [← y31]; exact C.2.2.2.2.2.2.1
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  have hpq : 1 < oblX0 x 3 + oblX2 x 3 := by rw [← y30, ← y31]; exact hL.2.2
  obtain ⟨htie, -, h03, -⟩ := tie_rows_of_L1a hCR hr hL
  obtain ⟨hRN, hb⟩ := rn7_of_L1a hCR hr hL
  exact ⟨hRN, hb, surv4_of_L1a hCR hr hL C.2.2.2.1, not_e5Res hCR hr' hq hpq htie h03⟩

/-- **A11 §1c, `C2ResK0R`**: its antecedents give `LC025Tie ∨ P11A`. -/
theorem k0R_tie_or_p11A {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : C2Asm.C2Ctx x F s t)
    (hk : ⟪F.N 3, C2E9.bE9 x⟫ = 0) (h3E : 0 < ⟪x 3 - x 0, x 2 - x 0⟫) :
    FootView025.LC025Tie x F ∨ G10RN7Kill.P11A x F := by
  have hCR := C.1
  have hr := C.2.2.2.2.2.2.2.1
  obtain ⟨-, -, y32⟩ := TailK1aClose.yf_obl F 3
  obtain ⟨-, -, y42⟩ := TailK1aClose.yf_obl F 4
  have hr' : 1 < oblX6 x 3 := by rw [← y32]; exact hr
  obtain ⟨htie, -⟩ := tie_rows_of_L1a hCR hr C.2.2.1
  have hcr := C2K0.c_lt_r_k0 F hr' hk
  have hkey := C2K0.key_k0 F hk (x 2 - x 0)
  have hHE : ⟪C2E9.bE9 x, x 2 - x 0⟫ = 0 := by
    rw [real_inner_comm, inner_sub_left, htie, sub_self]
  rw [hHE, mul_zero] at hkey
  have ho := C2E9.omega3_pos_of_r F hr'
  have hf : 0 < oblX6 x 5 := (T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
  have h5E : 0 < ⟪x 5 - x 0, x 2 - x 0⟫ := by
    have e : oblX6 x 3 * ⟪x 5 - x 0, x 2 - x 0⟫ = oblX6 x 5 * ⟪x 3 - x 0, x 2 - x 0⟫ := by
      rcases mul_eq_zero.1 hkey with h | h
      · exact absurd h ho.ne'
      · linarith
    have : 0 < oblX6 x 3 * ⟪x 5 - x 0, x 2 - x 0⟫ := by rw [e]; exact mul_pos hf h3E
    exact pos_of_mul_pos_right this (by linarith)
  have hn3 := (C2Tie.n3_V025_neg_iff F).2 h5E
  rcases (c2Ctx_facts C).2.2.1 with h | h | h | h | h
  · exact Or.inl h
  · exact absurd h.1.1 (not_lt.2 hn3.le)
  · exact Or.inr h
  · exact absurd h.2.2.2.2.2.2 (by rw [y32, y42]; exact not_lt.2 hcr.le)
  · exact absurd h.1.1 (not_lt.2 hn3.le)

/-! ## Job 2 (A11 §2b, test 3): `p + q > 1` from `r ≤ 1`, and both on `q, r ≤ 1` -/

/-- `C ∧ r ≤ 1 ⟹ p + q > 1` (`h3 > 1` from `A8.pkg2`, `h3 = p + q - r μ`, `μ ≥ 0`). -/
theorem pq_gt_of_r_le {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) : 1 < Yf x 3 0 + Yf x 3 1 := by
  have h3 := (A8.pkg2 hCR hr).2.2.1
  obtain ⟨-, -, hM, hmu⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hMpos : 0 < M22_012 x := by rw [M22_012_eq]; exact hM
  rw [h012_eq F hMpos.ne'] at h3
  rw [← mu012_eq] at hmu
  obtain ⟨-, -, y32⟩ := TailK1aClose.yf_obl F 3
  have hr0 : 0 < Yf x 3 2 := by rw [y32]; exact (T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)
  nlinarith [mul_nonneg hr0.le hmu]

/-- **A11 test 3**: `C ∧ q, r ≤ 1 ⟹ p + q > 1 ∧ p + r > 1`. -/
theorem pq_pr_gt {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) : 1 < Yf x 3 0 + Yf x 3 1 ∧ 1 < Yf x 3 0 + Yf x 3 2 := by
  refine ⟨pq_gt_of_r_le hCR hr, ?_⟩
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨y30, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have h := pq_gt_of_r_le hCR' (by rw [y32]; exact hq)
  rwa [y30, y31] at h

end Minimality.A11
