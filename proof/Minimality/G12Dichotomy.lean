module

public import Minimality.G10Core5
public import Minimality.ChainTails9
public import Minimality.G10DUWire
public import Minimality.BoxV012
public import Minimality.ViewP
public import Minimality.Sym24Transport
public import Minimality.ChainTails16
public import Minimality.EdgeOrient24
public import Minimality.ChainTails19

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G12Dichotomy: formalization of Carbon A391 (hand), secs. 1 and 3.

* Sec. A: `pi24` transport of the 236-circle data (`w7`, `zt`, `t4`, `t6`, `tstar`).  `tmax x = max (t2 x) (t8 x)`
  is the mirror of `tstar`: `tstar (x o pi24) = o3 - tmax x`.
* Sec. B: `rupert_of_z05` (the cell core of `G10Core4.cell_core_rupert` with `z0 < z5` as hypothesis) and its mirror
  `case1_rupert` (A391 Case 1, strict `z0 < z4` at `tmax`): `patII7w_false_gen` at `x o pi24`.
* Sec. C: `[ID-D4-O3-BOXL1]` (`d4_o3_pos`) and the affine consequence `d4_neg_of_affine`.
* Sec. D: the G12 dichotomy `g12_branch` from six named remainder Props, and the two G12 pieces from it.

Scratch file (module).
-/

namespace Minimality.G12Dichotomy

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2 Minimality.G10Core3
  Minimality.G10Core4 Minimality.FootView126 Minimality.FootView025 Minimality.ChainTails3
  Minimality.ChainTails6 Minimality.ChainTails9 Minimality.ChainTails19 Minimality.G13CornerProof
  Minimality.BoxV012Proof Minimality.G13Assembly2

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### A. `pi24` transport of the 236 circle -/

/-- `tmax = max (t2, t8)`: the mirror of `tstar`. -/
noncomputable def tmax (x : Fin 7 → ℝ³) : ℝ := max (t2 x) (t8 x)

theorem w7_comp_pi24 (F : S0xFac 9 s0x_S24 x) (t : ℝ) :
    w7 (x ∘ pi24) t = w7 x (omega3 x - t) := by
  have ho := (omega_pi24 F).1
  unfold w7
  rw [ho]
  simp only [Function.comp_apply]
  have h0 : pi24 0 = 0 := by decide
  have h1 : pi24 1 = 1 := by decide
  have h2 : pi24 2 = 6 := by decide
  have h6 : pi24 6 = 2 := by decide
  rw [h0, h1, h2, h6]
  module

theorem zt_comp_pi24 (F : S0xFac 9 s0x_S24 x) (u : ℝ) (i : Fin 7) :
    zt (x ∘ pi24) (omega3 x - u) i = zt x u (pi24 i) := by
  unfold zt
  rw [w7_comp_pi24 F]
  have h1 : pi24 1 = 1 := by decide
  simp only [Function.comp_apply, sub_sub_cancel, h1]

theorem t4_comp_pi24 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    t4 (x ∘ pi24) = omega3 x - t2 x := by
  obtain ⟨o3, o4, o5⟩ := omega_pi24 F
  have h5 : (0 : ℝ) < 1 + omega5 x := by linarith [hC.2.2.1]
  unfold t4 t2
  rw [o3, o4]
  field_simp
  ring

theorem t6_comp_pi24 (F : S0xFac 9 s0x_S24 x) :
    t6 (x ∘ pi24) = omega3 x - t8 x := by
  obtain ⟨y0, y1, y2⟩ := Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl
  have hp := (yf3_0_pos' F).ne'
  have ho := omega3_mul_p' F
  unfold t6 t8
  rw [y0, y1]
  field_simp
  linear_combination -ho

theorem tstar_comp_pi24 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    tstar (x ∘ pi24) = omega3 x - tmax x := by
  unfold tstar tmax
  rw [t4_comp_pi24 F hC, t6_comp_pi24 F, min_sub_sub_left]

theorem t8_lt_o3 (F : S0xFac 9 s0x_S24 x) (hr : 1 < Yf x 3 2) : t8 x < omega3 x := by
  have hp := yf3_0_pos' F
  have ho := omega3_mul_p' F
  have h8 : t8 x * Yf x 3 0 = Yf x 3 1 := by unfold t8; field_simp
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) hp.le]

theorem tmax_lt_o3 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hr : 1 < Yf x 3 2) :
    tmax x < omega3 x :=
  max_lt (t2_lt_o3 hC) (t8_lt_o3 F hr)

/-! ### B. Case 1: the mirror self-dot instance -/

/-- `cell_core_rupert` with the depth hypothesis `z0 < z5` at `w7(t*)` given directly. -/
theorem rupert_of_z05 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hFC : ¬ Minimality.T24.Z0.FacetCellF F)
    (hq : 1 < Yf x 3 1) (hz : zt x (tstar x) 0 < zt x (tstar x) 5)
    (hpos : 0 ≤ omega3 x * (1 - Yf x 5 0) + Yf x 5 1 + Yf x 5 2) :
    IsRupert (univ.image x) := by
  rcases isRupert_or_patII7' F hC hFC hq hz with h | h
  · exact h
  · exact absurd h (fun hh => by
      exact patII7w_false_gen F (tstar_pos F hC hq) (min_le_right _ _)
        (n3_w7_tstar_nonneg F hC hFC) hz.le hpos hh)

/-- **A391 Case 1 (strict form).**  `r > 1`, `o3 (1 - a) + b + c >= 0`, `z0 < z4` at `w7 (tmax)`: Rupert.
Mirror of `patII7w_false_gen` (basis `x0 - x4, x3 - x4, x3 - x2` paired with `N3, N8, N7`) at `tmax = max (t2, t8)`. -/
theorem case1_rupert (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hFC' : ¬ Minimality.T24.Z0.FacetCellF (sym24 F)) (hr : 1 < Yf x 3 2)
    (hz : zt x (tmax x) 0 < zt x (tmax x) 4)
    (hE : 0 ≤ omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2) :
    IsRupert (univ.image x) := by
  by_contra hnot
  have hCR' := coreRest_mirror hCR hnot
  have hC := cbarIn_of_coreRestDomain hCR
  have hC' := cbarIn_of_coreRestDomain hCR'
  have hq' : 1 < Yf (x ∘ pi24) 3 1 := by
    rw [(Minimality.G13Q.yf_pi24_swapQ F 3 3 rfl).2.1]; exact hr
  obtain ⟨y50, y51, y52⟩ := Minimality.G13Q.yf_pi24_swapQ F 5 4 rfl
  have hz' : zt (x ∘ pi24) (tstar (x ∘ pi24)) 0 < zt (x ∘ pi24) (tstar (x ∘ pi24)) 5 := by
    rw [tstar_comp_pi24 F hC, zt_comp_pi24 F, zt_comp_pi24 F]
    simpa [tmax, show pi24 5 = 4 by decide, show pi24 0 = 0 by decide] using hz
  have hpos' : 0 ≤ omega3 (x ∘ pi24) * (1 - Yf (x ∘ pi24) 5 0) + Yf (x ∘ pi24) 5 1 +
      Yf (x ∘ pi24) 5 2 := by
    rw [(omega_pi24 F).1, y50, y51, y52]; linarith
  exact hnot (isRupert_of_comp_pi24 (rupert_of_z05 (sym24 F) hC' hFC' hq' hz' hpos'))

/-! ### C. `[ID-D4-O3-BOXL1]` and the affine consequence -/

/-- `D4 t = z4(t) - z0(t) = <x4 - x0, w7(t)>`. -/
noncomputable def d4w (x : Fin 7 → ℝ³) (t : ℝ) : ℝ := zt x t 4 - zt x t 0

theorem d4w_eq (x : Fin 7 → ℝ³) (t : ℝ) : d4w x t = ⟪x 4 - x 0, w7 x t⟫ := by
  unfold d4w zt
  rw [← inner_sub_left]; congr 1; abel

/-- `d4w` is affine in `t` with slope `<x4 - x0, x2 - x6>`. -/
theorem d4w_affine (x : Fin 7 → ℝ³) (t s : ℝ) :
    d4w x t = d4w x s + (t - s) * ⟪x 4 - x 0, x 2 - x 6⟫ := by
  rw [d4w_eq, d4w_eq, w7_sub x t s, inner_add_right, real_inner_smul_right]

/-- Affine `d4w`, negative at `u`, positive at `v > u`: negative on `(-inf, u]`. -/
theorem d4w_neg_of_affine {u v t : ℝ} (hu : d4w x u < 0) (hv : 0 < d4w x v) (huv : u < v)
    (ht : t ≤ u) : d4w x t < 0 := by
  have h1 := d4w_affine x v u
  have h2 := d4w_affine x t u
  have hs : 0 < ⟪x 4 - x 0, x 2 - x 6⟫ := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 huv.le) (neg_nonneg.2 h)]
  nlinarith [mul_nonneg (sub_nonneg.2 ht) hs.le]

theorem inner_E0_V012 (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 1, V012 x⟫ = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
  have e00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by simp [Gm, frameGram]
  have e01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by simp [Gm, frameGram]
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, e00, e01]
  ring

theorem n7_V012 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  have h0 := w7_f7 F (omega3 x)
  unfold w7 at h0
  simp only [sub_self, zero_smul, add_zero, inner_add_right, real_inner_smul_right] at h0
  have e1 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  rw [e1] at h0
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, e1]
  linear_combination (Gm x 1 1 - Gm x 0 1) * h0

/-- `B * D4(o3) = o3 M22 (h4 - 1) - (o3 A - B) <x4 - x0, x0 - x1>` (`A = g11 - g01`, `B = g00 - g01`,
`M22 = g00 g11 - g01^2`). -/
theorem d4w_o3_identity (x : Fin 7 → ℝ³)
    (hM : Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 ≠ 0) :
    (Gm x 0 0 - Gm x 0 1) * d4w x (omega3 x) =
      omega3 x * ((Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) * (h012 x 4 - 1)) -
      (omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1)) * ⟪x 4 - x 0, x 0 - x 1⟫ := by
  have hv : (Gm x 0 0 - Gm x 0 1) • w7 x (omega3 x) =
      omega3 x • V012 x - (omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1)) • (x 0 - x 1) := by
    rw [V012_eq]; unfold w7; module
  have h4 : ⟪x 4 - x 0, V012 x⟫ = (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) * (h012 x 4 - 1) := by
    have e : x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
    rw [e, inner_sub_left, inner_E0_V012, h012_eq_def, M22_012_eq]
    field_simp
  rw [d4w_eq, ← real_inner_smul_right, hv, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, h4]

/-- `<x4 - x0, x0 - x1> <= 0` on `OB1` with `a <= 1`. -/
theorem inner_x40_E0_nonpos (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (ha : Yf x 4 0 ≤ 1) :
    ⟪x 4 - x 0, x 0 - x 1⟫ ≤ 0 := by
  obtain ⟨h02, h06, _⟩ := hO
  have hE := frameE_det_ne_of_fac F
  have b1 : 0 < Yf x 4 1 := by
    rw [show Yf x 4 1 = oblX2 x 4 by simp [Yf, frameY_eq_obl hE 4]]
    exact (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have c1 : 0 < Yf x 4 2 := by
    rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, frameY_eq_obl hE 4]]
    exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)
  have hx4 := frame_vec F 4
  have e : x 4 - x 0 =
      (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    calc x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) := by abel
      _ = _ := by rw [hx4]; module
  rw [e, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (x 0 - x 1) (x 2 - x 1),
    real_inner_comm (x 0 - x 1) (x 6 - x 1)]
  have g0 : 0 ≤ ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_nonneg
  nlinarith [mul_nonneg (sub_nonneg.2 ha) g0, mul_nonneg b1.le (neg_nonneg.2 h02),
    mul_nonneg c1.le (neg_nonneg.2 h06)]

/-- **[ID-D4-O3-BOXL1] (A377 / A391).**  On `OB1` with `N7 . V012 <= 0`, `a <= 1`, `h4(V012) > 1`:
`D4(o3) > 0` strictly. -/
theorem d4w_o3_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x)
    (hN7 : ⟪F.N 7, V012 x⟫ ≤ 0) (ha : Yf x 4 0 ≤ 1) (hh4 : 1 < h012 x 4) :
    0 < d4w x (omega3 x) := by
  obtain ⟨_, hB, hM, _⟩ := v012_pos_of_ob1 F hO
  have hk : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have hAB : 0 ≤ omega3 x * (Gm x 1 1 - Gm x 0 1) - (Gm x 0 0 - Gm x 0 1) := by
    rw [n7_V012 F] at hN7
    have := nonpos_of_mul_nonpos_right hN7 hk
    linarith
  have hS := inner_x40_E0_nonpos F hO ha
  have hid := d4w_o3_identity x hM.ne'
  have ho : 0 < omega3 x := hC.1
  have : 0 < (Gm x 0 0 - Gm x 0 1) * d4w x (omega3 x) := by
    rw [hid]
    nlinarith [mul_pos ho (mul_pos hM (sub_pos.2 hh4)), mul_nonneg hAB (neg_nonneg.2 hS)]
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hB.le (neg_nonneg.2 h)]

/-! ### D. The G12 dichotomy and the two G12 pieces -/

/-- The common context of the `BoxL1 /\ BoxR2` branch of `ChainTailG12_12a_rem6` / `_12b_rem4`. -/
def G12Ctx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ) : Prop :=
  CoreRestDomain x F s τ ∧ ¬ Minimality.T24.Z0.FacetCellF (sym24 F) ∧ BoxL1 x F ∧ BoxR2 x F

/-- **ISOLATED 1 (`r <= 1`).**  A391 assumes `r > 1`. -/
def G12RemRLe1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → Yf x 3 2 ≤ 1 → False

/-- **ISOLATED 2 (`h4(V012) <= 1`).**  `BoxL1` gives `h012 x 4 >= 1` (`h4_ge_one`); strictness is A391's `BoxL1a`. -/
def G12RemH4Le1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → 1 < Yf x 3 2 →
    h012 x 4 ≤ 1 → False

/-- **ISOLATED 3 (`o3 (1 - a) + b + c < 0`).**  Automatic for `a <= 1`, so here `a > 1`. -/
def G12RemENeg : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → 1 < Yf x 3 2 →
    1 < h012 x 4 → omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2 < 0 → False

/-- **ISOLATED 4 (tie `z4 = z0` at `tmax`).**  A391: `[LEMMA-TIE-4CYCLE]` (hand, not formalized). -/
def G12RemTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → 1 < Yf x 3 2 →
    1 < h012 x 4 → 0 ≤ omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2 →
    zt x (tmax x) 4 = zt x (tmax x) 0 → False

/-- **ISOLATED 5 (Case 2 with `a > 1`).**  A391 Case 2 needs `a <= 1`. -/
def G12RemAGt1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → 1 < Yf x 3 2 →
    1 < h012 x 4 → 0 ≤ omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2 →
    zt x (tmax x) 4 < zt x (tmax x) 0 → 1 < Yf x 4 0 → False

/-- **ISOLATED 6 (the U78 view at `t8`, rim `0-4-6-2-5` or `0-4-6-2`).**  Hypotheses: Case 2 with `a <= 1`,
and `D4(t8) < 0` (proved below from `[ID-D4-O3-BOXL1]`).  The sharpened unimodality check of A382
(`z6 < z2 -> z2 < z5`, `z2 < z6 -> z6 < z4` at `t8`) is NOT among the hypotheses: it is part of what is isolated. -/
def G12RemU78 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → 1 < Yf x 3 2 →
    1 < h012 x 4 → 0 ≤ omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2 →
    zt x (tmax x) 4 < zt x (tmax x) 0 → Yf x 4 0 ≤ 1 → zt x (t8 x) 4 < zt x (t8 x) 0 → False

/-- **The G12 dichotomy.**  The `BoxL1 /\ BoxR2` branch is empty given the six remainders. -/
theorem g12_branch (R1 : G12RemRLe1) (R2 : G12RemH4Le1) (R3 : G12RemENeg) (R4 : G12RemTie)
    (R5 : G12RemAGt1) (R6 : G12RemU78) (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ)
    (hG : G12Ctx x F s τ) : False := by
  by_cases hr : 1 < Yf x 3 2
  swap
  · exact R1 x F s τ hG (not_lt.1 hr)
  by_cases hh4 : 1 < h012 x 4
  swap
  · exact R2 x F s τ hG hr (not_lt.1 hh4)
  by_cases hE : 0 ≤ omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2
  swap
  · exact R3 x F s τ hG hr hh4 (not_le.1 hE)
  obtain ⟨hCR, hFC', hL1, hR2⟩ := hG
  have hC := cbarIn_of_coreRestDomain hCR
  rcases lt_trichotomy (zt x (tmax x) 4) (zt x (tmax x) 0) with hlt | heq | hgt
  · by_cases ha : Yf x 4 0 ≤ 1
    swap
    · exact R5 x F s τ ⟨hCR, hFC', hL1, hR2⟩ hr hh4 hE hlt (not_le.1 ha)
    have hD := d4w_o3_pos F hC hCR.1 hL1.2 ha hh4
    have hm : d4w x (tmax x) < 0 := by unfold d4w; linarith
    have h8 : d4w x (t8 x) < 0 :=
      d4w_neg_of_affine hm hD (tmax_lt_o3 F hC hr) (le_max_right _ _)
    exact R6 x F s τ ⟨hCR, hFC', hL1, hR2⟩ hr hh4 hE hlt ha (by unfold d4w at h8; linarith)
  · exact R4 x F s τ ⟨hCR, hFC', hL1, hR2⟩ hr hh4 hE heq
  · exact notRupert_of_coreRest hCR (case1_rupert F hCR hFC' hr hgt hE)

/-- Mirror: the `BoxL2 /\ BoxR1` branch is empty if the `BoxL1 /\ BoxR2` branch is. -/
theorem g12_mirror (hM : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ → False)
    (F : S0xFac 9 s0x_S24 x) {s τ : ℝ} (hCR : CoreRestDomain x F s τ)
    (hL2 : BoxL2 x F) (hR1 : BoxR1 x F) : False := by
  have hnot := notRupert_of_coreRest hCR
  have hCR' := coreRest_mirror hCR hnot
  have hnot' : ¬ IsRupert (univ.image (x ∘ pi24)) := fun h => hnot (isRupert_of_comp_pi24 h)
  have hCR'' := coreRest_mirror hCR' hnot'
  have hpi : (x ∘ pi24) ∘ pi24 = x := by ext i; fin_cases i <;> rfl
  have hsym4 : (sym24 (sym24 F)).N 4 = F.N 4 := rfl
  have hsym7 : (sym24 (sym24 F)).N 7 = F.N 7 := rfl
  have hR2' : BoxR2 (x ∘ pi24) (sym24 F) := by
    show BoxL2 ((x ∘ pi24) ∘ pi24) (sym24 (sym24 F))
    exact ⟨by rw [hsym4, hpi]; exact hL2.1, by rw [hsym7, hpi]; exact hL2.2⟩
  exact hM (x ∘ pi24) (sym24 F) τ s ⟨hCR', noFC hCR'', hR1, hR2'⟩

/-- **The two G12 pieces from the six remainders.** -/
theorem g12_pieces (R1 : G12RemRLe1) (R2 : G12RemH4Le1) (R3 : G12RemENeg) (R4 : G12RemTie)
    (R5 : G12RemAGt1) (R6 : G12RemU78) :
    ChainTailG12_12a_rem6 ∧ ChainTailG12_12b_rem4 := by
  have hM := g12_branch R1 R2 R3 R4 R5 R6
  refine ⟨?_, ?_⟩ <;>
  · intro x F s t hCR hFC' _ _ _ hdisj
    rcases hdisj with ⟨hL1, hR2, -⟩ | ⟨hL2, hR1, -⟩
    · exact hM x F s t ⟨hCR, hFC', hL1, hR2⟩
    · exact g12_mirror hM F hCR hL2 hR1

end Minimality.G12Dichotomy
