module

public import Minimality.ChainTails2
public import Minimality.M4Type24

/-!
# ChainTails3 — `CbarIn` consequences (`A324`) and narrowed remainders (`HT235`)

Formalizes `A324` (`CbarIn` on `Hole24`, `r3_empty`, `omega_prod_gt_one` consequences)
and strictly narrows `ChainTailG10DU`, `ChainTailG11b`, and `ChainTailG13` into
`ChainTailG10DU_rem`, `ChainTailG11b_rem`, and `ChainTailG13_rem`.
-/

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24K.SAT Minimality.T24 Minimality.T24.SAT
open Minimality.T24.Corner Minimality.T24.Sym Minimality.T24.Kenobi Minimality.T24.Z0
open Minimality.T24.ChamberAssembly
open Minimality.Frame Minimality.CoverOB1 Minimality.TailK2Close
open Minimality.FootView012 Minimality.FootView012b
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainAssembly Minimality.ChainTails Minimality.ChainTails2

namespace Minimality.ChainTails3

private theorem yf_p30 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 3 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have h0 : Yf x 3 0 = oblX0 x 3 := by simp [Yf, hob]
  have h1 : Yf x 3 1 = oblX2 x 3 := by simp [Yf, hob]
  have h2 : Yf x 3 2 = oblX6 x 3 := by simp [Yf, hob]
  have ho3 : 0 < (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by
    rw [h0, h1, h2]; exact hC.1
  rcases div_pos_iff.mp ho3 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
    linarith

private theorem yf_p41 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 4 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have h0 : Yf x 4 0 = oblX0 x 4 := by simp [Yf, hob]
  have h1 : Yf x 4 1 = oblX2 x 4 := by simp [Yf, hob]
  have h2 : Yf x 4 2 = oblX6 x 4 := by simp [Yf, hob]
  have ho4 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by
    rw [h0, h1, h2]; exact hC.2.1
  rcases div_pos_iff.mp ho4 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 4) (by decide)
    linarith

private theorem yf_p52 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) : 0 < Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  have h0 : Yf x 5 0 = oblX0 x 5 := by simp [Yf, hob]
  have h1 : Yf x 5 1 = oblX2 x 5 := by simp [Yf, hob]
  have h2 : Yf x 5 2 = oblX6 x 5 := by simp [Yf, hob]
  have ho5 : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
    rw [h0, h1, h2]; exact hC.2.2.1
  rcases div_pos_iff.mp ho5 with ⟨_, h⟩ | ⟨_, h⟩
  · exact h
  · exfalso
    have hpos := (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)
    linarith

private theorem yf_p42 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 4 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  rw [show Yf x 4 2 = oblX6 x 4 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 4) (by decide)

private theorem yf_p32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  rw [show Yf x 3 2 = oblX6 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 3) (by decide)

private theorem omega_eq_yf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 ∧
    omega4 x = (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 ∧
    omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hob3 := Minimality.T24.TailCerts.frameY_eq_obl hE 3
  have hob4 := Minimality.T24.TailCerts.frameY_eq_obl hE 4
  have hob5 := Minimality.T24.TailCerts.frameY_eq_obl hE 5
  refine ⟨?_, ?_, ?_⟩
  · simp [omega3, Yf, hob3]
  · simp [omega4, Yf, hob4]
  · simp [omega5, Yf, hob5]

/-! ### 1. `CbarIn` on `Hole24`, `r3_empty`, and `omega_prod_gt_one` consequences (`A324`) -/

/-- `Hole24` provides `CbarIn x`. -/
public theorem cbarIn_of_hole24 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x}
    (hH : Hole24 x F) : Minimality.T24.CbarIn x := hH.1.1

/-- `CoreRestDomain` provides `CbarIn x`. -/
public theorem cbarIn_of_coreRestDomain {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t) : Minimality.T24.CbarIn x := hCR.2.1.1.1

/-- `1 < omega3 x * omega4 x` on `CbarIn x`. -/
public theorem omega34_gt_one {x : Fin 7 → ℝ³} (hC : Minimality.T24.CbarIn x) :
    1 < omega3 x * omega4 x :=
  Minimality.omega_prod_gt_one hC.1 hC.2.1 hC.2.2.1 hC.2.2.2

/-- `1 < omega3 x * omega5 x` on `CbarIn x`. -/
public theorem omega35_gt_one {x : Fin 7 → ℝ³} (hC : Minimality.T24.CbarIn x) :
    1 < omega3 x * omega5 x := by
  have hD : 0 ≤ Delta24 x := hC.2.2.2
  dsimp only [Delta24] at hD
  exact Minimality.omega_prod_gt_one hC.1 hC.2.2.1 hC.2.1 (by linarith)

/-- `1 < omega4 x * omega5 x` on `CbarIn x`. -/
public theorem omega45_gt_one {x : Fin 7 → ℝ³} (hC : Minimality.T24.CbarIn x) :
    1 < omega4 x * omega5 x := by
  have hD : 0 ≤ Delta24 x := hC.2.2.2
  dsimp only [Delta24] at hD
  exact Minimality.omega_prod_gt_one hC.2.1 hC.2.2.1 hC.1 (by linarith)

/-- Unconditional `O4 * O5 > b * f` on `CbarIn x` (from `omega45_gt_one`). -/
public theorem O4O5_gt_bf {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : Minimality.T24.CbarIn x) :
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) := by
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have h45 := omega45_gt_one hC
  obtain ⟨_, ho4, ho5⟩ := omega_eq_yf F
  rw [ho4, ho5] at h45
  have hmul := mul_lt_mul_of_pos_left h45 (mul_pos hb hf)
  have hbf : Yf x 4 1 * Yf x 5 2 *
      (((Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1) * ((Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2)) =
      (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) := by
    field_simp [hb.ne', hf.ne']
  rw [mul_one, hbf] at hmul
  exact hmul

/-- Cleared-denominator `S5`, `S4'`, `S3''` signs and `H3_num`, `H4_num` for `ChainTailG13`. -/
@[expose] public noncomputable def S5_num (x : Fin 7 → ℝ³) : ℝ :=
  (Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2) * (Yf x 5 0 + Yf x 5 1 - 1) -
    Yf x 5 2 * ((Gm x 1 1 + (-Gm x 0 1)) * (-Gm x 0 2) + (Gm x 0 0 + (-Gm x 0 1)) * (-Gm x 1 2))

@[expose] public noncomputable def S4'_num (x : Fin 7 → ℝ³) : ℝ :=
  (Gm x 0 0 * Gm x 2 2 - (-Gm x 0 2) ^ 2) * (Yf x 4 0 + Yf x 4 2 - 1) -
    Yf x 4 1 * ((Gm x 2 2 + (-Gm x 0 2)) * (-Gm x 0 1) + (Gm x 0 0 + (-Gm x 0 2)) * (-Gm x 1 2))

@[expose] public noncomputable def S3''_num (x : Fin 7 → ℝ³) : ℝ :=
  (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) * (Yf x 3 1 + Yf x 3 2 - 1) -
    Yf x 3 0 * ((Gm x 2 2 + (-Gm x 1 2)) * (-Gm x 0 1) + (Gm x 1 1 + (-Gm x 1 2)) * (-Gm x 0 2))

@[expose] public noncomputable def H3_num (x : Fin 7 → ℝ³) : ℝ :=
  M22_012 x * (Yf x 3 0 + Yf x 3 1 - 1) -
    Yf x 3 2 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2))

@[expose] public noncomputable def H4_num (x : Fin 7 → ℝ³) : ℝ :=
  M22_012 x * (Yf x 4 0 + Yf x 4 1 - 1) -
    Yf x 4 2 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2))

/-- **`[A324 R3_EMPTY]`:** On `OB1 x` and `CbarIn x` (with `F : S0xFac 9 s0x_S24 x`),
`S5_num x < 0 ∧ S4'_num x < 0 ∧ S3''_num x < 0` (`mu > o5 ∧ mu' > o4 ∧ mu'' > o3`) is impossible. -/
public theorem r3_empty {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) :
    0 ≤ S5_num x ∨ 0 ≤ S4'_num x ∨ 0 ≤ S3''_num x := by
  by_contra h
  push Not at h
  obtain ⟨hS5, hS4, hS3⟩ := h
  have hp := yf_p30 F hC
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have hlt := g13_4_r3 F hO hC hp hb hf
    (by dsimp only [S5_num] at hS5; linarith)
    (by dsimp only [S4'_num] at hS4; linarith)
    (by dsimp only [S3''_num] at hS3; linarith)
  obtain ⟨ho3, ho4, ho5⟩ := omega_eq_yf F
  have hD : 0 ≤ Delta24 x := hC.2.2.2
  have hpbf : 0 < Yf x 3 0 * Yf x 4 1 * Yf x 5 2 := mul_pos (mul_pos hp hb) hf
  have hmul : 0 ≤ Yf x 3 0 * Yf x 4 1 * Yf x 5 2 * Delta24 x := mul_nonneg hpbf.le hD
  have hid : Yf x 3 0 * Yf x 4 1 * Yf x 5 2 * Delta24 x =
      (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) -
      ((Yf x 3 1 + Yf x 3 2 - 1) * Yf x 4 1 * Yf x 5 2 +
       (Yf x 4 0 + Yf x 4 2 - 1) * Yf x 3 0 * Yf x 5 2 +
       (Yf x 5 0 + Yf x 5 1 - 1) * Yf x 3 0 * Yf x 4 1 +
       2 * Yf x 3 0 * Yf x 4 1 * Yf x 5 2) := by
    dsimp only [Delta24]
    rw [ho3, ho4, ho5]
    field_simp [hp.ne', hb.ne', hf.ne']
    ring
  linarith

/-! ### 2. `LC126` Quad `(U, U)` is empty on `CbarIn` (`HT235` (3)) -/

/-- **`[A324]` `LC126` Quad `(U, U)` empty:**
On `OB1 x ∧ CbarIn x` (with `F : S0xFac 9 s0x_S24 x`), `0 < ⟪F.N 2, V126 x⟫ ∧ 0 < ⟪F.N 4, V126 x⟫`
is impossible (even without `LC126Fail`). -/
public theorem lc126_uu_empty {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : Minimality.T24.CbarIn x) :
    ¬ (0 < ⟪F.N 2, V126 x⟫ ∧ 0 < ⟪F.N 4, V126 x⟫) := by
  intro ⟨h2gt, h4gt⟩
  obtain ⟨hApp, hBpp, _, _⟩ := v126_pos_of_ob1 F hO
  have hb := yf_p41 F hC
  have hf := yf_p52 F hC
  have hk2 : 0 < -F.f 2 (x 1) := neg_pos.mpr (F.neg 2 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have ev25 : F.f 2 (x 5) - F.f 2 (x 1) =
      Yf x 5 0 * (F.f 2 (x 0) - F.f 2 (x 1)) + Yf x 5 1 * (F.f 2 (x 2) - F.f 2 (x 1)) +
        Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    have h5 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 5
    have hsub : x 5 - x 1 =
        Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + Yf x 5 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h5
    have hdot := congrArg (fun v => ⟪F.N 2, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev25
  have h26 : Yf x 5 2 * ⟪F.N 2, x 6 - x 1⟫ =
      -(Yf x 5 0 + Yf x 5 1 - 1) * (-F.f 2 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev25
  have hV2 : Yf x 5 2 * ⟪F.N 2, V126 x⟫ =
      (-F.f 2 (x 1)) * (Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x) := by
    have h21 : ⟪F.N 2, x 2 - x 1⟫ = -F.f 2 (x 1) := by
      rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub]
    have hdot : ⟪F.N 2, V126 x⟫ = A126 x * ⟪F.N 2, x 2 - x 1⟫ + B126 x * ⟪F.N 2, x 6 - x 1⟫ := by
      simp [V126, inner_add_right, real_inner_smul_right]
    rw [hdot, h21]; linear_combination B126 x * h26
  have ev44 : F.f 4 (x 4) - F.f 4 (x 1) =
      Yf x 4 0 * (F.f 4 (x 0) - F.f 4 (x 1)) + Yf x 4 1 * (F.f 4 (x 2) - F.f 4 (x 1)) +
        Yf x 4 2 * (F.f 4 (x 6) - F.f 4 (x 1)) := by
    have h4 := Minimality.Frame.frame_eq x 1 0 2 6 (Minimality.T24.TailCerts.frameE_det_ne_of_fac F) 4
    have hsub : x 4 - x 1 =
        Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
      rw [sub_eq_iff_eq_add']; simpa [Yf, Minimality.TailR0Cells.emb_frameE_eq] using h4
    have hdot := congrArg (fun v => ⟪F.N 4, v⟫) hsub
    simpa [F.inner_sub, inner_add_right, real_inner_smul_right] using hdot
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev44
  have h42 : Yf x 4 1 * ⟪F.N 4, x 2 - x 1⟫ =
      -(Yf x 4 0 + Yf x 4 2 - 1) * (-F.f 4 (x 1)) := by
    rw [F.inner_sub]; linear_combination -ev44
  have hV4 : Yf x 4 1 * ⟪F.N 4, V126 x⟫ =
      (-F.f 4 (x 1)) * (Yf x 4 1 * B126 x - (Yf x 4 0 + Yf x 4 2 - 1) * A126 x) := by
    have h61 : ⟪F.N 4, x 6 - x 1⟫ = -F.f 4 (x 1) := by
      rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]
    have hdot : ⟪F.N 4, V126 x⟫ = A126 x * ⟪F.N 4, x 2 - x 1⟫ + B126 x * ⟪F.N 4, x 6 - x 1⟫ := by
      simp [V126, inner_add_right, real_inner_smul_right]
    rw [hdot, h61]; linear_combination A126 x * h42
  have hF2 : 0 < Yf x 5 2 * A126 x - (Yf x 5 0 + Yf x 5 1 - 1) * B126 x := by
    nlinarith [mul_pos hf h2gt]
  have hF4 : 0 < Yf x 4 1 * B126 x - (Yf x 4 0 + Yf x 4 2 - 1) * A126 x := by
    nlinarith [mul_pos hb h4gt]
  have hO4O5 := O4O5_gt_bf F hC
  have hO4 : 0 < Yf x 4 0 + Yf x 4 2 - 1 := by
    have ho4 := (omega_eq_yf F).2.1
    have h4pos : 0 < (Yf x 4 0 + Yf x 4 2 - 1) / Yf x 4 1 := by rw [← ho4]; exact hC.2.1
    exact (div_pos_iff.mp h4pos).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
  have hO5 : 0 < Yf x 5 0 + Yf x 5 1 - 1 := by
    have ho5 := (omega_eq_yf F).2.2
    have h5pos : 0 < (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by rw [← ho5]; exact hC.2.2.1
    exact (div_pos_iff.mp h5pos).resolve_right (fun ⟨_, h⟩ => by linarith) |>.1
  nlinarith [mul_pos hApp hBpp, mul_pos hO4 hApp, mul_pos hO5 hBpp]

/-! ### 3. Narrowed tail remainders (`ChainTailG10DU_rem`, `ChainTailG11b_rem`, `ChainTailG13_rem`) -/

/-- Narrowed `ChainTailG10DU`: drops the empty `Quad (U, U)` third disjunct via `lc126_uu_empty`. -/
@[expose] public def ChainTailG10DU_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    ((⟪F.N 2, V126 x⟫ ≤ 0 ∧ (LC025Fail x F ∨ LC025Tie x F)) ∨
     (⟪F.N 4, V126 x⟫ ≤ 0 ∧ (LC025Fail (x ∘ pi24) (sym24 F) ∨ LC025Tie (x ∘ pi24) (sym24 F)))) →
    False

public theorem chainTailG10DU_of_rem (h10 : ChainTailG10DU_rem) : ChainTailG10DU := by
  intro x F s t hCR hL1a hR1a hFail126 hdisj
  rcases hdisj with h1 | h2 | hUU
  · exact h10 x F s t hCR hL1a hR1a hFail126 (Or.inl h1)
  · exact h10 x F s t hCR hL1a hR1a hFail126 (Or.inr h2)
  · exact lc126_uu_empty F hCR.1 (cbarIn_of_coreRestDomain hCR) hUU

/-- Narrowed `ChainTailG11b`: adds `b * f < O4 * O5` (from `O4O5_gt_bf`), ruling out `O4 * O5 ≤ b * f`. -/
@[expose] public def ChainTailG11b_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    BoxL2 x F → BoxR2 x F →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    False

public theorem chainTailG11b_of_rem (h11b : ChainTailG11b_rem) : ChainTailG11b := by
  intro x F s t hCR hL2 hR2 hFail126 hDown
  exact h11b x F s t hCR hL2 hR2 hFail126 hDown (O4O5_gt_bf F (cbarIn_of_coreRestDomain hCR))

private theorem h3_sub_h4_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    H3_num x - H4_num x = (s - 1) * H4_num x + t * S5_num x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
  have h3 := Minimality.Frame.frame_eq x 1 0 2 6 hE 3
  have h4 := Minimality.Frame.frame_eq x 1 0 2 6 hE 4
  have h5 := Minimality.Frame.frame_eq x 1 0 2 6 hE 5
  have e0 : Matrix.mulVec (frameE x 1 0 2 6) ![1, 0, 0] = (x 0 - x 1).ofLp := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply]
  have e3 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) = (x 3 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using
      congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h3).symm
  have e4 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 4) = (x 4 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using
      congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h4).symm
  have e5 : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 5) = (x 5 - x 1).ofLp := by
    simpa [Yf, Minimality.RimCell.emb] using
      congrArg WithLp.ofLp (sub_eq_iff_eq_add'.mpr h5).symm
  have hcomb : x 3 - x 1 = (1 - s - t) • (x 0 - x 1) + s • (x 4 - x 1) + t • (x 5 - x 1) := by
    have h1 : x 3 - x 1 = (x 0 - x 1) + (x 3 - x 0) := by abel
    rw [h1, hx3]; module
  have hmul : Matrix.mulVec (frameE x 1 0 2 6) (Yf x 3) =
      Matrix.mulVec (frameE x 1 0 2 6) ((1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, e0, e3, e4, e5]
    exact congrArg WithLp.ofLp hcomb
  have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) hmul
  have hvec : Yf x 3 = (1 - s - t) • ![1, 0, 0] + s • Yf x 4 + t • Yf x 5 := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  have hp : Yf x 3 0 = (1 - s - t) + s * Yf x 4 0 + t * Yf x 5 0 := by
    have h := congrFun hvec 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 0 = (1 - s - t) * 1 + s * Yf x 4 0 + t * Yf x 5 0 at h
    linarith
  have hq : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congrFun hvec 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 1 = (1 - s - t) * 0 + s * Yf x 4 1 + t * Yf x 5 1 at h
    linarith
  have hr : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congrFun hvec 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    change Yf x 3 2 = (1 - s - t) * 0 + s * Yf x 4 2 + t * Yf x 5 2 at h
    linarith
  have hM22 : M22_012 x = Gm x 0 0 * Gm x 1 1 - (-Gm x 0 1) ^ 2 := by
    rw [M22_012_eq]; ring
  dsimp only [H3_num, H4_num, S5_num]
  rw [hp, hq, hr, hM22]
  ring

private theorem yf_pi24_swap'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u v : Fin 7)
    (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
    Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hE' := Minimality.T24.TailCerts.frameE_det_ne_of_fac (sym24 F)
  have hu' := Minimality.Frame.frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := Minimality.Frame.frame_eq x 1 0 2 6 hE v
  have hemb : Minimality.RimCell.emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Minimality.RimCell.emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

private theorem s5_pi24_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    S5_num (x ∘ pi24) = S4'_num x := by
  have h4 := yf_pi24_swap'' F 5 4 rfl
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hg02 : Gm (x ∘ pi24) 0 2 = Gm x 0 1 := rfl
  have hg12 : Gm (x ∘ pi24) 1 2 = Gm x 2 1 := rfl
  have hs21 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  dsimp only [S5_num, S4'_num]
  rw [h4.1, h4.2.1, h4.2.2, hg00, hg11, hg01, hg02, hg12, hs21]

/-- Narrowed `ChainTailG13_rem`: adds `NOT R-III` (`0 ≤ S5_num ∨ 0 ≤ S4'_num ∨ 0 ≤ S3''_num`),
`b * f < O4 * O5`, `g13_1_boxL1b` (`H3_num ≤ 0 ∨ H4_num ≤ 0`) on `BoxL1b`/`BoxR1b`, and
`g13_2_boxL3` (`1 < s` / `1 < t` from `H3_num < H4_num < 0` and `0 ≤ S5_num`) on `BoxL3`/`BoxR3`. -/
@[expose] public def ChainTailG13_rem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t →
    (0 ≤ S5_num x ∨ 0 ≤ S4'_num x ∨ 0 ≤ S3''_num x) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    ((BoxL3 x F ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
     (BoxR3 x F ∧ ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
     (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
     (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0))) →
    (LC012Fail x F ∨ LC012Tie x F) →
    (LC012Fail (x ∘ pi24) (sym24 F) ∨ LC012Tie (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) → False

public theorem chainTailG13_of_rem (hrem : ChainTailG13_rem) : ChainTailG13 := by
  intro x F s t hCR hBox hFail012 hFail012' hFail126
  have hO := hCR.1
  have hC := cbarIn_of_coreRestDomain hCR
  have hr3 := r3_empty F hO hC
  have ho45 := O4O5_gt_bf F hC
  have hBox' :
      (BoxL3 x F ∧ ((0 ≤ S5_num x ∧ H3_num x < H4_num x ∧ H4_num x < 0) → 1 < s)) ∨
      (BoxR3 x F ∧ ((0 ≤ S4'_num x ∧ H3_num (x ∘ pi24) < H4_num (x ∘ pi24) ∧ H4_num (x ∘ pi24) < 0) → 1 < t)) ∨
      (BoxL1b x F ∧ (H3_num x ≤ 0 ∨ H4_num x ≤ 0)) ∨
      (BoxR1b x F ∧ (H3_num (x ∘ pi24) ≤ 0 ∨ H4_num (x ∘ pi24) ≤ 0)) := by
    rcases hBox with hL3 | hR3 | hL1b | hR1b
    · refine Or.inl ⟨hL3, fun ⟨hS5, h34, h4neg⟩ => ?_⟩
      exact g13_2_boxL3 hCR.2.2.2.2.2.1 (h3_sub_h4_eq F hCR.2.2.2.2.2.2.1) h34 h4neg hS5
    · refine Or.inr (Or.inl ⟨hR3, fun ⟨hS4, h34, h4neg⟩ => ?_⟩)
      have hx3' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
          t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
        change x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
        rw [hCR.2.2.2.2.2.2.1]; abel
      have hS5' : 0 ≤ S5_num (x ∘ pi24) := by rw [s5_pi24_eq F]; exact hS4
      exact g13_2_boxL3 hCR.2.2.2.2.1 (h3_sub_h4_eq (sym24 F) hx3') h34 h4neg hS5'
    · refine Or.inr (Or.inr (Or.inl ⟨hL1b, ?_⟩))
      have h1b : Yf x 4 0 + Yf x 4 1 ≤ 1 ∨ Yf x 3 0 + Yf x 3 1 ≤ 1 := by
        by_contra hcon; push Not at hcon; exact hL1b.2 hcon
      have hnot := g13_1_boxL1b F hO (yf_p42 F) (yf_p32 F) h1b
      by_contra hcon; push Not at hcon; exact hnot hcon
    · refine Or.inr (Or.inr (Or.inr ⟨hR1b, ?_⟩))
      have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
      have h1b' : Yf (x ∘ pi24) 4 0 + Yf (x ∘ pi24) 4 1 ≤ 1 ∨
          Yf (x ∘ pi24) 3 0 + Yf (x ∘ pi24) 3 1 ≤ 1 := by
        by_contra hcon; push Not at hcon; exact hR1b.2 hcon
      have hnot := g13_1_boxL1b (sym24 F) hO' (yf_p42 (sym24 F)) (yf_p32 (sym24 F)) h1b'
      by_contra hcon; push Not at hcon; exact hnot hcon
  exact hrem x F s t hCR hr3 ho45 hBox' hFail012 hFail012' hFail126

/-- Assembles `CoreRest` from the narrowed tail remainders (`ChainTailG10DU_rem`,
`ChainTailG11b_rem`, `ChainTailG12`, `ChainTailG13_rem`). -/
public theorem coreRest_of_tails''
    (hG10DU : ChainTailG10DU_rem) (hG11b : ChainTailG11b_rem)
    (hG12 : ChainTailG12) (hG13 : ChainTailG13_rem) :
    CoreRest :=
  coreRest_of_tails' (chainTailG10DU_of_rem hG10DU)
    (chainTailG11_of_G11b (chainTailG11b_of_rem hG11b))
    hG12 (chainTailG13_of_rem hG13)

end Minimality.ChainTails3
