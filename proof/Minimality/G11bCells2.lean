module

public import Minimality.G11bCells

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G11bCells2: formalization of Carbon A392 (hand) on top of `G11bCells`.

* `w7_comb` : the ring identity `w7(t) = a5 (x5 - x2) + a6 (x6 - x2) + a0 (x2 - x0)`.
* `inner_comb3_a392` : general self-dot lemma.
* `not_z5_z6_le_z2` : `z5 <= z2 /\ z6 <= z2` is impossible at `w7(t)`, `t <= t2`, `z2 < z0`.
* `isRupert_rim0526_a392` : rim `0-5-2-6` at `(w7 t, eps (E1 - E2), +(E1 + E2))`.
* `cellBcov`, `cellLcov`, `cellE0cov`, `cellMain` and the reduction `chainTailG11b_rem7_of_T3'`.

Scratch file (module).
-/

namespace Minimality.G11bCells2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. General self-dot lemma -/

/-- `w = a (p - q) + b (r - s) + c (u - v)` gives `<w, w> = a <p - q, w> + b <r - s, w> + c <u - v, w>`. -/
theorem inner_comb3_a392 {w p q r s u v : ℝ³} {a b c : ℝ}
    (h : w = a • (p - q) + b • (r - s) + c • (u - v)) :
    ⟪w, w⟫ = a * ⟪p - q, w⟫ + b * ⟪r - s, w⟫ + c * ⟪u - v, w⟫ := by
  have : ⟪w, w⟫ = ⟪a • (p - q) + b • (r - s) + c • (u - v), w⟫ := by rw [← h]
  rw [this, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left]

/-! ### 2. The ring identity -/

private theorem omega5_mul_f' (F : S0xFac 9 s0x_S24 x) :
    omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  have hf : Yf x 5 2 ≠ 0 := by
    rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
    exact ((Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)).ne'
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob]
  rw [ho5]; field_simp

private theorem f5_pos' (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

/-- Coefficients of A392: `a5`. -/
noncomputable def ca5 (x : Fin 7 → ℝ³) : ℝ := (omega3 x + 1) / (Yf x 5 2 * (omega5 x + 1))
/-- `a6 = t2 - t`. -/
noncomputable def ca6 (x : Fin 7 → ℝ³) (t : ℝ) : ℝ := t2 x - t
/-- `a0`. -/
noncomputable def ca0 (x : Fin 7 → ℝ³) : ℝ :=
  (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1) / (Yf x 5 2 * (omega5 x + 1))

/-- **[A392 identity]** for all `t`: `w7(t) = a5 (x5 - x2) + a6 (x6 - x2) + a0 (x2 - x0)`. -/
theorem w7_comb (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (t : ℝ) :
    w7 x t = ca5 x • (x 5 - x 2) + ca6 x t • (x 6 - x 2) + ca0 x • (x 2 - x 0) := by
  have h5 : (0 : ℝ) < omega5 x + 1 := by linarith [hC.2.2.1]
  have hf := f5_pos' F
  have ho5 := omega5_mul_f' F
  have hden : Yf x 5 2 * (omega5 x + 1) ≠ 0 := (mul_pos hf h5).ne'
  have hv := frame_vec F 5
  have hT2 : t2 x * (Yf x 5 2 * (omega5 x + 1)) = Yf x 5 2 * (omega3 x * omega5 x - 1) := by
    have h5' : omega5 x + 1 ≠ 0 := h5.ne'
    unfold t2
    have : (omega3 x * omega5 x - 1) / (1 + omega5 x) * (Yf x 5 2 * (omega5 x + 1)) =
        Yf x 5 2 * (omega3 x * omega5 x - 1) := by
      rw [add_comm (1 : ℝ) (omega5 x)]; field_simp
    exact this
  have cA : ca5 x * Yf x 5 0 - ca0 x = 1 := by
    have : ca5 x * Yf x 5 0 - ca0 x =
        ((omega3 x + 1) * Yf x 5 0 - (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1)) /
          (Yf x 5 2 * (omega5 x + 1)) := by unfold ca5 ca0; ring
    rw [this, div_eq_one_iff_eq hden]
    linear_combination (-1 : ℝ) * ho5
  have cB0 : ca5 x * (Yf x 5 1 - 1) + ca0 x = t2 x := by
    have : ca5 x * (Yf x 5 1 - 1) + ca0 x =
        ((omega3 x + 1) * (Yf x 5 1 - 1) + (omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1)) /
          (Yf x 5 2 * (omega5 x + 1)) := by unfold ca5 ca0; ring
    rw [this, div_eq_iff hden, hT2]
    linear_combination (-(omega3 x)) * ho5
  have cB : ca5 x * (Yf x 5 1 - 1) - ca6 x t + ca0 x = t := by
    unfold ca6; linarith
  have hcaD : ca5 x * (Yf x 5 2 * (omega5 x + 1)) = omega3 x + 1 := by
    unfold ca5; exact div_mul_cancel₀ _ hden
  have cC : ca5 x * Yf x 5 2 + ca6 x t = omega3 x - t := by
    have h0 : (ca5 x * Yf x 5 2 + t2 x - omega3 x) * (Yf x 5 2 * (omega5 x + 1)) = 0 := by
      linear_combination Yf x 5 2 * hcaD + hT2
    rcases mul_eq_zero.1 h0 with h | h
    · unfold ca6; linarith
    · exact absurd h hden
  have e5 : x 5 - x 2 = Yf x 5 0 • (x 0 - x 1) + (Yf x 5 1 - 1) • (x 2 - x 1) +
      Yf x 5 2 • (x 6 - x 1) := by
    have : x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) := by abel
    rw [this, hv]; module
  have e6 : x 6 - x 2 = (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have e0 : x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) := by module
  have : ca5 x • (x 5 - x 2) + ca6 x t • (x 6 - x 2) + ca0 x • (x 2 - x 0) =
      (ca5 x * Yf x 5 0 - ca0 x) • (x 0 - x 1) +
      (ca5 x * (Yf x 5 1 - 1) - ca6 x t + ca0 x) • (x 2 - x 1) +
      (ca5 x * Yf x 5 2 + ca6 x t) • (x 6 - x 1) := by
    rw [e5, e6, e0]; module
  rw [this, cA, cB, cC]
  unfold w7
  module

theorem ca5_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 0 < ca5 x := by
  have h5 : (0 : ℝ) < omega5 x + 1 := by linarith [hC.2.2.1]
  have := hC.1
  unfold ca5
  exact div_pos (by linarith) (mul_pos (f5_pos' F) h5)

theorem ca6_nonneg {t : ℝ} (ht : t ≤ t2 x) : 0 ≤ ca6 x t := by
  unfold ca6; linarith

/-- `a0 > 0` from `f7(x5) < 0`. -/
theorem ca0_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : 0 < ca0 x := by
  have h5 : (0 : ℝ) < omega5 x + 1 := by linarith [hC.2.2.1]
  have hf := f5_pos' F
  unfold ca0
  refine div_pos ?_ (mul_pos hf h5)
  have hk : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have hneg : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have h0 := w7_f7 F 0
  simp only [w7, inner_add_right, real_inner_smul_right, F.inner_sub, zero_mul] at h0
  rw [F.zero 7 6 (by decide)] at h0
  have hv := congrArg (fun v => ⟪F.N 7, v⟫) (frame_vec F 5)
  simp only [F.inner_sub, inner_add_right, real_inner_smul_right] at hv
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at hv
  -- hv : f7 x5 - f7 x1 = d (f7 x0 - f7 x1) + e (0 - f7 x1) + f (0 - f7 x1)
  have key : F.f 7 (x 5) = (-F.f 7 (x 1)) * (-(omega3 x * Yf x 5 0 - Yf x 5 1 - Yf x 5 2 + 1)) := by
    linear_combination hv + Yf x 5 0 * h0
  by_contra hc
  push Not at hc
  have : 0 ≤ F.f 7 (x 5) := by
    rw [key]; exact mul_nonneg hk.le (by linarith)
  linarith

/-! ### 3. The self-dot consequence -/

/-- **Key lemma (A392 sec. 1).**  At `w7(t)`, `t <= t2`, with `z2 < z0`: `z5 <= z2 /\ z6 <= z2` is impossible. -/
theorem not_z5_z6_le_z2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {t : ℝ} (ht : t ≤ t2 x)
    (hz : zt x t 2 < zt x t 0) (hw : w7 x t ≠ 0) :
    ¬ (zt x t 5 ≤ zt x t 2 ∧ zt x t 6 ≤ zt x t 2) := by
  rintro ⟨h5, h6⟩
  have hI := inner_comb3_a392 (w7_comb F hC t)
  have hww : 0 < ⟪w7 x t, w7 x t⟫ := real_inner_self_pos.2 hw
  have e5 : ⟪x 5 - x 2, w7 x t⟫ = zt x t 5 - zt x t 2 := by
    simp only [zt, inner_sub_left]; ring
  have e6 : ⟪x 6 - x 2, w7 x t⟫ = zt x t 6 - zt x t 2 := by
    simp only [zt, inner_sub_left]; ring
  have e0 : ⟪x 2 - x 0, w7 x t⟫ = zt x t 2 - zt x t 0 := by
    simp only [zt, inner_sub_left]; ring
  rw [e5, e6, e0] at hI
  have a5 := ca5_pos F hC
  have a6 := ca6_nonneg (x := x) ht
  have a0 := ca0_pos F hC
  nlinarith [mul_nonneg a5.le (sub_nonneg.2 h5), mul_nonneg a6 (sub_nonneg.2 h6),
    mul_pos a0 (sub_pos.2 hz)]

/-! ### 4. The rim `0-5-2-6` at `(w7 t, eps (E1 - E2), +(E1 + E2))` -/

private theorem det3_revH (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTacH " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_revH]; linarith [$E])
  | (rw [det3_revH, det3_perm23]; linarith [$E]))

private theorem r0526_inj : Function.Injective (![0, 5, 2, 6] : ZMod 4 → Fin 7) := by decide

theorem zt_le_of_zlw_lt {ε t : ℝ} {i j : Fin 7} (h : zlw x ε t i < zlw x ε t j) :
    zt x t i ≤ zt x t j := by
  by_contra hc; push Not at hc
  exact absurd (zlw_lt_of_zt_lt ε t hc) (not_lt.2 h.le)

/-- Rim bridge `0-5-2-6`, `t6 < t <= t4`, `t <= t2`, `0 < t`, `N3 . w7(t) > 0`, `eps < 0`.  Hypotheses:
`z6 < z0` and `not (z5 <= z2 and z6 <= z2)` at level 0.  No tie hypothesis: the lex tilt decides ties. -/
theorem isRupert_rim0526_a392 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε < 0)
    (ht0 : 0 < t) (ht4 : t ≤ t4 x) (ht6 : t6 x < t) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (hz6 : zt x t 6 < zt x t 0) (hz : ¬ (zt x t 5 ≤ zt x t 2 ∧ zt x t 6 ≤ zt x t 2)) :
    IsRupert (univ.image x) := by
  have ht2 : t ≤ t2 x := le_trans ht4 (t4_le_t2 hC)
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN5 : ⟪F.N 5, w7 x t⟫ < 0 := w7_f5_neg F t
  have hN6 : 0 < ⟪F.N 6, w7 x t⟫ := w7_f6_pos F ht6
  have hN2 : LexPos3 (-⟪F.N 2, w7 x t⟫) (-⟪F.N 2, w7v1 x ε⟫) (-⟪F.N 2, w7v2 x⟫) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC h)
    · apply lexdn_le; right
      refine ⟨by rw [h]; exact w7_f2_t2 F hC, ?_⟩
      rw [v1_inner, F.zero 2 2 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith
  have hN4 : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, w7v1 x ε⟫ ⟪F.N 4, w7v2 x⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · apply lexup_le; right
      refine ⟨by rw [h]; exact w7_f4_t4 F hC, ?_⟩
      rw [v1_inner, F.zero 4 6 (by decide)]
      have := F.neg 4 2 (by decide)
      nlinarith
  refine rimAny F (w7 x t) (w7v1 x ε) (w7v2 x) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 5, 2, 6] r0526_inj ![2, 2, 5, 1] ![3, 6, 7, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTacH (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 2 - x 5) (F.N 2) (F.N 6) < 0
      edgeTacH (edge25_26 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 2) (F.N 5) (F.N 7) < 0
      edgeTacH (edge26_57 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTacH (edge06_14 F)
  · intro i; fin_cases i
    · exact hN2
    · exact hN2
    · exact lexdn_gen F _ _ _ hN5
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN6
    · exact lexpos_n7 F ε t
    · exact hN4
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zlw x ε t ((![0, 5, 2, 6] : ZMod 4 → Fin 7) i) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zlw_ne F hε.ne t (fun h => hne (r0526_inj h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · have a3' : zlw x ε t 6 < zlw x ε t 2 := a3
        have a4' : zlw x ε t 5 < zlw x ε t 2 := a4
        exact hz ⟨zt_le_of_zlw_lt a4', zt_le_of_zlw_lt a3'⟩
      · have b3' : zlw x ε t 0 < zlw x ε t 6 := b3
        have e := zt_le_of_zlw_lt b3'
        linarith
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- **Cell B (A392 sec. 1).**  `t6 < t4` and `N3 . w7(t4) > 0`: Rupert on `BoxL2 /\ BoxR2`, no `S1`, no tie hypothesis. -/
theorem cellBcov (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL2 : BoxL2 x F)
    (hR2 : BoxR2 x F) (h6 : t6 x < t4 x) (hN3 : 0 < ⟪F.N 3, w7 x (t4 x)⟫) :
    IsRupert (univ.image x) := by
  have ht0 := t4_pos hC
  have hto : t4 x ≤ omega3 x := le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le
  have hz2 := w7_z02_pos F hL2 hR2 hO hC ht0.le hto
  have hz6 := w7_z06_pos F hL2 hR2 hO hC ht0.le hto
  have e2 : zt x (t4 x) 2 < zt x (t4 x) 0 := by
    unfold zt; rw [inner_sub_left, inner_sub_left]
    rw [inner_sub_left, inner_sub_left] at hz2; linarith
  have e6 : zt x (t4 x) 6 < zt x (t4 x) 0 := by
    unfold zt; rw [inner_sub_left, inner_sub_left]
    rw [inner_sub_left, inner_sub_left] at hz6; linarith
  exact isRupert_rim0526_a392 F hC (ε := -1) (by norm_num) ht0 le_rfl h6 hN3 e6
    (not_z5_z6_le_z2 F hC (t4_le_t2 hC) e2 (w7_ne_zero F hN3))


/-! ### 5. Cells of the not-S1 residue -/

/-- Cell B of A392: `t6 < t4` and `N3 . w7(t4) > 0`. -/
def Bcov (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  t6 x < t4 x ∧ 0 < ⟪F.N 3, w7 x (t4 x)⟫

/-- The failure of the fixed lex tilt `(w7 t4, -(E1 - E2), -(E1 + E2))` for the rim `0-5-3-6`: `z0` and `z3` both
beat `z5` in the lex order. -/
def LexFail (x : Fin 7 → ℝ³) : Prop :=
  zlw2 x (-1) (t4 x) 5 < zlw2 x (-1) (t4 x) 0 ∧ zlw2 x (-1) (t4 x) 5 < zlw2 x (-1) (t4 x) 3

private theorem r0536_inj3 : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

/-- Generalization of `isRupert_rim0536_P`: the level-0 hypothesis `z0 < z5 or z3 < z5` is replaced by the lex
condition `not LexFail` at `(eps)`, which also covers level-0 ties (adjacent maxima, or tilt-resolved ties). -/
theorem isRupert_rim0536_Plex (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε < 0)
    (ht0 : 0 < t) (ht4 : t ≤ t4 x) (ht6 : t ≤ t6 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (hz6 : zt x t 6 < zt x t 0)
    (hS : ¬ (zlw2 x ε t 5 < zlw2 x ε t 0 ∧ zlw2 x ε t 5 < zlw2 x ε t 3)) :
    IsRupert (univ.image x) := by
  have ht2 : t ≤ t2 x := le_trans ht4 (t4_le_t2 hC)
  have ht8 : t < t8 x := lt_of_le_of_lt ht6 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : LexPos3 (-⟪F.N 2, w7 x t⟫) (-⟪F.N 2, w7v1 x ε⟫) (-⟪F.N 2, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC h)
    · apply lexdn_le; right
      refine ⟨by rw [h]; exact w7_f2_t2 F hC, ?_⟩
      rw [v1_inner, F.zero 2 2 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith
  have hN6 : LexPos3 (-⟪F.N 6, w7 x t⟫) (-⟪F.N 6, w7v1 x ε⟫) (-⟪F.N 6, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht6 with h | h
    · exact lexdn_gen F _ _ _ (w7_f6_neg F h)
    · apply lexdn_le; right
      refine ⟨by rw [w7_f6, h]; ring, ?_⟩
      rw [v1_inner, F.zero 6 2 (by decide)]
      have := F.neg 6 6 (by decide)
      nlinarith
  have hN4 : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, w7v1 x ε⟫ ⟪F.N 4, -(w7v2 x)⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · apply lexup_le; right
      refine ⟨by rw [h]; exact w7_f4_t4 F hC, ?_⟩
      rw [v1_inner, F.zero 4 6 (by decide)]
      have := F.neg 4 2 (by decide)
      nlinarith
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 5, 3, 6] r0536_inj3 ![2, 6, 7, 1] ![3, 3, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTacH (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTacH (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTacH (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTacH (edge06_14 F)
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN8
    · exact hN4
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zlw2 x ε t ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zlw2_ne F hε.ne t (fun h => hne (r0536_inj3 h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · exact hS ⟨a2, a4⟩
      · have b3' : zlw2 x ε t 0 < zlw2 x ε t 6 := b3
        have e := zt_le_of_zlw2_lt b3'
        linarith
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-- Cell L: `t4 <= t6`, `N3 . w7(t4) > 0` and `not LexFail`: Rupert (covers `Acov`, adjacent level-0 ties and every
tie that the lex tilt resolves in the right direction). -/
theorem cellLcov (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hL2 : BoxL2 x F)
    (hR2 : BoxR2 x F) (h6 : t4 x ≤ t6 x) (hN3 : 0 < ⟪F.N 3, w7 x (t4 x)⟫) (hS : ¬ LexFail x) :
    IsRupert (univ.image x) :=
  isRupert_rim0536_Plex F hC (ε := -1) (by norm_num) (t4_pos hC) le_rfl h6 hN3
    (w7_z06_pos F hL2 hR2 hO hC (t4_pos hC).le (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)) hS

/-- `Acov x F` gives `not LexFail x`. -/
theorem notLexFail_of_acov (F : S0xFac 9 s0x_S24 x) (hA : Acov x F) : ¬ LexFail x := by
  rintro ⟨h1, h2⟩
  have e1 := zt_le_of_zlw2_lt h1
  have e2 := zt_le_of_zlw2_lt h2
  rcases hA.2.2 with h | h <;> linarith

/-- Cell E0: `t4 < t6`, `N3 . w7(t4) = 0`, `z0 < z5`, not weak pattern II: the `E0` tilt closes it. -/
theorem cellE0cov (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h46 : t4 x < t6 x)
    (hN3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) (h05 : zt x (t4 x) 0 < zt x (t4 x) 5)
    (hII : ¬ (zt x (t4 x) 3 ≤ zt x (t4 x) 5 ∧ zt x (t4 x) 3 ≤ zt x (t4 x) 6)) :
    IsRupert (univ.image x) :=
  isRupert_rim0536_E0 F hC (t4_pos hC) (t4_lt_t2_of_n3_zero F hC hN3) le_rfl h46 hN3.ge h05 hII

/-! ### 6. The isolated residues (named Props) -/

/-- Common hypotheses of the residue Props. -/
def G11bBase (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  OB1 x ∧ CbarIn x ∧ BoxL2 x F ∧ BoxR2 x F ∧ ¬ FacetCellF F

/-- ISOLATED R1: `t6 < t4` and `N3 . w7(t4) <= 0` (not `S1`). -/
def G11bResN3neg : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), G11bBase x F → t6 x < t4 x →
    ⟪F.N 3, w7 x (t4 x)⟫ ≤ 0 → ¬ S1G11b x → IsRupert (univ.image x)

/-- ISOLATED R2: `t4 < t6`, `N3 . w7(t4) = 0`, not `S1`, and the `E0` cell fails (`z5 <= z0`, or weak pattern II). -/
def G11bResN3zero : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), G11bBase x F → t4 x < t6 x →
    ⟪F.N 3, w7 x (t4 x)⟫ = 0 → ¬ S1G11b x →
    ¬ (zt x (t4 x) 0 < zt x (t4 x) 5 ∧
        ¬ (zt x (t4 x) 3 ≤ zt x (t4 x) 5 ∧ zt x (t4 x) 3 ≤ zt x (t4 x) 6)) →
    IsRupert (univ.image x)

/-- ISOLATED R3 (level-0 ties that the fixed tilt resolves the wrong way): `t4 <= t6`, `N3 . w7(t4) > 0`, not `S1`,
and `LexFail`. -/
def G11bResTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), G11bBase x F → t4 x ≤ t6 x →
    0 < ⟪F.N 3, w7 x (t4 x)⟫ → ¬ S1G11b x → LexFail x → IsRupert (univ.image x)

/-- The not-`S1` dispatch at one point. -/
theorem cellMain (r1 : G11bResN3neg) (r2 : G11bResN3zero) (r3 : G11bResTie)
    (F : S0xFac 9 s0x_S24 x) (hB : G11bBase x F) (hS : ¬ S1G11b x) : IsRupert (univ.image x) := by
  obtain ⟨hO, hC, hL2, hR2, hFC⟩ := hB
  have hB : G11bBase x F := ⟨hO, hC, hL2, hR2, hFC⟩
  rcases lt_or_ge (t6 x) (t4 x) with h | h
  · by_cases hN : 0 < ⟪F.N 3, w7 x (t4 x)⟫
    · exact cellBcov F hO hC hL2 hR2 h hN
    · exact r1 x F hB h (not_lt.1 hN) hS
  · by_cases hN : 0 < ⟪F.N 3, w7 x (t4 x)⟫
    · by_cases hL : LexFail x
      · exact r3 x F hB h hN hS hL
      · exact cellLcov F hO hC hL2 hR2 h hN hL
    · have h46 : t4 x < t6 x := by
        rcases h.lt_or_eq with h' | h'
        · exact h'
        · exfalso
          apply hN
          have := w7_f3_pos F (t := t4 x) (by rw [h']) (by rw [h']; exact (t6_lt_t8 F).le)
          exact this
      have h0 : ⟪F.N 3, w7 x (t4 x)⟫ = 0 :=
        le_antisymm (not_lt.1 hN) (n3_w7_t4_nonneg F hC hFC h46)
      by_cases hE : zt x (t4 x) 0 < zt x (t4 x) 5 ∧
          ¬ (zt x (t4 x) 3 ≤ zt x (t4 x) 5 ∧ zt x (t4 x) 3 ≤ zt x (t4 x) 6)
      · exact cellE0cov F hC h46 h0 hE.1 hE.2
      · exact r2 x F hB h46 h0 hS hE

theorem G11bResX_of (r1 : G11bResN3neg) (r2 : G11bResN3zero) (r3 : G11bResTie) : G11bResX := by
  intro x F s t hCR hFC' hL2 hR2 _ _ _ _ _ _ _ hS _
  exact cellMain r1 r2 r3 F ⟨hCR.1, Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR, hL2, hR2,
    Minimality.G13CornerProof.noFC hCR⟩ hS

theorem G11bResM_of (r1 : G11bResN3neg) (r2 : G11bResN3zero) (r3 : G11bResTie) : G11bResM := by
  intro x F s t hCR hFC' hL2 hR2 _ _ _ _ _ _ _ hS _
  have hO : OB1 x := hCR.1
  have hC : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC
  exact isRupert_of_comp_pi24 (cellMain r1 r2 r3 (sym24 F)
    ⟨hO', hC', hR2, boxR2_mirror F hO hC hL2, hFC'⟩ hS)

/-! ### 7. T3' and the final reduction -/

def G11bT3' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → ¬ FacetCellF (sym24 F) →
    BoxL2 x F → BoxR2 x F →
    (LC012Tie x F ∨ LC012BoxL2Fail x F) →
    (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail (x ∘ pi24) (sym24 F)) →
    (LC126Fail x F ∨ LC126Tie x F) →
    (⟪F.N 7, V025 x⟫ < 0 ∨ ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0) →
    Yf x 4 1 * Yf x 5 2 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 5 0 + Yf x 5 1 - 1) →
    (0 < ⟪F.N 5, V025 x⟫ ∨ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫) →
    ((0 < ⟪F.N 1, V025 x⟫ ∧ 0 < ⟪F.N 5, V025 x⟫ ∧ ⟪F.N 7, V025 x⟫ < 0 ∧
      (LC025Tie x F ∨ (0 < ⟪F.N 4, V025 x⟫ ∧ ⟪F.N 6, V025 x⟫ < 0 ∧ LC025Down7Fail x F)) ∧
      ((c1_025 x < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       (c2_025 x < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       LC025Tie x F)) ∨
     (0 < ⟪(sym24 F).N 1, V025 (x ∘ pi24)⟫ ∧ 0 < ⟪(sym24 F).N 5, V025 (x ∘ pi24)⟫ ∧
      ⟪(sym24 F).N 7, V025 (x ∘ pi24)⟫ < 0 ∧
      (LC025Tie (x ∘ pi24) (sym24 F) ∨
        (0 < ⟪(sym24 F).N 4, V025 (x ∘ pi24)⟫ ∧ ⟪(sym24 F).N 6, V025 (x ∘ pi24)⟫ < 0 ∧
         LC025Down7Fail (x ∘ pi24) (sym24 F))) ∧
      ((c1_025 (x ∘ pi24) < 0 ∧ 0 < S4'_num x ∧
         (LC012Tie (x ∘ pi24) (sym24 F) ∨ LC012BoxL2Fail_noM12 (x ∘ pi24) (sym24 F))) ∨
       (c2_025 (x ∘ pi24) < 0 ∧ 0 < S5_num x ∧ (LC012Tie x F ∨ LC012BoxL2Fail_noM12 x F)) ∨
       LC025Tie (x ∘ pi24) (sym24 F)))) →
    ¬ Bcov x F → ¬ Bcov (x ∘ pi24) (sym24 F) →
    S1G11b x → S1G11b (x ∘ pi24) → IsRupert (univ.image x)


/-- `G11bT3'` implies `G11bT3`: the `Bcov` cells are closed by `cellBcov` at `x` and at the mirror. -/
theorem G11bT3_of_T3' (h3 : G11bT3') : G11bT3 := by
  intro x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj h1 h2
  have hO : OB1 x := hCR.1
  have hC : CbarIn x := Minimality.ChainTails3.cbarIn_of_coreRestDomain hCR
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have hC' : CbarIn (x ∘ pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hC
  by_cases hb : Bcov x F
  · exact cellBcov F hO hC hL2 hR2 hb.1 hb.2
  · by_cases hb' : Bcov (x ∘ pi24) (sym24 F)
    · exact isRupert_of_comp_pi24
        (cellBcov (sym24 F) hO' hC' hR2 (boxR2_mirror F hO hC hL2) hb'.1 hb'.2)
    · exact h3 x F s t hCR hFC' hL2 hR2 h012 h012' h126 hDown hCb h5pos hdisj hb hb' h1 h2

/-- **`ChainTailG11b_rem7` from `G11bT3'` and the three residues R1, R2, R3.** -/
theorem chainTailG11b_rem7_of_T3' (h3 : G11bT3') (r1 : G11bResN3neg) (r2 : G11bResN3zero)
    (r3 : G11bResTie) : ChainTailG11b_rem7 :=
  chainTailG11b_rem7_of_T3 (G11bT3_of_T3' h3) (G11bResX_of r1 r2 r3) (G11bResM_of r1 r2 r3)

end Minimality.G11bCells2
