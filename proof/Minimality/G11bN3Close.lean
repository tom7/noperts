module

public import Minimality.G10RN7Kill
public import Minimality.ChainTails12
public import Minimality.G10Core3
public import Minimality.G10DUWire
public import Minimality.G11bCells2

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.G11bN3Close

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.G11bCells Minimality.G11bCells2
  Minimality.T24.Kenobi Minimality.FootView025 Minimality.G10RN7Kill Minimality.TailR0Cells
  Minimality.G10RN7 Minimality.G13Carbon Minimality.G13Generic Minimality.G13Kill
  Minimality.G13Assembly2 Minimality.G13Tie Minimality.G13Q Minimality.G13Corner8Proof
  Minimality.G13Corner3Proof Minimality.G10Corner Minimality.G10T246 Minimality.G12Letter Minimality.G13Corner7Proof
  Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

theorem n3c_p3_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

theorem n3c_f5_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

/-! ### (1) `G11bResN3neg` is empty -/

theorem n3c_n3_t6 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, w7 x (t6 x)⟫ := by
  have hp := n3c_p3_pos F
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (x3_sub_x2 F)
  simp only [real_inner_smul_right, F.inner_sub] at h
  rw [F.zero 3 3 (by decide)] at h
  have hn := F.neg 3 2 (by decide)
  by_contra hc; push Not at hc
  nlinarith

theorem n3c_n3_t8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, w7 x (t8 x)⟫ := by
  have hp := n3c_p3_pos F
  have h := congrArg (fun v => ⟪F.N 3, v⟫) (x3_sub_x6 F)
  simp only [real_inner_smul_right, F.inner_sub] at h
  rw [F.zero 3 3 (by decide)] at h
  have hn := F.neg 3 6 (by decide)
  by_contra hc; push Not at hc
  nlinarith

theorem n3c_t4_lt_t8 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : t4 x < t8 x := by
  have hp := n3c_p3_pos F
  have h := congrArg (fun v => ⟪F.N 4, v⟫) (x3_sub_x6 F)
  simp only [real_inner_smul_right, F.inner_sub] at h
  rw [F.zero 4 6 (by decide)] at h
  have hn := F.neg 4 3 (by decide)
  have hlt : ⟪F.N 4, w7 x (t8 x)⟫ < 0 := by
    by_contra hc; push Not at hc
    nlinarith
  by_contra hge; push Not at hge
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  have h1 : t8 x * (1 + omega4 x) ≤ 1 + omega3 x := by
    have : t8 x ≤ (1 + omega3 x) / (1 + omega4 x) := hge
    rwa [le_div_iff₀ h4] at this
  rw [w7_f4] at hlt
  nlinarith

theorem n3c_n3_affine (F : S0xFac 9 s0x_S24 x) (a b c : ℝ) :
    ⟪F.N 3, w7 x c⟫ * (b - a) =
      ⟪F.N 3, w7 x a⟫ * (b - c) + ⟪F.N 3, w7 x b⟫ * (c - a) := by
  simp only [w7, inner_add_right, real_inner_smul_right]
  ring

theorem g11bResN3neg : G11bResN3neg := by
  intro x F hB h6 hN3 _
  exfalso
  obtain ⟨_, hC, _, _, _⟩ := hB
  have h48 := n3c_t4_lt_t8 F hC
  have aff := n3c_n3_affine F (t6 x) (t8 x) (t4 x)
  have g6 := n3c_n3_t6 F
  have g8 := n3c_n3_t8 F
  nlinarith [mul_pos g6 (sub_pos.2 h48), mul_pos g8 (sub_pos.2 h6)]


/-! ### (3) `V025 = (A025 + B025) footVec(x0, x2, x5)` and the kill of P9, P14 when `Yf x 5 0 <= 1` -/

theorem n3c_aux1 (u0 u2 : ℝ³) :
    ⟪u0 - u2, u0 - u2⟫ = ⟪u0, u0⟫ - 2 * ⟪u0, u2⟫ + ⟪u2, u2⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u0 u2]; ring

theorem n3c_aux2 (u0 u2 u6 : ℝ³) (d e f : ℝ) :
    ⟪(1 - d) • u0 - e • u2 - f • u6, u0 - u2⟫ =
      (1 - d) * (⟪u0, u0⟫ - ⟪u0, u2⟫) + e * (⟪u2, u2⟫ - ⟪u0, u2⟫) +
        f * (⟪u2, u6⟫ - ⟪u0, u6⟫) := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
  rw [real_inner_comm u2 u0, real_inner_comm u6 u0, real_inner_comm u6 u2]
  ring

theorem n3c_AB (x : Fin 7 → ℝ³) : A025 x + B025 x = ⟪x 0 - x 2, x 0 - x 2⟫ := by
  have e : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have h00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have h01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have h11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  rw [e, n3c_aux1]
  unfold A025 B025
  rw [h00, h01, h11]
  ring

theorem n3c_AB_pos (F : S0xFac 9 s0x_S24 x) : 0 < A025 x + B025 x := by
  rw [n3c_AB x]
  refine real_inner_self_pos.mpr (sub_ne_zero.mpr ?_)
  intro h
  have := (Minimality.H24.SAT.inj_of_fac F) h
  exact absurd this (by decide)

theorem n3c_lam (F : S0xFac 9 s0x_S24 x) :
    footLam (x 0) (x 2) (x 5) * (A025 x + B025 x) =
      (1 - Yf x 5 0) * B025 x + Yf x 5 1 * A025 x + Yf x 5 2 * delta012 x := by
  have hAB := n3c_AB_pos F
  have h5 := frame_vec F 5
  have e05 : x 0 - x 5 = (1 - Yf x 5 0) • (x 0 - x 1) - Yf x 5 1 • (x 2 - x 1) -
      Yf x 5 2 • (x 6 - x 1) := by
    have : x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) := by abel
    rw [this, h5]; module
  have e02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  have h00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := rfl
  have h01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := rfl
  have h11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := rfl
  have h02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := rfl
  have h12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := rfl
  have hn : ⟪x 0 - x 5, x 0 - x 2⟫ = (1 - Yf x 5 0) * B025 x + Yf x 5 1 * A025 x +
      Yf x 5 2 * delta012 x := by
    rw [e05, e02, n3c_aux2]
    unfold A025 B025 delta012
    rw [h00, h01, h11, h02, h12]
    ring
  have hd : A025 x + B025 x = ⟪x 0 - x 2, x 0 - x 2⟫ := n3c_AB x
  unfold footLam
  rw [hn, ← hd]
  exact div_mul_cancel₀ _ hAB.ne'


theorem n3c_e05 (F : S0xFac 9 s0x_S24 x) :
    x 0 - x 5 = (1 - Yf x 5 0) • (x 0 - x 1) - Yf x 5 1 • (x 2 - x 1) -
      Yf x 5 2 • (x 6 - x 1) := by
  have h5 := frame_vec F 5
  have : x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) := by abel
  rw [this, h5]; module

/-- Exact frame identity: `V025 = (A025 + B025) footVec(x0, x2, x5)`. -/
theorem n3c_v025_eq (F : S0xFac 9 s0x_S24 x) :
    V025 x = (A025 x + B025 x) • footVec (x 0) (x 2) (x 5) := by
  have hAB := n3c_AB_pos F
  have hf := (n3c_f5_pos F).ne'
  have hl : footLam (x 0) (x 2) (x 5) =
      ((1 - Yf x 5 0) * B025 x + Yf x 5 1 * A025 x + Yf x 5 2 * delta012 x) / (A025 x + B025 x) := by
    rw [eq_div_iff hAB.ne']; exact n3c_lam F
  have ho : o5_of x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := rfl
  have e02 : x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) := by abel
  unfold V025
  rw [footVec_eq, n3c_e05 F, hl, e02, emb_frameE_eq, ho]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem n3c_n3 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, V025 x⟫ = (A025 x + B025 x) * footLam (x 0) (x 2) (x 5) * F.f 3 (x 2) := by
  rw [n3c_v025_eq F, footVec_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]
  ring

theorem n3c_n5 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, V025 x⟫ = (A025 x + B025 x) * F.f 5 (x 0) *
      (1 - footLam (x 0) (x 2) (x 5) - Yf x 5 0) := by
  have h5 := frame_vec F 5
  have h := congrArg (fun v => ⟪F.N 5, v⟫) h5
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
  rw [n3c_v025_eq F, footVec_eq, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    F.inner_sub, F.inner_sub, F.zero 5 2 (by decide)]
  linear_combination (-(A025 x + B025 x)) * h

/-- `N5 . V025 > 0` and `Yf x 5 0 <= 1` force `N3 . V025 < 0`. -/
theorem n3c_n3_neg (F : S0xFac 9 s0x_S24 x) (h5 : 0 < ⟪F.N 5, V025 x⟫) (hd : Yf x 5 0 ≤ 1) :
    ⟪F.N 3, V025 x⟫ < 0 := by
  have hAB := n3c_AB_pos F
  have hf0 := F.neg 5 0 (by decide)
  have hf2 := F.neg 3 2 (by decide)
  rw [n3c_n5 F] at h5
  have h1 : 1 - footLam (x 0) (x 2) (x 5) - Yf x 5 0 < 0 := by
    by_contra hc; push Not at hc
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hAB (neg_pos.2 hf0)).le (neg_nonpos.2 hc)
    nlinarith [mul_nonneg hAB.le (mul_nonneg (neg_nonneg.2 hf0.le) hc)]
  have hl : 0 < footLam (x 0) (x 2) (x 5) := by linarith
  rw [n3c_n3 F]
  exact mul_neg_of_pos_of_neg (mul_pos hAB hl) hf2

/-! ### G10RN7Rem4 -/

/-- `Surv` with `P9`, `P14` carrying `1 < Yf x 5 0`. -/
def Surv4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  LC025Tie x F ∨ (P9 x F ∧ 1 < Yf x 5 0) ∨ P11A x F ∨ P11B x F ∨ (P14 x F ∧ 1 < Yf x 5 0)

def G10RN7Rem4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    BoxL1a x F → BoxR1a x F → RN7 x F → 1 < Yf x 3 2 → Yf x 4 0 ≤ 1 →
    Surv4 x F → ¬ LetterOK (x ∘ pi24) (sym24 F) →
    ¬ WCond x F → ¬ ACond x F → ¬ MCond x → IsRupert (univ.image x)

theorem surv4_of_surv (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hRN : RN7 x F) (h : Surv x F) : Surv4 x F := by
  have h5 := n5_V025_pos F hCR hRN
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    by_contra hc; push Not at hc
    exact absurd h.1 (not_lt.2 (n3c_n3_neg F h5 hc).le)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h, ?_⟩)))
    by_contra hc; push Not at hc
    exact absurd h.1 (not_lt.2 (n3c_n3_neg F h5 hc).le)

theorem g10RN7Rem3_of_rem4 (h : G10RN7Rem4) : G10RN7Rem3 := by
  intro x F s t hCR hL hR hN hr ha hs h2 w a m
  exact h x F s t hCR hL hR hN hr ha (surv4_of_surv F hCR hN hs) h2 w a m


/-! ### (2) `G11bResN3zero` away from the level-0 ties `z0 = z5`, `z3 = z5`: view P' = rim `0-6-3-5` -/

theorem n3c_det3_revG (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, Minimality.RimBridge24.det3_neg_left]

macro "edgeTacN " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [n3c_det3_revG]; linarith [$E])
  | (rw [n3c_det3_revG, det3_perm23]; linarith [$E]))

theorem n3c_r0635_inj : Function.Injective (![0, 6, 3, 5] : ZMod 4 → Fin 7) := by decide

/-- The tilt `v0 = eps (x2 - x3) + (x4 - x6)` at `w7(t4)`: `N4, N3 > 0`, `N7 < 0`. -/
theorem n3c_tilt (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h46 : t4 x < t6 x) :
    ∃ v : ℝ³, 0 < ⟪F.N 4, v⟫ ∧ 0 < ⟪F.N 3, v⟫ ∧ ⟪F.N 7, v⟫ < 0 := by
  have hp := n3c_p3_pos F
  have f32 := F.neg 3 2 (by decide)
  have f36 := F.neg 3 6 (by decide)
  have f74 := F.neg 7 4 (by decide)
  set ε : ℝ := (-F.f 3 (x 6)) / (2 * (-F.f 3 (x 2))) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have key : ∀ a b : ℝ, 0 < a → b / (2 * a) * a = b / 2 := by
    intro a b ha; field_simp
  have hεf : ε * (-F.f 3 (x 2)) = (-F.f 3 (x 6)) / 2 := key _ _ (by linarith)
  refine ⟨ε • (x 2 - x 3) + (x 4 - x 6), ?_, ?_, ?_⟩
  · have h6 : ⟪F.N 4, w7 x (t6 x)⟫ < 0 := w7_f4_neg F hC h46
    have h := congrArg (fun v => ⟪F.N 4, v⟫) (x3_sub_x2 F)
    simp only [real_inner_smul_right, F.inner_sub] at h
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 4 4 (by decide), F.zero 4 6 (by decide)]
    nlinarith [mul_pos hε0 (mul_pos hp (neg_pos.2 h6))]
  · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 3 4 (by decide), F.zero 3 3 (by decide)]
    nlinarith
  · rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)]
    nlinarith

/-- View P' (rim `0-6-3-5` at `w7(t4)` tilted by `v0`), strict version: no level-0 tie `z0 = z5`, `z3 = z5`. -/
theorem isRupert_rim0635_N3zero (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x)
    (hL2 : BoxL2 x F) (hR2 : BoxR2 x F) (h46 : t4 x < t6 x)
    (hN3 : ⟪F.N 3, w7 x (t4 x)⟫ = 0) (hS : ¬ S1G11b x)
    (h05 : zt x (t4 x) 0 ≠ zt x (t4 x) 5) (h35 : zt x (t4 x) 3 ≠ zt x (t4 x) 5) :
    IsRupert (univ.image x) := by
  obtain ⟨v, hv4, hv3, hv7⟩ := n3c_tilt F hC h46
  have ht0 := t4_pos hC
  have ht2 : t4 x < t2 x := t4_lt_t2_of_n3_zero F hC hN3
  have ht8 : t4 x < t8 x := lt_trans h46 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x (t4 x)⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x (t4 x)⟫ < 0 := w7_f1_neg F ht0
  have hN2 : ⟪F.N 2, w7 x (t4 x)⟫ < 0 := w7_f2_neg F hC ht2
  have hN6 : ⟪F.N 6, w7 x (t4 x)⟫ < 0 := w7_f6_neg F h46
  have hne : w7 x (t4 x) ≠ 0 := by
    intro h0
    have := w7_f5_neg F (t4 x)
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hz6 : ⟪x 6 - x 1, w7 x (t4 x)⟫ < ⟪x 0 - x 1, w7 x (t4 x)⟫ :=
    w7_z06_pos F hL2 hR2 hO hC ht0.le (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)
  change zt x (t4 x) 6 < zt x (t4 x) 0 at hz6
  have hS' : ¬ (zt x (t4 x) 5 < zt x (t4 x) 0 ∧ zt x (t4 x) 5 < zt x (t4 x) 3) := hS
  have dz : ∀ i j : Fin 7, ⟪x j - x i, w7 x (t4 x)⟫ = zt x (t4 x) j - zt x (t4 x) i := by
    intro i j
    unfold zt
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
  refine rimAny F (w7 x (t4 x)) v 0 hne (by decide : 3 ≤ 4)
    ![0, 6, 3, 5] n3c_r0635_inj ![1, 7, 6, 2] ![4, 8, 3, 3]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (-(orientSign x)) (neg_ne_zero.2 (orientSign_ne_zero x)) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show -(orientSign x) * Minimality.det3 (x 6 - x 0) (F.N 1) (F.N 4) < 0
      edgeTacN (edge06_14 F)
    · show -(orientSign x) * Minimality.det3 (x 3 - x 6) (F.N 7) (F.N 8) < 0
      edgeTacN (edge36_78 F)
    · show -(orientSign x) * Minimality.det3 (x 5 - x 3) (F.N 6) (F.N 3) < 0
      edgeTacN (edge35_36 F)
    · show -(orientSign x) * Minimality.det3 (x 0 - x 5) (F.N 2) (F.N 3) < 0
      edgeTacN (edge05_23 F)
  · intro i; fin_cases i
    · exact lexdn_gen F _ _ _ hN1
    · exact lexdn_le _ _ _ (Or.inr ⟨w7_f7 F _, hv7⟩)
    · exact lexdn_gen F _ _ _ hN6
    · exact lexdn_gen F _ _ _ hN2
  · intro i; fin_cases i
    · exact lexup_le _ _ _ (Or.inr ⟨w7_f4_t4 F hC, hv4⟩)
    · exact lexup_gen F _ _ _ hN8
    · exact lexup_le _ _ _ (Or.inr ⟨hN3, hv3⟩)
    · exact lexup_le _ _ _ (Or.inr ⟨hN3, hv3⟩)
  · -- unimodality from level 0 (cycle 0, 6, 3, 5)
    rcases lt_or_gt_of_ne h05 with h | h
    · rcases lt_or_gt_of_ne h35 with h' | h'
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (Or.inl (show 0 < ⟪x 5 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact Or.inr (Or.inl (show 0 < ⟪x 5 - x 3, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact absurd rfl hi
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (Or.inl (show 0 < ⟪x 5 - x 0, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
        · exact absurd rfl hi
        · exact Or.inl (Or.inl (show 0 < ⟪x 3 - x 5, w7 x (t4 x)⟫ by rw [dz]; linarith))
    · have h3 : zt x (t4 x) 3 < zt x (t4 x) 5 := by
        rcases lt_or_gt_of_ne h35 with h' | h'
        · exact h'
        · exact absurd ⟨h, h'⟩ hS'
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl (Or.inl (show 0 < ⟪x 0 - x 6, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact Or.inr (Or.inl (show 0 < ⟪x 5 - x 3, w7 x (t4 x)⟫ by rw [dz]; linarith))
      · exact Or.inr (Or.inl (show 0 < ⟪x 0 - x 5, w7 x (t4 x)⟫ by rw [dz]; linarith))


/-- The remaining level-0 tie residue of `G11bResN3zero` (`z0 = z5` or `z3 = z5` at `w7(t4)`). -/
def G11bResN3zeroTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), G11bBase x F → t4 x < t6 x →
    ⟪F.N 3, w7 x (t4 x)⟫ = 0 → ¬ S1G11b x →
    (zt x (t4 x) 0 = zt x (t4 x) 5 ∨ zt x (t4 x) 3 = zt x (t4 x) 5) → IsRupert (univ.image x)

/-- `G11bResN3zero` is reduced to the level-0 ties. -/
theorem g11bResN3zero_of_tie (h : G11bResN3zeroTie) : G11bResN3zero := by
  intro x F hB h46 hN3 hS _
  by_cases ht : zt x (t4 x) 0 = zt x (t4 x) 5 ∨ zt x (t4 x) 3 = zt x (t4 x) 5
  · exact h x F hB h46 hN3 hS ht
  · push Not at ht
    obtain ⟨hO, hC, hL2, hR2, _⟩ := hB
    exact isRupert_rim0635_N3zero F hO hC hL2 hR2 h46 hN3 hS ht.1 ht.2

end Minimality.G11bN3Close
