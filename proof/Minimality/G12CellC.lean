module

public import Minimality.G12Units
public import Minimality.G13Corner3
public import Minimality.G13TieC
public import Minimality.ViewP

@[expose] public section

set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# G12CellC: reduction of `G12RemCellC` to three scalar conditions (Carbon A398, hand proof formalized)

At the mirror point `y = x o pi24` (with `BoxL2 y F`), `u0 = N7 x N0 = c (E0 + o3 E1)` for a nonzero real `c`
(`E0 = y 0 - y 1`, `E1 = y 2 - y 1`).  The nine sign facts of `P_u70` are, for `c < 0`, facts 1-6
(unconditional) and three conditions `C7 : 1 < r`, `C8`, `C9 : S < 0`.  For `c > 0` (the other orientation of the frame)
the antipodal view `(u0, -v1, -v2)` closes with all signs reversed (`u70n_rupert`).
-/

namespace Minimality.G12CellC

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.G12Units Minimality.G13TieProof Minimality.G13TieCProof Minimality.ViewP
  Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close Minimality.T24
  Minimality.CoverOB1 Minimality.ChainAssembly Minimality.G13Assembly2 Minimality.H24K.SAT Minimality.Frame Minimality.RimCell

variable {x : Fin 7 → ℝ³}

/-! ### 1. Vector algebra -/

theorem cross_triple (a b c : ℝ³) : cross a (cross b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  ext i; fin_cases i <;> simp [cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem cross_smul_r (k : ℝ) (a b : ℝ³) : cross a (k • b) = k • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem cross_zero_r (a : ℝ³) : cross a 0 = 0 := by
  ext i; fin_cases i <;> simp [cross]

/-- The direction `W = E0 + o3 E1` of `u0 = N7 x N0`. -/
noncomputable def wvec (x : Fin 7 → ℝ³) : ℝ³ := (x 0 - x 1) + omega3 x • (x 2 - x 1)

theorem inner_wvec (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, wvec x⟫ = (F.f t (x 0) - F.f t (x 1)) + omega3 x * (F.f t (x 2) - F.f t (x 1)) := by
  rw [wvec, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem n7_E0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have he := f_expand'' F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at he
  have e3 := hch.cham.e3
  have hp := hch.cham.pa3
  apply mul_left_cancel₀ hp.ne'
  linear_combination -he + (F.f 7 (x 1)) * e3

/-- **`u0` is a nonzero multiple of `W`.** -/
theorem u0_eq (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    ∃ c : ℝ, c ≠ 0 ∧ cross (F.N 7) (F.N 0) = c • wvec x := by
  have a00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide)]; ring
  have a01 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]; ring
  have a70 : ⟪F.N 7, x 0 - x 1⟫ = -omega3 x * (-F.f 7 (x 1)) := by
    rw [F.inner_sub]; exact n7_E0 F hch
  have a71 : ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have hk : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have a50 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)]; ring
  have a50' : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide)]; have := F.neg 5 0 (by decide); linarith
  have a11 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide)]; have := F.neg 1 2 (by decide); linarith
  have hD0 : cross (x 0 - x 1) (x 2 - x 1) ≠ 0 := by
    intro h0
    have h := cross_triple (F.N 5) (x 0 - x 1) (x 2 - x 1)
    rw [h0, cross_zero_r, a50, zero_smul, zero_sub] at h
    have h2 : ⟪F.N 5, x 0 - x 1⟫ • (x 2 - x 1) = 0 := by
      have := congrArg (fun v => -v) h; simpa using this.symm
    have h3 := (smul_eq_zero.mp h2).resolve_left a50'.ne
    rw [h3, inner_zero_right] at a11; exact lt_irrefl _ a11
  set D := cross (x 0 - x 1) (x 2 - x 1) with hD
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 hD0
  have hcr : cross (F.N 0) D = 0 := by
    rw [hD, cross_triple, a01, a00]; simp
  have hl := cross_triple D (F.N 0) D
  rw [hcr, cross_zero_r] at hl
  have hpar : F.N 0 = (⟪D, F.N 0⟫ / ⟪D, D⟫) • D := by
    have h1 : ⟪D, D⟫ • F.N 0 = ⟪D, F.N 0⟫ • D := by
      have := hl.symm; rw [sub_eq_zero] at this; exact this
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hDD.ne', one_smul]
  have hmu : ⟪D, F.N 0⟫ / ⟪D, D⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hpar
    have := F.inner_sub 0 6 1
    rw [hpar, inner_zero_left, F.zero 0 1 (by decide)] at this
    have h6 := F.neg 0 6 (by decide)
    linarith
  obtain ⟨μ, hpar, hmu⟩ : ∃ μ : ℝ, F.N 0 = μ • D ∧ μ ≠ 0 := ⟨_, hpar, hmu⟩
  refine ⟨μ * (-F.f 7 (x 1)), mul_ne_zero hmu hk.ne', ?_⟩
  rw [hpar, cross_smul_r, hD, cross_triple, a71, a70, wvec]
  module

/-! ### 2. The nine pairings `<N_t, W>` -/

theorem tT1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) : ⟪F.N 1, wvec x⟫ < 0 := by
  rw [inner_wvec, F.zero 1 0 (by decide), F.zero 1 1 (by decide)]
  have h2 := F.neg 1 2 (by decide)
  nlinarith [mul_pos hch.cham.po3 (neg_pos.2 h2)]

theorem tT2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) : 0 < ⟪F.N 2, wvec x⟫ := by
  rw [inner_wvec, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  have h2 := F.neg 2 1 (by decide)
  nlinarith [mul_pos hch.cham.po3 (neg_pos.2 h2)]

theorem tT3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    Yf x 3 0 * ⟪F.N 3, wvec x⟫ = Yf x 3 2 * (-F.f 3 (x 6)) - (Yf x 3 2 - 1) * (-F.f 3 (x 2)) := by
  have he := f_expand'' F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at he
  rw [inner_wvec, F.zero 3 0 (by decide)]
  linear_combination (-1 : ℝ) * he - (F.f 3 (x 2) - F.f 3 (x 1)) * hch.cham.e3

theorem tT4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) : ⟪F.N 4, wvec x⟫ < 0 := by
  rw [inner_wvec, F.zero 4 0 (by decide), f4_21q F]
  have hk : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  nlinarith [mul_pos hk (sub_pos.2 hch.cham.p34)]

theorem tT5 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, wvec x⟫ < 0 := by
  rw [inner_wvec, F.zero 5 1 (by decide), F.zero 5 2 (by decide)]
  have := F.neg 5 0 (by decide)
  linarith

theorem tT6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    Yf x 3 0 * ⟪F.N 6, wvec x⟫ = Yf x 3 2 * (-F.f 6 (x 6)) := by
  have he := f_expand'' F 6 3
  rw [F.zero 6 3 (by decide), F.zero 6 2 (by decide)] at he
  rw [inner_wvec, F.zero 6 2 (by decide)]
  linear_combination (-1 : ℝ) * he + (F.f 6 (x 1)) * hch.cham.e3

theorem tT8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) :
    Yf x 3 0 * ⟪F.N 8, wvec x⟫ = (Yf x 3 2 - 1) * F.f 8 (x 2) := by
  have he := f_expand'' F 8 3
  rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at he
  rw [inner_wvec]
  linear_combination (-1 : ℝ) * he - (F.f 8 (x 2) - F.f 8 (x 1)) * hch.cham.e3

theorem tT6_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) : 0 < ⟪F.N 6, wvec x⟫ := by
  have hr := x6_pos' F 3 (by simp)
  have hk : 0 < -F.f 6 (x 6) := neg_pos.mpr (F.neg 6 6 (by decide))
  have e := tT6 F hch
  have h2 : 0 < Yf x 3 0 * ⟪F.N 6, wvec x⟫ := by rw [e]; positivity
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hch.cham.pa3.le h]

theorem tT3_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (h8 : (Yf x 3 2 - 1) * (-F.f 3 (x 2)) < Yf x 3 2 * (-F.f 3 (x 6))) : 0 < ⟪F.N 3, wvec x⟫ := by
  have e := tT3 F hch
  have h2 : 0 < Yf x 3 0 * ⟪F.N 3, wvec x⟫ := by rw [e]; linarith
  by_contra h; push Not at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hch.cham.pa3.le h]

theorem tT8_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (h7 : 1 < Yf x 3 2) :
    ⟪F.N 8, wvec x⟫ < 0 := by
  have e := tT8 F hch
  have hf := F.neg 8 2 (by decide)
  have h2 : Yf x 3 0 * ⟪F.N 8, wvec x⟫ < 0 := by
    rw [e]; exact mul_neg_of_pos_of_neg (by linarith) hf
  by_contra h; push Not at h
  nlinarith [mul_nonneg hch.cham.pa3.le h]

/-! ### 3. Heights -/

theorem g_facts (x : Fin 7 → ℝ³) :
    ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 ∧ ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 ∧
    ⟪x 2 - x 1, x 0 - x 1⟫ = Gm x 0 1 ∧ ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 ∧
    ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 ∧ ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 ∧
    ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 ∧ ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by
  have g00 : ⟪x 0 - x 1, x 0 - x 1⟫ = Gm x 0 0 := by simp [Gm, frameGram]
  have g01 : ⟪x 0 - x 1, x 2 - x 1⟫ = Gm x 0 1 := by simp [Gm, frameGram]
  have g11 : ⟪x 2 - x 1, x 2 - x 1⟫ = Gm x 1 1 := by simp [Gm, frameGram]
  have g02 : ⟪x 0 - x 1, x 6 - x 1⟫ = Gm x 0 2 := by simp [Gm, frameGram]
  have g12 : ⟪x 2 - x 1, x 6 - x 1⟫ = Gm x 1 2 := by simp [Gm, frameGram]
  exact ⟨g00, g01, by rw [real_inner_comm]; exact g01, g11, g02,
    by rw [real_inner_comm]; exact g02, g12, by rw [real_inner_comm]; exact g12⟩

theorem g12c_x_expand (F : S0xFac 9 s0x_S24 x) (i : Fin 7) :
    x i - x 1 = Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have h1 := congrArg (· - x 1) hi
  simp only [add_sub_cancel_left] at h1
  rw [h1]
  ext k
  simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
  ring

/-- `S = <x3 - x2, W>` (fact 9 is `S < 0` when `c < 0`). -/
noncomputable def Sx (x : Fin 7 → ℝ³) : ℝ :=
  Yf x 3 0 * (Gm x 0 0 + omega3 x * Gm x 0 1) + (Yf x 3 1 - 1) * (Gm x 0 1 + omega3 x * Gm x 1 1) +
    Yf x 3 2 * (Gm x 0 2 + omega3 x * Gm x 1 2)

theorem inner_x3_x2 (F : S0xFac 9 s0x_S24 x) : ⟪x 3, wvec x⟫ - ⟪x 2, wvec x⟫ = Sx x := by
  obtain ⟨g00, g01, g10, g11, g02, g20, g12, g21⟩ := g_facts x
  rw [← inner_sub_left, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, g12c_x_expand F 3, wvec,
    inner_sub_left]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g00, g01, g10, g11, g02, g20, g12, g21, Sx]
  ring

theorem inner_x2_x0 (hB : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1) :
    ⟪x 2, wvec x⟫ - ⟪x 0, wvec x⟫ < 0 := by
  obtain ⟨g00, g01, g10, g11, -, -, -, -⟩ := g_facts x
  rw [← inner_sub_left, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, wvec, inner_sub_left]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g00, g01, g10, g11]
  nlinarith

/-! ### 4. Facts 1-6 (unconditional) and the closer for both orientations -/

theorem u70_facts16_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (hB : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1) {c : ℝ} (hc : c < 0)
    (hu : cross (F.N 7) (F.N 0) = c • wvec x) :
    0 < ⟪F.N 1, cross (F.N 7) (F.N 0)⟫ ∧ 0 < ⟪F.N 5, cross (F.N 7) (F.N 0)⟫ ∧
    ⟪F.N 2, cross (F.N 7) (F.N 0)⟫ < 0 ∧ 0 < ⟪F.N 4, cross (F.N 7) (F.N 0)⟫ ∧
    ⟪F.N 6, cross (F.N 7) (F.N 0)⟫ < 0 ∧
    ⟪x 0, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫ := by
  simp only [hu, real_inner_smul_right]
  have hz := inner_x2_x0 hB
  refine ⟨mul_pos_of_neg_of_neg hc (tT1 F hch), mul_pos_of_neg_of_neg hc (tT5 F),
    mul_neg_of_neg_of_pos hc (tT2 F hch), mul_pos_of_neg_of_neg hc (tT4 F hch),
    mul_neg_of_neg_of_pos hc (tT6_pos F hch), ?_⟩
  nlinarith [mul_pos_of_neg_of_neg hc hz]

theorem u70_facts16_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t)
    (hB : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1) {c : ℝ} (hc : 0 < c)
    (hu : cross (F.N 7) (F.N 0) = c • wvec x) :
    ⟪F.N 1, cross (F.N 7) (F.N 0)⟫ < 0 ∧ ⟪F.N 5, cross (F.N 7) (F.N 0)⟫ < 0 ∧
    0 < ⟪F.N 2, cross (F.N 7) (F.N 0)⟫ ∧ ⟪F.N 4, cross (F.N 7) (F.N 0)⟫ < 0 ∧
    0 < ⟪F.N 6, cross (F.N 7) (F.N 0)⟫ ∧
    ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 0, cross (F.N 7) (F.N 0)⟫ := by
  simp only [hu, real_inner_smul_right]
  have hz := inner_x2_x0 hB
  refine ⟨mul_neg_of_pos_of_neg hc (tT1 F hch), mul_neg_of_pos_of_neg hc (tT5 F),
    mul_pos hc (tT2 F hch), mul_neg_of_pos_of_neg hc (tT4 F hch), mul_pos hc (tT6_pos F hch), ?_⟩
  nlinarith [mul_neg_of_pos_of_neg hc hz]

/-- The nine facts of the reversed view `(u0, -v1, -v2)` (the other orientation of the frame). -/
def P_u70n (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 1, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ 0 < ⟪F.N 2, cross (F.N 7) (F.N 0)⟫
  ∧ 0 < ⟪F.N 3, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪F.N 4, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ ⟪F.N 5, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ 0 < ⟪F.N 6, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪F.N 8, cross (F.N 7) (F.N 0)⟫ < 0
  ∧ ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 0, cross (F.N 7) (F.N 0)⟫
  ∧ ⟪x 3, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫

def u70nL : Fin 3 → Lev := ![Lev.free, Lev.free, Lev.nrm 7 false]

/-- **U70, reversed** (unit `(7,0)`, chirality `(-,-)`: tilts `-v1`, `-N7`; all level-0 signs reversed). -/
theorem u70n_rupert (F : S0xFac 9 s0x_S24 x)
    (h1 : ⟪F.N 1, cross (F.N 7) (F.N 0)⟫ < 0) (h2 : 0 < ⟪F.N 2, cross (F.N 7) (F.N 0)⟫)
    (h3 : 0 < ⟪F.N 3, cross (F.N 7) (F.N 0)⟫) (h4 : ⟪F.N 4, cross (F.N 7) (F.N 0)⟫ < 0)
    (h5 : ⟪F.N 5, cross (F.N 7) (F.N 0)⟫ < 0) (h6 : 0 < ⟪F.N 6, cross (F.N 7) (F.N 0)⟫)
    (h8 : ⟪F.N 8, cross (F.N 7) (F.N 0)⟫ < 0)
    (r02 : ⟪x 2, cross (F.N 7) (F.N 0)⟫ < ⟪x 0, cross (F.N 7) (F.N 0)⟫)
    (r23 : ⟪x 3, cross (F.N 7) (F.N 0)⟫ < ⟪x 2, cross (F.N 7) (F.N 0)⟫) :
    IsRupert (Finset.univ.image x) := by
  have g70 := unit_n_a_zero F 7 0
  have g00 := unit_n_b_zero F 7 0
  have g71 : ⟪F.N 7, -unitV1 F 7 0⟫ = 0 := by rw [inner_neg_right, unit_na_v1, neg_zero]
  have g01 : ⟪F.N 0, -unitV1 F 7 0⟫ < 0 := by
    have := unit_nb_v1 F 7 0 1 h1.ne
    rw [inner_neg_right]; linarith
  refine Minimality.T24.RCell.lexAny_isRupert F ?_
  exact lexAny_of_cells F u70nL (unitFrN F 7 0)
    [[[(7, 0, .zero)]], [[(7, 1, .zero)]], [[(0, 0, .zero)]], [[(0, 1, .neg)]], [[(1, 0, .neg)]],
      [[(2, 0, .pos)]], [[(3, 0, .pos)]], [[(4, 0, .neg)]], [[(5, 0, .neg)]], [[(6, 0, .pos)]],
      [[(8, 0, .neg)]]]
    ⟨g70, g71, g00, g01, h1, h2, h3, h4, h5, h6, h8⟩
    [[(0, 2, 0, .pos)], [(2, 3, 0, .pos)]] ⟨r02, r23⟩ [] trivial [] trivial (by decide)

theorem u70n_rupert_of {F : S0xFac 9 s0x_S24 x} (h : P_u70n x F) : IsRupert (Finset.univ.image x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h8, r02, r23⟩ := h
  exact u70n_rupert F h1 h2 h3 h4 h5 h6 h8 r02 r23

/-! ### 5. The three conditions and the reduction -/

/-- Facts 7, 8, 9 (for `c < 0`): `r > 1`; `N3 . W > 0`; `<x3 - x2, W> < 0`. -/
def CellCConds (y : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 y) : Prop :=
  1 < Yf y 3 2 ∧ (Yf y 3 2 - 1) * (-F.f 3 (y 2)) < Yf y 3 2 * (-F.f 3 (y 6)) ∧ Sx y < 0

theorem rupert_of_conds (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hch : Chamber24 x s t) (hO : OB1 x)
    (hC : CbarIn x) (hL2 : BoxL2 x F) (hc : CellCConds x F) : IsRupert (Finset.univ.image x) := by
  obtain ⟨h7, h8, h9⟩ := hc
  have hB := (boxL2_iff_omega3 F hO hC).1 hL2
  obtain ⟨c, hc0, hu⟩ := u0_eq F hch
  have hS := inner_x3_x2 F
  rcases lt_or_gt_of_ne hc0 with hc | hc
  · obtain ⟨f1, f5, f2, f4, f6, r02⟩ := u70_facts16_neg F hch hB hc hu
    refine u70_rupert_of (F := F) ⟨f1, f2, ?_, f4, f5, f6, ?_, r02, ?_⟩
    · rw [hu, real_inner_smul_right]; exact mul_neg_of_neg_of_pos hc (tT3_pos F hch h8)
    · rw [hu, real_inner_smul_right]; exact mul_pos_of_neg_of_neg hc (tT8_neg F hch h7)
    · rw [hu, real_inner_smul_right, real_inner_smul_right]; nlinarith [mul_pos_of_neg_of_neg hc (h9.trans_eq' hS.symm)]
  · obtain ⟨f1, f5, f2, f4, f6, r02⟩ := u70_facts16_pos F hch hB hc hu
    refine u70n_rupert_of (F := F) ⟨f1, f2, ?_, f4, f5, f6, ?_, r02, ?_⟩
    · rw [hu, real_inner_smul_right]; exact mul_pos hc (tT3_pos F hch h8)
    · rw [hu, real_inner_smul_right]; exact mul_neg_of_pos_of_neg hc (tT8_neg F hch h7)
    · rw [hu, real_inner_smul_right, real_inner_smul_right]; nlinarith [mul_neg_of_pos_of_neg hc (h9.trans_eq' hS.symm)]

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
/-- **`G12CellCRem`**: cell C with the three conditions failing at the mirror (sampled: empty, 961 of 961 points satisfy them). -/
def G12CellCRem : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s τ : ℝ), G12Ctx x F s τ →
    ¬ LetterOK x F → ¬ LetterOK (x ∘ pi24) (sym24 F) → omega3 x ≤ 1 → H3_num (x ∘ pi24) ≤ 0 →
    ¬ CellCConds (x ∘ pi24) (sym24 F) → IsRupert (univ.image x)

open Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.G13Corner7Proof Minimality.ChainTails3 Minimality.T24.Sym in
theorem cellC_of_rem (h : G12CellCRem) : G12RemCellC := by
  intro x F s τ hG h1 h2 ho hH
  by_cases hc : CellCConds (x ∘ pi24) (sym24 F)
  · by_contra hR
    have hCR' := coreRest_mirror hG.1 hR
    exact hR (isRupert_of_comp_pi24 (rupert_of_conds (sym24 F) (chamber24_of_hole hCR') hCR'.1
      hCR'.2.1.1.1 hG.2.2.2 hc))
  · exact h x F s τ hG h1 h2 ho hH hc

end Minimality.G12CellC
