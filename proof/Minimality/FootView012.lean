module

public import Minimality.GenQuad
public import Minimality.TailR0Cells
public import Minimality.HeadMirrorMid
public import Minimality.Type24Kenobi
public import Minimality.TailK2Close
public import Minimality.L8T3
public import Minimality.HeadCE1Proof

namespace Minimality.FootView012

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Stmt
open Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Sym
open Minimality.HeadSelf2 Minimality.TailK2Close Minimality.MidAssembly
open Minimality.HeadCE1 Minimality.HeadCE1Proof Minimality.GenQuad
open Minimality.RimCell Minimality.CoverOB1 Minimality.TailR0Cells Minimality.Frame

/-! ### 1. A307 normalized `V012`, `λ_012`, `μ_012`, and heights `h012` -/

/-- `A = g11 - g01` in `frameGram`. -/
public noncomputable def A012 (x : Fin 7 → ℝ³) : ℝ := Gm x 1 1 - Gm x 0 1

/-- `B = g00 - g01` in `frameGram`. -/
public noncomputable def B012 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 - Gm x 0 1

/-- `M22 = g00 * g11 - g01^2`. -/
public noncomputable def M22_012 (x : Fin 7 → ℝ³) : ℝ := Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2

/-- `λ_r = B / A`. -/
public noncomputable def lam012 (x : Fin 7 → ℝ³) : ℝ := B012 x / A012 x

/-- `μ = (A * (-g02) + B * (-g12)) / M22`. -/
public noncomputable def mu012 (x : Fin 7 → ℝ³) : ℝ :=
  (A012 x * (-Gm x 0 2) + B012 x * (-Gm x 1 2)) / M22_012 x

/-- Unfolding `M22_012` (for other modules: the def is not exposed). -/
public theorem M22_012_eq (x : Fin 7 → ℝ³) : M22_012 x = Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := by
  unfold M22_012; rfl

/-- Unfolding `mu012` (for other modules: the def is not exposed). -/
public theorem mu012_eq (x : Fin 7 → ℝ³) : mu012 x =
    ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  unfold mu012 A012 B012 M22_012; rfl

/-- `V012 = A • (x 0 - x 1) + B • (x 2 - x 1)` in `ℝ³`. -/
public noncomputable def V012 (x : Fin 7 → ℝ³) : ℝ³ :=
  A012 x • (x 0 - x 1) + B012 x • (x 2 - x 1)

/-- Normalized height `h_i = ⟪x i - x 1, V012 x⟫ / M22_012 x`. -/
public noncomputable def h012 (x : Fin 7 → ℝ³) (i : Fin 7) : ℝ :=
  ⟪x i - x 1, V012 x⟫ / M22_012 x

public theorem h012_1 (x : Fin 7 → ℝ³) : h012 x 1 = 0 := by
  simp [h012]

/-- Exact height formula `h_i = (Y_i 0 + Y_i 1) - Y_i 2 * μ` when `M22 ≠ 0` and `frameE` is invertible. -/
public theorem h012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hM : M22_012 x ≠ 0) (i : Fin 7) :
    h012 x i = (Yf x i 0 + Yf x i 1) - Yf x i 2 * mu012 x := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hi : x i - x 1 = emb (frameE x 1 0 2 6) (Yf x i) := by
    rw [sub_eq_iff_eq_add']
    exact Minimality.Frame.frame_eq x 1 0 2 6 hE i
  have hV : V012 x = emb (frameE x 1 0 2 6) ![A012 x, B012 x, 0] := by
    rw [V012, emb_frameE_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hG : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
    ext a b
    simp [Gm, Minimality.CoverOB1.frameGram, Matrix.mul_apply, Fin.sum_univ_three,
      frameE, PiLp.inner_apply]
    ring
  rw [h012, hi, hV, inner_emb, hG]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hs01 : Gm x 1 0 = Gm x 0 1 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  have hs02 : Gm x 2 0 = Gm x 0 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  have hs12 : Gm x 2 1 = Gm x 1 2 := by
    simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm
  rw [hs01, hs02, hs12]
  unfold mu012 A012 B012 M22_012 at *
  field_simp [hM]
  ring

/-- Fixed facings of `V012 x`: `012` is edge-on, `016` and `126` are DOWN, `025` is UP
when `0 < A012 x` and `0 < B012 x`. -/
public theorem v012_fixed_facings {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA : 0 < A012 x) (hB : 0 < B012 x) :
    ⟪F.N 0, V012 x⟫ = 0 ∧ ⟪F.N 1, V012 x⟫ < 0 ∧ 0 < ⟪F.N 2, V012 x⟫ ∧ ⟪F.N 5, V012 x⟫ < 0 := by
  have f00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_self]
  have f02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
  have f10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_self]
  have f12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have f20 : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub, neg_pos]; exact F.neg 2 1 (by decide)
  have f22 : 0 < ⟪F.N 2, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.zero 2 2 (by decide), zero_sub, neg_pos]; exact F.neg 2 1 (by decide)
  have f50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have f52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
    rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [V012, inner_add_right, real_inner_smul_right, f00, f02]
  · simp [V012, inner_add_right, real_inner_smul_right, f10]; exact mul_neg_of_pos_of_neg hB f12
  · simp only [V012, inner_add_right, real_inner_smul_right]
    exact add_pos (mul_pos hA f20) (mul_pos hB f22)
  · simp [V012, inner_add_right, real_inner_smul_right, f52]; exact mul_neg_of_pos_of_neg hA f50

/-! ### 2. All 15 cycles through `0-2` avoiding `1` and their `S0xCycUD` certificates -/

public def c025    : ZMod 3 → Fin 7 := ![0, 2, 5]
public def c026    : ZMod 3 → Fin 7 := ![0, 2, 6]
public def c0234   : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
public def c0235   : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
public def c0236   : ZMod 4 → Fin 7 := ![0, 2, 3, 6]
public def c0264   : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
public def c02346  : ZMod 5 → Fin 7 := ![0, 2, 3, 4, 6]
public def c02364  : ZMod 5 → Fin 7 := ![0, 2, 3, 6, 4]
public def c02534  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 4]
public def c02536  : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]
public def c02634  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 4]
public def c02635  : ZMod 5 → Fin 7 := ![0, 2, 6, 3, 5]
public def c025346 : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 4, 6]
public def c025364 : ZMod 6 → Fin 7 := ![0, 2, 5, 3, 6, 4]
public def c026435 : ZMod 6 → Fin 7 := ![0, 2, 6, 4, 3, 5]

public theorem inj_c0234   : Function.Injective c0234   := by decide
public theorem inj_c0235   : Function.Injective c0235   := by decide
public theorem inj_c0236   : Function.Injective c0236   := by decide
public theorem inj_c0264   : Function.Injective c0264   := by decide
public theorem inj_c02346  : Function.Injective c02346  := by decide
public theorem inj_c02364  : Function.Injective c02364  := by decide
public theorem inj_c02534  : Function.Injective c02534  := by decide
public theorem inj_c02536  : Function.Injective c02536  := by decide
public theorem inj_c02634  : Function.Injective c02634  := by decide
public theorem inj_c02635  : Function.Injective c02635  := by decide
public theorem inj_c025346 : Function.Injective c025346 := by decide
public theorem inj_c025364 : Function.Injective c025364 := by decide
public theorem inj_c026435 : Function.Injective c026435 := by decide

-- Key S0xCycUD rim certificates for the 9 length-5/6 patterns (masks 1, 3, 7, 12, 13, 17, 19, 21, 28)
public theorem cyc_m1  : S0xCycUD s0x_S24 c02534  {2, 3}       {0, 1, 4, 5, 6, 7, 8} := by decide
public theorem cyc_m3  : S0xCycUD s0x_S24 c025346 {2, 3, 4}    {0, 1, 5, 6, 7, 8}    := by decide
public theorem cyc_m7  : S0xCycUD s0x_S24 c02346  {2, 3, 4, 6} {0, 1, 5, 7, 8}       := by decide
public theorem cyc_m12 : S0xCycUD s0x_S24 c02635  {2, 6, 7}    {0, 1, 3, 4, 5, 8}    := by decide
public theorem cyc_m13 : S0xCycUD s0x_S24 c02634  {2, 3, 6, 7} {0, 1, 4, 5, 8}       := by decide
public theorem cyc_m17 : S0xCycUD s0x_S24 c025364 {2, 3, 8}    {0, 1, 4, 5, 6, 7}    := by decide
public theorem cyc_m19 : S0xCycUD s0x_S24 c02536  {2, 3, 4, 8} {0, 1, 5, 6, 7}       := by decide
public theorem cyc_m21 : S0xCycUD s0x_S24 c02364  {2, 3, 6, 8} {0, 1, 4, 5, 7}       := by decide
public theorem cyc_m28 : S0xCycUD s0x_S24 c026435 {2, 6, 7, 8} {0, 1, 3, 4, 5}       := by decide

-- Sample length-4 S0xCycUD certificates (masks 5, 4, 23, 25)
public theorem cyc_m5  : S0xCycUD s0x_S24 c0234 {2, 3, 6}    {0, 1, 4, 5, 7, 8} := by decide
public theorem cyc_m4  : S0xCycUD s0x_S24 c0235 {2, 6}       {0, 1, 3, 4, 5, 7, 8} := by decide
public theorem cyc_m23 : S0xCycUD s0x_S24 c0236 {2, 3, 4, 6, 8} {0, 1, 5, 7}    := by decide
public theorem cyc_m25 : S0xCycUD s0x_S24 c0264 {2, 3, 7, 8} {0, 1, 4, 5, 6}    := by decide

/-! ### 3. Explicit non-unimodal failure predicate `LC012Fail` and narrowing `HeadCE1Exc2` -/

/-- Explicit height-inequality failure predicate for the 8 non-trivial `V012` rim patterns
(all length 3/4 rims and `0-2-5-3-4` are unconditionally unimodal). -/
public def LC012Fail (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h012 x
  let V := V012 x
  -- (m7) 0-2-3-4-6: (2, 3, 4, 6)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2))) ∨
  -- (m12) 0-2-6-3-5: (2, 6, 3, 5)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 5 ∧ h 2 < h 5) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 5 < h 3 ∧ h 5 < h 2))) ∨
  -- (m13) 0-2-6-3-4: (2, 6, 3, 4)
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
    ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2))) ∨
  -- (m19) 0-2-5-3-6: (2, 5, 3, 6)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2))) ∨
  -- (m21) 0-2-3-6-4: (2, 3, 6, 4)
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2))) ∨
  -- (m17) 0-2-5-3-6-4: (2, 5, 3, 6, 4)
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    (((h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 5 < h 4) ∨ (h 3 < h 5 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 5)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2)))) ∨
  -- (m3) 0-2-5-3-4-6: (2, 5, 3, 4, 6)
  (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
    (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5)))) ∨
  -- (m28) 0-2-6-4-3-5: reverse of (2, 5, 3, 4, 6)
  (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
    (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
     ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5))))

/-- The two remaining `c, e ≥ 1` exception disjuncts (`0-2-3-6-4` and `0-2-5-3-6-4`) with
explicit pattern and height inequalities. -/
public def HeadCE1Exc2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  let h := h012 x
  let V := V012 x
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2))) ∨
  (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
    (((h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 5 < h 4) ∨ (h 3 < h 5 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 5)) ∨
     ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
     ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2))))

/-- On `c, e ≥ 1` heads satisfying A307's Lemma 1 + Lemma 2 conditions, `LC012Fail` narrows
to `HeadCE1Exc2` (dropping all 6 other patterns via `HeadCE1Proof`). -/
public theorem headCE1_exc2_of_fail {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (ht : 0 < t) (hst : 1 < s + t)
    (hL : h012 x 3 - h012 x 2 = s * (h012 x 4 - h012 x 2) + t * (h012 x 5 - h012 x 2))
    (h62 : h012 x 6 < h012 x 2) (h63 : h012 x 6 < h012 x 3) (h65 : h012 x 6 < h012 x 5)
    (hH2_35 : h012 x 5 ≤ h012 x 2 → h012 x 3 < h012 x 5)
    (hH2_45 : h012 x 5 ≤ h012 x 2 → h012 x 4 < h012 x 5)
    (hH2_43 : h012 x 5 ≤ h012 x 2 → h012 x 4 < h012 x 3)
    (hL1 : 0 < ⟪F.N 7, V012 x⟫ → 0 ≤ ⟪F.N 8, V012 x⟫)
    (hFail : LC012Fail x F) : HeadCE1Exc2 x F := by
  rcases hFail with hm7 | hm12 | hm13 | hm19 | hm21 | hm17 | hm3 | hm28
  · exfalso; exact thm1_quad4 h62 hs hs1 ht hL hH2_43 hm7.2.2.2.2.2
  · exfalso; exact absurd (hL1 hm12.2.2.2.1) (not_le_of_gt hm12.2.2.2.2.1)
  · exfalso; exact absurd (hL1 hm13.2.2.2.1) (not_le_of_gt hm13.2.2.2.2.1)
  · exfalso; exact thm1_quad2 h63 hH2_35 hm19.2.2.2.2.2
  · exact Or.inl hm21
  · exact Or.inr hm17
  · exfalso
    rcases hm3.2.2.2.2.2 with q1 | q2 | q3 | q4 | q5
    · exact thm1_quad1 hs ht hst hL q1
    · exact thm1_quad2 h63 hH2_35 q2
    · exact thm1_quad3 h62 hH2_45 q3
    · exact thm1_quad4 h62 hs hs1 ht hL hH2_43 q4
    · exact thm1_quad5 h65 hs hs1 ht hst hL hH2_43 q5
  · exfalso
    rcases hm28.2.2.2.2.2 with q1 | q2 | q3 | q4 | q5
    · exact thm1_quad1 hs ht hst hL q1
    · exact thm1_quad2 h63 hH2_35 q2
    · exact thm1_quad3 h62 hH2_45 q3
    · exact thm1_quad4 h62 hs hs1 ht hL hH2_43 q4
    · exact thm1_quad5 h65 hs hs1 ht hst hL hH2_43 q5

/-- Narrowing `HeadCE1LCTri` to `HeadCE1Exc2` (given `lc012_or_fail` and `pi24` mirror). -/
public def HeadCE1Exc2Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
    1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → HeadCE1Exc2 x F → HeadCE1Exc2 (x ∘ pi24) (sym24 F) → LCTriAny F

public theorem headCE1LCTri_of_Exc2
    (h012 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LC012_02 F ∨ HeadCE1Exc2 x F)
    (h016 : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LCRows F 1 0 6 1 ∨ HeadCE1Exc2 (x ∘ pi24) (sym24 F))
    (hE : HeadCE1Exc2Open) :
    ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
      CoreRestDomain x F s t → b3 x ≤ 1 → b3 (x ∘ pi24) ≤ 1 → t ≤ s →
      1 ≤ Yf x 4 2 → 1 ≤ Yf x 5 1 → LCTriAny F := by
  intro x F s t hCR hb hb24 hts hc he
  rcases h012 x F s t hCR hb hb24 hts hc he with hL0 | hE0
  · exact lcTriAny_of_012_02 F hL0
  · rcases h016 x F s t hCR hb hb24 hts hc he with hL1 | hE1
    · exact lcTriAny_of_016_06 F hL1
    · exact hE x F s t hCR hb hb24 hts hc he hE0 hE1


/-- Unfolding `LC012Fail` (the def is not exposed). -/
public theorem lc012Fail_iff (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) :
    LC012Fail x F ↔
      let h := h012 x
      let V := V012 x
      (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
        ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2))) ∨
      (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
        ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 5 ∧ h 2 < h 5) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 5 < h 3 ∧ h 5 < h 2))) ∨
      (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ ⟪F.N 8, V⟫ < 0 ∧
        ((h 2 < h 6 ∧ h 3 < h 6 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 6 < h 2 ∧ h 6 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2))) ∨
      (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
        ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2))) ∨
      (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
        ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2))) ∨
      (0 < ⟪F.N 3, V⟫ ∧ ⟪F.N 4, V⟫ < 0 ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ 0 < ⟪F.N 8, V⟫ ∧
        (((h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 5 < h 4) ∨ (h 3 < h 5 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 5)) ∨
         ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
         ((h 2 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 4 ∧ h 2 < h 4) ∨ (h 3 < h 2 ∧ h 3 < h 6 ∧ h 4 < h 6 ∧ h 4 < h 2)))) ∨
      (0 < ⟪F.N 3, V⟫ ∧ 0 < ⟪F.N 4, V⟫ ∧ ⟪F.N 6, V⟫ < 0 ∧ ⟪F.N 7, V⟫ < 0 ∧ ⟪F.N 8, V⟫ < 0 ∧
        (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
         ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
         ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
         ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
         ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5)))) ∨
      (⟪F.N 3, V⟫ < 0 ∧ ⟪F.N 4, V⟫ < 0 ∧ 0 < ⟪F.N 6, V⟫ ∧ 0 < ⟪F.N 7, V⟫ ∧ 0 < ⟪F.N 8, V⟫ ∧
        (((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 4 ∧ h 2 < h 4) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 2)) ∨
         ((h 2 < h 5 ∧ h 3 < h 5 ∧ h 3 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 3 ∧ h 6 < h 3 ∧ h 6 < h 2)) ∨
         ((h 2 < h 5 ∧ h 4 < h 5 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 5 < h 2 ∧ h 5 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
         ((h 2 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 2 < h 6) ∨ (h 3 < h 2 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 2)) ∨
         ((h 5 < h 3 ∧ h 4 < h 3 ∧ h 4 < h 6 ∧ h 5 < h 6) ∨ (h 3 < h 5 ∧ h 3 < h 4 ∧ h 6 < h 4 ∧ h 6 < h 5)))) := by
  unfold LC012Fail; exact Iff.rfl

/-- Unfolding `V012`. -/
public theorem V012_eq (x : Fin 7 → ℝ³) :
    V012 x = (Gm x 1 1 - Gm x 0 1) • (x 0 - x 1) + (Gm x 0 0 - Gm x 0 1) • (x 2 - x 1) := by
  unfold V012 A012 B012; rfl

/-- Unfolding `h012`. -/
public theorem h012_eq_def (x : Fin 7 → ℝ³) (i : Fin 7) : h012 x i = ⟪x i - x 1, V012 x⟫ / M22_012 x := by
  unfold h012; rfl

end Minimality.FootView012
