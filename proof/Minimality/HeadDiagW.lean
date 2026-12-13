/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.HeadSelf2
public import Minimality.TailR0Cells
public import Minimality.GenQuad

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.HeadDiagW

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.H21 Minimality.T24.SAT Minimality.Frame
  Minimality.CoverOB1 Minimality.T24.Corner Minimality.T24.ChamberAssembly
  Minimality.TailR0Cells Minimality.HeadSelf2 Minimality.T24.ResidueRows
  Minimality.TailK2Wire Minimality.TailSplit Minimality.TailWire
  Minimality.H24K.SAT Minimality.TailR0Wedge Minimality.TailK2Close
  Minimality.RimCell Minimality.T24.TailCerts

/-! ### 1. A306 Lemma 1: Exact shape bounds on `c ≥ 1, e ≥ 1` -/

/-- **A306 Lemma 1:** On `Head` (`q ≤ 1, r ≤ 1, s + t > 1`) with `c ≥ 1, e ≥ 1`:
`s < 1`, `t < 1`, `b < 1`, `f < 1`, `Dcls ≥ 0`, and `n62 ≥ 0`. -/
theorem head_ce_bounds {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (hc : 1 ≤ Yf x 4 2) (he : 1 ≤ Yf x 5 1) :
    s < 1 ∧ t < 1 ∧ Yf x 4 1 < 1 ∧ Yf x 5 2 < 1 ∧
    0 ≤ Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1) ∧
    0 ≤ Yf x 3 0 * (Yf x 5 1 - 1) + (1 - Yf x 3 1) * Yf x 5 0 := by
  have hb_pos : 0 < Yf x 4 1 := H.p41
  have hf_pos : 0 < Yf x 5 2 := H.p52
  have ha_pos : 0 < Yf x 4 0 := H.p40
  have hd_pos : 0 < Yf x 5 0 := H.p50
  have hp_pos : 0 < Yf x 3 0 := H.p30
  have hq_eq : Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
    have h := congr_fun H.hx3 1
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h
    linarith
  have hr_eq : Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
    have h := congr_fun H.hx3 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0,
      Matrix.cons_val] at h
    linarith
  have hs1 : s < 1 := by
    have h1 : s * 1 ≤ s * Yf x 4 2 := mul_le_mul_of_nonneg_left hc hs.le
    have h2 : 0 < t * Yf x 5 2 := mul_pos ht hf_pos
    linarith
  have ht1 : t < 1 := by
    have h1 : t * 1 ≤ t * Yf x 5 1 := mul_le_mul_of_nonneg_left he ht.le
    have h2 : 0 < s * Yf x 4 1 := mul_pos hs hb_pos
    linarith
  have hb1 : Yf x 4 1 < 1 := by
    have h1 : t * 1 ≤ t * Yf x 5 1 := mul_le_mul_of_nonneg_left he ht.le
    have hsb : s * Yf x 4 1 < s := by linarith
    by_contra hcon; push Not at hcon
    linarith [mul_le_mul_of_nonneg_left hcon hs.le]
  have hf1 : Yf x 5 2 < 1 := by
    have h1 : s * 1 ≤ s * Yf x 4 2 := mul_le_mul_of_nonneg_left hc hs.le
    have htf : t * Yf x 5 2 < t := by linarith
    by_contra hcon; push Not at hcon
    linarith [mul_le_mul_of_nonneg_left hcon ht.le]
  have hDcls : 0 ≤ Yf x 4 0 * (1 - Yf x 3 2) + Yf x 3 0 * (Yf x 4 2 - 1) :=
    add_nonneg (mul_nonneg ha_pos.le (sub_nonneg.2 hr)) (mul_nonneg hp_pos.le (sub_nonneg.2 hc))
  have hn62 : 0 ≤ Yf x 3 0 * (Yf x 5 1 - 1) + (1 - Yf x 3 1) * Yf x 5 0 :=
    add_nonneg (mul_nonneg hp_pos.le (sub_nonneg.2 he)) (mul_nonneg (sub_nonneg.2 hq) hd_pos.le)
  exact ⟨hs1, ht1, hb1, hf1, hDcls, hn62⟩

/-! ### 2. Diagonal frame covector helpers -/

/-- On a diagonal `Gm x`, `v a = w a / Gm x a a` satisfies `(Gm x) *ᵥ v = w`. -/
theorem mulVec_diag_inv {x : Fin 7 → ℝ³} (hdiag : DiagGram x)
    (hG0 : Gm x 0 0 ≠ 0) (hG1 : Gm x 1 1 ≠ 0) (hG2 : Gm x 2 2 ≠ 0) (w : Fin 3 → ℝ) :
    (Gm x) *ᵥ (fun a : Fin 3 => w a / Gm x a a) = w := by
  ext a
  fin_cases a <;>
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Gm, Matrix.of_apply, Fin.isValue]
  · dsimp; rw [hdiag 0 1 (by decide), hdiag 0 2 (by decide), zero_mul, zero_mul, add_zero, add_zero]
    exact mul_div_cancel₀ _ hG0
  · dsimp; rw [hdiag 1 0 (by decide), hdiag 1 2 (by decide), zero_mul, zero_mul, zero_add, add_zero]
    exact mul_div_cancel₀ _ hG1
  · dsimp; rw [hdiag 2 0 (by decide), hdiag 2 1 (by decide), zero_mul, zero_mul, zero_add, zero_add]
    exact mul_div_cancel₀ _ hG2

/-- On a diagonal `Gm x`, `⟪x i - x 1, emb (frameE x 1 0 2 6) (w / diag G)⟫ = w ⬝ᵥ Yf x i`. -/
theorem diag_covector_eval {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : Gm x 0 0 ≠ 0) (hG1 : Gm x 1 1 ≠ 0) (hG2 : Gm x 2 2 ≠ 0)
    (w : Fin 3 → ℝ) (i : Fin 7) :
    ⟪x i - x 1, emb (frameE x 1 0 2 6) (fun a : Fin 3 => w a / Gm x a a)⟫ = w ⬝ᵥ Yf x i := by
  rw [inner_emb_frameE H hE _ i, mulVec_diag_inv hdiag hG0 hG1 hG2 w]

/-- On `DiagGram x`, `⟪x i, emb ... (w / diag G)⟫ - ⟪x j, emb ... (w / diag G)⟫ = w ⬝ᵥ (Yf x i - Yf x j)`. -/
theorem diag_covector_sub {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : Gm x 0 0 ≠ 0) (hG1 : Gm x 1 1 ≠ 0) (hG2 : Gm x 2 2 ≠ 0)
    (w : Fin 3 → ℝ) (i j : Fin 7) :
    ⟪x i, emb (frameE x 1 0 2 6) (fun a : Fin 3 => w a / Gm x a a)⟫ -
      ⟪x j, emb (frameE x 1 0 2 6) (fun a : Fin 3 => w a / Gm x a a)⟫ =
      w ⬝ᵥ (Yf x i - Yf x j) := by
  have h1 := diag_covector_eval H hE hdiag hG0 hG1 hG2 w i
  have h2 := diag_covector_eval H hE hdiag hG0 hG1 hG2 w j
  rw [inner_sub_left] at h1 h2
  rw [dotProduct_sub]
  linarith

/-! ### 3. A303 Theorem 1: `R(c04625)` and Stieltjes 126-down diagonal closer -/

/-- **A303 `R(c04625)`:** exact RobUni condition on rim `0-4-6-2-5` for `w = (0, 1, θ)`
with depths `(0, b + c*θ, θ, 1, e + f*θ)`. -/
def R_c04625 (x : Fin 7 → ℝ³) (θ : ℝ) : Prop :=
  let b := Yf x 4 1; let c := Yf x 4 2
  let e := Yf x 5 1; let f := Yf x 5 2
  (θ < b + c * θ ∨ e + f * θ < 1 ∨ θ < 1 ∨ e + f * θ < b + c * θ) ∧
  (b + c * θ < θ ∨ 1 < θ ∨ b + c * θ < e + f * θ ∨ 1 < e + f * θ) ∧
  (b + c * θ < θ ∨ 1 < θ) ∧
  (1 < θ ∨ b + c * θ < θ) ∧
  (e + f * θ < θ ∨ b + c * θ < θ) ∧
  (e + f * θ < 1 ∨ b + c * θ < 1) ∧
  (e + f * θ < 1 ∨ θ < 1)

/-- **A303 Theorem 1 (closed form):** Whenever `b + c < 1` or (`1 < b + c` and `e + f < 1`),
there exists `0 < θ` in `R_c04625 x θ`. -/
theorem R_c04625_closed_form {x : Fin 7 → ℝ³}
    (hb : 0 < Yf x 4 1) (hc : 0 < Yf x 4 2) (he : 0 < Yf x 5 1) (hf : 0 < Yf x 5 2)
    (hce : Yf x 4 1 + Yf x 4 2 < 1 ∨ (1 < Yf x 4 1 + Yf x 4 2 ∧ Yf x 5 1 + Yf x 5 2 < 1)) :
    ∃ θ : ℝ, 0 < θ ∧ R_c04625 x θ := by
  set b := Yf x 4 1; set c := Yf x 4 2; set e := Yf x 5 1; set f := Yf x 5 2
  have hb0 : 0 < b := hb
  have he0 : 0 < e := he
  rcases hce with hbc | ⟨hbc, hef⟩
  · have hbc' : b + c < 1 := hbc
    by_cases hef : e + f ≤ 1
    · set θ := 1 - (1 - (b + c)) / 2
      have hθ0 : 0 < θ := by dsimp only [θ]; linarith
      have hθ1 : θ < 1 := by dsimp only [θ]; linarith
      have hz46 : b + c * θ < θ := by
        have : c * θ ≤ c * 1 := mul_le_mul_of_nonneg_left hθ1.le hc.le
        dsimp only [θ] at this ⊢; linarith
      have hz52 : e + f * θ < 1 := by
        have : f * θ < f * 1 := mul_lt_mul_of_pos_left hθ1 hf
        linarith
      exact ⟨θ, hθ0, Or.inr (Or.inl hz52), Or.inl hz46, Or.inl hz46, Or.inr hz46,
        Or.inr hz46, Or.inl hz52, Or.inl hz52⟩
    · push Not at hef
      set δ := min ((1 - (b + c)) / 2) ((e + f - 1) / (2 * f))
      have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
      have hδ1 : δ ≤ (1 - (b + c)) / 2 := min_le_left _ _
      have hδ2 : δ ≤ (e + f - 1) / (2 * f) := min_le_right _ _
      set θ := 1 - δ
      have hθ0 : 0 < θ := by dsimp only [θ]; linarith
      have hθ1 : θ < 1 := by dsimp only [θ]; linarith
      have hz46 : b + c * θ < θ := by
        have : c * θ ≤ c * 1 := mul_le_mul_of_nonneg_left hθ1.le hc.le
        dsimp only [θ] at this ⊢; linarith
      have hz42 : b + c * θ < 1 := lt_trans hz46 hθ1
      exact ⟨θ, hθ0, Or.inr (Or.inr (Or.inl hθ1)), Or.inl hz46, Or.inl hz46, Or.inr hz46,
        Or.inr hz46, Or.inr hz42, Or.inr hθ1⟩
  · have hbc' : 1 < b + c := hbc
    have hef' : e + f < 1 := hef
    set δ := min ((b + c - 1) / 2) ((1 - (e + f)) / (2 * f))
    have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hδ1 : δ ≤ (b + c - 1) / 2 := min_le_left _ _
    have hδ2 : δ ≤ (1 - (e + f)) / (2 * f) := min_le_right _ _
    set θ := 1 + δ
    have hθ0 : 0 < θ := by linarith
    have hθ1 : 1 < θ := by linarith
    have hz64 : θ < b + c * θ := by
      have : c * 1 ≤ c * θ := mul_le_mul_of_nonneg_left hθ1.le hc.le
      linarith
    have hfδ : f * δ ≤ (1 - (e + f)) / 2 := by
      calc f * δ ≤ f * ((1 - (e + f)) / (2 * f)) := mul_le_mul_of_nonneg_left hδ2 hf.le
        _ = (1 - (e + f)) / 2 := by field_simp [hf.ne']
    have hz52 : e + f * θ < 1 := by
      have : e + f * θ = e + f + f * δ := by ring
      linarith
    have hz56 : e + f * θ < θ := lt_trans hz52 hθ1
    have hz54 : e + f * θ < b + c * θ := lt_trans hz56 hz64
    exact ⟨θ, hθ0, Or.inl hz64, Or.inr (Or.inl hθ1), Or.inr hθ1, Or.inl hθ1,
      Or.inl hz56, Or.inl hz52, Or.inl hz52⟩

/-! ### 4. Stieltjes 126-down and `c04625` diagonal closer -/

def c04625 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem c04625_inj : Function.Injective c04625 := by decide
theorem cyc04625 : S0xCycUD s0x_S24 c04625 {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide

/-- On `DiagGram x` with `OB1 x`, `v = emb E (w / diag G)` for `w = (0, 1, θ)` (`0 < θ`)
has `012, 016` strictly DOWN, `236` strictly UP, `126` edge-on, and `d = x 0 - x 1` tilts `126` DOWN. -/
theorem c04625_126_down_of_diag {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : 0 < Gm x 0 0) (hG1 : 0 < Gm x 1 1) (hG2 : 0 < Gm x 2 2)
    {θ : ℝ} (hθ : 0 < θ) :
    let v := emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)
    ⟪F.N 0, v⟫ < 0 ∧ ⟪F.N 1, v⟫ < 0 ∧ 0 < ⟪F.N 7, v⟫ ∧
    ⟪F.N 5, v⟫ = 0 ∧ ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  intro v
  have hv_eval : ∀ i : Fin 7, ⟪x i - x 1, v⟫ = ![0, 1, θ] ⬝ᵥ Yf x i :=
    fun i => diag_covector_eval H hE hdiag hG0.ne' hG1.ne' hG2.ne' ![0, 1, θ] i
  have hv01 : ⟪x 0 - x 1, v⟫ = 0 := by
    rw [hv_eval 0, H.hY0]; simp [dotProduct, Fin.sum_univ_three]
  have hv21 : ⟪x 2 - x 1, v⟫ = 1 := by
    rw [hv_eval 2, H.hY2]; simp [dotProduct, Fin.sum_univ_three]
  have hv61 : ⟪x 6 - x 1, v⟫ = θ := by
    rw [hv_eval 6, H.hY6]; simp [dotProduct, Fin.sum_univ_three]
  -- Decompose `v = (1 / Gm 1 1) • (x 2 - x 1) + (θ / Gm 2 2) • (x 6 - x 1)`!
  have hv_eq : v = (1 / Gm x 1 1) • (x 2 - x 1) + (θ / Gm x 2 2) • (x 6 - x 1) := by
    dsimp only [v]
    rw [emb_frameE_eq]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_div, zero_smul, zero_add]
  have hN0 : ⟪F.N 0, v⟫ < 0 := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by
      rw [F.inner_sub 0 2 1, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_self]
    have h06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by
      rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
    rw [h02, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg (div_pos hθ hG2) h06
  have hN1 : ⟪F.N 1, v⟫ < 0 := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
      rw [F.inner_sub 1 2 1, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
    have h16 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
      rw [F.inner_sub 1 6 1, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_self]
    rw [h16, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg (div_pos one_pos hG1) h12
  have hN7 : 0 < ⟪F.N 7, v⟫ := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h72 : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
      rw [F.inner_sub 7 2 1, F.zero 7 2 (by decide)]; linarith [F.neg 7 1 (by decide)]
    have h76 : 0 < ⟪F.N 7, x 6 - x 1⟫ := by
      rw [F.inner_sub 7 6 1, F.zero 7 6 (by decide)]; linarith [F.neg 7 1 (by decide)]
    exact add_pos (mul_pos (div_pos one_pos hG1) h72) (mul_pos (div_pos hθ hG2) h76)
  have hN5 : ⟪F.N 5, v⟫ = 0 := by
    rw [hv_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by
      rw [F.inner_sub 5 2 1, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_self]
    have h56 : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
      rw [F.inner_sub 5 6 1, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_self]
    rw [h52, h56, mul_zero, mul_zero, add_zero]
  have hN5d : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
    rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  exact ⟨hN0, hN1, hN7, hN5, hN5d⟩

/-- **A303 diagonal closer (`c04625_diag_close`):** On `DiagGram x`, `OB1 x`, `0 < θ`,
`R_c04625 x θ`, and `K(c04625)` facings at `v`, `Gen.LexAny F` holds. -/
theorem c04625_diag_close {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : 0 < Gm x 0 0) (hG1 : 0 < Gm x 1 1) (hG2 : 0 < Gm x 2 2)
    {θ : ℝ} (hθ : 0 < θ) (hR : R_c04625 x θ)
    (hU3 : 0 < ⟪F.N 3, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)⟫)
    (hU6 : 0 < ⟪F.N 6, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)⟫)
    (hU8 : 0 < ⟪F.N 8, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)⟫)
    (hD2 : ⟪F.N 2, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)⟫ < 0)
    (hD4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)⟫ < 0) :
    Gen.LexAny F := by
  set v := emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![0, 1, θ] a / Gm x a a)
  obtain ⟨hD0, hD1, hU7, h5w, h5d⟩ := c04625_126_down_of_diag F H hE hdiag hG0 hG1 hG2 hθ
  have hsub : ∀ i j : Fin 7, ⟪x i, v⟫ - ⟪x j, v⟫ = ![0, 1, θ] ⬝ᵥ (Yf x i - Yf x j) :=
    fun i j => diag_covector_sub H hE hdiag hG0.ne' hG1.ne' hG2.ne' ![0, 1, θ] i j
  have hz04 : ⟪x 0, v⟫ < ⟪x 4, v⟫ := by
    have := hsub 4 0; rw [H.hY0] at this; simp [dotProduct, Fin.sum_univ_three] at this
    linarith [H.p41, H.p42, mul_pos H.p42 hθ]
  have hz06 : ⟪x 0, v⟫ < ⟪x 6, v⟫ := by
    have := hsub 6 0; rw [H.hY0, H.hY6] at this; simp [dotProduct, Fin.sum_univ_three] at this; linarith
  have hz02 : ⟪x 0, v⟫ < ⟪x 2, v⟫ := by
    have := hsub 2 0; rw [H.hY0, H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; linarith
  have hz05 : ⟪x 0, v⟫ < ⟪x 5, v⟫ := by
    have := hsub 5 0; rw [H.hY0] at this; simp [dotProduct, Fin.sum_univ_three] at this
    linarith [H.p51, H.p52, mul_pos H.p52 hθ]
  have hz46_iff : ⟪x 6, v⟫ < ⟪x 4, v⟫ ↔ θ < Yf x 4 1 + Yf x 4 2 * θ := by
    have := hsub 4 6; rw [H.hY6] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz64_iff : ⟪x 4, v⟫ < ⟪x 6, v⟫ ↔ Yf x 4 1 + Yf x 4 2 * θ < θ := by
    have := hsub 6 4; rw [H.hY6] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz62_iff : ⟪x 2, v⟫ < ⟪x 6, v⟫ ↔ 1 < θ := by
    have := hsub 6 2; rw [H.hY6, H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz26_iff : ⟪x 6, v⟫ < ⟪x 2, v⟫ ↔ θ < 1 := by
    have := hsub 2 6; rw [H.hY6, H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz25_iff : ⟪x 5, v⟫ < ⟪x 2, v⟫ ↔ Yf x 5 1 + Yf x 5 2 * θ < 1 := by
    have := hsub 2 5; rw [H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz45_iff : ⟪x 4, v⟫ < ⟪x 5, v⟫ ↔ Yf x 4 1 + Yf x 4 2 * θ < Yf x 5 1 + Yf x 5 2 * θ := by
    have := hsub 5 4; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz52_iff : ⟪x 2, v⟫ < ⟪x 5, v⟫ ↔ 1 < Yf x 5 1 + Yf x 5 2 * θ := by
    have := hsub 5 2; rw [H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz54_iff : ⟪x 5, v⟫ < ⟪x 4, v⟫ ↔ Yf x 5 1 + Yf x 5 2 * θ < Yf x 4 1 + Yf x 4 2 * θ := by
    have := hsub 4 5; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz56_iff : ⟪x 5, v⟫ < ⟪x 6, v⟫ ↔ Yf x 5 1 + Yf x 5 2 * θ < θ := by
    have := hsub 6 5; rw [H.hY6] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  have hz42_iff : ⟪x 4, v⟫ < ⟪x 2, v⟫ ↔ Yf x 4 1 + Yf x 4 2 * θ < 1 := by
    have := hsub 2 4; rw [H.hY2] at this; simp [dotProduct, Fin.sum_univ_three] at this; constructor <;> intro h <;> linarith
  rcases hR with ⟨hR1, hR1', hR0, hR2, hR3, hR4, hR5⟩
  refine Minimality.GenQuad.lexAny_of_clauses F (by decide) c04625_inj cyc04625 v (x 0 - x 1) 0
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl hU3
      · exact Or.inl hU6
      · exact Or.inl hU7
      · exact Or.inl hU8)
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl (neg_pos.2 hD0)
      · exact Or.inl (neg_pos.2 hD1)
      · exact Or.inl (neg_pos.2 hD2)
      · exact Or.inl (neg_pos.2 hD4)
      · exact Or.inr ⟨neg_eq_zero.2 h5w, Or.inl (neg_pos.2 h5d)⟩)
    (fun B b' c' d' hb' hbc hcd hd5 => by
      rcases (by omega : (b' = 1 ∧ c' = 2 ∧ d' = 3) ∨ (b' = 1 ∧ c' = 2 ∧ d' = 4) ∨
        (b' = 1 ∧ c' = 3 ∧ d' = 4) ∨ (b' = 2 ∧ c' = 3 ∧ d' = 4)) with
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        fin_cases B <;> dsimp only [c04625]
      -- (1, 2, 3): B=0 (4,2,0,6), B=1 (6,5,4,2), B=2 (2,0,6,5), B=3 (5,4,2,0), B=4 (0,6,5,4)
      · exact Or.inl (Or.inl (sub_pos.2 hz04))
      · rcases hR1' with h64 | h62 | h45 | h25
        · exact Or.inl (Or.inl (sub_pos.2 (hz64_iff.2 h64)))
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz62_iff.2 h62))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz45_iff.2 h45)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz52_iff.2 h25)))))
      · rcases hR5 with h25 | h26
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h25))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz26_iff.2 h26)))
      · exact Or.inr (Or.inl (Or.inl (sub_pos.2 hz05)))
      · rcases hR3 with h56 | h46
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz56_iff.2 h56)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz64_iff.2 h46)))))
      -- (1, 2, 4): B=0 (4,5,0,6), B=1 (6,0,4,2), B=2 (2,4,6,5), B=3 (5,6,2,0), B=4 (0,2,5,4)
      · exact Or.inl (Or.inl (sub_pos.2 hz04))
      · rcases hR0 with h64 | h62
        · exact Or.inl (Or.inl (sub_pos.2 (hz64_iff.2 h64)))
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz62_iff.2 h62))))
      · rcases hR1 with h46 | h25 | h26 | h54
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz46_iff.2 h46)))))
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h25))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz26_iff.2 h26)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz54_iff.2 h54)))))
      · exact Or.inr (Or.inl (Or.inl (sub_pos.2 hz05)))
      · rcases hR4 with h52 | h42
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h52)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz42_iff.2 h42)))))
      -- (1, 3, 4): B=0 (4,5,0,2), B=1 (6,0,4,5), B=2 (2,4,6,0), B=3 (5,6,2,4), B=4 (0,2,5,6)
      · exact Or.inl (Or.inl (sub_pos.2 hz04))
      · rcases hR3 with h56 | h46
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz56_iff.2 h56))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz64_iff.2 h46)))
      · exact Or.inr (Or.inl (Or.inl (sub_pos.2 hz02)))
      · rcases hR1' with h64 | h62 | h45 | h25
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz64_iff.2 h64)))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz62_iff.2 h62)))))
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz45_iff.2 h45))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz52_iff.2 h25)))
      · rcases hR5 with h25 | h26
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h25)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz26_iff.2 h26)))))
      -- (2, 3, 4): B=0 (6,5,0,2), B=1 (2,0,4,5), B=2 (5,4,6,0), B=3 (0,6,2,4), B=4 (4,2,5,6)
      · exact Or.inl (Or.inl (sub_pos.2 hz06))
      · rcases hR4 with h25 | h42
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h25))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz42_iff.2 h42)))
      · exact Or.inr (Or.inl (Or.inl (sub_pos.2 hz05)))
      · rcases hR2 with h62 | h64
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz62_iff.2 h62)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz64_iff.2 h64)))))
      · rcases hR1 with h46 | h25 | h26 | h54
        · exact Or.inr (Or.inl (Or.inl (sub_pos.2 (hz46_iff.2 h46))))
        · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 (hz25_iff.2 h25)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 (hz26_iff.2 h26)))))
        · exact Or.inl (Or.inl (sub_pos.2 (hz54_iff.2 h54))))

/-! ### 5. A306 Metric-free depth chain at `w = (±ε, 1, -1)` and diagonal closers -/

/-- **A306 Metric-free depth chain** at `w = (σ * ε, 1, -1)` (`σ = ±1`, small `ε > 0`,
`b < 1 ≤ c`, `f < 1 ≤ e`, `0 < q, r ≤ 1`):
`z6 = -1 < z3 < +1 = z2`, `z4 < z0, z1 < z5`, `z6 < z0, z1 < z2`, and `z1 < z0` (`σ = 1`) / `z0 < z1` (`σ = -1`). -/
theorem w_pm_depths {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : 0 < Gm x 0 0) (hG1 : 0 < Gm x 1 1) (hG2 : 0 < Gm x 2 2)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    {σ ε : ℝ} (hσ : σ = 1 ∨ σ = -1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεa : ε * (Yf x 4 0 + 1) < Yf x 4 2 - Yf x 4 1)
    (hεd : ε * (Yf x 5 0 + 1) < Yf x 5 1 - Yf x 5 2)
    (hεp1 : ε * Yf x 3 0 < Yf x 3 1)
    (hεp2 : ε * Yf x 3 0 < 1 - Yf x 3 1 + Yf x 3 2) :
    let w : Fin 3 → ℝ := ![σ * ε, 1, -1]
    let v := emb (frameE x 1 0 2 6) (fun a : Fin 3 => w a / Gm x a a)
    ⟪x 6, v⟫ < ⟪x 3, v⟫ ∧ ⟪x 3, v⟫ < ⟪x 2, v⟫ ∧
    ⟪x 4, v⟫ < ⟪x 0, v⟫ ∧ ⟪x 4, v⟫ < ⟪x 1, v⟫ ∧
    ⟪x 0, v⟫ < ⟪x 5, v⟫ ∧ ⟪x 1, v⟫ < ⟪x 5, v⟫ ∧
    ⟪x 6, v⟫ < ⟪x 0, v⟫ ∧ ⟪x 6, v⟫ < ⟪x 1, v⟫ ∧
    ⟪x 0, v⟫ < ⟪x 2, v⟫ ∧ ⟪x 1, v⟫ < ⟪x 2, v⟫ ∧
    (σ = 1 → ⟪x 1, v⟫ < ⟪x 0, v⟫) ∧ (σ = -1 → ⟪x 0, v⟫ < ⟪x 1, v⟫) := by
  intro w v
  have hsub : ∀ i j : Fin 7, ⟪x i, v⟫ - ⟪x j, v⟫ = w ⬝ᵥ (Yf x i - Yf x j) :=
    fun i j => diag_covector_sub H hE hdiag hG0.ne' hG1.ne' hG2.ne' w i j
  have hz63 : ⟪x 6, v⟫ < ⟪x 3, v⟫ := by
    have := hsub 3 6; rw [H.hY6] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p30, H.p31]
  have hz32 : ⟪x 3, v⟫ < ⟪x 2, v⟫ := by
    have := hsub 2 3; rw [H.hY2] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p30, H.p32]
  have hz40 : ⟪x 4, v⟫ < ⟪x 0, v⟫ := by
    have := hsub 0 4; rw [H.hY0] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p40]
  have hz41 : ⟪x 4, v⟫ < ⟪x 1, v⟫ := by
    have := hsub 1 4; rw [H.hY1] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p40]
  have hz05 : ⟪x 0, v⟫ < ⟪x 5, v⟫ := by
    have := hsub 5 0; rw [H.hY0] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p50]
  have hz15 : ⟪x 1, v⟫ < ⟪x 5, v⟫ := by
    have := hsub 5 1; rw [H.hY1] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> nlinarith [H.p50]
  have hz60 : ⟪x 6, v⟫ < ⟪x 0, v⟫ := by
    have := hsub 0 6; rw [H.hY0, H.hY6] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> linarith
  have hz61 : ⟪x 6, v⟫ < ⟪x 1, v⟫ := by
    have := hsub 1 6; rw [H.hY1, H.hY6] at this; simp [w, dotProduct, Fin.sum_univ_three] at this; linarith
  have hz02 : ⟪x 0, v⟫ < ⟪x 2, v⟫ := by
    have := hsub 2 0; rw [H.hY0, H.hY2] at this; simp [w, dotProduct, Fin.sum_univ_three] at this
    rcases hσ with rfl | rfl <;> linarith
  have hz12 : ⟪x 1, v⟫ < ⟪x 2, v⟫ := by
    have := hsub 2 1; rw [H.hY1, H.hY2] at this; simp [w, dotProduct, Fin.sum_univ_three] at this; linarith
  have hz10 : σ = 1 → ⟪x 1, v⟫ < ⟪x 0, v⟫ := by
    intro hs; subst hs
    have := hsub 0 1; rw [H.hY0, H.hY1] at this; simp [w, dotProduct, Fin.sum_univ_three] at this; linarith
  have hz01 : σ = -1 → ⟪x 0, v⟫ < ⟪x 1, v⟫ := by
    intro hs; subst hs
    have := hsub 1 0; rw [H.hY0, H.hY1] at this; simp [w, dotProduct, Fin.sum_univ_three] at this; linarith
  exact ⟨hz63, hz32, hz40, hz41, hz05, hz15, hz60, hz61, hz02, hz12, hz10, hz01⟩

def c0164 : ZMod 4 → Fin 7 := ![0, 1, 6, 4]
theorem c0164_inj : Function.Injective c0164 := by decide
theorem cyc0164 : S0xCycUD s0x_S24 c0164 {0, 2, 3, 5, 6, 7, 8} {1, 4} := by decide

def c0125 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
theorem c0125_inj : Function.Injective c0125 := by decide
theorem cyc0125 : S0xCycUD s0x_S24 c0125 {0, 2} {1, 3, 4, 5, 6, 7, 8} := by decide

def c01635 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]
theorem c01635_inj : Function.Injective c01635 := by decide
theorem cyc01635 : S0xCycUD s0x_S24 c01635 {0, 2, 5, 6, 7} {1, 3, 4, 8} := by decide

def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem c01234_inj : Function.Injective c01234 := by decide
theorem cyc01234 : S0xCycUD s0x_S24 c01234 {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide

/-- **A306 unconditional closer on `0-1-6-4`** (`w_- = (-ε, 1, -1)`): closes whenever
`012, 025, 0345, 126, 235, 236, 346` are UP and `016, 046` are DOWN. -/
theorem a306_diag_close_0164 {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : 0 < Gm x 0 0) (hG1 : 0 < Gm x 1 1) (hG2 : 0 < Gm x 2 2)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεa : ε * (Yf x 4 0 + 1) < Yf x 4 2 - Yf x 4 1)
    (hεd : ε * (Yf x 5 0 + 1) < Yf x 5 1 - Yf x 5 2)
    (hεp1 : ε * Yf x 3 0 < Yf x 3 1)
    (hεp2 : ε * Yf x 3 0 < 1 - Yf x 3 1 + Yf x 3 2)
    (hU0 : 0 < ⟪F.N 0, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU2 : 0 < ⟪F.N 2, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU3 : 0 < ⟪F.N 3, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU5 : 0 < ⟪F.N 5, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU6 : 0 < ⟪F.N 6, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU7 : 0 < ⟪F.N 7, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hU8 : 0 < ⟪F.N 8, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫)
    (hD1 : ⟪F.N 1, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)⟫ < 0) :
    Gen.LexAny F := by
  have hd := w_pm_depths H hE hdiag hG0 hG1 hG2 hq hr (Or.inr rfl) hε0 hε1 hεa hεd hεp1 hεp2
  simp only [neg_one_mul] at hd
  obtain ⟨_, _, hz40, hz41, _, _, hz60, hz61, _, _, _, hz01⟩ := hd
  have h01 := hz01 trivial
  set v := emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![-ε, 1, -1] a / Gm x a a)
  refine Minimality.GenQuad.lexAny_of_clauses F (by decide) c0164_inj cyc0164 v 0 0
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl hU0
      · exact Or.inl hU2
      · exact Or.inl hU3
      · exact Or.inl hU5
      · exact Or.inl hU6
      · exact Or.inl hU7
      · exact Or.inl hU8)
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl (neg_pos.2 hD1)
      · exact Or.inl (neg_pos.2 hD4))
    (fun B b' c' d' hb' hbc hcd hd4 => by
      rcases (by omega : b' = 1 ∧ c' = 2 ∧ d' = 3) with ⟨rfl, rfl, rfl⟩
      fin_cases B <;> dsimp only [c0164]
      · exact Or.inl (Or.inl (sub_pos.2 h01))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hz40))))
      · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hz61))))
      · exact Or.inl (Or.inl (sub_pos.2 hz40)))

/-- **A306 unconditional closer on `0-1-2-5`** (`w_+ = (+ε, 1, -1)`): closes whenever
`012, 025` are UP and `016, 0345, 046, 126, 235, 236, 346` are DOWN. -/
theorem a306_diag_close_0125 {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (H : Facts (Yf x) s t) (hE : (frameE x 1 0 2 6).det ≠ 0) (hdiag : DiagGram x)
    (hG0 : 0 < Gm x 0 0) (hG1 : 0 < Gm x 1 1) (hG2 : 0 < Gm x 2 2)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hεa : ε * (Yf x 4 0 + 1) < Yf x 4 2 - Yf x 4 1)
    (hεd : ε * (Yf x 5 0 + 1) < Yf x 5 1 - Yf x 5 2)
    (hεp1 : ε * Yf x 3 0 < Yf x 3 1)
    (hεp2 : ε * Yf x 3 0 < 1 - Yf x 3 1 + Yf x 3 2)
    (hU0 : 0 < ⟪F.N 0, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫)
    (hU2 : 0 < ⟪F.N 2, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫)
    (hD1 : ⟪F.N 1, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD3 : ⟪F.N 3, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD4 : ⟪F.N 4, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD5 : ⟪F.N 5, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD6 : ⟪F.N 6, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD7 : ⟪F.N 7, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0)
    (hD8 : ⟪F.N 8, emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)⟫ < 0) :
    Gen.LexAny F := by
  have hd := w_pm_depths H hE hdiag hG0 hG1 hG2 hq hr (Or.inl rfl) hε0 hε1 hεa hεd hεp1 hεp2
  simp only [one_mul] at hd
  obtain ⟨_, _, _, _, hz05, hz15, _, _, hz02, hz12, hz10, _⟩ := hd
  have h10 := hz10 trivial
  set v := emb (frameE x 1 0 2 6) (fun a : Fin 3 => ![ε, 1, -1] a / Gm x a a)
  refine Minimality.GenQuad.lexAny_of_clauses F (by decide) c0125_inj cyc0125 v 0 0
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl hU0
      · exact Or.inl hU2)
    (fun k hk => by
      fin_cases k <;> simp at hk ⊢
      · exact Or.inl (neg_pos.2 hD1)
      · exact Or.inl (neg_pos.2 hD3)
      · exact Or.inl (neg_pos.2 hD4)
      · exact Or.inl (neg_pos.2 hD5)
      · exact Or.inl (neg_pos.2 hD6)
      · exact Or.inl (neg_pos.2 hD7)
      · exact Or.inl (neg_pos.2 hD8))
    (fun B b' c' d' hb' hbc hcd hd4 => by
      rcases (by omega : b' = 1 ∧ c' = 2 ∧ d' = 3) with ⟨rfl, rfl, rfl⟩
      fin_cases B <;> dsimp only [c0125]
      · exact Or.inr (Or.inr (Or.inl (Or.inl (sub_pos.2 hz05))))
      · exact Or.inl (Or.inl (sub_pos.2 hz12))
      · exact Or.inr (Or.inl (Or.inl (sub_pos.2 hz05)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sub_pos.2 hz12)))))

end Minimality.HeadDiagW
