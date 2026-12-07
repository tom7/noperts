/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.Type24CollarA2S

@[expose] public section

/-!
# Collar i = 2, cell `a3 > 1`: the four rows as tree pivot rows (OB1-LEVEL-WALLS sec. 21-24)

Pivot labels (`pivpt`, OB1-LEVEL-WALLS sec. 14: `N abc = nV Y a b c`, `e2 = N 1 0 2` in frame Y):
* `G   = cy0536:R(53.2x60.4)+:+N053xe2`:   `rhoG = N532 x N604`, `sigG = N053 x N102`;
* `FD  = cy0234:R(02.1x40.6)-:-(+N234xN340)`: `rhoFD`, `sigFD` (CollarI1);
* `J   = cy01235:R(23.6x35.0)+:-(+N235xN350)`: `rhoJ = N236 x N350`, `sigJ = -(N235 x N350)`;
* `K46 = cy04625:R(46.3x62.3)+:+(+N046xN504)`: `rhoK = N463 x N623`, `sigK = N046 x N504`.
A row `pairG G (pivC rho sigma) <= 0` is `rho^T G sigma >= 0` (the sign used by `collar_i1_empty_T`).

Frame invariance (`row_eq`, `row_transfer`): for a label built from `crossV (nV ..) (nV ..)`, `det E^2 * rho^T G sigma`
is the dot product of the Euclidean triples, so it does not depend on the frame.  In frame Z
(`zY`: `x0 = 0, x4 = e1, x5 = e2, x6 = e3, x3 = (s, t, 0)`) the rows are positive multiples of the `Fz` rows
(`zG_factor` etc.): `G : s`, `FD : a3 t`, `J : a3 s^2`, `K46 : t (1 - a1 - a3) + a2 (s - 1)` (= `F8(2) > 0`).
`collar_i2_a3gt1_piv`: `collar_i2_a3gt1_tree` with the four rows as tree pivot rows.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.T24.CollarA2T

open scoped RealInnerProductSpace
open Finset Matrix Minimality Minimality.RimCell Minimality.Frame Minimality.CoverOB1 Minimality.CoverCell
  Minimality.CoverOB1.K836Cell Minimality.Split Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT
  Minimality.T24 Minimality.T24.M4 Minimality.T24.Cell
  Minimality.T24.TailLabels Minimality.T24.TailF2 Minimality.T24.TailCover
  Minimality.T24.TailCerts Minimality.T24.TailHinge Minimality.T24.CollarI1
  Minimality.T24.CollarI1T Minimality.T24.CollarI2 Minimality.T24.CollarA2 Minimality.T24.CollarA2S Fz

/-! ### The four pivot triples -/

/-- G: `cy0536:R(53.2x60.4)+:+N053xe2`. -/
noncomputable def rhoG (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 5 3 2) (nV Y 6 0 4)
noncomputable def sigG (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 0 5 3) (nV Y 1 0 2)
/-- J: `cy01235:R(23.6x35.0)+:-(+N235xN350)`. -/
noncomputable def rhoJ (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 2 3 6) (nV Y 3 5 0)
noncomputable def sigJ (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := -(crossV (nV Y 2 3 5) (nV Y 3 5 0))
/-- K46: `cy04625:R(46.3x62.3)+:+(+N046xN504)`. -/
noncomputable def rhoK (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 4 6 3) (nV Y 6 2 3)
noncomputable def sigK (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := crossV (nV Y 0 4 6) (nV Y 5 0 4)

/-- `e2` of the label `sigG` is `N102` in frame Y. -/
theorem nV_102 {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    nV (frameY x 1 0 2 6) 1 0 2 = ![0, 0, 1] := by
  simp only [nV, frameY_0 hE, frameY_1, frameY_2 hE, crossV]
  ext i; fin_cases i <;> simp

/-! ### Frame invariance -/

/-- Euclidean coordinates of the points. -/
def eY (x : Fin 7 → ℝ³) : Fin 7 → Fin 3 → ℝ := fun i k => x i k

theorem crossV_smul (c : ℝ) (u w : Fin 3 → ℝ) : crossV (c • u) (c • w) = c ^ 2 • crossV u w := by
  ext i; fin_cases i <;> simp [crossV] <;> ring

theorem crossA (E : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    Eᵀ *ᵥ crossV (E *ᵥ u) (E *ᵥ w) = E.det • crossV u w := by
  ext i; fin_cases i <;>
    simp [crossV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

theorem crossB (E : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    E *ᵥ crossV (Eᵀ *ᵥ u) (Eᵀ *ᵥ w) = E.det • crossV u w := by
  ext i; fin_cases i <;>
    simp [crossV, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

theorem lift_cross (E : Matrix (Fin 3) (Fin 3) ℝ) (hD : E.det ≠ 0) (m1 m2 M1 M2 : Fin 3 → ℝ)
    (h1 : E.det • m1 = Eᵀ *ᵥ M1) (h2 : E.det • m2 = Eᵀ *ᵥ M2) :
    E.det • (E *ᵥ crossV m1 m2) = crossV M1 M2 := by
  have h : E *ᵥ crossV (E.det • m1) (E.det • m2) = E.det • crossV M1 M2 := by rw [h1, h2, crossB]
  have h3 : E.det • (E.det • (E *ᵥ crossV m1 m2)) = E.det • crossV M1 M2 := by
    rw [← h, crossV_smul, Matrix.mulVec_smul, smul_smul, sq]
  exact smul_right_injective _ hD h3

theorem frameE_sub (x : Fin 7 → ℝ³) (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0) (a b : Fin 7) :
    frameE x v p q r *ᵥ (frameY x v p q r b - frameY x v p q r a) = eY x b - eY x a := by
  have hu : IsUnit (frameE x v p q r).det := isUnit_iff_ne_zero.2 hE
  have : frameY x v p q r b - frameY x v p q r a =
      (frameE x v p q r)⁻¹ *ᵥ (WithLp.ofLp (x b - x v) - WithLp.ofLp (x a - x v)) := by
    unfold frameY; rw [Matrix.mulVec_sub]
  rw [this, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  ext k; simp [eY]

theorem nV_frame (x : Fin 7 → ℝ³) (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0) (a b c : Fin 7) :
    (frameE x v p q r).det • nV (frameY x v p q r) a b c =
      (frameE x v p q r)ᵀ *ᵥ nV (eY x) a b c := by
  have hb := frameE_sub x v p q r hE a b
  have hc := frameE_sub x v p q r hE a c
  simp only [nV]
  rw [← hb, ← hc, crossA]

theorem cc_frame (x : Fin 7 → ℝ³) (v p q r : Fin 7) (hE : (frameE x v p q r).det ≠ 0)
    (a b c d e f : Fin 7) :
    (frameE x v p q r).det • (frameE x v p q r *ᵥ
      crossV (nV (frameY x v p q r) a b c) (nV (frameY x v p q r) d e f)) =
      crossV (nV (eY x) a b c) (nV (eY x) d e f) :=
  lift_cross _ hE _ _ _ _ (nV_frame x v p q r hE a b c) (nV_frame x v p q r hE d e f)

/-- a triple `f` of vectors built from `Y` is frame-compatible. -/
def Compat (x : Fin 7 → ℝ³) (f : (Fin 7 → Fin 3 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ v p q r : Fin 7, (frameE x v p q r).det ≠ 0 →
    (frameE x v p q r).det • (frameE x v p q r *ᵥ f (frameY x v p q r)) = f (eY x)

theorem compat_rhoG (x) : Compat x rhoG := fun v p q r hE => cc_frame x v p q r hE _ _ _ _ _ _
theorem compat_sigG (x) : Compat x sigG := fun v p q r hE => cc_frame x v p q r hE _ _ _ _ _ _
theorem compat_rhoJ (x) : Compat x rhoJ := fun v p q r hE => cc_frame x v p q r hE _ _ _ _ _ _
theorem compat_sigJ (x) : Compat x sigJ := fun v p q r hE => by
  have := cc_frame x v p q r hE 2 3 5 3 5 0
  simp only [sigJ, Matrix.mulVec_neg, smul_neg, this]
theorem compat_rhoK (x) : Compat x rhoK := fun v p q r hE => cc_frame x v p q r hE _ _ _ _ _ _
theorem compat_sigK (x) : Compat x sigK := fun v p q r hE => cc_frame x v p q r hE _ _ _ _ _ _
theorem compat_rhoFD (x) : Compat x rhoFD := fun v p q r hE => by
  have := cc_frame x v p q r hE 0 2 1 4 0 6
  simp only [rhoFD, Matrix.mulVec_neg, smul_neg, this]
theorem compat_sigFD (x) : Compat x sigFD := fun v p q r hE => by
  have := cc_frame x v p q r hE 2 3 4 3 4 0
  simp only [sigFD, Matrix.mulVec_neg, smul_neg, this]

theorem ipG_frame (x : Fin 7 → ℝ³) (v p q r : Fin 7) (u w : Fin 3 → ℝ) :
    ipG (frameGram x v p q r) u w = (frameE x v p q r *ᵥ u) ⬝ᵥ (frameE x v p q r *ᵥ w) := by
  simp only [ipG, frameGram_eq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

theorem row_eq (x : Fin 7 → ℝ³) (v p q r : Fin 7) (ρ σ R S : Fin 3 → ℝ)
    (hρ : (frameE x v p q r).det • (frameE x v p q r *ᵥ ρ) = R)
    (hσ : (frameE x v p q r).det • (frameE x v p q r *ᵥ σ) = S) :
    (frameE x v p q r).det ^ 2 * ipG (frameGram x v p q r) ρ σ = R ⬝ᵥ S := by
  rw [ipG_frame, ← hρ, ← hσ, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]; ring

/-- the value `rho^T G sigma` of a label transfers between two frames with positive factor `det^2`. -/
theorem row_transfer (x : Fin 7 → ℝ³) (v p q r v' p' q' r' : Fin 7)
    (hE : (frameE x v p q r).det ≠ 0) (hE' : (frameE x v' p' q' r').det ≠ 0)
    (ρf σf : (Fin 7 → Fin 3 → ℝ) → Fin 3 → ℝ) (hρ : Compat x ρf) (hσ : Compat x σf) :
    (frameE x v p q r).det ^ 2 * ipG (frameGram x v p q r) (ρf (frameY x v p q r)) (σf (frameY x v p q r)) =
    (frameE x v' p' q' r').det ^ 2 *
      ipG (frameGram x v' p' q' r') (ρf (frameY x v' p' q' r')) (σf (frameY x v' p' q' r')) := by
  rw [row_eq x v p q r _ _ _ _ (hρ v p q r hE) (hσ v p q r hE),
    row_eq x v' p' q' r' _ _ _ _ (hρ v' p' q' r' hE') (hσ v' p' q' r' hE')]

theorem row_nonneg (x : Fin 7 → ℝ³) (hEY : (frameE x 1 0 2 6).det ≠ 0) (hEZ : (frameE x 0 4 5 6).det ≠ 0)
    (ρf σf : (Fin 7 → Fin 3 → ℝ) → Fin 3 → ℝ) (hρ : Compat x ρf) (hσ : Compat x σf)
    (f row : ℝ) (hf : 0 < f)
    (hz : ipG (frameGram x 0 4 5 6) (ρf (frameY x 0 4 5 6)) (σf (frameY x 0 4 5 6)) = f * row)
    (hY : 0 ≤ ipG (frameGram x 1 0 2 6) (ρf (frameY x 1 0 2 6)) (σf (frameY x 1 0 2 6))) :
    0 ≤ row := by
  have h := row_transfer x 1 0 2 6 0 4 5 6 hEY hEZ ρf σf hρ hσ
  rw [hz] at h
  have h0 : 0 ≤ (frameE x 0 4 5 6).det ^ 2 * (f * row) := by
    rw [← h]; exact mul_nonneg (sq_nonneg _) hY
  have hd : 0 < (frameE x 0 4 5 6).det ^ 2 := by positivity
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h0 hd) hf

/-! ### Frame Z -/

/-- explicit frame-Z points of `p : Fz`. -/
def zY (p : Fz) : Fin 7 → Fin 3 → ℝ := ![vv 0 0 0, vv p.b1 p.b2 p.b3, vv p.a1 p.a2 p.a3, vv p.s p.t 0,
  vv 1 0 0, vv 0 1 0, vv 0 0 1]

theorem frameY_Z {x : Fin 7 → ℝ³} (hE : (frameE x 0 4 5 6).det ≠ 0) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    frameY x 0 4 5 6 = zY (frameFz x s t) := by
  have h0 : frameY x 0 4 5 6 0 = zY (frameFz x s t) 0 := by
    rw [frameY_v x 0 4 5 6]; ext k; fin_cases k <;> rfl
  have h1 : frameY x 0 4 5 6 1 = zY (frameFz x s t) 1 := by ext k; fin_cases k <;> rfl
  have h2 : frameY x 0 4 5 6 2 = zY (frameFz x s t) 2 := by ext k; fin_cases k <;> rfl
  have h3 : frameY x 0 4 5 6 3 = zY (frameFz x s t) 3 := by
    rw [frameY_x3 hE hx3]; ext k; fin_cases k <;> rfl
  have h4 : frameY x 0 4 5 6 4 = zY (frameFz x s t) 4 := by
    rw [frameY_p x 0 4 5 6 hE]; ext k; fin_cases k <;> rfl
  have h5 : frameY x 0 4 5 6 5 = zY (frameFz x s t) 5 := by
    rw [frameY_q x 0 4 5 6 hE]; ext k; fin_cases k <;> rfl
  have h6 : frameY x 0 4 5 6 6 = zY (frameFz x s t) 6 := by
    rw [frameY_r x 0 4 5 6 hE]; ext k; fin_cases k <;> rfl
  funext i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6]

section Factors
variable (p : Fz) (G : Fin 3 → Fin 3 → ℝ) (hs : ∀ a b, G a b = G b a)
include hs

theorem zG_factor : ipG G (rhoG (zY p)) (sigG (zY p)) = p.s * p.rowG G := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [rhoG, sigG, nV, crossV, zY, ipG, Fin.sum_univ_three, rowG, h, k, cdet, vv,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val]
  rw [h10, h20, h21]; ring

theorem zFD_factor : ipG G (rhoFD (zY p)) (sigFD (zY p)) = p.a3 * p.t * p.rowFD G := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [rhoFD, sigFD, nV, crossV, zY, ipG, Fin.sum_univ_three, rowFD, k, cdet, vv,
    Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  rw [h10, h20, h21]; ring

theorem zJ_factor : ipG G (rhoJ (zY p)) (sigJ (zY p)) = p.a3 * p.s ^ 2 * p.rowJ G := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [rhoJ, sigJ, nV, crossV, zY, ipG, Fin.sum_univ_three, rowJ, vv,
    Pi.sub_apply, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  rw [h10, h20, h21]; ring

theorem zK_factor : ipG G (rhoK (zY p)) (sigK (zY p)) =
    (p.t * (1 - p.a1 - p.a3) + p.a2 * (p.s - 1)) * p.rowK46 G := by
  have h10 := hs 1 0; have h20 := hs 2 0; have h21 := hs 2 1
  simp only [rhoK, sigK, nV, crossV, zY, ipG, Fin.sum_univ_three, rowK46, vv,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val]
  rw [h10, h20, h21]; ring

end Factors


/-! ### The tree theorem with pivot rows -/

/-- the two sign facts the factors need: `a3 > 1` (facet 3) and `F8(2) > 0` (facet 8, `g6`). -/
theorem piv_facts {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (ha3 : F.f 3 (x 2) < F.f 3 (x 6)) :
    1 < frameY x 0 4 5 6 2 2 ∧
      0 < t * (1 - frameY x 0 4 5 6 2 0 - frameY x 0 4 5 6 2 2) +
        frameY x 0 4 5 6 2 1 * (s - 1) := by
  have hE := frameE_0456_ne F hx3
  have hY3 := frameY_x3 hE hx3
  have hY3a : frameY x 0 4 5 6 3 0 = s := by rw [hY3]; rfl
  have hY3b : frameY x 0 4 5 6 3 1 = t := by rw [hY3]; rfl
  have hY3c : frameY x 0 4 5 6 3 2 = 0 := by rw [hY3]; rfl
  have l3 := f_lin F 0 4 5 6 hE 3 2
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)] at l3
  have h3x6 := F.neg 3 6 (by decide)
  have ha31 : 1 < frameY x 0 4 5 6 2 2 := by
    by_contra hh; push Not at hh
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 hh) h3x6.le]
  refine ⟨ha31, ?_⟩
  have l8 := f_lin F 0 4 5 6 hE 8 2
  have l8b := f_lin F 0 4 5 6 hE 8 3
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at l8 l8b
  rw [F.zero 8 3 (by decide)] at l8b
  rw [hY3a, hY3b, hY3c] at l8b
  have hc0 := F.neg 8 0 (by decide)
  have hc5 := F.neg 8 5 (by decide)
  have h82 := F.neg 8 2 (by decide)
  obtain ⟨_, hF82, _⟩ := facet_g8 (F.f 8 (x 0)) (F.f 8 (x 5)) (F.f 8 (x 2)) s t
    (frameY x 0 4 5 6 2 0) (frameY x 0 4 5 6 2 1) (frameY x 0 4 5 6 2 2) ht hc0 hc5
    (by linarith) (by rw [l8]; ring) h82 hg6
  exact hF82

/-- **Collar i = 2, cell a3 > 1, on the tree, with the pivot rows G, FD, K46, J of the F(s) list**
(`pairG G (pivC rho sigma) <= 0` is `rho^T G sigma >= 0`, frame `Y = frameY x 1 0 2 6`). -/
theorem collar_i2_a3gt1_piv {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg1 : F.f 4 (x 3) < F.f 4 (x 2)) (hg3 : F.f 6 (x 6) < F.f 6 (x 4))
    (hg5 : F.f 2 (x 3) < F.f 2 (x 6)) (hg6 : F.f 8 (x 5) < F.f 8 (x 2))
    (ha3 : F.f 3 (x 2) < F.f 3 (x 6))
    (hPhiA : 0 ≤ PhiA (frameY x 1 0 2 6))
    (hG : pairG (frameGram x 1 0 2 6)
      (pivC (rhoG (frameY x 1 0 2 6)) (sigG (frameY x 1 0 2 6))) ≤ 0)
    (hFD : pairG (frameGram x 1 0 2 6)
      (pivC (rhoFD (frameY x 1 0 2 6)) (sigFD (frameY x 1 0 2 6))) ≤ 0)
    (hK : pairG (frameGram x 1 0 2 6)
      (pivC (rhoK (frameY x 1 0 2 6)) (sigK (frameY x 1 0 2 6))) ≤ 0)
    (hJ : pairG (frameGram x 1 0 2 6)
      (pivC (rhoJ (frameY x 1 0 2 6)) (sigJ (frameY x 1 0 2 6))) ≤ 0)
    (hL : pairG (frameGram x 1 0 2 6) (rowL1_note x 1 0 2 6 2 0) ≤ 0) : False := by
  have hEY := frameE_det_ne_Y F
  have hEZ := frameE_0456_ne F hx3
  obtain ⟨ha31, hF82⟩ := piv_facts F ht hx3 hg6 ha3
  have hsy : ∀ a b, frameGram x 1 0 2 6 a b = frameGram x 1 0 2 6 b a := frameGram_symm x 1 0 2 6
  have hsz : ∀ a b, frameGram x 0 4 5 6 a b = frameGram x 0 4 5 6 b a := frameGram_symm x 0 4 5 6
  have hZ := frameY_Z hEZ hx3
  rw [pairG_pivC_eq _ hsy] at hG hFD hK hJ
  have a3p : 0 < (frameFz x s t).a3 := by show 0 < frameY x 0 4 5 6 2 2; linarith
  refine collar_i2_a3gt1_tree F hs ht hx3 hg1 hg3 hg5 hg6 ha3 hPhiA ?_ ?_ ?_ ?_ hL
  · refine row_nonneg x hEY hEZ rhoG sigG (compat_rhoG x) (compat_sigG x) (frameFz x s t).s _ hs
      ?_ (by linarith)
    rw [hZ]; exact zG_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoFD sigFD (compat_rhoFD x) (compat_sigFD x)
      ((frameFz x s t).a3 * (frameFz x s t).t) _ (mul_pos a3p ht) ?_ (by linarith)
    rw [hZ]; exact zFD_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoK sigK (compat_rhoK x) (compat_sigK x) _ _ hF82 ?_ (by linarith)
    rw [hZ]; exact zK_factor _ _ hsz
  · refine row_nonneg x hEY hEZ rhoJ sigJ (compat_rhoJ x) (compat_sigJ x)
      ((frameFz x s t).a3 * (frameFz x s t).s ^ 2) _ (mul_pos a3p (pow_pos hs 2)) ?_ (by linarith)
    rw [hZ]; exact zJ_factor _ _ hsz

end Minimality.T24.CollarA2T
