/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.FrameMotionRows

@[expose] public section

/-!
# GLT Certificate Leaf (`GLTLeaf`)

Linear and quadratic GLT certificate positivity lemmas (Carbon A177 / A178) on top of
`Minimality.FrameMotionRows`:

1. **Generic linear GLT (`pairM_pos_of_posSemidef_posDef`, `glt_linear_pos`):**
   For `G : Matrix (Fin 3) (Fin 3) ℝ` positive definite (`G.PosDef`), `P` nonzero PSD
   (`P.PosSemidef ∧ P ≠ 0`), `lam k ≥ 0`, and `rho k G ≥ 0`, any identity
   `R G = (∑ k, lam k * rho k G) + pairM P G` gives `0 < R G`.

2. **Type-24 linear GLT leaf (`isRupert_of_glt_fac24`):**
   Combines `glt_linear_pos` with `FrameMotionRows.isRupert_of_frameLexTilt_fac24`.

3. **Quadratic Q-GLT (`minor2_nonneg_of_posDef`, `glt_quad_pos`, `isRupert_of_qglt_fac24`):**
   For `R G = ∑ j k, lam j k * rho j G * rho k G + ∑ q, c q * minor2 G (u q) (v q) + ∑ p, d p * (l p G)^2 + t * (pairM P G)^2`
   with `t > 0`, `P.PosSemidef ∧ P ≠ 0`, `G.PosDef`, `rho k G ≥ 0`, gives `0 < R G` and `IsRupert`.

4. **Satisfiability:** Explicit `example` instantiating `glt_linear_pos`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.GLTLeaf

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.Frame Minimality.CoverOB1
  Minimality.H21 Minimality.T24.M4 Minimality.T24.SAT Minimality.FrameMotionRows

/-! ### 1. Generic linear GLT positivity -/

/-- Frobenius pairing `⟨P, G⟩ = ∑ a b, P a b * G a b`. -/
def pairM (P G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ a : Fin 3, ∑ b : Fin 3, P a b * G a b

/-- `pairM P G` equals `(P * G).trace` when `G` is symmetric (`G.IsHermitian`). -/
theorem pairM_eq_trace_of_isHermitian (P : Matrix (Fin 3) (Fin 3) ℝ)
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsHermitian) :
    pairM P G = (P * G).trace := by
  have hGt : ∀ a b : Fin 3, G a b = G b a := fun a b => by
    have := congrFun (congrFun hG.eq b) a
    simpa [Matrix.conjTranspose_apply] using this
  simp only [pairM, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hGt a b]

/-- For `G.PosDef` and `P.PosSemidef` with `P ≠ 0`, `0 < pairM P G`. -/
theorem pairM_pos_of_posSemidef_posDef {P G : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.PosSemidef) (hPne : P ≠ 0) (hG : G.PosDef) : 0 < pairM P G := by
  rw [pairM_eq_trace_of_isHermitian P hG.isHermitian]
  have hH : P.IsHermitian := hP.isHermitian
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let ev : Fin 3 → ℝ := hH.eigenvalues
  have hspec : P = U * diagonal ev * Uᵀ := by
    have h := hH.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hev_nonneg : ∀ i : Fin 3, 0 ≤ ev i := by
    intro i
    dsimp only [ev]
    rw [hH.eigenvalues_eq i]
    simpa [RCLike.re_to_real] using hP.dotProduct_mulVec_nonneg (hH.eigenvectorBasis i)
  have hev_ne : ∃ i₀ : Fin 3, ev i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPne
    rw [hspec]
    have hdiag : diagonal ev = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hall i]
      · simp [hij]
    simp [hdiag]
  obtain ⟨i₀, hi₀⟩ := hev_ne
  have hev_pos : 0 < ev i₀ := lt_of_le_of_ne (hev_nonneg i₀) (Ne.symm hi₀)
  have hU_mem : (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) ∈ unitaryGroup (Fin 3) ℝ :=
    hH.eigenvectorUnitary.2
  have hUtU : Uᵀ * U = 1 := by
    have h1 := (Matrix.mem_unitaryGroup_iff').1 hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hcol_ne : ∀ i : Fin 3, (fun a => U a i) ≠ 0 := by
    intro i h0
    have h1 : (Uᵀ * U) i i = 1 := by rw [hUtU]; simp
    have h0' : (Uᵀ * U) i i = 0 := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, congrFun h0]
    linarith
  have hGt : ∀ a b : Fin 3, G a b = G b a := fun a b => by
    have := congrFun (congrFun hG.isHermitian.eq b) a
    simpa [Matrix.conjTranspose_apply] using this
  have hquad_pos : ∀ i : Fin 3, 0 < (Uᵀ * G * U) i i := by
    intro i
    have hq := hG.dotProduct_mulVec_pos (hcol_ne i)
    have heq : (Uᵀ * G * U) i i = (fun a => U a i) ⬝ᵥ G *ᵥ (fun a => U a i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hGt a b]; ring
    rwa [heq]
  have htr : (P * G).trace = ∑ i : Fin 3, ev i * (Uᵀ * G * U) i i := by
    rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm U (diagonal ev * (Uᵀ * G)), Matrix.mul_assoc (diagonal ev) (Uᵀ * G) U]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [htr]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hev_nonneg i) (hquad_pos i).le) ?_
  exact ⟨i₀, Finset.mem_univ i₀, mul_pos hev_pos (hquad_pos i₀)⟩

/-- **Generic linear GLT positivity lemma:**
If `R G = (∑ k, lam k * rho k G) + pairM P G` with `lam k ≥ 0`, `rho k G ≥ 0`,
`P.PosSemidef`, `P ≠ 0`, and `G.PosDef`, then `0 < R G`. -/
theorem glt_linear_pos {m : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (rho : Fin m → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (lam : Fin m → ℝ)
    (P G : Matrix (Fin 3) (Fin 3) ℝ)
    (hlam : ∀ k : Fin m, 0 ≤ lam k) (hP : P.PosSemidef) (hPne : P ≠ 0)
    (hid : R G = (∑ k : Fin m, lam k * rho k G) + pairM P G)
    (hG : G.PosDef) (hrho : ∀ k : Fin m, 0 ≤ rho k G) :
    0 < R G := by
  rw [hid]
  have hsum : 0 ≤ ∑ k : Fin m, lam k * rho k G :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (hrho k)
  linarith [pairM_pos_of_posSemidef_posDef hP hPne hG]

/-! ### 2. Type-24 linear GLT leaf on top of `FrameMotionRows` -/

/-- `frameGram x 1 0 2 6` as a `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def frameGramMatrix (x : Fin 7 → ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (frameGram x 1 0 2 6)

/-- `frameGramMatrix x` is positive definite when `(frameE x 1 0 2 6).det ≠ 0`. -/
theorem frameGramMatrix_posDef {x : Fin 7 → ℝ³} (hE : (frameE x 1 0 2 6).det ≠ 0) :
    (frameGramMatrix x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext a b
    simp [frameGramMatrix, Matrix.conjTranspose_apply, frameGram_symm]
  · intro w hw
    have hq := frameGram_quad x 1 0 2 6 hE w hw
    have heq : star w ⬝ᵥ frameGramMatrix x *ᵥ w =
        ∑ a : Fin 3, ∑ b : Fin 3, w a * frameGram x 1 0 2 6 a b * w b := by
      simp only [star_trivial, dotProduct, mulVec, frameGramMatrix, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rwa [heq]

/-- **Type-24 linear GLT leaf (`isRupert_of_glt_fac24`):**
Given `F : S0xFac 9 s0x_S24 x`, a fixed frame lex view `(u, v₁, v₂)`, frame motion
`σ` and `τ = T G`, a finite family of `(y_r, n_r)` rim-row pairs whose positivity implies
`FrameLexTiltCert` at all 7 vertices, and per-row GLT certificates `(lam r, P r)` at
`G = frameGramMatrix x` with `rho k G ≥ 0`, concludes `IsRupert (univ.image x)`. -/
theorem isRupert_of_glt_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u v₁ v₂ σ : Fin 3 → ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ)
    {r_cnt m : ℕ} (rows : Fin r_cnt → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (rho : Fin m → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (lam : Fin r_cnt → Fin m → ℝ) (P : Fin r_cnt → Matrix (Fin 3) (Fin 3) ℝ)
    (hlam : ∀ r k, 0 ≤ lam r k)
    (hP : ∀ r, (P r).PosSemidef) (hPne : ∀ r, P r ≠ 0)
    (hid : ∀ r, rimRow (frameGram x 1 0 2 6) σ (T (frameGramMatrix x)) (rows r).1 (rows r).2 =
      (∑ k : Fin m, lam r k * rho k (frameGramMatrix x)) + pairM (P r) (frameGramMatrix x))
    (hrho : ∀ k, 0 ≤ rho k (frameGramMatrix x))
    (hcert : (∀ r : Fin r_cnt, 0 < rimRow (frameGram x 1 0 2 6) σ (T (frameGramMatrix x))
        (rows r).1 (rows r).2) →
      ∀ i : Fin 7, FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6)
        u v₁ v₂ σ (T (frameGramMatrix x)) (frameY x 1 0 2 6 i)) :
    IsRupert (univ.image x) := by
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by
    have T24 := type24OfFac F
    have hdet : (frameE x 1 0 2 6).det = det24 x := by
      rw [det24, vol3]
      simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
      ring
    rw [hdet]; exact T24.det_ne
  have hGpd : (frameGramMatrix x).PosDef := frameGramMatrix_posDef hE
  have hpos : ∀ r : Fin r_cnt,
      0 < rimRow (frameGram x 1 0 2 6) σ (T (frameGramMatrix x)) (rows r).1 (rows r).2 := by
    intro r
    exact glt_linear_pos
      (fun G => rimRow (fun a b => G a b) σ (T G) (rows r).1 (rows r).2)
      rho (lam r) (P r) (frameGramMatrix x) (hlam r) (hP r) (hPne r) (hid r) hGpd hrho
  exact isRupert_of_frameLexTilt_fac24 F u v₁ v₂ σ (T (frameGramMatrix x)) (hcert hpos)

/-! ### 3. Quadratic Q-GLT (Carbon A178, Format 2) -/

/-- The `2 × 2` PD minor `⟨u, G u⟩ ⟨v, G v⟩ - ⟨u, G v⟩²`. -/
def minor2 (G : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  (u ⬝ᵥ G *ᵥ u) * (v ⬝ᵥ G *ᵥ v) - (u ⬝ᵥ G *ᵥ v) ^ 2

/-- For `G.PosDef`, every `2 × 2` minor `minor2 G u v` is nonnegative (Cauchy-Schwarz). -/
theorem minor2_nonneg_of_posDef {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef)
    (u v : Fin 3 → ℝ) : 0 ≤ minor2 G u v := by
  dsimp only [minor2]
  have hcs := hG.star_dotProduct_mulVec_mul_le u v
  simp only [star_trivial, ← pow_two] at hcs
  exact sub_nonneg.mpr hcs

/-- **Generic quadratic Q-GLT positivity lemma (Carbon A178 Format 2):**
If `R G = ∑ j k, lam j k * rho j G * rho k G + ∑ q, c q * minor2 G (u_q q) (v_q q) + ∑ p, d p * (l p G)^2 + t * (pairM P G)^2`
with `lam j k ≥ 0`, `c q ≥ 0`, `d p ≥ 0`, `0 < t`, `P.PosSemidef`, `P ≠ 0`, `G.PosDef`,
and `∀ k, 0 ≤ rho k G`, then `0 < R G`. -/
theorem glt_quad_pos {m q_cnt p_cnt : ℕ} (R : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (rho : Fin m → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (lam : Fin m → Fin m → ℝ)
    (u_q v_q : Fin q_cnt → Fin 3 → ℝ) (c : Fin q_cnt → ℝ)
    (l : Fin p_cnt → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (d : Fin p_cnt → ℝ)
    (t : ℝ) (P G : Matrix (Fin 3) (Fin 3) ℝ)
    (hlam : ∀ j k : Fin m, 0 ≤ lam j k)
    (hc : ∀ q : Fin q_cnt, 0 ≤ c q)
    (hd : ∀ p : Fin p_cnt, 0 ≤ d p)
    (ht : 0 < t)
    (hP : P.PosSemidef) (hPne : P ≠ 0)
    (hid : R G =
      (∑ j : Fin m, ∑ k : Fin m, lam j k * rho j G * rho k G) +
      (∑ q : Fin q_cnt, c q * minor2 G (u_q q) (v_q q)) +
      (∑ p : Fin p_cnt, d p * (l p G) ^ 2) +
      t * (pairM P G) ^ 2)
    (hG : G.PosDef) (hrho : ∀ k : Fin m, 0 ≤ rho k G) :
    0 < R G := by
  rw [hid]
  have h1 : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, lam j k * rho j G * rho k G :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (hlam j k) (hrho j)) (hrho k)
  have h2 : 0 ≤ ∑ q : Fin q_cnt, c q * minor2 G (u_q q) (v_q q) :=
    Finset.sum_nonneg fun q _ => mul_nonneg (hc q) (minor2_nonneg_of_posDef hG _ _)
  have h3 : 0 ≤ ∑ p : Fin p_cnt, d p * (l p G) ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hd p) (sq_nonneg _)
  have h4 : 0 < t * (pairM P G) ^ 2 :=
    mul_pos ht (sq_pos_of_pos (pairM_pos_of_posSemidef_posDef hP hPne hG))
  linarith

/-- **Type-24 quadratic Q-GLT leaf (`isRupert_of_qglt_fac24`):**
Combines `glt_quad_pos` with `FrameMotionRows.isRupert_of_frameLexTilt_fac24` for
`σ = S (frameGramMatrix x)` and `τ = T (frameGramMatrix x)`. -/
theorem isRupert_of_qglt_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u v₁ v₂ : Fin 3 → ℝ)
    (S T : Matrix (Fin 3) (Fin 3) ℝ → Fin 3 → ℝ)
    {r_cnt m q_cnt p_cnt : ℕ} (rows : Fin r_cnt → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (rho : Fin m → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (lam : Fin r_cnt → Fin m → Fin m → ℝ)
    (u_q v_q : Fin r_cnt → Fin q_cnt → Fin 3 → ℝ) (c : Fin r_cnt → Fin q_cnt → ℝ)
    (l : Fin r_cnt → Fin p_cnt → Matrix (Fin 3) (Fin 3) ℝ → ℝ) (d : Fin r_cnt → Fin p_cnt → ℝ)
    (t : Fin r_cnt → ℝ) (P : Fin r_cnt → Matrix (Fin 3) (Fin 3) ℝ)
    (hlam : ∀ r j k, 0 ≤ lam r j k)
    (hc : ∀ r q, 0 ≤ c r q)
    (hd : ∀ r p, 0 ≤ d r p)
    (ht : ∀ r, 0 < t r)
    (hP : ∀ r, (P r).PosSemidef) (hPne : ∀ r, P r ≠ 0)
    (hid : ∀ r, rimRow (frameGram x 1 0 2 6) (S (frameGramMatrix x)) (T (frameGramMatrix x))
        (rows r).1 (rows r).2 =
      (∑ j : Fin m, ∑ k : Fin m, lam r j k * rho j (frameGramMatrix x) * rho k (frameGramMatrix x)) +
      (∑ q : Fin q_cnt, c r q * minor2 (frameGramMatrix x) (u_q r q) (v_q r q)) +
      (∑ p : Fin p_cnt, d r p * (l r p (frameGramMatrix x)) ^ 2) +
      t r * (pairM (P r) (frameGramMatrix x)) ^ 2)
    (hrho : ∀ k, 0 ≤ rho k (frameGramMatrix x))
    (hcert : (∀ r : Fin r_cnt, 0 < rimRow (frameGram x 1 0 2 6) (S (frameGramMatrix x))
        (T (frameGramMatrix x)) (rows r).1 (rows r).2) →
      ∀ i : Fin 7, FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6)
        u v₁ v₂ (S (frameGramMatrix x)) (T (frameGramMatrix x)) (frameY x 1 0 2 6 i)) :
    IsRupert (univ.image x) := by
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by
    have T24 := type24OfFac F
    have hdet : (frameE x 1 0 2 6).det = det24 x := by
      rw [det24, vol3]
      simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
      ring
    rw [hdet]; exact T24.det_ne
  have hGpd : (frameGramMatrix x).PosDef := frameGramMatrix_posDef hE
  have hpos : ∀ r : Fin r_cnt, 0 < rimRow (frameGram x 1 0 2 6) (S (frameGramMatrix x))
      (T (frameGramMatrix x)) (rows r).1 (rows r).2 := by
    intro r
    exact glt_quad_pos
      (fun G => rimRow (fun a b => G a b) (S G) (T G) (rows r).1 (rows r).2)
      rho (lam r) (u_q r) (v_q r) (c r) (l r) (d r) (t r) (P r) (frameGramMatrix x)
      (hlam r) (hc r) (hd r) (ht r) (hP r) (hPne r) (hid r) hGpd hrho
  exact isRupert_of_frameLexTilt_fac24 F u v₁ v₂ (S (frameGramMatrix x)) (T (frameGramMatrix x))
    (hcert hpos)

/-! ### 4. Satisfiability of `glt_linear_pos` -/

/-- Tiny explicit instantiation of `glt_linear_pos`:
`G = 1`, `P = e₀ e₀ᵀ` (nonzero PSD), `ρ₀(G) = 1 - G 0 1`, `λ₀ = 2`,
`R(G) = 2 * (1 - G 0 1) + G 0 0 > 0`. -/
example : 0 < (2 * (1 - (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1) + (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0) := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := 1
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  let rho : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun _ M => 1 - M 0 1
  let lam : Fin 1 → ℝ := fun _ => 2
  let R : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun M => 2 * (1 - M 0 1) + M 0 0
  refine glt_linear_pos R rho lam P G (fun _ => by norm_num) ?_ ?_ ?_ Matrix.PosDef.one
    (fun _ => by norm_num [rho, G])
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext a b; fin_cases a <;> fin_cases b <;> simp [P]
    · intro w
      simp only [star_trivial, dotProduct, mulVec, P, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_nonneg (w 0)]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [P] at h00
  · dsimp only [R, pairM, P, lam, rho]
    simp [Fin.sum_univ_three]

end Minimality.GLTLeaf
