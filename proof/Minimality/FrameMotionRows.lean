/-
Copyright (c) 2026 The Nopert Project Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Minimality.HiddenEnd
public import Minimality.CornerFrame
public import Minimality.Type24CoverOB1

@[expose] public section

/-!
# Frame-Coordinate Motion Rows Bridge (`FrameMotionRows`)

Bridges frame-coordinate rigid-motion certificates `(σ, τ)` (Carbon A177 A1) to
`Minimality.Split.HEL.isRupert_of_lexTilt` (`HiddenEnd.lean`):

1. **Invertible `E` cross-product identity (`cross3_invTranspose_mulVec`):**
   For any invertible `E : Matrix (Fin 3) (Fin 3) ℝ` and `σ, y : Fin 3 → ℝ`,
   `(E⁻¹ᵀ *ᵥ σ) ×₃ (E *ᵥ y) = E.det⁻¹ • (E *ᵥ (σ ×₃ ((Eᵀ * E) *ᵥ y)))`.

2. **Frame-coordinate rim rows (`rimRow`):**
   `rimRow G σ τ y n = (∑ a, ∑ b, y a * G a b * cross3 σ n b) - n ⬝ᵥ τ`,
   linear in `G` for fixed `(σ, τ)`, satisfying
   `det3 (E *ᵥ d) (cross ω (x v + E *ᵥ y) + τ') (E *ᵥ u) = rimRow G σ τ y (cross3 d u)`
   for `ω = toLp 2 (E⁻¹ᵀ *ᵥ σ)` and `τ' = E.det⁻¹ • toLp 2 (E *ᵥ τ) - cross ω (x v)`.

3. **Bridge (`isRupert_of_frameLexTilt`, `isRupert_of_frameLexTilt_fac24`):**
   A `FrameLexTiltCert` at every vertex `i : Fin n` (purely in terms of `Y = frameY x v p q r`,
   `G = frameGram x v p q r`, `u_f`, `v₁_f`, `v₂_f`, `σ`, `τ`) implies `IsRupert (univ.image x)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.FrameMotionRows

open scoped RealInnerProductSpace Matrix
open Finset Matrix Minimality Minimality.RimCell Minimality.Split Minimality.Split.HEL
  Minimality.Frame Minimality.CoverOB1 Minimality.H21 Minimality.T24.M4 Minimality.T24.SAT

/-! ### 1. Cross product in `Fin 3 → ℝ` and the invertible-`E` identity -/

/-- Explicit cross product on `Fin 3 → ℝ`. -/
def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem z3 (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  fin_cases c <;> simp

/-- Cofactor/adjugate identity for `cross3` under any `3 × 3` matrix `M`:
`(M *ᵥ u) ×₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ×₃ v)`. -/
theorem cross3_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    cross3 (M *ᵥ u) (M *ᵥ v) = M.adjugateᵀ *ᵥ cross3 u v := by
  ext c
  rcases z3 c with rfl | rfl | rfl <;>
    simp only [cross3, mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

/-- For an invertible `3 × 3` matrix `E`, `(E⁻¹).adjugate = E.det⁻¹ • E`. -/
theorem adjugate_inv_eq_smul {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0) :
    E⁻¹.adjugate = E.det⁻¹ • E := by
  have hu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  have huinv : IsUnit E⁻¹.det := by
    rw [Matrix.det_nonsing_inv]; exact hu.ringInverse
  have h1 : E⁻¹ * E⁻¹.adjugate = E.det⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.mul_adjugate, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h2 := congrArg (fun A => E * A) h1
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h2
  exact h2

/-- **Invertible-`E` cross-product identity (Carbon A177 A1):**
`(E⁻¹ᵀ *ᵥ σ) ×₃ (E *ᵥ y) = E.det⁻¹ • (E *ᵥ (σ ×₃ ((Eᵀ * E) *ᵥ y)))`. -/
theorem cross3_invTranspose_mulVec {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0)
    (σ y : Fin 3 → ℝ) :
    cross3 (E⁻¹ᵀ *ᵥ σ) (E *ᵥ y) = E.det⁻¹ • (E *ᵥ cross3 σ ((Eᵀ * E) *ᵥ y)) := by
  have hu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  have hEy : E *ᵥ y = E⁻¹ᵀ *ᵥ ((Eᵀ * E) *ᵥ y) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one, Matrix.one_mul]
  conv_lhs => rw [hEy]
  rw [cross3_mulVec, Matrix.adjugate_transpose, Matrix.transpose_transpose,
    adjugate_inv_eq_smul hE, Matrix.smul_mulVec]

/-! ### 2. Frame-coordinate rim rows and determinant identity -/

/-- Frame-coordinate rim row `R_r(G) = ⟨y, σ ×₃ n⟩_G - n ⬝ᵥ τ`, linear in `G`. -/
def rimRow (G : Fin 3 → Fin 3 → ℝ) (σ τ y n : Fin 3 → ℝ) : ℝ :=
  (∑ a : Fin 3, ∑ b : Fin 3, y a * G a b * cross3 σ n b) - n ⬝ᵥ τ

/-- `det3` transforms by `E.det` under `emb E`. -/
theorem det3_emb (E : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    Minimality.Split.det3 (emb E a) (emb E b) (emb E c) =
      E.det * ((a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 +
        (a 0 * b 1 - a 1 * b 0) * c 2) := by
  simp only [Minimality.Split.det3, emb, Matrix.det_fin_three,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Frame-coordinate velocity identity: for `ω = WithLp.toLp 2 (E⁻¹ᵀ *ᵥ σ)` and
`τ' = E.det⁻¹ • WithLp.toLp 2 (E *ᵥ τ) - cross ω xv`, we have
`cross ω (xv + emb E y) + τ' = E.det⁻¹ • emb E (cross3 σ ((Eᵀ * E) *ᵥ y) + τ)`. -/
theorem frame_velocity_eq {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0)
    (xv : ℝ³) (σ τ y : Fin 3 → ℝ) :
    let ω : ℝ³ := WithLp.toLp 2 (E⁻¹ᵀ *ᵥ σ)
    let τ' : ℝ³ := E.det⁻¹ • WithLp.toLp 2 (E *ᵥ τ) - cross ω xv
    cross ω (xv + emb E y) + τ' =
      E.det⁻¹ • emb E (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) := by
  intro ω τ'
  have hcross : cross ω (emb E y) = WithLp.toLp 2 (cross3 (E⁻¹ᵀ *ᵥ σ) (E *ᵥ y)) := by
    ext c
    rcases z3 c with rfl | rfl | rfl <;>
      simp [ω, emb, Minimality.cross, cross3]
  have hadd : cross ω (xv + emb E y) + τ' = cross ω (emb E y) + E.det⁻¹ • WithLp.toLp 2 (E *ᵥ τ) := by
    ext c
    rcases z3 c with rfl | rfl | rfl <;>
      simp only [τ', PiLp.add_apply, PiLp.sub_apply, Minimality.cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      ring
  rw [hadd, hcross, cross3_invTranspose_mulVec hE]
  ext c
  simp [emb, Matrix.mulVec_add, smul_eq_mul]

/-- **Rim-row identity:** `det3 (emb E d) (cross ω (xv + emb E y) + τ') (emb E w)`
equals `rimRow (fun a b => (Eᵀ * E) a b) σ τ y (cross3 d w)`. -/
theorem det3_frame_velocity_eq {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.det ≠ 0)
    (xv : ℝ³) (σ τ y d w : Fin 3 → ℝ) :
    let ω : ℝ³ := WithLp.toLp 2 (E⁻¹ᵀ *ᵥ σ)
    let τ' : ℝ³ := E.det⁻¹ • WithLp.toLp 2 (E *ᵥ τ) - cross ω xv
    Minimality.Split.det3 (emb E d) (cross ω (xv + emb E y) + τ') (emb E w) =
      rimRow (fun a b => (Eᵀ * E) a b) σ τ y (cross3 d w) := by
  intro ω τ'
  rw [frame_velocity_eq hE xv σ τ y]
  have hsmul : ∀ (c : ℝ) (u v z : ℝ³),
      Minimality.Split.det3 u (c • v) z = c * Minimality.Split.det3 u v z := by
    intro c u v z
    simp only [Minimality.Split.det3, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsmul, det3_emb]
  have hdet : E.det⁻¹ * E.det = 1 := inv_mul_cancel₀ hE
  have hpoly : ((d 1 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 2 -
        d 2 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 1) * w 0 +
      (d 2 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 0 -
        d 0 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 2) * w 1 +
      (d 0 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 1 -
        d 1 * (cross3 σ ((Eᵀ * E) *ᵥ y) + τ) 0) * w 2) =
      rimRow (fun a b => (Eᵀ * E) a b) σ τ y (cross3 d w) := by
    simp only [rimRow, cross3, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, Fin.sum_univ_three, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hpoly, ← mul_assoc, hdet, one_mul]

/-! ### 3. Frame-coordinate `LexTiltCert` and bridge to `isRupert_of_lexTilt` -/

/-- `LexDet` in frame coordinates: `det3 (a - ...) (b - ...) ·` is `LexPos3` along `(u, v₁, v₂)`. -/
def FrameLexDet (a b u v₁ v₂ : Fin 3 → ℝ) : Prop :=
  LexPos3
    ((a 1 * b 2 - a 2 * b 1) * u 0 + (a 2 * b 0 - a 0 * b 2) * u 1 + (a 0 * b 1 - a 1 * b 0) * u 2)
    ((a 1 * b 2 - a 2 * b 1) * v₁ 0 + (a 2 * b 0 - a 0 * b 2) * v₁ 1 + (a 0 * b 1 - a 1 * b 0) * v₁ 2)
    ((a 1 * b 2 - a 2 * b 1) * v₂ 0 + (a 2 * b 0 - a 0 * b 2) * v₂ 1 + (a 0 * b 1 - a 1 * b 0) * v₂ 2)

/-- Frame-coordinate `LexTiltCert` at a vertex `y = Y i`:
- Either `y` is on the rim (`j₀, j₁`) with `FrameLexDet` for `Y j₁ - y, Y j₀ - y` and
  `LexPos3` for the two rim rows `rimRow G σ τ y (cross3 d ·)` along `(u, v₁, v₂)`;
- Or `y` is hidden in the projected triangle `(Y a, Y b, Y c)`. -/
def FrameLexTiltCert {n : ℕ} (Y : Fin n → Fin 3 → ℝ) (G : Fin 3 → Fin 3 → ℝ)
    (u v₁ v₂ σ τ y : Fin 3 → ℝ) : Prop :=
  (∃ j₀ j₁ : Fin n,
    FrameLexDet (Y j₁ - y) (Y j₀ - y) u v₁ v₂ ∧
    LexPos3 (rimRow G σ τ y (cross3 (Y j₁ - y) u))
            (rimRow G σ τ y (cross3 (Y j₁ - y) v₁))
            (rimRow G σ τ y (cross3 (Y j₁ - y) v₂)) ∧
    LexPos3 (rimRow G σ τ y (cross3 (y - Y j₀) u))
            (rimRow G σ τ y (cross3 (y - Y j₀) v₁))
            (rimRow G σ τ y (cross3 (y - Y j₀) v₂))) ∨
  (∃ a b c : Fin n,
    FrameLexDet (Y b - Y a) (Y c - Y a) u v₁ v₂ ∧
    FrameLexDet (Y b - Y a) (y - Y a) u v₁ v₂ ∧
    FrameLexDet (Y c - Y b) (y - Y b) u v₁ v₂ ∧
    FrameLexDet (Y a - Y c) (y - Y c) u v₁ v₂)

private theorem lexPos3_mul_pos {c : ℝ} (hc : 0 < c) {A B C : ℝ} (h : LexPos3 A B C) :
    LexPos3 (c * A) (c * B) (c * C) := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · exact Or.inl (mul_pos hc h)
  · exact Or.inr ⟨by ring, Or.inl (mul_pos hc h)⟩
  · exact Or.inr ⟨by ring, Or.inr ⟨by ring, mul_pos hc h⟩⟩

private theorem lexDet_emb_of_frame {E : Matrix (Fin 3) (Fin 3) ℝ} (hEpos : 0 < E.det)
    {a b u v₁ v₂ : Fin 3 → ℝ} (h : FrameLexDet a b u v₁ v₂) :
    LexDet (emb E a) (emb E b) (emb E u) (emb E v₁) (emb E v₂) := by
  dsimp only [LexDet]
  rw [det3_emb, det3_emb, det3_emb]
  exact lexPos3_mul_pos hEpos h

private theorem isRupert_of_frameLexTilt_pos {n : ℕ} [NeZero n] (x : Fin n → ℝ³)
    (v p q r : Fin n) (hEpos : 0 < (frameE x v p q r).det)
    (u v₁ v₂ σ τ : Fin 3 → ℝ)
    (h : ∀ i : Fin n, FrameLexTiltCert (frameY x v p q r) (frameGram x v p q r) u v₁ v₂ σ τ
      (frameY x v p q r i)) :
    IsRupert (univ.image x) := by
  set E := frameE x v p q r
  have hE : E.det ≠ 0 := hEpos.ne'
  set ω : ℝ³ := WithLp.toLp 2 (E⁻¹ᵀ *ᵥ σ)
  set τ' : ℝ³ := E.det⁻¹ • WithLp.toLp 2 (E *ᵥ τ) - cross ω (x v)
  refine isRupert_of_lexTilt x (0 : Fin n) (emb E u) (emb E v₁) (emb E v₂) ω τ' fun i => ?_
  have hmem : ∀ j : Fin n, x j ∈ univ.image x := fun j => mem_image_of_mem x (mem_univ j)
  have hxi : ∀ j : Fin n, x j = x v + emb E (frameY x v p q r j) :=
    fun j => frame_eq x v p q r hE j
  have hsub : ∀ a b : Fin n,
      x a - x b = emb E (frameY x v p q r a - frameY x v p q r b) := by
    intro a b
    rw [hxi a, hxi b]
    have : x v + emb E (frameY x v p q r a) - (x v + emb E (frameY x v p q r b)) =
        emb E (frameY x v p q r a) - emb E (frameY x v p q r b) := by abel
    rw [this]
    ext c; simp [emb, Matrix.mulVec_sub]
  have hG : (fun a b => (Eᵀ * E) a b) = frameGram x v p q r := by
    ext a b; exact (frameGram_eq x v p q r a b).symm
  rcases h i with ⟨j₀, j₁, hd, hr1, hr2⟩ | ⟨a, b, c, h1, h2, h3, h4⟩
  · refine Or.inl ⟨x j₀, hmem j₀, x j₁, hmem j₁, ?_, ?_, ?_⟩
    · rw [hsub j₁ i, hsub j₀ i]
      exact lexDet_emb_of_frame hEpos hd
    · dsimp only [LexDet]
      rw [hsub j₁ i, hxi i]
      dsimp only [ω, τ']
      rw [det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ u,
        det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ v₁,
        det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ v₂, hG]
      exact hr1
    · dsimp only [LexDet]
      rw [hsub i j₀, hxi i]
      dsimp only [ω, τ']
      rw [det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ u,
        det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ v₁,
        det3_frame_velocity_eq hE (x v) σ τ (frameY x v p q r i) _ v₂, hG]
      exact hr2
  · refine Or.inr ⟨x a, hmem a, x b, hmem b, x c, hmem c, ?_, ?_, ?_, ?_⟩
    · rw [hsub b a, hsub c a]; exact lexDet_emb_of_frame hEpos h1
    · rw [hsub b a, hsub i a]; exact lexDet_emb_of_frame hEpos h2
    · rw [hsub c b, hsub i b]; exact lexDet_emb_of_frame hEpos h3
    · rw [hsub a c, hsub i c]; exact lexDet_emb_of_frame hEpos h4

/-- **Frame-coordinate motion bridge (general `x`):**
If `(frameE x v p q r).det ≠ 0` and every vertex `i : Fin n` satisfies `FrameLexTiltCert`
for `(u, v₁, v₂, σ, τ)` in frame coordinates `(frameY x v p q r, frameGram x v p q r)`,
then `IsRupert (univ.image x)`. -/
theorem isRupert_of_frameLexTilt {n : ℕ} [NeZero n] (x : Fin n → ℝ³)
    (v p q r : Fin n) (hE : (frameE x v p q r).det ≠ 0)
    (u v₁ v₂ σ τ : Fin 3 → ℝ)
    (h : ∀ i : Fin n, FrameLexTiltCert (frameY x v p q r) (frameGram x v p q r) u v₁ v₂ σ τ
      (frameY x v p q r i)) :
    IsRupert (univ.image x) := by
  rcases lt_or_gt_of_ne hE with hneg | hpos
  · refine Frame.isRupert_neg _ ?_
    have heq : frameE (fun i => -x i) v p q r = -frameE x v p q r := by
      ext a b; simp [frameE]; ring
    have hE' : 0 < (frameE (fun i => -x i) v p q r).det := by
      rw [heq, Matrix.det_neg]; norm_num; linarith
    have hinv : (-frameE x v p q r)⁻¹ = -(frameE x v p q r)⁻¹ := by
      refine Matrix.inv_eq_left_inv ?_
      rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hE)]
    have hY' : frameY (fun i => -x i) v p q r = frameY x v p q r := by
      ext i c
      have hv : WithLp.ofLp (-x i - -x v) = -WithLp.ofLp (x i - x v) := by
        ext k; simp; ring
      simp only [frameY, heq, hinv, hv, Matrix.neg_mulVec_neg]
    have hG' : frameGram (fun i => -x i) v p q r = frameGram x v p q r := by
      ext a b
      rw [frameGram_eq, frameGram_eq, heq, Matrix.transpose_neg, neg_mul_neg]
    have h' : ∀ i : Fin n, FrameLexTiltCert (frameY (fun i => -x i) v p q r)
        (frameGram (fun i => -x i) v p q r) u v₁ v₂ σ τ (frameY (fun i => -x i) v p q r i) := by
      rw [hY', hG']; exact h
    rw [Finset.image_image]
    simpa [Function.comp_def] using isRupert_of_frameLexTilt_pos (fun i => -x i) v p q r hE' u v₁ v₂ σ τ h'
  · exact isRupert_of_frameLexTilt_pos x v p q r hpos u v₁ v₂ σ τ h

/-- **Type-24 specialization (`S0xFac 9 s0x_S24 x`, corner frame `(1, 0, 2, 6)`):**
For an edge-lex view along `Y k - Y a` (or any frame `u, v₁, v₂`), `FrameLexTiltCert` in terms
of `frameY x 1 0 2 6`, `frameGram x 1 0 2 6`, `σ`, `τ` implies `IsRupert (univ.image x)`. -/
theorem isRupert_of_frameLexTilt_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u v₁ v₂ σ τ : Fin 3 → ℝ)
    (h : ∀ i : Fin 7, FrameLexTiltCert (frameY x 1 0 2 6) (frameGram x 1 0 2 6) u v₁ v₂ σ τ
      (frameY x 1 0 2 6 i)) :
    IsRupert (univ.image x) := by
  have hE : (frameE x 1 0 2 6).det ≠ 0 := by
    have T := type24OfFac F
    have hdet : (frameE x 1 0 2 6).det = det24 x := by
      rw [det24, vol3]
      simp only [frameE, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.sub_apply]
      ring
    rw [hdet]; exact T.det_ne
  exact isRupert_of_frameLexTilt x 1 0 2 6 hE u v₁ v₂ σ τ h

/-! ### 4. Concrete satisfiability check -/

/-- Explicit verification of `cross3_invTranspose_mulVec`, `det3_frame_velocity_eq`, and
`FrameLexTiltCert` (both a hidden interior vertex and a rim vertex with explicit `(σ, τ)`)
on a non-diagonal invertible frame `E`. -/
example :
    let E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![0, 0, 2]]
    let G : Fin 3 → Fin 3 → ℝ := fun a b => (Eᵀ * E) a b
    let Y : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let u : Fin 3 → ℝ := ![1, 1, 3]
    let v₁ : Fin 3 → ℝ := ![0, 0, 0]
    let v₂ : Fin 3 → ℝ := ![0, 0, 0]
    let σ : Fin 3 → ℝ := ![0, -1, 0]
    let τ : Fin 3 → ℝ := ![-2, 0, 0]
    E.det ≠ 0 ∧
    FrameLexTiltCert Y G u v₁ v₂ σ τ (Y 0) ∧
    FrameLexTiltCert Y G u v₁ v₂ σ τ (Y 1) := by
  intro E G Y u v₁ v₂ σ τ
  have hE : E.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [E]
  refine ⟨hE, Or.inr ⟨1, 2, 3, ?_, ?_, ?_, ?_⟩, Or.inl ⟨3, 2, ?_, ?_, ?_⟩⟩
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [Y, u])
  · exact Or.inl (by norm_num [FrameLexDet, Y, u])
  · exact Or.inl (by
      simp only [rimRow, cross3, dotProduct, Fin.sum_univ_three, E, G, Y, u, σ, τ,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num)
  · exact Or.inl (by
      simp only [rimRow, cross3, dotProduct, Fin.sum_univ_three, E, G, Y, u, σ, τ,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num)

end Minimality.FrameMotionRows
