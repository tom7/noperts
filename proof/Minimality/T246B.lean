module

public import Minimality.T246M
public import Minimality.ChainAssembly
public import Minimality.FootView126

@[expose] public section

/-!
# t246b: bridge `T246M.t246m_lexAny` to the concrete t246.m view on `BoxL2 ∧ h126(5) < 1`

`bM x` is the covector with `⟪x 0 - x 1, b⟫ = e + f - 1`, `⟪x 2 - x 1, b⟫ = ⟪x 6 - x 1, b⟫ = -d`
(`(d, e, f) = Yf x 5`), i.e. `b = Σ coef_a E_a` with `G coef = (e+f-1, -d, -d)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix

namespace Minimality.T246B

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView126 Minimality.ChainAssembly Minimality.T246M
  Minimality.T24.Sym Minimality.Frame Minimality.CoverOB1
  Minimality.H24K.SAT Minimality.TailK1aClose

variable {x : Fin 7 → ℝ³}

/-! ### pure algebra -/


theorem b0_pos {g i j k X Y d e f B0 B1 B2 mu h : ℝ}
    (hR0 : g * B0 - i * B1 - j * B2 = -(e + f - 1))
    (hR1 : -i * B0 + X * B1 - k * B2 = d) (hR2 : -j * B0 - k * B1 + Y * B2 = d)
    (hdet : 0 < g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X))
    (hM : 0 < X * Y - k ^ 2) (hmu : mu * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j)
    (hh : h = (e + f) - d * mu) (h1 : h < 1) : 0 < B0 := by
  have key : (g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X)) * B0 =
      (X * Y - k ^ 2) * (1 - h) := by
    rw [hh]
    linear_combination (X * Y - k ^ 2) * hR0 + (i * Y + j * k) * hR1 + (i * k + j * X) * hR2
      - d * hmu
  have : 0 < (g * (X * Y - k ^ 2) - i * (i * Y + j * k) - j * (i * k + j * X)) * B0 := by
    rw [key]; exact mul_pos hM (by linarith)
  exact pos_of_mul_pos_right this hdet.le

/-- Instance (A605 sec. 3: `G = diag(2,1,2)`, `(d,e,f) = (9/10,3/5,1/10)`). -/
example : (0 : ℝ) < 3 / 20 :=
  b0_pos (g := 2) (i := 0) (j := 0) (k := 0) (X := 1) (Y := 2) (d := 9 / 10) (e := 3 / 5)
    (f := 1 / 10) (B0 := 3 / 20) (B1 := 9 / 10) (B2 := 9 / 20) (mu := 0) (h := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### frame vectors and the covector `bM` -/

/-- `α₀ E₀ + α₁ E₁ + α₂ E₂` with `E₀ = x 0 - x 1`, `E₁ = x 2 - x 1`, `E₂ = x 6 - x 1`. -/
noncomputable def vec (x : Fin 7 → ℝ³) (α : Fin 3 → ℝ) : ℝ³ :=
  α 0 • (x 0 - x 1) + α 1 • (x 2 - x 1) + α 2 • (x 6 - x 1)

/-- The right side `(e + f - 1, -d, -d)` with `(d, e, f) = Yf x 5`. -/
noncomputable def cvec (x : Fin 7 → ℝ³) : Fin 3 → ℝ :=
  ![Yf x 5 1 + Yf x 5 2 - 1, -Yf x 5 0, -Yf x 5 0]

/-- Frame coefficients `G⁻¹ c`. -/
noncomputable def coefB (x : Fin 7 → ℝ³) : Fin 3 → ℝ := (Gm x)⁻¹ *ᵥ cvec x

/-- **The t246.m covector** (normal of the plane `x2 x5 x6`, `⟪x 0 - x 1, b⟫ = e + f - 1`,
`⟪x 2 - x 1, b⟫ = ⟪x 6 - x 1, b⟫ = -d`). -/
noncomputable def bM (x : Fin 7 → ℝ³) : ℝ³ := vec x (coefB x)

private theorem gm_eq_EtE (x : Fin 7 → ℝ³) : (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 = Gm x := by
  ext a b
  simp [Gm, frameGram, Matrix.mul_apply, Fin.sum_univ_three, frameE, PiLp.inner_apply]
  ring

private theorem det_gm_pos (F : S0xFac 9 s0x_S24 x) : 0 < (Gm x).det := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  rw [← gm_eq_EtE, Matrix.det_mul, Matrix.det_transpose]
  exact mul_self_pos.2 hE

theorem gm_coef (F : S0xFac 9 s0x_S24 x) : Gm x *ᵥ coefB x = cvec x := by
  have hu : IsUnit (Gm x).det := isUnit_iff_ne_zero.2 (det_gm_pos F).ne'
  rw [coefB, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

private theorem gm_symm' (x : Fin 7 → ℝ³) :
    Gm x 1 0 = Gm x 0 1 ∧ Gm x 2 0 = Gm x 0 2 ∧ Gm x 2 1 = Gm x 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 1) 0).symm
  · simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 0).symm
  · simpa [Gm] using (congr_fun (congr_fun (Minimality.TailK2Close.Gm_symm x) 2) 1).symm

/-- `⟪E_a, vec α⟫ = (G α)_a`. -/
private theorem inner_vec (x : Fin 7 → ℝ³) (α : Fin 3 → ℝ) :
    ⟪x 0 - x 1, vec x α⟫ = Gm x 0 0 * α 0 + Gm x 0 1 * α 1 + Gm x 0 2 * α 2 ∧
    ⟪x 2 - x 1, vec x α⟫ = Gm x 1 0 * α 0 + Gm x 1 1 * α 1 + Gm x 1 2 * α 2 ∧
    ⟪x 6 - x 1, vec x α⟫ = Gm x 2 0 * α 0 + Gm x 2 1 * α 1 + Gm x 2 2 * α 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [vec, inner_add_right, real_inner_smul_right]
    simp [Gm, frameGram]
    ring

theorem inner_bM (F : S0xFac 9 s0x_S24 x) :
    ⟪x 0 - x 1, bM x⟫ = Yf x 5 1 + Yf x 5 2 - 1 ∧ ⟪x 2 - x 1, bM x⟫ = -Yf x 5 0 ∧
      ⟪x 6 - x 1, bM x⟫ = -Yf x 5 0 := by
  have h := gm_coef F
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cvec] at h0 h1 h2
  obtain ⟨a, b, c⟩ := inner_vec x (coefB x)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · rw [bM, a]; simpa using h0
  · rw [bM, b]; simpa using h1
  · rw [bM, c]; simpa using h2

/-- Heights relative to `x 1`: `⟪x v - x 1, b⟫ = Σ obl_c(v) u_c`. -/
theorem height_bM (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    ⟪x v - x 6, bM x⟫ = oblX0 x v * (Yf x 5 1 + Yf x 5 2 - 1) + oblX2 x v * (-Yf x 5 0) +
      oblX6 x v * (-Yf x 5 0) - (-Yf x 5 0) := by
  obtain ⟨u0, u1, u2⟩ := inner_bM F
  have e : x v - x 6 = (x v - x 1) - (x 6 - x 1) := by abel
  rw [e, inner_sub_left, T24.M4.inner_rep F v, u0, u1, u2]

/-! ### facet pairings -/

private theorem inner_vec_N (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α : Fin 3 → ℝ) :
    ⟪F.N t, vec x α⟫ = α 0 * (F.f t (x 0) - F.f t (x 1)) + α 1 * (F.f t (x 2) - F.f t (x 1)) +
      α 2 * (F.f t (x 6) - F.f t (x 1)) := by
  simp only [vec, inner_add_right, real_inner_smul_right, F.hN]

/-- Facet 7: `⟪N7, vec α⟫ = m (-ω3 α₀ + α₁ + α₂)`, `m = -f7(x 1) > 0`. -/
theorem pair7 (F : S0xFac 9 s0x_S24 x) (α : Fin 3 → ℝ) :
    ⟪F.N 7, vec x α⟫ = (-F.f 7 (x 1)) * (-omega3 x * α 0 + α 1 + α 2) ∧ 0 < -F.f 7 (x 1) := by
  have T := T24.M4.type24OfFac F
  have hm : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have z2 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have z6 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have z3 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have e := T24.M4.fac_eval F 7 3
  rw [z3, z2, z6] at e
  have e3 := T24.M4.eq3 F
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have key : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have : oblX0 x 3 * (F.f 7 (x 0) - F.f 7 (x 1) - omega3 x * F.f 7 (x 1)) = 0 := by
      linear_combination (-1 : ℝ) * e + F.f 7 (x 1) * e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  refine ⟨?_, by linarith⟩
  rw [inner_vec_N, z2, z6, key]; ring

private theorem pair_zero3 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α : Fin 3 → ℝ)
    (z0 : F.f t (x 0) = 0) (z1 : F.f t (x 1) = 0) (z2 : F.f t (x 2) = 0) :
    ⟪F.N t, vec x α⟫ = α 2 * F.f t (x 6) := by
  rw [inner_vec_N, z0, z1, z2]; ring

private theorem pair_zero1 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α : Fin 3 → ℝ)
    (z0 : F.f t (x 0) = 0) (z1 : F.f t (x 1) = 0) (z6 : F.f t (x 6) = 0) :
    ⟪F.N t, vec x α⟫ = α 1 * F.f t (x 2) := by
  rw [inner_vec_N, z0, z1, z6]; ring

private theorem pair_zero0 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (α : Fin 3 → ℝ)
    (z1 : F.f t (x 1) = 0) (z2 : F.f t (x 2) = 0) (z6 : F.f t (x 6) = 0) :
    ⟪F.N t, vec x α⟫ = α 0 * F.f t (x 0) := by
  rw [inner_vec_N, z6, z1, z2]; ring

/-! ### the closing theorem -/

/-- Frame-level data of `bM` in the `B = -coef` variables. -/
theorem rows_bM (F : S0xFac 9 s0x_S24 x) :
    Gm x 0 0 * (-coefB x 0) - (-Gm x 0 1) * (-coefB x 1) - (-Gm x 0 2) * (-coefB x 2) =
        -(Yf x 5 1 + Yf x 5 2 - 1) ∧
    -(-Gm x 0 1) * (-coefB x 0) + Gm x 1 1 * (-coefB x 1) - (-Gm x 1 2) * (-coefB x 2) = Yf x 5 0 ∧
    -(-Gm x 0 2) * (-coefB x 0) - (-Gm x 1 2) * (-coefB x 1) + Gm x 2 2 * (-coefB x 2) = Yf x 5 0 := by
  obtain ⟨s01, s02, s12⟩ := gm_symm' x
  have h := gm_coef F
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cvec] at h0 h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  simp only [s01, s02, s12] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> [linarith; linarith; linarith]

theorem t246m_close (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hC : CbarIn x) (hbox : BoxL2 x F)
    (hh : h126 x 5 < 1) (hj : -Gm x 0 2 ≤ Gm x 1 1 - Gm x 0 1 - Gm x 1 2)
    (f6 : ⟪F.N 6, bM x⟫ < 0) (t4 : ⟪x 4 - x 6, bM x⟫ ≠ 0)
    (n2 : ⟪F.N 2, bM x⟫ ≠ 0) (n3 : ⟪F.N 3, bM x⟫ ≠ 0) (n4 : ⟪F.N 4, bM x⟫ ≠ 0)
    (n8 : ⟪F.N 8, bM x⟫ ≠ 0) :
    Gen.LexAny (sym24 F) ∨ T246mBad (sym24 F) (bM x) := by
  have T := T24.M4.type24OfFac F
  obtain ⟨y0, y1, y2⟩ := yf_obl F 5
  obtain ⟨u0, u1, u2⟩ := inner_bM F
  obtain ⟨R0, R1, R2⟩ := rows_bM F
  obtain ⟨hA, hB, hM, -⟩ := v126_pos_of_ob1 F hO
  have hd : 0 < Yf x 5 0 := by rw [y0]; exact T.X0_pos (v := 5) (by decide)
  have hf : 0 < Yf x 5 2 := by rw [y2]; exact T.X6_pos (v := 5) (by decide)
  have hp : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hi : 0 ≤ -Gm x 0 1 := by have := hO.1; simp [Gm, frameGram] at this ⊢; linarith
  have hjj : 0 ≤ -Gm x 0 2 := by have := hO.2.1; simp [Gm, frameGram] at this ⊢; linarith
  have hk : 0 ≤ -Gm x 1 2 := by have := hO.2.2; simp [Gm, frameGram] at this ⊢; linarith
  have hM' : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by
    have : M00_126 x = Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by unfold M00_126; ring
    rw [← this]; exact hM
  have hYk : 0 < Gm x 2 2 - Gm x 1 2 := hA
  have hXk : 0 < Gm x 1 1 - Gm x 1 2 := hB
  have hX0 : 0 ≤ Gm x 1 1 := by
    simp [Gm, frameGram]
  have hX : 0 < Gm x 1 1 := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hM'; linarith only [sq_nonneg (-Gm x 1 2), hM']
  have hdet : 0 < Gm x 0 0 * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) -
      (-Gm x 0 1) * ((-Gm x 0 1) * Gm x 2 2 + (-Gm x 0 2) * (-Gm x 1 2)) -
      (-Gm x 0 2) * ((-Gm x 0 1) * (-Gm x 1 2) + (-Gm x 0 2) * Gm x 1 1) := by
    obtain ⟨s01, s02, s12⟩ := gm_symm' x
    have := det_gm_pos F
    rw [Matrix.det_fin_three, s01, s02, s12] at this
    linarith
  have hmu : mu126 x * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) =
      (Gm x 2 2 - Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 - Gm x 1 2) * (-Gm x 0 2) := by
    have h1 : M00_126 x = Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by unfold M00_126; ring
    rw [← h1, mu126, div_mul_cancel₀ _ hM.ne']; unfold A126 B126; ring
  have hh' : h126 x 5 = (Yf x 5 1 + Yf x 5 2) - Yf x 5 0 * mu126 x := h126_eq F hM.ne' 5
  have hB0 : 0 < -coefB x 0 :=
    b0_pos R0 R1 R2 hdet hM' hmu hh' hh
  obtain ⟨hB1, hB2⟩ := b1b2_pos R1 R2 hd hi hjj hk hM' (by linarith) (by linarith) hB0
  -- BoxL2.2
  have hV : V012 x = vec x ![Gm x 1 1 - Gm x 0 1, Gm x 0 0 - Gm x 0 1, 0] := by
    simp [vec, V012_eq]
  have hbox2 : omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1 := by
    have h7 := hbox.2
    obtain ⟨e7, hm⟩ := pair7 F ![Gm x 1 1 - Gm x 0 1, Gm x 0 0 - Gm x 0 1, 0]
    rw [hV, e7] at h7
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h7
    have := pos_of_mul_pos_right h7 hm.le
    linarith
  have e5 := T24.M4.eq5 F
  have hpos : 0 < Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1 := by
    have h5 : 0 < omega5 x := hC.2.2.1
    rw [y0, y1, y2]; rw [y2] at hf
    linarith only [mul_pos h5 hf, hf, e5, h5]
  have hN7 : 0 < -coefB x 1 + -coefB x 2 - omega3 x * -coefB x 0 := by
    have := n7_neg (o3 := omega3 x) R0 R1 (by linarith) hpos (by linarith) hB0 hB2 (by linarith)
    exact this
  -- the t246m hypotheses
  have hb5 : ⟪x 5 - x 6, bM x⟫ = 0 := by
    have := height_bM F 5
    rw [this, y0, y1, y2]; ring
  have hb2 : ⟪x 2 - x 6, bM x⟫ = 0 := by
    have e : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_left, u1, u2]; ring
  have h0 : 0 < ⟪x 0 - x 6, bM x⟫ := by
    have e : x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) := by abel
    rw [e, inner_sub_left, u0, u2]; linarith
  have h1 : 0 < ⟪x 1 - x 6, bM x⟫ := by
    have e : x 1 - x 6 = -(x 6 - x 1) := by abel
    rw [e, inner_neg_left, u2]; linarith
  have h3 : ⟪x 3 - x 6, bM x⟫ < 0 := by
    have := height_bM F 3
    have e3 := T24.M4.eq3 F
    have l := T.lt236 (v := 5) (by decide)
    rw [this, y0, y1, y2] at *
    nlinarith only [mul_pos hp hd, hd, e3, hp, l]
  have f0 : 0 < ⟪F.N 0, bM x⟫ := by
    rw [bM, pair_zero3 F 0 _ (F.zero 0 0 (by decide)) (F.zero 0 1 (by decide)) (F.zero 0 2 (by decide))]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 0 6 (by decide))
  have f1 : 0 < ⟪F.N 1, bM x⟫ := by
    rw [bM, pair_zero1 F 1 _ (F.zero 1 0 (by decide)) (F.zero 1 1 (by decide)) (F.zero 1 6 (by decide))]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 1 2 (by decide))
  have f5 : 0 < ⟪F.N 5, bM x⟫ := by
    rw [bM, pair_zero0 F 5 _ (F.zero 5 1 (by decide)) (F.zero 5 2 (by decide)) (F.zero 5 6 (by decide))]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 5 0 (by decide))
  have f7 : ⟪F.N 7, bM x⟫ < 0 := by
    obtain ⟨e7, hm⟩ := pair7 F (coefB x)
    rw [bM, e7]
    exact mul_neg_of_pos_of_neg hm (by linarith)
  exact t246m_lexAny F (bM x) hb5 hb2 h0 h1 h3 t4 f0 f1 f5 f6 f7 n2 n3 n4 n8
