module

public import Minimality.TriView146
public import Minimality.ResidueRT246
public import Minimality.TailR0E1Pos

@[expose] public section

/-!
# ResidueRT146b: A296 identities (M1), (M4) and Theorem 1 (`236` down at T146)

Formalizes the exact degree-2 ring identities (M1) and (M4) and Theorem 1 from A296 in the
`frame_facing` / `Dapex` / `wv0..wv2` frame of `ResidueRT246` and `TriView146`.

Note on `E1 ≤ 0`: in A296 §1, `X_E1 = (B + c - 1) * M00 - a * M01 - a * M02 ≥ 0` is the `E1 ≤ 0`
condition at the T246 view (`⟪F.N 5, b_246⟫ ≤ 0`), which is strictly stronger than `0 ≤ wv0 x b`
(`⟪F.N 5, b_146⟫ ≤ 0`) at the T146 view itself. Theorem 1 (`t146_f236_down_of_XE1`) holds
unconditionally under `0 ≤ X_E1` (with `OB1`, `ChamR.l236_4`, and `016` facing `b`, i.e.
`⟪F.N 1, b⟫ > 0` / `wv1 x b < 0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.ResidueRT146b

open Minimality Minimality.H21 Minimality.T24.SAT Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailSplit Minimality.ResidueRWindow Minimality.T24.ResidueRows Minimality.RimCell
  Minimality.Frame Minimality.ResidueRT246 Minimality.TailR0E1Pos Minimality.TriView246

variable {x : Fin 7 → ℝ³}

/-- Frame Gram matrix `Gm x i j = ⟪e_i, e_j⟫`. -/
noncomputable abbrev g00 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 0
noncomputable abbrev g01 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 1
noncomputable abbrev g02 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 0 2
noncomputable abbrev g11 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 1 1
noncomputable abbrev g12 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 1 2
noncomputable abbrev g22 (x : Fin 7 → ℝ³) : ℝ := CoverOB1.frameGram x 1 0 2 6 2 2

/-- Adjugate entries of `G = frameGram x 1 0 2 6`. -/
noncomputable def M00 (x : Fin 7 → ℝ³) : ℝ := g11 x * g22 x - g12 x ^ 2
noncomputable def M01 (x : Fin 7 → ℝ³) : ℝ := g02 x * g12 x - g01 x * g22 x
noncomputable def M02 (x : Fin 7 → ℝ³) : ℝ := g01 x * g12 x - g02 x * g11 x

/-- The T246 `E1 ≤ 0` quantity `X_E1` from A296 §1. -/
noncomputable def X_E1 (x : Fin 7 → ℝ³) : ℝ :=
  (Yf x 4 1 + Yf x 4 2 - 1) * M00 x - Yf x 4 0 * M01 x - Yf x 4 0 * M02 x

/-- **A296 (M1):** at any view `b ⟂ x 6 - x 1`, `g02 * w0 + g12 * w1 + g22 * w2 = 0`. -/
theorem identity_M1 (x : Fin 7 → ℝ³) {b : ℝ³} (hb6 : ⟪x 6 - x 1, b⟫ = 0) :
    g02 x * wv0 x b + g12 x * wv1 x b + g22 x * wv2 x b = 0 := by
  have ff := frame_facing_N (x := x) b (x 6 - x 1)
  rw [hb6, mul_zero] at ff
  have hg02 : g02 x = ⟪x 6 - x 1, x 0 - x 1⟫ := by
    simp [g02, CoverOB1.frameGram, real_inner_comm]
  have hg12 : g12 x = ⟪x 6 - x 1, x 2 - x 1⟫ := by
    simp [g12, CoverOB1.frameGram, real_inner_comm]
  have hg22 : g22 x = ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [real_inner_self_eq_norm_sq]; simp [g22, CoverOB1.frameGram]
  rw [hg02, hg12, hg22]
  linarith

/-- **A296 (M4):** exact ring identity bounding `-o3 * g22 - g02` in terms of `X_E1`. -/
theorem identity_M4 (x : Fin 7 → ℝ³) (o3 : ℝ) :
    Yf x 4 0 * g11 x * (-o3 * g22 x - g02 x) =
      -(1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) * M00 x
        - Yf x 4 0 * o3 * g12 x ^ 2 - Yf x 4 0 * M01 x - X_E1 x
        - Yf x 4 0 * g01 x * g12 x := by
  unfold X_E1 M00 M01 M02
  ring

/-- `0 < g11 x`, `0 < g22 x`, and `0 < M00 x` from `S0xFac 9 s0x_S24 x`. -/
theorem gram26_pos (F : S0xFac 9 s0x_S24 x) :
    0 < g11 x ∧ 0 < g22 x ∧ 0 < M00 x := by
  have h21 : x 2 - x 1 ≠ 0 := by
    intro h0
    have h1 := F.neg 1 2 (by decide)
    have h2 : F.f 1 (x 2) - F.f 1 (x 1) = ⟪F.N 1, x 2 - x 1⟫ := (F.inner_sub 1 2 1).symm
    rw [F.zero 1 1 (by decide), h0, inner_zero_right] at h2
    linarith
  have h61 : x 6 - x 1 ≠ 0 := by
    intro h0
    have h1 := F.neg 0 6 (by decide)
    have h2 : F.f 0 (x 6) - F.f 0 (x 1) = ⟪F.N 0, x 6 - x 1⟫ := (F.inner_sub 0 6 1).symm
    rw [F.zero 0 1 (by decide), h0, inner_zero_right] at h2
    linarith
  have hg11 : 0 < g11 x := by
    have hp := real_inner_self_pos.2 h21
    rw [real_inner_self_eq_norm_sq] at hp
    simpa [g11, CoverOB1.frameGram] using hp
  have hg22 : 0 < g22 x := by
    have hp := real_inner_self_pos.2 h61
    rw [real_inner_self_eq_norm_sq] at hp
    simpa [g22, CoverOB1.frameGram] using hp
  have hM00 : 0 < M00 x := by
    have hcross : cross (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
      intro hc
      have k := bc246 (F.N 0) (F.N 1) (x 2 - x 1) (x 6 - x 1)
      rw [hc, inner_zero_right] at k
      simp only [F.inner_sub] at k
      rw [F.zero 0 1 (by decide), F.zero 0 2 (by decide),
        F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at k
      nlinarith [mul_pos_of_neg_of_neg (F.neg 0 6 (by decide)) (F.neg 1 2 (by decide))]
    have hpos := real_inner_self_pos.2 hcross
    have hlag : ⟪cross (x 2 - x 1) (x 6 - x 1), cross (x 2 - x 1) (x 6 - x 1)⟫ = M00 x := by
      simp only [M00, g11, g22, g12, CoverOB1.frameGram, cross,
        PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, PiLp.sub_apply]
      ring
    linarith
  exact ⟨hg11, hg22, hM00⟩

/-- **A296 Theorem 1 (`236` strictly not facing T146 view):**
Under `OB1`, `YCham`, `0 ≤ X_E1` (`E1 ≤ 0` at T246), `hb6 : ⟪x 6 - x 1, b⟫ = 0`,
`0 < wv0 x b` (`126` not facing), and `wv1 x b < 0` (`016` facing `b`), facet `236`
strictly faces away from `b` (`⟪F.N 7, b⟫ < 0`). -/
theorem t146_f236_down_of_XE1 {s t o3 o4 o5 : ℝ}
    (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (h : YCham x s t o3 o4 o5)
    (hXE1 : 0 ≤ X_E1 x) {b : ℝ³} (hb6 : ⟪x 6 - x 1, b⟫ = 0)
    (hw0 : 0 < wv0 x b) (hw1 : wv1 x b < 0) : ⟪F.N 7, b⟫ < 0 := by
  obtain ⟨hg11, hg22, hM00⟩ := gram26_pos F
  have hGo := Minimality.T24.ChamberAssembly.frameGram_offdiag_nonpos_of_OB1 hO
  have hg01 : g01 x ≤ 0 := hGo 0 1 (by decide)
  have hg02 : g02 x ≤ 0 := hGo 0 2 (by decide)
  have hg12 : g12 x ≤ 0 := hGo 1 2 (by decide)
  have hM01 : 0 ≤ M01 x := by
    unfold M01
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hg02 hg12, mul_nonpos_of_nonpos_of_nonneg hg01 hg22.le]
  have hm4 := identity_M4 x o3
  have hl236 : 0 < 1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2 := by linarith [h.l236_4]
  have hneg1 : Yf x 4 0 * g11 x * (-o3 * g22 x - g02 x) < 0 := by
    rw [hm4]
    have t1 : 0 < (1 + o3 * Yf x 4 0 - Yf x 4 1 - Yf x 4 2) * M00 x := mul_pos hl236 hM00
    have t2 : 0 ≤ Yf x 4 0 * o3 * g12 x ^ 2 :=
      mul_nonneg (mul_nonneg h.pa4.le h.po3.le) (sq_nonneg _)
    have t3 : 0 ≤ Yf x 4 0 * M01 x := mul_nonneg h.pa4.le hM01
    have t4 : 0 ≤ Yf x 4 0 * g01 x * g12 x := by
      have : 0 ≤ g01 x * g12 x := mul_nonneg_of_nonpos_of_nonpos hg01 hg12
      nlinarith [h.pa4]
    linarith
  have hcoef : -o3 * g22 x - g02 x < 0 := by
    have hap : 0 < Yf x 4 0 * g11 x := mul_pos h.pa4 hg11
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hap.le hc]
  have hm1 := identity_M1 x hb6
  have hid : g22 x * (-o3 * wv0 x b + wv1 x b + wv2 x b) =
      (-o3 * g22 x - g02 x) * wv0 x b + (g22 x - g12 x) * wv1 x b := by
    linear_combination hm1
  have hT7 : -o3 * wv0 x b + wv1 x b + wv2 x b < 0 := by
    have hsum : (-o3 * g22 x - g02 x) * wv0 x b + (g22 x - g12 x) * wv1 x b < 0 :=
      add_neg (mul_neg_of_neg_of_pos hcoef hw0) (mul_neg_of_pos_of_neg (by linarith) hw1)
    rw [← hid] at hsum
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hg22.le hc]
  have hs7 := s7_eq F b h
  have hD2 := Dapex_sq_pos F
  have hn71 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have hprod : Dapex x ^ 2 * ⟪F.N 7, b⟫ < 0 := by
    rw [hs7]; exact mul_neg_of_pos_of_neg hn71 hT7
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hD2.le hc]

end Minimality.ResidueRT146b
