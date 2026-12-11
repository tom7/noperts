module

public import Minimality.TailK2Close
public import Minimality.TailSplit

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace Minimality.TailK2Close2

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.TailK2Close

/-! ### Frame level -/

theorem tailK2_f1'_id (p q r a b c g00 g11 g22 g01 g02 g12 g d : ℝ)
    (hgd : g = b * (p + r) - (a + c - 1) * (q - 1))
    (hd : d = q * (a + c - 1) * r - q * g + b * (q - (1 - r) ^ 2))
    (hd0 : d ≠ 0) (hP : p + (q + r - 1) ≠ 0) :
    bil g00 g11 g22 g01 g02 g12 p (q - 1) r 1 0 (-1) =
      ((p * q * r + (q + r - 1) ^ 2) / ((p + (q + r - 1)) * d)) *
        bil g00 g11 g22 g01 g02 g12 1 0 (-1)
          (p * (a + b + c - 1)) (b * (p + (q + r - 1))) ((q + r - 1) * (a + c - 1) - p * b) +
      ((-g) * (q + r - 1) / d) * bil g00 g11 g22 g01 g02 g12 1 0 0 p q (r - 1) +
      ((-g) * p * q / d) * (-g02) + ((-g) * (q + r - 1) * q / d) * (-g12) +
      ((-g) * (1 - r) / ((p + (q + r - 1)) * d)) *
        bil g00 g11 g22 g01 g02 g12 p 0 (q + r - 1) p 0 (q + r - 1) := by
  unfold bil
  field_simp
  subst hd
  subst hgd
  ring

/-- (F1') `z3 - z2 > 0` WITHOUT row `R1` (REPORT436 task 1): certificate on `R4Q`, `R5A01`, `OB02`,
`OB12`, and the rank-one square `|p E0 + W E2|_G^2`. -/
theorem tailK2_f1' (p q r a b c g00 g11 g22 g01 g02 g12 : ℝ)
    (hp : 0 < p) (hb : 0 < b) (hr0 : 0 < r) (hW : 0 < q + r - 1) (hq : 1 < q) (hr : r < 1)
    (hk : 0 < a + c - 1)
    (hg : b * (p + r) - (a + c - 1) * (q - 1) < 0)
    (hR4 : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 (-1)
      (p * (a + b + c - 1)) (b * (p + (q + r - 1))) ((q + r - 1) * (a + c - 1) - p * b))
    (hR5 : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 0 p q (r - 1))
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0)
    (hpd : 0 < bil g00 g11 g22 g01 g02 g12 p 0 (q + r - 1) p 0 (q + r - 1)) :
    0 < bil g00 g11 g22 g01 g02 g12 p (q - 1) r 1 0 (-1) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = b * (p + r) - (a + c - 1) * (q - 1) := ⟨_, rfl⟩
  rw [← hgd] at hg
  obtain ⟨d, hd⟩ : ∃ d, d = q * (a + c - 1) * r - q * g + b * (q - (1 - r) ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by linarith
  have hP : 0 < p + (q + r - 1) := by linarith
  have hDel : 0 < d := by
    rw [hd]
    have h1 : 0 < q * (a + c - 1) * r := mul_pos (mul_pos hq0 hk) hr0
    have h2 : 0 < -q * g := by nlinarith
    have h3 : 0 < b * (q - (1 - r) ^ 2) := mul_pos hb (by nlinarith)
    linarith
  rw [tailK2_f1'_id p q r a b c g00 g11 g22 g01 g02 g12 g d hgd hd hDel.ne' hP.ne']
  have hng : 0 < -g := by linarith
  have t1 := mul_nonneg (div_nonneg (by positivity : 0 ≤ p * q * r + (q + r - 1) ^ 2)
    (mul_pos hP hDel).le) hR4
  have t2 := mul_nonneg (div_nonneg (mul_pos hng hW).le hDel.le) hR5
  have t3 := mul_nonneg (div_nonneg (mul_pos (mul_pos hng hp) hq0).le hDel.le)
    (by linarith : 0 ≤ -g02)
  have t4 := mul_nonneg (div_nonneg (mul_pos (mul_pos hng hW) hq0).le hDel.le)
    (by linarith : 0 ≤ -g12)
  have t5 := mul_pos (div_pos (mul_pos hng (by linarith : 0 < 1 - r)) (mul_pos hP hDel)) hpd
  linarith

/-- `a - p = D + A`. -/
theorem tailK2_pa_id (a p r c : ℝ) :
    a - p = (a * (1 - r) - p * (1 - c)) + (r * a - p * c) := by ring

/-- (I1) `p < a` from class C (`D > 0`) and cell K2 (`A > 0`); `D = a(1-r) - p(1-c)`, `A = r a - p c`. -/
theorem tailK2_pa (a p r c : ℝ) (hD : 0 < a * (1 - r) - p * (1 - c)) (hA : 0 < r * a - p * c) :
    p < a := by
  have := tailK2_pa_id a p r c; linarith

/-- (I2) `a (a + c - p - r) = (a + c) D + (a + c - 1) A`. -/
theorem tailK2_sum_id (a p r c : ℝ) :
    a * (a + c - p - r) =
      (a + c) * (a * (1 - r) - p * (1 - c)) + (a + c - 1) * (r * a - p * c) := by ring

theorem tailK2_sum (a p r c : ℝ) (hD : 0 < a * (1 - r) - p * (1 - c)) (hA : 0 < r * a - p * c)
    (ha : 0 < a) (hc : 0 < c) (hk : 0 < a + c - 1) : p + r < a + c := by
  have h := tailK2_sum_id a p r c
  have h1 : 0 < (a + c) * (a * (1 - r) - p * (1 - c)) := mul_pos (by linarith) hD
  have h2 : 0 < (a + c - 1) * (r * a - p * c) := mul_pos hk hA
  have h3 : 0 < a * (a + c - p - r) := by linarith
  have := (pos_iff_pos_of_mul_pos h3).1 ha
  linarith

/-- `hd5 = b(1-r) + P c + (1-r) k` with `P = p + q + r - 1`, `k = a + c - 1`; also `= hN + sg4 - A`,
`hN = (q-1) c + r (1-b)`, `sg4 = a + b + c - 1`. -/
theorem tailK2_hd5_id (p q r a b c : ℝ) :
    b * (1 - r) + (p + q + r - 1) * c + (1 - r) * (a + c - 1) =
      ((q - 1) * c + r * (1 - b)) + (a + b + c - 1) - (r * a - p * c) := by ring

theorem tailK2_hd5 (p q r a b c : ℝ) (hb : 0 < b) (hc : 0 < c) (hr : r < 1)
    (hk : 0 < a + c - 1) (hP : 0 < p + q + r - 1) :
    0 < b * (1 - r) + (p + q + r - 1) * c + (1 - r) * (a + c - 1) := by
  have h1 : 0 < b * (1 - r) := mul_pos hb (by linarith)
  have h2 : 0 < (p + q + r - 1) * c := mul_pos hP hc
  have h3 : 0 < (1 - r) * (a + c - 1) := mul_pos (by linarith) hk
  linarith

/-- `k S3 = b A + p b3 + (-g)(A + D)`, `S3 = a(q-1) + p(1-b)`, `b3 = q k - b (p + r - 1)`,
`g = b (p + r) - k (q - 1)`, `k = a + c - 1`. -/
theorem tailK2_S3_id (p q r a b c : ℝ) :
    (a + c - 1) * (a * (q - 1) + p * (1 - b)) =
      b * (r * a - p * c) + p * (q * (a + c - 1) - b * (p + r - 1)) +
        (-(b * (p + r) - (a + c - 1) * (q - 1))) *
          ((r * a - p * c) + (a * (1 - r) - p * (1 - c))) := by ring

theorem tailK2_S3 (p q r a b c : ℝ) (hp : 0 < p) (hb : 0 < b) (hk : 0 < a + c - 1)
    (hA : 0 < r * a - p * c) (hD : 0 < a * (1 - r) - p * (1 - c))
    (hg : b * (p + r) - (a + c - 1) * (q - 1) < 0)
    (hb3 : 0 < q * (a + c - 1) - b * (p + r - 1)) :
    0 < a * (q - 1) + p * (1 - b) := by
  have h := tailK2_S3_id p q r a b c
  have h1 : 0 < b * (r * a - p * c) := mul_pos hb hA
  have h2 : 0 < p * (q * (a + c - 1) - b * (p + r - 1)) := mul_pos hp hb3
  have h3 : 0 < (-(b * (p + r) - (a + c - 1) * (q - 1))) *
      ((r * a - p * c) + (a * (1 - r) - p * (1 - c))) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < (a + c - 1) * (a * (q - 1) + p * (1 - b)) := by linarith
  exact (pos_iff_pos_of_mul_pos h4).1 hk

/-! ### Satisfiability (frame level): `p = 3/20, q = 3, r = 11/20, a = 1, b = 3/5, c = 3/10`,
`G = (4, 4, 1; g01 = -1/10, g02 = -1/5, g12 = -3/10)`: every hypothesis of `tailK2_f1'`, `tailK2_pa`,
`tailK2_sum`, `tailK2_S3`, `tailK2_hd5` holds (D = 69/200, A = 101/200, g = -9/50, rows 81/1000,
39/100, 97/500) and the conclusions are non-vacuous. -/

theorem f1'_example :
    0 < bil 4 4 1 (-1/10) (-1/5) (-3/10) (3/20) (3 - 1) (11/20) 1 0 (-1) ∧
    (3/20 : ℝ) < 1 ∧ (3/20 : ℝ) + 11/20 < 1 + 3/10 ∧
    0 < (1 : ℝ) * (3 - 1) + 3/20 * (1 - 3/5) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  have := tailK2_f1' (3/20) 3 (11/20) 1 (3/5) (3/10) 4 4 1 (-1/10) (-1/5) (-3/10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by unfold bil; norm_num) (by unfold bil; norm_num)
    (by norm_num) (by norm_num) (by unfold bil; norm_num)
  exact this

theorem f1'_example_rest :
    (3/20 : ℝ) < 1 ∧ (3/20 : ℝ) + 11/20 < 1 + 3/10 ∧
    0 < (1 : ℝ) * (3 - 1) + 3/20 * (1 - 3/5) := by
  refine ⟨tailK2_pa 1 (3/20) (11/20) (3/10) (by norm_num) (by norm_num),
    tailK2_sum 1 (3/20) (11/20) (3/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), ?_⟩
  have := tailK2_S3 (3/20) 3 (11/20) 1 (3/5) (3/10) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith

/-! ### x level -/

theorem tailK2_f1'_x {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G)
    (hW : 0 < Y 3 1 + Y 3 2 - 1) (hq1 : 1 < Y 3 1) (hr1 : Y 3 2 < 1)
    (hA4 : 0 < Y 4 0 + Y 4 2 - 1)
    (hg : Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) < 0)
    (hOB02 : G 0 2 ≤ 0) (hOB12 : G 1 2 ≤ 0)
    (hR4 : 0 ≤ (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ
      ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
        Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
        (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1])
    (hR5 : 0 ≤ (G *ᵥ (Y 0 - Y 1)) ⬝ᵥ (Y 3 - Y 6))
    (hpd : 0 < (G *ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]) ⬝ᵥ ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]) :
    (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 2 < (G *ᵥ (Y 0 - Y 6)) ⬝ᵥ Y 3 := by
  simp only [mulDot G hGs] at hR4 hR5 hpd ⊢
  simp only [Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6] at hR4 hR5 ⊢
  have := tailK2_f1' (Y 3 0) (Y 3 1) (Y 3 2) (Y 4 0) (Y 4 1) (Y 4 2) (G 0 0) (G 1 1) (G 2 2)
    (G 0 1) (G 0 2) (G 1 2) H.p30 H.p41 H.p32 hW hq1 hr1 hA4 hg (by simpa using hR4)
    (by simpa using hR5) hOB02 hOB12 (by simpa using hpd)
  simp at *
  unfold bil at *
  nlinarith [this]

/-! ### The closer, version 2 -/

/-- **K2 closer at view 60, version 2.**  As `isRupert_tailK2`, but `hR1` (row `R1`, invalid on 42 % of
class C) is dropped (`z2 < z3` from `R4Q`, `R5A01` by `tailK2_f1'_x`), and `hpa`, `hsum` are derived
from the class-C sign `hD : D > 0` and the cell-K2 sign `hA : A > 0` (frame determinants). -/
theorem isRupert_tailK2' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hf6 : 0 < ⟪F.N 6, x 0 - x 6⟫)
    (hOB : ∀ a b : Fin 3, a ≠ b → frameGram x 1 0 2 6 a b ≤ 0)
    (hq1 : 1 < Yf x 3 1) (hr1 : Yf x 3 2 < 1)
    (hbq : Yf x 4 1 < Yf x 3 1)
    (hA4 : 0 < Yf x 4 0 + Yf x 4 2 - 1)
    (hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0)
    (hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2))
    (hA : 0 < Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2)
    (hR5 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 1)) ⬝ᵥ (Yf x 3 - Yf x 6))
    (hR4 : 0 ≤ ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ
      ![Yf x 3 0 * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1),
        Yf x 4 1 * (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)),
        (Yf x 3 1 + Yf x 3 2 - 1) * (Yf x 4 0 + Yf x 4 2 - 1) - Yf x 3 0 * Yf x 4 1])
    (hT : 0 ≤ ((Gm x) *ᵥ ![0, Yf x 4 0 - Yf x 3 0 - (Yf x 4 0 * Yf x 3 1 - Yf x 4 1 * Yf x 3 0),
        Yf x 4 2 * Yf x 3 0 - Yf x 4 0 * Yf x 3 2]) ⬝ᵥ (Yf x 0 - Yf x 6)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne F
  have H : Facts (Yf x) s t := facts_of_fac F hs ht hx3
  have hx := EdgeViewLink.inj_of_fac24 F
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32]
  have hg' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2) - (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
      simp; ring
    linarith
  have hb3' : Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) < 0 := by
    have e : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 0]).det =
        Yf x 4 1 * (Yf x 3 0 + Yf x 3 2 - 1) - Yf x 3 1 * (Yf x 4 0 + Yf x 4 2 - 1) := by
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY6]
      simp; ring
    have := H.b3
    linarith
  have hOB02 : (Gm x) 0 2 ≤ 0 := by simpa [Gm] using hOB 0 2 (by decide)
  have hOB12 : (Gm x) 1 2 ≤ 0 := by simpa [Gm] using hOB 1 2 (by decide)
  have hpd : 0 < ((Gm x) *ᵥ ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1]) ⬝ᵥ
      ![Yf x 3 0, 0, Yf x 3 1 + Yf x 3 2 - 1] := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 2
    simp at this; linarith
  have hu : 0 < ((Gm x) *ᵥ (Yf x 0 - Yf x 6)) ⬝ᵥ (Yf x 0 - Yf x 6) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 0
    simp [H.hY0, H.hY6] at this
  have hpa : Yf x 3 0 < Yf x 4 0 := tailK2_pa _ _ _ _ hD hA
  have hsum : Yf x 3 0 + Yf x 3 2 < Yf x 4 0 + Yf x 4 2 :=
    tailK2_sum _ _ _ _ hD hA H.p40 H.p42 hA4
  have f1 := tailK2_f1'_x H (Gm x) (Gm_symm x) hW hq1 hr1 hA4 hg' hOB02 hOB12 hR4 hR5 hpd
  have f2 := tailK2_f2_x H (Gm x) (Gm_symm x) hW hgdet hA4 hpa hR4 hT hu
  have f0 := tailK2_f0 (x := x) (fun h => absurd (hx h) (by decide))
    (by simpa [Gm] using hOB02)
  exact isRupert_tailK2_facts F hs ht hx3 hf6
    ⟨hq1, hbq, hsum, hA4, hg', hb3'⟩ ((z_lt_iff H hE 2 3).2 f1) ((z_lt_iff H hE 3 4).2 f2) f0

end Minimality.TailK2Close2
