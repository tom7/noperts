module

public import MathlibSubset
public import Minimality.SeamT1Neg
public import Minimality.TailK2Close
public import Minimality.TailK2Facts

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

private theorem tailK2_f1'_id (p q r a b c g00 g11 g22 g01 g02 g12 g d : ℝ)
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
private theorem tailK2_f1' (p q r a b c g00 g11 g22 g01 g02 g12 : ℝ)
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

/-- (I2) `a (a + c - p - r) = (a + c) D + (a + c - 1) A`. -/
theorem tailK2_sum_id (a p r c : ℝ) :
    a * (a + c - p - r) =
      (a + c) * (a * (1 - r) - p * (1 - c)) + (a + c - 1) * (r * a - p * c) := by ring

/-- `k S3 = b A + p b3 + (-g)(A + D)`, `S3 = a(q-1) + p(1-b)`, `b3 = q k - b (p + r - 1)`,
`g = b (p + r) - k (q - 1)`, `k = a + c - 1`. -/
theorem tailK2_S3_id (p q r a b c : ℝ) :
    (a + c - 1) * (a * (q - 1) + p * (1 - b)) =
      b * (r * a - p * c) + p * (q * (a + c - 1) - b * (p + r - 1)) +
        (-(b * (p + r) - (a + c - 1) * (q - 1))) *
          ((r * a - p * c) + (a * (1 - r) - p * (1 - c))) := by ring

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

end Minimality.TailK2Close2
