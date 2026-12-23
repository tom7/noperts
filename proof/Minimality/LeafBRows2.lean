module

public import Minimality.LeafBFoot
public import Minimality.LeafBP0
public import Minimality.LeafBP4c
public import Minimality.LeafBB2

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Rows

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66 Minimality.LeafB.B2

variable {x : Fin 7 → ℝ³}

/-- Astra's `n = p (1 + w) = p + K`. -/
noncomputable abbrev nF (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * (1 + omega3 x)

/-- Astra's `l = n f / C5`, `C5 = e + f - (1 - d)`. -/
noncomputable def lF (x : Fin 7 → ℝ³) : ℝ :=
  nF x * oblX6 x 5 / (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))

theorem n_eq (F : S0xFac 9 s0x_S24 x) : nF x = oblX0 x 3 + (oblX2 x 3 + oblX6 x 3 - 1) := by
  have := omega3_mul_X0 F; unfold nF; linear_combination this

/-- strict support of facet 7: `p (b + c - 1) < a K` at a vertex `v` off facet 7. -/
theorem supp7 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v ∉ s0x_S24 7) :
    oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) < oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1) := by
  have hκ0 := F.neg 7 1 (by decide)
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith only [hκ0]
  have n2 : ⟪F.N 7, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have n6 : ⟪F.N 7, x 6 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have n3 : ⟪F.N 7, x 3 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have nv : ⟪F.N 7, x v - x 1⟫ < κ := by rw [F.inner_sub]; have := F.neg 7 v hv; linarith only [this]
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  set c0 := ⟪F.N 7, x 0 - x 1⟫ with hc0
  have E3 := congrArg (fun u : ℝ³ => ⟪F.N 7, u⟫) (coord_eq F 3)
  have Ev := congrArg (fun u : ℝ³ => ⟪F.N 7, u⟫) (coord_eq F v)
  simp only [inner_add_right, real_inner_smul_right] at E3 Ev
  rw [n3, n2, n6, ← hc0] at E3
  rw [n2, n6, ← hc0] at Ev
  have key : κ * (oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) - oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1)) < 0 := by
    have : κ * (oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) - oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1)) =
        oblX0 x 3 * (⟪F.N 7, x v - x 1⟫ - κ) := by
      rw [Ev]; linear_combination (oblX0 x v) * E3
    rw [this]; exact mul_neg_of_pos_of_neg hp (by linarith only [nv])
  have := (mul_neg_iff.1 key).resolve_right (fun h' => absurd h'.1 (not_lt.2 hκp.le))
  linarith only [this.2]

/-- `α ≤ b` (`a + b ≥ 1`), from the 012 cap at `x4` and `μ ≥ 0`. -/
theorem alpha_le_b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    1 - oblX0 x 4 ≤ oblX2 x 4 := by
  obtain ⟨hM, hmu, -, -⟩ := A100g.cap5 hCR hr
  obtain ⟨-, h4, -, -⟩ := A8.pkg2 hCR hr
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at h4
  have Tt := M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have y := TailK1aClose.yf_obl F 4
  rw [y.1, y.2.1, y.2.2] at h4
  linarith only [mul_nonneg hc.le hmu, h4]

section PW
variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem posFacts (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 3 ∧ 0 < oblX0 x 4 ∧ 0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ 0 < oblX6 x 5 ∧ 0 < oblX0 x 5 := by
  have Tt := M4.type24OfFac F
  exact ⟨Tt.X0_pos (v := 3) (by decide), Tt.X0_pos (v := 4) (by decide), Tt.X2_pos (v := 4) (by decide),
    Tt.X6_pos (v := 4) (by decide), Tt.X6_pos (v := 5) (by decide), Tt.X0_pos (v := 5) (by decide)⟩

/-- `p b < m a`. -/
theorem row_pb (h : PW x F s t) : oblX0 x 3 * oblX2 x 4 < mF x * oblX0 x 4 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hnb : nF x * oblX2 x 4 < mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := foot_nb F h
  have hs7 := supp7 F 4 (by decide)
  have hn := n_eq (x := x) F
  have hnp : 0 < nF x := by rw [hn]; linarith only [m_add_h (x := x), show 0 < oblX0 x 3 + (mF x + hF x) by linarith, hh, hm, hp]
  have hC4 : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) < oblX0 x 4 * nF x := by
    rw [hn]; linarith only [hs7]
  have hC4p : 0 < oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4) := by
    by_contra hneg; push Not at hneg
    have : mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hneg
    have : 0 < nF x * oblX2 x 4 := mul_pos hnp hb
    linarith
  have key : 0 < nF x * (mF x * oblX0 x 4 - oblX0 x 3 * oblX2 x 4) := by
    linarith only [mul_pos hm (sub_pos.2 hC4), mul_pos hp (sub_pos.2 hnb)]
  by_contra hc; push Not at hc
  linarith only [mul_nonneg hnp.le (sub_nonneg.2 hc), key]

theorem shape3 (h : PW x F s t) :
    oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  obtain ⟨q1, -, q3⟩ := A61.quad_obl F h.cr.2.2.2.2.1 h.cr.2.2.2.2.2.1 h.cr.2.2.2.2.2.2.1
  exact ⟨by linarith only [q1], q3⟩

/-- `δ n < m r`. -/
theorem row_dn (h : PW x F s t) : (1 - oblX0 x 3) * nF x < mF x * oblX6 x 3 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  obtain ⟨hp3, hr3⟩ := shape3 h
  have hs : 0 < s := h.cr.2.2.2.2.1
  have ht : 0 < t := h.cr.2.2.2.2.2.1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hab := alpha_le_b h.cr h.r1
  have hnb : nF x * oblX2 x 4 < mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := foot_nb F h
  have hmh := m_add_h (x := x)
  have hn := n_eq (x := x) F
  have hpa := pa_lt h
  have hα : 0 < 1 - oblX0 x 4 := by linarith only [h.p1, hpa]
  have hδ : 0 < 1 - oblX0 x 3 := by linarith only [h.p1]
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  -- `m c > n α`
  have h1 : mF x * oblX6 x 4 > nF x * (1 - oblX0 x 4) := by
    have hnm : 0 < nF x - mF x := by rw [hn]; linarith only [ha, hh, hmh, hpa]
    linarith only [mul_le_mul_of_nonneg_left hab hnm.le, hnb]
  -- `α r - δ c = t W`
  have h2 : (1 - oblX0 x 3) * oblX6 x 4 < (1 - oblX0 x 4) * oblX6 x 3 := by
    have e : (1 - oblX0 x 4) * oblX6 x 3 - (1 - oblX0 x 3) * oblX6 x 4 =
        t * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := by
      rw [hp3, hr3]; ring
    linarith only [mul_pos ht hW, e]
  have h3 : (1 - oblX0 x 4) * ((1 - oblX0 x 3) * nF x - mF x * oblX6 x 3) < 0 := by
    linarith only [mul_lt_mul_of_pos_left h1 hδ, mul_lt_mul_of_pos_left h2 hm]
  have := (mul_neg_iff.1 h3).resolve_right (fun h' => absurd h'.1 (not_lt.2 hα.le))
  linarith only [this.2]

/-- `h < p (n - 1)`. -/
theorem row_pn (h : PW x F s t) : hF x < oblX0 x 3 * (nF x - 1) := by
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hdn := row_dn h
  have hmh := m_add_h (x := x)
  have hn := n_eq (x := x) F
  linarith only [mul_le_mul_of_nonneg_left hr' hm.le, hdn, hmh, hn]

/-- `h < p²`. -/
theorem row_hp (h : PW x F s t) : hF x < oblX0 x 3 ^ 2 := by
  have hp := (posFacts F).1
  have hpn := row_pn h
  have hn := n_eq (x := x) F
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact h.q1
  nlinarith only [mul_le_mul_of_nonneg_left (show oblX2 x 3 + oblX6 x 3 - 1 ≤ 1 by linarith) hp.le, hn, hp, hpn, hq', hr']

end PW

end Minimality.LeafB.Rows
