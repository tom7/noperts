module

public import Minimality.MidG0SeamR
public import Minimality.Type24SAT.K24.Wire24

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamT1

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.MidAssembly
  Minimality.MidG0SeamR

section
variable {x : Fin 7 → ℝ³}

/-- Orientation of the facet `C = 025`: some sign `ε` makes `ε * Ar_C(0,2,5)` positive. -/
theorem orientC (F : S0xFac 9 s0x_S24 x) : ∃ ε : ℝ, 0 < ε * Ar F 2 0 5 2 := by
  have sw : Ar F 2 0 5 2 = -Ar F 2 0 2 5 := by ar_eq
  rcases (chi24_ne F).lt_or_gt with h | h
  · exact ⟨-1, by have := (ori24_aux F h).2.2.1; rw [sw]; linarith⟩
  · -- mirror chain
    have c0 : 0 < (-1 : ℝ) * Ar F 0 0 1 2 := by
      have i := brk_id24 F 0 0 1 2 6 (by decide) (by decide) (by decide)
      have f := off24 F 0 0 6 (by decide) (by decide)
      have n := nn24 F 0
      have hh : 0 < det3 (x 1 - x 0) (x 2 - x 0) (x 6 - x 0) := h
      have : Ar F 0 0 1 2 * ⟪F.N 0, x 0 - x 6⟫ < 0 := by rw [i]; nlinarith
      have : Ar F 0 0 1 2 < 0 := by
        by_contra hc; push Not at hc; nlinarith
      linarith
    exact step24 F 0 2 0 2 1 5 0 1 2 0 2 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (-1) (-1) (-1) (1) (1) c0 (by ar_eq) (by ar_eq) (by norm_num) (by norm_num) |> fun h2 => ⟨1, by rw [sw]; linarith⟩

theorem inner_G1 (F : S0xFac 9 s0x_S24 x) (hγ : ⟪F.N 6, x 6 - x 0⟫ = 0) :
    det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) = 0 := by
  have := det_perp' (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) (F.N 6)
    (perp24 F 6 3 2 (by decide) (by decide)) (perp24 F 6 5 2 (by decide) (by decide))
  rw [hγ, mul_zero] at this
  exact (mul_eq_zero.mp this).resolve_right (nn24 F 6).ne'

theorem inner_G2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) = t * det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) := by
  have hv : x 2 - x 0 - t • (x 5 - x 0) = s • (x 4 - x 0) - (x 3 - x 2) := by
    ext i
    have := congrArg (fun v : ℝ³ => v i) hx3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hw : ⟪F.N 4, x 2 - x 0 - t • (x 5 - x 0)⟫ = 0 := by
    rw [hv, inner_sub_right, inner_smul_right, hE0, perp24 F 4 4 0 (by decide) (by decide)]; ring
  have := det_perp' (x 4 - x 0) (x 6 - x 0) (x 2 - x 0 - t • (x 5 - x 0)) (F.N 4)
    (perp24 F 4 4 0 (by decide) (by decide)) (perp24 F 4 6 0 (by decide) (by decide))
  rw [hw, mul_zero] at this
  have h0 := (mul_eq_zero.mp this).resolve_right (nn24 F 4).ne'
  have e : det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0 - t • (x 5 - x 0)) =
      det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) - t * det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  linarith


/-- Determinant expansions (`x 3` eliminated through `hx3`). -/
theorem G1_expand {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 (x 3 - x 2) (x 5 - x 2) (x 6 - x 0) =
      s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) - s * det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0)
        + (t - 1) * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
  have hc : ∀ i, x 3 i = x 0 i + s * (x 4 i - x 0 i) + t * (x 5 i - x 0 i) := fun i => by
    have := congrArg (fun v : ℝ³ => v i) hx3
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  simp only [det3_expand, PiLp.sub_apply, hc]; ring

/-- **Goal (1)**: on the `γ = 0` slice of the middle piece, `t = 1`. -/
theorem t_eq_one_of_gamma {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hM : MidShape x F s t)
    (hg : gdet x = 0) (hγ : ⟪F.N 6, x 6 - x 0⟫ = 0) : t = 1 := by
  obtain ⟨⟨_, _, _, _, hs, ht, hx3, _⟩, _⟩ := hM
  obtain ⟨ε, hε⟩ := orientC F
  have adj := adj24 F 2 3 0 5 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) ε hε
  have bC := brk_id24 F 2 0 5 2 6 (by decide) (by decide) (by decide)
  have bD := brk_id24 F 3 0 5 4 6 (by decide) (by decide) (by decide)
  have fC := off24 F 2 0 6 (by decide) (by decide)
  have fD := off24 F 3 0 6 (by decide) (by decide)
  have nC := nn24 F 2
  have nD := nn24 F 3
  have sw1 : det3 (x 5 - x 0) (x 2 - x 0) (x 6 - x 0) = -det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw2 : det3 (x 5 - x 0) (x 4 - x 0) (x 6 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw3 : det3 (x 4 - x 0) (x 6 - x 0) (x 2 - x 0) = -det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have sw4 : det3 (x 4 - x 0) (x 6 - x 0) (x 5 - x 0) = -det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have posC : 0 < ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) := by
    have h1 : 0 < ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ := mul_pos hε fC
    have e : ε * Ar F 2 0 5 2 * ⟪F.N 2, x 0 - x 6⟫ =
        ⟪F.N 2, F.N 2⟫ * (ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) := by
      rw [mul_assoc, bC, sw1]; ring
    rw [e] at h1
    exact pos_of_mul_pos_right h1 nC.le
  have negD : ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) < 0 := by
    have h1 : 0 < (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ := mul_pos adj fD
    have e : (-ε * Ar F 3 0 5 4) * ⟪F.N 3, x 0 - x 6⟫ =
        ⟪F.N 3, F.N 3⟫ * (-(ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))) := by
      rw [mul_assoc, bD, sw2]; ring
    rw [e] at h1
    have := pos_of_mul_pos_right h1 nD.le
    linarith
  have g1 := inner_G1 F hγ
  have g2 := inner_G2 F hx3 (mid_hE0 F hg)
  rw [G1_expand hx3] at g1
  rw [sw3, sw4] at g2
  have hfac : (1 - t) * (s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
      - det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) = 0 := by
    have : det3 (x 4 - x 0) (x 2 - x 0) (x 6 - x 0) = t * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) := by
      linarith
    rw [this] at g1; linarith
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · exfalso
    have h1 := mul_neg_of_pos_of_neg hs negD
    have h2 : ε * (s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
        - det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) = 0 := by rw [h, mul_zero]
    linarith [h2, h1, posC, show ε * (s * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0)
        - det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0)) = s * (ε * det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0))
        - ε * det3 (x 2 - x 0) (x 5 - x 0) (x 6 - x 0) by ring]

/-- With `t = 1`: `x 3 - x 5 = s • (x 4 - x 0)` (edge `53 ∥ 04`). -/
theorem x35_of_t1 {s t : ℝ} (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : t = 1) :
    x 3 - x 5 = s • (x 4 - x 0) := by
  subst ht
  rw [one_smul] at hx3
  rw [← sub_add_sub_cancel (x 3) (x 0) (x 5), hx3]; abel

/-- **Goal (2)**: on the slice, `⟪N4, x5 - x2⟫ = 0` (eps = 0). -/
theorem eps_eq_zero {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hM : MidShape x F s t)
    (hg : gdet x = 0) (hγ : ⟪F.N 6, x 6 - x 0⟫ = 0) : ⟪F.N 4, x 5 - x 2⟫ = 0 := by
  have ht := t_eq_one_of_gamma hM hg hγ
  obtain ⟨⟨_, _, _, _, _, _, hx3, _⟩, _⟩ := hM
  have h35 := x35_of_t1 hx3 ht
  have e : x 5 - x 2 = -(x 3 - x 5) + (x 3 - x 2) := by abel
  rw [e, inner_add_right, inner_neg_right, h35, inner_smul_right, mid_hE0 F hg,
    perp24 F 4 4 0 (by decide) (by decide)]; ring

end

/-- **Goal (3)**: `MidG0SeamRG0` with `γ`, `ε` hypotheses replaced by `t = 1`. -/
def MidG0SeamRT1 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  t = 1 →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫ → IsRupert (univ.image x)

theorem midG0SeamRG0_of (o : MidG0SeamRT1) : MidG0SeamRG0 := by
  intro x F s t hM hg h5 h60 hγ _ ha5 ha0 h30 h40 h12
  exact o x F s t hM hg h5 h60 (t_eq_one_of_gamma hM hg hγ) ha5 ha0 h30 h40 h12

/-- **The middle piece**, open only at the edge-06 residue `MidG0SeamR6` and the trapezoid stratum
`MidG0SeamRT1` (`t = 1`, edge 35 parallel to 04). -/
theorem middle_rupert_6 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (oR6 : MidG0SeamR.MidG0SeamR6) (oT1 : MidG0SeamRT1) :
    IsRupert (univ.image x) :=
  MidG0SeamR.middle_rupert_5 hM hg oR6 (midG0SeamRG0_of oT1) MidG0Seam.midG0SeamT056

end Minimality.MidG0SeamT1
