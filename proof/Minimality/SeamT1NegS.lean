module

public import MathlibSubset
public import Minimality.SeamRoute9
public import Minimality.SeamT1Neg

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.SeamT1NegS

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.MidQuad
  Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly
  Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0 Minimality.MidG0Seam
  Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame Minimality.T24.M4
  Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297 Minimality.SeamRoute2
  Minimality.T24.ResidueRows Minimality.SeamRoute3 Minimality.SeamGeCert Minimality.SeamGeBase
  Minimality.SeamT1Neg Minimality.HeadLeafR

/-- Frame coordinates of the `Coord` relation. -/
private theorem coord_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) :
    frameY x 1 0 2 6 4 0 - 1 = B * frameY x 1 0 2 6 3 0 - A ∧
    frameY x 1 0 2 6 4 1 = B * (frameY x 1 0 2 6 3 1 - 1) ∧
    frameY x 1 0 2 6 4 2 = B * frameY x 1 0 2 6 3 2 + A := by
  have hE := frameE_det_ne F
  have dd := frame_decomp209 hE
  have hdet : Minimality.Split.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := by
    rw [← frame_det]; exact hE
  have l1 : (frameY x 1 0 2 6 4 0 - 1) • (x 0 - x 1) + frameY x 1 0 2 6 4 1 • (x 2 - x 1)
      + frameY x 1 0 2 6 4 2 • (x 6 - x 1) = x 4 - x 0 := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, dd 4]; module
  have l2 : x 4 - x 0 = (B * frameY x 1 0 2 6 3 0 - A) • (x 0 - x 1)
      + (B * (frameY x 1 0 2 6 3 1 - 1)) • (x 2 - x 1)
      + (B * frameY x 1 0 2 6 3 2 + A) • (x 6 - x 1) := by
    rw [C.h4, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, dd 3,
      show x 0 - x 6 = (x 0 - x 1) - (x 6 - x 1) by abel]; module
  exact Minimality.Seam356.coords3_eq' hdet (l1.trans l2)

private theorem r_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < frameY x 1 0 2 6 3 2 := by
  have hE := frameE_det_ne F
  have h0 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have h3 : F.f 0 (x 3) < 0 := F.neg 0 3 (by decide)
  have e : ∀ v, F.f 0 (x v) = oblX6 x v * F.f 0 (x 6) := by
    intro v
    rw [Minimality.T24.M4.fac_eval F 0 v, F.zero 0 1 (by decide), F.zero 0 0 (by decide),
      F.zero 0 2 (by decide)]
    ring
  rw [(eo hE 3).2.2]
  rw [e 3] at h3
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 h0.le)]

theorem hap_of_notS2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {B A s t : ℝ}
    (C : Coord x B A s t) (hB : 0 < B) (hA0 : 0 < A)
    (hb3 : 1 < frameY x 1 0 2 6 3 1)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
      frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
      frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
      (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
        frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 := by
  obtain ⟨-, e1, e2⟩ := coord_frame F C
  have hr := r_pos F
  have hB1 : B < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (sub_nonneg.2 h) hr.le]
  have hbq : frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 := by
    rw [e1]; nlinarith [mul_pos (sub_pos.2 hB1) (by linarith : (0:ℝ) < frameY x 1 0 2 6 3 1)]
  by_contra h
  push Not at h
  exact hS ⟨h, hbq, hcr.le, Or.inr hcr⟩

theorem q_gt_one {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0) :
    1 < frameY x 1 0 2 6 3 1 := by
  have H := facts_of_fac F hs ht hx3
  obtain ⟨c1, c2, c3⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  obtain ⟨hA6, -⟩ := facts_poly H
  obtain ⟨b2, c6, c4, d4, d0⟩ := facts_expand H
  have hg' : frameY x 1 0 2 6 4 1 * (frameY x 1 0 2 6 3 0 + frameY x 1 0 2 6 3 2)
      - (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 2 - 1) * (frameY x 1 0 2 6 3 1 - 1) = 0 := by
    rw [← hgq]; exact hg
  exact (pure_base hs ht c1 c2 c3 H.p41 H.p30 H.p32 b2 c6 hA6 c4 d4 d0 hg').1

theorem isRupert_seam_t1_s_lt_one_AgtB' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → B < A)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
      frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
      frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
      (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
        frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, -⟩ := seam_base0 F hs0 ht0 hx3 hg
  exact isRupert_seam_t1_s_lt_one_AgtB F hs0 hs1 ht hx3 hg h5 ha5 ha56 h40 h40' hκ hAB hcr
    (hap_of_notS2 F C hB hA0 (q_gt_one F hs0 ht0 hx3 hg) hcr hS)

theorem isRupert_seam_t1_s_lt_one_AltB' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (ht : t = 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha56 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h40 : ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫)
    (h40' : ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫)
    (hκ : ∀ B A : ℝ, Coord x B A s t → 1 - A - s * B < 0)
    (hAB : ∀ B A : ℝ, Coord x B A s t → A < B)
    (hcr : frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧
      frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
      frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
      (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨
        frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2))) :
    IsRupert (Finset.univ.image x) := by
  have ht0 : 0 < t := by rw [ht]; norm_num
  obtain ⟨B, A, C, hB, hA0, -⟩ := seam_base0 F hs0 ht0 hx3 hg
  exact isRupert_seam_t1_s_lt_one_AltB F hs0 hs1 ht hx3 hg h5 ha5 ha56 h40 h40' hκ hAB hcr
    (hap_of_notS2 F C hB hA0 (q_gt_one F hs0 ht0 hx3 hg) hcr hS)

end Minimality.SeamT1NegS
