module

public import Minimality.MidG0SeamT1B

@[expose] public section

set_option autoImplicit false

namespace Minimality.MidG0SeamT1B

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.MidG0SeamT1

section
variable {x : Fin 7 → ℝ³}

private theorem span3_aux (e4 e5 e6 : ℝ³) (hD : det3 e4 e5 e6 ≠ 0) (w : ℝ³) :
    ∃ a b c : ℝ, w = a • e4 + b • e5 + c • e6 := by
  refine ⟨det3 w e5 e6 / det3 e4 e5 e6, det3 e4 w e6 / det3 e4 e5 e6,
    det3 e4 e5 w / det3 e4 e5 e6, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> simp only [det3_expand, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem inner_comb3 (N e4 e5 e6 u : ℝ³) (a b c : ℝ) (h : u = a • e4 + b • e5 + c • e6) :
    ⟪N, u⟫ = a * ⟪N, e4⟫ + b * ⟪N, e5⟫ + c * ⟪N, e6⟫ := by
  rw [h]; simp only [inner_add_right, inner_smul_right]

private theorem facetG_b (F : S0xFac 9 s0x_S24 x) (a b c : ℝ)
    (h1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c • (x 6 - x 0))
    (hG4 : ⟪F.N 6, x 4 - x 0⟫ = 0) (hG6 : ⟪F.N 6, x 6 - x 0⟫ = 0) : b < 1 := by
  have z0 := F.zero 6 5 (by decide)
  have n0 := F.neg 6 0 (by decide)
  have n1 := F.neg 6 1 (by decide)
  have i5 := F.inner_sub 6 5 0
  have i1 := F.inner_sub 6 1 0
  have c1 := inner_comb3 (F.N 6) _ _ _ _ a b c h1
  rw [hG4, hG6] at c1
  rw [z0] at i5
  nlinarith only [n1, i5, i1, c1, n0]

private theorem facetC_i (F : S0xFac 9 s0x_S24 x) (a b c p r : ℝ) (hr0 : 0 < r)
    (h1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c • (x 6 - x 0))
    (h2 : x 2 - x 0 = p • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + r • (x 6 - x 0)) :
    0 < r * a - c * p := by
  have z0 := F.zero 2 0 (by decide)
  have z5 := F.zero 2 5 (by decide)
  have z2 := F.zero 2 2 (by decide)
  have n1 := F.neg 2 1 (by decide)
  have n4 := F.neg 2 4 (by decide)
  have i1 := F.inner_sub 2 1 0
  have i2 := F.inner_sub 2 2 0
  have i4 := F.inner_sub 2 4 0
  have i5 := F.inner_sub 2 5 0
  have c1 := inner_comb3 (F.N 2) _ _ _ _ a b c h1
  have c2 := inner_comb3 (F.N 2) _ _ _ _ p 1 r h2
  rw [z0] at i1 i2 i4 i5
  rw [z2] at i2
  rw [z5] at i5
  have e5 : ⟪F.N 2, x 5 - x 0⟫ = 0 := by linarith
  rw [e5] at c1 c2
  generalize ⟪F.N 2, x 4 - x 0⟫ = m4 at *
  generalize ⟪F.N 2, x 6 - x 0⟫ = m6 at *
  have hm4 : m4 < 0 := by linarith
  have e : m4 * (r * a - c * p) = r * (a * m4 + c * m6) := by
    linear_combination (-c) * (by linarith : p * m4 + r * m6 = 0)
  have h3 : a * m4 + c * m6 < 0 := by linarith
  have : m4 * (r * a - c * p) < 0 := by rw [e]; exact mul_neg_of_pos_of_neg hr0 h3
  by_contra hh; push Not at hh
  nlinarith only [this, n4, hh, i4]

private theorem facetH (F : S0xFac 9 s0x_S24 x) (s a b c p r al : ℝ) (hal : 0 < al) (hp : p = s - al)
    (h1 : x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c • (x 6 - x 0))
    (h2 : x 2 - x 0 = p • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + r • (x 6 - x 0))
    (h3 : x 3 - x 0 = s • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + (0:ℝ) • (x 6 - x 0)) :
    a * r + b * (al - s * r) + c * al - al < 0 ∧
    ∃ m : ℝ, 0 < m ∧ al * ⟪F.N 7, x 5 - x 0⟫ = m * (al - s * r) := by
  have z2 := F.zero 7 2 (by decide)
  have z3 := F.zero 7 3 (by decide)
  have z6 := F.zero 7 6 (by decide)
  have n0 := F.neg 7 0 (by decide)
  have n1 := F.neg 7 1 (by decide)
  have i1 := F.inner_sub 7 1 0
  have i2 := F.inner_sub 7 2 0
  have i3 := F.inner_sub 7 3 0
  have i6 := F.inner_sub 7 6 0
  have c1 := inner_comb3 (F.N 7) _ _ _ _ a b c h1
  have c2 := inner_comb3 (F.N 7) _ _ _ _ p 1 r h2
  have c3 := inner_comb3 (F.N 7) _ _ _ _ s 1 0 h3
  rw [z2] at i2
  rw [z3] at i3
  rw [z6] at i6
  generalize F.f 7 (x 0) = A at *
  generalize ⟪F.N 7, x 4 - x 0⟫ = n4 at *
  generalize ⟪F.N 7, x 5 - x 0⟫ = n5 at *
  generalize ⟪F.N 7, x 6 - x 0⟫ = n6 at *
  have hm : 0 < -A := by linarith
  have h6 : n6 = -A := by linarith
  have e2 : -A = p * n4 + n5 + r * n6 := by linarith
  have e3 : -A = s * n4 + n5 := by linarith
  have hn4 : al * n4 = r * (-A) := by
    have : n4 * (s - p) = r * (-A) := by linear_combination e2 - e3 + r * h6
    rw [hp] at this; linarith
  have hn5 : al * n5 = (-A) * (al - s * r) := by
    linear_combination (-al) * e3 - s * hn4
  have hlt : a * n4 + b * n5 + c * n6 < -A := by linarith
  have hl2 : al * (a * n4 + b * n5 + c * n6) = (-A) * (a * r + b * (al - s * r) + c * al) := by
    linear_combination a * hn4 + b * hn5 + c * al * h6
  refine ⟨?_, -A, hm, hn5⟩
  have := mul_lt_mul_of_pos_left hlt hal
  rw [hl2] at this
  nlinarith only [this, n0]

private theorem real_final (a b c p r al s q46 q66 : ℝ) (hs : 0 < s) (hp : p = s - al)
    (hsal : s < al) (hr0 : 0 < r) (hq : q46 ≤ 0) (q66p : 0 < q66)
    (hb1 : b < 1) (hi : 0 < r * a - c * p)
    (hii : a * r + b * (al - s * r) + c * al - al < 0)
    (hc : 0 < (a - p) * q46 + (c - r) * q66) : 0 < al - s * r := by
  have hcr : r < c := by
    by_contra hh; push Not at hh
    rcases le_or_gt p a with hap | hap
    · linarith only [mul_nonneg (sub_nonneg.2 hap) (neg_nonneg.2 hq), mul_nonneg (sub_nonneg.2 hh) q66p.le, hc, hap, hq, hh, q66p]
    · have h4 : (al - s) * r < (al - s) * c := by
        rw [hp] at hap hi
        nlinarith only [hi, hr0, hap]
      have := lt_of_mul_lt_mul_left h4 (by linarith : 0 ≤ al - s)
      linarith
  have : 0 < (al - s * r) * (1 - b) := by
    nlinarith [mul_pos hs (sub_pos.2 hcr)]
  by_contra hh; push Not at hh
  nlinarith

private theorem sign_core (F : S0xFac 9 s0x_S24 x) {s : ℝ} (hs : 0 < s)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0))
    (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) (ha0 : ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0)
    (h12 : ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫)
    (hq : ⟪x 4 - x 0, x 6 - x 0⟫ ≤ 0) :
    0 < ⟪F.N 7, x 5 - x 0⟫ := by
  obtain ⟨al, be, hal, hbe, hab, hsal, hvec, h54, h56, hG4, hG6⟩ :=
    t1_core F hs rfl hx3 hE0 h5 ha5 ha0
  obtain ⟨ε, _, hD3, _⟩ := sgn_dets F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := by
    intro h; rw [h, mul_zero] at hD3; exact lt_irrefl _ hD3
  obtain ⟨a, b, c, h1⟩ := span3_aux _ _ _ hD (x 1 - x 0)
  have hx6 : x 6 ≠ x 0 := fun h => by
    have := EdgeViewLink.inj_of_fac24 F h; exact absurd this (by decide)
  have q66 : 0 < ⟪x 6 - x 0, x 6 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 hx6)
  obtain ⟨p, hp⟩ : ∃ p, p = s - al := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = -be := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have h2 : x 2 - x 0 = p • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + r • (x 6 - x 0) := by
    ext i
    have e1 := congrArg (fun v : ℝ³ => v i) hx3
    have e2 := congrArg (fun v : ℝ³ => v i) hvec
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 e2 ⊢
    rw [hp, hr]; linarith
  have h3 : x 3 - x 0 = s • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + (0:ℝ) • (x 6 - x 0) := by
    rw [hx3]; simp
  have hb1 := facetG_b F a b c h1 hG4 hG6
  have hi := facetC_i F a b c p r hr0 h1 h2
  obtain ⟨hii, m, hm, hn5⟩ := facetH F s a b c p r al hal hp h1 h2 h3
  have hc : 0 < (a - p) * ⟪x 4 - x 0, x 6 - x 0⟫ + (c - r) * ⟪x 6 - x 0, x 6 - x 0⟫ := by
    have hu : x 1 - x 2 = (a - p) • (x 4 - x 0) + (b - 1) • (x 5 - x 0) + (c - r) • (x 6 - x 0) := by
      have e : x 1 - x 2 = (x 1 - x 0) - (x 2 - x 0) := by abel
      rw [e, h1, h2]; module
    have := inner_comb3 (x 6 - x 0) _ _ _ _ _ _ _ hu
    rw [real_inner_comm (x 4 - x 0) (x 6 - x 0), real_inner_comm (x 5 - x 0) (x 6 - x 0), h56] at this
    have h' : ⟪x 6 - x 0, x 1 - x 2⟫ = -(⟪x 1, x 0 - x 6⟫ - ⟪x 2, x 0 - x 6⟫) := by
      rw [← inner_sub_left, real_inner_comm, ← inner_neg_right]; congr 1; abel
    linarith only [h12, this, h']
  have hk := real_final a b c p r al s _ _ hs hp hsal hr0 hq q66 hb1 hi hii hc
  have : 0 < al * ⟪F.N 7, x 5 - x 0⟫ := by rw [hn5]; exact mul_pos hm hk
  exact pos_of_mul_pos_right this hal.le

private theorem midG0SeamRT1H_proof : MidG0SeamRT1H := by
  intro x F s t hM hg h5 h60 ht ha5 ha0 h30 h40 h12 hq h1s
  obtain ⟨⟨⟨hO02, hO06, _⟩, _, _, _, hs, ht0, hx3, _⟩, _⟩ := hM
  have hE0 := mid_hE0 F hg
  subst ht
  exact (sign_core F hs hx3 hE0 h5 ha5 ha0 h12 hq).le

end

open Minimality.T24 Minimality.T24.SAT in
theorem middle_rupert_8 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x) (oR6 : MidG0SeamR.MidG0SeamR6) :
    HasInwardMotion (univ.image x) :=
  middle_rupert_7 hM hg oR6 midG0SeamRT1H_proof

end Minimality.MidG0SeamT1B
