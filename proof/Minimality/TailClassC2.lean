module

public import Minimality.TailClassC
public import Minimality.TailK1bQ45

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailClassC2

/-! ### Part 1: K1c with `0 <= D0` -/

section K1c
open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N
  Minimality.TailK1cClose Minimality.TailK1cClose2 Minimality.SeamT1Pos Minimality.TailK1cTies
  Minimality.TailK1bCert Minimality.TailK1bClosed Minimality.TailK1aClose Minimality.TailK1cFinal

theorem K1c_s_lt_one' {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ} (hx : Hx3 P3 P4 P5 s t)
    (hD0 : 0 ≤ D0f P3 P4 P5 s t) (hkW : 0 < kWf P3 P4) (hlam : 0 < lamf P3 P4)
    (hr1 : P3 2 < 1) (hd4 : 0 < d4f P3 P4) : s < 1 := by
  rw [D0_a' hx] at hD0
  have h1 : 0 < kWf P3 P4 * ((1 - s) * lamf P3 P4 - d4f P3 P4) := by
    nlinarith [mul_pos (mul_pos hlam (sub_pos.2 hr1)) hd4]
  have h2 : 0 < (1 - s) * lamf P3 P4 - d4f P3 P4 := pos_of_mul_pos_right h1 hkW.le
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (sub_nonneg.2 hn) hlam.le]

theorem tailK1c_z04' (G : Matrix (Fin 3) (Fin 3) ℝ) (hGs : Gᵀ = G) {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}
    (hx : Hx3 P3 P4 P5 s t) (ht : 0 < t) (ha6 : 0 < a6f P4 P5) (hd4 : 0 < d4f P3 P4)
    (hlam : 0 < lamf P3 P4) (hr1 : P3 2 < 1) (hkW : 0 < kWf P3 P4) (hD0 : 0 ≤ D0f P3 P4 P5 s t)
    (hR3A : 0 ≤ R3Af G P3 P4) (hR3Q : 0 ≤ R3Qf G P3 P4 P5) (hE1 : 0 ≤ E1f G P3 P4)
    (hpd : 0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :
    0 < (G *ᵥ (P4 - e0)) ⬝ᵥ (P3 - e6) := by
  have hD0e := D0_a' hx
  have ha' : 0 < (1 - s) * lamf P3 P4 - d4f P3 P4 := by
    by_contra hneg
    push Not at hneg
    rw [hD0e] at hD0
    nlinarith [mul_nonneg hkW.le (neg_nonneg.2 hneg),
      mul_pos (mul_pos hlam (sub_pos.2 hr1)) hd4]
  have hb := tailK1_basis G hGs hx (P3 - e6)
  rw [Nal_36 hx, Nka_36 hx, Nc0_36 hx] at hb
  by_contra hneg
  push Not at hneg
  have h1 : 0 ≤ t * a6f P4 P5 * ((1 - s) * lamf P3 P4 - d4f P3 P4) * R3Af G P3 P4 :=
    mul_nonneg (mul_pos (mul_pos ht ha6) ha').le hR3A
  have h2 : 0 ≤ (1 - P3 2) * lamf P3 P4 * (t * R3Qf G P3 P4 P5 + lamf P3 P4 * E1f G P3 P4) :=
    mul_nonneg (mul_pos (sub_pos.2 hr1) hlam).le
      (add_nonneg (mul_nonneg ht.le hR3Q) (mul_nonneg hlam.le hE1))
  have h3 : 0 < (1 - P3 2) * d4f P3 P4 ^ 2 * ((G *ᵥ (P4 - e0)) ⬝ᵥ (P4 - e0)) :=
    mul_pos (mul_pos (sub_pos.2 hr1) (pow_pos hd4 2)) hpd
  nlinarith [mul_nonneg hD0 (neg_nonneg.2 hneg)]

structure K1cLits3' (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hrc : Y 3 2 < Y 4 2
  hpa : Y 3 0 < Y 4 0
  hD0 : 0 ≤ D0f (Y 3) (Y 4) (Y 5) s t
  hLamD : 0 ≤ LamD Y
  hLam2 : 0 < Lam2_244 Y
  h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4
  h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)
  hQq : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

theorem isRupert_tailK1c_rc'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (L : K1cLits3' (Yf x) s t)
    (hQ : ¬ Q45HalfPred F) (hf2 : 0 < ⟪F.N 2, x 3 - x 6⟫) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hx := EdgeViewLink.inj_of_fac24 F
  have hr1 := r_lt_one_of_classC hC
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hd4 := facts_d4x H
  have hd0 := facts_d0x H
  have ha6 := facts_a6x H
  have hb2 := facts_b2x H
  have hgdet : (Matrix.of ![Yf x 4 - Yf x 0, Yf x 6 - Yf x 0, Yf x 3 - Yf x 2]).det < 0 := C.hg
  have hg : gf (Yf x 3) (Yf x 4) < 0 := by
    have h := hgdet
    rw [det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [kW_eq]; nlinarith [mul_pos H.p32 (neg_pos.2 hb2)]
  have hLamDf : 0 ≤ LamDf (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := L.hLamD
    unfold LamD aD at h
    rw [det_eq_dt, det_eq_dt, H.hY0, H.hY2, H.hY6] at h
    exact h
  obtain ⟨hbq, hlam⟩ := lam_pos (facts_hxx H) hd0 hd4 H.p41 H.p31 H.ht hLamDf
  have hpa := L.hpa
  have hrc : Yf x 3 2 < Yf x 4 2 := L.hrc
  have hs1 : s < 1 := K1c_s_lt_one' (facts_hxx H) L.hD0 hkW hlam hr1 hd4
  have hl3 := l3_pos hE H C.hx3 hs1 hQ hpa hrc
  have hD : 0 < Yf x 4 0 * (1 - Yf x 3 2) - Yf x 3 0 * (1 - Yf x 4 2) := by
    have := hC.hD; rwa [Dcls_eq H] at this
  have hPent := pent_of H hr1 C.hq1 hD hlam
  have hl1 : 0 < l1f (Yf x 3) (Yf x 4) := by unfold l1f; nlinarith [hD]
  have hl23 : 0 < l23f (Yf x 4) := by unfold l23f; linarith [C.hA4]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H L.hLam2 hW hr1 L.h1 L.h2 L.h3 L.h4 E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW hgdet L.hQq E hEp hnotE
  have re1 := Minimality.TailRowsE.e1_of_not_rupert H hpa hbq hrc E hEp hnotE
  rw [hG, ← Gm_eq] at r3a r3q re1
  have hGs := Gm_symm x
  have hR3A : 0 ≤ R3Af (Gm x) (Yf x 3) (Yf x 4) := by
    have h := r3a; rw [H.hY0] at h; exact h
  have hR3Q : 0 ≤ R3Qf (Gm x) (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := r3q; rw [H.hY0] at h; exact h
  have hE1 : 0 ≤ E1f (Gm x) (Yf x 3) (Yf x 4) := by
    have h := re1; rw [H.hY6] at h; exact h
  have hpd : 0 < ((Gm x) *ᵥ (Yf x 4 - e0)) ⬝ᵥ (Yf x 4 - e0) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 1
    simp [e0] at this; linarith [H.p41]
  have hpd34 : 0 < ((Gm x) *ᵥ (Yf x 3 - Yf x 4)) ⬝ᵥ (Yf x 3 - Yf x 4) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 0
    simp at this; linarith
  have hpd46 : 0 < ((Gm x) *ᵥ (Yf x 4 - e6)) ⬝ᵥ (Yf x 4 - e6) := by
    refine Gm_pd hE _ fun h => ?_
    have := congrFun h 1
    simp [e6] at this; linarith [H.p41]
  have z04 := tailK1c_z04' (Gm x) hGs (facts_hxx H) H.ht ha6 hd4 hlam hr1 hkW L.hD0 hR3A hR3Q hE1 hpd
  have z43 := z43_pos (Gm x) (Yf x 3) (Yf x 4) hE1 hpd34
  have z64 := z64_pos (Gm x) hGs (Yf x 3) (Yf x 4) hE1 hpd46
  have z04' : 0 < ((Gm x) *ᵥ (Yf x 3 - e6)) ⬝ᵥ (Yf x 4 - e0) := by
    rw [dot_symm (Gm x) hGs]; exact z04
  have z12 := tailK1c_z12 (facts_hxx H) H.ht ha6 ((Gm x) *ᵥ (Yf x 3 - e6)) hl1 hl23 hl3 z04' z43 z64
  have e6' : Yf x 3 - Yf x 6 = Yf x 3 - e6 := by rw [H.hY6]
  have f04 : 0 < ⟪x 4 - x 0, x 3 - x 6⟫ := by
    rw [inner_u hE, e6', H.hY0]; exact z04'
  have f43 : 0 < ⟪x 3 - x 4, x 3 - x 6⟫ := by
    rw [inner_u hE, e6']; exact z43
  have f12 : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    rw [inner_u hE, e6', H.hY1, H.hY2]
    simpa [dotProduct, Fin.sum_univ_three] using z12
  have hc0 := hC.facing0
  rcases lt_or_ge 0 (Y1c x) with h1 | h1 <;> rcases lt_or_ge (Y2c x) 0 with h2 | h2
  · exact hnot (cell_pm' hx hE hPent h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_pp' H hx hE hPent hr1 h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_mm' H hx hE hPent hbq h1 h2 hc0 hf2 f04 f12 f43)
  · exact hnot (cell_mp' H hx hE hPent hbq hr1 h1 h2 hc0 hf2 f04 f12 f43)


theorem isRupert_tailK1c_rc'_ge {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hrc : Yf x 3 2 < Yf x 4 2)
    (hpa : Yf x 3 0 < Yf x 4 0) (hD0 : 0 ≤ D0f (Yf x 3) (Yf x 4) (Yf x 5) s t)
    (hL : 0 ≤ LamD (Yf x)) (hQ : ¬ Q45HalfPred F) :
    IsRupert (Finset.univ.image x) := by
  have R := k1c_rows C hC hL
  exact isRupert_tailK1c_rc'' C hC ⟨hrc, hpa, hD0, hL, R.hLam2, R.h1, R.h2, R.h3, R.h4, R.hQq⟩ hQ
    (hf2_of C hC)

end K1c

/-! ### Part 2: K1b with `a <= p` -/

section K1b
open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts
  Minimality.TailK1bCert Minimality.TailK1Facts Minimality.TailK1bClosed Minimality.TailK1bQ45

section ids
variable {s t a b c d e f : ℝ}
local notation "Q" => mkP s t a b c d e f

structure K1bFree' (s t a b c d e f : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hp : 0 < (mkP s t a b c d e f).p
  hb : 0 < (mkP s t a b c d e f).b
  hc : 0 < (mkP s t a b c d e f).c
  hf : 0 < (mkP s t a b c d e f).f
  hr0 : 0 < (mkP s t a b c d e f).r
  hq1 : 1 < (mkP s t a b c d e f).q
  hr1 : (mkP s t a b c d e f).r < 1
  hsg : 0 < (mkP s t a b c d e f).sg4
  hd4 : 0 < d4P (mkP s t a b c d e f)
  hd5 : 0 < d5P (mkP s t a b c d e f)
  hg : gd (mkP s t a b c d e f) < 0
  ha1 : 0 < -(mkP s t a b c d e f).n0
  ha2 : 0 < a2P (mkP s t a b c d e f)
  hLamD : 0 ≤ LamDP (mkP s t a b c d e f)
  hC : 0 < CcP (mkP s t a b c d e f)
  hpa : (mkP s t a b c d e f).a ≤ (mkP s t a b c d e f).p
  hale : (mkP s t a b c d e f).a ≤ 1

variable (H : K1bFree' s t a b c d e f)
include H

theorem k_W' : 0 < (Q).W := by
  have := H.hq1; have := H.hr0; unfold Pt.W; linarith
theorem k_d0' : 0 < d0P Q := by
  have := k_W' H; have := H.hp; unfold d0P; linarith
theorem k_rho' : 0 < (Q).rho42 := by
  rw [rho42_id]; nlinarith [mul_pos H.hr0 H.hsg, H.hg]
theorem k_Gam' : 0 < (Q).Gam := by
  have h : 0 < t * (Q).Gam := by
    rw [Gam_id]; nlinarith [mul_pos H.hs (k_rho' H), mul_pos (sub_pos.2 H.hr1) (k_d0' H)]
  exact pos_of_mul_pos_right h H.ht.le
theorem k_qb' : (Q).b < (Q).q ∧ 0 < lamP Q := by
  have h1 : 0 < d0P Q * ((Q).q - (Q).b) := by
    rw [d0q_id]; nlinarith [mul_pos (lt_trans zero_lt_one H.hq1) H.hd4, mul_nonneg H.ht.le H.hLamD]
  have h2 : 0 < (Q).q - (Q).b := pos_of_mul_pos_right h1 (k_d0' H).le
  have h3 : 0 < ((Q).q - (Q).b) * lamP Q := by
    rw [lamq_id]; nlinarith [mul_pos H.hb H.hd4, mul_nonneg H.ht.le H.hLamD]
  exact ⟨by linarith, pos_of_mul_pos_right h3 h2.le⟩
theorem k_mv2' : 0 < (Q).mv2 := by
  have h : 0 < t * (Q).mv2 := by
    rw [mv2_id]
    nlinarith [mul_pos (mul_pos H.ht H.ha2) (sub_pos.2 H.hr1), mul_pos H.hr0 H.hsg,
      mul_pos H.hr0 (neg_pos.2 H.hg)]
  exact pos_of_mul_pos_right h H.ht.le
theorem k_n2' : (Q).n2 ≤ 0 := by
  have h : 0 ≤ -(t * (Q).n2) := by
    rw [n2_id]
    nlinarith [mul_nonneg (sub_nonneg.2 (k_qb' H).1.le) (sub_nonneg.2 H.hale),
      mul_nonneg H.hb.le (sub_nonneg.2 H.hpa)]
  by_contra hn; push Not at hn
  nlinarith [mul_pos H.ht hn]
theorem k_v1' : 0 < (Q).v1 := by
  rw [v1_id]; nlinarith [mul_pos H.hp H.ha1, mul_nonneg (k_W' H).le (neg_nonneg.2 (k_n2' H))]
theorem k_cr' : (Q).r < (Q).c := by
  have h : 0 < (Q).p * ((Q).c - (Q).r) := by
    rw [c_id]; nlinarith [mul_nonneg (sub_nonneg.2 H.hpa) (sub_pos.2 H.hr1).le, H.hC]
  have := pos_of_mul_pos_right h H.hp.le
  linarith
theorem k_hN' : 0 ≤ ((Q).q - 1) * ((Q).c - (Q).r) - (Q).r * ((Q).b - (Q).q) := by
  have := k_cr' H; have := (k_qb' H).1
  nlinarith [mul_pos (sub_pos.2 H.hq1) (sub_pos.2 (k_cr' H)), mul_pos H.hr0 (sub_pos.2 this)]
theorem k_h2' : 0 < ((Q).c - 1) * (Q).p + d4P Q := by
  have h : 0 < d0P Q * (((Q).c - 1) * (Q).p + d4P Q) := by
    rw [h2_id]; nlinarith [mul_pos H.hp (k_rho' H), mul_pos (k_W' H) H.hd4]
  exact pos_of_mul_pos_right h (k_d0' H).le
theorem k_f1' : (Q).f < 1 := by
  have h : 0 < d0P Q * (1 - (Q).f) := by
    have := d5_id (s := s) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    have := H.hd5; have := k_Gam' H; nlinarith
  have := pos_of_mul_pos_right h (k_d0' H).le
  linarith
theorem k_h3' : 0 < ((Q).c - 1) * d5P Q + d4P Q * (1 - (Q).f) := by
  rcases le_or_gt (Q).c 1 with hc | hc
  · rw [h3_id]; nlinarith [mul_nonneg (sub_nonneg.2 hc) (k_Gam' H).le,
      mul_pos (sub_pos.2 (k_f1' H)) (k_rho' H)]
  · nlinarith [mul_pos (sub_pos.2 hc) H.hd5, mul_pos H.hd4 (sub_pos.2 (k_f1' H))]
theorem k_h4' : 0 < (Q).c * (d0P Q - d5P Q) - (Q).f * (d0P Q - d4P Q) := by
  rw [h4_id]; nlinarith [mul_pos H.hf (k_rho' H), mul_pos H.hc (k_Gam' H)]
theorem k_v0' : 0 ≤ (Q).v0 := by
  have h : 0 ≤ t * (Q).v0 := by
    rw [v0_id]
    nlinarith [mul_nonneg (sub_nonneg.2 H.hpa) (k_qb' H).2.le, mul_nonneg (sub_nonneg.2 H.hale) H.hd4.le]
  by_contra hn; push Not at hn
  nlinarith [mul_pos H.ht (neg_pos.2 hn)]
theorem k_D' : 0 < (Q).D := by
  unfold Pt.D; nlinarith [mul_nonneg (k_W' H).le (sub_nonneg.2 H.hale), mul_pos H.hp H.hb]
theorem k_Dl' : 0 < (Q).Dl := by
  rw [Dl_id]; nlinarith [mul_pos (k_W' H) H.hf, k_Gam' H]
theorem k_CB' : 0 ≤ (Q).CB := by
  rw [CB_id']
  have := k_W' H; have := k_D' H; have := k_rho' H; have := k_v0' H; have := k_mv2' H
  have := (k_qb' H).2; have := k_Gam' H
  have h1 : 0 ≤ (Q).f * (Q).W * (Q).D * (Q).rho42 * (Q).v0 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_pos H.hf (k_W' H)).le (k_D' H).le) (k_rho' H).le) (k_v0' H)
  have h2 : 0 < (Q).b * (Q).p * (Q).mv2 * lamP Q * (Q).Gam :=
    mul_pos (mul_pos (mul_pos (mul_pos H.hb H.hp) (k_mv2' H)) (k_qb' H).2) (k_Gam' H)
  linarith
end ids

theorem tailK1b_false'' (P : Pt) (g00 g11 g22 g01 g02 g12 : ℝ)
    (hA : 0 ≤ bil g00 g11 g22 g01 g02 g12 (P.a - 1) P.b P.c P.p P.W 0)
    (hQ : 0 ≤ bil g00 g11 g22 g01 g02 g12 (1 - P.d) (-P.e) (-P.f) P.rho40 P.rho41 P.rho42)
    (hC : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 0 P.v0 P.v1 P.v2)
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0) (h22 : 0 < g22)
    (hsq : 0 ≤ bil g00 g11 g22 g01 g02 g12 P.p P.W 0 P.p P.W 0)
    (hp : 0 < P.p) (hW : 0 < P.W) (hb : 0 < P.b) (hc : 0 < P.c) (he : 0 < P.e)
    (hf : 0 < P.f) (hrho : 0 < P.rho42) (hmv : 0 < P.mv2) (ha1 : P.a ≤ 1)
    (hDl : 0 < P.Dl) (hn2 : P.n2 ≤ 0) (hGam : 0 < P.Gam) (hCB : 0 ≤ P.CB) : False := by
  have hD : 0 < P.D := by
    unfold Pt.D; nlinarith [mul_nonneg hW.le (sub_nonneg.2 ha1), mul_pos hp hb]
  have hmk : P.mk4 < 0 := by
    unfold Pt.mk4
    nlinarith [mul_nonneg hW.le (sub_nonneg.2 ha1), mul_pos hp (add_pos hb hc)]
  have hWs : P.W * P.sg4 = P.rho42 + P.b * (P.W + P.p) := by
    unfold Pt.sg4 Pt.rho42; ring
  have hsg : 0 < P.sg4 := by
    have : 0 < P.W * P.sg4 := by rw [hWs]; nlinarith [mul_pos hb (add_pos hW hp)]
    exact pos_of_mul_pos_right this hW.le
  have hcA : P.c * P.CA = P.CB + P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f) := by
    unfold Pt.CB; ring
  have hpos : 0 < P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f) := by
    have := mul_pos he hrho
    have := mul_pos (mul_pos hW hsg) hf
    exact mul_pos (mul_pos (mul_pos hD hp) hmv) (by linarith)
  have hCA : 0 < P.CA := pos_of_mul_pos_right (by rw [hcA]; linarith) hc.le
  have hCQ : 0 < P.CQ := by unfold Pt.CQ; positivity
  have hCC : 0 < P.CC := by unfold Pt.CC; positivity
  have hC2 : 0 < P.C2 := by unfold Pt.C2; positivity
  have hCM : 0 ≤ P.CM := by
    unfold Pt.CM
    have h1 : 0 ≤ P.n2 * P.mk4 := mul_nonneg_of_nonpos_of_nonpos hn2 hmk.le
    have := mul_nonneg (mul_nonneg (mul_nonneg hp.le h1) hb.le) hGam.le
    nlinarith [this]
  have hid := tailK1b_identity P g00 g11 g22 g01 g02 g12
  have t1 := mul_nonneg hCA.le hA
  have t2 := mul_nonneg hCQ.le hQ
  have t3 := mul_nonneg hCC.le hC
  have t4 := mul_pos hC2 (by linarith : 0 < g22 - g12)
  have h5 : 0 ≤ -(P.p * g02 + P.W * g12) := by
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 h02), mul_nonneg hW.le (neg_nonneg.2 h12)]
  have t5 := mul_nonneg hCB h5
  have t6 := mul_nonneg hCM hsq
  linarith

/-- Wired closer with the K1b literals still as hypotheses (`ha1` weakened to `a <= 1`). -/
theorem tailK1b_core'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t)
    (ha1 : Yf x 4 0 ≤ 1) (hn2 : (ptOf x).n2 ≤ 0) (hDl : 0 < (ptOf x).Dl)
    (hGam : 0 < (ptOf x).Gam) (hCB : 0 ≤ (ptOf x).CB)
    (hr : Yf x 3 2 < 1)
    (h1 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 + Yf x 3 2 - 1) - Yf x 4 1 * Yf x 3 0)
    (h2 : 0 < (Yf x 4 2 - 1) * Yf x 3 0 + dD (Yf x) 4)
    (h3 : 0 < (Yf x 4 2 - 1) * dD (Yf x) 5 + dD (Yf x) 4 * (1 - Yf x 5 2))
    (h4 : 0 < Yf x 4 2 * (dD (Yf x) 0 - dD (Yf x) 5) - Yf x 5 2 * (dD (Yf x) 0 - dD (Yf x) 4))
    (hQq : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2)))
    (hLam1 : 0 < Lam244 (Yf x)) (hLam2 : 0 < Lam2_244 (Yf x))
    (ha : aD (Yf x) 6 ≤ aD (Yf x) 2)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H hLam2 hW hr h1 h2 h3 h4 E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW C.hg hQq E hEp hnotE
  have rC := c01234n_A_of_not_rupert H hLam1 hLam2 ha hN E hEp hnotE
  rw [hG, ← Gm_eq] at r3a r3q rC
  rw [mulDot _ (Gm_symm x)] at r3a r3q rC
  have hA' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      ((ptOf x).a - 1) (ptOf x).b (ptOf x).c (ptOf x).p (ptOf x).W 0 := by
    refine le_of_le_of_eq r3a ?_
    simp only [Minimality.TailRowsC.rho3a, ptOf, Pt.W, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    simp
  have hQ' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      (1 - (ptOf x).d) (-(ptOf x).e) (-(ptOf x).f) (ptOf x).rho40 (ptOf x).rho41
      (ptOf x).rho42 := by
    refine le_of_le_of_eq r3q ?_
    simp only [ptOf, Pt.rho40, Pt.rho41, Pt.rho42, Pt.sg4, Pt.W, Pi.sub_apply, H.hY0, H.hY1,
      H.hY2, H.hY6]
    simp
  have hC' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      1 0 0 (ptOf x).v0 (ptOf x).v1 (ptOf x).v2 := by
    refine le_of_le_of_eq rC ?_
    rw [rho244_eq H 0, rho244_eq H 1, rho244_eq H 2]
    simp only [Pi.sub_apply, H.hY0, H.hY1]
    simp
  have hOB02 : (Gm x) 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have hOB12 : (Gm x) 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have h22 : 0 < Gm x 2 2 := by
    have := Gm_pd hE ![0, 0, 1] (fun h => by have := congrFun h 2; simp at this)
    rw [mulDot _ (Gm_symm x)] at this
    simpa [bil] using this
  have hsq : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      (ptOf x).p (ptOf x).W 0 (ptOf x).p (ptOf x).W 0 := by
    have := Gm_pd hE ![Yf x 3 0, Yf x 3 1 + Yf x 3 2 - 1, 0]
      (fun h => by have := congrFun h 0; simp at this; linarith [H.p30])
    rw [mulDot _ (Gm_symm x)] at this
    simpa [ptOf, Pt.W] using this.le
  have hrho : 0 < (ptOf x).rho42 := by
    simp only [ptOf, Pt.rho42, Pt.W]; linarith
  exact tailK1b_false'' (ptOf x) _ _ _ _ _ _ hA' hQ' hC' hOB02 hOB12 h22 hsq H.p30 hW H.p41 H.p42
    H.p51 H.p52 hrho (by rw [← Lam2_eq H]; exact hLam2) ha1 hDl hn2 hGam hCB

/-! ### Wiring: all named literals derived -/

/-- **K1b closer, all literals derived.**  Only `a <= 1` (`hale`) is left as a named literal;
the K1b cell `A < 0` is not used. -/
theorem tailK1b_closed'' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 ≤ Yf x 3 0)
    (hL : 0 ≤ LamD (Yf x)) (hale : Yf x 4 0 ≤ 1) :
    IsRupert (Finset.univ.image x) := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hCc : 0 < CcP (ptOf x) := by
    have := hcl.hD; rw [Dcls_eq H] at this
    unfold CcP ptOf; simp only; nlinarith [this]
  have hsg : 0 < (ptOf x).sg4 := by
    have := facts_b2x H
    have e : b2f (Yf x 4) = -(ptOf x).sg4 := by
      simp only [b2f, dt, e0, e2, e6, ptOf, Pt.sg4, Pt.W, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      simp; ring
    linarith
  have hd4 : 0 < d4P (ptOf x) := by rw [← e4']; exact H.d4
  have hd5 : 0 < d5P (ptOf x) := by rw [← e5']; exact H.d5
  have ha1 : 0 < -(ptOf x).n0 := by rw [← a1']; exact H.a1
  have ha2 : 0 < a2P (ptOf x) := by rw [← a2']; exact H.a2
  have hLamD : 0 ≤ LamDP (ptOf x) := by
    have : LamD (Yf x) = LamDP (ptOf x) := by
      unfold LamD LamDP; rw [a2', a6']; rfl
    rw [← this]; exact hL
  have F' : K1bFree' s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact gd_eq C,
      by rw [← hP]; exact ha1, by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD,
      by rw [← hP]; exact hCc, by rw [← hP]; exact hpa, by rw [← hP]; exact hale⟩
  have kn2 := k_n2' F'
  have kDl := k_Dl' F'
  have kGam := k_Gam' F'
  have kCB := k_CB' F'
  have krho := k_rho' F'
  have kv1 := k_v1' F'
  have kmv2 := k_mv2' F'
  have kv0 := k_v0' F'
  have kN := k_hN' F'
  have kh2 := k_h2' F'
  have kh3 := k_h3' F'
  have kh4 := k_h4' F'
  have klam := (k_qb' F').2
  rw [← hP] at kn2 kDl kGam kCB krho kv1 kmv2 kv0 kN kh2 kh3 kh4
  refine tailK1b_core'' C hale kn2 kDl kGam kCB hr1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold Pt.rho42 Pt.W ptOf at krho; simp only at krho; linarith
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id]; exact klam
  · rw [Lam1_eq H]; exact kv1
  · rw [Lam2_eq H]; exact kmv2
  · rw [a6', a2']
    have hv := kv0
    unfold Pt.v0 at hv
    have hp0 : 0 < (ptOf x).p := H.p30
    have : 0 ≤ (ptOf x).n1 - (ptOf x).n2 := by
      by_contra hn; push Not at hn
      nlinarith [mul_pos hp0 (neg_pos.2 hn)]
    unfold a2P a6P; linarith
  · exact kN



/-- Pure core: `s < 1` on K1b. -/
theorem s_lt_one_core' {s t a c f p r : ℝ} (ht : 0 < t) (ha : 0 < a) (hc : 0 < c)
    (hf : 0 < f) (hr : r < 1) (hre : r = s * c + t * f) (hpa : a ≤ p)
    (hC : 0 < p * (c - 1) + a * (1 - r)) : s < 1 := by
  by_contra h
  push Not at h
  have hcr : c < r := by
    rw [hre]; nlinarith [mul_pos ht hf, mul_nonneg hc.le (sub_nonneg.2 h)]
  nlinarith [mul_nonneg (sub_nonneg.2 hpa) (sub_pos.2 (hcr.trans hr)).le, mul_pos ha (sub_pos.2 hcr)]

/-- Pure core: `a ≤ 1` data: if `a > 1` then `d > 1`. -/
theorem d_gt_one_core' {s t a d p : ℝ} (ht : 0 < t) (hs1 : s < 1) (hpa : a ≤ p)
    (hp : p = 1 + s * (a - 1) + t * (d - 1)) (h : 1 < a) : 1 < d := by
  by_contra hd
  push Not at hd
  nlinarith [mul_nonneg ht.le (sub_nonneg.2 hd), mul_pos (sub_pos.2 h) (sub_pos.2 hs1)]

theorem s_lt_one_K1b' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 ≤ Yf x 3 0) : s < 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hD := hcl.hD
  rw [Dcls_eq H] at hD
  obtain ⟨-, h2⟩ := frame_rows H
  exact s_lt_one_core' C.ht H.p40 H.p42 H.p52 (r_lt_one_of_classC hcl) h2 hpa
    (by nlinarith [hD])

theorem a_le_one_K1b' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hQ : ¬ T24.Q45HalfPred F) (hs1 : s < 1)
    (hpa : Yf x 4 0 ≤ Yf x 3 0) : Yf x 4 0 ≤ 1 := by
  have H : Facts (Yf x) s t := C.facts
  have hE := T24.TailCerts.frameE_det_ne_of_fac F
  obtain ⟨h0, -⟩ := frame_rows H
  by_contra h
  push Not at h
  have hd : 1 < Yf x 5 0 := d_gt_one_core' C.ht hs1 hpa h0 h
  apply hQ
  refine T24.Reg.q45HalfPred_of_gt F ?_ ?_
  · rw [← (HeadLeafR.eo hE 4).1]; exact h
  · rw [← (HeadLeafR.eo hE 5).1]; exact hd

theorem tailK1b_closed''' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 ≤ Yf x 3 0)
    (hL : 0 ≤ LamD (Yf x)) (hQ : ¬ T24.Q45HalfPred F) :
    IsRupert (Finset.univ.image x) :=
  tailK1b_closed'' C hcl hpa hL (a_le_one_K1b' C hQ (s_lt_one_K1b' C hcl hpa) hpa)
end K1b

/-! ### Part 3: assembly -/

section asm
open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.TailSplit Minimality.TailK2Facts Minimality.TailK2Wire
  Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailK1bQ45 Minimality.H21
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.TailK1aClose Minimality.TailK1aLits
  Minimality.TailK1Facts Minimality.TailFlipFacet Minimality.RowC01234N Minimality.TailK1bCert
  Minimality.TailK1bClosed Minimality.TailClassC
open Minimality.TailK2Close (Yf)

theorem classC_rupert' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hQ : ¬ T24.Q45HalfPred F)
    (hR : ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 →
      IsRupert (Finset.univ.image x)) :
    IsRupert (Finset.univ.image x) := by
  by_cases hK2 : CellK2 x
  · exact Minimality.TailK2Closed.tailK2_closed' C hcl hK2
  by_cases hL : 0 ≤ LamD (Yf x)
  · by_cases hpa : Yf x 4 0 ≤ Yf x 3 0
    · exact tailK1b_closed''' C hcl hpa hL hQ
    · have hpa' : Yf x 3 0 < Yf x 4 0 := not_le.1 hpa
      by_cases hrc : Yf x 3 2 < Yf x 4 2
      · rcases lt_or_ge (D0f (Yf x 3) (Yf x 4) (Yf x 5) s t) 0 with hD0 | hD0
        · exact isRupert_tailK1a_rc C hcl hrc hpa' hD0 (lamD_expand C hL)
        · exact isRupert_tailK1c_rc'_ge C hcl hrc hpa' hD0 hL hQ
      · exact hR hK2 hL hpa' (not_lt.1 hrc)
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' F C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 hL) C.hnf
end asm

end Minimality.TailClassC2
