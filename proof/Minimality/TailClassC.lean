module

public import Minimality.TailK1cFinal
public import Minimality.TailK1aTies
public import Minimality.TailK1aZ16
public import Minimality.TailK1bQ45
public import Minimality.TailK2Closed
public import Minimality.TailLam2Neg

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

namespace Minimality.TailClassC

/-! ### (1) `A = (a - p) - C` -/

theorem A_eq (a p r c : ℝ) : r * a - p * c = (a - p) - (p * (c - 1) + a * (1 - r)) := by ring

theorem A_neg_of_pa {a p r c : ℝ} (hpa : a < p) (hC : 0 < p * (c - 1) + a * (1 - r)) :
    r * a - p * c < 0 := by
  rw [A_eq]; linarith

/-! ### (2a) K1c with `r < c` in place of `A < 0` -/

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

structure K1cLits3 (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hrc : Y 3 2 < Y 4 2
  hpa : Y 3 0 < Y 4 0
  hD0 : 0 < D0f (Y 3) (Y 4) (Y 5) s t
  hLamD : 0 ≤ LamD Y
  hLam2 : 0 < Lam2_244 Y
  h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4
  h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)
  hQq : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

theorem isRupert_tailK1c_rc {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (L : K1cLits3 (Yf x) s t)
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
  have hs1 : s < 1 := K1c_s_lt_one (facts_hxx H) L.hD0 hkW hlam hr1 hd4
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
  have z04 := tailK1c_z04 (Gm x) hGs (facts_hxx H) H.ht ha6 hd4 hlam hr1 hkW L.hD0 hR3A hR3Q hE1 hpd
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


theorem isRupert_tailK1c_rc' {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (hrc : Yf x 3 2 < Yf x 4 2)
    (hpa : Yf x 3 0 < Yf x 4 0) (hD0 : 0 < D0f (Yf x 3) (Yf x 4) (Yf x 5) s t)
    (hL : 0 ≤ LamD (Yf x)) (hQ : ¬ Q45HalfPred F) :
    IsRupert (Finset.univ.image x) := by
  have R := k1c_rows C hC hL
  exact isRupert_tailK1c_rc C hC ⟨hrc, hpa, hD0, hL, R.hLam2, R.h1, R.h2, R.h3, R.h4, R.hQq⟩ hQ
    (hf2_of C hC)

theorem lamD_expand {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hL : 0 ≤ LamD (Yf x)) :
    0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5) := by
  have H : Facts (Yf x) s t := C.facts
  have h := hL
  unfold LamD aD at h
  rw [det_eq_dt, det_eq_dt, H.hY0, H.hY2, H.hY6] at h
  exact h
end K1c

/-! ### (2b) K1a with `r < c` -/

section K1a
open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.SeamRoute2 Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.TailK2Facts Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst
  Minimality.TailK1Facts Minimality.TailSplit Minimality.T24.TailCerts Minimality.T24.M4
  Minimality.SeamT1Pos Minimality.TailK1aClose Minimality.TailK1aLits Minimality.TailK1aTies
  Minimality.TailFlipFacet Minimality.RowC01234N Minimality.TailK2Wire
  Minimality.TailK1bCert Minimality.TailK1bClosed
open Minimality.TailK2Close (Yf Gm Gm_symm Gm_pd Delta_ne60)

theorem K1aLits'_of_rc {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F)
    (hrc : Yf x 3 2 < Yf x 4 2) (hpa : Yf x 3 0 < Yf x 4 0)
    (hD0 : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t < 0)
    (hLamD : 0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)) :
    K1aLits' (Yf x) s t := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hs1 := K1a_s1 H hrc
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have hsg : 0 < (ptOf x).sg4 := by
    have := facts_b2x H
    have e : b2f (Yf x 4) = -(ptOf x).sg4 := by
      simp only [b2f, dt, e0, e2, e6, ptOf, Pt.sg4, Pt.W, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      simp; ring
    linarith
  have hd4 : 0 < d4P (ptOf x) := by rw [← e4']; exact H.d4
  have hd5 : 0 < d5P (ptOf x) := by rw [← e5']; exact H.d5
  have ha2 : 0 < a2P (ptOf x) := by rw [← a2']; exact H.a2
  have hLamD' : 0 ≤ LamDP (ptOf x) := by
    have e : Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)
        = LamDP (ptOf x) := by
      rw [a2f_eq', a6f_eq']; rfl
    rw [← e]; exact hLamD
  have hg : gd (ptOf x) < 0 := gd_eq C
  have F' : K1aFree s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact hg,
      by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD'⟩
  have kmv2 := ka_mv2 F'
  have kh2 := ka_h2 F'
  have kh3 := ka_h3 F'
  have kh4 := ka_h4 F'
  have kqb := ka_qb F'
  rw [← hP] at kmv2 kh2 kh3 kh4
  have hbq : Yf x 4 1 < Yf x 3 1 := (tailK1_lam_pos H hLamD).1
  have hlam : 0 < lamf (Yf x 3) (Yf x 4) := (tailK1_lam_pos H hLamD).2
  have hx := facts_hxx H
  have hgP : gP (Yf x 3) (Yf x 4) < 0 := hg
  have hsgP : 0 < sgP (Yf x 4) := hsg
  -- A1 = V > 0
  have hA1 : 0 < A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := id_A1 hx
    have ha2' : 0 < a2f (Yf x 4) (Yf x 5) := by rw [a2f_eq']; exact ha2
    have : 0 < t * A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
      rw [h]
      nlinarith [mul_pos (mul_pos H.ht ha2') (sub_pos.2 hr1), mul_pos H.p32 hsgP,
        mul_pos H.p32 (neg_pos.2 hgP)]
    exact pos_of_mul_pos_right this H.ht.le
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [id_kW hx]; nlinarith [mul_pos H.p32 hsgP]
  have hPq : 0 < Pqf (Yf x 3) (Yf x 4) := by
    unfold Pqf; nlinarith [mul_pos H.p40 (sub_pos.2 hbq), mul_pos H.p41 (sub_pos.2 hpa)]
  have hH : 0 < HP (Yf x 3) (Yf x 4) := by
    rw [id_H]
    have h1 : 0 < (Yf x 3 1 - Yf x 4 1) * Yf x 3 0 * sgP (Yf x 4) :=
      mul_pos (mul_pos (sub_pos.2 hbq) H.p30) hsgP
    have h2 : 0 < Yf x 4 1 * (Yf x 4 0 - Yf x 3 0) * (Yf x 3 0 + Wf (Yf x 3)) :=
      mul_pos (mul_pos H.p41 (sub_pos.2 hpa)) (by unfold Wf; linarith [H.p30])
    linarith
  have hLE : 0 < LEf (Yf x 3) (Yf x 4) (Yf x 5) s t := by
    rcases le_total (a1f (Yf x 4) (Yf x 5)) (a6f (Yf x 4) (Yf x 5)) with h | h
    · unfold LEf
      have h1 : 0 ≤ (a6f (Yf x 4) (Yf x 5) - a1f (Yf x 4) (Yf x 5)) * (-D0f (Yf x 3) (Yf x 4) (Yf x 5) s t) :=
        mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hD0.le)
      have h2 : 0 < lamf (Yf x 3) (Yf x 4) * Pqf (Yf x 3) (Yf x 4) * A1f (Yf x 3) (Yf x 4) (Yf x 5) :=
        mul_pos (mul_pos hlam hPq) hA1
      linarith
    · rcases h.lt_or_eq with h | h
      · rw [id_LE hx]
        have h1 := mul_pos hA1 hH
        have h2 : 0 < (a1f (Yf x 4) (Yf x 5) - a6f (Yf x 4) (Yf x 5)) * (1 - s)
            * lamf (Yf x 3) (Yf x 4) * kWf (Yf x 3) (Yf x 4) :=
          mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hlam) hkW
        linarith
      · rw [id_LE hx, h]
        simp only [sub_self, zero_mul, add_zero]
        exact mul_pos hA1 hH
  refine ⟨hs1, hpa, hrc, hD0, hA1, hkW, hLE, hLamD, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Lam2_eq H]; exact kmv2
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id (s := s) (t := t)]; exact kqb.2

theorem isRupert_tailK1a_rc {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F)
    (hrc : Yf x 3 2 < Yf x 4 2) (hpa : Yf x 3 0 < Yf x 4 0)
    (hD0 : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t < 0)
    (hLamD : 0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)) :
    IsRupert (Finset.univ.image x) :=
  isRupert_tailK1a_core' C (K1aLits'_of_rc C hcl hrc hpa hD0 hLamD)
    (Minimality.TailK1aZ16.z16Id_holds (Gm x) (Gm_symm x) (facts_hxx C.facts))
end K1a

/-! ### (4) assembly -/

section asm
open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.TailSplit Minimality.TailK2Facts Minimality.TailK2Wire
  Minimality.T24.TailCerts Minimality.T24.ResidueRows Minimality.TailK1bQ45 Minimality.H21
  Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.TailK1aClose Minimality.TailK1aLits
  Minimality.TailK1Facts Minimality.TailFlipFacet Minimality.RowC01234N Minimality.TailK1bCert
  Minimality.TailK1bClosed
open Minimality.TailK2Close (Yf)

theorem classC_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hQ : ¬ T24.Q45HalfPred F)
    (hpne : Yf x 3 0 ≠ Yf x 4 0)
    (hD0ne : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t ≠ 0)
    (hR : ¬ CellK2 x → 0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 →
      IsRupert (Finset.univ.image x)) :
    IsRupert (Finset.univ.image x) := by
  by_cases hK2 : CellK2 x
  · exact Minimality.TailK2Closed.tailK2_closed' C hcl hK2
  by_cases hL : 0 ≤ LamD (Yf x)
  · rcases lt_or_gt_of_ne hpne with hpa | hpa
    · by_cases hrc : Yf x 3 2 < Yf x 4 2
      · rcases lt_or_gt_of_ne hD0ne with hD0 | hD0
        · exact isRupert_tailK1a_rc C hcl hrc hpa hD0 (lamD_expand C hL)
        · exact isRupert_tailK1c_rc' C hcl hrc hpa hD0 hL hQ
      · exact hR hK2 hL hpa (not_lt.1 hrc)
    · exact tailK1b_closed' C hcl hpa hL hQ
  · exact Minimality.TailLam2Neg.tail_lam_neg_rupert' F C.hs C.ht C.hx3
      (T24.TailCerts.frameE_det_ne_of_fac F) (not_le.1 hL) C.hnf
end asm

end Minimality.TailClassC
