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

end asm

end Minimality.TailClassC
