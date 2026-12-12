module

public import Minimality.TailClassC2
public import Minimality.TailLam2Split

@[expose] public section

/-!
# TailQ45Rewire: A298 §2 reduction of `TailQ45CoreOpen` via `TailClassC2`

Verifies Carbon's A298 §2 audit: `TailClassC2.classC_rupert'` only uses `¬ Q45HalfPred F` in two
places (`a_le_one_K1b'` and `TailK1cClose2.a_le_one_of` via `l3_pos`), both solely to prove
`Yf x 4 0 ≤ 1` (`a ≤ 1`).

Thus `TailLam2Split.TailQ45CoreOpen` reduces directly to three named sub-cases:
* `TailQ45K1bA1`: K1b (`a ≤ p`) with `s < 1`, `1 < a`, `1 < d`, `1 < p`;
* `TailQ45K1cA1`: K1c (`p < a`, `r < c`, `0 ≤ D0f`) with `s < 1`, `1 < a`, `1 < d`, `1 < p`;
* `TailQ45ResR`: Residue R (`p < a`, `c ≤ r`, `¬ CellK2`) under `Q45HalfPred F`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.TailQ45Rewire

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell
  Minimality.EdgeTilt Minimality.T24.SAT Minimality.T24 Minimality.Frame Minimality.CoverOB1
  Minimality.T24.ResidueRows Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2
  Minimality.TailSplit Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet
  Minimality.TailRowsC Minimality.MidAssembly Minimality.TailK2Wire Minimality.SeamRoute2
  Minimality.MidG0SeamS Minimality.EdgeTieBridge Minimality.EdgeViewLink
  Minimality.SeamGeView32 Minimality.EdgeTieBridge.SeamInst Minimality.RowC01234N
  Minimality.TailK1cClose Minimality.TailK1cClose2 Minimality.SeamT1Pos Minimality.TailK1cTies
  Minimality.TailK1bCert Minimality.TailK1bClosed Minimality.TailK1aClose Minimality.TailK1cFinal
  Minimality.TailClassC Minimality.TailClassC2 Minimality.TailLam2Split Minimality.TailK1bQ45
  Minimality.T24.Corner

/-- `isRupert_tailK1c_rc''` with `0 < l3f (Yf x 3) (Yf x 4)` supplied directly instead of
deriving `a ≤ 1` from `¬ Q45HalfPred F`. -/
private theorem isRupert_tailK1c_rc''_of_hl3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F) (L : K1cLits3' (Yf x) s t)
    (hl3 : 0 < l3f (Yf x 3) (Yf x 4)) (hf2 : 0 < ⟪F.N 2, x 3 - x 6⟫) :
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

/-- Branch `(3a)`: K1b (`a ≤ p`) with `s < 1`, `1 < a`, `1 < d`, `1 < p`. -/
def TailQ45K1bA1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → 0 ≤ Lam2 x → Yf x 4 0 ≤ Yf x 3 0 →
      s < 1 → 1 < Yf x 4 0 → 1 < Yf x 5 0 → 1 < Yf x 3 0 → IsRupert (univ.image x)

/-- Branch `(3b)`: K1c (`p < a`, `r < c`, `0 ≤ D0f`) with `s < 1`, `1 < a`, `1 < d`, `1 < p`. -/
def TailQ45K1cA1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → 0 ≤ Lam2 x → Yf x 3 0 < Yf x 4 0 → Yf x 3 2 < Yf x 4 2 →
      0 ≤ D0f (Yf x 3) (Yf x 4) (Yf x 5) s t →
      s < 1 → 1 < Yf x 4 0 → 1 < Yf x 5 0 → 1 < Yf x 3 0 → IsRupert (univ.image x)

/-- Residue-R branch under `Q45HalfPred F`. -/
def TailQ45ResR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      IsRupert (univ.image x)

/-- **A298 §2:** `TailLam2Split.TailQ45CoreOpen` reduces to `TailQ45K1bA1`, `TailQ45K1cA1`,
and `TailQ45ResR`. -/
theorem tailQ45Core_of_rewire (h1b : TailQ45K1bA1) (h1c : TailQ45K1cA1) (hR : TailQ45ResR) :
    TailQ45CoreOpen := by
  intro x F s t hdom hT hcl hQ hLD hL2
  have C := tailCtx_of hdom hT
  by_cases hK2 : CellK2 x
  · exact Minimality.TailK2Closed.tailK2_closed' C hcl hK2
  by_cases hpa : Yf x 4 0 ≤ Yf x 3 0
  · by_cases ha1 : Yf x 4 0 ≤ 1
    · exact tailK1b_closed'' C hcl hpa hLD ha1
    · have ha_gt : 1 < Yf x 4 0 := not_le.1 ha1
      have hs1 : s < 1 := s_lt_one_K1b' C hcl hpa
      obtain ⟨h0, -⟩ := frame_rows C.facts
      have hd1 : 1 < Yf x 5 0 := d_gt_one_core' C.ht hs1 hpa h0 ha_gt
      have hp1 : 1 < Yf x 3 0 := by linarith
      exact h1b x F s t hdom hT hcl hQ hK2 hLD hL2 hpa hs1 ha_gt hd1 hp1
  · have hpa' : Yf x 3 0 < Yf x 4 0 := not_le.1 hpa
    by_cases hrc : Yf x 3 2 < Yf x 4 2
    · rcases lt_or_ge (D0f (Yf x 3) (Yf x 4) (Yf x 5) s t) 0 with hD0 | hD0
      · exact isRupert_tailK1a_rc C hcl hrc hpa' hD0 (lamD_expand C hLD)
      · have H : Facts (Yf x) s t := C.facts
        have R := k1c_rows C hcl hLD
        have hr1 := r_lt_one_of_classC hcl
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
          have h := hLD
          unfold LamD aD at h
          rw [det_eq_dt, det_eq_dt, H.hY0, H.hY2, H.hY6] at h
          exact h
        obtain ⟨_, hlam⟩ := lam_pos (facts_hxx H) hd0 hd4 H.p41 H.p31 H.ht hLamDf
        have hs1 : s < 1 := K1c_s_lt_one' (facts_hxx H) hD0 hkW hlam hr1 hd4
        by_cases hda : 1 < Yf x 5 0 → Yf x 4 0 ≤ 1
        · obtain ⟨hp, hq, hr⟩ := hx3_coords (facts_hxx H)
          have hl3 : 0 < l3f (Yf x 3) (Yf x 4) := by
            unfold l3f
            exact l3_core (Yf x 4 0) (Yf x 4 2) (Yf x 5 2) (Yf x 5 0) (Yf x 3 0) (Yf x 3 2)
              s t H.p42 H.p52 H.ht hpa' hrc hr hp hda
          exact isRupert_tailK1c_rc''_of_hl3 C hcl
            ⟨hrc, hpa', hD0, hLD, R.hLam2, R.h1, R.h2, R.h3, R.h4, R.hQq⟩ hl3 (hf2_of C hcl)
        · push Not at hda
          obtain ⟨hd1, ha1⟩ := hda
          obtain ⟨hp, _, _⟩ := hx3_coords (facts_hxx H)
          have hp1 : 1 < Yf x 3 0 := by
            nlinarith [mul_pos H.hs (sub_pos.2 ha1), mul_pos H.ht (sub_pos.2 hd1)]
          exact h1c x F s t hdom hT hcl hQ hK2 hLD hL2 hpa' hrc hD0 hs1 ha1 hd1 hp1
    · exact hR x F s t hdom hT hcl hQ hK2 hLD hpa' (not_lt.1 hrc) hL2

end Minimality.TailQ45Rewire
