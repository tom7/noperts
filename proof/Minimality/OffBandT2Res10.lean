module

public import Minimality.OffBandT2Res9

@[expose] public section

/-!
# s663: the B piece of the f4 tie (`rim_f4tie`, `lexAny_f4tie_B`) and `OffBandT2Residual10`
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res10

open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Res7 Minimality.OffBandT2Res9

section View

variable {x : Fin 7 → ℝ³}

/-- **(1) rim letter on the f4 tie**, pure inner-product form: `fr = P (x4 - x0) - Q (x6 - x0)`,
`x5 = x2 - be (x6 - x4)`, `x3 - x0 = s (x4 - x0) + t (x5 - x0)`, `0 ≤ s`, `1 ≤ t`, `0 < be`, `0 < P ≤ Q`, `fr ≠ 0`. -/
private theorem rim_f4tie {x0 x2 x3 x4 x5 x6 fr : ℝ³} {s t be P Q : ℝ}
    (h5 : x5 = x2 - be • (x6 - x4)) (h3 : x3 - x0 = s • (x4 - x0) + t • (x5 - x0))
    (hs : 0 ≤ s) (ht : 1 ≤ t) (hbe : 0 < be) (hP : 0 < P) (hPQ : P ≤ Q)
    (hfr0 : fr = P • (x4 - x0) - Q • (x6 - x0)) (hfr : fr ≠ 0) :
    ⟪x2, fr⟫ < ⟪x0, fr⟫ ∨ ⟪x2, fr⟫ < ⟪x3, fr⟫ ∨ ⟪x4, fr⟫ < ⟪x0, fr⟫ := by
  by_contra hc
  push Not at hc
  obtain ⟨c2, c3, c4⟩ := hc
  have hN : 0 < ⟪fr, fr⟫ := real_inner_self_pos.mpr hfr
  have hn : ⟪fr, fr⟫ = P * (⟪x4, fr⟫ - ⟪x0, fr⟫) - Q * (⟪x6, fr⟫ - ⟪x0, fr⟫) := by
    have := congrArg (fun w => ⟪w, fr⟫) hfr0
    simp only [inner_sub_left, real_inner_smul_left] at this
    exact this
  have e3 : ⟪x3, fr⟫ - ⟪x0, fr⟫ = s * (⟪x4, fr⟫ - ⟪x0, fr⟫) + t * (⟪x5, fr⟫ - ⟪x0, fr⟫) := by
    have := congrArg (fun w => ⟪w, fr⟫) h3
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left] at this
    exact this
  have e5 : ⟪x5, fr⟫ = ⟪x2, fr⟫ - be * (⟪x6, fr⟫ - ⟪x4, fr⟫) := by
    have := congrArg (fun w => ⟪w, fr⟫) h5
    simp only [inner_sub_left, real_inner_smul_left] at this
    exact this
  set a := ⟪x4, fr⟫ - ⟪x0, fr⟫ with ha
  set b := ⟪x6, fr⟫ - ⟪x0, fr⟫ with hb
  have hba : ⟪x6, fr⟫ - ⟪x4, fr⟫ = b - a := by rw [ha, hb]; ring
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hd0 : 0 ≤ ⟪x2, fr⟫ - ⟪x0, fr⟫ := by linarith
  have hA : 0 ≤ t * be * (b - a) := by
    have : ⟪x3, fr⟫ - ⟪x0, fr⟫ = s * a + t * (⟪x2, fr⟫ - ⟪x0, fr⟫) - t * be * (b - a) := by
      rw [e3, e5, hba]; ring
    linarith only [mul_nonneg (sub_nonneg.2 ht) hd0, mul_nonneg hs ha0, c3, this, ht, hd0, hs, ha0]
  have key : Q * (t * be * (b - a)) = t * be * ((P - Q) * a - ⟪fr, fr⟫) := by
    linear_combination (t * be) * hn
  have hQ : 0 < Q := lt_of_lt_of_le hP hPQ
  have hq := mul_nonneg hQ.le hA
  have htb : 0 < t * be := mul_pos (by linarith) hbe
  linarith only [mul_nonneg (sub_nonneg.2 hPQ) ha0, mul_pos htb hN,
    mul_nonneg htb.le (mul_nonneg (sub_nonneg.2 hPQ) ha0), key, hq, htb, hN, hPQ, ha0]

/-- **(2) B piece on the f4 tie**: `ResB2T` (`h2 = h5 = h6`, depths along `x3 - x4`) with the f4 tie closes. -/
private theorem lexAny_f4tie_B (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h4 : F.f 4 (x 5) = F.f 4 (x 2)) (hE : 0 < ⟪F.N 4, x 2 - x 3⟫)
    (hR : ResB2T x s) : Gen.LexAny F := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨hdd, hdd2⟩ : ⟪x 2, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ ∧ ⟪x 5, x 3 - x 4⟫ = ⟪x 6, x 3 - x 4⟫ := hR.2.2.2.2
  have hmax := hR.2.2.1
  obtain ⟨al, be, hd⟩ := t2_decomp F ht hdec hσ
  obtain ⟨hbe, -, hal4, h43⟩ := t2_signs F hd
  have hal : al = 0 := by
    rw [h4, sub_self] at hal4
    rcases mul_eq_zero.1 hal4 with h | h
    · exact h
    · exact absurd h h43.ne
  have hpar : x 2 - x 5 = be • (x 6 - x 4) := by rw [hd, hal, zero_smul, zero_add]
  have ht1 : 1 < t := by
    have a := x3_app F hdec 4
    rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide)] at a
    rw [F.inner_sub] at hE
    have n := F.neg 4 2 (by decide)
    have e : F.f 4 (x 3) = t * F.f 4 (x 2) := by rw [← h4]; linarith
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 n.le), hE, e, hc, n]
  have hUB : ⟪x 5 - x 2, x 3 - x 4⟫ = 0 := by rw [inner_sub_left]; linarith
  -- h6 = h4 and h2 = h4 = h5
  have hbe' : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := par_perp hpar hbe hUB
  have h64 : ⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by rw [inner_sub_left] at hbe'; linarith
  have hmax' : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ := hmax
  have hle2 : ⟪x 2, x 3 - x 4⟫ ≤ ⟪x 6, x 3 - x 4⟫ := le_trans (le_max_right _ _) (le_trans hmax' (min_le_left _ _))
  have hle4 : ⟪x 4, x 3 - x 4⟫ ≤ ⟪x 5, x 3 - x 4⟫ := le_trans (le_max_left _ _) (le_trans hmax' (min_le_right _ _))
  have h54 : ⟪x 5, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ := by linarith
  have hh : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ := by
    have hB : ⟪x 3 - x 4, x 3 - x 4⟫ =
        (s - 1) * ⟪x 4 - x 0, x 3 - x 4⟫ + t * ⟪x 5 - x 0, x 3 - x 4⟫ := by
      calc ⟪x 3 - x 4, x 3 - x 4⟫ = ⟪(s - 1) • (x 4 - x 0) + t • (x 5 - x 0), x 3 - x 4⟫ := by
            rw [← sub34_eq hdec]
        _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hB2 : ⟪x 3 - x 4, x 3 - x 4⟫ = (s - 1) * (⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫) + t * (⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫) := by
      rw [hB]; simp only [inner_sub_left, h54]
    have hpos : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
      real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 4)))
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (show 0 ≤ s + t - 1 by linarith) (sub_nonneg.2 hc), hpos, hB2,
      hs, ht1, hc]
  have hA := par_A F hpar
  have hPpos : 0 < -F.f 0 (x 6) := neg_pos.2 (F.neg 0 6 (by decide))
  have hfr : frF4 F ≠ 0 := by
    intro h0
    have := f4v1 F
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have hrim := rim_f4tie (x0 := x 0) (x2 := x 2) (x3 := x 3) (x4 := x 4) (x5 := x 5) (x6 := x 6)
    (fr := frF4 F) (s := s) (t := t) (be := be) (P := -F.f 0 (x 6)) (Q := -F.f 0 (x 4))
    (by rw [← hpar]; abel) hdec (by linarith) ht1.le hbe hPpos (by linarith)
    (by unfold frF4; simp only [neg_smul, sub_neg_eq_add]) hfr
  exact lexAny_of_f4tie F hpar hdec (by linarith) ht1 hh hUB hrim

end View

/-! ## (3) Residual10 and the wiring -/

section Res10
open Minimality.OffBandWlog Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res8
  Minimality.OffBandT2Cert Minimality.T24.TailCerts Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.TailWire
  Minimality.OffBandT2Wire Minimality.OffBandT2Free Minimality.T24.ResidueRows Minimality.OffBandT2Signs
  Minimality.MidAssembly Minimality.T24.Corner Minimality.T24.ChamberAssembly
  Minimality.OffBandT2Assemble Minimality.OffBandT2Res4 Minimality.OffBandT2Res5

/-- `OffBandT2Residual9` with `((f4 tie ∧ (ResB2T ∨ h0 = h4)) ∨ J52Tie)` replaced by
`((f4 tie ∧ h0 = h4) ∨ J52Tie)`: on the f4 tie the B piece is closed (`lexAny_f4tie_B`). -/
def OffBandT2Residual10 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      ((OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∧
          (T24.Q45HalfPred F ∨ frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0)) ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 ∧
          0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t ∧ kOm x < 0 ∧ 1 < s ∧
          ((F.f 4 (x 5) = F.f 4 (x 2) ∧ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫) ∨
            J52Tie x) ∧
          (ResB2T x s ∨
            (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
              ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))))) → ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual9_of_residual10 (h : OffBandT2Residual10) : OffBandT2Residual9 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  rcases hQ with hQ | ⟨hQ, hSp, hap, hτp, hk, hs1, hX, hR⟩
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl hQ) hNR
  by_cases hY : (F.f 4 (x 5) = F.f 4 (x 2) ∧ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫) ∨ J52Tie x
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
      (Or.inr ⟨hQ, hSp, hap, hτp, hk, hs1, hY, hR⟩) hNR
  have hX' : (F.f 4 (x 5) = F.f 4 (x 2) ∧ (ResB2T x s ∨ ⟪x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫)) ∨ J52Tie x := hX
  rcases hX' with ⟨h4t, hB | hE⟩ | hJ
  · have C := tailCtx_of hdom hT
    have hσ' : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
    exact absurd (T24.EM.isRupert_of_lexAny F
      (lexAny_f4tie_B F C.hx3 hs1 C.ht hσ' h4t C.hE hB)) hNR
  · exact (hY (Or.inl ⟨h4t, hE⟩)).elim
  · exact (hY (Or.inr hJ)).elim

end Res10

end Minimality.OffBandT2Res10
