module

public import Minimality.OffBandT2Res10

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res11

open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Res7 Minimality.OffBandT2Res9 Minimality.OffBandT2Res10 Minimality.OffBandWlog

section View

variable {x : Fin 7 → ℝ³}

/-- (A1) `x2 - x5 ∥ x6 - x4` forces `kJ = 0`. -/
private theorem kOm_eq_zero_of_par {be : ℝ} (hpar : x 2 - x 5 = be • (x 6 - x 4)) : kOm x = 0 := by
  have e : x 2 = x 5 + be • (x 6 - x 4) := by rw [← hpar]; abel
  have : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := by
    rw [e]
    simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  unfold kOm; rw [this, zero_mul]

/-- (A2) On the f4 tie `kOm = 0`. -/
private theorem kOm_zero_of_f4tie (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hσ : F.f 8 (x 2) = F.f 8 (x 5)) (h4 : F.f 4 (x 5) = F.f 4 (x 2)) : kOm x = 0 := by
  obtain ⟨al, be, hd⟩ := t2_decomp F ht hdec hσ
  obtain ⟨-, -, hal4, h43⟩ := t2_signs F hd
  have hal : al = 0 := by
    rw [h4, sub_self] at hal4
    rcases mul_eq_zero.1 hal4 with h | h
    · exact h
    · exact absurd h h43.ne
  exact kOm_eq_zero_of_par (be := be) (by rw [hd, hal, zero_smul, zero_add])

/-- (B) pure lex lemma: `4 < 6 < 2 < 5` at level 1 (with `2 ~ 5` tie below), `0` comparable to `4` and `5`. -/
private theorem j52tie_pure (b d h : Fin 7 → ℝ) (hb46 : b 4 < b 6) (hb62 : b 6 < b 2)
    (e3 : b 5 = b 2) (e4 : d 5 = d 2) (hh2 : h 2 < h 5)
    (c04 : LexLt3 (b 4, d 4, h 4) (b 0, d 0, h 0) ∨ LexLt3 (b 0, d 0, h 0) (b 4, d 4, h 4))
    (c05 : LexLt3 (b 0, d 0, h 0) (b 5, d 5, h 5) ∨ LexLt3 (b 5, d 5, h 5) (b 0, d 0, h 0)) :
    RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) :=
  robUniLex_of_cnf (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i)))
    [[(1, 0)], [(0, 4)], [(4, 3)], [(1, 2), (2, 1)], [(2, 3), (3, 2)]]
    ⟨lex3_of_1 hb46, lex3_of_1 hb62, lex3_of_3 e3.symm e4.symm hh2, c04, c05⟩ (by decide)

/-- (C) The `J52Tie` stratum with `al < 0`: the J0 tilt is OK. -/
private theorem j52tie_tiltOK (F : S0xFac 9 s0x_S24 x) {s t al be : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hd : x 2 - x 5 = al • (x 3 - x 4) + be • (x 6 - x 4)) (hal : al < 0) (hbe : 0 < be)
    (hJ : J52Tie x)
    (hin : min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫) :
    J0TiltOK F (x 3 - x 4) (x 4 - x 0) := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨hUB, hUD, hT⟩ := hJ
  have hb52 : ⟪x 5, x 3 - x 4⟫ = ⟪x 2, x 3 - x 4⟫ := by rw [inner_sub_left] at hUB; linarith
  have hd52 : ⟪x 5, x 4 - x 0⟫ = ⟪x 2, x 4 - x 0⟫ := by rw [inner_sub_left] at hUD; linarith
  have hb35 : ⟪x 3, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ := by rw [inner_sub_left] at hT; linarith
  have h43 := b34_lt F
  have hb62 : ⟪x 6, x 3 - x 4⟫ < ⟪x 2, x 3 - x 4⟫ := by
    rw [hb52, max_eq_right (by linarith)] at hin
    rcases min_lt_iff.1 hin with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hUB' : ⟪x 2 - x 5, x 3 - x 4⟫ = 0 := by rw [← neg_sub, inner_neg_left, hUB, neg_zero]
  have hq : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 4)))
  have hb46 : ⟪x 4, x 3 - x 4⟫ < ⟪x 6, x 3 - x 4⟫ := by
    have := congrArg (fun w => ⟪w, x 3 - x 4⟫) hd
    simp only [inner_add_left, real_inner_smul_left, hUB', inner_sub_left] at this
    by_contra hc; push Not at hc
    nlinarith [mul_pos (neg_pos.2 hal) hq, mul_nonneg hbe.le (sub_nonneg.2 hc)]
  have hUE := perpB hdec ht.ne' hUB hUD
  have c04 := lex3_total (a := ⟪x 4, x 3 - x 4⟫) (b := ⟪x 4, x 4 - x 0⟫) (c := ⟪x 4, F.N 3⟫)
    (a' := ⟪x 0, x 3 - x 4⟫) (b' := ⟪x 0, x 4 - x 0⟫) (c' := ⟪x 0, F.N 3⟫) (by
      rintro ⟨-, e, -⟩
      have hz : ⟪x 4 - x 0, x 4 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
      exact (sub_ne_zero.2 (hinj.ne (by decide : (4 : Fin 7) ≠ 0))) (inner_self_eq_zero.1 hz))
  have c05 := lex3_total (a := ⟪x 0, x 3 - x 4⟫) (b := ⟪x 0, x 4 - x 0⟫) (c := ⟪x 0, F.N 3⟫)
    (a' := ⟪x 5, x 3 - x 4⟫) (b' := ⟪x 5, x 4 - x 0⟫) (c' := ⟪x 5, F.N 3⟫) (by
      rintro ⟨e1, e2, -⟩
      have r1 : ⟪x 5 - x 0, x 3 - x 4⟫ = 0 := by rw [inner_sub_left]; linarith
      have r2 : ⟪x 5 - x 0, x 4 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
      have r3 := perpB hdec ht.ne' r1 r2
      exact (sub_ne_zero.2 (hinj.ne (by decide : (5 : Fin 7) ≠ 0))) (inner_self_eq_zero.1 r3))
  exact (tilt_pure_iff F _ _ (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫)
    (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
    (Or.inl (j52tie_pure (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫)
      hb46 hb62 hb52 hd52 (h25_lt F) c04 c05))

end View

/-- (D) `lexAny_t2_q45` without `¬ J52Tie`. -/
private theorem lexAny_t2_q45' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hσ : sigma542 F = 0) (h4 : F.f 4 (x 5) < F.f 4 (x 2)) (h02 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hR : ResB2T x s ∨ (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
      ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))) : Gen.LexAny F := by
  have hσ' : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
  obtain ⟨al, be, hd⟩ := t2_decomp F ht hdec hσ'
  obtain ⟨hbe, hab, -, -⟩ := t2_signs F hd
  have hal : al < 0 := (t2_al_neg F hd).2 h4
  have h1 := t2_f1 F hs.le ht hdec hd hal.le hbe
  rcases hR with hR | ⟨hJ, hA, hNT⟩
  · exact lexAny_resB2T F hdec hs ht hσ' h1 h4 hR
  rcases j0b_adj_pairs F hdec hs ht hA hNT with ⟨hnB, hnD⟩ | ⟨hUB, hUD⟩
  · exact lexAny_j64 F hdec hs ht hd hal hbe hab hσ' h1 h4 hnB hnD hJ.2.2.1 hNT h02
  · by_cases hne : J52Tie x
    · exact (hNT (j52tie_tiltOK F hdec ht hd hal hbe hne hJ.2.2.1)).elim
    · exact lexAny_j52 F hdec ht hσ' h1 h4 hUB hUD hNT hne

section Res11
open Minimality.OffBandWlog Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res8
  Minimality.OffBandT2Cert Minimality.T24.TailCerts Minimality.TailK2Close Minimality.TailK2Wire
  Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.Frame Minimality.TailWire
  Minimality.OffBandT2Wire Minimality.OffBandT2Free Minimality.T24.ResidueRows Minimality.OffBandT2Signs
  Minimality.MidAssembly Minimality.T24.Corner Minimality.T24.ChamberAssembly
  Minimality.OffBandT2Assemble Minimality.OffBandT2Res4 Minimality.OffBandT2Res5

/-- `OffBandT2Residual10` with the Q45 disjunct deleted. -/
def OffBandT2Residual11 : Prop :=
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
      (OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∧
          (T24.Q45HalfPred F ∨ frameY x 1 0 2 6 3 0 = frameY x 1 0 2 6 4 0)) →
      ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual10_of_residual11 (h : OffBandT2Residual11) : OffBandT2Residual10 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  rcases hQ with hQ | ⟨hQ, hSp, hap, hτp, hk, hs1, hX, hR⟩
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ hNR
  exfalso
  have C := tailCtx_of hdom hT
  have hσ' : F.f 8 (x 2) = F.f 8 (x 5) := by unfold sigma542 at hσ; linarith
  by_cases h4 : F.f 4 (x 5) = F.f 4 (x 2)
  · have := kOm_zero_of_f4tie F C.hx3 C.ht hσ' h4
    linarith
  · exact hNR (T24.EM.isRupert_of_lexAny F
      (lexAny_t2_q45' F C.hx3 hs1 C.ht hσ (lt_of_le_of_ne hb h4) h02 hR))

end Res11

end Minimality.OffBandT2Res11
