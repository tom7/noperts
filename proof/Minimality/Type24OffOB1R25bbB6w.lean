module

public import MathlibSubset
public import Minimality.Type24OffOB1BBM
public import Minimality.Type24OffOB1R25bbD6

/-!
# Type 24 off-`OB1`, R25bb, `Q < 0`: the explicit witness view for the B6 arc (job R25BB-B6W)

nopert229 notes/R25BBL-SPEC.md, section 24.  With `a = x0 - x5`, `b = x3 - x5`, `c = x6 - x4` pairwise orthogonal,
the views `u(lam) = -(b + lam c)` lie on the circle of facet `235`, and for `lam` in an explicit open interval carry
the B6 letters (`R25bbLetAt_b6w`, rim `2 3 4 0 1`, chord `2-3`, far vertex by `f6`).  `lam` is the interior point of
the interval (no eps, no sliding); the endpoints are the facing wedge (`hW`) and the depth conditions (`hK hT1 hT3`).
* `r25bbl_fcv_b6w_at` (`FaceChordView F 6` from the letters), `r25bbl_b6w_anchor`, `r25bbl_b6w_fcv`.
Named hypotheses: the t-range (`hD hK hT1 hT3a hT3b`), the wedge (`hW0 hW1 hW5`), `h01`, `hf0`, `hf1`.
`prem` and `hoff` are not needed.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec
open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- The witness direction `-(x3 - x5) - lam (x6 - x4)`, in the plane of `235`. -/
noncomputable def r25bbl_ub6 (x : Fin 7 → ℝ³) (lam : ℝ) : ℝ³ := -(x 3 - x 5) - lam • (x 6 - x 4)

/-- B6 witness letters at a view `u` (T = 235, rim 2 3 4 0 1, chord 2-3). -/
def R25bbLetAt_b6w (F : S0xFac 9 s0x_S24 x) (u : ℝ³) : Prop :=
  ⟪F.N 8, u⟫ < 0 ∧ 0 < ⟪F.N 3, u⟫ ∧ ⟪F.N 4, u⟫ < 0 ∧ ⟪F.N 1, u⟫ < 0 ∧ 0 < ⟪F.N 0, u⟫ ∧
  ⟪F.N 5, u⟫ < 0 ∧ 0 < ⟪F.N 2, u⟫ ∧ ⟪F.N 7, u⟫ ≠ 0 ∧
  ⟪x 4, u⟫ < ⟪x 3, u⟫ ∧ ⟪x 3, u⟫ < ⟪x 2, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 1, u⟫ ∧ ⟪x 2, u⟫ < ⟪x 0, u⟫ ∧
  ⟪x 0, u⟫ ≠ ⟪x 1, u⟫ ∧
  F.f 6 (x 4) ≠ F.f 6 (x 0) ∧ F.f 6 (x 4) ≠ F.f 6 (x 1) ∧ F.f 6 (x 0) ≠ F.f 6 (x 1) ∧
  ⟪F.N 6, cross (x 3 - x 2) (x 4 - x 2)⟫ ≠ 0 ∧ ⟪F.N 6, cross (x 3 - x 2) (x 0 - x 2)⟫ ≠ 0 ∧
  ⟪F.N 6, cross (x 3 - x 2) (x 1 - x 2)⟫ ≠ 0

private theorem r25bbl_fcv_b6w_at (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hnu : ⟪F.N 6, u⟫ = 0)
    (hL : R25bbLetAt_b6w F u) : FaceChordView F 6 := by
  obtain ⟨h8, h3, h4, h1, h0, h5, h2, h7, d43, d32, d21, d20, d01, hf0, hf1, hf2, ho4, ho0, ho1⟩ := hL
  have dp : 0 < ⟪F.N 2, u⟫ * ⟪F.N 3, u⟫ := mul_pos h2 h3
  have hmid := (chord_middle_iff_facet_signs F u 6 2 3 2 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hnu).2 dp
  have r0 : bbmRim_b6 0 = 2 := rfl
  have r1 : bbmRim_b6 1 = 3 := rfl
  have r2 : bbmRim_b6 2 = 4 := rfl
  have r3 : bbmRim_b6 3 = 0 := rfl
  have r4 : bbmRim_b6 4 = 1 := rfl
  have hinj : Function.Injective fun i : ZMod 5 => ⟪x (bbmRim_b6 i), u⟫ := by
    intro i j hij
    simp only at hij
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp only [r0, r1, r2, r3, r4] at hij; first | linarith only [d32, hij, d43, d20, d21] | exact d01 hij | exact d01 hij.symm)
  refine faceChordView_of_rimCert (k := 5) (by norm_num) F 6 u bbmRim_b6 0 bbmTn_b6 bbmTp_b6 bbmSp_b6
    bbm_cert_b6 hnu ?_ h7 ?_ hinj (Or.inl ?_) ?_
  · intro i hi
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨h8, h3⟩
    · exact ⟨h4, h3⟩
    · exact ⟨h1, h0⟩
    · exact ⟨h5, h0⟩
  · intro q hq hqr
    have hq1 : q = 5 := by
      fin_cases q <;> first | rfl | exact absurd hq (by decide) | exact (hqr 0 rfl).elim | exact (hqr 1 rfl).elim
    subst hq1
    exact hmid
  · refine off03_su5 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [r0, r1, r2, r3, r4] <;>
      first | (intro h; linarith only [d32, h, d43, d20, d21]) | (intro h; exact d01 h)
  · refine bbm_far F 6 bbmRim_b6 0 ⟨2, by decide⟩ ?_ ?_
    · intro i j hij hi hj
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hij
        | (exfalso; revert hi hj; simp only [r0, r1, r2, r3, r4]; decide)
        | (simp only [r2, r3, r4]; first | exact hf0 | exact hf0.symm | exact hf1 | exact hf1.symm | exact hf2 | exact hf2.symm)
    · intro i hi
      rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact ho4
      · exact ho0
      · exact ho1


set_option maxHeartbeats 3200000 in
/-- **B6 witness anchor** (R25bb, `Q < 0`): an interior point `lam` of the explicit interval gives the B6 letters
at `r25bbl_ub6 x lam`. -/
private theorem r25bbl_b6w_anchor (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hD : 0 < ⟪x 2 - x 1, x 6 - x 4⟫)
    (hK : ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫)
    (hT1 : ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫ + ⟪F.N 0, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫ < 0)
    (hT3a : -⟪F.N 1, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫)
    (hT3b : -⟪F.N 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫)
    (hW0 : ⟪F.N 0, x 3 - x 5⟫ < 0)
    (hW1 : ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫ < ⟪F.N 1, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫)
    (hW5 : ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫ < ⟪F.N 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫)
    (h01 : ¬(⟪x 1 - x 5, x 3 - x 5⟫ = 0 ∧ ⟪x 1 - x 5, x 6 - x 4⟫ = 0))
    (hf0 : F.f 6 (x 4) ≠ F.f 6 (x 1)) (hf1 : F.f 6 (x 0) ≠ F.f 6 (x 1)) :
    ∃ lam : ℝ, 0 < lam ∧ ⟪F.N 6, r25bbl_ub6 x lam⟫ = 0 ∧ R25bbLetAt_b6w F (r25bbl_ub6 x lam) := by
  obtain ⟨s, t, r, c2, c6, c8, hs, ht, hst, hdec, hρ, e25, hc2, hc6, hc8, q2, q6, q8, hQC, E1, E2, hA, hB⟩ :=
    r25bbl_base F h4 h5 hra hb he hr5
  obtain ⟨v1, v2⟩ := offbb_vert F h4 h5
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  have hC : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.mpr hc) (show (0:ℝ) ≤ s + t - 1 by linarith), hst,
      hQ, hQC, hc]
  have fz : ∀ T : Fin 9, ∀ q : Fin 7, q ∈ s0x_S24 T → F.f T (x q) = 0 := fun T q h => F.zero T q h
  have fn : ∀ T : Fin 9, ∀ q : Fin 7, q ∉ s0x_S24 T → F.f T (x q) < 0 := fun T q h => F.neg T q h
  -- orthogonal frame b = x3 - x5, c = x6 - x4, a = x0 - x5
  have hab : ⟪x 0 - x 5, x 3 - x 5⟫ = 0 := hr5
  have hba : ⟪x 3 - x 5, x 0 - x 5⟫ = 0 := by rw [real_inner_comm]; exact hr5
  have h5' : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
  have hac : ⟪x 0 - x 5, x 6 - x 4⟫ = 0 := by
    rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left, h5', neg_zero]
  have hbc : ⟪x 3 - x 5, x 6 - x 4⟫ = 0 := v2
  have hcb : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by rw [real_inner_comm]; exact v2
  have hbb : 0 < ⟪x 3 - x 5, x 3 - x 5⟫ := real_inner_self_pos.mpr (ne (by decide : (3 : Fin 7) ≠ 5))
  have hcc : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.mpr (ne (by decide : (6 : Fin 7) ≠ 4))
  have hR : 0 < ⟪x 2 - x 5, x 6 - x 4⟫ := by
    rw [e25, real_inner_smul_left]; exact mul_pos hρ hcc
  have ib2 : ⟪x 2 - x 5, x 3 - x 5⟫ = 0 := by rw [e25, real_inner_smul_left, hcb, mul_zero]
  have ib2' : ⟪x 3 - x 5, x 2 - x 5⟫ = 0 := by rw [real_inner_comm]; exact ib2
  have c4 : ⟪x 4 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h4
  have c5 : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := h5'
  have ic4 : ⟪x 4 - x 5, x 6 - x 4⟫ = 0 := by
    rw [show x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) by abel, inner_sub_left, c4, c5, sub_zero]
  have ib4 : ⟪x 4 - x 5, x 3 - x 5⟫ = ⟪x 3 - x 5, x 3 - x 5⟫ - ⟪x 3 - x 4, x 3 - x 5⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have ic3' : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := v1
  have hDR : ⟪x 2 - x 1, x 6 - x 4⟫ = ⟪x 2 - x 5, x 6 - x 4⟫ - ⟪x 1 - x 5, x 6 - x 4⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  -- facet values
  have hN0c : 0 < ⟪F.N 0, x 6 - x 4⟫ := by
    have h := F.inner_sub 0 2 5
    rw [fz 0 2 (by decide)] at h
    have h2 : ⟪F.N 0, x 2 - x 5⟫ = (1 + r) * ⟪F.N 0, x 6 - x 4⟫ := by rw [e25, real_inner_smul_right]
    have h3 := fn 0 5 (by decide)
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hρ.le (neg_nonneg.mpr hc), h, h2, h3, hρ, hc]
  have hN1c : 0 < ⟪F.N 1, x 6 - x 4⟫ := by
    rw [F.inner_sub 1 6 4, fz 1 6 (by decide)]; linarith [fn 1 4 (by decide)]
  have hN5c : 0 < ⟪F.N 5, x 6 - x 4⟫ := by
    rw [F.inner_sub 5 6 4, fz 5 6 (by decide)]; linarith [fn 5 4 (by decide)]
  have hN7b : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub 7 3 5, fz 7 3 (by decide)]; linarith [fn 7 5 (by decide)]
  have hN7c : 0 < ⟪F.N 7, x 6 - x 4⟫ := by
    rw [F.inner_sub 7 6 4, fz 7 6 (by decide)]; linarith [fn 7 4 (by decide)]
  have hN8b : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub 8 3 5, fz 8 3 (by decide)]; linarith [fn 8 5 (by decide)]
  have hN8c : ⟪F.N 8, x 6 - x 4⟫ = 0 := by
    rw [F.inner_sub 8 6 4, fz 8 6 (by decide), fz 8 4 (by decide)]; ring
  have hN3b : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub 3 3 5, fz 3 3 (by decide), fz 3 5 (by decide)]; ring
  have hN3c : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub 3 6 4, fz 3 4 (by decide)]; linarith [fn 3 6 (by decide)]
  have hN6b : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub 6 3 5, fz 6 3 (by decide), fz 6 5 (by decide)]; ring
  have hN6c : ⟪F.N 6, x 6 - x 4⟫ = 0 := by
    rw [q6, real_inner_comm, h5']; ring
  -- the interval for lam
  set bb := ⟪x 3 - x 5, x 3 - x 5⟫ with hbbdef
  set R := ⟪x 2 - x 5, x 6 - x 4⟫ with hRdef
  set D := ⟪x 2 - x 1, x 6 - x 4⟫ with hDdef
  set B1 := ⟪x 1 - x 5, x 3 - x 5⟫ with hB1def
  set C1 := ⟪x 1 - x 5, x 6 - x 4⟫ with hC1def
  set q := ⟪x 3 - x 4, x 3 - x 5⟫ with hqdef
  set N0b := ⟪F.N 0, x 3 - x 5⟫ with hN0bdef
  set N1b := ⟪F.N 1, x 3 - x 5⟫ with hN1bdef
  set N5b := ⟪F.N 5, x 3 - x 5⟫ with hN5bdef
  set N0c := ⟪F.N 0, x 6 - x 4⟫ with hN0cdef
  set N1c := ⟪F.N 1, x 6 - x 4⟫ with hN1cdef
  set N5c := ⟪F.N 5, x 6 - x 4⟫ with hN5cdef
  have p1 : 0 < -N0b / N0c := div_pos (neg_pos.mpr hW0) hN0c
  have p2 : 0 < bb / R := div_pos hbb hR
  have p3 : -N1b / N1c < -N0b / N0c := by
    rw [div_lt_div_iff₀ hN1c hN0c]; linarith
  have p4 : -N1b / N1c < bb / R := by
    rw [div_lt_div_iff₀ hN1c hR]; linarith
  have p5 : -N5b / N5c < -N0b / N0c := by
    rw [div_lt_div_iff₀ hN5c hN0c]; linarith
  have p6 : -N5b / N5c < bb / R := by
    rw [div_lt_div_iff₀ hN5c hR]; linarith
  have p7 : B1 / D < -N0b / N0c := by
    rw [div_lt_div_iff₀ hD hN0c]; linarith
  have p8 : B1 / D < bb / R := by
    rw [div_lt_div_iff₀ hD hR]; linarith
  have hlohi : max (max 0 (-N1b / N1c)) (max (-N5b / N5c) (B1 / D)) < min (-N0b / N0c) (bb / R) :=
    max_lt (max_lt (lt_min p1 p2) (lt_min p3 p4)) (max_lt (lt_min p5 p6) (lt_min p7 p8))
  set lo := max (max 0 (-N1b / N1c)) (max (-N5b / N5c) (B1 / D)) with hlo
  set hi := min (-N0b / N0c) (bb / R) with hhi
  obtain ⟨lam, hl1, hl2, hl3⟩ : ∃ lam : ℝ, lo < lam ∧ lam < hi ∧ B1 + lam * C1 ≠ 0 := by
    by_cases hm : B1 + ((lo + hi) / 2) * C1 = 0
    · by_cases hm' : B1 + ((lo + ((lo + hi) / 2)) / 2) * C1 = 0
      · exfalso
        have hC1 : C1 = 0 := by
          have : ((lo + hi) / 2 - (lo + ((lo + hi) / 2)) / 2) * C1 = 0 := by linarith only [hm, hm']
          rcases mul_eq_zero.mp this with h | h
          · exfalso; linarith
          · exact h
        have hB1 : B1 = 0 := by rw [hC1] at hm; linarith only [hm]
        exact h01 ⟨hB1, hC1⟩
      · exact ⟨_, by linarith only [hlohi], by linarith only [hlohi], hm'⟩
    · exact ⟨_, by linarith only [hlohi], by linarith only [hlohi], hm⟩
  have hl0 : 0 < lam := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hl1
  have hlN1 : -N1b / N1c < lam :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hl1
  have hlN5 : -N5b / N5c < lam :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hl1
  have hl1' : B1 / D < lam :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hl1
  have hlhi : lam < -N0b / N0c := lt_of_lt_of_le hl2 (min_le_left _ _)
  have hl3' : lam < bb / R := lt_of_lt_of_le hl2 (min_le_right _ _)
  have gN1 : -N1b < lam * N1c := (div_lt_iff₀ hN1c).1 hlN1
  have gN5 : -N5b < lam * N5c := (div_lt_iff₀ hN5c).1 hlN5
  have gB1 : B1 < lam * D := (div_lt_iff₀ hD).1 hl1'
  have gN0 : lam * N0c < -N0b := (lt_div_iff₀ hN0c).1 hlhi
  have gR : lam * R < bb := (lt_div_iff₀ hR).1 hl3'
  -- inner products with the view
  have hub : ∀ y : ℝ³, ⟪y, r25bbl_ub6 x lam⟫ = -⟪y, x 3 - x 5⟫ - lam * ⟪y, x 6 - x 4⟫ := by
    intro y
    unfold r25bbl_ub6
    rw [inner_sub_right, inner_neg_right, real_inner_smul_right]
  have w0 : ⟪x 0, r25bbl_ub6 x lam⟫ - ⟪x 5, r25bbl_ub6 x lam⟫ = 0 := by
    rw [← inner_sub_left, hub, hab, hac]; ring
  have w1 : ⟪x 1, r25bbl_ub6 x lam⟫ - ⟪x 5, r25bbl_ub6 x lam⟫ = -(B1 + lam * C1) := by
    rw [← inner_sub_left, hub]; ring
  have w2 : ⟪x 2, r25bbl_ub6 x lam⟫ - ⟪x 5, r25bbl_ub6 x lam⟫ = -(lam * R) := by
    rw [← inner_sub_left, hub, ib2]; ring
  have w3 : ⟪x 3, r25bbl_ub6 x lam⟫ - ⟪x 5, r25bbl_ub6 x lam⟫ = -bb := by
    rw [← inner_sub_left, hub, hbc]; ring
  have w4 : ⟪x 4, r25bbl_ub6 x lam⟫ - ⟪x 5, r25bbl_ub6 x lam⟫ = -(bb - q) := by
    rw [← inner_sub_left, hub, ic4, ib4]; ring
  have hND : ∀ T : Fin 9, ⟪F.N T, r25bbl_ub6 x lam⟫ = -⟪F.N T, x 3 - x 5⟫ - lam * ⟪F.N T, x 6 - x 4⟫ :=
    fun T => hub _
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := r25bb_D6 F h4 h5 hra hb he hr5 (r25bbl_ub6 x lam)
  have hlD : lam * D = lam * R - lam * C1 := by rw [hDR]; ring
  -- the cross letters
  set d : ℝ³ := R • (x 3 - x 5) + bb • (x 6 - x 4) with hd
  have hdY : ∀ y : ℝ³, ⟪d, y⟫ = R * ⟪y, x 3 - x 5⟫ + bb * ⟪y, x 6 - x 4⟫ := by
    intro y
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm y (x 3 - x 5),
      real_inner_comm y (x 6 - x 4)]
  have hdsub : ∀ p e : ℝ³, ⟪d, p - e⟫ = (R * ⟪p, x 3 - x 5⟫ + bb * ⟪p, x 6 - x 4⟫) -
      (R * ⟪e, x 3 - x 5⟫ + bb * ⟪e, x 6 - x 4⟫) := by
    intro p e; rw [inner_sub_right, hdY, hdY]
  have hdd : d ≠ 0 := by
    intro h0
    have := hdY (x 3 - x 5)
    rw [h0, inner_zero_left, hbc] at this
    linarith [mul_pos hR hbb]
  have hNe : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub 6 3 2, fz 6 3 (by decide), fz 6 2 (by decide)]; ring
  have hNd : ⟪F.N 6, d⟫ = 0 := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right, hN6b, hN6c]; ring
  have hed : ⟪x 3 - x 2, d⟫ = 0 := by
    rw [real_inner_comm, show x 3 - x 2 = (x 3 - x 5) - (x 2 - x 5) by abel, hdsub, ib2, hbc]
    have : ⟪x 2 - x 5, x 6 - x 4⟫ = R := rfl
    rw [this]; ring
  have hcr : ∀ y : Fin 7, ⟪d, x y - x 2⟫ ≠ 0 → ⟪F.N 6, cross (x 3 - x 2) (x y - x 2)⟫ ≠ 0 := fun y hy =>
    r25z_det_ne (ViewGen.N_ne_zero F 6) (ne (by decide : (3 : Fin 7) ≠ 2)) hdd hNe hNd hed hy
  have ho4 : ⟪d, x 4 - x 2⟫ ≠ 0 := by
    rw [show x 4 - x 2 = (x 4 - x 5) - (x 2 - x 5) by abel, hdsub, ib2, ic4, ib4]
    have : ⟪x 2 - x 5, x 6 - x 4⟫ = R := rfl
    rw [this]; intro h; linarith only [mul_pos hR (neg_pos.mpr hQ), h, hR, hQ]
  have ho0 : ⟪d, x 0 - x 2⟫ ≠ 0 := by
    rw [show x 0 - x 2 = (x 0 - x 5) - (x 2 - x 5) by abel, hdsub, ib2, hab, hac]
    have : ⟪x 2 - x 5, x 6 - x 4⟫ = R := rfl
    rw [this]; intro h; linarith only [mul_pos hR hbb, h, hR, hbb]
  have hK' : B1 * R < bb * (R - C1) := by rw [← hDR]; exact hK
  have ho1 : ⟪d, x 1 - x 2⟫ ≠ 0 := by
    rw [show x 1 - x 2 = (x 1 - x 5) - (x 2 - x 5) by abel, hdsub, ib2]
    have : ⟪x 2 - x 5, x 6 - x 4⟫ = R := rfl
    rw [this]; intro h; linarith only [hK', h]
  -- assemble
  have hz6 : ⟪F.N 6, r25bbl_ub6 x lam⟫ = 0 := by rw [hND, hN6b, hN6c]; ring
  refine ⟨lam, hl0, hz6, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcr 4 ho4, hcr 0 ho0, hcr 1 ho1⟩
  · rw [hND, hN8c]; linarith only [hN8b]
  · rw [hND, hN3b]; linarith only [mul_pos hl0 (neg_pos.mpr hN3c), hl0, hN3c]
  · have : ⟪x 4, r25bbl_ub6 x lam⟫ - ⟪x 3, r25bbl_ub6 x lam⟫ < 0 := by linarith only [hQ, w3, w4]
    exact s2.2.mp this
  · rw [hND]; linarith only [gN1]
  · rw [hND]; linarith only [gN0]
  · rw [hND]; linarith only [gN5]
  · have : 0 < ⟪x 5, r25bbl_ub6 x lam⟫ - ⟪x 3, r25bbl_ub6 x lam⟫ := by linarith only [hbb, w3]
    exact s5.1.mp this
  · rw [hND]; have := mul_pos hl0 hN7c; intro h; linarith only [hN7b, this, h]
  · linarith only [hQ, w3, w4]
  · linarith only [gR, w2, w3]
  · linarith only [gB1, w1, w2, hlD]
  · linarith only [mul_pos hl0 hR, w0, w2, hl0, hR]
  · intro h; apply hl3; linarith only [w0, w1, h]
  · intro h
    have := F.inner_sub 6 4 0
    rw [q6] at this
    linarith only [mul_pos hc6 hC, h, this, hc6, hC]
  · exact hf0
  · exact hf1

/-- The B6 witness gives a `FaceChordView` on facet 235. -/
theorem r25bbl_b6w_fcv (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ < 0)
    (hD : 0 < ⟪x 2 - x 1, x 6 - x 4⟫)
    (hK : ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫)
    (hT1 : ⟪x 1 - x 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫ + ⟪F.N 0, x 3 - x 5⟫ * ⟪x 2 - x 1, x 6 - x 4⟫ < 0)
    (hT3a : -⟪F.N 1, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫)
    (hT3b : -⟪F.N 5, x 3 - x 5⟫ * ⟪x 2 - x 5, x 6 - x 4⟫ < ⟪x 3 - x 5, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫)
    (hW0 : ⟪F.N 0, x 3 - x 5⟫ < 0)
    (hW1 : ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 1, x 6 - x 4⟫ < ⟪F.N 1, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫)
    (hW5 : ⟪F.N 0, x 3 - x 5⟫ * ⟪F.N 5, x 6 - x 4⟫ < ⟪F.N 5, x 3 - x 5⟫ * ⟪F.N 0, x 6 - x 4⟫)
    (h01 : ¬(⟪x 1 - x 5, x 3 - x 5⟫ = 0 ∧ ⟪x 1 - x 5, x 6 - x 4⟫ = 0))
    (hf0 : F.f 6 (x 4) ≠ F.f 6 (x 1)) (hf1 : F.f 6 (x 0) ≠ F.f 6 (x 1)) :
    FaceChordView F 6 := by
  obtain ⟨lam, -, hnu, hL⟩ := r25bbl_b6w_anchor F h4 h5 hra hb he hr5 hQ hD hK hT1 hT3a hT3b hW0 hW1 hW5 h01 hf0 hf1
  exact r25bbl_fcv_b6w_at F _ hnu hL

end Minimality.T24.OSpec
