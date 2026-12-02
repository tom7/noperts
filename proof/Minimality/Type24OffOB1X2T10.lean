module

public import Minimality.Type24OffOB1Res29

/-!
# Type24OffOB1X2T10

B1T X2 tie closer X10: x2_t10 (view 5:023:+++; nopert229 notes/RISK-OFFOB1-1201.md X2 TIES SPEC). Case split on a5 = 1 (facet 5 zero, lemma x10_n5z) versus a5 > 1 (facet 5 positive, x10_n5), with the same view 5:023:+++ (cycle 0,2,6,4) and lexAny_of_view. Facets 7 and 8 come from b1tx2_f50 and x10_f8 (N8 applied to hd). Rim facts: x10_rim1/2 from sp4_c_pos and the tie; x10_rim3 from the tie; x10_rim4 is the tie-specific kappa < 0 (x10_kappa), via (b5+c5) kappa = -c5 n from inner_rep at level 5, using hT and e5 = 0, and a1t_pos for b5, c5 > 0. (workflow x2-ties-v3: haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

open Minimality.T24.ViewGen

def x10Rim : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

theorem x10_isl (x : Fin 7 → ℝ³) (a b : Fin 7) (w : ℝ³) : ⟪x a - x b, w⟫ = ⟪x a, w⟫ - ⟪x b, w⟫ :=
  inner_sub_left _ _ _

/-- Facet 5 at the apex level: `f5 x5 = a5 f5 x0` (facet 5 vanishes on x1, x2, x6). -/
theorem x10_f5 (F : S0xFac 9 s0x_S24 x) : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
  have c : ∀ a b : Fin 7, ⟪x a - x b, F.N 5⟫ = F.f 5 (x a) - F.f 5 (x b) := by
    intro a b
    rw [real_inner_comm, F.inner_sub]
  have r := M4.inner_rep F 5 (F.N 5)
  rw [c 5 1, c 0 1, c 2 1, c 6 1] at r
  have z1 := F.zero 5 1 (by decide)
  have z2 := F.zero 5 2 (by decide)
  have z6 := F.zero 5 6 (by decide)
  linear_combination r + (1 - oblX0 x 5 - oblX2 x 5 - oblX6 x 5) * z1 + oblX2 x 5 * z2 + oblX6 x 5 * z6

theorem x10_n5 (F : S0xFac 9 s0x_S24 x) (ha : 1 < oblX0 x 5) : 0 < ⟪F.N 5, x 0 - x 5⟫ := by
  rw [F.inner_sub, x10_f5 F]
  have a0 := F.neg 5 0 (by decide)
  nlinarith [mul_pos (sub_pos.2 ha) (neg_pos.2 a0)]

theorem x10_n5z (F : S0xFac 9 s0x_S24 x) (ha : oblX0 x 5 = 1) : ⟪F.N 5, x 0 - x 5⟫ = 0 := by
  rw [F.inner_sub, x10_f5 F, ha]
  ring

theorem x10_f8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) :
    F.f 8 (x 0) < F.f 8 (x 5) := by
  have ht := sp4_t_pos F hd
  have h := congrArg (fun v => ⟪F.N 8, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at h
  have a0 := F.neg 8 0 (by decide)
  have : 0 < t * (F.f 8 (x 5) - F.f 8 (x 0)) := by
    nlinarith [mul_pos (sub_pos.2 hs1) (neg_pos.2 a0)]
  exact sub_pos.mp (pos_of_mul_pos_right this ht.le)

theorem x10_n7 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) :
    ⟪F.N 7, x 0 - x 5⟫ < 0 := by
  rw [F.inner_sub]
  linarith [b1tx2_f50 F hd hs1]

theorem x10_n8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) :
    ⟪F.N 8, x 0 - x 5⟫ < 0 := by
  rw [F.inner_sub]
  linarith [x10_f8 F hd hs1]

/-- The tie-specific sign: `⟪x 6 - x 2, x 2 - x 0⟫ < 0` on the tie `⟪x 1 - x 0, x 6 - x 2⟫ = 0`. -/
theorem x10_kappa (F : S0xFac 9 s0x_S24 x) (hT : ⟪x 1 - x 0, x 6 - x 2⟫ = 0)
    (hE : ⟪x 5 - x 0, x 6 - x 2⟫ = 0) : ⟪x 6 - x 2, x 2 - x 0⟫ < 0 := by
  obtain ⟨-, -, -, hC⟩ := a1t_pos F
  have hB := (a1t_pos F).2.2.1
  have hn : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  rw [real_inner_comm (x 2 - x 0) (x 6 - x 2)]
  have r := M4.inner_rep F 5 (x 6 - x 2)
  have e1 := x10_isl x 1 0 (x 6 - x 2)
  have e2 := x10_isl x 5 0 (x 6 - x 2)
  have e3 := x10_isl x 6 2 (x 6 - x 2)
  have e4 := x10_isl x 2 0 (x 6 - x 2)
  have e5 := x10_isl x 5 1 (x 6 - x 2)
  have e6 := x10_isl x 0 1 (x 6 - x 2)
  have e7 := x10_isl x 2 1 (x 6 - x 2)
  have e8 := x10_isl x 6 1 (x 6 - x 2)
  rw [e1] at hT
  rw [e2] at hE
  rw [e3] at hn
  rw [e4]
  rw [e5, e6, e7, e8] at r
  have key : (oblX2 x 5 + oblX6 x 5) * (⟪x 2, x 6 - x 2⟫ - ⟪x 0, x 6 - x 2⟫) =
      -(oblX6 x 5 * (⟪x 6, x 6 - x 2⟫ - ⟪x 2, x 6 - x 2⟫)) := by
    linear_combination (-1 : ℝ) * r + hE + (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * hT
  have hBC : 0 < oblX2 x 5 + oblX6 x 5 := by linarith
  have hCn : 0 < oblX6 x 5 * (⟪x 6, x 6 - x 2⟫ - ⟪x 2, x 6 - x 2⟫) := mul_pos hC hn
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg hBC.le hc]

theorem x10_rim1 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hTie : Q45TieLocusB1 x) :
    CmpRel .neg ⟪x 2, x 0 - x 5⟫ ⟪x 0, x 0 - x 5⟫ := by
  have hc := sp4_c_pos F hnH
  have hc' := x10_isl x 4 0 (x 5 - x 0)
  have hz : x 0 - x 5 = -(x 5 - x 0) := by abel
  simp only [CmpRel]
  rw [hz, inner_neg_right, inner_neg_right]
  rw [hc'] at hc
  linarith [hTie.1, hTie.2]

theorem x10_rim2 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hTie : Q45TieLocusB1 x) :
    CmpRel .neg ⟪x 4, x 0 - x 5⟫ ⟪x 0, x 0 - x 5⟫ := by
  have hc := sp4_c_pos F hnH
  have hc' := x10_isl x 4 0 (x 5 - x 0)
  have hz : x 0 - x 5 = -(x 5 - x 0) := by abel
  simp only [CmpRel]
  rw [hz, inner_neg_right, inner_neg_right]
  rw [hc'] at hc
  linarith [hTie.1, hTie.2]

theorem x10_rim3 (hTie : Q45TieLocusB1 x) :
    CmpRel .zero ⟪x 6, x 0 - x 5⟫ ⟪x 2, x 0 - x 5⟫ := by
  have hz : x 0 - x 5 = -(x 5 - x 0) := by abel
  simp only [CmpRel]
  rw [hz, inner_neg_right, inner_neg_right]
  linarith [hTie.1, hTie.2]

theorem x10_rim4 (hTie : Q45TieLocusB1 x) (kap : ⟪x 6 - x 2, x 2 - x 0⟫ < 0) :
    CmpRel .neg ⟪x 6, x 2 - x 5⟫ ⟪x 2, x 2 - x 5⟫ := by
  have k0 := x10_isl x 6 2 (x 2 - x 5)
  have hs : x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) := by abel
  have k1 : ⟪x 6 - x 2, x 2 - x 5⟫ = ⟪x 6 - x 2, x 2 - x 0⟫ - ⟪x 6 - x 2, x 5 - x 0⟫ := by
    rw [hs]
    exact inner_sub_right (x 6 - x 2) (x 2 - x 0) (x 5 - x 0)
  have f := b1tx2_e5 hTie
  rw [real_inner_comm] at f
  simp only [CmpRel]
  linarith [k0, k1, f, kap]

theorem x2_t10 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hO : ¬ H24K.SAT.OB1 x) (hC : CbarIn x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hR : ResB1T x s) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hT : ⟪x 1 - x 0, x 6 - x 2⟫ = 0) : Gen.LexAny F := by
  have hTie : Q45TieLocusB1 x := hR.2.2.2.2
  have hnH : ¬ HlexB1 x := hR.2.2.2.1
  have hs1 : s < 1 := hR.2.1
  have hkap := x10_kappa F hT (b1tx2_e5 hTie)
  have hrf : RimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    exact ⟨x10_rim1 F hnH hTie, x10_rim2 F hnH hTie, x10_rim3 hTie, x10_rim4 hTie hkap⟩
  have hlf : LexFacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexFacFacts AllP
    trivial
  have hlr : LexRimFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP
    trivial
  by_cases hcase : oblX0 x 5 = 1
  · have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] := by
      unfold FacFacts AllP
      exact ⟨x10_n5z F hcase, x10_n7 F hd hs1, x10_n8 F hd hs1⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x10Rim
      ({0, 1, 4, 5} : Finset (Fin 9)) ({2, 3, 6, 7, 8} : Finset (Fin 9))
      [(5, 0, .zero), (7, 0, .neg), (8, 0, .neg)] hff
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] hlf [] hlr (by decide)
  · have hA : 1 < oblX0 x 5 := lt_of_le_of_ne h5 (fun h => hcase h.symm)
    have hff : FacFacts F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0]
        [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] := by
      unfold FacFacts AllP
      exact ⟨x10_n5 F hA, x10_n7 F hd hs1, x10_n8 F hd hs1⟩
    exact lexAny_of_view F ![Lev.pair 0 5, Lev.pair 2 5, Lev.pair 3 5] ![0, 0, 0] x10Rim
      ({0, 1, 4, 5} : Finset (Fin 9)) ({2, 3, 6, 7, 8} : Finset (Fin 9))
      [(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] hff
      [[(2, 0, 0, .neg)], [(4, 0, 0, .neg)], [(6, 2, 0, .zero)], [(6, 2, 1, .neg)]] hrf
      [] hlf [] hlr (by decide)

end Minimality.T24.OSpec
