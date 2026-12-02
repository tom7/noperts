module

public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1K0RA3V2

Right-angle chord-64 residue, the view lex(x0 - x5, +e_A, -e_C) (nopert229 notes/RISK-OFFOB1-1201.md RA RESIDUE 3): lexAny_of_ra3_V2a, lexAny_of_ra3_V2b. V2b is the r1 proof, unchanged. V2a uses the same view V2 = lex(x0 - x5, +e_A, -e_C), but the rim is the 4-cycle 2,5,3,6 and not 2,5,3,4,6. With f8 up, facets 6 and 7 are the only down facets, so vertex 4 is not on the silhouette. The earlier 'silhouette obstruction' came from using the 5-rim, which is the f8-down rim. The witness uses U={0,1,2,3,4,5,8}, Dn={6,7}, and lexAny_of_view. Three small lemmas give the rim depth order z2<z3, z5<z3, z3<z6=z4 at level 0. First, ra3v2_s_gt: from <N8,x3-x4>=0, f8>0 and x0 strictly inside facet 8, we get s>1. Second, ra3v2_t_lt: from <N6,x3-x5>=0, hg6>0 and x0 strictly inside facet 6, we get t<1. Third, ra3v2_z35: z3-z5 = -s<a,u> + (1-t)|u|^2 > 0, where <a,u> <= 0 follows from hRA and s>1. (workflow lean-batch: haiku:PARTIAL -> sonnet:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}


/-- Frame identity: `t (x 0 - x 5) = (1 - s) (x 0 - x 4) - (x 3 - x 4)` on the `hdec` decomposition. -/
theorem ra3v2_vec {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 0 - x 5) = (1 - s) • (x 0 - x 4) - (x 3 - x 4) := by
  linear_combination (norm := module) hdec

/-- Level-0 depth of `x 3 - x 4` is negative: `<x 3 - x 4, x 0 - x 5> = -B / t < 0` (B = |x 3 - x 4|^2). -/
theorem ra3v2_P (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪x 3 - x 4, x 0 - x 5⟫ < 0 := by
  have e : ⟪x 3 - x 4, t • (x 0 - x 5)⟫ = ⟪x 3 - x 4, (1 - s) • (x 0 - x 4) - (x 3 - x 4)⟫ := by
    rw [ra3v2_vec hdec]
  rw [real_inner_smul_right (x 3 - x 4) (x 0 - x 5) t, inner_sub_right (x 3 - x 4) ((1 - s) • (x 0 - x 4)) (x 3 - x 4),
    real_inner_smul_right (x 3 - x 4) (x 0 - x 4) (1 - s)] at e
  have h2 := real_inner_comm (x 3 - x 4) (x 0 - x 4)
  have h3 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by linarith
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
    real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide : (3 : Fin 7) ≠ 4))
  have h5 : (1 - s) * ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [h3, mul_zero]
  by_contra hP
  push Not at hP
  nlinarith [mul_nonneg ht.le hP, h5, e, hB]

/-- Levels of the view `V2 = lex(x 0 - x 5, +e_A, -e_C)`, `e_A = x 0 - x 4`, `e_C = x 6 - x 4`. -/
def ra3v2L : Fin 3 → Lev := ![.pair 0 5, .pair 0 4, .pair 4 6]

/-- Rim `2 5 3 4 6` of the view V2. -/
def ra3v2c : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]

/-- General form of `lexAny_of_ra3_V2b`: drops the unused hypotheses `hkJ hs hst hDK hB3 hΔ h4 h5 hg6 hz02`. -/
theorem lexAny_of_ra3_V2b_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t)
    (hz50 : 0 < ⟪x 5 - x 0, x 2 - x 3⟫)
    (hf5 : 0 < ⟪F.N 5, x 0 - x 5⟫)
    (hf7 : ⟪F.N 7, x 0 - x 5⟫ < 0)
    (hf8 : ⟪F.N 8, x 0 - x 5⟫ < 0)
    (hz35 : 0 < ⟪x 3 - x 5, x 0 - x 5⟫)
    : Gen.LexAny F := by
  obtain ⟨hc1, hc2⟩ := hc
  have hu := ra3v2_P F ht0 hRA hdec
  have hK2 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    have e : x 0 - x 5 = -(x 5 - x 0) := by abel
    rw [e, inner_neg_right, hc2, neg_zero]
  have hK3 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by
    have e : x 0 - x 4 = -(x 4 - x 0) := by abel
    rw [e, inner_neg_right, hc1, neg_zero]
  have hK4 : ⟪x 2 - x 3, x 0 - x 5⟫ < 0 := by
    have e : x 0 - x 5 = -(x 5 - x 0) := by abel
    have c := real_inner_comm (x 2 - x 3) (x 5 - x 0)
    rw [e, inner_neg_right]
    linarith
  simp only [inner_sub_left] at hu hK2 hK3 hK4 hz35
  have hff : FacFacts F ra3v2L ![0, 0, 0] ([(5, 0, .pos), (7, 0, .neg), (8, 0, .neg)] : List FacFact) := by
    unfold FacFacts AllP
    refine ⟨?_, ?_, ?_⟩
    · show 0 < ⟪F.N 5, x 0 - x 5⟫
      exact hf5
    · show ⟪F.N 7, x 0 - x 5⟫ < 0
      exact hf7
    · show ⟪F.N 8, x 0 - x 5⟫ < 0
      exact hf8
  have hrf : RimFacts F ra3v2L ![0, 0, 0]
      ([[(2, 3, 0, .neg)], [(3, 5, 0, .pos)], [(4, 3, 0, .pos)], [(4, 6, 0, .zero)], [(4, 6, 1, .zero)],
        [(6, 2, 0, .pos)]] : List (List RimAtom)) := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫
      linarith
    · show ⟪x 5, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫
      linarith
    · show ⟪x 3, x 0 - x 5⟫ < ⟪x 4, x 0 - x 5⟫
      linarith
    · show ⟪x 4, x 0 - x 5⟫ = ⟪x 6, x 0 - x 5⟫
      linarith
    · show ⟪x 4, x 0 - x 4⟫ = ⟪x 6, x 0 - x 4⟫
      linarith
    · show ⟪x 2, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
      linarith
  have hlf : LexFacFacts F ra3v2L ![0, 0, 0] [] := by
    unfold LexFacFacts AllP
    trivial
  have hlr : LexRimFacts F ra3v2L ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP
    trivial
  exact lexAny_of_view F ra3v2L ![0, 0, 0] ra3v2c ({0, 1, 2, 3, 4, 5} : Finset (Fin 9))
    ({6, 7, 8} : Finset (Fin 9)) _ hff _ hrf _ hlf _ hlr (by decide)


theorem lexAny_of_ra3_V2b (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hΔ : 0 ≤ Delta24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hz50 : 0 < ⟪x 5 - x 0, x 2 - x 3⟫) (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (hf5 : 0 < ⟪F.N 5, x 0 - x 5⟫) (hf7 : ⟪F.N 7, x 0 - x 5⟫ < 0) (hf8 : ⟪F.N 8, x 0 - x 5⟫ < 0) (hz02 : 0 < ⟪x 0 - x 2, x 0 - x 5⟫) (hz35 : 0 < ⟪x 3 - x 5, x 0 - x 5⟫) : Gen.LexAny F
 :=
  lexAny_of_ra3_V2b_g F hc hRA hdec ht0 hz50 hf5 hf7 hf8 hz35

theorem ra3v2_mem (t : Fin 9) (i : Fin 7) (h : i ∈ s0x_S24 t) : i ∈ s0x_S24 t := h

/-- f8 > 0 forces s > 1. -/
theorem ra3v2_s_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hf8 : 0 < ⟪F.N 8, x 0 - x 5⟫) : 1 < s := by
  have h34 : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
  have h04 : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide); linarith
  have e : x 3 - x 4 = (1 - s) • (x 0 - x 4) - t • (x 0 - x 5) := by
    have := ra3v2_vec hdec; linear_combination (norm := module) this
  rw [e, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at h34
  by_contra hs; push Not at hs
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (neg_nonneg.2 h04.le), mul_pos ht hf8]

/-- g6 > 0 forces t < 1. -/
theorem ra3v2_t_lt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫) : t < 1 := by
  have h35 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have h05 : ⟪F.N 6, x 0 - x 5⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 5 (by decide)]
    have := F.neg 6 0 (by decide); linarith
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    linear_combination (norm := module) hdec
  have e2 : x 5 - x 0 = -(x 0 - x 5) := by abel
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, e2, inner_neg_right] at h35
  by_contra ht; push Not at ht
  nlinarith [mul_pos hs hg6, mul_nonneg (sub_nonneg.2 ht) (neg_nonneg.2 h05.le)]

/-- z3 > z5 at level 0. -/
theorem ra3v2_z35 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (hf8 : 0 < ⟪F.N 8, x 0 - x 5⟫) : 0 < ⟪x 3 - x 5, x 0 - x 5⟫ := by
  have h1 := ra3v2_s_gt F ht0 hdec hf8
  have h2 := ra3v2_t_lt F hs hdec hg6
  have hu : 0 < ⟪x 0 - x 5, x 0 - x 5⟫ :=
    real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide : (0 : Fin 7) ≠ 5))
  have ha : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ :=
    real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide : (0 : Fin 7) ≠ 4))
  have e : x 3 - x 4 = (1 - s) • (x 0 - x 4) - t • (x 0 - x 5) := by
    have := ra3v2_vec hdec; linear_combination (norm := module) this
  rw [e, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hRA
  have e3 : x 3 - x 5 = -s • (x 0 - x 4) + (1 - t) • (x 0 - x 5) := by
    linear_combination (norm := module) hdec
  rw [e3, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hau : ⟪x 0 - x 4, x 0 - x 5⟫ ≤ 0 := by
    by_contra h; push Not at h
    nlinarith [mul_pos ht0 h, mul_pos (sub_pos.2 h1) ha]
  nlinarith [mul_nonneg hs.le (neg_nonneg.2 hau), mul_pos (sub_pos.2 h2) hu]

/-- Rim `2 5 3 6` of the view V2 when facet 8 is up. -/
def ra3v2c4 : ZMod 4 → Fin 7 := ![2, 5, 3, 6]

/-- General form of `lexAny_of_ra3_V2a`: drops the unused hypotheses `hkJ hst hDK hB3 hΔ h4 h5`. -/
theorem lexAny_of_ra3_V2a_g
    (F : S0xFac 9 s0x_S24 x)
    (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s)
    (ht0 : 0 < t)
    (hz50 : 0 < ⟪x 5 - x 0, x 2 - x 3⟫)
    (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫)
    (hf5 : 0 < ⟪F.N 5, x 0 - x 5⟫)
    (hf7 : ⟪F.N 7, x 0 - x 5⟫ < 0)
    (hf8 : 0 < ⟪F.N 8, x 0 - x 5⟫)
    : Gen.LexAny F := by
  obtain ⟨hc1, hc2⟩ := hc
  have hu := ra3v2_P F ht0 hRA hdec
  have hz35 := ra3v2_z35 F hs ht0 hRA hdec hg6 hf8
  have hK2 : ⟪x 6 - x 4, x 0 - x 5⟫ = 0 := by
    have e : x 0 - x 5 = -(x 5 - x 0) := by abel
    rw [e, inner_neg_right, hc2, neg_zero]
  have hK4 : ⟪x 2 - x 3, x 0 - x 5⟫ < 0 := by
    have e : x 0 - x 5 = -(x 5 - x 0) := by abel
    have c := real_inner_comm (x 2 - x 3) (x 5 - x 0)
    rw [e, inner_neg_right]
    linarith
  simp only [inner_sub_left] at hu hK2 hK4 hz35
  have hff : FacFacts F ra3v2L ![0, 0, 0] ([(5, 0, .pos), (7, 0, .neg), (8, 0, .pos)] : List FacFact) := by
    unfold FacFacts AllP
    refine ⟨?_, ?_, ?_⟩
    · show 0 < ⟪F.N 5, x 0 - x 5⟫
      exact hf5
    · show ⟪F.N 7, x 0 - x 5⟫ < 0
      exact hf7
    · show 0 < ⟪F.N 8, x 0 - x 5⟫
      exact hf8
  have hrf : RimFacts F ra3v2L ![0, 0, 0]
      ([[(2, 3, 0, .neg)], [(5, 3, 0, .neg)], [(3, 6, 0, .neg)], [(2, 6, 0, .neg)], [(5, 6, 0, .neg)]] :
        List (List RimAtom)) := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show ⟪x 2, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫
      linarith
    · show ⟪x 5, x 0 - x 5⟫ < ⟪x 3, x 0 - x 5⟫
      linarith
    · show ⟪x 3, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
      linarith
    · show ⟪x 2, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
      linarith
    · show ⟪x 5, x 0 - x 5⟫ < ⟪x 6, x 0 - x 5⟫
      linarith
  have hlf : LexFacFacts F ra3v2L ![0, 0, 0] [] := by
    unfold LexFacFacts AllP
    trivial
  have hlr : LexRimFacts F ra3v2L ![0, 0, 0] [] := by
    unfold LexRimFacts CnfP AllP
    trivial
  exact lexAny_of_view F ra3v2L ![0, 0, 0] ra3v2c4 ({0, 1, 2, 3, 4, 5, 8} : Finset (Fin 9))
    ({6, 7} : Finset (Fin 9)) _ hff _ hrf _ hlf _ hlr (by decide)

theorem lexAny_of_ra3_V2a (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (hΔ : 0 ≤ Delta24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hz50 : 0 < ⟪x 5 - x 0, x 2 - x 3⟫) (hg6 : 0 < ⟪F.N 6, x 4 - x 0⟫) (hf5 : 0 < ⟪F.N 5, x 0 - x 5⟫) (hf7 : ⟪F.N 7, x 0 - x 5⟫ < 0) (hf8 : 0 < ⟪F.N 8, x 0 - x 5⟫) : Gen.LexAny F :=
  lexAny_of_ra3_V2a_g F hc hRA hdec hs ht0 hz50 hg6 hf5 hf7 hf8

end Minimality.T24.OSpec
