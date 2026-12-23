module

public import MathlibSubset
public import Minimality.Type24OffOB1B1TX2b
public import Minimality.Type24OffOB1SpineA1T

/-!
# Type24OffOB1B1TVStar

One view closes the whole piece ResB1T: V* = lex(x4 - x2, x6 - x4, x5 - x0) (Carbon A128 + our derivation, nopert229 notes/RISK-OFFOB1-1201.md V-STAR DERIVATION + A128 CHECK: 0 failures on 300000 exact adversary points). Eight level-1 facet signs from the nine facets alone; f1 has the sign of 1 - b4 and picks the 4-rim (0,6,3,5) or the 5-rim (0,1,6,3,5); unimodality by a dichotomy lemma and an elimination identity. Not used: CbarIn, not OB1, B1-B4, a4 >= 1, kOm < 0. (workflow lean-batch: sonnet PROVED in 11 turns; landed by hand after renaming vsL/vsRim4/vsRim5 to vst*.)
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym
  Minimality.T24.ViewGen

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

private theorem vs_isl (x : Fin 7 → ℝ³) (a b : Fin 7) (w : ℝ³) : ⟪x a - x b, w⟫ = ⟪x a, w⟫ - ⟪x b, w⟫ :=
  inner_sub_left _ _ _

private theorem vs_tie_u (hT : Q45TieLocusB1 x) : ⟪x 5 - x 0, x 4 - x 2⟫ = 0 := by
  rw [real_inner_comm, inner_sub_left]
  linarith [hT.1]

private theorem vs_tie_v (hT : Q45TieLocusB1 x) : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by
  rw [real_inner_comm, vs_isl]
  have h2 := hT.2
  linarith

private theorem vs_f1_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, x 4 - x 2⟫ = (oblX2 x 4 - 1) * F.f 1 (x 2) := by
  have c : ∀ a b : Fin 7, ⟪x a - x b, F.N 1⟫ = F.f 1 (x a) - F.f 1 (x b) := by
    intro a b
    rw [real_inner_comm, F.inner_sub]
  have r := M4.inner_rep F 4 (F.N 1)
  rw [c 4 1, c 0 1, c 2 1, c 6 1] at r
  have z0 := F.zero 1 0 (by decide)
  have z1 := F.zero 1 1 (by decide)
  have z6 := F.zero 1 6 (by decide)
  rw [z0, z1, z6] at r
  rw [F.inner_sub]
  linear_combination r

/-- V-STAR lemma vstar_f1 (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_f1 (F : S0xFac 9 s0x_S24 x) :
    (1 < oblX2 x 4 → ⟪F.N 1, x 4 - x 2⟫ < 0) ∧ (oblX2 x 4 < 1 → 0 < ⟪F.N 1, x 4 - x 2⟫) ∧
      (oblX2 x 4 = 1 → ⟪F.N 1, x 4 - x 2⟫ = 0) := by
  have n := F.neg 1 2 (by decide)
  rw [vs_f1_eq F]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith
  · nlinarith
  · rw [h]; ring

theorem vs_dec (F : S0xFac 9 s0x_S24 x) (w : Fin 7) :
    ∃ α β γ : ℝ, x w - x 0 = α • (x 2 - x 0) + β • (x 4 - x 0) + γ • (x 5 - x 0) := by
  obtain ⟨a, b, d, h⟩ := b1tx2_span F (x w - x 0)
  obtain ⟨b6, hb6, he5⟩ := b1tx2_e5dec F
  generalize -b6 * (F.f 3 (x 6) / F.f 3 (x 2)) = A at he5
  generalize -b6 * (F.f 2 (x 6) / F.f 2 (x 4)) = B at he5
  have hb : b6 ≠ 0 := hb6.ne
  refine ⟨a - b * A / b6, d - b * B / b6, b / b6, ?_⟩
  rw [h, he5]
  match_scalars <;> field_simp <;> ring

private theorem vs_dec_pos (F : S0xFac 9 s0x_S24 x) (w : Fin 7) (h3 : F.f 3 (x w) < 0) (h2 : F.f 2 (x w) < 0) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧
      x w - x 0 = α • (x 2 - x 0) + β • (x 4 - x 0) + γ • (x 5 - x 0) := by
  obtain ⟨α, β, γ, h⟩ := vs_dec F w
  have n32 := F.neg 3 2 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have e3 := congrArg (fun v => ⟪F.N 3, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 3 0 (by decide),
    F.zero 3 4 (by decide), F.zero 3 5 (by decide), sub_zero, mul_zero, add_zero] at e3
  have e2 := congrArg (fun v => ⟪F.N 2, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 2 0 (by decide),
    F.zero 2 2 (by decide), F.zero 2 5 (by decide), sub_zero, mul_zero, add_zero, zero_add] at e2
  refine ⟨α, β, γ, ?_, ?_, h⟩
  · by_contra hn; push Not at hn; nlinarith only [h3, e3, n32, hn]
  · by_contra hn; push Not at hn; nlinarith

theorem vs_ident (hT : Q45TieLocusB1 x) (w : Fin 7) {α β γ : ℝ}
    (h : x w - x 0 = α • (x 2 - x 0) + β • (x 4 - x 0) + γ • (x 5 - x 0)) :
    ⟪x w - x 0, x 4 - x 2⟫ = (α + β) * ⟪x 4 - x 0, x 4 - x 2⟫ - α * ⟪x 4 - x 2, x 4 - x 2⟫ := by
  have e := congrArg (fun v => ⟪v, x 4 - x 2⟫) h
  simp only [inner_add_left, real_inner_smul_left] at e
  have e2 : x 2 - x 0 = (x 4 - x 0) - (x 4 - x 2) := by abel
  rw [e2] at e
  rw [inner_sub_left (x 4 - x 0)] at e
  rw [e, vs_tie_u hT]
  ring

private theorem vs_gam (hT : Q45TieLocusB1 x) {α β γ : ℝ}
    (h : x 6 - x 0 = α • (x 2 - x 0) + β • (x 4 - x 0) + γ • (x 5 - x 0))
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (hg : γ < 0) : 1 < α + β := by
  have e := congrArg (fun v => ⟪v, x 5 - x 0⟫) h
  simp only [inner_add_left, real_inner_smul_left] at e
  have t2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [vs_isl, vs_isl]; linarith [hT.1]
  have t6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [vs_isl, vs_isl]; linarith [hT.2]
  have hn : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := by
    apply real_inner_self_pos.mpr
    intro h0
    simp [h0] at hc
  rw [t2, t6] at e
  by_contra hh; push Not at hh
  linarith only [mul_nonneg (sub_nonneg.2 hh) hc.le, mul_pos_of_neg_of_neg hg (neg_neg_of_pos hn),
    e, hh, hc, hg, hn]

/-- V-STAR lemma vstar_cone6 (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_cone6 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 1 < α + β ∧
      ⟪x 6 - x 0, x 4 - x 2⟫ = (α + β) * ⟪x 4 - x 0, x 4 - x 2⟫ - α * ⟪x 4 - x 2, x 4 - x 2⟫ := by
  obtain ⟨α, β, γ, hα, hβ, h⟩ := vs_dec_pos F 6 (F.neg 3 6 (by decide)) (F.neg 2 6 (by decide))
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have n15 := F.neg 1 5 (by decide)
  have e1 := congrArg (fun v => ⟪F.N 1, v⟫) h
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 1 0 (by decide),
    F.zero 1 6 (by decide), sub_zero] at e1
  have hg : γ < 0 := by
    by_contra hn; push Not at hn
    linarith only [mul_pos hα (neg_pos.2 n12), mul_pos hβ (neg_pos.2 n14),
      mul_nonneg hn (neg_pos.2 n15).le, e1, hα, n12, hβ, n14, hn, n15]
  exact ⟨α, β, hα, hβ, vs_gam hT h hc hg, vs_ident hT 6 h⟩

/-- V-STAR lemma vstar_cone1 (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_cone1 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ⟪x 1 - x 0, x 4 - x 2⟫ = (α + β) * ⟪x 4 - x 0, x 4 - x 2⟫ - α * ⟪x 4 - x 2, x 4 - x 2⟫ := by
  obtain ⟨α, β, γ, hα, hβ, h⟩ := vs_dec_pos F 1 (F.neg 3 1 (by decide)) (F.neg 2 1 (by decide))
  exact ⟨α, β, hα, hβ, vs_ident hT 1 h⟩

private theorem vs_U_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 4 - x 2, x 4 - x 2⟫ :=
  real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))

/-- V-STAR lemma vstar_dich (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_dich (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) :
    0 < ⟪x 4 - x 0, x 4 - x 2⟫ ∨ ⟪x 6 - x 0, x 4 - x 2⟫ < 0 := by
  obtain ⟨α, β, hα, hβ, h1, h⟩ := vstar_cone6 F hT hc
  have hU := vs_U_pos F
  by_cases hp : 0 < ⟪x 4 - x 0, x 4 - x 2⟫
  · exact Or.inl hp
  · push Not at hp
    right
    rw [h]
    linarith only [mul_pos hα hU, mul_nonneg (add_pos hα hβ).le (neg_nonneg.2 hp), hα, hU, hβ, hp]

/-- V-STAR lemma vstar_elim (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_elim (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (h5 : 1 ≤ oblX0 x 5)
    (hb4 : oblX2 x 4 ≤ 1) (ha4 : 0 < oblX0 x 4) (hc4 : 0 < oblX6 x 4) (hb5 : 0 < oblX2 x 5)
    (hc5 : 0 < oblX6 x 5) :
    0 < ⟪x 0 - x 1, x 4 - x 2⟫ ∨ 0 < ⟪x 6 - x 1, x 4 - x 2⟫ := by
  have hU := vs_U_pos F
  have r4 := M4.inner_rep F 4 (x 4 - x 2)
  have r5 := M4.inner_rep F 5 (x 4 - x 2)
  have t := vs_tie_u hT
  have e4 : ⟪x 4 - x 2, x 4 - x 2⟫ = ⟪x 4 - x 1, x 4 - x 2⟫ - ⟪x 2 - x 1, x 4 - x 2⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have e5 : ⟪x 5 - x 0, x 4 - x 2⟫ = ⟪x 5 - x 1, x 4 - x 2⟫ - ⟪x 0 - x 1, x 4 - x 2⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  by_contra hn
  push Not at hn
  obtain ⟨n0, n6⟩ := hn
  have c1 : 0 < oblX2 x 5 * ⟪x 4 - x 2, x 4 - x 2⟫ := mul_pos hb5 hU
  have key : oblX2 x 5 * ⟪x 4 - x 2, x 4 - x 2⟫ =
      (oblX0 x 4 * oblX2 x 5 + (1 - oblX2 x 4) * (oblX0 x 5 - 1)) * ⟪x 0 - x 1, x 4 - x 2⟫ +
      (oblX2 x 5 * oblX6 x 4 + (1 - oblX2 x 4) * oblX6 x 5) * ⟪x 6 - x 1, x 4 - x 2⟫ := by
    linear_combination (oblX2 x 5) * (e4 + r4) + (oblX2 x 4 - 1) * (t - e5 - r5)
  have p1 : 0 < oblX0 x 4 * oblX2 x 5 + (1 - oblX2 x 4) * (oblX0 x 5 - 1) := by
    linarith only [mul_pos ha4 hb5, mul_nonneg (sub_nonneg.2 hb4) (sub_nonneg.2 h5), ha4, hb5, hb4,
      h5]
  have p2 : 0 < oblX2 x 5 * oblX6 x 4 + (1 - oblX2 x 4) * oblX6 x 5 := by
    linarith only [mul_pos hb5 hc4, mul_nonneg (sub_nonneg.2 hb4) hc5.le, hb5, hc4, hb4, hc5]
  linarith only [mul_nonneg p1.le (neg_nonneg.2 n0), mul_nonneg p2.le (neg_nonneg.2 n6), c1, key,
    p1, n0, p2, n6]

private theorem vs_x3u (hT : Q45TieLocusB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 0, x 4 - x 2⟫ = s * ⟪x 4 - x 0, x 4 - x 2⟫ := by
  rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, vs_tie_u hT]; ring

private theorem vs_x35u (hT : Q45TieLocusB1 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 5, x 4 - x 2⟫ = s * ⟪x 4 - x 0, x 4 - x 2⟫ := by
  have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  rw [this, inner_sub_left, vs_x3u hT hd, vs_tie_u hT]; ring

/-- V-STAR lemma vstar_kle0 (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_kle0 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫)
    {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1)
    (hk : ⟪x 4 - x 0, x 4 - x 2⟫ ≤ 0) :
    0 < ⟪x 3 - x 6, x 4 - x 2⟫ ∧ 0 < ⟪x 0 - x 6, x 4 - x 2⟫ ∧ 0 < ⟪x 0 - x 1, x 4 - x 2⟫ := by
  obtain ⟨α, β, hα, hβ, h1, h6⟩ := vstar_cone6 F hT hc
  obtain ⟨α', β', hα', hβ', h1'⟩ := vstar_cone1 F hT
  have hU := vs_U_pos F
  have a36 : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
  have a06 : x 0 - x 6 = -(x 6 - x 0) := by abel
  have a01 : x 0 - x 1 = -(x 1 - x 0) := by abel
  refine ⟨?_, ?_, ?_⟩
  · rw [a36, inner_sub_left, vs_x3u hT hd, h6]
    linarith only [mul_pos hα hU,
      mul_nonneg (sub_nonneg.2 (le_of_lt (lt_trans hs1 h1)) : 0 ≤ α + β - s) (neg_nonneg.2 hk), hα,
      hU, hs1, h1, hk]
  · rw [a06, inner_neg_left, h6]
    linarith only [mul_pos hα hU, mul_nonneg (add_pos hα hβ).le (neg_nonneg.2 hk), hα, hU, hβ, hk]
  · rw [a01, inner_neg_left, h1']
    linarith only [mul_pos hα' hU, mul_nonneg (add_pos hα' hβ').le (neg_nonneg.2 hk), hα', hU, hβ',
      hk]

abbrev vstL : Fin 3 → Lev := ![Lev.pair 4 2, Lev.pair 6 4, Lev.pair 5 0]
def vstRim4 : ZMod 4 → Fin 7 := ![0, 6, 3, 5]
def vstRim5 : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

private theorem vs_tie_atoms (hT : Q45TieLocusB1 x) :
    ⟪x 5, x 4 - x 2⟫ = ⟪x 0, x 4 - x 2⟫ ∧ ⟪x 5, x 6 - x 4⟫ = ⟪x 0, x 6 - x 4⟫ := by
  have a := vs_tie_u hT
  have b := vs_tie_v hT
  rw [vs_isl] at a b
  exact ⟨by linarith, by linarith⟩

/-- V-STAR lemma vstar_rim4 (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_rim4 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (h1 : ⟪F.N 1, x 4 - x 2⟫ < 0)
    (hcl : ⟪x 6 - x 0, x 4 - x 2⟫ < 0 ∨ 0 < ⟪x 3 - x 5, x 4 - x 2⟫) : Gen.LexAny F := by
  obtain ⟨t1, t2⟩ := vs_tie_atoms hT
  have hff : FacFacts F vstL 0 [(1, 0, .neg)] := by
    unfold FacFacts AllP; exact h1
  have hrf : RimFacts F vstL 0
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(6, 0, 0, .neg), (3, 5, 0, .pos)]] := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨t1, t2, ?_⟩
    rcases hcl with h | h
    · left; show ⟪x 6, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫
      rw [vs_isl] at h; linarith
    · right; show ⟪x 5, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫
      rw [vs_isl] at h; linarith
  exact lexAny_of_view F vstL 0 vstRim4 ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    [(1, 0, .neg)] hff [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(6, 0, 0, .neg), (3, 5, 0, .pos)]] hrf
    [] (by unfold LexFacFacts AllP; trivial) [] (by unfold LexRimFacts CnfP AllP; trivial) (by decide)

/-- V-STAR lemma vstar_rim5a (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_rim5a (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (h1 : 0 ≤ ⟪F.N 1, x 4 - x 2⟫)
    (hA : 0 < ⟪x 3 - x 6, x 4 - x 2⟫ ∧ 0 < ⟪x 0 - x 6, x 4 - x 2⟫ ∧ 0 < ⟪x 0 - x 1, x 4 - x 2⟫) : Gen.LexAny F := by
  obtain ⟨t1, t2⟩ := vs_tie_atoms hT
  obtain ⟨a1, a2, a3⟩ := hA
  rw [vs_isl] at a1 a2 a3
  have hrf : RimFacts F vstL 0
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 6, 0, .pos)], [(0, 6, 0, .pos)], [(0, 1, 0, .pos)]] := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨t1, t2, ?_, ?_, ?_⟩
    · show ⟪x 6, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫
      linarith
    · show ⟪x 6, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫
      linarith
    · show ⟪x 1, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫
      linarith
  rcases h1.eq_or_lt with h0 | hp
  · have hff : FacFacts F vstL 0 [(1, 0, .zero)] := by
      unfold FacFacts AllP; exact h0.symm
    exact lexAny_of_view F vstL 0 vstRim5 ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .zero)] hff
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 6, 0, .pos)], [(0, 6, 0, .pos)], [(0, 1, 0, .pos)]] hrf
      [] (by unfold LexFacFacts AllP; trivial) [] (by unfold LexRimFacts CnfP AllP; trivial) (by decide)
  · have hff : FacFacts F vstL 0 [(1, 0, .pos)] := by
      unfold FacFacts AllP; exact hp
    exact lexAny_of_view F vstL 0 vstRim5 ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .pos)] hff
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 6, 0, .pos)], [(0, 6, 0, .pos)], [(0, 1, 0, .pos)]] hrf
      [] (by unfold LexFacFacts AllP; trivial) [] (by unfold LexRimFacts CnfP AllP; trivial) (by decide)

/-- V-STAR lemma vstar_rim5b (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
private theorem vstar_rim5b (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x) (h1 : 0 ≤ ⟪F.N 1, x 4 - x 2⟫)
    (hB : 0 < ⟪x 3 - x 5, x 4 - x 2⟫)
    (hcl : 0 < ⟪x 0 - x 1, x 4 - x 2⟫ ∨ 0 < ⟪x 6 - x 1, x 4 - x 2⟫) : Gen.LexAny F := by
  obtain ⟨t1, t2⟩ := vs_tie_atoms hT
  rw [vs_isl] at hB
  have hrf : RimFacts F vstL 0
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 5, 0, .pos)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] := by
    unfold RimFacts CnfP AllP AnyP
    refine ⟨t1, t2, ?_, ?_⟩
    · show ⟪x 5, x 4 - x 2⟫ < ⟪x 3, x 4 - x 2⟫
      linarith
    · rcases hcl with h | h
      · left; show ⟪x 1, x 4 - x 2⟫ < ⟪x 0, x 4 - x 2⟫
        rw [vs_isl] at h; linarith
      · right; show ⟪x 1, x 4 - x 2⟫ < ⟪x 6, x 4 - x 2⟫
        rw [vs_isl] at h; linarith
  rcases h1.eq_or_lt with h0 | hp
  · have hff : FacFacts F vstL 0 [(1, 0, .zero)] := by
      unfold FacFacts AllP; exact h0.symm
    exact lexAny_of_view F vstL 0 vstRim5 ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .zero)] hff
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 5, 0, .pos)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] hrf
      [] (by unfold LexFacFacts AllP; trivial) [] (by unfold LexRimFacts CnfP AllP; trivial) (by decide)
  · have hff : FacFacts F vstL 0 [(1, 0, .pos)] := by
      unfold FacFacts AllP; exact hp
    exact lexAny_of_view F vstL 0 vstRim5 ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
      [(1, 0, .pos)] hff
      [[(5, 0, 0, .zero)], [(5, 0, 1, .zero)], [(3, 5, 0, .pos)], [(1, 0, 0, .neg), (1, 6, 0, .neg)]] hrf
      [] (by unfold LexFacFacts AllP; trivial) [] (by unfold LexRimFacts CnfP AllP; trivial) (by decide)

/-- V-STAR lemma vstar_main (see RISK-OFFOB1-1201 V-STAR DERIVATION). -/
theorem vstar_main (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h5 : 1 ≤ oblX0 x 5) (hR : ResB1T x s) : Gen.LexAny F := by
  have hT : Q45TieLocusB1 x := hR.2.2.2.2
  have hnH : ¬ HlexB1 x := hR.2.2.2.1
  have hs1 : s < 1 := hR.2.1
  have hc := sp4_c_pos F hnH
  have T := M4.type24OfFac F
  obtain ⟨hb4', hc4, hb5, hc5⟩ := a1t_pos F
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  obtain ⟨f1a, f1b, f1c⟩ := vstar_f1 F
  by_cases hb : 1 < oblX2 x 4
  · have h1 := f1a hb
    refine vstar_rim4 F hT h1 ?_
    rcases vstar_dich F hT hc with hp | hn
    · right; rw [vs_x35u hT hd]; exact mul_pos hs hp
    · left; exact hn
  · push Not at hb
    have h1 : 0 ≤ ⟪F.N 1, x 4 - x 2⟫ := by
      rcases hb.lt_or_eq with h | h
      · exact (f1b h).le
      · exact (f1c h).ge
    have h1' : ⟪F.N 1, x 4 - x 2⟫ = 0 → 0 < ⟪F.N 1, x 6 - x 4⟫ := by
      intro _
      rw [F.inner_sub, F.zero 1 6 (by decide)]
      linarith [F.neg 1 4 (by decide)]
    by_cases hk : ⟪x 4 - x 0, x 4 - x 2⟫ ≤ 0
    · exact vstar_rim5a F hT h1 (vstar_kle0 F hT hc hd hs1 hk)
    · push Not at hk
      exact vstar_rim5b F hT h1 (by rw [vs_x35u hT hd]; exact mul_pos hs hk)
        (vstar_elim F hT h5 hb ha4 hc4 hb5 hc5)

end Minimality.T24.OSpec
