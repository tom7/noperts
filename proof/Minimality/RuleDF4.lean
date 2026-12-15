module

public import Minimality.Apex0Letters
public import Minimality.Chord04Letters
public import Minimality.AltitudeSum
public import Minimality.MidG0SeamS
public import Minimality.Type24TailHinge
public import Minimality.Type24SAT.K24.CornerOB1

@[expose] public section

/-!
# RuleDF4: Carbon A437 [CS-5RIM-046-123], A420 [CS-5RIM-46123] and [THEOREM-RULE-D-F4]

Facet 4 = {0,4,6}.  Views (Lean sign: foot minus apex, Carbon's `m` is `-m`, every Carbon height order flips):
* `m0 = footVec (x 4) (x 6) (x 0)` (letter f4(4,6,0), apex 0),
* `m6 = footVec (x 0) (x 4) (x 6)` (letter f4(0,4,6), apex 6),
* `V  = footVec (x 0) (x 6) (x 4)` (= V046, apex 4; Carbon's `m4 = -V`).
Heights `z_j(m) = ⟪x j, m⟫`.

* `csPair_core`: the Cauchy-Schwarz core, sharper than Carbon's: `m = p e1 + q e2 + w`, `p, q >= 0`, `p e1 + q e2 ≠ 0`,
  `⟪e1, w⟫, ⟪e2, w⟫ >= 0` give `0 < ⟪e1, m⟫ ∨ 0 < ⟪e2, m⟫` (no Gram determinant, no `g12` sign needed).
* `cs5rim_46123` (A420): `g01, g02 <= 0`, `0 <= lam0 <= 1`, `0 <= ⟪N5, m0⟫` give `z1 < z2 ∨ z1 < z6` at `m0`.
* `cs5rim_046_123` (A437): `g02, g12 <= 0`, `0 <= lam6 <= 1`, `0 <= ⟪N0, m6⟫` give `z1 < z0 ∨ z1 < z2` at `m6`.
* `z32_of_fail460`, `z32_of_fail046`: a failing letter with the named down set and the 5 named height
  distinctnesses has `z3 <= z2` (Lean sign; Carbon: `z2 <= z3`, strict when `z2 ≠ z3`).
* `rule_d_f4`: OB1, both down-set patterns, distinctness, `z3(V) <= z2(V)` and one strict among the three
  `z3 vs z2` comparisons give `LCRows` for f4(4,6,0) or f4(0,4,6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.RuleDF4

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.T24.Corner Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.RimCell
  Minimality.G11bT3Letter Minimality.G11bT3Small Minimality.G12CellLetters Minimality.G13Letter635
  Minimality.LongestEdge Minimality.OffBandT2Signs

/-! ### 1. The Cauchy-Schwarz core (pure) -/

theorem csPair_core {e1 e2 w m : ℝ³} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : p • e1 + q • e2 ≠ 0)
    (hm : m = p • e1 + q • e2 + w) (hw1 : 0 ≤ ⟪e1, w⟫) (hw2 : 0 ≤ ⟪e2, w⟫) :
    0 < ⟪e1, m⟫ ∨ 0 < ⟪e2, m⟫ := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hpos : 0 < ⟪p • e1 + q • e2, p • e1 + q • e2⟫ := real_inner_self_pos.2 hu
  have e : ⟪p • e1 + q • e2, m⟫ = ⟪p • e1 + q • e2, p • e1 + q • e2⟫ + ⟪p • e1 + q • e2, w⟫ := by
    rw [hm, inner_add_right]
  have ew : ⟪p • e1 + q • e2, w⟫ = p * ⟪e1, w⟫ + q * ⟪e2, w⟫ := by
    simp only [inner_add_left, real_inner_smul_left]
  have em : ⟪p • e1 + q • e2, m⟫ = p * ⟪e1, m⟫ + q * ⟪e2, m⟫ := by
    simp only [inner_add_left, real_inner_smul_left]
  nlinarith [mul_nonneg hp hw1, mul_nonneg hq hw2, mul_nonpos_of_nonneg_of_nonpos hp h1,
    mul_nonpos_of_nonneg_of_nonpos hq h2]

/-- Instance of `csPair_core`. -/
example : 0 < ⟪(EuclideanSpace.single 0 1 : ℝ³), (EuclideanSpace.single 0 1 : ℝ³)⟫ ∨
    0 < ⟪(0 : ℝ³), (EuclideanSpace.single 0 1 : ℝ³)⟫ :=
  csPair_core (p := 1) (q := 0) (w := 0) zero_le_one le_rfl (by simp) (by simp) (by simp) (by simp)

/-! ### 2. Frame helpers -/

variable {x : Fin 7 → ℝ³}

theorem frame4 (F : S0xFac 9 s0x_S24 x) :
    x 4 - x 1 = Yf x 4 0 • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) :=
  Minimality.MidG0SeamS.frame_decomp209 (frameE_det_ne_of_fac F) 4

/-- `f0 (x i) = Y_i2 f0 (x 6)` (facet 0 = {0,1,2}). -/
theorem f0_frame (F : S0xFac 9 s0x_S24 x) (i : Fin 7) : F.f 0 (x i) = Yf x i 2 * F.f 0 (x 6) := by
  have e1 := Minimality.MidG0SeamS.frame_decomp209 (frameE_det_ne_of_fac F) i
  have ev := congrArg (fun v => ⟪F.N 0, v⟫) e1
  simp only [inner_add_right, real_inner_smul_right] at ev
  rw [F.inner_sub, F.inner_sub, F.inner_sub, F.inner_sub, F.zero 0 1 (by decide), F.zero 0 0 (by decide),
    F.zero 0 2 (by decide)] at ev
  linear_combination ev

theorem footVec_swap (A B C : ℝ³) (h : A ≠ B) : footVec A B C = footVec B A C := by
  have hAB : ⟪A - B, A - B⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 h)).ne'
  have hl : footLam B A C = 1 - footLam A B C := by
    unfold footLam
    have e1 : B - A = -(A - B) := by abel
    have e2 : A - C = (A - B) + (B - C) := by abel
    rw [e1, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg, e2, inner_add_left]
    field_simp
    ring
  rw [footVec_eq, footVec_eq, hl]
  module

/-- The triangle 4-6-0 is non-degenerate (facets 8 = {3,4,6} and 3 = {0,3,4,5}). -/
theorem triInd460 (F : S0xFac 9 s0x_S24 x) : Minimality.AltSum.TriInd (x 4) (x 6) (x 0) := by
  intro a b e
  have e8 := congrArg (fun v => ⟪F.N 8, v⟫) e
  have e3 := congrArg (fun v => ⟪F.N 3, v⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at e8 e3
  rw [F.inner_sub, F.inner_sub, F.zero 8 6 (by decide), F.zero 8 4 (by decide)] at e8
  rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at e3
  have n8 := F.neg 8 0 (by decide)
  have n3 := F.neg 3 6 (by decide)
  have hb : b = 0 := by
    have : b * F.f 8 (x 0) = 0 := by linear_combination e8
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h n8.ne
  have ha : a = 0 := by
    have : a * F.f 3 (x 6) = 0 := by linear_combination e3
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h n3.ne
  exact ⟨ha, hb⟩

/-! ### 3. [CS-5RIM-46123] (A420) at `m0` and [CS-5RIM-046-123] (A437) at `m6` -/

/-- `m0` in the frame: `m0 = (1-l) b E1 + ((1-l) c + l) E2 + ((1-l) a - 1) E0`. -/
theorem m0_frame (F : S0xFac 9 s0x_S24 x) :
    footVec (x 4) (x 6) (x 0) =
      ((1 - footLam (x 4) (x 6) (x 0)) * Yf x 4 1) • (x 2 - x 1) +
      ((1 - footLam (x 4) (x 6) (x 0)) * Yf x 4 2 + footLam (x 4) (x 6) (x 0)) • (x 6 - x 1) +
      ((1 - footLam (x 4) (x 6) (x 0)) * Yf x 4 0 - 1) • (x 0 - x 1) := by
  have h4 := frame4 F
  rw [footVec_eq]
  linear_combination (norm := module) (1 - footLam (x 4) (x 6) (x 0)) • h4

/-- `m6` in the frame: `m6 = (1 - l + l a) E0 + l b E1 + (l c - 1) E2`. -/
theorem m6_frame (F : S0xFac 9 s0x_S24 x) :
    footVec (x 0) (x 4) (x 6) =
      (1 - footLam (x 0) (x 4) (x 6) + footLam (x 0) (x 4) (x 6) * Yf x 4 0) • (x 0 - x 1) +
      (footLam (x 0) (x 4) (x 6) * Yf x 4 1) • (x 2 - x 1) +
      (footLam (x 0) (x 4) (x 6) * Yf x 4 2 - 1) • (x 6 - x 1) := by
  have h4 := frame4 F
  rw [footVec_eq]
  linear_combination (norm := module) (footLam (x 0) (x 4) (x 6)) • h4

/-- `⟪N0, m6⟫ = f0(x6) (l c - 1)`. -/
theorem n0_046_eq (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫ =
      F.f 0 (x 6) * (footLam (x 0) (x 4) (x 6) * Yf x 4 2 - 1) := by
  rw [innerFoot_gen, F.zero 0 0 (by decide), f0_frame F 4]
  ring

/-- **[CS-5RIM-46123]** (A420), Lean sign.  Uses only `g01, g02 <= 0` of OB1. -/
theorem cs5rim_46123 (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h0 : 0 ≤ footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) ≤ 1)
    (hN5 : 0 ≤ ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) :
    ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ < ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ∨
      ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ < ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ := by
  set l := footLam (x 4) (x 6) (x 0) with hl
  have pb := Minimality.T24.TailHinge.coord_pos_1 F 4 (by decide)
  have pc := Minimality.T24.TailHinge.coord_pos_0 F 4 (by decide)
  have hal : (1 - l) * Yf x 4 0 - 1 ≤ 0 := by
    have e := Minimality.Apex0Letters.n5_460_eq F
    rw [← hl] at e
    have hD : 0 < -F.f 5 (x 0) := by have := F.neg 5 0 (by decide); linarith
    by_contra hc; push Not at hc
    nlinarith
  have hq : 0 < (1 - l) * Yf x 4 2 + l := by
    rcases lt_or_eq_of_le h1 with h | h
    · nlinarith
    · rw [h]; norm_num
  have hu : ((1 - l) * Yf x 4 1) • (x 2 - x 1) + ((1 - l) * Yf x 4 2 + l) • (x 6 - x 1) ≠ 0 := by
    intro e
    have ev := congrArg (fun v => ⟪F.N 0, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at ev
    rw [F.inner_sub, F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide)] at ev
    have n6 := F.neg 0 6 (by decide)
    nlinarith
  have hw1 : 0 ≤ ⟪x 2 - x 1, ((1 - l) * Yf x 4 0 - 1) • (x 0 - x 1)⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonneg_of_nonpos_of_nonpos hal h01
  have hw2 : 0 ≤ ⟪x 6 - x 1, ((1 - l) * Yf x 4 0 - 1) • (x 0 - x 1)⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
    exact mul_nonneg_of_nonpos_of_nonpos hal h02
  rcases csPair_core (mul_nonneg (by linarith) pb.le) hq.le hu (m0_frame F) hw1 hw2 with h | h
  · left; rw [inner_sub_left] at h; linarith
  · right; rw [inner_sub_left] at h; linarith

/-- **[CS-5RIM-046-123]** (A437), Lean sign.  Uses only `g02, g12 <= 0` of OB1. -/
theorem cs5rim_046_123 (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h0 : 0 ≤ footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) ≤ 1)
    (hN0 : 0 ≤ ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) :
    ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ∨
      ⟪x 1, footVec (x 0) (x 4) (x 6)⟫ < ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ := by
  set l := footLam (x 0) (x 4) (x 6) with hl
  have pa := Minimality.T24.TailHinge.coord_pos_2 F 4 (by decide)
  have pb := Minimality.T24.TailHinge.coord_pos_1 F 4 (by decide)
  have hgam : l * Yf x 4 2 - 1 ≤ 0 := by
    have e := n0_046_eq F
    rw [← hl] at e
    have n6 := F.neg 0 6 (by decide)
    by_contra hc; push Not at hc
    nlinarith
  have hp : 0 < 1 - l + l * Yf x 4 0 := by
    rcases lt_or_eq_of_le h1 with h | h
    · nlinarith
    · rw [h]; linarith
  have hu : (1 - l + l * Yf x 4 0) • (x 0 - x 1) + (l * Yf x 4 1) • (x 2 - x 1) ≠ 0 := by
    intro e
    have ev := congrArg (fun v => ⟪F.N 5, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at ev
    rw [F.inner_sub, F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide)] at ev
    have n0 := F.neg 5 0 (by decide)
    nlinarith
  have hw1 : 0 ≤ ⟪x 0 - x 1, (l * Yf x 4 2 - 1) • (x 6 - x 1)⟫ := by
    rw [real_inner_smul_right]
    exact mul_nonneg_of_nonpos_of_nonpos hgam h02
  have hw2 : 0 ≤ ⟪x 2 - x 1, (l * Yf x 4 2 - 1) • (x 6 - x 1)⟫ := by
    rw [real_inner_smul_right]
    exact mul_nonneg_of_nonpos_of_nonpos hgam h12
  rcases csPair_core hp.le (mul_nonneg h0 pb.le) hu (m6_frame F) hw1 hw2 with h | h
  · left; rw [inner_sub_left] at h; linarith
  · right; rw [inner_sub_left] at h; linarith

/-! ### 4. Failing letters force `z3 <= z2` (Lean sign) -/

/-- f4(0,4,6) closer from unimodality of the 5-rim 0-4-3-2-1 (down set {0,2,3,6} in Carbon's words: file-sign
`N0, N2, N6 > 0`). -/
theorem lcRows_f4_046_uni (F : S0xFac 9 s0x_S24 x)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (hu : IsCyclicUnimodal (skipAt (fun i => ⟪x (Minimality.Chord04Letters.rimA046 i),
      footVec (x 0) (x 4) (x 6)⟫) 0)) :
    LCRows F 4 0 4 6 := by
  have key : CaseRes F 0 4 6 {3} {0, 2, 6} (N := 4) Minimality.Chord04Letters.rimA046 := by
    refine ⟨{0, 2, 6}, by decide, Minimality.Chord04Letters.cycA046, ?_, ?_, hu⟩
    · intro u hu'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rcases hu' with rfl | rfl | rfl <;> assumption
    · intro u hu' hn; exact absurd hu' hn
  exact lcRows_of_caseRes F (f := 4) (g := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (AP := {3}) (AN := {1, 5, 7, 8}) (Fr := {0, 2, 6}) (by decide) (by decide) (by decide) h0 h1
    (by norm_num) Minimality.Chord04Letters.injA046 (by decide) (by decide) (by decide) key

/-- f4(4,6,0) with down set {5,7,8} (file sign `N5 > 0`, `N6 < 0`; `N7, N8 > 0` automatic) fails only with
`z3 <= z2` at `m0`, given the five height distinctnesses of the 4-cycle 6-1-2-3 other than `z2 ≠ z3`. -/
theorem z32_of_fail460 (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h0 : 0 < footLam (x 4) (x 6) (x 0)) (h1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (hfail : ¬ LCRows F 4 4 6 0) :
    ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ ≤ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ := by
  by_contra hlt; push Not at hlt
  have cs := cs5rim_46123 F h01 h02 h0.le h1.le n5.le
  set m := footVec (x 4) (x 6) (x 0) with hm
  apply hfail
  refine Minimality.Apex0Letters.lcRows_f4_460 F hFC h0 h1 (Or.inr (Or.inr (Or.inl ⟨n5, n6, ?_⟩)))
  refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ⟪x 6, m⟫ ≠ ⟪x 1, m⟫; exact d61
  · show ⟪x 6, m⟫ ≠ ⟪x 2, m⟫; exact d62
  · show ⟪x 6, m⟫ ≠ ⟪x 3, m⟫; exact d63
  · show ⟪x 1, m⟫ ≠ ⟪x 2, m⟫; exact d12
  · show ⟪x 1, m⟫ ≠ ⟪x 3, m⟫; exact d13
  · show ⟪x 2, m⟫ ≠ ⟪x 3, m⟫; exact hlt.ne
  · right; right; right; show ⟪x 2, m⟫ < ⟪x 3, m⟫; exact hlt
  · show ⟪x 1, m⟫ < ⟪x 6, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 6, m⟫ ∨ ⟪x 1, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 2, m⟫
    rcases cs with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h

/-- f4(0,4,6) with down set {0,2,3,6} (file sign `N0, N2, N6 > 0`; `N3 > 0` automatic) fails only with
`z3 <= z2` at `m6`, given the five height distinctnesses of the 4-cycle (4=0)-3-2-1 other than `z2 ≠ z3`. -/
theorem z32_of_fail046 (F : S0xFac 9 s0x_S24 x)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (h0 : 0 < footLam (x 0) (x 4) (x 6)) (h1 : footLam (x 0) (x 4) (x 6) < 1)
    (n0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (n2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (n6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (d03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (d02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (d01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (d31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (d21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hfail : ¬ LCRows F 4 0 4 6) :
    ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≤ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ := by
  by_contra hlt; push Not at hlt
  have cs := cs5rim_046_123 F h02 h12 h0.le h1.le n0.le
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 6) (hinj.ne (show (0 : Fin 7) ≠ 4 by decide))
  set m := footVec (x 0) (x 4) (x 6) with hm
  apply hfail
  refine lcRows_f4_046_uni F h0 h1 n0 n2 n6 ?_
  refine uni4 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show ⟪x 4, m⟫ ≠ ⟪x 3, m⟫; rw [← tie]; exact d03
  · show ⟪x 4, m⟫ ≠ ⟪x 2, m⟫; rw [← tie]; exact d02
  · show ⟪x 4, m⟫ ≠ ⟪x 1, m⟫; rw [← tie]; exact d01
  · show ⟪x 3, m⟫ ≠ ⟪x 2, m⟫; exact hlt.ne'
  · show ⟪x 3, m⟫ ≠ ⟪x 1, m⟫; exact d31
  · show ⟪x 2, m⟫ ≠ ⟪x 1, m⟫; exact d21
  · right; right; left; show ⟪x 2, m⟫ < ⟪x 3, m⟫; exact hlt
  · show ⟪x 3, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 1, m⟫ < ⟪x 4, m⟫ ∨ ⟪x 3, m⟫ < ⟪x 2, m⟫ ∨ ⟪x 1, m⟫ < ⟪x 2, m⟫
    rw [← tie]
    rcases cs with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

/-! ### 5. [THEOREM-RULE-D-F4] -/

/-- AltSum on facet 4 against `x2 - x3`: the three `z2 - z3` (Lean sign) are never all `>= 0` with one `> 0`. -/
theorem altsum_f4_23 (F : S0xFac 9 s0x_S24 x)
    (a0 : ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ ≤ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (a6 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≤ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (a4 : ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ = ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ∧
    ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ = ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ∧
    ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ = ⟪x 2, footVec (x 0) (x 6) (x 4)⟫ := by
  have hT := triInd460 F
  have hs := Minimality.AltSum.altitude_sum hT (x 2 - x 3)
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rw [footVec_swap (x 6) (x 0) (x 4) (hinj.ne (by decide))] at hs
  have p1 : 0 < ⟪footVec (x 4) (x 6) (x 0), footVec (x 4) (x 6) (x 0)⟫ :=
    real_inner_self_pos.2 hT.footVec_ne
  have p2 : 0 < ⟪footVec (x 0) (x 6) (x 4), footVec (x 0) (x 6) (x 4)⟫ := by
    have := real_inner_self_pos.2 hT.cyc.footVec_ne
    rwa [footVec_swap (x 6) (x 0) (x 4) (hinj.ne (by decide))] at this
  have p3 : 0 < ⟪footVec (x 0) (x 4) (x 6), footVec (x 0) (x 4) (x 6)⟫ :=
    real_inner_self_pos.2 hT.cyc2.footVec_ne
  simp only [inner_sub_left] at hs
  have q1 := div_nonneg (sub_nonneg.2 a0) p1.le
  have q2 := div_nonneg (sub_nonneg.2 a4) p2.le
  have q3 := div_nonneg (sub_nonneg.2 a6) p3.le
  have r1 : (⟪x 2, footVec (x 4) (x 6) (x 0)⟫ - ⟪x 3, footVec (x 4) (x 6) (x 0)⟫) /
      ⟪footVec (x 4) (x 6) (x 0), footVec (x 4) (x 6) (x 0)⟫ = 0 := by linarith
  have r2 : (⟪x 2, footVec (x 0) (x 6) (x 4)⟫ - ⟪x 3, footVec (x 0) (x 6) (x 4)⟫) /
      ⟪footVec (x 0) (x 6) (x 4), footVec (x 0) (x 6) (x 4)⟫ = 0 := by linarith
  have r3 : (⟪x 2, footVec (x 0) (x 4) (x 6)⟫ - ⟪x 3, footVec (x 0) (x 4) (x 6)⟫) /
      ⟪footVec (x 0) (x 4) (x 6), footVec (x 0) (x 4) (x 6)⟫ = 0 := by linarith
  rw [div_eq_zero_iff] at r1 r2 r3
  refine ⟨?_, ?_, ?_⟩
  · rcases r1 with h | h; linarith; linarith
  · rcases r3 with h | h; linarith; linarith
  · rcases r2 with h | h; linarith; linarith

/-- **[THEOREM-RULE-D-F4]** (A437), Lean sign.  `hV`: Carbon's `z2(m4) <= z3(m4)` (`m4 = -V`).  `hstr`: one of the
three `z3 vs z2` comparisons is strict (needed: with all three ties the AltSum identity gives no contradiction). -/
theorem rule_d_f4 (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (hOB : OB1 x)
    -- f4(4,6,0), down set {5,7,8}
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    -- f4(0,4,6), down set {0,2,3,6}
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    -- the V046 order and strictness
    (hV : ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫)
    (hstr : ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ∨
      ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ∨
      ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    LCRows F 4 4 6 0 ∨ LCRows F 4 0 4 6 := by
  obtain ⟨h01, h02, h12⟩ := hOB
  by_contra hc
  push Not at hc
  obtain ⟨f0, f6⟩ := hc
  have a0 := z32_of_fail460 F hFC h01 h02 l0 l1 n5 n6 d61 d62 d63 d12 d13 f0
  have a6 := z32_of_fail046 F h02 h12 k0 k1 m0 m2 m6 e03 e02 e01 e31 e21 f6
  obtain ⟨q0, q6, q4⟩ := altsum_f4_23 F a0 a6 hV
  rcases hstr with h | h | h
  · exact h q0
  · exact h q6
  · exact h q4

theorem rupert_rule_d_f4 (F : S0xFac 9 s0x_S24 x) (hFC : ¬ FacetCellF F) (hOB : OB1 x)
    (l0 : 0 < footLam (x 4) (x 6) (x 0)) (l1 : footLam (x 4) (x 6) (x 0) < 1)
    (n5 : 0 < ⟪F.N 5, footVec (x 4) (x 6) (x 0)⟫) (n6 : ⟪F.N 6, footVec (x 4) (x 6) (x 0)⟫ < 0)
    (d61 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 1, footVec (x 4) (x 6) (x 0)⟫)
    (d62 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d63 : ⟪x 6, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (d12 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫)
    (d13 : ⟪x 1, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 3, footVec (x 4) (x 6) (x 0)⟫)
    (k0 : 0 < footLam (x 0) (x 4) (x 6)) (k1 : footLam (x 0) (x 4) (x 6) < 1)
    (m0 : 0 < ⟪F.N 0, footVec (x 0) (x 4) (x 6)⟫) (m2 : 0 < ⟪F.N 2, footVec (x 0) (x 4) (x 6)⟫)
    (m6 : 0 < ⟪F.N 6, footVec (x 0) (x 4) (x 6)⟫)
    (e03 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 3, footVec (x 0) (x 4) (x 6)⟫)
    (e02 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫)
    (e01 : ⟪x 0, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e31 : ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (e21 : ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 1, footVec (x 0) (x 4) (x 6)⟫)
    (hV : ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≤ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫)
    (hstr : ⟪x 3, footVec (x 4) (x 6) (x 0)⟫ ≠ ⟪x 2, footVec (x 4) (x 6) (x 0)⟫ ∨
      ⟪x 3, footVec (x 0) (x 4) (x 6)⟫ ≠ ⟪x 2, footVec (x 0) (x 4) (x 6)⟫ ∨
      ⟪x 3, footVec (x 0) (x 6) (x 4)⟫ ≠ ⟪x 2, footVec (x 0) (x 6) (x 4)⟫) :
    IsRupert (univ.image x) := by
  rcases rule_d_f4 F hFC hOB l0 l1 n5 n6 d61 d62 d63 d12 d13 k0 k1 m0 m2 m6 e03 e02 e01 e31 e21 hV hstr
    with h | h
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide) h
  · exact isRupert_of_LCRows F (by decide) (by decide) (by decide) h

end Minimality.RuleDF4
