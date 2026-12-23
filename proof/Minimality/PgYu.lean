module

public import Minimality.A42ge

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.O38SubC
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.A41f Minimality.A41f2
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b Minimality.A41j
open Minimality.A42ge

namespace Minimality.PgYuP

variable {x : Fin 7 → ℝ³}

/-! ## named residues (hand facts of Astra A42 sec. 1a, 2b not yet in Lean) -/

/-- sec. 1a (3): `M.T < 0`, `M = x4 - x0`, `T = x2 - x6`. -/
def PgMT : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), A42ge.PgCtx x F s t →
  ⟪x 4 - x 0, x 2 - x 6⟫ < 0

/-- the double tie `D.u = T.u = 0` (`D = x4 - x6`) at `p > d`, `t > 1`. -/
def PgDTTie : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), A42ge.PgCtx x F s t → 1 < t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → 0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫ → ⟪F.N 5, x 3 - x 5⟫ < 0 →
  ⟪x 4 - x 6, x 3 - x 5⟫ = 0 → ⟪x 2 - x 6, x 3 - x 5⟫ = 0 → Gen.LexAny F

/-- the case `p = d` (`n5(u) = 0`, facet 5 tangent too) of sec. 2b. -/
def PgEq5 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), A42ge.PgCtx x F s t → 1 < t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ → 0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫ → ⟪F.N 5, x 3 - x 5⟫ = 0 →
  0 ≤ ⟪x 4 - x 6, x 3 - x 5⟫ → 0 ≤ ⟪x 2 - x 6, x 3 - x 5⟫ → Gen.LexAny F

/-! ## `R.u > 0` (sec. 1a (6)) from the mirror rows -/

theorem r2_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) : 0 < ⟪x 3 - x 2, x 3 - x 5⟫ := by
  have hCR := h38_dom C.hF
  have hr := h38_hr C.hF
  have hq1 := C.hq1
  have hO : OB1 x := hCR.1
  have hp := p_pos F
  have hw := w_pos hCR
  have hwp := w_mul_p F
  rw [hq1] at hwp
  obtain ⟨-, -, -, hRH⟩ := Minimality.A33Rows.crown_pack hCR hr
  have hz6 := Minimality.A33Rows.z6_pos hCR hr
  obtain ⟨hmr, -⟩ := mirror_rows hCR hq1.le
  have hRP : x 3 - x 2 = Yf x 3 0 • ((x 0 - x 1) + omega3 x • (x 6 - x 1)) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, hxY F 3, hq1]
    have : Yf x 3 2 = omega3 x * Yf x 3 0 := by linarith
    rw [this]; module
  have hx3 : x 3 - x 1 = Yf x 3 0 • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [hxY F 3, hq1]
  have hu : x 3 - x 5 = ((x 3 - x 1) - (x 0 - x 1)) - (x 5 - x 0) := by abel
  have hRN : ⟪x 3 - x 2, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact C.hNP
  set a := ⟪x 3 - x 2, x 0 - x 1⟫ with ha
  set b := ⟪x 3 - x 2, x 2 - x 1⟫ with hb
  set c := ⟪x 3 - x 2, x 6 - x 1⟫ with hc
  have hc0 : 0 < c := by rw [hc, real_inner_comm]; exact hz6
  have hRH' : 0 ≤ a + omega3 x * b := by
    rw [inner_add_right, real_inner_smul_right] at hRH; exact hRH
  have hca : a ≤ c := by
    have e : c - a = ⟪x 3 - x 2, (x 6 - x 1) - (x 0 - x 1)⟫ := by rw [inner_sub_right]
    have e2 : ⟪x 3 - x 2, (x 6 - x 1) - (x 0 - x 1)⟫ =
        Yf x 3 0 * ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 6 - x 1) - (x 0 - x 1)⟫ := by
      rw [hRP, real_inner_smul_left]
    have e3 : ⟪(x 0 - x 1) + omega3 x • (x 6 - x 1), (x 6 - x 1) - (x 0 - x 1)⟫ =
        ⟪(x 6 - x 1) - (x 0 - x 1), (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ := real_inner_comm _ _
    rw [vA] at e3
    have : 0 ≤ c - a := by
      rw [e, e2, e3]
      apply mul_nonneg hp.le
      linarith only [hmr]
    linarith
  have hb0 : b ≤ 0 := by
    have e : b = Yf x 3 0 * (⟪x 0 - x 1, x 2 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 2 - x 1⟫) := by
      rw [hb, hRP, real_inner_smul_left, inner_add_left, real_inner_smul_left]
    have c1 := hO.1
    have c2 := hO.2.2
    rw [real_inner_comm] at c2
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hp.le (by linarith only [mul_nonneg hw.le (neg_nonneg.2 c2), c1, hw, c2])
  have ha0 : 0 ≤ a := by linarith only [mul_nonneg hw.le (neg_nonneg.2 hb0), hRH', hw, hb0]
  have hRu : ⟪x 3 - x 2, x 3 - x 5⟫ = (Yf x 3 0 - 1) * a + b + Yf x 3 2 * c := by
    rw [hu, hx3, inner_sub_right, hRN]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, ha, hb, hc]
    ring
  have key : 0 < omega3 x * ((Yf x 3 0 - 1) * a + b + Yf x 3 2 * c) := by
    have e : omega3 x * ((Yf x 3 0 - 1) * a + b + Yf x 3 2 * c) =
        (omega3 x * Yf x 3 0) * a - omega3 x * a + omega3 x * b + omega3 x * Yf x 3 2 * c := by ring
    have hwp' : omega3 x * Yf x 3 0 = Yf x 3 2 := by linarith
    rw [e, hwp']
    have hr0 : 0 < Yf x 3 2 := by linarith
    rcases le_or_gt 0 (Yf x 3 2 - omega3 x - 1) with hm | hm
    · linarith only [mul_nonneg hm ha0, mul_pos (mul_pos hw hr0) hc0, hRH', hm, ha0, hw, hr0, hc0]
    · linarith only [mul_nonneg (neg_nonneg.2 hm.le) (sub_nonneg.2 hca), mul_pos (mul_pos (sub_pos.2 hr) (add_pos one_pos hw)) hc0, hRH', hm, hca, hr, hw, hc0]
  rw [hRu]
  by_contra hn; push Not at hn
  linarith only [mul_nonpos_of_nonneg_of_nonpos hw.le hn, key, hw, hn]

/-! ## independence of the normals of facets 3 and 6 -/

private theorem li36 (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![F.N 3, F.N 6] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (fun v => ⟪v, x 4 - x 3⟫) h
  have h2 := congrArg (fun v => ⟪v, x 6 - x 3⟫) h
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h1 h2
  rw [F.inner_sub, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 3 (by decide), F.zero 6 3 (by decide)] at h1
  rw [F.inner_sub, F.inner_sub] at h2
  rw [F.zero 3 3 (by decide), F.zero 6 3 (by decide)] at h2
  have a4 := F.neg 6 4 (by decide)
  have a6 := F.neg 3 6 (by decide)
  have ht : t = 0 := by
    have : t * F.f 6 (x 4) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h a4.ne
  subst ht
  refine ⟨?_, rfl⟩
  have : s * F.f 3 (x 6) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h a6.ne

/-! ## the rim 2643 -/

def r2643 : ZMod 4 → Fin 7 := ![2, 6, 4, 3]
private theorem r2643_inj : Function.Injective r2643 := by decide
private theorem r2643_cyc : S0xCycUD s0x_S24 r2643 {7, 8} {0, 1, 2, 3, 4, 5, 6} := by decide +kernel
example : pairsRU 4 [(0, 3), (1, 2)] = true := by decide
example : pairsRU 4 [(0, 3), (1, 0)] = true := by decide

/-- rim 2643: 7, 8 up, the rest down; `2 < 3` and (`6 < 4` or `6 < 2`). -/
theorem close2643 (F : S0xFac 9 s0x_S24 x) (b d e : ℝ³)
    (g0 : FD F b d e 0) (g1 : FD F b d e 1) (g2 : FD F b d e 2) (g3 : FD F b d e 3)
    (g4 : FD F b d e 4) (g5 : FD F b d e 5) (g6 : FD F b d e 6) (f7 : FU F b d e 7) (f8 : FU F b d e 8)
    (h23 : LL x b d e 2 3) (h : LL x b d e 6 4 ∨ LL x b d e 6 2) : Gen.LexAny F := by
  have hU : ∀ t ∈ ({7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, b⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, b⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  rcases h with h | h
  · refine gen_closer F r2643 (by norm_num) r2643_inj _ _ r2643_cyc b d e hU hD [(0, 3), (1, 2)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h23
    · exact h
  · refine gen_closer F r2643 (by norm_num) r2643_inj _ _ r2643_cyc b d e hU hD [(0, 3), (1, 0)] ?_ (by decide)
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact h23
    · exact h

/-! ## signs at `u` itself for `t > 1` -/

theorem signs_u (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) (ht : 1 < t) :
    ⟪F.N 0, x 3 - x 5⟫ < 0 ∧ ⟪F.N 1, x 3 - x 5⟫ < 0 ∧ ⟪F.N 2, x 3 - x 5⟫ < 0 ∧ ⟪F.N 4, x 3 - x 5⟫ < 0 ∧
    ⟪F.N 3, x 3 - x 5⟫ = 0 ∧ ⟪F.N 6, x 3 - x 5⟫ = 0 ∧ 0 < ⟪F.N 7, x 3 - x 5⟫ ∧ 0 < ⟪F.N 8, x 3 - x 5⟫ := by
  have hCR := h38_dom C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have key : ∀ n : ℝ³, ⟪n, x 3 - x 5⟫ = s * ⟪n, x 4 - x 0⟫ + (t - 1) * ⟪n, x 5 - x 0⟫ := by
    intro n
    rw [hu]
    simp only [inner_add_right, real_inner_smul_right]
  have hc : 0 < t - 1 := by linarith
  have N0 : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have N1 : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have e6 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have e7 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  have e8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_, e6, e7, e8⟩
  · rw [key]; linarith only [mul_neg_of_pos_of_neg hs (A38b.mN0 F), mul_neg_of_pos_of_neg hc N0, hs, hc, N0]
  · rw [key]; linarith only [mul_neg_of_pos_of_neg hs (A38b.mN1 F), mul_neg_of_pos_of_neg hc N1, hs, hc, N1]
  · rw [key]; nlinarith only [mul_neg_of_pos_of_neg hs (f4_n2 F), f5_n2 F, hs, ht]
  · rw [key, A38b.mN4 F]; linarith only [mul_neg_of_pos_of_neg hc (f5_n4 F), hc]
  · rw [key, f4_n3 F, f5_n3 F]; ring

/-- `T.u = s M.T` at `t = 1`. -/
theorem inner_u_t1 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) (ht : t = 1) (v : ℝ³) :
    ⟪v, x 3 - x 5⟫ = s * ⟪v, x 4 - x 0⟫ := by
  have hCR := h38_dom C.hF
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hu : x 3 - x 5 = s • (x 4 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3, ht]; module
  rw [hu, real_inner_smul_right]

/-! ## step 1: `D.u >= 0`, `T.u >= 0` from the sweep rule 9 -/

theorem DT_nonneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t)
    (hB : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) (hy : 0 ≤ ⟪x 2 - x 5, x 3 - x 5⟫) :
    0 ≤ ⟪x 4 - x 6, x 3 - x 5⟫ ∧ 0 ≤ ⟪x 2 - x 6, x 3 - x 5⟫ := by
  have hL := h38_hnl C.hF
  have e8 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  obtain ⟨δ, hδ, hδ'⟩ := aff_pos_near ⟪F.N 8, x 3 - x 5⟫ ⟪F.N 8, x 5 - x 0⟫ e8
  have key : ∀ h : ℝ, 0 < h → h < δ →
      0 ≤ ⟪x 4 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ ∧ 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
    intro h hh hhδ
    refine rule9 F hL _ (sweepSigns_pge F C hh) ?_ ?_ (sweep_depth F C.hNP hB.le hh).2
    · rw [inner_aff]; nlinarith [mul_pos hB hh]
    · have := hδ' h hh hhδ; rw [inner_aff]; linarith
  constructor
  · refine aff_nonneg_of_small _ ⟪x 4 - x 6, x 5 - x 0⟫ δ hδ fun h hh hhδ => ?_
    have := (key h hh hhδ).1; rw [inner_aff] at this; linarith
  · refine aff_nonneg_of_small _ ⟪x 2 - x 6, x 5 - x 0⟫ δ hδ fun h hh hhδ => ?_
    have := (key h hh hhδ).2; rw [inner_aff] at this; linarith

/-! ## the strict cases at `p > d` -/

theorem close_pgt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : A42ge.PgCtx x F s t) (ht : 1 < t)
    (h5 : ⟪F.N 5, x 3 - x 5⟫ < 0) (hR : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (hDT : 0 < ⟪x 4 - x 6, x 3 - x 5⟫ ∨ 0 < ⟪x 2 - x 6, x 3 - x 5⟫) : Gen.LexAny F := by
  obtain ⟨s0, s1, s2, s4, s3, s6, s7, s8⟩ := signs_u F C ht
  obtain ⟨d, hd3, hd6⟩ := tilt_exists_dot _ _ (li36 F) (-1) (-1)
  have h23 : LL x (x 3 - x 5) d d 2 3 := by
    apply ll_of_lt; rw [← sub_pos, ← inner_sub_left]; exact hR
  refine close2643 F (x 3 - x 5) d d (lp_neg s0) (lp_neg s1) (lp_neg s2)
    (lp_tie (by rw [s3]; ring) (by rw [hd3]; norm_num)) (lp_neg s4) (lp_neg h5)
    (lp_tie (by rw [s6]; ring) (by rw [hd6]; norm_num)) (lp_pos s7) (lp_pos s8) h23 ?_
  rcases hDT with h | h
  · left; apply ll_of_lt; rw [← sub_pos, ← inner_sub_left]; exact h
  · right; apply ll_of_lt; rw [← sub_pos, ← inner_sub_left]; exact h

/-! ## assembly -/

theorem pgYu_of (hM : PgMT) (hTie : PgDTTie) (hEq : PgEq5) : A42ge.PgYu := by
  intro x F s t C hB
  by_contra hyu; push Not at hyu
  have hL := h38_hnl C.hF
  obtain ⟨hD, hT⟩ := DT_nonneg F C hB hyu
  have ht : 1 < t := by
    rcases C.ht1.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := inner_u_t1 F C h.symm (x 2 - x 6)
      have hMT := hM x F s t C
      have hs : 0 < s := (h38_dom C.hF).2.2.2.2.1
      rw [real_inner_comm] at hMT
      have := mul_neg_of_pos_of_neg hs hMT
      linarith
  rcases (C.hu5).lt_or_eq with h5 | h5
  · rcases hD.lt_or_eq with hD' | hD'
    · exact hL (close_pgt F C ht h5 (r2_pos F C) (Or.inl hD'))
    · rcases hT.lt_or_eq with hT' | hT'
      · exact hL (close_pgt F C ht h5 (r2_pos F C) (Or.inr hT'))
      · exact hL (hTie x F s t C ht hB hyu h5 hD'.symm hT'.symm)
  · exact hL (hEq x F s t C ht hB hyu h5 hD hT)

end Minimality.PgYuP
