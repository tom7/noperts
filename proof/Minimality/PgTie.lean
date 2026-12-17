module

public import Minimality.A42ge

@[expose] public section

set_option autoImplicit false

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



variable {x : Fin 7 → ℝ³}

/-! ## linear algebra -/
namespace Minimality.PgTieP

open Minimality.A42ge

variable {x : Fin 7 → ℝ³}

/-- facet-8 algebra at the tie: `n8(N) < 0` and `v . V > 0` (`V = (s/(s-1)) v`, Astra A41 3d). -/
theorem tie_n8 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t) {h : ℝ} (hh : 0 < h)
    (h8 : ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0) :
    ⟪F.N 8, x 5 - x 0⟫ < 0 ∧ 0 < ⟪x 3 - x 4, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
  have hCR := h38_dom C.hF
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := h38_ht C.hF
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hx := Minimality.H24.SAT.inj_of_fac F
  have ha : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have hc : F.f 8 (x 5) < 0 := F.neg 8 5 (by decide)
  have eN : ⟪F.N 8, x 5 - x 0⟫ = F.f 8 (x 5) - F.f 8 (x 0) := F.inner_sub 8 5 0
  have eu : ⟪F.N 8, x 3 - x 5⟫ = - F.f 8 (x 5) := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; ring
  have eM : ⟪F.N 8, x 4 - x 0⟫ = - F.f 8 (x 0) := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; ring
  have e3 : ⟪F.N 8, x 3 - x 0⟫ = - F.f 8 (x 0) := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; ring
  have hrel := congrArg (fun w => ⟪F.N 8, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at hrel
  rw [e3, eM, eN] at hrel
  have hV : ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = - F.f 8 (x 5) + (F.f 8 (x 5) - F.f 8 (x 0)) * h := by
    rw [inner_aff, eu, eN]
  rw [hV] at h8
  have hneg : F.f 8 (x 5) - F.f 8 (x 0) < 0 := by nlinarith
  refine ⟨by rw [eN]; exact hneg, ?_⟩
  have hs1 : 1 < s := by nlinarith
  have key : (s - 1) * (t - 1 + h) = s * t := by
    have h0 : F.f 8 (x 0) ≠ 0 := ha.ne
    apply mul_left_cancel₀ h0
    nlinarith
  have hu : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    calc x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have hv : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
      _ = _ := by rw [hx3]; module
  have e : (s - 1) • ((x 3 - x 5) + h • (x 5 - x 0)) = s • (x 3 - x 4) := by
    have : (s - 1) • ((x 3 - x 5) + h • (x 5 - x 0)) - s • (x 3 - x 4)
        = ((s - 1) * (t - 1 + h) - s * t) • (x 5 - x 0) := by rw [hu, hv]; module
    rw [key, sub_self, zero_smul] at this
    exact sub_eq_zero.1 this
  have hvv : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero.mpr (hx.ne (by decide)))
  have := congrArg (fun w => ⟪x 3 - x 4, w⟫) e
  simp only [real_inner_smul_right] at this
  have h1 : 0 < s - 1 := by linarith
  by_contra hn; push Not at hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le hn, mul_pos hs hvv]

theorem pgTie_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) :
    ∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
      ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫ := by
  intro h hh hy h8
  by_contra hT; push Not at hT
  have hL : ¬ Gen.LexAny F := h38_hnl C.hF
  obtain ⟨hn8N, hvV⟩ := tie_n8 F C hh h8
  obtain ⟨δ1, hδ1, H1⟩ := aff_pos_near (-⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫)
    (-⟪x 2 - x 6, x 5 - x 0⟫) (by linarith)
  obtain ⟨δ2, hδ2, H2⟩ := aff_pos_near ⟪x 3 - x 4, (x 3 - x 5) + h • (x 5 - x 0)⟫
    ⟪x 3 - x 4, x 5 - x 0⟫ hvV
  set δ := min δ1 δ2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1' : δ < δ1 := by have := min_le_left δ1 δ2; linarith [lt_min hδ1 hδ2]
  have hδ2' : δ < δ2 := by have := min_le_right δ1 δ2; linarith [lt_min hδ1 hδ2]
  have ip : ∀ a : ℝ³, ⟪a, (x 3 - x 5) + (h + δ) • (x 5 - x 0)⟫ =
      ⟪a, (x 3 - x 5) + h • (x 5 - x 0)⟫ + ⟪a, x 5 - x 0⟫ * δ := by
    intro a; simp only [inner_aff]; ring
  have hh' : 0 < h + δ := by linarith
  have hS := sweepSigns_pge F C hh'
  have hd05 := (sweep_depth F C.hNP hpos.le hh').2
  obtain ⟨d, hd3, hd8⟩ := tilt_exists_dot _ _ (li38 F) 1 (-1)
  set V' := (x 3 - x 5) + (h + δ) • (x 5 - x 0) with hV'
  obtain ⟨s0, s1, s2, s4, s5, s3, s6, s7⟩ := hS
  have hy' : 0 < ⟪x 2 - x 5, V'⟫ := by rw [ip, hy]; nlinarith
  have h8' : ⟪F.N 8, V'⟫ < 0 := by rw [ip, h8]; nlinarith
  have hT' : ⟪x 2 - x 6, V'⟫ < 0 := by
    have := H1 δ hδ0 hδ1'; rw [ip]; linarith
  have hv' : 0 < ⟪x 3 - x 4, V'⟫ := by
    have := H2 δ hδ0 hδ2'; rw [ip]; linarith
  rw [inner_sub_left] at hy' hT' hv'
  exact hL (sweepD F V' d d (lp_neg s0) (lp_neg s1) (lp_neg s2) (lp_neg s4) (lp_neg s5) (lp_neg h8')
    (lp_tie s3 (by rw [hd3]; norm_num)) (lp_pos s6) (lp_pos s7) (ll_of_lt hd05)
    (ll_of_lt (by linarith)) (ll_of_lt (by linarith)) (ll_of_lt (by linarith)))

/-- `PgTie` with the extra hypothesis `0 < y.N` (`B* > 0`), which `sweepFacts_pge` has in hand (`hpos`). -/
def PgTiePos : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PgCtx x F s t →
  0 < ⟪x 2 - x 5, x 5 - x 0⟫ →
  ∀ h : ℝ, 0 < h → ⟪x 2 - x 5, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 →
    ⟪F.N 8, (x 3 - x 5) + h • (x 5 - x 0)⟫ = 0 → 0 ≤ ⟪x 2 - x 6, (x 3 - x 5) + h • (x 5 - x 0)⟫

theorem pgTiePos : PgTiePos := fun _ F _ _ C hpos => pgTie_pos F C hpos

/-- `sweepFacts_pge` with the proved tie input instead of the `PgTie` hypothesis. -/
theorem sweepFacts_pge' (hY : PgYu) (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (C : PgCtx x F s t)
    (hpos : 0 < ⟪x 2 - x 5, x 5 - x 0⟫) : SweepFacts x F := by
  have hB : 0 ≤ ⟪x 2 - x 5, x 5 - x 0⟫ := hpos.le
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hN : x 5 - x 0 ≠ 0 := sub_ne_zero.mpr (hx.ne (by decide))
  exact ⟨fun h hh => sweepSigns_pge F C hh, fun h hh => (sweep_depth F C.hNP hB hh).1,
    fun h hh => (sweep_depth F C.hNP hB hh).2, hpos, hY x F s t C hpos,
    by rw [inner_nu C.hNP]; exact hB, hN, pgTie_pos F C hpos⟩

end Minimality.PgTieP
