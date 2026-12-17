module

public import Minimality.A36

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A36
open Filter Topology

namespace Minimality.A36b

variable {x : Fin 7 → ℝ³}

/-! ## 1. linear algebra -/

/-- two vectors orthogonal to two independent vectors in `ℝ³` are parallel (when the first is nonzero). -/
theorem perp_line (a b p q : ℝ³) (hli : LinearIndependent ℝ ![a, b]) (hp : p ≠ 0)
    (hpa : ⟪a, p⟫ = 0) (hpb : ⟪b, p⟫ = 0) (hqa : ⟪a, q⟫ = 0) (hqb : ⟪b, q⟫ = 0) :
    ∃ κ : ℝ, q = κ • p := by
  let K : Submodule ℝ ℝ³ := Submodule.span ℝ (Set.range ![a, b])
  have hK : Module.finrank ℝ K = 2 := by rw [finrank_span_eq_card hli]; simp
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have h3 : Module.finrank ℝ ℝ³ = 3 := by simp
  have hKo : Module.finrank ℝ Kᗮ = 1 := by omega
  have mem : ∀ v : ℝ³, ⟪a, v⟫ = 0 → ⟪b, v⟫ = 0 → v ∈ Kᗮ := by
    intro v h1 h2
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    simp [Fin.sum_univ_two, inner_add_left, real_inner_smul_left, h1, h2]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨p, mem p hpa hpb⟩ : Kᗮ) (by simpa using hp)).1 hKo
    ⟨q, mem q hqa hqb⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem li_pair_5226 (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![x 5 - x 2, x 2 - x 6] := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h7 : ⟪F.N 7, α • (x 5 - x 2) + β • (x 2 - x 6)⟫ = 0 := by rw [hαβ, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
    F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at h7
  have hneg := F.neg 7 5 (by decide)
  have hα : α = 0 := by
    have : α * F.f 7 (x 5) = 0 := by linear_combination h7
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hneg.ne
  subst hα
  refine ⟨rfl, ?_⟩
  simp only [zero_smul, zero_add] at hαβ
  rcases smul_eq_zero.1 hαβ with h | h
  · exact h
  · exact absurd (sub_eq_zero.1 h) (hinj.ne (by decide))

theorem li_N3N4 (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![F.N 3, F.N 4] := by
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h := congrArg (fun v => ⟪v, x 6 - x 0⟫) hαβ
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h
  rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide), F.zero 4 6 (by decide), F.zero 4 0 (by decide)] at h
  have hneg := F.neg 3 6 (by decide)
  have hα : α = 0 := by
    have : α * F.f 3 (x 6) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hneg.ne
  subst hα
  refine ⟨rfl, ?_⟩
  simp only [zero_smul, zero_add] at hαβ
  rcases smul_eq_zero.1 hαβ with h' | h'
  · exact h'
  · exact absurd h' (N_ne_zero F 4)

theorem li_yu (F : S0xFac 9 s0x_S24 x) : LinearIndependent ℝ ![x 2 - x 5, x 3 - x 5] := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h := congrArg (fun v => ⟪F.N 2, v⟫) hαβ
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
  rw [F.inner_sub, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at h
  have hneg := F.neg 2 3 (by decide)
  have hβ : β = 0 := by
    have : β * F.f 2 (x 3) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hneg.ne
  subst hβ
  refine ⟨?_, rfl⟩
  simp only [zero_smul, add_zero] at hαβ
  rcases smul_eq_zero.1 hαβ with h' | h'
  · exact h'
  · exact absurd (sub_eq_zero.1 h') (hinj.ne (by decide))

/-! ## 2. the rims for the opposite tilt -/

section rims
variable (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)

local notation "Z" => zt x b d1 d2

/-- rim `2 5 3 6`, `2` the minimum. -/
theorem rA' (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hd0 : LN F b d1 d2 0) (hd1 : LN F b d1 d2 1)
    (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd4 : LN F b d1 d2 4) (hd5 : LN F b d1 d2 5)
    (hd8 : LN F b d1 d2 8)
    (l0 : LexLt3 (Z 2) (Z 5)) (l1 : LexLt3 (Z 2) (Z 6)) (l2 : LexLt3 (Z 5) (Z 3) ∨ LexLt3 (Z 6) (Z 3)) :
    Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 rAc (by norm_num) rA_inj rAU rAD rA_cyc
    (by simp only [rAU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu6, hu7⟩)
    (by simp only [rAD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd8⟩)
    [[(0, 1)], [(0, 3)], [(1, 2), (3, 2)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) (by decide)

/-- rim `6 2 5 3 4`, `2` the minimum. -/
theorem rB' (hu6 : LP F b d1 d2 6) (hu7 : LP F b d1 d2 7) (hu8 : LP F b d1 d2 8) (hd0 : LN F b d1 d2 0)
    (hd1 : LN F b d1 d2 1) (hd2 : LN F b d1 d2 2) (hd3 : LN F b d1 d2 3) (hd4 : LN F b d1 d2 4)
    (hd5 : LN F b d1 d2 5)
    (l0 : LexLt3 (Z 2) (Z 5)) (l1 : LexLt3 (Z 5) (Z 3)) (l2 : LexLt3 (Z 2) (Z 6)) (l3 : LexLt3 (Z 6) (Z 4)) :
    Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 rBc (by norm_num) rB_inj rBU rBD rB_cyc
    (by simp only [rBU, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hu6, hu7, hu8⟩)
    (by simp only [rBD, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; exact ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩)
    [[(1, 2)], [(2, 3)], [(1, 0)], [(0, 4)]] (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) (by decide)

end rims

/-! ## 3. the opposite tilt -/

theorem tilt2_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) {h : ℝ} (hI : In1 x h)
    (hH : Yf x 5 0 * h + Yf x 5 1 + Yf x 5 2 = 1)
    (hF2 : Fv F 2 h < 0) (hF6 : 0 < Fv F 6 h) (hF3 : Fv F 3 h = 0) (hF4 : Fv F 4 h < 0)
    (hz4 : 1 < ⟪x 4 - x 1, Zv x h⟫)
    (T : ℝ³) (h1 : 0 < ⟪x 5 - x 2, T⟫) (h2 : ⟪x 2 - x 6, T⟫ < 0) (h3 : ⟪F.N 3, T⟫ < 0) : False := by
  have hnl := facts_hnl hF
  obtain ⟨v0, v2, v6⟩ := dz_vals F h
  have z3 := dz3_gt F hI
  have hz5 : ⟪x 5 - x 1, Zv x h⟫ = 1 := by rw [zdepth F h 5]; exact hH
  have e3 : ⟪F.N 3, Zv x h⟫ = 0 := hF3
  have bas := fun d2 : ℝ³ => basic_facets F hF hI T d2
  have hd2 : LN F (Zv x h) T (F.N 8) 2 := ln_neg F hF2
  have hd3 : LN F (Zv x h) T (F.N 8) 3 := ln_tie F e3 h3
  have hd4 : LN F (Zv x h) T (F.N 8) 4 := ln_neg F hF4
  have hu6 : LP F (Zv x h) T (F.N 8) 6 := lp_pos F hF6
  have l25 := lt_tie h (Zv x h) T (F.N 8) rfl 2 5 (by rw [v2, hz5]) h1
  have l26 := lt_tie h (Zv x h) T (F.N 8) rfl 2 6 (by rw [v2, v6]) (by
    have : ⟪x 6 - x 2, T⟫ = -⟪x 2 - x 6, T⟫ := by rw [← inner_neg_left]; congr 1; abel
    linarith)
  have l53 := lt_strict h (Zv x h) T (F.N 8) rfl 5 3 (by rw [hz5]; exact z3)
  have l63 := lt_strict h (Zv x h) T (F.N 8) rfl 6 3 (by rw [v6]; exact z3)
  have l64 := lt_strict h (Zv x h) T (F.N 8) rfl 6 4 (by rw [v6]; exact hz4)
  obtain ⟨hd0, hd1, hd5, hu7⟩ := bas (F.N 8)
  rcases lexT F 8 (Zv x h) T with u8 | n8
  · exact hnl (rB' F (Zv x h) T (F.N 8) hu6 hu7 u8 hd0 hd1 hd2 hd3 hd4 hd5 l25 l53 l26 l64)
  · exact hnl (rA' F (Zv x h) T (F.N 8) hu6 hu7 hd0 hd1 hd2 hd3 hd4 hd5 n8 l25 l26 (Or.inl l53))

/-! ## 4. strict signs `F4(H) < 0`, `z4(Z) > 1` -/

theorem f4_neg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (h5 : R5 x < 1) (hF3 : Fv F 3 (Hh x) = 0) (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) :
    Fv F 4 (Hh x) < 0 := by
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hI := In1_Hh F hF h5
  have hF2 := f2H_neg F hF hO
  have hle : Fv F 4 (Hh x) ≤ 0 := by
    have hS : IsOpen {h | In1 x h ∧ Fv F 2 h < 0} :=
      (In1_open x).inter (isOpen_lt (Fv_cont F 2) continuous_const)
    have e0 : ∀ᶠ h in 𝓝 (Hh x), (In1 x h ∧ Fv F 2 h < 0) := hS.mem_nhds ⟨hI, hF2⟩
    have ev : ∀ᶠ h in 𝓝[>] (Hh x), (In1 x h ∧ Fv F 2 h < 0) ∧ Hh x < h :=
      (eventually_nhdsWithin_of_eventually_nhds e0).and self_mem_nhdsWithin
    have hT : Tendsto (Fv F 4) (𝓝[>] (Hh x)) (𝓝 (Fv F 4 (Hh x))) :=
      ((Fv_cont F 4).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    filter_upwards [ev] with h hh
    exact (stmt6 F hF hh.1.1 hh.2 hh.1.2).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hZ3 : ⟪F.N 3, Zv x (Hh x)⟫ = 0 := hF3
  have hZ4 : ⟪F.N 4, Zv x (Hh x)⟫ = 0 := heq
  have hM3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have hM4 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hM0 : ⟪x 4 - x 0, x 4 - x 0⟫ ≠ 0 := (real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))).ne'
  have hMne : x 4 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  obtain ⟨κ, hκ⟩ := perp_line (F.N 3) (F.N 4) (x 4 - x 0) (Zv x (Hh x)) (li_N3N4 F) hMne hM3 hM4 hZ3 hZ4
  have n0Z : ⟪F.N 0, Zv x (Hh x)⟫ < 0 := F0_neg F hO1 hI
  have n0M : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; have := F.neg 0 4 (by decide); linarith
  have hκpos : 0 < κ := by
    rw [hκ, real_inner_smul_right] at n0Z
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) (neg_nonneg.2 n0M.le)]
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hZE : ⟪Zv x (Hh x), x 2 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 2 0, v2, v0]
  have hH1 := Hh_lt_one F hF
  rw [hκ, real_inner_smul_left] at hZE
  nlinarith [mul_nonneg hκpos.le (neg_nonneg.2 hME)]

theorem q_eq (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) :
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 := by
  have e := congrArg (fun y => ⟪F.N 1, y⟫) (facts_hx3 hF)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  have f3 := f_expand F 1 3
  have f4 := f_expand F 1 4
  have f5 := f_expand F 1 5
  rw [F.zero 1 0 (by decide)] at e
  rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at f3 f4 f5
  have hneg := F.neg 1 2 (by decide)
  have : (Yf x 3 1 - (s * Yf x 4 1 + t * Yf x 5 1)) * F.f 1 (x 2) = 0 := by
    linear_combination (-1 : ℝ) * f3 + s * f4 + t * f5 + e
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hneg.ne

theorem e_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (ht : 1 ≤ t) (hq : Yf x 3 1 < 1) :
    Yf x 5 1 < 1 := by
  have hs := facts_hs hF
  obtain ⟨-, he, -⟩ := yf_pos' F 5 (by decide)
  obtain ⟨-, hb, -⟩ := yf_pos' F 4 (by decide)
  have := q_eq F hF
  nlinarith [mul_pos hs hb, mul_nonneg (sub_nonneg.2 ht) he.le]

/-- `n8(x2 - x5) >= 0` from `n8(E) >= 0`. -/
theorem n8y_nonneg (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : 0 ≤ ⟪F.N 8, x 2 - x 5⟫ := by
  have hCR := facts_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hfpos := yf52_pos' F
  have hF' := hF
  unfold B17Facts at hF'
  obtain ⟨-, hbox, -, -, -, -, -, -, hup, -, hws, -, -⟩ := hF'
  have hWne : Wn x ≠ 0 := by
    intro h; have := hws.1; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hEne : x 2 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hN2ne := N_ne_zero F 2
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hEN2 : ⟪x 2 - x 0, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have hWN2 : ⟪Wn x, F.N 2⟫ = 0 := by
    rw [real_inner_comm, inner_Wn F 2, n2_V025_zero F, mul_zero]
  have hEE : 0 < ⟪x 2 - x 0, x 2 - x 0⟫ := real_inner_self_pos.2 hEne
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hnn : 0 < ⟪F.N 2, F.N 2⟫ := real_inner_self_pos.2 hN2ne
  have key := orth3_inner (x 2 - x 0) (Wn x) (F.N 2) (F.N 8) (x 2 - x 5) hEne hWne hN2ne hEW hEN2 hWN2
  have e1 : x 2 - x 5 = (x 2 - x 0) - (x 5 - x 0) := by abel
  have hyN2 : ⟪x 2 - x 5, F.N 2⟫ = 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have hlt := b2_lt_EE F hO
  have hcm := real_inner_comm (x 2 - x 0) (x 5 - x 0)
  have hyE : 0 < ⟪x 2 - x 5, x 2 - x 0⟫ := by
    rw [e1, inner_sub_left]; linarith
  have hNW : ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := NW_eq F hO1
  have hyW : ⟪x 2 - x 5, Wn x⟫ = -(Yf x 5 2 * ⟪Wn x, Wn x⟫) := by
    rw [e1, inner_sub_left, hEW, hNW]; ring
  have t1 : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ * ⟪x 2 - x 5, x 2 - x 0⟫ / ⟪x 2 - x 0, x 2 - x 0⟫ :=
    div_nonneg (mul_nonneg hJ hyE.le) hEE.le
  have t2 : 0 ≤ ⟪F.N 8, Wn x⟫ * ⟪x 2 - x 5, Wn x⟫ / ⟪Wn x, Wn x⟫ := by
    apply div_nonneg _ hWW.le
    rw [hyW]
    nlinarith [hws.2, mul_pos hfpos hWW]
  rw [hyN2] at key
  simp only [mul_zero, zero_div, add_zero] at key
  rw [key]
  linarith

theorem z4_gt (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (ht : 1 ≤ t) (hq : Yf x 3 1 < 1) (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) :
    1 < ⟪x 4 - x 1, Zv x (Hh x)⟫ := by
  obtain ⟨hd, he0, hf⟩ := yf_pos' F 5 (by decide)
  obtain ⟨ha, hb, hc⟩ := yf_pos' F 4 (by decide)
  have he1 := e_lt_one F hF ht hq
  have hHe := Hh_eq hd
  have hy := n8y_nonneg F hF hO hJ
  rw [zdepth F (Hh x) 4]
  have hid : Yf x 5 0 • (x 4 - x 6) = -Yf x 4 0 • (x 2 - x 5) +
      (Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1)) • (x 2 - x 6) +
      (Yf x 5 0 * (Yf x 4 0 * Hh x + Yf x 4 1 + Yf x 4 2 - 1)) • (x 6 - x 1) := by
    have e1 : x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
    have e2 : x 2 - x 5 = (x 2 - x 1) - (x 5 - x 1) := by abel
    have e3 : x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) := by abel
    rw [e1, e2, e3, hxY F 4, hxY F 5]
    match_scalars <;>
    first
    | ring1
    | linear_combination (Yf x 4 0) * hHe
    | linear_combination (-(Yf x 4 0)) * hHe
  have hn := congrArg (fun v => ⟪F.N 8, v⟫) hid
  simp only [inner_smul_right, inner_add_right, neg_smul, inner_neg_right] at hn
  have h46 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hT := tie8 F
  have hC : 0 < ⟪F.N 8, x 6 - x 1⟫ := by
    rw [F.inner_sub, F.zero 8 6 (by decide)]; have := F.neg 8 1 (by decide); linarith
  rw [h46] at hn
  by_contra hcon
  push Not at hcon
  have hz : Yf x 4 0 * Hh x + Yf x 4 1 + Yf x 4 2 - 1 ≤ 0 := by linarith
  have hcoef : 0 < Yf x 4 1 * Yf x 5 0 + Yf x 4 0 * (1 - Yf x 5 1) := by
    have := mul_pos hb hd; have := mul_pos ha (sub_pos.2 he1); linarith
  nlinarith [mul_nonneg ha.le hy, mul_pos hcoef (neg_pos.2 hT),
    mul_nonneg (mul_nonneg hd.le (neg_nonneg.2 hz)) hC.le]

/-! ## 5. `Orth235` -/

/-- the orthogonal configuration of the facet-3 exception: `b2 = b3 = b5`, `x2 - x5 ⊥ M`, `N ∥ N6`,
`N3 ∥ x2 - x5` (positive multiples of the physical normals). -/
def Orth235 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ ∧ ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ ∧
  ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ (∃ c : ℝ, 0 < c ∧ x 5 - x 0 = c • F.N 6) ∧
  (∃ u : ℝ, 0 < u ∧ F.N 3 = u • (x 5 - x 2))

theorem orth235_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x) {u : ℝ}
    (hu : 0 < u) (hQ : F.N 3 = u • (x 5 - x 2)) : Orth235 x F := by
  have hCR := facts_dom hF
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have z35 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have z34 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  rw [hQ, real_inner_smul_left] at z35 z34
  have y5 : ⟪x 5 - x 2, x 5 - x 0⟫ = 0 := by
    rcases mul_eq_zero.1 z35 with h | h
    · exact absurd h hu.ne'
    · exact h
  have y4 : ⟪x 5 - x 2, x 4 - x 0⟫ = 0 := by
    rcases mul_eq_zero.1 z34 with h | h
    · exact absurd h hu.ne'
    · exact h
  have e25 : x 5 - x 2 = (x 5 - x 0) - (x 2 - x 0) := by abel
  have hb2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [e25, inner_sub_left] at y5; linarith
  obtain ⟨h3r, -⟩ := A33Rows.rows hCR (facts_hr hF)
  have hO2 := hO.2
  have e35 : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  rw [e35, inner_sub_left] at hO2
  have hb3 : ⟪x 3 - x 0, x 5 - x 0⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ := by linarith
  refine ⟨hb2, hb3, ?_, ?_, ⟨u, hu, hQ⟩⟩
  · have e : x 2 - x 5 = -(x 5 - x 2) := by abel
    rw [e, inner_neg_left, y4]; ring
  · have hy6 : ⟪x 2 - x 5, F.N 6⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]; ring
    have hu6 : ⟪x 3 - x 5, F.N 6⟫ = 0 := by
      rw [real_inner_comm, F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
    have hyN : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by
      have : ⟪x 2 - x 5, x 5 - x 0⟫ = -⟪x 5 - x 2, x 5 - x 0⟫ := by
        rw [← inner_neg_left]; congr 1; abel
      rw [this, y5]; ring
    have huN : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by rw [e35, inner_sub_left]; linarith
    obtain ⟨κ, hκ⟩ := perp_line (x 2 - x 5) (x 3 - x 5) (F.N 6) (x 5 - x 0) (li_yu F) (N_ne_zero F 6)
      hy6 hu6 hyN huN
    refine ⟨κ, ?_, hκ⟩
    have hpos : 0 < ⟪F.N 6, x 5 - x 0⟫ := by
      rw [F.inner_sub, F.zero 6 5 (by decide)]; have := F.neg 6 0 (by decide); linarith
    have hn6 : 0 < ⟪F.N 6, F.N 6⟫ := real_inner_self_pos.2 (N_ne_zero F 6)
    rw [hκ, real_inner_smul_right] at hpos
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.2 hc) hn6.le]

/-- **the facet-3 exception with `q < 1`** (needs `n8(E) ≥ 0`, i.e. `J ≥ I`). -/
theorem fac3_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (h5 : R5 x < 1) (hq : Yf x 3 1 < 1) (ht : 1 ≤ t) (hF3 : Fv F 3 (Hh x) = 0)
    (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) : Orth235 x F := by
  have hI := In1_Hh F hF h5
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have hF2 := f2H_neg F hF hO
  have hF6 : 0 < Fv F 6 (Hh x) := by
    by_contra hc; push Not at hc
    exact hq.ne (subB_holds' F hF h5 hc).1
  have hF4 := f4_neg F hF hO h5 hF3 hME
  have hz4 := z4_gt F hF hO ht hq hJ
  obtain ⟨u, v, hu, hv, hQ⟩ := subC_Q F hF hI hH hF2 hF6 hF3
  have hv0 : v = 0 := by
    by_contra hne
    have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
    set ε : ℝ := v / (2 * (1 + u)) with hε
    have hεp : 0 < ε := by positivity
    have huε : u * ε < v := by
      rw [hε, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    obtain ⟨T, hT1, hT2⟩ := tilt_exists_dot _ _ (li_pair_5226 F) ε (-1)
    refine tilt2_false F hF hI hH hF2 hF6 hF3 hF4 hz4 T (by rw [hT1]; exact hεp) (by rw [hT2]; norm_num) ?_
    rw [hQ, inner_add_left, real_inner_smul_left, real_inner_smul_left, hT1, hT2]
    nlinarith
  subst hv0
  simp only [zero_smul, add_zero] at hQ
  have hupos : 0 < u := by
    rcases hu.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, zero_smul] at hQ; exact N_ne_zero F 3 hQ
  exact orth235_of F hF hO hupos hQ

theorem fac3_reduce (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (hD : RedD x F t) (hq : Yf x 3 1 < 1) (h5 : R5 x < 1) (hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫) :
    Orth235 x F ∨ Gen.LexAny F :=
  Or.inl (fac3_orth F hF hO h5 hq hD.1 hD.2.1 hD.2.2 hJ)

theorem me_expand (A B C : ℝ³) (α β γ : ℝ) :
    ⟪α • A + β • B + γ • C, B - A⟫ =
      α * (⟪A, B⟫ - ⟪A, A⟫) + β * (⟪B, B⟫ - ⟪A, B⟫) + γ * (⟪B, C⟫ - ⟪A, C⟫) := by
  simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_comm A B,
    real_inner_comm B C, real_inner_comm A C]
  ring

/-- `a < 1` and `M . E <= 0` force `n8(E) >= 0` (`J >= I`): `Surv48`'s second alternative gives `j >= k`. -/
theorem jge_of_a_lt_one (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t)
    (ha : Yf x 4 0 < 1) (hME : ⟪x 4 - x 0, x 2 - x 0⟫ ≤ 0) : 0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  by_contra hJ
  push Not at hJ
  have hs : Wire60.Surv48 x F := by
    unfold B17Facts at hF
    obtain ⟨-, -, -, -, -, h, -, -, -, -, -, -, -⟩ := hF
    exact h
  have hO1 : OB1 x := (facts_dom hF).1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  rcases hs with h | ⟨h1, -⟩
  · exact absurd h (not_le.2 hJ)
  obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
  have hjk : 0 ≤ gJ x - gK x := by
    have e : ⟪x 6 - x 1, x 2 - x 0⟫ = gJ x - gK x := by
      have e1 : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
      rw [e1, inner_sub_right]
      have c1 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
      have c2 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
      simp only [gJ, gK]; linarith
    rw [← e, inner_sub_left]; linarith
  have hM : x 4 - x 0 = (Yf x 4 0 - 1) • (x 0 - x 1) + Yf x 4 1 • (x 2 - x 1) + Yf x 4 2 • (x 6 - x 1) := by
    have := hxY F 4
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, this]; module
  have hE : x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) := by abel
  have hME' : ⟪x 4 - x 0, x 2 - x 0⟫ = -(Yf x 4 0 - 1) * (gG x + gI x) + Yf x 4 1 * (gX x + gI x) +
      Yf x 4 2 * (gJ x - gK x) := by
    rw [hM, hE, me_expand]
    simp only [gG, gI, gJ, gX, gK]
    ring
  have hg : 0 < gG x := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hi := gI_nn hO1
  have hX := gX_pos F
  rw [hME'] at hME
  nlinarith [mul_pos (sub_pos.2 ha) (show 0 < gG x + gI x by linarith),
    mul_pos hb (show 0 < gX x + gI x by linarith), mul_nonneg hc.le hjk]

theorem fac3_reduce_a (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (hD : RedD x F t) (hq : Yf x 3 1 < 1) (h5 : R5 x < 1) (ha : Yf x 4 0 < 1) :
    Orth235 x F ∨ Gen.LexAny F :=
  fac3_reduce F hF hO hD hq h5 (jge_of_a_lt_one F hF ha hD.2.2)

/-! ## 6. `Open38Res3` -/

/-- the residual case `n8(E) < 0` (`J < I`) of `Surv48`: `j ≥ k` and `b3 ≤ b5` type row. -/
def JLow (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪F.N 8, x 2 - x 0⟫ < 0 ∧ ⟪x 1, x 2 - x 0⟫ ≤ ⟪x 6, x 2 - x 0⟫ ∧ ⟪x 3, x 2 - x 0⟫ ≤ ⟪x 5, x 2 - x 0⟫

/-- `RedD` sharpened: `R5 < 1`, and either `q = 1`, or the orthogonal configuration, or `J < I`. -/
def RedD3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  RedD x F t ∧ R5 x < 1 ∧ (Yf x 3 1 = 1 ∨ Orth235 x F ∨ JLow x F)

theorem redD_split (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : B17Facts x F s t) (hO : Open38 x)
    (hD : RedD x F t) : RedA x ∨ RedD3 x F t := by
  by_cases h5 : R5 x < 1
  · right
    refine ⟨hD, h5, ?_⟩
    rcases (facts_hq hF).lt_or_eq with hq | hq
    · by_cases hJ : 0 ≤ ⟪F.N 8, x 2 - x 0⟫
      · exact Or.inr (Or.inl (fac3_orth F hF hO h5 hq hD.1 hD.2.1 hD.2.2 hJ))
      · have hs : Wire60.Surv48 x F := by
          unfold B17Facts at hF
          obtain ⟨-, -, -, -, -, h, -, -, -, -, -, -, -⟩ := hF
          exact h
        rcases hs with h | h
        · exact absurd h hJ
        · exact Or.inr (Or.inr ⟨not_le.1 hJ, h⟩)
    · exact Or.inl hq
  · exact Or.inl (not_lt.1 h5)

def Open38Res3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  B17Facts x F s t ∧ Open38 x ∧
  ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧ ⟪x 6 - x 0, x 5 - x 0⟫ ≤ ⟪x 2 - x 0, x 5 - x 0⟫ ∧
  (((1 < t ∨ (t = 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∧ ⟪x 4 - x 0, x 2 - x 0⟫ = 0)) ∧
      (RedA x ∨ RedC2 x F ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 5 < oblX2 x 3 ∧
        0 < ⟪x 2 - x 1, x 3 - x 5⟫) ∧ (RedA x ∨ RedD3 x F t)) ∨
   ((t ≤ 1 ∧ 0 < ⟪x 2 - x 5, x 3 - x 5⟫ ∧ oblX0 x 3 < oblX0 x 5 ∧ oblX2 x 3 = 1 ∧ oblX2 x 5 = 1 ∧
      (0 < ⟪x 2 - x 1, x 3 - x 5⟫ ∨ (⟪x 0 - x 1, x 2 - x 1⟫ = 0 ∧ ⟪x 2 - x 1, x 6 - x 1⟫ = 0))) ∧
    (RedA x ∨ RedD3 x F t)))

theorem open38Res3_of (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res2 x F s t) :
    Open38Res3 x F s t := by
  obtain ⟨hF, hO, h3, h6, hc⟩ := h
  refine ⟨hF, hO, h3, h6, ?_⟩
  have key : RedD x F t → RedA x ∨ RedD3 x F t := redD_split F hF hO
  rcases hc with ⟨hA, hr⟩ | ⟨hA, hr⟩ | ⟨hA, hr⟩
  · refine Or.inl ⟨hA, ?_⟩
    rcases hr with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · rcases key r with r' | r'
      · exact Or.inl r'
      · exact Or.inr (Or.inr r')
  · refine Or.inr (Or.inl ⟨hA, ?_⟩)
    rcases hr with r | r
    · exact Or.inl r
    · exact key r
  · refine Or.inr (Or.inr ⟨hA, ?_⟩)
    rcases hr with r | r
    · exact Or.inl r
    · exact key r

theorem resOpen38_of_res3 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Open38Res3 x F s t → False) :
    ResOpen38 x F s t :=
  resOpen38_of_res2 F (fun h' => h (open38Res3_of F h'))

end Minimality.A36b
