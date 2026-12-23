module

public import Minimality.A42lt
import Mathlib.GroupTheory.CosetCover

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
open Minimality.ResS37 Minimality.O38Pencil Minimality.A33Sec3 Minimality.O38SubC Minimality.A33CDE
open Minimality.A33Rows Minimality.A34 Minimality.A35 Minimality.A36 Minimality.A37 Minimality.Crown38
open Minimality.NSCrown Minimality.NSCrown2 Minimality.H38 Minimality.A36b Minimality.H38b
open Minimality.A41j Minimality.A38b
open Filter Topology

namespace Minimality.Lem256

variable {x : Fin 7 → ℝ³}

/-! ## generic direction -/

private theorem generic3 (a b c : ℝ³) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ V : ℝ³, ⟪a, V⟫ ≠ 0 ∧ ⟪b, V⟫ ≠ 0 ∧ ⟪c, V⟫ ≠ 0 := by
  classical
  let K : ℝ³ → Subspace ℝ ℝ³ := fun v => LinearMap.ker ((innerSL ℝ v : ℝ³ →L[ℝ] ℝ) : ℝ³ →ₗ[ℝ] ℝ)
  have hK : ∀ v : ℝ³, v ≠ 0 → K v ≠ ⊤ := by
    intro v hv h
    have : v ∈ K v := by rw [h]; trivial
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at this
    exact hv (inner_self_eq_zero.1 this)
  have hs : (⊤ : Subspace ℝ ℝ³) ∉ ({K a, K b, K c} : Finset (Subspace ℝ ℝ³)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(hK a ha).symm, (hK b hb).symm, (hK c hc).symm⟩
  have h := Subspace.biUnion_ne_univ_of_top_notMem hs
  obtain ⟨V, hV⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, exists_prop, not_exists, not_and,
    forall_eq_or_imp, forall_eq, SetLike.mem_coe] at hV
  obtain ⟨h1, h2, h3⟩ := hV
  refine ⟨V, ?_, ?_, ?_⟩
  · intro h; apply h1; simp [K, h]
  · intro h; apply h2; simp [K, h]
  · intro h; apply h3; simp [K, h]

/-! ## lex facts -/

section lex
variable (F : S0xFac 9 s0x_S24 x)

theorem lexG (b d1 d2 : ℝ³) (t : Fin 9) (h : ⟪F.N t, d2⟫ ≠ 0) :
    LP F b d1 d2 t ∨ LN F b d1 d2 t := by
  unfold LP LN LexPos3
  rcases lt_trichotomy ⟪F.N t, b⟫ 0 with h1 | h1 | h1
  · right; left; linarith
  · rcases lt_trichotomy ⟪F.N t, d1⟫ 0 with h2 | h2 | h2
    · right; right; exact ⟨by rw [h1]; simp, Or.inl (by linarith)⟩
    · rcases lt_or_gt_of_ne h with h3 | h3
      · right; right; exact ⟨by rw [h1]; simp, Or.inr ⟨by rw [h2]; simp, by linarith⟩⟩
      · left; right; exact ⟨h1, Or.inr ⟨h2, h3⟩⟩
    · left; right; exact ⟨h1, Or.inl h2⟩
  · left; left; exact h1

end lex

private theorem eps3 {a b c : ℝ} (h : LexPos3 a b c) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e → 0 < a + ε * b + ε ^ 2 * c := by
  rcases h with h | ⟨h0, h | ⟨h1, h2⟩⟩
  · refine ⟨min 1 (a / (|b| + |c| + 1)), lt_min one_pos (by positivity), fun ε hε hle => ?_⟩
    have e1 : ε ≤ 1 := hle.trans (min_le_left _ _)
    have e2 : ε ≤ a / (|b| + |c| + 1) := hle.trans (min_le_right _ _)
    have e3 : ε * (|b| + |c| + 1) ≤ a := by
      rw [le_div_iff₀ (by positivity)] at e2; exact e2
    have hb := neg_abs_le b
    have hc := neg_abs_le c
    have h2 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_nonneg hε.le (abs_nonneg b), mul_nonneg hε.le (abs_nonneg c),
      mul_nonneg hε.le (sub_nonneg.2 hc), mul_nonneg hε.le (sub_nonneg.2 hb),
      mul_nonneg (sub_nonneg.2 h2) (abs_nonneg c), sq_nonneg ε, mul_nonneg (sq_nonneg ε) (sub_nonneg.2 hc)]
  · refine ⟨min 1 (b / (|c| + 1)), lt_min one_pos (div_pos h (by positivity)), fun ε hε hle => ?_⟩
    have e1 : ε ≤ 1 := hle.trans (min_le_left _ _)
    have e2 : ε ≤ b / (|c| + 1) := hle.trans (min_le_right _ _)
    have e3 : ε * (|c| + 1) ≤ b := by
      rw [le_div_iff₀ (by positivity)] at e2; exact e2
    have hc := neg_abs_le c
    rw [h0]
    have : 0 < b + ε * c := by nlinarith [mul_nonneg hε.le (sub_nonneg.2 hc)]
    nlinarith [mul_pos hε this]
  · refine ⟨1, one_pos, fun ε hε _ => ?_⟩
    rw [h0, h1]; nlinarith [mul_pos (pow_pos hε 2) h2]

section lexreal
variable (F : S0xFac 9 s0x_S24 x)

private theorem lp_real {b d1 d2 : ℝ³} {t : Fin 9} (h : LP F b d1 d2 t) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e → 0 < ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ := by
  obtain ⟨e, he, k⟩ := eps3 h
  refine ⟨e, he, fun ε hε hle => ?_⟩
  have := k ε hε hle
  simp only [inner_add_right, real_inner_smul_right]
  linarith

private theorem ln_real {b d1 d2 : ℝ³} {t : Fin 9} (h : LN F b d1 d2 t) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 < ε → ε ≤ e → ⟪F.N t, b + ε • d1 + ε ^ 2 • d2⟫ < 0 := by
  obtain ⟨e, he, k⟩ := eps3 h
  refine ⟨e, he, fun ε hε hle => ?_⟩
  have := k ε hε hle
  simp only [inner_add_right, real_inner_smul_right]
  linarith

theorem facetCell_lex (b d1 d2 : ℝ³) (h7 : LP F b d1 d2 7) (h5 : LN F b d1 d2 5) (h6 : LN F b d1 d2 6)
    (h8 : LN F b d1 d2 8) : T24.Z0.FacetCellF F := by
  obtain ⟨e1, he1, k1⟩ := lp_real F h7
  obtain ⟨e2, he2, k2⟩ := ln_real F h5
  obtain ⟨e3, he3, k3⟩ := ln_real F h6
  obtain ⟨e4, he4, k4⟩ := ln_real F h8
  set ε := min e1 (min e2 (min e3 e4)) with hε
  have hε0 : 0 < ε := lt_min he1 (lt_min he2 (lt_min he3 he4))
  have a1 := k1 ε hε0 (min_le_left _ _)
  have a2 := k2 ε hε0 ((min_le_right _ _).trans (min_le_left _ _))
  have a3 := k3 ε hε0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have a4 := k4 ε hε0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨7, b + ε • d1 + ε ^ 2 • d2, a1, ?_⟩
  intro s hs
  have hs' : s ∈ ({6, 8, 5} : Finset (Fin 9)) := hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
  rcases hs' with rfl | rfl | rfl
  · exact a3
  · exact a4
  · exact a2

end lexreal

/-! ## the tilt -/

theorem tilt_or_orth (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (h3 : Fv F 3 (Hh x) ≤ 0) :
    (∃ T : ℝ³, 0 < ⟪x 5 - x 2, T⟫ ∧ ∀ d2 : ℝ³, LN F (Zv x (Hh x)) T d2 3) ∨ Orth235 x F := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hy : x 5 - x 2 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hyy : 0 < ⟪x 5 - x 2, x 5 - x 2⟫ := real_inner_self_pos.2 hy
  rcases h3.lt_or_eq with h | h
  · exact Or.inl ⟨x 5 - x 2, hyy, fun d2 => ln_neg F h⟩
  · by_cases hli : LinearIndependent ℝ ![x 5 - x 2, F.N 3]
    · obtain ⟨T, hT1, hT2⟩ := tilt_exists_dot _ _ hli 1 (-1)
      exact Or.inl ⟨T, by rw [hT1]; norm_num, fun d2 => ln_tie F h (by rw [hT2]; norm_num)⟩
    · rw [LinearIndependent.pair_iff] at hli
      push Not at hli
      obtain ⟨α, β, hab, hne⟩ := hli
      have hβ : β ≠ 0 := by
        intro hb0
        rw [hb0, zero_smul, add_zero] at hab
        have : α = 0 := by
          rcases smul_eq_zero.1 hab with h' | h'
          · exact h'
          · exact absurd h' hy
        exact hne this hb0
      have hQ : F.N 3 = (-(α / β)) • (x 5 - x 2) := by
        have : β • F.N 3 = -(α • (x 5 - x 2)) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact hab
        have h2 : F.N 3 = β⁻¹ • (β • F.N 3) := by rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
        rw [h2, this, smul_neg, smul_smul, ← neg_smul]
        congr 1; field_simp
      rcases lt_trichotomy (-(α / β)) 0 with hk | hk | hk
      · refine Or.inl ⟨x 5 - x 2, hyy, fun d2 => ln_tie F h ?_⟩
        rw [hQ, real_inner_smul_left]; nlinarith
      · exfalso; rw [hk, zero_smul] at hQ; exact N_ne_zero F 3 hQ
      · exact Or.inr (orth235_of_w F hF hO hk hQ)

/-! ## rims -/

section rims
variable (F : S0xFac 9 s0x_S24 x) (b d1 d2 : ℝ³)

local notation "Z" => zt x b d1 d2

def lr1c : ZMod 5 → Fin 7 := ![1, 2, 5, 3, 6]
def lr1U : Finset (Fin 9) := {5, 6, 7}
def lr1D : Finset (Fin 9) := {0, 1, 2, 3, 4, 8}
private theorem lr1_cyc : S0xCycUD s0x_S24 lr1c lr1U lr1D := by decide
private theorem lr1_inj : Function.Injective lr1c := by decide
private theorem lr1 (hU : ∀ t ∈ lr1U, LP F b d1 d2 t) (hD : ∀ t ∈ lr1D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 1) (Z 2)) (l1 : LexLt3 (Z 2) (Z 5)) (l2 : LexLt3 (Z 5) (Z 3))
    (l3 : LexLt3 (Z 1) (Z 6)) (l4 : LexLt3 (Z 6) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 lr1c (by norm_num) lr1_inj lr1U lr1D lr1_cyc hU hD
    [[(0, 1)], [(1, 2)], [(2, 3)], [(0, 4)], [(4, 3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3, l4⟩) (by decide)

def lr2c : ZMod 6 → Fin 7 := ![1, 2, 5, 3, 4, 6]
def lr2U : Finset (Fin 9) := {5, 6, 7, 8}
def lr2D : Finset (Fin 9) := {0, 1, 2, 3, 4}
private theorem lr2_cyc : S0xCycUD s0x_S24 lr2c lr2U lr2D := by decide
private theorem lr2_inj : Function.Injective lr2c := by decide
private theorem lr2 (hU : ∀ t ∈ lr2U, LP F b d1 d2 t) (hD : ∀ t ∈ lr2D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 1) (Z 2)) (l1 : LexLt3 (Z 2) (Z 5)) (l2 : LexLt3 (Z 5) (Z 3))
    (l3 : LexLt3 (Z 1) (Z 6)) (l4 : LexLt3 (Z 6) (Z 4)) : Gen.LexAny F :=
  lexAny_core (k := 6) F b d1 d2 lr2c (by norm_num) lr2_inj lr2U lr2D lr2_cyc hU hD
    [[(0, 1)], [(1, 2)], [(2, 3)], [(0, 5)], [(5, 4)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3, l4⟩) (by decide)

def lr3c : ZMod 4 → Fin 7 := ![1, 2, 3, 6]
def lr3U : Finset (Fin 9) := {5, 7}
def lr3D : Finset (Fin 9) := {0, 1, 2, 3, 4, 6, 8}
private theorem lr3_cyc : S0xCycUD s0x_S24 lr3c lr3U lr3D := by decide
private theorem lr3_inj : Function.Injective lr3c := by decide
private theorem lr3 (hU : ∀ t ∈ lr3U, LP F b d1 d2 t) (hD : ∀ t ∈ lr3D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 1) (Z 2)) (l1 : LexLt3 (Z 2) (Z 3)) (l2 : LexLt3 (Z 1) (Z 6)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 lr3c (by norm_num) lr3_inj lr3U lr3D lr3_cyc hU hD
    [[(0, 1)], [(1, 2)], [(0, 3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) (by decide)

def lr4c : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def lr4U : Finset (Fin 9) := {5, 7, 8}
def lr4D : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}
private theorem lr4_cyc : S0xCycUD s0x_S24 lr4c lr4U lr4D := by decide
private theorem lr4_inj : Function.Injective lr4c := by decide
private theorem lr4 (hU : ∀ t ∈ lr4U, LP F b d1 d2 t) (hD : ∀ t ∈ lr4D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 1) (Z 2)) (l1 : LexLt3 (Z 2) (Z 3)) (l2 : LexLt3 (Z 1) (Z 6))
    (l3 : LexLt3 (Z 6) (Z 4)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 lr4c (by norm_num) lr4_inj lr4U lr4D lr4_cyc hU hD
    [[(0, 1)], [(1, 2)], [(0, 4)], [(4, 3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2, l3⟩) (by decide)

def lr5c : ZMod 4 → Fin 7 := ![2, 3, 4, 6]
def lr5U : Finset (Fin 9) := {7, 8}
def lr5D : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
private theorem lr5_cyc : S0xCycUD s0x_S24 lr5c lr5U lr5D := by decide
private theorem lr5_inj : Function.Injective lr5c := by decide
private theorem lr5 (hU : ∀ t ∈ lr5U, LP F b d1 d2 t) (hD : ∀ t ∈ lr5D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 2) (Z 3)) (l1 : LexLt3 (Z 6) (Z 4)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 lr5c (by norm_num) lr5_inj lr5U lr5D lr5_cyc hU hD
    [[(0, 1)], [(3, 2)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1⟩) (by decide)

def lr6c : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def lr6U : Finset (Fin 9) := {6, 7}
def lr6D : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}
private theorem lr6_cyc : S0xCycUD s0x_S24 lr6c lr6U lr6D := by decide
private theorem lr6_inj : Function.Injective lr6c := by decide
private theorem lr6 (hU : ∀ t ∈ lr6U, LP F b d1 d2 t) (hD : ∀ t ∈ lr6D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 2) (Z 5)) (l1 : LexLt3 (Z 5) (Z 3)) (l2 : LexLt3 (Z 6) (Z 3)) : Gen.LexAny F :=
  lexAny_core (k := 4) F b d1 d2 lr6c (by norm_num) lr6_inj lr6U lr6D lr6_cyc hU hD
    [[(0, 1)], [(1, 2)], [(3, 2)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) (by decide)

def lr7c : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def lr7U : Finset (Fin 9) := {6, 7, 8}
def lr7D : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
private theorem lr7_cyc : S0xCycUD s0x_S24 lr7c lr7U lr7D := by decide
private theorem lr7_inj : Function.Injective lr7c := by decide
private theorem lr7 (hU : ∀ t ∈ lr7U, LP F b d1 d2 t) (hD : ∀ t ∈ lr7D, LN F b d1 d2 t)
    (l0 : LexLt3 (Z 2) (Z 5)) (l1 : LexLt3 (Z 5) (Z 3)) (l2 : LexLt3 (Z 6) (Z 4)) : Gen.LexAny F :=
  lexAny_core (k := 5) F b d1 d2 lr7c (by norm_num) lr7_inj lr7U lr7D lr7_cyc hU hD
    [[(0, 1)], [(1, 2)], [(4, 3)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨l0, l1, l2⟩) (by decide)

end rims


/-! ## the view `Z(H)` -/

section zdec
variable (F : S0xFac 9 s0x_S24 x)

theorem li_N2N3 : LinearIndependent ℝ ![F.N 2, F.N 3] := by
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h := congrArg (fun v => ⟪v, x 4 - x 0⟫) hαβ
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at h
  rw [F.inner_sub, F.inner_sub, F.zero 2 0 (by decide), F.zero 3 4 (by decide),
    F.zero 3 0 (by decide)] at h
  have hneg := F.neg 2 4 (by decide)
  have hα : α = 0 := by
    have : α * F.f 2 (x 4) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact h'
    · exact absurd h' hneg.ne
  subst hα
  refine ⟨rfl, ?_⟩
  simp only [zero_smul, zero_add] at hαβ
  rcases smul_eq_zero.1 hαβ with h' | h'
  · exact h'
  · exact absurd h' (N_ne_zero F 3)

/-- `Z(H) = c0 M + κ N + δ E` with `c0, κ > 0`, `δ ≥ 0` (A42 1c). -/
private theorem Zdec {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x) (h3 : Fv F 3 (Hh x) ≤ 0) :
    ∃ c0 κ δ : ℝ, 0 < c0 ∧ 0 < κ ∧ 0 ≤ δ ∧
      Zv x (Hh x) = c0 • (x 4 - x 0) + κ • (x 5 - x 0) + δ • (x 2 - x 0) := by
  have hCR := h38_dom hF
  have hO1 : OB1 x := hCR.1
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have hH1 := Hh_lt_one_h F hF
  have hF2 : ⟪F.N 2, Zv x (Hh x)⟫ < 0 := f2H_neg_h F hF hO
  have h3' : ⟪F.N 3, Zv x (Hh x)⟫ ≤ 0 := h3
  obtain ⟨hd, -, hf⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have n2M : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; have := F.neg 2 4 (by decide); linarith
  have n2N : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have n2E : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have n3M : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have n3N : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have n3E : ⟪F.N 3, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; have := F.neg 3 2 (by decide); linarith
  have hp0 : x 5 - x 0 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  set Z := Zv x (Hh x) with hZ
  set c0 : ℝ := ⟪F.N 2, Z⟫ / ⟪F.N 2, x 4 - x 0⟫ with hc0
  set δ : ℝ := ⟪F.N 3, Z⟫ / ⟪F.N 3, x 2 - x 0⟫ with hδ
  have hc0p : 0 < c0 := div_pos_of_neg_of_neg hF2 n2M
  have hδ0 : 0 ≤ δ := div_nonneg_of_nonpos h3' n3E.le
  have e2 : c0 * ⟪F.N 2, x 4 - x 0⟫ = ⟪F.N 2, Z⟫ := by rw [hc0]; exact div_mul_cancel₀ _ n2M.ne
  have e3 : δ * ⟪F.N 3, x 2 - x 0⟫ = ⟪F.N 3, Z⟫ := by rw [hδ]; exact div_mul_cancel₀ _ n3E.ne
  have z2 : ⟪F.N 2, Z - c0 • (x 4 - x 0) - δ • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, n2E]; linarith
  have z3 : ⟪F.N 3, Z - c0 • (x 4 - x 0) - δ • (x 2 - x 0)⟫ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, n3M]; linarith
  obtain ⟨κ, hκ⟩ := perp_line (F.N 2) (F.N 3) (x 5 - x 0) _ (li_N2N3 F) hp0 n2N n3N z2 z3
  have hdec : Z = c0 • (x 4 - x 0) + κ • (x 5 - x 0) + δ • (x 2 - x 0) := by
    linear_combination (norm := module) hκ
  refine ⟨c0, κ, δ, hc0p, ?_, hδ0, hdec⟩
  -- `κ > 0` through `W`
  obtain ⟨v0, v2, v6⟩ := dz_vals F (Hh x)
  have hz5 : ⟪x 5 - x 1, Zv x (Hh x)⟫ = 1 := by rw [zdepth F (Hh x) 5]; exact hH
  have zN : ⟪Z, x 5 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 5 0, hz5, v0]
  have zE : ⟪Z, x 2 - x 0⟫ = 1 - Hh x := by
    rw [real_inner_comm, zdiff (Hh x) 2 0, v2, v0]
  have hEE : ⟪x 2 - x 0, x 2 - x 0⟫ = A025 x + B025 x := inner_EE x
  have hpos : 0 < A025 x + B025 x := by
    rw [← hEE]; exact real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have hlam : ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) < 1 := by
    have h1 := b2_lt_EE F hO
    have h2 := real_inner_comm (x 2 - x 0) (x 5 - x 0)
    rw [div_lt_one hpos, ← hEE]; linarith
  have hW := inner_N_decomp F hO1 Z
  rw [zN, zE] at hW
  set lam := ⟪x 5 - x 0, x 2 - x 0⟫ / (A025 x + B025 x) with hlamdef
  have hZW : 0 < ⟪Z, Wn x⟫ := by
    have e : Yf x 5 2 * ⟪Z, Wn x⟫ = (1 - Hh x) * (1 - lam) := by linear_combination (-1 : ℝ) * hW
    have := mul_pos (sub_pos.2 hH1) (sub_pos.2 hlam)
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hf.le hc]
  have hWne : Wn x ≠ 0 := by
    intro h; have := hF.ws3; rw [h, inner_zero_right] at this; exact lt_irrefl _ this
  have hWW : 0 < ⟪Wn x, Wn x⟫ := real_inner_self_pos.2 hWne
  have hNW : ⟪x 5 - x 0, Wn x⟫ = Yf x 5 2 * ⟪Wn x, Wn x⟫ := NW_eq F hO1
  have hNWp : 0 < ⟪x 5 - x 0, Wn x⟫ := by rw [hNW]; exact mul_pos hf hWW
  obtain ⟨d0, d2, -, -, -, -⟩ := depth_all F hO1
  have hEW : ⟪x 2 - x 0, Wn x⟫ = 0 := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, inner_sub_left, d0, d2]; ring
  have hMW : ⟪x 4 - x 0, Wn x⟫ ≤ 0 := hF.mW
  have hdW : ⟪Z, Wn x⟫ = c0 * ⟪x 4 - x 0, Wn x⟫ + κ * ⟪x 5 - x 0, Wn x⟫ + δ * ⟪x 2 - x 0, Wn x⟫ := by
    rw [hdec]; simp only [inner_add_left, real_inner_smul_left]
  by_contra hκ0; push Not at hκ0
  rw [hEW] at hdW
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hc0p.le hMW, mul_nonneg (neg_nonneg.2 hκ0) hNWp.le]

private theorem Zsigns {s t : ℝ} (hF : H38Facts x F s t) {c0 κ δ : ℝ} (hc0 : 0 < c0) (hκ : 0 < κ) (hδ : 0 ≤ δ)
    (hdec : Zv x (Hh x) = c0 • (x 4 - x 0) + κ • (x 5 - x 0) + δ • (x 2 - x 0))
    (ha : Yf x 4 0 ≤ 1) :
    Fv F 0 (Hh x) < 0 ∧ Fv F 1 (Hh x) < 0 ∧ Fv F 2 (Hh x) < 0 ∧ Fv F 4 (Hh x) < 0 ∧
      0 < Fv F 7 (Hh x) := by
  have hCR := h38_dom hF
  have key : ∀ k : Fin 9, Fv F k (Hh x) =
      c0 * ⟪F.N k, x 4 - x 0⟫ + κ * ⟪F.N k, x 5 - x 0⟫ + δ * ⟪F.N k, x 2 - x 0⟫ := by
    intro k; unfold Fv; rw [hdec]; simp only [inner_add_right, real_inner_smul_right]
  have n0M : ⟪F.N 0, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have n0N : ⟪F.N 0, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 5 (by decide)]
  have n0E : ⟪F.N 0, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide)]; ring
  have n1M : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have n1N : ⟪F.N 1, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 5 (by decide)]
  have n1E : ⟪F.N 1, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 2 (by decide)]
  have n2M : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have n2N : ⟪F.N 2, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 5 (by decide), F.zero 2 0 (by decide)]; ring
  have n2E : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  have n4M : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have n4N : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have n4E : ⟪F.N 4, x 2 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have n7N : 0 < ⟪F.N 7, x 5 - x 0⟫ := hF.h7
  have n7E : 0 < ⟪F.N 7, x 2 - x 0⟫ := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have n7M : 0 < ⟪F.N 7, x 4 - x 0⟫ := by
    obtain ⟨-, hb, hc⟩ := yf_pos' F 4 (by decide)
    have hw := w_pos hCR
    have c7 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
    have cA := cA7_eq F
    have e4 := f_expand F 7 4
    rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4
    have e : F.f 7 (x 4) - F.f 7 (x 0) =
        (-F.f 7 (x 1)) * (omega3 x * (1 - Yf x 4 0) + Yf x 4 1 + Yf x 4 2) := by
      linear_combination e4 + (Yf x 4 0 - 1) * cA
    rw [F.inner_sub, e]
    apply mul_pos c7
    nlinarith [mul_nonneg hw.le (sub_nonneg.2 ha)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key, n0E]; nlinarith [mul_pos hc0 (neg_pos.2 n0M), mul_pos hκ (neg_pos.2 n0N)]
  · rw [key]; nlinarith [mul_pos hc0 (neg_pos.2 n1M), mul_pos hκ (neg_pos.2 n1N),
      mul_nonneg hδ (neg_pos.2 n1E).le]
  · rw [key, n2N, n2E]; nlinarith [mul_pos hc0 (neg_pos.2 n2M)]
  · rw [key, n4M]; nlinarith [mul_pos hκ (neg_pos.2 n4N), mul_nonneg hδ (neg_pos.2 n4E).le]
  · rw [key]; nlinarith [mul_pos hc0 n7M, mul_pos hκ n7N, mul_nonneg hδ n7E.le]

private theorem Zdepths (F : S0xFac 9 s0x_S24 x) (hD : 1 < A42lt.D4H x) :
    ⟪x 2 - x 1, Zv x (Hh x)⟫ = 1 ∧ ⟪x 5 - x 1, Zv x (Hh x)⟫ = 1 ∧ ⟪x 6 - x 1, Zv x (Hh x)⟫ = 1 ∧
      1 < ⟪x 3 - x 1, Zv x (Hh x)⟫ ∧ 1 < ⟪x 4 - x 1, Zv x (Hh x)⟫ := by
  obtain ⟨hd, -, -⟩ := yf_pos' F 5 (by decide)
  have hH := Hh_eq hd
  have hp := p_pos F
  have hwp := w_mul_p F
  have hwH := neg_w_lt_Hh F (x := x)
  refine ⟨(dz_vals F (Hh x)).2.1, by rw [zdepth F (Hh x) 5]; exact hH, (dz_vals F (Hh x)).2.2, ?_, ?_⟩
  · rw [zdepth F (Hh x) 3]
    nlinarith [mul_pos hp (show 0 < omega3 x + Hh x by linarith)]
  · rw [zdepth F (Hh x) 4]; exact hD

end zdec

/-! ## assembly -/

local macro "memtac" : tactic =>
  `(tactic| (intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)))

theorem lem256_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hF : H38Facts x F s t) (hO : Open38 x)
    (ha : Yf x 4 0 ≤ 1) (hD : 1 < A42lt.D4H x) (h3 : Fv F 3 (Hh x) ≤ 0) : Orth235 x F := by
  by_contra hnot
  have hnl := h38_hnl hF
  have hfc : ¬ T24.Z0.FacetCellF F := (h38_dom hF).2.1.1.2.1
  obtain ⟨c0, κ, δ, hc0, hκ, hδ, hdec⟩ := Zdec F hF hO h3
  obtain ⟨hF0, hF1, hF2, hF4, hF7⟩ := Zsigns F hF hc0 hκ hδ hdec ha
  obtain ⟨hz2, hz5, hz6, hz3, hz4⟩ := Zdepths F hD
  rcases tilt_or_orth F hF hO h3 with ⟨T, hT, hT3⟩ | hor
  swap
  · exact hnot hor
  obtain ⟨V, hV5, hV6, hV8⟩ := generic3 (F.N 5) (F.N 6) (F.N 8) (N_ne_zero F 5) (N_ne_zero F 6)
    (N_ne_zero F 8)
  have d0 : LN F (Zv x (Hh x)) T V 0 := ln_neg F hF0
  have d1 : LN F (Zv x (Hh x)) T V 1 := ln_neg F hF1
  have d2 : LN F (Zv x (Hh x)) T V 2 := ln_neg F hF2
  have d3 : LN F (Zv x (Hh x)) T V 3 := hT3 V
  have d4 : LN F (Zv x (Hh x)) T V 4 := ln_neg F hF4
  have u7 : LP F (Zv x (Hh x)) T V 7 := lp_pos F hF7
  have h1 : ⟪x 1 - x 1, Zv x (Hh x)⟫ = 0 := by simp
  have l12 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 1 2 (by rw [h1, hz2]; norm_num)
  have l16 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 1 6 (by rw [h1, hz6]; norm_num)
  have l25 := lt_tie (Hh x) (Zv x (Hh x)) T V rfl 2 5 (by rw [hz2, hz5]) hT
  have l23 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 2 3 (by rw [hz2]; exact hz3)
  have l53 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 5 3 (by rw [hz5]; exact hz3)
  have l63 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 6 3 (by rw [hz6]; exact hz3)
  have l64 := lt_strict (Hh x) (Zv x (Hh x)) T V rfl 6 4 (by rw [hz6]; exact hz4)
  rcases lexG F (Zv x (Hh x)) T V 5 hV5 with u5 | d5
  · rcases lexG F (Zv x (Hh x)) T V 6 hV6 with u6 | d6
    · rcases lexG F (Zv x (Hh x)) T V 8 hV8 with u8 | d8
      · exact hnl (lr2 F _ T V (by memtac) (by memtac) l12 l25 l53 l16 l64)
      · exact hnl (lr1 F _ T V (by memtac) (by memtac) l12 l25 l53 l16 l63)
    · rcases lexG F (Zv x (Hh x)) T V 8 hV8 with u8 | d8
      · exact hnl (lr4 F _ T V (by memtac) (by memtac) l12 l23 l16 l64)
      · exact hnl (lr3 F _ T V (by memtac) (by memtac) l12 l23 l16)
  · rcases lexG F (Zv x (Hh x)) T V 6 hV6 with u6 | d6
    · rcases lexG F (Zv x (Hh x)) T V 8 hV8 with u8 | d8
      · exact hnl (lr7 F _ T V (by memtac) (by memtac) l25 l53 l64)
      · exact hnl (lr6 F _ T V (by memtac) (by memtac) l25 l53 l63)
    · rcases lexG F (Zv x (Hh x)) T V 8 hV8 with u8 | d8
      · exact hnl (lr5 F _ T V (by memtac) (by memtac) l23 l64)
      · exact hfc (facetCell_lex F _ T V u7 d5 d6 d8)

/-- **the common 256 lemma** (Astra A42 sec. 1c). -/
theorem lem256 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} : A42lt.Lem256 x F s t :=
  fun hF hO ha hD h3 => lem256_core F hF hO ha hD h3

end Minimality.Lem256
