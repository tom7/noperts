module

public import Minimality.LeafBP0
public import Minimality.LeafBP4b
public import Minimality.LeafBP7
public import Minimality.A46b
public import Minimality.HB

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.JE

open scoped RealInnerProductSpace
open Filter Topology
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.LexCell Minimality.O38Pencil Minimality.T24.ViewGen Minimality.A100 Minimality.TailK2Close
  Minimality.T24.Corner Minimality.CoverOB1 Minimality.LeafB.P4b
  Minimality.Frame Minimality.A66 Minimality.A635 Minimality.C2E36 Minimality.FootView012
open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-! ### scalars (Astra A135 sec. 1a): `E = B.N`, `D = C.N`, `D' = B.M`, `E' = C.M`, `N = x5 - x0`, `M = x4 - x0` -/

noncomputable def EE (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 5 - x 0⟫
noncomputable def DD (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 5 - x 0⟫
noncomputable def DP (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 1, x 4 - x 0⟫
noncomputable def EP (x : Fin 7 → ℝ³) : ℝ := ⟪x 6 - x 1, x 4 - x 0⟫

/-- the inputs of (6) that come from other Parts: `E > 0`, `D < E` (`nu_pos`), `D' > 0`, `D' < E'`. -/
def SixIn (x : Fin 7 → ℝ³) : Prop := 0 < EE x ∧ DD x < EE x ∧ 0 < DP x ∧ DP x < EP x

/-- the pencil direction `T(y) = y B - C` -/
noncomputable def bv (x : Fin 7 → ℝ³) (y : ℝ) : ℝ³ := y • (x 2 - x 1) - (x 6 - x 1)

/-! ### rims -/

def rmQ : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 5]
theorem rmQ_inj : Function.Injective rmQ := by decide
theorem rmQ_cyc : S0xCycUD s0x_S24 rmQ ({0, 2, 6} : Finset (Fin 9)) {1, 3, 5, 7} := by decide +kernel
theorem rmQ_ok : cnfRU 5 [[(3,4)], [(3,0)], [(3,1)], [(3,2)], [(4,0)], [(4,1)], [(4,2)], [(0,1)], [(0,2)], [(1,2)]] = true := by
  decide +kernel
theorem rmP_ok : cnfRU 4 [[(3,0)], [(3,1)], [(3,2)], [(0,1)], [(0,2)], [(1,2)]] = true := by decide +kernel

/-! ### inner products with the pencil -/

theorem fN (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (y : ℝ) :
    ⟪F.N k, bv x y⟫ = y * (F.f k (x 2) - F.f k (x 1)) - (F.f k (x 6) - F.f k (x 1)) := by
  unfold bv
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem e0 (y : ℝ) : ⟪x 0 - x 1, bv x y⟫ = y * Gm x 0 1 - Gm x 0 2 := by
  obtain ⟨-, g01, g02, -⟩ := A88.gm_inner x
  unfold bv; rw [inner_sub_right, real_inner_smul_right, g01, g02]

theorem e2 (y : ℝ) : ⟪x 2 - x 1, bv x y⟫ = y * Gm x 1 1 - Gm x 1 2 := by
  obtain ⟨-, -, -, g11, g12, -⟩ := A88.gm_inner x
  unfold bv; rw [inner_sub_right, real_inner_smul_right, g11, g12]

theorem e5 (y : ℝ) : ⟪x 5 - x 0, bv x y⟫ = y * EE x - DD x := by
  unfold bv EE DD
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 5 - x 0) (x 2 - x 1),
    real_inner_comm (x 5 - x 0) (x 6 - x 1)]

theorem e4 (y : ℝ) : ⟪x 4 - x 0, bv x y⟫ = y * DP x - EP x := by
  unfold bv DP EP
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm (x 4 - x 0) (x 2 - x 1),
    real_inner_comm (x 4 - x 0) (x 6 - x 1)]

theorem sw (u v : Fin 7) (b : ℝ³) : ⟪x v - x u, b⟫ = -⟪x u - x v, b⟫ := by
  rw [← neg_sub, inner_neg_left]

/-! ### facet signs along the pencil, `0 < y < 1` -/

section facets
variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem sg0 {y : ℝ} : 0 < ⟪F.N 0, bv x y⟫ := by
  rw [fN, F.zero 0 2 (by decide), F.zero 0 1 (by decide)]
  have := F.neg 0 6 (by decide)
  linarith

theorem sg1 {y : ℝ} (hy : 0 < y) : ⟪F.N 1, bv x y⟫ < 0 := by
  rw [fN, F.zero 1 6 (by decide), F.zero 1 1 (by decide)]
  have := F.neg 1 2 (by decide)
  nlinarith [mul_pos hy (neg_pos.2 this)]

theorem sg2 (h : PW x F s t) {y : ℝ} (hy : 0 < y) : 0 < ⟪F.N 2, bv x y⟫ := by
  have hn := A100g.n2_num h.cr h.r1
  have hmu := (A100g.cap5 h.cr h.r1).2.1
  have c2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have h6 := F.inner_sub 2 6 1
  rw [fN, F.zero 2 2 (by decide)]
  nlinarith [mul_nonneg c2.le hmu, mul_pos hy c2]

theorem sg3 (h : PW x F s t) {y : ℝ} (hy : 0 < y) : ⟪F.N 3, bv x y⟫ < 0 := by
  obtain ⟨hu0, hU, h4, h5, h2⟩ := part1_facts F
  obtain ⟨hΔ, hWu, -⟩ := part1_alg hu0 h4 h5 hU h2
  have hW := h.W
  unfold WW at hW
  have hp : 0 < (-(oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5)) * ⟪F.N 3, x 2 - x 1⟫ := by
    rw [← hWu]; exact mul_pos hW hu0
  have uB : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hΔ.le hc]
  have T := M4.type24OfFac F
  have hb : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have ha : oblX0 x 4 < oblX0 x 3 := pa_lt h
  have hp1 := h.p1
  have uC : 0 < ⟪F.N 3, x 6 - x 1⟫ := by
    by_contra hc'; push Not at hc'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hc.le hc', mul_pos hb (neg_pos.2 uB),
      mul_pos (show 0 < 1 - oblX0 x 4 by linarith) hu0]
  unfold bv
  rw [inner_sub_right, real_inner_smul_right]
  nlinarith [mul_pos hy (neg_pos.2 uB)]

theorem sg7 {y : ℝ} (hy : y < 1) : ⟪F.N 7, bv x y⟫ < 0 := by
  rw [fN, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  have := F.neg 7 1 (by decide)
  nlinarith [mul_pos (sub_pos.2 hy) (neg_pos.2 this)]

theorem sg5 {y : ℝ} : ⟪F.N 5, bv x y⟫ = 0 := by
  rw [fN, F.zero 5 2 (by decide), F.zero 5 6 (by decide), F.zero 5 1 (by decide)]; ring

theorem sg5d : ⟪F.N 5, x 0 - x 1⟫ < 0 := by
  rw [F.inner_sub, F.zero 5 1 (by decide)]
  have := F.neg 5 0 (by decide)
  linarith

/-- facet 6: `n6 = (-f6(x1)) (y - J)` -/
noncomputable def J6 (F : S0xFac 9 s0x_S24 x) : ℝ := (F.f 6 (x 6) - F.f 6 (x 1)) / (-F.f 6 (x 1))

theorem sg6 {y : ℝ} : ⟪F.N 6, bv x y⟫ = (-F.f 6 (x 1)) * (y - J6 F) := by
  have c6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  have hne : F.f 6 (x 1) ≠ 0 := by intro h0; rw [h0] at c6; simp at c6
  have hm : (-F.f 6 (x 1)) * ((F.f 6 (x 6) - F.f 6 (x 1)) / (-F.f 6 (x 1))) = F.f 6 (x 6) - F.f 6 (x 1) := by
    field_simp
  rw [fN, F.zero 6 2 (by decide), J6]
  linear_combination hm

end facets

/-! ### the two rims -/

theorem rimA_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) {y : ℝ}
    (h0 : 0 < ⟪F.N 0, bv x y⟫) (h1 : ⟪F.N 1, bv x y⟫ < 0) (h2 : 0 < ⟪F.N 2, bv x y⟫)
    (h3 : ⟪F.N 3, bv x y⟫ < 0) (h5 : ⟪F.N 5, bv x y⟫ = 0) (h5d : ⟪F.N 5, x 0 - x 1⟫ < 0)
    (h6 : ⟪F.N 6, bv x y⟫ < 0)
    (z0 : ⟪x 0 - x 1, bv x y⟫ < 0) (z5 : ⟪x 5 - x 0, bv x y⟫ < 0) (z2 : 0 < ⟪x 2 - x 1, bv x y⟫) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  set b : ℝ³ := bv x y with hb
  set d : ℝ³ := x 0 - x 1 with hd
  apply hLex
  have s01 := sw (x := x) 0 1 b
  have s05 := sw (x := x) 5 0 b
  have i15 := ip3P (x 1) (x 0) (x 5) b
  have i25 := ip3P (x 2) (x 1) (x 5) b
  have i02 := ip3P (x 2) (x 1) (x 0) b
  have z01 : Zl100 x b d e 0 1 := zl_of b d e (by linarith)
  have z12 : Zl100 x b d e 1 2 := zl_of b d e (by linarith)
  have z50 : Zl100 x b d e 5 0 := zl_of b d e (by linarith)
  have z51 : Zl100 x b d e 5 1 := zl_of b d e (by linarith)
  have z52 : Zl100 x b d e 5 2 := zl_of b d e (by linarith)
  have z02 : Zl100 x b d e 0 2 := zl_of b d e (by linarith)
  have p0 : LP F b d e 0 := Or.inl h0
  have p2 : LP F b d e 2 := Or.inl h2
  have n1 : LN F b d e 1 := Or.inl (by linarith)
  have n3 : LN F b d e 3 := Or.inl (by linarith)
  have n5 : LN F b d e 5 := Or.inr ⟨by rw [h5]; simp, Or.inl (by linarith)⟩
  have n6 : LN F b d e 6 := Or.inl (by linarith)
  have hU : ∀ t ∈ ({0, 2} : Finset (Fin 9)), LP F b d e t := by
    intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
  have hD : ∀ t ∈ ({1, 3, 5, 6} : Finset (Fin 9)), LN F b d e t := by
    intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
  exact lexAny_core (k := 4) F b d e rm0125 (by norm_num) rm0125_inj _ _ rm0125_cyc hU hD
    [[(3,0)], [(3,1)], [(3,2)], [(0,1)], [(0,2)], [(1,2)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨z50, z51, z52, z01, z02, z12⟩) rmP_ok

theorem rimB_false (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) {y : ℝ}
    (h0 : 0 < ⟪F.N 0, bv x y⟫) (h1 : ⟪F.N 1, bv x y⟫ < 0) (h2 : 0 < ⟪F.N 2, bv x y⟫)
    (h3 : ⟪F.N 3, bv x y⟫ < 0) (h5 : ⟪F.N 5, bv x y⟫ = 0) (h5d : ⟪F.N 5, x 0 - x 1⟫ < 0)
    (h6 : 0 < ⟪F.N 6, bv x y⟫) (h7 : ⟪F.N 7, bv x y⟫ < 0)
    (z0 : ⟪x 0 - x 1, bv x y⟫ < 0) (z5 : ⟪x 5 - x 0, bv x y⟫ < 0) (z2 : 0 < ⟪x 2 - x 1, bv x y⟫)
    (z35 : 0 < ⟪x 5 - x 3, bv x y⟫) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  set b : ℝ³ := bv x y with hb
  set d : ℝ³ := x 0 - x 1 with hd
  apply hLex
  have s01 := sw (x := x) 0 1 b
  have s05 := sw (x := x) 5 0 b
  have i15 := ip3P (x 1) (x 0) (x 5) b
  have i25 := ip3P (x 2) (x 1) (x 5) b
  have i02 := ip3P (x 2) (x 1) (x 0) b
  have i35 := ip3P (x 5) (x 3) (x 1) b
  have i05 := ip3P (x 0) (x 5) (x 3) b
  have s35 := sw (x := x) 3 5 b
  have z01 : Zl100 x b d e 0 1 := zl_of b d e (by linarith)
  have z12 : Zl100 x b d e 1 2 := zl_of b d e (by linarith)
  have z50 : Zl100 x b d e 5 0 := zl_of b d e (by linarith)
  have z51 : Zl100 x b d e 5 1 := zl_of b d e (by linarith)
  have z52 : Zl100 x b d e 5 2 := zl_of b d e (by linarith)
  have z02 : Zl100 x b d e 0 2 := zl_of b d e (by linarith)
  have z35' : Zl100 x b d e 3 5 := zl_of b d e (by linarith)
  have i30 := ip3P (x 0) (x 5) (x 3) b
  have i31 := ip3P (x 1) (x 5) (x 3) b
  have i32 := ip3P (x 2) (x 5) (x 3) b
  have z30 : Zl100 x b d e 3 0 := zl_of b d e (by linarith)
  have z31 : Zl100 x b d e 3 1 := zl_of b d e (by linarith)
  have z32 : Zl100 x b d e 3 2 := zl_of b d e (by linarith)
  have p0 : LP F b d e 0 := Or.inl h0
  have p2 : LP F b d e 2 := Or.inl h2
  have p6 : LP F b d e 6 := Or.inl h6
  have n1 : LN F b d e 1 := Or.inl (by linarith)
  have n3 : LN F b d e 3 := Or.inl (by linarith)
  have n5 : LN F b d e 5 := Or.inr ⟨by rw [h5]; simp, Or.inl (by linarith)⟩
  have n7 : LN F b d e 7 := Or.inl (by linarith)
  have hU : ∀ t ∈ ({0, 2, 6} : Finset (Fin 9)), LP F b d e t := by
    intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
  have hD : ∀ t ∈ ({1, 3, 5, 7} : Finset (Fin 9)), LN F b d e t := by
    intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
  exact lexAny_core (k := 5) F b d e rmQ (by norm_num) rmQ_inj _ _ rmQ_cyc hU hD
    [[(3,4)], [(3,0)], [(3,1)], [(3,2)], [(4,0)], [(4,1)], [(4,2)], [(0,1)], [(0,2)], [(1,2)]]
    (by simp only [CnfP, AllP, AnyP]; exact ⟨z35', z30, z31, z32, z50, z51, z52, z01, z02, z12⟩) rmQ_ok

/-! ### cut (6) -/

theorem six_core {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hin : SixIn x)
    (hi : Gm x 0 1 < 0) (hD : 0 < DD x) : Gm x 0 2 * EE x ≤ Gm x 0 1 * DD x := by
  obtain ⟨hE, hDE, hDp, hEp⟩ := hin
  by_contra hc; push Not at hc
  obtain ⟨o1, o2, o3⟩ := h.cr.1
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := A88.gm_inner x
  have hg02 : Gm x 0 2 ≤ 0 := by rw [g02]; exact o2
  have hg12 : Gm x 1 2 ≤ 0 := by rw [g12]; exact o3
  have hg11 : 0 < Gm x 1 1 := by
    rw [g11]; exact real_inner_self_pos.2 (x_ne F (by decide))
  set v := DD x / EE x with hv
  have hv1 : v < 1 := by rw [hv, div_lt_one hE]; exact hDE
  have hv0 : 0 < v := div_pos hD hE
  have hvE : v * EE x = DD x := div_mul_cancel₀ _ hE.ne'
  set L := (-Gm x 0 2) / (-Gm x 0 1) with hL
  have hL0 : 0 ≤ L := div_nonneg (by linarith) (by linarith)
  have hLv : L < v := by
    rw [hL, hv, div_lt_div_iff₀ (by linarith) hE]; linarith
  have hy_of : ∀ y, L < y → -Gm x 0 2 < y * (-Gm x 0 1) := by
    intro y hy; rw [hL, div_lt_iff₀ (by linarith)] at hy; linarith
  have hfin : ∀ y, 0 < y → y < v → L < y → 
      0 < ⟪F.N 0, bv x y⟫ ∧ ⟪F.N 1, bv x y⟫ < 0 ∧ 0 < ⟪F.N 2, bv x y⟫ ∧ ⟪F.N 3, bv x y⟫ < 0 ∧
      ⟪F.N 5, bv x y⟫ = 0 ∧ ⟪x 0 - x 1, bv x y⟫ < 0 ∧ ⟪x 5 - x 0, bv x y⟫ < 0 ∧ 0 < ⟪x 2 - x 1, bv x y⟫ := by
    intro y hy0 hyv hyL
    refine ⟨sg0, sg1 hy0, sg2 h hy0, sg3 h hy0, sg5, ?_, ?_, ?_⟩
    · rw [e0]; have := hy_of y hyL; linarith
    · rw [e5]; rw [hv, lt_div_iff₀ hE] at hyv; linarith
    · rw [e2]; nlinarith [mul_pos hy0 hg11]
  have hne : (nhdsWithin v (Set.Iio v)).NeBot := inferInstance
  have ev1 : ∀ᶠ y in nhdsWithin v (Set.Iio v), L < y :=
    (eventually_gt_nhds hLv).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ y in nhdsWithin v (Set.Iio v), y < v := self_mem_nhdsWithin
  rcases le_or_gt v (J6 F) with hJv | hJv
  · obtain ⟨y, hy1, hy2⟩ := (ev1.and ev2).exists
    have hy0 : 0 < y := by linarith
    obtain ⟨a0, a1, a2, a3, a5, a6, a7, a8⟩ := hfin y hy0 hy2 hy1
    refine rimA_false F h.cr a0 a1 a2 a3 a5 sg5d ?_ a6 a7 a8
    rw [sg6]
    have c6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
    exact mul_neg_of_pos_of_neg c6 (by linarith)
  · have hs : 0 < s := h.cr.2.2.2.2.1
    have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := h.cr.2.2.2.2.2.2.1
    set f : ℝ → ℝ := fun y => (1 - t) * (y * EE x - DD x) - s * (y * DP x - EP x) with hf
    have hfv : 0 < f v := by
      have : f v = s * (EP x - v * DP x) := by
        simp only [hf]; rw [hvE]; ring
      rw [this]
      exact mul_pos hs (by nlinarith [mul_pos hDp (sub_pos.2 hv1)])
    have ev3 : ∀ᶠ y in nhdsWithin v (Set.Iio v), J6 F < y :=
      (eventually_gt_nhds hJv).filter_mono nhdsWithin_le_nhds
    have ev4 : ∀ᶠ y in nhdsWithin v (Set.Iio v), 0 < f y :=
      (((by fun_prop : Continuous f).tendsto v).eventually (eventually_gt_nhds hfv)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ := ((ev1.and ev2).and (ev3.and ev4)).exists
    have hy0 : 0 < y := by linarith
    obtain ⟨a0, a1, a2, a3, a5, a6, a7, a8⟩ := hfin y hy0 hy2 hy1
    refine rimB_false F h.cr a0 a1 a2 a3 a5 sg5d ?_ (sg7 (by linarith)) a6 a7 a8 ?_
    · rw [sg6]
      have c6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
      exact mul_pos c6 (by linarith)
    · have e53 : x 5 - x 3 = (1 - t) • (x 5 - x 0) - s • (x 4 - x 0) := by
        have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
        rw [this, hx3]; module
      rw [e53, inner_sub_left, real_inner_smul_left, real_inner_smul_left, e5, e4]
      exact hy4

theorem six {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hin : SixIn x) : Gm x 0 2 * EE x ≤ Gm x 0 1 * DD x := by
  have hE := hin.1
  obtain ⟨o1, o2, o3⟩ := h.cr.1
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := A88.gm_inner x
  have hg01 : Gm x 0 1 ≤ 0 := by rw [g01]; exact o1
  have hg02 : Gm x 0 2 ≤ 0 := by rw [g02]; exact o2
  rcases hg01.lt_or_eq with hi | hi
  · rcases le_or_gt (DD x) 0 with hD | hD
    · nlinarith [mul_nonneg (neg_nonneg.2 hg01) (neg_nonneg.2 hD), mul_nonpos_of_nonpos_of_nonneg hg02 hE.le]
    · exact six_core h hin hi hD
  · rw [hi]; nlinarith [mul_nonpos_of_nonpos_of_nonneg hg02 hE.le]

/-! ### (10) -/

theorem ten {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hin : SixIn x) (hη : 0 < A81.etaS x) (hi : Gm x 0 1 < 0)
    (hz : 0 < zR x 6) : Gm x 0 2 < 0 := by
  have h6 := six h hin
  obtain ⟨o1, o2, o3⟩ := h.cr.1
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := A88.gm_inner x
  have hg02 : Gm x 0 2 ≤ 0 := by rw [g02]; exact o2
  have hg12 : Gm x 1 2 ≤ 0 := by rw [g12]; exact o3
  have hzR : zR x 6 = DD x + A81.etaS x * (Gm x 1 2 - Gm x 0 2) := by
    have c1 : ⟪x 6 - x 1, x 2 - x 1⟫ = Gm x 1 2 := by rw [real_inner_comm (x 2 - x 1) (x 6 - x 1), g12]
    have c2 : ⟪x 6 - x 1, x 0 - x 1⟫ = Gm x 0 2 := by rw [real_inner_comm (x 0 - x 1) (x 6 - x 1), g02]
    unfold zR A81.Rst DD
    rw [inner_add_right, real_inner_smul_right, show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel,
      inner_sub_right (x 6 - x 1) (x 2 - x 1) (x 0 - x 1), c1, c2]
  by_contra hc; push Not at hc
  have h0 : Gm x 0 2 = 0 := le_antisymm hg02 hc
  rw [h0] at h6 hzR
  have hE := hin.1
  have hD : DD x ≤ 0 := by nlinarith
  nlinarith [mul_nonneg hη.le (neg_nonneg.2 hg12)]

/-! ### reduction of Part 10 -/

/-- Part 10 with the extra hypothesis `j > 0` (`Gm x 0 2 < 0`) and `i > 0` (`Gm x 0 1 < 0`). -/
def Part10Red : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → EndRows x →
    0 < ⟪x 5 - x 4, A81.Rst x⟫ → SysII F → Gm x 0 1 < 0 → Gm x 0 2 < 0 → False

theorem part10_of_red (hS : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → SixIn x)
    (hη : Part0_Eta) (hR : Part10Red) : Part10_SysIIipos := by
  intro x F s t h hE hup hII hi
  obtain ⟨o1, -, -⟩ := h.cr.1
  obtain ⟨-, g01, -⟩ := A88.gm_inner x
  have hi' : Gm x 0 1 < 0 := by
    rcases (show Gm x 0 1 ≤ 0 by rw [g01]; exact o1).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd h1 hi
  exact hR x F s t h hE hup hII hi' (ten h (hS x F s t h) (hη x F s t h) hi' hII.2.1)

/-! ### SixIn on PW -/

theorem E_pos_scalar {g X Y i j k w d e f : ℝ} (hg : 0 < g) (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hw : 0 < w)
    (hG : 0 < e + f + (1 - d) * w) (hYj : 0 < Y + j)
    (hrow : (e + f + d - 1) * (g + i) ≤ (e + f + d - 1) * w * (X + i) - (1 + w) * f * (X + i - j + k))
    (hcap : ((1 - d) * g + e * i + f * j) * (Y + j) ≤ (g + j) * (f * Y + (1 - d) * j - e * k))
    (hν : 0 < (e * X + (1 - d) * i - f * k) - (f * Y + (1 - d) * j - e * k)) :
    0 < e * X + (1 - d) * i - f * k := by
  have hEF : (e + f + (1 - d) * w) * (g + X + 2 * i) ≤
      (1 + w) * ((e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j)) := by
    nlinarith [hrow]
  have hpos : 0 < (e + f + (1 - d) * w) * (g + X + 2 * i) := mul_pos hG (by linarith)
  have hEF0 : 0 < (e * X + (1 - d) * i - f * k) + ((1 - d) * g + e * i + f * j) := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 + w by linarith) (neg_nonneg.2 hc)]
  by_contra hE; push Not at hE
  have hD : f * Y + (1 - d) * j - e * k < 0 := by linarith
  have hF : (1 - d) * g + e * i + f * j < 0 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hc hYj.le, mul_neg_of_pos_of_neg (show 0 < g + j by linarith) hD]
  linarith

theorem DP_pos_scalar {g X i j k b c α : ℝ} (hg : 0 < g) (hX : 0 < X) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hc : 0 < c) (hα : 0 < α) (hT : 0 < g * X - i ^ 2)
    (hcap : c * ((X + i) * j + (g + i) * k) ≤ (b - α) * (g * X - i ^ 2)) :
    0 < b * X + α * i - c * k := by
  have h0 : 0 ≤ c * ((X + i) * j) := mul_nonneg hc.le (mul_nonneg (by linarith) hj)
  have hb : 0 ≤ b - α := by
    by_contra h; push Not at h
    nlinarith [mul_neg_of_neg_of_pos h hT, mul_nonneg hc.le (mul_nonneg (by linarith : (0:ℝ) ≤ g + i) hk)]
  have h1 : c * ((g + i) * k) ≤ (b - α) * (g * X - i ^ 2) := by nlinarith
  have h2 : (b - α) * (g * X - i ^ 2) ≤ (b - α) * ((g + i) * X) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hi hX.le, sq_nonneg i]) hb
  have h3 : (g + i) * (c * k) ≤ (g + i) * ((b - α) * X) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 (by linarith : 0 < g + i)
  nlinarith [mul_pos hα (show 0 < X + i by linarith)]

theorem n7_coef (F : S0xFac 9 s0x_S24 x) (hB : 0 < ⟪F.N 7, x 5 - x 0⟫) :
    0 < oblX2 x 5 + oblX6 x 5 + (1 - oblX0 x 5) * omega3 x := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hpw := omega3_mul_X0 F
  have hk : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have c5 : ⟪F.N 7, x 5 - x 1⟫ = F.f 7 (x 5) - F.f 7 (x 1) := F.inner_sub _ _ _
  have c3 : ⟪F.N 7, x 3 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have c2 : ⟪F.N 7, x 2 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have c6 : ⟪F.N 7, x 6 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have e3 := coord_eq F 3
  have e5 := coord_eq F 5
  have c0 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e3
  have c5' := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e5
  simp only [inner_add_right, real_inner_smul_right] at c0 c5'
  rw [c3, c2, c6] at c0
  rw [c5, c2, c6] at c5'
  have ha0' : ⟪F.N 7, x 0 - x 1⟫ = F.f 7 (x 0) - F.f 7 (x 1) := F.inner_sub _ _ _
  have hB' : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := F.inner_sub _ _ _
  set a0 := ⟪F.N 7, x 0 - x 1⟫
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith
  have ha0 : a0 = - omega3 x * κ := by
    have : oblX0 x 3 * (a0 + omega3 x * κ) = 0 := by
      nlinarith [hpw]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have h5 : F.f 7 (x 5) = κ * (-(oblX0 x 5) * omega3 x + oblX2 x 5 + oblX6 x 5 - 1) := by
    have : (F.f 7 (x 5) - F.f 7 (x 1)) = oblX0 x 5 * a0 + oblX2 x 5 * κ + oblX6 x 5 * κ := by linarith
    rw [ha0] at this; rw [hκ] at this ⊢; linarith
  have h0 : F.f 7 (x 0) = -κ - omega3 x * κ := by linarith
  have key : ⟪F.N 7, x 5 - x 0⟫ = κ * (oblX2 x 5 + oblX6 x 5 + (1 - oblX0 x 5) * omega3 x) := by
    rw [hB', h5, h0]; ring
  rw [key] at hB
  exact (pos_iff_pos_of_mul_pos hB).1 hκp

theorem cap4v {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hr : Yf x 3 2 ≤ 1) :
    oblX6 x 4 * ((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) ≤
      (oblX2 x 4 - (1 - oblX0 x 4)) * (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2) := by
  have P := (A8.pkg2 hCR hr).2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at P
  obtain ⟨b0, b1, b2⟩ := TailK1aClose.yf_obl F 4
  rw [mu012_eq, b0, b1, b2] at P
  have hT : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := hM
  have P2 : oblX6 x 4 * (((Gm x 1 1 - Gm x 0 1) * (-Gm x 0 2) + (Gm x 0 0 - Gm x 0 1) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2)) ≤ oblX2 x 4 - (1 - oblX0 x 4) := by linarith
  rw [← mul_div_assoc, div_le_iff₀ hT] at P2
  exact P2

theorem sixIn_PW {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : SixIn x := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hj, hi', -⟩ := A81.ingredients F hCR hq hr
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have Tt := M4.type24OfFac F
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hn5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]; module
  have hn4 : x 4 - x 0 = (oblX0 x 4 - 1) • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [show x 4 - x 0 = (x 4 - x 1) - (x 0 - x 1) by abel, coord_eq F 4]; module
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hC : x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) := by module
  have hEE : EE x = oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) - oblX6 x 5 * (-Gm x 1 2) := by
    unfold EE; rw [real_inner_comm (x 5 - x 0) (x 2 - x 1)] at *
    rw [← real_inner_comm (x 5 - x 0) (x 2 - x 1)]
    conv_lhs => rw [hB, hn5]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hDD : DD x = oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2) := by
    unfold DD
    conv_lhs => rw [hC, hn5]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hDP : DP x = oblX2 x 4 * Gm x 1 1 + (1 - oblX0 x 4) * (-Gm x 0 1) - oblX6 x 4 * (-Gm x 1 2) := by
    unfold DP
    conv_lhs => rw [hB, hn4]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hEP : EP x = oblX6 x 4 * Gm x 2 2 + (1 - oblX0 x 4) * (-Gm x 0 2) - oblX2 x 4 * (-Gm x 1 2) := by
    unfold EP
    conv_lhs => rw [hC, hn4]
    rw [inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hρ := A46b.rho_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).1
  have hν' : DD x < EE x := by
    have : ⟪x 5 - x 0, x 2 - x 6⟫ = EE x - DD x := by
      unfold EE DD
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
        real_inner_comm (x 5 - x 0) (x 2 - x 1), real_inner_comm (x 5 - x 0) (x 6 - x 1)]
    linarith
  have hρ' : DP x < EP x := by
    have : ⟪x 4 - x 0, x 2 - x 6⟫ = DP x - EP x := by
      unfold DP EP
      rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right,
        real_inner_comm (x 4 - x 0) (x 2 - x 1), real_inner_comm (x 4 - x 0) (x 6 - x 1)]
    linarith
  refine ⟨?_, hν', ?_, hρ'⟩
  · -- E > 0
    have hG := n7_coef F (HB.hB_of_core hCR hq hr).2
    have hcap := cap5v hCR hq
    obtain ⟨hC5, hA20⟩ := a20row hCR hq hr h.res
    have hYj : 0 < Gm x 2 2 + -Gm x 0 2 := by linarith
    rw [hEE]
    refine E_pos_scalar (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
      (j := -Gm x 0 2) (k := -Gm x 1 2) (w := omega3 x) (d := oblX0 x 5) (e := oblX2 x 5)
      (f := oblX6 x 5) g00 g11 i0 j0 hw hG hYj (by linarith [hA20]) (by linarith [hcap]) ?_
    rw [hEE, hDD] at hν'
    linarith
  · -- D' > 0
    have hα : 0 < 1 - oblX0 x 4 := by
      have := pa_lt h
      have := h.p1
      linarith
    have hcap := cap4v hCR hr
    obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
    rw [hDP]
    exact DP_pos_scalar (g := Gm x 0 0) (X := Gm x 1 1) (i := -Gm x 0 1) (j := -Gm x 0 2)
      (k := -Gm x 1 2) (b := oblX2 x 4) (c := oblX6 x 4) (α := 1 - oblX0 x 4) g00 g11 i0 j0 k0 hc hα
      (by simpa using hM) (by linarith [hcap])

theorem part10_red_proof (hR : Part10Red) : Part10_SysIIipos :=
  part10_of_red (fun _ _ _ _ h => sixIn_PW h) part0_proof hR

end Minimality.LeafB.JE
