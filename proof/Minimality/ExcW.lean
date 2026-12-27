module

public import Minimality.Tie236

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.T24.Kenobi Minimality.B17 Minimality.LCCell Minimality.TailK2Close Minimality.T24.Corner
open Minimality.H24K.SAT (OB1)
open Minimality.Tie236

namespace Minimality.ExcWProof

variable {x : Fin 7 → ℝ³}

private theorem ll3_of {b d e : ℝ³} {v w : Fin 7} (h0 : ⟪x v, b⟫ = ⟪x w, b⟫) (h1 : ⟪x v, d⟫ = ⟪x w, d⟫)
    (h2 : ⟪x v, e⟫ < ⟪x w, e⟫) : LL x b d e v w :=
  Or.inr ⟨by simpa [sub_eq_zero] using h0.symm, Or.inr ⟨by simpa [sub_eq_zero] using h1.symm,
    by simpa using h2⟩⟩

private theorem n7_E' (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 2 - x 6⟫ = 0 := by
  have := n7_E F
  have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
  rw [e2, inner_neg_right, this]; simp

private theorem n2_E' (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
  have := n2_E F
  have e2 : x 2 - x 6 = -(x 6 - x 2) := by abel
  rw [e2, inner_neg_right]; linarith

private theorem n7_pos' (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 7, F.N 7⟫ := by
  have := n7_pos F
  rwa [inner_neg_right, neg_neg] at this

/-! ## the nonparallel case: rim `2-6-4-0-5` at `V` -/

theorem rimR_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫)
    (hOP : ⟪x 0, Vv x⟫ < ⟪x 2, Vv x⟫) (hSO : ⟪x 5, Vv x⟫ ≤ ⟪x 0, Vv x⟫)
    (hR : ⟪x 4, Vv x⟫ = ⟪x 0, Vv x⟫)
    (d e : ℝ³) (h7 : LexPos3 (-⟪F.N 7, Vv x⟫) (-⟪F.N 7, d⟫) (-⟪F.N 7, e⟫))
    (h04 : LL x (Vv x) d e 0 4) (h26 : LL x (Vv x) d e 2 6 ∨ LL x (Vv x) d e 6 2) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hcyc : S0xCycUD s0x_S24 c5 {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide +kernel
  have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [lp_pos s0, lp_pos s1, lp_pos h2, lp_pos h4, lp_pos s5]
  have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [lp_neg s3, lp_neg s6, h7, lp_neg s8]
  have l46 : LL x (Vv x) d e 4 6 := ll_of_lt (by rw [hR, ← e26]; exact hOP)
  have l52 : LL x (Vv x) d e 5 2 := ll_of_lt (by linarith)
  rcases h26 with h | h
  · exact gen_closer F c5 (by norm_num) c5_inj _ _ hcyc _ _ _ hU hD [(2, 1), (3, 2), (4, 0), (0, 1)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          exacts [l46, h04, l52, h]) (by decide)
  · exact gen_closer F c5 (by norm_num) c5_inj _ _ hcyc _ _ _ hU hD [(2, 1), (3, 2), (4, 0), (1, 0)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          exacts [l46, h04, l52, h]) (by decide)

theorem rimS_close (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫)
    (hOP : ⟪x 0, Vv x⟫ < ⟪x 2, Vv x⟫) (hRO : ⟪x 4, Vv x⟫ ≤ ⟪x 0, Vv x⟫)
    (hS5 : ⟪x 5, Vv x⟫ = ⟪x 0, Vv x⟫)
    (d e : ℝ³) (h7 : LexPos3 (-⟪F.N 7, Vv x⟫) (-⟪F.N 7, d⟫) (-⟪F.N 7, e⟫))
    (h05 : LL x (Vv x) d e 0 5) (h26 : LL x (Vv x) d e 2 6 ∨ LL x (Vv x) d e 6 2) : Gen.LexAny F := by
  obtain ⟨s0, s1, s5, s3, s6, s8⟩ := hS
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  have hcyc : S0xCycUD s0x_S24 c5 {0, 1, 2, 4, 5} {3, 6, 7, 8} := by decide +kernel
  have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), LexPos3 ⟪F.N t, Vv x⟫ ⟪F.N t, d⟫ ⟪F.N t, e⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [lp_pos s0, lp_pos s1, lp_pos h2, lp_pos h4, lp_pos s5]
  have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
      LexPos3 (-⟪F.N t, Vv x⟫) (-⟪F.N t, d⟫) (-⟪F.N t, e⟫) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [lp_neg s3, lp_neg s6, h7, lp_neg s8]
  have l52 : LL x (Vv x) d e 5 2 := ll_of_lt (by rw [hS5]; exact hOP)
  have l46 : LL x (Vv x) d e 4 6 := ll_of_lt (by rw [← e26]; linarith)
  rcases h26 with h | h
  · exact gen_closer F c5 (by norm_num) c5_inj _ _ hcyc _ _ _ hU hD [(2, 1), (3, 4), (4, 0), (0, 1)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          exacts [l46, h05, l52, h]) (by decide)
  · exact gen_closer F c5 (by norm_num) c5_inj _ _ hcyc _ _ _ hU hD [(2, 1), (3, 4), (4, 0), (1, 0)]
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl
          exacts [l46, h05, l52, h]) (by decide)

private theorem key26 (F : S0xFac 9 s0x_S24 x) : ⟪x 2, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hpos : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have := inner_sub_left (𝕜 := ℝ) (x 6) (x 2) (x 6 - x 2)
  linarith

private theorem exR_tilt (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫)
    (hOP : ⟪x 0, Vv x⟫ < ⟪x 2, Vv x⟫) (hSO : ⟪x 5, Vv x⟫ ≤ ⟪x 0, Vv x⟫)
    (hR : ⟪x 4, Vv x⟫ = ⟪x 0, Vv x⟫)
    (hcase : ⟪x 4 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪F.N 7, x 4 - x 0⟫ < 0) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hM : ∀ d : ℝ³, ⟪x 4 - x 0, d⟫ = ⟪x 4, d⟫ - ⟪x 0, d⟫ := fun d => inner_sub_left _ _ _
  rcases hcase with hne | hn
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine rimR_close F hS h2 h4 hOP hSO hR (x 2 - x 6) (-F.N 7)
        (lp_tie2 (by rw [n7_V F]; simp) (by rw [n7_E' F]; simp) (n7_pos F)) ?_ (Or.inr (ll62 F))
      refine ll_of_eq_lt hR.symm ?_
      have e : ⟪x 4 - x 0, x 2 - x 6⟫ = -⟪x 4 - x 0, x 6 - x 2⟫ := by
        rw [← inner_neg_right]; congr 1; abel
      have := hM (x 2 - x 6)
      linarith
    · refine rimR_close F hS h2 h4 hOP hSO hR (x 6 - x 2) (-F.N 7)
        (lp_tie2 (by rw [n7_V F]; simp) (by rw [n7_E F]; simp) (n7_pos F)) ?_ (Or.inl (ll26 F))
      refine ll_of_eq_lt hR.symm ?_
      have := hM (x 6 - x 2)
      linarith
  · refine rimR_close F hS h2 h4 hOP hSO hR (-F.N 7) (x 6 - x 2)
        (lp_tie (by rw [n7_V F]; simp) (n7_pos F)) ?_
        (Or.inl (ll3_of (footVec_tie (hx.ne (by decide))) (l2_eq F) (key26 F)))
    refine ll_of_eq_lt hR.symm ?_
    have e : ⟪x 4 - x 0, -F.N 7⟫ = -⟪F.N 7, x 4 - x 0⟫ := by
      rw [inner_neg_right, real_inner_comm (F.N 7) (x 4 - x 0)]
    have := hM (-F.N 7)
    linarith

private theorem exS_tilt (F : S0xFac 9 s0x_S24 x) (hS : U36g.Sig6 F) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫)
    (hOP : ⟪x 0, Vv x⟫ < ⟪x 2, Vv x⟫) (hRO : ⟪x 4, Vv x⟫ ≤ ⟪x 0, Vv x⟫)
    (hS5 : ⟪x 5, Vv x⟫ = ⟪x 0, Vv x⟫)
    (hcase : ⟪x 5 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪F.N 7, x 5 - x 0⟫ < 0) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hM : ∀ d : ℝ³, ⟪x 5 - x 0, d⟫ = ⟪x 5, d⟫ - ⟪x 0, d⟫ := fun d => inner_sub_left _ _ _
  rcases hcase with hne | hn
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine rimS_close F hS h2 h4 hOP hRO hS5 (x 2 - x 6) (-F.N 7)
        (lp_tie2 (by rw [n7_V F]; simp) (by rw [n7_E' F]; simp) (n7_pos F)) ?_ (Or.inr (ll62 F))
      refine ll_of_eq_lt hS5.symm ?_
      have e : ⟪x 5 - x 0, x 2 - x 6⟫ = -⟪x 5 - x 0, x 6 - x 2⟫ := by
        rw [← inner_neg_right]; congr 1; abel
      have := hM (x 2 - x 6)
      linarith
    · refine rimS_close F hS h2 h4 hOP hRO hS5 (x 6 - x 2) (-F.N 7)
        (lp_tie2 (by rw [n7_V F]; simp) (by rw [n7_E F]; simp) (n7_pos F)) ?_ (Or.inl (ll26 F))
      refine ll_of_eq_lt hS5.symm ?_
      have := hM (x 6 - x 2)
      linarith
  · refine rimS_close F hS h2 h4 hOP hRO hS5 (-F.N 7) (x 6 - x 2)
        (lp_tie (by rw [n7_V F]; simp) (n7_pos F)) ?_
        (Or.inl (ll3_of (footVec_tie (hx.ne (by decide))) (l2_eq F) (key26 F)))
    refine ll_of_eq_lt hS5.symm ?_
    have e : ⟪x 5 - x 0, -F.N 7⟫ = -⟪F.N 7, x 5 - x 0⟫ := by
      rw [inner_neg_right, real_inner_comm (F.N 7) (x 5 - x 0)]
    have := hM (-F.N 7)
    linarith

/-! ## the positive-parallel case: the view `T` along plane 236 -/

/-- the points `(x3 - x2) - κ (x6 - x2)` of the plane `236`-direction family through `W`. -/
noncomputable def Tv (x : Fin 7 → ℝ³) (κ : ℝ) : ℝ³ := (x 3 - x 2) - κ • (x 6 - x 2)

theorem nT (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (κ : ℝ) :
    ⟪F.N t, Tv x κ⟫ = (F.f t (x 3) - F.f t (x 2)) - κ * (F.f t (x 6) - F.f t (x 2)) := by
  unfold Tv
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem Tv_eq (x : Fin 7 → ℝ³) (τ : ℝ) :
    Tv x (footLam (x 2) (x 6) (x 3) - τ) = -Vv x + τ • (x 6 - x 2) := by
  have hV : Vv x = (x 2 - x 3) - footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := footVec_eq _ _ _
  unfold Tv; rw [hV]; module

private theorem Tsigns (F : S0xFac 9 s0x_S24 x) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκr : κ < oblX6 x 3)
    (hκq : 1 - oblX2 x 3 < κ) :
    ⟪F.N 0, Tv x κ⟫ < 0 ∧ ⟪F.N 1, Tv x κ⟫ < 0 ∧ ⟪F.N 5, Tv x κ⟫ < 0 ∧ 0 < ⟪F.N 3, Tv x κ⟫ ∧
      0 < ⟪F.N 6, Tv x κ⟫ ∧ 0 < ⟪F.N 8, Tv x κ⟫ ∧ ⟪F.N 7, Tv x κ⟫ = 0 := by
  have Tt := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := lcFval F 0 3
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h3
    have e : ⟪F.N 0, Tv x κ⟫ = (oblX6 x 3 - κ) * F.f 0 (x 6) := by
      rw [nT, F.zero 0 2 (by decide), h3]; ring
    rw [e]; exact mul_neg_of_pos_of_neg (sub_pos.2 hκr) (F.neg 0 6 (by decide))
  · have h3 := lcFval F 1 3
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h3
    have e : ⟪F.N 1, Tv x κ⟫ = (oblX2 x 3 - 1 + κ) * F.f 1 (x 2) := by
      rw [nT, F.zero 1 6 (by decide), h3]; ring
    rw [e]; exact mul_neg_of_pos_of_neg (by linarith) (F.neg 1 2 (by decide))
  · have h3 := lcFval F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h3
    have e : ⟪F.N 5, Tv x κ⟫ = oblX0 x 3 * F.f 5 (x 0) := by
      rw [nT, F.zero 5 2 (by decide), F.zero 5 6 (by decide), h3]; ring
    rw [e]; exact mul_neg_of_pos_of_neg hp (F.neg 5 0 (by decide))
  · rw [nT, F.zero 3 3 (by decide)]
    linarith only [mul_pos (sub_pos.2 hκ1) (neg_pos.2 (F.neg 3 2 (by decide))), mul_pos hκ0 (neg_pos.2 (F.neg 3 6 (by decide)))]
  · rw [nT, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
    nlinarith [mul_pos hκ0 (neg_pos.2 (F.neg 6 6 (by decide)))]
  · rw [nT, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
    nlinarith [mul_pos (sub_pos.2 hκ1) (neg_pos.2 (F.neg 8 2 (by decide)))]
  · rw [nT, F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring

theorem inner_Tv (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (τ : ℝ) :
    ⟪F.N t, Tv x (footLam (x 2) (x 6) (x 3) - τ)⟫ = -⟪F.N t, Vv x⟫ + τ * ⟪F.N t, x 6 - x 2⟫ := by
  rw [Tv_eq, inner_add_right, inner_neg_right, real_inner_smul_right]

private theorem inner_E_V (F : S0xFac 9 s0x_S24 x) : ⟪x 6 - x 2, Vv x⟫ = 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have e26 : ⟪x 2, Vv x⟫ = ⟪x 6, Vv x⟫ := footVec_tie (hx.ne (by decide))
  rw [inner_sub_left]; linarith

/-- the final step of both parallel cases, given the depth data `z6(T) - z2(T)` and `z0(T) - z6 or z2` -/
private theorem Tclose_R (F : S0xFac 9 s0x_S24 x) {T : ℝ³}
    (hU : ∀ t ∈ ({3, 4, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, T⟫ ⟪F.N t, x 6 - x 2⟫ ⟪F.N t, F.N 7⟫)
    (hD : ∀ t ∈ ({0, 1, 2, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, T⟫) (-⟪F.N t, x 6 - x 2⟫) (-⟪F.N t, F.N 7⟫))
    (h26 : ⟪x 2, T⟫ < ⟪x 6, T⟫) (h60 : ⟪x 6, T⟫ < ⟪x 0, T⟫) : Gen.LexAny F := by
  have hcyc : S0xCycUD s0x_S24 c4a {3, 4, 6, 7, 8} {0, 1, 2, 5} := by decide +kernel
  exact gen_closer F c4a (by norm_num) c4a_inj _ _ hcyc _ _ _ hU hD [(0, 1), (1, 2)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        exacts [ll_of_lt h26, ll_of_lt h60]) (by decide)

private theorem Tclose_S (F : S0xFac 9 s0x_S24 x) {T : ℝ³}
    (hU : ∀ t ∈ ({2, 3, 6, 7, 8} : Finset (Fin 9)), LexPos3 ⟪F.N t, T⟫ ⟪F.N t, x 2 - x 6⟫ ⟪F.N t, F.N 7⟫)
    (hD : ∀ t ∈ ({0, 1, 4, 5} : Finset (Fin 9)), LexPos3 (-⟪F.N t, T⟫) (-⟪F.N t, x 2 - x 6⟫) (-⟪F.N t, F.N 7⟫))
    (h62 : ⟪x 6, T⟫ < ⟪x 2, T⟫) (h20 : ⟪x 2, T⟫ < ⟪x 0, T⟫) : Gen.LexAny F := by
  have hcyc : S0xCycUD s0x_S24 c4b {2, 3, 6, 7, 8} {0, 1, 4, 5} := by decide +kernel
  exact gen_closer F c4b (by norm_num) c4b_inj _ _ hcyc _ _ _ hU hD [(1, 0), (0, 3)]
    (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        exacts [ll_of_lt h62, ll_of_lt h20]) (by decide)


set_option maxHeartbeats 1000000 in
theorem tcaseR (F : S0xFac 9 s0x_S24 x) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫) (hC : CbarIn x) (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hl2 : footLam (x 2) (x 6) (x 3) < oblX6 x 3)
    (hR : ⟪x 4, Vv x⟫ = ⟪x 0, Vv x⟫) (hME : ⟪x 4 - x 0, x 6 - x 2⟫ = 0)
    (hMN : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have Tt := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (by decide)
  have hb : 0 < oblX2 x 4 := Tt.X2_pos (by decide)
  obtain ⟨hw, hl, -, -⟩ := hC
  have hwe : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [Tt.eq3]
  have hle : omega4 x * oblX2 x 4 = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  have hE4 := n4_E F
  have hτ : 0 < ⟪F.N 4, Vv x⟫ / ⟪F.N 4, x 6 - x 2⟫ := div_pos h4 hE4
  have hτN : ⟪F.N 4, Vv x⟫ / ⟪F.N 4, x 6 - x 2⟫ * ⟪F.N 4, x 6 - x 2⟫ = ⟪F.N 4, Vv x⟫ :=
    div_mul_cancel₀ _ hE4.ne'
  generalize ⟪F.N 4, Vv x⟫ / ⟪F.N 4, x 6 - x 2⟫ = τ at hτ hτN
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = footLam (x 2) (x 6) (x 3) - τ := ⟨_, rfl⟩
  have hTκ : ∀ t, ⟪F.N t, Tv x κ⟫ = -⟪F.N t, Vv x⟫ + τ * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; rw [hκ]; exact inner_Tv F t τ
  have hTV : Tv x κ = -Vv x + τ • (x 6 - x 2) := by rw [hκ]; exact Tv_eq x τ
  have hN4T : ⟪F.N 4, Tv x κ⟫ = 0 := by rw [hTκ]; linarith
  have hN2T : ⟪F.N 2, Tv x κ⟫ < 0 := by
    rw [hTκ]; linarith only [mul_pos hτ (neg_pos.2 (n2_E F)), h2, hτ]
  have hf2 : F.f 4 (x 2) = F.f 4 (x 1) * (1 + omega4 x) := by
    have h4' := lcFval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h4'
    apply mul_left_cancel₀ hb.ne'
    linear_combination (-1) * h4' - (F.f 4 (x 1)) * hle
  have h3' := lcFval F 4 3
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at h3'
  have e0 := hN4T
  rw [nT, F.zero 4 6 (by decide), h3', hf2] at e0
  have hg4 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have hkey : (oblX2 x 3 - 1 + κ) * omega4 x = oblX0 x 3 + oblX6 x 3 - κ := by
    have : F.f 4 (x 1) * ((oblX2 x 3 - 1 + κ) * omega4 x - (oblX0 x 3 + oblX6 x 3 - κ)) = 0 := by
      linear_combination e0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hg4.ne
    · linarith
  have hs1 : (oblX2 x 3 - 1 + κ) * (1 + omega4 x) = oblX0 x 3 * (1 + omega3 x) := by
    linear_combination hkey - hwe
  have hs : 0 < oblX2 x 3 - 1 + κ := by
    by_contra hn
    push Not at hn
    have h1 : 0 < oblX0 x 3 * (1 + omega3 x) := mul_pos hp (by linarith)
    linarith only [mul_nonneg (neg_nonneg.2 hn) (show (0:ℝ) ≤ 1 + omega4 x by linarith only [hl]), hl,
      hwe, hkey, h1, hn]
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  have hκr : κ < oblX6 x 3 := by linarith
  have hκq : 1 - oblX2 x 3 < κ := by linarith
  obtain ⟨t0, t1, t5, t3, t6, t8, t7⟩ := Tsigns F hκ0 hκ1 hκr hκq
  obtain ⟨α, hα⟩ : ∃ α, α = (oblX2 x 3 - 1 + κ) / oblX2 x 4 := ⟨_, rfl⟩
  have hαb : α * oblX2 x 4 = oblX2 x 3 - 1 + κ := by rw [hα]; exact div_mul_cancel₀ _ hb.ne'
  have hαpos : 0 < α := by rw [hα]; exact div_pos hs hb
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = oblX0 x 3 - α * (oblX0 x 4 - 1) := ⟨_, rfl⟩
  have e1 : α * (oblX0 x 4 - 1) + γ = oblX0 x 3 := by rw [hγ]; ring
  have e3 : oblX6 x 3 - κ = α * oblX6 x 4 - γ := by
    rw [hγ]; linear_combination (-1) * hkey - omega4 x * hαb + α * hle
  have hdec : Tv x κ = α • (x 4 - x 0) + γ • (x 0 - x 6) := by
    have h3 : x 3 = x 1 + (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) := by
      rw [← Minimality.Cell2LC.hrep x F 3]; abel
    have h4'' : x 4 = x 1 + (oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1)) := by
      rw [← Minimality.Cell2LC.hrep x F 4]; abel
    have hT : Tv x κ = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1 + κ) • (x 2 - x 1) +
        (oblX6 x 3 - κ) • (x 6 - x 1) := by
      unfold Tv; rw [h3]; module
    have hM : α • (x 4 - x 0) + γ • (x 0 - x 6) = (α * (oblX0 x 4 - 1) + γ) • (x 0 - x 1) +
        (α * oblX2 x 4) • (x 2 - x 1) + (α * oblX6 x 4 - γ) • (x 6 - x 1) := by
      rw [h4'']; module
    rw [hT, hM, hαb, e3, e1]
  have hMV : ⟪x 4 - x 0, Vv x⟫ = 0 := by rw [inner_sub_left, hR, sub_self]
  have hMT : ⟪x 4 - x 0, Tv x κ⟫ = 0 := by
    rw [hTV, inner_add_right, inner_neg_right, real_inner_smul_right, hMV, hME]; norm_num
  have hTT : ⟪Tv x κ, Tv x κ⟫ = γ * ⟪x 0 - x 6, Tv x κ⟫ := by
    have h := congrArg (fun y => ⟪y, Tv x κ⟫) hdec
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [hMT] at h; linarith only [h]
  have hP7 : ⟪F.N 7, x 0 - x 6⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 6 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have hγ7 : 0 = α * ⟪F.N 7, x 4 - x 0⟫ + γ * ⟪F.N 7, x 0 - x 6⟫ := by
    have h := congrArg (fun y => ⟪F.N 7, y⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [t7] at h; linarith only [h]
  have hγ0 : 0 ≤ γ := by
    by_contra hn; push Not at hn
    linarith only [hγ7, mul_nonneg hαpos.le hMN, mul_pos_of_neg_of_neg hn hP7]
  have hT0 : 0 < ⟪Tv x κ, Tv x κ⟫ :=
    real_inner_self_pos.2 (fun h => by rw [h, inner_zero_right] at t3; exact lt_irrefl _ t3)
  have hPT : 0 < ⟪x 0 - x 6, Tv x κ⟫ := by
    by_contra hn; push Not at hn
    linarith only [hTT, hT0, mul_nonneg hγ0 (neg_nonneg.2 hn)]
  have h60 : ⟪x 6, Tv x κ⟫ < ⟪x 0, Tv x κ⟫ := by rw [inner_sub_left] at hPT; linarith
  have hD : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hEτ : ⟪x 6 - x 2, Tv x κ⟫ = τ * ⟪x 6 - x 2, x 6 - x 2⟫ := by
    rw [hTV, inner_add_right, inner_neg_right, real_inner_smul_right, inner_E_V F]; ring
  have h26 : ⟪x 2, Tv x κ⟫ < ⟪x 6, Tv x κ⟫ := by
    rw [inner_sub_left] at hEτ; linarith only [hEτ, mul_pos hτ hD]
  refine Tclose_R F ?_ ?_ h26 h60
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [lp_pos t3, lp_tie hN4T (n4_E F), lp_pos t6, lp_tie2 t7 (n7_E F) (n7_pos' F), lp_pos t8]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [lp_neg t0, lp_neg t1, lp_neg hN2T, lp_neg t5]

set_option maxHeartbeats 1000000 in
theorem tcaseS (F : S0xFac 9 s0x_S24 x) (h2 : 0 < ⟪F.N 2, Vv x⟫)
    (h4 : 0 < ⟪F.N 4, Vv x⟫) (hC : CbarIn x) (hq : oblX2 x 3 ≤ 1) (hr : oblX6 x 3 ≤ 1)
    (hl1 : 1 - oblX2 x 3 < footLam (x 2) (x 6) (x 3))
    (hS5 : ⟪x 5, Vv x⟫ = ⟪x 0, Vv x⟫) (hME : ⟪x 5 - x 0, x 6 - x 2⟫ = 0)
    (hMN : 0 ≤ ⟪F.N 7, x 5 - x 0⟫) : Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have Tt := T24.M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (by decide)
  obtain ⟨hw, -, hv, -⟩ := hC
  have hwe : omega3 x * oblX0 x 3 = oblX2 x 3 + oblX6 x 3 - 1 := by linarith [Tt.eq3]
  have hvf : omega5 x * oblX6 x 5 = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  have hE2 := n2_E F
  have hτ : ⟪F.N 2, Vv x⟫ / ⟪F.N 2, x 6 - x 2⟫ < 0 := div_neg_of_pos_of_neg h2 hE2
  have hτN : ⟪F.N 2, Vv x⟫ / ⟪F.N 2, x 6 - x 2⟫ * ⟪F.N 2, x 6 - x 2⟫ = ⟪F.N 2, Vv x⟫ :=
    div_mul_cancel₀ _ hE2.ne
  generalize ⟪F.N 2, Vv x⟫ / ⟪F.N 2, x 6 - x 2⟫ = τ at hτ hτN
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = footLam (x 2) (x 6) (x 3) - τ := ⟨_, rfl⟩
  have hTκ : ∀ t, ⟪F.N t, Tv x κ⟫ = -⟪F.N t, Vv x⟫ + τ * ⟪F.N t, x 6 - x 2⟫ := by
    intro t; rw [hκ]; exact inner_Tv F t τ
  have hTV : Tv x κ = -Vv x + τ • (x 6 - x 2) := by rw [hκ]; exact Tv_eq x τ
  have hN2T : ⟪F.N 2, Tv x κ⟫ = 0 := by rw [hTκ]; linarith
  have hN4T : ⟪F.N 4, Tv x κ⟫ < 0 := by
    rw [hTκ]; linarith only [mul_neg_of_neg_of_pos hτ (n4_E F), h4, hτ]
  have hf6 : F.f 2 (x 6) = F.f 2 (x 1) * (1 + omega5 x) := by
    have h5 := lcFval F 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h5
    apply mul_left_cancel₀ hf.ne'
    linear_combination (-1) * h5 - (F.f 2 (x 1)) * hvf
  have h3' := lcFval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at h3'
  have e0 := hN2T
  rw [nT, F.zero 2 2 (by decide), h3', hf6] at e0
  have hg2 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have hkey : (oblX6 x 3 - κ) * omega5 x = oblX0 x 3 + oblX2 x 3 - 1 + κ := by
    have : F.f 2 (x 1) * ((oblX6 x 3 - κ) * omega5 x - (oblX0 x 3 + oblX2 x 3 - 1 + κ)) = 0 := by
      linear_combination e0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hg2.ne
    · linarith
  have hs1 : (oblX6 x 3 - κ) * (1 + omega5 x) = oblX0 x 3 * (1 + omega3 x) := by
    linear_combination hkey - hwe
  have hs : 0 < oblX6 x 3 - κ := by
    by_contra hn
    push Not at hn
    have h1 : 0 < oblX0 x 3 * (1 + omega3 x) := mul_pos hp (by linarith)
    linarith only [mul_nonneg (neg_nonneg.2 hn) (show (0:ℝ) ≤ 1 + omega5 x by linarith only [hv]), hv,
      hwe, hkey, h1, hn]
  have hκ0 : 0 < κ := by linarith
  have hκ1 : κ < 1 := by linarith
  have hκr : κ < oblX6 x 3 := by linarith
  have hκq : 1 - oblX2 x 3 < κ := by linarith
  obtain ⟨t0, t1, t5, t3, t6, t8, t7⟩ := Tsigns F hκ0 hκ1 hκr hκq
  obtain ⟨α, hα⟩ : ∃ α, α = (oblX6 x 3 - κ) / oblX6 x 5 := ⟨_, rfl⟩
  have hαb : α * oblX6 x 5 = oblX6 x 3 - κ := by rw [hα]; exact div_mul_cancel₀ _ hf.ne'
  have hαpos : 0 < α := by rw [hα]; exact div_pos hs hf
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = oblX0 x 3 - α * (oblX0 x 5 - 1) := ⟨_, rfl⟩
  have e1 : α * (oblX0 x 5 - 1) + γ = oblX0 x 3 := by rw [hγ]; ring
  have e3 : oblX2 x 3 - 1 + κ = α * oblX2 x 5 - γ := by
    rw [hγ]; linear_combination (-1) * hkey - omega5 x * hαb + α * hvf
  have hdec : Tv x κ = α • (x 5 - x 0) + γ • (x 0 - x 2) := by
    have h3 : x 3 = x 1 + (oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1)) := by
      rw [← Minimality.Cell2LC.hrep x F 3]; abel
    have h5 : x 5 = x 1 + (oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1)) := by
      rw [← Minimality.Cell2LC.hrep x F 5]; abel
    have hT : Tv x κ = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1 + κ) • (x 2 - x 1) +
        (oblX6 x 3 - κ) • (x 6 - x 1) := by
      unfold Tv; rw [h3]; module
    have hM : α • (x 5 - x 0) + γ • (x 0 - x 2) = (α * (oblX0 x 5 - 1) + γ) • (x 0 - x 1) +
        (α * oblX2 x 5 - γ) • (x 2 - x 1) + (α * oblX6 x 5) • (x 6 - x 1) := by
      rw [h5]; module
    rw [hT, hM, hαb, ← e3, e1]
  have hMV : ⟪x 5 - x 0, Vv x⟫ = 0 := by rw [inner_sub_left, hS5, sub_self]
  have hMT : ⟪x 5 - x 0, Tv x κ⟫ = 0 := by
    rw [hTV, inner_add_right, inner_neg_right, real_inner_smul_right, hMV, hME]; norm_num
  have hTT : ⟪Tv x κ, Tv x κ⟫ = γ * ⟪x 0 - x 2, Tv x κ⟫ := by
    have h := congrArg (fun y => ⟪y, Tv x κ⟫) hdec
    simp only [inner_add_left, real_inner_smul_left] at h
    rw [hMT] at h; linarith only [h]
  have hP7 : ⟪F.N 7, x 0 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 7 2 (by decide)]; linarith [F.neg 7 0 (by decide)]
  have hγ7 : 0 = α * ⟪F.N 7, x 5 - x 0⟫ + γ * ⟪F.N 7, x 0 - x 2⟫ := by
    have h := congrArg (fun y => ⟪F.N 7, y⟫) hdec
    simp only [inner_add_right, real_inner_smul_right] at h
    rw [t7] at h; linarith only [h]
  have hγ0 : 0 ≤ γ := by
    by_contra hn; push Not at hn
    linarith only [hγ7, mul_nonneg hαpos.le hMN, mul_pos_of_neg_of_neg hn hP7]
  have hT0 : 0 < ⟪Tv x κ, Tv x κ⟫ :=
    real_inner_self_pos.2 (fun h => by rw [h, inner_zero_right] at t3; exact lt_irrefl _ t3)
  have hPT : 0 < ⟪x 0 - x 2, Tv x κ⟫ := by
    by_contra hn; push Not at hn
    linarith only [hTT, hT0, mul_nonneg hγ0 (neg_nonneg.2 hn)]
  have h20 : ⟪x 2, Tv x κ⟫ < ⟪x 0, Tv x κ⟫ := by rw [inner_sub_left] at hPT; linarith
  have hD : 0 < ⟪x 6 - x 2, x 6 - x 2⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hEτ : ⟪x 6 - x 2, Tv x κ⟫ = τ * ⟪x 6 - x 2, x 6 - x 2⟫ := by
    rw [hTV, inner_add_right, inner_neg_right, real_inner_smul_right, inner_E_V F]; ring
  have h62 : ⟪x 6, Tv x κ⟫ < ⟪x 2, Tv x κ⟫ := by
    rw [inner_sub_left] at hEτ; linarith only [hEτ, mul_neg_of_neg_of_pos hτ hD]
  refine Tclose_S F ?_ ?_ h62 h20
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    exacts [lp_tie hN2T (n2_E' F), lp_pos t3, lp_pos t6, lp_tie2 t7 (n7_E' F) (n7_pos' F), lp_pos t8]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    exacts [lp_neg t0, lp_neg t1, lp_neg hN4T, lp_neg t5]

/-- **`ExcW` is empty**. -/
theorem excW_closed : Tie236.ExcW := by
  intro x F s t hCR hq hr hR h2 h4 hE
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hS : U36g.Sig6 F := Wire60.sig6_V236_le F hO hHR hq' hr'
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have hC : CbarIn x := ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hl1, hl2⟩ := U36g.lam_bounds F hO hHR
  obtain ⟨hOP, hRO, hSO, hor⟩ := hE
  apply hLx
  rcases hor with h | h
  · by_cases hcase : ⟪x 4 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪F.N 7, x 4 - x 0⟫ < 0
    · exact exR_tilt F hS h2 h4 hOP hSO h hcase
    · push Not at hcase
      exact tcaseR F h2 h4 hC hq' hr' hl2 h hcase.1 hcase.2
  · by_cases hcase : ⟪x 5 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪F.N 7, x 5 - x 0⟫ < 0
    · exact exS_tilt F hS h2 h4 hOP hRO h hcase
    · push Not at hcase
      exact tcaseS F h2 h4 hC hq' hr' hl1 h hcase.1 hcase.2

end Minimality.ExcWProof
