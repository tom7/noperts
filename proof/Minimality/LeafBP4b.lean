module

public import Minimality.LeafB
public import Minimality.Edge35

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.P4b

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.LexCell Minimality.O38Pencil Minimality.T24.ViewGen Minimality.A100 Minimality.TailK2Close
  Minimality.T24.Corner Minimality.CoverOB1
open Minimality.H24K.SAT (OB1)

variable {x : Fin 7 → ℝ³}

/-- the new 4-cycle certificate (rim 0125 with `z0 < z1 < z2`) -/
theorem rmNew_ok : cnfRU 4 [[(0,1)], [(1,2)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,3), (3,1)], [(2,3), (3,2)],
    [(2,3), (0,3)]] = true := by decide +kernel

theorem alg_u1 {α δ ε g X Y iAB iAC iBC : ℝ} (hα : 0 < α) (hδ : 0 ≤ δ) (hε : 0 < ε) (hg : 0 < g)
    (hX : 0 < X) (hY : 0 < Y) (h1 : iAB ≤ 0) (h2 : iAC ≤ 0) (h3 : iBC ≤ 0) (cs : iBC * iBC ≤ X * Y)
    (hB : 0 < α * iAB - δ * X - ε * iBC) :
    0 < α * g - δ * iAB - ε * iAC ∧ α * iAC - δ * iBC - ε * Y < 0 := by
  refine ⟨by linarith only [mul_pos hα hg, mul_nonneg hδ (neg_nonneg.2 h1), mul_nonneg hε.le (neg_nonneg.2 h2)], ?_⟩
  have hk : δ * X < ε * (-iBC) := by linarith only [hB, mul_nonpos_of_nonneg_of_nonpos hα.le h1]
  have hac : α * iAC ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.le h2
  rcases h3.lt_or_eq with h | h
  · have hkp : 0 < -iBC := by linarith
    have : X * (δ * (-iBC)) < X * (ε * Y) := by nlinarith only [hε, cs, mul_lt_mul_of_pos_right hk hkp]
    have := lt_of_mul_lt_mul_left this hX.le
    linarith only [hac, this]
  · rw [h]; linarith only [hac, mul_pos hε hY]

private theorem frame_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have hr := (T24.M4.type24OfFac F).rep v
  rw [sub_eq_iff_eq_add']; exact hr.trans (by abel)

private theorem T0_rep (F : S0xFac 9 s0x_S24 x) :
    x 5 - x 3 = (oblX0 x 5 - oblX0 x 3) • (x 0 - x 1) + (oblX2 x 5 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
  rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, frame_rep F 5, frame_rep F 3]; module

private theorem A0C6 (F : S0xFac 9 s0x_S24 x) (O : OB1 x) (hrf : oblX6 x 5 < oblX6 x 3)
    (hdp : oblX0 x 3 < oblX0 x 5) (hq : oblX2 x 5 ≤ oblX2 x 3) (hB2 : 0 < B2 x) :
    0 < ⟪x 0 - x 1, x 5 - x 3⟫ ∧ ⟪x 6 - x 1, x 5 - x 3⟫ < 0 := by
  obtain ⟨h1, h2, h3⟩ := O
  have hg : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (x_ne F (by decide))
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (x_ne F (by decide))
  have hY : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (x_ne F (by decide))
  have cs := real_inner_mul_inner_self_le (x 2 - x 1) (x 6 - x 1)
  have c1 : ⟪x 2 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ := real_inner_comm _ _
  have c2 : ⟪x 6 - x 1, x 0 - x 1⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have c3 : ⟪x 6 - x 1, x 2 - x 1⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := real_inner_comm _ _
  have eA : ⟪x 0 - x 1, x 5 - x 3⟫ = (oblX0 x 5 - oblX0 x 3) * ⟪x 0 - x 1, x 0 - x 1⟫ -
      (oblX2 x 3 - oblX2 x 5) * ⟪x 0 - x 1, x 2 - x 1⟫ - (oblX6 x 3 - oblX6 x 5) * ⟪x 0 - x 1, x 6 - x 1⟫ := by
    rw [T0_rep F]; simp only [inner_add_right, real_inner_smul_right]; ring
  have eB : B2 x = (oblX0 x 5 - oblX0 x 3) * ⟪x 0 - x 1, x 2 - x 1⟫ - (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 1, x 2 - x 1⟫ -
      (oblX6 x 3 - oblX6 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    unfold B2; rw [T0_rep F]; simp only [inner_add_right, real_inner_smul_right, c1]; ring
  have eC : ⟪x 6 - x 1, x 5 - x 3⟫ = (oblX0 x 5 - oblX0 x 3) * ⟪x 0 - x 1, x 6 - x 1⟫ -
      (oblX2 x 3 - oblX2 x 5) * ⟪x 2 - x 1, x 6 - x 1⟫ - (oblX6 x 3 - oblX6 x 5) * ⟪x 6 - x 1, x 6 - x 1⟫ := by
    rw [T0_rep F]; simp only [inner_add_right, real_inner_smul_right, c2, c3]; ring
  have := alg_u1 (α := oblX0 x 5 - oblX0 x 3) (δ := oblX2 x 3 - oblX2 x 5) (ε := oblX6 x 3 - oblX6 x 5)
    (by linarith) (by linarith) (by linarith) hg hX hY h1 h2 h3 cs (by rw [← eB]; exact hB2)
  rw [eA, eC]; exact this

/-- facet values at `T0 = x5 - x3` -/
private theorem nT0 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) : ⟪F.N k, x 5 - x 3⟫ = -⟪F.N k, x 3 - x 5⟫ := by
  rw [← inner_neg_right, neg_sub]

private theorem n4T (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : t < 1)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : ⟪F.N 4, x 5 - x 3⟫ < 0 := by
  rw [nT0]
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hx3]; module
  have h40 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [← F.hN, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have h50 : ⟪F.N 4, x 5 - x 0⟫ < 0 := by
    rw [← F.hN, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, h40]
  nlinarith only [ht, h50]

private theorem n5T (F : S0xFac 9 s0x_S24 x) (hdp : oblX0 x 3 < oblX0 x 5) : ⟪F.N 5, x 5 - x 3⟫ < 0 := by
  rw [nT0]; have := (Edge35.n5_pos_iff F).2 hdp; linarith

private theorem n0T (F : S0xFac 9 s0x_S24 x) (hrf : oblX6 x 5 < oblX6 x 3) : 0 < ⟪F.N 0, x 5 - x 3⟫ := by
  rw [nT0]; have := Edge35.n0_neg F hrf; linarith

private theorem n2T (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 2, x 5 - x 3⟫ := by
  rw [nT0]; have := Edge35.n2_neg F; linarith

private theorem n3T (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 5 - x 3⟫ = 0 := by
  rw [nT0, Edge35.n3_zero]; ring

private theorem n6T (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, x 5 - x 3⟫ = 0 := by
  rw [nT0, Edge35.n6_zero]; ring

private theorem n3d (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, -((x 5 - x 0) + (x 5 - x 2))⟫ < 0 := by
  rw [inner_neg_right, inner_add_right, ← F.hN, ← F.hN, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
  linarith [F.neg 3 2 (by decide)]

private theorem n6d (F : S0xFac 9 s0x_S24 x) : ⟪F.N 6, -((x 5 - x 0) + (x 5 - x 2))⟫ < 0 := by
  rw [inner_neg_right, inner_add_right, ← F.hN, ← F.hN, F.zero 6 5 (by decide), F.zero 6 2 (by decide)]
  linarith [F.neg 6 0 (by decide)]

theorem zl_of (b d e : ℝ³) {v w : Fin 7} (h : 0 < ⟪x w - x v, b⟫) : Zl100 x b d e v w :=
  DL.zl e (Or.inl (by rw [← inner_sub_left]; exact h))

private theorem zl_nonneg {b d e : ℝ³} {v w : Fin 7} (h : Zl100 x b d e v w) : 0 ≤ ⟪x w - x v, b⟫ := by
  have h' : 0 ≤ ⟪x w, b⟫ - ⟪x v, b⟫ := lexpos3_nonneg h
  rw [inner_sub_left]; exact h'

private theorem ip3P (u v w T : ℝ³) : ⟪u - w, T⟫ = ⟪u - v, T⟫ + ⟪v - w, T⟫ := by
  rw [← inner_add_left]; congr 1; abel

theorem part4b_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (ht1 : t < 1)
    (hrf : oblX6 x 5 < oblX6 x 3) (hdp : oblX0 x 3 < oblX0 x 5) (hB2 : 0 < B2 x)
    (hT : 0 < H5 x ∨ 0 < H6 x) : False := by
  have hLex : ¬ Gen.LexAny F := cr.2.1.1.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := cr.2.2.2.2.2.2.1
  obtain ⟨e, he, hxe⟩ := generic_e F
  set b : ℝ³ := x 5 - x 3 with hb
  set d : ℝ³ := -((x 5 - x 0) + (x 5 - x 2)) with hd
  apply hLex
  have htri : ∀ v w : Fin 7, v ≠ w → Zl100 x b d e v w ∨ Zl100 x b d e w v := by
    intro v w hvw
    have h := lexpos3_dich (a := ⟪x w, b⟫ - ⟪x v, b⟫) (b := ⟪x w, d⟫ - ⟪x v, d⟫) (c := ⟪x w, e⟫ - ⟪x v, e⟫)
      (by rw [← inner_sub_left]; exact hxe v w hvw)
    rcases h with h | h
    · left; exact h
    · right; unfold Zl100 zt LexLt3; simpa using h
  have hT' : Zl100 x b d e 2 5 ∨ Zl100 x b d e 0 5 := by
    rcases hT with h | h
    · right; apply zl_of; unfold H5 at h; rw [hb]; exact h
    · left; apply zl_of; unfold H6 at h; rw [hb]; exact h
  have p0 : LP F b d e 0 := Or.inl (n0T F hrf)
  have p2 : LP F b d e 2 := Or.inl (n2T F)
  have n3 : LN F b d e 3 := Or.inr ⟨by rw [hb, n3T]; simp, Or.inl (by have := n3d F; rw [hd]; linarith)⟩
  have n6 : LN F b d e 6 := Or.inr ⟨by rw [hb, n6T]; simp, Or.inl (by have := n6d F; rw [hd]; linarith)⟩
  have n5 : LN F b d e 5 := Or.inl (by have := n5T F hdp; rw [hb]; linarith)
  have n4 : LN F b d e 4 := Or.inl (by have := n4T F ht1 hx3; rw [hb]; linarith)
  have z12 : Zl100 x b d e 1 2 := zl_of b d e (by rw [hb]; exact hB2)
  rcases lexpos3_dich (he 1) with u1 | l1
  · -- facet 1 up: e <= q, rim 06125
    have hn1 : 0 ≤ ⟪F.N 1, b⟫ := lexpos3_nonneg u1
    have hq : oblX2 x 5 ≤ oblX2 x 3 := by
      by_contra hc
      have := (Edge35.n1_pos_iff F).2 (not_le.1 hc)
      rw [hb, nT0] at hn1; linarith
    obtain ⟨hA, hC⟩ := A0C6 F cr.1 hrf hdp hq hB2
    have z10 : Zl100 x b d e 1 0 := zl_of b d e (by rw [hb]; exact hA)
    have hA' : 0 < ⟪x 0 - x 1, b⟫ := hA
    have hC' : ⟪x 6 - x 1, b⟫ < 0 := hC
    have hB' : 0 < ⟪x 2 - x 1, b⟫ := hB2
    have e16 : ⟪x 1 - x 6, b⟫ = -⟪x 6 - x 1, b⟫ := by rw [← neg_sub, inner_neg_left]
    have e06 := ip3P (x 0) (x 1) (x 6) b
    have e26 := ip3P (x 2) (x 1) (x 6) b
    have z61 : Zl100 x b d e 6 1 := zl_of b d e (by linarith)
    have z60 : Zl100 x b d e 6 0 := zl_of b d e (by linarith)
    have z62 : Zl100 x b d e 6 2 := zl_of b d e (by linarith)
    have z10 : Zl100 x b d e 1 0 := zl_of b d e hA'
    have z65 : Zl100 x b d e 6 5 := by
      rcases hT with h | h
      · have := ip3P (x 5) (x 0) (x 6) b; apply zl_of; unfold H5 at h; rw [hb] at *; linarith
      · have := ip3P (x 5) (x 2) (x 6) b; apply zl_of; unfold H6 at h; rw [hb] at *; linarith
    have z15 : Zl100 x b d e 1 5 := by
      rcases hT with h | h
      · have := ip3P (x 5) (x 0) (x 1) b; apply zl_of; unfold H5 at h; rw [hb] at *; linarith
      · have := ip3P (x 5) (x 2) (x 1) b; apply zl_of; unfold H6 at h; rw [hb] at *; linarith
    have u1' : LP F b d e 1 := u1
    exact lexAny_core (k := 5) F b d e rm06125 (by norm_num) rm06125_inj _ _ rm06125_cyc
      (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
      (by intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide))
      [[(1,0)], [(2,0)], [(0,3), (3,0)], [(0,4), (4,0)], [(1,2)], [(1,3)], [(1,4)], [(2,3)], [(2,4)], [(3,4), (4,3)], [(3,4), (0,4)]]
      (by simp only [CnfP, AllP, AnyP]; exact ⟨z60, z10, htri 0 2 (by decide), htri 0 5 (by decide), z61, z62, z65, z12, z15, htri 2 5 (by decide), hT'⟩) rm06125_ok
  · have l1' : LN F b d e 1 := l1
    have hB' : 0 < ⟪x 2 - x 1, b⟫ := hB2
    have hU : ∀ t ∈ ({0, 2} : Finset (Fin 9)), LP F b d e t := by
      intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
    have hD : ∀ t ∈ ({1, 3, 5, 6} : Finset (Fin 9)), LN F b d e t := by
      intro t ht; fin_cases t <;> first | assumption | (exfalso; revert ht; decide)
    rcases htri 0 1 (by decide) with z01 | z10
    · exact lexAny_core (k := 4) F b d e rm0125 (by norm_num) rm0125_inj _ _ rm0125_cyc hU hD
        [[(0,1)], [(1,2)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,3), (3,1)], [(2,3), (3,2)], [(2,3), (0,3)]]
        (by simp only [CnfP, AllP, AnyP]; exact ⟨z01, z12, htri 0 2 (by decide), htri 0 5 (by decide), htri 1 5 (by decide), htri 2 5 (by decide), hT'⟩) rmNew_ok
    · have hA0 : 0 ≤ ⟪x 0 - x 1, b⟫ := zl_nonneg z10
      have z15 : Zl100 x b d e 1 5 := by
        rcases hT with h | h
        · have := ip3P (x 5) (x 0) (x 1) b; apply zl_of; unfold H5 at h; rw [hb] at *; linarith
        · have := ip3P (x 5) (x 2) (x 1) b; apply zl_of; unfold H6 at h; rw [hb] at *; linarith
      exact lexAny_core (k := 4) F b d e rm0125 (by norm_num) rm0125_inj _ _ rm0125_cyc hU hD
        [[(1,0)], [(0,2), (2,0)], [(0,3), (3,0)], [(1,2)], [(1,3)], [(2,3), (3,2)], [(2,3), (0,3)]]
        (by simp only [CnfP, AllP, AnyP]; exact ⟨z10, htri 0 2 (by decide), htri 0 5 (by decide), z12, z15, htri 2 5 (by decide), hT'⟩) rm0125_ok

theorem part4b (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (cr : CoreRestDomain x F s t) (ht1 : t < 1)
    (hrf : oblX6 x 5 < oblX6 x 3) (hdp : oblX0 x 3 < oblX0 x 5) (hB2 : 0 < B2 x) :
    H5 x ≤ 0 ∧ H6 x ≤ 0 :=
  ⟨not_lt.1 fun h => part4b_core F cr ht1 hrf hdp hB2 (Or.inl h),
   not_lt.1 fun h => part4b_core F cr ht1 hrf hdp hB2 (Or.inr h)⟩

end Minimality.LeafB.P4b
