module

public import Minimality.FaceTieBridge
public import Minimality.ResidueRows

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.FaceTieBridge

namespace Minimality.SeamGe

macro "memlin" : tactic => `(tactic| (simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; (repeat' apply And.intro) <;> linarith))

/-- 0. On the seam frame (`Facts`, third coordinate `Y i 2`): `c = Y 4 2 ≥ r = Y 3 2` forces `s < 1`. -/
theorem s_lt_one_of_ge {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Minimality.T24.ResidueRows.Facts Y s t)
    (h : Y 3 2 ≤ Y 4 2) : s < 1 := by
  have e := congrFun H.hx3 2
  have h0 : Y 0 2 = 0 := by rw [H.hY0]; rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0] at e
  have hc := H.p42
  have hf := H.p52
  have ht := H.ht
  by_contra hs
  push Not at hs
  nlinarith [mul_pos ht hf, mul_nonneg (sub_nonneg.2 hs) hc.le]

/-! ### Case A: view 04, `u = x 4 - x 0`, rim `1 2 3 4 6`; instances `3:2|146`, `3:12|46`, `2:3|146` -/

def IA1 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 0
  b := 2

theorem cyc_IA1 : S0xCycUD s0x_S24 IA1.c IA1.U IA1.Dn := by decide +kernel
theorem IA1_sh1 : InstShape IA1 3 {1, 4, 6} {2} := by
  have hv : (IA1.a - IA1.b).val = 3 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem IA1_sh2 : InstShape IA1 3 {2} {1, 4, 6} := by
  have hv : (IA1.a - IA1.b).val = 3 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def IA2 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 4
  b := 2

theorem cyc_IA2 : S0xCycUD s0x_S24 IA2.c IA2.U IA2.Dn := by decide +kernel
theorem IA2_sh1 : InstShape IA2 3 {4, 6} {1, 2} := by
  have hv : (IA2.a - IA2.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem IA2_sh2 : InstShape IA2 3 {1, 2} {4, 6} := by
  have hv : (IA2.a - IA2.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def IA3 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 2
  b := 1

theorem cyc_IA3 : S0xCycUD s0x_S24 IA3.c IA3.U IA3.Dn := by decide +kernel
theorem IA3_sh1 : InstShape IA3 2 {3} {1, 4, 6} := by
  have hv : (IA3.a - IA3.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem IA3_sh2 : InstShape IA3 2 {1, 4, 6} {3} := by
  have hv : (IA3.a - IA3.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem ppA1 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0)
    (h1 : 0 < det3 (x 2 - x 1) (x 4 - x 3) (x 4 - x 0))
    (h2 : 0 < det3 (x 2 - x 1) (x 6 - x 3) (x 4 - x 0)) :
    ParPairAt (fun i => x (IA1.c i)) (x 4 - x 0) IA1.a IA1.b := by
  have na : det3 (x 2 - x 1) (x 1 - x 3) (x 4 - x 0) = - det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 2 - x 1) (x 2 - x 3) (x 4 - x 0) = - det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 2 - x 1) (x 1 - x 3) (x 4 - x 0) * det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 2 - x 1) (x 2 - x 3) (x 4 - x 0) * det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0
    rw [na1]; nlinarith
  · exact absurd rfl hj
  · change det3 (x 2 - x 1) (x 4 - x 3) (x 4 - x 0) * det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · change det3 (x 2 - x 1) (x 6 - x 3) (x 4 - x 0) * det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h2 h0

theorem ppA2 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0)
    (h1 : 0 < det3 (x 1 - x 6) (x 2 - x 3) (x 4 - x 0))
    (h2 : 0 < det3 (x 1 - x 6) (x 4 - x 3) (x 4 - x 0)) :
    ParPairAt (fun i => x (IA2.c i)) (x 4 - x 0) IA2.a IA2.b := by
  have na : det3 (x 1 - x 6) (x 6 - x 3) (x 4 - x 0) = - det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 1 - x 6) (x 1 - x 3) (x 4 - x 0) = - det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 1 - x 6) (x 1 - x 3) (x 4 - x 0) * det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 1 - x 6) (x 2 - x 3) (x 4 - x 0) * det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · exact absurd rfl hj
  · change det3 (x 1 - x 6) (x 4 - x 3) (x 4 - x 0) * det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h2 h0
  · change det3 (x 1 - x 6) (x 6 - x 3) (x 4 - x 0) * det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0
    rw [na]; nlinarith

theorem ppA3 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0)
    (h1 : 0 < det3 (x 4 - x 3) (x 1 - x 2) (x 4 - x 0))
    (h2 : 0 < det3 (x 4 - x 3) (x 6 - x 2) (x 4 - x 0)) :
    ParPairAt (fun i => x (IA3.c i)) (x 4 - x 0) IA3.a IA3.b := by
  have na : det3 (x 4 - x 3) (x 3 - x 2) (x 4 - x 0) = - det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 4 - x 3) (x 4 - x 2) (x 4 - x 0) = - det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 3) (x 1 - x 2) (x 4 - x 0) * det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · exact absurd rfl hj
  · change det3 (x 4 - x 3) (x 3 - x 2) (x 4 - x 0) * det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 4 - x 3) (x 4 - x 2) (x 4 - x 0) * det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 4 - x 3) (x 6 - x 2) (x 4 - x 0) * det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0
    exact mul_neg_of_pos_of_neg h2 h0

theorem coverA {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (h_IA1 : IA1 ∈ T)
    (h_IA2 : IA2 ∈ T)
    (h_IA3 : IA3 ∈ T)
    (f34 : 0 < ⟪x 4 - x 3, u⟫)
    (f36 : 0 < ⟪x 6 - x 3, u⟫)
    (f14 : 0 < ⟪x 4 - x 1, u⟫)
    (f16 : 0 < ⟪x 6 - x 1, u⟫)
    (hc : 0 < ⟪x 1 - x 2, u⟫ ∨ 0 < ⟪x 3 - x 2, u⟫)
    : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n : ∀ a b : Fin 7, a ≠ b → ⟪x a, w⟫ ≠ ⟪x b, w⟫ := by
    intro a b hab h; apply hne a b hab; rw [inner_sub_left, h]; simp
  have g34 := g _ _ f34
  have g36 := g _ _ f36
  have g14 := g _ _ f14
  have g16 := g _ _ f16
  have hc' : ⟪x 2, w⟫ < ⟪x 1, w⟫ ∨ ⟪x 2, w⟫ < ⟪x 3, w⟫ := by
    rcases hc with h | h
    · exact Or.inl (g _ _ h)
    · exact Or.inr (g _ _ h)
  rcases hc' with hc' | hc' <;>
  rcases lt_or_gt_of_ne (n 2 3 (by decide)) with hp23 | hp23 <;>
  rcases lt_or_gt_of_ne (n 1 3 (by decide)) with hp13 | hp13 <;>
  first
    | (refine ⟨IA1, h_IA1, depthSepZ_of_shape IA1 IA1_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨IA1, h_IA1, depthSepZ_of_shape IA1 IA1_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨IA2, h_IA2, depthSepZ_of_shape IA2 IA2_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨IA2, h_IA2, depthSepZ_of_shape IA2 IA2_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨IA3, h_IA3, depthSepZ_of_shape IA3 IA3_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨IA3, h_IA3, depthSepZ_of_shape IA3 IA3_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (exfalso; linarith)

/-- Case A at view `04` (`u = x 4 - x 0`, edge `04 = D ∩ E`): instances `3:2|146`, `3:12|46`, `2:3|146`. Hypotheses: facings F up, G down, H up as determinant literals (A, B, C, I forced), nine ParPair literals, depth facts `3<4`, `3<6`, `1<4`, `1<6` and `2<1 ∨ 2<3` at `u`. -/
theorem isRupert_seamGeA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fF : det3 (x 2 - x 1) (x 6 - x 1) (x 4 - x 0) * det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1) < 0)
    (fG : 0 < det3 (x 3 - x 2) (x 5 - x 2) (x 4 - x 0) * det3 (x 3 - x 2) (x 5 - x 2) (x 0 - x 2))
    (fH : det3 (x 3 - x 2) (x 6 - x 2) (x 4 - x 0) * det3 (x 3 - x 2) (x 6 - x 2) (x 0 - x 2) < 0)
    (ppA1_h0 : det3 (x 2 - x 1) (x 3 - x 1) (x 4 - x 0) < 0)
    (ppA1_h1 : 0 < det3 (x 2 - x 1) (x 4 - x 3) (x 4 - x 0))
    (ppA1_h2 : 0 < det3 (x 2 - x 1) (x 6 - x 3) (x 4 - x 0))
    (ppA2_h0 : det3 (x 1 - x 6) (x 3 - x 6) (x 4 - x 0) < 0)
    (ppA2_h1 : 0 < det3 (x 1 - x 6) (x 2 - x 3) (x 4 - x 0))
    (ppA2_h2 : 0 < det3 (x 1 - x 6) (x 4 - x 3) (x 4 - x 0))
    (ppA3_h0 : det3 (x 4 - x 3) (x 2 - x 3) (x 4 - x 0) < 0)
    (ppA3_h1 : 0 < det3 (x 4 - x 3) (x 1 - x 2) (x 4 - x 0))
    (ppA3_h2 : 0 < det3 (x 4 - x 3) (x 6 - x 2) (x 4 - x 0))
    (f34 : 0 < ⟪x 4 - x 3, (x 4 - x 0)⟫)
    (f36 : 0 < ⟪x 6 - x 3, (x 4 - x 0)⟫)
    (f14 : 0 < ⟪x 4 - x 1, (x 4 - x 0)⟫)
    (f16 : 0 < ⟪x 6 - x 1, (x 4 - x 0)⟫)
    (hc : 0 < ⟪x 1 - x 2, (x 4 - x 0)⟫ ∨ 0 < ⟪x 3 - x 2, (x 4 - x 0)⟫)
    : IsRupert (Finset.univ.image x) := by
  have ufF := facing_up_of_det F (t := 5) (p := 1) (q := 2) (r := 6) (v := 0) (by decide) (by decide) (by decide) (by decide) _ fF
  have ufG := facing_down_of_det F (t := 6) (p := 2) (q := 3) (r := 5) (v := 0) (by decide) (by decide) (by decide) (by decide) _ fG
  have ufH := facing_up_of_det F (t := 7) (p := 2) (q := 3) (r := 6) (v := 0) (by decide) (by decide) (by decide) (by decide) _ fH
  have hU : ∀ t ∈ ({5, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, x 4 - x 0⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ufF
    · exact ufH
    · exact face_up_of_mem F (by decide) (by decide)
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)), t ≠ 3 → t ≠ 4 → ⟪F.N t, x 4 - x 0⟫ < 0 := by
    intro t ht h3 h4
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact face_down_of_mem F (by decide) (by decide)
    · exact face_down_of_mem F (by decide) (by decide)
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h3
    · exact absurd rfl h4
    · exact ufG
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 4) (p := 0)
    (J := 4) (v₁ := 1) (v₂ := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {IA1, IA2, IA3} (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cyc_IA1
    · exact cyc_IA2
    · exact cyc_IA3
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact ppA1 ppA1_h0 ppA1_h1 ppA1_h2
    · exact ppA2 ppA2_h0 ppA2_h1 ppA2_h2
    · exact ppA3 ppA3_h0 ppA3_h1 ppA3_h2
  · exact coverA (x := x) (x 4 - x 0) _ (by simp) (by simp) (by simp) f34 f36 f14 f16 hc

/-! ### Case E1: view 53, `u = x 3 - x 5` -/

/-- E1 (reuse): the landed `isRupert_seam53` (one instance `6:12|34`), from the four strict facts `1<6, 2<6, 6<3, 6<4`. -/
theorem isRupert_seamGeE1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f26 : 0 < ⟪x 6 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) :=
  isRupert_seam53 F fA fB fE fF c0 c1 c2 f16 f26 f63 f64

theorem I53_sh1 : InstShape I53 6 {1, 2} {3, 4} := by
  have hv : (I53.a - I53.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem I53_sh2 : InstShape I53 6 {3, 4} {1, 2} := by
  have hv : (I53.a - I53.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def JE2 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 3
  b := 1

theorem cyc_JE2 : S0xCycUD s0x_S24 JE2.c JE2.U JE2.Dn := by decide +kernel
theorem JE2_sh1 : InstShape JE2 2 {3, 4} {1, 6} := by
  have hv : (JE2.a - JE2.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem JE2_sh2 : InstShape JE2 2 {1, 6} {3, 4} := by
  have hv : (JE2.a - JE2.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def JE3 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 2
  b := 1

theorem cyc_JE3 : S0xCycUD s0x_S24 JE3.c JE3.U JE3.Dn := by decide +kernel
theorem JE3_sh1 : InstShape JE3 2 {3} {1, 4, 6} := by
  have hv : (JE3.a - JE3.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem JE3_sh2 : InstShape JE3 2 {1, 4, 6} {3} := by
  have hv : (JE3.a - JE3.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem ppE2 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (h1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (h2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5)) :
    ParPairAt (fun i => x (JE2.c i)) (x 3 - x 5) JE2.a JE2.b := by
  have na : det3 (x 6 - x 4) (x 4 - x 2) (x 3 - x 5) = - det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 6 - x 4) (x 6 - x 2) (x 3 - x 5) = - det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · exact absurd rfl hj
  · change det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h2 h0
  · change det3 (x 6 - x 4) (x 4 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    rw [na]; nlinarith
  · change det3 (x 6 - x 4) (x 6 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    rw [na1]; nlinarith

theorem ppE3 {x : Fin 7 → ℝ³}
    (h0 : det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0)
    (h1 : 0 < det3 (x 4 - x 3) (x 1 - x 2) (x 3 - x 5))
    (h2 : 0 < det3 (x 4 - x 3) (x 6 - x 2) (x 3 - x 5)) :
    ParPairAt (fun i => x (JE3.c i)) (x 3 - x 5) JE3.a JE3.b := by
  have na : det3 (x 4 - x 3) (x 3 - x 2) (x 3 - x 5) = - det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 4 - x 3) (x 4 - x 2) (x 3 - x 5) = - det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 3) (x 1 - x 2) (x 3 - x 5) * det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h1 h0
  · exact absurd rfl hj
  · change det3 (x 4 - x 3) (x 3 - x 2) (x 3 - x 5) * det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0
    rw [na]; nlinarith
  · change det3 (x 4 - x 3) (x 4 - x 2) (x 3 - x 5) * det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0
    rw [na1]; nlinarith
  · change det3 (x 4 - x 3) (x 6 - x 2) (x 3 - x 5) * det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg h2 h0

theorem coverE1 {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (h_I53 : I53 ∈ T)
    (h_JE2 : JE2 ∈ T)
    (h_JE3 : JE3 ∈ T)
    (f63 : 0 < ⟪x 3 - x 6, u⟫)
    (f64 : 0 < ⟪x 4 - x 6, u⟫)
    (f13 : 0 < ⟪x 3 - x 1, u⟫)
    (f23 : 0 < ⟪x 3 - x 2, u⟫)
    (hc : 0 < ⟪x 6 - x 1, u⟫ ∨ 0 < ⟪x 2 - x 1, u⟫)
    : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n : ∀ a b : Fin 7, a ≠ b → ⟪x a, w⟫ ≠ ⟪x b, w⟫ := by
    intro a b hab h; apply hne a b hab; rw [inner_sub_left, h]; simp
  have g63 := g _ _ f63
  have g64 := g _ _ f64
  have g13 := g _ _ f13
  have g23 := g _ _ f23
  have hc' : ⟪x 1, w⟫ < ⟪x 6, w⟫ ∨ ⟪x 1, w⟫ < ⟪x 2, w⟫ := by
    rcases hc with h | h
    · exact Or.inl (g _ _ h)
    · exact Or.inr (g _ _ h)
  rcases hc' with hc' | hc' <;>
  rcases lt_or_gt_of_ne (n 2 6 (by decide)) with hp26 | hp26 <;>
  rcases lt_or_gt_of_ne (n 1 6 (by decide)) with hp16 | hp16 <;>
  rcases lt_or_gt_of_ne (n 2 4 (by decide)) with hp24 | hp24 <;>
  first
    | (refine ⟨I53, h_I53, depthSepZ_of_shape I53 I53_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨I53, h_I53, depthSepZ_of_shape I53 I53_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨JE2, h_JE2, depthSepZ_of_shape JE2 JE2_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨JE2, h_JE2, depthSepZ_of_shape JE2 JE2_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨JE3, h_JE3, depthSepZ_of_shape JE3 JE3_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨JE3, h_JE3, depthSepZ_of_shape JE3 JE3_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (exfalso; linarith)

/-- E1, three instances `6:12|34`, `2:16|34`, `2:146|3` at view 53: facts `6<3, 6<4, 1<3, 2<3` and `1<6 ∨ 1<2`
(`1<6 ∨ 1<2` holds on 94 of the 122 sampled non-empty E1 shapes; the other 28 need the closed-chain refinement). -/
theorem isRupert_seamGeE1x {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (ppE2_h0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (ppE2_h1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (ppE2_h2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5))
    (ppE3_h0 : det3 (x 4 - x 3) (x 2 - x 3) (x 3 - x 5) < 0)
    (ppE3_h1 : 0 < det3 (x 4 - x 3) (x 1 - x 2) (x 3 - x 5))
    (ppE3_h2 : 0 < det3 (x 4 - x 3) (x 6 - x 2) (x 3 - x 5))
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫)
    (f13 : 0 < ⟪x 3 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (hc : 0 < ⟪x 6 - x 1, x 3 - x 5⟫ ∨ 0 < ⟪x 2 - x 1, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  have hU : ∀ t ∈ ({5, 7, 8} : Finset (Fin 9)), 0 < ⟪F.N t, x 3 - x 5⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact fF
    · exact face_up_of_mem F (by decide) (by decide)
    · exact face_up_of_mem F (by decide) (by decide)
  have hD : ∀ t ∈ ({0, 1, 2, 3, 4, 6} : Finset (Fin 9)), t ≠ 3 → t ≠ 6 →
      ⟪F.N t, x 3 - x 5⟫ < 0 := by
    intro t ht h3 h6
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact fA
    · exact fB
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h3
    · exact fE
    · exact absurd rfl h6
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 6) (p := 5)
    (J := 3) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {I53, JE2, JE3} (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cyc53
    · exact cyc_JE2
    · exact cyc_JE3
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact pp53 c0 c1 c2
    · exact ppE2 ppE2_h0 ppE2_h1 ppE2_h2
    · exact ppE3 ppE3_h0 ppE3_h1 ppE3_h2
  · exact coverE1 (x := x) (x 3 - x 5) _ (by simp) (by simp) (by simp) f63 f64 f13 f23 hc

/-! ### Case E0: face-circle view 03+, `u = x 3 - x 0`, `D = 0345` edge-on, tilted up; F = 126 down: rim `0 5 2 6 4` -/

def EI2 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 2
  b := 1

theorem cyc_EI2 : S0xCycUD s0x_S24 EI2.c EI2.U EI2.Dn := by decide +kernel
theorem EI2_sh1 : InstShape EI2 5 {2} {0, 4, 6} := by
  have hv : (EI2.a - EI2.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EI2_sh2 : InstShape EI2 5 {0, 4, 6} {2} := by
  have hv : (EI2.a - EI2.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def EI4 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 4
  b := 2

theorem cyc_EI4 : S0xCycUD s0x_S24 EI4.c EI4.U EI4.Dn := by decide +kernel
theorem EI4_sh1 : InstShape EI4 2 {4, 6} {0, 5} := by
  have hv : (EI4.a - EI4.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EI4_sh2 : InstShape EI4 2 {0, 5} {4, 6} := by
  have hv : (EI4.a - EI4.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def EIa1 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 1
  b := 4

theorem cyc_EIa1 : S0xCycUD s0x_S24 EIa1.c EIa1.U EIa1.Dn := by decide +kernel
theorem EIa1_sh1 : InstShape EIa1 4 {0, 5} {2, 6} := by
  have hv : (EIa1.a - EIa1.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EIa1_sh2 : InstShape EIa1 4 {2, 6} {0, 5} := by
  have hv : (EIa1.a - EIa1.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def EIa3 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 3
  b := 1

theorem cyc_EIa3 : S0xCycUD s0x_S24 EIa3.c EIa3.U EIa3.Dn := by decide +kernel
theorem EIa3_sh1 : InstShape EIa3 5 {2, 6} {0, 4} := by
  have hv : (EIa3.a - EIa3.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EIa3_sh2 : InstShape EIa3 5 {0, 4} {2, 6} := by
  have hv : (EIa3.a - EIa3.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def EIb1 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 1
  b := 3

theorem cyc_EIb1 : S0xCycUD s0x_S24 EIb1.c EIb1.U EIb1.Dn := by decide +kernel
theorem EIb1_sh1 : InstShape EIb1 6 {0, 4, 5} {2} := by
  have hv : (EIb1.a - EIb1.b).val = 3 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EIb1_sh2 : InstShape EIb1 6 {2} {0, 4, 5} := by
  have hv : (EIb1.a - EIb1.b).val = 3 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

def EIb3 : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 5, 2, 6, 4]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {3, 6, 7, 8}
  Dn := {0, 1, 2, 4, 5}
  a := 3
  b := 2

theorem cyc_EIb3 : S0xCycUD s0x_S24 EIb3.c EIb3.U EIb3.Dn := by decide +kernel
theorem EIb3_sh1 : InstShape EIb3 2 {6} {0, 4, 5} := by
  have hv : (EIb3.a - EIb3.b).val = 1 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem EIb3_sh2 : InstShape EIb3 2 {0, 4, 5} {6} := by
  have hv : (EIb3.a - EIb3.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem pp0_a_EI2 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0))
    (h1 : det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) < 0)
    (h2 : det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EI2.c i)) (x 3 - x 0) EI2.a EI2.b := by
  have na : det3 (x 6 - x 2) (x 2 - x 5) (x 3 - x 0) = - det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 6 - x 2) (x 6 - x 5) (x 3 - x 0) = - det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 6 - x 2) (x 2 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 6 - x 2) (x 6 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0

theorem pp0_a_EI4 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0))
    (h1 : det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) < 0)
    (h2 : det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EI4.c i)) (x 3 - x 0) EI4.a EI4.b := by
  have na : det3 (x 0 - x 4) (x 4 - x 2) (x 3 - x 0) = - det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 0 - x 4) (x 0 - x 2) (x 3 - x 0) = - det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 0 - x 4) (x 0 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · change det3 (x 0 - x 4) (x 4 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    rw [na]; nlinarith

theorem pp0_a_EIa1 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0))
    (h1 : det3 (x 2 - x 5) (x 0 - x 4) (x 3 - x 0) < 0)
    (h2 : det3 (x 2 - x 5) (x 6 - x 4) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EIa1.c i)) (x 3 - x 0) EIa1.a EIa1.b := by
  have na : det3 (x 2 - x 5) (x 5 - x 4) (x 3 - x 0) = - det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 2 - x 5) (x 2 - x 4) (x 3 - x 0) = - det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 2 - x 5) (x 0 - x 4) (x 3 - x 0) * det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · change det3 (x 2 - x 5) (x 5 - x 4) (x 3 - x 0) * det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 2 - x 5) (x 2 - x 4) (x 3 - x 0) * det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 2 - x 5) (x 6 - x 4) (x 3 - x 0) * det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · exact absurd rfl hj

theorem pp0_a_EIa3 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0))
    (h1 : det3 (x 4 - x 6) (x 0 - x 5) (x 3 - x 0) < 0)
    (h2 : det3 (x 4 - x 6) (x 2 - x 5) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EIa3.c i)) (x 3 - x 0) EIa3.a EIa3.b := by
  have na : det3 (x 4 - x 6) (x 6 - x 5) (x 3 - x 0) = - det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 4 - x 6) (x 4 - x 5) (x 3 - x 0) = - det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 6) (x 0 - x 5) (x 3 - x 0) * det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 4 - x 6) (x 2 - x 5) (x 3 - x 0) * det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · change det3 (x 4 - x 6) (x 6 - x 5) (x 3 - x 0) * det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 4 - x 6) (x 4 - x 5) (x 3 - x 0) * det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0) < 0
    rw [na1]; nlinarith

theorem coverE0a {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (h_EI2 : EI2 ∈ T)
    (h_EI4 : EI4 ∈ T)
    (h_EIa1 : EIa1 ∈ T)
    (h_EIa3 : EIa3 ∈ T)
    (f02 : 0 < ⟪x 2 - x 0, u⟫)
    (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f05 : 0 < ⟪x 5 - x 0, u⟫)
    (f06 : 0 < ⟪x 6 - x 0, u⟫)
    (f46 : 0 < ⟪x 6 - x 4, u⟫)
    (f52 : 0 < ⟪x 2 - x 5, u⟫)
    : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n : ∀ a b : Fin 7, a ≠ b → ⟪x a, w⟫ ≠ ⟪x b, w⟫ := by
    intro a b hab h; apply hne a b hab; rw [inner_sub_left, h]; simp
  have g02 := g _ _ f02
  have g04 := g _ _ f04
  have g05 := g _ _ f05
  have g06 := g _ _ f06
  have g46 := g _ _ f46
  have g52 := g _ _ f52
  rcases lt_or_gt_of_ne (n 2 4 (by decide)) with hp24 | hp24 <;>
  rcases lt_or_gt_of_ne (n 2 6 (by decide)) with hp26 | hp26 <;>
  rcases lt_or_gt_of_ne (n 4 5 (by decide)) with hp45 | hp45 <;>
  rcases lt_or_gt_of_ne (n 5 6 (by decide)) with hp56 | hp56 <;>
  rcases lt_or_gt_of_ne (n 2 5 (by decide)) with hp25 | hp25 <;>
  rcases lt_or_gt_of_ne (n 4 6 (by decide)) with hp46 | hp46 <;>
  first
    | (refine ⟨EI2, h_EI2, depthSepZ_of_shape EI2 EI2_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI2, h_EI2, depthSepZ_of_shape EI2 EI2_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI4, h_EI4, depthSepZ_of_shape EI4 EI4_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI4, h_EI4, depthSepZ_of_shape EI4 EI4_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIa1, h_EIa1, depthSepZ_of_shape EIa1 EIa1_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIa1, h_EIa1, depthSepZ_of_shape EIa1 EIa1_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIa3, h_EIa3, depthSepZ_of_shape EIa3 EIa3_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIa3, h_EIa3, depthSepZ_of_shape EIa3 EIa3_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (exfalso; linarith)

/-- E0 (facet F = 126 down at u), ParPair group a: instances EI2, EI4, EIa1, EIa3 at the face-circle view 03+. -/
theorem isRupert_seamGeE0a {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fF : 0 < det3 (x 2 - x 1) (x 6 - x 1) (x 3 - x 0) * det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1))
    (pp0_a_EI2_h0 : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0))
    (pp0_a_EI2_h1 : det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) < 0)
    (pp0_a_EI2_h2 : det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) < 0)
    (pp0_a_EI4_h0 : 0 < det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0))
    (pp0_a_EI4_h1 : det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) < 0)
    (pp0_a_EI4_h2 : det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) < 0)
    (pp0_a_EIa1_h0 : 0 < det3 (x 2 - x 5) (x 4 - x 5) (x 3 - x 0))
    (pp0_a_EIa1_h1 : det3 (x 2 - x 5) (x 0 - x 4) (x 3 - x 0) < 0)
    (pp0_a_EIa1_h2 : det3 (x 2 - x 5) (x 6 - x 4) (x 3 - x 0) < 0)
    (pp0_a_EIa3_h0 : 0 < det3 (x 4 - x 6) (x 5 - x 6) (x 3 - x 0))
    (pp0_a_EIa3_h1 : det3 (x 4 - x 6) (x 0 - x 5) (x 3 - x 0) < 0)
    (pp0_a_EIa3_h2 : det3 (x 4 - x 6) (x 2 - x 5) (x 3 - x 0) < 0)
    (f02 : 0 < ⟪x 2 - x 0, (x 3 - x 0)⟫)
    (f04 : 0 < ⟪x 4 - x 0, (x 3 - x 0)⟫)
    (f05 : 0 < ⟪x 5 - x 0, (x 3 - x 0)⟫)
    (f06 : 0 < ⟪x 6 - x 0, (x 3 - x 0)⟫)
    (f46 : 0 < ⟪x 6 - x 4, (x 3 - x 0)⟫)
    (f52 : 0 < ⟪x 2 - x 5, (x 3 - x 0)⟫)
    : IsRupert (Finset.univ.image x) := by
  have dF : ⟪F.N 5, x 3 - x 0⟫ < 0 := facing_down_of_det F (t := 5) (p := 1) (q := 2) (r := 6) (v := 0) (by decide) (by decide) (by decide) (by decide) _ fF
  have hDu : ⟪F.N 3, x 3 - x 0⟫ = 0 := by
    have h1 := F.zero 3 3 (by decide); have h2 := F.zero 3 0 (by decide)
    rw [F.inner_sub]; linarith
  have hU : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), (true = true ∧ t = 3) ∨ 0 < ⟪F.N t, x 3 - x 0⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
  have hD : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), (true = false ∧ t = 3) ∨ ⟪F.N t, x 3 - x 0⟫ < 0 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr dF
  refine isRupert_faceView_closedTie F (EdgeViewLink.inj_of_fac24 F) (D := 3) (p := 0) (v := 1)
    (by decide) (by decide) hDu true {EI2, EI4, EIa1, EIa3} ((((Set.finite_singleton _).insert _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact cyc_EI2
    · exact cyc_EI4
    · exact cyc_EIa1
    · exact cyc_EIa3
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact pp0_a_EI2 pp0_a_EI2_h0 pp0_a_EI2_h1 pp0_a_EI2_h2
    · exact pp0_a_EI4 pp0_a_EI4_h0 pp0_a_EI4_h1 pp0_a_EI4_h2
    · exact pp0_a_EIa1 pp0_a_EIa1_h0 pp0_a_EIa1_h1 pp0_a_EIa1_h2
    · exact pp0_a_EIa3 pp0_a_EIa3_h0 pp0_a_EIa3_h1 pp0_a_EIa3_h2
  · exact coverE0a (x := x) (x 3 - x 0) _ (by simp) (by simp) (by simp) (by simp) f02 f04 f05 f06 f46 f52

theorem pp0_b_EI2 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0))
    (h1 : det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) < 0)
    (h2 : det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EI2.c i)) (x 3 - x 0) EI2.a EI2.b := by
  have na : det3 (x 6 - x 2) (x 2 - x 5) (x 3 - x 0) = - det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 6 - x 2) (x 6 - x 5) (x 3 - x 0) = - det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 6 - x 2) (x 2 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 6 - x 2) (x 6 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) * det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0

theorem pp0_b_EI4 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0))
    (h1 : det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) < 0)
    (h2 : det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EI4.c i)) (x 3 - x 0) EI4.a EI4.b := by
  have na : det3 (x 0 - x 4) (x 4 - x 2) (x 3 - x 0) = - det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 0 - x 4) (x 0 - x 2) (x 3 - x 0) = - det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 0 - x 4) (x 0 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · change det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · change det3 (x 0 - x 4) (x 4 - x 2) (x 3 - x 0) * det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0) < 0
    rw [na]; nlinarith

theorem pp0_b_EIb1 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0))
    (h1 : det3 (x 2 - x 5) (x 0 - x 6) (x 3 - x 0) < 0)
    (h2 : det3 (x 2 - x 5) (x 4 - x 6) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EIb1.c i)) (x 3 - x 0) EIb1.a EIb1.b := by
  have na : det3 (x 2 - x 5) (x 5 - x 6) (x 3 - x 0) = - det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 2 - x 5) (x 2 - x 6) (x 3 - x 0) = - det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 2 - x 5) (x 0 - x 6) (x 3 - x 0) * det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · change det3 (x 2 - x 5) (x 5 - x 6) (x 3 - x 0) * det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 2 - x 5) (x 2 - x 6) (x 3 - x 0) * det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) < 0
    rw [na1]; nlinarith
  · exact absurd rfl hj
  · change det3 (x 2 - x 5) (x 4 - x 6) (x 3 - x 0) * det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0

theorem pp0_b_EIb3 {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0))
    (h1 : det3 (x 4 - x 6) (x 0 - x 2) (x 3 - x 0) < 0)
    (h2 : det3 (x 4 - x 6) (x 5 - x 2) (x 3 - x 0) < 0) :
    ParPairAt (fun i => x (EIb3.c i)) (x 3 - x 0) EIb3.a EIb3.b := by
  have na : det3 (x 4 - x 6) (x 6 - x 2) (x 3 - x 0) = - det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have na1 : det3 (x 4 - x 6) (x 4 - x 2) (x 3 - x 0) = - det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 6) (x 0 - x 2) (x 3 - x 0) * det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · change det3 (x 4 - x 6) (x 5 - x 2) (x 3 - x 0) * det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · exact absurd rfl hj
  · change det3 (x 4 - x 6) (x 6 - x 2) (x 3 - x 0) * det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) < 0
    rw [na]; nlinarith
  · change det3 (x 4 - x 6) (x 4 - x 2) (x 3 - x 0) * det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0) < 0
    rw [na1]; nlinarith

theorem coverE0b {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst 9 7 s0x_S24))
    (h_EI2 : EI2 ∈ T)
    (h_EI4 : EI4 ∈ T)
    (h_EIb1 : EIb1 ∈ T)
    (h_EIb3 : EIb3 ∈ T)
    (f02 : 0 < ⟪x 2 - x 0, u⟫)
    (f04 : 0 < ⟪x 4 - x 0, u⟫)
    (f05 : 0 < ⟪x 5 - x 0, u⟫)
    (f06 : 0 < ⟪x 6 - x 0, u⟫)
    (f46 : 0 < ⟪x 6 - x 4, u⟫)
    (f52 : 0 < ⟪x 2 - x 5, u⟫)
    : ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n : ∀ a b : Fin 7, a ≠ b → ⟪x a, w⟫ ≠ ⟪x b, w⟫ := by
    intro a b hab h; apply hne a b hab; rw [inner_sub_left, h]; simp
  have g02 := g _ _ f02
  have g04 := g _ _ f04
  have g05 := g _ _ f05
  have g06 := g _ _ f06
  have g46 := g _ _ f46
  have g52 := g _ _ f52
  rcases lt_or_gt_of_ne (n 2 4 (by decide)) with hp24 | hp24 <;>
  rcases lt_or_gt_of_ne (n 2 6 (by decide)) with hp26 | hp26 <;>
  rcases lt_or_gt_of_ne (n 4 5 (by decide)) with hp45 | hp45 <;>
  rcases lt_or_gt_of_ne (n 5 6 (by decide)) with hp56 | hp56 <;>
  rcases lt_or_gt_of_ne (n 2 5 (by decide)) with hp25 | hp25 <;>
  rcases lt_or_gt_of_ne (n 4 6 (by decide)) with hp46 | hp46 <;>
  first
    | (refine ⟨EI2, h_EI2, depthSepZ_of_shape EI2 EI2_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI2, h_EI2, depthSepZ_of_shape EI2 EI2_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI4, h_EI4, depthSepZ_of_shape EI4 EI4_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EI4, h_EI4, depthSepZ_of_shape EI4 EI4_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIb1, h_EIb1, depthSepZ_of_shape EIb1 EIb1_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIb1, h_EIb1, depthSepZ_of_shape EIb1 EIb1_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIb3, h_EIb3, depthSepZ_of_shape EIb3 EIb3_sh1 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (refine ⟨EIb3, h_EIb3, depthSepZ_of_shape EIb3 EIb3_sh2 (fun v => ⟪x v, w⟫) ?_ ?_⟩ <;> memlin)
    | (exfalso; linarith)

/-- E0 (facet F = 126 down at u), ParPair group b: instances EI2, EI4, EIb1, EIb3 at the face-circle view 03+. -/
theorem isRupert_seamGeE0b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fF : 0 < det3 (x 2 - x 1) (x 6 - x 1) (x 3 - x 0) * det3 (x 2 - x 1) (x 6 - x 1) (x 0 - x 1))
    (pp0_b_EI2_h0 : 0 < det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 0))
    (pp0_b_EI2_h1 : det3 (x 6 - x 2) (x 0 - x 5) (x 3 - x 0) < 0)
    (pp0_b_EI2_h2 : det3 (x 6 - x 2) (x 4 - x 5) (x 3 - x 0) < 0)
    (pp0_b_EI4_h0 : 0 < det3 (x 0 - x 4) (x 2 - x 4) (x 3 - x 0))
    (pp0_b_EI4_h1 : det3 (x 0 - x 4) (x 5 - x 2) (x 3 - x 0) < 0)
    (pp0_b_EI4_h2 : det3 (x 0 - x 4) (x 6 - x 2) (x 3 - x 0) < 0)
    (pp0_b_EIb1_h0 : 0 < det3 (x 2 - x 5) (x 6 - x 5) (x 3 - x 0))
    (pp0_b_EIb1_h1 : det3 (x 2 - x 5) (x 0 - x 6) (x 3 - x 0) < 0)
    (pp0_b_EIb1_h2 : det3 (x 2 - x 5) (x 4 - x 6) (x 3 - x 0) < 0)
    (pp0_b_EIb3_h0 : 0 < det3 (x 4 - x 6) (x 2 - x 6) (x 3 - x 0))
    (pp0_b_EIb3_h1 : det3 (x 4 - x 6) (x 0 - x 2) (x 3 - x 0) < 0)
    (pp0_b_EIb3_h2 : det3 (x 4 - x 6) (x 5 - x 2) (x 3 - x 0) < 0)
    (f02 : 0 < ⟪x 2 - x 0, (x 3 - x 0)⟫)
    (f04 : 0 < ⟪x 4 - x 0, (x 3 - x 0)⟫)
    (f05 : 0 < ⟪x 5 - x 0, (x 3 - x 0)⟫)
    (f06 : 0 < ⟪x 6 - x 0, (x 3 - x 0)⟫)
    (f46 : 0 < ⟪x 6 - x 4, (x 3 - x 0)⟫)
    (f52 : 0 < ⟪x 2 - x 5, (x 3 - x 0)⟫)
    : IsRupert (Finset.univ.image x) := by
  have dF : ⟪F.N 5, x 3 - x 0⟫ < 0 := facing_down_of_det F (t := 5) (p := 1) (q := 2) (r := 6) (v := 0) (by decide) (by decide) (by decide) (by decide) _ fF
  have hDu : ⟪F.N 3, x 3 - x 0⟫ = 0 := by
    have h1 := F.zero 3 3 (by decide); have h2 := F.zero 3 0 (by decide)
    rw [F.inner_sub]; linarith
  have hU : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), (true = true ∧ t = 3) ∨ 0 < ⟪F.N t, x 3 - x 0⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    · exact Or.inr (face_up_of_mem F (by decide) (by decide))
  have hD : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), (true = false ∧ t = 3) ∨ ⟪F.N t, x 3 - x 0⟫ < 0 := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    · exact Or.inr dF
  refine isRupert_faceView_closedTie F (EdgeViewLink.inj_of_fac24 F) (D := 3) (p := 0) (v := 1)
    (by decide) (by decide) hDu true {EI2, EI4, EIb1, EIb3} ((((Set.finite_singleton _).insert _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact cyc_EI2
    · exact cyc_EI4
    · exact cyc_EIb1
    · exact cyc_EIb3
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl | rfl
    · exact pp0_b_EI2 pp0_b_EI2_h0 pp0_b_EI2_h1 pp0_b_EI2_h2
    · exact pp0_b_EI4 pp0_b_EI4_h0 pp0_b_EI4_h1 pp0_b_EI4_h2
    · exact pp0_b_EIb1 pp0_b_EIb1_h0 pp0_b_EIb1_h1 pp0_b_EIb1_h2
    · exact pp0_b_EIb3 pp0_b_EIb3_h0 pp0_b_EIb3_h1 pp0_b_EIb3_h2
  · exact coverE0b (x := x) (x 3 - x 0) _ (by simp) (by simp) (by simp) (by simp) f02 f04 f05 f06 f46 f52

/-- General form of lemma 0: only `Y 0 = (1,0,0)`, the `hx3` relation, `t > 0` and the positivity of the
third coordinates of `Y 4`, `Y 5` are used. -/
theorem s_lt_one_of_ge_gen {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (hY0 : Y 0 = ![1, 0, 0])
    (hx3 : Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0)) (ht : 0 < t) (p42 : 0 < Y 4 2)
    (p52 : 0 < Y 5 2) (h : Y 3 2 ≤ Y 4 2) : s < 1 := by
  have e := congrFun hx3 2
  have h0 : Y 0 2 = 0 := by rw [hY0]; rfl
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0] at e
  by_contra hs
  push Not at hs
  nlinarith [mul_pos ht p52, mul_nonneg (sub_nonneg.2 hs) p42.le]

/-- Satisfiability of lemma 0's hypotheses with `c = 11/8 ≥ r = 69/80` (`s = 1/2`, `t = 7/5`). -/
example : ∃ (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ), Y 0 = ![1, 0, 0] ∧
    Y 3 - Y 0 = s • (Y 4 - Y 0) + t • (Y 5 - Y 0) ∧ 0 < t ∧ 0 < Y 4 2 ∧ 0 < Y 5 2 ∧
    Y 3 2 ≤ Y 4 2 ∧ s < 1 := by
  refine ⟨![![1, 0, 0], ![0, 0, 0], ![0, 1, 0], ![89/80, 89/80, 69/80], ![7/8, 1/8, 11/8],
    ![9/8, 3/4, 1/8], ![0, 0, 1]], 1/2, 7/5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · funext i; fin_cases i <;> simp <;> norm_num
  all_goals norm_num

/-! ### Satisfiability at an explicit shape: frame coordinates `y` (`x1 = 0, x0 = e1, x2 = e2, x6 = e3`,
`x3 = x0 + 1/2 (x4 - x0) + 7/5 (x5 - x0)`, `c = 11/8 ≥ r = 69/80`), embedded by a rational lower-triangular map. -/

noncomputable def xs : Fin 7 → ℝ³ :=
  ![!₂[5/4, -1/2, -1/4], !₂[0, 0, 0], !₂[0, 3/2, 1/4], !₂[89/64, 89/80, 69/80], !₂[35/32, -1/4, 19/16], !₂[45/32, 9/16, 1/32], !₂[0, 0, 1]]

noncomputable def Ns : Fin 9 → ℝ³ :=
  ![!₂[-4, 5, -30], !₂[-2, -5, 0], !₂[4, 55, -210], !₂[10444, -1925, 1470], !₂[-52, -205, 30], !₂[-3, 0, 0], !₂[6748, 11935, -7770], !₂[-804, 1335, 2670], !₂[-892, 2105, 8010]]

noncomputable def cs : Fin 9 → ℝ := ![0, 0, 30, 13650, 30, 0, 15960, 2670, 8010]

noncomputable def Fs : S0xFac 9 s0x_S24 xs where
  f t y := ⟪Ns t, y⟫ - cs t
  N := Ns
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, Ns, xs, cs] <;> norm_num)
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (simp [SeamInst.inner3, Ns, xs, cs] <;> norm_num)

theorem sat_A : IsRupert (Finset.univ.image xs) := by
  apply isRupert_seamGeA Fs <;> simp only [Fs, Ns, xs, cs, SeamInst.inner3, det3_expand, PiLp.sub_apply] <;> norm_num

theorem sat_E1 : IsRupert (Finset.univ.image xs) := by
  apply isRupert_seamGeE1x Fs <;> simp only [Fs, Ns, xs, cs, SeamInst.inner3, det3_expand, PiLp.sub_apply] <;> norm_num

theorem sat_E0a : IsRupert (Finset.univ.image xs) := by
  apply isRupert_seamGeE0a Fs <;> simp only [Fs, Ns, xs, cs, SeamInst.inner3, det3_expand, PiLp.sub_apply] <;> norm_num

end Minimality.SeamGe
