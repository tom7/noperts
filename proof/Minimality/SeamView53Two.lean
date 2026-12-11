module

public import Minimality.SeamInstances

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst

namespace Minimality.Seam330

/-- Second instance at view 53: same rim and facet sets as `I53`, corner `2` (index 1), pair edge `4 6`
(`a = 3`, so `a + 1 = 4`), arcs `{3,4}` above and `{6,1}` below. -/
def I6k : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![1, 2, 3, 4, 6]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {5, 7, 8}
  Dn := {0, 1, 2, 3, 4, 6}
  a := 3
  b := 1

theorem cyc6 : S0xCycUD s0x_S24 I6k.c I6k.U I6k.Dn := by decide +kernel

theorem shape6 : InstShape I6k 2 {1, 6} {3, 4} := by
  have hv : (I6k.a - I6k.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

/-- ParPair literals for `I6k` (edge `x6 - x4`, corner `x2`).  These are NOT implied by `c0 c1 c2` of `I53`. -/
theorem pp6 {x : Fin 7 → ℝ³}
    (d0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (d1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (d2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5)) :
    ParPairAt (fun i => x (I6k.c i)) (x 3 - x 5) I6k.a I6k.b := by
  have n3 : det3 (x 6 - x 4) (x 4 - x 2) (x 3 - x 5) = - det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n4 : det3 (x 6 - x 4) (x 6 - x 2) (x 3 - x 5) = - det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg d1 d0
  · exact absurd rfl hj
  · change det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    exact mul_neg_of_pos_of_neg d2 d0
  · change det3 (x 6 - x 4) (x 4 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    rw [n3]; nlinarith
  · change det3 (x 6 - x 4) (x 6 - x 2) (x 3 - x 5) * det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0
    rw [n4]; nlinarith

/-- Cover: strict facts `1 < 6, 6 < 3, 6 < 4, 2 < 3, 2 < 4`; no fact between `2` and `6`. -/
theorem cover53_two {m : ℕ} {S : Fin m → Finset (Fin 7)} {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst m 7 S))
    (I1 I2 : EdgeInst m 7 S) (h1 : I1 ∈ T) (h2 : I2 ∈ T)
    (s1 : InstShape I1 6 {1, 2} {3, 4}) (s2 : InstShape I2 2 {1, 6} {3, 4})
    (f16 : 0 < ⟪x 6 - x 1, u⟫) (f23 : 0 < ⟪x 3 - x 2, u⟫) (f24 : 0 < ⟪x 4 - x 2, u⟫)
    (f63 : 0 < ⟪x 3 - x 6, u⟫) (f64 : 0 < ⟪x 4 - x 6, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n26 : ⟪x 2, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 2 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n26 with h | h
  · refine ⟨I1, h1, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi
      rcases hi with rfl | rfl <;> [exact g _ _ f16; exact h]
    · intro j hj; simp at hj
      rcases hj with rfl | rfl <;> [exact g _ _ f63; exact g _ _ f64]
  · refine ⟨I2, h2, depthSepZ_of_shape I2 s2 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi
      rcases hi with rfl | rfl
      · exact lt_trans (g _ _ f16) h
      · exact h
    · intro j hj; simp at hj
      rcases hj with rfl | rfl <;> [exact g _ _ f23; exact g _ _ f24]

theorem isRupert_seam53b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (d0 : det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0)
    (d1 : 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5))
    (d2 : 0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (f24 : 0 < ⟪x 4 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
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
    (by decide) {I53, I6k} ((Set.finite_singleton _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact cyc53
    · exact cyc6
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact hU t ht
    · exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact hD t ht
    · exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact pp53 c0 c1 c2
    · exact pp6 d0 d1 d2
  · exact cover53_two (x := x) (x 3 - x 5) _ I53 I6k (by simp) (by simp) shape53 shape6
      f16 f23 f24 f63 f64

/-! ### Satisfiability: tie shape `z2 = z6` and strict shape `z6 < z2` -/

noncomputable def xtk : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[29/25, 167/100, 9/5], !₂[7/8, 1/4, 3/2], !₂[17/16, 33/80, 507/1990], !₂[3/20, 1/20, 11741/15375]]
noncomputable def Ntk : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -46964, 3075], !₂[2028, 2028, -3781], !₂[1644, -372, 199], !₂[57028, -580336, 101475], !₂[-46964, 0, 9225], !₂[1955292, 2574204, -2218253], !₂[-13663088, 3787324, 7395375], !₂[-12123224, -93948, 11961750]]
noncomputable def ctk : Fin 9 → ℝ := ![0, 0, 2028, 1644, 57028, 0, 2574204, 3787324, 7311317]

noncomputable def xsk : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[29/25, 167/100, 9/5], !₂[7/8, 1/4, 3/2], !₂[17/16, 33/80, 507/1990], !₂[3/20, 1/20, 18761/24600]]
noncomputable def Nsk : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -18761, 1230], !₂[2028, 2028, -3781], !₂[1644, -372, 199], !₂[22762, -232159, 40590], !₂[-18761, 0, 3690], !₂[1955292, 2574204, -2218253], !₂[-5463587, 1512076, 2958150], !₂[-49936, -372, 49200]]
noncomputable def csk : Fin 9 → ℝ := ![0, 0, 2028, 1644, 22762, 0, 2574204, 1512076, 30013]

/-- The conjunction of all hypotheses of `isRupert_seam53b` on `(x, N)`. -/
def Hyp330 (x : Fin 7 → ℝ³) (N : Fin 9 → ℝ³) : Prop :=
  (⟪N 0, x 3 - x 5⟫ < 0 ∧ ⟪N 1, x 3 - x 5⟫ < 0 ∧ ⟪N 4, x 3 - x 5⟫ < 0 ∧ 0 < ⟪N 5, x 3 - x 5⟫) ∧
  (det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0 ∧ 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5) ∧
    0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) ∧
  (det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0 ∧ 0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) ∧
    0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5)) ∧
  (0 < ⟪x 6 - x 1, x 3 - x 5⟫ ∧ 0 < ⟪x 3 - x 2, x 3 - x 5⟫ ∧ 0 < ⟪x 4 - x 2, x 3 - x 5⟫ ∧
    0 < ⟪x 3 - x 6, x 3 - x 5⟫ ∧ 0 < ⟪x 4 - x 6, x 3 - x 5⟫)

theorem rupert_of_hyp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (h : Hyp330 x F.N) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨⟨a, b, e, f⟩, ⟨c0, c1, c2⟩, ⟨d0, d1, d2⟩, ⟨f16, f23, f24, f63, f64⟩⟩ := h
  exact isRupert_seam53b F a b e f c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64

noncomputable def Ftk : S0xFac 9 s0x_S24 xtk where
  f t y := ⟪Ntk t, y⟫ - ctk t
  N := Ntk
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ntk, xtk, ctk])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ntk, xtk, ctk])

noncomputable def Fsk : S0xFac 9 s0x_S24 xsk where
  f t y := ⟪Nsk t, y⟫ - csk t
  N := Nsk
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Nsk, xsk, csk])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Nsk, xsk, csk])

theorem hyp_t : Hyp330 xtk Ftk.N := by
  simp only [Hyp330, Ftk, Ntk, xtk, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
  norm_num

theorem hyp_s : Hyp330 xsk Fsk.N := by
  simp only [Hyp330, Fsk, Nsk, xsk, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
  norm_num

/-- The tie: `z2 = z6` exactly at `u = x3 - x5`. -/
theorem tie_t : ⟪xtk 6 - xtk 2, xtk 3 - xtk 5⟫ = 0 := by
  simp only [xtk, Minimality.EdgeTieBridge.SeamInst.inner3, PiLp.sub_apply]; norm_num

/-- Strict: `z6 < z2`. -/
theorem lt_s : ⟪xsk 6 - xsk 2, xsk 3 - xsk 5⟫ < 0 := by
  simp only [xsk, Minimality.EdgeTieBridge.SeamInst.inner3, PiLp.sub_apply]; norm_num

theorem rupert_t : IsRupert (Finset.univ.image xtk) := rupert_of_hyp Ftk hyp_t
theorem rupert_s : IsRupert (Finset.univ.image xsk) := rupert_of_hyp Fsk hyp_s

end Minimality.Seam330

