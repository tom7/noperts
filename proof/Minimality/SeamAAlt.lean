module

public import Minimality.SeamRoute10

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! s378: h21-free alternative for seam case A' (view 34).  New instance `I34c` (corner 2, `{0,5}` below,
`{4,6}` above) turns the cover `{I34a, I34b}` (needs the six facts `{2,5} < {0,4,6}`) into
`{I34a, I34b, I34c}` which needs only `z2<z4, z2<z6, z5<z0, z5<z4, z5<z6` (no `z2<z0`, hence no `h21`). -/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT Minimality.Frame Minimality.MidG0SeamS
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2

namespace Minimality.SeamAAlt

/-! ### Fact: z5 < z0 at u = x4 - x3 from h5, ha5 (and s > 1, t > 0) -/

theorem z5_lt_z0_of_h5 {x : Fin 7 → ℝ³} (hx : x 5 ≠ x 0) {s t : ℝ} (hs1 : 1 < s) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (ha5 : ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0) :
    ⟪x 5, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫ := by
  have hu : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hx3]; abel
    rw [this]; module
  have hN : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hx)
  have h5' : ⟪x 5 - x 0, x 3 - x 2⟫ = 0 := by rw [inner_sub_left]; linarith
  have hv : x 3 - x 2 = s • (x 4 - x 0) + t • (x 5 - x 0) + (x 0 - x 2) := by rw [← hx3]; abel
  rw [hv, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right] at h5'
  have e5 : x 5 - x 2 = (x 5 - x 0) + (x 0 - x 2) := by abel
  rw [e5, inner_add_right] at ha5
  rw [← sub_neg, ← inner_sub_left, hu, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right]
  generalize ⟪x 5 - x 0, x 4 - x 0⟫ = P at *
  generalize ⟪x 5 - x 0, x 5 - x 0⟫ = N at *
  generalize ⟪x 5 - x 0, x 0 - x 2⟫ = Q at *
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s) hc, mul_pos ht hN,
    mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (by linarith : (0:ℝ) ≤ -(N + Q))]

/-! ### Literals of the new ParPair instance -/

theorem pd_eqs {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) =
      Delta x * (-(t * (a * f + b * f - c * d - c * e + c - f))) ∧
    det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) =
      Delta x * (t * ((a - 1) * (e + f) - (d - 1) * (b + c))) := by
  have D := Minimality.SeamRoute2.det3_frame (cvf a b c d e f s t) (cvf_dec h4 h5 hx3)
  constructor <;> (rw [D]; congr 1; simp [cvf]; ring)

theorem pd_of {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hD : 0 < Delta x)
    (hK1 : K1 x < 0) :
    0 < det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) ∧
      det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) < 0 := by
  have hE := frameE_det_ne F
  have h4 := frame_decomp209 hE 4
  have h5 := frame_decomp209 hE 5
  have D := fd_of F hx3
  obtain ⟨e0, e1⟩ := pd_eqs h4 h5 hx3
  rw [e0, e1]
  exact ⟨mul_pos hD (neg_pos.2 (mul_neg_of_pos_of_neg ht D.K2)), mul_neg_of_pos_of_neg hD
    (mul_neg_of_pos_of_neg ht hK1)⟩

end Minimality.SeamAAlt

namespace Minimality.EdgeTieBridge.SeamInst

def I34c : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 0
  b := 3

theorem cyc34c : S0xCycUD s0x_S24 I34c.c I34c.U I34c.Dn := by decide +kernel

theorem shape34c : InstShape I34c 2 {0, 5} {4, 6} := by
  have hv : (I34c.a - I34c.b).val = 2 := by decide
  refine ⟨by decide, Or.inl ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem pp34c {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3))
    (h1 : det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) < 0) :
    ParPairAt (fun i => x (I34c.c i)) (x 4 - x 3) I34c.a I34c.b := by
  have n0 : det3 (x 4 - x 0) (x 0 - x 2) (x 4 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n1 : det3 (x 4 - x 0) (x 4 - x 2) (x 4 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have hu : x 4 - x 3 = (1 - s) • (x 4 - x 0) - t • (x 5 - x 0) := by
    have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hx3]; abel
    rw [this]; module
  have n4 : det3 (x 4 - x 0) (x 5 - x 2) (x 4 - x 3) = - det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) := by
    rw [hu]
    simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 4 - x 0) (x 0 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [n0]; nlinarith
  · change det3 (x 4 - x 0) (x 4 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [n1]; nlinarith
  · change det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 4 - x 0) (x 5 - x 2) (x 4 - x 3) * det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3) < 0
    rw [n4]; nlinarith


end Minimality.EdgeTieBridge.SeamInst

namespace Minimality.EdgeTieBridge

variable {m : ℕ} {S : Fin m → Finset (Fin 7)}

/-- Three-instance cover of view 34: strict facts `z2<z4, z2<z6, z5<z0, z5<z4, z5<z6` (no `z2<z0`). -/
theorem cover34_three {x : Fin 7 → ℝ³} (u : ℝ³) (T : Set (EdgeInst m 7 S))
    (I1 I2 I3 : EdgeInst m 7 S) (h1 : I1 ∈ T) (h2 : I2 ∈ T) (h3 : I3 ∈ T)
    (s1 : InstShape I1 5 {2} {0, 4, 6}) (s2 : InstShape I2 2 {5} {0, 4, 6})
    (s3 : InstShape I3 2 {0, 5} {4, 6})
    (f24 : 0 < ⟪x 4 - x 2, u⟫) (f26 : 0 < ⟪x 6 - x 2, u⟫)
    (f50 : 0 < ⟪x 0 - x 5, u⟫) (f54 : 0 < ⟪x 4 - x 5, u⟫) (f56 : 0 < ⟪x 6 - x 5, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n25 : ⟪x 5, w⟫ ≠ ⟪x 2, w⟫ := fun h => hne 2 5 (by decide) (by rw [inner_sub_left, h]; simp)
  have n20 : ⟪x 0, w⟫ ≠ ⟪x 2, w⟫ := fun h => hne 2 0 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n25 with h | h
  · rcases lt_or_gt_of_ne n20 with h' | h'
    · refine ⟨I3, h3, depthSepZ_of_shape I3 s3 (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi
        rcases hi with rfl | rfl
        · exact h'
        · exact h
      · intro j hj; simp at hj
        rcases hj with rfl | rfl <;> [exact g _ _ f24; exact g _ _ f26]
    · refine ⟨I2, h2, depthSepZ_of_shape I2 s2 (fun v => ⟪x v, w⟫) ?_ ?_⟩
      · intro i hi; simp at hi; subst hi; exact h
      · intro j hj; simp at hj
        rcases hj with rfl | rfl | rfl
        · exact h'
        · exact g _ _ f24
        · exact g _ _ f26
  · refine ⟨I1, h1, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi; subst hi; exact h
    · intro j hj; simp at hj
      rcases hj with rfl | rfl | rfl <;> [exact g _ _ f50; exact g _ _ f54; exact g _ _ f56]

end Minimality.EdgeTieBridge

namespace Minimality.EdgeTieBridge.SeamInst

/-- View 34 with the instance set `{I34a, I34b, I34c}`: `z2 < z0` is not needed. -/
theorem isRupert_seam34c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (fA : 0 < ⟪F.N 0, x 4 - x 3⟫) (fB : 0 < ⟪F.N 1, x 4 - x 3⟫)
    (fC : 0 < ⟪F.N 2, x 4 - x 3⟫) (fF : 0 < ⟪F.N 5, x 4 - x 3⟫)
    (a0 : 0 < det3 (x 2 - x 6) (x 5 - x 6) (x 4 - x 3))
    (a1 : det3 (x 2 - x 6) (x 0 - x 5) (x 4 - x 3) < 0)
    (a2 : det3 (x 2 - x 6) (x 4 - x 5) (x 4 - x 3) < 0)
    (b0 : 0 < det3 (x 0 - x 5) (x 2 - x 5) (x 4 - x 3))
    (b1 : det3 (x 0 - x 5) (x 4 - x 2) (x 4 - x 3) < 0)
    (b2 : det3 (x 0 - x 5) (x 6 - x 2) (x 4 - x 3) < 0)
    (c0 : 0 < det3 (x 4 - x 0) (x 2 - x 0) (x 4 - x 3))
    (c1 : det3 (x 4 - x 0) (x 6 - x 2) (x 4 - x 3) < 0)
    (f24 : 0 < ⟪x 4 - x 2, x 4 - x 3⟫) (f26 : 0 < ⟪x 6 - x 2, x 4 - x 3⟫)
    (f50 : 0 < ⟪x 0 - x 5, x 4 - x 3⟫) (f54 : 0 < ⟪x 4 - x 5, x 4 - x 3⟫)
    (f56 : 0 < ⟪x 6 - x 5, x 4 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)), 0 < ⟪F.N t, x 4 - x 3⟫ := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact fA
    · exact fB
    · exact fC
    · exact face_up_of_mem F (by decide) (by decide)
    · exact fF
  have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)), t ≠ 3 → t ≠ 8 → ⟪F.N t, x 4 - x 3⟫ < 0 := by
    intro t ht h3 h8
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact absurd rfl h3
    · exact face_down_of_mem F (by decide) (by decide)
    · exact face_down_of_mem F (by decide) (by decide)
    · exact absurd rfl h8
  refine isRupert_edgeView_closedTie F (EdgeViewLink.inj_of_fac24 F) (F₁ := 3) (F₂ := 8) (p := 3)
    (J := 4) (v₁ := 1) (v₂ := 0) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) {I34a, I34b, I34c} (((Set.finite_singleton _).insert _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact cyc34a
    · exact cyc34b
    · exact cyc34c
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl | rfl
    · exact pp34a a0 a1 a2
    · exact pp34b b0 b1 b2
    · exact pp34c hx3 c0 c1
  · exact cover34_three (x := x) (x 4 - x 3) _ I34a I34b I34c (by simp) (by simp) (by simp)
      shape34a shape34b shape34c f24 f26 f50 f54 f56

end Minimality.EdgeTieBridge.SeamInst

namespace Minimality.SeamAAlt

open Minimality.SeamRoute2 Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute Minimality.MidG0SeamS Minimality.SeamRoute3

/-- Case A' closer without `z2 < z0`: the A' branch of `seam_core10` with the `z20` block replaced.
Inputs: the case rows `z2 < z4`, `z5 < z4` and the facts `z2 < z6`, `z5 < z0`, `z5 < z6` at `u = x4 - x3`. -/
theorem seamA_alt {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : 1 < s) (ht : 0 < t)
    (hD : 0 < Delta x) (hK1 : K1 x < 0)
    (hS : ¬ (frameY x 1 0 2 6 3 0 ≤ frameY x 1 0 2 6 4 0 ∧ frameY x 1 0 2 6 4 1 ≤ frameY x 1 0 2 6 3 1 ∧
     frameY x 1 0 2 6 4 2 ≤ frameY x 1 0 2 6 3 2 ∧
     (frameY x 1 0 2 6 3 0 < frameY x 1 0 2 6 4 0 ∨ frameY x 1 0 2 6 4 2 < frameY x 1 0 2 6 3 2)))
    (z24 : ⟪x 2, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫) (z54 : ⟪x 5, x 4 - x 3⟫ < ⟪x 4, x 4 - x 3⟫)
    (z26 : ⟪x 2, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫) (z50 : ⟪x 5, x 4 - x 3⟫ < ⟪x 0, x 4 - x 3⟫)
    (z56 : ⟪x 5, x 4 - x 3⟫ < ⟪x 6, x 4 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨c0, c1⟩ := pd_of F hx3 ht hD hK1
  refine isRupert_seam34c F hx3 (fA34_of F hx3 hs1 ht) (fB34_of F hx3 hs1 ht) (fC34_of F hx3 hs1)
    (fF34_of F hs1 ht hx3 hS) (pa0_of F hx3 hs1 ht hD hK1) (pa1_of F hx3 hs1 hD hK1)
    (pa2_of F hx3 hs1 ht hD hK1) (pb0_of F hx3 hs1 hD) (pb1_of F hx3 hs1 hD)
    (pb2_of F hx3 hs1 hD hK1) c0 c1 ?_ ?_ ?_ ?_ ?_
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith
  · rw [inner_sub_left]; linarith

end Minimality.SeamAAlt

namespace Minimality.SeamAAlt

/-- Satisfiability of `z5_lt_z0_of_h5`: collinear instance `x0 = 0, x5 = e1, x2 = 2 e1, x4 = e1/2`,
`s = 2, t = 1` (all hypotheses hold; the lemma is stated for arbitrary `x`). -/
example : ∃ (x : Fin 7 → ℝ³) (s t : ℝ), x 5 ≠ x 0 ∧ 1 < s ∧ 0 < t ∧
    x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 := by
  refine ⟨![0, 0, !₂[2, 0, 0], !₂[2, 0, 0], !₂[1/2, 0, 0], !₂[1, 0, 0], 0], 2, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : ℝ³ => v 0) h
    norm_num at this
  · norm_num
  · norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
  · simp [PiLp.inner_apply, Fin.sum_univ_three]

end Minimality.SeamAAlt
