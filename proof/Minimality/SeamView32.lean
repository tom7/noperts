module

public import Minimality.FaceTieBridge

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Minimality.SeamView32

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst

/-! ### View 32 (`u = x 2 - x 3`), seam case B: facet 4 = {0,4,6} edge-on (tie `g = 0`), facets 6, 7 (edge 23)
edge-on, tilt `d0 = x 4 - x 2`.  Rim `(0,4,6,2,5)`, corner `6`. -/

def I32a : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 3
  b := 2

def I32b : EdgeInst 9 7 s0x_S24 where
  k := 5
  hk := by norm_num
  c := ![0, 4, 6, 2, 5]
  hc := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (simp at h)
  U := {0, 1, 2, 4, 5}
  Dn := {3, 6, 7, 8}
  a := 4
  b := 2

theorem cyc32a : S0xCycUD s0x_S24 I32a.c I32a.U I32a.Dn := by decide +kernel
theorem cyc32b : S0xCycUD s0x_S24 I32b.c I32b.U I32b.Dn := by decide +kernel

theorem shape32a : InstShape I32a 6 {0, 4, 5} {2} := by
  have hv : (I32a.a - I32a.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

theorem shape32b : InstShape I32b 6 {0, 4} {2, 5} := by
  have hv : (I32b.a - I32b.b).val = 2 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    interval_cases s <;> decide
  · intro s h0 h1; rw [hv] at h0
    have h1' : s < 5 := h1
    interval_cases s <;> first | omega | decide

/-- ParPair literals for `I32a` (edge `x5 - x2`, corner `x6`). -/
theorem pp32a {x : Fin 7 → ℝ³}
    (g0 : 0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3))
    (g1 : det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) < 0)
    (g2 : det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) < 0) :
    ParPairAt (fun i => x (I32a.c i)) (x 2 - x 3) I32a.a I32a.b := by
  have n3 : det3 (x 5 - x 2) (x 2 - x 6) (x 2 - x 3) = - det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n4 : det3 (x 5 - x 2) (x 5 - x 6) (x 2 - x 3) = - det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g1 g0
  · change det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos g2 g0
  · exact absurd rfl hj
  · change det3 (x 5 - x 2) (x 2 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    rw [n3]; nlinarith
  · change det3 (x 5 - x 2) (x 5 - x 6) (x 2 - x 3) * det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3) < 0
    rw [n4]; nlinarith

/-- ParPair literals for `I32b` (edge `x0 - x5`, corner `x6`). -/
theorem pp32b {x : Fin 7 → ℝ³}
    (h0 : 0 < det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3))
    (h1 : det3 (x 0 - x 5) (x 4 - x 6) (x 2 - x 3) < 0)
    (h2 : det3 (x 0 - x 5) (x 2 - x 6) (x 2 - x 3) < 0) :
    ParPairAt (fun i => x (I32b.c i)) (x 2 - x 3) I32b.a I32b.b := by
  have n0 : det3 (x 0 - x 5) (x 0 - x 6) (x 2 - x 3) = - det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have n4 : det3 (x 0 - x 5) (x 5 - x 6) (x 2 - x 3) = - det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  intro j hj
  rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j with
    rfl | rfl | rfl | rfl | rfl
  · change det3 (x 0 - x 5) (x 0 - x 6) (x 2 - x 3) * det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) < 0
    rw [n0]; nlinarith
  · change det3 (x 0 - x 5) (x 4 - x 6) (x 2 - x 3) * det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos h1 h0
  · exact absurd rfl hj
  · change det3 (x 0 - x 5) (x 2 - x 6) (x 2 - x 3) * det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) < 0
    exact mul_neg_of_neg_of_pos h2 h0
  · change det3 (x 0 - x 5) (x 5 - x 6) (x 2 - x 3) * det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3) < 0
    rw [n4]; nlinarith

/-- Cover at view 32: strict facts `0 < 6`, `4 < 6`, `6 < 2`; the split is `z5` vs `z6`. -/
theorem cover32 {m : ℕ} {S : Fin m → Finset (Fin 7)} {x : Fin 7 → ℝ³} (u : ℝ³)
    (T : Set (EdgeInst m 7 S)) (I1 I2 : EdgeInst m 7 S) (h1 : I1 ∈ T) (h2 : I2 ∈ T)
    (s1 : InstShape I1 6 {0, 4, 5} {2}) (s2 : InstShape I2 6 {0, 4} {2, 5})
    (f06 : 0 < ⟪x 6 - x 0, u⟫) (f46 : 0 < ⟪x 6 - x 4, u⟫) (f62 : 0 < ⟪x 2 - x 6, u⟫) :
    ∀ w : ℝ³, (∀ a b, 0 < ⟪x b - x a, u⟫ → 0 < ⟪x b - x a, w⟫) →
      (∀ a b, a ≠ b → ⟪x b - x a, w⟫ ≠ 0) →
      ∃ I ∈ T, DepthSepZ (fun i => ⟪x (I.c i), w⟫) I.a I.b := by
  intro w hw hne
  have g : ∀ a b, 0 < ⟪x b - x a, u⟫ → ⟪x a, w⟫ < ⟪x b, w⟫ := fun a b h => by
    have := hw a b h; rw [inner_sub_left] at this; linarith
  have n56 : ⟪x 5, w⟫ ≠ ⟪x 6, w⟫ := fun h => hne 5 6 (by decide) (by rw [inner_sub_left, h]; simp)
  rcases lt_or_gt_of_ne n56 with h | h
  · refine ⟨I1, h1, depthSepZ_of_shape I1 s1 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi
      rcases hi with rfl | rfl | rfl <;> [exact g _ _ f06; exact g _ _ f46; exact h]
    · intro j hj; simp at hj; subst hj; exact g _ _ f62
  · refine ⟨I2, h2, depthSepZ_of_shape I2 s2 (fun v => ⟪x v, w⟫) ?_ ?_⟩
    · intro i hi; simp at hi
      rcases hi with rfl | rfl <;> [exact g _ _ f06; exact g _ _ f46]
    · intro j hj; simp at hj
      rcases hj with rfl | rfl <;> [exact g _ _ f62; exact h]

theorem tie32_data {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 6, x 2 - x 3⟫ = 0 ∧ ⟪F.N 7, x 2 - x 3⟫ = 0 ∧
    ∃ d₀ : ℝ³, (∀ t ∈ ({4} : Finset (Fin 9)), 0 < ⟪F.N t, d₀⟫) ∧
      ∀ t ∈ ({6, 7} : Finset (Fin 9)), ⟪F.N t, d₀⟫ < 0 := by
  refine ⟨?_, ?_, x 4 - x 2, ?_, ?_⟩
  · rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 3 (by decide)]; ring
  · rw [F.inner_sub, F.zero 7 2 (by decide), F.zero 7 3 (by decide)]; ring
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact face_up_of_mem F (by decide) (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact face_down_of_mem F (by decide) (by decide)

/-- **View 32 closer, seam case B.** `u = x 2 - x 3`; facet 4 edge-on (`fE`), facet 1 up (`fB`), dets and
the three depth facts as hypotheses. -/
theorem isRupert_seam32 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (fB : 0 < ⟪F.N 1, x 2 - x 3⟫) (fE : ⟪F.N 4, x 2 - x 3⟫ = 0)
    (g0 : 0 < det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 3))
    (g1 : det3 (x 5 - x 2) (x 0 - x 6) (x 2 - x 3) < 0)
    (g2 : det3 (x 5 - x 2) (x 4 - x 6) (x 2 - x 3) < 0)
    (h0 : 0 < det3 (x 0 - x 5) (x 6 - x 5) (x 2 - x 3))
    (h1 : det3 (x 0 - x 5) (x 4 - x 6) (x 2 - x 3) < 0)
    (h2 : det3 (x 0 - x 5) (x 2 - x 6) (x 2 - x 3) < 0)
    (f06 : 0 < ⟪x 6 - x 0, x 2 - x 3⟫) (f46 : 0 < ⟪x 6 - x 4, x 2 - x 3⟫)
    (f62 : 0 < ⟪x 2 - x 6, x 2 - x 3⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨z6, z7, hOne⟩ := tie32_data F
  refine Minimality.FaceTieBridge.isRupert_edgeOn_closedTie F (EdgeViewLink.inj_of_fac24 F)
    (u := x 2 - x 3) {4} {6, 7} ?_ ?_ hOne {I32a, I32b} ((Set.finite_singleton _).insert _) ?_ ?_ ?_ ?_ ?_
  · intro t ht; rw [Finset.mem_singleton] at ht; subst ht; exact fE
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact z6
    · exact z7
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact cyc32a
    · exact cyc32b
  · intro I hI t ht
    have hU : ∀ t ∈ ({0, 1, 2, 4, 5} : Finset (Fin 9)),
        t ∈ ({4} : Finset (Fin 9)) ∨ 0 < ⟪F.N t, x 2 - x 3⟫ := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inr fB
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inr (face_up_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hU t ht
  · intro I hI t ht
    have hD : ∀ t ∈ ({3, 6, 7, 8} : Finset (Fin 9)),
        t ∈ ({6, 7} : Finset (Fin 9)) ∨ ⟪F.N t, x 2 - x 3⟫ < 0 := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (face_down_of_mem F (by decide) (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl <;> exact hD t ht
  · intro I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hI
    rcases hI with rfl | rfl
    · exact pp32a g0 g1 g2
    · exact pp32b h0 h1 h2
  · exact cover32 (x := x) (x 2 - x 3) _ I32a I32b (by simp) (by simp) shape32a shape32b f06 f46 f62

/-! ### Satisfiability -/

noncomputable def x32 : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[201137251383935533847/81790595430202800000, 25214965433607970964003/16153642597465053000000, 580661018813651668021/408952977151014000000], !₂[716711/400000, 254941/1000000, 1942373/2000000], !₂[209019/200000, 6423/40000, 2897/500000], !₂[1/2, 0, 1/2]]
noncomputable def N32 : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[2897, 2897, -102835], !₂[308942288167, -78416192765, -231286215335], !₂[254941, -1762964, 254941], !₂[-1, 0, 1], !₂[2881497908597771, 3543392502472055, -6390542871657355], !₂[-796138309020599996198, 243311549350551116637, 1282761407721702229472], !₂[-3237083731002692015255, -1713154270865308743509, 9801522735252395094331]]
noncomputable def c32 : Fin 9 → ℝ := ![0, 0, 2897, 308942288167, 254941, 0, 3543392502472055, 243311549350551116637, 3282219502124851539538]


noncomputable def F32 : S0xFac 9 s0x_S24 x32 where
  f t y := ⟪N32 t, y⟫ - c32 t
  N := N32
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, N32, x32, c32])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, N32, x32, c32])

/-- All 11 hypotheses of `isRupert_seam32` hold on an exact shape (frame point `s345PB9_000180` of w370,
pushed through the linear map `M = [[1,0,1/2],[0,1,0],[0,0,1/2]]`). -/
theorem sat32 : ⟪F32.N 1, x32 2 - x32 3⟫ > 0 ∧ ⟪F32.N 4, x32 2 - x32 3⟫ = 0 ∧
    (0 < det3 (x32 5 - x32 2) (x32 6 - x32 2) (x32 2 - x32 3) ∧
      det3 (x32 5 - x32 2) (x32 0 - x32 6) (x32 2 - x32 3) < 0 ∧
      det3 (x32 5 - x32 2) (x32 4 - x32 6) (x32 2 - x32 3) < 0) ∧
    (0 < det3 (x32 0 - x32 5) (x32 6 - x32 5) (x32 2 - x32 3) ∧
      det3 (x32 0 - x32 5) (x32 4 - x32 6) (x32 2 - x32 3) < 0 ∧
      det3 (x32 0 - x32 5) (x32 2 - x32 6) (x32 2 - x32 3) < 0) ∧
    (0 < ⟪x32 6 - x32 0, x32 2 - x32 3⟫ ∧ 0 < ⟪x32 6 - x32 4, x32 2 - x32 3⟫ ∧
      0 < ⟪x32 2 - x32 6, x32 2 - x32 3⟫) := by
  simp only [F32, N32, x32, Minimality.EdgeTieBridge.SeamInst.inner3, det3_expand, PiLp.sub_apply]
  norm_num

end Minimality.SeamView32

