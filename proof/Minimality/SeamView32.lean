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

theorem cyc32a : S0xCycUD s0x_S24 I32a.c I32a.U I32a.Dn := by decide +kernel

theorem shape32a : InstShape I32a 6 {0, 4, 5} {2} := by
  have hv : (I32a.a - I32a.b).val = 1 := by decide
  refine ⟨by decide, Or.inr ⟨?_, ?_⟩⟩
  · intro s h0 h1; rw [hv] at h1
    obtain rfl : s = 1 := by omega
    decide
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

/-! ### Satisfiability -/

noncomputable def x32 : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[201137251383935533847/81790595430202800000, 25214965433607970964003/16153642597465053000000, 580661018813651668021/408952977151014000000], !₂[716711/400000, 254941/1000000, 1942373/2000000], !₂[209019/200000, 6423/40000, 2897/500000], !₂[1/2, 0, 1/2]]
noncomputable def c32 : Fin 9 → ℝ := ![0, 0, 2897, 308942288167, 254941, 0, 3543392502472055, 243311549350551116637, 3282219502124851539538]

end Minimality.SeamView32

