/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import Minimality.HeadSelf2

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Minimality.HeadE26

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.LexCell
  Minimality.T24.Corner Minimality.T24

/-- 5-cycle `(1, 0, 4, 3, 2)` for `m = 4` (`⟪F.N 3, x 6 - x 2⟫ < 0`). -/
def cyc5_m4 : ZMod 5 → Fin 7 := ![1, 0, 4, 3, 2]

/-- 5-cycle `(1, 0, 5, 3, 2)` for `m = 5` (`0 < ⟪F.N 3, x 6 - x 2⟫`). -/
def cyc5_m5 : ZMod 5 → Fin 7 := ![1, 0, 5, 3, 2]

theorem cyc5_inj_m4 : Function.Injective cyc5_m4 := by decide +kernel
theorem cyc5_inj_m5 : Function.Injective cyc5_m5 := by decide +kernel

theorem cyc5_ud_m4_neg :
    S0xCycUD s0x_S24 cyc5_m4 ({0, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9)) := by
  decide +kernel

theorem cyc5_ud_m4_pos :
    S0xCycUD s0x_S24 cyc5_m4 ({1, 4, 5, 7, 8} : Finset (Fin 9)) ({0, 3, 6} : Finset (Fin 9)) := by
  decide +kernel

theorem cyc5_ud_m5_neg :
    S0xCycUD s0x_S24 cyc5_m5 ({0, 2, 6} : Finset (Fin 9)) ({1, 3, 5, 7} : Finset (Fin 9)) := by
  decide +kernel

theorem cyc5_ud_m5_pos :
    S0xCycUD s0x_S24 cyc5_m5 ({1, 3, 5, 7} : Finset (Fin 9)) ({0, 2, 6} : Finset (Fin 9)) := by
  decide +kernel

private theorem fz {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∈ s0x_S24 t) : F.f t (x i) = 0 := F.zero t i hi

private theorem fn {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7)
    (hi : i ∉ s0x_S24 t) : F.f t (x i) < 0 := F.neg t i hi

private theorem inner_x2_x6_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) (h2 : (2 : Fin 7) ∈ s0x_S24 t) (h6 : (6 : Fin 7) ∉ s0x_S24 t) :
    0 < ⟪F.N t, x 2 - x 6⟫ := by
  rw [← F.hN t (x 2) (x 6), fz F t 2 h2, zero_sub]
  exact neg_pos.2 (fn F t 6 h6)

private theorem inner_x2_x6_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (t : Fin 9) (h2 : (2 : Fin 7) ∉ s0x_S24 t) (h6 : (6 : Fin 7) ∈ s0x_S24 t) :
    ⟪F.N t, x 2 - x 6⟫ < 0 := by
  rw [← F.hN t (x 2) (x 6), fz F t 6 h6, sub_zero]
  exact fn F t 2 h2

private theorem inner_n5_x0_x2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 0 - x 2⟫ < 0 := by
  rw [← F.hN 5 (x 0) (x 2), fz F 5 2 (by decide), sub_zero]
  exact fn F 5 0 (by decide)

private theorem inner_n7_x0_x2_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, x 0 - x 2⟫ < 0 := by
  rw [← F.hN 7 (x 0) (x 2), fz F 7 2 (by decide), sub_zero]
  exact fn F 7 0 (by decide)

private theorem inner_n5_x2_x6_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 2 - x 6⟫ = 0 := by
  rw [← F.hN 5 (x 2) (x 6), fz F 5 2 (by decide), fz F 5 6 (by decide), sub_self]

private theorem inner_n7_x2_x6_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, x 2 - x 6⟫ = 0 := by
  rw [← F.hN 7 (x 2) (x 6), fz F 7 2 (by decide), fz F 7 6 (by decide), sub_self]

/-- `Gen.LexAny F` for `m = 4`, `b = x 2 - x 6`, `d1 = x 0 - x 2` (`delta < 0` tilt cone). -/
theorem lexAny_e26_m4_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hN3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (hRob : RobUniLex (fun i => (⟪x (cyc5_m4 i), x 2 - x 6⟫, ⟪x (cyc5_m4 i), x 0 - x 2⟫, (0 : ℝ)))) :
    Gen.LexAny F := by
  refine ⟨5, inferInstance, cyc5_m4, {0, 3, 6}, {1, 4, 5, 7, 8}, x 2 - x 6, x 0 - x 2, 0,
    by decide, cyc5_inj_m4, cyc5_ud_m4_neg, ?_, ?_, by simpa [inner_zero_right] using hRob⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (inner_x2_x6_pos F 0 (by decide) (by decide))
    · exact Or.inl (by
        have h : x 2 - x 6 = -(x 6 - x 2) := by abel
        rw [h, inner_neg_right]; exact neg_pos.2 hN3)
    · exact Or.inl (inner_x2_x6_pos F 6 (by decide) (by decide))
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (inner_x2_x6_neg F 1 (by decide) (by decide)))
    · exact Or.inl (neg_pos.2 (inner_x2_x6_neg F 4 (by decide) (by decide)))
    · refine Or.inr ⟨by rw [inner_n5_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      exact neg_pos.2 (inner_n5_x0_x2_neg F)
    · refine Or.inr ⟨by rw [inner_n7_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      exact neg_pos.2 (inner_n7_x0_x2_neg F)
    · exact Or.inl (neg_pos.2 (inner_x2_x6_neg F 8 (by decide) (by decide)))

/-- `Gen.LexAny F` for `m = 4`, `b = x 6 - x 2`, `d1 = -(x 0 - x 2)` (`0 < delta` tilt cone). -/
theorem lexAny_e26_m4_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hN3 : ⟪F.N 3, x 6 - x 2⟫ < 0)
    (hRob : RobUniLex (fun i => (⟪x (cyc5_m4 i), x 6 - x 2⟫, ⟪x (cyc5_m4 i), -(x 0 - x 2)⟫, (0 : ℝ)))) :
    Gen.LexAny F := by
  have hb_eq : x 6 - x 2 = -(x 2 - x 6) := by abel
  refine ⟨5, inferInstance, cyc5_m4, {1, 4, 5, 7, 8}, {0, 3, 6}, x 6 - x 2, -(x 0 - x 2), 0,
    by decide, cyc5_inj_m4, cyc5_ud_m4_pos, ?_, ?_, by simpa [inner_zero_right] using hRob⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [hb_eq, inner_neg_right]; exact neg_pos.2 (inner_x2_x6_neg F 1 (by decide) (by decide)))
    · exact Or.inl (by rw [hb_eq, inner_neg_right]; exact neg_pos.2 (inner_x2_x6_neg F 4 (by decide) (by decide)))
    · refine Or.inr ⟨by rw [hb_eq, inner_neg_right, inner_n5_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      rw [inner_neg_right]; exact neg_pos.2 (inner_n5_x0_x2_neg F)
    · refine Or.inr ⟨by rw [hb_eq, inner_neg_right, inner_n7_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      rw [inner_neg_right]; exact neg_pos.2 (inner_n7_x0_x2_neg F)
    · exact Or.inl (by rw [hb_eq, inner_neg_right]; exact neg_pos.2 (inner_x2_x6_neg F 8 (by decide) (by decide)))
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (by rw [hb_eq, inner_neg_right, neg_neg]; exact inner_x2_x6_pos F 0 (by decide) (by decide))
    · exact Or.inl (neg_pos.2 hN3)
    · exact Or.inl (by rw [hb_eq, inner_neg_right, neg_neg]; exact inner_x2_x6_pos F 6 (by decide) (by decide))

/-- `Gen.LexAny F` for `m = 5`, `b = x 2 - x 6`, `d1 = x 0 - x 2` (`delta < 0` tilt cone). -/
theorem lexAny_e26_m5_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hN3 : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (hRob : RobUniLex (fun i => (⟪x (cyc5_m5 i), x 2 - x 6⟫, ⟪x (cyc5_m5 i), x 0 - x 2⟫, (0 : ℝ)))) :
    Gen.LexAny F := by
  refine ⟨5, inferInstance, cyc5_m5, {0, 2, 6}, {1, 3, 5, 7}, x 2 - x 6, x 0 - x 2, 0,
    by decide, cyc5_inj_m5, cyc5_ud_m5_neg, ?_, ?_, by simpa [inner_zero_right] using hRob⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (inner_x2_x6_pos F 0 (by decide) (by decide))
    · exact Or.inl (inner_x2_x6_pos F 2 (by decide) (by decide))
    · exact Or.inl (inner_x2_x6_pos F 6 (by decide) (by decide))
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 (inner_x2_x6_neg F 1 (by decide) (by decide)))
    · exact Or.inl (by
        have h : x 2 - x 6 = -(x 6 - x 2) := by abel
        rw [h, inner_neg_right, neg_neg]; exact hN3)
    · refine Or.inr ⟨by rw [inner_n5_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      exact neg_pos.2 (inner_n5_x0_x2_neg F)
    · refine Or.inr ⟨by rw [inner_n7_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      exact neg_pos.2 (inner_n7_x0_x2_neg F)

/-- `Gen.LexAny F` for `m = 5`, `b = x 6 - x 2`, `d1 = -(x 0 - x 2)` (`0 < delta` tilt cone). -/
theorem lexAny_e26_m5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hN3 : 0 < ⟪F.N 3, x 6 - x 2⟫)
    (hRob : RobUniLex (fun i => (⟪x (cyc5_m5 i), x 6 - x 2⟫, ⟪x (cyc5_m5 i), -(x 0 - x 2)⟫, (0 : ℝ)))) :
    Gen.LexAny F := by
  have hb_eq : x 6 - x 2 = -(x 2 - x 6) := by abel
  refine ⟨5, inferInstance, cyc5_m5, {1, 3, 5, 7}, {0, 2, 6}, x 6 - x 2, -(x 0 - x 2), 0,
    by decide, cyc5_inj_m5, cyc5_ud_m5_pos, ?_, ?_, by simpa [inner_zero_right] using hRob⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [hb_eq, inner_neg_right]; exact neg_pos.2 (inner_x2_x6_neg F 1 (by decide) (by decide)))
    · exact Or.inl hN3
    · refine Or.inr ⟨by rw [hb_eq, inner_neg_right, inner_n5_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      rw [inner_neg_right]; exact neg_pos.2 (inner_n5_x0_x2_neg F)
    · refine Or.inr ⟨by rw [hb_eq, inner_neg_right, inner_n7_x2_x6_zero F, neg_zero], Or.inl ?_⟩
      rw [inner_neg_right]; exact neg_pos.2 (inner_n7_x0_x2_neg F)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (by rw [hb_eq, inner_neg_right, neg_neg]; exact inner_x2_x6_pos F 0 (by decide) (by decide))
    · exact Or.inl (by rw [hb_eq, inner_neg_right, neg_neg]; exact inner_x2_x6_pos F 2 (by decide) (by decide))
    · exact Or.inl (by rw [hb_eq, inner_neg_right, neg_neg]; exact inner_x2_x6_pos F 6 (by decide) (by decide))

/-- Hole exclusion on `E26` for `m = 4`: `¬ RobUniLex` in both tilt cones from `Hole24`. -/
theorem head_e26_m4 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hN3 : ⟪F.N 3, x 6 - x 2⟫ < 0) :
    ¬ RobUniLex (fun i => (⟪x (cyc5_m4 i), x 2 - x 6⟫, ⟪x (cyc5_m4 i), x 0 - x 2⟫, (0 : ℝ))) ∧
    ¬ RobUniLex (fun i => (⟪x (cyc5_m4 i), x 6 - x 2⟫, ⟪x (cyc5_m4 i), -(x 0 - x 2)⟫, (0 : ℝ))) :=
  ⟨fun hRob => hdom.2.1.1.2.2.2.1 (lexAny_e26_m4_neg F hN3 hRob),
   fun hRob => hdom.2.1.1.2.2.2.1 (lexAny_e26_m4_pos F hN3 hRob)⟩

/-- Hole exclusion on `E26` for `m = 5`: `¬ RobUniLex` in both tilt cones from `Hole24`. -/
theorem head_e26_m5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hN3 : 0 < ⟪F.N 3, x 6 - x 2⟫) :
    ¬ RobUniLex (fun i => (⟪x (cyc5_m5 i), x 2 - x 6⟫, ⟪x (cyc5_m5 i), x 0 - x 2⟫, (0 : ℝ))) ∧
    ¬ RobUniLex (fun i => (⟪x (cyc5_m5 i), x 6 - x 2⟫, ⟪x (cyc5_m5 i), -(x 0 - x 2)⟫, (0 : ℝ))) :=
  ⟨fun hRob => hdom.2.1.1.2.2.2.1 (lexAny_e26_m5_neg F hN3 hRob),
   fun hRob => hdom.2.1.1.2.2.2.1 (lexAny_e26_m5_pos F hN3 hRob)⟩

end Minimality.HeadE26
