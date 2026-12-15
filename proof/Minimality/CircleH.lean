module

public import Minimality.Type24SAT.Geo.Top
public import Minimality.EdgeViewLink

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.CircleH

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.T24.SAT

/-- Circle H (`facet 7 = {2, 3, 6}`) view `v(α, β) = α • (x 3 - x 6) + β • (x 3 - x 2)`
always satisfies `⟪F.N 7, v⟫ = 0`. -/
theorem circleH_n7_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (α β : ℝ) :
    ⟪F.N 7, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = 0 := by
  have n7_36 : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide), sub_zero]
  have n7_32 : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
  simp only [inner_add_right, real_inner_smul_right, n7_36, n7_32, mul_zero, add_zero]

/-- Carbon A452 identity for facet `5 = {1, 2, 6}` on circle H:
`⟪F.N 5, v(α, β)⟫ = -(α + β) * (-F.f 5 (x 3))`, with `0 < -F.f 5 (x 3)`. -/
theorem circleH_n5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (α β : ℝ) :
    ⟪F.N 5, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = -(α + β) * (-F.f 5 (x 3)) ∧
    0 < -F.f 5 (x 3) := by
  have n5_36 : ⟪F.N 5, x 3 - x 6⟫ = F.f 5 (x 3) := by
    rw [F.inner_sub, F.zero 5 6 (by decide), sub_zero]
  have n5_32 : ⟪F.N 5, x 3 - x 2⟫ = F.f 5 (x 3) := by
    rw [F.inner_sub, F.zero 5 2 (by decide), sub_zero]
  refine ⟨?_, neg_pos.2 (F.neg 5 3 (by decide))⟩
  simp only [inner_add_right, real_inner_smul_right, n5_36, n5_32]
  ring

/-- Carbon A452 identity for facet `6 = {2, 3, 5}` on circle H:
`⟪F.N 6, v(α, β)⟫ = α * (-F.f 6 (x 6))`, with `0 < -F.f 6 (x 6)`. -/
theorem circleH_n6 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (α β : ℝ) :
    ⟪F.N 6, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = α * (-F.f 6 (x 6)) ∧
    0 < -F.f 6 (x 6) := by
  have n6_36 : ⟪F.N 6, x 3 - x 6⟫ = -F.f 6 (x 6) := by
    rw [F.inner_sub, F.zero 6 3 (by decide), zero_sub]
  have n6_32 : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
  refine ⟨?_, neg_pos.2 (F.neg 6 6 (by decide))⟩
  simp only [inner_add_right, real_inner_smul_right, n6_36, n6_32, mul_zero, add_zero]

/-- Carbon A452 identity for facet `8 = {3, 4, 6}` on circle H:
`⟪F.N 8, v(α, β)⟫ = β * (-F.f 8 (x 2))`, with `0 < -F.f 8 (x 2)`. -/
theorem circleH_n8 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (α β : ℝ) :
    ⟪F.N 8, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = β * (-F.f 8 (x 2)) ∧
    0 < -F.f 8 (x 2) := by
  have n8_36 : ⟪F.N 8, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 6 (by decide), sub_zero]
  have n8_32 : ⟪F.N 8, x 3 - x 2⟫ = -F.f 8 (x 2) := by
    rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
  refine ⟨?_, neg_pos.2 (F.neg 8 2 (by decide))⟩
  simp only [inner_add_right, real_inner_smul_right, n8_36, n8_32, mul_zero, zero_add]

/-- Circle H Sector 1 (`α > 0, β > 0`): automatic facet signs are `N7 = 0`, `N5 < 0`, `N3, N6, N8 > 0`. -/
theorem circleH_sector1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    let v := α • (x 3 - x 6) + β • (x 3 - x 2)
    ⟪F.N 7, v⟫ = 0 ∧ ⟪F.N 5, v⟫ < 0 ∧ 0 < ⟪F.N 3, v⟫ ∧ 0 < ⟪F.N 6, v⟫ ∧ 0 < ⟪F.N 8, v⟫ := by
  obtain ⟨h5, d5⟩ := circleH_n5 F α β
  obtain ⟨h6, d6⟩ := circleH_n6 F α β
  obtain ⟨h8, d8⟩ := circleH_n8 F α β
  have n3_36 : ⟪F.N 3, x 3 - x 6⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
  have n3_32 : ⟪F.N 3, x 3 - x 2⟫ = -F.f 3 (x 2) := by
    rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
  have d36 : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have d32 : 0 < -F.f 3 (x 2) := neg_pos.2 (F.neg 3 2 (by decide))
  have h3 : ⟪F.N 3, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = α * (-F.f 3 (x 6)) + β * (-F.f 3 (x 2)) := by
    simp only [inner_add_right, real_inner_smul_right, n3_36, n3_32]
  refine ⟨circleH_n7_zero F α β, ?_, ?_, ?_, ?_⟩
  · rw [h5]; exact mul_neg_of_neg_of_pos (by linarith) d5
  · rw [h3]; exact add_pos (mul_pos hα d36) (mul_pos hβ d32)
  · rw [h6]; exact mul_pos hα d6
  · rw [h8]; exact mul_pos hβ d8

/-- Circle H Sector 2 (`α < 0 < β, α + β < 0`): automatic facet signs are
`N7 = 0`, `N1, N4, N5, N8 > 0`, `N6 < 0`. -/
theorem circleH_sector2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hα : α < 0) (hβ : 0 < β) (hαβ : α + β < 0) :
    let v := α • (x 3 - x 6) + β • (x 3 - x 2)
    ⟪F.N 7, v⟫ = 0 ∧ 0 < ⟪F.N 1, v⟫ ∧ 0 < ⟪F.N 4, v⟫ ∧ 0 < ⟪F.N 5, v⟫ ∧
      ⟪F.N 6, v⟫ < 0 ∧ 0 < ⟪F.N 8, v⟫ := by
  obtain ⟨h5, d5⟩ := circleH_n5 F α β
  obtain ⟨h6, d6⟩ := circleH_n6 F α β
  obtain ⟨h8, d8⟩ := circleH_n8 F α β
  have n1_36 : ⟪F.N 1, x 3 - x 6⟫ = F.f 1 (x 3) := by rw [F.inner_sub, F.zero 1 6 (by decide), sub_zero]
  have n1_32 : ⟪F.N 1, x 3 - x 2⟫ = F.f 1 (x 3) - F.f 1 (x 2) := F.inner_sub 1 3 2
  have h1 : ⟪F.N 1, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = (α + β) * F.f 1 (x 3) + β * (-F.f 1 (x 2)) := by
    simp only [inner_add_right, real_inner_smul_right, n1_36, n1_32]; ring
  have n4_36 : ⟪F.N 4, x 3 - x 6⟫ = F.f 4 (x 3) := by rw [F.inner_sub, F.zero 4 6 (by decide), sub_zero]
  have n4_32 : ⟪F.N 4, x 3 - x 2⟫ = F.f 4 (x 3) - F.f 4 (x 2) := F.inner_sub 4 3 2
  have h4 : ⟪F.N 4, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = (α + β) * F.f 4 (x 3) + β * (-F.f 4 (x 2)) := by
    simp only [inner_add_right, real_inner_smul_right, n4_36, n4_32]; ring
  refine ⟨circleH_n7_zero F α β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact add_pos (mul_pos_of_neg_of_neg hαβ (F.neg 1 3 (by decide))) (mul_pos hβ (neg_pos.2 (F.neg 1 2 (by decide))))
  · rw [h4]; exact add_pos (mul_pos_of_neg_of_neg hαβ (F.neg 4 3 (by decide))) (mul_pos hβ (neg_pos.2 (F.neg 4 2 (by decide))))
  · rw [h5]; exact mul_pos (by linarith) d5
  · rw [h6]; exact mul_neg_of_neg_of_pos hα d6
  · rw [h8]; exact mul_pos hβ d8

/-- Circle H Sector 3 (mirror of Sector 2: `β < 0 < α, α + β < 0`): automatic facet signs are
`N7 = 0`, `N0, N2, N5, N6 > 0`, `N8 < 0`. -/
theorem circleH_sector3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {α β : ℝ}
    (hβ : β < 0) (hα : 0 < α) (hαβ : α + β < 0) :
    let v := α • (x 3 - x 6) + β • (x 3 - x 2)
    ⟪F.N 7, v⟫ = 0 ∧ 0 < ⟪F.N 0, v⟫ ∧ 0 < ⟪F.N 2, v⟫ ∧ 0 < ⟪F.N 5, v⟫ ∧
      0 < ⟪F.N 6, v⟫ ∧ ⟪F.N 8, v⟫ < 0 := by
  obtain ⟨h5, d5⟩ := circleH_n5 F α β
  obtain ⟨h6, d6⟩ := circleH_n6 F α β
  obtain ⟨h8, d8⟩ := circleH_n8 F α β
  have n0_36 : ⟪F.N 0, x 3 - x 6⟫ = F.f 0 (x 3) - F.f 0 (x 6) := F.inner_sub 0 3 6
  have n0_32 : ⟪F.N 0, x 3 - x 2⟫ = F.f 0 (x 3) := by rw [F.inner_sub, F.zero 0 2 (by decide), sub_zero]
  have h0 : ⟪F.N 0, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = (α + β) * F.f 0 (x 3) + α * (-F.f 0 (x 6)) := by
    simp only [inner_add_right, real_inner_smul_right, n0_36, n0_32]; ring
  have n2_36 : ⟪F.N 2, x 3 - x 6⟫ = F.f 2 (x 3) - F.f 2 (x 6) := F.inner_sub 2 3 6
  have n2_32 : ⟪F.N 2, x 3 - x 2⟫ = F.f 2 (x 3) := by rw [F.inner_sub, F.zero 2 2 (by decide), sub_zero]
  have h2 : ⟪F.N 2, α • (x 3 - x 6) + β • (x 3 - x 2)⟫ = (α + β) * F.f 2 (x 3) + α * (-F.f 2 (x 6)) := by
    simp only [inner_add_right, real_inner_smul_right, n2_36, n2_32]; ring
  refine ⟨circleH_n7_zero F α β, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact add_pos (mul_pos_of_neg_of_neg hαβ (F.neg 0 3 (by decide))) (mul_pos hα (neg_pos.2 (F.neg 0 6 (by decide))))
  · rw [h2]; exact add_pos (mul_pos_of_neg_of_neg hαβ (F.neg 2 3 (by decide))) (mul_pos hα (neg_pos.2 (F.neg 2 6 (by decide))))
  · rw [h5]; exact mul_pos (by linarith) d5
  · rw [h6]; exact mul_pos hα d6
  · rw [h8]; exact mul_neg_of_neg_of_pos hβ d8


end Minimality.CircleH
