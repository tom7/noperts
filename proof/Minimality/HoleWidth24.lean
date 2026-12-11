module

public import Minimality.Type24HoleStatement

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24

namespace Minimality.HoleWidth24

/-- The seven points of a type-24 facet witness are not collinear (faces `A = {0,1,2}`, `B = {0,1,6}`). -/
theorem not_collinear_of_fac24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ¬ Collinear ℝ ((univ.image x : Finset ℝ³) : Set ℝ³) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p, v, hv⟩ := hcol
  have hm : ∀ i : Fin 7, x i ∈ ((univ.image x : Finset ℝ³) : Set ℝ³) := fun i => by simp
  obtain ⟨r1, h1⟩ := hv _ (hm 1)
  obtain ⟨r2, h2⟩ := hv _ (hm 2)
  obtain ⟨r6, h6⟩ := hv _ (hm 6)
  -- face A (t = 0) vanishes at x1, x2 and is negative at x6; face B (t = 1) separates x1 from x2
  have hA1 : F.f 0 (x 1) = 0 := F.zero 0 1 (by decide)
  have hA2 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have hA6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hB1 : F.f 1 (x 1) = 0 := F.zero 1 1 (by decide)
  have hB2 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  have eA21 := F.hN 0 (x 2) (x 1)
  have eA61 := F.hN 0 (x 6) (x 1)
  have eB21 := F.hN 1 (x 2) (x 1)
  have d21 : x 2 - x 1 = (r2 - r1) • v := by rw [h1, h2]; simp only [vadd_eq_add]; rw [sub_smul]; abel
  have d61 : x 6 - x 1 = (r6 - r1) • v := by rw [h1, h6]; simp only [vadd_eq_add]; rw [sub_smul]; abel
  rw [d21, inner_smul_right] at eA21 eB21
  rw [d61, inner_smul_right] at eA61
  have hr : r2 - r1 ≠ 0 := by
    intro h; rw [h, zero_mul] at eB21; linarith
  have hNv : ⟪F.N 0, v⟫ = 0 := by
    have : (r2 - r1) * ⟪F.N 0, v⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr
  rw [hNv, mul_zero] at eA61
  linarith

/-- **Fatness on the hole, no solidity hypothesis.**  Every directional width of a `HoleLeaf` point is at least
`thinAlpha 7 = 1/39050880000` times every pairwise distance (box lemma). -/
theorem holeLeaf_width {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : HoleLeaf x F)
    (n : ℝ³) (hnn : ⟪n, n⟫ = 1) (w : ℝ) (hpair : ∀ i j, |⟪n, x i - x j⟫| ≤ w) (i j : Fin 7) :
    thinAlpha 7 * ‖x i - x j‖ ≤ w := by
  classical
  refine le_of_not_gt fun hlt => h.2.2.2.2.2.1 ?_
  have hne : (univ.image x).Nonempty := ⟨x i, mem_image_of_mem _ (mem_univ _)⟩
  obtain ⟨v0, hv0, hmin⟩ := (univ.image x).exists_min_image (fun v => ⟪n, v⟫) hne
  refine boxApplies_of_thin (univ.image x) 7 (card_image_le.trans (by simp)) (not_collinear_of_fac24 F)
    n hnn ⟪n, v0⟫ w ?_ (x i) (x j) (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _)) hlt
  intro v hv
  refine ⟨hmin v hv, ?_⟩
  obtain ⟨a, -, rfl⟩ := mem_image.1 hv
  obtain ⟨b, -, rfl⟩ := mem_image.1 hv0
  have := hpair a b
  rw [inner_sub_right] at this
  linarith [(abs_le.1 this).2]

/-- The same on `Hole24`, with the explicit constant. -/
theorem hole24_width {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F)
    (n : ℝ³) (hnn : ⟪n, n⟫ = 1) (w : ℝ) (hpair : ∀ i j, |⟪n, x i - x j⟫| ≤ w) (i j : Fin 7) :
    ‖x i - x j‖ ≤ 39050880000 * w := by
  have := holeLeaf_width h.1 n hnn w hpair i j
  rw [thinAlpha_seven] at this
  linarith

end Minimality.HoleWidth24
