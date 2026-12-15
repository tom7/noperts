module

public import Minimality.EdgePlaneLevel
public import Minimality.Type24EPHide
public import Minimality.Type24WDCell
public import Minimality.Sym24Transport

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# E8 (A471): the level edge 2-3 on the circle 236 is an Edge-Plane view

View `u` (the negative of Carbon's `w(k23) - eps N7`), pentagon rim `3-2-1-0-4` (= `[3,4,0,1,2]` reversed) hiding `5`, `6`,
edge `3 -> 2` exactly level.
-/

namespace Minimality.E8Level

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.Sym

/-- pentagon `0-1-2-3-4` rotated: `3,4,0,1,2`. -/
def cE8 : ZMod 5 → Fin 7 := ![3, 4, 0, 1, 2]

theorem cE8_inj : Function.Injective cE8 := by decide
theorem cE8_cyc : S0xCycOK s0x_S24 cE8 T24.EH.patA := by decide

theorem e8_level {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u : ℝ³)
    (hN0 : ⟪F.N 0, u⟫ < 0) (hN1 : 0 < ⟪F.N 1, u⟫) (hN2 : ⟪F.N 2, u⟫ < 0) (hN3 : ⟪F.N 3, u⟫ < 0)
    (hN4 : 0 < ⟪F.N 4, u⟫) (hN5 : 0 < ⟪F.N 5, u⟫) (hN6 : ⟪F.N 6, u⟫ < 0) (hN7 : 0 < ⟪F.N 7, u⟫)
    (hN8 : 0 < ⟪F.N 8, u⟫)
    (hlev : ⟪x 3 - x 2, u⟫ = 0)
    (hor : 0 < Split.det3 (x 2 - x 3) (x 1 - x 3) u)
    (hside0 : 0 < ⟪x 0 - x 3, u⟫) (hside1 : 0 < ⟪x 1 - x 3, u⟫) (hside4 : 0 < ⟪x 4 - x 3, u⟫)
    (hconv : 0 < Split.det3 (x 2 - x 1) (x 4 - x 3) u)
    (h6 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) u ∧ 0 < Split.det3 (q - p) (x 6 - p) u ∧
      0 < Split.det3 (r - q) (x 6 - q) u ∧ 0 < Split.det3 (p - r) (x 6 - r) u) :
    Gen.EdgePlaneAny x := by
  have hfac : ∀ t, (T24.EH.patA t = true → 0 < ⟪F.N t, u⟫) ∧ (T24.EH.patA t = false → ⟪F.N t, u⟫ < 0) := by
    intro t
    fin_cases t <;> simp [T24.EH.patA] <;> assumption
  obtain ⟨hinj, hrim⟩ := T24.EH.strictRimN_of_facets F (by norm_num : 3 ≤ 5) cE8 cE8_inj T24.EH.patA cE8_cyc u hfac
    (fun i => cE8 (-i)) (Or.inr rfl) hor
  have hH : Split.HiddenInTriangles x u (fun i => cE8 (-i)) := by
    intro m hm
    have hm56 : m = 5 ∨ m = 6 := by
      fin_cases m
      · exact absurd (by decide : (0 : Fin 7) = cE8 (-3)) (hm 3)
      · exact absurd (by decide : (1 : Fin 7) = cE8 (-2)) (hm 2)
      · exact absurd (by decide : (2 : Fin 7) = cE8 (-1)) (hm 1)
      · exact absurd (by decide : (3 : Fin 7) = cE8 (-0)) (hm 0)
      · exact absurd (by decide : (4 : Fin 7) = cE8 (-4)) (hm 4)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hm56 with rfl | rfl
    · obtain ⟨p, hp, q, hq, r, hr, h1, h2, h3, h4⟩ :=
        T24.TwoCone.hidden_of_three_facets F 5 0 3 2 3 6 2
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hN3 hN6 hN2
      have hsub : ∀ y ∈ ({x 0, x 3, x 2} : Finset ℝ³), y ∈ univ.image x := fun y hy => by
        simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> exact mem_image_of_mem x (mem_univ _)
      exact ⟨p, hsub p hp, q, hsub q hq, r, hsub r hr, h1, h2, h3, h4⟩
    · exact h6
  refine Split.Level.edgePlaneAny_of_level_extremum (by norm_num : 3 ≤ 5) x (fun i => cE8 (-i)) hinj u hrim hH 0
    ?_ 1 (Or.inl rfl) ?_ ?_
  · have : x 2 - x 3 = -(x 3 - x 2) := by abel
    show ⟪x 2 - x 3, u⟫ = 0
    rw [this, inner_neg_left, hlev, neg_zero]
  · intro j hj0 hj1
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd rfl hj1
    · show 0 < 1 * ⟪x 1 - x 3, u⟫; linarith
    · show 0 < 1 * ⟪x 0 - x 3, u⟫; linarith
    · show 0 < 1 * ⟪x 4 - x 3, u⟫; linarith
  · show Split.det3 (x 3 - x 4) (x 1 - x 2) u < 0
    simp only [Split.det3, PiLp.sub_apply] at hconv ⊢
    linarith

/-- **E8' (the `pi24` mirror)**: rim `6-1-0-5-...` i.e. level edge `3 - 6`, depths of `0, 1, 5` above `x 3`,
hiding `2` and `4`. -/
theorem e8_level_mirror {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (u : ℝ³)
    (hN1 : ⟪F.N 1, u⟫ < 0) (hN0 : 0 < ⟪F.N 0, u⟫) (hN4 : ⟪F.N 4, u⟫ < 0) (hN3 : ⟪F.N 3, u⟫ < 0)
    (hN2 : 0 < ⟪F.N 2, u⟫) (hN5 : 0 < ⟪F.N 5, u⟫) (hN8 : ⟪F.N 8, u⟫ < 0) (hN7 : 0 < ⟪F.N 7, u⟫)
    (hN6 : 0 < ⟪F.N 6, u⟫)
    (hlev : ⟪x 3 - x 6, u⟫ = 0)
    (hor : 0 < Split.det3 (x 6 - x 3) (x 1 - x 3) u)
    (hside0 : 0 < ⟪x 0 - x 3, u⟫) (hside1 : 0 < ⟪x 1 - x 3, u⟫) (hside5 : 0 < ⟪x 5 - x 3, u⟫)
    (hconv : 0 < Split.det3 (x 6 - x 1) (x 5 - x 3) u)
    (h2 : ∃ p ∈ univ.image x, ∃ q ∈ univ.image x, ∃ r ∈ univ.image x,
      0 < Split.det3 (q - p) (r - p) u ∧ 0 < Split.det3 (q - p) (x 2 - p) u ∧
      0 < Split.det3 (r - q) (x 2 - q) u ∧ 0 < Split.det3 (p - r) (x 2 - r) u) :
    Gen.EdgePlaneAny x := by
  have mem : ∀ z ∈ (univ.image x : Finset ℝ³), z ∈ (univ.image (x ∘ pi24) : Finset ℝ³) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.1 hz
    exact mem_image.2 ⟨pi24.symm i, mem_univ _, by simp⟩
  obtain ⟨p, hp, q, hq, r, hr, g1, g2, g3, g4⟩ := h2
  refine T24.EH.edgePlaneAny_of_comp pi24 (y := x)
    (e8_level (sym24 F) u hN1 hN0 hN4 hN3 hN2 hN5 hN8 hN7 hN6 hlev hor hside0 hside1 hside5 hconv
      ⟨p, mem p hp, q, mem q hq, r, mem r hr, g1, g2, g3, g4⟩)

end Minimality.E8Level

