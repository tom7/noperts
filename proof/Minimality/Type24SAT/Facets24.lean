module

public import Minimality.SilS0XC

@[expose] public section

/-!
# Type 24: the facets and their orientations

`s0x_S24` is the facet family of type 24 (`A..I = 0..8`).  An `F : S0xFac 9 s0x_S24 y` (the generic machinery of
`Minimality.SilS0XC`) on `y : Fin 7 → ℝ³` is nine affine functionals vanishing on the facet's vertices and negative at the
others.  So the points are distinct (`H24.SAT.inj_of_fac`).

The structure fixes the combinatorics but not the orientation.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
open scoped RealInnerProductSpace

namespace Minimality.T24.SAT
open Minimality Minimality.H21

/-- Facet vertex sets of type 24, `A..I = 0..8` (the order of `faces`). -/
def s0x_S24 : Fin 9 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 1, 6}, {0, 2, 5}, {0, 3, 4, 5}, {0, 4, 6}, {1, 2, 6}, {2, 3, 5}, {2, 3, 6}, {3, 4, 6}]

theorem s24_off : ∀ t : Fin 9, ∃ j i : Fin 7, j ∈ s0x_S24 t ∧ i ∉ s0x_S24 t := by decide +kernel

section
variable {y : Fin 7 → ℝ³}

theorem nn24 (F : S0xFac 9 s0x_S24 y) (t : Fin 9) : 0 < ⟪F.N t, F.N t⟫ := by
  obtain ⟨j, i, hj, hi⟩ := s24_off t
  have h := F.neg t i hi
  have h0 := F.zero t j hj
  have : ⟪F.N t, y j - y i⟫ = F.f t (y j) - F.f t (y i) := (F.hN t _ _).symm
  refine real_inner_self_pos.mpr fun h0' => ?_
  rw [h0'] at this
  simp at this
  linarith

/-- On a facet, the vectors between its points are orthogonal to its normal. -/
theorem perp24 (F : S0xFac 9 s0x_S24 y) (t : Fin 9) (i j : Fin 7) (hi : i ∈ s0x_S24 t) (hj : j ∈ s0x_S24 t) :
    ⟪F.N t, y i - y j⟫ = 0 := by
  rw [F.inner_sub, F.zero t i hi, F.zero t j hj]; ring

/-- Off the facet: `⟪N, x p - x s⟫ > 0`. -/
theorem off24 (F : S0xFac 9 s0x_S24 y) (t : Fin 9) (p s : Fin 7) (hp : p ∈ s0x_S24 t) (hs : s ∉ s0x_S24 t) :
    0 < ⟪F.N t, y p - y s⟫ := by
  rw [F.inner_sub, F.zero t p hp]; have := F.neg t s hs; linarith

end

end Minimality.T24.SAT

namespace Minimality.H24.SAT
open Minimality Minimality.H21 Minimality.T24.SAT

/-- The points of a type 24 shape are distinct (each pair is separated by a facet). -/
theorem inj_of_fac {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Function.Injective x := by
  have key : ∀ i j : Fin 7, i ≠ j → ∃ t : Fin 9, i ∈ s0x_S24 t ∧ j ∉ s0x_S24 t := by decide +kernel
  intro i j hij
  by_contra hne
  obtain ⟨t, hi, hj⟩ := key i j hne
  have h1 := F.zero t i hi
  have h2 := F.neg t j hj
  rw [hij] at h1
  linarith

end Minimality.H24.SAT
