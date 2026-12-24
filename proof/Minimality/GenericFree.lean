module

public import Minimality.GenericLeaves
public import Minimality.SplitEdgePlane
public import Minimality.SplitRows

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.Gen

open Minimality Minimality.H21 Minimality.Split

/-- **Generic first-order free view.**  Some nonzero view `w` at which the solid `univ.image x` is first-order
free (`Split.FreeAt`).  This is the common target of every SplitRows / Edge-Plane leaf. -/
def FreeAny {n : ℕ} (x : Fin n → ℝ³) : Prop :=
  ∃ w : ℝ³, w ≠ 0 ∧ Split.FreeAt (univ.image x) w

theorem freeAny_isLocallyRupert {n : ℕ} {x : Fin n → ℝ³} (h : FreeAny x) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨w, hw, hf⟩ := h
  exact FreeAt.isLocallyRupert hw hf

/-- Every generic Edge-Plane view is a free view. -/
theorem freeAny_of_edgePlaneAny {n : ℕ} {x : Fin n → ℝ³} (h : EdgePlaneAny x) : FreeAny x := by
  rcases h with ⟨k, hne, lab, w, a, s, α, μ, hk, hinj, hrim, hhid, hD, hrows⟩
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hD
  exact ⟨w, hw, freeAt_of_edgePlane hk x w lab hinj hrim hhid a s α μ hD hrows⟩

/-- Every generic split-pair view is a free view (via `splitAny_edgePlaneAny`; same hypotheses as
`splitAny_isLocallyRupert`). -/
theorem freeAny_of_splitAny {m n : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (hx : Function.Injective x)
    (hsep : ∀ i j : Fin n, j ≠ i → ∃ t : Fin m, i ∈ S t ∧ j ∉ S t)
    (h : SplitAny F) : FreeAny x :=
  freeAny_of_edgePlaneAny (splitAny_edgePlaneAny F hx hsep h)

end Minimality.Gen
