module

public import MathlibSubset
public import Minimality.Type29.Arc6

/-!
# Type 29: the rows of the three 4-rims 0143, 1235, 1435

`rimSgn` has the signs of the facings on the open cone of each rim, `rimPair` its four rows, and `strict_rows` says that a Nopert satisfies the rows at every view of the open cone.
-/


@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5

namespace Minimality.H29.RimCerts

/-- Signs of the facings `f0..f8` on the cones 0143, 1235, 1435 (V-sense; these are the Lean views `Y`). -/
def rimSgn : Fin 3 → Fin 9 → ℝ :=
  ![![-1, 1, -1, 1, -1, 1, -1, 1, 1], ![-1, -1, -1, -1, 1, 1, 1, 1, 1], ![-1, -1, -1, -1, -1, 1, -1, 1, 1]]

/-- The open cone. -/
def ConeS (σ : Fin 9 → ℝ) (a b h c e k s t : ℝ) (v : Fin 3 → ℝ) : Prop :=
  ∀ i, 0 < σ i * ffp a b h c e k s t (v 0) (v 1) (v 2) i

/-- The four rows `z_i <= z_j` of each rim, as pairs `(i, j)`: `<x_i, Y> <= <x_j, Y>`. -/
def rimPair : Fin 3 → Fin 4 → Fin 7 × Fin 7 :=
  ![![(1, 0), (1, 4), (3, 0), (3, 4)], ![(2, 1), (2, 3), (5, 1), (5, 3)], ![(1, 4), (1, 5), (3, 4), (3, 5)]]

/-- Coordinates of `x_k - x_1` in `P = x4 - x1`, `Q = x5 - x1`, `R = x3 - x1`. -/
def rimCpt (a b h c e k s t : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![-a, b, h], ![0, 0, 0], ![-c, -e, k], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0], ![s, t, 0]]

section geom
variable {x : Fin 7 → ℝ³}

theorem coord (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (j : Fin 7) :
    x j - x 1 = rimCpt a b h c e k s t j 0 • (x 4 - x 1) + rimCpt a b h c e k s t j 1 • (x 5 - x 1)
      + rimCpt a b h c e k s t j 2 • (x 3 - x 1) := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := L
  fin_cases j
  · have key : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by nf29_vec N
    simpa [rimCpt] using key
  · simp [rimCpt]
  · have key : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by nf29_vec N
    simpa [rimCpt] using key
  · simp [rimCpt]
  · simp [rimCpt]
  · simp [rimCpt]
  · have key : x 6 - x 1 = N.s • (x 4 - x 1) + N.t • (x 5 - x 1) := by nf29_vec N
    simpa [rimCpt] using key

lemma sgnNeg {σ f : ℝ} (h : σ = -1) (hv : 0 < σ * f) : f < 0 := by subst h; linarith
lemma sgnPos {σ f : ℝ} (h : σ = 1) (hv : 0 < σ * f) : 0 < f := by subst h; linarith

private theorem strict0 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (hb0 : 0 < N.b0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 0) a b h c e k s t v) :
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 0, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnPos (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnPos (by simp [rimSgn]) (hv 3)
  have f4 := sgnNeg (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnNeg (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows0143 N hN hb0 0 f5 (Dn_of_p L (Or.inl f0)) (Up_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Up_of_p L (Or.inl f3)) (Dn_of_p L (Or.inl f4)) (Dn_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

private theorem strict1 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 1) a b h c e k s t v) :
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 2, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnNeg (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnNeg (by simp [rimSgn]) (hv 3)
  have f4 := sgnPos (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnPos (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows1235 N hN ha2 0 f5 (Dn_of_p L (Or.inl f0)) (Dn_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Up_of_p L (Or.inl f4)) (Up_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

private theorem strict2 (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) {a b h c e k s t : ℝ}
    (L : Lt N a b h c e k s t) {v : Fin 3 → ℝ} (hv : ConeS (rimSgn 2) a b h c e k s t v) :
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 4, Y N (v 0) (v 1) (v 2)⟫ ∧
    ⟪x 3, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x 5, Y N (v 0) (v 1) (v 2)⟫ := by
  have f0 := sgnNeg (by simp [rimSgn]) (hv 0)
  have f1 := sgnNeg (by simp [rimSgn]) (hv 1)
  have f2 := sgnNeg (by simp [rimSgn]) (hv 2)
  have f3 := sgnNeg (by simp [rimSgn]) (hv 3)
  have f4 := sgnNeg (by simp [rimSgn]) (hv 4)
  have f5 := sgnPos (by simp [rimSgn]) (hv 5)
  have f6 := sgnNeg (by simp [rimSgn]) (hv 6)
  have f7 := sgnPos (by simp [rimSgn]) (hv 7)
  have f8 := sgnPos (by simp [rimSgn]) (hv 8)
  rw [ffp_5] at f5
  exact rows1435 N hN 0 f5 (Dn_of_p L (Or.inl f0)) (Dn_of_p L (Or.inl f1)) (Dn_of_p L (Or.inl f2))
    (Dn_of_p L (Or.inl f3)) (Dn_of_p L (Or.inl f4)) (Dn_of_p L (Or.inl f6)) (Up_of_p L (Or.inl f7))
    (Up_of_p L (Or.inl f8))

theorem strict_rows (N : NF29 x) (hN : IsFirstOrderNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (m : Fin 3) {v : Fin 3 → ℝ}
    (hv : ConeS (rimSgn m) a b h c e k s t v) (i : Fin 4) :
    ⟪x (rimPair m i).1, Y N (v 0) (v 1) (v 2)⟫ ≤ ⟪x (rimPair m i).2, Y N (v 0) (v 1) (v 2)⟫ := by
  fin_cases m
  · obtain ⟨r1, r2, r3, r4⟩ := strict0 N hN hb0 L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict1 N hN ha2 L hv
    fin_cases i
    exacts [r1, r2, r3, r4]
  · obtain ⟨r1, r2, r3, r4⟩ := strict2 N hN L hv
    fin_cases i
    exacts [r1, r2, r3, r4]

end geom

end Minimality.H29.RimCerts
