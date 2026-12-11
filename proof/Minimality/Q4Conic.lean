module

public import Minimality.RimCellClosed

@[expose] public section

set_option autoImplicit false

namespace Minimality.Q4Conic

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell

/-- Generic: a nonzero vector that is a nonnegative combination of the `d p` pairs positively
with some `d p`. -/
theorem pos_of_conic {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Finset ι) (d : ι → V) (β : ι → ℝ) (hβ : ∀ p ∈ P, 0 ≤ β p) {g : V}
    (hg : g = ∑ p ∈ P, β p • d p) (hne : g ≠ 0) : ∃ p ∈ P, 0 < ⟪d p, g⟫ := by
  by_contra H
  push Not at H
  have h0 : ⟪g, g⟫ ≤ 0 := by
    have e : ⟪g, g⟫ = ∑ p ∈ P, ⟪β p • d p, g⟫ := by
      nth_rewrite 1 [hg]; exact sum_inner _ _ _
    rw [e]
    refine Finset.sum_nonpos fun p hp => ?_
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (hβ p hp) (H p hp)
  have := real_inner_self_pos.2 hne
  linarith

theorem neg_of_conic {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : Finset ι) (d : ι → V) (β : ι → ℝ) (hβ : ∀ p ∈ P, 0 ≤ β p) {g : V}
    (hg : g = -∑ p ∈ P, β p • d p) (hne : g ≠ 0) : ∃ p ∈ P, ⟪d p, g⟫ < 0 := by
  have := pos_of_conic P d β hβ (g := -g) (by rw [hg, neg_neg]) (neg_ne_zero.2 hne)
  obtain ⟨p, hp, h⟩ := this
  exact ⟨p, hp, by rw [inner_neg_right] at h; linarith⟩

variable {n m : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}

/-- Q4 with `hp` discharged by a conic decomposition of `g'` over the diagonal pairs. -/
theorem isRupert_of_q4_conic (F : S0xFac m S x) (hx : Function.Injective x)
    {c : ZMod 4 → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {a g g' : ℝ³} (ha : CellAt F U Dn a)
    (hg : CellLe F U Dn g) (hg' : CellLe F U Dn g')
    (hn : ∃ p ∈ diagPairs, ⟪x (c p.1) - x (c p.2), g⟫ < 0)
    (β : ZMod 4 × ZMod 4 → ℝ) (hβ : ∀ p ∈ diagPairs, 0 ≤ β p)
    (hdec : g' = ∑ p ∈ diagPairs, β p • (x (c p.1) - x (c p.2))) (hne : g' ≠ 0) :
    IsRupert (univ.image x) :=
  isRupert_of_closedCell_q4 F hx hc hcyc ha hg hg' hn
    (pos_of_conic diagPairs (fun p => x (c p.1) - x (c p.2)) β hβ hdec hne)

/-- Symmetric: `hn` discharged. -/
theorem isRupert_of_q4_conic' (F : S0xFac m S x) (hx : Function.Injective x)
    {c : ZMod 4 → Fin n} (hc : Function.Injective c) {U Dn : Finset (Fin m)}
    (hcyc : S0xCycUD S c U Dn) {a g g' : ℝ³} (ha : CellAt F U Dn a)
    (hg : CellLe F U Dn g) (hg' : CellLe F U Dn g')
    (β : ZMod 4 × ZMod 4 → ℝ) (hβ : ∀ p ∈ diagPairs, 0 ≤ β p)
    (hdec : g = -∑ p ∈ diagPairs, β p • (x (c p.1) - x (c p.2))) (hne : g ≠ 0)
    (hp : ∃ p ∈ diagPairs, 0 < ⟪x (c p.1) - x (c p.2), g'⟫) :
    IsRupert (univ.image x) :=
  isRupert_of_closedCell_q4 F hx hc hcyc ha hg hg'
    (neg_of_conic diagPairs (fun p => x (c p.1) - x (c p.2)) β hβ hdec hne) hp

/-- Satisfiability of the conic hypotheses: in `ℝ` with `d p = 1`, `β = 1`. -/
example : ∃ p ∈ ({0, 1} : Finset ℕ), 0 < ⟪(fun _ : ℕ => (1:ℝ)) p, (2:ℝ)⟫ :=
  pos_of_conic ({0, 1} : Finset ℕ) (fun _ => (1:ℝ)) (fun _ => 1) (fun _ _ => zero_le_one)
    (by simp) (by norm_num)

end Minimality.Q4Conic
