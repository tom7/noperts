module

public import Minimality.Type29RimCert12
public import Minimality.Type29Exchange

/-!
# Type 29: rim certificates with extra rows, and the exchange of 3 and 4

`RimCertL12` (Type29RimCert12.lean) is a nonnegative combination of the failure rows of the twelve quadrilateral rims.  `RimCertE` adds finitely many further rows `z_i ≤ z_j` at given views, each with a
nonnegative multiplier; `rim_certE_false` closes every solid on which these rows are known to hold.

`exchange` (Type29Exchange.lean) gives such rows, in two cases, at the view along the edge 34: either `z5 ≤ z6` and `z5 ≤ z0`, or `z6 ≤ z5` and `z0 ≤ z2` (depths at `Y N (-1) 0 1`).  `RimCertX` asks for a
certificate in each case.  The metric does not occur in it.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.RimCerts12

namespace Minimality.H29.RimCertsX

/-- A row `z_i ≤ z_j` at the view `Y N (v 0) (v 1) (v 2)`: the pair `(i, j)` and the coefficients `v`. -/
abbrev Row := (Fin 7 × Fin 7) × (Fin 3 → ℝ)

/-- The total coefficient `j` of the twelve rims and of the extra rows `E` with multipliers `μ`. -/
def rimSumE (a b h c e k s t : ℝ) (V : Fin 12 → Fin 4 → Fin 3 → ℝ) {n : ℕ} (E : Fin n → Row) (μ : Fin n → ℝ) (j : Fin 6) : ℝ :=
  rimSum12 a b h c e k s t V j + ∑ r, μ r * rimRowC a b h c e k s t (E r).1 (E r).2 j

/-- **The certificate with extra rows.** -/
def RimCertE (a b h c e k s t : ℝ) {n : ℕ} (E : Fin n → Row) : Prop :=
  ∃ (V : Fin 12 → Fin 4 → Fin 3 → ℝ) (I : Fin 12 → Fin 3 → ℝ) (μ : Fin n → ℝ),
    (∀ m i, ConeW (rimSgn12 m) a b h c e k s t (V m i)) ∧
    (∀ m, ConeS (rimSgn12 m) a b h c e k s t (I m) ∨ ∀ i, V m i = 0) ∧ (∀ r, 0 ≤ μ r) ∧
    0 ≤ rimSumE a b h c e k s t V E μ 0 ∧ 0 ≤ rimSumE a b h c e k s t V E μ 1 ∧ 0 ≤ rimSumE a b h c e k s t V E μ 2 ∧
    (0 < rimSumE a b h c e k s t V E μ 0 ∨ 0 < rimSumE a b h c e k s t V E μ 1 ∨ 0 < rimSumE a b h c e k s t V E μ 2) ∧
    rimSumE a b h c e k s t V E μ 3 ≤ 0 ∧ rimSumE a b h c e k s t V E μ 4 ≤ 0 ∧ rimSumE a b h c e k s t V E μ 5 ≤ 0

variable {x : Fin 7 → ℝ³}

/-- No Nopert of type 29 under `OB6` has a certificate whose extra rows hold for it. -/
theorem rim_certE_false (N : NF29 x) (hN : IsNopert (univ.image x)) (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (hOB : OB6 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) {n : ℕ} {E : Fin n → Row}
    (hE : ∀ r, ⟪x (E r).1.1, Y N ((E r).2 0) ((E r).2 1) ((E r).2 2)⟫ ≤ ⟪x (E r).1.2, Y N ((E r).2 0) ((E r).2 1) ((E r).2 2)⟫)
    (R : RimCertE a b h c e k s t E) : False := by
  obtain ⟨V, I, μ, hVc, hI, hμ, d0, d1, d2, hd, o3, o4, o5⟩ := R
  have hrow : ∀ m i, lin6 (rimRowC a b h c e k s t (rimPair12 m i) (V m i)) ⟪x 3 - x 6, x 3 - x 6⟫
      ⟪x 4 - x 6, x 4 - x 6⟫ ⟪x 5 - x 6, x 5 - x 6⟫ ⟪x 3 - x 6, x 4 - x 6⟫ ⟪x 3 - x 6, x 5 - x 6⟫
      ⟪x 4 - x 6, x 5 - x 6⟫ ≤ 0 := by
    intro m i
    have hz : ⟪x (rimPair12 m i).1, Y N (V m i 0) (V m i 1) (V m i 2)⟫ ≤
        ⟪x (rimPair12 m i).2, Y N (V m i 0) (V m i 1) (V m i 2)⟫ := by
      rcases hI m with hs | h0
      · exact weak_rows12 N hN ha2 hb0 L m hs (hVc m i) i
      · have : V m i = 0 := h0 i
        rw [this]
        simp [Y]
    exact row_lin N L hz
  have inj : ∀ p : Fin 7, p ≠ 6 → 0 < ⟪x p - x 6, x p - x 6⟫ := fun p hp =>
    real_inner_self_pos.2 (sub_ne_zero.2 (fun h => hp (N.inj h)))
  obtain ⟨o1, o2, o3'⟩ := hOB
  refine cert_general_le (univ : Finset ((Fin 12 × Fin 4) ⊕ Fin n))
    (Sum.elim (fun z => rimRowC a b h c e k s t (rimPair12 z.1 z.2) (V z.1 z.2)) (fun r => rimRowC a b h c e k s t (E r).1 (E r).2))
    (Sum.elim (fun _ => 1) μ) (fun z _ => ?_) (fun z _ => ?_) (inj 3 (by decide)) (inj 4 (by decide))
    (inj 5 (by decide)) o1 o2 o3' ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rcases z with z | r
    · exact zero_le_one
    · exact hμ r
  · rcases z with z | r
    · exact hrow z.1 z.2
    · exact row_lin N L (hE r)
  all_goals
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, Fintype.sum_prod_type]
    assumption

/-! ### The two cases of the exchange lemma -/

/-- The view along the edge 34. -/
def v34 : Fin 3 → ℝ := ![-1, 0, 1]

theorem inner_Y34 (N : NF29 x) (p : Fin 7) : ⟪x p, Y N (v34 0) (v34 1) (v34 2)⟫ = -⟪x p, x 3 - x 4⟫ := by
  have : Y N (v34 0) (v34 1) (v34 2) = -(x 3 - x 4) := by
    simp only [Y, v34, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  rw [this, inner_neg_right]

end Minimality.H29.RimCertsX
