module

public import Mathlib
public import Minimality.Tilt
public import Minimality.RimCellConv
public import Minimality.CornerEQCert
public import Minimality.PivotOB1

/-!
# Lemma PIV-DC + Spin-DC: pivot triples plus linear-motion tilt items, uniform over the OB1 cone

`isRupert_of_pivot_spin_ob1` extends `isRupert_of_pivot_ob1`.  Besides the pivot triples there are
finitely many items `i`, each a view `v i`, a spin `sg i` and a linear map `A i : R^6 -> R^3` of the six
Gram entries; the motion at the frame `E` is `ω = E^{-T} σ`, `τ = E (A g) / det E`.  The frame identity
(`tilt_row`) gives: the `TiltCert` row of the vertex `y` equals exactly `det(p, u(y), v)` with
`u(y) = σ × (G y) + A g` (factor `1`), and `tr(G M) = det(p, u(y), v)` for the explicit symmetric `M`
of `spinM` (`tr_spinM`).  The certificate is, for every choice of one corner row per item, weights with
`S = ∑ α N_t + ∑ μ_i M_i` in the dual cone (`S_aa ≥ 0`, some `S_aa > 0`, `S_ab ≤ √(S_aa S_bb)`).
-/

set_option autoImplicit false

namespace Minimality.CornerEQ

@[expose] public section

open Finset Matrix
open Minimality.RimCell

/-- cross product on coordinate vectors -/
def crossF (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- coordinate determinant of three vectors -/
noncomputable def fdet (a b c : Fin 3 → ℝ) : ℝ := (Matrix.of ![a, b, c]).det

/-- the row matrix `M` with `tr(G M) = det(p, u(y), v)` for symmetric `G` -/
noncomputable def spinM (σ : Fin 3 → ℝ) (A : Fin 3 → Fin 6 → ℝ) (v p y : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a b =>
    (crossF (crossF v p) σ a * y b + crossF (crossF v p) σ b * y a) / 2 +
    (let w : Fin 6 → ℝ := fun k => ∑ c, crossF v p c * A c k
     ![![w 0, w 3 / 2, w 4 / 2], ![w 3 / 2, w 1, w 5 / 2], ![w 4 / 2, w 5 / 2, w 2]] a b)

/-- the combined dual-cone matrix -/
noncomputable def spinS {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (ρ σ : ι → Fin 3 → ℝ)
    (μ : κ → ℝ) (M : κ → Fin 3 → Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  pivM α ρ σ a b + ∑ i, μ i * M i a b

/-- row direction: `y1 - y` (true) or `y - y0` (false) -/
def rowP (y0 y1 y : Fin 3 → ℝ) (b : Bool) : Fin 3 → ℝ := if b then y1 - y else y - y0

/-- metric-free triangle data at view `v` -/
def SpinTri (Y : Finset (Fin 3 → ℝ)) (v y : Fin 3 → ℝ) : Prop :=
  ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, 0 < fdet (b - a) (c - a) v ∧ 0 < fdet (b - a) (y - a) v ∧
    0 < fdet (c - b) (y - b) v ∧ 0 < fdet (a - c) (y - c) v

/-- metric-free corner wedge data at view `v` -/
def SpinCorner (Y : Finset (Fin 3 → ℝ)) (v y0 y1 y : Fin 3 → ℝ) : Prop :=
  y0 ∈ Y ∧ y1 ∈ Y ∧ 0 < fdet (y1 - y) (y0 - y) v

theorem trace_pos_sqrt {n : ℕ} (G S : Fin n → Fin n → ℝ)
    (hquad : ∀ r : Fin n → ℝ, r ≠ 0 → 0 < ∑ a, ∑ b, r a * G a b * r b)
    (hoff : ∀ a b, a ≠ b → G a b ≤ 0)
    (hdiag : ∀ a, 0 ≤ S a a) (hex : ∃ a, 0 < S a a)
    (hpair : ∀ a b, a ≠ b → S a b ≤ Real.sqrt (S a a * S b b)) :
    0 < ∑ a, ∑ b, G a b * S a b := by
  set r : Fin n → ℝ := fun a => Real.sqrt (S a a) with hr
  have key : ∀ a b, G a b * (r a * r b) ≤ G a b * S a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      have : r a * r a = S a a := Real.mul_self_sqrt (hdiag a)
      rw [this]
    · have h1 : S a b ≤ r a * r b := by
        have := hpair a b hab
        rwa [Real.sqrt_mul (hdiag a)] at this
      exact mul_le_mul_of_nonpos_left h1 (hoff a b hab)
  obtain ⟨a0, ha0⟩ := hex
  have hr0 : r ≠ 0 := fun h => by
    have := congrFun h a0
    simp only [hr, Pi.zero_apply] at this
    exact ha0.ne' ((Real.sqrt_eq_zero (hdiag a0)).1 this)
  calc (0:ℝ) < ∑ a, ∑ b, r a * G a b * r b := hquad r hr0
    _ = ∑ a, ∑ b, G a b * (r a * r b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_; ring
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b

end

end Minimality.CornerEQ
