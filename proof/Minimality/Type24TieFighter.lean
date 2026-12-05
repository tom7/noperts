module

public import Minimality.CSLCorner

/-!
# Type24TieFighter

Project TIE Fighter (OB1-TIE-FIGHTER.md): the OB1 tie strata of type 24.  tieFighter_T3_csl: on the cube-corner stratum T3 (all three ties at vertex 1), the Corner Slide (csl_corner) at vertex 1, with J, M, K a permutation of 0, 2, 6 and facets 012 / 016 / 126, gives IsRupert when every top 3, 4, 5 lies strictly below x J's level along x J - x 1 (hNj) and some vertex lies strictly beyond x M's level (hOm); in the frame this is min m < 1 < max m (70 % of random T3 shapes).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Target module `Minimality/Type24TieFighter` (module header + `public import Minimality.CSLCorner`,
`@[expose] public section` when staged in the tree). -/
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT

namespace Minimality.T24.TieFighter

/-- One permutation case: corner `1`, neighbours `J M K` of `{0,2,6}`, facets `tg te tf` given. -/
theorem tieFighter_T3_csl_core {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (J M K : Fin 7) (tg te tf : Fin 9)
    (hJv : J ≠ 1) (hMv : M ≠ 1) (hKv : K ≠ 1)
    (hJM : ⟪x J - x 1, x M - x 1⟫ = 0) (hJK : ⟪x J - x 1, x K - x 1⟫ = 0)
    (hMK : ⟪x M - x 1, x K - x 1⟫ = 0)
    (hg : ∀ i, i ∈ s0x_S24 tg ↔ i = J ∨ i = M ∨ i = 1) (hKg : K ∉ s0x_S24 tg)
    (hte : M ∈ s0x_S24 te ∧ K ∈ s0x_S24 te ∧ 1 ∈ s0x_S24 te ∧ J ∉ s0x_S24 te)
    (htf : J ∈ s0x_S24 tf ∧ K ∈ s0x_S24 tf ∧ 1 ∈ s0x_S24 tf ∧ M ∉ s0x_S24 tf)
    (hcov : ∀ i : Fin 7, i ∉ s0x_S24 te → i ≠ J → i = 3 ∨ i = 4 ∨ i = 5)
    (hNj : ∀ i : Fin 7, i = 3 ∨ i = 4 ∨ i = 5 → ⟪x i - x J, x J - x 1⟫ < 0)
    (q : Fin 7) (hOm : 0 < ⟪x q - x M, x M - x 1⟫) :
    IsRupert (univ.image x) :=
  CSLCorner.csl_corner F (Minimality.EdgeViewLink.inj_of_fac24 F) 1 J M K tg te tf hJv hMv hKv hJM hJK hMK hg hKg
    hte htf (fun i hi hJ => hNj i (hcov i hi hJ)) q hOm

/-- T3 corner slide at vertex `1`: edges to `0, 2, 6` pairwise orthogonal (the three OB1 ties); `(J, M, K)` any
permutation of `(0, 2, 6)`; every top `3, 4, 5` is strictly short of `J` along `1 → J`, and some vertex `q`
is beyond `M` along `1 → M`. -/
theorem tieFighter_T3_csl {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ = 0) (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ = 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ = 0) (J M K : Fin 7)
    (hperm : (J = 0 ∧ M = 2 ∧ K = 6) ∨ (J = 0 ∧ M = 6 ∧ K = 2) ∨ (J = 2 ∧ M = 0 ∧ K = 6) ∨
      (J = 2 ∧ M = 6 ∧ K = 0) ∨ (J = 6 ∧ M = 0 ∧ K = 2) ∨ (J = 6 ∧ M = 2 ∧ K = 0))
    (hNj : ∀ i : Fin 7, i = 3 ∨ i = 4 ∨ i = 5 → ⟪x i - x J, x J - x 1⟫ < 0)
    (q : Fin 7) (hOm : 0 < ⟪x q - x M, x M - x 1⟫) :
    IsRupert (univ.image x) := by
  have T : ∀ a b : Fin 7, (a = 0 ∨ a = 2 ∨ a = 6) → (b = 0 ∨ b = 2 ∨ b = 6) → a ≠ b →
      ⟪x a - x 1, x b - x 1⟫ = 0 := by
    intro a b ha hb hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | exact h01 | exact h02 | exact h12 |
        (rw [real_inner_comm]; first | exact h01 | exact h02 | exact h12)
  -- facets: 012 = 0, 016 = 1, 126 = 5
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact tieFighter_T3_csl_core F 0 2 6 0 5 1 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm
  · exact tieFighter_T3_csl_core F 0 6 2 1 5 0 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm
  · exact tieFighter_T3_csl_core F 2 0 6 0 1 5 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm
  · exact tieFighter_T3_csl_core F 2 6 0 5 1 0 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm
  · exact tieFighter_T3_csl_core F 6 0 2 1 0 5 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm
  · exact tieFighter_T3_csl_core F 6 2 0 5 0 1 (by decide) (by decide) (by decide) (T _ _ (by simp) (by simp) (by decide))
      (T _ _ (by simp) (by simp) (by decide)) (T _ _ (by simp) (by simp) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) hNj q hOm

end Minimality.T24.TieFighter
