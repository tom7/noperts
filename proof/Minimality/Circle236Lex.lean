module

public import Minimality.Circle012Lex

/-!
# Circle236Lex — `c236:flip_f4-e+` instantiation of `isRupert_of_lex3_unimodal` (`HT259`)

Instantiates `Minimality.Circle012Lex.isRupert_of_lex3_unimodal` for the `236`-circle
event lex view `c236:flip_f4-e+` (`046` flip on circle `236`, tilted to `046`-UP and `236`-UP):
- `u₀ = cross (F.N 7) (F.N 4)` (orthogonal to `F.N 7` and `F.N 4`),
- `v₁ = cross (cross (F.N 7) (F.N 4)) (F.N 7)` (in the `236` plane with `0 < ⟪F.N 4, v₁⟫`),
- `v₂ = F.N 7` (`0 < ⟪F.N 7, v₂⟫`).
-/

namespace Minimality.Circle236Lex

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.Circle012Lex

/-- For every `F : S0xFac 9 s0x_S24 x`, `cross (F.N 7) (F.N 4) ≠ 0` because `0, 6` lie on
facet `4` (`046`) while `F.f 7 (x 0) < 0 = F.f 7 (x 6)`. -/
public theorem cross_n7_n4_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 7) (F.N 4) ≠ 0 := by
  intro hcr
  have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have h7_06 : ⟪F.N 7, x 0 - x 6⟫ = F.f 7 (x 0) := by
    rw [F.inner_sub, h76, sub_zero]
  have h4_06 : ⟪F.N 4, x 0 - x 6⟫ = 0 := by
    rw [F.inner_sub, h40, h46, sub_self]
  -- `cross a b = 0` implies `⟪a, v⟫ * b = ⟪b, v⟫ * a`? Use `cross_eq_zero_iff` / `det3`:
  have hdet : Minimality.det3 (F.N 7) (F.N 4) (x 0 - x 6) = 0 := by
    simp [Minimality.det3, hcr]
  -- Instead, `F.N 4 ≠ 0` since `F.f 4 (x 2) < 0 = F.f 4 (x 0)`:
  have h42 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have hn4 : F.N 4 ≠ 0 := by
    intro h0
    have h4_20 : ⟪F.N 4, x 2 - x 0⟫ = F.f 4 (x 2) := by
      rw [F.inner_sub, h40, sub_zero]
    rw [h0, inner_zero_left] at h4_20
    linarith
  -- If `cross (F.N 7) (F.N 4) = 0`, then `⟪F.N 4, F.N 4⟫ • F.N 7 = ⟪F.N 7, F.N 4⟫ • F.N 4`
  have hcol : ⟪F.N 4, F.N 4⟫ • F.N 7 = ⟪F.N 7, F.N 4⟫ • F.N 4 := by
    have hc0 : (Minimality.cross (F.N 7) (F.N 4)) 0 = 0 := by rw [hcr]; rfl
    have hc1 : (Minimality.cross (F.N 7) (F.N 4)) 1 = 0 := by rw [hcr]; rfl
    have hc2 : (Minimality.cross (F.N 7) (F.N 4)) 2 = 0 := by rw [hcr]; rfl
    simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial]
    fin_cases i <;> dsimp
    · linear_combination F.N 4 1 * hc2 - F.N 4 2 * hc1
    · linear_combination -F.N 4 0 * hc2 + F.N 4 2 * hc0
    · linear_combination F.N 4 0 * hc1 - F.N 4 1 * hc0
  have h74_06 := congrArg (fun v => ⟪v, x 0 - x 6⟫) hcol
  simp only [real_inner_smul_left, h7_06, h4_06, mul_zero] at h74_06
  have hne0 : ⟪F.N 4, F.N 4⟫ ≠ 0 := inner_self_ne_zero.mpr hn4
  have h70' : F.f 7 (x 0) = 0 := by
    rcases mul_eq_zero.mp h74_06 with h | h
    · exact False.elim (hne0 h)
    · exact h
  linarith

/-- **Instantiation for `c236:flip_f4-e+`** (top single event lex view on `G11b_rem7`,
covering `824/857` on the 3x pool and `2700/2799` on the 10x pool; together with its `pi24`
mirror `c236:flip_f2+e+`, covers `857/857` and `2799/2799`):
`u₀ = cross (F.N 7) (F.N 4)`, `v₁ = cross (cross (F.N 7) (F.N 4)) (F.N 7)`, `v₂ = F.N 7`. -/
public theorem isRupert_of_c236_flip_f4_mp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (F.N 7) (F.N 4)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (F.N 7)))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (F.N 7) (F.N 4)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (F.N 7)))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), Minimality.cross (F.N 7) (F.N 4)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)⟫)
              (⟪x (r (i - 1)) - x (r i), F.N 7⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), Minimality.cross (F.N 7) (F.N 4)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)⟫)
              (⟪x (r (i + 1)) - x (r i), F.N 7⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (Minimality.cross (F.N 7) (F.N 4))
    (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7))
    (F.N 7)
    (cross_n7_n4_ne_zero F) hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

end Minimality.Circle236Lex
