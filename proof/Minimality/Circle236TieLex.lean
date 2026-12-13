module

public import Minimality.Circle012Lex

/-!
# Circle236TieLex — `c236:tie_26+e+` & `c012:flip_f7+e-` instantiations (`HT260`)

Instantiates `Minimality.Circle012Lex.isRupert_of_lex3_unimodal` for:
1. `c236:tie_26+e+` (best view on `G12_12a_rem6` / `G12_12b_rem4`):
   `u₀ = cross (F.N 7) (x 6 - x 2)`, `v₁ = cross (F.N 7) u₀`, `v₂ = F.N 7`.
2. `c012:flip_f7+e-` (best view on `G10DU_leaf2`):
   `u₀ = cross (F.N 0) (F.N 7)`, `v₁ = cross u₀ (F.N 0)`, `v₂ = -(F.N 0)`.
-/

namespace Minimality.Circle236TieLex

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.Circle012Lex

private theorem smul_eq_of_cross_eq_zero {a b : ℝ³} (hcr : Minimality.cross a b = 0) :
    ⟪b, b⟫ • a = ⟪a, b⟫ • b := by
  have hc0 : (Minimality.cross a b) 0 = 0 := by rw [hcr]; rfl
  have hc1 : (Minimality.cross a b) 1 = 0 := by rw [hcr]; rfl
  have hc2 : (Minimality.cross a b) 2 = 0 := by rw [hcr]; rfl
  simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc0 hc1 hc2
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  fin_cases i <;> dsimp
  · linear_combination b 1 * hc2 - b 2 * hc1
  · linear_combination -b 0 * hc2 + b 2 * hc0
  · linear_combination b 0 * hc1 - b 1 * hc0

/-- For every `F : S0xFac 9 s0x_S24 x`, `cross (F.N 7) (x 6 - x 2) ≠ 0` because
`x 6 - x 2` is orthogonal to `F.N 7` and both `F.N 7 ≠ 0` and `x 6 - x 2 ≠ 0`. -/
public theorem cross_n7_x62_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 7) (x 6 - x 2) ≠ 0 := by
  intro hcr
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have h02 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have hx62 : x 6 - x 2 ≠ 0 := by
    intro h0
    have h0_62 : ⟪F.N 0, x 6 - x 2⟫ = F.f 0 (x 6) := by rw [F.inner_sub, h02, sub_zero]
    rw [h0, inner_zero_right] at h0_62
    linarith
  have hperp : ⟪F.N 7, x 6 - x 2⟫ = 0 := by rw [F.inner_sub, h76, h72, sub_self]
  have hcol := smul_eq_of_cross_eq_zero hcr
  rw [hperp, zero_smul] at hcol
  have hne : ⟪x 6 - x 2, x 6 - x 2⟫ ≠ 0 := inner_self_ne_zero.mpr hx62
  have hn7 : F.N 7 = 0 := (smul_eq_zero.mp hcol).resolve_left hne
  have h7_06 : ⟪F.N 7, x 0 - x 6⟫ = F.f 7 (x 0) := by rw [F.inner_sub, h76, sub_zero]
  rw [hn7, inner_zero_left] at h7_06
  linarith

/-- For every `F : S0xFac 9 s0x_S24 x`, `cross (F.N 0) (F.N 7) ≠ 0` because
`0, 2` lie on facet `0` (`012`) while `F.f 7 (x 0) < 0 = F.f 7 (x 2)`. -/
public theorem cross_n0_n7_ne_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    Minimality.cross (F.N 0) (F.N 7) ≠ 0 := by
  intro hcr
  have h00 : F.f 0 (x 0) = 0 := F.zero 0 0 (by decide)
  have h02 : F.f 0 (x 2) = 0 := F.zero 0 2 (by decide)
  have h70 : F.f 7 (x 0) < 0 := F.neg 7 0 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h0_02 : ⟪F.N 0, x 0 - x 2⟫ = 0 := by rw [F.inner_sub, h00, h02, sub_self]
  have h7_02 : ⟪F.N 7, x 0 - x 2⟫ = F.f 7 (x 0) := by rw [F.inner_sub, h72, sub_zero]
  have hn7 : F.N 7 ≠ 0 := by
    intro h0
    rw [h0, inner_zero_left] at h7_02
    linarith
  have hcol0 := smul_eq_of_cross_eq_zero hcr
  have hcol := congrArg (fun v => ⟪v, x 0 - x 2⟫) hcol0
  simp only [real_inner_smul_left, h0_02, h7_02, mul_zero] at hcol
  have h07 : ⟪F.N 0, F.N 7⟫ = 0 := (mul_eq_zero.mp hcol.symm).resolve_right (ne_of_lt h70)
  rw [h07, zero_smul] at hcol0
  have hne : ⟪F.N 7, F.N 7⟫ ≠ 0 := inner_self_ne_zero.mpr hn7
  have hn0 : F.N 0 = 0 := (smul_eq_zero.mp hcol0).resolve_left hne
  have h06 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  have h0_62 : ⟪F.N 0, x 6 - x 2⟫ = F.f 0 (x 6) := by rw [F.inner_sub, h02, sub_zero]
  rw [hn0, inner_zero_left] at h0_62
  linarith

/-- **Instantiation for `c236:tie_26+e+`** (best single event lex view on `G12_12a_rem6` and
`G12_12b_rem4`): `u₀ = cross (F.N 7) (x 6 - x 2)`, `v₁ = cross (F.N 7) u₀`, `v₂ = F.N 7`. -/
public theorem isRupert_of_c236_tie_26_pp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (F.N 7) (x 6 - x 2)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (F.N 7)))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (F.N 7) (x 6 - x 2)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (F.N 7)))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), Minimality.cross (F.N 7) (x 6 - x 2)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))⟫)
              (⟪x (r (i - 1)) - x (r i), F.N 7⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), Minimality.cross (F.N 7) (x 6 - x 2)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))⟫)
              (⟪x (r (i + 1)) - x (r i), F.N 7⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (Minimality.cross (F.N 7) (x 6 - x 2))
    (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2)))
    (F.N 7)
    (cross_n7_x62_ne_zero F) hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

/-- **Instantiation for `c012:flip_f7+e-`** (best single event lex view on `G10DU_leaf2`):
`u₀ = cross (F.N 0) (F.N 7)`, `v₁ = cross u₀ (F.N 0)`, `v₂ = -(F.N 0)`. -/
public theorem isRupert_of_c012_flip_f7_pm {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (F.N 0) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (-(F.N 0))))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (F.N 0) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (-(F.N 0))))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), Minimality.cross (F.N 0) (F.N 7)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)⟫)
              (⟪x (r (i - 1)) - x (r i), -(F.N 0)⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), Minimality.cross (F.N 0) (F.N 7)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)⟫)
              (⟪x (r (i + 1)) - x (r i), -(F.N 0)⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (Minimality.cross (F.N 0) (F.N 7))
    (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0))
    (-(F.N 0))
    (cross_n0_n7_ne_zero F) hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

end Minimality.Circle236TieLex
