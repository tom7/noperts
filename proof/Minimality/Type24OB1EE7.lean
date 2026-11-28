module

public import Minimality.Type24OB1VE6

/-!
# Type 24 on `OB1`: E/E pairs with `σ ≥ 1`, the `A0` rim letter `z₃ < z₅` is FALSE (nopert229 OB1-ASSEMBLY.md, OB1EE7)

`OB1EE6PSigma` asked on the P side of a P/M E/E pair with `σ ≥ 1` for the four `A0` rim letters at `w = x₅ - x₀`.
The letter `z₃ < z₅` is FALSE there [EXACT: Carbon A111 `q111_ee_z5_lt_z3`, refereed in nopert229 OB1EE7,
data/hard/holekit/q111_ee.lines: an exact E/E pair with `σ = 101/100`, `τ = 6/5` and `z₅ < z₃` at `w`]; that side is
closed by `P5At3` and by the wall `A0.t2_20_50` itself (wallall wall 198; Carbon: the apex system `(0, 4, -1)`), not
through the `rForm` germ of `ee6_rForm_of_rim`.  So `OB1EE6PSigma` is FALSE.

Here:
- `ee7_z63_of_E0z5`: the letter `z₆ < z₃` at `w` from the `cp_wL` crown letter `z₀ < z₅` and the `FaceE0High` letter
  `z₅ ≤ z₀` at `E₀ = x₃ - x₂` (`b₃ ≤ 1`): `(1 - b₃)(z₃ - z₆) = a₃ ⟪w, cp_wL⟫ - b₃ ⟪w, E₀⟫`.
- `OB1EE7PSigma` [OPEN, SAMPLED], the closer-level replacement: on the P side with `σ ≥ 1`, `P5At3` or the wall
  `A0.t2_20_50` closes; `τ > 1 → a₅ < a₃` as before.  `ee7_frontier_openOB1` = `ve6_frontier2_openOB1` with
  `OB1EE7PSigma` in place of the FALSE `OB1EE6PSigma`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The letter `z₆ < z₃` at `x₅ - x₀` -/

/-- **`z₆ < z₃` at `w = x₅ - x₀`** from the `cp_wL` crown letter `z₀ < z₅` and the `FaceE0High` letter `z₅ ≤ z₀` at
`E₀ = x₃ - x₂` (`b₃ ≤ 1`): `(1 - b₃)(x₃ - x₆) = a₃ cp_wL - b₃ E₀` with `a₃, b₃ > 0`; `b₃ = 1` is contradictory. -/
theorem ee7_z63_of_E0z5 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 ≤ 1)
    (hW : ⟪x 0, cp_wL x⟫ < ⟪x 5, cp_wL x⟫) (hE : ⟪x 5 - x 0, x 3 - x 2⟫ ≤ 0) :
    0 < ⟪x 3 - x 6, x 5 - x 0⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hb3p : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have heq3 := T.eq3
  have hc3 : oblX6 x 3 = omega3 x * oblX0 x 3 + 1 - oblX2 x 3 := by linarith
  have h3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; abel
  have e36 : x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + (oblX6 x 3 - 1) • (x 6 - x 1) := by
    calc x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
      _ = _ := by rw [h3]; module
  have e32 : x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    calc x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) := by abel
      _ = _ := by rw [h3]; module
  have hw : ⟪x 5 - x 0, cp_wL x⟫ = ⟪x 5 - x 0, x 0 - x 1⟫ + omega3 x * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [cp_wL, inner_add_right, real_inner_smul_right]
  have hp : 0 < ⟪x 5 - x 0, cp_wL x⟫ := by rw [inner_sub_left]; linarith
  have hE' : oblX0 x 3 * ⟪x 5 - x 0, x 0 - x 1⟫ + (oblX2 x 3 - 1) * ⟪x 5 - x 0, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 5 - x 0, x 6 - x 1⟫ ≤ 0 := by
    rw [e32, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right] at hE
    exact hE
  have hT : ⟪x 3 - x 6, x 5 - x 0⟫ = oblX0 x 3 * ⟪x 5 - x 0, x 0 - x 1⟫ + oblX2 x 3 * ⟪x 5 - x 0, x 2 - x 1⟫ +
      (oblX6 x 3 - 1) * ⟪x 5 - x 0, x 6 - x 1⟫ := by
    rw [real_inner_comm, e36, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  -- `(1 - b₃) T₂ = a₃ ⟪w, cp_wL⟫ - b₃ ⟪w, E₀⟫`
  have hid : (1 - oblX2 x 3) * ⟪x 3 - x 6, x 5 - x 0⟫ = oblX0 x 3 * ⟪x 5 - x 0, cp_wL x⟫ -
      oblX2 x 3 * (oblX0 x 3 * ⟪x 5 - x 0, x 0 - x 1⟫ + (oblX2 x 3 - 1) * ⟪x 5 - x 0, x 2 - x 1⟫ +
        oblX6 x 3 * ⟪x 5 - x 0, x 6 - x 1⟫) := by
    rw [hT, hw, hc3]; ring
  have key : 0 < (1 - oblX2 x 3) * ⟪x 3 - x 6, x 5 - x 0⟫ := by
    rw [hid]; nlinarith [mul_pos ha3 hp, mul_nonpos_of_nonneg_of_nonpos hb3p.le hE']
  have hb : 0 < 1 - oblX2 x 3 := by
    rcases lt_or_eq_of_le hb3 with b | b
    · linarith
    · rw [b, sub_self, zero_mul] at key; exact absurd key (lt_irrefl 0)
  exact pos_of_mul_pos_right key hb.le

/-! ## The closer-level replacement of the FALSE `OB1EE6PSigma` -/

/-- **The P-side letters of OB1EE7**: for the `0345` decomposition: if `σ ≥ 1`, `P5At3` or the wall `A0.t2_20_50`
closes; if `τ > 1`, `a₅ < a₃`. -/
def ee7_PSide (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ σ τ : ℝ, x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) →
    (1 ≤ σ → P5At3 x F ∨ ¬ WallE_cellA0_t2_20_50 x F) ∧ (1 < τ → oblX0 x 5 < oblX0 x 3)

/-- **P-side reduction (OB1EE7):** as `ee6_pSide_of_rim`, with the `σ ≥ 1` branch taken from `ee7_PSide`. -/
theorem ee7_pSide_of_rim (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4)
    (hS : ee7_PSide x F) (hR : ob1ee3_PRim x F) :
    P5At3 x F ∨ B0EndGermEE x F ∨ ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨σ, τ, hσ0, hτ, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨hA, h53⟩ := hS σ τ hdec
  rcases le_or_gt 1 σ with s | s
  · rcases hA s with p | p
    · exact Or.inl p
    · exact Or.inr (Or.inr p)
  have h34 : oblX0 x 3 < oblX0 x 4 := ee5_a3_lt_a4 F ha5 ha4 s.le hτ hdec
  have h35 : oblX0 x 5 < oblX0 x 3 := by
    rcases le_or_gt τ 1 with t | t
    · exact ee5_a5_lt_a3 F ha5 ha4 hσ0 t hdec
    · exact h53 t
  rcases hR with h | h
  · have hω := ee4_omega45 hC
    obtain ⟨hl0, hl1, hd, h2, h4⟩ := ob1ee3_P5fac F hC.2.1 hω ha5 ha4
    exact Or.inl ⟨hl0, hl1, hd, h2, h4, (ee4_N6_w3_iff F hC ha5 ha4).2 h35, (ee4_N8_w3_iff F hC ha5 ha4).2 h34, h⟩
  · exact Or.inr (Or.inl (ob1ee3_endGerm_of_cert F ha5.le hτ s hdec h))

/-- **[OPEN, SAMPLED; replaces the FALSE `OB1EE6PSigma`]** on a P/M E/E pair the P side has `ee7_PSide` (both
orientations).  Evidence (nopert229 OB1EE7): the 17725 pool P sides have `σ, τ < 1` (vacuous); on the 3211 `σ > 1`
pocket P sides the `A0` rim letters hold strictly, so `ee6_not_wallE_A0` closes; on `q111_ee_z5_lt_z3` (`σ = 101/100`,
`τ = 6/5`, `a₅ < a₃`) `P5At3` holds and wallall certifies `A0.t2_20_50`. -/
def OB1EE7PSigma : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ee7_PSide x F) ∧
    (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ee7_PSide (x ∘ Sym.pi24) (Sym.sym24 F))

/-- **Class split (OB1EE7):** `OB1EE3Rest`, `OB1EE7PSigma` and `OB1EE6PMRim` give `OB1EE5Close`. -/
theorem ob1ee5Close_of_ee7 (hE : OB1EE3Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) : OB1EE5Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases hP : oblX0 x 5 < 1 ∧ 1 < oblX0 x 4
  · obtain ⟨h5, h4⟩ := hP
    rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g | g | g
    · rcases ee7_pSide_of_rim F hC h5 h4 ((hS x F hC hO1 hA hA' r r').1 h5 h4) g with p | p | p
      · exact Or.inl (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inl (Or.inr p)
    · exact Or.inr (Or.inl (Or.inl g))
    · exact Or.inl (Or.inr g)
    · exact Or.inr (Or.inr g)
  by_cases hM : oblX0 x 4 < 1 ∧ 1 < oblX0 x 5
  · obtain ⟨h4, h5⟩ := hM
    have h5' : oblX0 (x ∘ Sym.pi24) 5 < 1 := by rw [o5]; exact h4
    have h4' : 1 < oblX0 (x ∘ Sym.pi24) 4 := by rw [o4]; exact h5
    rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g | g | g
    · rcases ee7_pSide_of_rim _ hC' h5' h4' ((hS x F hC hO1 hA hA' r r').2 h4 h5) g with p | p | p
      · exact Or.inr (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inr (Or.inr p)
    · exact Or.inl (Or.inl (Or.inl g))
    · exact Or.inr (Or.inr g)
    · exact Or.inl (Or.inr g)
  exact (hE x F hC hO1 hA hA' r r' hP hM).imp Or.inl Or.inl

/-- **The OB1 frontier (OB1EE7):** `ve6_frontier2_openOB1` with `OB1EE7PSigma` in place of the FALSE
`OB1EE6PSigma`. -/
theorem ee7_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLs : OB1VE6Ls) (hVTl : OB1VE6Tail)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW hM1 hM2 (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee7 hE hS hR))
    (ve4_0536_of_parts (ve6_fac_of_parts (ve5_rim_of_B2 (ve6_rimB2_of_Ls hLs)) (ve6_L_of_Ls hLs) hVTl)
      (ve5_rim_of_B2 (ve6_rimB2_of_Ls hLs)) hVT)

end Minimality.T24.Cell
