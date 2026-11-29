module

public import Minimality.Type24OB1EE7

/-!
# Type 24 on `OB1`: `OB1VE6Ls` is FALSE; the guarded twin letters (nopert229 OB1-ASSEMBLY.md, OB1VE7)

`OB1VE6Ls` (`⟪x₀ - x₂, x₃ - x₆⟫ < 0` on every V side of a V/E pair) is FALSE [EXACT: Carbon A112
`q112_ve_ls_pos`, refereed in nopert229 OB1VE7, data/hard/holekit/q112_ve.lines: `⟪x₀ - x₂, x₃ - x₆⟫ = +264/25`
with all V/E hypotheses, `h₀ < h₄`, `z₃ < z₆` at `T`].  The letter is used only in two branches, both off there:

- `OB1VE7LG`: the letter under `h₄ < h₀` (the Fac step `ve6_fac_of_rim`);
- `OB1VE7LC`: the letter under `VE5Chain` of the twin (kills the chain, `ve6_not_chain_of_L`).

`ve7_frontier_openOB1` is `ee7_frontier_openOB1` with these two in place of `OB1VE6Ls`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

/-- **[FALSE tail, OB1VE8: used only with `OB1VE6Tail`, which `q113_ve_h4_lt_h0` refutes; replaced by `OB1VE8Tail`] `OB1VE7LG`:** on a V/E pair, `h₄ < h₀` on the V side implies the twin letter
`⟪x₀ - x₂, x₃ - x₆⟫ ≤ 0`.  [SAMPLED: vacuous on 6986 / 6986 sampled V sides (`h₄ > h₀` on 6985, `h₄ = h₀` on
`q107_ve_h0_eq_h4`).] -/
def OB1VE7LG : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
      h236 x 4 < h236 x 0 → ⟪x 0 - x 2, x 3 - x 6⟫ ≤ 0) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      h236 (x ∘ Sym.pi24) 4 < h236 (x ∘ Sym.pi24) 0 →
      ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 6⟫ ≤ 0)

/-- **[OPEN] `OB1VE7LC`:** on a V/E pair, `VE5Chain` of the E twin implies the strict letter
`⟪x₀ - x₂, x₃ - x₆⟫ < 0` on the V side.  [SAMPLED: the letter is strict on 6986 / 6986 V sides, so the hypothesis
is never needed there.] -/
def OB1VE7LC : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
      VE5Chain (x ∘ Sym.pi24) → ⟪x 0 - x 2, x 3 - x 6⟫ < 0) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      VE5Chain ((x ∘ Sym.pi24) ∘ Sym.pi24) →
      ⟪(x ∘ Sym.pi24) 0 - (x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 6⟫ < 0)

/-- `ve6_fac_of_rim` with the twin letter assumed only when `h₄ < h₀`. -/
theorem ve7_fac_of_rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hV : OB1VRes x F)
    (hR : ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫) (hL : h236 x 4 < h236 x 0 → ⟪x 0 - x 2, x 3 - x 6⟫ ≤ 0)
    (hT : VE6TailLet x F) : h236 x 0 ≤ h236 x 4 := by
  by_contra hh
  push Not at hh
  exact absurd (ve6_fac_of_rim F hV hR (hL hh) hT) (not_le.mpr hh)

theorem ve7_fac_of_parts (hR : OB1VE4Rim) (hL : OB1VE7LG) (hT : OB1VE6Tail) : OB1VE4Fac := by
  intro x F hC hO hA hA'
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  obtain ⟨l1, l2⟩ := hL x F hC hO hA hA'
  obtain ⟨t1, t2⟩ := hT x F hC hO hA hA'
  exact ⟨fun h => ve7_fac_of_rim F h.1 (r1 h) (l1 h) (t1 h),
    fun h => ve7_fac_of_rim (Sym.sym24 F) h.2 (r2 h) (l2 h) (t2 h)⟩

theorem ve7_rimB2_of_LC (h : OB1VE7LC) : OB1VE5RimB2 := by
  intro x F hC hO hA hA'
  obtain ⟨a, b⟩ := h x F hC hO hA hA'
  refine ⟨fun p hc => ve6_not_chain_of_L (a p hc) hc, fun p hc => ?_⟩
  have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := funext ve5_pi24_pi24
  rw [← e] at hc
  exact ve6_not_chain_of_L (b p hc) hc

/-- **The OB1 frontier (OB1VE7):** `ee7_frontier_openOB1` with the guarded letters `OB1VE7LG`, `OB1VE7LC` in place
of the FALSE `OB1VE6Ls`. -/
theorem ve7_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE3Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLG : OB1VE7LG) (hLC : OB1VE7LC)
    (hVTl : OB1VE6Tail) (hVT : OB1VE4Tie) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW hM1 hM2 (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee7 hE hS hR))
    (ve4_0536_of_parts (ve7_fac_of_parts (ve5_rim_of_B2 (ve7_rimB2_of_LC hLC)) hLG hVTl)
      (ve5_rim_of_B2 (ve7_rimB2_of_LC hLC)) hVT)

end Minimality.T24.Cell
