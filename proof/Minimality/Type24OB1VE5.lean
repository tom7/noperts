module

public import Minimality.Type24OB1VE4

/-!
# Type 24 on `OB1`: the second `FaceE0High` branch of `OB1VE4Rim` (nopert229 notes/OB1-ASSEMBLY.md, OB1VE5)

`OB1VE4Rim` asks for `z₃ ≤ z₆` at `T = x₄ - x₀` on the V side of a V/E pair.  By `ve3_T36_twin` this is the twin's
`FaceE0High` clause-2 letter `z'₅ ≤ z'₀` at `E₀' = x'₃ - x'₂`.  Here, on the E side `e` (the twin), when clause 2
holds only through its second disjunct (`z'₅ > z'₀`), the other clauses force the chain of Carbon A107 Sec. 3.4
(refereed here, `ve5_chain`):

  `z'₆ ≤ z'₀`, `z'₃ ≤ z'₀`, `z'₃ ≤ z'₆`, `z'₁ ≤ z'₀`, and (`z'₆ ≤ z'₃` or `z'₁ ≤ z'₆`), all at `E₀'`,

and, with the facet-`0345` decomposition `e₃ - e₀ = s (e₅ - e₀) + t (e₄ - e₀)` (`s, t > 0`), `z'₄ < z'₀`
(`ve5_chain_z40`).  The open part of `OB1VE4Rim` is the Prop `OB1VE5RimB2` (a V/E pair never has the chain on its
E side); `ve5_rim_of_B2 : OB1VE5RimB2 → OB1VE4Rim`; `ve5_frontier_openOB1` replaces `OB1VE4Rim` by `OB1VE5RimB2`.

Exact data (notes OB1VE5): branch 1 holds strictly on every sampled V/E pair (6471 + 510 sides), so the chain never
occurs there; no exact sample with `FaceE0High e` and `z₅ > z₀` at `E₀` was found (0 of the in-region sides of
ob1ve4 ctl.lines), so `ve5_chain` may be vacuous: then `OB1VE5RimB2` would follow from `FaceE0High` and the Gram
letters alone (next step: Farkas LP of `VE5Chain` at fixed shape).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-- The chain letters on an E side `e` at `E₀ = e₃ - e₂` (A107 Sec. 3.4): clause 2 of `FaceE0High` in its second
branch only (`z₅ > z₀`), and what clauses 1, 3, 4, 5 then force. -/
def VE5Chain (e : Fin 7 → ℝ³) : Prop :=
  0 < ⟪e 5 - e 0, e 3 - e 2⟫ ∧ ⟪e 6 - e 0, e 3 - e 2⟫ ≤ 0 ∧ ⟪e 3 - e 0, e 3 - e 2⟫ ≤ 0 ∧
    ⟪e 3 - e 6, e 3 - e 2⟫ ≤ 0 ∧ ⟪e 1 - e 0, e 3 - e 2⟫ ≤ 0 ∧
    (⟪e 6 - e 3, e 3 - e 2⟫ ≤ 0 ∨ ⟪e 1 - e 6, e 3 - e 2⟫ ≤ 0)

/-- **The A107 3.4 chain:** `FaceE0High e` with `z₅ > z₀` at `E₀` gives `VE5Chain e`. -/
theorem ve5_chain {e : Fin 7 → ℝ³} (hH : FaceE0High e) (h5 : 0 < ⟪e 5 - e 0, e 3 - e 2⟫) : VE5Chain e := by
  obtain ⟨c1, c2, c3, c4, c5, -⟩ := hH
  have h6 : ⟪e 6 - e 0, e 3 - e 2⟫ ≤ 0 := c2.resolve_left (not_le.mpr h5)
  have h3 : ⟪e 3 - e 0, e 3 - e 2⟫ ≤ 0 := c3.resolve_left (not_le.mpr h5)
  have h36 : ⟪e 3 - e 6, e 3 - e 2⟫ ≤ 0 := by
    refine c4.resolve_right fun h => ?_
    have e1 : ⟪e 5 - e 3, e 3 - e 2⟫ = ⟪e 5 - e 0, e 3 - e 2⟫ - ⟪e 3 - e 0, e 3 - e 2⟫ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  exact ⟨h5, h6, h3, h36, c1, c5⟩

/-- With the facet-`0345` decomposition (in the E side's labels), the chain gives `z₄ < z₀` at `E₀`. -/
theorem ve5_chain_z40 {e : Fin 7 → ℝ³} (hc : VE5Chain e) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : e 3 - e 0 = s • (e 5 - e 0) + t • (e 4 - e 0)) : ⟪e 4 - e 0, e 3 - e 2⟫ < 0 := by
  have e1 : ⟪e 3 - e 0, e 3 - e 2⟫ = s * ⟪e 5 - e 0, e 3 - e 2⟫ + t * ⟪e 4 - e 0, e 3 - e 2⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have := hc.2.2.1
  by_contra hn
  push Not at hn
  nlinarith [mul_pos hs hc.1, mul_nonneg ht.le hn]

/-- `π₂₄` is an involution on vertex maps. -/
theorem ve5_pi24_pi24 (i : Fin 7) : ((x ∘ Sym.pi24) ∘ Sym.pi24) i = x i := by
  fin_cases i <;> rfl

/-- **[OPEN] `OB1VE5RimB2`:** the E side of a V/E pair never has the chain `VE5Chain` (the second `FaceE0High`
clause-2 branch with the first false).  [SAMPLED, notes OB1VE5: the chain is false on 6471 + 510 V/E sides (first branch strict).] -/
def OB1VE5RimB2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → ¬ VE5Chain (x ∘ Sym.pi24)) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → ¬ VE5Chain x)

/-- The V-side rim letter from the E side's `FaceE0High` and the absence of the chain. -/
theorem ve5_z36_of_E (hH : FaceE0High (x ∘ Sym.pi24)) (hc : ¬ VE5Chain (x ∘ Sym.pi24)) :
    ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫ := by
  refine ve3_z36_of_twin (le_of_not_gt fun h5 => hc (ve5_chain hH h5))

theorem ve5_rim_of_B2 (hB : OB1VE5RimB2) : OB1VE4Rim := by
  intro x F hC hO hA hA'
  obtain ⟨b1, b2⟩ := hB x F hC hO hA hA'
  refine ⟨fun h => ve5_z36_of_E h.2.2.1 (b1 h), fun h => ?_⟩
  have hH : FaceE0High ((x ∘ Sym.pi24) ∘ Sym.pi24) := by
    have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := funext ve5_pi24_pi24
    rw [e]; exact h.1.2.1
  have hc : ¬ VE5Chain ((x ∘ Sym.pi24) ∘ Sym.pi24) := by
    have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := funext ve5_pi24_pi24
    rw [e]; exact b2 h
  exact ve5_z36_of_E (x := x ∘ Sym.pi24) hH hc

/-- **The OB1 frontier with `OB1VE5RimB2`:** `ve4_frontier_openOB1` with `OB1VE5RimB2` in place of `OB1VE4Rim`. -/
theorem ve5_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UM4Lo) (hH : OB1UM4Hi)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hVF : OB1VE4Fac) (hVR : OB1VE5RimB2)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  ve4_frontier_openOB1 hT hW hL hH hE hS hR hVF (ve5_rim_of_B2 hVR) hVT

end Minimality.T24.Cell
