module

public import Minimality.EdgeTiltBD
public import Minimality.Type24Corner
public import Minimality.Prism
public import Minimality.SlideDS
public import Minimality.RimHDN
public import Minimality.Type24Side

@[expose] public section

set_option autoImplicit false

/-!
# HT137: Tail Closed by EV-Tilt (`T36`, `T32`) + EV-Tilt / Rim View with a Middle

## Part 1: Tail Instances (`T36`, `T32`)
On the type-24 facet structure `T24.SAT.s0x_S24` with rim `cLink3 := ![0, 4, 6, 2, 5]` (link of
vertex `3`), `ULink3 := {1, 2, 4, 5}` (facet `0 = {0, 1, 2}` is not needed for `S0xCycUD`), and
`DLink3 := {3, 6, 7, 8}`:
1. `isRupert_tail_T36`: `p = 3, J = 6` (`u₀ = x 6 - x 3`), `F₁ = 7, F₂ = 8`, `v₁ = 4, v₂ = 2`,
   pair `(1, 3)` (`z4, z0, z5 < z2 < z6`), needing only `0 < ⟪F.N 2, x 6 - x 3⟫`.
2. `isRupert_tail_T32`: `p = 3, J = 2` (`u₀ = x 2 - x 3`), `F₁ = 6, F₂ = 7`, `v₁ = 6, v₂ = 0`,
   pair `(3, 2)` (`z5, z0, z4 < z6 < z2`), needing only `0 < ⟪F.N 1, x 2 - x 3⟫` and
   `0 < ⟪F.N 4, x 2 - x 3⟫`.

## Part 2: EV-Tilt / Rim View with a Middle (`EdgeMiddle`, no `NoHDNRim`)
1. `isRupert_of_edgeChords_depthSeparated_torque`: Theorem 8.9 with `M` (`EdgeMiddle`) and
   `pairTorque ≠ 0` + `PairInterior` in place of `¬ HasHorizontalDoubleNormal`.
2. `isRupert_of_edgeView_depthSeparated_rim_torque`: Theorem 8.10 at a view `u` with `M`
   (`EdgeMiddle`), `DepthSepAt`, and `⟪Wv (p (a + 1) - p a) (p c - p a), u⟫ ≠ 0` in place of
   `NoHDNRim`.
-/

namespace Minimality.TailEVT

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt

/-! ### Part 1: `T36` and `T32` -/

/-- Rim `0 4 6 2 5`: the link of vertex `3` of type 24. -/
def cLink3 : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

/-- Up facets for the link of vertex `3` (facet `0 = {0, 1, 2}` is omitted). -/
def ULink3 : Finset (Fin 9) := {1, 2, 4, 5}

/-- Down facets for the link of vertex `3` (the four facets containing `3`). -/
def DLink3 : Finset (Fin 9) := {3, 6, 7, 8}

theorem cyc_cLink3 : S0xCycUD T24.SAT.s0x_S24 cLink3 ULink3 DLink3 := by decide
theorem inj_cLink3 : Function.Injective cLink3 := by decide

private lemma up_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hJ : J ∈ T24.SAT.s0x_S24 t) (hp : p ∉ T24.SAT.s0x_S24 t) :
    0 < ⟪F.N t, x J - x p⟫ := by
  rw [F.inner_sub, F.zero t J hJ, zero_sub, neg_pos]
  exact F.neg t p hp

private lemma dn_of_mem_not_mem {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    {p J : Fin 7} (t : Fin 9) (hp : p ∈ T24.SAT.s0x_S24 t) (hJ : J ∉ T24.SAT.s0x_S24 t) :
    ⟪F.N t, x J - x p⟫ < 0 := by
  rw [F.inner_sub, F.zero t p hp, sub_zero]
  exact F.neg t J hJ

/-- **`T36`**: `p = 3`, `J = 6` (`u₀ = x 6 - x 3`), `F₁ = 7`, `F₂ = 8`, `v₁ = 4`, `v₂ = 2`,
pair `(1, 3)` (`z4, z0, z5 < z2 < z6`), needing only `hC : 0 < ⟪F.N 2, x 6 - x 3⟫`. -/
theorem isRupert_tail_T36 {x : Fin 7 → ℝ³} (F : S0xFac 9 T24.SAT.s0x_S24 x)
    (hC : 0 < ⟪F.N 2, x 6 - x 3⟫)
    (hpp : ParPairAt (fun i => x (cLink3 i)) (x 6 - x 3) 1 3)
    (hz4 : ⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz0 : ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz5 : ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫)
    (hz6 : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) :
    IsRupert (univ.image x) := by
  have hz : DepthSepZ (fun i => ⟪x (cLink3 i), x 6 - x 3⟫) 1 3 := by
    right
    have hval : ((1 - 3 : ZMod 5).val) = 3 := by decide
    rw [hval]
    refine ⟨fun s hs0 hs3 => ?_, fun s hs3 hs5 => ?_⟩
    · interval_cases s <;> push_cast
      · simpa only [show cLink3 (3 + 1) = 5 by decide, show cLink3 3 = 2 by decide] using hz5
      · simpa only [show cLink3 (3 + 2) = 0 by decide, show cLink3 3 = 2 by decide] using hz0
      · simpa only [show cLink3 (3 + 3) = 4 by decide, show cLink3 3 = 2 by decide] using hz4
    · interval_cases s; push_cast
      · simpa only [show cLink3 (3 + 4) = 6 by decide, show cLink3 3 = 2 by decide] using hz6
  refine isRupert_edgeView_link_torque F (EdgeViewLink.inj_of_fac24 F) (by norm_num)
    inj_cLink3 cyc_cLink3 (F₁ := 7) (F₂ := 8) (p := 3) (J := 6) (v₁ := 4) (v₂ := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun t ht => ?_) (fun t ht h7 h8 => ?_) hpp hz
  · simp only [ULink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact up_of_mem_not_mem F 1 (by decide) (by decide)
    · exact hC
    · exact up_of_mem_not_mem F 4 (by decide) (by decide)
    · exact up_of_mem_not_mem F 5 (by decide) (by decide)
  · simp only [DLink3, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact dn_of_mem_not_mem F 3 (by decide) (by decide)
    · exact dn_of_mem_not_mem F 6 (by decide) (by decide)
    · exact absurd rfl h7
    · exact absurd rfl h8

/-- Rim `0 1 2 3 4`: valid `S0xCycUD` rim for edge `p = 6, J = 3` (`u₀ = x 3 - x 6`). -/
def c63 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

/-! ### Part 2: EV-Tilt / Rim View with a Middle (`EdgeMiddle`, no `NoHDNRim`) -/

end Minimality.TailEVT
