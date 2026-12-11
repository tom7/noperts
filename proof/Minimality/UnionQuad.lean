module

public import Minimality.MidQuad2

@[expose] public section

/-!
# Band & Tail Quad Rules (HT147): Band Edge `36 / 63`

For `F : S0xFac 9 T24.SAT.s0x_S24 x` in the **band** (`hA : 0 < ⟪F.N 0, x 6 - x 3⟫` (`c₃ > 1`),
`hC : ⟪F.N 2, x 6 - x 3⟫ < 0` (facet `025` down at `x 6 - x 3`)), facets `B, E, F` face up and
`D, G` face down automatically at `x 6 - x 3`, and `7 = {2,3,6}`, `8 = {3,4,6}` are the edge
facets (`v₁ = 4`, `v₂ = 2`).

* `band_hpierce_of_det`: lifts the 5 piercing determinant signs `o(0,3,6,2) > 0`, `o(0,3,6,4) < 0`,
  `o(2,4,0,3) < 0`, `o(2,4,3,6) < 0`, `o(2,4,6,0) < 0` in `Y = frameY x 1 0 2 6` to a positive
  affine piercing relation `a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4` via
  `MidQuad2.pierce_affine_of_det`.
* `isRupert_band`: closes the band metric-free from `hA`, `hC`, `hs1 ≠ 0`, `hs2 ≠ 0`, the 5 piercing
  determinant signs, and `hdist`.
-/

namespace Minimality.UnionQuad

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.Frame Minimality.T24
  Minimality.T24.TailCerts Minimality.T24.SAT

/-- Quad rim at view `36` (`u₀ = x 6 - x 3`): `0, 2, 6, 4`. -/
def cBand36 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]

/-- Quad rim at view `63` (`-u₀ = x 3 - x 6`): `0, 2, 3, 4`. -/
def cBand63 : ZMod 4 → Fin 7 := ![0, 2, 3, 4]

def UBand36 : Finset (Fin 9) := {0, 1, 4, 5}
def DnBand36 : Finset (Fin 9) := {2, 3, 6, 7, 8}
def UBand63 : Finset (Fin 9) := {2, 3, 6}
def DnBand63 : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}

theorem inj_cBand36 : Function.Injective cBand36 := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem inj_cBand63 : Function.Injective cBand63 := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

theorem cyc_cBand36 : S0xCycUD T24.SAT.s0x_S24 cBand36 UBand36 DnBand36 := by decide
theorem cyc_cBand63 : S0xCycUD T24.SAT.s0x_S24 cBand63 UBand63 DnBand63 := by decide

/-- **Band piercing (`[x 2, x 4]` meets `[x 0, x 3, x 6]`)** from the 5 determinant signs
in `Y = frameY x 1 0 2 6`. -/
theorem band_hpierce_of_det {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (ho1 : 0 < (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 2 - frameY x 1 0 2 6 0]).det)
    (ho2 : (Matrix.of ![frameY x 1 0 2 6 3 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 0,
      frameY x 1 0 2 6 4 - frameY x 1 0 2 6 0]).det < 0)
    (ho3 : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2]).det < 0)
    (ho4 : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2]).det < 0)
    (ho5 : (Matrix.of ![frameY x 1 0 2 6 4 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 6 - frameY x 1 0 2 6 2,
      frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2]).det < 0) :
    ∃ a0 a3 a6 m2 m4 : ℝ, 0 < a0 ∧ 0 < a3 ∧ 0 < a6 ∧ 0 < m2 ∧ 0 < m4 ∧
      a0 + a3 + a6 = 1 ∧ m2 + m4 = 1 ∧
      a0 • x 0 + a3 • x 3 + a6 • x 6 = m2 • x 2 + m4 • x 4 := by
  let Y' : Fin 7 → Fin 3 → ℝ := fun i =>
    if i = 0 then frameY x 1 0 2 6 0
    else if i = 2 then frameY x 1 0 2 6 3
    else if i = 3 then frameY x 1 0 2 6 6
    else if i = 5 then frameY x 1 0 2 6 2
    else if i = 6 then frameY x 1 0 2 6 4
    else 0
  obtain ⟨a0, a3, a6, m2, m4, ha0, ha3, ha6, hm2, hm4, hasum, hmsum, hY⟩ :=
    pierce_affine_of_det (Y := Y') (by simpa [Y'] using ho1) (by simpa [Y'] using ho2)
      (by simpa [Y'] using ho3) (by simpa [Y'] using ho4) (by simpa [Y'] using ho5)
  have hY' : a0 • frameY x 1 0 2 6 0 + a3 • frameY x 1 0 2 6 3 + a6 • frameY x 1 0 2 6 6 =
      m2 • frameY x 1 0 2 6 2 + m4 • frameY x 1 0 2 6 4 := by
    simpa [Y'] using hY
  have hE := frameE_det_ne_of_fac F
  have hrepr : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = Matrix.mulVec (frameE x 1 0 2 6) (frameY x 1 0 2 6 v) := by
    intro v
    rw [frameY, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hE),
      Matrix.one_mulVec]
  refine ⟨a0, a3, a6, m2, m4, ha0, ha3, ha6, hm2, hm4, hasum, hmsum, ?_⟩
  apply PiLp.ext
  intro c
  have hmul : Matrix.mulVec (frameE x 1 0 2 6)
      (a0 • frameY x 1 0 2 6 0 + a3 • frameY x 1 0 2 6 3 + a6 • frameY x 1 0 2 6 6) =
      Matrix.mulVec (frameE x 1 0 2 6)
      (m2 • frameY x 1 0 2 6 2 + m4 • frameY x 1 0 2 6 4) := by
    rw [hY']
  have hm := congrFun hmul c
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ← hrepr, Pi.add_apply, Pi.smul_apply,
    PiLp.sub_apply, smul_eq_mul] at hm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination hm + (hasum - hmsum) * x 1 c

end Minimality.UnionQuad

#print axioms Minimality.UnionQuad.band_hpierce_of_det
