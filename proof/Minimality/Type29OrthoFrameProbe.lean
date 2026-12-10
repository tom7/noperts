module

public import Minimality.GenericOrthoFrame
public import Minimality.SilS0XD

/-!
# Type29OrthoFrameProbe

Instantiation test (no new mathematics): the generic orthogonal-frame axis split
`Gen.splitAny_of_orthoFrame` and the metric-free facet-axis signs apply verbatim to the Type 29
facet family `s0x_S29` (7 vertices, 9 facets with the quad 1456), at any corner of three pairwise
right-angled edges.  The hypotheses are satisfiable (the standard basis frame).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.Split Minimality.H21 Minimality.LexCell

namespace Minimality.H29.OrthoFrameProbe

/-- Axis split at three right-angled edges `x (e c) - x v` of a Type 29 solid. -/
theorem splitAny_cornerFrame29 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) (v : Fin 7)
    (e : Fin 3 → Fin 7)
    (h01 : ⟪x (e 0) - x v, x (e 1) - x v⟫ = 0) (h02 : ⟪x (e 0) - x v, x (e 2) - x v⟫ = 0)
    (h12 : ⟪x (e 1) - x v, x (e 2) - x v⟫ = 0) (hne : ∀ i, x (e i) ≠ x v)
    (c c1 c2 : Fin 3) (hc1 : c + 1 = c1) (hc2 : c + 2 = c2) (s1 s2 s3 : ℝ) (hs1 : s1 ≠ 0)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (cyc : ZMod k → Fin 7) (hc : Function.Injective cyc)
    (pat : Fin 9 → Bool) (hcyc : S0xCycOK s0x_S29 cyc pat)
    (hfac : ∀ t : Fin 9,
      LexPos3 (if pat t then s1 * ⟪F.N t, x (e c) - x v⟫ else -(s1 * ⟪F.N t, x (e c) - x v⟫))
              (if pat t then s2 * ⟪F.N t, x (e c1) - x v⟫ else -(s2 * ⟪F.N t, x (e c1) - x v⟫))
              (if pat t then s3 * ⟪F.N t, x (e c2) - x v⟫ else -(s3 * ⟪F.N t, x (e c2) - x v⟫)))
    (a cc : ZMod k) (hca : cc ≠ a) (hca1 : cc ≠ a + 1) (σ : ℝ)
    (hrows : ∀ i : ZMod k, i ≠ a → ∀ j : ZMod k, (j = i ∨ j = i + 1) → j ≠ cc →
      0 < σ * Gen.ofY (fun i => x (e i) - x v) (x (cyc j) - x (cyc cc)) c *
        Gen.ofCr (fun i => x (e i) - x v) c (x (cyc (i + 1)) - x (cyc i))
          (x (cyc (a + 1)) - x (cyc a))) :
    Gen.SplitAny F :=
  Gen.splitAny_of_orthoFrame F (fun i => x (e i) - x v) (Gen.cornerFrame_orth x v e h01 h02 h12)
    (Gen.cornerFrame_pos x v e hne) c c1 c2 hc1 hc2 s1 s2 s3 hs1 hk cyc hc pat hcyc hfac a cc hca hca1 σ
    hrows

/-- The frame hypotheses are satisfiable: the standard basis. -/
example : (∀ i j : Fin 3, i ≠ j → ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³),
    EuclideanSpace.single j (1 : ℝ)⟫ = 0) ∧ ∀ i : Fin 3, 0 < ⟪(EuclideanSpace.single i (1 : ℝ) : ℝ³),
    EuclideanSpace.single i (1 : ℝ)⟫ := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [EuclideanSpace.inner_single_left, hij.symm]
  · simp

end Minimality.H29.OrthoFrameProbe

#print axioms Minimality.H29.OrthoFrameProbe.splitAny_cornerFrame29
