module

public import Minimality.Type24Quad
public import Minimality.CSLCorner
public import Minimality.RDispatch24

@[expose] public section

/-!
# Type 24: the sigma = 1 boundary of the A1 tie cover (SIGMA1.md)

T26 rim `2536` (facet 346 back at T26): `lexAny_T26_2536`; tie covers `tieCover_0536_2536`,
`tieCover_01635_2536` (no `q4`, `p4` hypotheses); the two 346 facing formulas `facet8_T25`, `facet8_T26`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset

namespace Minimality.T24.Q24

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.A15 Minimality.NF29
open Minimality.GenQuad (FrontDet)
open Minimality.T24.Q45 (Q45HalfHyp)

/-! ### The two 346-facing formulas -/

/-- **A1 and not `Q45HalfPred` imply `a4 ≤ 1`** (SIGMA1 2, step 1), in `N 5` form (facet 5 = `126`;
`a_y` decreases along `N 5`): if every positive Lemma-M decomposition `x3 - x0 = s (x4-x0) + t (x5-x0)` has
`s ≤ 1` (A1) and `a5 > 1` (`⟪N5, x5 - x0⟫ < 0`), and `Q45HalfPred` fails, then `a4 ≤ 1`
(`0 ≤ ⟪N5, x4 - x0⟫`). The `kJ` case split of `Q45HalfHyp` is not needed. -/
theorem a4_le_of_not_half {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hA1 : ∀ s t : ℝ, 0 < s → 0 < t → 1 < s + t →
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s ≤ 1)
    (h5 : ⟪F.N 5, x 5 - x 0⟫ < 0) (hn : ¬ Q45HalfPred F) :
    0 ≤ ⟪F.N 5, x 4 - x 0⟫ := by
  unfold Q45HalfPred at hn
  push Not at hn
  obtain ⟨s, t, hs, ht, hst, hdec, hfail⟩ := hn
  have hs1 := hA1 s t hs ht hst hdec
  by_contra hneg
  push Not at hneg
  apply hfail
  unfold Q45HalfHyp
  refine ⟨fun _ => ⟨fun _ => h5, fun h => absurd hs1 (not_le.2 h)⟩, fun _ => ⟨fun _ => hneg, fun h => ?_⟩,
    fun _ => ⟨hneg, h5⟩⟩
  have e : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
    rw [this, hdec]; module
  rw [e, inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith [mul_neg_of_pos_of_neg hs hneg, mul_neg_of_pos_of_neg (sub_pos.2 h) h5]

/-! ### The c^1 identities of SIGMA1 section 2 (vertex-1 frame `y = (a, b, c)`) -/

end Minimality.T24.Q24
