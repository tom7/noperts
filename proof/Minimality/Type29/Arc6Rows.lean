module

public import Minimality.Type29.Arc6

/-!
# Type 29: more rim rows (seg14, BD, DE), the BG tilt, and the certificate lemma
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM Minimality.LexCell Minimality.GenQuad
open Minimality.ArcView

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

open StageG StageGL5

namespace QuadView

/-! ### The three new views

`vSeg`: the edge `x1 x4` (facets 124, 1456 edge-on), `vBD`: the edge `x0 x5` (facets 015, 035 edge-on), `vDE`: line 035/124.
-/

/-! ### Rows -/

/-! ### Rows as linear forms (`form_V_ij`: `z_i ≤ z_j` at the view `V`) -/

/-! ### The BG tilt exists (no parameter `w`) -/

/-- The explicit tilt at the view BG: `Y` at `(0, -(e+1)/(c-k+1), -1)`. -/
noncomputable def wBG (N : NF29 x) (c e k : ℝ) : ℝ³ := Y N 0 (-((e + 1) / (c - k + 1))) (-1)

/-- **Tilt at BG.**  If `vBG3 = h (c - k + 1) > 0` (the normals of 015 and 234 are not parallel), `wBG` turns both edge-on facets
015 and 234 down: `⟨N015, w⟩ < 0` and `⟨N234, w⟩ < 0`. -/
theorem BG_tilt (N : NF29 x) {a b h c e k s t : ℝ} (L : Lt N a b h c e k s t) (h3 : 0 < vBG3 h c k) :
    tl N (wBG N c e k) 1 < 0 ∧ tl N (wBG N c e k) 6 < 0 := by
  have hh : 0 < h := by rw [L.hh]; exact N.hh0
  have ha : 0 < a := by rw [L.ha]; linarith [N.ha0]
  have hck : 0 < c - k + 1 := by
    simp only [vBG3] at h3
    by_contra hn; push Not at hn; nlinarith [mul_nonneg hh.le (neg_nonneg.2 hn)]
  have hM : (e + 1) / (c - k + 1) * (c - k + 1) = e + 1 := div_mul_cancel₀ _ hck.ne'
  unfold tl wBG
  constructor
  · rw [inner_Y]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    rw [ff_eq L, ffp_1]; linarith
  · rw [inner_Y]
    refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    rw [ff_eq L, ffp_6]
    have : 1 - -c - k = c - k + 1 := by ring
    rw [this]; nlinarith [hM]

/-! ### The certificate lemma (pure algebra) -/

/-- The coefficients of `lfrm α β γ u q r`. -/
def lfc (α β γ u q r : ℝ) : Fin 6 → ℝ :=
  ![α * u, β * q, γ * r, α * q + β * u, α * r + γ * u, β * r + γ * q]

/-! ### The instance: `z3 ≤ z1` at the arc end `Q` -/

/-! ### Satisfiability of the hypotheses on one exact shape each -/

end QuadView

end Minimality.H29
