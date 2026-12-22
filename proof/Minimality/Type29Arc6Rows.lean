module

public import Minimality.Type29Arc6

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

/-- A linear form in `UU, BB, CC, UB, UC, BC` with the given coefficients. -/
def lin6 (c : Fin 6 → ℝ) (UU BB CC UB UC BC : ℝ) : ℝ :=
  c 0 * UU + c 1 * BB + c 2 * CC + c 3 * UB + c 4 * UC + c 5 * BC

/-- The coefficients of `lfrm α β γ u q r`. -/
def lfc (α β γ u q r : ℝ) : Fin 6 → ℝ :=
  ![α * u, β * q, γ * r, α * q + β * u, α * r + γ * u, β * r + γ * q]

/-- **Certificate, forms `≤ 0`** (the convention of `lfrm`, `row_frame`): the same with all signs reversed. -/
theorem cert_general_le {ι : Type*} (s : Finset ι) (c : ι → Fin 6 → ℝ) (μ : ι → ℝ) {UU BB CC UB UC BC : ℝ}
    (hμ : ∀ i ∈ s, 0 ≤ μ i) (hF : ∀ i ∈ s, lin6 (c i) UU BB CC UB UC BC ≤ 0)
    (hUU : 0 < UU) (hBB : 0 < BB) (hCC : 0 < CC) (hUB : UB ≤ 0) (hUC : UC ≤ 0) (hBC : BC ≤ 0)
    (d0 : 0 ≤ ∑ i ∈ s, μ i * c i 0) (d1 : 0 ≤ ∑ i ∈ s, μ i * c i 1) (d2 : 0 ≤ ∑ i ∈ s, μ i * c i 2)
    (hd : 0 < ∑ i ∈ s, μ i * c i 0 ∨ 0 < ∑ i ∈ s, μ i * c i 1 ∨ 0 < ∑ i ∈ s, μ i * c i 2)
    (o3 : ∑ i ∈ s, μ i * c i 3 ≤ 0) (o4 : ∑ i ∈ s, μ i * c i 4 ≤ 0) (o5 : ∑ i ∈ s, μ i * c i 5 ≤ 0) : False := by
  have key : ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC =
      (∑ i ∈ s, μ i * c i 0) * UU + (∑ i ∈ s, μ i * c i 1) * BB + (∑ i ∈ s, μ i * c i 2) * CC +
        (∑ i ∈ s, μ i * c i 3) * UB + (∑ i ∈ s, μ i * c i 4) * UC + (∑ i ∈ s, μ i * c i 5) * BC := by
    simp only [lin6, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have h0 : ∑ i ∈ s, μ i * lin6 (c i) UU BB CC UB UC BC ≤ 0 :=
    Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hμ i hi) (hF i hi))
  rw [key] at h0
  have p0 := mul_nonneg d0 hUU.le
  have p1 := mul_nonneg d1 hBB.le
  have p2 := mul_nonneg d2 hCC.le
  have p3 := mul_nonneg_of_nonpos_of_nonpos o3 hUB
  have p4 := mul_nonneg_of_nonpos_of_nonpos o4 hUC
  have p5 := mul_nonneg_of_nonpos_of_nonpos o5 hBC
  rcases hd with h | h | h
  · linarith [mul_pos h hUU]
  · linarith [mul_pos h hBB]
  · linarith [mul_pos h hCC]

/-! ### The instance: `z3 ≤ z1` at the arc end `Q` -/

/-! ### Satisfiability of the hypotheses on one exact shape each -/

end QuadView

end Minimality.H29
