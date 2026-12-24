module

public import Pipeline.CapStrict
public import SeptopertM18.CapsNative

@[expose] public section

/-!
# The cap of the SeptopertM18 at its mirror normal: fits with contact

`Caps.lean` shows that there are no passages in the cap at the mirror normal (1, 0, -1), given a checked certificate. With the
strict check (`Pipeline.CapStrict`) also the fits with contact are excluded, except for the identity (`CapFitHolds`). The mirror
image of the identity is a fit too; it is excluded because the pose lies in the cell of the mirror.
-/

namespace SeptopertM18
open Noperts

open Noperts.Pipeline
open Noperts.Pipeline.Cap
open scoped Matrix

/-- In the cap at the mirror normal the identity is the only fit with contact. -/
def CapFitHolds : Prop :=
  ∀ p : MatrixPose, InCapView p.view → ∀ w : Fin 3 → ℝ, p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) →
    InCapCayley w →
    Matrix.trace (halfTurnMat p.view * p.relativeRotation * mirrorQMat 1) ≤ Matrix.trace p.relativeRotation →
    FitsWithin 0 p solid → w = 0

/-- The strict check of a certificate for this cap (the subtrees at depth 6 as parallel tasks). -/
def capFitOk (c : CapCert) : Bool :=
  decide (c.st.strongScale = 2) && decide (1 ≤ c.st.mcm) && decide (c.st.x = capX) && decide (c.st.e1 = capE1) &&
    decide (c.st.e2 = capE2) && decide (c.pr.mu0 = capMu0) && decide (c.verts = solidVerts) && decide (c.Gcol = capGcol) &&
    c.checkParS 6

/-- A strictly checked certificate verifies the claim. -/
theorem capFitHolds_of_cert (c : CapCert) (hc : capFitOk c = true) : CapFitHolds := by
  intro p hu w hR hw hcell hfit
  simp only [capFitOk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hS, hmcm⟩, hx⟩, he1⟩, he2⟩, hmu⟩, hV⟩, hG⟩, hck⟩ := hc
  have hf := frameCoord_eq c.st hx he1 he2
  have hrange : ∀ i : Fin 3, (c.st.range i : ℝ) = 2 := by
    intro i; simp only [Setup.range, hS]; split_ifs <;> norm_num
  obtain ⟨hu0, hu1, hu2⟩ := hu
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hmu' : (c.pr.mu0 : ℝ) = capMu0 := by rw [hmu]
  refine c.eq_zero_of_fits (CapCert.checkS_of_par hck) (by omega) hmcm solid (solid_eq_hull c.verts hV) p ?_ ?_ ?_ w hR ?_ ?_ hfit
  · rw [(hf p.view).2.2]; linarith
  · rw [(hf p.view).1, (hf p.view).2.2, hmu']; linarith
  · rw [(hf p.view).2.1, (hf p.view).2.2, hmu', abs_div, abs_two]; linarith
  · intro i
    rw [hrange i, hmu']
    fin_cases i
    · change |frameCoord c.st w 0| ≤ 2 * (capMu0 : ℝ) ^ 1
      rw [(hf w).1, pow_one]; exact hw1
    · change |frameCoord c.st w 1| ≤ 2 * (capMu0 : ℝ) ^ 1
      rw [(hf w).2.1, pow_one, abs_div, abs_two]; linarith
    · change |frameCoord c.st w 2| ≤ 2 * (capMu0 : ℝ) ^ 2
      rw [(hf w).2.2, abs_div, abs_two]; linarith
  · intro _
    rw [hG, gMat_capGcol]
    exact hcell

/-- Cayley vectors of length at most 1/91 lie in the weighted box of the cap. -/
theorem inCapCayley_of_norm {w : Fin 3 → ℝ} (h : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 91) ^ 2) : InCapCayley w := by
  unfold InCapCayley capMu0
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> refine abs_le_of_sq_le_sq ?_ (by norm_num) <;>
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 0 + w 2), sq_nonneg (w 0 - w 2)]

end SeptopertM18
