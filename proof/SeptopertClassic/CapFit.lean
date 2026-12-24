module

public import Pipeline.MirrorCapFit
public import SeptopertClassic.CapsNative

@[expose] public section

/-!
# The cap of Septopert Classic at its mirror normal: fits with contact

`Caps.lean` shows that there are no passages in the cap at the mirror normal (1, 0, -1), given a checked certificate. With the strict check
(`Pipeline.CapStrict`) also the fits with contact are excluded, except for the identity (`CapFitHolds`).
-/

namespace SeptopertClassic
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
  exact c.eq_zero_of_mirrorCap (CapCert.checkS_of_par hck) hS hmcm (frameCoord_eq c.st hx he1 he2) hmu (solid_eq_hull c.verts hV) hu hR hw
    (by rw [hG, gMat_capGcol]; exact hcell) hfit

end SeptopertClassic
