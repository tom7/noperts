module

public import SeptopertM12.ArcCap

@[expose] public section

/-!
# The arc cap of the SeptopertM12, for fits with contact

`ArcCap.lean` excludes passages near the arc of views from (2, 2, -1) towards the mirror normal. `ArcFitHolds` is the claim for
fits with contact, and `arcFitHolds_of_cert` derives it from a certificate that passes the strict check `arcFitOk`: The witness
polynomials are positive at all poses other than the identity.
-/

namespace SeptopertM12
open Noperts

open Noperts.Pipeline
open Noperts.Pipeline.ArcCap
open Noperts.Pipeline.KCap (rdot)

/-- In the arc cap the identity is the only fit with contact. -/
def ArcFitHolds : Prop :=
  ∀ p : MatrixPose, InArc p.view → ∀ w : Fin 3 → ℝ, p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) →
    rdot w w ≤ (1 / 46) ^ 2 → FitsWithin 0 p solid → w = 0

/-- The apex frame, with the strict check of the leaves. -/
def strictFrame : ArcCap.Frame ℚ := { apexFrame with strict := true }

/-- The strict check of an arc cap certificate. -/
def arcFitOk (c : ArcCap.Cert) : Bool := certCheck arcVerts strictFrame m12Params c

def arcFitOkPar (c : ArcCap.Cert) : Bool := certCheckPar arcVerts strictFrame m12Params c

theorem arcFitOk_of_par (c : ArcCap.Cert) (h : arcFitOkPar c = true) : arcFitOk c = true :=
  certCheck_of_par _ _ _ c h

theorem strictFrame_ok : FrameOk strictFrame :=
  ⟨apexFrame_ok.h12, apexFrame_ok.h1x, apexFrame_ok.h2x, apexFrame_ok.n1, apexFrame_ok.n2, apexFrame_ok.nx,
    apexFrame_ok.k1, apexFrame_ok.k2, apexFrame_ok.k3, apexFrame_ok.w1, apexFrame_ok.w2, apexFrame_ok.w3⟩

/-- **Fits with contact in the arc cap**: With a strictly checked certificate, the only one is the identity. -/
theorem arcFitHolds_of_cert (c : ArcCap.Cert) (hc : arcFitOk c = true) : ArcFitHolds := by
  intro p hv w hR hw hfit
  rw [← hull_arcVerts] at hfit
  exact (arc_pose_of_norm_m12 hc strictFrame_ok p hv w hR hw).2 rfl hfit

end SeptopertM12
