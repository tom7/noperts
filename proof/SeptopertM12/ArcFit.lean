module

public import SeptopertM12.ArcCap
public import Pipeline.ArcCapStrict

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

/-- The strict check of an arc cap certificate. -/
def arcFitOk (c : ArcCap.Cert) : Bool := strictCertCheck arcVerts apexFrame m12Params c

def arcFitOkPar (c : ArcCap.Cert) : Bool := strictCertCheckPar arcVerts apexFrame m12Params c

theorem arcFitOk_of_par (c : ArcCap.Cert) (h : arcFitOkPar c = true) : arcFitOk c = true :=
  strictCertCheck_of_par _ _ _ c h

/-- **Fits with contact in the arc cap**: With a strictly checked certificate, the only one is the identity. -/
theorem arcFitHolds_of_cert (c : ArcCap.Cert) (hc : arcFitOk c = true) : ArcFitHolds := by
  intro p hv w hR hw hfit
  rw [← hull_arcVerts] at hfit
  obtain ⟨a, b, x, y, z, ξ, hab, hx, hy, hz, hu, rfl⟩ := exists_apex_coords apexFrame_ok hv hw
  exact cover_good_m12 (closed_of_strictCert m12Params_ok hc) hab hx hy hz p ξ hu hR hfit

end SeptopertM12
