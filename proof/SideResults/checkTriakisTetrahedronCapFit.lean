import TriakisTetrahedron.CapFit
/-!
Checks a certificate for the triakis tetrahedron (`a = 11/20`) at the normal of a mirror, and instantiates the claim that the identity is the only fit with
contact there (`TriakisTetrahedron.CapFitHolds`).

Usage: `checkTriakisTetrahedronCapFit <cap.cert> [diag]` (`diag`: only the result and the time of each chart in the file).
-/
open TriakisTetrahedron

def main : List String → IO UInt32 :=
  Noperts.Pipeline.KCap.QuarterCap.capMain "checkTriakisTetrahedronCapFit" "CapFitHolds" CapFit.verts CapFit.setup 12 CapFit.capFitHolds_of_cert
