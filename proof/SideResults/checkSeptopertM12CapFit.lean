import SeptopertM12.CapFit
/-!
Checks a cap certificate of the SeptopertM12 at its mirror normal with the strict test, and instantiates the claim about fits
with contact (`SeptopertM12.capFitHolds_of_cert`).

Usage: `checkSeptopertM12CapFit <cap.cert> [diag]` (`diag`: only the result and the time of each chart in the file).
-/
open SeptopertM12

def main : List String → IO UInt32 :=
  Noperts.Pipeline.Cap.capFitMain "checkSeptopertM12CapFit" "CapFitHolds" decodeCert capFitOk capFitHolds_of_cert
