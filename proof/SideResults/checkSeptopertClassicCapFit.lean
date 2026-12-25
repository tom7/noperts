import SeptopertClassic.CapFit
/-!
Checks a cap certificate of Septopert Classic at its mirror normal with the strict test, and instantiates the claim about fits
with contact (`SeptopertClassic.capFitHolds_of_cert`).

Usage: `checkSeptopertClassicCapFit <cap.cert> [diag]` (`diag`: only the result and the time of each chart in the file).
-/
open SeptopertClassic

def main : List String → IO UInt32 :=
  Noperts.Pipeline.Cap.capFitMain "checkSeptopertClassicCapFit" "CapFitHolds" decodeCert capFitOk capFitHolds_of_cert
