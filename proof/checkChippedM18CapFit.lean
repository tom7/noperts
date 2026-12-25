import ChippedM18.CapFit
/-!
Checks a cap certificate of the Chipped M18 at its mirror normal with the strict test, and instantiates the claim about fits
with contact (`ChippedM18.capFitHolds_of_cert`).

Usage: `checkChippedM18CapFit <cap.cert> [diag]` (`diag`: only the result and the time of each chart in the file).
-/
open ChippedM18

def main : List String → IO UInt32 :=
  Noperts.Pipeline.Cap.capFitMain "checkChippedM18CapFit" "CapFitHolds" decodeCert capFitOk capFitHolds_of_cert
