import MinimalityExtra.ThreefoldFaces

/-!
# Solids with seven faces and a symmetry of order three: the check of the boxes

`checkSevenFacesSymmetry chart1.txt chart2.txt chart3.txt` reads three trees of boxes (the first two for solids with a triangle on the axis, the
third one for a hexagon) and checks each box in exact integer arithmetic. If it accepts them, it has built a proof of
`SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert`. This is a computation of compiled code, not of the kernel.
-/

open MinimalityExtra.ThreefoldBoxes MinimalityExtra.ThreefoldNormalForm

/-- Read a tree in prefix order. The witnesses are in units of `2 ^ (-24)`. Nothing is assumed about the result: the checker tests it. -/
partial def readTree (h : IO.FS.Stream) : IO Tree := do
  let ws := ((← h.getLine).trimAscii.toString.splitOn " ").filter (· ≠ "")
  match ws with
  | ["S", d] =>
      let l ← readTree h
      let r ← readTree h
      return .split d.toNat! l r
  | "K" :: _ => return .inside
  | "L" :: k :: xs => return .leaf k.toNat! (xs.map (fun x => x.toInt! * 1048576)).toArray
  | _ => throw (IO.userError "bad line")

def load (f : String) : IO Tree := do
  IO.FS.withFile f .read fun h => readTree (IO.FS.Stream.ofHandle h)

/-- Checks the three trees and, if all are accepted, builds the proof. -/
def main (args : List String) : IO Unit := do
  match args with
  | [f₁, f₂, f₃] =>
      let t₁ ← load f₁
      let t₂ ← load f₂
      let t₃ ← load f₃
      if h₁ : check true t₁ (root true) = true then
        if h₂ : check false t₂ (root false) = true then
          if h₃ : MinimalityExtra.ThreefoldHexagon.check t₃ (root true) = true then
            let _result : PLift SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert := ⟨sevenFacesWithSymmetryOfOrderThree h₁ h₂ h₃⟩
            IO.println "instantiated: SevenFacesWithSymmetryOfOrderThreeIsLocallyRupert"
          else throw (IO.userError "the third tree is not accepted")
        else throw (IO.userError "the second tree is not accepted")
      else throw (IO.userError "the first tree is not accepted")
  | _ => throw (IO.userError "usage: checkSevenFacesSymmetry <chart1> <chart2> <chart3>")
