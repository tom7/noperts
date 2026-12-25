import MinimalityExtra.ThreefoldBoxes

/-!
# Solids with seven faces and a threefold axis: the check of the boxes

`checkSevenFacesThreefold chart1.txt chart2.txt` reads the two trees of boxes and checks each box in exact integer arithmetic. If it accepts
both, it has built a proof of `SevenFacesWithThreefoldAxisIsLocallyRupert`. This is a computation of compiled code, not of the kernel.
-/

open MinimalityExtra.ThreefoldBoxes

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

/-- Checks the two trees and, if both are accepted, builds the proof that all the solids are locally Rupert. -/
def main (args : List String) : IO Unit := do
  match args with
  | [f₁, f₂] =>
      let t₁ ← load f₁
      let t₂ ← load f₂
      if h₁ : check true t₁ (root true) = true then
        if h₂ : check false t₂ (root false) = true then
          let _result : PLift SevenFacesWithThreefoldAxisIsLocallyRupert := ⟨isLocallyRupert_of_check h₁ h₂⟩
          IO.println "instantiated: SevenFacesWithThreefoldAxisIsLocallyRupert"
        else throw (IO.userError "the second tree is not accepted")
      else throw (IO.userError "the first tree is not accepted")
  | _ => throw (IO.userError "usage: checkSevenFacesThreefold <chart1> <chart2>")
