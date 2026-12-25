import ChippedM18.FarTree
import ChippedM18.NativeExecutable
import ChippedM18.PackedSolutionTree

/-!
Native executable that checks the far trees of the Chipped M18 and, if they are all valid, constructs a proof of `FarTablesValid`.
By `MinimalityExtra.ChippedNear.chippedM18FamilyOfNoperts_of_tables` (a Lean proof) this is one of the three checked facts behind `ChippedM18FamilyOfNoperts`: The
Chipped M18 fits into itself, even with contact, only near its trivial poses. (That theorem is not imported here, so that this program does
not have to link `MinimalityExtra`.)

Usage:
  checkChippedM18Far <directory>
    Checks all four chart tables. On success it prints
      instantiated: FarTablesValid (the Chipped M18 fits into itself only near the trivial poses)
  checkChippedM18Far chart <directory> <chart>
    Checks one chart's table.

The directory holds `c<C>/t<T>.pack` (chart C = 0..3, code T = 0..31), in the format of `constructChippedM18`. A cap row has the number of a ball
of `farBalls`: 0 for `|w| ≤ 1/400` and all views, 1 and 2 for `|w| ≤ 1/46` and the arc cap, 3 for `|w| ≤ 1/91` and the cap at the mirror normal.
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline
open ChippedM18
open ChippedM18.SolutionTree
open ChippedM18.NativeExecutable

/-- Read the packs of a chart as bytes and index them. The rows are decoded on demand. -/
def loadFarChart (directory : String) (chart : CayleyAtlas.ChartIndex) :
    IO {table : SymmetricFar.Table // table.chart = chart} := do
  let codes := ViewCover.codeTriangles.size
  let mut packs : Array PackedSolutionTree.LazyPack := #[]
  for t in [0:codes] do
    packs := packs.push
      (PackedSolutionTree.LazyPack.index chart (← IO.FS.readBinFile s!"{directory}/c{chart.val}/t{t}.pack"))
  let table := PackedSolutionTree.decodeCodeTablesLazy chart #[] packs
  log s!"chart {chart}: {codes} packs, {table.size} rows"
  pure ⟨table.far, rfl⟩

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] =>
      let _ ← SymmetricFar.checkChart 0 ViewCover.codeTriangles farBalls (loadFarChart d) (Fin.ofNat 4 c.toNat!)
      log "valid"
  | [d] =>
      let _result : PLift FarTablesValid ← SymmetricFar.checkFarTables 0 ViewCover.codeTriangles farBalls (loadFarChart d)
      IO.println "instantiated: FarTablesValid (the Chipped M18 fits into itself only near the trivial poses)"
  | _ => throw (IO.userError "usage: checkChippedM18Far <directory> | chart <directory> <chart>")
