import SeptopertM12.FarTree
import SeptopertM12.NativeExecutable
import SeptopertM12.PackedSolutionTree

/-!
Native executable that checks the far trees of the SeptopertM12 and, if they are all valid, constructs a proof of `FarTablesValid`.
By `MinimalityExtra.nopertsNearSeptopertM12_of_tables` (a Lean proof) this is one of the three checked facts behind `NopertsNearSeptopertM12`: The
SeptopertM12 fits into itself, even with contact, only near its trivial poses. (That theorem is not imported here, so that this program does
not have to link `MinimalityExtra`.)

Usage:
  checkSeptopertM12Far <directory>
    Checks all four chart tables. On success it prints
      instantiated: FarTablesValid (the SeptopertM12 fits into itself only near the trivial poses)
  checkSeptopertM12Far chart <directory> <chart>
    Checks one chart's table.

The directory holds `c<C>/t<T>.pack` (chart C = 0..3, code T = 0..15), in the format of `constructSeptopertM12`. A cap row has the number of a ball
of `farBalls`: 0 for `|w| ≤ 1/250` and all views, 1 for `|w| ≤ 1/46` and the views in the cone of (2, 1, 0), (1, 1, 1), (1, 1, 0).
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline
open SeptopertM12
open SeptopertM12.SolutionTree
open SeptopertM12.NativeExecutable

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
      IO.println "instantiated: FarTablesValid (the SeptopertM12 fits into itself only near the trivial poses)"
  | _ => throw (IO.userError "usage: checkSeptopertM12Far <directory> | chart <directory> <chart>")
