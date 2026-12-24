import Septopert.FarTree
import Septopert.NativeExecutable
import Septopert.PackedSolutionTree

/-!
Native executable that checks the far trees of the Septopert and, if they are all valid, constructs a proof of `FarTablesValid`.
By `MinimalityExtra.nopertsNearSeptopert_of_tables` (a Lean proof) this is one of the three checked facts behind `NopertsNearSeptopert`: The
Septopert fits into itself, even with contact, only near its trivial poses. (That theorem is not imported here, so that this program does
not have to link `MinimalityExtra`.)

Usage:
  checkSeptopertFar <directory>
    Checks all four chart tables. On success it prints
      instantiated: FarTablesValid (the Septopert fits into itself only near the trivial poses)
  checkSeptopertFar chart <directory> <chart>
    Checks one chart's table.

The directory holds `c<C>/t<T>.pack` (chart C = 0..3, code T = 0..15), in the format of `constructSeptopert`. A cap row has the number of a ball
of `farBalls`: 0 for `|w| ≤ 1/200` and all views, 1 for `|w| ≤ 1/46` and the views in the cone of (2, 1, 0), (1, 1, 1), (1, 1, 0).
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline
open Septopert
open Septopert.SolutionTree
open Septopert.NativeExecutable

private def chunks : Nat := 256

/-- Read the packs of a chart as bytes and index them. The rows are decoded on demand. -/
def loadFarChart (directory : String) (chart : CayleyAtlas.ChartIndex) :
    IO {table : SolutionTree.Table // table.chart = chart} := do
  let codes := ViewCover.codeTriangles.size
  let mut packs : Array PackedSolutionTree.LazyPack := #[]
  for t in [0:codes] do
    packs := packs.push
      (PackedSolutionTree.LazyPack.index chart (← IO.FS.readBinFile s!"{directory}/c{chart.val}/t{t}.pack"))
  let table := PackedSolutionTree.decodeCodeTablesLazy chart #[] packs
  log s!"chart {chart}: {codes} packs, {table.size} rows"
  pure ⟨table, rfl⟩

/-- Check one chart, and keep only the fact that it has a valid table. -/
def checkFarChart (directory : String) (chart : CayleyAtlas.ChartIndex) :
    IO (PLift (∃ table : SolutionTree.Table, table.chart = chart ∧ table.ValidFar 0 farBalls)) := do
  let table ← loadFarChart directory chart
  let tasks := farTasks 0 farBalls table.1 chunks
  waitChunks s!"chart {chart}" table.1.size chunks tasks
  if h : validFarWithTasksB table.1 chunks tasks = true then
    pure ⟨⟨table.1, table.2, Table.ValidFar.of_withTasksB h⟩⟩
  else
    throw (IO.userError s!"chart table {chart} is not valid")

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] => let _ ← checkFarChart d (Fin.ofNat 4 c.toNat!)
                       log "valid"
  | [d] => do
      let v0 ← checkFarChart d 0
      let v1 ← checkFarChart d 1
      let v2 ← checkFarChart d 2
      let v3 ← checkFarChart d 3
      have hvalid : FarTablesValid := by
        have hall : ∀ chart : CayleyAtlas.ChartIndex,
            ∃ table : SolutionTree.Table, table.chart = chart ∧ table.ValidFar 0 farBalls := by
          intro chart
          fin_cases chart
          · exact v0.down
          · exact v1.down
          · exact v2.down
          · exact v3.down
        choose table h using hall
        exact ⟨table, fun chart => (h chart).1, fun chart => (h chart).2⟩
      let _result : PLift (FarTablesValid) := ⟨hvalid⟩
      IO.println "instantiated: FarTablesValid (the Septopert fits into itself only near the trivial poses)"
  | _ => throw (IO.userError "usage: checkSeptopertFar <directory> | chart <directory> <chart>")
