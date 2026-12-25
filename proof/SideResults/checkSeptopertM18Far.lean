import SeptopertM18.FarTree
import SeptopertM18.NativeExecutable
import SeptopertM18.PackedSolutionTree

/-!
Native executable that checks the far trees of the SeptopertM18 and, if they are all valid, constructs a proof of
`FarTablesValid (1 / 200)`. By `MinimalityExtra.OnlyLocalM18.shadowFits_septopertM18_of_farTables` (a Lean proof) this
gives `ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) (1 / 100)`: The solid fits into itself, even with contact, only near
its trivial poses. (That theorem is not imported here, so that this program does not have to link `MinimalityExtra`.)

Usage:
  checkSeptopertM18Far <chart directory>
    Checks all four chart tables. On success it prints
      instantiated: FarTablesValid (1/200) (the SeptopertM18 fits into itself only near the trivial poses)
  checkSeptopertM18Far chart <chart directory> <chart> [<n> [<N>]]
    Checks one chart's table, for the ball `|w| ≤ 1 / n` (default 200) and the allowance `η = 1 / N` (default 0).

The chart directory holds `c<C>/t<T>.pack` (chart C = 0..3, code T = 0..21), in the format of `constructSeptopertM18`.
There are no tube tables and no cap certificates. The data is untrusted.
Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline
open SeptopertM18
open SeptopertM18.SolutionTree
open SeptopertM18.NativeExecutable

private def chunks : Nat := 256

/-- The radius of the ball around the trivial poses, in Cayley coordinates. -/
private def radius : ℚ := 1 / 200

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
def checkFarChart (directory : String) (η ρ2 : ℚ) (chart : CayleyAtlas.ChartIndex) :
    IO (PLift (∃ table : SolutionTree.Table, table.chart = chart ∧ table.ValidFar η ρ2)) := do
  let table ← loadFarChart directory chart
  let tasks := farTasks η ρ2 table.1 chunks
  waitChunks s!"chart {chart}" table.1.size chunks tasks
  if h : validFarWithTasksB table.1 chunks tasks = true then
    pure ⟨⟨table.1, table.2, Table.ValidFar.of_withTasksB h⟩⟩
  else
    throw (IO.userError s!"chart table {chart} is not valid")

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] => let _ ← checkFarChart d 0 (radius ^ 2) (Fin.ofNat 4 c.toNat!)
                       log "valid"
  | ["chart", d, c, n] => let _ ← checkFarChart d 0 ((1 / n.toNat!) ^ 2) (Fin.ofNat 4 c.toNat!)
                          log "valid"
  | ["chart", d, c, n, m] => let _ ← checkFarChart d (1 / m.toNat!) ((1 / n.toNat!) ^ 2) (Fin.ofNat 4 c.toNat!)
                             log "valid"
  | [d] => do
      let v0 ← checkFarChart d 0 (radius ^ 2) 0
      let v1 ← checkFarChart d 0 (radius ^ 2) 1
      let v2 ← checkFarChart d 0 (radius ^ 2) 2
      let v3 ← checkFarChart d 0 (radius ^ 2) 3
      have hvalid : FarTablesValid radius := by
        have hall : ∀ chart : CayleyAtlas.ChartIndex,
            ∃ table : SolutionTree.Table, table.chart = chart ∧ table.ValidFar 0 (radius ^ 2) := by
          intro chart
          fin_cases chart
          · exact v0.down
          · exact v1.down
          · exact v2.down
          · exact v3.down
        choose table h using hall
        exact ⟨table, fun chart => (h chart).1, fun chart => (h chart).2⟩
      let _result : PLift (FarTablesValid radius) := ⟨hvalid⟩
      IO.println "instantiated: FarTablesValid (1/200) (the SeptopertM18 fits into itself only near the trivial poses)"
  | _ => throw (IO.userError "usage: checkSeptopertM18Far <chart directory> | chart <chart directory> <chart> [<n> [<N>]]")
