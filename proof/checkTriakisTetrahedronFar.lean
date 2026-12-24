import TriakisTetrahedron.FarTree
import SeptopertM18.PackedGroupFar

/-!
Native executable that checks the far trees of a triakis tetrahedron (`a = 11/20`) and, if they are all valid, constructs a proof of
`TriakisTetrahedron.Model.FarTablesValid`: the solid fits into itself, even with contact, only near its trivial poses.

Usage:
  checkTriakisTetrahedronFar <directory>            Checks the 28 files c<C>/t<T>.pack (chart C = 0..3, triangle of views T = 0..6).
  checkTriakisTetrahedronFar chart <directory> <C>  Checks one chart.
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline TriakisTetrahedron.Model

/-- 12 of the symmetries are rotations. -/
def load (directory : String) := PackedGroupFar.loadChart directory 12 codes.size

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] =>
      let _ ← GroupFar.checkChart tetrahedral 0 codes balls (load d) (Fin.ofNat 4 c.toNat!)
      IO.println "valid"
  | [d] =>
      let _result : PLift FarTablesValid ← GroupFar.checkFarTables tetrahedral 0 codes balls (load d)
      IO.println "instantiated: TriakisTetrahedron.Model.FarTablesValid (the solid fits into itself only near the trivial poses)"
  | _ => throw (IO.userError "usage: checkTriakisTetrahedronFar <directory> | chart <directory> <chart>")
