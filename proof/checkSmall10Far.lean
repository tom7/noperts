import Small10.SolidModel
import Pipeline.PackedFarTree

/-!
Native executable that checks the far tables of the solid with 10 vertices (`MinimalityExtra.small10`) and, if they are all
valid, constructs a proof of `Small10.FarTablesValid`. By `MinimalityExtra.Small10Far.fitsOnlyWithin_of_farTables` (a Lean proof) a
shadow of this solid then fits into a shadow of the solid only if the relative rotation has an angle of at most `2 arctan (1/96)`.
(That theorem is not imported here, so that this program does not have to link `MinimalityExtra`.)

Usage:
  checkSmall10Far <directory>            Checks the 16 files c<C>/t<T>.pack (chart C = 0..3, octant of views T = 0..3).
  checkSmall10Far chart <directory> <C>  Checks one chart.
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline Small10

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] =>
      let _ ← PackedFarTree.checkChart d 0 (1 / 96 ^ 2) (Fin.ofNat 4 c.toNat!)
      IO.println "valid"
  | [d] =>
      let _result : PLift Small10.FarTablesValid ← PackedFarTree.checkFarTables d 0 (1 / 96 ^ 2)
      IO.println "instantiated: Small10.FarTablesValid (the solid fits into itself only near the identity)"
  | _ => throw (IO.userError "usage: checkSmall10Far <directory> | chart <directory> <chart>")
