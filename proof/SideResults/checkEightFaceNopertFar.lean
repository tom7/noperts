import EightFaceNopert.SolidModel
import Pipeline.PackedFarTree

/-!
Native executable that checks the far tables of the solid with eight faces (`MinimalityExtra.EightFaceNopert.vert`) and, if they are all
valid, constructs a proof of `EightFaceNopert.FarTablesValid`. By `MinimalityExtra.EightFaceNopert.fitsOnlyWithin_of_farTables` (a Lean proof) a
shadow of this solid then fits into a shadow of the solid only if the relative rotation has an angle of at most `2 arctan (1/768)`.
(That theorem is not imported here, so that this program does not have to link `MinimalityExtra`.)

Usage:
  checkEightFaceNopertFar <directory>            Checks the 16 files c<C>/t<T>.pack (chart C = 0..3, octant of views T = 0..3).
  checkEightFaceNopertFar chart <directory> <C>  Checks one chart.
The data is untrusted. Set `LEAN_NUM_THREADS` to use fewer threads.
-/

open Noperts.Pipeline EightFaceNopert

def main (args : List String) : IO Unit := do
  match args with
  | ["chart", d, c] =>
      let _ ← PackedFarTree.checkChart d 0 (1 / 768 ^ 2) (Fin.ofNat 4 c.toNat!)
      IO.println "valid"
  | [d] =>
      let _result : PLift EightFaceNopert.FarTablesValid ← PackedFarTree.checkFarTables d 0 (1 / 768 ^ 2)
      IO.println "instantiated: EightFaceNopert.FarTablesValid (the solid fits into itself only near the identity)"
  | _ => throw (IO.userError "usage: checkEightFaceNopertFar <directory> | chart <directory> <chart>")
