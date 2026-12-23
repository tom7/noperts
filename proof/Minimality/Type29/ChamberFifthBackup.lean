module

public import Minimality.Type29.ChamberFifth1235
public import Minimality.Type29.Chamber234Cover

@[expose] public section

/-! Quadrilateral view cones as backups to the fifth-edge 1235 rim. -/

set_option autoImplicit false
open Finset Filter Topology
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

inductive FifthBackupRim
  | rim0143
  | rim0142
  | rim0123
  | rim0153
  | rim0215
  | rim0235
  | rim0243
  | rim0365
  | rim1234
  | rim1235
  | rim1435
  | rim2364
  | rim3465

def FifthBackupRim.cycle : FifthBackupRim → ZMod 4 → Fin 7
  | .rim0143 => ![0, 1, 4, 3]
  | .rim0142 => ![1, 0, 2, 4]
  | .rim0123 => ![0, 1, 2, 3]
  | .rim0153 => ![0, 1, 5, 3]
  | .rim0215 => ![0, 2, 1, 5]
  | .rim0235 => ![0, 2, 3, 5]
  | .rim0243 => ![2, 4, 3, 0]
  | .rim0365 => ![0, 3, 6, 5]
  | .rim1234 => ![2, 3, 4, 1]
  | .rim1235 => ![2, 3, 5, 1]
  | .rim1435 => ![1, 4, 3, 5]
  | .rim2364 => ![3, 6, 4, 2]
  | .rim3465 => ![4, 6, 5, 3]

def FifthBackupRim.up : FifthBackupRim → Finset (Fin 9)
  | .rim0143 => {1, 3, 5, 7}
  | .rim0142 => {0, 4}
  | .rim0123 => {0, 2}
  | .rim0153 => {1, 3}
  | .rim0215 => {0, 1}
  | .rim0235 => {2, 3}
  | .rim0243 => {2, 6}
  | .rim0365 => {0, 1, 2, 4, 5, 6, 7}
  | .rim1234 => {4, 6}
  | .rim1235 => {0, 1, 2, 3}
  | .rim1435 => {0, 1, 2, 3, 4, 6}
  | .rim2364 => {6, 7}
  | .rim3465 => {0, 1, 2, 3, 4, 5, 6}

end Minimality.H29

end
