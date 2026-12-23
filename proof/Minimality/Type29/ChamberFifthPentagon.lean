module

public import Minimality.Type29.ChamberFifthBackup

@[expose] public section

/-! Pentagonal backup views and finite certificates against all weak depth alternatives. -/

set_option autoImplicit false
open Finset Filter Topology
open scoped RealInnerProductSpace
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.LexCell
open Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

inductive FifthPentagon
  | rim02465
  | rim12364
  | rim12365
  | rim01435
  | rim02365
  | rim01432

def FifthPentagon.cycle : FifthPentagon → ZMod 5 → Fin 7
  | .rim02465 => ![0, 2, 4, 6, 5]
  | .rim12364 => ![1, 2, 3, 6, 4]
  | .rim12365 => ![1, 2, 3, 6, 5]
  | .rim01435 => ![0, 1, 4, 3, 5]
  | .rim02365 => ![0, 2, 3, 6, 5]
  | .rim01432 => ![0, 1, 4, 3, 2]

def FifthPentagon.up : FifthPentagon → Finset (Fin 9)
  | .rim02465 => {0, 1, 4, 5}
  | .rim12364 => {4, 6, 7}
  | .rim12365 => {4, 5, 6, 7}
  | .rim01435 => {0, 2, 3, 4, 6}
  | .rim02365 => {0, 1, 4, 5, 6, 7}
  | .rim01432 => {0, 4, 6}

def fifthPentagonQuartet : Fin 5 → Fin 4 → ZMod 5 :=
  ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 3, 4], ![0, 2, 3, 4], ![1, 2, 3, 4]]

/-- Orient each quartet so its front diagonal occupies slots 0 and 2. -/
def FifthPentagon.oriented (r : FifthPentagon) (flip : Fin 5 → Bool) (i : Fin 5) (j : Fin 4) :
    Fin 7 :=
  r.cycle (fifthPentagonQuartet i (if flip i then (![1, 0, 3, 2] : Fin 4 → Fin 4) j else j))

def FifthPentagon.view (N : NF29 x) (r : FifthPentagon) (flip : Fin 5 → Bool) (v : ℝ³) : Prop :=
  CellAt (s0x_fac29 N.facets) r.up r.upᶜ v ∧
    ∀ i, FrontOf (x (r.oriented flip i 0)) (x (r.oriented flip i 2))
      (x (r.oriented flip i 1)) (x (r.oriented flip i 3)) v

end Minimality.H29

end
