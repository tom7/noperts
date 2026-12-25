module

public import CompactSeptopert.Reduce
public import Septopert.Integer

@[expose] public section

/-! # The statement for `Septopert.intVerts`

Only this file imports the older proof, for the definition of the vertex set. -/

namespace CompactSeptopert

theorem verts_eq : verts = Septopert.intVerts := by
  unfold verts Septopert.intVerts
  congr 1
  funext i
  ext k
  fin_cases i <;> fin_cases k <;> norm_num [vR, V, toR3, Septopert.intVertexQ]

/-- If the representatives in `AllGood` are not passages, the Septopert is a nopert. -/
theorem isNopert_intVerts_of_allGood (H : AllGood) : IsNopert Septopert.intVerts := verts_eq ▸ isNopert_of_allGood H

end CompactSeptopert

end
