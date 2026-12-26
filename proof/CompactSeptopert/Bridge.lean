module

public import CompactSeptopert.Final
public import Septopert.Integer

@[expose] public section

/-! # The statement for `Septopert.intVerts`

Only this file imports the older proof, for its definition of the vertex set. Nothing in the compact proof needs it. -/

namespace CompactSeptopert

attribute [local instance] septopert

theorem verts_eq : verts = Septopert.intVerts := by
  unfold verts Septopert.intVerts
  congr 1
  funext i
  ext k
  fin_cases i <;> fin_cases k <;> norm_num [vR, V, toR3, Septopert.intVertexQ, Solid.a, Solid.b, Solid.c, Solid.d, Solid.e]

/-- **The Septopert does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopert_compact : IsNopert Septopert.intVerts := verts_eq ▸ isNopert_septopert

end CompactSeptopert

end
