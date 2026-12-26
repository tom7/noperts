module

public import CompactSeptopert.Final
public import Septopert.Integer

@[expose] public section

/-! # The statement for `Septopert.intVerts`

Only this file imports the older proof, for its definition of the vertex set. Nothing in the compact proof needs it. -/

namespace CompactSeptopert

open Compact

theorem verts_eq : septopert.verts = Septopert.intVerts := septopert.verts_eq rfl fun i => by
  ext k
  fin_cases i <;> fin_cases k <;> simp [septopert, vec, toR3, Septopert.intVertexQ]

/-- **The Septopert does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopert_compact : IsNopert Septopert.intVerts := verts_eq ▸ isNopert_septopert

end CompactSeptopert

end
