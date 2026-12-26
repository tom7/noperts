module

public import CompactSeptopertM18.Final
public import SeptopertM18

@[expose] public section

/-! # The statement for `SeptopertM18.septopert`

Only this file imports the older proof, for its definition of the vertex set. Nothing in the compact proof needs it. -/

namespace CompactSeptopertM18

theorem vertices_eq : vertices = SeptopertM18.septopert := by
  norm_num [vertices, SeptopertM18.septopert]

/-- **SeptopertM18 does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopertM18_compact : IsNopert SeptopertM18.septopert := vertices_eq ▸ isNopert_septopertM18

end CompactSeptopertM18

end
