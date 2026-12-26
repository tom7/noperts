module

public import CompactSeptopertM18.Final
public import SeptopertM18.Vertices

@[expose] public section

/-! # The statement for `SeptopertM18.septopert`

`SeptopertM18/Vertices.lean` defines the vertex set. The older proof is about the same set. -/

namespace CompactSeptopertM18

theorem vertices_eq : vertices = SeptopertM18.septopert := by
  norm_num [vertices, SeptopertM18.septopert]

/-- **SeptopertM18 does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopertM18_compact : IsNopert SeptopertM18.septopert := vertices_eq ▸ isNopert_septopertM18

end CompactSeptopertM18

end
