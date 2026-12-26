module

public import CompactSeptopertClassic.Final
public import SeptopertClassic.Vertices

@[expose] public section

/-! # The statement for `SeptopertClassic.septopertClassic`

`SeptopertClassic/Vertices.lean` defines the vertex set. The older proof is about the same set. -/

namespace CompactSeptopertClassic

theorem vertices_eq : vertices = SeptopertClassic.septopertClassic := by
  norm_num [vertices, SeptopertClassic.septopertClassic]

/-- **Septopert Classic does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopertClassic_compact : IsNopert SeptopertClassic.septopertClassic := vertices_eq ▸ isNopert_septopertClassic

end CompactSeptopertClassic

end
