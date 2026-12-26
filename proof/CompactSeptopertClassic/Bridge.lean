module

public import CompactSeptopertClassic.Final
public import SeptopertClassic

@[expose] public section

/-! # The statement for `SeptopertClassic.septopertClassic`

Only this file imports the older proof, for its definition of the vertex set. Nothing in the compact proof needs it. -/

namespace CompactSeptopertClassic

theorem vertices_eq : vertices = SeptopertClassic.septopertClassic := by
  norm_num [vertices, SeptopertClassic.septopertClassic]

/-- **Septopert Classic does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_septopertClassic_compact : IsNopert SeptopertClassic.septopertClassic := vertices_eq ▸ isNopert_septopertClassic

end CompactSeptopertClassic

end
