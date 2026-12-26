module

public import CompactChippedM18.Final
public import ChippedM18.Vertices

@[expose] public section

/-! # The statement for `ChippedM18.chippedM18`

`ChippedM18/Vertices.lean` defines the vertex set, in another order. The older proof is about the same set. -/

namespace CompactChippedM18

theorem vertices_eq : vertices = ChippedM18.chippedM18 := by
  ext v
  norm_num [vertices, ChippedM18.chippedM18]
  constructor <;> intro h <;> casesm* _ ∨ _ <;> simp [*]

/-- **The Chipped M18 does not have Rupert's property**, for the vertex set of the older proof. -/
theorem isNopert_chippedM18_compact : IsNopert ChippedM18.chippedM18 := vertices_eq ▸ isNopert_chippedM18

end CompactChippedM18

end

/-- info: 'CompactChippedM18.isNopert_chippedM18_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompactChippedM18.isNopert_chippedM18_compact
