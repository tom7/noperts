module

public import CompactNopert231.Between
public import CompactNopert231.Cert
public import CompactNopert231.Planar

@[expose] public section

/-!
# Nopert #231

If the seeds are within `10⁻¹³` of the table, the solid is between the lists in `Solid.lean`, and the root boxes are covered (`Cert.lean`). So it is a nopert. The seeds of #231 are that close.
-/

namespace CompactNopert231

open Nopert231

/-- **Every solid near #231 with the same symmetry is a nopert**: it is enough that each coordinate of the four seeds is within `10⁻¹³` of the table. -/
theorem isNopert {s : Fin 4 → ℝ³} (hs : ∀ j i, |s j i - seedVertex j i| ≤ 1 / 10 ^ 13) : IsNopert (verts s) :=
  isNopert_of_covered hs (covered (between hs))

/-- **#231 is a nopert.** -/
theorem isNopert_nopert231 : IsNopert nopert231 :=
  isNopert fun j i => (seed_close j i).trans (by norm_num)

end CompactNopert231

end

/-- info: 'CompactNopert231.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert

/-- info: 'CompactNopert231.isNopert_nopert231' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactNopert231.isNopert_nopert231
