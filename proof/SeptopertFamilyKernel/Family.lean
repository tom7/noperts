module

public import MathlibSubset
public import SeptopertFamilyKernel.Sound
public import MinimalityExtra.FamilyCubes
public import MinimalityExtra.FamilyDomain

/-!
# From the 49 cubes to all symmetric Noperts with the faces of the Septopert
-/

@[expose] public section

namespace MinimalityExtra
open NearSept NearSept.Cube

/-- **All symmetric Noperts with the faces of the Septopert**, if all orthants of the 49 cubes have trees. -/
theorem symmetricNopertsAreLocallyUnique_of_parts
    (h : ∀ c ∈ centres, ∀ i < 32, ∃ T : Kernel.KTree, T.full = true ∧ Kernel.Part (member c) (1 + 2 * i) T) : SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_family (septopertFamilyIsLocallyUnique_of_served fun c hc _ ht => Kernel.oddServed_of_parts (h c hc) ht)

end MinimalityExtra
