module

public import MinimalityExtra.SolidTypes.Type12
public import MinimalityExtra.SolidTypes.Type63

/-!
# Two combinatorial types of solids, with level lines

Every solid of one of these types, in general position and without vertices at the same height, is locally Rupert. Each type has its
certificate in its own module.
-/

@[expose] public section

theorem MinimalityExtra.twoUnlevelTypesAreLocallyRupert : MinimalityExtra.TwoUnlevelTypesAreLocallyRupert :=
  ⟨Minimality.SignCert.T12.locallyRupert, Minimality.SignCert.T63.locallyRupert⟩
