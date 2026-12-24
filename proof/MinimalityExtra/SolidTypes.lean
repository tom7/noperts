module

public import MinimalityExtra.SolidTypes.Type17
public import MinimalityExtra.SolidTypes.Type52
public import MinimalityExtra.SolidTypes.Type13
public import MinimalityExtra.SolidTypes.Type54
public import MinimalityExtra.SolidTypes.Type715

/-!
# Five combinatorial types of solids

Every solid of one of these types, in general or very general position, is locally Rupert. Each type has its certificate in its own module.
-/

@[expose] public section

theorem MinimalityExtra.fiveTypesAreLocallyRupert : MinimalityExtra.FiveTypesAreLocallyRupert :=
  ⟨Minimality.SignCert.T17.locallyRupert,
    Minimality.SignCert.T52.locallyRupert,
    Minimality.SignCert.T13.locallyRupert,
    Minimality.SignCert.T54.locallyRupert,
    Minimality.SignCert.T715.locallyRupert⟩
