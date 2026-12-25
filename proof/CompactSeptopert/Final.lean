module

public import CompactSeptopert.Cert
public import CompactSeptopert.LocalNbhd

@[expose] public section

/-!
# The Septopert is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`).
-/

namespace CompactSeptopert

/-- **The Septopert does not have Rupert's property.** -/
theorem isNopert_septopert_compact : IsNopert Septopert.intVerts := isNopert_of_local Local.localOK

end CompactSeptopert

end
