module

public import CompactSeptopert.Cert
public import CompactSeptopert.LocalNbhd

@[expose] public section

/-!
# The Septopert is a nopert

The proof uses the kernel only (`decide +kernel`, no `native_decide`). Everything it needs is in this directory, in `Compact`, Mathlib, and
the files with the statements (`Nopert.lean`, `MainTheorem.lean`). `Bridge.lean` has the theorem for the vertex set of the older proof.
-/

namespace CompactSeptopert

open Compact

/-- **The Septopert does not have Rupert's property.** -/
theorem isNopert_septopert : IsNopert septopert.verts := isNopert_of_local Local.localOK

end CompactSeptopert

end

/--
info: 'CompactSeptopert.isNopert_septopert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompactSeptopert.isNopert_septopert
