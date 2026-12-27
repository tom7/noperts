-- Generated; do not edit by hand.
module

public import Minimality.Type24SAT.Obt.Lrat
public import Minimality.Type24SAT.Obt.Data
public import Minimality.SAT.Mask
public import Minimality.SATRow

@[expose] public section

/-! # Type 24 on `OB1`: the clauses of the core are unsatisfiable, by a kernel-checked LRAT proof -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Minimality.SAT.Checker
namespace Minimality.H24.Obt.Lrat
/-- The clauses of the core: the literal codes of its rows. -/
noncomputable def CoreCnf : List Cl := Minimality.H24.Obt.rowsCore.flatMap fun ch => ch.map fun n => (Minimality.SATRow.decRow n).2.2
noncomputable def CoreC0 : List Step :=
  CoreS0 ++ CoreS1 ++ CoreS2
private theorem Coreok0 : chkM 15 CoreCnf ([]) CoreC0 = true := by decide +kernel
private theorem Corefinal : OKsM 15 CoreCnf [] [CoreC0] :=
  ⟨Coreok0, trivial⟩
private theorem Coreempty : [CoreC0].flatten.any (fun s => s.2.1.isEmpty) = true := by decide +kernel
theorem Coreunsat : ∀ ρ : Nat → Bool, ¬ ∀ c ∈ CoreCnf, SatCl ρ c := chunksM_sound 15 CoreCnf _ Corefinal Coreempty
end Minimality.H24.Obt.Lrat
