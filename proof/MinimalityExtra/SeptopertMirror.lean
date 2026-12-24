module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SeptopertMirrorData
public import MinimalityExtra.SeptopertUnique

/-!
# Near the Septopert only its symmetric family can be Noperts

`oddServed`: every displacement of the vertices that is odd under a mirror of the Septopert, except the
infinitesimal rigid motions, opens a passage near the pose reflected by this mirror.  The proof is the test
of the tree in `SeptopertMirrorData.lean` and of its mirror image, in integer arithmetic.  With
`SeptopertUnique.lean` this gives `septopertIsLocallyUnique`.
-/

@[expose] public section

namespace NearSept
open SymReq

theorem oddServed : OddServed (pts septopert) :=
  oddServed_of_check ⟨-7, 7, 3, -4, 7, rfl⟩ (u := H) (t := tree) (by decide +kernel) (by decide +kernel)

end NearSept

theorem MinimalityExtra.septopertIsLocallyUnique : MinimalityExtra.SeptopertIsLocallyUnique :=
  MinimalityExtra.septopertIsLocallyUnique_of_oddServed NearSept.oddServed
