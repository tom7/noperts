module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.ClassicMirrorTree
public import MinimalityExtra.ClassicMirrorImage

/-!
# Near Septopert Classic only its symmetric family can be Noperts

`Classic.oddServed`: every displacement of the vertices that is odd under a mirror of Septopert Classic, except
the infinitesimal rigid motions, opens a passage near the pose reflected by this mirror.  With
`SeptopertUnique.lean` this gives `septopertClassicIsLocallyUnique`.  Since the statement is about all solids
in a ball, it holds, with half the radius, for the balls around all solids near the centre.
-/

@[expose] public section

theorem NearSept.Classic.oddServed : NearSept.OddServed (SymReq.pts SymReq.classic) :=
  oddServed_of_check ⟨-940638, 327651, 703968, 47788, -514207, rfl⟩ check_tree check_mirror

namespace MinimalityExtra

theorem septopertClassicIsLocallyUnique : SeptopertClassicIsLocallyUnique := by
  have hO := NearSept.Classic.oddServed
  have e : SymReq.pts SymReq.classic = ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, SymReq.classic]
  rw [e] at hO
  exact locallyUnique_of_oddServed ⟨-940638, 327651, 703968, 47788, -514207, rfl⟩
    (by norm_num [NearSept.Spread]) hO

end MinimalityExtra
