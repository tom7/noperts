module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.M18MirrorTree
public import MinimalityExtra.M18MirrorImage

/-!
# Near the SeptopertM18 only its symmetric family can be Noperts

`M18.oddServed`: every displacement of the vertices that is odd under a mirror of the SeptopertM18, except
the infinitesimal rigid motions, opens a passage near the pose reflected by this mirror.  With
`SeptopertUnique.lean` this gives `septopertM18IsLocallyUnique`.
-/

@[expose] public section

theorem NearSept.M18.oddServed : NearSept.OddServed (SymReq.pts NearSept.M18.points) :=
  oddServed_of_check ⟨-18, 9, 17, 3, -9, rfl⟩ check_tree check_mirror

namespace MinimalityExtra

theorem septopertM18IsLocallyUnique : SeptopertM18IsLocallyUnique := by
  have hO := NearSept.M18.oddServed
  have e : SymReq.pts NearSept.M18.points = ![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, NearSept.M18.points, NearSept.famZ]
  rw [e] at hO
  exact locallyUnique_of_oddServed ⟨-18, 9, 17, 3, -9, rfl⟩
    (by norm_num [NearSept.Spread]) hO

end MinimalityExtra
