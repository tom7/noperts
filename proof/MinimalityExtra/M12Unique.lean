module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SeptopertUnique
public import MinimalityExtra.M12MirrorTree
public import MinimalityExtra.M12MirrorImage

/-!
# Near the SeptopertM12 only its symmetric family can be Noperts

`M12.oddServed`: every displacement of the vertices that is odd under a mirror of the SeptopertM12, except
the infinitesimal rigid motions, opens a passage near the pose reflected by this mirror.  With
`SeptopertUnique.lean` this gives `septopertM12IsLocallyUnique`.
-/

@[expose] public section

theorem NearSept.M12.oddServed : NearSept.OddServed (SymReq.pts NearSept.M12.points) :=
  oddServed_of_check ⟨-11, 7, 12, 3, -5, rfl⟩ check_tree check_mirror

namespace MinimalityExtra

theorem septopertM12IsLocallyUnique : SeptopertM12IsLocallyUnique := by
  have hO := NearSept.M12.oddServed
  have e : SymReq.pts NearSept.M12.points = ![!₂[-11, 7, 7], !₂[7, -11, 7],
      !₂[7, 7, -11], !₂[12, 3, 3], !₂[3, 12, 3],
      !₂[3, 3, 12], !₂[-5, -5, -5]] := by
    funext j; fin_cases j <;> simp [SymReq.pts, SymReq.toR, NearSept.M12.points, NearSept.famZ]
  rw [e] at hO
  exact locallyUnique_of_oddServed ⟨-11, 7, 12, 3, -5, rfl⟩
    (by norm_num [NearSept.Spread]) hO

end MinimalityExtra
