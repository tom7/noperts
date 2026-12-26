module

public import MinimalityExtra.TriakisTetrahedronFits
import MinimalityExtra.TriakisNear
import MinimalityExtra.TriakisTetrahedronRigid

/-!
# A family of triakis tetrahedra that are Noperts

`family_of_farTables` puts together the rigid views of `TriakisTetrahedronRigid.lean`, the limit argument of `TriakisTetrahedronNear.lean`, the
fits of `TriakisTetrahedronFits.lean` and the certificates of `TriakisNear.lean`.
-/

@[expose] public section

namespace TriakisTetrahedron

open Noperts TriakisTetrahedron.Model

/-- **The triakis tetrahedra with `a` close to `11/20` are Noperts, and no two of them are similar.** `FarTablesValid` is checked by the program
`checkTriakisTetrahedronFar`, and `CapFitHolds` by `checkTriakisTetrahedronCapFit`. -/
theorem family_of_farTables (hF : FarTablesValid) (hC : CapFitHolds) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ a, |a - 11 / 20| < ε → IsNopert (Finset.univ.image (solid a))) ∧
      ∀ a b, |a - 11 / 20| < ε → |b - 11 / 20| < ε → (∃ σ : Equiv.Perm (Fin 8), Similar (solid a) (solid b ∘ σ)) → a = b :=
  family_of_facts hF hC MinimalityExtra.TriakisNear.near_fit fun x y z hz hy hx _ h hM => rigidAt_views (by norm_num) (by norm_num) x y z hz hy hx h hM

end TriakisTetrahedron
