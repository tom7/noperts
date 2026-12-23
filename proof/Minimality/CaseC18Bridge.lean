module

public import Minimality.CaseC09Cross
public import Minimality.CaseC18Frame

@[expose] public section

/-!
# Type 18, acute case (c): the frame-coordinate bridge (`FEWER-FACES-PROOFS.md` §27, continued (2))

`Frame18.toFrame7` is the frame of type 18.  The bridges for an arbitrary frame `CaseC18.Frame7`
(`rupert_crossing`, `rupert_rim`, `rupert_rim4`, `rupert_rim5`, `rupert_rim5p`) are in
`CaseC09Tests` and `CaseC09Cross`.
-/

namespace Minimality.CaseC18

open Finset Filter Minimality.CaseC09
open scoped RealInnerProductSpace Topology

namespace Frame18
variable {x : Fin 7 → ℝ³} (F : Frame18 x)

/-- The frame-coordinates of the seven points of type 18:
`v = 0`, `m1+ = (t+, 0, h+)`, `m2+ = (0, s+, k+)`, `m2- = (0, s-, -k-)`, `xa = (1, 0, 0)`,
`xb = (0, 1, 0)`, `m1- = (t-, 0, -h-)` (labels `0, 1, 2, 3, 4, 5, 6`). -/
noncomputable def pt (S : Shape18) : Fin 7 → C3 := ![⟨S.tp, 0, S.hp⟩, ⟨0, S.sp, S.kp⟩,
  ⟨0, S.sm, -S.km⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 0⟩, ⟨S.tm, 0, -S.hm⟩]

/-- The `Frame7` of a type-18 frame. -/
noncomputable def toFrame7 : Frame7 x where
  base := x 5
  u1 := x 3 - x 5
  u2 := x 4 - x 5
  e := F.e
  indep := F.indep
  inner_u1_e := F.inner_u1_e
  inner_u2_e := F.inner_u2_e
  ptC := pt F.S
  x_eq := by
    intro j
    fin_cases j
    · show x 0 = x 5 + F.S.tp • (x 3 - x 5) + 0 • (x 4 - x 5) + F.S.hp • F.e
      rw [F.x0_eq]; simp
    · show x 1 = x 5 + 0 • (x 3 - x 5) + F.S.sp • (x 4 - x 5) + F.S.kp • F.e
      rw [F.x1_eq]; simp
    · show x 2 = x 5 + 0 • (x 3 - x 5) + F.S.sm • (x 4 - x 5) + (-F.S.km) • F.e
      rw [F.x2_eq]; simp [sub_eq_add_neg]
    · show x 3 = x 5 + (1:ℝ) • (x 3 - x 5) + 0 • (x 4 - x 5) + 0 • F.e
      simp
    · show x 4 = x 5 + 0 • (x 3 - x 5) + (1:ℝ) • (x 4 - x 5) + 0 • F.e
      simp
    · show x 5 = x 5 + 0 • (x 3 - x 5) + 0 • (x 4 - x 5) + 0 • F.e
      simp
    · show x 6 = x 5 + F.S.tm • (x 3 - x 5) + 0 • (x 4 - x 5) + (-F.S.hm) • F.e
      rw [F.x6_eq]; simp [sub_eq_add_neg]

end Frame18

end Minimality.CaseC18

end
