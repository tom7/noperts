module

public import Minimality.Type29.Pair

@[expose] public section

/-!
# Type 29: pair instance `pair5` (PAIR29)

Views `cross N035 N346` and `x 1 - x 4` (lines F035xF346, F124xF1456), K1a. Seven points: both
kernel checks are split by the lowest point of the order (`perms7_split`, `Type29/Pair.lean`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVCC Minimality.PSVC

namespace Minimality.PL29

/-! ### Pair instance `pair5`: F035xF346 + F124xF1456 (rep K1aN_324, census cover 27) -/

def pair5_P : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def pair5_s0 : Fin 7 → SignType := ![1, -1, 0, -1, 1, -1, 0]  -- circuit +-0-+-0
def pair5_s1 : Fin 7 → SignType := ![0, 1, -1, 1, 1, 0, -1]  -- circuit 0+-++0-

theorem pair5_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : 0 < PlaneSide x 1 3 4 0 5) :
    ∃ mu : Fin 7 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (pair5_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = pair5_s0 i := by
  have hP : Function.Injective (fun i => x (pair5_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep pair5_P hP ({0, 1, 3, 4, 5} : Finset (Fin 7)) (by decide)
  have r0 := facet_pair F pair5_P mu hsum hdep 1 (i := 3) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · right; exact hz _ (by decide)
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r1 := facet_pair F pair5_P mu hsum hdep 3 (i := 1) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · right; exact hz _ (by decide)
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r2 := facet_pair F pair5_P mu hsum hdep 5 (i := 0) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · right; exact hz _ (by decide)
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r3 := (sign_rel_same (plane_rel0 (fun i => x (pair5_P i)) mu hsum hdep (x 3 - x 1) (x 4 - x 1) (x 1) (i := 0) (j := 5) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 1 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · right; exact hz _ (by decide)
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 3 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 4 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )) hS0)
  have key : ∀ v0 v1 v3 v4 v5 : SignType, v3 = -v4 → v1 = -v4 → v0 = -v3 → v0 = -v5 →
     v0 = pair5_s0 0 * pair5_s0 5 * v5 ∧ v1 = pair5_s0 1 * pair5_s0 5 * v5 ∧ v3 = pair5_s0 3 * pair5_s0 5 * v5 ∧ v4 = pair5_s0 4 * pair5_s0 5 * v5 ∧ v5 = pair5_s0 5 * pair5_s0 5 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) (SignType.sign (mu 5)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne pair5_s0 5 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair5_s0 2 * pair5_s0 5 * b) _
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair5_s0 6 * pair5_s0 5 * b) _

theorem pair5_dep1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS1 : PlaneSide x 2 3 6 1 4 < 0) :
    ∃ mu : Fin 7 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (pair5_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = pair5_s1 i := by
  have hP : Function.Injective (fun i => x (pair5_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep pair5_P hP ({1, 2, 3, 4, 6} : Finset (Fin 7)) (by decide)
  have r0 := facet_pair F pair5_P mu hsum hdep 4 (i := 3) (j := 6) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact hz _ (by decide)
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · right; exact hz _ (by decide)
    · exact absurd rfl h2
    )
  have r1 := facet_pair F pair5_P mu hsum hdep 5 (i := 2) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact hz _ (by decide)
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r2 := facet_pair F pair5_P mu hsum hdep 6 (i := 1) (j := 6) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact hz _ (by decide)
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · left; decide
    · right; exact hz _ (by decide)
    · exact absurd rfl h2
    )
  have r3 := facet_pair F pair5_P mu hsum hdep 7 (i := 1) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact hz _ (by decide)
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · right; exact hz _ (by decide)
    · left; decide
    )
  have r4 := (sign_rel_opp (plane_rel0 (fun i => x (pair5_P i)) mu hsum hdep (x 3 - x 2) (x 6 - x 2) (x 2) (i := 1) (j := 4) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact hz _ (by decide)
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 2) (x 6 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    · left; show det3 (x 3 - x 2) (x 6 - x 2) (x 6 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    )) hS1)
  have key : ∀ v1 v2 v3 v4 v6 : SignType, v3 = -v6 → v2 = -v3 → v1 = -v6 → v1 = -v2 → v1 = v4 →
     v1 = pair5_s1 1 * pair5_s1 6 * v6 ∧ v2 = pair5_s1 2 * pair5_s1 6 * v6 ∧ v3 = pair5_s1 3 * pair5_s1 6 * v6 ∧ v4 = pair5_s1 4 * pair5_s1 6 * v6 ∧ v6 = pair5_s1 6 * pair5_s1 6 * v6 := by decide
  have hk := key (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) (SignType.sign (mu 6)) r0 r1 r2 r3 r4
  refine dep_normalize _ mu hsum hdep hne pair5_s1 6 (by decide) (fun i => ?_)
  fin_cases i
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair5_s1 0 * pair5_s1 6 * b) _
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair5_s1 5 * pair5_s1 6 * b) _
  · exact hk.2.2.2.2

def pair5_D : List (Fin 7 → SignType) := [pair5_s0, pair5_s1]
-- view w1 (line F035xF346), facings +-+0+-+0-
def pair5_swA : Fin 9 → SignType := ![1, -1, 1, 0, 1, -1, 1, 0, -1]
def pair5_RA : List (SVC.Rim 9 7) :=
  [{ k := 4, c := ![0, 1, 4, 3], U := {0, 2, 4, 6}, Dn := {1, 3, 5, 7},
     sd := ![0, 0, 0, -1, 0, 0, 0, -1, 0] }]
def pair5_EA : List (List (Fin 7 × Fin 7)) :=
  [triDec pair5_swA 5 0 3 8 1,
   triDec pair5_swA 6 3 4 5 8]
-- view x 1 - x 4 (line F124xF1456), facings ++++00--+
def pair5_swB : Fin 9 → SignType := ![1, 1, 1, 1, 0, 0, -1, -1, 1]
def pair5_RB : List (SVC.Rim 9 7) :=
  [{ k := 4, c := ![2, 3, 6, 4], U := {2, 4, 5, 8}, Dn := {6, 7},
     sd := ![0, 0, 0, 0, 1, 1, 0, 0, 0] }]
def pair5_EB : List (List (Fin 7 × Fin 7)) :=
  [[(1, 4)],
   triDec pair5_swB 5 6 1 1 8]
def pair5_B2 : List (List (Fin 7)) :=
  [[0, 3, 4, 2, 1, 5, 6],
   [0, 3, 4, 2, 1, 6, 5],
   [0, 3, 4, 2, 6, 1, 5],
   [0, 3, 4, 2, 6, 5, 1],
   [0, 3, 4, 6, 1, 2, 5],
   [0, 3, 4, 6, 1, 5, 2],
   [0, 3, 4, 6, 2, 1, 5],
   [0, 3, 4, 6, 2, 5, 1],
   [0, 3, 4, 6, 5, 1, 2],
   [0, 3, 4, 6, 5, 2, 1],
   [3, 0, 4, 2, 1, 5, 6],
   [3, 0, 4, 2, 1, 6, 5],
   [3, 0, 4, 2, 6, 1, 5],
   [3, 0, 4, 2, 6, 5, 1],
   [3, 0, 4, 6, 1, 2, 5],
   [3, 0, 4, 6, 1, 5, 2],
   [3, 0, 4, 6, 2, 1, 5],
   [3, 0, 4, 6, 2, 5, 1],
   [3, 0, 4, 6, 5, 1, 2],
   [3, 0, 4, 6, 5, 2, 1],
   [3, 4, 0, 2, 1, 5, 6],
   [3, 4, 0, 2, 1, 6, 5],
   [3, 4, 0, 2, 6, 1, 5],
   [3, 4, 0, 2, 6, 5, 1],
   [3, 4, 0, 6, 1, 2, 5],
   [3, 4, 0, 6, 1, 5, 2],
   [3, 4, 0, 6, 2, 1, 5],
   [3, 4, 0, 6, 2, 5, 1],
   [3, 4, 0, 6, 5, 1, 2],
   [3, 4, 0, 6, 5, 2, 1],
   [3, 4, 2, 0, 1, 5, 6],
   [3, 4, 2, 0, 1, 6, 5],
   [3, 4, 2, 0, 6, 1, 5],
   [3, 4, 2, 0, 6, 5, 1],
   [3, 4, 2, 1, 0, 5, 6],
   [3, 4, 2, 1, 0, 6, 5],
   [3, 4, 2, 1, 5, 0, 6],
   [3, 4, 2, 1, 5, 6, 0],
   [3, 4, 2, 1, 6, 0, 5],
   [3, 4, 2, 1, 6, 5, 0],
   [3, 4, 2, 6, 0, 1, 5],
   [3, 4, 2, 6, 0, 5, 1],
   [3, 4, 2, 6, 1, 0, 5],
   [3, 4, 2, 6, 1, 5, 0],
   [3, 4, 2, 6, 5, 0, 1],
   [3, 4, 2, 6, 5, 1, 0],
   [3, 4, 6, 0, 1, 2, 5],
   [3, 4, 6, 0, 1, 5, 2],
   [3, 4, 6, 0, 2, 1, 5],
   [3, 4, 6, 0, 2, 5, 1],
   [3, 4, 6, 0, 5, 1, 2],
   [3, 4, 6, 0, 5, 2, 1],
   [3, 4, 6, 1, 0, 2, 5],
   [3, 4, 6, 1, 0, 5, 2],
   [3, 4, 6, 1, 2, 0, 5],
   [3, 4, 6, 1, 2, 5, 0],
   [3, 4, 6, 1, 5, 0, 2],
   [3, 4, 6, 1, 5, 2, 0],
   [3, 4, 6, 2, 0, 1, 5],
   [3, 4, 6, 2, 0, 5, 1],
   [3, 4, 6, 2, 1, 0, 5],
   [3, 4, 6, 2, 1, 5, 0],
   [3, 4, 6, 2, 5, 0, 1],
   [3, 4, 6, 2, 5, 1, 0],
   [3, 4, 6, 5, 0, 1, 2],
   [3, 4, 6, 5, 0, 2, 1],
   [3, 4, 6, 5, 1, 0, 2],
   [3, 4, 6, 5, 1, 2, 0],
   [3, 4, 6, 5, 2, 0, 1],
   [3, 4, 6, 5, 2, 1, 0],
   [4, 3, 0, 2, 1, 5, 6],
   [4, 3, 0, 2, 1, 6, 5],
   [4, 3, 0, 2, 6, 1, 5],
   [4, 3, 0, 2, 6, 5, 1],
   [4, 3, 0, 6, 1, 2, 5],
   [4, 3, 0, 6, 1, 5, 2],
   [4, 3, 0, 6, 2, 1, 5],
   [4, 3, 0, 6, 2, 5, 1],
   [4, 3, 0, 6, 5, 1, 2],
   [4, 3, 0, 6, 5, 2, 1],
   [4, 3, 2, 0, 1, 5, 6],
   [4, 3, 2, 0, 1, 6, 5],
   [4, 3, 2, 0, 6, 1, 5],
   [4, 3, 2, 0, 6, 5, 1],
   [4, 3, 2, 1, 0, 5, 6],
   [4, 3, 2, 1, 0, 6, 5],
   [4, 3, 2, 1, 5, 0, 6],
   [4, 3, 2, 1, 5, 6, 0],
   [4, 3, 2, 1, 6, 0, 5],
   [4, 3, 2, 1, 6, 5, 0],
   [4, 3, 2, 6, 0, 1, 5],
   [4, 3, 2, 6, 0, 5, 1],
   [4, 3, 2, 6, 1, 0, 5],
   [4, 3, 2, 6, 1, 5, 0],
   [4, 3, 2, 6, 5, 0, 1],
   [4, 3, 2, 6, 5, 1, 0],
   [4, 3, 6, 0, 1, 2, 5],
   [4, 3, 6, 0, 1, 5, 2],
   [4, 3, 6, 0, 2, 1, 5],
   [4, 3, 6, 0, 2, 5, 1],
   [4, 3, 6, 0, 5, 1, 2],
   [4, 3, 6, 0, 5, 2, 1],
   [4, 3, 6, 1, 0, 2, 5],
   [4, 3, 6, 1, 0, 5, 2],
   [4, 3, 6, 1, 2, 0, 5],
   [4, 3, 6, 1, 2, 5, 0],
   [4, 3, 6, 1, 5, 0, 2],
   [4, 3, 6, 1, 5, 2, 0],
   [4, 3, 6, 2, 0, 1, 5],
   [4, 3, 6, 2, 0, 5, 1],
   [4, 3, 6, 2, 1, 0, 5],
   [4, 3, 6, 2, 1, 5, 0],
   [4, 3, 6, 2, 5, 0, 1],
   [4, 3, 6, 2, 5, 1, 0],
   [4, 3, 6, 5, 0, 1, 2],
   [4, 3, 6, 5, 0, 2, 1],
   [4, 3, 6, 5, 1, 0, 2],
   [4, 3, 6, 5, 1, 2, 0],
   [4, 3, 6, 5, 2, 0, 1],
   [4, 3, 6, 5, 2, 1, 0]]

/-! ### Normal form `NF29` -/

end Minimality.PL29
