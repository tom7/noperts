module

public import Minimality.Type29.Single
public import Minimality.PSVC

@[expose] public section

/-!
# Type 29: two-view (pair) closures of the hole (PAIR29)

Instances of `PSVC.pair_closure` on the shapes of the type-29 hole that no SINGLE29 cell (and
neither `E01Hyp` nor `E24Hyp`) covers. Found by the pair census over all 630 pairs of the 36
facet-pair lines with the actual circuit signs (`pair29.cc`, PAIR29). Each instance: a list `P`
of vertices, at each view the facings on the rim and decomposition facets (`sw`), the tope rims
`R`, the decompositions `E` (edge, edge-on triangle or quad facet via `tri_coords`, corner 6 via
`corner_coords`), the signed circuits `D` (each non-facet circuit through ONE `PlaneSide`
hypothesis), the bad orders `B2` at the second view, and the two kernel checks `check1`,
`check2`. Generic statement `lexAny_pairN` (facings, plane sides, distinct depths at both views
on `P` => `Gen.LexAny F`) and the normal form `lexAny29_pairN` (class facts in place of the
plane sides that `NF29` decides, view `lv29 N X Y` for a non-edge line).

* `pair1`: views `cross N124 N346` and `x 5 - x 6` (K1a, `N.a2 < 0`).
* `pair3`: views `cross N015 N356` and `x 4 - x 6` (K1b, `N.b0 < 0`), the sigma image of `pair1`.
* `pair4`: the single edge view `x 3 - x 6` (line F346xF356) with the quad rim 1-4-6-5 and the
  facet-forced quad circuit only (an SVC-type closure that SINGLE29 did not select).
* `pair6`: the single view `cross N015 N023`, closed with SELF (the decompositions in the
  edge-on triangles 015 and 023 are negative at their own order) and no circuit.
* `pair2`, `pair5`: in `Type29/Pair2.lean`, `Type29/Pair5.lean` (seven points; the kernel checks are
  split by the lowest point of the order, `perms7_split`).
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVCC Minimality.PSVC

namespace Minimality.PL29

/-! ### Splitting a kernel check over the orders -/

/-- Split a Boolean check over all orders of `l` by the first element. -/
theorem all_perms_split {α : Type*} [DecidableEq α] (l : List α) (hl : l ≠ []) (f : List α → Bool)
    (h : ∀ a ∈ l, ((l.erase a).permutations'.all fun L => f (a :: L)) = true) :
    l.permutations'.all f = true := by
  rw [List.all_eq_true]
  intro L hL
  rw [List.mem_permutations'] at hL
  cases L with
  | nil => exact absurd hL.symm.eq_nil hl
  | cons a L' =>
    have ha : a ∈ l := hL.subset (by simp)
    have h2 : List.Perm L' (l.erase a) := (hL.trans (List.perm_cons_erase ha)).cons_inv
    exact List.all_eq_true.mp (h a ha) L' (List.mem_permutations'.mpr h2)

/-- `all_perms_split` for the orders of `Fin 7`. -/
theorem perms7_split (f : List (Fin 7) → Bool)
    (h : ∀ a : Fin 7, (((List.finRange 7).erase a).permutations'.all fun L => f (a :: L)) = true) :
    (List.finRange 7).permutations'.all f = true :=
  all_perms_split _ (by decide) f (fun a _ => h a)

/-! ### Pair instance `pair1`: F124xF346 + F1456xF356 (rep K1aG_78, census cover 157) -/

def pair1_P : Fin 6 → Fin 7 := ![1, 2, 3, 4, 5, 6]
def pair1_s0 : Fin 6 → SignType := ![1, -1, 1, -1, -1, 0]  -- circuit 0+-+--0

theorem pair1_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : 0 < PlaneSide x 2 3 5 1 4) :
    ∃ mu : Fin 6 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (pair1_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = pair1_s0 i := by
  have hP : Function.Injective (fun i => x (pair1_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep pair1_P hP ({0, 1, 2, 3, 4} : Finset (Fin 6)) (by decide)
  have r0 := facet_pair F pair1_P mu hsum hdep 4 (i := 2) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )
  have r1 := facet_pair F pair1_P mu hsum hdep 5 (i := 1) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r2 := facet_pair F pair1_P mu hsum hdep 6 (i := 0) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )
  have r3 := (sign_rel_same (plane_rel0 (fun i => x (pair1_P i)) mu hsum hdep (x 3 - x 2) (x 5 - x 2) (x 2) (i := 0) (j := 3) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 3 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 5 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · right; exact hz _ (by decide)
    )) hS0)
  have key : ∀ v1 v2 v3 v4 v5 : SignType, v3 = -v5 → v2 = -v3 → v1 = -v5 → v1 = -v4 →
     v1 = pair1_s0 0 * pair1_s0 4 * v5 ∧ v2 = pair1_s0 1 * pair1_s0 4 * v5 ∧ v3 = pair1_s0 2 * pair1_s0 4 * v5 ∧ v4 = pair1_s0 3 * pair1_s0 4 * v5 ∧ v5 = pair1_s0 4 * pair1_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne pair1_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair1_s0 5 * pair1_s0 4 * b) _

def pair1_D : List (Fin 6 → SignType) := [pair1_s0]
-- view w1 (line F124xF346), facings -+--0+-0+
def pair1_swA : Fin 9 → SignType := ![-1, 1, 1, 1, 0, 1, -1, 0, 1]
def pair1_RA : List (SVC.Rim 9 6) :=
  []
def pair1_EA : List (List (Fin 6 × Fin 6)) :=
  [triDec pair1_swA 1 0 3 6 0,
   triDec pair1_swA 5 2 3 5 8]
-- view x 5 - x 6 (line F1456xF356), facings ++++-0--0
def pair1_swB : Fin 9 → SignType := ![1, 1, 1, 1, -1, 0, -1, -1, 0]
def pair1_RB : List (SVC.Rim 9 6) :=
  [{ k := 4, c := ![0, 1, 2, 4], U := {0, 1, 2, 3}, Dn := {4, 5, 6, 8},
     sd := ![0, 0, 0, 0, 0, -1, 0, 0, -1] },
   { k := 5, c := ![0, 1, 2, 5, 3], U := {0, 2, 5, 8}, Dn := {4, 6, 7},
     sd := ![0, 0, 0, 0, 0, 1, 0, 0, 1] }]
def pair1_EB : List (List (Fin 6 × Fin 6)) :=
  [[(4, 5)],
   triDec pair1_swB 3 0 5 7 4]
def pair1_B2 : List (List (Fin 6)) :=
  [[0, 3, 2, 1, 5, 4],
   [0, 3, 2, 5, 1, 4],
   [0, 3, 2, 5, 4, 1],
   [1, 5, 4, 2, 3, 0],
   [2, 3, 0, 1, 5, 4],
   [2, 3, 0, 5, 1, 4],
   [2, 3, 0, 5, 4, 1],
   [2, 3, 5, 0, 1, 4],
   [2, 3, 5, 0, 4, 1],
   [3, 0, 2, 1, 5, 4],
   [3, 0, 2, 5, 1, 4],
   [3, 0, 2, 5, 4, 1],
   [3, 2, 0, 1, 5, 4],
   [3, 2, 0, 5, 1, 4],
   [3, 2, 0, 5, 4, 1],
   [3, 2, 5, 0, 1, 4],
   [3, 2, 5, 0, 4, 1],
   [5, 1, 4, 2, 3, 0],
   [5, 4, 1, 2, 3, 0]]

/-! ### Pair instance `pair3`: F015xF356 + F1456xF346 (rep K1b_0, census cover 41) -/

def pair3_P : Fin 6 → Fin 7 := ![0, 1, 3, 4, 5, 6]
def pair3_s0 : Fin 6 → SignType := ![1, -1, -1, 1, 1, 0]  -- circuit +-0-++0

theorem pair3_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : PlaneSide x 1 3 4 0 5 < 0) :
    ∃ mu : Fin 6 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (pair3_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = pair3_s0 i := by
  have hP : Function.Injective (fun i => x (pair3_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep pair3_P hP ({0, 1, 2, 3, 4} : Finset (Fin 6)) (by decide)
  have r0 := facet_pair F pair3_P mu hsum hdep 1 (i := 2) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r1 := facet_pair F pair3_P mu hsum hdep 3 (i := 1) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r2 := facet_pair F pair3_P mu hsum hdep 5 (i := 0) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r3 := (sign_rel_opp (plane_rel0 (fun i => x (pair3_P i)) mu hsum hdep (x 3 - x 1) (x 4 - x 1) (x 1) (i := 0) (j := 4) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 1 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 3 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 4 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )) hS0)
  have key : ∀ v0 v1 v3 v4 v5 : SignType, v3 = -v4 → v1 = -v4 → v0 = -v3 → v0 = v5 →
     v0 = pair3_s0 0 * pair3_s0 4 * v5 ∧ v1 = pair3_s0 1 * pair3_s0 4 * v5 ∧ v3 = pair3_s0 2 * pair3_s0 4 * v5 ∧ v4 = pair3_s0 3 * pair3_s0 4 * v5 ∧ v5 = pair3_s0 4 * pair3_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne pair3_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = pair3_s0 5 * pair3_s0 4 * b) _

def pair3_D : List (Fin 6 → SignType) := [pair3_s0]
-- view w1 (line F015xF356), facings +0++----0
def pair3_swA : Fin 9 → SignType := ![1, 0, 1, 1, 1, -1, 1, -1, 0]
def pair3_RA : List (SVC.Rim 9 6) :=
  []
def pair3_EA : List (List (Fin 6 × Fin 6)) :=
  [triDec pair3_swA 0 1 4 3 0,
   triDec pair3_swA 5 2 4 5 7]
-- view x 4 - x 6 (line F1456xF346), facings +-+-+0+0-
def pair3_swB : Fin 9 → SignType := ![1, -1, 1, -1, 1, 0, 1, 0, -1]
def pair3_RB : List (SVC.Rim 9 6) :=
  [{ k := 4, c := ![0, 1, 3, 2], U := {0, 2, 4, 6}, Dn := {1, 3, 5, 7},
     sd := ![0, 0, 0, 0, 0, -1, 0, -1, 0] },
   { k := 5, c := ![0, 1, 4, 5, 2], U := {0, 2, 5, 7}, Dn := {1, 3, 8},
     sd := ![0, 0, 0, 0, 0, 1, 0, 1, 0] }]
def pair3_EB : List (List (Fin 6 × Fin 6)) :=
  [[(3, 5)],
   triDec pair3_swB 4 5 1 1 8]
def pair3_B2 : List (List (Fin 6)) :=
  [[0, 5, 3, 2, 4, 1],
   [1, 4, 2, 0, 5, 3],
   [1, 4, 2, 5, 0, 3],
   [1, 4, 2, 5, 3, 0],
   [2, 4, 1, 0, 5, 3],
   [2, 4, 1, 5, 0, 3],
   [2, 4, 1, 5, 3, 0],
   [2, 4, 5, 1, 0, 3],
   [2, 4, 5, 1, 3, 0],
   [4, 1, 2, 0, 5, 3],
   [4, 1, 2, 5, 0, 3],
   [4, 1, 2, 5, 3, 0],
   [4, 2, 1, 0, 5, 3],
   [4, 2, 1, 5, 0, 3],
   [4, 2, 1, 5, 3, 0],
   [4, 2, 5, 1, 0, 3],
   [4, 2, 5, 1, 3, 0],
   [5, 0, 3, 2, 4, 1],
   [5, 3, 0, 2, 4, 1]]

/-! ### Pair instance `pair4`: single view F346xF356 (rep K1aG_49, census cover 33) -/

def pair4_P : Fin 5 → Fin 7 := ![0, 1, 4, 5, 6]
def pair4_s0 : Fin 5 → SignType := ![0, 1, -1, -1, 1]  -- circuit 0+00--+ (facet-forced)

theorem pair4_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (pair4_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = pair4_s0 i := by
  have hP : Function.Injective (fun i => x (pair4_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep pair4_P hP ({0, 1, 2, 3, 4} : Finset (Fin 5)) (by decide)
  have z0 : mu 0 = 0 := facet_zero F pair4_P mu hsum hdep 5 (i := 0) (by decide) (by
    intro l h1
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · left; decide
    · left; decide
    )
  have r0 : SignType.sign (mu 0) = 0 := by rw [z0, sign_zero]
  have r1 := facet_pair F pair4_P mu hsum hdep 1 (i := 2) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    )
  have r2 := facet_pair F pair4_P mu hsum hdep 4 (i := 3) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact z0
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    )
  have r3 := facet_pair F pair4_P mu hsum hdep 7 (i := 1) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact z0
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    )
  have r4 := facet_pair F pair4_P mu hsum hdep 8 (i := 1) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · right; exact z0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    )
  have key : ∀ v0 v1 v4 v5 v6 : SignType, v0 = 0 → v4 = -v6 → v5 = -v6 → v1 = -v5 → v1 = -v4 →
     v0 = pair4_s0 0 * pair4_s0 4 * v6 ∧ v1 = pair4_s0 1 * pair4_s0 4 * v6 ∧ v4 = pair4_s0 2 * pair4_s0 4 * v6 ∧ v5 = pair4_s0 3 * pair4_s0 4 * v6 ∧ v6 = pair4_s0 4 * pair4_s0 4 * v6 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3 r4
  refine dep_normalize _ mu hsum hdep hne pair4_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2

def pair4_D : List (Fin 5 → SignType) := [pair4_s0]
-- view x 3 - x 6 (line F346xF356), facings +++++-+00
def pair4_swA : Fin 9 → SignType := ![1, 1, 1, 1, 1, -1, 1, 0, 0]
def pair4_RA : List (SVC.Rim 9 5) :=
  [{ k := 4, c := ![1, 2, 4, 3], U := {1, 4, 7, 8}, Dn := {5},
     sd := ![0, 0, 0, 0, 0, 0, 0, 1, 1] }]
def pair4_EA : List (List (Fin 5 × Fin 5)) :=
  []
def pair4_B2 : List (List (Fin 5)) :=
  []

/-! ### Pair instance `pair6`: single view F015xF023 (rep K1aN_572, census cover 22) -/

def pair6_P : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]

def pair6_D : List (Fin 5 → SignType) := []
-- view w1 (line F015xF023), facings +00------
def pair6_swA : Fin 9 → SignType := ![1, 0, 0, -1, -1, -1, -1, 1, 1]
def pair6_RA : List (SVC.Rim 9 5) :=
  [{ k := 4, c := ![0, 2, 1, 4], U := {0, 1}, Dn := {2, 3, 4, 5},
     sd := ![0, 1, -1, 0, 0, 0, 0, 0, 0] },
   { k := 4, c := ![0, 1, 2, 3], U := {0, 2}, Dn := {1, 3, 4, 6},
     sd := ![0, -1, 1, 0, 0, 0, 0, 0, 0] }]
def pair6_EA : List (List (Fin 5 × Fin 5)) :=
  [triDec pair6_swA 4 0 1 5 3,
   triDec pair6_swA 3 0 2 6 3]
def pair6_B2 : List (List (Fin 5)) :=
  []

/-! ### Normal form `NF29` -/

/-! ### Tie-tolerant (`_lex`) versions of `pair1`, `pair3`, `pair4`, `pair6` (`PSVC.pair_closure_lex`) -/

def allPairs (p : ℕ) : List (Fin p × Fin p) :=
  (List.finRange p).flatMap fun i => (List.finRange p).map fun j => (i, j)

theorem hT_allPairs {p : ℕ} {x : Fin 7 → ℝ³} {P : Fin p → Fin 7} {w : ℝ³}
    (i j : Fin p) (_hij : i ≠ j) (_heq : ⟪x (P i), w⟫ = ⟪x (P j), w⟫) :
    (i, j) ∈ allPairs p ∨ (j, i) ∈ allPairs p := by
  left
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨i, j, rfl⟩

theorem hR_two_lex {m n p : ℕ} {S : Fin m → Finset (Fin n)} {x : Fin n → ℝ³}
    (F : S0xFac m S x) (sw : Fin m → SignType) (R : List (SVC.Rim m p))
    (w : ℝ³) (hw : w ≠ 0)
    (t1 t2 : Fin m) (o v1 v2 : Fin n) (ho1 : o ∈ S t1)
    (ho2 : o ∈ S t2) (hv1a : v1 ∉ S t1) (hv1b : v1 ∈ S t2) (hv2a : v2 ∈ S t1)
    (hv2b : v2 ∉ S t2) (hz : ∀ t, sw t = 0 → t = t1 ∨ t = t2)
    (hsd : R.all (fun ρ => decide (ρ.sd t1 ≠ 0 ∧ ρ.sd t2 ≠ 0)) = true)
    (ht1 : sw t1 = 0) (hnw : ⟪F.N t1, w⟫ = 0) :
    ∀ ρ ∈ R, ∃ d1 d2 : ℝ³,
      (∀ t, sw t = 0 → SignType.sign ⟪F.N t, d1⟫ = ρ.sd t) ∧ Split.det3 w d1 d2 ≠ 0 := by
  intro ρ hρ
  obtain ⟨d1, hd1⟩ := hR_two F sw R t1 t2 o v1 v2 ho1 ho2 hv1a hv1b hv2a hv2b hz hsd ρ hρ
  have hsd1 : ρ.sd t1 ≠ 0 := by
    simp only [List.all_eq_true, decide_eq_true_eq] at hsd
    exact (hsd ρ hρ).1
  have hnd : ⟪F.N t1, d1⟫ ≠ 0 := by
    intro h0
    have hs := hd1 t1 ht1
    rw [h0, sign_zero] at hs
    exact hsd1 hs.symm
  obtain ⟨d2, hdet⟩ := SVC.exists_det3_ne_zero_of_orth hw hnw hnd
  exact ⟨d1, d2, hd1, hdet⟩

end Minimality.PL29
