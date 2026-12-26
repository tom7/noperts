module

public import MathlibSubset
public import MinimalityExtra.FamilyDomain
public import MinimalityExtra.FamilyNeighborhood
public import SeptopertFamilyWithin.Sound
public import SeptopertFamilyWithin.Box0
public import SeptopertFamilyWithin.Box1
public import SeptopertFamilyWithin.Box2
public import SeptopertFamilyWithin.Box3
public import SeptopertFamilyWithin.Box4
public import SeptopertFamilyWithin.Box5
public import SeptopertFamilyWithin.Box6
public import SeptopertFamilyWithin.Box7
public import SeptopertFamilyWithin.Box8
public import SeptopertFamilyWithin.Box9

/-!
# Near a symmetric Nopert with the faces of the Septopert, only symmetric solids can be Noperts

## The result
The solids with seven vertices that have the symmetry of a triangular pyramid and the faces of the Septopert form a family with three parameters. Up to
similarity, all Noperts of this family have their parameters in 49 small cubes. This directory proves: if a solid is close to a solid of these cubes, then
it still has this symmetry, or it is Rupert. "Close" means that no vertex is farther away than 120; the coordinates of the solids are about `10 ^ 8`
(`septopertFamilyIsUniqueWithin120`). The other three theorems below follow from it. The kernel tests the certificates, so there is no hypothesis and no
compiled program.

## The idea
Let `P` be close to a solid `K` of the family. `K` has three mirror planes. Take one of them, and turn `P` a little such that three of its vertices lie in
this plane. Then the mirror image `P'` of `P` is close to `P`, and the difference `P' - P` has only six free numbers: the *displacement* `y`. If `y = 0`,
then `P` has the mirror symmetry; if this is true for two of the mirror planes, `P` has the symmetry of a triangular pyramid. If `y` is not 0, we show that
`P` is Rupert (`MinimalityExtra.FamilyNeighborhood`).

A mirror image has the same shadows as the solid itself, up to congruence. So it is enough to find a direction `w` and to move `P'` a little, as a rigid body,
such that its shadow in the direction `w` lies inside the shadow of `P`. To first order this is a linear problem: at each corner of the shadow, the displacement
plus the rigid motion must point to the inside of both sides at the corner. The terms of higher order are much smaller, but they need explicit bounds, because
a vertex can be displaced by up to 800 (`MinimalityExtra.PassageBound`).

So we need, for each direction of `y`, a view `w` and a rigid motion. For one view, the directions for which there is a motion form a cone. If a rigid motion is
given for each ray of the cone, by linearity it is given for the whole cone. The certificate has the motion as a linear map, from `y` to the angular velocity
and the velocity. This has two advantages over a list of motions for the rays: one map serves many cones, and it can also depend on the parameters of the solid,
as an affine function. Then the velocities at the corners are polynomials in the parameters, linear in `y`, and one test on the rays of the cone is enough for
all solids of a box.

By symmetry, the half space `0 ≤ y₀` is enough. Its 32 orthants are cut by hyperplanes into cones, until one of the rules serves each cone.

## The words

* *view*: a direction `w`. The *picture* is the projection along `w`.
* *outline*: for each vertex, how it is caught in the picture: it is a corner of the shadow, or it lies inside a triangle of other vertices.
* *map*: the linear map from displacements to rigid motions; its coefficients are affine functions of the parameters.
* *rule*: a view, an outline and a map.
* *box*: a set of solids: those whose three parameters lie in given intervals.
* *wall* of a cone: a linear form that is nonnegative on it. *Ray*: an extreme ray of a cone.
* *leaf*: a cone for which one rule is enough. A *tree* leads to the leaves. It cuts cones along hyperplanes, and cuts boxes in half.

## The files

1. `Check`: the program that tests a certificate. It has no proofs. Large numbers contain many small ones, so that the kernel has few steps.
2. `Digits`: numbers whose digits are numbers.
3. Cones: `Rays` (what the numbers of a ray mean), `CutSteps` (the steps of a cut) and `Cut` (the rays of the two parts of a cone).
4. Rules: `Polynomials` and `Values` (what the numbers mean), `Sides` (the velocities at the sides of the shadow), `Leaf` (the test of the rays), `Rule`
   (the test of the map and of the outline) and `Opens` (a rule that passes opens the solids of the box).
5. `Sound`: trees and boxes. If all parts of a box pass the test, all displacements open all solids of the box.
6. `Box0` to `Box9`: the certificates. They have only numbers and short theorems by `decide +kernel`. The program `search/septopert-family` writes them.
7. This file: the ten boxes contain the 49 cubes.

Each file from `Digits` to `Sound` proves theorems with names in `_spec` for the programs in `Check`.
-/

@[expose] public section

namespace NearSept.Within
open NearSept.Cube

/-- The ten boxes. -/
def boxes : List Box := [⟨⟨0, 0, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, -32, 32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨-64, 0, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, -32, 80⟩, ⟨32, 32, 16⟩⟩,
  ⟨⟨-32, 64, -32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨32, 16, 32⟩, ⟨32, 16, 32⟩⟩, ⟨⟨-32, 0, 32⟩, ⟨32, 32, 32⟩⟩, ⟨⟨0, 48, 0⟩, ⟨32, 16, 32⟩⟩, ⟨⟨-16, 0, -80⟩, ⟨16, 32, 16⟩⟩,
  ⟨⟨80, -48, 80⟩, ⟨16, 16, 16⟩⟩]

theorem boxes_ok : ∀ b ∈ boxes, Tested b 65 := by
  simp only [boxes, List.forall_mem_cons]
  exact ⟨box0_ok, box1_ok, box2_ok, box3_ok, box4_ok, box5_ok, box6_ok, box7_ok, box8_ok, box9_ok, fun _ h => absurd h List.not_mem_nil⟩

/-- Each of the 49 cubes lies in one of the boxes. -/
theorem exists_box : ∀ c ∈ cubeCenters, ∃ b ∈ boxes, ∀ i, |c.coord i - b.center.coord i| + 16 ≤ b.radius.coord i := by decide +kernel

/-- **All solids of the 49 cubes.** -/
theorem halfOpensWithin {c : Cube.Int3} (hc : c ∈ cubeCenters) {t : Fin 3 → ℝ} (ht : ∀ i, |t i| ≤ 1) : HalfOpensWithin 800 ((familyCube c).solid t) := by
  obtain ⟨b, hb, h⟩ := exists_box c hc
  have hp : ∀ i, |(c.coord i + 16 * t i) - c.coord i| ≤ 16 := fun i => by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num)]; linarith [ht i]
  refine ⟨⟨1, 0, 0, 0, 0, 0⟩, fun x h0 hu hn => ?_⟩
  rw [solid_familyCube]
  refine opensWithin_of_tested (boxes_ok b hb) hc (fun i => by linarith [h i]) (fun i => ?_) hp h0 (by simpa [Int6.form_apply] using hu) ?_
  · have h1 : (|(c.coord i : ℝ) - b.center.coord i| + 16 : ℝ) ≤ b.radius.coord i := by exact_mod_cast h i
    have h2 := abs_add_le (c.coord i + 16 * t i - c.coord i) ((c.coord i : ℝ) - b.center.coord i)
    rw [sub_add_sub_cancel] at h2
    linarith [hp i]
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [dispLen_sq, Fin.sum_univ_six]
    norm_num at hn ⊢; exact hn

end NearSept.Within

namespace MinimalityExtra
open NearSept

/-- **The size of the neighborhoods of the family.** -/
theorem septopertFamilyIsUniqueWithin120 : SeptopertFamilyIsUniqueWithin120 :=
  septopertFamilyIsUniqueWithin120_of_halfOpensWithin fun _ hc _ ht => Within.halfOpensWithin hc ht

theorem septopertFamilyIsLocallyUnique : SeptopertFamilyIsLocallyUnique := septopertFamilyIsLocallyUnique_of_within septopertFamilyIsUniqueWithin120

/-- **The size of the neighborhoods of all symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreUniqueWithin : SymmetricNopertsAreUniqueWithin := symmetricNopertsAreUniqueWithin_of_family septopertFamilyIsUniqueWithin120

/-- **All symmetric Noperts with the faces of the Septopert.** -/
theorem symmetricNopertsAreLocallyUnique : SymmetricNopertsAreLocallyUnique := symmetricNopertsAreLocallyUnique_of_within symmetricNopertsAreUniqueWithin

end MinimalityExtra
