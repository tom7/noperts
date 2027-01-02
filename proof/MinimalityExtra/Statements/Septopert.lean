module

public import MinimalityExtra.Statements.Basics

/-!
# The Septopert and its family

Statements about the Septopert, Septopert Classic and the solids near them. Start with
`SeptopertFamilyIsLocallyUnique`, `SeptopertHasSixSymmetries` and `NopertNearTheSeptopertIsInTheFamily`. Then follow
the region of the symmetric Noperts, the sizes of neighborhoods, and passages of nearby solids.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace

open Finset

-- At the end of MinimalityExtra/NoUnimodalOpen.lean (namespace MinimalityExtra):
-- theorem existsOpenFamilyWithoutUnimodalView : ExistsOpenFamilyWithoutUnimodalView :=
--   NoUniO.open_family
/-- **Septopert Classic is a limit of Rupert shapes.** Take the seven points of Septopert Classic,
with the exact integer coordinates of `septopert-classic.md` (the scale is `2^20` times that of the
main development). Every neighborhood of them contains seven different points that are Rupert. So
Septopert Classic is not in the interior of the set of Noperts. The nearby shapes move the last
vertex in the first coordinate. See `SymmetricIsLimitOfRupert` for all symmetric solids and
`SeptopertClassicNeedsItsSymmetry` for all moves of one vertex. -/
def SeptopertClassicIsLimitOfRupert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ x : Fin 7 → ℝ³,
    (∀ i j, |x i j - (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i j| < ε) ∧
    x ≠ ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] ∧
    IsRupert (Finset.univ.image x)

/-- **A region of solids around Septopert Classic that are not locally Rupert.** The solid with the parameters `x`, `z`, `c` has the apex `0`, the vertices
`p₀ = (-1,c,c)`, `p₁ = (c,-1,c)`, `p₂ = (c,c,-1)` next to it, and the vertices `z pᵢ + x pⱼ + x pₖ` opposite to them. It has the symmetry of a triangular pyramid, and `g`
is the cosine of the angle of two edges at the apex. Four inequalities, linear in `x`, `z`, `g`, say that the parameters lie inside a small tetrahedron, and there are
two of them, which overlap. Two faces of the second one belong to special solids: For `g = 0` the angles at the apex are right angles, and for `x - z = 1 / 2` the triangle
of the three vertices opposite to `p₀, p₁, p₂` is half as large as the triangle `p₀ p₁ p₂`. The faces themselves are not included. No such solid has passages
arbitrarily close to the trivial position. Septopert Classic is one of them, up to a scaling by `426431` and a translation. It is not claimed that all of these solids are Noperts:
Nothing is said about passages far from the trivial position.

Why: All views except the normals of the three mirrors are rigid to first order, because there are forces in balance at the corners of the shadow. They come from matrices
of integers, which are the same for all solids in a tetrahedron, or linear in the parameters. At the normals of the mirrors a second argument applies. -/
def SolidsNearClassicAreNotLocally : Prop :=
  let solid (x z c : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1],
      !₂[2 * c * x - z, c * x + c * z - x, c * x + c * z - x], !₂[c * x + c * z - x, 2 * c * x - z, c * x + c * z - x],
      !₂[c * x + c * z - x, c * x + c * z - x, 2 * c * x - z]]
  let Inside (x z c : ℝ) : Prop :=
    let g := (c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)
    (84000 * x + 45000 * z + 59000 * g < 79003 ∧ 285181 < 243000 * x + 351000 * z + 506000 * g ∧
      127841 < 270000 * x - 297000 * z - 23000 * g ∧ g < -1 / 1000) ∨
    (206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧ 24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧
      1 / 2 < x - z ∧ g < 0)
  (∀ x z c : ℝ, Inside x z c → ¬ IsLocallyRupert (Finset.univ.image (solid x z c))) ∧
    ∃ x z c : ℝ, Inside x z c ∧ ∀ i,
      (![!₂[-514207, -514207, -514207], !₂[-940638, 327651, 327651], !₂[327651, -940638, 327651], !₂[327651, 327651, -940638],
        !₂[703968, 47788, 47788], !₂[47788, 703968, 47788], !₂[47788, 47788, 703968]] : Fin 7 → EuclideanSpace ℝ (Fin 3)) i =
      !₂[-514207, -514207, -514207] + (426431 : ℝ) • solid x z c i

/-- **Solids with three faces parallel to the axis that are not locally Rupert.** The solids are those of `SolidsNearClassicAreNotLocally`: the apex `0`,
the vertices `p₀ = (-1,c,c)`, `p₁ = (c,-1,c)`, `p₂ = (c,c,-1)` next to it, and the vertices `z pᵢ + x pⱼ + x pₖ` opposite to them; `g` is the cosine of the angle of two edges
at the apex. Here `x - z = 1 / 2`: the triangle of the three vertices opposite to `p₀, p₁, p₂` is half as large as the triangle `p₀ p₁ p₂`, and three faces are parallel
to the axis of symmetry. Two linear inequalities and `g ≤ 0` bound a small triangle of such solids; the side with right angles at the apex (`g = 0`) is included.
The parameters `x = 11 / 14`, `z = 2 / 7`, `c = 0` belong to it; they give the Septopert. Nothing is said about passages far from the trivial position.

Why: Seen along the axis, the three vertices are the middles of the sides of the shadow, and they are not corners. There is no first-order condition at a corner for them.
But if one of them is hidden behind its side, then the outer pose is tilted, and the width of the triangle forces the inner pose to be tilted at least as much. This gives a
condition for each of them, and with these conditions the views in question are rigid to first order. -/
def SolidsFacesParallelToAxisAreNotLocally : Prop :=
  let solid (x z c : ℝ) : Fin 7 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[-1, c, c], !₂[c, -1, c], !₂[c, c, -1],
      !₂[2 * c * x - z, c * x + c * z - x, c * x + c * z - x], !₂[c * x + c * z - x, 2 * c * x - z, c * x + c * z - x],
      !₂[c * x + c * z - x, c * x + c * z - x, 2 * c * x - z]]
  let Inside (x z c : ℝ) : Prop :=
    let g := (c ^ 2 - 2 * c) / (1 + 2 * c ^ 2)
    x - z = 1 / 2 ∧ 206590000 * x + 107540000 * z + 142080000 * g < 193858679 ∧
      24927489 < 20871250 * x + 31483750 * z + 44955000 * g ∧ g ≤ 0
  (∀ x z c : ℝ, Inside x z c → ¬ IsLocallyRupert (Finset.univ.image (solid x z c))) ∧ Inside (11 / 14) (2 / 7) 0

/-- **The Septopert is a limit of Rupert shapes.** The points are the vertices of the Septopert with
integer coordinates. The symmetry is the cyclic permutation of the coordinates. -/
def SeptopertIsLimitOfRupert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) ∧
    IsRupert (Finset.univ.image w)

/-- **Every small move of one vertex is Rupert, unless it keeps the symmetry.** The solid `v` has seven
vertices and vertex 6 lies on the axis `(1, 1, 1)`. There is one radius `r > 0` for all vertices and all
directions: Move one vertex to any other point at distance less than `r`, not along the axis if it is
vertex 6. Then the new solid is Rupert. -/
def OneVertexMovesAreRupert (v : Fin 7 → ℝ³) : Prop :=
  ∃ r > 0, ∀ (i : Fin 7) (p : ℝ³), dist p (v i) < r → p ≠ v i →
    (i = 6 → ¬∃ c : ℝ, p = !₂[c, c, c]) → IsRupert (Finset.univ.image (Function.update v i p))

/-- **Septopert Classic needs its symmetry**, in the same sense. This strengthens
`SeptopertClassicIsLimitOfRupert`, which moves one vertex in one direction. -/
def SeptopertClassicNeedsItsSymmetry : Prop :=
  OneVertexMovesAreRupert ![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
    !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
    !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]]

/-- **Near Septopert Classic, only solids with its symmetry can be Noperts.** Move the seven vertices of
Septopert Classic, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert,
or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of
`ε` is given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of Septopert Classic,
in particular around the members of the symmetric family there. See `SeptopertClassicNeedsItsSymmetry` for
moves of one vertex. -/
def SeptopertClassicIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651],
      !₂[327651, 327651, -940638], !₂[703968, 47788, 47788], !₂[47788, 703968, 47788],
      !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- The solids with the symmetry of the Septopert have, up to similarity, three parameters. This is a chart of
that family near Septopert Classic, which is `p = 0` (with its coordinates multiplied by 100): The points are the
permutations of `(a, b, b)` and of `(c, d, d)`, and `(h, h, h)`, where `a, b, c, d, h` are affine functions of `p`. -/
noncomputable def septopertFamilyMember (p : Fin 3 → ℝ) : Fin 7 → ℝ³ :=
  let a := -94063800 + 17512 * p 0
  let b := 32765100 + 1029 * p 0 + 15463 * p 1
  let c := 70396800 + 9724 * p 0 - 14470 * p 1 + 13044 * p 2
  let d := 4778800 - 5437 * p 0 - 7481 * p 1 - 14137 * p 2
  let h := -51420700 - 18421 * p 0 - 1495 * p 1 + 15230 * p 2
  ![!₂[a, b, b], !₂[b, a, b], !₂[b, b, a], !₂[c, d, d], !₂[d, c, d], !₂[d, d, c], !₂[h, h, h]]

/-- The centers of 49 cubes with side 32 in the space of the parameters `p` of `septopertFamilyMember`. -/
def septopertFamilyCubes : List (ℤ × ℤ × ℤ) := [
  (-80, -16, -48), (-80, -16, -16), (-80, 16, -48), (-80, 16, -16), (-48, -16, -48), (-48, -16, -16),
  (-48, -16, 16), (-48, 16, -48), (-48, 16, -16), (-48, 16, 16), (-48, 48, -48), (-48, 48, -16),
  (-16, -16, -80), (-16, -16, -48), (-16, -16, -16), (-16, -16, 16), (-16, -16, 48), (-16, 16, -80),
  (-16, 16, -48), (-16, 16, -16), (-16, 16, 16), (-16, 48, -48), (-16, 48, -16), (-16, 48, 16),
  (-16, 80, -48), (-16, 80, -16), (16, -48, 16), (16, -48, 48), (16, -48, 80), (16, -16, -48),
  (16, -16, -16), (16, -16, 16), (16, -16, 48), (16, -16, 80), (16, 16, -48), (16, 16, -16),
  (16, 16, 16), (16, 16, 48), (16, 48, -16), (16, 48, 16), (48, -48, 16), (48, -48, 48),
  (48, -48, 80), (48, -16, 16), (48, -16, 48), (48, -16, 80), (48, 16, 16), (48, 16, 48),
  (80, -48, 80)]

/-- **Near a whole region of the Septopert's family, only solids with this symmetry can be Noperts.** The region
is the union of 49 cubes of the family, with Septopert Classic at a corner of some of them. There is one `ε > 0` for
the whole region: Move the seven vertices of any solid of the region, all at once and in any directions, by less than
`ε`. Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`. No value of `ε` is given, and it is not claimed that the solids of the region are Noperts. -/
def SeptopertFamilyIsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ septopertFamilyCubes, ∀ p : Fin 3 → ℝ,
    |p 0 - c.1| ≤ 16 ∧ |p 1 - c.2.1| ≤ 16 ∧ |p 2 - c.2.2| ≤ 16 →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - septopertFamilyMember p i‖ < ε) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
          g (w i) (π k) = g (w j) k

/-- **Near the SeptopertM18, only solids with its symmetry can be Noperts.** Move the seven vertices of the
SeptopertM18, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of `ε` is
given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of the SeptopertM18. The
coordinates are 32 times those of `septopertM18Pulled 0`. Not every symmetric solid nearby is a Nopert: pulling
out one vertex along the axis keeps the symmetry and makes the solid locally Rupert
(`PulledSeptopertM18Locally`). -/
def SeptopertM18IsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- **Views along an arc where a solid with a three-fold axis is only just rigid.** The solid has the apex `0`, the neighbors
`p 0`, `p 1`, `p 2` of the apex, at distance `1` and with the same product `g` for any two of them, and the three vertices
`x p i + x p j + z p k`. The SeptopertM18 is similar to the one with `x = 64/81`, `z = 22/81`, `g = 0`; `x₀` and `z₀` can be these
numbers, or others with the inequalities below.

Look along `p 2 - t p 0` with `0 ≤ t ≤ z / x`, or nearly so. For `g ≤ 0` the angles at the apex are at least right angles. Then no
shadow fits into this one after a small rotation, not even with contact, except in the trivial way. One number `δ` serves for all
these views and for all solids of this kind close to the first one. To first order there is a motion that keeps the shadow inside.
Along it one edge at the apex becomes more nearly perpendicular to the view, so its shadow gets longer, but it already spans the
outline there, because the angle at the apex is not acute. -/
def ThreefoldArcIsRigid : Prop :=
  ∀ x₀ z₀ : ℝ, 1 / 2 < x₀ → x₀ < 1 → 0 < z₀ → z₀ < x₀ ^ 2 → x₀ * (1 - x₀) < z₀ * (x₀ + z₀) →
    z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g t b : ℝ, |x - x₀| < δ → |z - z₀| < δ → -δ < g → g ≤ 0 →
      -δ < t → t < z₀ / x₀ + δ → |b| < δ →
      ∀ p : Fin 3 → ℝ³, (∀ i, ⟪p i, p i⟫ = 1) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = g) →
      ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        proj_xy (Ro.toEuclideanLin (p 2 - t • p 0 - b • p 1)) = 0 → (∀ i j, |(Ri - Ro) i j| < δ) →
        ∀ o, ShadowFits ![0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2,
          x • p 0 + x • p 1 + z • p 2] Ri o Ro → Ri = Ro ∧ o = 0

/-- **Views along a mirror normal of a solid with a three-fold axis.** The solid has the apex `0`, the neighbors `p 0`, `p 1`, `p 2` of the
apex, at distance `1` and with the same product `g` for any two of them, and the three vertices `x p i + x p j + z p k`. It has a mirror that
exchanges `p 0` and `p 2`. The SeptopertM18 is similar to the one with `x = 64/81`, `z = 22/81`, `g = 0`.

Look along `p 0 - p 2`, or nearly so. Suppose that a shadow fits into this one after a small rotation, perhaps with contact. Then it is
the same shadow, not shifted: Either the two rotations are equal, or the inner copy is the mirror image of the outer one. One number `δ`
serves for all these views and for all solids of this kind close to the first one. The angles at the apex can be a little smaller or
larger than right angles. -/
def ThreefoldMirrorNormalIsRigid : Prop :=
  ∀ x₀ z₀ : ℝ, 0 < z₀ → z₀ < x₀ → x₀ < 1 → 1 < 2 * x₀ + z₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g : ℝ, |x - x₀| < δ → |z - z₀| < δ → |g| < δ →
      ∀ p : Fin 3 → ℝ³, (∀ i, ⟪p i, p i⟫ = 1) → (∀ i j, i ≠ j → ⟪p i, p j⟫ = g) →
      ∀ Ri ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ Ro ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (∀ i, |proj_xy (Ro.toEuclideanLin (p 0 - p 2)) i| < δ) → (∀ i j, |(Ri - Ro) i j| < δ) →
        ∀ o, ShadowFits ![0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2,
          x • p 0 + x • p 1 + z • p 2] Ri o Ro →
          o = 0 ∧ (Ri = Ro ∨ (proj_xy (Ri.toEuclideanLin (p 0)) = proj_xy (Ro.toEuclideanLin (p 2)) ∧
            proj_xy (Ri.toEuclideanLin (p 1)) = proj_xy (Ro.toEuclideanLin (p 1)) ∧
            proj_xy (Ri.toEuclideanLin (p 2)) = proj_xy (Ro.toEuclideanLin (p 0))))

open scoped EuclideanGeometry in
/-- **Near the SeptopertM18, symmetric solids with acute angles at the apex are locally Rupert.** Here the solid `w` is close to the SeptopertM18
and has the symmetry of a triangular pyramid, as in `SeptopertM18IsLocallyUnique`. The three angles at the apex are then equal, and one of
them is named. `PulledSeptopertM18Locally` is about the solids in which only the apex moves. -/
def AcuteSolidsNearSeptopertM18Locally : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-18, 9, 9], !₂[9, -18, 9],
      !₂[9, 9, -18], !₂[17, 3, 3], !₂[3, 17, 3],
      !₂[3, 3, 17], !₂[-9, -9, -9]] : Fin 7 → ℝ³) i‖ < ε) →
    (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) →
    ∠ (w 0) (w 6) (w 1) < Real.pi / 2 → IsLocallyRupert (Finset.univ.image w)

open scoped EuclideanGeometry in
/-- **Near the Septopert, the symmetry and right angles at the apex are not enough.** Arbitrarily close to the Septopert there
are locally Rupert solids `w` that still have the symmetry of a triangular pyramid and three right angles at the apex. This is
different from the SeptopertM18, near which all such solids are Noperts. The reason is the shadow along the axis: That of
the Septopert is a triangle with three other vertices at the midpoints of its sides. When these three move inward by any
amount, only the corners of the triangle remain on the outline, and `TriangularShadowLocally` applies. -/
def SymmetricLocallySolidsNearSeptopert : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7],
      !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) ∧
    (∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, w i (π k) = w j k) ∧
    ∠ (w 0) (w 6) (w 1) = Real.pi / 2 ∧ ∠ (w 1) (w 6) (w 2) = Real.pi / 2 ∧
    ∠ (w 2) (w 6) (w 0) = Real.pi / 2 ∧ IsLocallyRupert (Finset.univ.image w)

open scoped EuclideanGeometry in
/-- **Necessary conditions for a Nopert near the Septopert.** Move the seven vertices of the Septopert, all at once and in any
directions, by less than some `ε > 0`. If the new solid is not Rupert, then three things hold. It still has the symmetry of a
triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. The three angles at the apex `w 6` are at least 90 degrees.
And the sides of the small triangle `w 3`, `w 4`, `w 5` are at least half as long as those of the large triangle `w 0`, `w 1`,
`w 2`. The Septopert itself has right angles and the ratio one half, so it is on the boundary of both conditions. No value
of `ε` is given. We do not know whether the three conditions are also sufficient. -/
def NopertsNearSeptopertSatisfy : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4],
      !₂[-4, -4, 3], !₂[7, 7, 7]] : Fin 7 → ℝ³) i‖ < ε) →
    ¬ IsRupert (Finset.univ.image w) →
      (∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k) ∧
        (Real.pi / 2 ≤ ∠ (w 0) (w 6) (w 1) ∧ Real.pi / 2 ≤ ∠ (w 1) (w 6) (w 2) ∧ Real.pi / 2 ≤ ∠ (w 2) (w 6) (w 0)) ∧
        dist (w 0) (w 1) ≤ 2 * dist (w 3) (w 4)

open scoped RealInnerProductSpace EuclideanGeometry in
/-- **Necessary conditions for a symmetric Nopert.** The solid has an apex `a`, three vertices `p 0`, `p 1`, `p 2` next to it, and three
more vertices `q 0`, `q 1`, `q 2`, with `q k` opposite to `p k`. It has the symmetry of a triangular pyramid: Every permutation of the
indices comes from a motion or a reflection that fixes `a`. And its faces are those of the Septopert. By symmetry it is enough to name
one face of each kind, with an outer normal `n`: the triangle `a`, `p 0`, `p 1`, the triangle `p 0`, `p 1`, `q 2`, and the triangle
`q 0`, `q 1`, `q 2`. (The fourth kind `p 0`, `q 1`, `q 2` follows.)

If such a solid is not locally Rupert, in particular if it is a Nopert, then five things hold:
* The angles at the apex are at least 90 degrees.
* The sides of the triangle `q` are at least half as long as those of the triangle `p`.
* The edge from `p 2` to `q 1` and the edge from `p 0` to `q 2` do not form an acute angle, as vectors.
* `q 2` is closer than `p 0` to the plane of the face `a`, `p 1`, `p 2`, which is opposite to `p 0`.
* Go from `a` in the direction of the midpoint of the edge `p 0`, `p 1`. In this direction, `q 1` (and by symmetry `q 0`) is farther away than
  `p 0` and `p 1`.

The solid can be far from the Septopert, and the Septopert is on the boundary of the first two conditions. The five conditions are not
sufficient: `ThreefoldNear.isLocallyRupert_cap_face` gives more solids that are locally Rupert.

Why: If the third or fourth condition fails, there is a view next to the edge from `p 0` to `q 2` that is unimodal
(`UnimodalOutlineNextToViewLocally`). If the fifth fails, there is one next to the direction from `a` to the midpoint, or else two sides of
the shadow can slide along themselves (`FiveSidedShadowWithSlidingSidesIsFree`). If the second fails, the shadow along the axis is a triangle
(`TriangularShadowLocally`). If only the first fails, the apex is an acute corner (`AcuteCornerLocally`).
See `NopertsNearSeptopertSatisfy` for solids near the Septopert, where the symmetry
is a conclusion. -/
def SymmetricNopertsSatisfy : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³),
    (∀ π : Equiv.Perm (Fin 3), ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k)) →
    (∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0) →
    (∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, p 2 - p 0⟫ < 0 ∧
      ⟪n, q 0 - p 0⟫ < 0 ∧ ⟪n, q 1 - p 0⟫ < 0) →
    (∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ∀ k, ⟪n, p k - q 0⟫ < 0) →
    ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
      Real.pi / 2 ≤ ∠ (p 0) a (p 1) ∧
      dist (p 0) (p 1) ≤ 2 * dist (q 0) (q 1) ∧
      ⟪q 1 - p 2, q 2 - p 0⟫ ≤ 0 ∧
      (∀ n : ℝ³, ⟪n, p 1 - a⟫ = 0 → ⟪n, p 2 - a⟫ = 0 → 0 < ⟪n, p 0 - a⟫ → ⟪n, q 2 - a⟫ < ⟪n, p 0 - a⟫) ∧
      0 < ⟪q 1 - p 0, midpoint ℝ (p 0) (p 1) - a⟫

open scoped RealInnerProductSpace in
/-- **A symmetric solid with the faces of the Septopert.** The solid has an apex `a`, three vertices `p 0`, `p 1`, `p 2` next to it, and three
more vertices `q 0`, `q 1`, `q 2`, with `q k` opposite to `p k`. It has the symmetry of a triangular pyramid, and its faces are those of the
Septopert. These are the hypotheses of `SymmetricNopertsSatisfy`, which explains them. -/
structure IsSymmetricSeptopertType (a : ℝ³) (p q : Fin 3 → ℝ³) : Prop where
  symmetry : ∀ π : Equiv.Perm (Fin 3), ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g a = a ∧ ∀ k, g (p k) = p (π k) ∧ g (q k) = q (π k)
  face_app : ∃ n : ℝ³, ⟪n, p 0 - a⟫ = 0 ∧ ⟪n, p 1 - a⟫ = 0 ∧ ⟪n, p 2 - a⟫ < 0 ∧ ∀ k, ⟪n, q k - a⟫ < 0
  face_ppq : ∃ n : ℝ³, ⟪n, p 1 - p 0⟫ = 0 ∧ ⟪n, q 2 - p 0⟫ = 0 ∧ ⟪n, a - p 0⟫ < 0 ∧ ⟪n, p 2 - p 0⟫ < 0 ∧
    ⟪n, q 0 - p 0⟫ < 0 ∧ ⟪n, q 1 - p 0⟫ < 0
  face_qqq : ∃ n : ℝ³, ⟪n, q 1 - q 0⟫ = 0 ∧ ⟪n, q 2 - q 0⟫ = 0 ∧ ⟪n, a - q 0⟫ < 0 ∧ ∀ k, ⟪n, p k - q 0⟫ < 0

/-- **Every symmetric Nopert with the faces of the Septopert is similar to a solid of the 49 cubes.** These cubes are a small region in the
three-parameter family of all such solids (`septopertFamilyMember`), and Septopert Classic is a corner of some of them. So the search for
these Noperts can stop there. The theorem says more: Outside the cubes, every symmetric solid of this kind is locally Rupert. It is not claimed
that the solids in the cubes are Noperts.

Why: A solid of this kind that is not locally Rupert satisfies the five conditions of `SymmetricNopertsSatisfy`, and one more for every view in
the plane of a face at the apex (`ThreefoldNear.isLocallyRupert_cap_face`). A tree with 1144 leaves cuts the space of the three parameters into
boxes. In each box, one of these conditions fails everywhere, or the whole box is in the cubes. -/
def SymmetricNopertsLieInCubes : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertFamilyCubes, ∃ t : Fin 3 → ℝ, (|t 0 - c.1| ≤ 16 ∧ |t 1 - c.2.1| ≤ 16 ∧ |t 2 - c.2.2| ≤ 16) ∧
      ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
        ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • septopertFamilyMember t i)

section SeptopertRegion

/-- The cosine of the angles at the apex of `symmetricSeptopert (x, z, m)`. -/
noncomputable def septopertCos (m : ℝ) : ℝ := (1 - 2 * m) / (m ^ 2 + 2)

/-- **The symmetric solids with the faces of the Septopert, up to similarity.** The three numbers are `c = (x, z, m)`. The apex is `0` (the last
point). Its neighbors `p 0`, `p 1`, `p 2` are `(-m, 1, 1)` and its permutations. The other three vertices are
`q k = z • p k + x • (p i + p j)`, where `i`, `j`, `k` are different. The formulas define seven points for any three numbers. The solid has the faces of
the Septopert if `-1 < m < 2`, `0 < z < x` and `1 < 2 x + z` (`SymmetricSeptopertHasFaces`). -/
noncomputable def symmetricSeptopert (c : ℝ × ℝ × ℝ) : Fin 7 → ℝ³ :=
  let (x, z, m) := c
  ![!₂[-m, 1, 1], !₂[1, -m, 1], !₂[1, 1, -m],
    !₂[2 * x - m * z, z + x * (1 - m), z + x * (1 - m)], !₂[z + x * (1 - m), 2 * x - m * z, z + x * (1 - m)],
    !₂[z + x * (1 - m), z + x * (1 - m), 2 * x - m * z], 0]

/-- **Three walls.** Conditions for the solid with the numbers `x`, `z` and the cosine `g` at the apex.

* `half`: The triangle `q 0`, `q 1`, `q 2` is at least half as large as the triangle `p 0`, `p 1`, `p 2`.
* `edge`: The angle between `q 1 - p 2` and `q 2 - p 0` is at least 90 degrees.
* `face`: Look along `p 0 + r p 1`, and move the solid such that on the screen the edges `p 0 p 1` and `p 2 q 1` slide along their own lines. If the first
  expression is positive (`p 1` is above the least steep plane through `p 2` and `q 1`), then the second one is not negative (`q 0` does not move to the
  inner side of the line `q 0 p 2`). -/
structure SeptopertWalls (x z g : ℝ) : Prop where
  half : 1 / 2 ≤ x - z
  edge : (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2 ≤ 0
  face : ∀ r : ℝ,
    0 < (2 * x ^ 2 - 2 * x + 1 + x * z - z + g * (4 * x ^ 2 + 2 * x * z - 5 * x - z + 1)) * r -
      ((1 + g) * (x * (1 - x)) + x * z - g * (1 - x - z ^ 2)) →
    0 ≤ (g ^ 2 * (2 * x ^ 2 - 3 * x + z + 1) + g * (4 * x ^ 2 + 6 * x * z - 2 * x + z ^ 2 - 5 * z) +
        (2 * x ^ 2 + 2 * x * z - 3 * x + z ^ 2 + 1)) +
      (g ^ 2 * (14 * x ^ 2 + 12 * x * z - 13 * x + 2 * z ^ 2 - 7 * z + 2) + g * (4 * x ^ 2 + 4 * x * z - 6 * x + 2 * z ^ 2 + 4) +
        (-2 * x ^ 2 + 3 * x - z - 2)) * r +
      (g ^ 2 * (2 * x ^ 2 - 2 * x + 1) + g * (4 * x ^ 2 + 6 * x * z - 4 * x + z ^ 2 - 3 * z) +
        (2 * x ^ 2 + 2 * x * z - 2 * x + z ^ 2 - z + 1)) * r ^ 2

/-- **The region for the symmetric Noperts with the faces of the Septopert.** It is a closed and bounded set of triples `(x, z, m)`. The condition
`1 / 2 ≤ m` is one more wall: The angles at the apex are at least 90 degrees. The conditions `m ≤ 2`, `0 ≤ z` and `x ≤ 1` only cut off
parts far away. -/
def septopertRegion : Set (ℝ × ℝ × ℝ) :=
  {c | (1 / 2 ≤ c.2.2 ∧ c.2.2 ≤ 2) ∧ 0 ≤ c.2.1 ∧ c.1 ≤ 1 ∧ SeptopertWalls c.1 c.2.1 (septopertCos c.2.2)}

/-- The solids `symmetricSeptopert (x, z, m)` have the symmetry and the faces of the Septopert, if the three numbers satisfy simple inequalities. All
triples in the region satisfy them. -/
def SymmetricSeptopertHasFaces : Prop :=
  (∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z →
    let v := symmetricSeptopert (x, z, m)
    IsSymmetricSeptopertType (v 6) ![v 0, v 1, v 2] ![v 3, v 4, v 5]) ∧
  ∀ c ∈ septopertRegion, c.2.2 < 2 ∧ 0 < c.2.1 ∧ c.2.1 < c.1 ∧ 1 < 2 * c.1 + c.2.1

/-- **Outside the region, every symmetric solid with the faces of the Septopert is locally Rupert.** This is about all solids outside, also those
far away. It is not claimed that the solids in the region are Noperts. (By computation, the region also contains some Rupert solids, next to one of its
corners.)

Why: Each condition of the region comes from one kind of passage. See `SymmetricNopertsSatisfy` and `ThreefoldNear.isLocallyRupert_cap_face`. -/
def OutsideSeptopertRegionLocally : Prop :=
  ∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z → (x, z, m) ∉ septopertRegion →
    IsLocallyRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))

/-- **Every symmetric Nopert with the faces of the Septopert is similar to a solid of the region.** By `NopertWithThirdTurnHasMirrors`, this
includes all Noperts with at most seven vertices and a third of a turn. `SymmetricNopertsLieInCubes` uses the same conditions, and gives small cubes
instead of the exact inequalities. -/
def SymmetricNopertsLieInRegion : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertRegion, ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert c i)

/-- The numbers `(x, z, m)` of Septopert Classic. -/
noncomputable def septopertClassicNumbers : ℝ × ℝ × ℝ :=
  (253036491799 / 318920147073, 88035437539 / 318920147073, 426431 / 841858)

/-- Septopert Classic is in the region: Scale the solid with its numbers by `841858`, and move the apex to `(-514207, -514207, -514207)`. -/
def SeptopertClassicIsInRegion : Prop :=
  septopertClassicNumbers ∈ septopertRegion ∧
  ∀ i, (841858 : ℝ) • symmetricSeptopert septopertClassicNumbers i + !₂[-514207, -514207, -514207] =
    (![!₂[-940638, 327651, 327651], !₂[327651, -940638, 327651], !₂[327651, 327651, -940638],
      !₂[703968, 47788, 47788], !₂[47788, 703968, 47788], !₂[47788, 47788, 703968], !₂[-514207, -514207, -514207]] : Fin 7 → ℝ³) i

/-- **The island of Septopert Classic is enclosed.** Change the three numbers continuously, from a triple in the region (for example that of Septopert
Classic) to a triple outside. Then there is a locally Rupert solid on the way, before the end. This holds for all paths: Solids on the way may
also be flat or have other faces.

The second part says the same for a connected set of triples: If it contains no locally Rupert solid and meets the region, it is in the region. So
all Noperts that can be reached from Septopert Classic through Noperts of the family are in the region.

Why: The region is closed. All its solids have the faces of the Septopert, and so do the solids next to it. Those next to it and outside are locally
Rupert (`OutsideSeptopertRegionLocally`). So a path that leaves the region meets one of them right after it leaves. -/
def SeptopertRegionIsEnclosed : Prop :=
  (∀ γ : unitInterval → ℝ × ℝ × ℝ, Continuous γ → γ 0 ∈ septopertRegion → γ 1 ∉ septopertRegion →
    ∃ t < 1, IsLocallyRupert (Finset.univ.image (symmetricSeptopert (γ t)))) ∧
  ∀ S : Set (ℝ × ℝ × ℝ), IsPreconnected S → (S ∩ septopertRegion).Nonempty →
    (∀ c ∈ S, ¬ IsLocallyRupert (Finset.univ.image (symmetricSeptopert c))) → S ⊆ septopertRegion

/-- **The region of Septopert Classic is a small bounded set.** It is compact (closed and bounded), and it lies in the box
`0.774 ≤ x ≤ 0.809`, `0.25 ≤ z ≤ 0.305`, `0.5 ≤ m ≤ 0.54`. The sides of the box are `0.035`, `0.055` and `0.04`. The last condition says that the
angles at the apex are at least 90 degrees and at most about 92 degrees: The cosine `septopertCos m` is between `0` and `-0.035`. The region is not
empty, since it contains Septopert Classic (`SeptopertClassicIsInRegion`).

The second part says what this means for all solids with the symmetry and the faces of the Septopert: Each of them that is not locally Rupert is
similar to a solid with its three numbers in this box. In particular, this holds for all Noperts among them.

Why: The walls `half` and `edge` and the condition `1 / 2 ≤ m` bound the region on three sides. For the last side, the wall `face` with the one value
`r = 17 / 25` is enough: Its first expression is always positive. Its second expression grows with `z`. So we can insert the largest `z` that
`half` or `edge` allows, and see that it is negative outside the box. The box is not the smallest one. (By computation, the smallest one is only
slightly smaller: `0.7747 < x < 0.8074`, `0.2530 < z < 0.3043`, `0.5 ≤ m < 0.5396`.) -/
def SeptopertRegionIsSmall : Prop :=
  IsCompact septopertRegion ∧
  (∀ c ∈ septopertRegion, (0.774 ≤ c.1 ∧ c.1 ≤ 0.809) ∧ (0.25 ≤ c.2.1 ∧ c.2.1 ≤ 0.305) ∧ (0.5 ≤ c.2.2 ∧ c.2.2 ≤ 0.54)) ∧
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ x z m : ℝ, (0.774 ≤ x ∧ x ≤ 0.809) ∧ (0.25 ≤ z ∧ z ≤ 0.305) ∧ (0.5 ≤ m ∧ m ≤ 0.54) ∧ ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert (x, z, m) i)

end SeptopertRegion

section ClosedFitBelow

/-- **Solids below a closed fit are Rupert.** Here `symmetricSeptopert (x, z, m)` is the symmetric solid with the faces of the Septopert, scaled such that the edges
at the apex have the length `√(m² + 2)`, and `g` is the cosine of the angles between them. The numbers `t`, `f` describe a direction for the outer copy, and
`r`, `L` are two square roots. Suppose that the last five inequalities hold for `x`, `z`, `g`, `t`, `f`. Then the solids with the same `x` and `g` and a smaller
`z'`, down to `6/25`, are Rupert. The equality signs are allowed, and so the solids with the numbers `(x, z, m)` can form a surface that separates these Rupert
solids from others. The motion is far from the trivial one.

Why: Look at the inner copy along `p 1 - p 2`, the normal of a mirror. Its shadow is a pentagon with the corners `(0,0)`, `(1-g,1)`, `(1-x-g(x+z), x+z)`,
`(1-z-2gx, 2x)`; also `(1,0)` is on its lower side or a corner. In the shadow of the outer copy, take only the quadrilateral of `p 0`, `p 1`, `p 2`, `q 1`. With the
same scale, it has the corners `(0,0)`, `(L,0)`, `(U,1/r)`, `(X,Y/r)`. The last three conditions say that three corners of the pentagon do not lie beyond three
sides. When `z` decreases, with both directions fixed, two of these distances become positive, and the other corners stay inside. Then a small increase of `t` and a
small shift make all distances positive. See `ClosedFitBelow.isRupert_below` for conditions without numbers. -/
def SolidsBelowAClosedFitAreRupert : Prop :=
  ∀ x z z' m g t f r L U X Y : ℝ, g = septopertCos m → 79 / 100 ≤ x → x ≤ 81 / 100 → -3 / 200 ≤ g → g ≤ 0 → z ≤ 7 / 25 →
    1 / 10 ≤ t → t ≤ 1 / 5 → 27 / 100 ≤ f → f ≤ 11 / 25 →
    0 < r → r ^ 2 = (1 + 2 * g) / 3 + 3 * (1 - g) / 2 * t ^ 2 → 0 < L → L ^ 2 = 2 * (1 - g) * (1 - f ^ 2) →
    U = L / 2 + 3 * (1 - g) / 2 * t * f / r →
    X = (1 + z - x) / 2 * L + ((1 + x - z) * (1 - g) / 2 * t - (2 * x + z - 1) * (1 + 2 * g) / 3) * f / r →
    Y = (1 + x - z) / 3 + (2 * x + z - 1) * t →
    2 * x * r ≤ 1 → r * (x + z) ≤ Y →
    0 ≤ L - (1 - g) - r * (L - U) →
    0 ≤ Y * (1 - x - g * (x + z)) - r * X * (x + z) →
    0 ≤ U * Y - X + (1 - z - 2 * g * x) * (1 - Y) - r * (2 * x) * (U - X) →
    6 / 25 ≤ z' → z' < z → IsRupert (Finset.univ.image (symmetricSeptopert (x, z', m)))

/-- **The region of the symmetric Noperts also contains Rupert solids.** All solids in a small box are Rupert, by `SolidsBelowAClosedFitAreRupert` with
`t = 29/200` and `f = 707/2000`. The second part says that a solid of the box is in `septopertRegion`. So the conditions of this region are
necessary for a Nopert, but not sufficient. -/
def SeptopertRegionContainsRupertSolids : Prop :=
  (∀ x z m : ℝ, 161 / 200 ≤ x → x ≤ 8051 / 10000 → 6 / 25 ≤ z → z ≤ 51 / 200 → 1 / 2 ≤ m → m ≤ 10001 / 20000 →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  (161 / 200, 51 / 200, 10001 / 20000) ∈ septopertRegion

end ClosedFitBelow

section BelowFifthPlane

/-- **All solids of the region below a plane are Rupert.** So a symmetric Nopert with the faces of the Septopert satisfies one more linear inequality,
`4.2146 ≤ 3 x + 7 z + 8 g`, where `g` is the cosine of the angles at the apex. The plane cuts off one corner of `septopertRegion`. The second part says that the
corner is not empty. It is not claimed that the solids above the plane are Noperts.

Why: Below the plane, `(x, g)` lies in one of two small triangles. For each `(x, g)` there is a closed fit with a slightly larger `z`, and
`SolidsBelowAClosedFitAreRupert` applies. The direction of this fit is a rational function of `x` and `g`. -/
def SolidsBelowAPlaneAreRupert : Prop :=
  (∀ x z m : ℝ, (x, z, m) ∈ septopertRegion → 3 * x + 7 * z + 8 * septopertCos m < 21073 / 5000 →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  ∃ x z m : ℝ, (x, z, m) ∈ septopertRegion ∧ 3 * x + 7 * z + 8 * septopertCos m < 21073 / 5000

end BelowFifthPlane

section SeptopertIsland

/-- **The island of Septopert Classic**, bounded by five walls: the conditions of `septopertRegion`, and one linear inequality. As before, a triple
`(x, z, m)` stands for the solid `symmetricSeptopert (x, z, m)`, and `septopertCos m` is the cosine of the angles at its apex. -/
def septopertIsland : Set (ℝ × ℝ × ℝ) :=
  septopertRegion ∩ {c | 4.2146 ≤ 3 * c.1 + 7 * c.2.1 + 8 * septopertCos c.2.2}

/-- **Outside the island, every symmetric solid with the faces of the Septopert is Rupert.**

1. Septopert Classic is on the island.
2. All solids outside, near and far, are Rupert.
3. So each Nopert with the symmetry and the faces of the Septopert is similar to a solid of the island.
4. Each continuous path from the island to a point outside passes through a Rupert solid before its end.

By `SeptopertRegionIsSmall`, the island is small. It is not claimed that all solids of the island are Noperts. By computation, there are Rupert solids
between the plane and the true end of the Noperts, which is a slightly curved surface very close to the plane.

Why: For the first four walls, a small motion is enough (`OutsideSeptopertRegionLocally`). Beyond the plane, the passage is far from the
trivial one (`SolidsBelowAPlaneAreRupert`). -/
def OutsideSeptopertIslandIsRupert : Prop :=
  septopertClassicNumbers ∈ septopertIsland ∧
  (∀ x z m : ℝ, -1 < m → m < 2 → 0 < z → z < x → 1 < 2 * x + z → (x, z, m) ∉ septopertIsland →
    IsRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) ∧
  (∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∃ c ∈ septopertIsland, ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert c i)) ∧
  ∀ γ : unitInterval → ℝ × ℝ × ℝ, Continuous γ → γ 0 ∈ septopertIsland → γ 1 ∉ septopertIsland →
    ∃ t < 1, IsRupert (Finset.univ.image (symmetricSeptopert (γ t)))

end SeptopertIsland

/-- **Near every symmetric Nopert with the faces of the Septopert, only solids with the same kind of symmetry can be Noperts.** There is one
number `ε > 0` for all these Noperts: Take any of them, and move its seven vertices, all at once and in any directions, by less than `ε` times
the length of the edge from `p 0` to `p 1`. Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of
`SeptopertIsLocallyUnique`. No value of `ε` is given. The solid at the start only has to be not locally Rupert, so this holds in particular
for every Nopert.

This is `SeptopertFamilyIsLocallyUnique`, for the region where all these Noperts are (`SymmetricNopertsLieInCubes`). -/
def SymmetricNopertsAreLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q →
    ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i‖ < ε * dist (p 0) (p 1)) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **The size of the neighborhood in `SeptopertFamilyIsLocallyUnique`.** Take any solid of the 49 cubes and move its seven vertices, all at
once and in any directions, by at most `120`. (The coordinates of these solids are about `10 ^ 8`, so this is about `7 / 10 ^ 7` of an edge.)
Then the new solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. -/
def SeptopertFamilyIsUniqueWithin120 : Prop :=
  ∀ c ∈ septopertFamilyCubes, ∀ p : Fin 3 → ℝ, |p 0 - c.1| ≤ 16 ∧ |p 1 - c.2.1| ≤ 16 ∧ |p 2 - c.2.2| ≤ 16 →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - septopertFamilyMember p i‖ ≤ 120) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **The size of the neighborhood in `SymmetricNopertsAreLocallyUnique`.** Take any symmetric Nopert with the faces of the Septopert, and move
its seven vertices, all at once and in any directions, by at most `1 / 2000000` of the length of the edge from `p 0` to `p 1`. Then the new
solid is Rupert, or it still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. The solid at the start only
has to be not locally Rupert. -/
def SymmetricNopertsAreUniqueWithin : Prop :=
  ∀ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q → ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} →
    ∀ w : Fin 7 → ℝ³, (∀ i, ‖w i - (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i‖ ≤ 1 / 2000000 * dist (p 0) (p 1)) →
      IsRupert (Finset.univ.image w) ∨
        ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k, g (w i) (π k) = g (w j) k

/-- **Near the SeptopertM12, only solids with its symmetry can be Noperts.** Move the seven vertices of the
SeptopertM12, all at once and in any directions, by less than some `ε > 0`. Then the new solid is Rupert, or it
still has the symmetry of a triangular pyramid, in the sense of `SeptopertIsLocallyUnique`. No value of `ε` is
given. The same then holds, with half of this `ε`, around every solid within `ε / 2` of the SeptopertM12. The
coordinates are 16 times those of the solid in `SeptopertM12.lean`. -/
def SeptopertM12IsLocallyUnique : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w : Fin 7 → ℝ³,
    (∀ i, ‖w i - (![!₂[-11, 7, 7], !₂[7, -11, 7],
      !₂[7, 7, -11], !₂[12, 3, 3], !₂[3, 12, 3],
      !₂[3, 3, 12], !₂[-5, -5, -5]] : Fin 7 → ℝ³) i‖ < ε) →
    IsRupert (Finset.univ.image w) ∨
      ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, ∀ (π : Equiv.Perm (Fin 3)) (i : Fin 7), ∃ j, ∀ k,
        g (w i) (π k) = g (w j) k

/-- **The Septopert has exactly six symmetries**, the permutations of the three coordinates. By
`SevenVertexNopertSymmetries`, no nopert with seven vertices has more. -/
def SeptopertHasSixSymmetries : Prop :=
  let x : Fin 7 → ℝ³ := ![!₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[3, -4, -4], !₂[-4, 3, -4], !₂[-4, -4, 3],
    !₂[7, 7, 7]]
  {g : ℝ³ → ℝ³ | Isometry g ∧ ∀ v ∈ Finset.univ.image x, g v ∈ Finset.univ.image x}.encard = 6

section TwistedSeptopert

/-- **Turning the base triangle of the Septopert.** The Septopert has the vertices `(7, 7, 7)`, the permutations of
`(-7, 7, 7)`, and the permutations of `(-4, -4, 3)`. The last three form its base triangle. Turn this triangle in its plane, about the
axis `(1, 1, 1)`, by any angle that is not a multiple of 60 degrees, and keep the other four vertices. The new solid is locally
Rupert.

The points with `x + y + z = -5` and `x ^ 2 + y ^ 2 + z ^ 2 = 41` are the circle through the base triangle, and a cyclic permutation of the
coordinates is a third of a turn about the axis. Two of the coordinates are equal exactly for the multiples of 60 degrees; there the
solid has mirrors. The solids here have only the third turns as symmetries, and the angle can be as small as we like.

Why: Look along a side of the triangle above the base. The shadow is a pentagon: one corner is the shadow of
this side, two corners come from the base triangle, one is the shadow of the apex `(7, 7, 7)`, and the last one is a vertex at the same
depth as the apex. In the
Septopert a third corner has this depth too. The turn moves this corner out of the mirror plane, to the same side as the other corner from
the base. Now three corners of the shadow can be moved inward by a rotation about an axis in the plane of the shadow, and the two
corners with equal depth are left. They can be moved inward by a smaller motion after a small tilt of the view that
makes the edge between them look shorter. -/
def TurnedSeptopertLocally : Prop :=
  ∀ x y z : ℝ, x + y + z = -5 → x ^ 2 + y ^ 2 + z ^ 2 = 41 → x ≠ y → y ≠ z → z ≠ x →
    IsLocallyRupert ({!₂[7, 7, 7], !₂[-7, 7, 7], !₂[7, -7, 7], !₂[7, 7, -7], !₂[x, y, z], !₂[y, z, x],
      !₂[z, x, y]} : Finset ℝ³)

/-- **Two triangles and an apex, with a third turn and no mirror.** The solid has an apex `O = (0, 0, h)`, a regular triangle
`A₁ A₂ A₃` of circumradius `1` at height `0`, and a regular triangle `B₁ B₂ B₃` of circumradius `r` at height `-k`, all around the same axis. For
`ψ = 0` the triangles are opposite to each other (`B₁` is opposite to `A₁`), and the solid has mirrors, as the Septopert. The triangle
`B` is turned by an angle `ψ`, less than 60 degrees in either direction and not `0`. Suppose that `B₁` is below the plane `O A₂ A₃` (so
the triangles `O Aᵢ Aⱼ` are faces). Then the solid is locally Rupert.

All motions are in views close to the direction of `A₂ A₃`. The solids with `ψ = 0`, which include the Septopert, are not covered.

`TurnedSeptopertLocally` is the special case `r = 1 / 2` and `h ^ 2 = 1 / 2` (a right angle at `O` in the shadow along `A₂ A₃`). -/
def TwistedSeptopertLocally : Prop :=
  ∀ r h k ψ : ℝ, 0 < r → 0 < h → 0 < k → 0 < |ψ| → |ψ| < Real.pi / 3 →
    2 * h * (r * Real.cos ψ) < h + k →
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k]))

/-- **A Nopert with seven vertices and a third of a turn also has mirrors.** Let at most seven points span a solid that is not locally Rupert,
for example a Nopert. Suppose that a symmetry `g` of these points is not its own inverse: Applied twice, it still moves one of the points.
This is so if `g` is a third of a turn. Then the solid has the symmetry of a triangular pyramid and the faces of the Septopert. So
`SymmetricNopertsSatisfy`, `SymmetricNopertsLieInCubes` and `SymmetricNopertsAreLocallyUnique` apply to it.

Why: The solid is an octahedron with one cap (`SymmSevenVertexNopertIsCappedOctahedron`), and `g` or its square is a third of a turn that fixes the
tip of the cap. So the solid consists of the tip and two triangles around an axis. The faces imply that the lower triangle is turned by less than 60
degrees from the position opposite to the upper one. If this angle were not zero, the solid would be locally Rupert
(`TwistedSeptopertLocally`). If it is zero, there are three mirrors. -/
def NopertWithThirdTurnHasMirrors : Prop :=
  ∀ (vs : Finset ℝ³) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³), vs.card ≤ 7 → (interior (convexHull ℝ (vs : Set ℝ³))).Nonempty →
    ¬ IsLocallyRupert vs → (∀ v ∈ vs, g v ∈ vs) → (∃ v ∈ vs, g (g v) ≠ v) →
    ∃ (a : ℝ³) (p q : Fin 3 → ℝ³), vs = {a, p 0, p 1, p 2, q 0, q 1, q 2} ∧ IsSymmetricSeptopertType a p q

/-- **Small unequal twists of the symmetric family are Rupert.** Let `p 0`, `p 1`, `p 2` be orthogonal vectors of the same length. The solid has the
tip `0`, the points `p m`, and the points `z p m + (x + d m) p (m+1) + (x - d m) p (m+2)`. For `d = 0` these are solids with a third of a turn and
three mirrors, among them the Septopert (`x = 11/14`, `z = 2/7`). The number `d m` twists the point `m` of the lower triangle out of its mirror.
If `x ≤ 809/1000`, `1/4 ≤ z`, `1/2 ≤ x - z`, each twist is at most `7/100` in absolute value and the three twists are not all equal, then the
solid is Rupert.

Why: A copy is turned about a pivot that keeps three contacts with the shadow. The order of the three twists says which contacts to take; then all
other vertices of the copy are strictly inside. -/
def UnequalTwistsOfSeptopertFamilyRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (l x z : ℝ) (d : Fin 3 → ℝ), 0 < l → (∀ a b, ⟪p a, p b⟫ = if a = b then l ^ 2 else 0) →
    x ≤ 809 / 1000 → 1 / 4 ≤ z → 1 / 2 ≤ x - z → (∀ m, |d m| ≤ 7 / 100) → ¬ (d 0 = d 1 ∧ d 1 = d 2) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun m => z • p m + (x + d m) • p (m + 1) + (x - d m) • p (m + 2))

end TwistedSeptopert

section AffineImagesOfTheFamily

open scoped RealInnerProductSpace

/-- **A passage with contacts on any segment.** Let `g V` be a congruent copy of the solid `V`; `g` can be a rotation or a reflection, with any translation. Look along `w`. If each vertex of the copy is strictly inside the shadow of `V`
or on the segment from `p` to `q`, where `p` and `q` are points of `V`, then `V` is Rupert. The solid must have interior points.

For example, reflect `V` in a plane through two vertices `p`, `q`. Then only the other vertices of the copy have to be checked. The segment can be a diagonal or a side of the outline.

Why: Apply `CopyWithContactsInATriangleIsRupert` to the triangle of `p`, `q` and any third point of the solid that is not on their line. The third point need not be a contact. -/
def CopyWithContactsOnAnySegmentIsRupert : Prop :=
  ∀ V : Finset ℝ³, (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ∀ g : ℝ³ → ℝ³, Isometry g → ∀ w p q : ℝ³,
    p ∈ convexHull ℝ (V : Set ℝ³) → q ∈ convexHull ℝ (V : Set ℝ³) →
    (∀ x ∈ V, g x ∈ segment ℝ p q ∨ ∃ t : ℝ, g x + t • w ∈ interior (convexHull ℝ (V : Set ℝ³))) → IsRupert V

/-- **A solid with a skew mirror is Rupert.** Let `R y = y - (⟪n, y⟫ - c) d` with `⟪n, d⟫ = 2`. This affine map fixes the plane `⟪n, y⟫ = c` and moves all other points in the direction `d`,
to the other side of the plane. Suppose that it takes the vertices of the solid to vertices, and that it is not a true reflection (`n` and `d` are not parallel). For example, the solid is
any affine image of a solid with a mirror plane, and the new shape does not have this mirror symmetry.

Picture: The vector `h` is perpendicular to `n` and `d`. Hold the solid such that `h` is vertical. Then `R` does not change the height of any point. Let `p` be a highest vertex and `q` a lowest one.
The solid is Rupert in each of these cases:
* `p` is the only highest vertex, and `q` is the only lowest one.
* The mirror image of the segment from `p` to `q` does not have the same length.
* Some vertical plane separates all the highest vertices from all the lowest ones (`g` is perpendicular to it).

So a Nopert with a skew mirror has a horizontal edge or face at the top or at the bottom, and it is in a special position there. For a true reflection the theorem is false: The Septopert has mirror
planes. The number of vertices does not matter.

Why: `R` makes some horizontal segments longer, some shorter, and it keeps the length of the vertical ones. Mix `R` with a small part of a map that presses the solid into a segment from `q` to `p`. In
the last two cases the map can be chosen such that now the segments of a whole plane become longer (`AffineSelfMapIsRupert`). In the first case we can suppose that `q` is
exactly below `p`. Take two horizontal directions of sight: On the screen, one shadow is the other one, but closer to the vertical line through `p` and `q`. So all vertices except `p` and `q` are strictly
inside, and `CopyWithContactsOnAnySegmentIsRupert` applies. -/
def SolidWithASkewMirrorIsRupert : Prop :=
  ∀ (V : Finset ℝ³) (n d h : ℝ³) (c : ℝ), (interior (convexHull ℝ (V : Set ℝ³))).Nonempty → ⟪n, d⟫ = 2 → (¬ ∃ r : ℝ, n = r • d) →
    h ≠ 0 → ⟪n, h⟫ = 0 → ⟪d, h⟫ = 0 → let R : ℝ³ → ℝ³ := fun y => y - (⟪n, y⟫ - c) • d
    (∀ y ∈ V, R y ∈ V) → ∀ p ∈ V, ∀ q ∈ V, (∀ y ∈ V, ⟪h, q⟫ ≤ ⟪h, y⟫ ∧ ⟪h, y⟫ ≤ ⟪h, p⟫) →
    ((∀ y ∈ V, (⟪h, y⟫ = ⟪h, p⟫ → y = p) ∧ (⟪h, y⟫ = ⟪h, q⟫ → y = q)) ∨
      ‖R p - R q‖ ≠ ‖p - q‖ ∨
      ∃ g : ℝ³, ⟪g, h⟫ = 0 ∧ ∀ y ∈ V, ∀ y' ∈ V, ⟪h, y⟫ = ⟪h, p⟫ → ⟪h, y'⟫ = ⟪h, q⟫ → ⟪g, y'⟫ < ⟪g, y⟫) →
    IsRupert V

/-- **The family of the Septopert in any basis: Rupert or symmetric.** The solid has the vertices `0`, `p 0`, `p 1`, `p 2`, and three more vertices with the coordinates `(z, x, x)`, `(x, z, x)`, `(x, x, z)`
in the basis `p 0`, `p 1`, `p 2`. The basis can have any lengths and angles, so in general the solid has no symmetry. The shape has `0 < z < x` and `1 < 2 x + z`. There is no
other hypothesis. If the solid is not Rupert, then the three vectors have the same length and the same angles. Then every permutation of the three indices comes from a motion or a reflection
that fixes `0`, and the solid is in the family of the Septopert.

The Septopert has `x = 11 / 14`, `z = 2 / 7`, and three vectors of the same length at right angles. It is a Nopert, so the exception is necessary.

Why: First look nearly along `p 0 - p 1`. The edge from `p 0` to `p 1` and the one between the two opposite vertices are parallel, so both are seen from the end. If `p 0 - p 1` is not perpendicular to
`p 2`, say `⟪p 2, p 0 - p 1⟫ < 0`, tilt the view toward `p 2 - k p 0`, for a suitable `k` between `0` and `1`. The outline has five corners, and it is unimodal: The peak is at `p 0` or at one of its two neighbors. So the
solid is locally Rupert. It remains the case that the three products `⟪p i, p j⟫` are equal. Suppose that `p 0` and `p 1` have different lengths. The affine map that exchanges `p 0` and `p 1` and
fixes `0` and `p 2` is a skew mirror of the solid. Hold the solid such that `p 2` is vertical. If the vertices at the top and at the bottom are among `0`, `p 2` and `(x, x, z)`, then there is
only one at the top and one at the bottom. Otherwise there is a pair of mirror images at the top or at the bottom, and the segment from one of the two to the other end changes its length. In both cases
`SolidWithASkewMirrorIsRupert` applies. -/
def AffineSeptopertFamilyIsRupertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (x z : ℝ), LinearIndependent ℝ p → 0 < z → z < x → 1 < 2 * x + z →
    ¬ IsRupert {0, p 0, p 1, p 2, z • p 0 + x • p 1 + x • p 2, x • p 0 + z • p 1 + x • p 2, x • p 0 + x • p 1 + z • p 2} →
    (‖p 0‖ = ‖p 1‖ ∧ ‖p 1‖ = ‖p 2‖) ∧ ⟪p 0, p 1⟫ = ⟪p 1, p 2⟫ ∧ ⟪p 1, p 2⟫ = ⟪p 0, p 2⟫

/-- **An affine map cannot turn a member of the Septopert's family into a new Nopert.** Take a member of the family: the apex `0`, its neighbors `e 0`, `e 1`, `e 2`, and the three vertices with the
coordinates `(z, x, x)`, `(x, z, x)`, `(x, x, z)`, where `0 < z < x` and `1 < 2 x + z`. Apply any invertible affine map `f`. (The three vectors `e i` can be any basis.) If the image is not Rupert, then the images of `e 0`, `e 1`, `e 2` have the same distance
from the image of the apex, and the same distance from each other. So the image has the symmetry of a triangular pyramid.

The Septopert belongs to this family, with `x = 11 / 14`, `z = 2 / 7` and three perpendicular unit vectors `e i`.

Why: The image is a solid of `AffineSeptopertFamilyIsRupertOrSymmetric`, up to a translation. -/
def AffineImageOfFamilyRupertOrSymmetric : Prop :=
  ∀ (e : Fin 3 → ℝ³) (x z : ℝ) (f : ℝ³ ≃ᵃ[ℝ] ℝ³), LinearIndependent ℝ e → 0 < z → z < x → 1 < 2 * x + z →
    ¬ IsRupert (Finset.image f {0, e 0, e 1, e 2, z • e 0 + x • e 1 + x • e 2, x • e 0 + z • e 1 + x • e 2, x • e 0 + x • e 1 + z • e 2}) →
    (dist (f (e 0)) (f 0) = dist (f (e 1)) (f 0) ∧ dist (f (e 1)) (f 0) = dist (f (e 2)) (f 0)) ∧
      dist (f (e 0)) (f (e 1)) = dist (f (e 1)) (f (e 2)) ∧ dist (f (e 1)) (f (e 2)) = dist (f (e 0)) (f (e 2))

end AffineImagesOfTheFamily

section NearTheSeptopertFamily

/-! ## Solids close to the Septopert family -/

open scoped RealInnerProductSpace

/-- **Close to the Septopert, a solid without one of the three mirrors is Rupert.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the same distance `L` from the origin. The solid has these three vertices, the tip
`t (p 0 + p 1 + p 2)` with `0 ≤ t ≤ 1 / 24`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. If `q` has the number `z` on the diagonal and `x` everywhere else, then the solid is a member of the family of the
Septopert, and it has three mirrors: the exchanges of two axes. Here each entry of `q` may differ from this by `3 / 500 * (1 - 16 t)`. This is `3 / 500` if the tip is the origin, and it decreases to `1 / 500` for `t = 1 / 24`. If the exchange
of the axes `i` and `j` changes `q`, then the solid is Rupert. Nothing is assumed about the two other exchanges.

The three inequalities for `z` and `x` describe a triangle. The SeptopertM7 (`z = 2 / 7`, `x = 11 / 14`, `t = 0`) is on its boundary, where `x - z = 1 / 2`. The bound for the changes is explicit: This is not only a theorem about
arbitrarily small changes. The hypotheses can hold: `SlideCore.Example.isRupert` is the SeptopertM7 with one coordinate changed by `1 / 200`.

Why: Compare the solid with its mirror image, in a view with a pentagon as shadow, and let one side of the pentagon slide along itself. A third corner stays where it is. The two other corners react in opposite directions: one moves in, and the
other one moves out. The one that needs help reacts more, so there is a time at which both are inside, and then a small turn also moves the first three corners inside. -/
def SolidNearSeptopertWithoutMirrorRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x t L : ℝ) (i j : Fin 3), 0 < L → (∀ k l, ⟪p k, p l⟫ = if k = l then L ^ 2 else 0) → 0 ≤ t → t ≤ 1 / 24 →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ k l, |q k l - if k = l then z else x| ≤ 3 / 500 * (1 - 16 * t)) →
    (∃ k l, q (Equiv.swap i j k) (Equiv.swap i j l) ≠ q k l) →
    IsRupert ({t • (p 0 + p 1 + p 2), p 0, p 1, p 2} ∪ Finset.univ.image fun k => ∑ l, q k l • p l)

/-- **Close to the Septopert, a solid that is not Rupert is a member of the family.** The solid is as in `SolidNearSeptopertWithoutMirrorRupert`: It has the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, at the same distance `L`
from the origin, the tip `t (p 0 + p 1 + p 2)`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. The matrix `q` is close to one with `z` on the diagonal and `x` everywhere else. If the solid is not Rupert, then all
diagonal entries of `q` are equal, and all others are equal. So the solid has all three mirrors.

This does not say that the members of the family are not Rupert. The three lengths must be equal, and the three angles at the origin must be right angles.

Why: Each exchange of two axes preserves `q`, by `SolidNearSeptopertWithoutMirrorRupert`. The three exchanges move each diagonal entry to each other diagonal entry, and each of the other entries to each of the others. -/
def NopertNearTheSeptopertIsInTheFamily : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x t L : ℝ), 0 < L → (∀ k l, ⟪p k, p l⟫ = if k = l then L ^ 2 else 0) → 0 ≤ t → t ≤ 1 / 24 →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ k l, |q k l - if k = l then z else x| ≤ 3 / 500 * (1 - 16 * t)) →
    ¬ IsRupert ({t • (p 0 + p 1 + p 2), p 0, p 1, p 2} ∪ Finset.univ.image fun k => ∑ l, q k l • p l) →
    ∃ z' x', ∀ k l, q k l = if k = l then z' else x'

/-- **Close to the Septopert, a solid is Rupert if the difference of two lengths dominates.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these three vertices, the
tip `0`, and three more vertices `A a` with the coordinates `q a 0`, `q a 1`, `q a 2`, in units of the axes. The matrix `q` is close to one with `z` on the diagonal and `x` everywhere else: The errors are at most `1 / 50`. The three inequalities for `z` and
`x` describe a triangle around the numbers `2 / 7` and `11 / 14` of the SeptopertM7.

The axis `i` is longer than the axis `k`. Let `M` be the mean of these two lengths. They differ by at most `M / 25`, and the third length is within `M / 50` of `M`. It can be anywhere in this range, also longer than `L i` or shorter than `L k`. The other
hypotheses say that the solid is almost symmetric under the exchange of the axes `i` and `k`, compared with the difference of the lengths:
* The numbers `q i i` and `q k k` differ by at most `(L i - L k) / (2 (L i + L k))`. The same is true for `q i k` and `q k i`, and for `q i j` and `q k j`.
* The vertex `A j` has the coordinates `L i * q j i` and `L k * q j k` on the two axes. The first one is not smaller than the second one, and the difference is at most `5 / 4 * (L i - L k)`. This is true if `q j i` and `q j k` differ by at most
  `(L i - L k) / (2 (L i + L k))`, too, because these two numbers are about `0.8`.

There is no condition for the mean values of the entries, and none for `q j j`, except the distance `1 / 50` from the family.

Example: The lengths are 1.01, 1, 0.99, and the rows of `q` are (0.295, 0.805, 0.765), (0.765, 0.255, 0.78), (0.765, 0.805, 0.295). Here `z = 0.275` and `x = 0.785`. The middle vertex has the coordinates `1.01 * 0.765 = 0.77265` and
`0.99 * 0.78 = 0.7722`. The difference is 0.00045, between 0 and 0.025. This is `LongerAxis.Example.wide_isRupert`.

Why: Compare the solid with its image under the exchange of the axes `i` and `k`. In the view with the rows `(1, 0, 2.55)` and `(0, 1, 1.2)`, in the order `i`, `j`, `k`, the shadow is a pentagon with one side on the horizontal line. Let the two copies
slide along this side, in opposite directions, by an amount given by the difference of the lengths, so that the vertex on the axis `j` stays where it is. Let the lengths be `1 + e` and `1 - e`. Then the upper corner `A i` of the inner copy is lower than the corner
of the outline by at least `0.6 e`, and it is to the right of that corner by at most `0.3 e`. If it is to the left, then it is still below the next side, which has a slope below `0.37`. The upper corner `A j` is to the left of its corner of the outline by at least `0.9 e`, and it is not higher.
The other points are inside with a distance that does not go to zero with `e`. -/
def SolidWithDominantLengthDifferenceRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x : ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    L k < L i → L i - L k ≤ (L i + L k) / 50 → |2 * L j - (L i + L k)| ≤ (L i + L k) / 50 → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ a b, |q a b - if a = b then z else x| ≤ 1 / 50) →
    2 * (L i + L k) * |q i i - q k k| ≤ L i - L k → 2 * (L i + L k) * |q i k - q k i| ≤ L i - L k → 2 * (L i + L k) * |q i j - q k j| ≤ L i - L k →
    0 ≤ L i * q j i - L k * q j k → 4 * (L i * q j i - L k * q j k) ≤ 5 * (L i - L k) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, q a b • p b)

/-- **Close to the Septopert, a solid with two different lengths of the axes is Rupert.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the distances `L 0`, `L 1`, `L 2` from the origin. The solid has these three vertices, the
tip `0`, and three more vertices with the coordinates `q i 0`, `q i 1`, `q i 2`. As in `SolidNearSeptopertWithoutMirrorRupert`, the matrix `q` is close to one with `z` on the diagonal and `x` everywhere else, here with errors up to
`3 / 500`. The axis `i` is longer than the axis `k`. Let `M` be the mean of these two lengths. They differ by at most `M / 25`, and the third length is within `M / 50` of `M`. It can be anywhere in this range, also longer than `L i` or
shorter than `L k`.

The exchange of the axes `i` and `k` may change the entries of `q`, but not too much: by at most `(L i - L k) / (2 (L i + L k))`. So the difference of the lengths dominates. The lengths are positive by these hypotheses. They can hold:
`LongerAxis.Example.isRupert` is the SeptopertM7 with the lengths 1.01, 1, 0.99.

Why: This is a special case of `SolidWithDominantLengthDifferenceRupert`: The errors are smaller, and the exchange of the axes changes every entry only a little. So the vertex on the side of the axis `j` satisfies the two inequalities for its coordinates, because these are about `0.8` times the lengths. -/
def SolidNearSeptopertWithLongerAxisRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (z x : ℝ) (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
    L k < L i → L i - L k ≤ (L i + L k) / 50 → |2 * L j - (L i + L k)| ≤ (L i + L k) / 50 → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z → (∀ a b, |q a b - if a = b then z else x| ≤ 3 / 500) →
    (∀ a b, 2 * (L i + L k) * |q a b - q (Equiv.swap i k a) (Equiv.swap i k b)| ≤ L i - L k) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, q a b • p b)

/-- **A member of the Septopert family with unequal axes is Rupert.** The solid has the tip `0`, the vertices `p 0`, `p 1`, `p 2` on three perpendicular axes, and the vertices `z p 0 + x p 1 + x p 2`, `x p 0 + z p 1 + x p 2`,
`x p 0 + x p 1 + z p 2`. If the three lengths are not all equal, but differ by at most 4 percent of their mean, then the solid is Rupert. The inequality for the lengths also says that they are positive.

Why: Use `SolidNearSeptopertWithLongerAxisRupert` for the longest axis and the shortest one. No exchange changes the matrix. -/
def SeptopertWithUnequalAxesIsRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (z x : ℝ) (L : Fin 3 → ℝ), (∀ i j, L i - L j ≤ (L i + L j) / 50) → (∃ i j, L i ≠ L j) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) →
    1 / 2 ≤ x - z → 2 * x + z ≤ 1868 / 1000 → 237 / 100 ≤ 2 * x + 3 * z →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, (if a = b then z else x) • p b)

/-- **A member of the Septopert family with unequal axes is Rupert, for any lengths.** As `SeptopertWithUnequalAxesIsRupert`, but the lengths are arbitrary, not all equal. The numbers need only satisfy `0 < z < x < 1` and
`1 < 2 x + z`, and the tip can be anywhere in the tetrahedron of the origin and the three vertices on the axes.

Why: The coordinates are cyclic, and the faces can be checked directly. -/
def SeptopertFamilyWithAnyUnequalAxesRupert : Prop :=
  ∀ (p : Fin 3 → ℝ³) (z x : ℝ) (L : Fin 3 → ℝ), (∀ l, 0 < L l) → (∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) → 0 < z → z < x → x < 1 → 1 < 2 * x + z → (∃ i j, L i ≠ L j) →
    ∀ t : Fin 3 → ℝ, (∀ l, 0 ≤ t l) → ∑ l, t l ≤ 1 →
      IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun a => ∑ b, (if a = b then z else x) • p b)

end NearTheSeptopertFamily

section RightAngledSolidNearTheSeptopert

/-- **A neighborhood of the Septopert with a right-angled tip and equal lengths.** The points `p 0`, `p 1`, `p 2` are on three perpendicular axes, at the same distance from the origin. The solid has these three vertices, the origin
as the tip, and three more vertices `A l` with the coordinates `q l 0`, `q l 1`, `q l 2`. The nine coordinates are independent, and each is within `1 / 100` of its value for the Septopert, which is `2 / 7` on the diagonal and
`11 / 14` off the diagonal. If the solid is not Rupert, then the three entries on the diagonal are equal, and the six entries off the diagonal are equal. So it is in the symmetric family of the Septopert, with a third turn and
three mirrors. No faces are assumed.

Why: Compare each two rows by `RightSolidRupertByTwoBumpsOnTriangle`, with a third turn, at the view along the axis and at the view `(73/200, 127/400, 127/400)`. If no comparison gives a passage, then the differences
of the sums off the diagonal and of the diagonal entries are bounded by the difference of the twists `(q l (l + 1) - q l (l + 2)) / 2`. If the three twists are equal, then the coordinates are cyclic, and
`RightSolidEqualLengthsChiralLocally` applies. Otherwise take the two rows with the extreme twists, and let `A j` be the one with the larger sum off the diagonal. The third turn brings the other one to its
place, and the two copies are tilted in opposite senses (`RightSolidRupertByOppositeTiltsWithShift`) with `α = 1.33`, `β = 2.53`. -/
def EqualLengthsNearSeptopertOrSymmetric : Prop :=
  ∀ (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (ℓ : ℝ), 0 < ℓ → (∀ a b, ⟪p a, p b⟫ = if a = b then ℓ ^ 2 else 0) →
    (∀ a, |q a a - 2 / 7| ≤ 1 / 100) → (∀ a b, a ≠ b → |q a b - 11 / 14| ≤ 1 / 100) →
    IsRupert ({0, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) ∨
      (∀ a b, q a a = q b b) ∧ ∀ a b c d, a ≠ b → c ≠ d → q a b = q c d

end RightAngledSolidNearTheSeptopert

end MinimalityExtra
