module

public import MinimalityExtra.CappedOctahedron.Statements2
public import MinimalityExtra.CappedOctahedron.Statements11

/-!
# Statements about octahedra with one capped face (type 34), part 15: what is open

A solid with at most seven vertices that is not Rupert is an octahedron with one capped face (`SevenVertexNopertIsACappedOctahedron`). Is it always similar to a member
of the threefold family of the Septopert (`IsSimilarToAThreefoldSolid`)? This is open. This file divides the question into ten cases, the structure `TenOpenCases`. The
theorem `SeptopertFamilyIsUniqueFromTenCases` says that the ten cases together are enough, and that they are necessary, too. It is proved in `TenOpenCases.Uniqueness`. None of
the ten cases is proved.

**Letters.** The tip is the origin. Its neighbors are `p 0`, `p 1`, `p 2`, and the other three vertices are `A i = ∑ l, q i l • p l`. So `A i` is opposite to `p i`. The
number `n i l` is the product of `p l` with the normal of the face `p i`, `A j`, `A k`, scaled such that `n i i = 1`. A sign is *wrong* if `n i l ≤ 0` for some `i ≠ l`. The
numbers `c i = q i i / (∑ l, q i l - 1)` are the piercing numbers. All of this is in `HasFacesAroundTheTip`.

**What each case asks for.** Each case says: A solid with these properties is Rupert. Any passage is enough, also one that is not close to the trivial position. Each case
may use a list of facts about a solid that is not Rupert. Most of them come from one assumption: The solid is not locally Rupert. So every theorem on local passages
may be used by contradiction, also if it is not in the list. For the same reason a proof of a case may suppose that the solid is not Rupert, and use every theorem on
large motions. The lists only contain facts that are short.
-/

@[expose] public section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

section TenOpenCases

/-! ## Facts about a solid that is not locally Rupert -/

/-- **Short facts for `q i l < 1`.** Here `i ≠ l`. If such a solid is not locally Rupert, then the following holds for all orders of the indices. -/
structure FactsBelowOne (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop where
  /-- The numbers `q i i` are less than `1`, too. -/
  diagonal : ∀ i, q i i < 1
  /-- No angle at the tip is acute. -/
  tip_angle : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ 0
  /-- The triangle of the three neighbors of the tip is acute. -/
  base_angle : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫
  /-- The normal of a face does not lean far to the other two neighbors. -/
  normal_sum : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → n i j + n i k ≤ 1
  /-- The same with one piercing number. -/
  normal_sum_piercing : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → n i j + n i k + c i ≤ 1
  /-- The product of these two numbers is at most the product of two piercing numbers. -/
  normal_product : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → n i j * n i k ≤ c j * c k
  /-- The square of an edge at the tip is at least minus the product of the other two edges. -/
  tip_square : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 ≤ ‖p j‖ ^ 2 + ⟪p i, p k⟫
  /-- A bound for a pair of coordinates, by the order of the piercing numbers. -/
  pair : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → c j ≤ c k → 1 ≤ q i i + q i k
  /-- Two such pairs are not both small. -/
  two_pairs : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 1 ≤ q i i + q i k ∨ 1 ≤ q j j + q j k
  /-- The edges at the tip, compared with a normal. -/
  arc : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < n i j → ⟪p k, p j⟫ ≤ n i j * ⟪p k, p i⟫

/-- **The lengths are comparable.** If `q i l < 1` for `i ≠ l` and the solid is not Rupert, then no edge at the tip is `5` times as long as another one, no side of the
base is `17 / 4` times as long as another one, and no angle at the tip is almost flat. These facts come from large motions. -/
structure ComparableLengths (p : Fin 3 → ℝ³) : Prop where
  edge : ∀ a b, ‖p a‖ < 5 * ‖p b‖
  side : ∀ a b c d, a ≠ b → ‖p c - p d‖ < 17 / 4 * ‖p a - p b‖
  angle : ∀ a b, -(997 / 1000) * (‖p a‖ * ‖p b‖) < ⟪p a, p b⟫

/-- The coordinate `l` of `A i` from the common point of the three planes `p j`, `p k`, `A i`, if the sum of the piercing numbers is less than `1`. It is called an *entry*. An entry is less
than the coordinate `q i l` from the tip. -/
noncomputable def entry (q : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (i l : Fin 3) : ℝ := q i l - c l * (∑ m, q i m - 1)

/-- The vector from the common point of the three planes `p j`, `p k`, `A i` to `p l`, if the sum of the piercing numbers is less than `1`. -/
noncomputable def fromCommonPoint (p : Fin 3 → ℝ³) (c : Fin 3 → ℝ) (l : Fin 3) : ℝ³ := p l + (1 - ∑ m, c m)⁻¹ • ∑ m, c m • p m

/-- The solid has at most one symmetry besides the identity. This one is its own inverse. -/
structure HasAtMostOneMirror (V : Finset ℝ³) : Prop where
  involution : ∀ g : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ V, g v ∈ V) → ∀ v ∈ V, g (g v) = v
  unique : ∀ g h : ℝ³ →ᵃⁱ[ℝ] ℝ³, (∀ v ∈ V, g v ∈ V) → (∀ v ∈ V, h v ∈ V) → (∃ v ∈ V, g v ≠ v) → (∃ v ∈ V, h v ≠ v) → ∀ v ∈ V, g v = h v

/-- Each vertex is at most `1 / 2000000` of an edge away from the same vertex of a symmetric solid with the faces of the Septopert that is not locally Rupert. This is the distance in
`SymmetricNopertsAreUniqueWithin`. -/
def IsNearTheSeptopertFamily (V : Finset ℝ³) : Prop :=
  ∃ (a : ℝ³) (p q : Fin 3 → ℝ³), IsSymmetricSeptopertType a p q ∧ ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2} ∧
    ∃ w : Fin 7 → ℝ³, univ.image w = V ∧ ∀ i, ‖w i - (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i‖ ≤ 1 / 2000000 * dist (p 0) (p 1)

/-- **What every case may use.** The solid `tipAndTwoTriangles p q` is an octahedron with one capped face, and these facts are known if it is not Rupert and not in the family. -/
structure RemainingSolid (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop where
  independent : LinearIndependent ℝ p
  faces : HasFacesAroundTheTip q n c
  /-- The main assumption. Every theorem on local passages can be used by contradiction. -/
  not_locally : ¬ IsLocallyRupert (tipAndTwoTriangles p q)
  not_threefold : ¬ IsSimilarToAThreefoldSolid (tipAndTwoTriangles p q)
  not_near : ¬ IsNearTheSeptopertFamily (tipAndTwoTriangles p q)
  mirror : HasAtMostOneMirror (tipAndTwoTriangles p q)
  sum_le : ∑ l, c l ≤ 1
  below_one : (∀ i l, i ≠ l → q i l < 1) → FactsBelowOne p q n c
  lengths : (∀ i l, i ≠ l → q i l < 1) → ComparableLengths p
  /-- Suppose that all entries are less than `1`. From the common point of the three planes, all angles between the neighbors of the tip are acute. In the triangle of this point and two neighbors,
  the angles at the neighbors are not obtuse. -/
  common_point : ∑ l, c l < 1 → (∀ i l, i ≠ l → entry q c i l < 1) → ∀ i l, i ≠ l →
    0 < ⟪fromCommonPoint p c i, fromCommonPoint p c l⟫ ∧ ⟪fromCommonPoint p c i, fromCommonPoint p c l⟫ ≤ ‖fromCommonPoint p c i‖ ^ 2

/-! ## No wrong sign: the right-angled point -/

/-- The coordinates of `A i` from the right-angled point, if `t` are those of the tip. -/
def coordinateFromRightAngles (q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (i m : Fin 3) : ℝ := q i m - (∑ l, q i l - 1) * t m

/-- **The right-angled point.** From the point `-∑ m, t m • P m` the three neighbors of the tip are seen in the perpendicular directions `P 0`, `P 1`, `P 2`. The tip has the coordinates `t`
from there. So `t = 0` is a right-angled tip. The other fields are those of `BoundsForArbitraryTipFromRightAngledTip`. -/
structure IsRightAngledPoint (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) (P : Fin 3 → ℝ³) (t : Fin 3 → ℝ) : Prop where
  right : ∀ i j, i ≠ j → ⟪P i, P j⟫ = 0
  edge : ∀ l, p l = P l - ∑ m, t m • P m
  side : ∑ l, t l < 1
  coordinates_pos : ∀ i, 0 < ∑ l, coordinateFromRightAngles q t i l - 1 ∧ ∀ l, 0 < coordinateFromRightAngles q t i l
  angle : ∀ i j, i ≠ j → ∑ l, ‖P l‖ ^ 2 * t l ^ 2 ≤ ‖P i‖ ^ 2 * t i + ‖P j‖ ^ 2 * t j

/-- The solid and a copy with exchanged axes, as in `RightAngledSolidRupertByExchangeOfAxes`. `L` are the lengths at the right-angled point, and `r` the coordinates from there. -/
def ExchangeOfAxesApplies (L : Fin 3 → ℝ) (r : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∃ (π : Equiv.Perm (Fin 3)) (i j k : Fin 3), i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ L (π i) ≤ L i ∧ L (π k) ≤ L k ∧ (L (π i) ≠ L i ∨ L (π k) ≠ L k) ∧
    (L (π i) / L i * r (π j) (π i) + L (π k) / L k * r (π j) (π k) < 1 ∨
      1 < r j i + r j k ∧
        0 < r j k * (r j i - L (π i) / L i * r (π j) (π i)) + (1 - r j i) * (r j k - L (π k) / L k * r (π j) (π k)) ∧
        0 < (1 - r j k) * (r j i - L (π i) / L i * r (π j) (π i)) + r j i * (r j k - L (π k) / L k * r (π j) (π k)))

/-- **No wrong sign.** What the first four cases may use. The last three fields come from large motions. -/
structure RemainingSolidWithoutWrongSign (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (P : Fin 3 → ℝ³) (t : Fin 3 → ℝ) : Prop extends RemainingSolid p q n c where
  sign : ∀ i l, i ≠ l → 0 < n i l
  pair_sum : ∀ i l, i ≠ l → 1 ≤ q i i + q i l
  /-- The angles at the tip are at most 120 degrees. -/
  angle_le : ∀ i j, i ≠ j → -(1 / 2 * (‖p i‖ * ‖p j‖)) ≤ ⟪p i, p j⟫
  point : IsRightAngledPoint p q P t
  /-- No length is much larger than the two others. -/
  length_lt : (∀ l, 0 ≤ t l) → ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ‖P i‖ < (2 + √2) * max ‖P j‖ ‖P k‖
  no_exchange : (∀ l, 0 ≤ t l) → ¬ ExchangeOfAxesApplies (fun l => ‖P l‖) (coordinateFromRightAngles q t)
  no_cycle : (∀ l, 0 ≤ t l) → let r := coordinateFromRightAngles q t
    r 0 1 = r 1 2 → r 1 2 = r 2 0 → r 1 0 = r 2 1 → r 2 1 = r 0 2 → ∀ a b, ‖P a‖ = ‖P b‖

/-- **Open. A right-angled tip, and three equal lengths.** The Septopert has these properties, too, except that it is in the family. So a proof has to use that the solid is not symmetric. -/
def OpenCaseEqualLengths : Prop :=
  ∀ p q n c, RemainingSolidWithoutWrongSign p q n c p 0 → (∀ a b, ‖p a‖ = ‖p b‖) →
    3 / 4 < ∑ l, c l → (∀ i, 11 / 50 < c i ∧ c i ≤ (√3 - 1) / 2) → (∀ i j, i ≠ j → 2 * c i + c j ≤ 1 ∧ c j ≤ c i / (1 - c i)) →
    (∀ i j k, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪∑ l, q i l • p l - ∑ l, q j l • p l, ∑ l, q i l • p l - p k⟫) →
    IsRupert (tipAndTwoTriangles p q)

/-- **Open. A right-angled tip, and lengths that are not all equal.** -/
def OpenCaseUnequalLengths : Prop :=
  ∀ p q n c, RemainingSolidWithoutWrongSign p q n c p 0 → (∃ a b, ‖p a‖ ≠ ‖p b‖) → 3 / 4 < ∑ l, c l → IsRupert (tipAndTwoTriangles p q)

/-- **Open. The tip is lower than the right-angled point.** Its coordinates from there are not negative. Here local passages are not enough: The example of
`Strict7SeptHasOnlyGlobalPassages` has all these properties (`lowTipNeedsGlobalPassages`). -/
def OpenCaseLowTip : Prop :=
  ∀ p q n c P t, RemainingSolidWithoutWrongSign p q n c P t → (∀ l, 0 ≤ t l) → t ≠ 0 → IsRupert (tipAndTwoTriangles p q)

/-- **Open. One coordinate of the tip from the right-angled point is negative.** The two others are positive. -/
def OpenCaseNegativeTip : Prop :=
  ∀ p q n c P t, RemainingSolidWithoutWrongSign p q n c P t → ∀ l, t l < 0 → (∀ m, m ≠ l → 0 < t m) → IsRupert (tipAndTwoTriangles p q)

/-! ## A wrong sign, and a large number -/

/-- `CappedOctahedronGoesThroughItsBase` does not apply: If the foot `f` of the altitude from `p a` is on the side from `p b` to `p d`, and all points are in a strip of width `E`
perpendicular to the normal `ν` of the tip face at this side, then `E` is not small. -/
def DoesNotGoThroughItsBase (p : Fin 3 → ℝ³) (q : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ a b d : Fin 3, (∀ i, q i a ≤ 1) → ∀ f ∈ segment ℝ (p b) (p d), ⟪p a - f, p d - p b⟫ = 0 →
    ∀ ν e : ℝ³, ‖ν‖ = 1 → ⟪ν, p b⟫ = 0 → ⟪ν, p d⟫ = 0 → ‖e‖ = 1 → ⟪ν, e⟫ = 0 →
    ∀ e₀ E : ℝ, (∀ v ∈ tipAndTwoTriangles p q, e₀ ≤ ⟪e, v⟫ ∧ ⟪e, v⟫ ≤ e₀ + E) →
    ‖p d - p b‖ * ‖p a - f‖ ≤ E * ‖p a - f‖ + |⟪ν, p a⟫| * ‖p d - p b‖

/-- **A wrong sign.** What the cases with a large number may use. The three rules are those of `ShapeRulesForATipAndTwoTriangles`. They do not
depend on lengths and angles. The last field comes from a large motion. -/
structure RemainingSolidWithWrongSign (p : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) : Prop extends RemainingSolid p q n c where
  wrong : ∃ i l, i ≠ l ∧ n i l ≤ 0
  rules : let R := fun l => ∑ m, q l m - 1
    ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      (1 + c i * R j < q j i → ∑ m, n j m * q j m < n j i → q i j * R k < q k j * R i) ∧
      (1 < q j i → q j i < 1 + c i * R j → n j i < ∑ m, n j m * q j m → q k i * R j < q j i * R k) ∧
      (q i j < q j j → c k * (R j - R i) < q j k - q i k → q i j * R k < q k j * R i)
  not_through_base : DoesNotGoThroughItsBase p q

/-- **Open. A wrong sign, the sum of the piercing numbers is `1`, and a coordinate from the tip is at least `1`.** The three planes `p j`, `p k`, `A i` have a common direction instead of a common
point. In this direction the three neighbors of the tip have the same height. If all coordinates `q i l` with `i ≠ l` are less than `1`, then the solid is locally Rupert
(`locallyForPiercingSumOneAndWrongSign`). -/
def OpenCaseCommonDirection : Prop :=
  ∀ p q n c, RemainingSolidWithWrongSign p q n c → ∑ l, c l = 1 → (∃ i l, i ≠ l ∧ 1 ≤ q i l) → (∀ i, ⟪p i, ∑ l, c l • p l⟫ = ‖∑ l, c l • p l‖ ^ 2) → IsRupert (tipAndTwoTriangles p q)

/-- **Open. A wrong sign, the sum of the piercing numbers is less than `1`, and exactly one entry is at least `1`.** -/
def OpenCaseOneLargeEntry : Prop :=
  ∀ p q n c, RemainingSolidWithWrongSign p q n c → ∑ l, c l < 1 → ∀ i j, i ≠ j → 1 ≤ entry q c i j →
    (∀ l m, l ≠ m → (l, m) ≠ (i, j) → entry q c l m < 1) → IsRupert (tipAndTwoTriangles p q)

/-- **Open. A wrong sign, the sum of the piercing numbers is less than `1`, and two or three entries are at least `1`.** No two of them are a pair `i j`, `j i`, and three are not a cycle: These solids are locally Rupert. So in a suitable order
they are among `i j`, `i k`, `j k`. The last three assumptions are the shortest known facts for two entries in a row, for a chain, and for three large entries. -/
def OpenCaseSeveralLargeEntries : Prop :=
  ∀ p q n c, RemainingSolidWithWrongSign p q n c → ∑ l, c l < 1 → ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    let e := entry q c
    e j i < 1 → e k i < 1 → e k j < 1 → (1 ≤ e i j ∧ 1 ≤ e i k ∨ 1 ≤ e i j ∧ 1 ≤ e j k ∨ 1 ≤ e i k ∧ 1 ≤ e j k) →
    (1 ≤ e i j → c j * (e j k - e i k * (1 - e j i)) ≤ e i j * (1 - e j i) * (1 - c i - c k)) →
    (1 ≤ e i j → 1 ≤ e j k → e i k < 1 → e i j * (1 - e k i) + e i k * e k j < e k j) →
    (1 ≤ e i j → 1 ≤ e j k → 1 ≤ e i k → e k j * (e j i + e j k - e i k) < e i j * (1 - e k i)) →
    IsRupert (tipAndTwoTriangles p q)

/-- **Open. A wrong sign, the sum of the piercing numbers is less than `1`, all entries are less than `1`, and a coordinate from the tip is not.** -/
def OpenCaseLargeCoordinate : Prop :=
  ∀ p q n c, RemainingSolidWithWrongSign p q n c → ∑ l, c l < 1 → (∀ i l, i ≠ l → entry q c i l < 1) → ∀ i j, i ≠ j → 1 ≤ q i j → IsRupert (tipAndTwoTriangles p q)

/-! ## A wrong sign, and all coordinates are less than one -/

/-- **Short facts for exactly one wrong sign `n i j ≤ 0`.** The numbers `h l` are the products of `p l` with the normal of the face `A 0`, `A 1`, `A 2`. The near side is `h j ≤ h k`, the far
side is `h k ≤ h j`. The products are those of the three vectors `A k - p i`, `A i - p j`, `A j - p k`. -/
structure FactsForOneWrongSign (p A : Fin 3 → ℝ³) (q n : Fin 3 → Fin 3 → ℝ) (h : Fin 3 → ℝ) (i j k : Fin 3) : Prop where
  near_product : h j ≤ h k → ⟪A k - p i, A i - p j⟫ ≤ 0
  near_other_products : h j ≤ h k → 0 < ⟪A k - p i, A j - p k⟫ ∨ 0 < ⟪A j - p k, A i - p j⟫
  near_coordinates : h j ≤ h k → (1 - q i j) * (1 - q j i) ≤ q i i * q j j
  /-- On the near side, the sign is a tie (`OneWrongSignOnNearSideLocally`). -/
  near_tie : h j ≤ h k → n i j = 0
  far_products : h k ≤ h j → q i k * q j i ≤ q i i * q j k → 0 < ⟪A k - p i, A i - p j⟫ ∨ 0 < ⟪A j - p k, A k - p i⟫

/-- **Open. All coordinates are less than `1`, the sum of the piercing numbers is less than `1`, and exactly one sign is wrong.** Two parts are left: the tie `n i j = 0` on the
near side, and the far side. -/
def OpenCaseOneWrongSign : Prop :=
  ∀ p q n c, RemainingSolid p q n c → ∑ l, c l < 1 → (∀ i l, i ≠ l → q i l < 1) → ∀ i j k, i ≠ j → j ≠ k → i ≠ k → n i j ≤ 0 →
    (∀ l m, l ≠ m → (l, m) ≠ (i, j) → 0 < n l m) →
    ∀ h : Fin 3 → ℝ, (∀ l, h l < 1 ∧ ∑ m, h m * q l m = 1) → FactsForOneWrongSign p (fun l => ∑ m, q l m • p m) q n h i j k → IsRupert (tipAndTwoTriangles p q)

/-- **Open. All coordinates are less than `1`, the sum of the piercing numbers is less than `1`, and at least two signs are wrong.** -/
def OpenCaseSeveralWrongSigns : Prop :=
  ∀ p q n c, RemainingSolid p q n c → ∑ l, c l < 1 → (∀ i l, i ≠ l → q i l < 1) → ∀ i j k l, i ≠ j → k ≠ l → (i, j) ≠ (k, l) → n i j ≤ 0 → n k l ≤ 0 →
    IsRupert (tipAndTwoTriangles p q)

/-! ## The theorem -/

/-- **The ten open cases.** None of them is proved. -/
structure TenOpenCases : Prop where
  equalLengths : OpenCaseEqualLengths
  unequalLengths : OpenCaseUnequalLengths
  lowTip : OpenCaseLowTip
  negativeTip : OpenCaseNegativeTip
  commonDirection : OpenCaseCommonDirection
  oneLargeEntry : OpenCaseOneLargeEntry
  severalLargeEntries : OpenCaseSeveralLargeEntries
  largeCoordinate : OpenCaseLargeCoordinate
  oneWrongSign : OpenCaseOneWrongSign
  severalWrongSigns : OpenCaseSeveralWrongSigns

/-- **Open. The family of the Septopert is the only family of Noperts with at most seven vertices.** -/
def SeptopertFamilyIsUnique : Prop :=
  ∀ V : Finset ℝ³, V.card ≤ 7 → IsNopert V → IsSimilarToAThreefoldSolid V

/-- **The uniqueness follows from the ten open cases, and it implies them.** So no case asks for too much: If one of them is false, then there is a Nopert with seven vertices outside the family.

Why: By `SevenVertexNopertIsACappedOctahedron` the solid is an octahedron with one capped face. If no sign is wrong, then there is a right-angled point, and the position of the tip gives the first
four cases. Otherwise the cases are divided by the sum of the piercing numbers, by the entries that are at least `1`, and by the number of wrong signs. A pair and a cycle of large entries are
excluded by proved theorems. For the converse, a solid in one of the cases is not in the family. -/
def SeptopertFamilyIsUniqueFromTenCases : Prop := TenOpenCases ↔ SeptopertFamilyIsUnique

/-- **In the case of the low tip, local passages are not enough.** There is a solid with all properties of `OpenCaseLowTip` that is not locally Rupert. It is the example of
`Strict7SeptHasOnlyGlobalPassages`, and it is Rupert. -/
def LowTipNeedsGlobalPassages : Prop :=
  ∃ p q n c P t, RemainingSolidWithoutWrongSign p q n c P t ∧ (∀ l, 0 ≤ t l) ∧ t ≠ 0 ∧ IsRupert (tipAndTwoTriangles p q) ∧ ¬ IsLocallyRupert (tipAndTwoTriangles p q)

end TenOpenCases

end MinimalityExtra
