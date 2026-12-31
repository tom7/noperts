module

public import MinimalityExtra
public import MinimalityExtra.AnglesOfABipyramid
public import MinimalityExtra.ApexEdgeHeights
public import MinimalityExtra.ApexEdgeRowsWithASelectedLabel
public import MinimalityExtra.BipyramidShortEdge
public import MinimalityExtra.BipyramidShortEdgeSharp
public import MinimalityExtra.BipyramidSqueezedByTwoLabels
public import MinimalityExtra.BipyramidSweepFaces
public import MinimalityExtra.BipyramidWithABoundedApexEdge
public import MinimalityExtra.BipyramidWithAFacePlaneSlope
public import MinimalityExtra.BipyramidWithAFarViewAlongAnApexEdge
public import MinimalityExtra.BipyramidWithAShortPentagonCancellation
public import MinimalityExtra.BipyramidWithATranslatedView
public import MinimalityExtra.BipyramidWithApexEdgeHeights
public import MinimalityExtra.BipyramidWithHeightsAtBothApexEdges
public import MinimalityExtra.BipyramidWithTheApexEdgeHeightsAndTwoViews
public import MinimalityExtra.BipyramidWithTwoLimitViewsAndASquare
public import MinimalityExtra.BipyramidWithViewsInAFacePlane
public import MinimalityExtra.CentersOfABipyramid
public import MinimalityExtra.EarlyWall
public import MinimalityExtra.EdgeShadowRules
public import MinimalityExtra.EdgeViewOfABipyramid
public import MinimalityExtra.FiveWrongOrders
public import MinimalityExtra.FiveWrongOrdersChart
public import MinimalityExtra.FourWalls
public import MinimalityExtra.LabelWithoutThreeQuadrilaterals
public import MinimalityExtra.OneBalancedVertex
public import MinimalityExtra.OneLabel
public import MinimalityExtra.OneLabelViews
public import MinimalityExtra.OutlineOverASide
public import MinimalityExtra.OutlineWithOneApex
public import MinimalityExtra.PairsOfQuadrilateralViews
public import MinimalityExtra.ParallelFacesReduction
public import MinimalityExtra.PentagonAlongAnApexEdge
public import MinimalityExtra.PlaneThroughTwoEdges
public import MinimalityExtra.QuadOutline
public import MinimalityExtra.RowsOfABipyramidOutline
public import MinimalityExtra.SectionOfABipyramid
public import MinimalityExtra.SelectedLabel
public import MinimalityExtra.SelectedLabelSmall
public import MinimalityExtra.SelectedLabelWithoutAnOutline
public import MinimalityExtra.SideParallelToTwoFaces
public import MinimalityExtra.SideParallelToTwoFacesSmall
public import MinimalityExtra.SmallCoefficientAtAnApexEdge
public import MinimalityExtra.StoppedWall
public import MinimalityExtra.StoppedWallShape
public import MinimalityExtra.ThreeBalancedParallelFaces
public import MinimalityExtra.ThreeBalancedVertices
public import MinimalityExtra.ThreeViewsBeyondABound
public import MinimalityExtra.ThreeViewsOfABipyramid
public import MinimalityExtra.ThreeWalls
public import MinimalityExtra.TiedSides
public import MinimalityExtra.TiltedViews
public import MinimalityExtra.TreeAtAnApexEdge
public import MinimalityExtra.TricappedSideTurn
public import MinimalityExtra.TricappedViews
public import MinimalityExtra.TwoMirrorLabels
public import MinimalityExtra.TwoOutlinesAtAnEdge
public import MinimalityExtra.TwoParallelFaces
public import MinimalityExtra.TwoViewsOnALine
public import MinimalityExtra.TwoWideAngles
public import MinimalityExtra.ViewAlongAnApexEdge
public import MinimalityExtra.ViewAlongAnEdgeToTheOtherApex
public import MinimalityExtra.ViewPushedAlongTheApexDirection
public import MinimalityExtra.PentagonalBipyramid.EdgeWithATie
public import MinimalityExtra.PentagonalBipyramid.ThreeViewsAtTheCorners
public import MinimalityExtra.PentagonalBipyramid.CornerNumbers

/-!
# The cases of a bipyramid over a pentagon

`settled_of_main`: every solid with the strict faces of a bipyramid over a pentagon is Rupert, or has a property `Q`, if this holds for the solids of the
main class (`MainClass`): a label at the balanced vertex `0`, whose neighbors `1` and `4` are both centers. All other solids have a passage near the trivial position.

The ring is `0 1 2 3 4`, the apexes are `5` and `6`. `U i`, `V i` are outer normals of the faces at the side `i, i+1` with `5` and with `6`. All statements are for a fixed
numbering; the proof uses the 20 numberings.

- `Nums`, `Nums.Ring`, `Nums.Label`: the numbers of a solid of the main class, with the label at the vertex `3`. `numbers`: they exist.
- `noAcross`, `noTilted`, `noOne`, `noTwo`, `noThree`: many regions of these numbers have a passage near the trivial position. Each one uses one theorem of `MinimalityExtra`.
- `JLeaf`: the statement about one case of the main class. `JLeafAT`: with alternative A, and the solid is in none of these regions.
- `three`: a solid with a vertex that is not balanced. The selected label, in the nine numbers of `SelectedLabel.Label`, is treated in the chart of `ThreeBalancedVertices`.
- `Ties`, `FiveTies`, `five`: ties, and solids with five balanced vertices.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.PentagonalBipyramid

open MinimalityExtra
open MinimalityExtra.CentersOfABipyramid (Bal Cen Lab ρ τ ρ_inj τ_inj cen_of rot rot_inj two_neighbors)
open MinimalityExtra.FiveWrongOrders (Loc Five μ μ_inj Left Out)
open MinimalityExtra.EdgeViewOfABipyramid (rename)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {Q : Finset ℝ³ → Prop}

/-! ## Words -/

/-- The strict ten faces, with outer normals. -/
structure Sol (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop where
  hU : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} (U i)
  hV : ∀ i : Fin 5, IsOuterNormal x {Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} (V i)

/-- `0` is balanced: the plane of `0 5 6` has `1`, `2` strictly on one side and `4`, `3` strictly on one side. -/
def Bal0 (x : Fin 7 → ℝ³) : Prop :=
  0 < det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) ∧
  0 < det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0)

/-- `k` is balanced. -/
def Balanced (x : Fin 7 → ℝ³) (k : Fin 5) : Prop := Bal0 fun i => x (rot k i)

/-- `k` is a center: some view has the outline `k-1, 5, k+1, 6`. -/
def Center (x : Fin 7 → ℝ³) (k : Fin 5) : Prop := ∃ u, HasOutline x u ![Fin.castAdd 2 (k - 1), 5, Fin.castAdd 2 (k + 1), 6]

/-- A sign at `0` is strictly wrong. -/
def Wrong0 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  ⟪V 0, x 2 - x 3⟫ < 0 ∨ ⟪U 0, x 2 - x 3⟫ < 0 ∨ 0 < ⟪V 4, x 2 - x 3⟫ ∨ 0 < ⟪U 4, x 2 - x 3⟫

/-- A tie at `0`: no sign is strictly wrong, and some sign is zero. -/
def Tie0 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  ¬ Wrong0 x U V ∧ (⟪V 0, x 2 - x 3⟫ = 0 ∨ ⟪U 0, x 2 - x 3⟫ = 0 ∨ ⟪V 4, x 2 - x 3⟫ = 0 ∨ ⟪U 4, x 2 - x 3⟫ = 0)

/-- A label view at `0`, in one of its four forms: `r (6 - 0) - (1 - 0)` in the plane of `016`, with `235` seen from the side, `236`
hidden, `346` and `045` visible. -/
def View0 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := Lab (U 2) (V 2) (V 3) (U 4) (x 6 - x 0) (x 1 - x 0)

/-- A label at `0`: a label view, and the sign of the face `016` that contains it is strictly wrong. -/
def Label0 (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := ⟪V 0, x 2 - x 3⟫ < 0 ∧ View0 x U V

/-! ## Two mirror labels: the tests -/

/-- The numbers of one label frame, with the inequalities of the theorem about two mirror labels. -/
def MFrame (x : Fin 7 → ℝ³) : Prop := ∃ a b m i d f J c k s1 : ℝ,
  x 5 - x 3 = a • (x 2 - x 3) + b • (x 4 - x 3) - m • (x 6 - x 3) ∧
  x 0 - x 3 = J • (x 5 - x 3) + c • (x 4 - x 3) + k • (x 6 - x 3) ∧
  x 1 - x 3 = i • (x 5 - x 3) - d • (x 4 - x 3) + f • (x 6 - x 3) ∧
  s1 * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧
  0 < c ∧ 0 < d ∧ i < J ∧ J < 1 ∧ 0 < s1 ∧ b * s1 < m ∧ (a - 1) * f ≤ (1 - i) * m ∧ i * (m - a + 1) ≤ f - 1 + i ∧ d + 1 < i + f

/-- The other numbering of a mirror pair of labels. -/
def mir : Fin 7 → Fin 7 := ![3, 2, 1, 0, 4, 6, 5]

/-- A mirror pair of labels, at `3` and at `0`, with the signs of the theorem about two mirror labels. -/
def MPair (x : Fin 7 → ℝ³) : Prop := MFrame x ∧ MFrame fun i => x (mir i)

/-! ## Words of the pieces -/

/-- No balanced vertex has two centers as neighbors. -/
def NN (x : Fin 7 → ℝ³) : Prop := ∀ k, Balanced x k → ¬ (Center x (k - 1) ∧ Center x (k + 1))

/-- Five balanced vertices, and the centers are `0` and `1`. -/
structure FiveTwo (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop extends Five x U V where
  centers : ∀ j, Center x j ↔ j = 0 ∨ j = 1

/-- The label at the center `1` that counts: `r (5 - 1) - (2 - 1)` in the plane of `125`. -/
abbrev In := FiveWrongOrders.In

/-! ## The main class in numbers

The label is moved to the vertex `3`, as in the theorems of `MinimalityExtra`. With `p`, `e`, `g` the vectors from `3` to `5`, `4`, `6`:
`p = a (2 - 3) + b e - m g`, `0 - 3 = J p + c e + k g`, `1 - 3 = i p - d e + f g`. -/

/-- The nine numbers of the shape, the numbers `H`, `s0` of the face `016` and `s1` of the face `015`. -/
structure Nums where
  (a b m i d f J c k H s0 s1 : ℝ)

/-- What the faces, the balance of `3` and the label at `3` say about the numbers. -/
structure Nums.Label (N : Nums) : Prop where
  a0 : 0 < N.a
  b0 : 0 < N.b
  m0 : 0 < N.m
  i0 : 0 < N.i
  d0 : 0 < N.d
  f0 : 0 < N.f
  c0 : 0 < N.c
  k0 : 0 < N.k
  iJ : N.i < N.J
  J1 : N.J < 1
  e1 : N.J * N.H + N.c * N.s0 + N.k = 1
  e2 : N.i * N.H - N.d * N.s0 + N.f = 1
  es : N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) = (1 - N.J) * N.f - (1 - N.i) * N.k
  s10 : 0 < N.s1
  s01 : N.s1 < N.s0
  s11 : N.s1 < 1
  R1 : 1 - N.J < N.c * N.s1 + N.k
  mb : N.b * N.s1 < N.m
  v1 : 1 - N.f - N.i * (N.a - N.m) < (N.i * N.b - N.d) * N.s1
  di : N.d < N.i * N.b
  L0 : N.d * N.m < N.b * N.f

/-- The ten faces and the three equations (`StoppedWall.Ring`). -/
abbrev Nums.Ring (N : Nums) (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop := StoppedWall.Ring y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k

/-- Alternative A: `045`, `046` are hidden in the view from `3` to `2`, `016` is not, and `3` is narrow. -/
def Nums.AltA (N : Nums) : Prop :=
  (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0 ∧ 1 - N.c - N.k + N.J * (N.m - N.b) < 0 ∧ N.b * N.s0 ≤ N.H + N.m ∧ N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m)

/-- Alternative B: `045`, `046` are not hidden in the view from `3` to `2`, and `3` is narrow. -/
def Nums.AltB (N : Nums) : Prop :=
  0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) ∧ 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b) ∧ N.m < N.a - 1 + N.b

/-- `K`: its sign is the sign of `125` in the view from `3` to `6`. -/
def Nums.K (N : Nums) : ℝ := N.b * (1 - N.i) - N.d * (N.a - 1)

/-- There is no `s` as in `BipyramidWithAViewPushedAlongTheApexDirectionIsLocallyRupert`. -/
def Nums.NoPushed (N : Nums) : Prop := ∀ F I G M s : ℝ, N.k * F = 1 - N.J - N.c → N.J * I = 1 - N.c - N.k → G * (N.b * N.f - N.d * N.m) = N.K →
  M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) → 1 + s * F ≤ 0 → I + s ≤ 0 → 0 ≤ N.H + s → 0 ≤ M + s → 0 ≤ 1 + s * G → False

/-- Every image of the points under a linear bijection is Rupert. The passage may be far from the trivial position, so this is weaker
than `Loc`. It is all that a proof that these solids are no noperts needs. -/
def Rup (y : Fin 7 → ℝ³) : Prop := ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsRupert (Finset.univ.image fun j => A (y j))

theorem Loc.rup {y : Fin 7 → ℝ³} (h : Loc y) : Rup y := fun A => (h A).isRupert

/-- Every image of the points under a linear bijection is Rupert, or has the property `Q`. -/
def Settled (Q : Finset ℝ³ → Prop) (y : Fin 7 → ℝ³) : Prop :=
  ∀ A : ℝ³ ≃ₗ[ℝ] ℝ³, IsRupert (Finset.univ.image fun j => A (y j)) ∨ Q (Finset.univ.image fun j => A (y j))

theorem Rup.settled {Q : Finset ℝ³ → Prop} {y : Fin 7 → ℝ³} (h : Rup y) : Settled Q y := fun A => .inl (h A)

theorem image_perm {y : Fin 7 → ℝ³} {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    (Finset.univ.image fun j => A (y (σ j))) = Finset.univ.image fun j => A (y j) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, h⟩ => ⟨σ j, h⟩, fun ⟨j, h⟩ => let ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hσ j; ⟨i, by rw [hi]; exact h⟩⟩

theorem Settled.of_comp {Q : Finset ℝ³ → Prop} {y : Fin 7 → ℝ³} {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) (h : Settled Q fun i => y (σ i)) : Settled Q y :=
  fun A => image_perm hσ A ▸ h A

/-- One case of the main class: all solids with a label at `3` whose numbers satisfy `P` are Rupert. The passage may be near the trivial position or far from it. -/
def JLeaf (P : Nums → Prop) : Prop := ∀ (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (N : Nums), N.Ring y U V → N.Label → P N → Rup y

/-- A case with alternative A: moreover there is no pushed view. -/
def JLeafA (P : Nums → Prop) : Prop := JLeaf fun N => N.NoPushed ∧ P N

/-- There is no `t` as in `BipyramidWithAQuadrilateralViewInAFacePlaneIsLocallyRupert`. -/
def Nums.NoAcross (N : Nums) : Prop := ∀ F I G M t : ℝ, N.k * F = 1 - N.J - N.c → N.J * I = 1 - N.c - N.k → G * (N.b * N.f - N.d * N.m) = N.K →
  M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) → N.m * G < N.a - 1 → M + N.m < N.a → N.f < 1 - N.i + N.d →
  N.b * (N.J + N.c + N.k - 1) < N.c * (N.a - 1 + N.b - N.m) → 0 < t → t ≤ 1 → t < N.b →
  1 - t + F * (t * (N.m / N.b)) < 0 → I + t * (N.m / N.b - 1) < 0 → 0 < N.H + t * (N.m / N.b - N.s0) → 0 < (N.b - t) * M + t * N.a →
  1 - N.J ≤ N.k → N.k ≤ 1 + N.J * (t * (N.m / N.b)) → False

/-- There is no `z` as in `BipyramidWithAViewTiltedFromARingEdgeIsLocallyRupert`. -/
def Nums.NoTilted (N : Nums) : Prop := ∀ G M z : ℝ, G * (N.b * N.f - N.d * N.m) = N.K → M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) →
  N.m * G < N.a - 1 → M + N.m < N.a → N.f < 1 - N.i + N.d → 0 < N.K → 0 ≤ z → (N.m * G + 1 - N.a) / N.b + G * z ≤ 0 →
  (M + N.m - N.a) / N.b + z ≤ 0 → 0 ≤ 1 + (1 - N.J - N.c) / N.k * z →
  ((1 - N.i + N.d) * N.s0 + z * (1 - N.i)) * (N.m - N.b * N.s1) + z * N.d * N.s1 * (N.a - 1) < N.f * (N.s1 + z) * (N.a - 1) → False

theorem noAcross {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) : N.NoAcross :=
  fun F I G M t hF hI hG hM un vn fd front t0 t1 tb sF sI sH sN k1 k2 => h <|
    bipyramidWithAQuadrilateralViewInAFacePlaneIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 F I G M t
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10.le
      hF hI hG hM un vn fd front t0 t1 tb sF sI sH sN k1 k2

theorem noTilted {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) : N.NoTilted :=
  fun G M z hG hM un vn fd K0 z0 zu zv zF test => h <|
    bipyramidWithAViewTiltedFromARingEdgeIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 G M z
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10 L.mb
      hG hM un vn fd K0 z0 zu zv zF test

/-! ### Three regions of the main class, one theorem of `MinimalityExtra` each -/

/-- The values of a normal at two points of its face, from the origin `x 3`. -/
theorem face_eq {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∈ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ = ⟪n, x j - x 3⟫ := by
  rw [inner_sub_right, inner_sub_right, (h j hj i).1 hi]

theorem face_lt {t : Finset (Fin 7)} {n : ℝ³} (h : IsOuterNormal x t n) (i j : Fin 7) (hi : i ∉ t := by decide) (hj : j ∈ t := by decide) :
    ⟪n, x i - x 3⟫ < ⟪n, x j - x 3⟫ := by
  rw [inner_sub_right, inner_sub_right]; linarith [(h j hj i).2 hi]

/-- The face `046` and the face `045` give the same: `1 < J + c + k`. -/
theorem Nums.Label.big {N : Nums} (L : N.Label) : 1 < N.J + N.c + N.k := by
  linarith [L.R1, mul_pos L.c0 (sub_pos.2 L.s11)]

/-- `x 4 = s1 (x 6)` and `(1 - J) (x 5) = (c s1 + k) (x 6)` for the normal of `015`; so `6` is in front of `4`. -/
theorem front015 {N : Nums} (R : N.Ring x U V) (L : N.Label) : 0 < ⟪U 0, x 6 - x 3⟫ - ⟪U 0, x 4 - x 3⟫ := by
  have e := R.ev (U 0)
  have v0 : 0 < ⟪U 0, x 5 - x 3⟫ := by simpa using face_lt R.a0 3 5
  rw [face_eq R.a0 0 5, face_eq R.a0 1 5] at e
  have D : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos L.c0 (by linarith [L.iJ, L.J1])) (mul_pos L.d0 (sub_pos.2 L.J1))
  have e1 : ⟪U 0, x 4 - x 3⟫ = N.s1 * ⟪U 0, x 6 - x 3⟫ := mul_right_cancel₀ D.ne' (by
    linear_combination (1 - N.J) * e.2.2 - (1 - N.i) * e.2.1 - ⟪U 0, x 6 - x 3⟫ * L.es)
  have g0 : 0 < ⟪U 0, x 6 - x 3⟫ := by
    refine pos_of_mul_pos_right (a := N.c * N.s1 + N.k) ?_ (add_pos (mul_pos L.c0 L.s10) L.k0).le
    have : (N.c * N.s1 + N.k) * ⟪U 0, x 6 - x 3⟫ = (1 - N.J) * ⟪U 0, x 5 - x 3⟫ := by linear_combination -e.2.1 - N.c * e1
    exact this ▸ mul_pos (sub_pos.2 L.J1) v0
  rw [e1]; linarith [mul_pos (sub_pos.2 L.s11) g0]

/-- **L2.** `b < m`: The edge from `4` to `6`, and the plane of `0`, `5`, `6`. -/
theorem J_neighbor {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.b < N.m) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 6, 5]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![V 4, V 3, 0, 0, 0] ![U 4, U 3, U 2, 0, U 0]
    (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a0 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 0) (x 5 - x 0) (x 4 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 3 - x 0)
    have e : ∀ A p e g : ℝ³, A = N.J • p + N.c • e + N.k • g → det3 (g - A) (p - A) (e - A) = (1 - N.J - N.c - N.k) * det3 g p e ∧
        det3 (g - A) (p - A) (0 - A) = -N.c * det3 g p e := fun A p e g h => by
      subst h
      constructor <;> · simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    have h := e (x 0 - x 3) (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) R.hA
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at h
    rw [h.1, h.2]
    linarith [mul_nonneg (mul_nonneg L.c0.le (sub_nonneg.2 L.big.le)) (mul_self_nonneg (det3 (x 6 - x 3) (x 5 - x 3) (x 4 - x 3)))]
  · change 0 < ⟪U 2, x 6 - x 4⟫
    have e := (R.ev (U 2)).1
    have g0 : ⟪U 2, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a2 6 3
    rw [face_eq R.a2 5 3, face_eq R.a2 2 3, sub_self, inner_zero_right] at e
    rw [← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), inner_sub_right]
    refine pos_of_mul_pos_right (a := N.b) ?_ L.b0.le
    linarith [mul_pos (sub_pos.2 h) (neg_pos.2 g0)]
  · change 0 < ⟪U 0, x 6 - x 4⟫
    rw [← sub_sub_sub_cancel_right (x 6) (x 4) (x 3), inner_sub_right]
    exact front015 R L

/-- **L3**, general form: `1 + d ≤ i + f`, and `2` is in front of the view from `5` to `1` as in `bipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert`. -/
theorem J_ringEdge {N : Nums} (R : N.Ring x U V) (L : N.Label) (l : 1 + N.d ≤ N.i + N.f) (h1 : (1 - N.i) * N.m < N.f * (N.a - 1))
    (h2 : 1 - N.f < N.i * (N.a - N.m)) : Loc x := by
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  refine bipyramidWithAQuadrilateralAtARingEdgeIsLocallyRupert x N.a N.b N.m N.i N.d N.f N.J N.c N.k R.hm R.hA R.hB R.pos.2.2.2.2.2.2.2
    L.a0 L.m0 J0 L.k0 L.i0 (L.iJ.trans L.J1) L.d0 (by linarith) ?_ ?_ h1 h2
  · linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 (L.iJ.trans L.J1))) (mul_pos L.d0 (sub_pos.2 L.J1)))]
  · linarith [mul_pos (L.s10.trans L.s01) (add_pos (mul_pos J0 L.d0) (mul_pos L.c0 L.i0))]

/-- **L3**: `m ≤ a - 1` and `1 + d ≤ i + f`. -/
theorem J_ringEdge' {N : Nums} (R : N.Ring x U V) (L : N.Label) (t : N.m ≤ N.a - 1) (l : 1 + N.d ≤ N.i + N.f) : Loc x := by
  have j0 : 0 < 1 - N.i := sub_pos.2 (L.iJ.trans L.J1)
  refine J_ringEdge R L l ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left t j0.le, mul_pos (show 0 < N.f - (1 - N.i) by linarith [L.d0]) (L.m0.trans_le t)]
  · linarith [mul_nonneg L.i0.le (sub_nonneg.2 t), L.d0]

/-- **L8**, general form: `1 < a`, `c + k < 1` and `b s0 < m`. For `m = b` this is `EdgeWithATie.atEdge35`. -/
theorem J_edge35 {N : Nums} (R : N.Ring x U V) (L : N.Label) (a1 : 1 < N.a) (ck : N.c + N.k < 1) (r : N.b * N.s0 < N.m) : Loc x := by
  rcases lt_or_ge N.b N.m with h | mb
  · exact J_neighbor R L h
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  refine EdgeWithATie.atEdge35 a1 J0 L.c0 L.d0 L.k0 L.m0 mb ck (by linarith [L.di]) L.L0 ?_ ?_ ?_ R.hm R.hA R.hB R.pos.2.2.2.2.2.2.2
  · linarith [mul_pos L.b0 (sub_pos.2 L.R1), mul_pos L.c0 (sub_pos.2 L.mb)]
  · have := congrArg (N.b * ·) L.es
    linarith [mul_pos (sub_pos.2 L.mb) (add_pos (mul_pos L.c0 (sub_pos.2 (L.iJ.trans L.J1))) (mul_pos L.d0 (sub_pos.2 L.J1)))]
  · have := congrArg (N.b * ·) e0
    linarith [mul_pos (sub_pos.2 r) (add_pos (mul_pos J0 L.d0) (mul_pos L.c0 L.i0))]

/-- What is left of the main class after the three regions: `m ≤ b`, and neither `J_ringEdge` nor `J_edge35` applies. -/
def Nums.NoOne (N : Nums) : Prop :=
  N.m ≤ N.b ∧ (1 + N.d ≤ N.i + N.f → (1 - N.i) * N.m < N.f * (N.a - 1) → N.i * (N.a - N.m) ≤ 1 - N.f) ∧ (1 < N.a → N.c + N.k < 1 → N.m ≤ N.b * N.s0)

theorem noOne {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) : N.NoOne :=
  ⟨not_lt.1 fun t => h (J_neighbor R L t), fun l h1 => not_lt.1 fun h2 => h (J_ringEdge R L l h1 h2), fun a1 ck => not_lt.1 fun r => h (J_edge35 R L a1 ck r)⟩

/-! ### Seven more regions of the main class, one theorem of `MinimalityExtra` each -/

theorem Nums.Label.J0 {N : Nums} (L : N.Label) : 0 < N.J := L.i0.trans L.iJ
theorem Nums.Label.i1 {N : Nums} (L : N.Label) : N.i < 1 := L.iJ.trans L.J1

/-- `R` is the value of the face `015` on `p`. -/
theorem Nums.Label.R_eq {N : Nums} (L : N.Label) {R : ℝ} (hR : (1 - N.i) * R = N.f - N.d * N.s1) : (1 - N.J) * R = N.k + N.c * N.s1 := by
  have j0 : 1 - N.i ≠ 0 := (sub_pos.2 L.i1).ne'
  refine mul_left_cancel₀ j0 ?_
  linear_combination (1 - N.J) * hR - L.es

/-- `1 < R`, as `d s1 < i + f - 1`. -/
theorem Nums.Label.T1 {N : Nums} (L : N.Label) : N.d * N.s1 < N.i + N.f - 1 := by
  refine lt_of_mul_lt_mul_left ?_ (sub_pos.2 L.J1).le
  have h := mul_pos (sub_pos.2 L.i1) (sub_pos.2 L.R1)
  linarith [L.es]

theorem Nums.Label.H1 {N : Nums} (L : N.Label) : N.H < 1 := by
  refine lt_of_mul_lt_mul_left ?_ L.J0.le
  linarith [L.e1, L.R1, mul_pos L.c0 (sub_pos.2 L.s01)]

/-- `C2` of the short edge tests is `Δ > 0`. -/
theorem Nums.Label.short {N : Nums} (L : N.Label) {R : ℝ} (hR : (1 - N.i) * R = N.f - N.d * N.s1) (Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) :
    N.b * (1 - N.J) * (R - 1) < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by
  have h := congrArg (N.b * ·) (L.R_eq hR)
  linarith

/-- The short edge `34`: `Δ > 0`, `K > 0`, the inequality (D), and the faces `045`, `046` are both hidden (then with the row of `016`) or both not hidden
in the view from `3` to `2`. -/
theorem J_shortEdge {N : Nums} (R : N.Ring x U V) (L : N.Label) (Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (K : 0 < N.K)
    (D : N.d * (N.m - N.b * N.s1) < N.b ^ 2 * N.s1 * (1 - N.i))
    (h : ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0 ∧ 1 - N.c - N.k + N.J * (N.m - N.b) < 0 ∧ N.b * N.s0 ≤ N.H + N.m) ∨
      (0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) ∧ 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b))) : Loc x := by
  have j0 : 1 - N.i ≠ 0 := (sub_pos.2 L.i1).ne'
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ j0
  unfold Nums.K at K
  refine bipyramidWithASharperShortEdgeTestIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 _
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.s10 L.mb (by linarith) hR (L.short hR Δ) ?_ D
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact .inl ⟨by linarith, by linarith, N.H, N.s0, L.e1, L.e2, h3⟩
  · exact .inr ⟨by linarith, by linarith⟩

/-- Two views on one line: `J + k ≥ 1`, `m ≤ a - 1`, `Q > 0`. (If `1 + d ≤ i + f`, this is `J_ringEdge'`.) -/
theorem J_twoViews {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : 1 ≤ N.J + N.k) (t : N.m ≤ N.a - 1)
    (Q : 0 < N.a * (N.b * N.f - N.d * N.m) + N.K * (N.b - 1 - N.m)) : Loc x := by
  rcases le_or_gt (1 + N.d) (N.i + N.f) with l | l
  · exact J_ringEdge' R L t l
  refine bipyramidWithTwoViewsOnALineIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 ?_ h t l Q
  linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]

/-- The other vertices against the plane of `0`, `5`, `6`. -/
theorem planeA {J c k i d f a b m : ℝ} (a0 : a ≠ 0) {A B C p e g : ℝ³} (hm : p = a • C + b • e - m • g) (hA : A = J • p + c • e + k • g) (hB : B = i • p - d • e + f • g) :
    det3 (p - A) (g - A) (B - A) = (c * (1 - i - f) - d * (J + k - 1)) * det3 p e g ∧
    a * det3 (p - A) (g - A) (C - A) = (c * (a - 1 - m) - b * (J + k - 1)) * det3 p e g ∧
    det3 (p - A) (g - A) (0 - A) = c * det3 p e g ∧ det3 (p - A) (g - A) (e - A) = (J + c + k - 1) * det3 p e g := by
  have hC : C = a⁻¹ • (p - b • e + m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
  clear hm
  subst hC hA hB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> field_simp <;> ring

theorem planeA' {N : Nums} (R : N.Ring x U V) (L : N.Label) :
    det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) = (N.c * (1 - N.i - N.f) - N.d * (N.J + N.k - 1)) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ∧
    N.a * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) = (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ∧
    det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) = N.c * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ∧
    det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) = (N.J + N.c + N.k - 1) * det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) := by
  have h := planeA L.a0.ne' R.hm R.hA R.hB
  simpa only [sub_sub_sub_cancel_right, zero_sub, neg_sub] using h

/-- `1` is always on the side of the plane of `0`, `5`, `6` which does not contain `3` and `4`. -/
theorem Nums.Label.o1 {N : Nums} (L : N.Label) : N.c * (1 - N.i - N.f) - N.d * (N.J + N.k - 1) < 0 := by
  linarith [mul_pos (sub_pos.2 L.H1) (add_pos (mul_pos L.c0 L.i0) (mul_pos L.d0 L.J0)), congrArg (N.c * ·) L.e2, congrArg (N.d * ·) L.e1]

/-- The values of the face `015`. -/
theorem vals015 {N : Nums} (R : N.Ring x U V) (L : N.Label) : 0 < ⟪U 0, x 6 - x 3⟫ ∧ ⟪U 0, x 4 - x 3⟫ = N.s1 * ⟪U 0, x 6 - x 3⟫ ∧ 0 < ⟪U 0, x 5 - x 3⟫ := by
  have e := R.ev (U 0)
  have v0 : 0 < ⟪U 0, x 5 - x 3⟫ := by simpa using face_lt R.a0 3 5
  rw [face_eq R.a0 0 5, face_eq R.a0 1 5] at e
  have D : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1))
  have e1 : ⟪U 0, x 4 - x 3⟫ = N.s1 * ⟪U 0, x 6 - x 3⟫ := mul_right_cancel₀ D.ne' (by
    linear_combination (1 - N.J) * e.2.2 - (1 - N.i) * e.2.1 - ⟪U 0, x 6 - x 3⟫ * L.es)
  refine ⟨?_, e1, v0⟩
  refine pos_of_mul_pos_right (a := N.c * N.s1 + N.k) ?_ (add_pos (mul_pos L.c0 L.s10) L.k0).le
  have : (N.c * N.s1 + N.k) * ⟪U 0, x 6 - x 3⟫ = (1 - N.J) * ⟪U 0, x 5 - x 3⟫ := by linear_combination -e.2.1 - N.c * e1
  exact this ▸ mul_pos (sub_pos.2 L.J1) v0

/-- The values of the face `016`. -/
theorem vals016 {N : Nums} (R : N.Ring x U V) (L : N.Label) : 0 < ⟪V 0, x 6 - x 3⟫ ∧ ⟪V 0, x 4 - x 3⟫ = N.s0 * ⟪V 0, x 6 - x 3⟫ ∧ ⟪V 0, x 5 - x 3⟫ = N.H * ⟪V 0, x 6 - x 3⟫ := by
  have e := R.ev (V 0)
  have v0 : 0 < ⟪V 0, x 6 - x 3⟫ := by simpa using face_lt R.b0 3 6
  rw [face_eq R.b0 0 6, face_eq R.b0 1 6] at e
  have D : N.J * N.d + N.c * N.i ≠ 0 := (add_pos (mul_pos L.J0 L.d0) (mul_pos L.c0 L.i0)).ne'
  refine ⟨v0, mul_right_cancel₀ D ?_, mul_right_cancel₀ D ?_⟩
  · linear_combination N.J * e.2.2 - N.i * e.2.1 + ⟪V 0, x 6 - x 3⟫ * (N.J * L.e2 - N.i * L.e1)
  · linear_combination -N.d * e.2.1 - N.c * e.2.2 - ⟪V 0, x 6 - x 3⟫ * (N.d * L.e1 + N.c * L.e2)

/-- The values of `045`. -/
theorem vals045 {N : Nums} (R : N.Ring x U V) : 0 < ⟪U 4, x 5 - x 3⟫ ∧ ⟪U 4, x 4 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ ∧ N.k * ⟪U 4, x 6 - x 3⟫ = (1 - N.J - N.c) * ⟪U 4, x 5 - x 3⟫ := by
  have e := (R.ev (U 4)).2.1
  rw [face_eq R.a4 0 5, face_eq R.a4 4 5] at e
  exact ⟨by simpa using face_lt R.a4 3 5, face_eq R.a4 4 5, by linear_combination -e⟩

/-- The values of `046`. -/
theorem vals046 {N : Nums} (R : N.Ring x U V) : 0 < ⟪V 4, x 6 - x 3⟫ ∧ ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ ∧ N.J * ⟪V 4, x 5 - x 3⟫ = (1 - N.c - N.k) * ⟪V 4, x 6 - x 3⟫ := by
  have e := (R.ev (V 4)).2.1
  rw [face_eq R.b4 0 6, face_eq R.b4 4 6] at e
  exact ⟨by simpa using face_lt R.b4 3 6, face_eq R.b4 4 6, by linear_combination -e⟩

/-- The side `23` across the plane of `0`, `5`, `6`: `Δ ≤ 0`, and in the view from `3` to `2` the faces `045`, `046` are hidden and `016` is visible. -/
theorem J_sideAcross {N : Nums} (R : N.Ring x U V) (L : N.Label) (Δ : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1))
    (h1 : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (h2 : 1 - N.c - N.k + N.J * (N.m - N.b) < 0) (h3 : N.b * N.s0 < N.H + N.m) : Loc x := by
  refine bipyramidWithASideAcrossAPlaneIsLocallyRupert x U V R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 ?_ ?_ ?_ ?_ ?_
  · obtain ⟨g0, e1, p0⟩ := vals015 R L
    have e := (R.ev (U 0)).1
    refine pos_of_mul_pos_right (a := N.a) ?_ L.a0.le
    rw [e1] at e
    linarith [mul_pos (sub_pos.2 L.mb) g0]
  · obtain ⟨g0, e1, e2⟩ := vals016 R L
    have e := (R.ev (V 0)).1
    refine pos_of_mul_pos_right (a := N.a) ?_ L.a0.le
    rw [e1, e2] at e
    linarith [mul_pos (sub_pos.2 h3) g0]
  · obtain ⟨p0, e1, e2⟩ := vals045 R
    have e := (R.ev (U 4)).1
    refine neg_of_mul_neg_right (a := N.k * N.a) ?_ (mul_pos L.k0 L.a0).le
    rw [e1] at e
    have := mul_neg_of_neg_of_pos h1 p0
    linarith [congrArg (N.k * ·) e, congrArg (N.m * ·) e2]
  · obtain ⟨p0, e1, e2⟩ := vals046 R
    have e := (R.ev (V 4)).1
    refine neg_of_mul_neg_right (a := N.J * N.a) ?_ (mul_pos L.J0 L.a0).le
    rw [e1] at e
    have := mul_neg_of_neg_of_pos h2 p0
    linarith [congrArg (N.J * ·) e]
  · obtain ⟨-, h2, h3, -⟩ := planeA' R L
    refine nonpos_of_mul_nonpos_right (a := N.a) ?_ L.a0
    rw [← mul_assoc, h2, h3]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 Δ) L.c0.le) (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))]

/-- The edge `12` at a wide angle: `Δ ≥ 0` and `a (i + f - d) + b ≤ 1 + m`. -/
theorem J_wideAngle {N : Nums} (R : N.Ring x U V) (L : N.Label) (Δ : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m))
    (h : N.a * (N.i + N.f - N.d) + N.b ≤ 1 + N.m) : Loc x := by
  refine bipyramidWithAnEdgeAtAWideAngleIsLocallyRupert x U V R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 ?_ ?_
  · change det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) ≤ 0
    obtain ⟨h1, h2, -, -⟩ := planeA' R L
    refine nonpos_of_mul_nonpos_right (a := N.a) ?_ L.a0
    rw [mul_left_comm, h1, h2]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 Δ) (neg_pos.2 L.o1).le) (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))]
  · have key : ∀ {B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g →
        N.a * det3 (p - g) (B - C) (e - g) = (1 + N.m - N.b - N.a * (N.i + N.f - N.d)) * det3 p e g ∧
        N.a * det3 (p - g) (B - C) (B - g) = (N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a)) * det3 p e g := fun {B C p e g} hm hB => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by have := L.a0.ne'; rw [hm]; match_scalars <;> field_simp <;> ring
      have := L.a0.ne'
      clear hm
      subst hC hB
      constructor <;> simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> ring
    have := key R.hm R.hB
    simp only [sub_sub_sub_cancel_right] at this
    obtain ⟨h1, h2⟩ := this
    have q : 0 ≤ N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a) := by
      have T := L.T1
      refine (pos_of_mul_pos_right (a := N.i) ?_ L.i0.le).le
      linarith [mul_pos L.d0 (sub_pos.2 L.v1), mul_pos (sub_pos.2 L.di) (sub_pos.2 T)]
    refine nonneg_of_mul_nonneg_right (a := N.a * N.a) ?_ (mul_pos L.a0 L.a0)
    rw [mul_mul_mul_comm, h1, h2]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) q) (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))]

/-- The edge `45`: `b < 1` and `s0 < H`. -/
theorem J_apexEdge45 {N : Nums} (R : N.Ring x U V) (L : N.Label) (b1 : N.b < 1) (h : N.s0 < N.H) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![0, 4, 3, 2, 1, 5, 6]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![U 4, U 3, 0, 0, 0] ![V 4, V 3, V 2, 0, V 0]
    (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b0 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 5 - x 0) (x 6 - x 0) (x 4 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0)
    obtain ⟨-, -, h3, h4⟩ := planeA' R L
    rw [h3, h4]
    linarith [mul_nonneg (mul_nonneg L.c0.le (sub_nonneg.2 L.big.le)) (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))]
  · change 0 < ⟪V 2, x 5 - x 4⟫
    have e := (R.ev (V 2)).1
    have g0 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
    rw [face_eq R.b2 6 3, face_eq R.b2 2 3, sub_self, inner_zero_right] at e
    rw [← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), inner_sub_right]
    linarith [mul_pos (sub_pos.2 b1) (neg_pos.2 g0)]
  · change 0 < ⟪V 0, x 5 - x 4⟫
    obtain ⟨g0, e1, e2⟩ := vals016 R L
    rw [← sub_sub_sub_cancel_right (x 5) (x 4) (x 3), inner_sub_right, e1, e2]
    linarith [mul_pos (sub_pos.2 h) g0]

/-- The edge `16`: `Δ ≤ 0`, `b + d m < b f`, `k (i - d) < (1 - J - c) (1 - f)`. -/
theorem J_apexEdge16 {N : Nums} (R : N.Ring x U V) (L : N.Label) (Δ : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1)) (h1 : N.b + N.d * N.m < N.b * N.f)
    (h2 : N.k * (N.i - N.d) < (1 - N.J - N.c) * (1 - N.f)) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 6, 5]
  have hσ : Function.Injective σ := by decide
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![V 0, V 1, 0, 0, 0] ![U 0, U 1, U 2, 0, U 4]
    (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a4 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0)
    have sw : ∀ p g v : ℝ³, det3 g p v = -det3 p g v := fun p g v => by simp only [det3]; ring
    obtain ⟨h1, h2, -, -⟩ := planeA' R L
    refine nonneg_of_mul_nonneg_right (a := N.a) ?_ L.a0
    rw [sw, sw (x 5 - x 0), neg_mul_neg, mul_left_comm, h1, h2]
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.2 Δ) (neg_pos.2 L.o1).le) (mul_self_nonneg (det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3)))]
  · change 0 < ⟪U 2, x 6 - x 1⟫
    obtain ⟨e, -, e'⟩ := R.ev (U 2)
    have g0 : ⟪U 2, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a2 6 3
    rw [face_eq R.a2 5 3, face_eq R.a2 2 3, sub_self, inner_zero_right] at e
    rw [face_eq R.a2 5 3, sub_self, inner_zero_right] at e'
    rw [← sub_sub_sub_cancel_right (x 6) (x 1) (x 3), inner_sub_right, e']
    refine pos_of_mul_pos_right (a := N.b) ?_ L.b0.le
    linarith [mul_pos (sub_pos.2 h1) (neg_pos.2 g0), congrArg (N.d * ·) e]
  · change 0 < ⟪U 4, x 6 - x 1⟫
    obtain ⟨p0, e1, e2⟩ := vals045 R
    have e' := (R.ev (U 4)).2.2
    rw [e1] at e'
    rw [← sub_sub_sub_cancel_right (x 6) (x 1) (x 3), inner_sub_right, e']
    refine pos_of_mul_pos_right (a := N.k) ?_ L.k0.le
    linarith [mul_pos (sub_pos.2 h2) p0, congrArg ((1 - N.f) * ·) e2]

/-- `H > 0` if `c + k < 1` and `i + f < 1 + d`. -/
theorem Nums.Label.H0 {N : Nums} (L : N.Label) (l : N.i + N.f < 1 + N.d) (ck : N.c + N.k < 1) : 0 < N.H := by
  by_contra h
  have h := not_lt.1 h
  have h1 : 1 < N.s0 := by
    refine lt_of_mul_lt_mul_left ?_ L.c0.le
    linarith [mul_nonneg L.J0.le (neg_nonneg.2 h), L.e1]
  linarith [mul_nonneg L.i0.le (neg_nonneg.2 h), L.e2, mul_pos L.d0 (sub_pos.2 h1), L.i0]

/-- The mirror image of `J_shortEdge` (`0 1`, `2 4`, `5 6` are exchanged): the short edge `23`. In the mirror image `Δ > 0` is `i + f < 1 + d` and `K > 0` is `c + k < 1`. -/
theorem J_shortEdge' {N : Nums} (R : N.Ring x U V) (L : N.Label) (l : N.i + N.f < 1 + N.d) (ck : N.c + N.k < 1) (r : N.m < N.b * N.s0)
    (D : N.c * N.m * N.H < N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0))
    (h : (1 - N.f < N.i * (N.a - N.m) ∧ (1 - N.i) * N.m < N.f * (N.a - 1)) ∨ (N.i * (N.a - N.m) ≤ 1 - N.f ∧ N.f * (N.a - 1) ≤ (1 - N.i) * N.m)) : Loc x := by
  rcases lt_or_ge N.b N.m with h' | mb
  · exact J_neighbor R L h'
  have H0 := L.H0 l ck
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have j0 : 0 < 1 - N.i := sub_pos.2 L.i1
  have S0 : 0 < N.H + N.m - N.b * N.s0 :=
    pos_of_mul_pos_right (a := N.b * (1 - N.k)) ((mul_pos (mul_pos L.c0 m0) H0).trans D) (mul_pos b0 (by linarith [L.c0])).le
  have Z0 : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos L.J0 L.d0) (mul_pos L.c0 L.i0)
  have X1 : N.b - N.b * N.k - N.c * N.m = N.b * N.J * N.H + N.c * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e1
  have X2 : N.b - N.b * N.f + N.d * N.m = N.b * N.i * N.H - N.d * (N.b * N.s0 - N.m) := by linear_combination -N.b * L.e2
  have hij : N.k + N.c * N.m / N.b < N.f - N.d * N.m / N.b := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    field_simp
    linarith [mul_pos (mul_pos b0 (sub_pos.2 L.iJ)) H0, mul_pos (add_pos L.c0 L.d0) (sub_pos.2 r)]
  have hJ1 : N.f - N.d * N.m / N.b < 1 := by
    refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    field_simp
    have := mul_pos L.i0 S0
    have := mul_pos (sub_pos.2 L.di) (sub_pos.2 r)
    have := L.e2
    nlinarith
  set s : ℝ := (N.H + N.m - N.b * N.s0) / (N.a * N.H) with hs
  have R0 : 0 < N.f - N.d * N.s1 := by linarith [L.T1]
  have hs' : N.a * N.H * s = N.H + N.m - N.b * N.s0 := by rw [hs]; field_simp
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  have vec : ∀ {A B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g → B = N.i • p - N.d • e + N.f • g →
      g = (N.b / N.m) • e + (N.a / N.m) • C - (1 / N.m) • p ∧
      B = (N.f - N.d * N.m / N.b) • g + (N.d * N.a / N.b) • C + (N.i - N.d / N.b) • p ∧
      A = (N.k + N.c * N.m / N.b) • g - (N.c * N.a / N.b) • C + (N.J + N.c / N.b) • p := fun {A B C p e g} hm hA hB => by
    subst hB hA
    refine ⟨?_, ?_, ?_⟩ <;> rw [hm] <;> match_scalars <;> field_simp <;> ring
  obtain ⟨v1, v2, v3⟩ := vec R.hm R.hA R.hB
  refine Loc.of_comp hσ (bipyramidWithASharperShortEdgeTestIsLocallyRupert (fun i => x (σ i)) ![V 0, V 4, V 3, V 2, V 1] ![U 0, U 4, U 3, U 2, U 1]
    (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) (N.f - N.d * N.m / N.b) (N.d * N.a / N.b) (N.i - N.d / N.b) s (1 / N.H)
    (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide))
    (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide))
    v1 v2 v3 (by have := L.d0; positivity) (by have := L.c0; positivity) hij hJ1 ?_ (by positivity) ?_ ?_ ?_ ?_ ?_ ?_)
  · refine mul_left_cancel₀ (mul_pos (mul_pos b0 b0) H0).ne' ?_
    have e : N.b * N.b * N.H * (s * (N.d * N.a / N.b * (1 - (N.k + N.c * N.m / N.b)) + N.c * N.a / N.b * (1 - (N.f - N.d * N.m / N.b)))) =
        N.a * N.H * s * (N.d * (N.b - N.b * N.k - N.c * N.m) + N.c * (N.b - N.b * N.f + N.d * N.m)) := by field_simp; ring
    have e' : N.b * N.b * N.H * ((1 - (N.f - N.d * N.m / N.b)) * (N.J + N.c / N.b) - (1 - (N.k + N.c * N.m / N.b)) * (N.i - N.d / N.b)) =
        N.H * ((N.b - N.b * N.f + N.d * N.m) * (N.J * N.b + N.c) - (N.b - N.b * N.k - N.c * N.m) * (N.i * N.b - N.d)) := by field_simp; ring
    rw [e, e', hs', X1, X2]; ring
  · refine lt_of_mul_lt_mul_left (a := N.m * N.H) ?_ (mul_pos m0 H0).le
    have e : N.m * N.H * (N.a / N.m * s) = N.a * N.H * s := by field_simp
    have e' : N.m * N.H * (1 / N.m) = N.H := by field_simp
    rw [e, e', hs']; linarith
  · refine lt_of_mul_lt_mul_left (a := N.b * N.m) ?_ (mul_pos b0 m0).le
    have e : N.b * N.m * (N.c * N.a / N.b * (N.b / N.m - 1)) = N.a * (N.c * (N.b - N.m)) := by field_simp
    have e' : N.b * N.m * (N.a / N.m * (1 - (N.k + N.c * N.m / N.b))) = N.a * (N.b - N.b * N.k - N.c * N.m) := by field_simp; ring
    rw [e, e']
    exact mul_lt_mul_of_pos_left (by linarith [mul_pos b0 (sub_pos.2 ck)]) a0
  · refine mul_left_cancel₀ (mul_pos b0 H0).ne' ?_
    have e : N.b * N.H * ((1 - (N.k + N.c * N.m / N.b)) * (1 / N.H)) = N.b - N.b * N.k - N.c * N.m := by field_simp; ring
    have e' : N.b * N.H * (N.J + N.c / N.b - N.c * N.a / N.b * s) = N.H * (N.J * N.b + N.c) - N.c * (N.a * N.H * s) := by field_simp
    rw [e, e', hs', X1]; ring
  · refine lt_of_mul_lt_mul_left (a := N.b * N.m * N.H) ?_ (mul_pos (mul_pos b0 m0) H0).le
    have e : N.b * N.m * N.H * (N.a / N.m * (1 - (N.f - N.d * N.m / N.b)) * (1 / N.H - 1)) = N.a * ((N.b - N.b * N.f + N.d * N.m) * (1 - N.H)) := by field_simp; ring
    have e' : N.b * N.m * N.H * (N.d * N.a / N.b * (N.b / N.m - 1 - (1 / N.m - N.a / N.m * s))) = N.a * N.d * ((N.b - N.m) * N.H - N.H + N.a * N.H * s) := by field_simp; ring
    rw [e, e', hs', mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ a0
    have := mul_pos (mul_pos b0 H0) (sub_pos.2 l)
    linarith [congrArg (N.b * N.H * ·) L.e2, congrArg (N.b * ·) L.e2]
  · have t1 : N.m * ((N.i - N.d / N.b) * (1 - N.a / N.m) + 1 / N.m * (1 - (N.f - N.d * N.m / N.b) - N.d * N.a / N.b)) = 1 - N.f - N.i * (N.a - N.m) := by field_simp; ring
    have t2 : N.m * (1 - N.d * N.a / N.b - (N.i - N.d / N.b) - (N.f - N.d * N.m / N.b) * (N.a / N.m - 1 / N.m)) = (1 - N.i) * N.m - N.f * (N.a - 1) := by field_simp; ring
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine .inl ⟨neg_of_mul_neg_right (a := N.m) (by linarith) m0.le, sub_neg.1 (neg_of_mul_neg_right (a := N.m) (by linarith) m0.le),
        (1 - N.i) / (N.f - N.d * N.s1), ((N.f - N.d * N.s1) + (1 - N.i) * (N.m - N.b * N.s1)) / (N.a * (N.f - N.d * N.s1)), ?_, ?_, ?_⟩
      · field_simp; ring
      · have h := L.R_eq (R := (N.f - N.d * N.s1) / (1 - N.i)) (mul_div_cancel₀ _ j0.ne')
        have h' : (1 - N.J) * (N.f - N.d * N.s1) = (1 - N.i) * (N.k + N.c * N.s1) := by field_simp at h; linarith
        field_simp
        linear_combination -N.b * h'
      · have := L.s10
        have e : N.a / N.m * (((N.f - N.d * N.s1) + (1 - N.i) * (N.m - N.b * N.s1)) / (N.a * (N.f - N.d * N.s1))) =
          (1 - N.i) / (N.f - N.d * N.s1) + 1 / N.m - (1 - N.i) * (N.b * N.s1) / (N.m * (N.f - N.d * N.s1)) := by field_simp; ring
        rw [e]
        have : 0 ≤ (1 - N.i) * (N.b * N.s1) / (N.m * (N.f - N.d * N.s1)) := by positivity
        linarith
    · exact .inr ⟨nonneg_of_mul_nonneg_right (a := N.m) (by linarith) m0, sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := N.m) (by linarith) m0)⟩
  · refine lt_of_mul_lt_mul_left (a := N.m * N.m * N.b * N.H) ?_ (by positivity)
    have e : N.m * N.m * N.b * N.H * (N.c * N.a / N.b * (1 / N.m - N.a / N.m * s)) = N.a * (N.c * N.m * (N.H - N.a * N.H * s)) := by field_simp
    have e' : N.m * N.m * N.b * N.H * ((N.a / N.m) ^ 2 * s * (1 - (N.k + N.c * N.m / N.b))) = N.a * ((N.a * N.H * s) * (N.b - N.b * N.k - N.c * N.m)) := by field_simp; ring
    rw [e, e', hs']
    exact mul_lt_mul_of_pos_left (by linarith) a0

/-- **Two views on one line, all cases.** `J + k ≥ 1` and `m ≤ a - 1`, and `b + a (i + f - d) > 1 + m`. Why: at the view `x 4 - x 3` the outline is `1 5 4 6`. The plane of `125` contains the
direction `W = ω (x 5 - x 1) + ℓ a (x 2 - x 1)` with `ω = a (i + f - d) + b - 1 - m`, `ℓ = 1 + d - i - f`; it is a multiple of `e - X p - Z g` with `X + Z = 1`. Next to it the outline is `0 5 2 6`, if `Q ≤ 0`. -/
theorem J_twoViewsAt125 {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : 1 ≤ N.J + N.k) (t : N.m ≤ N.a - 1)
    (ω0 : 1 + N.m < N.a * (N.i + N.f - N.d) + N.b) : Loc x := by
  rcases le_or_gt (1 + N.d) (N.i + N.f) with l | l
  · exact J_ringEdge' R L t l
  rcases lt_or_ge 0 (N.a * (N.b * N.f - N.d * N.m) + N.K * (N.b - 1 - N.m)) with Q | Q
  · exact J_twoViews R L h t Q
  have a0 := L.a0
  have b0 := L.b0
  have T := L.T1
  have ds := mul_pos L.d0 L.s10
  unfold Nums.K at Q
  obtain ⟨E, hE⟩ : ∃ E, E = N.b * (N.i + N.f - 1) - N.d * (1 + N.m - N.a) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (N.a * (N.i + N.f - N.d) + N.b - 1 - N.m) * (1 - N.i) + (1 + N.d - N.i - N.f) * (1 - N.a * N.i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = -(N.a * (N.i + N.f - N.d) + N.b - 1 - N.m) * N.f + (1 + N.d - N.i - N.f) * (N.m - N.a * N.f) := ⟨_, rfl⟩
  have E0 : 0 < E := by rw [hE]; linarith [mul_pos b0 (ds.trans T), mul_nonneg L.d0.le (sub_nonneg.2 t)]
  have sum : P + E + G = 0 := by rw [hE, hP, hG]; ring
  have hGE : N.m * E + N.b * G < 0 := by
    have : N.m * E + N.b * G = -((N.b + (N.a - 1 - N.m)) * (N.b * N.f - N.d * N.m)) := by rw [hE, hG]; ring
    rw [this, neg_lt_zero]
    exact mul_pos (by linarith) (sub_pos.2 L.L0)
  have hPE : E + N.b * P ≤ 0 := by
    have : E + N.b * P = N.a * (N.b * N.f - N.d * N.m) + (N.b * (1 - N.i) - N.d * (N.a - 1)) * (N.b - 1 - N.m) := by rw [hE, hP]; ring
    rw [this]; exact Q
  have G0 : G < 0 := neg_of_mul_neg_right (a := N.b) (by linarith [mul_pos L.m0 E0]) b0.le
  have P0 : P < 0 := neg_of_mul_neg_right (a := N.b) (by linarith) b0.le
  -- the view as a combination of the edges of `125`
  have comb : ∀ n : ℝ³, E * ⟪n, x 4 - x 3⟫ + P * ⟪n, x 5 - x 3⟫ + G * ⟪n, x 6 - x 3⟫ =
      (N.a * (N.i + N.f - N.d) + N.b - 1 - N.m) * (⟪n, x 5 - x 3⟫ - ⟪n, x 1 - x 3⟫) + (1 + N.d - N.i - N.f) * N.a * (⟪n, x 2 - x 3⟫ - ⟪n, x 1 - x 3⟫) := fun n => by
    obtain ⟨e1, -, e3⟩ := R.ev n
    rw [hE, hP, hG]
    linear_combination (1 + N.d - N.i - N.f) * e1 + ((N.a * (N.i + N.f - N.d) + N.b - 1 - N.m) + N.a * (1 + N.d - N.i - N.f)) * e3
  have ω1 : 0 < N.a * (N.i + N.f - N.d) + N.b - 1 - N.m := by linarith
  have ℓ1 : 0 < (1 + N.d - N.i - N.f) * N.a := mul_pos (by linarith) a0
  -- signs at `E e + P p + G g`
  have u0 : E * ⟪U 0, x 4 - x 3⟫ + P * ⟪U 0, x 5 - x 3⟫ + G * ⟪U 0, x 6 - x 3⟫ < 0 := by
    rw [comb, face_eq R.a0 5 1, sub_self, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg ℓ1 (sub_neg.2 (face_lt R.a0 2 1))
  have u1 : E * ⟪U 1, x 4 - x 3⟫ + P * ⟪U 1, x 5 - x 3⟫ + G * ⟪U 1, x 6 - x 3⟫ = 0 := by
    rw [comb, face_eq R.a1 5 1, face_eq R.a1 2 1]; ring
  have u1p : 0 < ⟪U 1, x 5 - x 3⟫ := by simpa using face_lt R.a1 3 5
  have u2 : 0 < E * ⟪U 2, x 4 - x 3⟫ + P * ⟪U 2, x 5 - x 3⟫ + G * ⟪U 2, x 6 - x 3⟫ := by
    have e := (R.ev (U 2)).1
    have g0 : ⟪U 2, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a2 6 3
    rw [face_eq R.a2 5 3, face_eq R.a2 2 3, sub_self, inner_zero_right] at e
    rw [face_eq R.a2 5 3, sub_self, inner_zero_right]
    refine pos_of_mul_pos_right (a := N.b) ?_ b0.le
    linarith [mul_pos_of_neg_of_neg hGE g0, congrArg (E * ·) e]
  have u3 : 0 < E * ⟪U 3, x 4 - x 3⟫ + P * ⟪U 3, x 5 - x 3⟫ + G * ⟪U 3, x 6 - x 3⟫ := by
    have g0 : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a3 6 3
    rw [face_eq R.a3 5 3, face_eq R.a3 4 3, sub_self, inner_zero_right]
    linarith [mul_pos_of_neg_of_neg G0 g0]
  have u4 : 0 < E * ⟪U 4, x 4 - x 3⟫ + P * ⟪U 4, x 5 - x 3⟫ + G * ⟪U 4, x 6 - x 3⟫ := by
    have g0 := face_lt R.a4 6 5
    rw [face_eq R.a4 4 5]
    linarith [mul_pos_of_neg_of_neg G0 (sub_neg.2 g0), congrArg (· * ⟪U 4, x 5 - x 3⟫) sum]
  have v0 : E * ⟪V 0, x 4 - x 3⟫ + P * ⟪V 0, x 5 - x 3⟫ + G * ⟪V 0, x 6 - x 3⟫ < 0 := by
    rw [comb]
    linarith [mul_neg_of_pos_of_neg ω1 (sub_neg.2 (face_lt R.b0 5 1)), mul_neg_of_pos_of_neg ℓ1 (sub_neg.2 (face_lt R.b0 2 1))]
  have v1 : E * ⟪V 1, x 4 - x 3⟫ + P * ⟪V 1, x 5 - x 3⟫ + G * ⟪V 1, x 6 - x 3⟫ < 0 := by
    rw [comb, face_eq R.b1 2 1, sub_self, mul_zero, add_zero]
    exact mul_neg_of_pos_of_neg ω1 (sub_neg.2 (face_lt R.b1 5 1))
  have v2 : 0 ≤ E * ⟪V 2, x 4 - x 3⟫ + P * ⟪V 2, x 5 - x 3⟫ + G * ⟪V 2, x 6 - x 3⟫ ∧ ⟪V 2, x 5 - x 3⟫ < 0 := by
    have e := (R.ev (V 2)).1
    have g0 : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
    rw [face_eq R.b2 6 3, face_eq R.b2 2 3, sub_self, inner_zero_right] at e
    rw [face_eq R.b2 6 3, sub_self, inner_zero_right, e]
    exact ⟨by linarith [mul_nonneg_of_nonpos_of_nonpos hPE g0.le], by linarith [mul_neg_of_pos_of_neg b0 g0]⟩
  have v3 : 0 < E * ⟪V 3, x 4 - x 3⟫ + P * ⟪V 3, x 5 - x 3⟫ + G * ⟪V 3, x 6 - x 3⟫ := by
    have g0 : ⟪V 3, x 5 - x 3⟫ < 0 := by simpa using face_lt R.b3 5 3
    rw [face_eq R.b3 6 3, face_eq R.b3 4 3, sub_self, inner_zero_right]
    linarith [mul_pos_of_neg_of_neg P0 g0]
  have v4 : 0 < E * ⟪V 4, x 4 - x 3⟫ + P * ⟪V 4, x 5 - x 3⟫ + G * ⟪V 4, x 6 - x 3⟫ := by
    have g0 := face_lt R.b4 5 6
    rw [face_eq R.b4 4 6]
    linarith [mul_pos_of_neg_of_neg P0 (sub_neg.2 g0), congrArg (· * ⟪V 4, x 6 - x 3⟫) sum]
  -- small changes
  have near : ∀ {α : ℝ} (β : ℝ), 0 < α → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < α + δ * β := fun {α} β h =>
    (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 α (by simp)).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, δ0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := (pos.and ((near ⟪U 0, x 5 - x 3⟫ (neg_pos.2 u0)).and ((near (-⟪U 2, x 5 - x 3⟫) u2).and ((near (-⟪U 3, x 5 - x 3⟫) u3).and
    ((near (-⟪U 4, x 5 - x 3⟫) u4).and ((near ⟪V 0, x 5 - x 3⟫ (neg_pos.2 v0)).and ((near ⟪V 1, x 5 - x 3⟫ (neg_pos.2 v1)).and
    ((near (-⟪V 3, x 5 - x 3⟫) v3).and (near (-⟪V 4, x 5 - x 3⟫) v4))))))))).exists
  have val : ∀ n : ℝ³, E * ⟪n, (x 4 - x 3) - ((δ - P) / E) • (x 5 - x 3) - (-G / E) • (x 6 - x 3)⟫ =
      (E * ⟪n, x 4 - x 3⟫ + P * ⟪n, x 5 - x 3⟫ + G * ⟪n, x 6 - x 3⟫) - δ * ⟪n, x 5 - x 3⟫ := fun n => by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; field_simp; ring
  have neg : ∀ {n : ℝ³}, (E * ⟪n, x 4 - x 3⟫ + P * ⟪n, x 5 - x 3⟫ + G * ⟪n, x 6 - x 3⟫) - δ * ⟪n, x 5 - x 3⟫ < 0 →
      ⟪n, (x 4 - x 3) - ((δ - P) / E) • (x 5 - x 3) - (-G / E) • (x 6 - x 3)⟫ < 0 := fun {n} h => neg_of_mul_neg_right (a := E) (by rw [val]; exact h) E0.le
  have pos' : ∀ {n : ℝ³}, 0 < (E * ⟪n, x 4 - x 3⟫ + P * ⟪n, x 5 - x 3⟫ + G * ⟪n, x 6 - x 3⟫) - δ * ⟪n, x 5 - x 3⟫ →
      0 < ⟪n, (x 4 - x 3) - ((δ - P) / E) • (x 5 - x 3) - (-G / E) • (x 6 - x 3)⟫ := fun {n} h => pos_of_mul_pos_right (a := E) (by rw [val]; exact h) E0.le
  -- the signs at `x 4 - x 3`
  have w0 : 0 < ⟪U 0, x 4 - x 3⟫ := by obtain ⟨g0, e1, -⟩ := vals015 R L; rw [e1]; exact mul_pos L.s10 g0
  have w1 : ⟪U 1, x 4 - x 3⟫ < 0 := by
    have e := (R.ev (U 1)).1
    rw [face_eq R.a1 2 5] at e
    refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith [mul_pos L.m0 (sub_pos.2 (face_lt R.a1 6 5)), mul_nonneg (sub_nonneg.2 t) u1p.le]
  have w4 : 0 < ⟪U 4, x 4 - x 3⟫ := by simpa using face_lt R.a4 3 4
  have z0 : 0 < ⟪V 0, x 4 - x 3⟫ := by obtain ⟨g0, e1, -⟩ := vals016 R L; rw [e1]; exact mul_pos (L.s10.trans L.s01) g0
  have z1 : ⟪V 1, x 4 - x 3⟫ < 0 := by
    have e := (R.ev (V 1)).1
    have g0 : 0 < ⟪V 1, x 6 - x 3⟫ := by simpa using face_lt R.b1 3 6
    rw [face_eq R.b1 2 6] at e
    refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith [face_lt R.b1 5 6, mul_nonneg (sub_nonneg.2 t) g0.le]
  have z4 : 0 < ⟪V 4, x 4 - x 3⟫ := by simpa using face_lt R.b4 3 4
  obtain ⟨ε, ε0, c1, c2, c3, c4, c5, c6⟩ := (pos.and ((near (⟪U 0, x 5 - x 3⟫ + ⟪U 0, x 6 - x 3⟫) w0).and ((near (-(⟪U 1, x 5 - x 3⟫ + ⟪U 1, x 6 - x 3⟫)) (neg_pos.2 w1)).and
    ((near (⟪U 4, x 5 - x 3⟫ + ⟪U 4, x 6 - x 3⟫) w4).and ((near (⟪V 0, x 5 - x 3⟫ + ⟪V 0, x 6 - x 3⟫) z0).and ((near (-(⟪V 1, x 5 - x 3⟫ + ⟪V 1, x 6 - x 3⟫)) (neg_pos.2 z1)).and
    (near (⟪V 4, x 5 - x 3⟫ + ⟪V 4, x 6 - x 3⟫) z4))))))).exists
  have val' : ∀ n : ℝ³, ⟪n, (x 4 - x 3) + ε • (x 5 - x 3) + ε • (x 6 - x 3)⟫ = ⟪n, x 4 - x 3⟫ + ε * (⟪n, x 5 - x 3⟫ + ⟪n, x 6 - x 3⟫) := fun n => by
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  have s3 : ⟪U 3, x 4 - x 3⟫ = 0 ∧ ⟪U 3, x 5 - x 3⟫ = 0 ∧ ⟪U 3, x 6 - x 3⟫ < 0 := by
    refine ⟨?_, ?_, by simpa using face_lt R.a3 6 3⟩
    · rw [face_eq R.a3 4 3, sub_self, inner_zero_right]
    · rw [face_eq R.a3 5 3, sub_self, inner_zero_right]
  have r3 : ⟪V 3, x 4 - x 3⟫ = 0 ∧ ⟪V 3, x 6 - x 3⟫ = 0 ∧ ⟪V 3, x 5 - x 3⟫ < 0 := by
    refine ⟨?_, ?_, by simpa using face_lt R.b3 5 3⟩
    · rw [face_eq R.b3 4 3, sub_self, inner_zero_right]
    · rw [face_eq R.b3 6 3, sub_self, inner_zero_right]
  refine bipyramidWithTwoTiltedViewsIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k ((δ - P) / E) (-G / E) 0 0 ε ε
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 ?_ (by linarith) l (.inr ⟨?_, by linarith⟩) ?_ le_rfl le_rfl ?_ ?_ (by linarith) (by linarith [L.J0]) (by linarith [L.k0])
  · linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]
  · exact ⟨neg (by linarith), neg (by rw [u1]; linarith [mul_pos δ0 u1p]), pos' (by linarith), pos' (by linarith), pos' (by linarith), neg (by linarith), neg (by linarith),
      pos' (by linarith [v2.1, mul_pos_of_neg_of_neg (neg_neg_of_pos δ0) v2.2]), pos' (by linarith), pos' (by linarith)⟩
  · rw [← add_div, le_div_iff₀ E0]; linarith
  · unfold ShowsBPEQ
    simp only [val']
    refine ⟨c1, by linarith, ?_, c3, c4, by linarith, ?_, c6⟩
    · rw [s3.1, s3.2.1]; linarith [mul_neg_of_pos_of_neg ε0 s3.2.2]
    · rw [r3.1, r3.2.1]; linarith [mul_neg_of_pos_of_neg ε0 r3.2.2]
  · unfold ShowsBPEQWeakly
    simp only [zero_smul, add_zero]
    exact ⟨w0.le, w1.le, w4.le, z0.le, z1.le, z4.le⟩

/-- **Two inequalities**: `J + k ≥ 1` and `Δ = c (a - 1 - m) - b (J + k - 1) ≥ 0`. (Then `m ≤ a - 1`.) With alternative A, `Δ > 0` always, so `J + k ≥ 1` is enough. -/
theorem J_twoViewsAll {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : 1 ≤ N.J + N.k)
    (Δ : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m)) : Loc x := by
  have t : N.m ≤ N.a - 1 := sub_nonneg.1 (nonneg_of_mul_nonneg_right ((mul_nonneg L.b0.le (sub_nonneg.2 h)).trans Δ) L.c0)
  rcases lt_or_ge (1 + N.m) (N.a * (N.i + N.f - N.d) + N.b) with ω | ω
  · exact J_twoViewsAt125 R L h t ω
  · exact J_wideAngle R L Δ ω

/-- The hypotheses of the two theorems by a squeeze (`BipyramidWithTwoLabelsAndTheViewBCDEQIsLocallyRupert`, `..AQCDE..`) which do not follow from the faces and the label.
`y` is a tilt, `p + t e - Z g` the view with a pentagon as the outline. -/
def Nums.Squeezed (N : Nums) : Prop := ∃ R G M n y t Z : ℝ, (1 - N.i) * R = N.f - N.d * N.s1 ∧ G * (N.b * N.f - N.d * N.m) = N.K ∧
  M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ N.b * N.s0 < N.m ∧ 0 < y ∧ y * R < N.s1 ∧ y * N.b < 1 ∧
  (N.m * G + 1 - N.a) / N.b - y < G * (N.s1 - R * y) ∧ (M + N.m - N.a) / N.b - M * y < N.s1 - R * y ∧
  0 < N.H - (N.s0 - N.s1) / y ∧ y + (N.s0 - N.H * y) < 1 ∧
  N.m / N.b * t < Z ∧ 0 < Z ∧ 0 < N.H + N.s0 * t - Z ∧ -N.b < t ∧
  (N.H - (N.s0 - N.s1) / y) * (R + (N.s0 - N.s1) / y + N.s0 * t - Z) < n * (N.H - (N.s0 - N.s1) / y + N.s1 * t - Z) ∧
  ((n * N.i = 1 + N.d - N.f ∧ 0 < 1 + (N.m * G + 1 - N.a) / N.b * t - G * Z ∧ M + (M + N.m - N.a) / N.b * t - Z < 0 ∧ Z < (1 - N.c - N.k) / N.J + t) ∨
    (n * (N.b * N.J + N.c) = N.b * (1 - N.k) + N.c * (N.a - N.m) ∧ 0 < 1 + t - (1 - N.J - N.c) / N.k * Z ∧ 0 < M + (M + N.m - N.a) / N.b * t - Z ∧
      (1 - N.c - N.k) / N.J + t < Z))

/-- `v < s1`. -/
theorem Nums.Label.v_lt {N : Nums} (L : N.Label) {M : ℝ} (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) : (M + N.m - N.a) / N.b < N.s1 := by
  have i' := sub_pos.2 L.di
  rw [div_lt_iff₀ L.b0]
  refine lt_of_mul_lt_mul_right (a := N.i * N.b - N.d) ?_ i'.le
  linarith [mul_pos L.b0 (sub_pos.2 L.v1)]

theorem J_squeezed {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.Squeezed) : Loc x := by
  obtain ⟨r, G, M, n, y, t, Z, hR, hG, hM, s0r, y0, yR, yb, tu, tv, D0, yH, z1, z2, z3, z4, main, h⟩ := h
  have v := L.v_lt hM
  have u : (N.m * G + 1 - N.a) / N.b < G * N.s1 := by
    have l := sub_pos.2 L.L0
    have h := (OneLabel.faces R L.es hR).2.1
    rw [div_lt_iff₀ L.b0]
    refine lt_of_mul_lt_mul_right (a := N.b * N.f - N.d * N.m) ?_ l.le
    unfold Nums.K at hG
    have h1 := mul_pos (mul_pos L.b0 (sub_pos.2 L.i1)) (sub_pos.2 h)
    linarith [congrArg ((N.m - N.b * N.s1) * ·) hG, congrArg (N.b * (N.a - 1) * ·) hR]
  have s0r' : N.s0 * N.b < N.m := by linarith
  rcases h with ⟨hn, w1, w2, w3⟩ | ⟨hn, w1, w2, w3⟩
  · exact bipyramidWithTwoLabelsAndTheViewBCDEQIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r N.H N.s0 G M n y t Z
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es hR L.e2 L.e1 hG hM hn s0r' y0 yR yb u tu v tv D0 yH w1 z1 z2 z3 w2 z4 w3 main
  · exact bipyramidWithTwoLabelsAndTheViewAQCDEIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 r N.H N.s0 G M n y t Z
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es hR L.e2 L.e1 hG hM hn s0r' y0 yR yb u tu v tv D0 yH z1 z2 w1 z3 w2 z4 w3 main

/-- The hypotheses of `BipyramidWithAViewBeyondTheBoundIsLocallyRupert` which do not follow from the faces and the label. -/
def Nums.Beyond (N : Nums) : Prop :=
  N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) ≤ 0 ∧ 1 - N.c - N.k + N.J * (N.m - N.b) ≤ 0 ∧ N.b * N.s0 ≤ N.H + N.m ∧
  ∃ G M X Z : ℝ, G * (N.b * N.f - N.d * N.m) = N.K ∧ M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧
    1 < N.b * X ∧ N.m < N.b * Z ∧ N.s0 < N.H * X + Z ∧ (N.m * G + 1 - N.a) / N.b < X + G * Z ∧ (M + N.m - N.a) / N.b < M * X + Z ∧
    N.k * X + (1 - N.J - N.c) * Z < N.k ∧ (1 - N.c - N.k) * X + N.J * Z < N.J ∧
    ((1 + N.m) / N.b - N.s1) * ((N.a - 1 - N.m) / N.b + (1 - N.J - N.k) / N.c) < (X + Z - (1 + N.m) / N.b) * (N.s1 - (1 - N.J - N.k) / N.c)

theorem J_beyond {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.Beyond) : Loc x := by
  obtain ⟨Δ, A1, A2, A3, G, M, X, Z, hG, hM, h1, h2, h3, h4, h5, h6, h7, main⟩ := h
  have b0 := L.b0.ne'
  have c0 := L.c0.ne'
  exact bipyramidWithAViewBeyondTheBoundIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 N.H N.s0 G ((N.m * G + 1 - N.a) / N.b) M ((M + N.m - N.a) / N.b) X Z
    ((1 + N.m) / N.b) ((1 - N.J - N.k) / N.c) R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.e1 L.e2 hG (div_mul_cancel₀ _ b0) hM
    (div_mul_cancel₀ _ b0) (by linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]) L.mb (L.v_lt hM) Δ A3 (by linarith) (by linarith)
    h1 h2 h3 h4 h5 h6 h7 (div_mul_cancel₀ _ b0) (div_mul_cancel₀ _ c0) main

/-- The hypotheses of `BipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert`, for `J d ≤ c (1 - i)`: the main branch with `1 ≤ b`, and `b s0 < H + m`, not `b = J + c = 1`, and one
inequality for the two values `max 0 (m - b s0)` and `m - b s1` of `h`. -/
def Nums.Stopped (N : Nums) : Prop :=
  (N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ 1 - N.c - N.k + N.J * (N.m - N.b) < 0 ∧ 0 < N.K ∧ N.J * N.m < N.k ∧ (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d) ∧
    1 ≤ N.J + N.c ∧ 1 ≤ N.b ∧ N.J * N.d ≤ N.c * (1 - N.i)) ∧ N.b * N.s0 < N.H + N.m ∧ 2 < N.b + N.J + N.c ∧
  ∃ R : ℝ, (1 - N.i) * R = N.f - N.d * N.s1 ∧ ∀ h : ℝ, h = max 0 (N.m - N.b * N.s0) ∨ h = N.m - N.b * N.s1 →
    ((N.c * (1 - N.i) - N.d * N.J) * (N.a - R - N.m + N.b * N.s1) - (R - 1) * (N.b * (1 - N.i) + N.d)) * N.b * max (N.a * h) ((N.H + N.m - N.b * N.s0) * (N.a - 1)) <
      (N.b * (1 - N.i) + N.d) * (N.H + N.m - N.b * N.s0) * ((N.a - 1) * (N.b * (1 - N.k) - N.c * N.m) + (N.c * (N.a - 1) - N.b * N.J) * h)

theorem J_stopped {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.Stopped) : Loc x := by
  obtain ⟨⟨Δ, A2, K, km, fd, Jc, b1, cd⟩, S0, b2, r, hR, main⟩ := h
  exact bipyramidWithAStoppedWallOfAGoodShapeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 r
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es
    (by linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]) L.mb L.v1 b1 Jc K S0 b2 km fd (by linarith) (by linarith) hR
    (fun _ => main) (fun h => absurd h (by linarith))

/-- What is left of the main class after these regions. Read `Δ = c (a - 1 - m) - b (J + k - 1)`. -/
structure Nums.NoTwo (N : Nums) : Prop where
  /-- `J_twoViewsAll` -/
  twoViews : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m) → N.J + N.k < 1
  /-- `J_twoViewsAt125`, `J_twoViews` -/
  twoViews' : 1 ≤ N.J + N.k → N.m ≤ N.a - 1 → N.a * (N.i + N.f - N.d) + N.b ≤ 1 + N.m ∧
    N.a * (N.b * N.f - N.d * N.m) + N.K * (N.b - 1 - N.m) ≤ 0
  /-- `J_wideAngle` -/
  wide : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m) → 1 + N.m < N.a * (N.i + N.f - N.d) + N.b
  /-- `J_shortEdge` -/
  short : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) → 0 < N.K →
    ((1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0 ∧ 1 - N.c - N.k + N.J * (N.m - N.b) < 0 ∧ N.b * N.s0 ≤ N.H + N.m) ∨
      (0 ≤ (1 - N.b) * N.k + N.m * (1 - N.J - N.c) ∧ 0 ≤ 1 - N.c - N.k + N.J * (N.m - N.b)) → N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1)
  /-- `J_shortEdge'` -/
  short' : N.i + N.f < 1 + N.d → N.c + N.k < 1 → N.m < N.b * N.s0 →
    (1 - N.f < N.i * (N.a - N.m) ∧ (1 - N.i) * N.m < N.f * (N.a - 1)) ∨ (N.i * (N.a - N.m) ≤ 1 - N.f ∧ N.f * (N.a - 1) ≤ (1 - N.i) * N.m) →
      N.b * (1 - N.k) * (N.H + N.m - N.b * N.s0) ≤ N.c * N.m * N.H
  /-- `J_sideAcross` -/
  across : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1) → (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0 → 1 - N.c - N.k + N.J * (N.m - N.b) < 0 → N.H + N.m ≤ N.b * N.s0
  /-- `J_apexEdge45` -/
  edge45 : N.b < 1 → N.H ≤ N.s0
  /-- `J_apexEdge16` -/
  edge16 : N.c * (N.a - 1 - N.m) ≤ N.b * (N.J + N.k - 1) → N.b + N.d * N.m < N.b * N.f → (1 - N.J - N.c) * (1 - N.f) ≤ N.k * (N.i - N.d)
  squeezed : ¬ N.Squeezed
  beyond : ¬ N.Beyond
  stopped : ¬ N.Stopped

theorem noTwo {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) : N.NoTwo where
  twoViews h1 := not_le.1 fun q => h (J_twoViewsAll R L q h1)
  twoViews' h1 h2 := ⟨not_lt.1 fun q => h (J_twoViewsAt125 R L h1 h2 q), not_lt.1 fun q => h (J_twoViews R L h1 h2 q)⟩
  wide h1 := not_le.1 fun q => h (J_wideAngle R L h1 q)
  short h1 h2 h3 := not_lt.1 fun q => h (J_shortEdge R L h1 h2 q h3)
  short' h1 h2 h3 h4 := not_lt.1 fun q => h (J_shortEdge' R L h1 h2 h3 q h4)
  across h1 h2 h3 := not_lt.1 fun q => h (J_sideAcross R L h1 h2 h3 q)
  edge45 h1 := not_lt.1 fun q => h (J_apexEdge45 R L h1 q)
  edge16 h1 h2 := not_lt.1 fun q => h (J_apexEdge16 R L h1 h2 q)
  squeezed q := h (J_squeezed R L q)
  beyond q := h (J_beyond R L q)
  stopped q := h (J_stopped R L q)

/-- With alternative A, what is left has `J + k < 1`. -/
theorem Nums.NoTwo.Jk {N : Nums} (h : N.NoTwo) (A : N.AltA) : N.J + N.k < 1 := h.twoViews (by linarith [A.2.2.2])

/-- With alternative A and `K > 0`, what is left has `b² s1 (1 - i) ≤ d (m - b s1)`. -/
theorem Nums.NoTwo.D {N : Nums} (h : N.NoTwo) (A : N.AltA) (K : 0 < N.K) : N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1) :=
  h.short (by linarith [A.2.2.2]) K (.inl ⟨A.1, A.2.1, A.2.2.1⟩)

/-! ### Three more regions of the main class: an outline at the edge `50`, and two views behind the vertex `3` -/

/-- The values of `125`. -/
theorem vals125 {N : Nums} (R : N.Ring x U V) : 0 < ⟪U 1, x 5 - x 3⟫ ∧ ⟪U 1, x 2 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ ∧
    N.b * ⟪U 1, x 4 - x 3⟫ = N.m * ⟪U 1, x 6 - x 3⟫ - (N.a - 1) * ⟪U 1, x 5 - x 3⟫ ∧ N.K * ⟪U 1, x 5 - x 3⟫ = (N.b * N.f - N.d * N.m) * ⟪U 1, x 6 - x 3⟫ := by
  have e := R.ev (U 1)
  rw [face_eq R.a1 1 5, face_eq R.a1 2 5] at e
  refine ⟨by simpa using face_lt R.a1 3 5, face_eq R.a1 2 5, by linear_combination -e.1, ?_⟩
  unfold Nums.K; linear_combination N.b * e.2.2 + N.d * e.1

/-- The values of `126`. -/
theorem vals126 {N : Nums} (R : N.Ring x U V) : 0 < ⟪V 1, x 6 - x 3⟫ ∧ ⟪V 1, x 2 - x 3⟫ = ⟪V 1, x 6 - x 3⟫ ∧
    N.b * ⟪V 1, x 4 - x 3⟫ = ⟪V 1, x 5 - x 3⟫ - (N.a - N.m) * ⟪V 1, x 6 - x 3⟫ ∧
    (N.i * N.b - N.d) * ⟪V 1, x 5 - x 3⟫ = (N.b * (1 - N.f) + N.d * (N.m - N.a)) * ⟪V 1, x 6 - x 3⟫ := by
  have e := R.ev (V 1)
  rw [face_eq R.b1 1 6, face_eq R.b1 2 6] at e
  exact ⟨by simpa using face_lt R.b1 3 6, face_eq R.b1 2 6, by linear_combination -e.1, by linear_combination -N.b * e.2.2 - N.d * e.1⟩

/-- **An outline at the edge from `6` to `0`** (`BipyramidWithAnOutlineNextToTheApexEdge51IsLocallyRupert`, in the mirror image). With `P = b f - d m`, `y = d (a - m) - b (1 - f)`:
`P < b`, `y > 0`, `Δ > 0`, and `2` is in the quadrilateral; the other six conditions follow from the faces and the label. -/
theorem J_outline60 {N : Nums} (R : N.Ring x U V) (L : N.Label) (Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (l1 : N.b * N.f - N.d * N.m < N.b)
    (y0 : N.b * (1 - N.f) < N.d * (N.a - N.m)) (E : N.K * (N.b * (1 - N.k) - N.c * N.m) < (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)))
    (h1 : N.a * N.k * (N.i * N.b - N.d) ≤ (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)))
    (h2 : N.a * (N.i * N.b - N.d) * (1 - N.c - N.k) ≤ (N.d * (N.a - N.m) - N.b * (1 - N.f)) * (N.J * (N.b - N.m) - (1 - N.c - N.k))) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have k0 := L.k0
  have c0 := L.c0
  have d0 := L.d0
  have J0 := L.J0
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 6, 5]
  have hσ : Function.Injective σ := by decide
  have vec : ∀ {A B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g → B = N.i • p - N.d • e + N.f • g →
      g = (N.b / N.m) • e + (N.a / N.m) • C - (1 / N.m) • p ∧
      B = (N.f - N.d * N.m / N.b) • g + (N.d * N.a / N.b) • C + (N.i - N.d / N.b) • p ∧
      A = (N.k + N.c * N.m / N.b) • g - (N.c * N.a / N.b) • C + (N.J + N.c / N.b) • p := fun {A B C p e g} hm hA hB => by
    subst hB hA
    refine ⟨?_, ?_, ?_⟩ <;> rw [hm] <;> match_scalars <;> field_simp <;> ring
  obtain ⟨v1, v2, v3⟩ := vec R.hm R.hA R.hB
  refine Loc.of_comp hσ (_root_.MinimalityExtra.TwoOutlinesAtAnEdge.atEdge51 (x := fun i => x (σ i)) (a := N.b / N.m) (b := N.a / N.m) (m := 1 / N.m) (i := N.k + N.c * N.m / N.b) (d := N.c * N.a / N.b)
    (f := N.J + N.c / N.b) (J := N.f - N.d * N.m / N.b) (c := N.d * N.a / N.b) (k := N.i - N.d / N.b) ?_ ?_ ?_ (by positivity) ?_ (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_ v1 v2 v3 ?_)
  · refine pos_of_mul_pos_right (a := N.b) ?_ b0.le
    field_simp; linarith [L.L0]
  · refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    field_simp; linarith
  · refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    field_simp; linarith
  · refine pos_of_mul_pos_right (a := N.b) ?_ b0.le
    field_simp; linarith [L.di]
  · refine lt_of_mul_lt_mul_left (a := N.m * N.b) ?_ (by positivity)
    field_simp; linarith [mul_pos b0 k0]
  · refine lt_of_mul_lt_mul_left (a := N.m * N.b) ?_ (by positivity)
    field_simp; linarith [mul_pos b0 J0]
  · refine lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le
    field_simp; linarith
  · refine lt_of_mul_lt_mul_left (a := N.b * N.b) ?_ (by positivity)
    unfold Nums.K at E
    field_simp; linarith
  · refine lt_of_mul_lt_mul_left (a := N.b * N.b) ?_ (by positivity)
    have := mul_pos b0 (neg_pos.2 L.o1)
    field_simp; linarith
  · refine le_of_mul_le_mul_left (a := N.b * N.b * N.m) ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h2 b0.le
    field_simp; linarith
  · refine le_of_mul_le_mul_left (a := N.b * N.b * N.m) ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h1 b0.le
    field_simp; linarith
  · change det3 (x 6 - x 3) (x 2 - x 3) (x 5 - x 3) ≠ 0
    have key : ∀ {C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → N.a * det3 g C p = N.b * det3 p e g := fun {C p e g} hm => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC
      simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    exact fun h => (mul_ne_zero b0.ne' R.pos.2.2.2.2.2.2.2) (by rw [← key R.hm, h, mul_zero])

/-- **A view behind the vertex `3`, first numbering** (`BipyramidWithAViewBehindAVertexIsLocallyRupert` with the vertices `2 3 4 0 1 6 5`). `M = m + a ρ`: the view `(2 - 3) + ρ (6 - 3)`; it has the signs of alternative A
or B with `M` for `m`. The other view is `e - h p - κ g`. -/
theorem J_behind {N : Nums} (R : N.Ring x U V) (L : N.Label) {M h κ : ℝ} (hM : N.m ≤ M)
    (v : (N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ (1 - N.b) * N.k + M * (1 - N.J - N.c) < 0 ∧ 1 - N.c - N.k + N.J * (M - N.b) < 0 ∧ N.b * N.s0 ≤ N.H + M) ∨
      (0 ≤ (1 - N.b) * N.k + M * (1 - N.J - N.c) ∧ 0 ≤ 1 - N.c - N.k + N.J * (M - N.b) ∧ N.m < N.a - 1 + N.b))
    (h0 : 0 ≤ h) (κ0 : 0 ≤ κ) (bh : N.b * h < 1) (u1 : N.K * (N.m - N.b * κ) ≤ (N.b * N.f - N.d * N.m) * (N.a - 1 + N.b * h))
    (u2 : (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 - N.b * h) ≤ (N.i * N.b - N.d) * (N.a - N.m + N.b * κ))
    (u3 : h * (N.f - N.d * N.s1) ≤ (1 - N.i) * (N.s1 - κ)) (main : (N.a - 1) * N.d ≤ (1 - N.i) * h * N.b ^ 2) : Loc x := by
  have a0 := L.a0
  have D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2
  have j0 := sub_pos.2 L.i1
  let σ : Fin 7 → Fin 7 := ![2, 3, 4, 0, 1, 6, 5]
  have hσ : Function.Injective σ := by decide
  obtain ⟨g0, g1, g2⟩ := vals015 R L
  have g3 : (1 - N.i) * ⟪U 0, x 5 - x 3⟫ = (N.f - N.d * N.s1) * ⟪U 0, x 6 - x 3⟫ := by
    have e := (R.ev (U 0)).2.2
    rw [face_eq R.a0 1 5, g1] at e; linear_combination e
  obtain ⟨r0, r1, r2⟩ := vals016 R L
  obtain ⟨p0, p1, p2⟩ := vals045 R
  obtain ⟨q0, q1, q2⟩ := vals046 R
  obtain ⟨t0, t1, t2, t3⟩ := vals125 R
  obtain ⟨w0, w1, w2, w3⟩ := vals126 R
  have ρa : N.a * ((M - N.m) / N.a) = M - N.m := by field_simp
  refine Loc.of_comp hσ (bipyramidWithAViewBehindAVertexIsLocallyRupert (fun i => x (σ i)) ![V 2, V 3, V 4, V 0, V 1] ![U 2, U 3, U 4, U 0, U 1]
    N.s1 N.a N.b N.m N.i N.d N.f h κ ((M - N.m) / N.a)
    (rename R.b2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b1 σ (by decide))
    (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a1 σ (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ R.hm R.hB (div_nonneg (sub_nonneg.2 hM) a0.le) ?_ h0 κ0 ?_ ?_ ?_ ?_ main)
  · change 0 < det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 0 - x 3) (x 6 - x 3) (x 5 - x 3)
    have key : ∀ {A p e g : ℝ³}, A = N.J • p + N.c • e + N.k • g → det3 e g p * det3 A g p = N.c * (det3 p e g * det3 p e g) := fun {A p e g} hA => by
      subst hA; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [key R.hA]; exact mul_pos L.c0 (mul_self_pos.2 D)
  · change det3 (x 4 - x 3) (x 6 - x 3) (x 5 - x 3) * det3 (x 1 - x 3) (x 6 - x 3) (x 5 - x 3) < 0
    have key : ∀ {B p e g : ℝ³}, B = N.i • p - N.d • e + N.f • g → det3 e g p * det3 B g p = -(N.d * (det3 p e g * det3 p e g)) := fun {B p e g} hB => by
      subst hB; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [key R.hB]; exact neg_neg_of_pos (mul_pos L.d0 (mul_self_pos.2 D))
  · change ⟪U 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, g1, sub_self]
  · change ⟪V 0, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫ < 0
    rw [inner_sub_right, real_inner_smul_right, r1]
    linarith [mul_pos (sub_pos.2 L.s01) r0]
  · change 0 < ⟪U 2, N.s1 • (x 6 - x 3) - (x 4 - x 3)⟫
    have e := (R.ev (U 2)).1
    have z : ⟪U 2, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a2 6 3
    rw [face_eq R.a2 5 3, face_eq R.a2 2 3, sub_self, inner_zero_right] at e
    rw [inner_sub_right, real_inner_smul_right]
    refine pos_of_mul_pos_right (a := N.b) ?_ L.b0.le
    linarith [mul_pos (sub_pos.2 L.mb) (neg_pos.2 z)]
  · change ⟪U 0, x 3 - x 6⟫ < 0
    rw [← neg_sub, inner_neg_right]; linarith
  · change (⟪V 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ < 0 ∧ ⟪U 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ < 0 ∧
        0 ≤ ⟪V 0, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ ∧ 0 < det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) * det3 (x 0 - x 2) (x 6 - x 2) (x 5 - x 2)) ∨
      (0 ≤ ⟪V 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ ∧ 0 ≤ ⟪U 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ ∧
        0 < det3 (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) * det3 (x 4 - x 2) (x 6 - x 2) (x 5 - x 2))
    have val : ∀ n : ℝ³, N.a * ⟪n, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ = ⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + M * ⟪n, x 6 - x 3⟫ := fun n => by
      rw [inner_add_right, real_inner_smul_right, mul_add, ← mul_assoc, ρa]; linear_combination -(R.ev n).1
    have e4 : N.J * N.a * ⟪V 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ = (1 - N.c - N.k + N.J * (M - N.b)) * ⟪V 4, x 6 - x 3⟫ := by
      rw [mul_assoc, val, q1]; linear_combination q2
    have e5 : N.k * N.a * ⟪U 4, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ = ((1 - N.b) * N.k + M * (1 - N.J - N.c)) * ⟪U 4, x 5 - x 3⟫ := by
      rw [mul_assoc, val, p1]; linear_combination M * p2
    have e0 : N.a * ⟪V 0, (x 2 - x 3) + ((M - N.m) / N.a) • (x 6 - x 3)⟫ = (N.H + M - N.b * N.s0) * ⟪V 0, x 6 - x 3⟫ := by
      rw [val, r1, r2]; ring
    have key : ∀ {A C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g →
        N.a ^ 2 * (det3 (0 - C) (g - C) (p - C) * det3 (A - C) (g - C) (p - C)) = N.b * (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) * (det3 p e g * det3 p e g) ∧
        N.a ^ 2 * (det3 (0 - C) (g - C) (p - C) * det3 (e - C) (g - C) (p - C)) = N.b * (N.a - 1 + N.b - N.m) * (det3 p e g * det3 p e g) := fun {A C p e g} hm hA => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC hA
      constructor <;> simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> field_simp <;> ring
    have key := key R.hm R.hA
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at key
    have D2 := mul_self_pos.2 D
    rcases v with ⟨Δ, A1, A2, A3⟩ | ⟨B1, B2, B3⟩
    · left
      refine ⟨neg_of_mul_neg_right (a := N.J * N.a) (e4 ▸ mul_neg_of_neg_of_pos A2 q0) (mul_pos L.J0 a0).le, neg_of_mul_neg_right (a := N.k * N.a) (e5 ▸ mul_neg_of_neg_of_pos A1 p0) (mul_pos L.k0 a0).le,
        nonneg_of_mul_nonneg_right (a := N.a) (e0 ▸ mul_nonneg (by linarith) r0.le) a0, pos_of_mul_pos_right (a := N.a ^ 2) ?_ (by positivity)⟩
      rw [key.1]; exact mul_pos (mul_pos L.b0 (sub_pos.2 Δ)) D2
    · right
      refine ⟨nonneg_of_mul_nonneg_right (a := N.J * N.a) (e4 ▸ mul_nonneg B2 q0.le) (mul_pos L.J0 a0), nonneg_of_mul_nonneg_right (a := N.k * N.a) (e5 ▸ mul_nonneg B1 p0.le) (mul_pos L.k0 a0),
        pos_of_mul_pos_right (a := N.a ^ 2) ?_ (by positivity)⟩
      rw [key.2]; exact mul_pos (mul_pos L.b0 (by linarith)) D2
  all_goals
    have val : ∀ n : ℝ³, ⟪n, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ = ⟪n, x 4 - x 3⟫ - h * ⟪n, x 5 - x 3⟫ - κ * ⟪n, x 6 - x 3⟫ := fun n => by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  · change ⟪V 2, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ < 0
    have e := (R.ev (V 2)).1
    have z : ⟪V 2, x 4 - x 3⟫ < 0 := by simpa using face_lt R.b2 4 3
    rw [face_eq R.b2 6 3, face_eq R.b2 2 3, sub_self, inner_zero_right] at e
    rw [val, face_eq R.b2 6 3, sub_self, inner_zero_right, e]
    linarith [mul_pos (sub_pos.2 bh) (neg_pos.2 z)]
  · change ⟪V 1, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ ≤ 0
    rw [val]
    refine nonpos_of_mul_nonpos_right (a := N.b * (N.i * N.b - N.d)) ?_ (mul_pos L.b0 (sub_pos.2 L.di))
    linarith [mul_nonneg (sub_nonneg.2 u2) w0.le, congrArg ((N.i * N.b - N.d) * ·) w2, congrArg ((1 - N.b * h) * ·) w3]
  · change ⟪U 1, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫ ≤ 0
    rw [val]
    refine nonpos_of_mul_nonpos_right (a := N.b * (N.b * N.f - N.d * N.m)) ?_ (mul_pos L.b0 (sub_pos.2 L.L0))
    linarith [mul_nonneg (sub_nonneg.2 u1) t0.le, congrArg ((N.b * N.f - N.d * N.m) * ·) t2, congrArg ((N.m - N.b * κ) * ·) t3]
  · change 0 ≤ ⟪U 0, (x 4 - x 3) - h • (x 5 - x 3) - κ • (x 6 - x 3)⟫
    rw [val, g1]
    refine nonneg_of_mul_nonneg_right (a := 1 - N.i) ?_ j0
    linarith [mul_nonneg (sub_nonneg.2 u3) g0.le, congrArg (h * ·) g3]

/-- **A view behind the vertex `3`, second numbering** (`BipyramidWithAViewBehindAVertexIsLocallyRupert` with the vertices `4 3 2 1 0 5 6`). The first view is `e + ρ p`. The second one is `b (X p + Z g - e)`,
in which the four faces at `4` are hidden. If `c + k < 1`, then the best `Z` is `m (1 - c - k) / (b (1 - k) - c m)`. -/
theorem J_behind' {N : Nums} (R : N.Ring x U V) (L : N.Label) (H0 : 0 < N.H) (r : N.m < N.b * N.s0) {ρ X Z : ℝ} (ρ0 : 0 ≤ ρ)
    (v : (N.i + N.f < 1 + N.d ∧ N.K * N.m < (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ) ∧ (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ) < (N.i * N.b - N.d) * (N.a - N.m)) ∨
      (1 + N.m < N.a + N.b ∧ (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ) ≤ N.K * N.m ∧ (N.i * N.b - N.d) * (N.a - N.m) ≤ (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ)))
    (Z0 : 0 < Z) (Zr : N.b * Z ≤ N.m) (Xb : N.b * X ≤ 1) (h1 : N.k * X + (1 - N.J - N.c) * Z ≤ N.k) (h2 : (1 - N.c - N.k) * X + N.J * Z ≤ N.J) (h3 : N.s0 ≤ N.H * X + Z)
    (main : N.c * N.m * (N.b - N.m) ≤ (N.b * (1 - N.k) - N.c * N.m) * (N.m - N.b * Z)) : Loc x := by
  have a0 := L.a0
  have b0 := L.b0
  have m0 := L.m0
  have D : det3 (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) ≠ 0 := R.pos.2.2.2.2.2.2.2
  let σ : Fin 7 → Fin 7 := ![4, 3, 2, 1, 0, 5, 6]
  have hσ : Function.Injective σ := by decide
  obtain ⟨g0, g1, g2⟩ := vals015 R L
  obtain ⟨r0, r1, r2⟩ := vals016 R L
  obtain ⟨p0, p1, p2⟩ := vals045 R
  obtain ⟨q0, q1, q2⟩ := vals046 R
  obtain ⟨t0, t1, t2, t3⟩ := vals125 R
  obtain ⟨w0, w1, w2, w3⟩ := vals126 R
  have vec : ∀ {A C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g →
      g = (N.b / N.m) • e + (N.a / N.m) • C - (1 / N.m) • p ∧ A = (N.k + N.c * N.m / N.b) • g - (N.c * N.a / N.b) • C + (N.J + N.c / N.b) • p := fun {A C p e g} hm hA => by
    subst hA
    refine ⟨?_, ?_⟩ <;> rw [hm] <;> match_scalars <;> field_simp <;> ring
  obtain ⟨v1, v3⟩ := vec R.hm R.hA
  have ev : ∀ n : ℝ³, N.a * ⟪n, x 2 - x 3⟫ = ⟪n, x 5 - x 3⟫ - N.b * ⟪n, x 4 - x 3⟫ + N.m * ⟪n, x 6 - x 3⟫ := fun n => by linear_combination -(R.ev n).1
  refine Loc.of_comp hσ (bipyramidWithAViewBehindAVertexIsLocallyRupert (fun i => x (σ i)) ![U 3, U 2, U 1, U 0, U 4] ![V 3, V 2, V 1, V 0, V 4]
    ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) (N.b / N.m) (N.a / N.m) (1 / N.m) (N.k + N.c * N.m / N.b) (N.c * N.a / N.b) (N.J + N.c / N.b) ((N.m - N.b * Z) / N.a) ((1 - N.b * X) / N.a) ρ
    (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide)) (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide))
    (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide)) (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide))
    ?_ ?_ ?_ ?_ ?_ ?_ v1 v3 ρ0 ?_ (div_nonneg (sub_nonneg.2 Zr) a0.le) (div_nonneg (sub_nonneg.2 Xb) a0.le) ?_ ?_ ?_ ?_ ?_)
  · change 0 < det3 (x 2 - x 3) (x 5 - x 3) (x 6 - x 3) * det3 (x 1 - x 3) (x 5 - x 3) (x 6 - x 3)
    have key : ∀ {B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g → N.a * (det3 C p g * det3 B p g) = N.b * N.d * (det3 p e g * det3 p e g) := fun {B C p e g} hm hB => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC hB; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    exact pos_of_mul_pos_right (a := N.a) (by rw [key R.hm R.hB]; exact mul_pos (mul_pos b0 L.d0) (mul_self_pos.2 D)) a0.le
  · change det3 (x 2 - x 3) (x 5 - x 3) (x 6 - x 3) * det3 (x 0 - x 3) (x 5 - x 3) (x 6 - x 3) < 0
    have key : ∀ {A C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → A = N.J • p + N.c • e + N.k • g → N.a * (det3 C p g * det3 A p g) = -(N.b * N.c * (det3 p e g * det3 p e g)) := fun {A C p e g} hm hA => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC hA; simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    exact neg_of_mul_neg_right (a := N.a) (by rw [key R.hm R.hA]; exact neg_neg_of_pos (mul_pos (mul_pos b0 L.c0) (mul_self_pos.2 D))) a0.le
  all_goals
    have wall : ∀ n : ℝ³, N.H * (N.a * ⟪n, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫) =
        (N.m - N.b * N.s0) * ⟪n, x 5 - x 3⟫ + N.H * (N.b * ⟪n, x 4 - x 3⟫ - N.m * ⟪n, x 6 - x 3⟫) := fun n => by
      rw [inner_sub_right, real_inner_smul_right, mul_sub N.a, ev]; field_simp; ring
    have val : ∀ n : ℝ³, N.a * ⟪n, (x 2 - x 3) - ((N.m - N.b * Z) / N.a) • (x 6 - x 3) - ((1 - N.b * X) / N.a) • (x 5 - x 3)⟫ =
        N.b * (X * ⟪n, x 5 - x 3⟫ + Z * ⟪n, x 6 - x 3⟫ - ⟪n, x 4 - x 3⟫) := fun n => by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, mul_sub, mul_sub, ev]; field_simp; ring
    have Ha := mul_pos H0 a0
  · change ⟪V 0, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫ = 0
    have := wall (V 0)
    rw [r1, r2] at this
    exact (mul_eq_zero.1 ((mul_assoc _ _ _).trans (this.trans (by ring)))).resolve_left Ha.ne'
  · change ⟪U 0, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫ < 0
    have := wall (U 0)
    rw [g1] at this
    refine neg_of_mul_neg_right (a := N.H * N.a) ?_ Ha.le
    rw [mul_assoc, this]
    linarith [mul_pos (sub_pos.2 r) g2, mul_pos (mul_pos H0 (sub_pos.2 L.mb)) g0]
  · change 0 < ⟪V 3, ((N.H + N.m - N.b * N.s0) / (N.a * N.H)) • (x 5 - x 3) - (x 2 - x 3)⟫
    have := wall (V 3)
    have z : ⟪V 3, x 5 - x 3⟫ < 0 := by simpa using face_lt R.b3 5 3
    rw [face_eq R.b3 4 3, face_eq R.b3 6 3, sub_self, inner_zero_right] at this
    refine pos_of_mul_pos_right (a := N.H * N.a) ?_ Ha.le
    rw [mul_assoc, this]
    linarith [mul_pos (sub_pos.2 r) (neg_pos.2 z)]
  · change ⟪V 0, x 3 - x 5⟫ < 0
    rw [← neg_sub, inner_neg_right, r2]; linarith [mul_pos H0 r0]
  · change (⟪U 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ < 0 ∧ ⟪V 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ < 0 ∧
        0 ≤ ⟪U 0, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ ∧ 0 < det3 (x 3 - x 4) (x 5 - x 4) (x 6 - x 4) * det3 (x 1 - x 4) (x 5 - x 4) (x 6 - x 4)) ∨
      (0 ≤ ⟪U 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ ∧ 0 ≤ ⟪V 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ ∧
        0 < det3 (x 3 - x 4) (x 5 - x 4) (x 6 - x 4) * det3 (x 2 - x 4) (x 5 - x 4) (x 6 - x 4))
    have s : ∀ n : ℝ³, ⟪n, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ = ⟪n, x 4 - x 3⟫ + ρ * ⟪n, x 5 - x 3⟫ := fun n => by rw [inner_add_right, real_inner_smul_right]
    have bl := mul_pos b0 (sub_pos.2 L.L0)
    have bp := mul_pos b0 (sub_pos.2 L.di)
    have e1 : N.b * (N.b * N.f - N.d * N.m) * ⟪U 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ = (N.K * N.m - (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ)) * ⟪U 1, x 5 - x 3⟫ := by
      rw [s]; linear_combination (N.b * N.f - N.d * N.m) * t2 - N.m * t3
    have e2 : N.b * (N.i * N.b - N.d) * ⟪V 1, (x 4 - x 3) + ρ • (x 5 - x 3)⟫ =
        ((N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ) - (N.i * N.b - N.d) * (N.a - N.m)) * ⟪V 1, x 6 - x 3⟫ := by
      rw [s]; linear_combination (N.i * N.b - N.d) * w2 + (1 + N.b * ρ) * w3
    have key : ∀ {B C p e g : ℝ³}, p = N.a • C + N.b • e - N.m • g → B = N.i • p - N.d • e + N.f • g →
        det3 (0 - e) (p - e) (g - e) * det3 (B - e) (p - e) (g - e) = (1 + N.d - N.i - N.f) * (det3 p e g * det3 p e g) ∧
        N.a * (det3 (0 - e) (p - e) (g - e) * det3 (C - e) (p - e) (g - e)) = (N.a + N.b - 1 - N.m) * (det3 p e g * det3 p e g) := fun {B C p e g} hm hB => by
      have hC : C = N.a⁻¹ • (p - N.b • e + N.m • g) := by rw [hm]; match_scalars <;> field_simp <;> ring
      clear hm; subst hC hB
      constructor <;> simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> field_simp <;> ring
    have key := key R.hm R.hB
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at key
    have D2 := mul_self_pos.2 D
    rcases v with ⟨l, A1, A2⟩ | ⟨l, A1, A2⟩
    · left
      refine ⟨neg_of_mul_neg_right (e1 ▸ mul_neg_of_neg_of_pos (sub_neg.2 A1) t0) bl.le, neg_of_mul_neg_right (e2 ▸ mul_neg_of_neg_of_pos (sub_neg.2 A2) w0) bp.le, ?_, ?_⟩
      · rw [s, g1]; exact add_nonneg (mul_pos L.s10 g0).le (mul_nonneg ρ0 g2.le)
      · rw [key.1]; exact mul_pos (by linarith) D2
    · right
      refine ⟨nonneg_of_mul_nonneg_right (e1 ▸ mul_nonneg (sub_nonneg.2 A1) t0.le) bl, nonneg_of_mul_nonneg_right (e2 ▸ mul_nonneg (sub_nonneg.2 A2) w0.le) bp, pos_of_mul_pos_right (a := N.a) ?_ a0.le⟩
      rw [key.2]; exact mul_pos (by linarith) D2
  · change ⟪U 3, (x 2 - x 3) - ((N.m - N.b * Z) / N.a) • (x 6 - x 3) - ((1 - N.b * X) / N.a) • (x 5 - x 3)⟫ < 0
    have := val (U 3)
    have z : ⟪U 3, x 6 - x 3⟫ < 0 := by simpa using face_lt R.a3 6 3
    rw [face_eq R.a3 4 3, face_eq R.a3 5 3, sub_self, inner_zero_right] at this
    refine neg_of_mul_neg_right (a := N.a) ?_ a0.le
    rw [this]; linarith [mul_pos (mul_pos b0 Z0) (neg_pos.2 z)]
  · change ⟪U 4, (x 2 - x 3) - ((N.m - N.b * Z) / N.a) • (x 6 - x 3) - ((1 - N.b * X) / N.a) • (x 5 - x 3)⟫ ≤ 0
    have := val (U 4)
    rw [p1] at this
    refine nonpos_of_mul_nonpos_right (a := N.k * N.a) ?_ (mul_pos L.k0 a0)
    rw [mul_assoc, this]
    linarith [mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 h1)) p0.le, congrArg (N.b * Z * ·) p2]
  · change ⟪V 4, (x 2 - x 3) - ((N.m - N.b * Z) / N.a) • (x 6 - x 3) - ((1 - N.b * X) / N.a) • (x 5 - x 3)⟫ ≤ 0
    have := val (V 4)
    rw [q1] at this
    refine nonpos_of_mul_nonpos_right (a := N.J * N.a) ?_ (mul_pos L.J0 a0)
    rw [mul_assoc, this]
    linarith [mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 h2)) q0.le, congrArg (N.b * X * ·) q2]
  · change 0 ≤ ⟪V 0, (x 2 - x 3) - ((N.m - N.b * Z) / N.a) • (x 6 - x 3) - ((1 - N.b * X) / N.a) • (x 5 - x 3)⟫
    have := val (V 0)
    rw [r1, r2] at this
    refine nonneg_of_mul_nonneg_right (a := N.a) ?_ a0
    rw [this]
    linarith [mul_nonneg (mul_nonneg b0.le (sub_nonneg.2 h3)) r0.le]
  · refine le_of_mul_le_mul_left (a := N.b * N.m ^ 2) ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left main a0.le
    field_simp; linarith

/-! ### Three views that cancel, all at named places -/

/-- `u < G s1`. -/
theorem Nums.Label.u_lt {N : Nums} (R : N.Ring x U V) (L : N.Label) {G : ℝ} (hG : G * (N.b * N.f - N.d * N.m) = N.K) : (N.m * G + 1 - N.a) / N.b < G * N.s1 := by
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ (sub_pos.2 L.i1).ne'
  have l := sub_pos.2 L.L0
  have h := (OneLabel.faces R L.es hR).2.1
  rw [div_lt_iff₀ L.b0]
  refine lt_of_mul_lt_mul_right (a := N.b * N.f - N.d * N.m) ?_ l.le
  unfold Nums.K at hG
  have h1 := mul_pos (mul_pos L.b0 (sub_pos.2 L.i1)) (sub_pos.2 h)
  linarith [congrArg ((N.m - N.b * N.s1) * ·) hG, congrArg (N.b * (N.a - 1) * ·) hR]

/-- The hypotheses of `cancel_apcq_aedq` which do not follow from the faces and the label. The views are `e - X p - r g` with `r = m / b` and `X = 1 - F r`, the same moved by `-D g`, and by `ν (0 - 5)`. The best `ν` is the
smallest one with the two inequalities `r ≤ k ν` and `b (X + (1 - J) ν) ≤ 1 + c ν`. -/
def Nums.CancelsAtTheFoot (N : Nums) : Prop :=
  1 < N.J + N.c ∧ N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ ∃ F I G M r X D ν : ℝ, N.k * F = 1 - N.J - N.c ∧ N.J * I = 1 - N.c - N.k ∧ G * (N.b * N.f - N.d * N.m) = N.K ∧
    M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ N.b * r = N.m ∧ X + F * r = 1 ∧
    1 ≤ N.b * X ∧ N.s0 ≤ N.H * X + r ∧ M * (1 - N.b * X) < N.a ∧ 0 < N.a - 1 + N.b * (X + G * D) ∧ I * X + r + D < 1 ∧
    r ≤ N.k * ν ∧ N.b * (X + (1 - N.J) * ν) ≤ 1 + N.c * ν ∧ (1 - N.H) * ν + N.s0 < N.H * X + r ∧
    0 < D ∧ ν * (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) < N.b * D ∧ ν * (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1)) < (N.J * N.b + N.c) * D

theorem J_cancelsAtTheFoot {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.CancelsAtTheFoot) : Loc x := by
  obtain ⟨Jc, Δ, F, I, G, M, r, X, D, ν, hF, hI, hG, hM, hr, hX, x1, x5, x6, x1', x9, t3, t7, t5, D0, D1, D2⟩ := h
  intro B
  have b0 := L.b0
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ (sub_pos.2 L.i1).ne'
  obtain ⟨R1, Vs, -⟩ := BipyramidOutlineRows.faces (R.map B) L.es hR L.e2 L.e1 hG hM
  have eF : (1 - N.J - N.c) / N.k = F := by rw [← hF, mul_div_cancel_left₀ _ L.k0.ne']
  have eI : (1 - N.c - N.k) / N.J = I := by rw [← hI, mul_div_cancel_left₀ _ L.J0.ne']
  have er : N.m / N.b = r := by rw [← hr, mul_div_cancel_left₀ _ b0.ne']
  have F0 : F < 0 := neg_of_mul_neg_right (by rw [hF]; linarith) L.k0.le
  have u : N.b * ((N.m * G + 1 - N.a) / N.b) = N.m * G + 1 - N.a := mul_div_cancel₀ _ b0.ne'
  have v : N.b * ((M + N.m - N.a) / N.b) = M + N.m - N.a := mul_div_cancel₀ _ b0.ne'
  have a0 := L.a0
  refine ThreeViewsAtTheCorners.cancel_apcq_aedq (R.map B) Vs ?_ (one_pos.trans R1) ?_ (by rw [eF]; exact F0) Δ (X := X) (D := D) (ν := ν) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ D0 D1 D2
  · rw [div_lt_one L.J0]; linarith [L.big]
  · rw [lt_div_iff₀ b0]; linarith [L.mb]
  · rw [eF, er]; linarith
  · rw [div_le_iff₀' b0]; exact x1
  · rw [er]; linarith
  · rw [er]; refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith [congrArg (G * ·) hr]
  · rw [er]; refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith [congrArg (G * ·) hr]
  · rw [er]; refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith
  · rw [er, eI]; linarith
  · rw [er]; exact t3
  · rw [le_div_iff₀ b0]; linarith
  · rw [er]; linarith [congrArg (ν * ·) L.e1]

/-- The hypotheses of `cancel_apcq_bpdq_bpeq` which do not follow from the faces and the label. `(X, Z)` is a point of the open polygon of the views `e - X p - Z g` with the outline `0 5 2 6`; the last inequality says that
`X + Z` is large enough. Read `η = 1 - J - k`. The largest `X + Z` is often at the corner where the faces `045` and `046` are seen from the side. -/
def Nums.CancelsFarOut (N : Nums) : Prop :=
  N.J + N.k < 1 ∧ N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ N.i + N.f < 1 + N.d ∧ 1 - N.J - N.k < N.c * N.s1 ∧ ∃ G M X Z : ℝ, G * (N.b * N.f - N.d * N.m) = N.K ∧
    M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ N.m * G < N.a - 1 ∧ M + N.m < N.a ∧
    1 ≤ N.b * X ∧ N.m ≤ N.b * Z ∧ N.k * X + (1 - N.J - N.c) * Z < N.k ∧ (1 - N.c - N.k) * X + N.J * Z < N.J ∧
    N.m * G + 1 - N.a < N.b * (X + G * Z) ∧ M + N.m - N.a < N.b * (M * X + Z) ∧ N.s0 ≤ N.H * X + Z ∧
    (1 - N.J - N.k) * (1 - N.s1) < (N.c * N.s1 - (1 - N.J - N.k)) * (X + Z - 1)

theorem J_cancelsFarOut {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.CancelsFarOut) : Loc x := by
  obtain ⟨η, Δ, l, cs, G, M, X, Z, hG, hM, hu, hv, x1, x2, x4, x9, xu, xv, x5, main⟩ := h
  intro B
  have b0 := L.b0
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ (sub_pos.2 L.i1).ne'
  obtain ⟨R1, Vs, -⟩ := BipyramidOutlineRows.faces (R.map B) L.es hR L.e2 L.e1 hG hM
  have eF : N.k * ((1 - N.J - N.c) / N.k) = 1 - N.J - N.c := mul_div_cancel₀ _ L.k0.ne'
  have eI : N.J * ((1 - N.c - N.k) / N.J) = 1 - N.c - N.k := mul_div_cancel₀ _ L.J0.ne'
  have u : N.b * ((N.m * G + 1 - N.a) / N.b) = N.m * G + 1 - N.a := mul_div_cancel₀ _ b0.ne'
  have v : N.b * ((M + N.m - N.a) / N.b) = M + N.m - N.a := mul_div_cancel₀ _ b0.ne'
  refine ThreeViewsAtTheCorners.cancel_apcq_bpdq_bpeq (R.map B) Vs R1 L.H1 L.s10 ?_ Δ (by linarith [L.T1, mul_pos L.d0 L.s10]) l η (div_neg_of_neg_of_pos (by linarith) b0) (L.u_lt R hG)
    (div_neg_of_neg_of_pos (by linarith) b0) (X := X) (Z := Z) ?_ ?_ ?_ ?_ ?_ ?_ (by linarith) cs main
  · rw [lt_div_iff₀ b0]; linarith [L.mb]
  · rw [div_le_iff₀' b0]; exact x1
  · rw [div_le_iff₀' b0]; exact x2
  · refine pos_of_mul_pos_right (a := N.k) ?_ L.k0.le
    linarith [congrArg (Z * ·) eF]
  · refine pos_of_mul_pos_right (a := N.J) ?_ L.J0.le
    linarith [congrArg (X * ·) eI]
  · refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith
  · refine neg_of_mul_neg_right (a := N.b) ?_ b0.le
    linarith

/-- The hypotheses of `J_cancelsAtTheFoot` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.CancelsAtTheFoot :=
  ⟨⟨(17 / 14), (10 / 7), (1 / 7), (5 / 7), (4 / 7), (5 / 14), (11 / 14), (9 / 7), (3 / 14), (125 / 134), (11 / 268), (1 / 32)⟩, by constructor <;> norm_num, by norm_num, by norm_num, (-5), (-7 / 11), (2 / 3), (15 / 22), (1 / 10), (3 / 2), (1), (7 / 6), by norm_num [Nums.K]⟩

/-- The hypotheses of `J_cancelsFarOut` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.CancelsFarOut :=
  ⟨⟨(59419 / 29696), (17 / 4), (471 / 1024), (29 / 61), (337 / 244), (2649 / 4148), (143 / 271), (194 / 271), (2118 / 4607), (7383 / 7855), (8263 / 133535), (1 / 17)⟩, by constructor <;> norm_num, by norm_num, by norm_num, by norm_num, by norm_num, (681997 / 1673677), (-22357 / 24128), (1), (1), by norm_num [Nums.K]⟩

/-- **The view from `3` to `2` cancels.** The hypotheses of `cancel_behind`, without existence: the first three signs of alternative A, `K ≥ 0`, `b ≤ 1`, `b s0 < H`, and two inequalities. `J b - 1 + c + k` is `J` times the largest tilt. -/
structure Nums.CancelsBehind (N : Nums) : Prop where
  b1 : N.b ≤ 1
  Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)
  K0 : 0 ≤ N.K
  A1 : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0
  A2 : 1 - N.c - N.k + N.J * (N.m - N.b) < 0
  h : N.b * N.s0 < N.H
  C : N.c * N.m * (N.J * (N.a - N.m)) < (N.c - N.b * (1 - N.J - N.k)) * (N.J * N.b - 1 + N.c + N.k)
  Q : N.m * (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1) + N.k * N.b + N.m * N.c) * (N.J * (N.a - N.m)) <
    ((N.a - N.m) * N.k * N.b + N.m * (N.c - N.b * (1 - N.J - N.k))) * (N.J * N.b - 1 + N.c + N.k)

theorem J_cancelsBehind {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.CancelsBehind) : Loc x := by
  obtain ⟨b1, Δ, K0, A1, A2, h, C, Q⟩ := h
  intro B
  have b0 := L.b0
  have m0 := L.m0
  have J0 := L.J0
  have hR : (1 - N.i) * ((N.f - N.d * N.s1) / (1 - N.i)) = N.f - N.d * N.s1 := mul_div_cancel₀ _ (sub_pos.2 L.i1).ne'
  have l := sub_pos.2 L.L0
  have p := sub_pos.2 L.di
  obtain ⟨R1, Vs, -⟩ := BipyramidOutlineRows.faces (R.map B) L.es hR L.e2 L.e1 (div_mul_cancel₀ N.K l.ne') (div_mul_cancel₀ (N.b * (1 - N.f) + N.d * (N.m - N.a)) p.ne')
  have Jc : 1 < N.J + N.c := by
    by_contra! q
    linarith [mul_nonneg (sub_nonneg.2 b1) L.k0.le, mul_nonneg m0.le (sub_nonneg.2 q)]
  have g0 : 0 < N.c - N.b * (1 - N.J - N.k) := by
    have h1 := mul_lt_mul_of_pos_left (show 1 - N.J - N.k < N.c * N.s1 by linarith [L.R1]) b0
    have h2 := mul_nonneg (mul_nonneg L.c0.le L.s10.le) (sub_nonneg.2 b1)
    linarith [mul_pos L.c0 (sub_pos.2 L.s11)]
  have am : 0 < N.a - N.m := pos_of_mul_pos_right (a := N.c) (by linarith) L.c0.le
  have q0 : 0 < (N.a - N.m) * N.k * N.b + N.m * (N.c - N.b * (1 - N.J - N.k)) := add_pos (mul_pos (mul_pos am L.k0) b0) (mul_pos m0 g0)
  have Ja := mul_pos J0 am
  obtain ⟨T, hT⟩ : ∃ T, T = (N.J * N.b - 1 + N.c + N.k) / (N.J * (N.a - N.m)) := ⟨_, rfl⟩
  have eT : N.J * (N.a - N.m) * T = N.J * N.b - 1 + N.c + N.k := by rw [hT]; exact mul_div_cancel₀ _ Ja.ne'
  obtain ⟨s, h1, h2, h3⟩ : ∃ s, N.c * N.m / (N.c - N.b * (1 - N.J - N.k)) ≤ s ∧
      N.m * (N.c * (N.a - 1 - N.m) - N.b * (N.J + N.k - 1) + N.k * N.b + N.m * N.c) / ((N.a - N.m) * N.k * N.b + N.m * (N.c - N.b * (1 - N.J - N.k))) ≤ s ∧ s < T :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_lt (by rw [hT, div_lt_div_iff₀ g0 Ja]; linarith) (by rw [hT, div_lt_div_iff₀ q0 Ja]; linarith)⟩
  rw [div_le_iff₀ g0] at h1
  rw [div_le_iff₀ q0] at h2
  have s0' : 0 ≤ s := nonneg_of_mul_nonneg_left (b := N.c - N.b * (1 - N.J - N.k)) ((mul_pos L.c0 m0).le.trans h1) g0
  have eI : N.J * ((1 - N.c - N.k) / N.J) = 1 - N.c - N.k := mul_div_cancel₀ _ J0.ne'
  have lt : (N.a - N.m) * s - N.m < N.b - N.m - (1 - N.c - N.k) / N.J := by
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ J0.le
    linarith [mul_lt_mul_of_pos_left h3 Ja]
  have g1 : 0 ≤ (N.a - N.m) * s - N.m := nonneg_of_mul_nonneg_right (a := N.c) (by linarith [mul_nonneg (sub_pos.2 Δ).le s0']) L.c0
  obtain ⟨w, w1, w2⟩ := exists_between lt
  have ew : N.b * (w / N.b) = w := mul_div_cancel₀ _ b0.ne'
  exact ThreeViewsAtTheCorners.cancel_behind (R.map B) Vs (div_nonneg K0 l.le) (one_pos.trans R1) (by rw [lt_div_iff₀ b0]; linarith [L.mb]) b1 Jc Δ A1 A2 h (D := w / N.b) s0'
    (by linarith) (by linarith) (div_nonneg (g1.trans w1.le) b0.le) (by rw [ew]; exact w1) (by rw [ew]; exact w2)

/-- `BipyramidWithOneLabelAndAShapeBoundIsLocallyRupert`: what does not follow from the faces and the label. -/
theorem J_oneLabel {N : Nums} (R : N.Ring x U V) (L : N.Label) (K : 0 < N.K) (l : 1 + N.d < N.i + N.f) (q1 : (N.a - 1) * N.f ≤ (1 - N.i) * N.m) (q2 : 1 - N.f < N.i * (N.a - N.m))
    (n : N.m < N.a - 1 + N.b) (h1 : (N.a + N.b - 1) * (1 - N.f) ≤ N.m * (N.i - N.d))
    (h2 : ((1 - N.i) * N.m - (N.a - 1) * N.f) * ((N.a - 1) * (N.f - N.d * N.s1) - (1 - N.i) * (N.m - N.b * N.s1)) < N.s1 * ((N.a - 1) - (N.m - N.b * N.s1)) * N.K) : Loc x := by
  unfold Nums.K at K h2
  exact bipyramidWithOneLabelAndAShapeBoundIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1 R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.s10 L.mb
    (by linarith) q1 (by linarith) (.inl (by linarith)) (by linarith) n h1 h2

/-- If `b < 1` and `H ≤ s0`, then `1 + d ≤ i + f`. (The other sign of `s0 - H` is `J_apexEdge45`.) -/
theorem Nums.Label.wide_of_b {N : Nums} (L : N.Label) (b1 : N.b < 1) (h : N.H ≤ N.s0) : 1 + N.d ≤ N.i + N.f := by
  by_contra! q
  have h1 : N.i * (1 - N.H) < N.d * (1 - N.s0) := by linarith [L.e2]
  have h0 := mul_pos L.i0 (sub_pos.2 L.H1)
  have s0 : 0 < 1 - N.s0 := pos_of_mul_pos_right (h0.trans h1) L.d0.le
  linarith [mul_pos (sub_pos.2 L.di) s0, mul_pos (mul_pos L.i0 (sub_pos.2 b1)) s0, mul_nonneg L.i0.le (sub_nonneg.2 h)]

/-- The second inequality of `J_ringEdge` or the inequality of `J_shortEdge`. No `b`, no alternative and no `K` is needed. -/
theorem Nums.Label.short_of_ring {N : Nums} (L : N.Label) (Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m)) (h : N.H ≤ N.s0) (Jc : 1 ≤ N.J + N.c) (km : N.J * N.m < N.k)
    (q : N.i * (N.a - N.m) ≤ 1 - N.f) : N.d * (N.m - N.b * N.s1) < N.b ^ 2 * N.s1 * (1 - N.i) := by
  have b0 := L.b0
  have c0 := L.c0
  have p := sub_pos.2 L.di
  have C0 : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1))
  have h1 := sub_pos.2 L.H1
  have s00 := L.s10.trans L.s01
  -- `J m < 1 - H`
  have m1 : N.J * N.m < 1 - N.H := by
    have e1 := mul_nonneg (sub_nonneg.2 L.J1.le) (sub_nonneg.2 h)
    have e2 := mul_nonneg (sub_nonneg.2 Jc) s00.le
    linarith [L.e1]
  -- `s0` is large
  have E : N.i * (1 - N.H) * (N.c + N.b * N.J) < (N.i * N.b - N.d) * N.c * N.s0 := by
    have e1 := mul_le_mul_of_nonneg_left q c0.le
    have e2 := mul_lt_mul_of_pos_left Δ L.i0
    linarith [congrArg (N.c * ·) L.e2, congrArg (N.i * N.b * ·) L.e1]
  have es : N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) = (N.c * (1 - N.i) + N.d * (1 - N.J)) * N.s0 - (N.J - N.i) * (1 - N.H) := by
    linear_combination L.es + (1 - N.J) * L.e2 - (1 - N.i) * L.e1
  -- `s1 b > 1 - H`
  have S : 1 - N.H < N.b * N.s1 := by
    refine lt_of_mul_lt_mul_left (a := (N.i * N.b - N.d) * N.c * (N.c * (1 - N.i) + N.d * (1 - N.J))) ?_ (mul_pos (mul_pos p c0) C0).le
    have e1 := mul_pos b0 (mul_pos C0 (sub_pos.2 E))
    have J1 := sub_pos.2 L.J1
    have e2 : 0 < N.b * (1 - N.H) * (N.b * N.i * N.J * N.d * (1 - N.J) + N.b * N.c * N.i * N.i * (1 - N.J) + (N.J - N.i) * N.c * N.d) :=
      mul_pos (mul_pos b0 h1) (add_pos (add_pos (mul_pos (mul_pos (mul_pos (mul_pos b0 L.i0) L.J0) L.d0) J1) (mul_pos (mul_pos (mul_pos (mul_pos b0 c0) L.i0) L.i0) J1))
        (mul_pos (mul_pos (sub_pos.2 L.iJ) c0) L.d0))
    have e3 := mul_pos (mul_pos (mul_pos h1 c0) C0) L.d0
    linarith [congrArg ((N.i * N.b - N.d) * N.c * N.b * ·) es]
  have t : N.d * N.m < (N.d + N.b * (1 - N.i)) * (1 - N.H) := by
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ L.J0.le
    have e1 := mul_lt_mul_of_pos_left m1 L.d0
    have e2 : 0 < N.J * (N.b * (1 - N.i)) - N.d * (1 - N.J) := by
      linarith [mul_pos p (sub_pos.2 L.J1), mul_pos b0 (sub_pos.2 L.iJ)]
    linarith [mul_pos e2 h1]
  have e3 := mul_lt_mul_of_pos_left S (add_pos L.d0 (mul_pos b0 (sub_pos.2 L.i1)))
  linarith

/-- The hypotheses of `BipyramidWithAShortPentagonCancellationIsLocallyRupert` which do not follow from the faces and the label. `X` is the position of the view of the pentagon `1 2 3 4 6`. -/
def Nums.Pentagon (N : Nums) : Prop :=
  N.i + N.f < 1 + N.d ∧ N.m * (1 - N.i) < (N.a - 1) * N.f ∧ N.b * N.s0 < N.m ∧ N.m ≤ N.b ∧ 0 ≤ N.i * (N.b - N.m) + N.f - N.d ∧
  ∃ M X : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ M + N.m < N.a ∧ N.a - 1 ≤ N.b * X ∧ N.m < N.b * (N.s0 + N.H * X) ∧
    N.J * N.m < N.b * (N.J + (1 - N.c - N.k) * X) ∧ N.b * (M * X) + M < N.a ∧
    (1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0 < N.b * (N.k * X * (1 - N.s0))

theorem J_pentagon {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.Pentagon) : Loc x := by
  obtain ⟨l, hu, rs, mb, turn, M, X, hM, hv, hX, t0, t4, t1, main⟩ := h
  have b0 := L.b0
  have J0 := L.J0
  refine bipyramidWithAShortPentagonCancellationIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k M N.H N.s0 X
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 hM L.e2 L.e1
    (by linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]) l hu (by linarith) mb turn
    (div_neg_of_neg_of_pos (by linarith) b0) ((div_le_iff₀' b0).2 hX) ((div_lt_iff₀' b0).2 t0) ?_ ?_ ?_
  · rw [div_lt_iff₀' b0]
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ J0.le
    have : N.J * ((1 - N.c - N.k) / N.J * X) = (1 - N.c - N.k) * X := by rw [← mul_assoc, mul_div_cancel₀ _ J0.ne']
    linarith [congrArg (N.b * ·) this]
  · rw [← sub_pos] at t1 ⊢
    have : N.m / N.b - (M * X + (M + N.m - N.a) / N.b) = (N.a - (N.b * (M * X) + M)) / N.b := by field_simp; ring
    rw [this]; exact div_pos t1 b0
  · rw [← sub_pos] at main ⊢
    have : N.k * X * (1 - N.s0) - ((1 - N.J) * (N.m / N.b - N.s0) + (N.c + N.k) * (1 - N.m / N.b) * N.s0) =
        (N.b * (N.k * X * (1 - N.s0)) - ((1 - N.J) * (N.m - N.b * N.s0) + (N.c + N.k) * (N.b - N.m) * N.s0)) / N.b := by field_simp
    rw [this]; exact div_pos main b0

/-- The hypotheses of `BipyramidWithAFacePlaneSlopeIsLocallyRupert` which do not follow from the faces and the label. `M` is the letter of the face `126`, `r = m / b` is the height of the plane of the face `235`,
`s` is the lower view of the outline `0 5 3 6`, and `l < L` are two views in that plane. -/
def Nums.SlopeInTheFacePlane (N : Nums) : Prop :=
  N.i + N.f ≤ 1 + N.d ∧ N.m * (1 - N.i) < (N.a - 1) * N.f ∧ 1 ≤ N.c + N.k ∧
  ∃ M r s l L : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ r * N.b = N.m ∧ M + N.m < N.a ∧ N.s0 < s ∧ s < r ∧ N.k + N.c * r ≤ 1 ∧
    N.b * s * (1 - N.J - N.c) < N.k * (N.b - 1) ∧ 0 ≤ l ∧ N.a < M * (N.b * l + 1) ∧ r < N.H * l + N.s0 ∧ l < L ∧ r < 1 + (1 - N.c - N.k) / N.J * L ∧
    N.c ≤ N.b * (N.J + (N.c + N.k - 1) + s * (1 - N.k - N.c * r) / r) ∧
    (s * (N.c - N.c * s - (1 - N.k) * (1 - s / r) - N.c / N.b) + (1 - N.k) / N.b + (1 - N.k) * s * l / r) * (l / (r * (L - l) * (1 - s))) + (1 - N.k) * s * l / r ^ 2 < N.J

theorem J_slope {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.SlopeInTheFacePlane) : Loc x := by
  obtain ⟨fd, hu, ck, M, r, s, l, L', hM, rb, v0, ss, sr, kr, Fs, l0, lN, lH, lL, LI, cJ, main⟩ := h
  have lab : (1 - N.i) * N.k ≤ (1 - N.J) * N.f := by
    linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]
  exact bipyramidWithAFacePlaneSlopeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k M N.H N.s0 r s l L'
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 hM L.e2 L.e1 rb lab fd hu v0 ss sr ck kr Fs l0 lN lH lL LI cJ main

/-- The hypotheses of `BipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert` which do not follow from the faces and the label: the same letters as in `Nums.SlopeInTheFacePlane`, and `t = 1 - k - c r`. -/
def Nums.TwoSlopesInTheFacePlane (N : Nums) : Prop :=
  1 ≤ N.c + N.k ∧
  ∃ M r s l L t : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ r * N.b = N.m ∧ N.s0 < s ∧ s ≤ r ∧
    N.b * s * (1 - N.J - N.c) < N.k * (N.b - 1) ∧ N.b * r * (1 - N.J - N.c) < N.k * (N.b - 1) ∧ 0 ≤ l ∧ N.a < M * (N.b * l + 1) ∧ r < N.H * l + N.s0 ∧ l < L ∧
    r < 1 + (1 - N.c - N.k) / N.J * L ∧ N.k + N.c * r + t = 1 ∧ 0 ≤ t ∧ t ≤ N.J ∧ (1 - N.c / N.b) * t ^ 2 ≤ (t + N.c * (r - s)) * (N.J - N.c * l) ∧
    t * ((r - s) * (N.J - t) + ((1 - t) * t + N.c * (r - s)) / N.b) * (l / (r * (L - l) * (1 - s))) < (t + N.c * (r - s)) * (N.J - N.c * l) - t ^ 2 * N.J

theorem J_twoSlopes {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.TwoSlopesInTheFacePlane) : Loc x := by
  obtain ⟨ck, M, r, s, l, L', t, hM, rb, ss, sr, Fs, Fr, l0, lN, lH, lL, LI, ht, t0, tJ, cU, main⟩ := h
  have lab : (1 - N.i) * N.k ≤ (1 - N.J) * N.f := by
    linarith [L.es, mul_pos L.s10 (add_pos (mul_pos L.c0 (sub_pos.2 L.i1)) (mul_pos L.d0 (sub_pos.2 L.J1)))]
  exact bipyramidWithTwoSlopesAlongAFacePlaneIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k M N.H N.s0 r s l L' t
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 hM L.e2 L.e1 rb lab ss sr ck Fs Fr l0 lN lH lL LI ht t0 tJ cU main

/-- `BipyramidWithALowCeilingAtAnApexEdgeIsLocallyRupert`: what does not follow from the faces and the label. -/
def Nums.WallHeight (N : Nums) : Prop := 0 < N.K ∧ ∃ u : ℝ, CeilingAtAnApexEdge N.a N.b N.m N.J N.c N.k N.H N.s0 u ∧ u < N.s1

/-- `BipyramidWithTheHeightsOfBothApexEdgesIsLocallyRupert`: what does not follow from the faces and the label. `M` is the letter of the face `126`, `R` belongs to the face `015`. -/
def Nums.BothHeights (N : Nums) : Prop := 0 < N.K ∧ ∃ M R u : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ 0 < M ∧ (1 - N.i) * R = N.f - N.d * N.s1 ∧
  CeilingAtAnApexEdge N.a N.b N.m N.J N.c N.k N.H N.s0 u ∧ ((N.b * N.s1 < R ∧ (R - N.b * N.s1) * u < (N.a - N.m) * N.s1) ∨ (R ≤ N.b * N.s1 ∧ R - N.b * N.s1 < N.a - N.m))

/-- `BipyramidWithAHeightAtAnApexEdgeAndAViewTiltedFromARingEdgeIsLocallyRupert` or its case at the ring edge itself (`ApexEdges.ringEdge`). -/
def Nums.HeightAtTheEdge (N : Nums) : Prop := 0 < N.K ∧ N.i + N.f ≤ 1 + N.d ∧ N.m * (1 - N.i) < (N.a - 1) * N.f ∧
  ∃ M : ℝ, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ M + N.m < N.a ∧
    ((1 - N.i + N.d) * (N.m - N.b * N.s1) < (N.a - 1) * N.f ∨
      ∃ G y u : ℝ, G * (N.b * N.f - N.d * N.m) = N.K ∧ 0 ≤ y ∧ (N.m * G + 1 - N.a) / N.b + G * y < 0 ∧ (M + N.m - N.a) / N.b + y < 0 ∧ 0 < 1 + (1 - N.J - N.c) / N.k * y ∧
        CeilingAtAnApexEdge N.a N.b N.m N.J N.c N.k N.H N.s0 u ∧
        ∀ s, N.s1 ≤ s → s ≤ u → ((1 - N.i + N.d) * s + (1 - N.i) * y) * (N.m - N.b * s) + (N.a - 1) * N.d * y * s < (N.a - 1) * N.f * (s + y))

/-- `BipyramidWithABoundedApexEdgeIsLocallyRupert`: what does not follow from the faces and the label. The view `e + x p - z g` has the outline `0 5 3 4`, `B` bounds the apex edge and `h` the height. -/
def Nums.BoundedApexEdge (N : Nums) : Prop := ∃ x z h B : ℝ, 0 < x ∧ N.b * z < N.m ∧ (N.f - N.d * N.s1) / (1 - N.i) * x + N.s1 < z ∧
  0 < 1 + x - (1 - N.J - N.c) / N.k * z ∧ 1 + (1 - N.c - N.k) / N.J * x < z ∧ BoundOfTheApexEdge N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 B ∧
  HeightAlongTheApexDirection N.a N.b N.m N.i N.d N.J N.c N.k N.H N.s0 N.s1 h ∧ h + x * B < z

/-- `BipyramidWithParallelFacesIsLocallyRupert` in the letters of the main class: the faces `236` and `045` are parallel. -/
def Nums.ParallelFaces (N : Nums) : Prop :=
  N.b = 1 ∧ N.J + N.c = 1 ∧ N.c < 1 ∧ N.c * N.a < N.c * N.m + N.k ∧ N.m < N.a ∧ N.m < N.c * N.m + N.k ∧ N.i - N.d + N.f - N.d * N.m < 1 + (N.i - N.d) * (N.c * N.m + N.k)

theorem J_wallHeight {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.WallHeight) : Loc x := by
  obtain ⟨K, u, C, us⟩ := h
  exact bipyramidWithALowCeilingAtAnApexEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 u
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K C us

theorem J_bothHeights {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.BothHeights) : Loc x := by
  obtain ⟨K, M, R', u, hM, M0, hR, C, h⟩ := h
  exact bipyramidWithTheHeightsOfBothApexEdgesIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 M R' u
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K hM M0 hR C h

theorem J_heightAtTheEdge {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.HeightAtTheEdge) : Loc x := by
  obtain ⟨K, fd, hu, M, hM, v0, h | ⟨G, y, u, hG, y0, uy, vy, Fy, C, main⟩⟩ := h
  · intro A
    have W : MinimalityExtra.StoppedWall.Ring x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k :=
      ⟨R.a0, R.a1, R.a2, R.a3, R.a4, R.b0, R.b1, R.b2, R.b3, R.b4, R.hm, R.hA, R.hB, L.c0, L.d0, L.iJ, L.J1⟩
    exact MinimalityExtra.ApexEdges.ringEdge (W.map A) ⟨L.e1, L.e2, L.es, L.s10, L.mb, L.v1, K⟩ hM fd hu v0 h
  · exact bipyramidWithAHeightAtAnApexEdgeAndAViewTiltedFromARingEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 M G y u
      R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K hM hG fd hu v0 y0 uy vy Fy C main

theorem J_boundedApexEdge {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.BoundedApexEdge) : Loc x := by
  obtain ⟨y, z, h, B, y0, zr, h0, h4, h9, bd, ht, main⟩ := h
  exact bipyramidWithABoundedApexEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 y z h B
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es y0 zr h0 h4 h9 bd ht main

theorem J_parallel {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.ParallelFaces) : Loc x := by
  obtain ⟨b1, Jc, c1, q1, q2, q3, q4⟩ := h
  let σ : Fin 7 → Fin 7 := ![1, 0, 4, 3, 2, 5, 6]
  have hσ : Function.Injective σ := by decide
  have hm : x 5 - x 3 = N.a • (x 2 - x 3) + (x 4 - x 3) - N.m • (x 6 - x 3) := by simpa only [b1, one_smul] using R.hm
  have he : x 4 - x 3 = (x 5 - x 3) - N.a • (x 2 - x 3) + N.m • (x 6 - x 3) := by rw [hm]; module
  have eJ : N.J = 1 - N.c := by linarith
  refine Loc.of_comp hσ (bipyramidWithParallelFacesIsLocallyRupert (fun i => x (σ i)) ![U 0, U 4, U 3, U 2, U 1] ![V 0, V 4, V 3, V 2, V 1]
    (N.i - N.d) (N.d * N.a) (N.f - N.d * N.m) (N.c * N.a) (N.c * N.m + N.k) N.a N.m
    (rename R.a0 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a1 σ (by decide))
    (rename R.b0 σ (by decide)) (rename R.b4 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.b2 σ (by decide)) (rename R.b1 σ (by decide))
    ?_ ?_ ?_ (mul_pos L.d0 L.a0) (mul_pos L.c0 L.a0) (by simpa only [one_mul] using mul_lt_mul_of_pos_right c1 L.a0) q1 q2 q3 (by linarith))
  · change x 1 - x 3 = (N.i - N.d) • (x 5 - x 3) + (N.d * N.a) • (x 2 - x 3) + (N.f - N.d * N.m) • (x 6 - x 3)
    rw [R.hB, he]; module
  · change x 0 - x 3 = (x 5 - x 3) - (N.c * N.a) • (x 2 - x 3) + (N.c * N.m + N.k) • (x 6 - x 3)
    rw [R.hA, he, eJ]; module
  · change x 4 - x 3 = (x 5 - x 3) - N.a • (x 2 - x 3) + N.m • (x 6 - x 3)
    exact he

/-- `BipyramidWithATranslatedViewIsLocallyRupert`: what does not follow from the faces and the label. The views `p - h e + η g` and `p + (t - h) e + η g`; `M` is the letter of the face `126`. -/
def Nums.TranslatedView (N : Nums) : Prop := ∃ R G M h η t : ℝ, (1 - N.i) * R = N.f - N.d * N.s1 ∧ G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) ∧
  M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧ N.i + N.f ≤ 1 + N.d ∧ (M + N.m - N.a) / N.b < 0 ∧
  0 < η ∧ 0 < 1 - h + η ∧ 0 < 1 - (N.m * G + 1 - N.a) / N.b * h + G * η ∧ 1 - h + (1 - N.J - N.c) / N.k * η < 0 ∧ N.H - N.s0 * h + η < 0 ∧
  M - (M + N.m - N.a) / N.b * h + η < 0 ∧ N.m / N.b * h < η ∧ 1 + (N.m * G + 1 - N.a) / N.b * (t - h) + G * η < 0 ∧ 0 < 1 + t - h + (1 - N.J - N.c) / N.k * η ∧
  0 < N.H + N.s0 * (t - h) + η ∧ 0 < (1 - N.c - N.k) / N.J + t - h + η ∧
  (N.s1 * (1 + N.d - N.i - N.f) * t < (N.i + N.f - 1 - N.d * N.s1) * (1 - h + η) ∨ 1 ≤ N.f ∧ N.s1 * (1 + N.d - N.i - N.f) * t < (R - 1) * (1 - h + η))

/-- `BipyramidWithTwoLimitViewsAndASquareIsLocallyRupert`: what does not follow from the faces and the label. `G`, `M` are the letters of the faces `125`, `126`. -/
def Nums.TwoLimitViews (N : Nums) : Prop := ∃ R G M δ x0 z0 t l x z σ τ μ : ℝ, (1 - N.i) * R = N.f - N.d * N.s1 ∧
  G * (N.b * N.f - N.d * N.m) = N.b * (1 - N.i) - N.d * (N.a - 1) ∧ M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) ∧
  1 ≤ N.J + N.c ∧ 1 < N.c + N.k ∧ N.m ≤ N.b ∧ δ * N.k = N.J + N.c - 1 ∧
  0 ≤ x0 ∧ N.b * z0 ≤ N.m ∧ R * x0 + N.s1 < z0 ∧ 1 + (1 - N.c - N.k) / N.J * x0 ≤ z0 ∧
  1 + (1 - N.c - N.k) / N.J * l = N.m / N.b ∧ R * l + N.s1 < N.m / N.b ∧
  0 < t ∧ 0 < t + (N.m * G + 1 - N.a) / N.b ∧ 0 < M * t + (M + N.m - N.a) / N.b ∧ 0 < 1 + (1 - N.c - N.k) / N.J * t ∧
  0 < G + (N.m * G + 1 - N.a) / N.b * δ ∧ 0 < 1 + (M + N.m - N.a) / N.b * δ ∧
  x * (1 + δ * z0) = x0 ∧ z * (1 + δ * z0) = z0 ∧ σ * (1 + N.m / N.b * δ + l) = (1 + t) * l ∧ τ = (1 + t) * (1 / (1 + δ) - N.m / N.b / (1 + N.m / N.b * δ + l)) ∧
  0 ≤ μ ∧ μ * (1 + σ) ≤ 1 + x ∧ 0 ≤ x - t + μ * (t - σ) ∧
  N.k / N.J * z * (N.a - 1 + N.b + N.m * δ) < (N.k / N.J * (1 + x) - μ * τ) * N.m ∧
  (N.k / N.J + z - μ / (1 + δ)) * (N.a - 1 + N.b + N.m * δ) ≤ (N.k / N.J * (1 + x) - μ * τ) * (N.b + N.m * δ)

theorem J_translatedView {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.TranslatedView) : Loc x := by
  obtain ⟨R', G, M, h, η, t, hR, hG, hM, fd, v0, η0, h1, wG, wF, wH, wN, wr, yu, yF, yH, yI, main⟩ := h
  have lab : (1 - N.i) * N.k ≤ (1 - N.J) * N.f := by
    have : 0 ≤ N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
      mul_nonneg L.s10.le (add_nonneg (mul_nonneg L.c0.le (by linarith [L.iJ, L.J1])) (mul_nonneg L.d0.le (by linarith [L.J1])))
    linarith [L.es]
  exact bipyramidWithATranslatedViewIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 R' G M h η t
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es hR hG hM lab fd v0 η0 h1 wG wF wH wN wr yu yF yH yI main

theorem J_twoLimitViews {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.TwoLimitViews) : Loc x := by
  obtain ⟨R', G, M, δ, x0, z0, t, l, x', z, σ, τ, μ, hR, hG, hM, cJ, ck, mb, hδ, x00, zr, h0, h9, hl, h0l, t0, tu, tv, tI, gu, vv, hx, hz, hσ, hτ, μ0, m1, m2, w1, w2⟩ := h
  have lab : (1 - N.i) * N.k ≤ (1 - N.J) * N.f := by
    have : 0 ≤ N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J)) :=
      mul_nonneg L.s10.le (add_nonneg (mul_nonneg L.c0.le (by linarith [L.iJ, L.J1])) (mul_nonneg L.d0.le (by linarith [L.J1])))
    linarith [L.es]
  exact bipyramidWithTwoLimitViewsAndASquareIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 R' G M δ x0 z0 t l x' z σ τ μ
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es hR hG hM lab cJ ck mb hδ x00 zr h0 h9
    hl h0l t0 tu tv tI gu vv hx hz hσ hτ μ0 m1 m2 w1 w2

/-- `BipyramidWithAFarViewAlongAnApexEdgeIsLocallyRupert`: what does not follow from the faces and the label. The views `p - b e + m g` and `p - b e - z g`. -/
def Nums.FarCut (N : Nums) : Prop := ∃ z : ℝ, N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ (1 - N.i) * N.m < (N.a - 1) * N.f ∧ 1 - N.f < N.i * (N.a - N.m) ∧
  N.i + N.f ≤ 1 + N.d ∧ 1 - N.b + (1 - N.J - N.c) / N.k * N.m < 0 ∧ N.b * N.s0 < N.H + N.m ∧ (1 - N.c - N.k) / N.J + N.m < N.b ∧ 0 < z ∧
  (N.f - N.d * N.s1) / (1 - N.i) - N.b * N.s1 < z ∧ N.a < (N.m + z) * ((N.b * (1 - N.i) - N.d * (N.a - 1)) / (N.b * N.f - N.d * N.m)) ∧ N.H - N.b * N.s0 < z ∧
  1 - N.b - (1 - N.J - N.c) / N.k * z < 0 ∧ N.b * N.s0 + N.m * (N.a - N.m) / (z + 2 * N.m - N.a) < N.f / (1 - N.i + N.d)

theorem J_farCut {N : Nums} (R : N.Ring x U V) (L : N.Label) (h : N.FarCut) : Loc x := by
  obtain ⟨z, front, hu, hv, fd, w4, w0, w9, z0, zR, zG, zH, z4, main⟩ := h
  exact bipyramidWithAFarViewAlongAnApexEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 z
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es L.s10 L.mb
    front hu hv fd w4 w0 w9 z0 zR zG zH z4 main

/-- What is left of the main class after these seventeen regions. -/
structure Nums.NoThree (N : Nums) : Prop where
  /-- `bipyramidWithHeightsAtBothApexEdgesOfAVertexIsLocallyRupert` -/
  bothApexEdges : 0 < N.K → N.s0 < 1 → 1 ≤ N.c + N.k
  /-- `bipyramidWithTheTwoApexEdgeHeightsAndAFaceInTheViewIsLocallyRupert` -/
  apexEdgesAndFace : 0 < N.K → N.s0 < 1 → N.m < N.b → N.m - N.b * N.s1 < N.a - 1 → 1 < N.c + N.k
  /-- `J_wallHeight` -/
  wallHeight : ¬ N.WallHeight
  /-- `J_bothHeights` -/
  bothHeights : ¬ N.BothHeights
  /-- `J_heightAtTheEdge` -/
  heightAtTheEdge : ¬ N.HeightAtTheEdge
  /-- `J_parallel` -/
  parallel : ¬ N.ParallelFaces
  /-- `J_boundedApexEdge` -/
  boundedApexEdge : ¬ N.BoundedApexEdge
  /-- `J_translatedView` -/
  translatedView : ¬ N.TranslatedView
  /-- `J_twoLimitViews` -/
  twoLimitViews : ¬ N.TwoLimitViews
  /-- `J_farCut` -/
  farCut : ¬ N.FarCut
  /-- `J_outline60` -/
  outline : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) → N.b * N.f - N.d * N.m < N.b → N.b * (1 - N.f) < N.d * (N.a - N.m) →
    N.K * (N.b * (1 - N.k) - N.c * N.m) < (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1)) →
    N.a * N.k * (N.i * N.b - N.d) ≤ (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) →
    (N.d * (N.a - N.m) - N.b * (1 - N.f)) * (N.J * (N.b - N.m) - (1 - N.c - N.k)) < N.a * (N.i * N.b - N.d) * (1 - N.c - N.k)
  /-- `J_behind` -/
  behind : ∀ M h κ : ℝ, N.m ≤ M → (N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ (1 - N.b) * N.k + M * (1 - N.J - N.c) < 0 ∧ 1 - N.c - N.k + N.J * (M - N.b) < 0 ∧ N.b * N.s0 ≤ N.H + M) ∨
      (0 ≤ (1 - N.b) * N.k + M * (1 - N.J - N.c) ∧ 0 ≤ 1 - N.c - N.k + N.J * (M - N.b) ∧ N.m < N.a - 1 + N.b) →
    0 ≤ h → 0 ≤ κ → N.b * h < 1 → N.K * (N.m - N.b * κ) ≤ (N.b * N.f - N.d * N.m) * (N.a - 1 + N.b * h) →
    (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 - N.b * h) ≤ (N.i * N.b - N.d) * (N.a - N.m + N.b * κ) → h * (N.f - N.d * N.s1) ≤ (1 - N.i) * (N.s1 - κ) →
    (1 - N.i) * h * N.b ^ 2 < (N.a - 1) * N.d
  /-- `J_behind'` -/
  behind' : 0 < N.H → N.m < N.b * N.s0 → ∀ ρ X Z : ℝ, 0 ≤ ρ →
    (N.i + N.f < 1 + N.d ∧ N.K * N.m < (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ) ∧ (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ) < (N.i * N.b - N.d) * (N.a - N.m)) ∨
      (1 + N.m < N.a + N.b ∧ (N.b * N.f - N.d * N.m) * (N.a - 1 - N.b * ρ) ≤ N.K * N.m ∧ (N.i * N.b - N.d) * (N.a - N.m) ≤ (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (1 + N.b * ρ)) →
    0 < Z → N.b * Z ≤ N.m → N.b * X ≤ 1 → N.k * X + (1 - N.J - N.c) * Z ≤ N.k → (1 - N.c - N.k) * X + N.J * Z ≤ N.J → N.s0 ≤ N.H * X + Z →
    (N.b * (1 - N.k) - N.c * N.m) * (N.m - N.b * Z) < N.c * N.m * (N.b - N.m)
  foot : ¬ N.CancelsAtTheFoot
  far : ¬ N.CancelsFarOut
  back : ¬ N.CancelsBehind
  /-- `J_pentagon` -/
  pentagon : ¬ N.Pentagon
  /-- `J_slope` -/
  slope : ¬ N.SlopeInTheFacePlane
  /-- `J_twoSlopes` -/
  twoSlopes : ¬ N.TwoSlopesInTheFacePlane
  /-- `J_oneLabel` -/
  oneLabel : 0 < N.K → 1 + N.d < N.i + N.f → (N.a - 1) * N.f ≤ (1 - N.i) * N.m → 1 - N.f < N.i * (N.a - N.m) → N.m < N.a - 1 + N.b → (N.a + N.b - 1) * (1 - N.f) ≤ N.m * (N.i - N.d) →
    N.s1 * ((N.a - 1) - (N.m - N.b * N.s1)) * N.K ≤ ((1 - N.i) * N.m - (N.a - 1) * N.f) * ((N.a - 1) * (N.f - N.d * N.s1) - (1 - N.i) * (N.m - N.b * N.s1))

theorem noThree {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) : N.NoThree where
  bothApexEdges K s01 := not_lt.1 fun ck => h fun B => bipyramidWithHeightsAtBothApexEdgesOfAVertexIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K s01 ck B
  apexEdgesAndFace K s01 mb wide := not_le.1 fun ck => h fun B => bipyramidWithTheTwoApexEdgeHeightsAndAFaceInTheViewIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K s01 ck mb wide B
  wallHeight q := h (J_wallHeight R L q)
  bothHeights q := h (J_bothHeights R L q)
  heightAtTheEdge q := h (J_heightAtTheEdge R L q)
  parallel q := h (J_parallel R L q)
  boundedApexEdge q := h (J_boundedApexEdge R L q)
  translatedView q := h (J_translatedView R L q)
  twoLimitViews q := h (J_twoLimitViews R L q)
  farCut q := h (J_farCut R L q)
  outline h1 h2 h3 h4 h5 := not_le.1 fun q => h (J_outline60 R L h1 h2 h3 h4 h5 q)
  behind _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 := not_le.1 fun q => h (J_behind R L h1 h2 h3 h4 h5 h6 h7 h8 q)
  behind' h1 h2 _ _ _ h3 h4 h5 h6 h7 h8 h9 h10 := not_le.1 fun q => h (J_behind' R L h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 q)
  foot q := h (J_cancelsAtTheFoot R L q)
  far q := h (J_cancelsFarOut R L q)
  back q := h (J_cancelsBehind R L q)
  pentagon q := h (J_pentagon R L q)
  slope q := h (J_slope R L q)
  twoSlopes q := h (J_twoSlopes R L q)
  oneLabel h1 h2 h3 h4 h5 h6 := not_lt.1 fun q => h (J_oneLabel R L h1 h2 h3 h4 h5 h6 q)

/-- With alternative A and `K > 0`: `c + k > 1`. Why: alternative A gives `s0 < 1`, and if `c + k ≤ 1`, also `m < b` and the wide angle, so the heights at both apex edges apply. -/
theorem ck_facts {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) (A : N.AltA) (K : 0 < N.K) :
    1 < N.c + N.k := by
  obtain ⟨-, A2, A3, A4⟩ := A
  by_contra! ck
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have s01 : N.s0 < 1 := by
    by_contra! s1
    have h1 := mul_le_mul_of_nonneg_left s1 L.b0.le
    have h2 := mul_le_mul_of_nonneg_left s1 L.c0.le
    have h3 := mul_le_mul_of_nonneg_left (show N.b - N.m ≤ N.H by linarith) J0.le
    linarith [L.e1]
  have mb : N.m < N.b := by
    have : N.J * (N.m - N.b) < 0 := by linarith
    exact sub_neg.1 (neg_of_mul_neg_right this J0.le)
  have wide : N.m - N.b * N.s1 < N.a - 1 := by
    have h1 := mul_pos L.b0 (sub_pos.2 L.R1)
    have : 0 < N.c * (N.a - 1 - N.m + N.b * N.s1) := by linarith
    have := pos_of_mul_pos_right this L.c0.le
    linarith
  exact h fun B => bipyramidWithTheTwoApexEdgeHeightsAndAFaceInTheViewIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1 K s01 ck mb wide B

/-- The hypotheses of `J_cancelsBehind` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.CancelsBehind :=
  ⟨⟨(11305 / 10688), (341 / 357), (45743 / 510272), (167 / 423), (4 / 141), (12151 / 18894), (179 / 435), (1496 / 435), (63 / 134), (114303 / 125990), (384201 / 8441330), (3 / 67)⟩, by constructor <;> norm_num, by constructor <;> norm_num [Nums.K]⟩

/-- The hypotheses of `J_oneLabel` are consistent. -/
example : ∃ N : Nums, N.Label ∧ 0 < N.K ∧ 1 + N.d < N.i + N.f ∧ (N.a - 1) * N.f ≤ (1 - N.i) * N.m ∧ 1 - N.f < N.i * (N.a - N.m) ∧ N.m < N.a - 1 + N.b ∧ (N.a + N.b - 1) * (1 - N.f) ≤ N.m * (N.i - N.d) ∧
    ((1 - N.i) * N.m - (N.a - 1) * N.f) * ((N.a - 1) * (N.f - N.d * N.s1) - (1 - N.i) * (N.m - N.b * N.s1)) < N.s1 * ((N.a - 1) - (N.m - N.b * N.s1)) * N.K :=
  ⟨⟨(7255 / 544), (339 / 128), (30733 / 2432), (85 / 4181), (85 / 4181), (79694 / 79439), (85 / 2133), (4181 / 4266), (33448 / 40527), (85 / 4351), (772 / 4351), (3 / 19)⟩, by constructor <;> norm_num, by norm_num [Nums.K]⟩

/-- The hypotheses of `Nums.Label.wide_of_b` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.b < 1 ∧ N.H ≤ N.s0 :=
  ⟨⟨(593 / 384), (185 / 256), (86099 / 139008), (33 / 35), (1 / 70), (355477 / 2432640), (33 / 34), (297 / 8704), (57381 / 787712), (330521 / 359040), (45532 / 46155), (31 / 543)⟩, by constructor <;> norm_num, by norm_num⟩

/-- The hypotheses of `Nums.Label.short_of_ring` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) ∧ N.H ≤ N.s0 ∧ 1 ≤ N.J + N.c ∧ N.J * N.m < N.k ∧ N.i * (N.a - N.m) ≤ 1 - N.f :=
  ⟨⟨(17831 / 1552), (87 / 8), (20881 / 1360), (97 / 8289), (97 / 8289), (2126014 / 2113695), (97 / 4193), (8289 / 8386), (176832 / 356405), (97 / 8483), (64828 / 127245), (127 / 255)⟩, by constructor <;> norm_num, by norm_num⟩

/-- What follows in the region of `J_smallB`: `b < 1`, `K > 0`, `k > J m`, `1 ≤ J + c`. -/
theorem mainSmallB_facts {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) (A : N.AltA) (K : 0 < N.K) (km : N.J * N.m < N.k) (Jc : 1 ≤ N.J + N.c) (b1 : N.b < 1) :
    N.H ≤ N.s0 ∧ N.J + N.k < 1 ∧ 1 + N.d ≤ N.i + N.f ∧ N.f * (N.a - 1) ≤ (1 - N.i) * N.m ∧ N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1) := by
  have Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) := by linarith [A.2.2.2]
  have T := noTwo R L h
  have H0 := T.edge45 b1
  have l := L.wide_of_b b1 H0
  have S := T.short Δ K (.inl ⟨A.1, A.2.1, A.2.2.1⟩)
  exact ⟨H0, T.twoViews Δ.le, l, not_lt.1 fun q => S.not_gt (L.short_of_ring Δ H0 Jc km ((noOne R L h).2.1 l q)), S⟩

/-- The piece with `b < 1`, `K > 0`, `k > J m` and `1 ≤ J + c`: the heights along the apex edge and two views. -/
theorem J_smallB {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) (A : N.AltA) (K : 0 < N.K) (km : N.J * N.m < N.k)
    (Jc : 1 ≤ N.J + N.c) (b1 : N.b < 1) : False := by
  obtain ⟨Hs, Jk, fd, bf, short⟩ := mainSmallB_facts R L h A K km Jc b1
  have mle : N.m ≤ N.b := not_lt.1 fun q => h (J_neighbor R L q)
  obtain ⟨a1, bs, Ib, M0, v0, h1, h2⟩ := ApexEdgeHeightsAndTwoViews.scalars L.b0 L.i0 L.d0 L.c0 L.k0 L.iJ L.e1 L.e2 L.es L.s01 L.s11 L.R1 L.mb L.di
    A.2.2.2 A.2.1 km Jk b1 mle Hs fd bf short (.inl (ck_facts R L h A K).le)
  exact h (bipyramidWithTheApexEdgeHeightsAndTwoViewsIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4
    R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.e1 L.e2 L.es L.s10 L.mb K b1 a1.le bs Ib M0 (by linear_combination bf) v0 fd h1 h2)

/-! ### The corner case: `c < 1`, and what the outline and the two far views leave

Put `p = (1 - i) / d`, `n = m - b s1`, `w = c s1 - (1 - J - k)`. -/

theorem small_pos {α : ℝ} (h : 0 < α) (β : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < α + t * β := by
  have c : Filter.Tendsto (fun t : ℝ => α + t * β) (𝓝[>] 0) (𝓝 (α + 0 * β)) := ((by fun_prop : Continuous fun t : ℝ => α + t * β).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_mul, add_zero] at c
  exact c.eventually (lt_mem_nhds h)

theorem big_pos (α : ℝ) {β : ℝ} (h : 0 < β) : ∀ᶠ t in Filter.atTop, 0 < α + t * β :=
  (Filter.tendsto_atTop_add_const_left _ α (Filter.tendsto_id.atTop_mul_const h)).eventually_gt_atTop 0

/-- The numbers of a solid with alternative A, `K > 0`, `J (f - d) ≤ (1 - i) (1 - c - k)` and `(b J + c) s0 > 1` in none of the regions. -/
structure Nums.LowF (N : Nums) (p w : ℝ) : Prop where
  p0 : 0 < p
  hp : N.d * p = 1 - N.i
  w0 : 0 < w
  hw : w = N.c * N.s1 - (1 - N.J - N.k)
  cp : N.c * p < N.J
  bs : N.b * N.s1 < 1
  H0 : 0 < N.H
  Jk : N.J + N.k < 1
  hA : N.a - 1 < N.b * p
  hn : N.b ^ 2 * N.s1 * p ≤ N.m - N.b * N.s1
  nA : N.m - N.b * N.s1 < N.a - 1
  h8 : (1 - N.J) * (N.J * (1 - N.b * N.s1) + N.k) < w * (N.b * p * N.J)
  il : N.i + N.f < 1 + N.d
  /-- the outline exists -/
  lb : N.b * N.f - N.d * N.m < N.b
  /-- `BPEQ` is seen in the direction `6` -/
  un : N.m * N.K < (N.a - 1) * (N.b * N.f - N.d * N.m)
  E : N.K * (N.b * (1 - N.k) - N.c * N.m) < (N.b * N.f - N.d * N.m) * (N.b * N.J - N.c * (N.a - 1))

theorem Nums.lowF {N : Nums} (L : N.Label) (A : N.AltA) (K : 0 < N.K) (S : N.b ^ 2 * N.s1 * (1 - N.i) ≤ N.d * (N.m - N.b * N.s1)) (Jk : N.J + N.k < 1)
    (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (g : 1 < (N.b * N.J + N.c) * N.s0) :
    N.LowF ((1 - N.i) / N.d) (N.c * N.s1 - (1 - N.J - N.k)) := by
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have J0 := L.J0
  have h0 := sub_pos.2 L.J1
  set p := (1 - N.i) / N.d with hp'
  set w := N.c * N.s1 - (1 - N.J - N.k) with hw
  have p0 : 0 < p := div_pos (sub_pos.2 L.i1) d0
  have hp : N.d * p = 1 - N.i := mul_div_cancel₀ _ d0.ne'
  have w0 : 0 < w := by linarith [L.R1]
  have hK : N.K = N.d * (N.b * p - (N.a - 1)) := by unfold Nums.K; rw [← hp]; ring
  have hA : N.a - 1 < N.b * p := by rw [hK] at K; linarith [pos_of_mul_pos_right K d0.le]
  have hn : N.b ^ 2 * N.s1 * p ≤ N.m - N.b * N.s1 := le_of_mul_le_mul_left (a := N.d) (by rw [← hp] at S; linarith) d0
  have r : N.b * w < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by rw [hw]; linarith [A.2.2.2]
  have nA : N.m - N.b * N.s1 < N.a - 1 := by linarith [pos_of_mul_pos_right ((mul_pos b0 w0).trans r) c0.le]
  have bs := LowF.bs_lt b0 p0 hA hn nA
  have fr := LowF.fd_row d0 hp hw L.es L.J1 fd
  have cp := LowF.cp_lt p0 w0 L.J1 L.s11 fr
  have H0 := LowF.H_pos b0 c0 J0 hw L.e1 cp hA r A.2.2.1
  have h8 := LowF.w_large L.i0 c0 d0 J0 L.iJ L.J1 hp w0 hw L.di L.e1 L.e2 L.es g
  obtain ⟨y, hy⟩ : ∃ y, (1 - N.J) * y = w := ⟨w / (1 - N.J), mul_div_cancel₀ _ h0.ne'⟩
  have y0 : 0 < y := pos_of_mul_pos_right (hy ▸ w0) h0.le
  have hf : N.f = N.d * (N.s1 + p * (1 + y)) := by
    refine mul_left_cancel₀ h0.ne' ?_
    have e := L.es
    rw [← hp] at e
    linear_combination (-1) * e - N.d * p * hy + N.d * p * hw
  have hl : N.b * N.f - N.d * N.m = N.d * (N.b * p * (1 + y) - (N.m - N.b * N.s1)) := by rw [hf]; ring
  have un := LowF.u_neg b0 p0 J0 L.J1 L.k0 L.s10 hy bs hn nA h8
  have E := LowF.outline3 (n := N.m - N.b * N.s1) w0 b0 p0 y0 c0 cp hA nA
  refine ⟨p0, hp, w0, hw, cp, bs, H0, Jk, hA, hn, nA, h8, ?_, ?_, ?_, ?_⟩
  · have a1 : p * y < 1 - N.s1 := by
      refine lt_of_mul_lt_mul_left (a := 1 - N.J) ?_ h0.le
      have : 0 < p * (N.c * (1 - N.J) * (1 - N.s1)) := mul_pos p0 (mul_pos (mul_pos c0 h0) (sub_pos.2 L.s11))
      have := mul_pos h0 (mul_pos h0 (sub_pos.2 L.s11))
      linarith [congrArg (p * ·) hy]
    have := mul_lt_mul_of_pos_left a1 d0
    rw [hf]; linarith
  · have := mul_pos H0 (sub_pos.2 L.di)
    linarith [mul_le_mul_of_nonneg_left A.2.2.1 d0.le, congrArg (N.b * ·) L.e2]
  · rw [hK, hl]
    linarith [mul_lt_mul_of_pos_left un d0]
  · rw [hK, hl]
    have e : N.b * (1 - N.k) - N.c * N.m = N.b * N.J - N.b * w - N.c * (N.m - N.b * N.s1) := by rw [hw]; ring
    rw [e]
    linarith [mul_lt_mul_of_pos_left E d0]

/-- The outline `J_outline60`: only one inequality is left. -/
theorem Nums.LowF.wall {N : Nums} {p w : ℝ} (h : N.LowF p w) (L : N.Label) (A : N.AltA) (T : N.NoThree) (ck : 1 ≤ N.c + N.k) :
    (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) < N.a * N.k * (N.i * N.b - N.d) := by
  have q0 := sub_pos.2 L.di
  have z : 0 < N.a * N.k * (N.i * N.b - N.d) := mul_pos (mul_pos L.a0 L.k0) q0
  have D : 0 < (N.b - 1) * N.k - N.m * (1 - N.J - N.c) := by linarith [A.1]
  rcases le_or_gt (N.d * (N.a - N.m) - N.b * (1 - N.f)) 0 with y | y
  · exact (mul_nonpos_of_nonpos_of_nonneg y D.le).trans_lt z
  · by_contra! q
    refine (T.outline (by linarith [A.2.2.2]) h.lb (by linarith) h.E q).not_ge ?_
    have a1 : 0 ≤ (N.d * (N.a - N.m) - N.b * (1 - N.f)) * (N.J * (N.b - N.m) - (1 - N.c - N.k)) := mul_nonneg y.le (by linarith [A.2.1])
    have a2 : 0 ≤ N.a * (N.i * N.b - N.d) * (N.c + N.k - 1) := mul_nonneg (mul_pos L.a0 q0).le (by linarith)
    linarith

/-- **`c < 1`.** For `c ≥ 1` the polygon of the views is unbounded; a far view is as in `Nums.Beyond`, or it is the outline or `Nums.CancelsFarOut`. -/
theorem Nums.LowF.c1 {N : Nums} {p w : ℝ} (h : N.LowF p w) (L : N.Label) (A : N.AltA) (K : 0 < N.K) (km : N.k < N.J * N.m) (mb : N.m ≤ N.b) (T2 : N.NoTwo) (T3 : N.NoThree) : N.c < 1 := by
  by_contra! c1
  have a0 := L.a0
  have b0 := L.b0
  have c0 := L.c0
  have k0 := L.k0
  have m0 := L.m0
  have J0 := L.J0
  have w0 := h.w0
  have hw := h.hw
  have l0 := sub_pos.2 L.L0
  have q0 := sub_pos.2 L.di
  have s0 := L.s10
  have G0 : 0 < N.K / (N.b * N.f - N.d * N.m) := div_pos K l0
  have hG : N.K / (N.b * N.f - N.d * N.m) * (N.b * N.f - N.d * N.m) = N.K := div_mul_cancel₀ _ l0.ne'
  have hM : (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := div_mul_cancel₀ _ q0.ne'
  set G := N.K / (N.b * N.f - N.d * N.m)
  set M := (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d)
  have g0 : 0 < N.c + N.k - 1 := by linarith
  set g := N.c + N.k - 1 with hg
  have Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) := by linarith [A.2.2.2]
  have l1 : 0 ≤ (N.c - 1) * (N.J + g) := mul_nonneg (by linarith) (by linarith)
  have e1 : N.k * N.J + (1 - N.J - N.c) * g = -((N.c - 1) * (N.J + g)) := by rw [hg]; ring
  rcases lt_or_ge 0 (M * N.J + g) with V | V
  · have wc : N.s1 - (1 - N.J - N.k) / N.c = w / N.c := by rw [hw]; field_simp
    have ev := ((((((big_pos (-1) (mul_pos b0 J0)).and (big_pos (-N.m) (mul_pos b0 g0))).and (big_pos (-N.s0) (add_pos (mul_pos h.H0 J0) g0))).and
      (big_pos (-((N.m * G + 1 - N.a) / N.b)) (add_pos J0 (mul_pos G0 g0)))).and (big_pos (-((M + N.m - N.a) / N.b)) V)).and
      (big_pos (-((1 + N.m) / N.b * (w / N.c)) - ((1 + N.m) / N.b - N.s1) * ((N.a - 1 - N.m) / N.b + (1 - N.J - N.k) / N.c)) (mul_pos (add_pos J0 g0) (div_pos w0 c0)))).and (Filter.eventually_ge_atTop 0)
    obtain ⟨t, ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t0⟩ := ev.exists
    refine T2.beyond ⟨Δ, A.1.le, A.2.1.le, A.2.2.1, G, M, t * N.J, t * g, hG, hM, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
    · linarith [mul_nonneg t0 l1, congrArg (t * ·) e1]
    · have : (1 - N.c - N.k) * (t * N.J) + N.J * (t * g) = 0 := by rw [hg]; ring
      linarith
    · rw [wc]; linarith
  · have N0 : 0 < -M := pos_of_mul_pos_left (by linarith) J0.le
    have W := h.wall L A T3 (by linarith)
    have W' : -M * ((N.b - 1) * N.k + N.m * (N.J + N.c - 1)) < (N.m + (N.a - N.m)) * N.k := by
      refine lt_of_mul_lt_mul_left (a := N.i * N.b - N.d) ?_ q0.le
      linarith [congrArg (· * ((N.b - 1) * N.k + N.m * (N.J + N.c - 1))) hM]
    have B0 := mul_pos b0 h.p0
    have am : 0 < N.a - N.m := by linarith [h.nA, h.bs]
    have F := LowF.far_ineq c1 s0 L.s11 w0 J0 L.J1 k0 (by linarith [h.Jk]) b0 h.bs B0 mb km (by linarith [h.hn]) (by linarith [h.nA]) (by linarith [h.hn, h.hA]) h.h8 hw hg N0 (by linarith) W'
    have s1' := sub_pos.2 L.s11
    have q1 : 0 ≤ -M * N.J - g := by linarith
    have η0 : 0 < 1 - N.J - N.k := by linarith [h.Jk]
    have cw : N.c * N.s1 - w = 1 - N.J - N.k := by rw [hw]; ring
    rw [cw] at F
    have wJ : 0 < w * (N.J + g) := mul_pos w0 (add_pos J0 g0)
    -- the position `X0`
    obtain ⟨X0, x1, x2, x3⟩ : ∃ X0, 1 < N.b * X0 ∧ (1 - N.J - N.k) * (1 - N.s1) * N.J < w * (N.J + g) * X0 ∧ N.b * X0 * (-M * N.J - g) < N.J * (-M + N.b + (N.a - N.m)) := by
      have R0 : 0 < N.J * (-M + N.b + (N.a - N.m)) := by positivity
      rcases le_total (1 / N.b) ((1 - N.J - N.k) * (1 - N.s1) * N.J / (w * (N.J + g))) with u | u
      · have v : N.b * ((1 - N.J - N.k) * (1 - N.s1) * N.J / (w * (N.J + g))) * (-M * N.J - g) < N.J * (-M + N.b + (N.a - N.m)) := by
          rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ wJ]
          linarith [mul_lt_mul_of_pos_left F J0]
        obtain ⟨t, t1, t0⟩ := ((small_pos (sub_pos.2 v) (-(N.b * (-M * N.J - g)))).and self_mem_nhdsWithin).exists
        have t0 : 0 < t := t0
        refine ⟨(1 - N.J - N.k) * (1 - N.s1) * N.J / (w * (N.J + g)) + t, ?_, ?_, by linarith⟩
        · have := (div_le_iff₀' b0).1 u
          linarith [mul_pos b0 t0]
        · rw [mul_add, mul_div_cancel₀ _ wJ.ne']; linarith [mul_pos wJ t0]
      · have v : N.b * (1 / N.b) * (-M * N.J - g) < N.J * (-M + N.b + (N.a - N.m)) := by
          rw [mul_one_div_cancel b0.ne']; linarith [mul_pos J0 b0, mul_pos J0 am]
        obtain ⟨t, t1, t0⟩ := ((small_pos (sub_pos.2 v) (-(N.b * (-M * N.J - g)))).and self_mem_nhdsWithin).exists
        have t0 : 0 < t := t0
        refine ⟨1 / N.b + t, ?_, ?_, by linarith⟩
        · rw [mul_add, mul_one_div_cancel b0.ne']; linarith [mul_pos b0 t0]
        · have := (div_le_iff₀' wJ).1 u
          linarith [mul_pos wJ t0]
    have X0' : 0 < X0 := pos_of_mul_pos_right (one_pos.trans x1) b0.le
    obtain ⟨γ, hγ⟩ : ∃ γ, N.J * γ = g * X0 := ⟨g * X0 / N.J, mul_div_cancel₀ _ J0.ne'⟩
    have γ0 : 0 < γ := pos_of_mul_pos_right (hγ ▸ mul_pos g0 X0') J0.le
    have r1 : 0 < -M + N.b + (N.a - N.m) + N.b * γ + N.b * M * X0 := by
      refine pos_of_mul_pos_right (a := N.J) ?_ J0.le
      linarith [congrArg (N.b * ·) hγ]
    have r2 : 0 < w * (X0 + γ) - (1 - N.J - N.k) * (1 - N.s1) := by
      refine pos_of_mul_pos_right (a := N.J) ?_ J0.le
      linarith [congrArg (w * ·) hγ]
    obtain ⟨ε, ⟨⟨⟨u1, u2⟩, u3⟩, u4⟩, ε0⟩ := ((((small_pos r1 (-N.b)).and (small_pos r2 (-w))).and (small_pos γ0 (-1))).and (small_pos k0 (-(N.J + N.c - 1)))).and self_mem_nhdsWithin |>.exists
    have ε0 : 0 < ε := ε0
    have Z1 : 1 ≤ 1 + γ - ε := by linarith
    have s01 : N.s0 < 1 := by
      have : N.c * N.s0 < N.c * 1 := by linarith [mul_pos J0 h.H0, L.e1]
      exact lt_of_mul_lt_mul_left this c0.le
    have un : N.m * G < N.a - 1 := by
      refine lt_of_mul_lt_mul_right (a := N.b * N.f - N.d * N.m) ?_ l0.le
      linarith [h.un, congrArg (N.m * ·) hG]
    refine T3.far ⟨h.Jk, Δ, h.il, by linarith [hw], G, M, X0, 1 + γ - ε, hG, hM, un, by linarith, x1.le, ?_, ?_, ?_, ?_, by linarith, ?_, ?_⟩
    · linarith [mul_nonneg b0.le (by linarith : (0:ℝ) ≤ γ - ε)]
    · have e2 : N.J * (N.k * X0 + (1 - N.J - N.c) * γ) ≤ 0 := by
        have : N.J * (N.k * X0 + (1 - N.J - N.c) * γ) = X0 * -((N.c - 1) * (N.J + g)) := by rw [← e1]; linear_combination (1 - N.J - N.c) * hγ
        rw [this]; exact mul_nonpos_of_nonneg_of_nonpos X0'.le (by linarith)
      have e3 := nonpos_of_mul_nonpos_right e2 J0
      linarith [mul_nonneg (by linarith : (0:ℝ) ≤ N.c - 1) (by linarith : (0:ℝ) ≤ 1)]
    · have : (1 - N.c - N.k) * X0 = -(N.J * γ) := by rw [hγ, hg]; ring
      linarith [mul_pos J0 ε0]
    · have : 0 < N.b * (X0 + G * (1 + γ - ε)) := mul_pos b0 (add_pos X0' (mul_pos G0 (by linarith)))
      linarith
    · linarith [mul_pos h.H0 X0']
    · have : N.c * N.s1 - (1 - N.J - N.k) = w := hw.symm
      rw [this]; linarith

/-- The corner `(X, Z) = (J, k) / (1 - c)` of the polygon of the views, moved a little inside. -/
theorem Nums.LowF.corner {N : Nums} {p w : ℝ} (h : N.LowF p w) (L : N.Label) (A : N.AltA) (km : N.k < N.J * N.m) (ck : 1 ≤ N.c + N.k) (c1 : N.c < 1) {G M : ℝ} (G0 : 0 < G)
    (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a)) (un : N.m * G < N.a - 1)
    (V : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c))) {W : ℝ}
    (hW : W * (1 - N.c) < N.J + N.k) :
    ∃ X Z, 1 < N.b * X ∧ N.m < N.b * Z ∧ N.s0 < N.H * X + Z ∧ N.m * G + 1 - N.a < N.b * (X + G * Z) ∧ M + N.m - N.a < N.b * (M * X + Z) ∧
      N.k * X + (1 - N.J - N.c) * Z < N.k ∧ (1 - N.c - N.k) * X + N.J * Z < N.J ∧ W < X + Z := by
  have b0 := L.b0
  have c0 := L.c0
  have k0 := L.k0
  have J0 := L.J0
  have q0 := sub_pos.2 L.di
  have e0 := sub_pos.2 c1
  obtain ⟨u, hu⟩ : ∃ u, u * (1 - N.c) = 1 := ⟨(1 - N.c)⁻¹, inv_mul_cancel₀ e0.ne'⟩
  have u0 : 0 < u := pos_of_mul_pos_left (by rw [hu]; exact one_pos) e0.le
  have t1 : 0 < N.b * N.J - (1 - N.c) := by linarith [A.2.1]
  have t2 : 0 < N.b * N.k - N.m * (1 - N.c) := by
    refine pos_of_mul_pos_right (a := N.J) ?_ J0.le
    linarith [mul_pos k0 (by linarith [A.2.1] : 0 < N.J * (N.b - N.m) - (1 - N.c - N.k)), mul_nonneg (sub_nonneg.2 km.le) (sub_nonneg.2 ck)]
  have s01 : N.s0 < 1 := by
    have : N.c * N.s0 < N.c * 1 := by linarith [mul_pos J0 h.H0, L.e1]
    exact lt_of_mul_lt_mul_left this c0.le
  have t3 : 0 < N.H * N.J + N.k - N.s0 * (1 - N.c) := by linarith [L.e1]
  have t5 : 0 < M * (N.b * N.J - (1 - N.c)) + N.b * N.k + (N.a - N.m) * (1 - N.c) := by
    refine pos_of_mul_pos_right (a := N.i * N.b - N.d) ?_ q0.le
    linarith [congrArg (· * (N.b * N.J - (1 - N.c))) hM]
  have t4 : 0 < N.b * (N.J + G * N.k) := mul_pos b0 (add_pos J0 (mul_pos G0 k0))
  have m1 := mul_pos u0 t1
  have m2 := mul_pos u0 t2
  have m3 := mul_pos u0 t3
  have m4 := mul_pos u0 t4
  have m5 := mul_pos u0 t5
  have m6 := mul_pos u0 (sub_pos.2 hW)
  have ev := ((((((small_pos m1 (-(N.b * N.J * u))).and (small_pos m2 (-(N.b * N.k * u)))).and (small_pos m3 (-((N.H * N.J + N.k) * u)))).and
    (small_pos m4 (-(u * (N.b * (N.J + G * N.k)))))).and (small_pos m5 (-(N.b * (M * N.J + N.k) * u)))).and (small_pos m6 (-((N.J + N.k) * u)))).and self_mem_nhdsWithin
  obtain ⟨t, ⟨⟨⟨⟨⟨v1, v2⟩, v3⟩, v4⟩, v5⟩, v6⟩, t0⟩ := ev.exists
  have t0 : 0 < t := t0
  refine ⟨(1 - t) * (N.J * u), (1 - t) * (N.k * u), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [congrArg (N.m * ·) hu]
  · linarith [congrArg (N.s0 * ·) hu]
  · linarith
  · linarith [congrArg (M * ·) hu, congrArg ((N.a - N.m) * ·) hu]
  · have : N.k * ((1 - t) * (N.J * u)) + (1 - N.J - N.c) * ((1 - t) * (N.k * u)) = (1 - t) * N.k := by linear_combination (1 - t) * N.k * hu
    linarith [mul_pos t0 k0]
  · have : (1 - N.c - N.k) * ((1 - t) * (N.J * u)) + N.J * ((1 - t) * (N.k * u)) = (1 - t) * N.J := by linear_combination (1 - t) * N.J * hu
    linarith [mul_pos t0 J0]
  · linarith [congrArg (W * ·) hu]

/-- What `Nums.Beyond` and `Nums.CancelsFarOut` leave at the corner of the polygon of the views. -/
theorem Nums.LowF.far {N : Nums} {p w : ℝ} (h : N.LowF p w) (L : N.Label) (A : N.AltA) (K : 0 < N.K) (km : N.k < N.J * N.m) (ck : 1 ≤ N.c + N.k) (c1 : N.c < 1) (T2 : N.NoTwo) (T3 : N.NoThree)
    (V : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c))) :
    N.b ^ 2 * (w * (1 - N.s1 + w)) ≤ N.c * (1 - N.c) * ((1 + N.m - N.b * N.s1) * (N.a - 1 - N.m + N.b * N.s1)) ∧
      (N.b * (1 - N.f) + N.d * (N.m - N.a) < (N.a - N.m) * (N.i * N.b - N.d) → w * (1 - N.s1 + w) ≤ N.c * (1 - N.c) * (N.s1 * (1 - N.s1))) := by
  have b0 := L.b0
  have c0 := L.c0
  have w0 := h.w0
  have hw := h.hw
  have l0 := sub_pos.2 L.L0
  have q0 := sub_pos.2 L.di
  have G0 : 0 < N.K / (N.b * N.f - N.d * N.m) := div_pos K l0
  have hG : N.K / (N.b * N.f - N.d * N.m) * (N.b * N.f - N.d * N.m) = N.K := div_mul_cancel₀ _ l0.ne'
  have hM : (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d) * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := div_mul_cancel₀ _ q0.ne'
  set G := N.K / (N.b * N.f - N.d * N.m)
  set M := (N.b * (1 - N.f) + N.d * (N.m - N.a)) / (N.i * N.b - N.d)
  have un : N.m * G < N.a - 1 := by
    refine lt_of_mul_lt_mul_right (a := N.b * N.f - N.d * N.m) ?_ l0.le
    linarith [h.un, congrArg (N.m * ·) hG]
  have Δ : N.b * (N.J + N.k - 1) < N.c * (N.a - 1 - N.m) := by linarith [A.2.2.2]
  constructor
  · by_contra! q
    have wc : N.s1 - (1 - N.J - N.k) / N.c = w / N.c := by rw [hw]; field_simp
    have wc0 := div_pos w0 c0
    set S := ((1 + N.m) / N.b - N.s1) * ((N.a - 1 - N.m) / N.b + (1 - N.J - N.k) / N.c) with hS
    have hW : ((1 + N.m) / N.b + S / (w / N.c)) * (1 - N.c) < N.J + N.k := by
      have e : N.b ^ 2 * w * (N.J + N.k - ((1 + N.m) / N.b + S / (w / N.c)) * (1 - N.c)) =
          N.b ^ 2 * (w * (1 - N.s1 + w)) - N.c * (1 - N.c) * ((1 + N.m - N.b * N.s1) * (N.a - 1 - N.m + N.b * N.s1)) := by
        rw [hS]; have := w0.ne'; have := b0.ne'; have := c0.ne'
        field_simp
        rw [hw]; ring
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 q) (mul_pos (pow_pos b0 2) w0).le
      linarith
    obtain ⟨X, Z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.corner L A km ck c1 G0 hM un V hW
    refine T2.beyond ⟨Δ, A.1.le, A.2.1.le, A.2.2.1, G, M, X, Z, hG, hM, h1, h2, h3, (div_lt_iff₀' b0).2 h4, (div_lt_iff₀' b0).2 h5, h6, h7, ?_⟩
    rw [wc]
    have : S / (w / N.c) < X + Z - (1 + N.m) / N.b := by linarith
    exact (div_lt_iff₀ wc0).1 this
  · intro vn
    by_contra! q
    have vM : M + N.m < N.a := by
      have : M < N.a - N.m := lt_of_mul_lt_mul_right (a := N.i * N.b - N.d) (by rw [hM]; exact vn) q0.le
      linarith
    have cw : N.c * N.s1 - (1 - N.J - N.k) = w := hw.symm
    have hW : (1 + (1 - N.J - N.k) * (1 - N.s1) / w) * (1 - N.c) < N.J + N.k := by
      have e : w * (N.J + N.k - (1 + (1 - N.J - N.k) * (1 - N.s1) / w) * (1 - N.c)) = w * (1 - N.s1 + w) - N.c * (1 - N.c) * (N.s1 * (1 - N.s1)) := by
        have := w0.ne'
        field_simp
        rw [hw]; ring
      have := pos_of_mul_pos_right (e ▸ sub_pos.2 q) w0.le
      linarith
    obtain ⟨X, Z, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.corner L A km ck c1 G0 hM un V hW
    refine T3.far ⟨h.Jk, Δ, h.il, by linarith, G, M, X, Z, hG, hM, un, vM, h1.le, h2.le, h6, h7, h4, h5, h3.le, ?_⟩
    rw [cw]
    have : (1 - N.J - N.k) * (1 - N.s1) / w < X + Z - 1 := by linarith
    linarith [(div_lt_iff₀ w0).1 this]

/-- What follows in the corner case: in particular `c < 1`. -/
theorem lowF_facts {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (h : ¬ Loc y) (A : N.AltA) (K : 0 < N.K) (km : N.k < N.J * N.m)
    (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (g : 1 < (N.b * N.J + N.c) * N.s0) :
    N.J + N.k < 1 ∧ N.c < 1 ∧ N.b * N.s1 < 1 ∧ 0 < N.H ∧
      (1 < N.c + N.k ∧ (N.d * (N.a - N.m) - N.b * (1 - N.f)) * ((N.b - 1) * N.k - N.m * (1 - N.J - N.c)) < N.a * N.k * (N.i * N.b - N.d) ∧
          (0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) →
            N.b ^ 2 * ((N.c * N.s1 - (1 - N.J - N.k)) * (1 - N.s1 + (N.c * N.s1 - (1 - N.J - N.k)))) ≤ N.c * (1 - N.c) * ((1 + N.m - N.b * N.s1) * (N.a - 1 - N.m + N.b * N.s1)) ∧
              (N.b * (1 - N.f) + N.d * (N.m - N.a) < (N.a - N.m) * (N.i * N.b - N.d) →
                (N.c * N.s1 - (1 - N.J - N.k)) * (1 - N.s1 + (N.c * N.s1 - (1 - N.J - N.k))) ≤ N.c * (1 - N.c) * (N.s1 * (1 - N.s1))))) := by
  have T2 := noTwo R L h
  have T3 := noThree R L h
  have F := Nums.lowF L A K (T2.D A K) (T2.Jk A) fd g
  have c1 := F.c1 L A K km (noOne R L h).1 T2 T3
  refine ⟨F.Jk, c1, F.bs, F.H0, ?_⟩
  have ck := ck_facts R L h A K
  exact ⟨ck, F.wall L A T3 ck.le, F.far L A K km ck.le c1 T2 T3⟩

section

/-! ### The corner case with `0 < b (1 - f) + d (m - a)`: a real inequality

`x = b s`, `t = 1 - J`, `R = 1 + y`, `B = b (1 - i) / d`, `n = m - x`, `E = a - 1 - n`. -/

namespace LowFHeight

/-- (8): `E / Y > 1 + x / ((B + 1) k)`. -/
theorem ratio {b c k t s y B n E A x : ℝ} (b0 : 0 < b) (c0 : 0 < c) (c1 : c < 1) (k0 : 0 < k) (t0 : 0 < t) (y0 : 0 < y) (B0 : 0 < B) (x0 : 0 < x) (n0 : 0 ≤ n)
    (hx : x = b * s) (hty : t * y = c * s - (t - k)) (ck : 1 < c + k) (nB : n < B) (hb : B + 1 < b) (fd : B * (1 + y) < b * (1 - s))
    (hA : E = A * (B * y)) (far : b ^ 2 * (t * y * (1 - s + t * y)) ≤ c * (1 - c) * ((1 + n) * E)) : x / ((B + 1) * k) < A - 1 := by
  have h7 : b ^ 2 * (t * (1 - s + t * y)) ≤ B * (c * (1 - c) * ((1 + n) * A)) := by
    refine le_of_mul_le_mul_right ?_ y0
    rw [hA] at far
    linarith
  have h8b : B * (1 + y) < b * (1 - s + t * y) := fd.trans_le (mul_le_mul_of_nonneg_left (by linarith [mul_pos t0 y0]) b0.le)
  have h8c : B * (b * (t * (1 + y))) < B * (c * (1 - c) * ((1 + n) * A)) := by
    have := mul_lt_mul_of_pos_left h8b (mul_pos b0 t0)
    linarith
  have h8d : b * (t * (1 + y)) < c * (1 - c) * ((1 + n) * A) := lt_of_mul_lt_mul_left h8c B0.le
  have e : b * (t * (1 + y)) = b * k + c * x := by
    rw [hx]; linear_combination b * hty
  have pos : 0 < b * k + c * x := add_pos (mul_pos b0 k0) (mul_pos c0 x0)
  have n1 : (0 : ℝ) < 1 + n := by linarith
  have Ap : 0 < A := by
    have h : 0 < c * (1 - c) * ((1 + n) * A) := by rw [e] at h8d; exact pos.trans h8d
    exact pos_of_mul_pos_right (pos_of_mul_pos_right h (mul_pos c0 (sub_pos.2 c1)).le) n1.le
  have h8e : b * k + c * x < c * k * ((1 + n) * A) := by
    refine (e ▸ h8d).trans_le ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) c0.le) (mul_pos n1 Ap).le
  have h8f : c * (k * (1 + n) + x) < c * (k * ((1 + n) * A)) := by
    have : c * (1 + n) < b := by
      have := mul_lt_mul_of_pos_right c1 n1
      linarith
    linarith [mul_lt_mul_of_pos_right this k0]
  have h8g : k * (1 + n) + x < k * ((1 + n) * A) := lt_of_mul_lt_mul_left h8f c0.le
  have h8h : x < k * (1 + n) * (A - 1) := by linarith
  have A1 : 0 < A - 1 := pos_of_mul_pos_right (x0.trans h8h) (mul_pos k0 n1).le
  rw [div_lt_iff₀ (mul_pos (by linarith) k0)]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1 + n ≤ B + 1 by linarith) k0.le) A1.le
  linarith

/-- (9): `Y < x`. -/
theorem Y_lt {b c k t s y B E x : ℝ} (b0 : 0 < b) (c0 : 0 < c) (c1 : c < 1) (t0 : 0 < t) (s0 : 0 < s) (s1 : s < 1) (y0 : 0 < y)
    (hx : x = b * s) (ck : 1 < c + k) (kt : k < t) (Bb : B < b) (YE : B * y < E)
    (h : E < x ∨ t * y * (1 - s + t * y) ≤ c * (1 - c) * (s * (1 - s))) : B * y < x := by
  rcases h with h | h
  · exact YE.trans h
  have h1 : t * y < c * (1 - c) * s := by
    refine not_le.1 fun q => ?_
    have := mul_le_mul_of_nonneg_right q (sub_pos.2 s1).le
    linarith [mul_pos (mul_pos t0 y0) (mul_pos t0 y0)]
  have h2 : t * y < t * (c * s) := by
    have := mul_le_mul_of_nonneg_left (show 1 - c ≤ t by linarith) (mul_pos c0 s0).le
    linarith
  have h3 : y < s := (lt_of_mul_lt_mul_left h2 t0.le).trans (by simpa using mul_lt_mul_of_pos_right c1 s0)
  rw [hx]
  exact (mul_lt_mul_of_pos_right Bb y0).trans (mul_lt_mul_of_pos_left h3 b0)

/-- `B > 2`. -/
theorem two_lt {k B x Y A : ℝ} (k0 : 0 < k) (B0 : 0 < B) (Y0 : 0 < Y) (Yx : Y < x) (h3 : 1 + k < x + Y) (h5 : A * Y < B * (1 - x))
    (h8 : x / ((B + 1) * k) < A - 1) : 2 < B := by
  have x0 : 0 < x := Y0.trans Yx
  have B1 : (0 : ℝ) < B + 1 := by linarith
  have a1 : B * k / Y < B - A := by
    rw [div_lt_iff₀ Y0]
    have := mul_lt_mul_of_pos_left (show 1 - x < Y - k by linarith) B0
    linarith
  have a2 : B / (B + 1) < x / ((B + 1) * k) * (B * k / Y) := by
    have e : x / ((B + 1) * k) * (B * k / Y) = B / (B + 1) * (x / Y) := by field_simp
    rw [e]
    exact lt_mul_of_one_lt_right (div_pos B0 B1) ((one_lt_div Y0).2 Yx)
  have a3 : B / (B + 1) < (A - 1) * (B - A) :=
    a2.trans (mul_lt_mul'' h8 a1 (div_pos x0 (mul_pos B1 k0)).le (div_pos (mul_pos B0 k0) Y0).le)
  have A1 : 0 < A - 1 := (div_pos x0 (mul_pos B1 k0)).trans h8
  have BA : 0 < B - A := (div_pos (mul_pos B0 k0) Y0).trans a1
  refine not_le.1 fun B2 => ?_
  have q : (A - 1) * (B - A) ≤ 1 / 4 := by
    have h1 : (B - 1) ^ 2 ≤ 1 := by
      have := mul_nonneg (show 0 ≤ 2 - B by linarith) (show 0 ≤ B by linarith)
      linarith
    linarith [sq_nonneg (B + 1 - 2 * A)]
  have := (div_lt_iff₀ B1).1 (a3.trans_le q)
  linarith

/-- (10). -/
theorem two_x {k B x : ℝ} (k0 : 0 < k) (B2 : 2 < B) : 2 * x < B * (x ^ 2 / ((B + 1) * k) + k) := by
  have B0 : (0 : ℝ) < B := by linarith
  have d : 0 < (B + 1) * k := mul_pos (by linarith) k0
  have q : 0 < B ^ 2 - B - 1 := by
    have := mul_pos (show 0 < B - 2 by linarith) (show 0 < B + 1 by linarith)
    linarith
  have h : 0 < (B * x - (B + 1) * k) ^ 2 + (B + 1) * (B ^ 2 - B - 1) * k ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (mul_pos (by linarith) q) (pow_pos k0 2))
  have h' : 0 < B * x ^ 2 - 2 * (B + 1) * k * x + B * (B + 1) * k ^ 2 := by
    refine pos_of_mul_pos_right (a := B) ?_ B0.le
    linarith
  have e : B * (x ^ 2 / ((B + 1) * k) + k) - 2 * x = (B * x ^ 2 - 2 * (B + 1) * k * x + B * (B + 1) * k ^ 2) / ((B + 1) * k) := by
    field_simp; ring
  linarith [div_pos h' d]

/-- (11): `(R - x) (x + Y) < (a - m) x`, where `a - m = 1 - x + E`. -/
theorem main {b c k t s y B n E x : ℝ} (b0 : 0 < b) (c0 : 0 < c) (c1 : c < 1) (k0 : 0 < k) (t0 : 0 < t) (s0 : 0 < s) (s1 : s < 1) (y0 : 0 < y) (B0 : 0 < B)
    (hx : x = b * s) (hty : t * y = c * s - (t - k)) (ck : 1 < c + k) (kt : k < t) (h3 : 1 + k < x + B * y) (short : B * x ≤ n)
    (E0 : 0 < E) (EB : E + n < B) (hb : B + x + B * y < b)
    (far1 : b ^ 2 * (t * y * (1 - s + t * y)) ≤ c * (1 - c) * ((1 + n) * E))
    (far2 : E < x ∨ t * y * (1 - s + t * y) ≤ c * (1 - c) * (s * (1 - s))) : (1 - x + y) * (x + B * y) < (1 - x + E) * x := by
  have x0 : 0 < x := hx ▸ mul_pos b0 s0
  have Y0 : 0 < B * y := mul_pos B0 y0
  have n0 : 0 ≤ n := (mul_pos B0 x0).le.trans short
  obtain ⟨A, hA⟩ : ∃ A, E = A * (B * y) := ⟨E / (B * y), (div_mul_cancel₀ _ Y0.ne').symm⟩
  have fd : B * (1 + y) < b * (1 - s) := by rw [mul_one_sub, ← hx]; linarith
  have h8 := ratio b0 c0 c1 k0 t0 y0 B0 x0 n0 hx hty ck (by linarith) (by linarith) fd hA far1
  have q0 : 0 < x / ((B + 1) * k) := div_pos x0 (mul_pos (by linarith) k0)
  have A1 : 1 < A := by linarith
  have YE : B * y < E := hA ▸ lt_mul_of_one_lt_left Y0 A1
  have Yx := Y_lt b0 c0 c1 t0 s0 s1 y0 hx ck kt (by linarith) YE far2
  have h5 : A * (B * y) < B * (1 - x) := by rw [← hA]; linarith
  have B2 := two_lt k0 B0 Y0 Yx h3 h5 h8
  have h10 : x ^ 2 / ((B + 1) * k) + k < x * A + x - 1 := by
    have m := mul_lt_mul_of_pos_left h8 x0
    have e : x * (x / ((B + 1) * k)) = x ^ 2 / ((B + 1) * k) := by ring
    linarith
  have h10' : x + B * y < B * (x * A + x - 1) := by
    have := two_x (x := x) k0 B2
    have := mul_lt_mul_of_pos_left h10 B0
    linarith
  have h11 := mul_lt_mul_of_pos_left h10' y0
  have e : y * (B * (x * A + x - 1)) = x * E + B * y * x - B * y := by rw [hA]; ring
  linarith

/-- The hypotheses of `main` are consistent. -/
example : (1 - (9/10 : ℝ) + 11/20000) * (9/10 + 997 * (11/20000)) < (1 - 9/10 + 11/10) * (9/10) :=
  main (b := 1000) (c := 801/1000) (k := 1993891/10000000) (t := 1/5) (s := 9/10000) (n := 990)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.inr (by norm_num))

end LowFHeight

end

/-- In the corner case with `0 < b (1 - f) + d (m - a)` the heights at both apex edges apply, with the ceiling `s0`. -/
theorem Nums.lowF_height {N : Nums} (L : N.Label) (T : N.NoTwo) (A : N.AltA) (K : 0 < N.K)
    (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) (Jc : 1 ≤ N.J + N.c) (g : 1 < (N.b * N.J + N.c) * N.s0)
    (c1 : N.c < 1) (bs : N.b * N.s1 < 1) (ck : 1 < N.c + N.k)
    (far : 0 < (N.b * (1 - N.f) + N.d * (N.m - N.a)) * (N.b * N.J - (1 - N.c)) + (N.i * N.b - N.d) * (N.b * N.k + (N.a - N.m) * (1 - N.c)) →
      N.b ^ 2 * ((N.c * N.s1 - (1 - N.J - N.k)) * (1 - N.s1 + (N.c * N.s1 - (1 - N.J - N.k)))) ≤ N.c * (1 - N.c) * ((1 + N.m - N.b * N.s1) * (N.a - 1 - N.m + N.b * N.s1)) ∧
        (N.b * (1 - N.f) + N.d * (N.m - N.a) < (N.a - N.m) * (N.i * N.b - N.d) →
          (N.c * N.s1 - (1 - N.J - N.k)) * (1 - N.s1 + (N.c * N.s1 - (1 - N.J - N.k))) ≤ N.c * (1 - N.c) * (N.s1 * (1 - N.s1))))
    (P : 0 < N.b * (1 - N.f) + N.d * (N.m - N.a)) : N.BothHeights := by
  have b0 := L.b0
  have c0 := L.c0
  have d0 := L.d0
  have k0 := L.k0
  have J0 := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.i := sub_pos.2 (L.iJ.trans L.J1)
  have t0 : 0 < 1 - N.J := sub_pos.2 L.J1
  have di : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  obtain ⟨R, hR⟩ : ∃ R, (1 - N.i) * R = N.f - N.d * N.s1 := ⟨_, mul_div_cancel₀ _ j0.ne'⟩
  obtain ⟨y, rfl⟩ : ∃ y, R = 1 + y := ⟨R - 1, by ring⟩
  obtain ⟨B, hB⟩ : ∃ B, N.d * B = N.b * (1 - N.i) := ⟨_, mul_div_cancel₀ _ d0.ne'⟩
  obtain ⟨q, hq⟩ : ∃ q, N.d * q = N.b * N.i := ⟨_, mul_div_cancel₀ _ d0.ne'⟩
  have B0 : 0 < B := pos_of_mul_pos_right (hB ▸ mul_pos b0 j0) d0.le
  have q1 : 1 < q := lt_of_mul_lt_mul_left (a := N.d) (by rw [hq, mul_one, mul_comm]; exact L.di) d0.le
  have hty : (1 - N.J) * y = N.c * N.s1 - (1 - N.J - N.k) := by
    refine mul_left_cancel₀ j0.ne' ?_
    linear_combination (1 - N.J) * hR - L.es
  have y0 : 0 < y := pos_of_mul_pos_right (hty ▸ (show 0 < N.c * N.s1 - (1 - N.J - N.k) by linarith [L.R1])) t0.le
  -- the face `016` against the face `015`
  have e2 : N.b * (N.s0 - N.s1) = B * y - q * (1 - N.H) := by
    refine mul_left_cancel₀ d0.ne' ?_
    linear_combination (-N.b) * L.e2 - N.b * hR - y * hB + (1 - N.H) * hq
  have e1 : N.c * (N.s0 - N.s1) = N.J * (1 - N.H) - (1 - N.J) * y := by linear_combination L.e1 + hty
  have h0 : 0 < 1 - N.H := by
    have e : (N.b * N.J + N.c * q) * (1 - N.H) = N.c * (B * y) + N.b * ((1 - N.J) * y) := by linear_combination N.c * e2 - N.b * e1
    have r : 0 < N.c * (B * y) + N.b * ((1 - N.J) * y) := add_pos (mul_pos c0 (mul_pos B0 y0)) (mul_pos b0 (mul_pos t0 y0))
    exact pos_of_mul_pos_right (e ▸ r) (add_pos (mul_pos b0 J0) (mul_pos c0 (zero_lt_one.trans q1))).le
  have S : N.b * N.s0 < N.b * N.s1 + B * y := by linarith [mul_pos (zero_lt_one.trans q1) h0]
  have h3 : 1 + N.k < N.b * N.s1 + B * y := by
    have g' : N.J * N.H + N.k < N.J * (N.b * N.s0) := by linarith [L.e1]
    have h1 : N.J * (N.b * N.s1 + B * y - q * (1 - N.H)) = N.J * (N.b * N.s0) := by linear_combination (-N.J) * e2
    have h2 : 0 < N.J * ((q - 1) * (1 - N.H)) := mul_pos J0 (mul_pos (sub_pos.2 q1) h0)
    have h4 : N.J * N.k < N.k := by simpa using mul_lt_mul_of_pos_right L.J1 k0
    refine lt_of_mul_lt_mul_left (a := N.J) ?_ J0.le
    linarith
  have short : B * (N.b * N.s1) ≤ N.m - N.b * N.s1 := by
    have h := T.short (by linarith [A.2.2.2]) K (.inl ⟨A.1, A.2.1, A.2.2.1⟩)
    refine le_of_mul_le_mul_left (a := N.d) ?_ d0
    have e : N.d * (B * (N.b * N.s1)) = N.b ^ 2 * N.s1 * (1 - N.i) := by linear_combination N.b * N.s1 * hB
    rw [e]; exact h
  have E0 : 0 < N.a - 1 - (N.m - N.b * N.s1) := by
    have h : N.b * ((1 - N.J) * y) < N.c * (N.a - 1 - (N.m - N.b * N.s1)) := by rw [hty]; linarith [A.2.2.2]
    exact pos_of_mul_pos_right ((mul_pos b0 (mul_pos t0 y0)).trans h) c0.le
  have EB : N.a - 1 - (N.m - N.b * N.s1) + (N.m - N.b * N.s1) < B := by
    have h : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
    have := lt_of_mul_lt_mul_left (a := N.d) (show N.d * (N.a - 1) < N.d * B by linarith) d0.le
    linarith
  have fd' : N.f < N.d := by
    have h : (1 - N.i) * (1 - N.c - N.k) < 0 := mul_neg_of_pos_of_neg j0 (by linarith)
    exact sub_neg.1 (neg_of_mul_neg_right (fd.trans_lt h) J0.le)
  have bf : N.d * (N.b * N.s1 + B + B * y) = N.b * N.f := by linear_combination (1 + y) * hB + N.b * hR
  have hb : B + N.b * N.s1 + B * y < N.b := by
    have h : N.b * N.f < N.d * N.b := (mul_lt_mul_of_pos_left fd' b0).trans_eq (mul_comm _ _)
    have := lt_of_mul_lt_mul_left (bf.trans_lt h) d0.le
    linarith
  have am : 0 < N.a - N.m := by linarith
  have b1 : 1 < N.b := by linarith [mul_pos B0 y0]
  have F := far (by
    have h : 0 ≤ N.b * N.J - (1 - N.c) := by linarith [mul_lt_mul_of_pos_right b1 J0]
    exact add_pos_of_nonneg_of_pos (mul_nonneg P.le h) (mul_pos di (add_pos (mul_pos b0 k0) (mul_pos am (sub_pos.2 c1)))))
  have far1 : N.b ^ 2 * ((1 - N.J) * y * (1 - N.s1 + (1 - N.J) * y)) ≤ N.c * (1 - N.c) * ((1 + (N.m - N.b * N.s1)) * (N.a - 1 - (N.m - N.b * N.s1))) := by
    rw [hty]; exact F.1.trans_eq (by ring)
  have far2 : N.a - 1 - (N.m - N.b * N.s1) < N.b * N.s1 ∨ (1 - N.J) * y * (1 - N.s1 + (1 - N.J) * y) ≤ N.c * (1 - N.c) * (N.s1 * (1 - N.s1)) := by
    by_cases h : N.b * (1 - N.f) + N.d * (N.m - N.a) < (N.a - N.m) * (N.i * N.b - N.d)
    · rw [hty]; exact .inr (F.2 h)
    refine .inl ?_
    have eP : N.b * (1 - N.f) + N.d * (N.m - N.a) = N.d * ((q - 1) - B * y - (N.a - 1 - (N.m - N.b * N.s1))) := by
      linear_combination bf - hq - hB
    have eL : N.i * N.b - N.d = N.d * (q - 1) := by linear_combination -hq
    rw [not_lt, eP, eL] at h
    have h' : (N.a - N.m) * (q - 1) ≤ (q - 1) - B * y - (N.a - 1 - (N.m - N.b * N.s1)) := le_of_mul_le_mul_left (a := N.d) (by linarith) d0
    have : (N.a - N.m) * (q - 1) < 1 * (q - 1) := by linarith [mul_pos B0 y0]
    linarith [lt_of_mul_lt_mul_right this (sub_pos.2 q1).le]
  have key := LowFHeight.main (x := N.b * N.s1) (B := B) (n := N.m - N.b * N.s1) (E := N.a - 1 - (N.m - N.b * N.s1)) b0 c0 c1 k0 t0 L.s10 L.s11 y0 B0 rfl
    hty ck (by linarith [A.2.2.2, T.twoViews (by linarith [A.2.2.2])]) h3 short E0 EB hb far1 far2
  obtain ⟨M, hM⟩ : ∃ M, M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a) := ⟨_, div_mul_cancel₀ _ di.ne'⟩
  have M0 : 0 < M := pos_of_mul_pos_left (hM ▸ P) di.le
  have xR : N.b * N.s1 < 1 + y := by linarith
  refine ⟨K, M, 1 + y, N.s0, hM, M0, hR, .inl le_rfl, .inl ⟨xR, lt_of_mul_lt_mul_left (a := N.b) ?_ b0.le⟩⟩
  have h1 := mul_lt_mul_of_pos_left S (sub_pos.2 xR)
  linarith

/-- A case of the main class may assume that neither of the two tests applies, and that the solid is in none of the regions of `NoOne`, `NoTwo` and `NoThree`. -/
theorem JLeafA.of_twoViews {P : Nums → Prop} (h : JLeafA fun N => N.NoAcross ∧ N.NoTilted ∧ N.NoOne ∧ N.NoTwo ∧ N.NoThree ∧ P N) : JLeafA P :=
  fun y U V N R L p => Classical.byContradiction fun hR =>
    have hN : ¬ Loc y := fun l => hR (Loc.rup l)
    hR (h y U V N R L ⟨p.1, noAcross R L hN, noTilted R L hN, noOne R L hN, noTwo R L hN, noThree R L hN, p.2⟩)

/-- A case of the main class with alternative A which may also assume that neither of the two tests by pairs of views applies, and `Nums.NoOne`:
`m ≤ b`, not the region of `J_ringEdge` (so not `m ≤ a - 1` and `1 + d ≤ i + f`), not the region of `J_edge35`. And `Nums.NoTwo`: ten more regions; in
particular `J + k < 1`, if `c (a - 1 - m) ≥ b (J + k - 1)`. With alternative A this is always so (`Nums.NoTwo.Jk`, `.D`, `.W`).
And `Nums.NoThree`: seventeen more regions, by a far view along an apex edge, by a translated view, by two limit views and a square, by a bounded apex edge and the heights at the apex edges and the walls of the faces `015` and `016`, by two parallel faces, by an outline at the edge `60`, by two views behind the vertex `3`, by three views that cancel, and by slopes along the plane of the face `235` (with and without the view `e`). -/
def JLeafAT (P : Nums → Prop) : Prop := JLeafA fun N => N.NoAcross ∧ N.NoTilted ∧ N.NoOne ∧ N.NoTwo ∧ N.NoThree ∧ P N

/-- Two of the four signs at `0` are zero. -/
def TwoZeros (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) : Prop :=
  (⟪V 0, x 2 - x 3⟫ = 0 ∧ (⟪U 0, x 2 - x 3⟫ = 0 ∨ ⟪V 4, x 2 - x 3⟫ = 0 ∨ ⟪U 4, x 2 - x 3⟫ = 0)) ∨
  (⟪U 0, x 2 - x 3⟫ = 0 ∧ (⟪V 4, x 2 - x 3⟫ = 0 ∨ ⟪U 4, x 2 - x 3⟫ = 0)) ∨ (⟪V 4, x 2 - x 3⟫ = 0 ∧ ⟪U 4, x 2 - x 3⟫ = 0)

/-- A tie with one zero between two centers. -/
def OneZeroBetweenCenters : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Center x 1 → Center x 4 → Tie0 x U V → ¬ TwoZeros x U V → Loc x

/-- A tie with two zeros between two centers. -/
def TwoZerosBetweenCenters : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Center x 1 → Center x 4 → Tie0 x U V → TwoZeros x U V → Loc x

/-- Five balanced vertices, the centers are `0` and `1`, and a tie at the opposite vertex `3`. -/
def TieWithFiveBalanced : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), FiveTwo x U V →
  Tie0 (fun i => x (rot 3 i)) (fun i => U (3 + i)) (fun i => V (3 + i)) → Loc x

/-! ## Ties, and the main class

In the main class there is a label at `3` and the centers are `2`, `4`. With `p`, `e`, `g` the vectors from `3` to `5`, `4`, `6`:
`p = a (2 - 3) + b e - m g`, `0 - 3 = J p + c e + k g`, `1 - 3 = i p - d e + f g`; `s0`, `s1` say that the faces `016`, `015`
contain `s0 g - e`, `s1 g - e`; `H` is the value of the face `016` on `p`. Always (`Nums.Label`): `0 < c, d, k`, `0 < i < J < 1`,
`0 < s1 < s0`, `s1 < 1`, `b s1 < m`.

Alternative A is: `(1-b) k + m (1-J-c) < 0`, `1-c-k + J (m-b) < 0`, `b s0 ≤ H + m`, `b (J+c+k-1) < c (a-1+b-m)`.
Alternative B is: `0 ≤ (1-b) k + m (1-J-c)`, `0 ≤ 1-c-k + J (m-b)`, `m < a-1+b`.
`K = b (1-i) - d (a-1)`.

`Sol x U V`: the ten strict faces. `Loc x`: locally Rupert for every metric. -/

/-- The determinant inequality of the selected label. `y` is the numbering of the label (`x ∘ SelectedLabel.σ`), so `t` and `q`
are the two determinants `ThreeBalancedVertices.Hyp.t` and `.q`. With `T = det (y5-y3) (y4-y3) (y6-y3)`, `q` is `-d T` and
`a t` is `(b (J+k-1) + c (m-a+1)) T`. -/
theorem label_delta {y : Fin 7 → ℝ³} {a b m i d f J c k : ℝ} (a0 : 0 < a) (d0 : 0 < d)
    (hm : y 5 - y 3 = a • (y 2 - y 3) + b • (y 4 - y 3) - m • (y 6 - y 3))
    (hA : y 0 - y 3 = J • (y 5 - y 3) + c • (y 4 - y 3) + k • (y 6 - y 3))
    (hB : y 1 - y 3 = i • (y 5 - y 3) - d • (y 4 - y 3) + f • (y 6 - y 3))
    (t : 0 ≤ det3 (y 6 - y 5) (y 2 - y 5) (y 0 - y 5)) (q : 0 < det3 (y 6 - y 5) (y 1 - y 5) (y 3 - y 5)) :
    b * (J + k - 1) + c * (m - a + 1) ≤ 0 := by
  have E : ∀ j (n : Fin 3), (y 5 - y 3) n = a * (y 2 - y 3) n + b * (y 4 - y 3) n - m * (y 6 - y 3) n ∧
      (y j - y 5) n = (y j - y 3) n - (y 5 - y 3) n ∧
      (y 0 - y 3) n = J * (y 5 - y 3) n + c * (y 4 - y 3) n + k * (y 6 - y 3) n ∧
      (y 1 - y 3) n = i * (y 5 - y 3) n - d * (y 4 - y 3) n + f * (y 6 - y 3) n := fun j n =>
    ⟨by conv_lhs => rw [hm]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul],
      by simp only [PiLp.sub_apply]; ring,
      by conv_lhs => rw [hA]
         simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul],
      by conv_lhs => rw [hB]
         simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]⟩
  obtain ⟨T, hT⟩ : ∃ T, T = det3 (y 5 - y 3) (y 4 - y 3) (y 6 - y 3) := ⟨_, rfl⟩
  have eq : det3 (y 6 - y 5) (y 1 - y 5) (y 3 - y 5) = -(d * T) := by
    have h3 : ∀ n, (y 3 - y 5) n = -(y 5 - y 3) n := fun n => by simp only [PiLp.sub_apply]; ring
    simp only [hT, det3, (E 6 _).2.1, (E 1 _).2.1, h3, (E 0 _).2.2.2]
    ring
  have et : a * det3 (y 6 - y 5) (y 2 - y 5) (y 0 - y 5) = (b * (J + k - 1) + c * (m - a + 1)) * T := by
    have h2 : ∀ n, a * (y 2 - y 5) n = (1 - a) * (y 5 - y 3) n - b * (y 4 - y 3) n + m * (y 6 - y 3) n := fun n => by
      linear_combination a * (E 2 n).2.1 - (E 2 n).1
    have h : a * det3 (y 6 - y 5) (y 2 - y 5) (y 0 - y 5) = det3 (y 6 - y 5) (a • (y 2 - y 5)) (y 0 - y 5) := by
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [h]
    simp only [hT, det3, PiLp.smul_apply, smul_eq_mul, h2, (E 6 _).2.1, (E 0 _).2.1, (E 0 _).2.2.1]
    ring
  have T0 : T < 0 := neg_of_mul_neg_right (neg_pos.1 (eq ▸ q)) d0.le
  exact not_lt.1 fun Δ => (mul_neg_of_pos_of_neg Δ T0).not_ge (et ▸ mul_nonneg a0.le t)

/-- The hypotheses of `label_delta` are consistent. -/
example : (1 : ℝ) * (0 + 0 - 1) + 1 * (0 - 2 + 1) ≤ 0 :=
  label_delta (y := ![!₂[0, -1, 0], !₂[0, 1, 0], !₂[1/2, 1/2, 0], 0, !₂[0, -1, 0], !₂[1, 0, 0], !₂[0, 0, 1]]) (a := 2) (b := 1) (m := 0) (i := 0) (d := 1) (f := 0)
    (J := 0) (c := 1) (k := 0) (by norm_num) one_pos (by ext n; fin_cases n <;> norm_num) (by ext n; fin_cases n <;> norm_num) (by ext n; fin_cases n <;> norm_num)
    (by simp [det3]) (by simp [det3])

section

open MinimalityExtra.ApexEdgeRows

/-- The selected label at `3` of a solid with a vertex that is not balanced, in the nine numbers, if `1 < b J + c`, or the face
`015` is low. -/
theorem threeLabel_big {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V)
    (L : SelectedLabel.Label N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1)
    (h4 : ¬ ∃ w, Cen y 3 0 5 6 w)
    (or : 1 < N.b * N.J + N.c ∨ (1 - N.i) * N.b ^ 2 * ((1 - N.J) * N.f - (1 - N.i) * N.k) < N.d * (N.a - 1) * (N.c * N.f + N.d * N.k))
    (Δ : N.b * (N.J + N.k - 1) + N.c * (N.m - N.a + 1) ≤ 0) : Loc y := by
  intro A
  have RA := R.map A
  rcases le_or_gt (N.b * N.J + N.c) 1 with bc | bc
  · have low := or.resolve_left (not_lt.2 bc)
    obtain ⟨G, E, K, N', v, F', I, C⟩ := coords R L.toNumbers
    have km := (of_missing R C L bc h4).1
    rcases bc.lt_or_eq with - | e
    · exact EdgeToTheOtherApex.isLocallyRupert_of_shape RA (shape_of_low R L bc low h4)
    · exact of_km R L.toNumbers L.a1 L.u L.fim L.wide L.bal L.Jc L.s01 L.s0' L.H1 e.ge km A
  by_cases km : N.J * N.m < N.k
  · exact of_km R L.toNumbers L.a1 L.u L.fim L.wide L.bal L.Jc L.s01 L.s0' L.H1 bc.le km A
  have km' := not_lt.1 km
  by_cases ten : N.m - N.a * N.f ≤ (1 - N.a * N.i) * (N.k / N.J)
  · exact of_mk R L.toNumbers L.a1 L.u L.fim L.wide L.bal L.Jc L.s01 L.s0' L.H1 bc km' ten A
  obtain ⟨-, -, -, k0, i0, -⟩ := R.pos
  have J0 : 0 < N.J := i0.trans R.iJ
  have b1 : 1 < N.b := by
    refine not_le.1 fun b1 => ten ?_
    obtain ⟨G, E, K, N', v, F', I, C⟩ := coords R L.toNumbers
    obtain ⟨h, ai⟩ := low_b R C L b1 h4
    exact h.le.trans (mul_nonneg (sub_pos.2 ai).le (div_pos k0 J0).le)
  have δ : N.J + N.k + N.c * ((N.m - N.a + 1) / N.b) - 1 = (N.b * (N.J + N.k - 1) + N.c * (N.m - N.a + 1)) / N.b := by
    have := (zero_lt_one.trans b1).ne'
    field_simp; ring
  exact ThreeViews.isLocallyRupert_of_cancel RA (ThreeViews.Inequalities.of_label L) b1 (ThreeViews.le_of_no_cen R L b1 h4)
    (.inl (δ ▸ div_nonpos_of_nonpos_of_nonneg Δ (zero_le_one.trans b1.le)))

end

/-- **The selected label.** Why: `selected_label_small_isLocallyRupert` applies, or `threeLabel_big`. -/
theorem threeLabel : ∀ (y : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (N : Nums), N.Ring y U V →
    SelectedLabel.Label N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1 →
    (¬ ∃ w, CentersOfABipyramid.Cen y 3 0 5 6 w) → N.b * (N.J + N.k - 1) + N.c * (N.m - N.a + 1) ≤ 0 → Loc y := by
  intro y U V N R L h4 Δ
  by_cases bc : N.b * N.J + N.c ≤ 1
  swap
  · exact threeLabel_big R L h4 (.inl (not_le.1 bc)) Δ
  by_cases high : N.d * (N.a - 1) * (N.c * N.f + N.d * N.k) ≤ (1 - N.i) * N.b ^ 2 * ((1 - N.J) * N.f - (1 - N.i) * N.k)
  swap
  · exact threeLabel_big R L h4 (.inr (not_le.1 high)) Δ
  exact MinimalityExtra.SelectedLabelSmall.selected_label_small_isLocallyRupert R L.e1 L.e2 L.es L.s10 L.s01 (L.s01.trans L.s0')
    L.mb L.v1 L.K L.wide L.bal L.Jc bc high h4

/-- The shape with `a = 57`, `b = 60`, `m = 56` is in the region `Nums.SlopeInTheFacePlane`. -/
example : ∃ N : Nums, N.Label ∧ N.SlopeInTheFacePlane :=
  ⟨⟨(57), (60), (56), (8/17), (17/30), (13/24), (11/12), (14/15), (2/29), (169558/170143), (12775/680572), (6125/384308)⟩, by constructor <;> norm_num, by norm_num, by norm_num, by norm_num,
    (13736/14111), (14/15), (1/20), (6/5), (11/5), by norm_num⟩

/-- The examples of the statements on the heights at the apex edges. -/
example : ∃ N : Nums, N.Label ∧ N.WallHeight :=
  ⟨⟨(5), (3), (1), (1/2), (1/3), (4/5), (2/3), (1), (1/3), (38/65), (18/65), (9/55)⟩, by constructor <;> norm_num, by norm_num [Nums.K], 43/325,
    .inr ⟨1/3, by norm_num⟩, by norm_num⟩

example : ∃ N : Nums, N.Label ∧ N.BothHeights :=
  ⟨⟨(7/3), (3), (1), (6/11), (1/4), (3/4), (2/3), (7/6), (1/3), (121/212), (13/53), (13/81)⟩, by constructor <;> norm_num, by norm_num [Nums.K], 55/183, 253/162, 194/1113, by norm_num, by norm_num, by norm_num,
    .inr ⟨1/3, by norm_num⟩, .inl (by norm_num)⟩

example : ∃ N : Nums, N.Label ∧ N.BothHeights :=
  ⟨⟨(3), (8), (4), (1/2), (1), (1), (2/3), (1/2), (1/4), (9/11), (9/22), (5/14)⟩, by constructor <;> norm_num, by norm_num [Nums.K], 1/3, 9/7, 9/22, by norm_num, by norm_num, by norm_num,
    .inl le_rfl, .inr (by norm_num)⟩

example : ∃ N : Nums, N.Label ∧ N.HeightAtTheEdge :=
  ⟨⟨(3), (7), (2), (1/3), (2), (3/2), (1/2), (1), (1/2), (3/8), (5/16), (1/4)⟩, by constructor <;> norm_num, by norm_num [Nums.K], by norm_num, by norm_num, -33/2, by norm_num, by norm_num, .inr
    ⟨4/39, 1/2, 5/16, by norm_num [Nums.K], by norm_num, by norm_num, by norm_num, by norm_num, .inl le_rfl, fun s h1 h2 => by
      norm_num at h1 h2 ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]⟩⟩

example : ∃ N : Nums, N.Label ∧ N.HeightAtTheEdge :=
  ⟨⟨(3), (7), (2), (1/3), (2), (3/2), (1/2), (1), (1/2), (3/8), (5/16), (1/4)⟩, by constructor <;> norm_num, by norm_num [Nums.K], by norm_num, by norm_num, -33/2, by norm_num, by norm_num, .inl (by norm_num)⟩

example : ∃ N : Nums, N.Label ∧ N.ParallelFaces :=
  ⟨⟨(23/8), (1), (5/8), (5/8), (1/2), (9/8), (3/4), (1/4), (5/8), (5/17), (21/34), (3/14)⟩, by constructor <;> norm_num, by unfold Nums.ParallelFaces; norm_num⟩

/-- The hypotheses of `J_pentagon` are consistent. -/
example : ∃ N : Nums, N.Label ∧ N.Pentagon :=
  ⟨⟨(59/10), (27/5), (39/10), (1/10), (2/5), (6/5), (2/5), (1/2), (3/5), (2/7), (4/7), (6/23)⟩, by constructor <;> norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, (-94/7), (28/27), by norm_num⟩

/-- **The main class**: a label at `0`, and both neighbors `1` and `4` are centers. -/
def MainClass (Q : Finset ℝ³ → Prop) : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Center x 1 → Center x 4 → Label0 x U V → Settled Q x

/-- A tie at a balanced vertex with two centers as neighbors. -/
def TieBetweenCenters : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Center x 1 → Center x 4 → Tie0 x U V → Loc x

/-! ## Two mirror labels -/

/-- A mirror pair of labels gives a passage. -/
theorem loc_of_mirrorPair (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³) (S : Sol x U V) (M : MPair x) : Loc x := by
  obtain ⟨⟨a, b, m, i, d, f, J, c, k, s1, hm, hA, hB, es, c0, d0, iJ, J1, r⟩,
    a', b', m', i', d', f', J', c', k', s1', hm', hA', hB', es', c0', d0', iJ', J1', r'⟩ := M
  exact bipyramidWithTwoMirrorLabelsIsLocallyRupert x U V a b m i d f J c k s1 a' b' m' i' d' f' J' c' k' s1'
    (rename (S.hU 0) id (by decide)) (rename (S.hU 1) id (by decide)) (rename (S.hU 2) id (by decide)) (rename (S.hU 3) id (by decide)) (rename (S.hU 4) id (by decide))
    (rename (S.hV 0) id (by decide)) (rename (S.hV 1) id (by decide)) (rename (S.hV 2) id (by decide)) (rename (S.hV 3) id (by decide)) (rename (S.hV 4) id (by decide))
    ⟨hm, hA, hB, c0, d0, iJ, J1, es, r⟩ ⟨hm', hA', hB', c0', d0', iJ', J1', es', r'⟩

/-! ## Symmetries -/

theorem Sol.rot (S : Sol x U V) (k : Fin 5) : Sol (fun i => x (rot k i)) (fun i => U (k + i)) (fun i => V (k + i)) :=
  ⟨fun i => rename (S.hU (k + i)) (CentersOfABipyramid.rot k) (by clear * -; revert k i; decide +kernel),
    fun i => rename (S.hV (k + i)) (CentersOfABipyramid.rot k) (by clear * -; revert k i; decide +kernel)⟩

theorem Sol.swap (S : Sol x U V) : Sol (fun i => x (τ i)) V U :=
  ⟨fun i => rename (S.hV i) τ (by clear * -; revert i; decide +kernel), fun i => rename (S.hU i) τ (by clear * -; revert i; decide +kernel)⟩

theorem Sol.mirror (S : Sol x U V) : Sol (fun i => x (ρ i)) ![U 4, U 3, U 2, U 1, U 0] ![V 4, V 3, V 2, V 1, V 0] := by
  constructor <;> intro i <;> fin_cases i
  exacts [rename (S.hU 4) ρ (by decide), rename (S.hU 3) ρ (by decide), rename (S.hU 2) ρ (by decide), rename (S.hU 1) ρ (by decide), rename (S.hU 0) ρ (by decide),
    rename (S.hV 4) ρ (by decide), rename (S.hV 3) ρ (by decide), rename (S.hV 2) ρ (by decide), rename (S.hV 1) ρ (by decide), rename (S.hV 0) ρ (by decide)]

theorem Sol.bal (S : Sol x U V) (h : Bal0 x) : Bal x U V :=
  ⟨rename (S.hU 0) id (by decide), rename (S.hU 1) id (by decide), rename (S.hU 2) id (by decide), rename (S.hU 3) id (by decide), rename (S.hU 4) id (by decide),
    rename (S.hV 0) id (by decide), rename (S.hV 1) id (by decide), rename (S.hV 2) id (by decide), rename (S.hV 3) id (by decide), rename (S.hV 4) id (by decide), h.1, h.2⟩

theorem side_iff {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {u : ℝ³} {a b : Fin 7} :
    Minimality.TricappedViews.Side (fun i => x (σ i)) u a b ↔ Minimality.TricappedViews.Side x u (σ a) (σ b) := by
  refine ⟨fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun j ja jb => ?_⟩, CentersOfABipyramid.side_comp hσ⟩
  obtain ⟨j, rfl⟩ := (Finite.injective_iff_surjective.1 hσ) j
  exact h3 j (fun h => ja (h ▸ rfl)) (fun h => jb (h ▸ rfl))

theorem outline_of_cen {u : ℝ³} {b d p q : Fin 7} (C : Cen x b d p q u) : HasOutline x u ![b, p, d, q] := by
  refine ⟨C.u0, fun i => ?_⟩
  fin_cases i
  exacts [C.bp, C.dp.symm, C.dq, C.bq.symm]

theorem cen_iff {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) {u : ℝ³} {b d p q : Fin 7} : Cen (fun i => x (σ i)) b d p q u ↔ Cen x (σ b) (σ d) (σ p) (σ q) u :=
  ⟨fun C => ⟨C.u0, (side_iff hσ).1 C.bp, (side_iff hσ).1 C.dp, (side_iff hσ).1 C.bq, (side_iff hσ).1 C.dq⟩, Cen.comp hσ⟩

theorem center_iff (k : Fin 5) : Center x k ↔ ∃ u, Cen x (Fin.castAdd 2 (k - 1)) (Fin.castAdd 2 (k + 1)) 5 6 u :=
  exists_congr fun _ => ⟨cen_of, outline_of_cen⟩

theorem center_swap (k : Fin 5) : Center (fun i => x (τ i)) k ↔ Center x k := by
  rw [center_iff, center_iff]
  refine exists_congr fun u => (cen_iff τ_inj).trans ?_
  have e : ∀ k : Fin 5, τ (Fin.castAdd 2 k) = Fin.castAdd 2 k := by decide
  rw [e, e]
  exact ⟨Cen.swap, Cen.swap⟩

theorem center_mirror (k : Fin 5) : Center (fun i => x (ρ i)) k ↔ Center x (-k) := by
  rw [center_iff, center_iff]
  refine exists_congr fun u => (cen_iff ρ_inj).trans ?_
  have e : ∀ k : Fin 5, ρ (Fin.castAdd 2 (k - 1)) = Fin.castAdd 2 (-k + 1) ∧ ρ (Fin.castAdd 2 (k + 1)) = Fin.castAdd 2 (-k - 1) := by decide
  rw [(e k).1, (e k).2]
  exact ⟨Cen.flip, Cen.flip⟩

theorem center_sm1 (c : Center x 4) : Center (fun i => x (τ (ρ i))) 1 :=
  (center_mirror (x := fun i => x (τ i)) 1).2 ((center_swap (x := x) (-1)).2 c)

theorem center_sm4 (c : Center x 1) : Center (fun i => x (τ (ρ i))) 4 :=
  (center_mirror (x := fun i => x (τ i)) 4).2 ((center_swap (x := x) (-4)).2 c)

theorem center_rot (k j : Fin 5) : Center (fun i => x (rot k i)) j ↔ Center x (k + j) := by
  rw [center_iff, center_iff]
  refine exists_congr fun u => (cen_iff (rot_inj k)).trans ?_
  have e : ∀ k j : Fin 5, rot k (Fin.castAdd 2 (j - 1)) = Fin.castAdd 2 (k + j - 1) ∧ rot k (Fin.castAdd 2 (j + 1)) = Fin.castAdd 2 (k + j + 1) := by decide +kernel
  rw [(e k j).1, (e k j).2]
  exact Iff.rfl

theorem Bal0.swap (h : Bal0 x) : Bal0 fun i => x (τ i) := by
  have sw : ∀ a b c d : ℝ³, det3 a b c * det3 a b d = det3 b a c * det3 b a d := fun a b c d => by simp only [det3]; ring
  constructor
  · change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 1 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 2 - x 0); rw [← sw]; exact h.1
  · change 0 < det3 (x 6 - x 0) (x 5 - x 0) (x 4 - x 0) * det3 (x 6 - x 0) (x 5 - x 0) (x 3 - x 0); rw [← sw]; exact h.2

theorem Bal0.mirror (h : Bal0 x) : Bal0 fun i => x (ρ i) := ⟨h.2, h.1⟩

theorem not_loc {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) (h : ¬ Loc x) : ¬ Loc fun i => x (σ i) := fun l => h (l.of_comp hσ)

theorem not_settled {σ : Fin 7 → Fin 7} (hσ : Function.Injective σ) (h : ¬ Settled Q x) : ¬ Settled Q fun i => x (σ i) := fun l => h (l.of_comp hσ)

/-! ## A balanced vertex between two centers -/

/-- `OutlinesOnBothSidesOfAVertexGiveAView`, with the wrong sign at the second view. -/
theorem views (W : Bal x U V) (c1 : Center x 1) (c4 : Center x 4) (h : ⟪V 0, x 2 - x 3⟫ < 0) :
    View0 x U V ∨ ⟪U 4, x 3 - x 2⟫ < 0 ∧ Lab (V 2) (U 2) (U 1) (V 0) (x 5 - x 0) (x 4 - x 0) := by
  obtain ⟨u', C'⟩ := (center_iff 1).1 c1
  obtain ⟨u, C⟩ := (center_iff 4).1 c4
  obtain ⟨r, r0, G0, h1, h2, h3⟩ := W.half C h
  by_cases h4 : 0 < ⟪U 4, r • (x 6 - x 0) - (x 1 - x 0)⟫
  · exact .inl ⟨r, r0, h1, h2, h3, h4⟩
  refine (W.views C C' h).imp id fun l => ⟨?_, l⟩
  rw [not_lt] at h4
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  have sp : ∀ n, ⟪n, x 2 - x 3⟫ = ⟪n, x 2 - x 0⟫ - ⟪n, x 3 - x 0⟫ := fun n => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
  open Minimality.TricappedViews (on off off') in
  have iJ : i < J := by
    rw [sp, CentersOfABipyramid.ev N.hA, CentersOfABipyramid.ev N.hB, on W.b0 1 0, on W.b0 6 0] at h
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 (off W.b0 5 0)).le]
  rw [CentersOfABipyramid.view_inner] at h1 h2 h4
  have g4 := Minimality.TricappedViews.off W.a4 6 0
  have e2 : ⟪U 2, x 2 - x 0⟫ = ⟪U 2, x 3 - x 0⟫ := CentersOfABipyramid.eqv W.a2 2 3
  rw [CentersOfABipyramid.ev N.hA, CentersOfABipyramid.ev N.hB] at e2
  have e4 := sp (U 4)
  rw [CentersOfABipyramid.ev N.hA, CentersOfABipyramid.ev N.hB, Minimality.TricappedViews.on W.a4 5 0] at e4
  have : 0 < ⟪U 2, x 6 - x 0⟫ * ⟪U 4, x 2 - x 3⟫ := by
    have k1 := mul_nonneg (mul_pos (add_pos N.c0 N.d0) G0).le (neg_nonneg.2 h4)
    have k2 := mul_pos (mul_pos (sub_pos.2 iJ) (Minimality.TricappedViews.off' W.a2 5 0)) (neg_pos.2 g4)
    refine lt_of_lt_of_eq (add_pos_of_nonneg_of_pos k1 k2) ?_
    rw [e4]
    linear_combination (-⟪U 4, x 6 - x 0⟫) * e2 - ((c + d) * ⟪U 4, x 6 - x 0⟫) * h1
  have := pos_of_mul_pos_right this G0.le
  rw [← neg_sub, inner_neg_right]; linarith

/-- The plane of `0 5 6` separates `2` from `3`, if `0` is balanced. -/
theorem apart (W : Bal x U V) : det3 (x 5 - x 0) (x 6 - x 0) (x 2 - x 0) * det3 (x 5 - x 0) (x 6 - x 0) (x 3 - x 0) ≤ 0 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  have e : ∀ p e g : ℝ³, ∀ J c k : ℝ, det3 p g (J • p + c • e + k • g) = c * det3 p g e := fun p e g J c k => by
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [N.hA, N.hB, e, e]
  nlinarith [mul_pos N.c0 N.d0, mul_self_nonneg (det3 (x 5 - x 0) (x 6 - x 0) (x 1 - x 0))]

theorem wrong_side (OJ : MainClass Q) (S : Sol x U V) (b : Bal0 x) (c1 : Center x 1) (c4 : Center x 4) (h : ⟪V 0, x 2 - x 3⟫ < 0) : Settled Q x := by
  by_contra hR
  have hN : ¬ Loc x := fun l => hR (Loc.rup l).settled
  rcases views (S.bal b) c1 c4 h with l | ⟨h', l⟩
  · exact hR (OJ x U V S b c1 c4 ⟨h, l⟩)
  · have hN' := not_loc ρ_inj (not_loc τ_inj hN)
    refine not_settled ρ_inj (not_settled τ_inj hR) (OJ _ _ _ S.swap.mirror b.swap.mirror (center_sm1 c4) (center_sm4 c1) ⟨h', l⟩)

theorem neg_z {n : ℝ³} {i j : Fin 7} (h : 0 < ⟪n, x i - x j⟫) : ⟪n, x j - x i⟫ < 0 := by rw [← neg_sub, inner_neg_right]; linarith

theorem not_balanced_between (OJ : MainClass Q) (OT : TieBetweenCenters) (S : Sol x U V) (b : Bal0 x) (c1 : Center x 1) (c4 : Center x 4) : Settled Q x := by
  by_contra hR
  have hN : ¬ Loc x := fun l => hR (Loc.rup l).settled
  have c1' := (center_mirror (x := x) 1).2 c4
  have c4' := (center_mirror (x := x) 4).2 c1
  by_cases w : Wrong0 x U V
  · rcases w with h | h | h | h
    · exact hR (wrong_side OJ  S b c1 c4 h)
    · exact not_settled τ_inj hR (wrong_side OJ  S.swap b.swap ((center_swap _).2 c1) ((center_swap _).2 c4) h)
    · exact not_settled ρ_inj hR (wrong_side OJ  S.mirror b.mirror c1' c4' (neg_z h))
    · exact not_settled ρ_inj (not_settled τ_inj hR) (wrong_side OJ  S.swap.mirror b.swap.mirror (center_sm1 c4) (center_sm4 c1) (neg_z h))
  by_cases t : Tie0 x U V
  · exact hN (OT x U V S b c1 c4 t)
  · have W := S.bal b
    have w' := w
    simp only [Wrong0, not_or, not_lt] at w'
    have t' : ¬ (⟪V 0, x 2 - x 3⟫ = 0 ∨ ⟪U 0, x 2 - x 3⟫ = 0 ∨ ⟪V 4, x 2 - x 3⟫ = 0 ∨ ⟪U 4, x 2 - x 3⟫ = 0) := fun h => t ⟨w, h⟩
    simp only [not_or] at t'
    exact hN (bipyramidWithASideAcrossAPlaneIsLocallyRupert x U V W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
      (lt_of_le_of_ne w'.2.1 (Ne.symm t'.2.1)) (lt_of_le_of_ne w'.1 (Ne.symm t'.1)) (lt_of_le_of_ne w'.2.2.2 t'.2.2.2) (lt_of_le_of_ne w'.2.2.1 t'.2.2.1) (apart W))

theorem nn (OJ : MainClass Q) (OT : TieBetweenCenters) (S : Sol x U V) (hR : ¬ Settled Q x) : NN x := fun k b ⟨c, c'⟩ =>
  not_settled (rot_inj k) hR (not_balanced_between OJ OT  (S.rot k) b ((center_rot k 1).2 c') ((center_rot k 4).2 (by
    have e : ∀ k : Fin 5, k - 1 = k + 4 := by decide
    rwa [e] at c)))

/-! ## Rotation of the words -/

theorem rot_rot : ∀ (k j : Fin 5) (i : Fin 7), rot k (rot j i) = rot (k + j) i := by decide +kernel
theorem balanced_rot (k j : Fin 5) : Balanced (fun i => x (rot k i)) j ↔ Balanced x (k + j) := by
  simp only [Balanced, rot_rot]

theorem trichotomy (S : Sol x U V) (b : Bal0 x) : Wrong0 x U V ∨ Tie0 x U V ∨ Loc x := by
  by_cases w : Wrong0 x U V
  · exact .inl w
  by_cases t : Tie0 x U V
  · exact .inr (.inl t)
  have W := S.bal b
  have w' := w
  simp only [Wrong0, not_or, not_lt] at w'
  have t' : ¬ (⟪V 0, x 2 - x 3⟫ = 0 ∨ ⟪U 0, x 2 - x 3⟫ = 0 ∨ ⟪V 4, x 2 - x 3⟫ = 0 ∨ ⟪U 4, x 2 - x 3⟫ = 0) := fun h => t ⟨w, h⟩
  simp only [not_or] at t'
  exact .inr (.inr (bipyramidWithASideAcrossAPlaneIsLocallyRupert x U V W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1 W.b2 W.b3 W.b4
    (lt_of_le_of_ne w'.2.1 (Ne.symm t'.2.1)) (lt_of_le_of_ne w'.1 (Ne.symm t'.1)) (lt_of_le_of_ne w'.2.2.2 t'.2.2.2) (lt_of_le_of_ne w'.2.2.1 t'.2.2.1) (apart W)))

/-! ## Ties at a vertex of the ring -/

namespace Ties

open MinimalityExtra
open MinimalityExtra.CentersOfABipyramid (Bal Cen ρ τ ρ_inj τ_inj)
open MinimalityExtra.FiveWrongOrders (Loc)
open Minimality.TricappedViews (on off off')

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {t α β : ℝ}

/-- The point `M` and the coefficients of `0`, for a balanced vertex. -/
theorem tie_numbers (W : Bal x U V) : ∃ t α β : ℝ, 0 < t ∧ t < 1 ∧
    x 0 - (x 3 + t • (x 2 - x 3)) =
      α • (x 5 - (x 3 + t • (x 2 - x 3))) + β • (x 6 - (x 3 + t • (x 2 - x 3))) := by
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  have c0 := N.c0; have d0 := N.d0
  have cd : 0 < c + d := add_pos c0 d0
  obtain ⟨t, ht⟩ : ∃ t, t = d / (c + d) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact div_pos d0 cd
  have t1 : t < 1 := by rw [ht, div_lt_one cd]; linarith
  have tc : t * (c + d) = d := by rw [ht]; exact div_mul_cancel₀ _ cd.ne'
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = t * J + (1 - t) * i := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = t * k + (1 - t) * f := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact add_pos (mul_pos t0 N.J0) (mul_pos (sub_pos.2 t1) N.i0)
  have n0 : 0 < n := by rw [hn]; exact add_pos (mul_pos t0 N.k0) (mul_pos (sub_pos.2 t1) N.f0)
  have m0 : M - x 0 = l • (x 5 - x 0) + n • (x 6 - x 0) := by
    have e : M - x 0 = t • (x 2 - x 0) + (1 - t) • (x 3 - x 0) := by rw [hM]; module
    have z : t * c - (1 - t) * d = 0 := by linear_combination tc
    have e' : t • (J • (x 5 - x 0) + c • (x 1 - x 0) + k • (x 6 - x 0)) +
        (1 - t) • (i • (x 5 - x 0) + (-d) • (x 1 - x 0) + f • (x 6 - x 0)) =
        l • (x 5 - x 0) + n • (x 6 - x 0) + (t * c - (1 - t) * d) • (x 1 - x 0) := by
      rw [hl, hn]; module
    rw [e, N.hA, N.hB, e', z, zero_smul, add_zero]
  have U2p : 0 < ⟪U 2, x 5 - x 0⟫ := off' W.a2 5 0
  have U2q : ⟪U 2, x 6 - x 0⟫ < ⟪U 2, x 5 - x 0⟫ := by
    have := off W.a2 6 5
    rw [inner_sub_right, inner_sub_right]
    rw [inner_sub_right] at this
    linarith
  have L : 0 < l + n - 1 := by
    have e : ⟪U 2, M - x 0⟫ = ⟪U 2, x 5 - x 0⟫ := by
      rw [hM, inner_sub_right, inner_sub_right, inner_add_right, real_inner_smul_right, inner_sub_right,
        SideParallelToTwoFaces.eq_of W.a2 2 5, SideParallelToTwoFaces.eq_of W.a2 3 5]
      ring
    rw [m0, inner_add_right, real_inner_smul_right, real_inner_smul_right] at e
    have h := mul_lt_mul_of_pos_left U2q n0
    have : 0 < (l + n - 1) * ⟪U 2, x 5 - x 0⟫ := by linarith
    exact pos_of_mul_pos_left this U2p.le
  refine ⟨t, l / (l + n - 1), n / (l + n - 1), t0, t1, ?_⟩
  rw [← hM]
  have e5 : x 5 - M = (x 5 - x 0) - (M - x 0) := by abel
  have e6 : x 6 - M = (x 6 - x 0) - (M - x 0) := by abel
  have e0 : x 0 - M = -(M - x 0) := by abel
  rw [e5, e6, e0, m0]
  match_scalars <;> field_simp <;> ring

/-- A center at `4` and a tie at the face `015` force `1 < α`. -/
theorem alpha_gt (W : Bal x U V) (c4 : Center x 4) (B : TiedSides.Base x U V t α β)
    (k0 : ⟪U 0, x 2 - x 3⟫ = 0) : 1 < α := by
  obtain ⟨u, C⟩ := (center_iff 4).1 c4
  obtain ⟨w, S⟩ := W.signs C
  have ab := (B.tied k0).1
  have Q := B.signs
  obtain ⟨g, h, c, e⟩ := B.coords ab w
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have E := B.dot
  rw [← hM] at Q E
  have val : ∀ m : ℝ³, ⟪m, w⟫ = g * (⟪m, x 5 - M⟫ - ⟪m, x 0 - M⟫) + h * (⟪m, x 6 - M⟫ - ⟪m, x 0 - M⟫) +
      c * ⟪m, x 2 - x 3⟫ := fun m => by
    rw [← inner_sub_right, ← inner_sub_right, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    nth_rw 1 [e]; simp only [inner_add_right, real_inner_smul_right]
  have h2 := val (U 2)
  have k2 := val (V 2)
  have h0 := val (U 0)
  rw [E, Q.u2p, on B.a2 2 3] at h2
  rw [E, Q.v2q, on B.b2 2 3] at k2
  have a5 : ⟪U 0, x 0 - M⟫ = ⟪U 0, x 5 - M⟫ := by
    rw [inner_sub_right, inner_sub_right, SideParallelToTwoFaces.eq_of B.a0 0 5]
  have q : ⟪U 0, x 6 - M⟫ < ⟪U 0, x 0 - M⟫ := by
    rw [inner_sub_right, inner_sub_right]; exact sub_lt_sub_right (SideParallelToTwoFaces.lt_of B.a0 6 0) _
  rw [a5] at q
  rw [a5, k0] at h0
  have hn : h < 0 := by
    by_contra! n
    linarith [mul_nonpos_of_nonneg_of_nonpos n (sub_neg.2 q).le, S.u0]
  have m1 : h * (1 - β) - g * β < 0 := by
    have : (h * (1 - β) - g * β) * ⟪U 2, x 6 - M⟫ = ⟪U 2, w⟫ := by linear_combination -h2
    by_contra! n
    linarith [mul_nonpos_of_nonneg_of_nonpos n Q.u2q.le, S.u2]
  have m2 : g * (1 - α) - h * α < 0 := by
    have : (g * (1 - α) - h * α) * ⟪V 2, x 5 - M⟫ = ⟪V 2, w⟫ := by linear_combination -k2
    by_contra! n
    linarith [mul_nonpos_of_nonneg_of_nonpos n Q.v2p.le, S.v2]
  have α0 := B.pos.1
  have β0 := B.pos.2
  by_contra! a
  have gn : g < 0 := by
    by_contra! n
    linarith [mul_nonneg n (sub_nonneg.2 a), mul_neg_of_neg_of_pos hn α0]
  have b1 : β < 1 := by
    by_contra! n
    linarith [mul_nonneg (neg_nonneg.2 hn.le) (sub_nonneg.2 n), mul_neg_of_neg_of_pos gn β0]
  exact absurd ab (by
    have H := neg_pos.2 hn
    have G := neg_pos.2 gn
    have s1 : -g * β < -h * (1 - β) := by linarith
    have s2 : -h * α < -g * (1 - α) := by linarith
    have s3 := mul_lt_mul'' s1 s2 (mul_pos G β0).le (mul_pos H α0).le
    have : (-g * -h) * (α * β) < (-g * -h) * ((1 - α) * (1 - β)) := by linarith
    have := lt_of_mul_lt_mul_left this (mul_pos G H).le
    linarith)

/-- A center at `1` and a tie at the face `046` force `1 < β`. -/
theorem beta_gt (W : Bal x U V) (c1 : Center x 1) (B : TiedSides.Base x U V t α β)
    (k4 : ⟪V 4, x 2 - x 3⟫ = 0) : 1 < β := by
  have e1 : ∀ i, ρ (τ i) = SideParallelToTwoFaces.σ i := by decide
  have e2 : ∀ i, τ (ρ i) = SideParallelToTwoFaces.σ i := by decide
  have W' : Bal (fun i => x (SideParallelToTwoFaces.σ i)) ![V 4, V 3, V 2, V 1, V 0] ![U 4, U 3, U 2, U 1, U 0] := by
    have := W.mirror.swap
    simpa only [e1] using this
  have c' : Center (fun i => x (SideParallelToTwoFaces.σ i)) 4 := by
    have := center_sm4 c1
    simpa only [e2] using this
  refine alpha_gt W' c' B.mirror ?_
  change ⟪V 4, x 3 - x 2⟫ = 0
  rw [← neg_sub, inner_neg_right, k4, neg_zero]

/-- Two faces at the same apex are not both parallel to the side. -/
theorem same_pole (W : Bal x U V) (k0 : ⟪U 0, x 2 - x 3⟫ = 0) : ⟪U 4, x 2 - x 3⟫ ≠ 0 := by
  obtain ⟨J, c, k, i, d, f, a, b, m, N⟩ := W.num
  have e : x 2 - x 3 = (J - i) • (x 5 - x 0) + (c + d) • (x 1 - x 0) + (k - f) • (x 6 - x 0) := by
    rw [← sub_sub_sub_cancel_right (x 2) (x 3) (x 0), N.hA, N.hB]; module
  have v : ∀ n : ℝ³, ⟪n, x 2 - x 3⟫ =
      (J - i) * ⟪n, x 5 - x 0⟫ + (c + d) * ⟪n, x 1 - x 0⟫ + (k - f) * ⟪n, x 6 - x 0⟫ := fun n => by
    rw [e]; simp only [inner_add_right, real_inner_smul_right]
  have h0 := v (U 0)
  rw [k0, on W.a0 5 0, on W.a0 1 0, mul_zero, mul_zero, zero_add, zero_add] at h0
  have kf : k - f = 0 := (mul_eq_zero.1 h0.symm).resolve_right (show ⟪U 0, x 6 - x 0⟫ < 0 from off W.a0 6 0).ne
  have h4 := v (U 4)
  rw [kf, on W.a4 5 0, mul_zero, zero_mul, zero_add, add_zero] at h4
  rw [h4]
  exact (mul_neg_of_pos_of_neg (add_pos N.c0 N.d0) (show ⟪U 4, x 1 - x 0⟫ < 0 from off W.a4 1 0)).ne

theorem neg_d {n : ℝ³} : ⟪n, x 3 - x 2⟫ = -⟪n, x 2 - x 3⟫ := by rw [← neg_sub, inner_neg_right]

/-- One tie, at the face `015`, between two centers. -/
theorem one0 (S : Sol x U V) (b : Bal0 x) (c4 : Center x 4) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) : Loc x := by
  have W := S.bal b
  obtain ⟨t, α, β, t0, t1, e⟩ := tie_numbers W
  have B : TiedSides.Base x U V t α β :=
    ⟨W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4, t0.le, t1.le, e⟩
  exact bipyramidWithASideParallelToOneFaceIsLocallyRupert x U V t α β W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1
    W.b2 W.b3 W.b4 k0 l0 k4 l4 t0.le t1.le e (alpha_gt W c4 B k0)

/-- One tie, at the face `016`. -/
theorem one1 (S : Sol x U V) (b : Bal0 x) (c4 : Center x 4) (k0 : 0 < ⟪U 0, x 2 - x 3⟫)
    (l0 : ⟪V 0, x 2 - x 3⟫ = 0) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) : Loc x :=
  (one0 S.swap b.swap ((center_swap 4).2 c4) l0 k0 l4 k4).of_comp τ_inj

/-- One tie, at the face `045`. -/
theorem one4 (S : Sol x U V) (b : Bal0 x) (c1 : Center x 1) (k0 : 0 < ⟪U 0, x 2 - x 3⟫)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ = 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) : Loc x := by
  refine (one0 S.mirror b.mirror ((center_mirror 4).2 c1) ?_ ?_ ?_ ?_).of_comp ρ_inj
  · change ⟪U 4, x 3 - x 2⟫ = 0; rw [neg_d]; linarith
  · change 0 < ⟪V 4, x 3 - x 2⟫; rw [neg_d]; linarith
  · change ⟪U 0, x 3 - x 2⟫ < 0; rw [neg_d]; linarith
  · change ⟪V 0, x 3 - x 2⟫ < 0; rw [neg_d]; linarith

theorem signs_of (t : ¬ Wrong0 x U V) : 0 ≤ ⟪V 0, x 2 - x 3⟫ ∧ 0 ≤ ⟪U 0, x 2 - x 3⟫ ∧
    ⟪V 4, x 2 - x 3⟫ ≤ 0 ∧ ⟪U 4, x 2 - x 3⟫ ≤ 0 := by
  simp only [Wrong0, not_or, not_lt] at t
  exact t

theorem oneZeroBetweenCenters : OneZeroBetweenCenters := by
  intro x U V S b c1 c4 ⟨nw, z⟩ one
  obtain ⟨l0, k0, l4, k4⟩ := signs_of nw
  simp only [TwoZeros, not_or, not_and] at one
  obtain ⟨n1, n2, n3⟩ := one
  rcases z with z | z | z | z
  · obtain ⟨a, c, d⟩ := n1 z
    exact one1 S b c4 (k0.lt_of_ne' a) z (k4.lt_of_ne d) (l4.lt_of_ne c)
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).1 z
    obtain ⟨c, d⟩ := n2 z
    exact one0 S b c4 z (l0.lt_of_ne' a) (k4.lt_of_ne d) (l4.lt_of_ne c)
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).2.1 z
    have c : ⟪U 0, x 2 - x 3⟫ ≠ 0 := fun h => (n2 h).1 z
    exact (one4 S.swap b.swap ((center_swap 1).2 c1) (l0.lt_of_ne' a) (k0.lt_of_ne' c) z (k4.lt_of_ne (n3 z))).of_comp τ_inj
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).2.2 z
    have c : ⟪U 0, x 2 - x 3⟫ ≠ 0 := fun h => (n2 h).2 z
    have d : ⟪V 4, x 2 - x 3⟫ ≠ 0 := fun h => n3 h z
    exact one4 S b c1 (k0.lt_of_ne' c) (l0.lt_of_ne' a) z (l4.lt_of_ne d)

/-- Two ties at one side of the ring: the faces `015` and `016`. -/
theorem two01 (S : Sol x U V) (b : Bal0 x) (k0 : ⟪U 0, x 2 - x 3⟫ = 0) (l0 : ⟪V 0, x 2 - x 3⟫ = 0)
    (k4 : ⟪U 4, x 2 - x 3⟫ ≤ 0) (l4 : ⟪V 4, x 2 - x 3⟫ ≤ 0) : Loc x := by
  have W := S.bal b
  obtain ⟨t, α, β, t0, t1, e⟩ := tie_numbers W
  exact bipyramidWithTwoParallelRingSidesIsLocallyRupert x U V t α β W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1
    W.b2 W.b3 W.b4 k0 l0 (k4.lt_of_ne (same_pole W k0)) (l4.lt_of_ne (same_pole (x := fun i => x (τ i)) W.swap l0)) t0 t1.le e

/-- Cross ties at the faces `015` and `046`. -/
theorem cross (S : Sol x U V) (b : Bal0 x) (c1 : Center x 1) (c4 : Center x 4) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l4 : ⟪V 4, x 2 - x 3⟫ = 0) (l0 : 0 ≤ ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ ≤ 0) : Loc x := by
  have W := S.bal b
  obtain ⟨t, α, β, t0, t1, e⟩ := tie_numbers W
  have B : TiedSides.Base x U V t α β :=
    ⟨W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4, t0.le, t1.le, e⟩
  have n : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => same_pole (x := fun i => x (τ i)) W.swap h l4
  exact bipyramidWithASideParallelToTwoFacesIsLocallyRupert x U V t α β W.a0 W.a1 W.a2 W.a3 W.a4 W.b0 W.b1
    W.b2 W.b3 W.b4 k0 l4 (l0.lt_of_ne' n) (k4.lt_of_ne (same_pole W k0)) t0.le t1.le e (alpha_gt W c4 B k0)
    (beta_gt W c1 B l4)

theorem twoZerosBetweenCenters : TwoZerosBetweenCenters := by
  intro x U V S b c1 c4 ⟨nw, _⟩ two
  obtain ⟨l0, k0, l4, k4⟩ := signs_of nw
  have W := S.bal b
  rcases two with ⟨z, z' | z' | z'⟩ | ⟨z, z' | z'⟩ | ⟨z, z'⟩
  · exact two01 S b z' z k4 l4
  · exact (same_pole (x := fun i => x (τ i)) W.swap z z').elim
  · exact (cross S.swap b.swap ((center_swap 1).2 c1) ((center_swap 4).2 c4) z z' k0 l4).of_comp τ_inj
  · exact cross S b c1 c4 z z' l0 k4
  · exact (same_pole W z z').elim
  · refine (two01 S.mirror b.mirror ?_ ?_ ?_ ?_).of_comp ρ_inj
    · change ⟪U 4, x 3 - x 2⟫ = 0; rw [neg_d, z', neg_zero]
    · change ⟪V 4, x 3 - x 2⟫ = 0; rw [neg_d, z, neg_zero]
    · change ⟪U 0, x 3 - x 2⟫ ≤ 0; rw [neg_d]; linarith
    · change ⟪V 0, x 3 - x 2⟫ ≤ 0; rw [neg_d]; linarith

end Ties

namespace FiveTies

open MinimalityExtra
open MinimalityExtra.CentersOfABipyramid (ρ τ rot rot_inj)
open MinimalityExtra.FiveWrongOrders (Loc)
open MinimalityExtra.SideParallelToTwoFacesSmall
open Minimality.TricappedViews (on)
open MinimalityExtra.SideParallelToTwoFaces (σ eq_of lt_of)

variable {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³}

/-- Section 1b: a tie with one zero has a neighboring center. -/
def ZeroGivesCenter : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Tie0 x U V → ¬ TwoZeros x U V → Center x 1 ∨ Center x 4

/-- Section 2a: the two zeros are at the same ring side. -/
def SameSide : Prop := ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), Sol x U V → Bal0 x → Tie0 x U V →
  (⟪V 0, x 2 - x 3⟫ = 0 ∧ ⟪U 0, x 2 - x 3⟫ = 0) ∨ (⟪V 4, x 2 - x 3⟫ = 0 ∧ ⟪U 4, x 2 - x 3⟫ = 0) → Loc x

theorem turned {u : ℝ³} {a b c d : Fin 7} (h : HasOutline x u ![a, b, c, d]) : HasOutline x u ![b, a, d, c] := by
  refine ⟨h.1, fun i => ?_⟩
  have key : ∀ i j : Fin 4, (![a, b, c, d] : Fin 4 → Fin 7) j = ![b, a, d, c] (i + 1) → ![a, b, c, d] (j + 1) = ![b, a, d, c] i →
      ∃ m : ℝ³, ⟪m, u⟫ = 0 ∧ ⟪m, x (![b, a, d, c] (i + 1)) - x (![b, a, d, c] i)⟫ = 0 ∧
        ∀ k, k ≠ ![b, a, d, c] i → k ≠ ![b, a, d, c] (i + 1) → ⟪m, x k - x (![b, a, d, c] i)⟫ < 0 := by
    intro i j e1 e2
    obtain ⟨m, m1, m2, m3⟩ := h.2 j
    rw [e1, e2] at m2 m3
    have m4 : ⟪m, x (![b, a, d, c] (i + 1)) - x (![b, a, d, c] i)⟫ = 0 := by
      rw [← neg_sub, inner_neg_right, m2, neg_zero]
    refine ⟨m, m1, m4, fun k k1 k2 => ?_⟩
    have e : x k - x (![b, a, d, c] i) = (x k - x (![b, a, d, c] (i + 1))) + (x (![b, a, d, c] (i + 1)) - x (![b, a, d, c] i)) := by abel
    rw [e, inner_add_right, m4, add_zero]
    exact m3 k k2 k1
  fin_cases i
  exacts [key 0 0 rfl rfl, key 1 3 rfl rfl, key 2 2 rfl rfl, key 3 1 rfl rfl]

/-- Cross ties with `1 < β`: the vertex `1` is a center. -/
theorem center_of_beta {t α β : ℝ} (W : Cross x U V t α β) (β1 : 1 < β) : Center x 1 := by
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - M := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - M := ⟨_, rfl⟩
  have F := W.values hM hp hq
  obtain ⟨s, H⟩ := W.bip
  have small : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < ⟪U 0, p⟫ + η * ⟪U 0, q⟫ ∧ 0 < ⟪-V 4, p⟫ + η * ⟪-V 4, q⟫ := by
    have a : 0 < ⟪-V 4, p⟫ := by
      rw [inner_neg_left, neg_pos]
      refine neg_of_mul_neg_right (a := α) ?_ F.α0.le
      rw [F.V4p]; exact mul_neg_of_neg_of_pos (sub_neg.2 β1) F.V4q
    exact (pos_near (.inl F.U0p)).and (pos_near (.inl a))
  obtain ⟨η, ⟨h1, h2⟩, η0⟩ := (small.and self_mem_nhdsWithin).exists
  have η0' : 0 < η := η0
  obtain ⟨y, hy⟩ : ∃ y, y = p + η • q := ⟨_, rfl⟩
  have ey : ∀ N : ℝ³, ⟪N, y⟫ = ⟪N, p⟫ + η * ⟪N, q⟫ := fun N => by
    rw [hy, inner_add_right, real_inner_smul_right]
  have d : ∀ N : ℝ³, 0 < ⟪N, x 2 - x 3⟫ → Pos (x 2 - x 3) y N := fun _ h => .inl h
  have z : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → 0 < ⟪N, y⟫ → Pos (x 2 - x 3) y N := fun _ a b => .inr ⟨a, b⟩
  have n0 : ∀ N : ℝ³, ⟪N, x 2 - x 3⟫ = 0 → ⟪-N, x 2 - x 3⟫ = 0 := fun N h => by rw [inner_neg_left, h, neg_zero]
  have far := W.far y
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at far
  obtain ⟨f1, -, f4, g0, g1, -⟩ := far
  have L : ∀ N ∈ [U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4], Pos (x 2 - x 3) y N := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨z _ W.k0 (by rw [ey]; exact h1), f1, z _ (n0 _ (on W.a2 2 3)) ?_, f4, g0, g1, z _ (n0 _ (on W.b2 2 3)) ?_,
      z _ (n0 _ W.l4) (by rw [ey]; exact h2)⟩
    · rw [ey, inner_neg_left, inner_neg_left, F.U2p, neg_zero, zero_add]
      exact mul_pos η0' (neg_pos.2 F.U2q)
    · rw [ey, inner_neg_left, inner_neg_left, F.V2q, neg_zero, mul_zero, add_zero]
      exact neg_pos.2 F.V2p
  have E : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ N ∈ [U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4], 0 < ⟪N, (x 2 - x 3) + ε • y⟫ :=
    ([U 0, U 1, -U 2, -U 4, V 0, V 1, -V 2, -V 4].finite_toSet.eventually_all).2 fun N hN => (L N hN).view
  obtain ⟨ε, h⟩ := E.exists
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨a0, a1, a2, a4, b0, b1, b2, b4⟩ := h
  have Q : EdgeViewOfABipyramid.Quad U V ((x 2 - x 3) + ε • y) :=
    ⟨a0, a1, neg_of_neg a2, neg_of_neg a4, b0, b1, neg_of_neg b2, neg_of_neg b4⟩
  exact ⟨_, turned (EdgeViewOfABipyramid.Quad.outline H Q)⟩

/-- Cross ties at `0`, and neither `1` nor `4` is a center. -/
theorem cross (S : Sol x U V) (b : Bal0 x) (k0 : ⟪U 0, x 2 - x 3⟫ = 0) (l4 : ⟪V 4, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (c1 : ¬ Center x 1) (c4 : ¬ Center x 4) : Loc x := by
  have a4 : IsOuterNormal x {0, 4, 5} (U 4) :=
    (show ({Fin.castAdd 2 4, Fin.castAdd 2 (4 + 1), 5} : Finset (Fin 7)) = {0, 4, 5} by decide) ▸ S.hU 4
  have b4 : IsOuterNormal x {0, 4, 6} (V 4) :=
    (show ({Fin.castAdd 2 4, Fin.castAdd 2 (4 + 1), 6} : Finset (Fin 7)) = {0, 4, 6} by decide) ▸ S.hV 4
  have a0 : IsOuterNormal x {0, 1, 5} (U 0) := S.hU 0
  have a1 : IsOuterNormal x {1, 2, 5} (U 1) := S.hU 1
  have a2 : IsOuterNormal x {2, 3, 5} (U 2) := S.hU 2
  have a3 : IsOuterNormal x {3, 4, 5} (U 3) := S.hU 3
  have b0 : IsOuterNormal x {0, 1, 6} (V 0) := S.hV 0
  have b1 : IsOuterNormal x {1, 2, 6} (V 1) := S.hV 1
  have b2 : IsOuterNormal x {2, 3, 6} (V 2) := S.hV 2
  have b3 : IsOuterNormal x {3, 4, 6} (V 3) := S.hV 3
  obtain ⟨s, H⟩ := AnglesOfABipyramid.bip_of a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - x 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - x 0 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 7 → ℝ, δ = fun i => det3 p q (x i - x 0) := ⟨_, rfl⟩
  have d1 : s * δ 1 < 0 := by
    have h := H.s0p 6 (by decide)
    have e : -Minimality.det3 (x 1 - x 0) (x 5 - x 0) (x 6 - x 0) = -δ 1 := by
      simp only [hδ, hp, hq, det3, Minimality.det3_expand, PiLp.sub_apply]; ring
    rw [e] at h; linarith
  have d4 : 0 < s * δ 4 := by
    have h := H.s4p 6 (by decide)
    have e : -Minimality.det3 (x 0 - x 4) (x 5 - x 4) (x 6 - x 4) = δ 4 := by
      simp only [hδ, hp, hq, det3, Minimality.det3_expand, PiLp.sub_apply]; ring
    rwa [e] at h
  have s2 : 0 < s * s := mul_self_pos.2 H.s0
  have b12 : 0 < δ 1 * δ 2 := by rw [hδ, hp, hq]; exact b.1
  have b43 : 0 < δ 4 * δ 3 := by rw [hδ, hp, hq]; exact b.2
  have d2 : s * δ 2 < 0 := by
    have : (s * δ 1) * (s * δ 2) = (s * s) * (δ 1 * δ 2) := by ring
    exact neg_of_mul_pos_right (this ▸ mul_pos s2 b12) d1.le
  have d3 : 0 < s * δ 3 := by
    have : (s * δ 4) * (s * δ 3) = (s * s) * (δ 4 * δ 3) := by ring
    exact pos_of_mul_pos_right (this ▸ mul_pos s2 b43) d4.le
  -- the point of the side `23` in the plane of `0`, `5`, `6`
  have ne : δ 3 - δ 2 ≠ 0 := fun h => by
    have : s * δ 3 = s * δ 2 := by rw [sub_eq_zero.1 h]
    linarith
  obtain ⟨t, ht⟩ : ∃ t, t = δ 3 / (δ 3 - δ 2) := ⟨_, rfl⟩
  have et : t = (s * δ 3) / (s * δ 3 - s * δ 2) := by rw [ht, ← mul_sub, mul_div_mul_left _ _ H.s0]
  have den : 0 < s * δ 3 - s * δ 2 := by linarith
  have t0 : 0 < t := by rw [et]; exact div_pos d3 den
  have t1 : t < 1 := by rw [et, div_lt_one den]; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = x 3 + t • (x 2 - x 3) := ⟨_, rfl⟩
  have Mδ : det3 p q (M - x 0) = 0 := by
    have e : det3 p q (M - x 0) = (1 - t) * δ 3 + t * δ 2 := by
      rw [hM, hδ]; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e, ht]; field_simp; ring
  have δ1 : δ 1 ≠ 0 := fun h => by rw [h, mul_zero] at d1; exact lt_irrefl _ d1
  obtain ⟨e, he⟩ : ∃ e, e = x 1 - x 0 := ⟨_, rfl⟩
  have D0 : det3 p q e ≠ 0 := by rw [he]; rw [hδ] at δ1; exact δ1
  obtain ⟨m, hm⟩ : ∃ m, m = M - x 0 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = det3 m q e / det3 p q e := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = det3 p m e / det3 p q e := ⟨_, rfl⟩
  have co : m = l • p + n • q := by
    have k : det3 p q e • m = det3 m q e • p + det3 p m e • q + det3 p q m • e := by
      ext i; fin_cases i <;> simp [det3] <;> ring
    rw [hm, Mδ, zero_smul, add_zero, ← hm] at k
    have := congrArg ((det3 p q e)⁻¹ • ·) k
    simpa only [inv_smul_smul₀ D0, smul_add, smul_smul, inv_mul_eq_div, ← hl, ← hn] using this
  have Me : M = x 0 + (l • p + n • q) := by rw [← co, hm]; abel
  have N0 : l + n - 1 ≠ 0 := by
    intro h
    have n1 : n = 1 - l := by linarith
    have u5 : ∀ N : ℝ³, ⟪N, x 5⟫ - ⟪N, M⟫ = (1 - l) * (⟪N, x 5⟫ - ⟪N, x 6⟫) + 0 * ⟪N, x 0⟫ := fun N => by
      rw [Me, n1, hp, hq]
      simp only [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
    have under : ∀ N : ℝ³, ⟪N, x 2⟫ < ⟪N, x 5⟫ → ⟪N, x 3⟫ < ⟪N, x 5⟫ → ⟪N, M⟫ < ⟪N, x 5⟫ := fun N h2 h3 => by
      have k := add_pos (mul_pos t0 (sub_pos.2 h2)) (mul_pos (sub_pos.2 t1) (sub_pos.2 h3))
      have : ⟪N, x 5⟫ - ⟪N, M⟫ = t * (⟪N, x 5⟫ - ⟪N, x 2⟫) + (1 - t) * (⟪N, x 5⟫ - ⟪N, x 3⟫) := by
        rw [hM, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
      linarith
    have l1 : l < 1 := by
      have k := under (U 0) (lt_of a0 2 5) (lt_of a0 3 5)
      have g : 0 < (1 - l) * (⟪U 0, x 5⟫ - ⟪U 0, x 6⟫) := by linarith [u5 (U 0)]
      have := pos_of_mul_pos_left g (sub_nonneg.2 (lt_of a0 6 5).le)
      linarith
    have h2 : ⟪U 2, M⟫ = ⟪U 2, x 5⟫ := by
      rw [hM, inner_add_right, real_inner_smul_right, inner_sub_right, eq_of a2 2 5, eq_of a2 3 5]; ring
    have := u5 (U 2)
    rw [h2] at this
    linarith [mul_pos (sub_pos.2 l1) (sub_pos.2 (lt_of a2 6 5))]
  obtain ⟨α, hα⟩ : ∃ α, α = l / (l + n - 1) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = n / (l + n - 1) := ⟨_, rfl⟩
  have E : x 0 - M = α • (x 5 - M) + β • (x 6 - M) := by
    have e5 : x 5 - M = p - (l • p + n • q) := by rw [Me, hp]; abel
    have e6 : x 6 - M = q - (l • p + n • q) := by rw [Me, hq]; abel
    have e0 : x 0 - M = -(l • p + n • q) := by rw [Me]; abel
    rw [e0, e5, e6, hα, hβ]
    match_scalars <;> field_simp <;> ring
  have W : Cross x U V t α β :=
    ⟨a0, a1, a2, a3, a4, b0, b1, b2, b3, b4, k0, l4, l0, k4, t0, t1, hM ▸ E⟩
  have F := W.values hM rfl rfl
  have βle : β ≤ 1 := le_of_not_gt fun h => c1 (center_of_beta W h)
  have αle : α ≤ 1 := le_of_not_gt fun h => by
    have c := center_of_beta W.mirror h
    have e : (fun i => x (σ i)) = fun i => (fun j => x (τ j)) (ρ i) := by
      have : ∀ i, σ i = τ (ρ i) := by decide
      funext i; rw [this]
    rw [e] at c
    exact c4 ((center_swap (x := x) 4).1 (by
      have := (center_swap (x := x) (-1)).1 ((center_mirror (x := fun i => x (τ i)) 1).1 c)
      exact (center_swap (x := x) 4).2 this))
  exact fun A => Cross.isLocallyRupert (W.map A) αle βle

theorem fiveTie_of_facts (H1 : ZeroGivesCenter) (H2 : SameSide) : TieWithFiveBalanced := by
  intro x U V F T
  refine Loc.of_comp (rot_inj 3) ?_
  have S : Sol (fun i => x (rot 3 i)) (fun i => U (3 + i)) (fun i => V (3 + i)) := Sol.rot ⟨F.hU, F.hV⟩ 3
  have b : Bal0 fun i => x (rot 3 i) := ⟨F.o1 3, F.o4 3⟩
  have c1 : ¬ Center (fun i => x (rot 3 i)) 1 := fun h => by
    have := (F.centers _).1 ((center_rot 3 1).1 h)
    revert this; decide
  have c4 : ¬ Center (fun i => x (rot 3 i)) 4 := fun h => by
    have := (F.centers _).1 ((center_rot 3 4).1 h)
    revert this; decide
  generalize (fun i => x (rot 3 i)) = y, (fun i => U (3 + i)) = U', (fun i => V (3 + i)) = V' at *
  by_cases two : TwoZeros y U' V'
  swap
  · exact ((H1 y U' V' S b T two).elim c1 c4).elim
  have same := H2 y U' V' S b T
  have nw := T.1
  simp only [Wrong0, not_or, not_lt] at nw
  obtain ⟨w1, w2, w3, w4⟩ := nw
  -- two zeros at the same apex are impossible
  have a0 : IsOuterNormal y {0, 1, 5} (U' 0) := S.hU 0
  have a2 : IsOuterNormal y {2, 3, 5} (U' 2) := S.hU 2
  have b0 : IsOuterNormal y {0, 1, 6} (V' 0) := S.hV 0
  have b2 : IsOuterNormal y {2, 3, 6} (V' 2) := S.hV 2
  have a4 : IsOuterNormal y {0, 4, 5} (U' 4) :=
    (show ({Fin.castAdd 2 4, Fin.castAdd 2 (4 + 1), 5} : Finset (Fin 7)) = {0, 4, 5} by decide) ▸ S.hU 4
  have b4 : IsOuterNormal y {0, 4, 6} (V' 4) :=
    (show ({Fin.castAdd 2 4, Fin.castAdd 2 (4 + 1), 6} : Finset (Fin 7)) = {0, 4, 6} by decide) ▸ S.hV 4
  obtain ⟨s, H⟩ : ∃ s, PlaneThroughTwoEdges.Bip y s 5 6 U' V' :=
    AnglesOfABipyramid.bip_of a0 (S.hU 1) a2 (S.hU 3) a4 b0 (S.hV 1) b2 (S.hV 3) b4
  have d0 : y 2 - y 3 ≠ 0 := sub_ne_zero.2 (H.hx.ne (by decide))
  have apex : ∀ n m k e f : ℝ³, n ≠ 0 → ⟪n, e⟫ = 0 → ⟪n, f⟫ = 0 → ⟪n, y 2 - y 3⟫ = 0 → ⟪m, e⟫ = 0 →
      ⟪m, y 2 - y 3⟫ = 0 → ⟪m, f⟫ ≠ 0 → ⟪k, y 2 - y 3⟫ = 0 → ⟪k, e⟫ ≠ 0 → False := by
    intro n m k e f n0 ne nf nd me md mf kd ke
    have e0 : e ≠ 0 := fun h => ke (by rw [h, inner_zero_right])
    obtain ⟨a, b, h⟩ := MinimalityExtra.SideParallelToTwoFaces.span_two (y := y 2 - y 3) (d := f) n0 ne nf nd
      (fun c h => mf (by rw [h, real_inner_smul_right, me, mul_zero])) e0
    have hb : b = 0 := by
      rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right, me, mul_zero, zero_add] at md
      exact (mul_eq_zero.1 md).resolve_right mf
    rw [hb, zero_smul, add_zero] at h
    rw [h, real_inner_smul_right] at kd
    rw [(mul_eq_zero.1 kd).resolve_right ke, zero_smul] at h
    exact d0 h
  have nz : ∀ {t : Finset (Fin 7)} {m : ℝ³} (i : Fin 7), IsOuterNormal y t m → i ∉ t → 0 ∈ t → m ≠ 0 := by
    intro t m i hm hi h0 h
    have := lt_of hm i 0 hi h0
    rw [h] at this; simp at this
  have p5 : ⟪U' 0, y 2 - y 3⟫ = 0 → ⟪U' 4, y 2 - y 3⟫ = 0 → False := fun h h' =>
    apex (U' 0) (U' 4) (U' 2) (y 5 - y 0) (y 1 - y 0) (nz 2 a0 (by decide) (by decide))
      (Minimality.TricappedViews.on a0 5 0) (Minimality.TricappedViews.on a0 1 0) h (Minimality.TricappedViews.on a4 5 0) h'
      (Minimality.TricappedViews.off a4 1 0).ne (Minimality.TricappedViews.on a2 2 3) (Minimality.TricappedViews.off' a2 5 0).ne'
  have p6 : ⟪V' 0, y 2 - y 3⟫ = 0 → ⟪V' 4, y 2 - y 3⟫ = 0 → False := fun h h' =>
    apex (V' 0) (V' 4) (V' 2) (y 6 - y 0) (y 1 - y 0) (nz 2 b0 (by decide) (by decide))
      (Minimality.TricappedViews.on b0 6 0) (Minimality.TricappedViews.on b0 1 0) h (Minimality.TricappedViews.on b4 6 0) h'
      (Minimality.TricappedViews.off b4 1 0).ne (Minimality.TricappedViews.on b2 2 3) (Minimality.TricappedViews.off' b2 6 0).ne'
  -- the two cross ties
  have one : ⟪U' 0, y 2 - y 3⟫ = 0 → ⟪V' 4, y 2 - y 3⟫ = 0 → Loc y := fun k0 l4 => by
    rcases w1.lt_or_eq with l0 | l0
    swap
    · exact same (.inl ⟨l0.symm, k0⟩)
    rcases w4.lt_or_eq with k4 | k4
    swap
    · exact same (.inr ⟨l4, k4⟩)
    exact cross S b k0 l4 l0 k4 c1 c4
  have two' : ⟪V' 0, y 2 - y 3⟫ = 0 → ⟪U' 4, y 2 - y 3⟫ = 0 → Loc y := fun k0 l4 => by
    rcases w2.lt_or_eq with l0 | l0
    swap
    · exact same (.inl ⟨k0, l0.symm⟩)
    rcases w3.lt_or_eq with k4 | k4
    swap
    · exact same (.inr ⟨k4, l4⟩)
    have z : Loc fun i => y (τ i) := by
      have e : (fun i => y (τ i)) 2 - (fun i => y (τ i)) 3 = y 2 - y 3 := rfl
      refine cross (U := V') (V := U') S.swap ?_ (e ▸ k0) (e ▸ l4) (e ▸ l0) (e ▸ k4)
        (fun h => c1 ((center_swap 1).1 h)) (fun h => c4 ((center_swap 4).1 h))
      have n : ∀ a b c d : ℝ³, MinimalityExtra.det3 a b c * MinimalityExtra.det3 a b d =
          MinimalityExtra.det3 b a c * MinimalityExtra.det3 b a d := fun a b c d => by
        simp only [MinimalityExtra.det3]; ring
      exact ⟨by change 0 < MinimalityExtra.det3 (y 6 - y 0) (y 5 - y 0) (y 1 - y 0) * MinimalityExtra.det3 (y 6 - y 0) (y 5 - y 0) (y 2 - y 0)
                rw [← n]; exact b.1,
        by change 0 < MinimalityExtra.det3 (y 6 - y 0) (y 5 - y 0) (y 4 - y 0) * MinimalityExtra.det3 (y 6 - y 0) (y 5 - y 0) (y 3 - y 0)
           rw [← n]; exact b.2⟩
    exact Loc.of_comp (by decide) z
  rcases two with ⟨h, h' | h' | h'⟩ | ⟨h, h' | h'⟩ | ⟨h, h'⟩
  · exact same (.inl ⟨h, h'⟩)
  · exact (p6 h h').elim
  · exact two' h h'
  · exact one h h'
  · exact (p5 h h').elim
  · exact same (.inr ⟨h, h'⟩)

end FiveTies

namespace FiveTies

open Minimality.TricappedViews (on off off')

/-- One tie, at the face `015`: the vertex `1` or the vertex `4` is a center. -/
theorem one015 {x : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} (S : Sol x U V) (b : Bal0 x) (k0 : ⟪U 0, x 2 - x 3⟫ = 0)
    (l0 : 0 < ⟪V 0, x 2 - x 3⟫) (k4 : ⟪U 4, x 2 - x 3⟫ < 0) (l4 : ⟪V 4, x 2 - x 3⟫ < 0) : Center x 1 ∨ Center x 4 := by
  have W := S.bal b
  obtain ⟨t, α, β, t0, t1, e⟩ := Ties.tie_numbers W
  have B : TiedSides.Base x U V t α β := ⟨W.a0, W.a1, W.a2, W.a3, W.a4, W.b0, W.b1, W.b2, W.b3, W.b4, t0.le, t1.le, e⟩
  have Q := B.signs
  obtain ⟨p, hp⟩ : ∃ p, p = x 5 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 6 - (x 3 + t • (x 2 - x 3)) := ⟨_, rfl⟩
  rw [← hp, ← hq] at Q
  have E : ∀ (N : ℝ³) (a c : ℝ), ⟪N, a • p + c • q⟫ = a * ⟪N, p⟫ + c * ⟪N, q⟫ := fun N a c => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rcases le_or_gt 0 ⟪U 0, q⟫ with h | h
  · left
    obtain ⟨s, H⟩ := B.bip
    have Qd : ∀ᶠ ε : ℝ in 𝓝[>] 0, EdgeViewOfABipyramid.Quad U V ((x 2 - x 3) + ε • ((1 : ℝ) • p + (1 : ℝ) • q)) := by
      refine TiedSides.near_quad (.inr ⟨k0, ?_⟩) (.inl (off' W.a1 2 3)) (.inr ⟨on W.a2 2 3, ?_⟩) (.inl k4) (.inl l0)
        (.inl (off' W.b1 2 3)) (.inr ⟨on W.b2 2 3, ?_⟩) (.inl l4)
      · rw [E]; linarith [Q.u0p]
      · rw [E, Q.u2p]; linarith [Q.u2q]
      · rw [E, Q.v2q]; linarith [Q.v2p]
    obtain ⟨ε, G⟩ := Qd.exists
    exact ⟨_, turned (EdgeViewOfABipyramid.Quad.outline H G)⟩
  · right
    obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 < K ∧ 0 < -⟪U 0, p⟫ - K * ⟪U 0, q⟫ := by
      have n : 0 < -⟪U 0, q⟫ := neg_pos.2 h
      refine ⟨(|⟪U 0, p⟫| + 1) / -⟪U 0, q⟫, div_pos (by positivity) n, ?_⟩
      have : (|⟪U 0, p⟫| + 1) / -⟪U 0, q⟫ * ⟪U 0, q⟫ = -(|⟪U 0, p⟫| + 1) := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ h.ne]
      rw [this]; linarith [le_abs_self ⟪U 0, p⟫]
    have d3 : ⟪U 3, x 2 - x 3⟫ < 0 := off W.a3 2 3
    have e3 : ⟪V 3, x 2 - x 3⟫ < 0 := off W.b3 2 3
    have m : ∀ {n : ℝ³}, ⟪n, x 2 - x 3⟫ < 0 → ∀ y : ℝ³, ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪n, (x 2 - x 3) + ε • y⟫ < 0 := fun {n} h y => by
      refine (TiedSides.near_neg (B := ⟪n, y⟫) (.inl h)).mono fun ε he => ?_
      rwa [inner_add_right, real_inner_smul_right]
    have pl : ∀ {n : ℝ³}, 0 < ⟪n, x 2 - x 3⟫ ∨ ⟪n, x 2 - x 3⟫ = 0 ∧ 0 < ⟪n, (-1 : ℝ) • p + (-K) • q⟫ →
        ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ⟪n, (x 2 - x 3) + ε • ((-1 : ℝ) • p + (-K) • q)⟫ := fun {n} h => by
      refine (TiedSides.near_pos (B := ⟪n, (-1 : ℝ) • p + (-K) • q⟫) h).mono fun ε he => ?_
      rwa [inner_add_right, real_inner_smul_right]
    have u2 : 0 < ⟪U 2, (-1 : ℝ) • p + (-K) • q⟫ := by
      rw [E, Q.u2p]; linarith [mul_pos hK0 (neg_pos.2 Q.u2q)]
    have v2 : 0 < ⟪V 2, (-1 : ℝ) • p + (-K) • q⟫ := by
      rw [E, Q.v2q]; linarith [Q.v2p]
    have u0 : 0 < ⟪U 0, (-1 : ℝ) • p + (-K) • q⟫ := by rw [E]; linarith
    obtain ⟨ε, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ((m d3 ((-1 : ℝ) • p + (-K) • q)).and ((m e3 ((-1 : ℝ) • p + (-K) • q)).and
      ((m k4 ((-1 : ℝ) • p + (-K) • q)).and ((m l4 ((-1 : ℝ) • p + (-K) • q)).and
      ((pl (.inr ⟨on W.a2 2 3, u2⟩)).and ((pl (.inr ⟨on W.b2 2 3, v2⟩)).and ((pl (.inr ⟨k0, u0⟩)).and (pl (.inl l0))))))))).exists
    refine (center_iff 4).2 ?_
    obtain ⟨u, hu⟩ : ∃ u, u = (x 2 - x 3) + ε • ((-1 : ℝ) • p + (-K) • q) := ⟨_, rfl⟩
    rw [← hu] at a1 a2 a3 a4 a5 a6 a7 a8
    have h := FiveWrongOrders.outline_4 W (u := u) ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    exact ⟨u, CentersOfABipyramid.cen_of h⟩

theorem zeroGivesCenter : ZeroGivesCenter := by
  intro x U V S b ⟨nw, z⟩ one
  obtain ⟨l0, k0, l4, k4⟩ := Ties.signs_of nw
  simp only [TwoZeros, not_or, not_and] at one
  obtain ⟨n1, n2, n3⟩ := one
  rcases z with z | z | z | z
  · obtain ⟨a, c, d⟩ := n1 z
    exact (one015 S.swap b.swap z (k0.lt_of_ne' a) (l4.lt_of_ne c) (k4.lt_of_ne d)).imp (center_swap 1).1 (center_swap 4).1
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).1 z
    obtain ⟨c, d⟩ := n2 z
    exact one015 S b z (l0.lt_of_ne' a) (k4.lt_of_ne d) (l4.lt_of_ne c)
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).2.1 z
    have c : ⟪U 0, x 2 - x 3⟫ ≠ 0 := fun h => (n2 h).1 z
    have := one015 S.swap.mirror b.swap.mirror (by change ⟪V 4, x 3 - x 2⟫ = 0; rw [Ties.neg_d, z, neg_zero])
      (by change 0 < ⟪U 4, x 3 - x 2⟫; rw [Ties.neg_d]; linarith [k4.lt_of_ne (n3 z)])
      (by change ⟪V 0, x 3 - x 2⟫ < 0; rw [Ties.neg_d]; linarith [l0.lt_of_ne' a])
      (by change ⟪U 0, x 3 - x 2⟫ < 0; rw [Ties.neg_d]; linarith [k0.lt_of_ne' c])
    exact this.symm.imp (fun h => (center_swap (x := x) 1).1 ((center_mirror (x := fun i => x (τ i)) 4).1 h))
      (fun h => (center_swap (x := x) 4).1 ((center_mirror (x := fun i => x (τ i)) 1).1 h))
  · have a : ⟪V 0, x 2 - x 3⟫ ≠ 0 := fun h => (n1 h).2.2 z
    have c : ⟪U 0, x 2 - x 3⟫ ≠ 0 := fun h => (n2 h).2 z
    have d : ⟪V 4, x 2 - x 3⟫ ≠ 0 := fun h => n3 h z
    have := one015 S.mirror b.mirror (by change ⟪U 4, x 3 - x 2⟫ = 0; rw [Ties.neg_d, z, neg_zero])
      (by change 0 < ⟪V 4, x 3 - x 2⟫; rw [Ties.neg_d]; linarith [l4.lt_of_ne d])
      (by change ⟪U 0, x 3 - x 2⟫ < 0; rw [Ties.neg_d]; linarith [k0.lt_of_ne' c])
      (by change ⟪V 0, x 3 - x 2⟫ < 0; rw [Ties.neg_d]; linarith [l0.lt_of_ne' a])
    exact this.symm.imp (center_mirror 4).1 (center_mirror 1).1

theorem sameSide : SameSide := by
  intro x U V S b ⟨nw, _⟩ h
  obtain ⟨l0, k0, l4, k4⟩ := Ties.signs_of nw
  rcases h with ⟨z, z'⟩ | ⟨z, z'⟩
  · exact Ties.two01 S b z' z k4 l4
  · refine (Ties.two01 S.mirror b.mirror ?_ ?_ ?_ ?_).of_comp ρ_inj
    · change ⟪U 4, x 3 - x 2⟫ = 0; rw [Ties.neg_d, z', neg_zero]
    · change ⟪V 4, x 3 - x 2⟫ = 0; rw [Ties.neg_d, z, neg_zero]
    · change ⟪U 0, x 3 - x 2⟫ ≤ 0; rw [Ties.neg_d]; linarith
    · change ⟪V 0, x 3 - x 2⟫ ≤ 0; rw [Ties.neg_d]; linarith

theorem tieWithFiveBalanced : TieWithFiveBalanced := fiveTie_of_facts zeroGivesCenter sameSide

end FiveTies

/-! ## Not all five balanced -/

theorem weak_of0 (h : Wrong0 x U V ∨ Tie0 x U V) : ThreeBalancedVertices.Weak x U V 0 := by
  rcases h with h | ⟨-, h⟩
  · unfold Wrong0 at h
    rcases h with h | h | h | h
    exacts [.inl h.le, .inr (.inl h.le), .inr (.inr (.inl h.le)), .inr (.inr (.inr h.le))]
  · rcases h with h | h | h | h
    exacts [.inl h.le, .inr (.inl h.le), .inr (.inr (.inl h.ge)), .inr (.inr (.inr h.ge))]

theorem weakBalanced_iff (k : Fin 5) : ThreeBalancedVertices.Balanced x k ↔ Balanced x k := by
  fin_cases k <;> exact Iff.rfl

theorem three (S : Sol x U V) (h : ∃ k, ¬ Balanced x k) (N : NN x) : Loc x := by
  by_contra hN
  have R : ThreeBalancedVertices.Rest := fun y U' V' H n P s => by
    rcases s with s | s
    · exact n (ThreeBalancedVertices.loc_of_par y U' V' H P s)
    · rcases SelectedLabel.numbers H P s with l | ⟨a, b, m, i, d, f, J, c, k, H', s0, s1, G⟩
      · exact n l
      have σi : Function.Injective SelectedLabel.σ := by decide
      have Δ : b * (J + k - 1) + c * (m - a + 1) ≤ 0 :=
        label_delta (y := fun j => y (SelectedLabel.σ j)) (one_pos.trans G.label.a1) G.ring.d0 G.ring.hm G.ring.hA G.ring.hB H.t H.q
      exact n (Loc.of_comp σi (threeLabel _ _ _ ⟨a, b, m, i, d, f, J, c, k, H', s0, s1⟩ G.ring G.label G.at4 Δ))
  have W : ∀ k, ThreeBalancedVertices.Balanced x k → ThreeBalancedVertices.Weak x U V k := fun k b => by
    have b' : Bal0 fun i => x (rot k i) := (weakBalanced_iff k).1 b
    have w : ThreeBalancedVertices.Weak (fun i => x (rot k i)) (fun i => U (k + i)) (fun i => V (k + i)) 0 := by
      rcases trichotomy (S.rot k) b' with w | t | l
      · exact weak_of0 (.inl w)
      · exact weak_of0 (.inr t)
      · exact absurd l (not_loc (rot_inj k) hN)
    fin_cases k <;> exact w
  have B : ThreeBalancedVertices.Between x := fun k b ⟨⟨u, c1⟩, ⟨v, c2⟩⟩ => by
    refine N k ((weakBalanced_iff k).1 b) ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩
    · have := MinimalityExtra.OneBalancedVertex.outline_of c1
      fin_cases k <;> exact this
    · have := MinimalityExtra.OneBalancedVertex.outline_of c2
      fin_cases k <;> exact this
  obtain ⟨k, hk⟩ := h
  exact hN (ThreeBalancedVertices.three_reduce R (MinimalityExtra.ThreeBalancedVertices.faces_of S.hU S.hV) (fun b => hk ((weakBalanced_iff k).1 b)) W B)

open Minimality.TricappedViews (on off off')

/-- The algebra of the label: `v`, `u` are the values of the normal of `015` at `p`, `g`, and `h`, `q`, `ε` those of `016` at `p`, `g`, `e`. -/
theorem label_algebra {J c k i d f r v u h q ε : ℝ} (c0 : 0 < c) (k0 : 0 < k) (d0 : 0 < d) (f0 : 0 < f) (iJ : i < J) (r0 : 0 < r) (v0 : 0 < v) (uv : u < v)
    (hq : h < q) (hε : r * q < ε) (hA : J * v + c * (r * u) + k * u = v) (hB : i * v - d * (r * u) + f * u = v) (gA : J * h + c * ε + k * q = q) (gB : i * h - d * ε + f * q = q) :
    0 < u ∧ J < 1 ∧ r * (c * (1 - i) + d * (1 - J)) = (1 - J) * f - (1 - i) * k ∧ 1 - J < c * r + k ∧ (1 - J) * v = (c * r + k) * u := by
  have h1 : (J - i) * (v * q - u * h) = u * ((c + d) * (ε - r * q)) := by linear_combination q * hA - q * hB - u * gA + u * gB
  have h2 : (d * k + c * f) * (v * q - u * h) = (c + d) * v * (q - h) := by linear_combination v * d * gA + v * c * gB - h * d * hA - h * c * hB
  have p2 : 0 < v * q - u * h := pos_of_mul_pos_right (h2 ▸ mul_pos (mul_pos (add_pos c0 d0) v0) (sub_pos.2 hq)) (add_pos (mul_pos d0 k0) (mul_pos c0 f0)).le
  have u0 : 0 < u := pos_of_mul_pos_left (h1 ▸ mul_pos (sub_pos.2 iJ) p2) (mul_pos (add_pos c0 d0) (sub_pos.2 hε)).le
  have e1 : (1 - J) * v = (c * r + k) * u := by linear_combination -hA
  have e2 : (1 - i) * v = (f - d * r) * u := by linear_combination -hB
  have R0 : 0 < c * r + k := add_pos (mul_pos c0 r0) k0
  have J1 : 0 < 1 - J := pos_of_mul_pos_left (e1 ▸ mul_pos R0 u0) v0.le
  refine ⟨u0, sub_pos.1 J1, ?_, ?_, e1⟩
  · refine mul_right_cancel₀ v0.ne' ?_
    linear_combination (r * c + k) * e2 + (r * d - f) * e1
  · refine lt_of_mul_lt_mul_right ?_ v0.le
    rw [e1]; exact mul_lt_mul_of_pos_left uv R0

/-- The values of the normal of `015` in the numbering with the label at `3`. -/
structure Face015 (N : Nums) (y : Fin 7 → ℝ³) (U : Fin 5 → ℝ³) : Prop where
  g : 0 < ⟪U 0, y 6 - y 3⟫
  e : ⟪U 0, y 4 - y 3⟫ = N.s1 * ⟪U 0, y 6 - y 3⟫
  p : (1 - N.J) * ⟪U 0, y 5 - y 3⟫ = (N.c * N.s1 + N.k) * ⟪U 0, y 6 - y 3⟫

/-- **The bridge**: from the faces, the balance and the label to the numbers. -/
theorem numbers (S : Sol x U V) (b : Bal0 x) (l : Label0 x U V) :
    ∃ N : Nums, N.Ring (fun i => x (rot 2 i)) (fun i => U (2 + i)) (fun i => V (2 + i)) ∧ N.Label ∧ Face015 N (fun i => x (rot 2 i)) (fun i => U (2 + i)) := by
  have W := S.bal b
  obtain ⟨J, c, k, i, d, f, a, b, m, hN⟩ := W.num
  obtain ⟨w, r, r0, l1, l2, l3, l4⟩ := l
  have E := fun n => And.intro (CentersOfABipyramid.ev (n := n) hN.hA) (And.intro (CentersOfABipyramid.ev (n := n) hN.hB) (CentersOfABipyramid.ev (n := n) hN.hC))
  simp only [CentersOfABipyramid.view_inner] at l1 l2 l3 l4
  have iJ : i < J := by
    have e := E (V 0)
    rw [on W.b0 1 0, on W.b0 6 0] at e
    rw [← sub_sub_sub_cancel_right (x 2) (x 3) (x 0), inner_sub_right, e.1, e.2.1] at w
    have := off W.b0 5 0
    by_contra! h'
    linarith [mul_nonneg (sub_nonneg.2 h') (neg_pos.2 this).le]
  have a0 : 0 < a := by
    have e := (E (V 0)).2.2
    rw [on W.b0 1 0, on W.b0 6 0, mul_zero, mul_zero, add_zero, add_zero] at e
    exact CentersOfABipyramid.pos_of e (off W.b0 4 0) (off W.b0 5 0)
  -- the face `235`
  have v0 : 0 < ⟪U 2, x 5 - x 0⟫ := off' W.a2 5 0
  have uv : ⟪U 2, x 6 - x 0⟫ < ⟪U 2, x 5 - x 0⟫ := CentersOfABipyramid.ltv W.a2 6 5
  have q0 : 0 < ⟪V 2, x 6 - x 0⟫ := off' W.b2 6 0
  have hq : ⟪V 2, x 5 - x 0⟫ < ⟪V 2, x 6 - x 0⟫ := CentersOfABipyramid.ltv W.b2 5 6
  have ue : ⟪U 2, x 1 - x 0⟫ = r * ⟪U 2, x 6 - x 0⟫ := by linarith
  have A := label_algebra (h := ⟪V 2, x 5 - x 0⟫) (ε := ⟪V 2, x 1 - x 0⟫) hN.c0 hN.k0 hN.d0 hN.f0 iJ r0 v0 uv hq (by linarith)
    (by have := (E (U 2)).1; rw [CentersOfABipyramid.eqv W.a2 2 5, ue] at this; linarith)
    (by have := (E (U 2)).2.1; rw [CentersOfABipyramid.eqv W.a2 3 5, ue] at this; linarith)
    (by have := (E (V 2)).1; rw [CentersOfABipyramid.eqv W.b2 2 6] at this; linarith)
    (by have := (E (V 2)).2.1; rw [CentersOfABipyramid.eqv W.b2 3 6] at this; linarith)
  obtain ⟨u0, J1, es, R1, e1⟩ := A
  let N : Nums := ⟨1 / a, b / a, m / a, i, d, f, J, c, k, ⟪V 2, x 5 - x 0⟫ / ⟪V 2, x 6 - x 0⟫, ⟪V 2, x 1 - x 0⟫ / ⟪V 2, x 6 - x 0⟫, r⟩
  have S' := S.rot 2
  have R : N.Ring (fun i => x (rot 2 i)) (fun i => U (2 + i)) (fun i => V (2 + i)) :=
    { a0 := rename (S'.hU 0) id (by decide), a1 := rename (S'.hU 1) id (by decide), a2 := rename (S'.hU 2) id (by decide), a3 := rename (S'.hU 3) id (by decide), a4 := rename (S'.hU 4) id (by decide)
      b0 := rename (S'.hV 0) id (by decide), b1 := rename (S'.hV 1) id (by decide), b2 := rename (S'.hV 2) id (by decide), b3 := rename (S'.hV 3) id (by decide), b4 := rename (S'.hV 4) id (by decide)
      hm := by
        change x 5 - x 0 = (1 / a) • (x 4 - x 0) + (b / a) • (x 1 - x 0) - (m / a) • (x 6 - x 0)
        rw [hN.hC, smul_add, smul_add, smul_smul, smul_smul, smul_smul, one_div, inv_mul_cancel₀ a0.ne', div_eq_inv_mul, div_eq_inv_mul]; module
      hA := hN.hA
      hB := by
        change x 3 - x 0 = i • (x 5 - x 0) - d • (x 1 - x 0) + f • (x 6 - x 0)
        rw [hN.hB]; module
      c0 := hN.c0, d0 := hN.d0, iJ := iJ, J1 := J1 }
  obtain ⟨a0', b0', m0', k0, i0, di, L0, -⟩ := R.pos
  refine ⟨N, R, ?_, u0, ue, e1⟩
  refine ⟨a0', b0', m0', i0, hN.d0, hN.f0, hN.c0, k0, iJ, J1, ?_, ?_, es, r0, (lt_div_iff₀ q0).2 (by linarith), ?_, R1, ?_, ?_, di, sub_pos.1 L0⟩
  · have := (E (V 2)).1; rw [CentersOfABipyramid.eqv W.b2 2 6] at this
    change J * (_ / _) + c * (_ / _) + k = 1
    field_simp; linarith
  · have := (E (V 2)).2.1; rw [CentersOfABipyramid.eqv W.b2 3 6] at this
    change i * (_ / _) - d * (_ / _) + f = 1
    field_simp; linarith
  · change r < 1
    have := CentersOfABipyramid.ltv W.b2 1 6
    refine lt_of_mul_lt_mul_right (a := ⟪V 2, x 6 - x 0⟫) ?_ q0.le
    linarith
  · -- `U 4` is the face `045`
    have e := (E (U 4)).2.2
    rw [CentersOfABipyramid.eqv W.a4 4 0, sub_self, inner_zero_right, CentersOfABipyramid.eqv W.a4 5 0, sub_self, inner_zero_right] at e
    have g := off W.a4 6 0
    change b / a * r < m / a
    rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right a0]
    by_contra! h'
    have h3 := mul_nonneg (sub_nonneg.2 h') (neg_pos.2 g).le
    have h4 := mul_pos hN.b0 l4
    linarith
  · -- `V 3` is the face `346`
    have q1 : 0 < ⟪V 3, x 6 - x 0⟫ := off' W.b3 6 0
    have eB := (E (V 3)).2.1
    have eC := (E (V 3)).2.2
    rw [CentersOfABipyramid.eqv W.b3 3 6] at eB
    rw [CentersOfABipyramid.eqv W.b3 4 6] at eC
    change 1 - f - i * (1 / a - m / a) < (i * (b / a) - d) * r
    change d < i * (b / a) at di
    have t := mul_pos (sub_pos.2 di) l3
    refine lt_of_mul_lt_mul_right ?_ q1.le
    have e5 : (1 - f - i * (1 / a - m / a)) * ⟪V 3, x 6 - x 0⟫ = (i * (b / a) - d) * ⟪V 3, x 1 - x 0⟫ := by
      field_simp
      linear_combination a * eB - i * eC
    rw [e5]; linarith

/-- The signs of the determinants of the ten faces. -/
theorem bipyramidFaces_of (S : Sol x U V) : ∃ σ, HasBipyramidFaces x σ := by
  obtain ⟨s, H⟩ := AnglesOfABipyramid.bip_of (x := x) (U := U) (V := V) (rename (S.hU 0) id (by decide)) (rename (S.hU 1) id (by decide)) (rename (S.hU 2) id (by decide)) (rename (S.hU 3) id (by decide)) (rename (S.hU 4) id (by decide))
    (rename (S.hV 0) id (by decide)) (rename (S.hV 1) id (by decide)) (rename (S.hV 2) id (by decide)) (rename (S.hV 3) id (by decide)) (rename (S.hV 4) id (by decide))
  have p : ∀ {a b c j : Fin 7}, Minimality.SideWall.Turn x s a b c → j ≠ a → j ≠ b → j ≠ c → 0 < -s * det3 (x b - x a) (x c - x a) (x j - x a) := fun h h1 h2 h3 => by
    have := h _ (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h1, h2, h3⟩)
    refine lt_of_lt_of_eq this ?_
    simp only [Minimality.det3_expand, det3, PiLp.sub_apply]; ring
  have n : ∀ {a b c j : Fin 7}, Minimality.SideWall.Turn x s b a c → j ≠ a → j ≠ b → j ≠ c → -s * det3 (x b - x a) (x c - x a) (x j - x a) < 0 := fun h h1 h2 h3 => by
    have := h _ (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h2, h1, h3⟩)
    refine neg_pos.1 (lt_of_lt_of_eq this ?_)
    simp only [Minimality.det3_expand, det3, PiLp.sub_apply]; ring
  refine ⟨-s, fun i j h1 h2 => ?_⟩
  fin_cases i
  exacts [⟨p H.s0p h1 h2, n H.s0q h1 h2⟩, ⟨p H.s1p h1 h2, n H.s1q h1 h2⟩, ⟨p H.s2p h1 h2, n H.s2q h1 h2⟩, ⟨p H.s3p h1 h2, n H.s3q h1 h2⟩, ⟨p H.s4p h1 h2, n H.s4q h1 h2⟩]

variable {N : Nums}

theorem Label.den (L : N.Label) : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) :=
  add_pos (mul_pos L.c0 (by linarith [L.iJ, L.J1])) (mul_pos L.d0 (by linarith [L.J1]))

/-! ## Labels at both outer neighbors: the three signs of the mirror label theorem -/

/-- The numbers of the label at the vertex `2` of a solid with five balanced vertices. -/
theorem mframe (F : FiveTwo x U V) (o : Out x U V) : ∃ N : Nums, N.Ring (fun i => x (rot 4 i)) (fun i => U (4 + i)) (fun i => V (4 + i)) ∧ N.Label ∧
    Face015 N (fun i => x (rot 4 i)) (fun i => U (4 + i)) := by
  have S : Sol x U V := ⟨F.hU, F.hV⟩
  have b : Bal0 (fun i => x (rot 2 i)) := ⟨F.o1 2, F.o4 2⟩
  have l : Label0 (fun i => x (rot 2 i)) (fun i => U (2 + i)) (fun i => V (2 + i)) := o
  obtain ⟨N, R, L, G⟩ := numbers (S.rot 2) b l
  have e : ∀ i, rot 2 (rot 2 i) = rot 4 i := by decide +kernel
  have e' : ∀ i : Fin 5, 2 + (2 + i) = 4 + i := by decide
  simp only [e, e'] at R G
  exact ⟨N, R, L, G⟩

/-- Two mirror frames: `J m < k`. -/
theorem frame {y : Fin 7 → ℝ³} {U' V' : Fin 5 → ℝ³} {N N' : Nums} (R : N.Ring x U V) (L : N.Label) (R' : N'.Ring y U' V') (L' : N'.Label)
    (hy : ∀ i, y i = x (mir i)) : N.J * N.m < N.k := by
  obtain ⟨p, hp⟩ : ∃ z, z = x 5 - x 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = x 4 - x 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = x 6 - x 3 := ⟨_, rfl⟩
  have Δ : det3 p e g ≠ 0 := by rw [hp, he, hg]; exact R.pos.2.2.2.2.2.2.2
  have eA : x 0 - x 3 = N.J • p + N.c • e + N.k • g := by rw [hp, he, hg]; exact R.hA
  have eC : N.a • (x 2 - x 3) = p - N.b • e + N.m • g := by
    rw [hp, he, hg]; conv_rhs => rw [R.hm]
    module
  have y0 : y 0 = x 3 := by rw [hy]; rfl
  have y1 : y 1 = x 2 := by rw [hy]; rfl
  have y3 : y 3 = x 0 := by rw [hy]; rfl
  have y4 : y 4 = x 4 := by rw [hy]; rfl
  have y5 : y 5 = x 6 := by rw [hy]; rfl
  have y6 : y 6 = x 5 := by rw [hy]; rfl
  have p' : y 5 - y 3 = g - (x 0 - x 3) := by rw [y5, y3, hg]; abel
  have e' : y 4 - y 3 = e - (x 0 - x 3) := by rw [y4, y3, he]; abel
  have g' : y 6 - y 3 = p - (x 0 - x 3) := by rw [y6, y3, hp]; abel
  have A' : y 0 - y 3 = -(x 0 - x 3) := by rw [y0, y3]; abel
  have B' : y 1 - y 3 = (x 2 - x 3) - (x 0 - x 3) := by rw [y1, y3]; abel
  have E1 := R'.hA
  rw [A', p', e', g', eA] at E1
  have E2 := R'.hB
  rw [B', p', e', g', eA] at E2
  obtain ⟨s, hs⟩ : ∃ z, z = N'.J + N'.c + N'.k - 1 := ⟨_, rfl⟩
  have F1 : (s * N.J - N'.k) • p + (s * N.c - N'.c) • e + (s * N.k - N'.J) • g = 0 := by
    rw [← sub_eq_zero] at E1
    rw [hs, ← E1]; module
  obtain ⟨c1, c2, c3⟩ := TwoMirrorLabels.coeff Δ F1
  obtain ⟨t, ht⟩ : ∃ z, z = N'.i + N'.f - N'.d - 1 := ⟨_, rfl⟩
  have E3 : x 2 - x 3 = N'.f • p - N'.d • e + N'.i • g - t • (N.J • p + N.c • e + N.k • g) := by
    rw [ht, ← sub_eq_zero]
    rw [← sub_eq_zero] at E2
    rw [← E2]; module
  have F2 : (N.a * (N'.f - t * N.J) - 1) • p + (N.b - N.a * (N'.d + t * N.c)) • e + (N.a * (N'.i - t * N.k) - N.m) • g = 0 := by
    rw [E3, ← sub_eq_zero] at eC
    rw [← eC]; module
  obtain ⟨d1, -, d3⟩ := TwoMirrorLabels.coeff Δ F2
  have h0 : 0 < N.J + N.c + N.k - 1 := by linarith [L.R1, mul_pos L.c0 (sub_pos.2 L.s11)]
  have sh : s * (N.J + N.c + N.k - 1) = 1 := by linear_combination c1 + c2 + c3 - hs
  have eJ : N.J = N'.k * (N.J + N.c + N.k - 1) := by linear_combination (N.J + N.c + N.k - 1) * c1 - N.J * sh
  have ek : N.k = N'.J * (N.J + N.c + N.k - 1) := by linear_combination (N.J + N.c + N.k - 1) * c3 - N.k * sh
  have fk : N'.k < N'.f := by
    have h1 : 0 < (1 - N'.J) * N'.f - (1 - N'.i) * N'.k := L'.es ▸ mul_pos L'.s10 (Label.den L')
    have h2 := mul_le_mul_of_nonneg_right (by linarith [L'.iJ] : 1 - N'.J ≤ 1 - N'.i) L'.k0.le
    exact lt_of_mul_lt_mul_left (by linarith : (1 - N'.J) * N'.k < (1 - N'.J) * N'.f) (sub_pos.2 L'.J1).le
  have key : 0 < N'.J * N'.f - N'.k * N'.i := by
    have h1 := mul_lt_mul_of_pos_left fk (L'.i0.trans L'.iJ)
    have h2 := mul_lt_mul_of_pos_right L'.iJ L'.k0
    linarith
  have fin : N.k - N.J * N.m = N.a * (N.J + N.c + N.k - 1) * (N'.J * N'.f - N'.k * N'.i) := by
    linear_combination -N.k * d1 + N.J * d3 + N.a * N'.f * ek - N.a * N'.i * eJ
  exact sub_pos.1 (fin ▸ mul_pos (mul_pos L.a0 h0) key)

theorem pos_near_line {α : ℝ} (h : 0 < α) (β : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < α + t * β := by
  have c : Continuous fun t : ℝ => α + t * β := by fun_prop
  exact ((c.tendsto 0).eventually_const_lt (by simpa using h)).filter_mono nhdsWithin_le_nhds

theorem signs (F : FiveTwo x U V) {N : Nums} (R : N.Ring (fun i => x (rot 4 i)) (fun i => U (4 + i)) (fun i => V (4 + i))) (L : N.Label)
    (G : Face015 N (fun i => x (rot 4 i)) (fun i => U (4 + i))) (km : N.J * N.m < N.k) :
    (N.a - 1) * N.f ≤ (1 - N.i) * N.m ∧ N.i * (N.m - N.a + 1) ≤ N.f - 1 + N.i ∧ N.d + 1 < N.i + N.f := by
  have n2 : ¬ Center x 2 := fun h => by have := (F.centers 2).1 h; revert this; decide
  have n4 : ¬ Center x 4 := fun h => by have := (F.centers 4).1 h; revert this; decide
  have nC := FiveWrongOrders.no_2 F.toFive.bal n2
  have nE := FiveWrongOrders.no_4 F.toFive.bal n4
  have h0 : 0 < N.J + N.c + N.k - 1 := by linarith [L.R1, mul_pos L.c0 (sub_pos.2 L.s11)]
  obtain ⟨y, hy⟩ : ∃ y : Fin 7 → ℝ³, y = fun i => x (rot 4 i) := ⟨_, rfl⟩
  have o : 0 < det3 (y 5 - y 4) (y 6 - y 4) (y 0 - y 4) * det3 (y 5 - y 4) (y 6 - y 4) (y 1 - y 4) := by rw [hy]; exact F.o1 3
  rw [← hy] at R G
  have δ0 : N.d + 1 < N.i + N.f := by
    have key : ∀ (y3 y4 y5 y6 z : ℝ³) (α β γ : ℝ), z - y3 = α • (y5 - y3) + β • (y4 - y3) + γ • (y6 - y3) →
        det3 (y5 - y4) (y6 - y4) (z - y4) = (α + β + γ - 1) * det3 (y5 - y3) (y6 - y3) (y4 - y3) := fun y3 y4 y5 y6 z α β γ h => by
      have : z = y3 + (α • (y5 - y3) + β • (y4 - y3) + γ • (y6 - y3)) := by rw [← h]; abel
      subst this
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 := key (y 3) (y 4) (y 5) (y 6) (y 0) N.J N.c N.k R.hA
    have h2 := key (y 3) (y 4) (y 5) (y 6) (y 1) N.i (-N.d) N.f (by rw [R.hB]; module)
    rw [h1, h2] at o
    have : 0 < (N.J + N.c + N.k - 1) * (N.i + -N.d + N.f - 1) := by
      refine pos_of_mul_pos_left (b := det3 (y 5 - y 3) (y 6 - y 3) (y 4 - y 3) ^ 2) (by linear_combination o) (sq_nonneg _)
    linarith [pos_of_mul_pos_right this h0.le]
  obtain ⟨p, hp⟩ : ∃ z, z = y 5 - y 3 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ z, z = y 4 - y 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ z, z = y 6 - y 3 := ⟨_, rfl⟩
  have ev : ∀ n : ℝ³, ⟪n, p⟫ = N.a * ⟪n, y 2 - y 3⟫ + N.b * ⟪n, e⟫ - N.m * ⟪n, g⟫ ∧
      ⟪n, y 0 - y 3⟫ = N.J * ⟪n, p⟫ + N.c * ⟪n, e⟫ + N.k * ⟪n, g⟫ ∧ ⟪n, y 1 - y 3⟫ = N.i * ⟪n, p⟫ - N.d * ⟪n, e⟫ + N.f * ⟪n, g⟫ :=
    fun n => by rw [hp, he, hg]; exact R.ev n
  have sh : ∀ (n : ℝ³) (i j : Fin 7), ⟪n, y i - y 3⟫ - ⟪n, y j - y 3⟫ = ⟪n, y i - y j⟫ := fun n i j => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have lv : ∀ {t : Finset (Fin 7)} {n : ℝ³}, IsOuterNormal y t n → ∀ i j : Fin 7, i ∈ t → j ∈ t → ⟪n, y i - y 3⟫ = ⟪n, y j - y 3⟫ :=
    fun h i j hi hj => by
      have := on h i j hi hj
      rw [← sh] at this; linarith
  have z : ∀ n : ℝ³, ⟪n, y 3 - y 3⟫ = 0 := fun n => by rw [sub_self, inner_zero_right]
  have p3 : ⟪U (4 + 3), p⟫ = 0 := by rw [hp, lv R.a3 5 3 (by decide) (by decide), z]
  have e3 : ⟪U (4 + 3), e⟫ = 0 := by rw [he, lv R.a3 4 3 (by decide) (by decide), z]
  have g3 : ⟪U (4 + 3), g⟫ < 0 := by
    have : 0 < ⟪U (4 + 3), y 3 - y 6⟫ := off' R.a3 3 6
    rw [← sh, z, ← hg] at this; linarith
  have q3 : ⟪V (4 + 3), g⟫ = 0 := by rw [hg, lv R.b3 6 3 (by decide) (by decide), z]
  have f3 : ⟪V (4 + 3), e⟫ = 0 := by rw [he, lv R.b3 4 3 (by decide) (by decide), z]
  have r3 : ⟪V (4 + 3), p⟫ < 0 := by
    have : 0 < ⟪V (4 + 3), y 3 - y 5⟫ := off' R.b3 3 5
    rw [← sh, z, ← hp] at this; linarith
  have e2 : ⟪U (4 + 2), e⟫ < 0 := by
    have h1 : ⟪U (4 + 2), p⟫ = 0 := by rw [hp, lv R.a2 5 3 (by decide) (by decide), z]
    have h2 : ⟪U (4 + 2), y 2 - y 3⟫ = 0 := by rw [lv R.a2 2 3 (by decide) (by decide), z]
    have h3 : 0 < ⟪U (4 + 2), y 3 - y 6⟫ := off' R.a2 3 6
    rw [← sh, z, ← hg] at h3
    have h4 := (ev (U (4 + 2))).1
    rw [h1, h2] at h4
    exact neg_of_mul_neg_right (by linarith [mul_pos L.m0 (show 0 < -⟪U (4 + 2), g⟫ by linarith)] : N.b * ⟪U (4 + 2), e⟫ < 0) L.b0.le
  have f2 : ⟪V (4 + 2), e⟫ < 0 := by
    have h1 : ⟪V (4 + 2), g⟫ = 0 := by rw [hg, lv R.b2 6 3 (by decide) (by decide), z]
    have h2 : ⟪V (4 + 2), y 2 - y 3⟫ = 0 := by rw [lv R.b2 2 3 (by decide) (by decide), z]
    have h3 : 0 < ⟪V (4 + 2), y 3 - y 5⟫ := off' R.b2 3 5
    rw [← sh, z, ← hp] at h3
    have h4 := (ev (V (4 + 2))).1
    rw [h1, h2] at h4
    exact neg_of_mul_neg_right (by linarith : N.b * ⟪V (4 + 2), e⟫ < 0) L.b0.le
  have e0 : 0 < ⟪U (4 + 0), e⟫ := by
    have h1 := G.e
    have h2 := G.g
    rw [← hg, ← he] at h1
    rw [← hg] at h2
    exact lt_of_lt_of_eq (mul_pos L.s10 h2) h1.symm
  have f0 : 0 < ⟪V (4 + 0), e⟫ := by
    have t : 0 < ⟪V (4 + 0), g⟫ := by rw [hg]; exact off' R.b0 6 3
    have h1 := (ev (V (4 + 0))).2.1
    have h2 := (ev (V (4 + 0))).2.2
    rw [lv R.b0 0 6 (by decide) (by decide), ← hg] at h1
    rw [lv R.b0 1 6 (by decide) (by decide), ← hg] at h2
    have s00 : 0 < N.s0 := L.s10.trans L.s01
    have D0 : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos (L.i0.trans L.iJ) L.d0) (mul_pos L.c0 L.i0)
    have h3 : ⟪V (4 + 0), e⟫ * (N.J * N.d + N.c * N.i) = N.s0 * (N.J * N.d + N.c * N.i) * ⟪V (4 + 0), g⟫ := by
      have es0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
      rw [es0]; linear_combination -N.i * h1 + N.J * h2
    exact pos_of_mul_pos_left (h3 ▸ mul_pos (mul_pos s00 D0) t) D0.le
  have e4 : 0 < ⟪U (4 + 4), e⟫ := by rw [he, lv R.a4 4 5 (by decide) (by decide)]; exact off' R.a4 5 3
  have f4 : 0 < ⟪V (4 + 4), e⟫ := by rw [he, lv R.b4 4 6 (by decide) (by decide)]; exact off' R.b4 6 3
  have h1pos : 0 < ⟪U (4 + 1), p⟫ := by rw [hp]; exact off' R.a1 5 3
  have h1pos' : 0 < ⟪V (4 + 1), g⟫ := by rw [hg]; exact off' R.b1 6 3
  have bf : 0 < N.b * N.f - N.d * N.m := sub_pos.2 L.L0
  have ib : 0 < N.i * N.b - N.d := sub_pos.2 L.di
  have E1 : ⟪U (4 + 1), e⟫ * (N.b * N.f - N.d * N.m) = ⟪U (4 + 1), p⟫ * ((1 - N.i) * N.m - (N.a - 1) * N.f) := by
    have h1 := (ev (U (4 + 1))).1
    have h2 := (ev (U (4 + 1))).2.2
    rw [lv R.a1 2 5 (by decide) (by decide), ← hp] at h1
    rw [lv R.a1 1 5 (by decide) (by decide), ← hp] at h2
    linear_combination -N.f * h1 - N.m * h2
  have E1' : ⟪V (4 + 1), e⟫ * (N.i * N.b - N.d) = ⟪V (4 + 1), g⟫ * (1 - N.f - N.i * (N.a - N.m)) := by
    have h1 := (ev (V (4 + 1))).1
    have h2 := (ev (V (4 + 1))).2.2
    rw [lv R.b1 2 6 (by decide) (by decide), ← hg] at h1
    rw [lv R.b1 1 6 (by decide) (by decide), ← hg] at h2
    linear_combination -N.i * h1 - h2
  have val : ∀ (n : ℝ³) (t : ℝ), ⟪n, e + t • (p + g)⟫ = ⟪n, e⟫ + t * (⟪n, p⟫ + ⟪n, g⟫) := fun n t => by
    rw [inner_add_right, real_inner_smul_right, inner_add_right]
  have nb : ∀ (n : ℝ³), ⟪n, e⟫ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪n, e + t • (p + g)⟫ < 0 := fun n h => by
    filter_upwards [pos_near_line (neg_pos.2 h) (-(⟪n, p⟫ + ⟪n, g⟫))] with t ht
    rw [val]; linarith
  have pb : ∀ (n : ℝ³), 0 < ⟪n, e⟫ → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪n, e + t • (p + g)⟫ := fun n h => by
    filter_upwards [pos_near_line h (⟪n, p⟫ + ⟪n, g⟫)] with t ht
    rwa [val]
  have u3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪U (4 + 3), e + t • (p + g)⟫ < 0 ∧ ⟪V (4 + 3), e + t • (p + g)⟫ < 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [val, val, e3, p3, f3, q3]
    constructor
    · linarith [mul_neg_of_pos_of_neg ht g3]
    · linarith [mul_neg_of_pos_of_neg ht r3]
  have nP : ¬ (0 < ⟪U (4 + 1), e⟫ ∧ 0 < ⟪V (4 + 1), e⟫) := fun ⟨hu, hv⟩ => by
    obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := (u3.and ((nb _ e2).and ((nb _ f2).and ((pb _ hu).and ((pb _ hv).and ((pb _ e4).and (pb _ f4))))))).exists
    exact nC ⟨e + t • (p + g), ⟨a2, a3, a1.1, a1.2, a4, a5, a6, a7⟩⟩
  have nM : ¬ (⟪U (4 + 1), e⟫ < 0 ∧ ⟪V (4 + 1), e⟫ < 0) := fun ⟨hu, hv⟩ => by
    obtain ⟨t, a1, a2, a3, a4, a5, a6, a7⟩ := (u3.and ((pb _ e4).and ((pb _ f4).and ((pb _ e0).and ((pb _ f0).and ((nb _ hu).and (nb _ hv))))))).exists
    have m : ∀ n : ℝ³, ⟪n, -(e + t • (p + g))⟫ = -⟪n, e + t • (p + g)⟫ := fun n => inner_neg_right _ _
    refine nE ⟨-(e + t • (p + g)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> rw [m]
    exacts [neg_lt_zero.2 a2, neg_lt_zero.2 a3, neg_lt_zero.2 a4, neg_lt_zero.2 a5, neg_pos.2 a1.1, neg_pos.2 a1.2, neg_pos.2 a6, neg_pos.2 a7]
  have im : N.i * N.m < N.f := by
    have h1 : 0 < (1 - N.J) * N.f - (1 - N.i) * N.k := L.es ▸ mul_pos L.s10 (Label.den L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith [L.iJ] : 1 - N.J ≤ 1 - N.i) L.k0.le
    have fk : N.k < N.f := lt_of_mul_lt_mul_left (by linarith : (1 - N.J) * N.k < (1 - N.J) * N.f) (sub_pos.2 L.J1).le
    exact ((mul_lt_mul_of_pos_right L.iJ L.m0).trans km).trans fk
  have imp : (1 - N.i) * N.m - (N.a - 1) * N.f ≤ 0 → 0 ≤ 1 - N.f - N.i * (N.a - N.m) → False := fun h1 h2 => by
    have h3 := mul_le_mul_of_nonneg_left h1 L.i0.le
    have h4 := mul_nonneg L.f0.le h2
    have h5 := mul_pos (sub_pos.2 im) (by linarith [L.d0] : 0 < N.i + N.f - 1)
    linarith
  have su : ∀ {w q D P : ℝ}, w * D = P * q → 0 < D → 0 < P → (0 < q → 0 < w) ∧ (q < 0 → w < 0) := fun h hD hP =>
    ⟨fun hq => pos_of_mul_pos_left (h ▸ mul_pos hP hq) hD.le, fun hq => neg_of_mul_neg_left (h ▸ mul_neg_of_pos_of_neg hP hq) hD.le⟩
  have s1 := su E1 bf h1pos
  have s2 := su E1' ib h1pos'
  have σ : 0 ≤ (1 - N.i) * N.m - (N.a - 1) * N.f := not_lt.1 fun h =>
    imp h.le (not_lt.1 fun h' => nM ⟨s1.2 h, s2.2 h'⟩)
  have τ : 1 - N.f - N.i * (N.a - N.m) ≤ 0 := not_lt.1 fun h =>
    imp (not_lt.1 fun h' => nP ⟨s1.1 h', s2.1 h⟩) h.le
  exact ⟨by linarith, by linarith, δ0⟩

/-! ## Five balanced vertices -/

/-- Piece I: a label at the center `1`. -/
theorem piece_I : ∀ (x : Fin 7 → ℝ³) (U V : Fin 5 → ℝ³), FiveTwo x U V → In x U V → Loc x := by
  intro x U V F l
  have n : ∀ j : Fin 5, ¬ (j = 0 ∨ j = 1) → ¬ Center x j := fun j h c => h ((F.centers j).1 c)
  exact MinimalityExtra.LabelWithoutThreeQuadrilaterals.isLocallyRupert_of_label F.hU F.hV (F.o1 0) (F.o4 0) (F.o1 1) (F.o4 1) (F.o1 2)
    (n 2 (by decide)) (n 3 (by decide)) (n 4 (by decide)) l

theorem FiveTwo.swap (F : FiveTwo x U V) : FiveTwo (fun i => x (τ i)) V U := ⟨F.toFive.swap, fun j => (center_swap j).trans (F.centers j)⟩

theorem FiveTwo.mir (F : FiveTwo x U V) : FiveTwo (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := by
  refine ⟨F.toFive.mir.swap, fun j => ?_⟩
  rw [center_iff]
  have e : ∀ k : Fin 5, μ (τ (Fin.castAdd 2 (k - 1))) = Fin.castAdd 2 (1 - k + 1) ∧ μ (τ (Fin.castAdd 2 (k + 1))) = Fin.castAdd 2 (1 - k - 1) := by decide
  have g : (∃ u, Cen (fun i => x (μ (τ i))) (Fin.castAdd 2 (j - 1)) (Fin.castAdd 2 (j + 1)) 5 6 u) ↔ Center x (1 - j) := by
    rw [center_iff]
    refine exists_congr fun u => (cen_iff (μ_inj.comp τ_inj)).trans ?_
    simp only [Function.comp, (e j).1, (e j).2]
    exact ⟨fun C => C.flip.swap, fun C => C.flip.swap⟩
  rw [g, F.centers]
  have : ∀ j : Fin 5, (1 - j = 0 ∨ 1 - j = 1) ↔ (j = 0 ∨ j = 1) := by decide
  exact this j

/-- Labels at both outer neighbors. -/
theorem msigns (F : FiveTwo x U V) (o : Out x U V) (o' : Out (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i))) : Loc x := by
  obtain ⟨N, R, L, G⟩ := mframe F o
  obtain ⟨N', R', L', G'⟩ := mframe F.mir o'
  have hm : ∀ i, μ (τ (rot 4 i)) = rot 4 (mir i) := by decide +kernel
  have hm' : ∀ i, rot 4 i = μ (τ (rot 4 (mir i))) := by decide +kernel
  have km := frame R L R' L' (fun i => congrArg x (hm i))
  have km' := frame R' L' R L (fun i => congrArg x (hm' i))
  obtain ⟨s1, s2, s3⟩ := signs F R L G km
  obtain ⟨t1, t2, t3⟩ := signs F.mir R' L' G' km'
  have M : MPair fun i => x (rot 4 i) := by
    refine ⟨⟨N.a, N.b, N.m, N.i, N.d, N.f, N.J, N.c, N.k, N.s1, R.hm, R.hA, R.hB, L.es, R.c0, R.d0, R.iJ, R.J1, L.s10, L.mb, s1, s2, s3⟩,
      N'.a, N'.b, N'.m, N'.i, N'.d, N'.f, N'.J, N'.c, N'.k, N'.s1, ?_⟩
    exact ⟨R'.hm, R'.hA, R'.hB, L'.es, R'.c0, R'.d0, R'.iJ, R'.J1, L'.s10, L'.mb, t1, t2, t3⟩
  have S : Sol x U V := ⟨F.hU, F.hV⟩
  exact Loc.of_comp (rot_inj 4) (loc_of_mirrorPair _ _ _ (S.rot 4) M)

theorem five_left (F : FiveTwo x U V) (w : FiveWrongOrders.Wrong x U V) (l : Left x U V) : Loc x := by
  by_contra hN
  have hN' : ¬ Loc fun i => x (μ (τ i)) := not_loc (μ_inj.comp τ_inj) hN
  have n2 : ¬ Center x 2 := fun h => by have := (F.centers 2).1 h; revert this; decide
  have n3 : ¬ Center x 3 := fun h => by have := (F.centers 3).1 h; revert this; decide
  have n4 : ¬ Center x 4 := fun h => by have := (F.centers 4).1 h; revert this; decide
  have nC := FiveWrongOrders.no_2 F.toFive.bal n2
  have nD := FiveWrongOrders.no_3 F.toFive.bal n3
  have nE := FiveWrongOrders.no_4 F.toFive.bal n4
  obtain ⟨S, s⟩ := (FiveWrongOrders.orient F.toFive nC nE w).2 l
  have i1 : ¬ In x U V := fun i => hN (piece_I x U V F i)
  have i2 : ¬ In (fun i => x (μ (τ i))) (fun i => V (-i)) (fun i => U (-i)) := fun i => hN' (piece_I _ _ _ F.mir i)
  have p : ∀ z : ℝ, z < 0 → ¬ (V 0 = z • U 3 ∨ U 0 = z • V 2 ∨ U 1 = z • V 4) := fun z z0 e => hN (MinimalityExtra.ParallelFacesReduction.parallel_faces F.toFive n2 n3 n4 S s ⟨z, z0, e⟩)
  exact hN (FiveWrongOrders.Conf.loc ⟨F.toFive, (center_iff 0).1 ((F.centers 0).2 (.inl rfl)), (center_iff 1).1 ((F.centers 1).2 (.inr rfl)), nC, nD, nE, i1, i2,
    fun o => hN (msigns F o.1 o.2), ⟨fun _ _ z z0 e => (p z z0 (.inl e)).elim, fun _ _ z z0 e => (p z z0 (.inr (.inl e))).elim, fun z z0 e => (p z z0 (.inr (.inr e))).elim⟩⟩ l w)

theorem five_two (F : FiveTwo x U V) : Loc x := by
  by_contra hN
  have S : Sol x U V := ⟨F.hU, F.hV⟩
  have w : FiveWrongOrders.Wrong x U V := by
    rcases trichotomy (S.rot 3) ⟨F.o1 3, F.o4 3⟩ with w | t | l
    · exact w
    · exact absurd (FiveTies.tieWithFiveBalanced x U V F t) hN
    · exact absurd l (not_loc (rot_inj 3) hN)
  have n2 : ¬ Center x 2 := fun h => by have := (F.centers 2).1 h; revert this; decide
  have n4 : ¬ Center x 4 := fun h => by have := (F.centers 4).1 h; revert this; decide
  rcases (FiveWrongOrders.orient F.toFive (FiveWrongOrders.no_2 F.toFive.bal n2) (FiveWrongOrders.no_4 F.toFive.bal n4) w).1 with l | l
  · refine not_loc τ_inj hN (five_left F.swap ?_ l)
    exact w.elim (fun h => .inr (.inl h)) (Or.elim · Or.inl (Or.elim · (fun h => .inr (.inr (.inr h))) (fun h => .inr (.inr (.inl h)))))
  · exact hN (five_left F w l)

theorem five (S : Sol x U V) (h : ∀ k, Balanced x k) (N : NN x) : Loc x := by
  classical
  have W := S.bal (h 0)
  obtain ⟨i, j, ij, C⟩ := bipyramidHasQuadrilateralShadows x W.inj (by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨⟨_, W.a0⟩, ⟨_, W.a1⟩, ⟨_, W.a2⟩, ⟨_, W.a3⟩, ⟨_, W.a4⟩, ⟨_, W.b0⟩, ⟨_, W.b1⟩, ⟨_, W.b2⟩, ⟨_, W.b3⟩, _, W.b4⟩)
  obtain ⟨k, hk⟩ := two_neighbors (fun j => decide (Center x j)) ⟨i, j, ij, decide_eq_true (C i (by simp)).1, decide_eq_true (C j (by simp)).1⟩ fun k ⟨a, b⟩ => N k (h k) ⟨by
    have e : ∀ k : Fin 5, k - 1 = k + 4 := by decide
    rw [e]; exact of_decide_eq_true a, of_decide_eq_true b⟩
  have S' := S.rot k
  have B : ∀ j, Balanced (fun i => x (rot k i)) j := fun j => (balanced_rot k j).2 (h _)
  refine Loc.of_comp (rot_inj k) (five_two ⟨⟨S'.hU, S'.hV, fun j => (B j).1, fun j => (B j).2⟩, fun j => ?_⟩)
  rw [center_rot]
  have := hk (k + j)
  rw [decide_eq_true_iff] at this
  rw [this, add_eq_left, add_right_inj]

/-! ## The assembly -/

/-- Outer normals exist. -/
theorem sol_of (h : ∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
    ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) : ∃ U V, Sol x U V := by
  have n : ∀ f ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))),
      ∃ m, IsOuterNormal x f m := fun f hf => by
    obtain ⟨φ, hφ⟩ := h f hf
    refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), fun i hi j => ?_⟩
    have e : ⟪(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), x j⟫ -
        ⟪(InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap φ.linear), x i⟫ = φ (x j) := by
      rw [← inner_sub_right, InnerProductSpace.toDual_symm_apply]
      have := φ.linear_apply_vsub (x j) (x i)
      rw [vsub_eq_sub, vsub_eq_sub, (hφ i).1 hi, sub_zero] at this
      exact this
    exact ⟨fun hj => by linarith [(hφ j).1 hj], fun hj => by linarith [(hφ j).2 hj]⟩
  have mU : ∀ i : Fin 5, ({Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 5} : Finset (Fin 7)) ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))) := by decide +kernel
  have mV : ∀ i : Fin 5, ({Fin.castAdd 2 i, Fin.castAdd 2 (i + 1), 6} : Finset (Fin 7)) ∈ ([{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}] : List (Finset (Fin 7))) := by decide +kernel
  choose U hU using fun i => n _ (mU i)
  choose V hV using fun i => n _ (mV i)
  exact ⟨U, V, hU, hV⟩

theorem settled_of_pieces (OJ : MainClass Q) (OT : TieBetweenCenters) (S : Sol x U V) : Settled Q x := by
  by_contra hR
  have hN : ¬ Loc x := fun l => hR (Loc.rup l).settled
  have N := nn OJ OT S hR
  by_cases h : ∀ k, Balanced x k
  · exact hN (five S h N)
  · exact hN (three S (not_forall.1 h) N)

/-- **Every solid is settled, if the main class is.** A tie between two centers has a passage near the trivial position. -/
theorem settled_of_main (OJ : MainClass Q) (OT : TieBetweenCenters) : ∀ W : Finset ℝ³, IsPentagonalBipyramid W → IsRupert W ∨ Q W := by
  rintro W ⟨x, -, rfl, h⟩
  obtain ⟨U, V, S⟩ := sol_of h
  exact settled_of_pieces OJ OT S (LinearEquiv.refl ℝ ℝ³)

/-- Alternative A, `K ≤ 0`, `k ≥ J m`. -/
theorem J_tree (S : Sol x U V) (R : N.Ring x U V) (L : N.Label) (c4 : Center x 4) (A : N.AltA) (K : N.K ≤ 0) (km : N.J * N.m ≤ N.k) : Loc x := by
  obtain ⟨σ, F⟩ := bipyramidFaces_of S
  obtain ⟨u, C⟩ := (center_iff 4).1 c4
  obtain ⟨A1, A2, A3, A4⟩ := A
  have D := Label.den L
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  have eH : N.H * (N.J * N.d + N.c * N.i) = (1 - N.k) * N.d + N.c * (1 - N.f) := by linear_combination N.d * L.e1 + N.c * L.e2
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have D0 : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos J0 L.d0) (mul_pos L.c0 L.i0)
  have t : N.m - N.a + 1 < N.b * N.s1 := by
    have h1 := mul_pos L.b0 (sub_pos.2 L.R1)
    have : 0 < N.c * (N.b * N.s1 - (N.m - N.a + 1)) := by linarith
    linarith [pos_of_mul_pos_right this L.c0.le]
  have K' : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0 := K
  refine bipyramidWithAShortFourthCoordinateIsLocallyRupert x σ N.a N.b N.m N.i N.d N.f N.J N.c N.k u R.hm R.hA R.hB R.pos.2.2.2.2.2.2.2 F
    (outline_of_cen (C.flip : Cen x 0 3 5 6 u)) L.a0 L.b0 L.m0 L.i0 L.d0 L.f0 J0 L.c0 L.k0 L.iJ L.J1 ?_ ?_ ?_ ?_ A1 A2 ?_ (by linarith) km
  · linarith [L.es, mul_pos L.s10 D]
  · rw [← L.es, ← e0]; linarith [mul_pos (mul_pos (sub_pos.2 L.s01) D) D0]
  · rw [← L.es]; linarith [mul_pos (sub_pos.2 L.mb) D]
  · rw [← L.es]; linarith [mul_pos (sub_pos.2 t) D]
  · rw [← eH, ← e0]; linarith [mul_nonneg (sub_nonneg.2 A3) D0.le]

/-- Alternative A, `K ≤ 0`, `a < m`. -/
theorem J_plane (R : N.Ring x U V) (L : N.Label) (A : N.AltA) (K : N.K ≤ 0) (am : N.a < N.m) : Loc x := by
  obtain ⟨A1, A2, A3, A4⟩ := A
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  have eH : N.H * (N.J * N.d + N.c * N.i) = N.d * (1 - N.k) + N.c * (1 - N.f) := by linear_combination N.d * L.e1 + N.c * L.e2
  have D0 : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos (L.i0.trans L.iJ) L.d0) (mul_pos L.c0 L.i0)
  have K' : N.b * (1 - N.i) - N.d * (N.a - 1) ≤ 0 := K
  refine viewsInAFacePlane_isLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 am
    (by linarith) ?_ A1 (by linarith) ?_
  · linarith [mul_nonneg L.m0.le (neg_nonneg.2 K'), mul_pos L.a0 (sub_pos.2 L.L0)]
  · rw [← eH, ← e0]; linarith [mul_nonneg (sub_nonneg.2 A3) D0.le]

/-- The values of the normal of the face `015`. -/
theorem face015_of (R : N.Ring x U V) (L : N.Label) : Face015 N x U := by
  have e := R.ev (U 0)
  have v0 : 0 < ⟪U 0, x 5 - x 3⟫ := by simpa using face_lt R.a0 3 5
  rw [face_eq R.a0 0 5, face_eq R.a0 1 5] at e
  have D : 0 < N.c * (1 - N.i) + N.d * (1 - N.J) := add_pos (mul_pos L.c0 (by linarith [L.iJ, L.J1])) (mul_pos L.d0 (sub_pos.2 L.J1))
  have e1 : ⟪U 0, x 4 - x 3⟫ = N.s1 * ⟪U 0, x 6 - x 3⟫ := mul_right_cancel₀ D.ne' (by
    linear_combination (1 - N.J) * e.2.2 - (1 - N.i) * e.2.1 - ⟪U 0, x 6 - x 3⟫ * L.es)
  have p : (1 - N.J) * ⟪U 0, x 5 - x 3⟫ = (N.c * N.s1 + N.k) * ⟪U 0, x 6 - x 3⟫ := by linear_combination e.2.1 + N.c * e1
  exact { g := pos_of_mul_pos_right (p ▸ mul_pos (sub_pos.2 L.J1) v0) (add_pos (mul_pos L.c0 L.s10) L.k0).le, e := e1, p := p }

theorem AltA.narrow (L : N.Label) (A : N.AltA) : N.m ≤ N.a - 1 + N.b := by
  have h1 : 0 < N.J + N.c + N.k - 1 := by linarith [L.R1, mul_pos L.c0 (sub_pos.2 L.s11)]
  have h2 : 0 < N.c * (N.a - 1 + N.b - N.m) := (mul_pos L.b0 h1).trans A.2.2.2
  linarith [pos_of_mul_pos_right h2 L.c0.le]

/-- **The pentagon shadow.** `045` is hidden from `3` to `2`, `k ≤ J m`, `f - d > (1 - i) I` and `c (a - 1 - m) ≥ b (J + k - 1)`. Then the solid is
locally Rupert by `BipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert`. The sign of `K` is not used. -/
theorem J_pentagonShadow (R : N.Ring x U V) (L : N.Label) (A : (1 - N.b) * N.k + N.m * (1 - N.J - N.c) < 0) (km : N.k ≤ N.J * N.m) (fd : (1 - N.i) * (1 - N.c - N.k) < N.J * (N.f - N.d))
    (W : N.b * (N.J + N.k - 1) ≤ N.c * (N.a - 1 - N.m)) : Loc x := by
  have F := face015_of R L
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have e4 := R.ev (U 4)
  have g4 := R.ev (V 4)
  have w4 : 0 < ⟪U 4, x 5 - x 3⟫ := off' R.a4 5 3
  have a4 : ⟪U 4, x 4 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := by linarith [on R.a4 4 5, inner_sub_right (𝕜 := ℝ) (U 4) (x 4 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 4, z⟫) (sub_sub_sub_cancel_right (x 4) (x 5) (x 3))]
  have b4 : ⟪U 4, x 0 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := by linarith [on R.a4 0 5, inner_sub_right (𝕜 := ℝ) (U 4) (x 0 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 4, z⟫) (sub_sub_sub_cancel_right (x 0) (x 5) (x 3))]
  have w6 : 0 < ⟪V 4, x 6 - x 3⟫ := off' R.b4 6 3
  have a6 : ⟪V 4, x 4 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by linarith [on R.b4 4 6, inner_sub_right (𝕜 := ℝ) (V 4) (x 4 - x 3) (x 6 - x 3), congrArg (fun z => ⟪V 4, z⟫) (sub_sub_sub_cancel_right (x 4) (x 6) (x 3))]
  have b6 : ⟪V 4, x 0 - x 3⟫ = ⟪V 4, x 6 - x 3⟫ := by linarith [on R.b4 0 6, inner_sub_right (𝕜 := ℝ) (V 4) (x 0 - x 3) (x 6 - x 3), congrArg (fun z => ⟪V 4, z⟫) (sub_sub_sub_cancel_right (x 0) (x 6) (x 3))]
  rw [a4, b4] at e4
  rw [a6, b6] at g4
  have q : 0 < 1 - N.J := sub_pos.2 L.J1
  refine bipyramidWithAPentagonShadowAlongAnApexEdgeBySignsIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ.le L.J1 km
    ?_ ?_ ?_ (.inr ?_) ?_
  · have t : (N.k * N.a) * ⟪U 4, x 2 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ * ((1 - N.b) * N.k + N.m * (1 - N.J - N.c)) := by linear_combination -N.k * e4.1 - N.m * e4.2.1
    exact neg_of_mul_neg_right (t ▸ mul_neg_of_pos_of_neg w4 A) (mul_pos L.k0 L.a0).le
  · have t : N.J * ⟪V 4, x 1 - x 5⟫ = ⟪V 4, x 6 - x 3⟫ * (N.J * (N.f - N.d) - (1 - N.i) * (1 - N.c - N.k)) := by
      rw [← sub_sub_sub_cancel_right (x 1) (x 5) (x 3), inner_sub_right]
      linear_combination N.J * g4.2.2 + (1 - N.i) * g4.2.1
    exact pos_of_mul_pos_right (t ▸ mul_pos w6 (sub_pos.2 fd)) J0.le
  · rw [F.e]; exact mul_pos L.s10 F.g
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.e]
    linarith [mul_pos (sub_pos.2 L.mb) F.g]
  · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, F.e]
    have R0 : 0 < N.c * N.s1 + N.k := add_pos (mul_pos L.c0 L.s10) L.k0
    have h1 : N.c * (1 + N.m - N.a) * (N.c * N.s1 + N.k) ≤ N.b * (1 - N.J - N.k) * (N.c * N.s1 + N.k) := mul_le_mul_of_nonneg_right (by linarith) R0.le
    have h2 := mul_pos (mul_pos L.b0 L.k0) (sub_pos.2 L.R1)
    have h3 : 0 ≤ N.b * N.s1 * (1 - N.J) - (1 + N.m - N.a) * (N.c * N.s1 + N.k) := by
      refine nonneg_of_mul_nonneg_right (a := N.c) ?_ L.c0
      linarith
    refine nonneg_of_mul_nonneg_right (a := 1 - N.J) ?_ q
    have h4 : (1 - N.J) * (N.b * (N.s1 * ⟪U 0, x 6 - x 3⟫) - (1 + N.m - N.a) * ⟪U 0, x 5 - x 3⟫) =
        (N.b * N.s1 * (1 - N.J) - (1 + N.m - N.a) * (N.c * N.s1 + N.k)) * ⟪U 0, x 6 - x 3⟫ := by linear_combination -(1 + N.m - N.a) * F.p
    rw [h4]; exact mul_nonneg h3 F.g.le

/-- `3` is narrow, `K > 0` and `J + c < 1`. So `J + c ≥ 1` is free if `K > 0`, in both alternatives. -/
theorem J_narrow (R : N.Ring x U V) (L : N.Label) (nar : N.m ≤ N.a - 1 + N.b) (K : 0 < N.K) (Jc : N.J + N.c < 1) : Loc x := by
  let σ : Fin 7 → Fin 7 := ![2, 3, 4, 0, 1, 6, 5]
  have hσ : Function.Injective σ := by decide
  have K' : 0 < N.b * (1 - N.i) - N.d * (N.a - 1) := K
  refine Loc.of_comp hσ (bipyramidWithAnApexEdgeAtANarrowVertexIsLocallyRupert (fun i => x (σ i)) ![V 2, V 3, 0, 0, 0] ![U 2, U 3, U 4, 0, U 1]
    (rename R.b2 σ (by decide)) (rename R.b3 σ (by decide)) (rename R.a2 σ (by decide)) (rename R.a3 σ (by decide)) (rename R.a4 σ (by decide)) (rename R.a1 σ (by decide)) ?_ ?_ ?_)
  · change 0 ≤ det3 (x 6 - x 2) (x 5 - x 2) (x 3 - x 2) * det3 (x 6 - x 2) (x 5 - x 2) (x 4 - x 2)
    have hm := R.hm
    have e : ∀ C p e g : ℝ³, p = N.a • C + N.b • e - N.m • g → N.a * det3 (g - C) (p - C) (0 - C) = (N.b * det3 e g C) * N.a ∧
        N.a * det3 (g - C) (p - C) (e - C) = ((N.a - 1 + N.b - N.m) * det3 e g C) * N.a := fun C p e g h => by
      subst h
      constructor <;> · simp only [det3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    have h := e (x 2 - x 3) (x 5 - x 3) (x 4 - x 3) (x 6 - x 3) hm
    simp only [sub_sub_sub_cancel_right, zero_sub, neg_sub] at h
    have h1 := mul_left_cancel₀ L.a0.ne' (h.1.trans (mul_comm _ _))
    have h2 := mul_left_cancel₀ L.a0.ne' (h.2.trans (mul_comm _ _))
    rw [h1, h2]
    have := mul_nonneg (mul_nonneg L.b0.le (by linarith : 0 ≤ N.a - 1 + N.b - N.m)) (mul_self_nonneg (det3 (x 4 - x 3) (x 6 - x 3) (x 2 - x 3)))
    linarith
  · change 0 < ⟪U 4, x 6 - x 3⟫
    have e4 := R.ev (U 4)
    have w4 : 0 < ⟪U 4, x 5 - x 3⟫ := off' R.a4 5 3
    have a4 : ⟪U 4, x 4 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := by linarith [on R.a4 4 5, inner_sub_right (𝕜 := ℝ) (U 4) (x 4 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 4, z⟫) (sub_sub_sub_cancel_right (x 4) (x 5) (x 3))]
    have b4 : ⟪U 4, x 0 - x 3⟫ = ⟪U 4, x 5 - x 3⟫ := by linarith [on R.a4 0 5, inner_sub_right (𝕜 := ℝ) (U 4) (x 0 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 4, z⟫) (sub_sub_sub_cancel_right (x 0) (x 5) (x 3))]
    rw [a4, b4] at e4
    have t : N.k * ⟪U 4, x 6 - x 3⟫ = (1 - N.J - N.c) * ⟪U 4, x 5 - x 3⟫ := by linear_combination -e4.2.1
    exact pos_of_mul_pos_right (t ▸ mul_pos (by linarith) w4) L.k0.le
  · change 0 < ⟪U 1, x 6 - x 3⟫
    have e4 := R.ev (U 1)
    have w4 : 0 < ⟪U 1, x 5 - x 3⟫ := off' R.a1 5 3
    have a4 : ⟪U 1, x 2 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := by linarith [on R.a1 2 5, inner_sub_right (𝕜 := ℝ) (U 1) (x 2 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 1, z⟫) (sub_sub_sub_cancel_right (x 2) (x 5) (x 3))]
    have b4 : ⟪U 1, x 1 - x 3⟫ = ⟪U 1, x 5 - x 3⟫ := by linarith [on R.a1 1 5, inner_sub_right (𝕜 := ℝ) (U 1) (x 1 - x 3) (x 5 - x 3), congrArg (fun z => ⟪U 1, z⟫) (sub_sub_sub_cancel_right (x 1) (x 5) (x 3))]
    rw [a4, b4] at e4
    have t : (N.b * N.f - N.d * N.m) * ⟪U 1, x 6 - x 3⟫ = (N.b * (1 - N.i) - N.d * (N.a - 1)) * ⟪U 1, x 5 - x 3⟫ := by linear_combination -N.b * e4.2.2 - N.d * e4.1
    exact pos_of_mul_pos_right (t ▸ mul_pos K' w4) (sub_pos.2 L.L0).le

/-- A small coefficient at one apex edge. -/
theorem J_small (R : N.Ring x U V) (L : N.Label) (km : N.k < N.J * N.m) (cd : N.c * (1 - N.i) < N.J * N.d) (g : 1 < N.b * N.J + N.c)
    (s : (N.b * N.J + N.c) * N.s0 ≤ 1) : Loc x := by
  have e0 : N.s0 * (N.J * N.d + N.c * N.i) = N.i * (1 - N.k) - N.J * (1 - N.f) := by linear_combination N.i * L.e1 - N.J * L.e2
  have D0 : 0 < N.J * N.d + N.c * N.i := add_pos (mul_pos (L.i0.trans L.iJ) L.d0) (mul_pos L.c0 L.i0)
  refine bipyramidWithASmallCoefficientAtAnApexEdgeIsLocallyRupert x U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.s1
    R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB L.c0 L.d0 L.iJ L.J1 L.es L.s10.le ?_ km cd g ?_
  · rw [mul_comm N.i N.c, ← e0]; exact mul_lt_mul_of_pos_right L.s01 D0
  · rw [mul_comm N.i N.c, ← e0]; linarith [mul_le_mul_of_nonneg_right s D0.le]

/-- With `J (f - d) ≤ (1 - i) (1 - c - k)` the second shape condition of `J_small` is free. -/
theorem J_cd (L : N.Label) (fd : N.J * (N.f - N.d) ≤ (1 - N.i) * (1 - N.c - N.k)) : N.c * (1 - N.i) < N.J * N.d := by
  by_contra! h
  have J0 : 0 < N.J := L.i0.trans L.iJ
  have j0 : 0 < 1 - N.i := by linarith [L.iJ, L.J1]
  have α0 : 0 < 1 - N.J := sub_pos.2 L.J1
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg α0.le (sub_nonneg.2 L.s11.le))
  have h2 := mul_lt_mul_of_pos_left L.R1 j0
  have h3 := mul_le_mul_of_nonneg_left fd α0.le
  have e : N.J * (N.s1 * (N.c * (1 - N.i) + N.d * (1 - N.J))) = N.J * ((1 - N.J) * N.f - (1 - N.i) * N.k) := by rw [L.es]
  linarith

/-- With `k ≤ J m` the third shape condition of `J_small` is free. -/
theorem J_g (A : N.AltA) (km : N.k ≤ N.J * N.m) : 1 < N.b * N.J + N.c := by
  have := A.2.1
  linarith

/-- A label, alternative A and a number `s` with `1 + s F ≤ 0`, `I + s ≤ 0`, `0 ≤ H + s`, `0 ≤ N + s`, `0 ≤ 1 + s G`,
where `F`, `I`, `G`, `N` are given by equations. -/
theorem pushed {y : Fin 7 → ℝ³} {U V : Fin 5 → ℝ³} {N : Nums} (R : N.Ring y U V) (L : N.Label) (A : N.AltA) {F I G M s : ℝ}
    (hF : N.k * F = 1 - N.J - N.c) (hI : N.J * I = 1 - N.c - N.k) (hG : G * (N.b * N.f - N.d * N.m) = N.K)
    (hM : M * (N.i * N.b - N.d) = N.b * (1 - N.f) + N.d * (N.m - N.a))
    (sF : 1 + s * F ≤ 0) (sI : I + s ≤ 0) (Hs : 0 ≤ N.H + s) (Ms : 0 ≤ M + s) (sG : 0 ≤ 1 + s * G) : Loc y := by
  obtain ⟨A1, A2, A3, A4⟩ := A
  exact bipyramidWithAViewPushedAlongTheApexDirectionIsLocallyRupert y U V N.a N.b N.m N.i N.d N.f N.J N.c N.k N.H N.s0 N.s1
    F I G M s R.a0 R.a1 R.a2 R.a3 R.a4 R.b0 R.b1 R.b2 R.b3 R.b4 R.hm R.hA R.hB R.c0 R.d0 R.iJ R.J1 L.e1 L.e2 L.es L.s10 L.mb L.v1
    hF hI hG hM A1 A2 A3 A4 sF sI Hs Ms sG

end MinimalityExtra.PentagonalBipyramid
