module

public import Septopert.IsNotRupert
public import SeptopertM18.FarReduce
public import Pipeline.FarTree
public import Pipeline.StrictGlobalCertificate

@[expose] public section

/-!
# Solution trees for the fits of the Septopert far from the trivial poses

The rows are those of `SolutionTree`, read with a stronger check (`Row.ValidFarAt`). The trees depend on a list `balls`. Each entry is a region
of views and a number `ρ2`, and stands for the poses with the view in this region and with `|w|² ≤ ρ2`, where `w` is the Cayley vector of the
relative rotation. The claim of a tree is: If a shadow of the solid fits within `η` into a shadow of the solid (`FitsWithin`; `η = 0` are the
fits with contact), then the reduced pose is in chart 0 and in one of the balls.

- The splits, `codeRoot`, `regionRelax`, and the three prunes say nothing about shadows. Their checks are the old ones.
- The global leaves are checked with `<` and with the allowance `η` (`Box.ValidBy`).
- `capLeaf` says that the box is in chart 0 and in the ball with the number `cap` (`InBall`). There is no cap certificate.
- The leaves near the identity (tubes, local leaves) and the edge leaves are not allowed.

For the Septopert two balls are used (`farBalls`): `|w| ≤ 1/200` for all views, and `|w| ≤ 1/46` for the views in the cone of (2, 1, 0),
(1, 1, 1) and (1, 1, 0). In this cone the middle vertex lies only a little behind an edge of the shadow, and a tree with the small ball does not end.

The reduction to the atlas is the one for the SeptopertM18 (`SeptopertM18.exists_atlas_reduces`), which holds for all solids with these symmetries.
-/

namespace Septopert.SolutionTree
open Noperts
open SeptopertM18 (HasC3v exists_atlas_reduces)
open Noperts.Pipeline.FarTree (insideBall sq_le_of_insideBall)

open Noperts.Pipeline
open CayleyAtlas AtlasProjectiveView
open Noperts.Atlas.ProjectiveView

/-- All fits in the region are in chart 0 and in one of the balls. -/
def FitsOnlyNear (η : ℚ) (balls : List (Region × ℚ)) (chart : ChartIndex) (interval : Interval) (region : Region) : Prop :=
  ∀ p ∈ interval.toReal, p.CayleyBounded → InCell chart p → InDomain p → region.Mem p →
    ∀ offset : ℝ², FitsWithin η (p.matrixPoseWithOffset chart offset) solid →
      chart = 0 ∧ ∃ b ∈ balls, b.1.Mem p ∧ p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ b.2

/-- A triangle of views lies in the region. -/
def RegionWithin (outer : Region) (root : Fin 8) (triangle : Triangle) : Prop :=
  match outer with
  | .sphere => True
  | .triangle root' value => root' = root ∧ triangleWithinB value triangle = true

@[reducible] instance (outer : Region) (root : Fin 8) (triangle : Triangle) : Decidable (RegionWithin outer root triangle) := by
  unfold RegionWithin
  split <;> infer_instance

theorem mem_of_regionWithin {outer : Region} {root : Fin 8} {triangle : Triangle} (h : RegionWithin outer root triangle)
    {p : AtlasPose ℝ} (hp : (Region.triangle root triangle).Mem p) : outer.Mem p := by
  cases outer with
  | sphere => exact _root_.trivial
  | triangle root' value =>
      obtain ⟨rfl, h⟩ := h
      exact ⟨hp.1, inTriangle_of_triangleWithinB h hp.2⟩

/-- The leaf number `cap` of the box and the triangle: The ball with this number exists, the box lies in it, and the triangle lies in its
region of views. -/
def InBall (balls : List (Region × ℚ)) (interval : Interval) (root : Fin 8) (triangle : Triangle) (cap : ℕ) : Prop :=
  ∃ b ∈ balls[cap]?, insideBall b.2 interval ∧ RegionWithin b.1 root triangle

@[reducible] instance (balls : List (Region × ℚ)) (interval : Interval) (root : Fin 8) (triangle : Triangle) (cap : ℕ) :
    Decidable (InBall balls interval root triangle cap) := by
  unfold InBall
  infer_instance

theorem not_cayleyBounded_of_outsideCayleyBall {interval : Interval} (h : interval.outsideCayleyBall)
    {p : AtlasPose ℝ} (hp : p ∈ interval.toReal) : ¬ p.CayleyBounded := by
  refine Noperts.Pipeline.FarTree.not_cayleyBounded_of_outsideAtlas ?_ hp
  have e : ∀ lo hi : ℚ, minAbsBound lo hi ^ 2 ≤ Noperts.Pipeline.FarTree.minAbs lo hi ^ 2 := by
    intro lo hi
    unfold minAbsBound Noperts.Pipeline.FarTree.minAbs
    split_ifs with h0
    · simp
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      by_cases h1 : lo ≤ 0
      · have h2 : hi < 0 := lt_of_not_ge fun h2 => h0 ⟨h1, h2⟩
        exact (min_le_right _ _).trans (by rw [abs_of_neg h2]; exact (le_max_right _ _).trans (le_max_right _ _))
      · have h2 : 0 < lo := lt_of_not_ge h1
        exact (min_le_left _ _).trans (by rw [abs_of_pos h2]; exact (le_max_left _ _).trans (le_max_right _ _))
  have h' := h
  unfold Interval.outsideCayleyBall at h'
  unfold Noperts.Pipeline.FarTree.outsideAtlas
  linarith [e interval.min.x interval.max.x, e interval.min.y interval.max.y, e interval.min.z interval.max.z]

/-- The check of a row in a far tree. -/
def Row.ValidFarAt (η : ℚ) (balls : List (Region × ℚ)) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Row → Prop
  | .projectiveGlobal _ box => box.chart = chart ∧ box.ValidBy η
  | .projectiveMixedGlobal _ box => box.chart = chart ∧ box.ValidBy η
  | .capLeaf _ interval root triangle cap => chart = 0 ∧ InBall balls interval root triangle cap
  | .projective .. | .symmetryLocal .. | .projectiveLocal .. | .symmetryTube .. => False
  | .cayleySplit id l u c i r => (Row.cayleySplit id l u c i r).ValidAt chart get size #[]
  | .viewSplit id c i r t => (Row.viewSplit id c i r t).ValidAt chart get size #[]
  | .codeRoot id c i => (Row.codeRoot id c i).ValidAt chart get size #[]
  | .radiusPrune id i r => (Row.radiusPrune id i r).ValidAt chart get size #[]
  | .c3Prune id b r => (Row.c3Prune id b r).ValidAt chart get size #[]
  | .regionRelax id c i r t o => (Row.regionRelax id c i r t o).ValidAt chart get size #[]
  | .cayleySplitAt id l u c t i r => (Row.cayleySplitAt id l u c t i r).ValidAt chart get size #[]
  | .mirrorPrune id b r => (Row.mirrorPrune id b r).ValidAt chart get size #[]

@[reducible] instance (η : ℚ) (balls : List (Region × ℚ)) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) (row : Row) :
    Decidable (row.ValidFarAt η balls chart get size) := by
  cases row <;> simp only [Row.ValidFarAt] <;> infer_instance

def RowsValidFarAt (η : ℚ) (balls : List (Region × ℚ)) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Prop :=
  ∀ i < size, (get i).id = i ∧ (get i).ValidFarAt η balls chart get size

theorem fitsOnlyNear_of_rows {η : ℚ} {balls : List (Region × ℚ)} (hη : 0 ≤ η) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ)
    (rowsValid : RowsValidFarAt η balls chart get size) (i : ℕ) (hi : i < size) :
    FitsOnlyNear η balls chart (get i).interval (get i).region := by
  obtain ⟨hid, hvalid⟩ := rowsValid i hi
  generalize hrow : get i = row at hid hvalid ⊢
  cases row with
  | projective | symmetryLocal | projectiveLocal | symmetryTube => exact hvalid.elim
  | projectiveGlobal id box =>
      intro p hp hbounded _ _ hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      rw [← exactModel_hull_eq_solid] at hfit
      exact (box.not_fitsWithin (P := exactModel) hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | projectiveMixedGlobal id box =>
      intro p hp hbounded _ _ hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      rw [← exactModel_hull_eq_solid] at hfit
      exact (box.not_fitsWithin (P := exactModel) hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | capLeaf id interval root triangle cap =>
      intro p hp _ _ _ hregion _ _
      obtain ⟨hc, b, hb, hin, hreg⟩ := hvalid
      exact ⟨hc, b, List.mem_of_getElem? hb, mem_of_regionWithin hreg hregion, sq_le_of_insideBall hin hp⟩
  | codeRoot id children interval =>
      intro p hp hbounded hcell hdom _ offset hfit
      obtain ⟨t, root, tri, hget, hscale, hin⟩ := ViewCover.codeTriangles_cover p hdom
      obtain ⟨htlt, htri⟩ := Array.getElem?_eq_some_iff.mp hget
      obtain ⟨hsize, hall⟩ := hvalid
      have ht : t < children.size := hsize ▸ htlt
      obtain ⟨hforward, hchildSize, hchildInterval, hchildRegion⟩ := hall t ht
      have hchild := fitsOnlyNear_of_rows hη chart get size rowsValid children[t] hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      have hgetD : ViewCover.codeTriangles.getD t defaultCode = (root, tri) := by
        simp [Array.getD, htlt, htri]
      rw [hgetD] at hchild
      exact hchild p hp hbounded hcell hdom ⟨hscale, hin⟩ offset hfit
  | cayleySplit id lowerChild upperChild coordinate interval region =>
      obtain ⟨hlower, hupper, hlowerSize, hupperSize,
        hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows hη chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows hη chart get size rowsValid upperChild hupperSize
      rw [hlowerInterval, hlowerRegion] at h1
      rw [hupperInterval, hupperRegion] at h2
      intro p hp
      rcases AtlasInterval.mem_imp_mem_lowerHalf_or_upperHalf coordinate hp with h | h
      · exact h1 p h
      · exact h2 p h
  | cayleySplitAt id lowerChild upperChild coordinate cut interval region =>
      obtain ⟨hlower, hupper, hlowerSize, hupperSize,
        hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows hη chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows hη chart get size rowsValid upperChild hupperSize
      rw [hlowerInterval, hlowerRegion] at h1
      rw [hupperInterval, hupperRegion] at h2
      intro p hp
      rcases AtlasInterval.mem_imp_mem_lowerAt_or_upperAt coordinate cut hp with h | h
      · exact h1 p h
      · exact h2 p h
  | viewSplit id children interval root triangle =>
      intro p hp hbounded hcell hdom hregion offset hfit
      obtain ⟨child, hchildMem⟩ := mem_split hregion.2
      obtain ⟨hforward, hchildSize, hchildInterval, hchildRegion⟩ := hvalid child
      have hchild := fitsOnlyNear_of_rows hη chart get size rowsValid (children child) hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded hcell hdom ⟨hregion.1, hchildMem⟩ offset hfit
  | regionRelax id child interval root triangle outer =>
      intro p hp hbounded hcell hdom hregion offset hfit
      obtain ⟨hforward, hchildSize, hchildInterval, hchildRegion, hwithin⟩ := hvalid
      have hchild := fitsOnlyNear_of_rows hη chart get size rowsValid child hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded hcell hdom
        ⟨hregion.1, inTriangle_of_triangleWithinB hwithin hregion.2⟩ offset hfit
  | radiusPrune id interval region =>
      intro p hp hbounded
      exact (not_cayleyBounded_of_outsideCayleyBall hvalid hp hbounded).elim
  | c3Prune id box region =>
      intro p hp _ hcell
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      exact (box.valid_imp_not_inCell hbox hp _ hcell).elim
  | mirrorPrune id box root =>
      intro p hp _ hcell _ hregion
      obtain ⟨hchart, hbox⟩ := hvalid
      obtain ⟨w, hw0, hw1, hw⟩ := hregion.2
      subst hchart
      exact (box.valid_imp_not_inCell hbox hp w hw0 (by rw [hw1]; norm_num)
        (inCell_of_region hcell hregion.1 hw)).elim
termination_by size - i
decreasing_by
  all_goals
    have : id = i := by simpa [Row.id, hrow] using hid
    omega

/-- A valid far tree covers its whole chart. (The tube tables of the `Table` are not used.) -/
def Table.ValidFar (η : ℚ) (balls : List (Region × ℚ)) (table : Table) : Prop :=
  tableRootB table = true ∧ RowsValidFarAt η balls table.chart table.get table.size

/-! ### The points and their symmetries -/

theorem hasC3v_vertices : HasC3v (Set.range fun i : Fin 7 => toR3 (vertexQ i)) where
  c3 k := ⟨(c3Mat_mem k).1, by rintro _ ⟨i, rfl⟩; exact ⟨c3Perm k i, (c3Mat_vertex k i).symm⟩⟩
  mirror i := by
    refine ⟨?_, by rintro _ ⟨a, rfl⟩; exact ⟨mirrorPerm i a, (mirrorMat_vertex i a).symm⟩⟩
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mirrorQMat_mem i).1
    refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_
    simpa [mirrorQMat] using h

/-- The view `u` lies in the region. -/
def ViewIn : Region → (Fin 3 → ℝ) → Prop
  | .sphere, _ => True
  | .triangle root value, u => 1 ≤ ∑ c, (rootSign root c : ℝ) * u c ∧
      InTriangle (toReal value) (fun k => u k / ∑ c, (rootSign root c : ℝ) * u c)

theorem viewIn_of_mem {r : Region} {p : AtlasPose ℝ} (h : r.Mem p) : ViewIn r (poseView p) := by
  have e : ∀ k, AtlasEdgeCertificate.viewVector p k = poseView p k := Noperts.Pipeline.FarTree.viewVector_apply p
  cases r with
  | sphere => exact _root_.trivial
  | triangle root value => simp only [ViewIn, ← e]; exact h

/-- **The reduction of a fit**, given four valid far trees: Let a shadow of the solid fit within `η` into a shadow of the
solid. Then there is an equivalent fit `q` whose view lies in the C3v view domain, whose relative rotation lies in the C3v
cell at that view and has a Cayley vector `w`, and that lies in one of the balls. Equivalent means here: If `q` is close to a trivial
pose, so is `p`, with the same bound `κ`. With `κ = 0`: If `q` is a trivial pose, so is `p`. -/
theorem exists_reduced_fit_of_valid_tables {η : ℚ} {balls : List (Region × ℚ)} (hη : 0 ≤ η) (table : ChartIndex → Table)
    (hchart : ∀ chart, (table chart).chart = chart) (hvalid : ∀ chart, (table chart).ValidFar η balls)
    (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin η p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin η q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (∃ b ∈ balls, ViewIn b.1 q.view ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (b.2 : ℝ)) ∧
      (NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ q.innerRot.val q.outerRot.val →
        NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨chart, q, offset, hq, hbounded, hdom, hcell, hfits, hnear⟩ :=
    exists_atlas_reduces (η := η) (κ := κ) solid_c3 solid_mirror hasC3v_vertices p
  obtain ⟨hroot, hrows⟩ := hvalid chart
  simp only [tableRootB, decide_eq_true_eq] at hroot
  obtain ⟨hsize, hinterval, hregion⟩ := hroot
  have h := fitsOnlyNear_of_rows hη (table chart).chart (table chart).get (table chart).size hrows 0 hsize
  rw [hinterval, hregion, hchart chart] at h
  obtain ⟨hc, b, hb, hview, hw⟩ := h q (by rw [AtlasInterval.rootInterval_toReal]; exact hq) hbounded hcell hdom _root_.trivial
    offset (hfits hfit)
  subst hc
  have h1 : chartMatrix 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [chartMatrix]
  have hrel : (q.matrixPoseWithOffset 0 offset).relativeRotation = cayleyMatrix q.x q.y q.z := by
    have hO := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (q.matrixPoseWithOffset 0 offset).outerRot.property.1
    have e : (q.matrixPoseWithOffset 0 offset).outerRot.val * (q.matrixPoseWithOffset 0 offset).relativeRotation =
        (q.matrixPoseWithOffset 0 offset).outerRot.val * cayleyMatrix q.x q.y q.z := by
      rw [Noperts.Atlas.MatrixPose.outer_mul_relativeRotation]
      show (rotRM_mat q.θ q.φ 0 * chartMatrix 0) * cayleyMatrix q.x q.y q.z = _
      rw [h1, Matrix.mul_one]
      rfl
    have e' := congrArg (Matrix.transpose (q.matrixPoseWithOffset 0 offset).outerRot.val * ·) e
    simpa only [← Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hO, Matrix.one_mul] using e'
  rw [h1, Matrix.one_mul] at hcell
  refine ⟨q.matrixPoseWithOffset 0 offset, ![q.x, q.y, q.z], hfits hfit, hdom, ?_, hrel, ⟨b, hb, viewIn_of_mem hview, hw⟩, hnear⟩
  rw [hrel]
  exact hcell

/-- The cone of (2, 1, 0), (1, 1, 1) and (1, 1, 0): number 1 of `ViewCover.codeTriangles`. -/
def cone1 : Region :=
  .triangle 0 ![![(2 / 3 : ℚ), (1 / 3 : ℚ), (0 : ℚ)], ![(1 / 3 : ℚ), (1 / 3 : ℚ), (1 / 3 : ℚ)], ![(1 / 2 : ℚ), (1 / 2 : ℚ), (0 : ℚ)]]

/-- The two balls: `|w| ≤ 1/200` for all views, `|w| ≤ 1/46` for the views in the cone `cone1`. -/
def farBalls : List (Region × ℚ) := [(.sphere, (1 / 200) ^ 2), (cone1, (1 / 46) ^ 2)]

theorem cone1_ineq {u : Fin 3 → ℝ} (h : ViewIn cone1 u) : 0 ≤ u 2 ∧ u 1 ≤ u 0 ∧ u 0 + u 2 ≤ 2 * u 1 := by
  obtain ⟨hs, w, hw, -, e⟩ := h
  generalize (∑ c, (rootSign 0 c : ℝ) * u c) = s at hs e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp only [affinePoint, toReal, Fin.sum_univ_three, Matrix.cons_val] at e0 e1 e2
  have hs' : 0 < s := by linarith
  rw [div_eq_iff hs'.ne'] at e0 e1 e2
  push_cast at e0 e1 e2
  have p0 := mul_nonneg h0 hs'.le
  have p1 := mul_nonneg h1 hs'.le
  have p2 := mul_nonneg h2 hs'.le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- There are four valid far trees, one for each chart, for the two balls `farBalls` and the allowance 0 (fits with contact). The program
`checkSeptopertFar` checks this. -/
def FarTablesValid : Prop :=
  ∃ table : ChartIndex → Table, (∀ chart, (table chart).chart = chart) ∧ ∀ chart, (table chart).ValidFar 0 farBalls

/-- `exists_reduced_fit_of_valid_tables` for the fits with contact and the two balls. -/
theorem exists_reduced_fit (h : FarTablesValid) (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 200) ^ 2 ∨
        (0 ≤ q.view 2 ∧ q.view 1 ≤ q.view 0 ∧ q.view 0 + q.view 2 ≤ 2 * q.view 1) ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (1 / 46) ^ 2) ∧
      (NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ q.innerRot.val q.outerRot.val →
        NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨table, hchart, hvalid⟩ := h
  obtain ⟨q, w, h1, h2, h3, h4, ⟨b, hb, hv, hw⟩, h5⟩ :=
    exists_reduced_fit_of_valid_tables le_rfl table hchart hvalid κ p (by simpa using hfit)
  refine ⟨q, w, by simpa using h1, h2, h3, h4, ?_, h5⟩
  simp only [farBalls, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · left; push_cast at hw; exact hw
  · right; push_cast at hw; exact ⟨cone1_ineq hv, hw⟩

/-! ### Parallel executable checker -/

def validFarIxB (η : ℚ) (balls : List (Region × ℚ)) (chart : ChartIndex) (get : ℕ → Row) (size i : ℕ) : Bool :=
  if i < size then decide ((get i).id = i ∧ (get i).ValidFarAt η balls chart get size) else true

/-- The native row tasks. -/
def farTasks (η : ℚ) (balls : List (Region × ℚ)) (table : Table) (taskCount : ℕ) : List (Task Bool) :=
  Noperts.ParallelBool.chunkTasks (validFarIxB η balls table.chart table.get table.size) taskCount
    (table.size / taskCount + 1)

def validFarWithTasksB (table : Table) (taskCount : ℕ) (tasks : List (Task Bool)) : Bool :=
  tableRootB table &&
    Noperts.ParallelBool.allWithTasksB table.size taskCount (table.size / taskCount + 1) tasks

theorem Table.ValidFar.of_withTasksB {η : ℚ} {balls : List (Region × ℚ)} {table : Table} {taskCount : ℕ}
    (h : validFarWithTasksB table taskCount (farTasks η balls table taskCount) = true) :
    table.ValidFar η balls := by
  rw [validFarWithTasksB, Bool.and_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h2 : Noperts.ParallelBool.allParB (validFarIxB η balls table.chart table.get table.size) table.size
      taskCount = true := h.2
  have := Noperts.ParallelBool.all_of_parB h2 i hi
  simpa only [validFarIxB, hi, ite_true, decide_eq_true_eq] using this

end Septopert.SolutionTree
