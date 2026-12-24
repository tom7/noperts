module

public import SeptopertM18.SolutionTree
public import SeptopertM18.FarReduce
public import SeptopertM18.IsNotRupert
public import Pipeline.StrictGlobalCertificate

@[expose] public section

/-!
# Solution trees for the fits far from the trivial poses

The rows are those of `SolutionTree`, read with a stronger check (`Row.ValidFarAt`). The claim of a tree is: If a
shadow of the solid fits within `η` into a shadow of the solid (`FitsWithin`; `η = 0` are the fits with contact), then the
reduced pose is in chart 0, and its Cayley vector `w` has `|w|² ≤ ρ2`.

- The splits, `codeRoot`, `regionRelax`, and the three prunes say nothing about shadows. Their checks are the old
  ones.
- The global leaves are checked with `<` and with the allowance `η` (`Box.ValidBy`).
- `capLeaf` only says that the box is in chart 0 inside the ball `|w|² ≤ ρ2` (`insideBall`). There is no cap
  certificate, and its index is ignored.
- The leaves near the identity (tubes, local leaves) and the edge leaves are not allowed.

So the trees need no tubes and no caps, and `nearTrivial_of_valid_tables` has no other hypothesis than their validity.
-/

namespace SeptopertM18.SolutionTree
open Noperts

open Noperts.Pipeline
open CayleyAtlas AtlasProjectiveView
open Noperts.Atlas.ProjectiveView

/-- All fits in the region are near the identity. -/
def FitsOnlyNear (η ρ2 : ℚ) (chart : ChartIndex) (interval : Interval) (region : Region) : Prop :=
  ∀ p ∈ interval.toReal, p.CayleyBounded → InCell chart p → InDomain p → region.Mem p →
    ∀ offset : ℝ², FitsWithin η (p.matrixPoseWithOffset chart offset) solid →
      chart = 0 ∧ p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ ρ2

/-- The box lies in the ball `|w|² ≤ ρ2`. -/
def insideBall (ρ2 : ℚ) (interval : Interval) : Prop :=
  max (interval.min.x ^ 2) (interval.max.x ^ 2) + max (interval.min.y ^ 2) (interval.max.y ^ 2) +
    max (interval.min.z ^ 2) (interval.max.z ^ 2) ≤ ρ2

@[reducible] instance (ρ2 : ℚ) (interval : Interval) : Decidable (insideBall ρ2 interval) := by
  unfold insideBall
  infer_instance

private theorem sq_le_max {lo hi : ℚ} {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    x ^ 2 ≤ (max (lo ^ 2) (hi ^ 2) : ℚ) := by
  push_cast
  rcases le_total 0 x with h | h
  · exact le_max_of_le_right (by nlinarith [hx.2])
  · exact le_max_of_le_left (by nlinarith [hx.1])

theorem sq_le_of_insideBall {ρ2 : ℚ} {interval : Interval} (h : insideBall ρ2 interval) {p : AtlasPose ℝ}
    (hp : p ∈ interval.toReal) : p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ ρ2 := by
  have hmem := AtlasInterval.mem_toReal_iff.mp hp
  have hx := sq_le_max (hmem 2)
  have hy := sq_le_max (hmem 3)
  have hz := sq_le_max (hmem 4)
  have h' : ((max (interval.min.x ^ 2) (interval.max.x ^ 2) : ℚ) : ℝ) +
      (max (interval.min.y ^ 2) (interval.max.y ^ 2) : ℚ) +
      (max (interval.min.z ^ 2) (interval.max.z ^ 2) : ℚ) ≤ ρ2 := by exact_mod_cast h
  exact (add_le_add (add_le_add hx hy) hz).trans h'

private theorem sq_minAbsBound_le {lo hi : ℚ} {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) :
    ((minAbsBound lo hi : ℚ) : ℝ) ^ 2 ≤ x ^ 2 := by
  unfold minAbsBound
  split_ifs with h
  · simpa using sq_nonneg x
  · have hle : ((min |lo| |hi| : ℚ) : ℝ) ≤ |x| := by
      push_cast
      by_cases h0 : lo ≤ 0
      · have h1 : (hi : ℝ) < 0 := by exact_mod_cast lt_of_not_ge fun h1 => h ⟨h0, h1⟩
        refine (min_le_right _ _).trans ?_
        rw [abs_of_neg h1, abs_of_neg (hx.2.trans_lt h1)]
        linarith [hx.2]
      · have h1 : (0 : ℝ) < lo := by exact_mod_cast lt_of_not_ge h0
        refine (min_le_left _ _).trans ?_
        rw [abs_of_pos h1, abs_of_pos (h1.trans_le hx.1)]
        exact hx.1
    rw [← sq_abs x]
    refine pow_le_pow_left₀ ?_ hle 2
    push_cast
    positivity

theorem not_cayleyBounded_of_outsideCayleyBall {interval : Interval} (h : interval.outsideCayleyBall)
    {p : AtlasPose ℝ} (hp : p ∈ interval.toReal) : ¬ p.CayleyBounded := by
  intro hb
  have hmem := AtlasInterval.mem_toReal_iff.mp hp
  have hx : ((minAbsBound interval.min.x interval.max.x : ℚ) : ℝ) ^ 2 ≤ p.x ^ 2 :=
    sq_minAbsBound_le (hmem 2)
  have hy : ((minAbsBound interval.min.y interval.max.y : ℚ) : ℝ) ^ 2 ≤ p.y ^ 2 :=
    sq_minAbsBound_le (hmem 3)
  have hz : ((minAbsBound interval.min.z interval.max.z : ℚ) : ℝ) ^ 2 ≤ p.z ^ 2 :=
    sq_minAbsBound_le (hmem 4)
  have hout : (3 : ℝ) < ((minAbsBound interval.min.x interval.max.x : ℚ) : ℝ) ^ 2 +
      ((minAbsBound interval.min.y interval.max.y : ℚ) : ℝ) ^ 2 +
      ((minAbsBound interval.min.z interval.max.z : ℚ) : ℝ) ^ 2 := by exact_mod_cast h
  have h3 := add_le_add (add_le_add hx hy) hz
  unfold AtlasPose.CayleyBounded at hb
  exact absurd (hout.trans_le h3) (not_lt.mpr (by linarith))

/-- The check of a row in a far tree. -/
def Row.ValidFarAt (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Row → Prop
  | .projectiveGlobal _ box => box.chart = chart ∧ box.ValidBy η
  | .projectiveMixedGlobal _ box => box.chart = chart ∧ box.ValidBy η
  | .capLeaf _ interval _ _ _ => chart = 0 ∧ insideBall ρ2 interval
  | .projective .. | .symmetryLocal .. | .projectiveLocal .. | .symmetryTube .. => False
  | .cayleySplit id l u c i r => (Row.cayleySplit id l u c i r).ValidAt chart get size #[]
  | .viewSplit id c i r t => (Row.viewSplit id c i r t).ValidAt chart get size #[]
  | .codeRoot id c i => (Row.codeRoot id c i).ValidAt chart get size #[]
  | .radiusPrune id i r => (Row.radiusPrune id i r).ValidAt chart get size #[]
  | .c3Prune id b r => (Row.c3Prune id b r).ValidAt chart get size #[]
  | .regionRelax id c i r t o => (Row.regionRelax id c i r t o).ValidAt chart get size #[]
  | .cayleySplitAt id l u c t i r => (Row.cayleySplitAt id l u c t i r).ValidAt chart get size #[]
  | .mirrorPrune id b r => (Row.mirrorPrune id b r).ValidAt chart get size #[]

@[reducible] instance (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) (row : Row) :
    Decidable (row.ValidFarAt η ρ2 chart get size) := by
  cases row <;> simp only [Row.ValidFarAt] <;> infer_instance

def RowsValidFarAt (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Prop :=
  ∀ i < size, (get i).id = i ∧ (get i).ValidFarAt η ρ2 chart get size

theorem fitsOnlyNear_of_rows {η ρ2 : ℚ} (hη : 0 ≤ η) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ)
    (rowsValid : RowsValidFarAt η ρ2 chart get size) (i : ℕ) (hi : i < size) :
    FitsOnlyNear η ρ2 chart (get i).interval (get i).region := by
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
      intro p hp _ _ _ _ _ _
      exact ⟨hvalid.1, sq_le_of_insideBall hvalid.2 hp⟩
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
def Table.ValidFar (η ρ2 : ℚ) (table : Table) : Prop :=
  tableRootB table = true ∧ RowsValidFarAt η ρ2 table.chart table.get table.size

/-! ### The points and their symmetries -/

theorem hasC3v_vertices : HasC3v (Set.range fun i : Fin 7 => toR3 (vertexQ i)) where
  c3 k := ⟨(c3Mat_mem k).1, by rintro _ ⟨i, rfl⟩; exact ⟨c3Perm k i, (c3Mat_vertex k i).symm⟩⟩
  mirror i := by
    refine ⟨?_, by rintro _ ⟨a, rfl⟩; exact ⟨mirrorPerm i a, (mirrorMat_vertex i a).symm⟩⟩
    have h := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (mirrorQMat_mem i).1
    refine (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mpr ?_
    simpa [mirrorQMat] using h

/-- **The reduction of a fit**, given four valid far trees: Let a shadow of the solid fit within `η` into a shadow of the
solid. Then there is an equivalent fit `q` whose view lies in the C3v view domain, and whose relative rotation lies in the C3v
cell at that view and has a Cayley vector `w` with `|w|² ≤ ρ2`. Equivalent means here: If `q` is close to a trivial pose, so
is `p`, with the same bound `κ`. With `κ = 0`: If `q` is a trivial pose, so is `p`. -/
theorem exists_reduced_fit_of_valid_tables {η ρ2 : ℚ} (hη : 0 ≤ η) (table : ChartIndex → Table)
    (hchart : ∀ chart, (table chart).chart = chart) (hvalid : ∀ chart, (table chart).ValidFar η ρ2)
    (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin η p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin η q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (ρ2 : ℝ) ∧
      (NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ q.innerRot.val q.outerRot.val →
        NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨chart, q, offset, hq, hbounded, hdom, hcell, hfits, hnear⟩ :=
    exists_atlas_reduces (η := η) (κ := κ) solid_c3 solid_mirror hasC3v_vertices p
  obtain ⟨hroot, hrows⟩ := hvalid chart
  simp only [tableRootB, decide_eq_true_eq] at hroot
  obtain ⟨hsize, hinterval, hregion⟩ := hroot
  have h := fitsOnlyNear_of_rows hη (table chart).chart (table chart).get (table chart).size hrows 0 hsize
  rw [hinterval, hregion, hchart chart] at h
  obtain ⟨hc, hw⟩ := h q (by rw [AtlasInterval.rootInterval_toReal]; exact hq) hbounded hcell hdom trivial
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
  refine ⟨q.matrixPoseWithOffset 0 offset, ![q.x, q.y, q.z], hfits hfit, hdom, ?_, hrel, hw, hnear⟩
  rw [hrel]
  exact hcell

/-- **All fits of the solid are near its trivial poses**, given four valid far trees: In every pose in which
a shadow of the solid fits within `η` into a shadow of the solid, the inner rotation is close to a trivial pose over the
outer rotation. The bound is the chord of the angle `2 arctan √ρ2`. -/
theorem nearTrivial_of_valid_tables {η ρ2 : ℚ} (hη : 0 ≤ η) (table : ChartIndex → Table)
    (hchart : ∀ chart, (table chart).chart = chart) (hvalid : ∀ chart, (table chart).ValidFar η ρ2)
    {κ : ℝ} (hκ : 4 * (ρ2 : ℝ) ≤ κ * (1 + ρ2)) (p : MatrixPose) (hfit : FitsWithin η p solid) :
    NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val := by
  obtain ⟨q, w, -, -, -, hrel, hw, hnear⟩ := exists_reduced_fit_of_valid_tables hη table hchart hvalid κ p hfit
  refine hnear ?_
  rw [← Noperts.Atlas.MatrixPose.outer_mul_relativeRotation q, hrel]
  exact nearTrivial_mul q.outerRot.property.1 (sqNormLe_cayley_sub_one hw hκ)

/-- A far tree for a ball is one for every larger ball. -/
theorem Table.ValidFar.mono {η ρ2 ρ2' : ℚ} {table : Table} (h : table.ValidFar η ρ2) (hρ : ρ2 ≤ ρ2') :
    table.ValidFar η ρ2' := by
  refine ⟨h.1, fun i hi => ⟨(h.2 i hi).1, ?_⟩⟩
  have h' := (h.2 i hi).2
  generalize table.get i = row at h' ⊢
  cases row with
  | capLeaf => exact ⟨h'.1, le_trans h'.2 hρ⟩
  | _ => exact h'

/-- There are four valid far trees, one for each chart, for the ball of radius `ρ` (and the allowance 0: fits with
contact). The program `checkSeptopertM18Far` checks this for `ρ = 1/200`. -/
def FarTablesValid (ρ : ℚ) : Prop :=
  ∃ table : ChartIndex → Table, (∀ chart, (table chart).chart = chart) ∧
    ∀ chart, (table chart).ValidFar 0 (ρ ^ 2)

/-- Far trees for a ball are far trees for every larger ball. -/
theorem FarTablesValid.mono {ρ ρ' : ℚ} (h : FarTablesValid ρ) (h0 : 0 ≤ ρ) (hρ : ρ ≤ ρ') : FarTablesValid ρ' := by
  obtain ⟨table, hchart, hvalid⟩ := h
  exact ⟨table, hchart, fun chart => (hvalid chart).mono (pow_le_pow_left₀ h0 hρ 2)⟩

/-- `exists_reduced_fit_of_valid_tables` for the fits with contact. -/
theorem exists_reduced_fit {ρ : ℚ} (h : FarTablesValid ρ) (κ : ℝ) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin 0 q solid ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (ρ : ℝ) ^ 2 ∧
      (NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ q.innerRot.val q.outerRot.val →
        NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) κ p.innerRot.val p.outerRot.val) := by
  obtain ⟨table, hchart, hvalid⟩ := h
  simpa using exists_reduced_fit_of_valid_tables le_rfl table hchart hvalid κ p (by simpa using hfit)

/-- Four valid far trees put all fits with contact within the operator norm `2 ρ / √(1 + ρ²)` of the trivial poses. -/
theorem nearTrivial_of_farTablesValid {ρ : ℚ} (h : FarTablesValid ρ) (p : MatrixPose) (hfit : FitsWithin 0 p solid) :
    NearTrivial (Set.range fun i : Fin 7 => toR3 (vertexQ i)) (4 * (ρ : ℝ) ^ 2 / (1 + (ρ : ℝ) ^ 2))
      p.innerRot.val p.outerRot.val := by
  obtain ⟨table, hchart, hvalid⟩ := h
  refine nearTrivial_of_valid_tables le_rfl table hchart hvalid (le_of_eq ?_) p (by simpa using hfit)
  have : (1 : ℝ) + (ρ : ℝ) ^ 2 ≠ 0 := by positivity
  push_cast
  field_simp

/-! ### Parallel executable checker -/

def validFarIxB (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size i : ℕ) : Bool :=
  if i < size then decide ((get i).id = i ∧ (get i).ValidFarAt η ρ2 chart get size) else true

/-- The native row tasks. -/
def farTasks (η ρ2 : ℚ) (table : Table) (taskCount : ℕ) : List (Task Bool) :=
  Noperts.ParallelBool.chunkTasks (validFarIxB η ρ2 table.chart table.get table.size) taskCount
    (table.size / taskCount + 1)

def validFarWithTasksB (table : Table) (taskCount : ℕ) (tasks : List (Task Bool)) : Bool :=
  tableRootB table &&
    Noperts.ParallelBool.allWithTasksB table.size taskCount (table.size / taskCount + 1) tasks

theorem Table.ValidFar.of_withTasksB {η ρ2 : ℚ} {table : Table} {taskCount : ℕ}
    (h : validFarWithTasksB table taskCount (farTasks η ρ2 table taskCount) = true) :
    table.ValidFar η ρ2 := by
  rw [validFarWithTasksB, Bool.and_eq_true] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h2 : Noperts.ParallelBool.allParB (validFarIxB η ρ2 table.chart table.get table.size) table.size
      taskCount = true := h.2
  have := Noperts.ParallelBool.all_of_parB h2 i hi
  simpa only [validFarIxB, hi, ite_true, decide_eq_true_eq] using this

end SeptopertM18.SolutionTree
