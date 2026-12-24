module

public import SeptopertM18.FarReduce
public import SeptopertM18.CellPrune
public import Pipeline.FarTree
public import Pipeline.StrictGlobalCertificate

@[expose] public section

/-!
# Solution trees for the fits far from the trivial poses, for a solid with the symmetry of a triangular pyramid

`Pipeline.FarTree` does this for solids without symmetry. Here the solid has the six symmetries that permute the coordinates. Its trivial poses are
those where the two copies differ by a symmetry, and every pose is reduced to a view in the chamber `InC3vViewDomain` and a relative rotation in the
cell `InC3vCell` (`SeptopertM18.exists_atlas_reduces`).

The trees depend on a list of balls. A ball (`Ball`) consists of a cone of views, given by linear inequalities, and a number `ρ2`. It stands for the poses
with the view in this cone and with `|w|² ≤ ρ2`, where `w` is the Cayley vector of the relative rotation. The claim of a tree is: if a shadow of the solid
fits within `η` into a shadow of the solid (`FitsWithin`; `η = 0` are the fits with contact), then the reduced pose is in chart 0 and in one of the balls.

The views of the chamber are first divided into the triangles of an array `codes` (`Covers`), which each solid may choose. The other rows split a box or a
triangle, or show that no pose of the cell is there (`outside`, `c3Prune`, `mirrorPrune`), or that no shadow fits (`global`, `mixed`), or that the box lies
in a ball (`near`). `exists_reduced_fit` is the result, for any solid with these symmetries.
-/

namespace Noperts.Pipeline.SymmetricFar
open SeptopertM18 (HasC3v exists_atlas_reduces InC3vCell InC3vViewDomain inC3vCell_smul c3Mat mirrorQMat)
open CayleyAtlas AtlasProjectiveView
open Noperts.Atlas.ProjectiveView
open Noperts.Pipeline.FarTree (insideBall sq_le_of_insideBall TriangleWithin outsideAtlas not_cayleyBounded_of_outsideAtlas viewVector_apply)

abbrev Interval := AtlasInterval ℚ
abbrev Triangle := AtlasProjectiveView.Triangle ℚ

/-- The view of a pose of the atlas. -/
noncomputable def poseView (p : AtlasPose ℝ) : Fin 3 → ℝ := fun k => rotRM_mat p.θ p.φ 0 2 k

/-- The relative rotation lies in the cell at the view. -/
def InCell (chart : ChartIndex) (p : AtlasPose ℝ) : Prop :=
  InC3vCell (poseView p) (chartMatrix chart * cayleyMatrix p.x p.y p.z)

inductive Region where
  | sphere
  | triangle (root : Fin 8) (value : Triangle)
deriving DecidableEq

def Region.Mem : Region → AtlasPose ℝ → Prop
  | .sphere, _ => True
  | .triangle root value, p => 1 ≤ viewScale root p ∧ InTriangle (toReal value) (normalizedView root p)

/-- The triangles `codes` cover the chamber of views. -/
def Covers (codes : Array (Fin 8 × Triangle)) : Prop :=
  ∀ p : AtlasPose ℝ, InC3vViewDomain (poseView p) → ∃ t : ℕ, ∃ root : Fin 8, ∃ tri, codes[t]? = some (root, tri) ∧
    1 ≤ viewScale root p ∧ InTriangle (toReal tri) (normalizedView root p)

/-! ### Balls -/

/-- The poses with `0 ≤ n · u` for the view `u` and each `n` in `cone`, and with `|w|² ≤ ρ2`. -/
structure Ball where
  cone : List (Fin 3 → ℚ)
  ρ2 : ℚ

/-- The view `u` lies in the cone of the ball. -/
def Ball.View (b : Ball) (u : Fin 3 → ℝ) : Prop := ∀ n ∈ b.cone, 0 ≤ ∑ k, (n k : ℝ) * u k

/-- The three corners of the triangle lie in the cone. -/
def Ball.HasTriangle (b : Ball) (triangle : Triangle) : Prop := ∀ n ∈ b.cone, ∀ i, 0 ≤ ∑ k, n k * triangle i k

@[reducible] instance (b : Ball) (triangle : Triangle) : Decidable (b.HasTriangle triangle) := by
  unfold Ball.HasTriangle
  infer_instance

theorem poseView_eq {root : Fin 8} {p : AtlasPose ℝ} (hs : 1 ≤ viewScale root p) (k : Fin 3) :
    poseView p k = viewScale root p * normalizedView root p k := by
  have h : viewScale root p ≠ 0 := by linarith
  rw [normalizedView, mul_div_cancel₀ _ h, viewVector_apply, poseView]

theorem Ball.HasTriangle.view {b : Ball} {triangle : Triangle} (h : b.HasTriangle triangle) {root : Fin 8} {p : AtlasPose ℝ}
    (hp : (Region.triangle root triangle).Mem p) : b.View (poseView p) := by
  intro n hn
  obtain ⟨hs, w, hw, -, e⟩ := hp
  have hc : ∀ i, (0 : ℝ) ≤ ∑ k, (n k : ℝ) * (triangle i k : ℝ) := fun i => by exact_mod_cast h n hn i
  have h1 : ∑ k, (n k : ℝ) * poseView p k = viewScale root p * ∑ i, w i * ∑ k, (n k : ℝ) * (triangle i k : ℝ) := by
    simp only [poseView_eq hs, e, affinePoint, toReal, Fin.sum_univ_three]
    ring
  rw [h1]
  exact mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hc i))

/-- The leaf number `cap` of the box and the triangle: the ball with this number exists, and it contains the box and the triangle. -/
def InBall (balls : List Ball) (interval : Interval) (triangle : Triangle) (cap : ℕ) : Prop :=
  ∃ b ∈ balls[cap]?, insideBall b.ρ2 interval ∧ b.HasTriangle triangle

@[reducible] instance (balls : List Ball) (interval : Interval) (triangle : Triangle) (cap : ℕ) :
    Decidable (InBall balls interval triangle cap) := by
  unfold InBall
  infer_instance

/-- The cell at a view that is given by a point of a triangle. -/
theorem inCell_of_region {p : AtlasPose ℝ} {chart : ChartIndex} {root : Fin 8} {T : Triangle} (hcell : InCell chart p)
    (hscale : 1 ≤ viewScale root p) {w : Fin 3 → ℝ} (hw : normalizedView root p = affinePoint (toReal T) w) :
    InC3vCell (SeptopertM18.MirrorPrune.viewOf T w) (chartMatrix chart * cayleyMatrix p.x p.y p.z) := by
  have hκ : viewScale root p ≠ 0 := by linarith
  apply inC3vCell_smul hκ
  have hview : viewScale root p • SeptopertM18.MirrorPrune.viewOf T w = poseView p := by
    funext k
    rw [poseView_eq hscale, hw]
    simp [SeptopertM18.MirrorPrune.viewOf, affinePoint, toReal]
  rw [hview]
  exact hcell

/-! ### Rows -/

section
variable [SolidModel]

inductive Row where
  /-- The root: child `t` gets the triangle number `t` of `codes`. -/
  | codeRoot (id : ℕ) (children : Array ℕ) (interval : Interval)
  | split (id lowerChild upperChild : ℕ) (coordinate : Fin 5) (interval : Interval) (region : Region)
  | splitAt (id lowerChild upperChild : ℕ) (coordinate : Fin 5) (cut : ℚ) (interval : Interval) (region : Region)
  | viewSplit (id : ℕ) (children : Fin 4 → ℕ) (interval : Interval) (root : Fin 8) (triangle : Triangle)
  | relax (id child : ℕ) (interval : Interval) (root : Fin 8) (triangle outer : Triangle)
  | outside (id : ℕ) (interval : Interval) (region : Region)
  | c3Prune (id : ℕ) (box : SeptopertM18.C3Prune.Box) (region : Region)
  | mirrorPrune (id : ℕ) (box : SeptopertM18.MirrorPrune.Box) (root : Fin 8)
  | near (id : ℕ) (interval : Interval) (root : Fin 8) (triangle : Triangle) (cap : ℕ)
  | global (id : ℕ) (box : AtlasProjectiveGlobalCertificate.Box)
  | mixed (id : ℕ) (box : AtlasProjectiveMixedGlobalCertificate.Box)
  /-- A row that is never valid. -/
  | bad (id : ℕ) (interval : Interval) (region : Region)

def Row.id : Row → ℕ
  | .codeRoot id .. | .split id .. | .splitAt id .. | .viewSplit id .. | .relax id .. | .outside id .. | .c3Prune id .. | .mirrorPrune id .. |
      .near id .. | .global id .. | .mixed id .. | .bad id .. => id

def Row.interval : Row → Interval
  | .codeRoot _ _ interval | .split _ _ _ _ interval _ | .splitAt _ _ _ _ _ interval _ | .viewSplit _ _ interval _ _ |
      .relax _ _ interval _ _ _ | .outside _ interval _ | .near _ interval _ _ _ | .bad _ interval _ => interval
  | .c3Prune _ box _ => box.interval
  | .mirrorPrune _ box _ => box.interval
  | .global _ box => box.interval
  | .mixed _ box => box.interval

def Row.region : Row → Region
  | .codeRoot .. => .sphere
  | .split _ _ _ _ _ region | .splitAt _ _ _ _ _ _ region | .outside _ _ region | .c3Prune _ _ region | .bad _ _ region => region
  | .viewSplit _ _ _ root triangle | .relax _ _ _ root triangle _ | .near _ _ root triangle _ => .triangle root triangle
  | .mirrorPrune _ box root => .triangle root box.triangle
  | .global _ box => .triangle box.root box.triangle
  | .mixed _ box => .triangle box.root box.triangle

/-- The check of a row. The children of a row come later in the table. -/
def Row.ValidAt (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Row → Prop
  | .codeRoot id children interval => children.size = codes.size ∧ ∀ t (h : t < children.size),
      id < children[t] ∧ children[t] < size ∧ (get children[t]).interval = interval ∧
      (get children[t]).region = .triangle (codes.getD t (0, rootTriangle 0)).1 (codes.getD t (0, rootTriangle 0)).2
  | .split id lowerChild upperChild coordinate interval region =>
      id < lowerChild ∧ id < upperChild ∧ lowerChild < size ∧ upperChild < size ∧
      (get lowerChild).interval = interval.lowerHalf coordinate ∧ (get upperChild).interval = interval.upperHalf coordinate ∧
      (get lowerChild).region = region ∧ (get upperChild).region = region
  | .splitAt id lowerChild upperChild coordinate cut interval region =>
      id < lowerChild ∧ id < upperChild ∧ lowerChild < size ∧ upperChild < size ∧
      (get lowerChild).interval = interval.lowerAt coordinate cut ∧ (get upperChild).interval = interval.upperAt coordinate cut ∧
      (get lowerChild).region = region ∧ (get upperChild).region = region
  | .viewSplit id children interval root triangle => ∀ child,
      id < children child ∧ children child < size ∧ (get (children child)).interval = interval ∧
      (get (children child)).region = .triangle root (Noperts.Atlas.ProjectiveView.split triangle child)
  | .relax id child interval root triangle outer =>
      id < child ∧ child < size ∧ (get child).interval = interval ∧ (get child).region = .triangle root outer ∧ TriangleWithin outer triangle
  | .outside _ interval _ => outsideAtlas interval
  | .c3Prune _ box _ => box.chart = chart ∧ box.Valid
  | .mirrorPrune _ box _ => box.chart = chart ∧ box.Valid
  | .near _ interval _ triangle cap => chart = 0 ∧ InBall balls interval triangle cap
  | .global _ box => box.chart = chart ∧ box.ValidBy η
  | .mixed _ box => box.chart = chart ∧ box.ValidBy η
  | .bad .. => False

@[reducible] instance (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ)
    (row : Row) : Decidable (row.ValidAt η codes balls chart get size) := by
  cases row <;> simp only [Row.ValidAt] <;> infer_instance

def RowsValid (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Prop :=
  ∀ i < size, (get i).id = i ∧ (get i).ValidAt η codes balls chart get size

/-- The claim of a row: all fits in the region are in chart 0 and in one of the balls. -/
def FitsOnlyNear (P : CyclicModel) (η : ℚ) (balls : List Ball) (chart : ChartIndex) (interval : Interval) (region : Region) : Prop :=
  ∀ p ∈ interval.toReal, p.CayleyBounded → InCell chart p → InC3vViewDomain (poseView p) → region.Mem p →
    ∀ offset : ℝ², FitsWithin η (p.matrixPoseWithOffset chart offset) P.polyhedron.hull →
      chart = 0 ∧ ∃ b ∈ balls, b.View (poseView p) ∧ p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ b.ρ2

/-- In a table of valid rows, every row makes a true claim. -/
theorem fitsOnlyNear_of_rows (P : CyclicModel) {η : ℚ} {codes : Array (Fin 8 × Triangle)} {balls : List Ball} (hη : 0 ≤ η)
    (hcodes : Covers codes) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) (rowsValid : RowsValid η codes balls chart get size)
    (i : ℕ) (hi : i < size) : FitsOnlyNear P η balls chart (get i).interval (get i).region := by
  obtain ⟨hid, hvalid⟩ := rowsValid i hi
  generalize hrow : get i = row at hid hvalid ⊢
  cases row with
  | bad => exact hvalid.elim
  | global id box =>
      intro p hp hbounded _ _ hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      exact (box.not_fitsWithin hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | mixed id box =>
      intro p hp hbounded _ _ hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      exact (box.not_fitsWithin hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | near id interval root triangle cap =>
      intro p hp _ _ _ hregion _ _
      obtain ⟨hc, b, hb, hin, hreg⟩ := hvalid
      exact ⟨hc, b, List.mem_of_getElem? hb, hreg.view hregion, sq_le_of_insideBall hin hp⟩
  | codeRoot id children interval =>
      intro p hp hbounded hcell hdom _ offset hfit
      obtain ⟨t, root, tri, hget, hin⟩ := hcodes p hdom
      obtain ⟨htlt, htri⟩ := Array.getElem?_eq_some_iff.mp hget
      obtain ⟨hsize, hall⟩ := hvalid
      have ht : t < children.size := hsize ▸ htlt
      obtain ⟨hforward, hchildSize, hchildInterval, hchildRegion⟩ := hall t ht
      have hchild := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid children[t] hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      have hgetD : codes.getD t (0, rootTriangle 0) = (root, tri) := by
        simp [Array.getD, htlt, htri]
      rw [hgetD] at hchild
      exact hchild p hp hbounded hcell hdom hin offset hfit
  | split id lowerChild upperChild coordinate interval region =>
      obtain ⟨hlower, hupper, hlowerSize, hupperSize, hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid upperChild hupperSize
      rw [hlowerInterval, hlowerRegion] at h1
      rw [hupperInterval, hupperRegion] at h2
      intro p hp
      rcases AtlasInterval.mem_imp_mem_lowerHalf_or_upperHalf coordinate hp with h | h
      · exact h1 p h
      · exact h2 p h
  | splitAt id lowerChild upperChild coordinate cut interval region =>
      obtain ⟨hlower, hupper, hlowerSize, hupperSize, hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid upperChild hupperSize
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
      have hchild := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid (children child) hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded hcell hdom ⟨hregion.1, hchildMem⟩ offset hfit
  | relax id child interval root triangle outer =>
      intro p hp hbounded hcell hdom hregion offset hfit
      obtain ⟨hforward, hchildSize, hchildInterval, hchildRegion, hwithin⟩ := hvalid
      have hchild := fitsOnlyNear_of_rows P hη hcodes chart get size rowsValid child hchildSize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded hcell hdom ⟨hregion.1, hwithin.inTriangle hregion.2⟩ offset hfit
  | outside id interval region =>
      intro p hp hbounded
      exact (not_cayleyBounded_of_outsideAtlas hvalid hp hbounded).elim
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
      exact (box.valid_imp_not_inCell hbox hp w hw0 (by rw [hw1]; norm_num) (inCell_of_region hcell hregion.1 hw)).elim
termination_by size - i
decreasing_by
  all_goals
    have : id = i := by simpa [Row.id, hrow] using hid
    omega

/-! ### Tables -/

/-- The rows of one chart. -/
structure Table where
  chart : ChartIndex
  get : ℕ → Row
  size : ℕ

/-- Row 0 covers the whole chart. -/
def Table.RootValid (table : Table) : Prop :=
  0 < table.size ∧ (table.get 0).interval = AtlasPose.rootInterval ℚ ∧ (table.get 0).region = .sphere

@[reducible] instance (table : Table) : Decidable table.RootValid := by
  unfold Table.RootValid
  infer_instance

def Table.Valid (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (table : Table) : Prop :=
  table.RootValid ∧ RowsValid η codes balls table.chart table.get table.size

/-- There are four valid tables, one for each chart. -/
def FarTablesValid (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) : Prop :=
  ∀ chart : ChartIndex, ∃ table : Table, table.chart = chart ∧ table.Valid η codes balls

/-- **The reduction of a fit**, given valid tables, for a solid `S` with the symmetries: let a shadow of `S` fit within `η` into a shadow of `S`. Then there is
an equivalent fit `q` whose view lies in the chamber, whose relative rotation lies in the cell at that view and has a Cayley vector `w`, and that lies in one
of the balls. Equivalent means here: if `q` is close to a trivial pose, so is `p`, with the same bound `κ`. With `κ = 0`: if `q` is a trivial pose, so
is `p`. -/
theorem exists_reduced_fit (P : CyclicModel) {S V : Set ℝ³} (hS : P.polyhedron.hull = S) (hc : ∀ k, (c3Mat k).toEuclideanLin '' S = S)
    (hm : ∀ i, (fun v => -((mirrorQMat i).toEuclideanLin v)) '' S = S) (hV : HasC3v V) {η : ℚ} {codes : Array (Fin 8 × Triangle)}
    {balls : List Ball} (hη : 0 ≤ η) (hcodes : Covers codes) (htables : FarTablesValid η codes balls) (κ : ℝ) (p : MatrixPose)
    (hfit : FitsWithin η p S) :
    ∃ (q : MatrixPose) (w : Fin 3 → ℝ), FitsWithin η q S ∧ InC3vViewDomain q.view ∧
      InC3vCell q.view q.relativeRotation ∧ q.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2) ∧
      (∃ b ∈ balls, b.View q.view ∧ w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 ≤ (b.ρ2 : ℝ)) ∧
      (NearTrivial V κ q.innerRot.val q.outerRot.val → NearTrivial V κ p.innerRot.val p.outerRot.val) := by
  subst hS
  obtain ⟨chart, q, offset, hq, hbounded, hdom, hcell, hfits, hnear⟩ := exists_atlas_reduces (η := η) (κ := κ) hc hm hV p
  obtain ⟨table, hchart, ⟨hsize, hinterval, hregion⟩, hrows⟩ := htables chart
  have h := fitsOnlyNear_of_rows P hη hcodes table.chart table.get table.size hrows 0 hsize
  rw [hinterval, hregion, hchart] at h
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
  refine ⟨q.matrixPoseWithOffset 0 offset, ![q.x, q.y, q.z], hfits hfit, hdom, ?_, hrel, ⟨b, hb, hview, hw⟩, hnear⟩
  rw [hrel]
  exact hcell

/-! ### The check, in parallel tasks -/

def validIxB (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (table : Table) (i : ℕ) : Bool :=
  if i < table.size then decide ((table.get i).id = i ∧ (table.get i).ValidAt η codes balls table.chart table.get table.size) else true

/-- The row tasks. -/
def rowTasks (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball) (table : Table) (taskCount : ℕ) : List (Task Bool) :=
  Noperts.ParallelBool.chunkTasks (validIxB η codes balls table) taskCount (table.size / taskCount + 1)

def validWithTasksB (table : Table) (taskCount : ℕ) (tasks : List (Task Bool)) : Bool :=
  decide table.RootValid && Noperts.ParallelBool.allWithTasksB table.size taskCount (table.size / taskCount + 1) tasks

theorem Table.Valid.of_withTasksB {η : ℚ} {codes : Array (Fin 8 × Triangle)} {balls : List Ball} {table : Table} {taskCount : ℕ}
    (h : validWithTasksB table taskCount (rowTasks η codes balls table taskCount) = true) : table.Valid η codes balls := by
  rw [validWithTasksB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h2 : Noperts.ParallelBool.allParB (validIxB η codes balls table) table.size taskCount = true := h.2
  have := Noperts.ParallelBool.all_of_parB h2 i hi
  simpa only [validIxB, hi, ite_true, decide_eq_true_eq] using this

/-- Check one chart, given a program that reads its table. The result is a proof that it has a valid table. -/
def checkChart (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball)
    (load : (chart : ChartIndex) → IO {table : Table // table.chart = chart}) (chart : ChartIndex) :
    IO (PLift (∃ table : Table, table.chart = chart ∧ table.Valid η codes balls)) := do
  let table ← load chart
  let taskCount := 256
  let tasks := rowTasks η codes balls table.1 taskCount
  let start ← IO.monoMsNow
  let chunk := table.1.size / taskCount + 1
  for (task, k) in tasks.zipIdx do
    unless (← IO.wait task) do
      throw (IO.userError s!"chart {chart} is not valid in the rows [{k * chunk}, {min table.1.size ((k + 1) * chunk)})")
    if (k + 1) % 32 = 0 then
      IO.println s!"chart {chart}: {min table.1.size ((k + 1) * chunk)}/{table.1.size} rows ({((← IO.monoMsNow) - start) / 1000} s)"
      (← IO.getStdout).flush
  if h : validWithTasksB table.1 taskCount tasks = true then
    pure ⟨⟨table.1, table.2, Table.Valid.of_withTasksB h⟩⟩
  else
    throw (IO.userError s!"chart {chart} is not valid")

/-- Check all four charts. The result is a proof of `FarTablesValid`. -/
def checkFarTables (η : ℚ) (codes : Array (Fin 8 × Triangle)) (balls : List Ball)
    (load : (chart : ChartIndex) → IO {table : Table // table.chart = chart}) : IO (PLift (FarTablesValid η codes balls)) := do
  let v0 ← checkChart η codes balls load 0
  let v1 ← checkChart η codes balls load 1
  let v2 ← checkChart η codes balls load 2
  let v3 ← checkChart η codes balls load 3
  pure ⟨fun chart => by
    fin_cases chart
    exacts [v0.down, v1.down, v2.down, v3.down]⟩

end

end Noperts.Pipeline.SymmetricFar
