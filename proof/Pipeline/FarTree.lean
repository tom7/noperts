module

public import Pipeline.StrictGlobalCertificate
public import Atlas.Tightening
public import ParallelBool

@[expose] public section

/-!
# Solution trees for the fits far from the identity, for a solid without symmetry

A shadow of a solid always fits into the same shadow of the solid. For a solid without symmetry we want to know that this is the only
way, and here is the far part of such a statement: If a shadow fits within `η` into a shadow (`FitsWithin`; `η = 0` are the
fits with contact), then the relative rotation of the two copies has a Cayley vector `w` with `|w|² ≤ ρ2`, that is, its
angle is at most `2 arctan √ρ2` (`exists_cayley_of_farTablesValid`). The hypothesis is that four tables of rows, one for each chart
of the Cayley atlas, pass a decidable check (`Table.Valid`).

Any `SolidModel` will do, and any polyhedron close to it (`CyclicModel`). Symmetries of the model are not used, so for a solid with a
rotational symmetry no valid tables exist.

The reduction. The screen can be turned (`rotateBy`) and the view can be reversed (`viewAntipode`), and neither changes the
relative rotation. So the outer rotation is `rotRM_mat θ φ 0`, and the view, its third row, has a first coordinate `≥ 0`: It lies in
one of four octants of the sphere (`exists_far_atlas_pose`).

The rows. A row makes its claim (`FitsOnlyNear`) for the poses of an interval and a region of views:

- `viewRoot` is the root: all poses of the chart. Its four children are the four octants;
- `split` halves one coordinate, `viewSplit` cuts the triangle of views into four, and `relax` goes over to a larger triangle;
- `viewCut` cuts the triangle of views in two, from a corner to a rational point of the opposite side. Two such cuts divide a
  triangle along a line, for instance along the plane of a face, where the outline of the shadow changes;
- `outside` is a box with `|w|² > 3`. No pose of the atlas is there;
- `near` is a box in chart 0 inside the ball `|w|² ≤ ρ2`;
- `global` and `mixed` are the strict certificate leaves (`Box.ValidBy`): No shadow fits.
-/

namespace Noperts.Pipeline.FarTree

open CayleyAtlas AtlasProjectiveView AtlasEdgeCertificate
open Noperts.Atlas.ProjectiveView
open Real

abbrev Interval := AtlasInterval ℚ
abbrev Triangle := AtlasProjectiveView.Triangle ℚ

/-! ### The reduction -/

/-- All views with outer angles in `(-π, π] × [0, π]`, and the cube of Cayley vectors. -/
def rootInterval : Interval :=
  NonemptyInterval.mk ⟨⟨-4, 0, -1, -1, -1⟩, ⟨4, 4, 1, 1, 1⟩⟩ (by rw [AtlasPose.le_iff]; norm_num)

/-- The four octants of views with a first coordinate `≥ 0` are the projective roots 0 to 3. -/
def octant (t : Fin 4) : Fin 8 := t.castLE (by norm_num)

theorem viewVector_apply (p : AtlasPose ℝ) (k : Fin 3) : viewVector p k = rotRM_mat p.θ p.φ 0 2 k := by
  fin_cases k <;> simp [viewVector, rotRM_mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem exists_octant {p : AtlasPose ℝ} (h0 : 0 ≤ viewVector p 0) :
    ∃ t : Fin 4, 1 ≤ viewScale (octant t) p ∧
      InTriangle (toReal (rootTriangle (octant t))) (normalizedView (octant t) p) := by
  suffices h : ∃ t : Fin 4, ∀ c, 0 ≤ (rootSign (octant t) c : ℝ) * viewVector p c by
    obtain ⟨t, ht⟩ := h
    exact ⟨t, one_le_viewScale_of_sign ht, normalizedView_mem_root_of_sign ht⟩
  rcases le_total 0 (viewVector p 1) with h1 | h1 <;> rcases le_total 0 (viewVector p 2) with h2 | h2
  · exact ⟨0, fun c => by fin_cases c <;> simpa [octant, rootSign]⟩
  · exact ⟨1, fun c => by fin_cases c <;> simpa [octant, rootSign]⟩
  · exact ⟨2, fun c => by fin_cases c <;> simpa [octant, rootSign]⟩
  · exact ⟨3, fun c => by fin_cases c <;> simpa [octant, rootSign]⟩

theorem relativeRotation_mul_left (A : SO3) (p : MatrixPose) (o : ℝ²) :
    (MatrixPose.mk (A * p.innerRot) (A * p.outerRot) o).relativeRotation = p.relativeRotation := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp A.property.1
  show (A.val * p.outerRot.val).transpose * (A.val * p.innerRot.val) = p.outerRot.val.transpose * p.innerRot.val
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.val.transpose, h, Matrix.one_mul]

theorem rotateBy_relativeRotation (p : MatrixPose) (δ : ℝ) :
    (p.rotateBy δ).relativeRotation = p.relativeRotation :=
  relativeRotation_mul_left ⟨Rz_mat δ, MatrixPose.Rz_mat_mem_SO3 δ⟩ p _

theorem viewAntipode_relativeRotation (p : MatrixPose) :
    p.viewAntipode.relativeRotation = p.relativeRotation :=
  relativeRotation_mul_left MatrixPose.viewAntipodeRotation p _

theorem viewAntipode_view (p : MatrixPose) (k : Fin 3) :
    p.viewAntipode.outerRot.val 2 k = -p.outerRot.val 2 k := by
  show (Rx_mat π * p.outerRot.val) 2 k = _
  simp [Rx_mat, Matrix.mul_apply, Fin.sum_univ_three]

theorem rotateBy_view (p : MatrixPose) (δ : ℝ) (k : Fin 3) :
    (p.rotateBy δ).outerRot.val 2 k = p.outerRot.val 2 k := by
  show (Rz_mat δ * p.outerRot.val) 2 k = _
  simp [Rz_mat, Matrix.mul_apply, Fin.sum_univ_three]

/-- Every pose has the same fits and the same relative rotation as a pose of the atlas whose view has a first coordinate
`≥ 0`. -/
theorem exists_far_atlas_pose (S : Set ℝ³) (η : ℝ) (p : MatrixPose) :
    ∃ chart : ChartIndex, ∃ q : AtlasPose ℝ, ∃ offset : ℝ²,
      q ∈ rootInterval.toReal ∧ q.CayleyBounded ∧ 0 ≤ viewVector q 0 ∧
      p.relativeRotation = chartMatrix chart * cayleyMatrix q.x q.y q.z ∧
      (FitsWithin η p S → FitsWithin η (q.matrixPoseWithOffset chart offset) S) := by
  -- Reverse the view if necessary.
  obtain ⟨p1, hview, hrel, hfit⟩ : ∃ p1 : MatrixPose, 0 ≤ p1.outerRot.val 2 0 ∧
      p1.relativeRotation = p.relativeRotation ∧ (FitsWithin η p S → FitsWithin η p1 S) := by
    rcases le_total 0 (p.outerRot.val 2 0) with h | h
    · exact ⟨p, h, rfl, id⟩
    · exact ⟨p.viewAntipode, by rw [viewAntipode_view]; linarith, viewAntipode_relativeRotation p,
        (fitsWithin_viewAntipode_iff p S).mpr⟩
  -- Turn the screen.
  obtain ⟨θ, φ, α, hθ, hφ, -, hM⟩ :=
    Noperts.Atlas.SO3_to_bounded_rotRM_params p1.outerRot.val p1.outerRot.property
  have hout : (p1.rotateBy (-α)).outerRot.val = rotRM_mat θ φ 0 := by
    show Rz_mat (-α) * p1.outerRot.val = _
    rw [hM]
    simp only [rotRM_mat, ← Matrix.mul_assoc, Bounding.Rz_mat_mul_Rz_mat]
    congr 3
    ring
  have hview2 := rotateBy_view p1 (-α) 0
  have hrel2 := rotateBy_relativeRotation p1 (-α)
  have hfit2 := (fitsWithin_rotateBy_iff (η := η) p1 (-α) S).mpr
  generalize p1.rotateBy (-α) = p2 at hout hview2 hrel2 hfit2
  -- The chart.
  obtain ⟨chart, x, hx, y, hy, z, hz, hradius, hrelative⟩ :=
    exists_bounded_chart_cayley p2.relativeRotation (Noperts.Atlas.MatrixPose.relativeRotation_mem_SO3 p2)
  refine ⟨chart, ⟨θ, φ, x, y, z⟩, p2.innerOffset, ?_, hradius, ?_, by rw [← hrel, ← hrel2, hrelative], ?_⟩
  · have hπ := pi_le_four
    rw [NonemptyInterval.mem_def, AtlasPose.le_iff, AtlasPose.le_iff]
    simp only [rootInterval, AtlasInterval.toReal, AtlasPose.toReal]
    push_cast
    exact ⟨⟨by linarith [hθ.1], hφ.1, hx.1, hy.1, hz.1⟩, ⟨by linarith [hθ.2], by linarith [hφ.2], hx.2, hy.2, hz.2⟩⟩
  · rw [viewVector_apply, ← hout, hview2]
    exact hview
  · intro h
    have e : (AtlasPose.mk θ φ x y z).matrixPoseWithOffset chart p2.innerOffset = p2 := by
      obtain ⟨⟨Ri, hRi⟩, ⟨Ro, hRo⟩, o⟩ := p2
      have ho : Ro = rotRM_mat θ φ 0 := hout
      have hi : (rotRM_mat θ φ 0 * chartMatrix chart) * cayleyMatrix x y z = Ri := by
        have := Noperts.Atlas.MatrixPose.outer_mul_relativeRotation ⟨⟨Ri, hRi⟩, ⟨Ro, hRo⟩, o⟩
        rw [hrelative] at this
        rw [Matrix.mul_assoc, ← ho]
        exact this
      subst ho
      subst hi
      rfl
    rw [e]
    exact hfit2 (hfit h)

/-! ### Boxes and the length of the Cayley vector -/

/-- The least absolute value on an interval. -/
def minAbs (lo hi : ℚ) : ℚ := max 0 (max lo (-hi))

theorem sq_minAbs_le {lo hi : ℚ} {x : ℝ} (hx : x ∈ Set.Icc (lo : ℝ) (hi : ℝ)) : ((minAbs lo hi : ℚ) : ℝ) ^ 2 ≤ x ^ 2 := by
  rw [← sq_abs x]
  refine pow_le_pow_left₀ (by unfold minAbs; exact_mod_cast le_max_left _ _) ?_ 2
  unfold minAbs
  push_cast
  exact max_le (abs_nonneg x) (max_le (hx.1.trans (le_abs_self x)) ((neg_le_neg hx.2).trans (neg_le_abs x)))

/-- All Cayley vectors of the box are longer than `√3`. -/
def outsideAtlas (interval : Interval) : Prop :=
  3 < minAbs interval.min.x interval.max.x ^ 2 + minAbs interval.min.y interval.max.y ^ 2 +
    minAbs interval.min.z interval.max.z ^ 2

@[reducible] instance (interval : Interval) : Decidable (outsideAtlas interval) := by
  unfold outsideAtlas
  infer_instance

theorem not_cayleyBounded_of_outsideAtlas {interval : Interval} (h : outsideAtlas interval) {p : AtlasPose ℝ}
    (hp : p ∈ interval.toReal) : ¬ p.CayleyBounded := by
  intro hb
  have hmem := AtlasInterval.mem_toReal_iff.mp hp
  have hx : ((minAbs interval.min.x interval.max.x : ℚ) : ℝ) ^ 2 ≤ p.x ^ 2 := sq_minAbs_le (hmem 2)
  have hy : ((minAbs interval.min.y interval.max.y : ℚ) : ℝ) ^ 2 ≤ p.y ^ 2 := sq_minAbs_le (hmem 3)
  have hz : ((minAbs interval.min.z interval.max.z : ℚ) : ℝ) ^ 2 ≤ p.z ^ 2 := sq_minAbs_le (hmem 4)
  have hout : (3 : ℝ) < ((minAbs interval.min.x interval.max.x : ℚ) : ℝ) ^ 2 +
      ((minAbs interval.min.y interval.max.y : ℚ) : ℝ) ^ 2 +
      ((minAbs interval.min.z interval.max.z : ℚ) : ℝ) ^ 2 := by exact_mod_cast h
  unfold AtlasPose.CayleyBounded at hb
  linarith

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
  have h' : ((max (interval.min.x ^ 2) (interval.max.x ^ 2) : ℚ) : ℝ) +
      (max (interval.min.y ^ 2) (interval.max.y ^ 2) : ℚ) +
      (max (interval.min.z ^ 2) (interval.max.z ^ 2) : ℚ) ≤ ρ2 := by exact_mod_cast h
  exact (add_le_add (add_le_add (sq_le_max (hmem 2)) (sq_le_max (hmem 3))) (sq_le_max (hmem 4))).trans h'

/-! ### Larger triangles of views -/

/-- The barycentric coordinates of a point in the plane of a triangle, computed from the first two coordinates. -/
def cornerWeights (outer : Triangle) (point : AtlasProjectiveView.Vector ℚ) : ℚ × ℚ :=
  let ax := outer 1 0 - outer 0 0
  let ay := outer 1 1 - outer 0 1
  let bx := outer 2 0 - outer 0 0
  let by_ := outer 2 1 - outer 0 1
  let px := point 0 - outer 0 0
  let py := point 1 - outer 0 1
  let det := ax * by_ - ay * bx
  ((px * by_ - py * bx) / det, (ax * py - ay * px) / det)

/-- The point is the combination of the corners with the weights `1 - s - u`, `s`, `u`, which are `≥ 0`. -/
def CornerIn (outer : Triangle) (point : AtlasProjectiveView.Vector ℚ) (su : ℚ × ℚ) : Prop :=
  0 ≤ su.1 ∧ 0 ≤ su.2 ∧ su.1 + su.2 ≤ 1 ∧
    ∀ c : Fin 3, point c = (1 - su.1 - su.2) * outer 0 c + su.1 * outer 1 c + su.2 * outer 2 c

@[reducible] instance (outer : Triangle) (point : AtlasProjectiveView.Vector ℚ) (su : ℚ × ℚ) :
    Decidable (CornerIn outer point su) := by
  unfold CornerIn
  infer_instance

/-- The three corners of `inner` lie in the triangle `outer`. -/
def TriangleWithin (outer inner : Triangle) : Prop :=
  ∀ i, CornerIn outer (inner i) (cornerWeights outer (inner i))

@[reducible] instance (outer inner : Triangle) : Decidable (TriangleWithin outer inner) := by
  unfold TriangleWithin
  infer_instance

theorem CornerIn.inTriangle {outer : Triangle} {point : AtlasProjectiveView.Vector ℚ} {su : ℚ × ℚ}
    (h : CornerIn outer point su) : InTriangle (toReal outer) (fun c => (point c : ℝ)) := by
  obtain ⟨hs, hu, hsum, heq⟩ := h
  refine ⟨![((1 - su.1 - su.2 : ℚ) : ℝ), (su.1 : ℝ), (su.2 : ℝ)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> norm_cast; linarith
  · simp [Fin.sum_univ_three]
    ring
  · funext c
    have hc := congrArg (fun q : ℚ => (q : ℝ)) (heq c)
    simp only [affinePoint, toReal, Fin.sum_univ_three]
    rw [hc]
    push_cast
    simp

theorem TriangleWithin.inTriangle {outer inner : Triangle} (h : TriangleWithin outer inner)
    {point : AtlasProjectiveView.Vector ℝ} (hmem : InTriangle (toReal inner) point) :
    InTriangle (toReal outer) point := by
  choose v hv hs he using fun i => (h i).inTriangle
  obtain ⟨w, hw, hsum, hpoint⟩ := hmem
  refine ⟨fun i => ∑ j, w j * v j i, fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hv j i), ?_, ?_⟩
  · rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hs, mul_one]
    exact hsum
  · rw [hpoint]
    funext c
    have e0 := congrFun (he 0) c
    have e1 := congrFun (he 1) c
    have e2 := congrFun (he 2) c
    simp only [affinePoint, toReal, Fin.sum_univ_three] at e0 e1 e2 ⊢
    rw [e0, e1, e2]
    ring

/-! ### Cuts of a triangle of views -/

/-- The point of the side from corner `i` to corner `j` with the weights `1 - s` and `s`. -/
def cutPoint (triangle : Triangle) (i j : Fin 3) (s : ℚ) : AtlasProjectiveView.Vector ℚ :=
  fun c => (1 - s) * triangle i c + s * triangle j c

/-- One of the two parts of a triangle that is cut from a corner to the point `cutPoint triangle side (side + 1) s` of the opposite
side: the part with the corner `side` for `upper = false`, the part with the corner `side + 1` for `upper = true`. The other of
these two corners is replaced by the point. -/
def cutTriangle (triangle : Triangle) (side : Fin 3) (s : ℚ) (upper : Bool) : Triangle :=
  Function.update triangle (if upper then side else side + 1) (cutPoint triangle side (side + 1) s)

/-- A point whose weights at two corners satisfy `(1 - s) wⱼ ≤ s wᵢ` lies in the part with the corner `i`. -/
theorem inTriangle_update_cutPoint {triangle : Triangle} {i j : Fin 3} (hij : i ≠ j) {s : ℚ} (h0 : 0 < s)
    {w : AtlasProjectiveView.Vector ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) (h : (1 - s) * w j ≤ s * w i) :
    InTriangle (toReal (Function.update triangle j (cutPoint triangle i j s))) (affinePoint (toReal triangle) w) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast h0
  have hi : 0 ≤ w i - (1 - s) * (w j / s) := by
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hs]
    linarith
  have hj : 0 ≤ w j / s := div_nonneg (hw j) hs.le
  have hv : ∀ k, 0 ≤ Function.update (Function.update w j (w j / s)) i (w i - (1 - s) * (w j / s)) k := by
    intro k
    simp only [Function.update_apply]
    split_ifs
    exacts [hi, hj, hw k]
  refine ⟨_, hv, ?_, ?_⟩
  · refine Eq.trans ?_ hsum
    fin_cases i <;> fin_cases j <;> simp [Function.update_apply, Fin.sum_univ_three] at hij ⊢ <;> field_simp <;> ring
  · funext c
    fin_cases i <;> fin_cases j <;>
      simp [Function.update_apply, Fin.sum_univ_three, affinePoint, toReal, cutPoint] at hij ⊢ <;> field_simp <;> ring

theorem cutPoint_comm (triangle : Triangle) (i j : Fin 3) (s : ℚ) :
    cutPoint triangle i j s = cutPoint triangle j i (1 - s) := by
  funext c
  simp only [cutPoint]
  ring

/-- The two parts cover the triangle. (This holds for every `s`: If the point is not on the side, then one part contains the whole
triangle.) -/
theorem mem_cutTriangle {triangle : Triangle} (side : Fin 3) (s : ℚ)
    {point : AtlasProjectiveView.Vector ℝ} (h : InTriangle (toReal triangle) point) :
    ∃ upper, InTriangle (toReal (cutTriangle triangle side s upper)) point := by
  obtain ⟨w, hw, hsum, rfl⟩ := h
  have hne : side ≠ side + 1 := by fin_cases side <;> decide
  have lower (hs : 0 < s) (h : (1 - s) * w (side + 1) ≤ s * w side) :
      ∃ upper, InTriangle (toReal (cutTriangle triangle side s upper)) (affinePoint (toReal triangle) w) :=
    ⟨false, inTriangle_update_cutPoint hne hs hw hsum h⟩
  have upper (hs : s < 1) (h : s * w side ≤ (1 - s) * w (side + 1)) :
      ∃ upper, InTriangle (toReal (cutTriangle triangle side s upper)) (affinePoint (toReal triangle) w) := by
    refine ⟨true, ?_⟩
    have h' := inTriangle_update_cutPoint (triangle := triangle) hne.symm (sub_pos.mpr hs) hw hsum
      (by push_cast; linarith)
    rwa [← cutPoint_comm] at h'
  have hi := hw side
  have hj := hw (side + 1)
  rcases le_or_gt s 0 with h0 | h0
  · have h0' : (s : ℝ) ≤ 0 := by exact_mod_cast h0
    exact upper (by linarith) (by nlinarith)
  · rcases le_or_gt 1 s with h1 | h1
    · have h1' : (1 : ℝ) ≤ s := by exact_mod_cast h1
      exact lower h0 (by nlinarith)
    · exact (le_total _ _).elim (lower h0) (upper h1)

/-! ### Rows -/

inductive Region where
  /-- All views with a first coordinate `≥ 0`. -/
  | half
  | triangle (root : Fin 8) (value : Triangle)
deriving DecidableEq

def Region.Mem : Region → AtlasPose ℝ → Prop
  | .half, p => 0 ≤ viewVector p 0
  | .triangle root value, p => 1 ≤ viewScale root p ∧ InTriangle (toReal value) (normalizedView root p)

section
variable [SolidModel]

inductive Row where
  | viewRoot (id : ℕ) (children : Fin 4 → ℕ) (interval : Interval)
  | split (id lowerChild upperChild : ℕ) (coordinate : Fin 5) (interval : Interval) (region : Region)
  | viewSplit (id : ℕ) (children : Fin 4 → ℕ) (interval : Interval) (root : Fin 8) (triangle : Triangle)
  | relax (id child : ℕ) (interval : Interval) (root : Fin 8) (triangle outer : Triangle)
  | outside (id : ℕ) (interval : Interval) (region : Region)
  | near (id : ℕ) (interval : Interval) (region : Region)
  | global (id : ℕ) (box : AtlasProjectiveGlobalCertificate.Box)
  | mixed (id : ℕ) (box : AtlasProjectiveMixedGlobalCertificate.Box)
  | viewCut (id lowerChild upperChild : ℕ) (side : Fin 3) (s : ℚ) (interval : Interval) (root : Fin 8) (triangle : Triangle)

def Row.id : Row → ℕ
  | .viewRoot id .. | .split id .. | .viewSplit id .. | .relax id .. | .outside id .. | .near id .. | .global id .. |
      .mixed id .. | .viewCut id .. => id

def Row.interval : Row → Interval
  | .viewRoot _ _ interval | .split _ _ _ _ interval _ | .viewSplit _ _ interval _ _ | .relax _ _ interval _ _ _ |
      .outside _ interval _ | .near _ interval _ | .viewCut _ _ _ _ _ interval _ _ => interval
  | .global _ box => box.interval
  | .mixed _ box => box.interval

def Row.region : Row → Region
  | .viewRoot .. => .half
  | .split _ _ _ _ _ region | .outside _ _ region | .near _ _ region => region
  | .viewSplit _ _ _ root triangle | .relax _ _ _ root triangle _ | .viewCut _ _ _ _ _ _ root triangle =>
      .triangle root triangle
  | .global _ box => .triangle box.root box.triangle
  | .mixed _ box => .triangle box.root box.triangle

instance : Inhabited Row where
  default := .outside 0 rootInterval .half

/-- The check of a row. The children of a row come later in the table. -/
def Row.ValidAt (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Row → Prop
  | .viewRoot id children interval => ∀ t,
      id < children t ∧ children t < size ∧
      (get (children t)).interval = interval ∧
      (get (children t)).region = .triangle (octant t) (rootTriangle (octant t))
  | .split id lowerChild upperChild coordinate interval region =>
      id < lowerChild ∧ id < upperChild ∧ lowerChild < size ∧ upperChild < size ∧
      (get lowerChild).interval = interval.lowerHalf coordinate ∧
      (get upperChild).interval = interval.upperHalf coordinate ∧
      (get lowerChild).region = region ∧ (get upperChild).region = region
  | .viewSplit id children interval root triangle => ∀ child,
      id < children child ∧ children child < size ∧
      (get (children child)).interval = interval ∧
      (get (children child)).region = .triangle root (Noperts.Atlas.ProjectiveView.split triangle child)
  | .relax id child interval root triangle outer =>
      id < child ∧ child < size ∧ (get child).interval = interval ∧
      (get child).region = .triangle root outer ∧ TriangleWithin outer triangle
  | .outside _ interval _ => outsideAtlas interval
  | .near _ interval _ => chart = 0 ∧ insideBall ρ2 interval
  | .global _ box => box.chart = chart ∧ box.ValidBy η
  | .mixed _ box => box.chart = chart ∧ box.ValidBy η
  | .viewCut id lowerChild upperChild side s interval root triangle =>
      id < lowerChild ∧ id < upperChild ∧ lowerChild < size ∧ upperChild < size ∧ 0 ≤ s ∧ s ≤ 1 ∧
      (get lowerChild).interval = interval ∧ (get upperChild).interval = interval ∧
      (get lowerChild).region = .triangle root (cutTriangle triangle side s false) ∧
      (get upperChild).region = .triangle root (cutTriangle triangle side s true)

@[reducible] instance (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) (row : Row) :
    Decidable (row.ValidAt η ρ2 chart get size) := by
  cases row <;> simp only [Row.ValidAt] <;> infer_instance

def RowsValid (η ρ2 : ℚ) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ) : Prop :=
  ∀ i < size, (get i).id = i ∧ (get i).ValidAt η ρ2 chart get size

/-- The claim of a row: All fits of the solid with a pose in the region are near the identity. -/
def FitsOnlyNear (P : CyclicModel) (η ρ2 : ℚ) (chart : ChartIndex) (interval : Interval) (region : Region) : Prop :=
  ∀ p ∈ interval.toReal, p.CayleyBounded → region.Mem p →
    ∀ offset : ℝ², FitsWithin η (p.matrixPoseWithOffset chart offset) P.polyhedron.hull →
      chart = 0 ∧ p.x ^ 2 + p.y ^ 2 + p.z ^ 2 ≤ ρ2

/-- In a table of valid rows, every row makes a true claim. -/
theorem fitsOnlyNear_of_rows (P : CyclicModel) {η ρ2 : ℚ} (hη : 0 ≤ η) (chart : ChartIndex) (get : ℕ → Row) (size : ℕ)
    (rowsValid : RowsValid η ρ2 chart get size) (i : ℕ) (hi : i < size) :
    FitsOnlyNear P η ρ2 chart (get i).interval (get i).region := by
  obtain ⟨hid, hvalid⟩ := rowsValid i hi
  generalize hrow : get i = row at hid hvalid ⊢
  cases row with
  | viewRoot id children interval =>
      intro p hp hbounded hview
      obtain ⟨t, ht⟩ := exists_octant hview
      obtain ⟨hforward, hsize, hinterval, hregion⟩ := hvalid t
      have hchild := fitsOnlyNear_of_rows P hη chart get size rowsValid (children t) hsize
      rw [hinterval, hregion] at hchild
      exact hchild p hp hbounded ht
  | split id lowerChild upperChild coordinate interval region =>
      obtain ⟨hlower, hupper, hlowerSize, hupperSize,
        hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows P hη chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows P hη chart get size rowsValid upperChild hupperSize
      rw [hlowerInterval, hlowerRegion] at h1
      rw [hupperInterval, hupperRegion] at h2
      intro p hp
      rcases AtlasInterval.mem_imp_mem_lowerHalf_or_upperHalf coordinate hp with h | h
      · exact h1 p h
      · exact h2 p h
  | viewSplit id children interval root triangle =>
      intro p hp hbounded hregion
      obtain ⟨child, hchildMem⟩ := mem_split hregion.2
      obtain ⟨hforward, hsize, hchildInterval, hchildRegion⟩ := hvalid child
      have hchild := fitsOnlyNear_of_rows P hη chart get size rowsValid (children child) hsize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded ⟨hregion.1, hchildMem⟩
  | relax id child interval root triangle outer =>
      intro p hp hbounded hregion
      obtain ⟨hforward, hsize, hchildInterval, hchildRegion, hwithin⟩ := hvalid
      have hchild := fitsOnlyNear_of_rows P hη chart get size rowsValid child hsize
      rw [hchildInterval, hchildRegion] at hchild
      exact hchild p hp hbounded ⟨hregion.1, hwithin.inTriangle hregion.2⟩
  | outside id interval region =>
      intro p hp hbounded
      exact (not_cayleyBounded_of_outsideAtlas hvalid hp hbounded).elim
  | near id interval region =>
      intro p hp _ _ _ _
      exact ⟨hvalid.1, sq_le_of_insideBall hvalid.2 hp⟩
  | global id box =>
      intro p hp hbounded hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      exact (box.not_fitsWithin hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | mixed id box =>
      intro p hp hbounded hregion offset hfit
      obtain ⟨hchart, hbox⟩ := hvalid
      subst hchart
      exact (box.not_fitsWithin hη hbox hp hbounded hregion.1 hregion.2 offset hfit).elim
  | viewCut id lowerChild upperChild side s interval root triangle =>
      intro p hp hbounded hregion
      obtain ⟨hlower, hupper, hlowerSize, hupperSize, -, -,
        hlowerInterval, hupperInterval, hlowerRegion, hupperRegion⟩ := hvalid
      have h1 := fitsOnlyNear_of_rows P hη chart get size rowsValid lowerChild hlowerSize
      have h2 := fitsOnlyNear_of_rows P hη chart get size rowsValid upperChild hupperSize
      rw [hlowerInterval, hlowerRegion] at h1
      rw [hupperInterval, hupperRegion] at h2
      obtain ⟨upper, hmem⟩ := mem_cutTriangle side s hregion.2
      cases upper
      · exact h1 p hp hbounded ⟨hregion.1, hmem⟩
      · exact h2 p hp hbounded ⟨hregion.1, hmem⟩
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
  0 < table.size ∧ (table.get 0).interval = rootInterval ∧ (table.get 0).region = .half

@[reducible] instance (table : Table) : Decidable table.RootValid := by
  unfold Table.RootValid
  infer_instance

def Table.Valid (η ρ2 : ℚ) (table : Table) : Prop :=
  table.RootValid ∧ RowsValid η ρ2 table.chart table.get table.size

/-- There are four valid tables, one for each chart, for the allowance `η` and the ball `|w|² ≤ ρ2`. -/
def FarTablesValid (η ρ2 : ℚ) : Prop :=
  ∀ chart : ChartIndex, ∃ table : Table, table.chart = chart ∧ table.Valid η ρ2

/-- **All fits are near the identity**, given valid tables: If a shadow of the solid fits within `η` into a shadow of the
solid, then the inner rotation is the outer rotation times the rotation with a Cayley vector `w`, `|w|² ≤ ρ2`. -/
theorem exists_cayley_of_farTablesValid {η ρ2 : ℚ} (hη : 0 ≤ η) (h : FarTablesValid η ρ2) (P : CyclicModel)
    (p : MatrixPose) (hfit : FitsWithin η p P.polyhedron.hull) :
    ∃ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≤ ρ2 ∧ p.innerRot.val = p.outerRot.val * cayleyMatrix x y z := by
  obtain ⟨chart, q, offset, hq, hbounded, hview, hrel, hfits⟩ := exists_far_atlas_pose P.polyhedron.hull η p
  obtain ⟨table, hchart, ⟨hsize, hinterval, hregion⟩, hrows⟩ := h chart
  have h := fitsOnlyNear_of_rows P hη table.chart table.get table.size hrows 0 hsize
  rw [hinterval, hregion, hchart] at h
  obtain ⟨hc, hw⟩ := h q hq hbounded hview offset (hfits hfit)
  subst hc
  have h1 : chartMatrix 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chartMatrix]
  refine ⟨q.x, q.y, q.z, hw, ?_⟩
  rw [← Noperts.Atlas.MatrixPose.outer_mul_relativeRotation p, hrel, h1, Matrix.one_mul]

/-! ### The check, in parallel tasks -/

def validIxB (η ρ2 : ℚ) (table : Table) (i : ℕ) : Bool :=
  if i < table.size then decide ((table.get i).id = i ∧ (table.get i).ValidAt η ρ2 table.chart table.get table.size)
  else true

/-- The row tasks. -/
def rowTasks (η ρ2 : ℚ) (table : Table) (taskCount : ℕ) : List (Task Bool) :=
  Noperts.ParallelBool.chunkTasks (validIxB η ρ2 table) taskCount (table.size / taskCount + 1)

def validWithTasksB (table : Table) (taskCount : ℕ) (tasks : List (Task Bool)) : Bool :=
  decide table.RootValid &&
    Noperts.ParallelBool.allWithTasksB table.size taskCount (table.size / taskCount + 1) tasks

theorem Table.Valid.of_withTasksB {η ρ2 : ℚ} {table : Table} {taskCount : ℕ}
    (h : validWithTasksB table taskCount (rowTasks η ρ2 table taskCount) = true) : table.Valid η ρ2 := by
  rw [validWithTasksB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have h2 : Noperts.ParallelBool.allParB (validIxB η ρ2 table) table.size taskCount = true := h.2
  have := Noperts.ParallelBool.all_of_parB h2 i hi
  simpa only [validIxB, hi, ite_true, decide_eq_true_eq] using this

end

end Noperts.Pipeline.FarTree
