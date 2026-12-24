module

public import SeptopertM18.SymmetryCell
public import SeptopertM18.FarReduce

@[expose] public section

/-!
# The reduction of a pose by any finite list of symmetries

Let `G` be a finite group of symmetries of the solid `S` (`Symmetries`), and `C` a chamber of views: a set of views that contains `u` or `-u` for one of the
views `u` equivalent to a given one. Then each pose is equivalent to one in the atlas whose view lies in the chamber and whose relative rotation lies in the
cell (`exists_atlas_reduces`). Equivalent means `Reduces`: a fit stays a fit, and if the new pose is close to a trivial one, then so is the old one.

`exists_max_view` helps to find chambers: among the equivalent views `±u`, one has the largest product with a given vector.
-/

namespace Noperts.Pipeline.GroupFar

open scoped Matrix
open CayleyAtlas Real SeptopertM18

variable (G : Symmetries)

/-- The symmetries map the solid onto itself. -/
def Fixes (S : Set ℝ³) : Prop := ∀ a, (G.sym a).toEuclideanLin '' S = S

/-- The symmetries map a set of points into itself. -/
def Permutes (V : Set ℝ³) : Prop := ∀ a, IsLinearSymmetry V (G.sym a)

variable {G} {S V : Set ℝ³} {η κ : ℝ}

theorem Fixes.turn (h : Fixes G S) {a : Fin G.n} (ha : G.flip a = false) : (G.rot a).toEuclideanLin '' S = S := by
  have := h a
  rwa [Symmetries.sym, ha, ite_eq_right (by simp)] at this

theorem Fixes.tie (h : Fixes G S) {a : Fin G.n} (ha : G.flip a = true) : (fun v => -((G.rot a).toEuclideanLin v)) '' S = S := by
  have h1 := h a
  rw [Symmetries.sym, ite_eq_left ha] at h1
  convert h1 using 2
  ext v : 1
  simp

theorem sym_mul_sym {a b : Fin G.n} (hf : G.flip b = G.flip a) (h : G.rot a * G.rot b = 1) : G.sym a * G.sym b = 1 := by
  unfold Symmetries.sym
  rw [hf]
  cases G.flip a <;> simp [h]

/-- If the symmetries map a set of points into itself, they map its hull onto itself. -/
theorem Permutes.fixes (h : Permutes G V) : Fixes G (convexHull ℝ V) := by
  intro a
  rw [LinearMap.image_convexHull]
  congr 1
  refine Set.Subset.antisymm (h a).2.image_subset fun v hv => ?_
  obtain ⟨b, hf, hb⟩ := G.exists_inv a
  refine ⟨_, (h b).2 hv, ?_⟩
  have := sym_mul_sym hf hb
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, this]
  simp

/-! ### Turning the inner copy -/

/-- Turn the inner copy by the rotation `Q`. -/
noncomputable def turnInner (p : MatrixPose) (Q : SO3) : MatrixPose where
  innerRot := p.innerRot * Q
  outerRot := p.outerRot
  innerOffset := p.innerOffset

/-- Turn both copies by the rotation `Q`. -/
noncomputable def turnBoth (p : MatrixPose) (Q : SO3) : MatrixPose where
  innerRot := p.innerRot * Q
  outerRot := p.outerRot * Q
  innerOffset := p.innerOffset

/-- Turn both copies by `-Q`, followed by the reflection in the screen plane. -/
noncomputable def tieBoth (p : MatrixPose) (Q : SO3) : MatrixPose where
  innerRot := halfTurnZ * p.innerRot * Q
  outerRot := halfTurnZ * p.outerRot * Q
  innerOffset := p.innerOffset

theorem innerShadow_turnInner (p : MatrixPose) (Q : SO3) (hS : Q.val.toEuclideanLin '' S = S) :
    innerShadow (turnInner p Q) S = innerShadow p S := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Q.val.toEuclideanLin v, by rw [← hS]; exact ⟨v, hv, rfl⟩, ?_⟩
    simp [MatrixPose.inner_apply, turnInner, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Q.val.toEuclideanLin '' S := by rwa [hS]
    obtain ⟨u, hu, rfl⟩ := hv'
    refine ⟨u, hu, ?_⟩
    simp [MatrixPose.inner_apply, turnInner, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem outerShadow_turnBoth (p : MatrixPose) (Q : SO3) (hS : Q.val.toEuclideanLin '' S = S) :
    outerShadow (turnBoth p Q) S = outerShadow p S := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Q.val.toEuclideanLin v, by rw [← hS]; exact ⟨v, hv, rfl⟩, ?_⟩
    simp [turnBoth, PoseLike.outer, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ Q.val.toEuclideanLin '' S := by rwa [hS]
    obtain ⟨u, hu, rfl⟩ := hv'
    refine ⟨u, hu, ?_⟩
    simp [turnBoth, PoseLike.outer, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

theorem proj_outer_tieBoth (p : MatrixPose) (Q : SO3) (v : ℝ³) :
    proj_xyL (PoseLike.outer (tieBoth p Q) v) = proj_xyL (PoseLike.outer p (-(Q.val.toEuclideanLin v))) := by
  have h : (tieBoth p Q).outerRot.val.toEuclideanLin v = halfTurnZMat.toEuclideanLin (p.outerRot.val.toEuclideanLin (Q.val.toEuclideanLin v)) := by
    simp [tieBoth, halfTurnZ, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [PoseLike.outer, LinearMap.coe_toAffineMap] at h ⊢
  rw [h, proj_halfTurnZ, map_neg, map_neg]

theorem outerShadow_tieBoth (p : MatrixPose) (Q : SO3) (hS : (fun v => -(Q.val.toEuclideanLin v)) '' S = S) :
    outerShadow (tieBoth p Q) S = outerShadow p S := by
  ext w
  simp only [outerShadow, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, by rw [← hS]; exact ⟨v, hv, rfl⟩, (proj_outer_tieBoth p Q v).symm⟩
  · rintro ⟨v, hv, rfl⟩
    have hv' : v ∈ (fun v => -(Q.val.toEuclideanLin v)) '' S := by rwa [hS]
    obtain ⟨u, hu, rfl⟩ := hv'
    exact ⟨u, hu, proj_outer_tieBoth p Q u⟩

theorem relativeRotation_turnInner (p : MatrixPose) (Q : SO3) : (turnInner p Q).relativeRotation = p.relativeRotation * Q.val := by
  show p.outerRot.valᵀ * (p.innerRot.val * Q.val) = p.outerRot.valᵀ * p.innerRot.val * Q.val
  rw [Matrix.mul_assoc]

theorem view_turnBoth (p : MatrixPose) (Q : SO3) : (turnBoth p Q).view = fun j => ∑ l, p.view l * Q.val l j := by
  funext j
  simp [MatrixPose.view, turnBoth, Matrix.mul_apply]

theorem view_tieBoth (p : MatrixPose) (Q : SO3) : (tieBoth p Q).view = fun j => ∑ l, p.view l * Q.val l j := by
  funext j
  simp [MatrixPose.view, tieBoth, halfTurnZ, halfTurnZMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]

/-! ### Each step is a reduction -/

/-- `H_z R Q` is the mirror image `D R (-Q)`. -/
theorem halfTurnZ_mul (R Q : Mat3) : halfTurnZMat * R * Q = screenSign (-1) * R * -Q := by simp [halfTurnZMat_eq]

theorem _root_.Noperts.NearTrivial.of_improper {Ri Ro σ σ' : Mat3} (h : NearTrivial V κ (screenSign (-1) * Ri * σ) Ro) (hσ : IsLinearSymmetry V σ')
    (hσσ : σ * σ' = 1) (hdet : σ'.det = -1) : NearTrivial V κ Ri Ro := by
  obtain ⟨g, hg, hn⟩ := h
  have hDO : screenSign (-1) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  have hDD : screenSign (-1) * screenSign (-1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
  have hDs : ∀ s, screenSign (-s) = screenSign (-1) * screenSign s := by
    intro s
    simp only [screenSign, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i; fin_cases i <;> simp
  refine ⟨g * σ', hg.mul hσ, ?_⟩
  have := hn.mul_mul hDO hσ.1
  have e : Ri - screenSign (g * σ').det * Ro * (g * σ') =
      screenSign (-1) * (screenSign (-1) * Ri * σ - screenSign g.det * Ro * g) * σ' := by
    rw [Matrix.det_mul, hdet, mul_neg_one, hDs, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDD, Matrix.one_mul, Matrix.mul_assoc, hσσ, Matrix.mul_one]
    · simp only [Matrix.mul_assoc]
  rwa [e]

/-- The pose after the inner copy is turned by the symmetry `a`. -/
noncomputable def moveInner (G : Symmetries) (p : MatrixPose) (a : Fin G.n) : MatrixPose :=
  if G.flip a then p.mirrorTie (G.so3 a) else turnInner p (G.so3 a)

/-- The pose after both copies are turned by the symmetry `a`. -/
noncomputable def moveBoth (G : Symmetries) (p : MatrixPose) (a : Fin G.n) : MatrixPose :=
  if G.flip a then tieBoth p (G.so3 a) else turnBoth p (G.so3 a)

theorem outerRot_moveInner (p : MatrixPose) (a : Fin G.n) : (moveInner G p a).outerRot = p.outerRot := by
  unfold moveInner
  split_ifs <;> rfl

theorem relativeRotation_moveInner (p : MatrixPose) (a : Fin G.n) : (moveInner G p a).relativeRotation = cand G p.view p.relativeRotation a := by
  unfold moveInner cand
  split_ifs
  · exact relativeRotation_mirrorTie p _
  · exact relativeRotation_turnInner p _

theorem view_moveBoth (p : MatrixPose) (a : Fin G.n) : (moveBoth G p a).view = fun j => ∑ l, p.view l * G.rot a l j := by
  unfold moveBoth
  split_ifs
  · exact view_tieBoth p _
  · exact view_turnBoth p _

theorem reduces_moveInner (hS : Fixes G S) (hV : Permutes G V) (p : MatrixPose) (a : Fin G.n) : Reduces S V η κ p (moveInner G p a) := by
  obtain ⟨b, hf, hb⟩ := G.exists_inv a
  have hab := sym_mul_sym hf hb
  have hVb := hV b
  unfold moveInner
  cases ha : G.flip a
  · rw [ite_eq_right (by simp)]
    have hi : innerShadow (turnInner p (G.so3 a)) S = innerShadow p S := innerShadow_turnInner p _ (hS.turn ha)
    have ho : outerShadow (turnInner p (G.so3 a)) S = outerShadow p S := rfl
    refine ⟨(fitsWithin_congr hi ho).mpr, fun h => ?_⟩
    rw [Symmetries.sym, hf, ha, ite_eq_right (by simp)] at hVb
    exact NearTrivial.of_right (B := G.rot a) h hVb hb (G.rot_det b)
  · rw [ite_eq_left rfl]
    have hi : innerShadow (p.mirrorTie (G.so3 a)) S = innerShadow p S := innerShadow_mirrorTie p (G.so3 a) S (hS.tie ha)
    have ho : outerShadow (p.mirrorTie (G.so3 a)) S = outerShadow p S := rfl
    refine ⟨(fitsWithin_congr hi ho).mpr, fun h => ?_⟩
    have e : (p.mirrorTie (G.so3 a)).innerRot.val = screenSign (-1) * p.innerRot.val * G.sym a := by
      rw [Symmetries.sym, ite_eq_left ha]
      exact halfTurnZ_mul _ _
    rw [e] at h
    refine NearTrivial.of_improper h hVb hab ?_
    rw [Symmetries.sym, hf, ha, ite_eq_left rfl, Matrix.det_neg, G.rot_det]
    norm_num

theorem reduces_moveBoth (hS : Fixes G S) (hV : Permutes G V) (p : MatrixPose) (a : Fin G.n) : Reduces S V η κ p (moveBoth G p a) := by
  obtain ⟨b, hf, hb⟩ := G.exists_inv a
  have hab := sym_mul_sym hf hb
  have hVa := hV a
  have hVb := hV b
  unfold moveBoth
  cases ha : G.flip a
  · rw [ite_eq_right (by simp)]
    have hi : innerShadow (turnBoth p (G.so3 a)) S = innerShadow p S := innerShadow_turnInner p _ (hS.turn ha)
    refine ⟨(fitsWithin_congr hi (outerShadow_turnBoth p _ (hS.turn ha))).mpr, fun h => ?_⟩
    rw [Symmetries.sym, hf, ha, ite_eq_right (by simp)] at hVb
    rw [Symmetries.sym, ha, ite_eq_right (by simp)] at hVa
    exact NearTrivial.of_both_right (B := G.rot a) h hVa hVb hb
  · rw [ite_eq_left rfl]
    have hi : innerShadow (tieBoth p (G.so3 a)) S = innerShadow p S := innerShadow_mirrorTie p (G.so3 a) S (hS.tie ha)
    refine ⟨(fitsWithin_congr hi (outerShadow_tieBoth p _ (hS.tie ha))).mpr, fun h => ?_⟩
    have e1 : (tieBoth p (G.so3 a)).innerRot.val = screenSign (-1) * p.innerRot.val * G.sym a := by
      rw [Symmetries.sym, ite_eq_left ha]
      exact halfTurnZ_mul _ _
    have e2 : (tieBoth p (G.so3 a)).outerRot.val = screenSign (-1) * p.outerRot.val * G.sym a := by
      rw [Symmetries.sym, ite_eq_left ha]
      exact halfTurnZ_mul _ _
    rw [e1, e2] at h
    refine NearTrivial.of_left (A := screenSign (-1)) (A' := screenSign (-1)) (NearTrivial.of_both_right h hVa hVb hab) ?_ ?_ fun s => ?_
    · rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [screenSign]

/-! ### Chambers -/

/-- The view `u` or `-u`, moved by the symmetry `a`. -/
noncomputable def candView (G : Symmetries) (u : Fin 3 → ℝ) (s : Bool) (a : Fin G.n) : Fin 3 → ℝ :=
  fun l => (if s then -1 else 1) * ∑ m, u m * G.rot a m l

theorem candView_candView (u : Fin 3 → ℝ) (s t : Bool) (a b : Fin G.n) : ∃ r c, candView G (candView G u s a) t b = candView G u r c := by
  obtain ⟨c, -, hc⟩ := G.exists_mul a b
  refine ⟨s ^^ t, c, funext fun l => ?_⟩
  simp only [candView, ← hc, Matrix.mul_apply, Fin.sum_univ_three]
  cases s <;> cases t <;> simp <;> ring

/-- One of the equivalent views has the largest product with `w`. -/
theorem exists_max_view (G : Symmetries) (w u : Fin 3 → ℝ) :
    ∃ s a, ∀ t b, ∑ l, w l * candView G (candView G u s a) t b l ≤ ∑ l, w l * candView G u s a l := by
  have : Nonempty (Bool × Fin G.n) := ⟨(false, ⟨0, G.pos⟩)⟩
  obtain ⟨⟨s, a⟩, h⟩ := Finite.exists_max fun x : Bool × Fin G.n => ∑ l, w l * candView G u x.1 x.2 l
  refine ⟨s, a, fun t b => ?_⟩
  obtain ⟨r, c, hc⟩ := candView_candView u s t a b
  rw [hc]
  exact h (r, c)

/-- A chamber of views for the symmetries and `u ↦ -u`. It must lie in the wedge `u 0 ≥ u 1 ≥ 0` of the atlas. -/
structure Chamber (G : Symmetries) where
  Mem : (Fin 3 → ℝ) → Prop
  wedge : ∀ u, Mem u → u 1 ≤ u 0 ∧ 0 ≤ u 1
  cover : ∀ u, ∃ s a, Mem (candView G u s a)

/-- A screen rotation puts the outer rotation of a pose with a view in the wedge into the form `rotRM_mat θ φ 0`. -/
theorem exists_euler_of_wedge (p : MatrixPose) (h0 : p.view 1 ≤ p.view 0) (h1 : 0 ≤ p.view 1) :
    ∃ δ θ φ : ℝ, θ ∈ Set.Icc 0 (π / 4) ∧ φ ∈ Set.Icc 0 π ∧ (p.rotateBy δ).outerRot.val = rotRM_mat θ φ 0 := by
  obtain ⟨θo, φo, αo, hθo, hφo, -, hM⟩ := Noperts.Atlas.SO3_to_bounded_rotRM_params p.outerRot.val p.outerRot.property
  have hout : Rz_mat (-αo) * p.outerRot.val = rotRM_mat θo φo 0 := by rw [hM, Rz_mul_rotRM_mat, neg_add_cancel]
  have hview : ∀ k, p.view k = rotRM_mat θo φo 0 2 k := by
    intro k
    rw [← hout, Rz_mul_row2]
    rfl
  by_cases hs : sin φo = 0
  · refine ⟨θo * cos φo + -αo, 0, φo, ⟨le_rfl, by positivity⟩, hφo, ?_⟩
    show Rz_mat (θo * cos φo + -αo) * p.outerRot.val = _
    rw [← Bounding.Rz_mat_mul_Rz_mat, Matrix.mul_assoc, hout, Rz_mul_rotRM_mat_pole hs]
  · have hspos : 0 < sin φo := lt_of_le_of_ne (sin_nonneg_of_mem_Icc hφo) (Ne.symm hs)
    obtain ⟨r0, r1, -⟩ := rotRM_mat_row2_zero θo φo
    rw [hview, hview, r0, r1] at h0
    rw [hview, r1] at h1
    exact ⟨-αo, θo, φo, theta_mem_of_viewDomain hθo hspos h0 h1, hφo, hout⟩

/-- **The reduction.** Every pose is equivalent to one in the atlas with the view in the chamber and the relative rotation in the cell. -/
theorem exists_atlas_reduces (C : Chamber G) (hS : Fixes G S) (hV : Permutes G V) (p : MatrixPose) :
    ∃ chart : ChartIndex, ∃ q : AtlasPose ℝ, ∃ offset : ℝ²,
      q ∈ AtlasPose.rootInterval ℝ ∧ q.CayleyBounded ∧ C.Mem (fun k => rotRM_mat q.θ q.φ 0 2 k) ∧
      InCell G (fun k => rotRM_mat q.θ q.φ 0 2 k) (chartMatrix chart * cayleyMatrix q.x q.y q.z) ∧
      Reduces S V η κ p (q.matrixPoseWithOffset chart offset) := by
  obtain ⟨p1, hdom, hr1⟩ : ∃ p1 : MatrixPose, C.Mem p1.view ∧ Reduces S V η κ p p1 := by
    obtain ⟨s, a, h⟩ := C.cover p.view
    have hr := reduces_moveBoth (η := η) (κ := κ) hS hV p a
    cases s
    · refine ⟨_, ?_, hr⟩
      rw [view_moveBoth]
      convert h using 1
      funext l
      simp [candView]
    · refine ⟨_, ?_, hr.trans (reduces_viewAntipode _)⟩
      rw [view_viewAntipode, view_moveBoth]
      convert h using 1
      funext l
      simp [candView]
  obtain ⟨w0, w1⟩ := C.wedge _ hdom
  obtain ⟨δ, θ, φ, hθ, hφ, hout⟩ := exists_euler_of_wedge p1 w0 w1
  have hr2 := hr1.trans (reduces_rotateBy p1 δ)
  have hview : (fun k => rotRM_mat θ φ 0 2 k) = (p1.rotateBy δ).view := by
    funext k
    show rotRM_mat θ φ 0 2 k = (p1.rotateBy δ).outerRot.val 2 k
    rw [hout]
  have hview1 := view_rotateBy p1 δ
  generalize p1.rotateBy δ = p2 at hout hr2 hview hview1
  obtain ⟨a, hcell⟩ := exists_cell G (u := p2.view) (by rw [view_sq_sum]; norm_num) p2.relativeRotation
  rw [← relativeRotation_moveInner] at hcell
  have hr3 := hr2.trans (reduces_moveInner hS hV p2 a)
  have houter := outerRot_moveInner p2 a
  generalize moveInner G p2 a = reduced at hcell hr3 houter
  obtain ⟨chart, x, hx, y, hy, z, hz, hradius, hrelative⟩ :=
    exists_bounded_chart_cayley reduced.relativeRotation (Noperts.Atlas.MatrixPose.relativeRotation_mem_SO3 reduced)
  let q : AtlasPose ℝ := ⟨θ, φ, x, y, z⟩
  have houter' : reduced.outerRot.val = rotRM_mat q.θ q.φ 0 := by rw [houter]; exact hout
  have hmatrix : q.matrixPoseWithOffset chart reduced.innerOffset = reduced := matrixPoseWithOffset_eq_of q reduced houter' chart hrelative
  refine ⟨chart, q, reduced.innerOffset, ?_, hradius, ?_, ?_, ?_⟩
  · rw [NonemptyInterval.mem_def, AtlasPose.le_iff, AtlasPose.le_iff]
    dsimp only [AtlasPose.rootInterval, q]
    exact ⟨⟨hθ.1, hφ.1, hx.1, hy.1, hz.1⟩, ⟨by linarith [hθ.2, pi_le_four], hφ.2.trans pi_le_four, hx.2, hy.2, hz.2⟩⟩
  · rw [hview, hview1]
    exact hdom
  · show InCell G (fun k => rotRM_mat θ φ 0 2 k) (chartMatrix chart * cayleyMatrix x y z)
    rw [← hrelative, hview]
    exact hcell
  · rw [hmatrix]
    exact hr3

/-- The chamber `u 0 ≥ u 1 ≥ u 2`, `u 1 ≥ 0` of the symmetries of a triangular pyramid. -/
def c3vChamber : Chamber c3v where
  Mem := InC3vViewDomain
  wedge u h := ⟨h.1, h.2.1⟩
  cover u := by
    obtain ⟨s, a, h⟩ := exists_max_view c3v ![2, 1, -2] u
    refine ⟨s, a, ?_⟩
    generalize candView c3v u s a = v at h
    have h1 := h true (5 : Fin 6)
    have h2 := h true (3 : Fin 6)
    have h3 := h false (4 : Fin 6)
    simp [candView, Symmetries.rot, c3v, mirrorQQ, Fin.sum_univ_three] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩

end Noperts.Pipeline.GroupFar
