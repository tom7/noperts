module

public import Pipeline.KCapCheck
public import Pipeline.KCornerPos
public import Pipeline.ShadowFit

@[expose] public section

/-!
# Balanced witnesses for fits with contact

A leaf of a balanced cap certificate excludes passages, since its tuple polynomials are nonnegative on the leaf box. If they
are positive, the leaf also excludes fits with contact (`FitsWithin 0`): The inner shadow sticks out of the outer one.

- `not_fitsWithin_zero_of_balanced_support`, `balanced_pose_not_fits_hull`: balanced witnesses with a strict inequality.
- `posOffOn`: the test that a polynomial is positive at the points of a box where the variables of a list are positive.
- `strictRed`, `Leaf.checkBy_strict_sound`: the strict test of a leaf and its meaning.
-/

namespace Noperts.Pipeline

open scoped Matrix RealInnerProductSpace

/-- Balanced directions `d k` perpendicular to the view, bounds `M k` of `⟪d k, ·⟫` on `S`, and points `vk k` of `S` that
are on the average beyond these bounds after the relative rotation: Then the inner shadow is not in the closed outer one. -/
theorem not_fitsWithin_zero_of_balanced_support (p : MatrixPose) (S : Set ℝ³) {ι : Type} [Fintype ι]
    (d : ι → ℝ³) (lam : ι → ℝ) (M : ι → ℝ) (vk : ι → ℝ³)
    (hview : ∀ k, (p.outerRot.val.toEuclideanLin (d k)) 2 = 0)
    (hlam : ∀ k, 0 ≤ lam k) (hbal : ∑ k, lam k • d k = 0)
    (hM : ∀ k, ∀ v ∈ S, ⟪d k, v⟫ ≤ M k) (hvk : ∀ k, vk k ∈ S)
    (hw : ∑ k, lam k * M k < ∑ k, lam k * ⟪d k, p.relativeRotation.toEuclideanLin (vk k)⟫) :
    ¬ FitsWithin 0 p S := by
  intro hfit
  set O := p.outerRot.val
  have hO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp p.outerRot.property.1
  set n : ι → ℝ² := fun k => proj_xyL (O.toEuclideanLin (d k))
  have hproj : ∀ k (v : ℝ³), ⟪n k, proj_xyL (O.toEuclideanLin v)⟫ = ⟪d k, v⟫ := by
    intro k v
    simp only [n]
    rw [inner_proj_xyL, inner_orth O hO, hview k, zero_mul, sub_zero]
  have hinner : ∀ v : ℝ³, p.innerRot.val.toEuclideanLin v = O.toEuclideanLin (p.relativeRotation.toEuclideanLin v) := by
    intro v
    rw [← Noperts.Atlas.MatrixPose.outer_mul_relativeRotation p]
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, O]
  have hbal' : ∑ k, lam k • n k = 0 := by
    have h : ∑ k, lam k • n k = proj_xyL (O.toEuclideanLin (∑ k, lam k • d k)) := by
      simp only [n, map_sum, map_smul]
    rw [h, hbal, map_zero, map_zero]
  have hle : ∀ k, ⟪d k, p.relativeRotation.toEuclideanLin (vk k)⟫ + ⟪n k, p.innerOffset⟫ ≤ M k := by
    intro k
    have hhalf : innerShadow p S ⊆ {y | ⟪n k, y⟫ ≤ M k} := by
      unfold FitsWithin at hfit
      rw [Metric.cthickening_zero] at hfit
      refine hfit.trans (closure_minimal ?_ (isClosed_le (by fun_prop) continuous_const))
      rintro _ ⟨v, hv, rfl⟩
      have e : ⟪n k, proj_xyL (PoseLike.outer p v)⟫ = ⟪d k, v⟫ := hproj k v
      simpa only [Set.mem_ofPred_eq, e] using hM k v hv
    have h1 : ⟪n k, proj_xyL (PoseLike.inner p (vk k))⟫ ≤ M k := hhalf ⟨vk k, hvk k, rfl⟩
    rwa [MatrixPose.inner_apply, map_add, proj_inject_xy, inner_add_right, hinner, hproj] at h1
  have hcancel : ∑ k, lam k * ⟪n k, p.innerOffset⟫ = 0 := by
    have : ∑ k, lam k * ⟪n k, p.innerOffset⟫ = ⟪∑ k, lam k • n k, p.innerOffset⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_left]
      simp
    rw [this, hbal', inner_zero_left]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hle k) (hlam k)
  simp only [mul_add, Finset.sum_add_distrib, hcancel, add_zero] at hsum
  linarith

namespace KCap

open Noperts.Pipeline.KCap.PVec

/-- As `balanced_pose_not_rupert_hull`, but with a positive witness sum, and for fits with contact. -/
theorem balanced_pose_not_fits_hull {ι : Type} [Fintype ι] (V : List (Fin 3 → ℝ)) (S : Set ℝ³)
    (hS : S = convexHull ℝ {v | ∃ vj ∈ V, v = Cap.toEuc vj})
    (p : MatrixPose) (u : Fin 3 → ℝ) (ξ : ℝ) (hview : p.view = ξ • u)
    (w : Fin 3 → ℝ) (hR : p.relativeRotation = cayleyMatrix (w 0) (w 1) (w 2))
    (c : ι → Fin 3 → ℝ) (lam : ι → ℝ) (i j : ι → Fin 3 → ℝ)
    (hlam : ∀ k, 0 ≤ lam k) (hbal : ∑ k, lam k • rcross u (c k) = 0)
    (hi : ∀ k, Cap.toEuc (i k) ∈ S)
    (hmax : ∀ k, ∀ v ∈ V, rdot v (rcross u (c k)) ≤ rdot (j k) (rcross u (c k)))
    (hP : 0 < ∑ k, lam k * (rdot (rcayleyNum w (i k)) (rcross u (c k)) -
      (1 + rdot w w) * rdot (j k) (rcross u (c k)))) :
    ¬ FitsWithin 0 p S := by
  set Rm := cayleyMatrix (w 0) (w 1) (w 2)
  set d : ι → Fin 3 → ℝ := fun k => rcross u (c k)
  have hD : 0 < 1 + rdot w w := by
    have : 0 ≤ rdot w w := by simp only [rdot]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
    linarith
  have hmulE : ∀ v : Fin 3 → ℝ, Rm.toEuclideanLin (Cap.toEuc v) = Cap.toEuc (Rm.mulVec v) := by
    intro v; simp [Matrix.toLpLin_apply, Cap.toEuc]
  refine not_fitsWithin_zero_of_balanced_support p S (fun k => Cap.toEuc (d k)) lam (fun k => rdot (j k) (d k))
    (fun k => Cap.toEuc (i k)) ?_ hlam ?_ ?_ hi ?_
  · intro k
    have h2 : (p.outerRot.val.toEuclideanLin (Cap.toEuc (d k))) 2 = rdot p.view (d k) := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Cap.toEuc, rdot,
        MatrixPose.view]
    have h3 : rdot (ξ • u) (d k) = ξ * rdot u (d k) := by simp only [rdot, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, hview, h3, rdot_rcross_self', mul_zero]
  · have : ∑ k, lam k • Cap.toEuc (d k) = Cap.toEuc (∑ k, lam k • d k) := by simp [Cap.toEuc]
    rw [this]
    simp only [d]
    rw [hbal]
    rfl
  · intro k v hv
    rw [hS] at hv
    revert v
    apply Cap.inner_le_of_mem_convexHull
    rintro v ⟨vj, hvj, rfl⟩
    rw [toEuc_inner, rdot_comm']
    exact hmax k vj hvj
  · rw [hR]
    simp only [hmulE, toEuc_inner]
    have hterm : ∀ k, lam k * (rdot (rcayleyNum w (i k)) (d k) - (1 + rdot w w) * rdot (j k) (d k)) =
        (1 + rdot w w) * (lam k * rdot (d k) (Rm.mulVec (i k)) - lam k * rdot (j k) (d k)) := by
      intro k
      rw [rcayleyNum_eq']
      have : rdot ((1 + rdot w w) • Rm.mulVec (i k)) (d k) = (1 + rdot w w) * rdot (d k) (Rm.mulVec (i k)) := by
        simp only [rdot, Pi.smul_apply, smul_eq_mul]; ring
      rw [this]; ring
    have hP' : 0 < (1 + rdot w w) * ∑ k, (lam k * rdot (d k) (Rm.mulVec (i k)) - lam k * rdot (j k) (d k)) := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => hterm k]
      exact hP
    have h := (mul_pos_iff_of_pos_left hD).mp hP'
    rw [Finset.sum_sub_distrib] at h
    linarith

variable {K : Type} [ExactScalarOps K]

/-- `q` is positive at the points of the box where the variables in `vars` are positive: All Bernstein coefficients are
positive, or they are nonnegative and `q` is positive at the corners of the box where these variables are not 0. -/
def posOffOn (vars : List (Fin 5)) (q : KPoly K 5) (box : Box) : Bool :=
  let m := KPoly.lowerDeg 5 (degs q) q box
  decide (0 < m) || (decide (0 ≤ m) && KPoly.cornerPos 5 (degs q) (fun i => vars.contains i) q box)

theorem posOffOn_sound [ExactScalarVal K] {vars : List (Fin 5)} {q : KPoly K 5} {box : Box}
    (h : posOffOn vars q box = true) (hw : ∀ i, 0 ≤ (box i).2) {y : Fin 5 → ℝ} (hy : KPoly.InBox box y)
    (hv : ∀ i ∈ vars, 0 < y i) : 0 < KPoly.eval 5 q y := by
  simp only [posOffOn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact lt_of_lt_of_le (by exact_mod_cast h) (KPoly.lowerDeg_le_eval 5 (degs q) q box y hw hy)
  · exact KPoly.cornerPos_sound 5 _ _ q box y hw hy h1 h2 fun i hi => hv i (by simpa using hi)

theorem eval_nonneg_of_posOffOn [ExactScalarVal K] {vars : List (Fin 5)} {q : KPoly K 5} {box : Box}
    (h : posOffOn vars q box = true) (hw : ∀ i, 0 ≤ (box i).2) {y : Fin 5 → ℝ} (hy : KPoly.InBox box y) :
    0 ≤ KPoly.eval 5 q y := by
  have h0 : 0 ≤ KPoly.lowerDeg 5 (degs q) q box := by
    simp only [posOffOn, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.elim le_of_lt And.left
  exact le_trans (by exact_mod_cast h0) (KPoly.lowerDeg_le_eval 5 (degs q) q box y hw hy)

/-- The largest powers of the variables in `vars` divided out. -/
def divVars (vars : List (Fin 5)) (q : KPoly K 5) : KPoly K 5 := vars.foldl (fun q i => KPoly.divOut 5 i 64 q) q

theorem eval_pos_of_divVars [ExactScalarVal K] (vars : List (Fin 5)) (y : Fin 5 → ℝ) (hv : ∀ i ∈ vars, 0 < y i)
    (q : KPoly K 5) (h : 0 < KPoly.eval 5 (divVars vars q) y) : 0 < KPoly.eval 5 q y := by
  unfold divVars at h
  induction vars generalizing q with
  | nil => simpa using h
  | cons i vs ih =>
    simp only [List.foldl_cons] at h
    have h1 := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)) _ h
    obtain ⟨m, hm⟩ := KPoly.eval_divOut 5 i y 64 q
    rw [hm]
    exact mul_pos (pow_pos (hv i List.mem_cons_self) m) h1

/-- For `Leaf.checkBy`, whose test of a tuple polynomial `q` is that `red q` has nonnegative Bernstein coefficients on the box:
0 if `q`, divided by the variables in `vars`, is positive where these variables are, and -1 otherwise. -/
def strictRed (vars : List (Fin 5)) (box : Box) (q : KPoly K 5) : KPoly K 5 :=
  if posOffOn vars (divVars vars q) box then KPoly.zero 5 else KPoly.scale 5 (-1) kOne

theorem posOffOn_of_strictRed [ExactScalarVal K] {vars : List (Fin 5)} {box : Box} {q : KPoly K 5} {y : Fin 5 → ℝ}
    (h : 0 ≤ KPoly.eval 5 (strictRed vars box q) y) : posOffOn vars (divVars vars q) box = true := by
  by_contra hn
  rw [strictRed, ite_eq_right hn, KPoly.eval_scale, eval_kOne] at h
  norm_num at h

/-- **A strictly checked leaf excludes fits with contact** at the points where the variables in `vars` are positive. -/
theorem Leaf.checkBy_strict_sound [ExactScalarVal K] (uP wP : PVec K) (vars : List (Fin 5))
    (V : Array (KVec K)) (l : Leaf) (box : Box)
    (h : l.checkBy V (strictRed vars box) (chartDataOf uP wP V) box = true) (hw : ∀ i, 0 ≤ (box i).2)
    (y : Fin 5 → ℝ) (hy : KPoly.InBox box y) (hv : ∀ i ∈ vars, 0 < y i)
    (S : Set ℝ³) (hS : S = convexHull ℝ {v | ∃ vj ∈ V.toList.map kval, v = Cap.toEuc vj})
    (p : MatrixPose) (ξ : ℝ) (hview : p.view = ξ • uP.eval y)
    (hR : p.relativeRotation = cayleyMatrix (wP.eval y 0) (wP.eval y 1) (wP.eval y 2)) :
    ¬ FitsWithin 0 p S := by
  obtain ⟨e, -, c, lam, i, j, hck, hlam, hbal, -, hi, hmax, hval⟩ :=
    l.checkBy_witness uP wP _ V box h hw y hy S hS
  have h1 := posOffOn_of_strictRed (eval_lowerDeg_nonneg hck hw hy)
  exact balanced_pose_not_fits_hull (V.toList.map kval) S hS p _ ξ hview _ hR c lam i j hlam hbal hi hmax
    (hval ▸ eval_pos_of_divVars vars y hv _ (posOffOn_sound h1 hw hy hv))

end KCap

end Noperts.Pipeline
