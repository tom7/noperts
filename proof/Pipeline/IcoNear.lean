module

public import Pipeline.IcoInstance
public import Pipeline.Similarity
public import Pipeline.Similar

@[expose] public section

/-!
# Moving an icosahedral model

If a model is strictly inside the ball of models that the certificates cover, its base points can be moved a
little, and every model is not Rupert.  So a motion of the base points that keeps one distance and changes
another shows that the solid is not an isolated nopert.
-/

namespace Noperts.Pipeline.IModel

open Noperts Noperts.Pipeline Filter
open scoped Topology Matrix

set_option linter.concreteInstances false

variable [IcosahedralSolid]

/-- Boxes that pass the closeness check with `5 · 10⁻¹⁶` in place of `6 · 10⁻¹⁶` give a model strictly inside the
ball. -/
theorem norm_orbit_sub_lt (P : IModel) (B : IOrbitIndex → RatBox) (hB : ∀ o, (B o).Mem (P.v0 o))
    (hcheck : ∀ i : VertexIndex, ∑ r, sqDistBound (imageLo (vElem i.val) (B (vOrbit i.val)) r)
      (imageHi (vElem i.val) (B (vOrbit i.val)) r) (rationalVertex i r) ≤ (5 / 10 ^ 16 : ℚ) ^ 2)
    (herr : modelErrorQ = 6 / 10 ^ 16) (i : VertexIndex) :
    ‖P.orbit i.val - toR3 (rationalVertex i)‖ < (modelErrorQ : ℝ) := by
  set b := B (vOrbit i.val)
  have hsq : ‖P.orbit i.val - toR3 (rationalVertex i)‖ ^ 2 ≤ (5 / 10 ^ 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    have hb : ∀ r, (P.orbit i.val r - rationalVertex i r) ^ 2 ≤
        (sqDistBound (imageLo (vElem i.val) b r) (imageHi (vElem i.val) b r) (rationalVertex i r) : ℝ) :=
      fun r => sq_le_sqDistBound (image_mem _ b (hB _) r)
    have hiR := (Rat.cast_le (K := ℝ)).mpr (hcheck i)
    push_cast at hiR
    calc ∑ r, ‖(P.orbit i.val - toR3 (rationalVertex i)) r‖ ^ 2
        = ∑ r, (P.orbit i.val r - rationalVertex i r) ^ 2 := by
          simp [toR3, Real.norm_eq_abs, sq_abs]
      _ ≤ _ := Finset.sum_le_sum fun r _ => hb r
      _ ≤ _ := hiR
  have h := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  rw [herr]
  push_cast
  exact h.trans_lt (by norm_num)

/-- Vertices of a model with far apart rational vertices are distinct. -/
theorem orbit_ne (P : IModel) (herr : modelErrorQ = 6 / 10 ^ 16) (a b : VertexIndex)
    (h : 1 / 1000 < |rationalVertex a 0 - rationalVertex b 0|) : P.orbit a.val ≠ P.orbit b.val := by
  intro e
  have h1 : |P.orbit a.val 0 - (rationalVertex a 0 : ℝ)| ≤ (modelErrorQ : ℝ) :=
    (PiLp.norm_apply_le (P.orbit a.val - toR3 (rationalVertex a)) 0).trans (P.close a)
  have h2 : |P.orbit b.val 0 - (rationalVertex b 0 : ℝ)| ≤ (modelErrorQ : ℝ) :=
    (PiLp.norm_apply_le (P.orbit b.val - toR3 (rationalVertex b)) 0).trans (P.close b)
  have he : (modelErrorQ : ℝ) = 6 / 10 ^ 16 := by rw [herr]; norm_num
  rw [e, he] at h1
  rw [he] at h2
  have h3 := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h3
  have h4 := abs_sub_le (rationalVertex a 0 : ℝ) (P.orbit b.val 0) (rationalVertex b 0 : ℝ)
  rw [abs_sub_comm] at h1
  linarith

/-- **Noperts near a solid with an icosahedral model.**  `P` is strictly inside the ball, its vertex `a` is the
image of the point `v a` under the similarity `x ↦ s • M x`, and the motion `d` of the base points keeps the
distance from vertex `k` to vertex `m` and moves vertices `i` and `j` differently. -/
theorem exists_nopert_not_similar_near (P : IModel)
    (hstrict : ∀ a : VertexIndex, ‖P.orbit a.val - toR3 (rationalVertex a)‖ < (modelErrorQ : ℝ))
    (hR : ∀ Q : IModel, ¬ IsRupert Q.toC5.verts)
    (d : IOrbitIndex → ℝ³) (hd : ∀ o : IOrbitIndex, ∀ h ∈ icoStab o.val, (ico h).toEuclideanLin (d o) = d o)
    (s : ℝ) (hs : 0 < s) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (v : VertexIndex → ℝ³) (hv : ∀ a : VertexIndex, P.orbit a.val = s • M.toEuclideanLin (v a))
    (i j k m : VertexIndex) (hkm : P.orbit k.val ≠ P.orbit m.val)
    (hu : (ico (vElem k.val)).toEuclideanLin (d (vOrbit k.val)) =
      (ico (vElem m.val)).toEuclideanLin (d (vOrbit m.val)))
    (hij : (ico (vElem i.val)).toEuclideanLin (d (vOrbit i.val)) ≠
      (ico (vElem j.val)).toEuclideanLin (d (vOrbit j.val)))
    (hcop : ¬ Coplanar ℝ (Finset.univ.image v : Set ℝ³)) {ε : ℝ} (hε : 0 < ε) :
    ∃ v' : VertexIndex → ℝ³, IsNopert (Finset.univ.image v') ∧ (∀ a, dist (v' a) (v a) < ε) ∧
      ¬ Similar (Finset.univ.image v') (Finset.univ.image v) := by
  set A := M.toEuclideanLin with hA
  set B := Mᵀ.toEuclideanLin with hBd
  have hAB : ∀ x, A (B x) = x := fun x => by
    rw [hA, hBd, ← toEuclideanLin_mul, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hM]
    simp
  have hBA : ∀ x, B (A x) = x := fun x => by
    rw [hA, hBd, ← toEuclideanLin_mul, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hM]
    simp
  have hBinj : Function.Injective B := Function.LeftInverse.injective hAB
  set u : VertexIndex → ℝ³ := fun a => s⁻¹ • B ((ico (vElem a.val)).toEuclideanLin (d (vOrbit a.val))) with hudef
  refine Noperts.exists_nopert_not_similar_near v u i j k m ?_ ?_ ?_ hcop ?_ hε
  · intro e
    exact hkm (by rw [hv, hv, e])
  · simp only [hudef, hu]
  · intro e
    have := congrArg (fun x => s • x) e
    simp only [hudef, smul_inv_smul₀ hs.ne'] at this
    exact hij (hBinj this)
  · have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a : VertexIndex, ‖P.orbit a.val +
        t • (ico (vElem a.val)).toEuclideanLin (d (vOrbit a.val)) - toR3 (rationalVertex a)‖ < (modelErrorQ : ℝ) := by
      refine eventually_all.mpr fun a => ?_
      have hl := (tendsto_pi_nhds.mp (tendsto_line (fun a : VertexIndex => P.orbit a.val)
        (fun a => (ico (vElem a.val)).toEuclideanLin (d (vOrbit a.val)))) a).sub_const (toR3 (rationalVertex a))
      exact hl.norm.eventually_lt_const (hstrict a)
    filter_upwards [h] with t ht hr
    have key : ∀ a : VertexIndex, (ico (vElem a.val)).toEuclideanLin (P.v0 (vOrbit a.val) + t • d (vOrbit a.val)) =
        P.orbit a.val + t • (ico (vElem a.val)).toEuclideanLin (d (vOrbit a.val)) := fun a => by
      rw [map_add, map_smul]; rfl
    let Q : IModel :=
      { v0 := fun o => P.v0 o + t • d o
        fixed := fun o g hg => by rw [map_add, map_smul, P.fixed o g hg, hd o g hg]
        close := fun a => by rw [key]; exact (ht a).le }
    apply hR Q
    have := isRupert_image_similarity 0 s hs M hM _ hr
    rw [Finset.image_image] at this
    have e : Q.toC5.verts = Finset.univ.image ((fun x => (0 : ℝ³) + s • M.toEuclideanLin x) ∘ fun a => v a + t • u a) := by
      refine Finset.image_congr fun a _ => ?_
      rw [toC5_vertex]
      change (ico (vElem a.val)).toEuclideanLin (P.v0 (vOrbit a.val) + t • d (vOrbit a.val)) = _
      rw [key, hv]
      simp only [Function.comp_apply, zero_add, hudef, ← hA, map_add, map_smul, hAB]
      rw [smul_add, smul_comm s t, smul_inv_smul₀ hs.ne']
    rw [e]
    exact this

end Noperts.Pipeline.IModel
