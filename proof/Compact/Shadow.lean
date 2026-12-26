module

public import Compact.Defs
public import Nopert

@[expose] public section

/-!
# From shadows to inequalities

`InsideM` is `Inside` for a rotation matrix. Here `I` and `O` are the orientations of the inner and the outer copy, and `o` is an offset. In the body frame of the outer copy, the
view is the third row of `O`, and the relative rotation is `Oᵀ I`. A pose with the Rupert property gives strict inequalities (`insideM_of_rupert`), a shadow that fits, perhaps
with contact, gives weak ones (`insideM_of_fits`).
-/

namespace Compact

open scoped Matrix

variable {J : Type*}

/-- `Inside` for a rotation matrix. -/
def InsideM (r : ℝ → ℝ → Prop) (V : J → Fin 3 → ℝ) (n : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ τ : Fin 3 → ℝ, ∀ d : Fin 3 → ℝ, d ⬝ᵥ n = 0 → d ≠ 0 → ∀ i, ∃ j, r (d ⬝ᵥ (R *ᵥ V i) + d ⬝ᵥ τ) (d ⬝ᵥ V j)

variable [Fintype J] (V : J → Fin 3 → ℝ)

/-- The vertices as points of Euclidean space. -/
noncomputable def verts : Finset ℝ³ := Finset.univ.image fun j => WithLp.toLp 2 (V j)

/-- The vertices of a solid as points of Euclidean space. -/
noncomputable abbrev Solid.verts (P : Solid) : Finset ℝ³ := Compact.verts P.vert

theorem Solid.card_verts_le (P : Solid) : P.verts.card ≤ P.pts.length := Finset.card_image_le.trans (by simp)

/-- To compare `verts` with a set of vertices that is defined in another way. -/
theorem Solid.verts_eq (P : Solid) {n : ℕ} (hn : P.pts.length = n) {f : Fin n → ℝ³} (h : ∀ i, f i = WithLp.toLp 2 (vec (P.pts.getD i (0, 0, 0)))) :
    P.verts = Finset.univ.image f := by
  subst hn
  refine Finset.image_congr fun i _ => ?_
  show WithLp.toLp 2 (vec P.pts[i]) = f i
  rw [h, ← List.getElem_eq_getD (h := i.2)]; rfl

/-- The vertices as a list. -/
theorem Solid.verts_eq_toFinset (P : Solid) : P.verts = (P.pts.map fun v => WithLp.toLp 2 (vec v)).toFinset := by
  ext x
  simp only [Compact.verts, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨j, h⟩ => ⟨_, List.get_mem _ j, h⟩, fun ⟨v, hv, h⟩ => let ⟨j, hj⟩ := List.mem_iff_get.mp hv; ⟨j, by rw [← h, ← hj]; rfl⟩⟩

variable [Nonempty J]

/-- Each linear functional has its maximum over the hull at a vertex. -/
theorem exists_vertex_ge (d : Fin 3 → ℝ) : ∃ j, ∀ v ∈ convexHull ℝ (verts V : Set ℝ³), d ⬝ᵥ WithLp.ofLp v ≤ d ⬝ᵥ V j := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => d ⬝ᵥ V j
  refine ⟨j, fun v hv => convexHull_min (t := {v : ℝ³ | d ⬝ᵥ WithLp.ofLp v ≤ d ⬝ᵥ V j}) ?_ ?_ hv⟩
  · intro w hw
    simp only [verts, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hw
    obtain ⟨i, rfl⟩ := hw
    exact hj i
  · exact convex_halfSpace_le ⟨fun x y => by simp [dotProduct_add], fun c x => by simp [dotProduct_smul]⟩ _

variable {V}

/-- A pose with the Rupert property is a passage. -/
theorem insideM_of_rupert {I O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : {x | ∃ p ∈ convexHull ℝ (verts V : Set ℝ³), o + proj_xy (I.toEuclideanLin p) = x} ⊆
      interior {x | ∃ p ∈ convexHull ℝ (verts V : Set ℝ³), proj_xy (O.toEuclideanLin p) = x}) : InsideM (· < ·) V (O 2) (Oᵀ * I) := by
  refine ⟨Oᵀ *ᵥ ![o 0, o 1, 0], fun d hd hd0 i => ?_⟩
  obtain ⟨j, hj⟩ := exists_vertex_ge V d
  refine ⟨j, ?_⟩
  -- the direction in the frame of the projection
  set m := O *ᵥ d with hm
  have hm2 : m 2 = 0 := by rw [← hd, dotProduct_comm]; rfl
  have hback : Oᵀ *ᵥ m = d := by rw [hm, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  have hdot : ∀ x, d ⬝ᵥ (Oᵀ *ᵥ x) = m ⬝ᵥ x := fun x => by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hpos : 0 < m 0 ^ 2 + m 1 ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h0 => hd0 ?_
    have h1 : m = 0 := by
      funext k
      fin_cases k
      · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)] : m 0 ^ 2 = 0)
      · exact pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)] : m 1 ^ 2 = 0)
      · exact hm2
    rw [← hback, h1, Matrix.mulVec_zero]
  -- a little further in this direction there is still a point of the outer shadow
  have hin := h ⟨WithLp.toLp 2 (V i), subset_convexHull ℝ _ (by simp [verts]), rfl⟩
  set y := o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (V i))) with hy
  have hc : Continuous fun t : ℝ => y + t • (!₂[m 0, m 1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
  have hev := (hc.tendsto' 0 y (by simp)).eventually (mem_interior_iff_mem_nhds.mp hin)
  obtain ⟨t, ⟨p, hp, hpt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hpt
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hpt
  simp [hy, proj_xy, Matrix.toLpLin_apply] at h0 h1
  have hle := hj p hp
  have e : d ⬝ᵥ WithLp.ofLp p = m ⬝ᵥ (O *ᵥ WithLp.ofLp p) := by rw [← hdot, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  rw [e] at hle
  rw [← Matrix.mulVec_mulVec, hdot, hdot]
  refine lt_of_lt_of_le ?_ hle
  have ht' := mul_pos (Set.mem_Ioi.mp ht) hpos
  simp only [dotProduct, Fin.sum_univ_three, hm2, h0, h1]
  simp
  nlinarith

/-- A shadow that fits into the closed shadow. -/
theorem insideM_of_fits {I O : Matrix (Fin 3) (Fin 3) ℝ} (hO : Oᵀ * O = 1) {o : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ i, o + proj_xy (I.toEuclideanLin (WithLp.toLp 2 (V i))) ∈ convexHull ℝ (Set.range fun j => proj_xy (O.toEuclideanLin (WithLp.toLp 2 (V j))))) :
    InsideM (· ≤ ·) V (O 2) (Oᵀ * I) := by
  refine ⟨Oᵀ *ᵥ ![o 0, o 1, 0], fun d hd _ i => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => d ⬝ᵥ V j
  refine ⟨j, ?_⟩
  set m := O *ᵥ d with hm
  have hm2 : m 2 = 0 := by rw [← hd, dotProduct_comm]; rfl
  have hdot : ∀ x, d ⬝ᵥ (Oᵀ *ᵥ x) = m ⬝ᵥ x := fun x => by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hle := convexHull_min (t := {y : EuclideanSpace ℝ (Fin 2) | m 0 * y 0 + m 1 * y 1 ≤ d ⬝ᵥ V j}) (by
      rintro _ ⟨k, rfl⟩
      refine le_of_eq_of_le ?_ (hj k)
      have e : d ⬝ᵥ V k = m ⬝ᵥ (O *ᵥ V k) := by rw [← hdot, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
      rw [e]
      simp [proj_xy, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, hm2])
    (convex_halfSpace_le ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩ _) (h i)
  simp [proj_xy, Matrix.toLpLin_apply] at hle
  rw [← Matrix.mulVec_mulVec, hdot, hdot]
  simp only [dotProduct, Fin.sum_univ_three, hm2] at hle ⊢
  simp
  linarith

/-- The view and the relative rotation of two orientations. -/
theorem view_ne_zero {O : Matrix (Fin 3) (Fin 3) ℝ} (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : O 2 ≠ 0 := fun h0 => by
  have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  simpa [Matrix.mul_apply, h0] using congrFun (congrFun h1 2) 2

theorem relative_mem {I O : Matrix (Fin 3) (Fin 3) ℝ} (hI : I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hO : O ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Oᵀ * I ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hI hO ⊢
  refine ⟨Submonoid.mul_mem _ ?_ hI.1, by rw [Matrix.det_mul, Matrix.det_transpose, hI.2, hO.2, one_mul]⟩
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose, h2]

/-- If a solid is Rupert, it has a passage. -/
theorem exists_insideM_of_isRupert (h : IsRupert (verts V)) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, InsideM (· < ·) V n R := by
  obtain ⟨I, hI, o, O, hO, h⟩ := h
  have h2 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hO).1
  exact ⟨O 2, view_ne_zero hO, Oᵀ * I, relative_mem hI hO, insideM_of_rupert h2 h⟩

/-! ### Planes -/

/-- The points of a plane satisfy an equation. -/
theorem exists_normal {S : Set ℝ³} (h : Coplanar ℝ S) : ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ ∃ c, ∀ x ∈ S, a ⬝ᵥ x.ofLp = c := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨![1, 0, 0], fun h => by simpa using congrFun h 0, 0, fun _ h => absurd h (Set.notMem_empty _)⟩
  have hlt : vectorSpan ℝ S < ⊤ := lt_top_iff_ne_top.mpr fun e => by
    have := coplanar_iff_finrank_le_two.mp h
    rw [e, finrank_top, finrank_euclideanSpace_fin] at this
    omega
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have e : ∀ v : ℝ³, f v = (fun i => f (EuclideanSpace.single i 1)) ⬝ᵥ v.ofLp := fun v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp [dotProduct, mul_comm]
  refine ⟨fun i => f (EuclideanSpace.single i 1), fun h0 => hf (LinearMap.ext fun v => by rw [e, h0, zero_dotProduct, LinearMap.zero_apply]), f y, fun x hx => ?_⟩
  rw [← e, ← sub_eq_zero, ← map_sub]
  exact hle (vsub_mem_vectorSpan ℝ hx hy)

/-- The vertices of a solid aren't in a plane. -/
theorem Solid.not_coplanar (P : Solid) : ¬ Coplanar ℝ (P.verts : Set ℝ³) := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, h⟩ := P.solid
  have mem : ∀ v ∈ P.pts, WithLp.toLp 2 (vec v) ∈ P.verts := fun v hv => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine Noperts.not_coplanar_of_det3_ne_zero (mem a ha) (mem b hb) (mem c hc) (mem d hd) fun h0 => h ?_
  have h1 : ((det a b c d : ℤ) : ℝ) = 0 := by
    simp [Noperts.det3, Matrix.det_fin_three, vec] at h0
    unfold det; push_cast
    linear_combination h0
  exact_mod_cast h1

end Compact

end
