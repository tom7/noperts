module

public import DeltoidalHexecontahedron.Deformation

/-!
# A nopert with 50 vertices

Let `C` be the deltoidal hexecontahedron.  This file gives a solid `K` with 50 vertices such that

  `K - K = 2 C`.

So if `C` is a nopert, so is `K` (`MinimalityExtra.isNopert_of_differences`).

**Where `K` comes from.**  `C` is centrally symmetric.  A solid with `K - K = 2 C` is a summand of `2 C`,
so its normal fan is at most as fine as that of `C`, and its facets have support numbers `h + η_f` with
`η` odd (opposite facets move in the same direction).  Such `η` form a polytope (up to translations).
`K` is at an extreme point of it, where many edges of `C` have shrunk to length zero and vertices have
merged.  `DeltoidalHexecontahedron.Deformation` treats the `K` close to `C`, which have 62 vertices.

**The checks.**  The coordinates of the 50 points are in `ℚ(√5)`; multiplied by `1452` they are in `ℤ[√5]`.
The kernel checks the following.

* For each vertex `v` of `C`, the point `2 v` is the difference of two of the 50 points.  So `2 C ⊆ K - K`.
* For each facet `f` of `C`, with outer normal `n_f`, the width of the 50 points in the direction `n_f` is
  at most `2 h`, where `n_f · x = h` on the facet.  So `K - K ⊆ 2 C`.
* For each of the 50 points there is a direction in which it is strictly the highest.  So the points are in
  convex position.
-/

@[expose] public section

open scoped Pointwise

namespace DeltoidalHexecontahedron.FiftyVertices

open DH DeltoidalHexecontahedron.Deformation
open DeltoidalHexecontahedron.Deformation.Z5

/-! ### The data -/

/-- `1452` times the 50 points. -/
def ptsZ : Fin 50 → ZV :=
  ![![⟨0, 0⟩, ⟨990, 66⟩, ⟨1650, 594⟩],
    ![⟨330, -462⟩, ⟨990, 1518⟩, ⟨-660, -528⟩],
    ![⟨330, 990⟩, ⟨990, 66⟩, ⟨-1320, 396⟩],
    ![⟨0, 0⟩, ⟨990, 66⟩, ⟨1650, -2310⟩],
    ![⟨330, -462⟩, ⟨990, -1386⟩, ⟨-660, -528⟩],
    ![⟨330, -1914⟩, ⟨990, 66⟩, ⟨-1320, 396⟩],
    ![⟨1320, -396⟩, ⟨2640, 660⟩, ⟨-660, -528⟩],
    ![⟨960, 504⟩, ⟨990, 66⟩, ⟨-150, 738⟩],
    ![⟨-660, -528⟩, ⟨2640, 660⟩, ⟨-660, -528⟩],
    ![⟨1980, 132⟩, ⟨990, 66⟩, ⟨-2310, 330⟩],
    ![⟨0, 0⟩, ⟨2970, 198⟩, ⟨-1650, -594⟩],
    ![⟨1320, -396⟩, ⟨-660, -528⟩, ⟨-660, -528⟩],
    ![⟨-1320, -1056⟩, ⟨990, 66⟩, ⟨-330, 462⟩],
    ![⟨0, 0⟩, ⟨-990, -66⟩, ⟨-1650, -594⟩],
    ![⟨-660, -528⟩, ⟨-660, -528⟩, ⟨-660, -528⟩],
    ![⟨-2340, -684⟩, ⟨990, 66⟩, ⟨-2130, 606⟩],
    ![⟨440, 352⟩, ⟨990, 66⟩, ⟨770, 858⟩],
    ![⟨330, -462⟩, ⟨1320, 1056⟩, ⟨990, 66⟩],
    ![⟨1540, 264⟩, ⟨2200, 308⟩, ⟨-1320, 396⟩],
    ![⟨-880, -704⟩, ⟨990, 66⟩, ⟨-110, 1122⟩],
    ![⟨330, -462⟩, ⟨3080, 528⟩, ⟨-1430, -418⟩],
    ![⟨1540, 264⟩, ⟨-220, -176⟩, ⟨-1320, 396⟩],
    ![⟨1540, -220⟩, ⟨990, 66⟩, ⟨-2530, -330⟩],
    ![⟨330, -462⟩, ⟨660, -924⟩, ⟨990, 66⟩],
    ![⟨-880, -1188⟩, ⟨2200, 308⟩, ⟨-1320, 396⟩],
    ![⟨-1980, -132⟩, ⟨990, 66⟩, ⟨-1650, -594⟩],
    ![⟨330, -462⟩, ⟨-1100, -396⟩, ⟨-1430, -418⟩],
    ![⟨-880, -1188⟩, ⟨-220, -176⟩, ⟨-1320, 396⟩],
    ![⟨1815, -363⟩, ⟨0, 726⟩, ⟨1815, 363⟩],
    ![⟨-660, 924⟩, ⟨2970, 198⟩, ⟨2970, -1254⟩],
    ![⟨660, 528⟩, ⟨660, 528⟩, ⟨660, 528⟩],
    ![⟨-3630, 726⟩, ⟨-990, 1386⟩, ⟨1980, 132⟩],
    ![⟨660, 528⟩, ⟨1320, -396⟩, ⟨660, 528⟩],
    ![⟨1815, -363⟩, ⟨1980, -594⟩, ⟨1815, 363⟩],
    ![⟨1320, -1848⟩, ⟨2970, 198⟩, ⟨2970, -1254⟩],
    ![⟨2145, -99⟩, ⟨2805, -297⟩, ⟨-1320, -330⟩],
    ![⟨-3630, 726⟩, ⟨2970, -1254⟩, ⟨1980, 132⟩],
    ![⟨2145, -99⟩, ⟨-825, 429⟩, ⟨-1320, -330⟩],
    ![⟨-660, 924⟩, ⟨-990, -66⟩, ⟨2970, -1254⟩],
    ![⟨-1485, -825⟩, ⟨2805, -297⟩, ⟨-1320, 1122⟩],
    ![⟨-1815, 363⟩, ⟨1980, 858⟩, ⟨-1815, -363⟩],
    ![⟨-1485, -825⟩, ⟨-825, 429⟩, ⟨-1320, 1122⟩],
    ![⟨1320, -1848⟩, ⟨-990, -66⟩, ⟨2970, -1254⟩],
    ![⟨-2970, -198⟩, ⟨4950, -1122⟩, ⟨660, -924⟩],
    ![⟨-1815, 363⟩, ⟨0, -726⟩, ⟨-1815, -363⟩],
    ![⟨-2970, -198⟩, ⟨-2970, 1254⟩, ⟨660, -924⟩],
    ![⟨-210, -1290⟩, ⟨540, 828⟩, ⟨-450, 762⟩],
    ![⟨1110, -234⟩, ⟨2760, 360⟩, ⟨-1770, -294⟩],
    ![⟨-210, -1290⟩, ⟨1440, -696⟩, ⟨-450, 762⟩],
    ![⟨1110, -234⟩, ⟨-780, -228⟩, ⟨-1770, -294⟩]]

def posL : List ℕ := [
  0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5,
  0, 6, 7, 0, 6, 7, 0, 8, 9, 0, 8, 9, 10, 11, 12, 10, 11, 12, 13, 14, 15, 13, 14, 15,
  16, 17, 18, 19, 20, 21, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 22, 23, 24, 25, 26, 27,
  28, 29, 30, 31, 6, 32, 33, 34, 35, 36, 8, 37, 10, 38, 39, 40, 11, 41, 13, 42, 43, 44, 14, 45,
  30, 30, 30, 46, 47, 32, 32, 46, 47, 48, 8, 49, 47, 32, 46, 8, 49, 48, 49, 48, 8, 14, 14, 14]

def negL : List ℕ := [
  3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5, 0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2,
  13, 14, 15, 13, 14, 15, 10, 11, 12, 10, 11, 12, 0, 8, 9, 0, 8, 9, 0, 6, 7, 0, 6, 7,
  25, 26, 27, 22, 23, 24, 25, 26, 27, 22, 23, 24, 19, 20, 21, 16, 17, 18, 19, 20, 21, 16, 17, 18,
  44, 14, 45, 13, 42, 43, 40, 11, 41, 10, 38, 39, 36, 8, 37, 33, 34, 35, 31, 6, 32, 28, 29, 30,
  14, 14, 14, 49, 48, 8, 8, 49, 48, 47, 32, 46, 48, 8, 49, 32, 46, 47, 46, 47, 32, 30, 30, 30]

def supL : List ℕ := [
  0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 4, 5, 3, 4, 5,
  16, 17, 18, 19, 6, 21, 16, 17, 6, 19, 8, 11, 10, 23, 24, 8, 11, 27, 13, 23, 8, 14, 14, 14,
  7, 0, 6, 12, 10, 11, 7, 0, 6, 12, 10, 11, 9, 0, 8, 15, 13, 14, 9, 0, 8, 15, 13, 14]

def dirL : List ℕ := [
  0, 1, 2, 12, 13, 14, 25, 26, 31, 32, 36, 37, 38, 42, 43, 44, 48, 49, 50, 51, 52, 53, 60, 61,
  62, 63, 64, 65, 72, 73, 74, 75, 77, 78, 79, 80, 81, 83, 85, 86, 87, 89, 91, 92, 93, 95, 99, 100,
  105, 107]

/-- The number of the point of `K` that is used for the positive end of `2 v`, `v` the vertex `t` of `C`. -/
def posI (t : T) : Fin 50 := Fin.ofNat 50 (posL.getD (t.1.val * 24 + t.2.1.val * 3 + t.2.2.val) 0)
/-- The number of the point of `K` that is used for the negative end of `2 v`. -/
def negI (t : T) : Fin 50 := Fin.ofNat 50 (negL.getD (t.1.val * 24 + t.2.1.val * 3 + t.2.2.val) 0)
/-- The number of a highest point of `K` in the direction of the normal of the facet `f`. -/
def supI (f : F) : Fin 50 := Fin.ofNat 50 (supL.getD (f.1.val * 24 + f.2.1.val * 3 + f.2.2.val) 0)
/-- A vertex `v` of `C` such that the point `i` of `K` is strictly the highest in the direction `v`. -/
def dirT (i : Fin 50) : T := tOf (dirL.getD i.val 0)

/-! ### The checks -/

/-- `n` times the number `a`. -/
def mulN (n : ℤ) (a : Z5) : Z5 := ⟨n * a.re, n * a.im⟩

theorem val_mulN (n : ℤ) (a : Z5) : (mulN n a).val = n * a.val := by
  simp only [mulN, val]; push_cast; ring

theorem diff_ok : (allT.all fun t => veq (fun k => sub (ptsZ (posI t) k) (ptsZ (negI t) k))
    fun k => mulN 22 (vZ t k)) = true := by decide +kernel

theorem width_ok : (allF.all fun f =>
    decide (sub (dotZ (nZ f) (ptsZ (supI f))) (mulN (-1) (dotZ (nZ (negF f)) (ptsZ (supI (negF f))))) =
      mulN 22 hZ) &&
    (List.finRange 50).all fun i => decide (dotZ (nZ f) (ptsZ i) = dotZ (nZ f) (ptsZ (supI f))) ||
      pos (sub (dotZ (nZ f) (ptsZ (supI f))) (dotZ (nZ f) (ptsZ i)))) = true := by decide +kernel

theorem sharp_ok : ((List.finRange 50).all fun i => (List.finRange 50).all fun j => decide (i = j) ||
    pos (sub (dotZ (vZ (dirT i)) (ptsZ i)) (dotZ (vZ (dirT i)) (ptsZ j)))) = true := by decide +kernel

/-! ### The solid -/

/-- The point number `i`. -/
noncomputable def pt (i : Fin 50) : ℝ³ := (1 / 1452 : ℝ) • rv (ptsZ i)

/-- The solid `K`: the hull of these 50 points. -/
noncomputable def K : Finset ℝ³ := Finset.univ.image pt

theorem mem_K (i : Fin 50) : pt i ∈ K := Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem dot_pt (a : ZV) (i : Fin 50) : dotR (rv a) (pt i) = (dotZ a (ptsZ i)).val / 1452 := by
  rw [pt, dotR_smul, val_dotZ]; ring

theorem sharp {i j : Fin 50} (h : i ≠ j) :
    dotR (rv (vZ (dirT i))) (pt j) < dotR (rv (vZ (dirT i))) (pt i) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp sharp_ok i (List.mem_finRange i)) j
    (List.mem_finRange j)
  simp only [Bool.or_eq_true, decide_eq_true_eq, h, false_or] at h1
  have h2 := val_pos h1
  rw [val_sub] at h2
  rw [dot_pt, dot_pt]
  linarith

theorem pt_injective : Function.Injective pt := by
  intro i j he
  by_contra h
  have h1 := sharp h
  rw [he] at h1
  exact lt_irrefl _ h1

theorem card_K : K.card = 50 := by
  rw [K, Finset.card_image_of_injective _ pt_injective, Finset.card_univ, Fintype.card_fin]

theorem convexIndependent_K : ConvexIndependent ℝ ((↑) : K → ℝ³) := by
  refine (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (K : Set ℝ³))).mpr fun x hx hmem => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  set a := rv (vZ (dirT i))
  have hconv : Convex ℝ {y : ℝ³ | dotR a y < dotR a (pt i)} :=
    convex_halfSpace_lt (f := dotR a) ⟨dotR_add _, fun c x => dotR_smul _ _ _⟩ _
  refine absurd (convexHull_min ?_ hconv hmem) (lt_irrefl (dotR a (pt i)))
  rintro y ⟨hy, hne⟩
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact sharp fun he => hne (he ▸ rfl)

theorem dot_pt_le (f : F) (i : Fin 50) :
    dotR (nR f) (pt i) ≤ dotR (nR f) (pt (supI f)) := by
  have h1 := List.all_eq_true.mp width_ok f (mem_allF f)
  simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 i (List.mem_finRange i)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
  rw [nR, dot_pt, dot_pt]
  rcases h2 with h2 | h2
  · rw [h2]
  · have h3 := val_pos h2
    rw [val_sub] at h3
    linarith

/-- The width of `K` in the direction of a facet normal of `C` is that of `2 C`. -/
theorem width (f : F) : dotR (nR f) (pt (supI f)) + dotR (nR (negF f)) (pt (supI (negF f))) = 2 * h := by
  have h1 := List.all_eq_true.mp width_ok f (mem_allF f)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 := congrArg Z5.val h1.1
  rw [val_sub, val_mulN, val_mulN, val_hZ] at h2
  push_cast at h2
  rw [nR, nR, dot_pt, dot_pt]
  linarith

theorem pt_sub_pt (t : T) : pt (posI t) - pt (negI t) = (2 : ℝ) • mcPoint t.1 t.2.1 t.2.2 := by
  have h1 := eq_of_veq (List.all_eq_true.mp diff_ok t (mem_allT t))
  have h2 : rv (ptsZ (posI t)) - rv (ptsZ (negI t)) = (22 : ℝ) • rv (vZ t) := by
    ext k
    have h3 := congrArg Z5.val (congrFun h1 k)
    rw [val_sub, val_mulN] at h3
    simpa [rv] using h3
  rw [pt, pt, ← smul_sub, h2, rv_vZ, smul_smul, smul_smul]
  norm_num

/-- **The difference body of `K` is twice the deltoidal hexecontahedron.** -/
theorem hull_differences :
    convexHull ℝ (twice : Set ℝ³) = convexHull ℝ {x | ∃ a ∈ K, ∃ b ∈ K, x = a - b} := by
  apply subset_antisymm
  · refine convexHull_mono ?_
    rw [twice, Finset.coe_image, coe_mcCooey]
    rintro _ ⟨_, ⟨g, σ, k, rfl⟩, rfl⟩
    exact ⟨_, mem_K _, _, mem_K _, (pt_sub_pt (g, σ, k)).symm⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    have h1 : (1 / 2 : ℝ) • (pt i - pt j) ∈ convexHull ℝ deltoidalHexecontahedron := by
      refine mem_hull_of_facets fun f => ?_
      have h2 := dot_pt_le f i
      have h3 := dot_pt_le (negF f) j
      have h4 := width f
      simp only [nR_neg, dotR_neg] at h3 h4
      rw [dotR_smul, dotR_sub]
      linarith
    have h2 : (twice : Set ℝ³) = (2 : ℝ) • deltoidalHexecontahedron := by
      rw [twice, Finset.coe_image, coe_mcCooey]; rfl
    rw [h2, convexHull_smul]
    exact ⟨_, h1, by simp [smul_smul]⟩

/-- `K` does not lie in a plane, since `2 C` does not. -/
theorem not_coplanar_K : ¬ Coplanar ℝ (K : Set ℝ³) := by
  intro hK
  refine not_coplanar_of_isDeltoidalHexecontahedron isDeltoidalHexecontahedron_twice ?_
  rw [coplanar_iff_finrank_le_two] at hK ⊢
  refine (Submodule.finrank_mono ?_).trans hK
  have hsub : (twice : Set ℝ³) ⊆ vectorSpan ℝ (K : Set ℝ³) := by
    refine (subset_convexHull ℝ _).trans (hull_differences.le.trans
      (convexHull_min ?_ (Submodule.convex _)))
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact vsub_mem_vectorSpan ℝ ha hb
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact Submodule.sub_mem _ (hsub ha) (hsub hb)

theorem interior_nonempty_K : (interior (convexHull ℝ (K : Set ℝ³))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have hne : (K : Set ℝ³).Nonempty := ⟨_, mem_K 0⟩
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℝ³ ℝ³ hne]
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  have h1 := not_coplanar_K
  rw [coplanar_iff_finrank_le_two] at h1
  rw [finrank_euclideanSpace_fin]
  omega

/-- **A nopert with 50 vertices.**  If the certificate data of the deltoidal hexecontahedron is valid (see
`CertificatesValid`), then `K` is a nopert.  Its difference body is twice the deltoidal hexecontahedron. -/
theorem isNopert_K_of_certificatesValid (hC : CertificatesValid) : IsNopert K :=
  MinimalityExtra.isNopert_of_differences hull_differences
    (isNopert_of_certificatesValid hC twice isDeltoidalHexecontahedron_twice)

/-- The same as an existence statement: there is a nopert with 50 vertices, in convex position, whose
hull has an interior point. -/
theorem exists_nopert_fifty_of_certificatesValid (hC : CertificatesValid) :
    ∃ V : Finset ℝ³, V.card = 50 ∧ ConvexIndependent ℝ ((↑) : V → ℝ³) ∧
      (interior (convexHull ℝ (V : Set ℝ³))).Nonempty ∧ IsNopert V :=
  ⟨K, card_K, convexIndependent_K, interior_nonempty_K, isNopert_K_of_certificatesValid hC⟩

end DeltoidalHexecontahedron.FiftyVertices

end
