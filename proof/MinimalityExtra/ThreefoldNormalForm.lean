module

public import MinimalityExtra.ThreefoldClosed

/-!
# Every solid with seven faces and a symmetry of order three is one of the solids `sevenFaces`

An isometry `g` with `g ^ 3 = 1`, `g ≠ 1` permutes the seven faces. The number of faces that it fixes is 1 modulo 3, and their normals are on the axis, so
there is exactly one. The other six form two orbits. The heights are measured from the fixed face. One of the orbits leans to the axis, because the solid is
bounded. The direction of the other one is between two directions of a hexagon, and after a turn and perhaps a reflection it is
`s • third 1 - (1 - s) • third 2` with `0 ≤ s ≤ 1`.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra.ThreefoldBoxes

namespace MinimalityExtra.ThreefoldNormalForm

section Witnesses
variable (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) (h₃ : ThreefoldHexagon.HasWitnesses)
include h₁ h₂ h₃

/-- All solids `sevenFaces g β s h` for which the lower faces are not redundant. -/
theorem isLocallyRupert_of_sevenFaces {V : Finset ℝ³} {g β s h : ℝ} (hg : 0 < g) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h)
    (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) {w : ℝ³} (hw : 0 ≤ w 2) (hw1 : ∀ i, ⟪third i, w⟫ + w 2 / h ≤ 1)
    (hw2 : g * (1 - s + s * s) / (2 - s) < ⟪s • third 1 - (1 - s) • third 2, w⟫ - β * (w 2 / h)) : IsLocallyRupert V := by
  rcases le_or_gt g 1 with hg1 | hg1
  · exact isLocallyRupert_of_witnesses_closed h₁ h₂ hg hg1 hs hs1 hh hV hi hS
  rcases lt_or_ge β 0 with hβ | hβ
  · exact isLocallyRupert_of_neg hh hβ hV (three_le_card_of_interior hi) hS
  have hq : 0 < 1 - s + s * s := by nlinarith only [hs]
  have hm : 0 < 2 - s := by linarith
  have hz : 0 ≤ w 2 / h := by positivity
  have h4 : g * (1 - s + s * s) / (2 - s) < 2 - s := by
    refine hw2.trans_le ?_
    have a0 := hw1 0
    have a1 := hw1 1
    have e : ⟪s • third 1 - (1 - s) • third 2, w⟫ = ⟪third 1, w⟫ + (1 - s) * ⟪third 0, w⟫ := by
      simp [third, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [e]
    linarith only [hz, a1, mul_le_mul_of_nonneg_left a0 (sub_nonneg.2 hs1), mul_nonneg hβ hz, mul_nonneg (sub_nonneg.2 hs1) hz]
  rw [div_lt_iff₀ hm] at h4
  have hs1' : s < 1 := by
    refine lt_of_le_of_ne hs1 ?_
    rintro rfl; linarith
  refine ThreefoldHexagon.isLocallyRupert_of_witnesses h₃ V g β s h hg1 ?_ hs hs1' hh hV hS
  rw [lt_div_iff₀ (by linarith only [hq])]; linarith only [h4]

end Witnesses

/-- An orthonormal frame in which three unit vectors with sum zero are `third 0`, `third 1`, `third 2`. -/
theorem exists_frame {a : Fin 3 → ℝ³} {e : ℝ³} (h1 : ∀ i, ⟪a i, a i⟫ = 1) (h0 : a 0 + a 1 + a 2 = 0) (he : ⟪e, e⟫ = 1) (hae : ∀ i, ⟪a i, e⟫ = 0) :
    ∃ Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³, (∀ i, Φ (a i) = third i) ∧ Φ e = !₂[0, 0, 1] := by
  have k : ∀ i, ⟪a i, a 0⟫ + ⟪a i, a 1⟫ + ⟪a i, a 2⟫ = 0 := fun i => by rw [← inner_add_right, ← inner_add_right, h0, inner_zero_right]
  have c10 := real_inner_comm (a 0) (a 1)
  have c20 := real_inner_comm (a 0) (a 2)
  have c21 := real_inner_comm (a 1) (a 2)
  have k0 := k 0
  have k1 := k 1
  have k2 := k 2
  rw [h1] at k0 k1 k2
  have i01 : ⟪a 0, a 1⟫ = -1 / 2 := by linarith
  have i02 : ⟪a 0, a 2⟫ = -1 / 2 := by linarith
  have i12 : ⟪a 1, a 2⟫ = -1 / 2 := by linarith
  have i10 : ⟪a 1, a 0⟫ = -1 / 2 := by linarith only [c10, c20, c21, k0, k1, k2]
  have i20 : ⟪a 2, a 0⟫ = -1 / 2 := by linarith only [c10, c20, c21, k0, k1, k2]
  have i21 : ⟪a 2, a 1⟫ = -1 / 2 := by linarith only [c10, c20, c21, k0, k1, k2]
  have hea : ∀ i, ⟪e, a i⟫ = 0 := fun i => by rw [real_inner_comm, hae]
  have h3 : (0 : ℝ) < √3 := by positivity
  have hn : ∀ i, ‖a i‖ = 1 := fun i => by rw [norm_eq_sqrt_real_inner, h1, Real.sqrt_one]
  have hne : ‖e‖ = 1 := by rw [norm_eq_sqrt_real_inner, he, Real.sqrt_one]
  have hn12 : ‖(√3)⁻¹ • (a 1 - a 2)‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, Real.sqrt_eq_one, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, h1, h1, i12, i21,
      RCLike.conj_to_real]
    field_simp; linarith only [sqrt3]
  let v : Fin 3 → ℝ³ := ![a 0, (√3)⁻¹ • (a 1 - a 2), e]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, i01, i02, i10, i20, hae, hea, hn, hne, hn12]
  let B := OrthonormalBasis.mk hon (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hB : ∀ x i, B.repr x i = ⟪v i, x⟫ := fun x i => by rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  refine ⟨B.repr, fun i => ?_, ?_⟩
  · ext j
    rw [hB]
    fin_cases i <;> fin_cases j <;>
      simp [v, third, inner_smul_left, inner_sub_left, i01, i02, i12, i10, i20, i21, hea, hn] <;>
      (field_simp; linarith only [sqrt3])
  · ext j
    rw [hB]
    fin_cases j <;> simp [v, inner_smul_left, inner_sub_left, hne, hae]

/-- A vector is zero if it is perpendicular to the three directions and to the axis. -/
theorem eq_zero_of_frame {a : Fin 3 → ℝ³} {e : ℝ³} (h1 : ∀ i, ⟪a i, a i⟫ = 1) (h0 : a 0 + a 1 + a 2 = 0) (he : ⟪e, e⟫ = 1) (hae : ∀ i, ⟪a i, e⟫ = 0)
    {y : ℝ³} (hy : ∀ i, ⟪a i, y⟫ = 0) (hye : ⟪e, y⟫ = 0) : y = 0 := by
  obtain ⟨Φ, h2, h3⟩ := exists_frame h1 h0 he hae
  have k : ∀ i, ⟪third i, Φ y⟫ = 0 := fun i => by rw [← h2, Φ.inner_map_map, hy]
  have k3 : ⟪(!₂[0, 0, 1] : ℝ³), Φ y⟫ = 0 := by rw [← h3, Φ.inner_map_map, hye]
  have k0 := k 0
  have k1 := k 1
  simp [third, PiLp.inner_apply, Fin.sum_univ_three] at k0 k1 k3
  have : Φ y = 0 := by
    ext i
    fin_cases i
    · simpa using k0
    · simpa [k0] using k1
    · simpa using k3
  simpa using this

/-- Being locally Rupert is invariant under isometries, also under reflections, and under scaling. -/
theorem isLocallyRupert_image_isometry (Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {r : ℝ} (hr : r ≠ 0) (p : ℝ³) {V : Finset ℝ³} (h : IsLocallyRupert V) :
    IsLocallyRupert (V.image fun x => p + r • Φ x) := by
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin 3) (Fin 3) ℝ, G.toEuclideanLin = Φ.toLinearEquiv.toLinearMap :=
    ⟨Matrix.toEuclideanLin.symm Φ.toLinearEquiv.toLinearMap, by simp⟩
  have hGx : ∀ x, G.toEuclideanLin x = Φ x := fun x => by rw [hG]; rfl
  have hO : G ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    have h4 := Φ.inner_map_map (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
    rw [← hGx, ← hGx] at h4
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h4
    fin_cases i <;> fin_cases j <;>
      simpa [Fin.sum_univ_three, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h4
  have := isLocallyRupert_image_similarity p r hr G hO V h
  simpa only [hGx] using this

section Witnesses
variable (h₁ : HasWitnesses true) (h₂ : HasWitnesses false) (h₃ : ThreefoldHexagon.HasWitnesses)
include h₁ h₂ h₃

/-- The solid in a frame: `a 0`, `a 1`, `a 2` are the directions of one orbit of faces, `e` is the direction of the axis. -/
theorem isLocallyRupert_of_frame {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {a : Fin 3 → ℝ³} {e p : ℝ³} (h1 : ∀ i, ⟪a i, a i⟫ = 1) (h0 : a 0 + a 1 + a 2 = 0) (he : ⟪e, e⟫ = 1) (hae : ∀ i, ⟪a i, e⟫ = 0)
    {t t' R D l s : ℝ} (ht : 0 < t) (hR : 0 < R) (hD : 0 < D) (hl : 0 < l) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hK : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) ↔ 0 ≤ ⟪e, x - p⟫ ∧ ∀ i : Fin 3, ⟪a i, x - p⟫ + t * ⟪e, x - p⟫ ≤ R ∧
      l * ⟪s • a (i + 1) - (1 - s) • a (i + 2), x - p⟫ + t' * ⟪e, x - p⟫ ≤ D)
    {w : ℝ³} (hw : 0 ≤ ⟪e, w - p⟫) (hw1 : ∀ i, ⟪a i, w - p⟫ + t * ⟪e, w - p⟫ ≤ R)
    (hw2 : D < l * ⟪s • a 1 - (1 - s) • a 2, w - p⟫ + t' * ⟪e, w - p⟫) : IsLocallyRupert V := by
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_frame h1 h0 he hae
  have hR' := hR.ne'
  let f : ℝ³ → ℝ³ := fun x => R⁻¹ • Φ (x - p)
  let j : ℝ³ → ℝ³ := fun y => p + R • Φ.symm y
  have hjf : ∀ x, j (f x) = x := fun x => by simp [f, j, smul_smul, hR']
  have hfj : ∀ x, f (j x) = x := fun x => by simp [f, j, smul_smul, hR']
  let F : ℝ³ →ᵃ[ℝ] ℝ³ := (R⁻¹ • Φ.toLinearEquiv.toLinearMap).toAffineMap.comp (AffineMap.id ℝ ℝ³ - AffineMap.const ℝ ℝ³ p)
  have hF : ⇑F = f := by ext x; simp [F, f]
  have hinj : Function.Injective f := Function.LeftInverse.injective hjf
  let H : ℝ³ ≃ₜ ℝ³ := ⟨⟨f, j, hjf, hfj⟩, by fun_prop, by fun_prop⟩
  have hhull : ∀ A : Set ℝ³, convexHull ℝ (f '' A) = f '' convexHull ℝ A := fun A => by
    rw [← hF]; exact (F.image_convexHull A).symm
  classical
  set W : Finset ℝ³ := V.image f with hW
  have hWc : (W : Set ℝ³) = f '' V := by rw [hW, Finset.coe_image]
  have hWV : W.image (fun y => p + R • Φ.symm y) = V := by
    rw [hW, Finset.image_image]
    rw [show (fun y => p + R • Φ.symm y) ∘ f = id from funext hjf, Finset.image_id]
  have hWind : ConvexIndependent ℝ ((↑) : W → ℝ³) := by
    have h5 := convexIndependent_set_iff_notMem_convexHull_sdiff.1 hV
    refine convexIndependent_set_iff_notMem_convexHull_sdiff.2 ?_
    rw [hWc]
    rintro _ ⟨v, hv, rfl⟩ hc
    rw [← Set.image_singleton, ← Set.image_sdiff hinj, hhull] at hc
    obtain ⟨v', h6, h7⟩ := hc
    exact h5 v hv (hinj h7 ▸ h6)
  have hWi : (interior (convexHull ℝ (W : Set ℝ³))).Nonempty := by
    rw [hWc, hhull]
    have := H.image_interior (convexHull ℝ (V : Set ℝ³))
    change f '' interior _ = interior (f '' _) at this
    rw [← this]; exact hi.image f
  have hm : 0 < 2 - s := by linarith
  have hq : 0 < 1 - s + s * s := by nlinarith only [hs]
  -- the forms in the new coordinates
  have ka : ∀ i x, ⟪a i, x - p⟫ = R * ⟪third i, f x⟫ := fun i x => by
    rw [← hΦ, inner_smul_right, Φ.inner_map_map]; field_simp
  have ke : ∀ x, ⟪e, x - p⟫ = R * (f x) 2 := fun x => by
    rw [← inner_axis, ← hΦe, inner_smul_right, Φ.inner_map_map]; field_simp
  have kb : ∀ i i' x, ⟪s • a i - (1 - s) • a i', x - p⟫ = R * ⟪s • third i - (1 - s) • third i', f x⟫ := fun i i' x => by
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [ka, ka]; ring
  set g := D * (2 - s) / (l * R * (1 - s + s * s)) with hg
  have hgc : g * (1 - s + s * s) / (2 - s) = D / (l * R) := by
    have hq' : 1 - s + s ^ 2 ≠ 0 := by rw [sq]; exact hq.ne'
    rw [hg]; field_simp
  have cA : ∀ i x, ⟪a i, x - p⟫ + t * ⟪e, x - p⟫ ≤ R ↔ ⟪third i, f x⟫ + (f x) 2 / (1 / t) ≤ 1 := fun i x => by
    rw [ka, ke, div_div_eq_mul_div, div_one, show R * ⟪third i, f x⟫ + t * (R * (f x) 2) = R * (⟪third i, f x⟫ + (f x) 2 * t) by ring]
    exact ⟨fun h5 => le_of_mul_le_mul_left (by linarith) hR, fun h5 => by nlinarith only [hR, h5]⟩
  have cB : ∀ i i' x, l * ⟪s • a i - (1 - s) • a i', x - p⟫ + t' * ⟪e, x - p⟫ ≤ D ↔
      ⟪s • third i - (1 - s) • third i', f x⟫ - -(t' / (l * t)) * ((f x) 2 / (1 / t)) ≤ g * (1 - s + s * s) / (2 - s) := fun i i' x => by
    rw [kb, ke, hgc, le_div_iff₀ (mul_pos hl hR)]
    have k : ∀ X Y : ℝ, (X - -(t' / (l * t)) * (Y / (1 / t))) * (l * R) = l * (R * X) + t' * (R * Y) := fun X Y => by field_simp; ring
    rw [k]
  have hWS : convexHull ℝ (W : Set ℝ³) = sevenFaces g (-(t' / (l * t))) s (1 / t) := by
    rw [hWc, hhull]
    ext y
    have h5 : y ∈ f '' convexHull ℝ (V : Set ℝ³) ↔ j y ∈ convexHull ℝ (V : Set ℝ³) :=
      ⟨by rintro ⟨x, hx, rfl⟩; rwa [hjf], fun h6 => ⟨_, h6, hfj y⟩⟩
    rw [h5, hK]
    exact and_congr (by rw [ke, hfj, mul_nonneg_iff_of_pos_left hR]) (forall_congr' fun i => and_congr (by rw [cA, hfj]) (by rw [cB, hfj]))
  have := isLocallyRupert_of_sevenFaces h₁ h₂ h₃ (by positivity) hs hs1 (by positivity) hWind hWi hWS (w := f w)
    (by rw [ke] at hw; exact (mul_nonneg_iff_of_pos_left hR).1 hw) (fun i => (cA i w).1 (hw1 i))
    (not_le.1 fun h5 => (not_le.2 hw2) ((cB 1 2 w).2 h5))
  rw [← hWV]
  exact isLocallyRupert_image_isometry Φ.symm hR' p this

/-- The solid given by an isometry `L` of order three, the horizontal component `a` of a normal of the first orbit and the one `b` of the second orbit, if the
direction of `b` is in a certain half of the angle between `L a` and `L (L a)`. -/
theorem isLocallyRupert_of_order {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    {L : ℝ³ →ₗᵢ[ℝ] ℝ³} {a b e p : ℝ³} (ha : ⟪a, a⟫ = 1) (ha0 : a + L a + L (L a) = 0) (hL : ∀ x, L (L (L x)) = x)
    (he : ⟪e, e⟫ = 1) (hLe : L e = e) (hae : ⟪a, e⟫ = 0) (hbe : ⟪b, e⟫ = 0) (hb : b ≠ 0)
    (o1 : ⟪a, b⟫ ≤ ⟪L a, b⟫) (o2 : ⟪L (L a), b⟫ ≤ ⟪a, b⟫) {t t' R D : ℝ} (ht : 0 < t) (hR : 0 < R) (hD : 0 < D)
    (hK : ∀ x, x ∈ convexHull ℝ (V : Set ℝ³) ↔ 0 ≤ ⟪e, x - p⟫ ∧
      (⟪a, x - p⟫ + t * ⟪e, x - p⟫ ≤ R ∧ ⟪L a, x - p⟫ + t * ⟪e, x - p⟫ ≤ R ∧ ⟪L (L a), x - p⟫ + t * ⟪e, x - p⟫ ≤ R) ∧
      (⟪b, x - p⟫ + t' * ⟪e, x - p⟫ ≤ D ∧ ⟪L b, x - p⟫ + t' * ⟪e, x - p⟫ ≤ D ∧ ⟪L (L b), x - p⟫ + t' * ⟪e, x - p⟫ ≤ D))
    {w : ℝ³} (hw : 0 ≤ ⟪e, w - p⟫)
    (hw1 : ⟪a, w - p⟫ + t * ⟪e, w - p⟫ ≤ R ∧ ⟪L a, w - p⟫ + t * ⟪e, w - p⟫ ≤ R ∧ ⟪L (L a), w - p⟫ + t * ⟪e, w - p⟫ ≤ R)
    (hw2 : D < ⟪b, w - p⟫ + t' * ⟪e, w - p⟫) : IsLocallyRupert V := by
  let A : Fin 3 → ℝ³ := ![a, L a, L (L a)]
  have hA1 : ∀ i, ⟪A i, A i⟫ = 1 := fun i => by fin_cases i; exacts [ha, (L.inner_map_map _ _).trans ha, ((L.inner_map_map _ _).trans (L.inner_map_map _ _)).trans ha]
  have hAe : ∀ i, ⟪A i, e⟫ = 0 := fun i => by
    have e1 : ⟪L a, e⟫ = 0 := by rw [← hLe, L.inner_map_map, hae]
    have e2 : ⟪L (L a), e⟫ = 0 := by rw [← hLe, L.inner_map_map, e1]
    fin_cases i <;> simp [A, hae, e1, e2]
  have hA0 : A 0 + A 1 + A 2 = 0 := by simpa [A] using ha0
  have hsum : ⟪a, b⟫ + ⟪L a, b⟫ + ⟪L (L a), b⟫ = 0 := by rw [← inner_add_left, ← inner_add_left, ha0, inner_zero_left]
  have hbA : ¬ (⟪a, b⟫ = 0 ∧ ⟪L a, b⟫ = 0 ∧ ⟪L (L a), b⟫ = 0) := fun h => hb <|
    eq_zero_of_frame hA1 hA0 he hAe (fun i => by fin_cases i <;> simp [A, h.1, h.2.1, h.2.2]) (by rw [real_inner_comm, hbe])
  set x0 := ⟪a, b⟫ with hx0
  set x1 := ⟪L a, b⟫ with hx1
  set x2 := ⟪L (L a), b⟫ with hx2
  have h12 : 0 < x1 - x2 := by
    refine lt_of_le_of_ne (by linarith) fun h => hbA ⟨?_, ?_, ?_⟩ <;> linarith only [o1, o2, hsum, h]
  set l := 2 / 3 * (x1 - x2) with hl
  set s := (x1 - x0) / (x1 - x2) with hs
  have hl0 : 0 < l := by positivity
  have ls : l * s = 2 / 3 * (x1 - x0) := by rw [hl, hs]; field_simp
  have ls' : l * (1 - s) = 2 / 3 * (x0 - x2) := by rw [mul_sub, ls, hl]; ring
  have i10 : ⟪L a, a⟫ = ⟪L (L a), L a⟫ := (L.inner_map_map _ _).symm
  have i20 : ⟪L (L a), a⟫ = ⟪L a, a⟫ := by
    rw [real_inner_comm, ← L.inner_map_map, hL]
  have i00 := congrArg (fun y => ⟪y, a⟫) ha0
  simp only [inner_add_left, inner_zero_left, ha, i20] at i00
  have j10 : ⟪L a, a⟫ = -1 / 2 := by linarith only [i00]
  have j20 : ⟪L (L a), a⟫ = -1 / 2 := by linarith only [i20, i00]
  have j21 : ⟪L (L a), L a⟫ = -1 / 2 := by linarith only [i10, i00]
  have eb : b = l • (s • L a - (1 - s) • L (L a)) := by
    refine sub_eq_zero.1 (eq_zero_of_frame hA1 hA0 he hAe (fun i => ?_) ?_)
    · have k : ∀ y : ℝ³, ⟪y, b - l • (s • L a - (1 - s) • L (L a))⟫ =
          ⟪y, b⟫ - (2 / 3 * (x1 - x0)) * ⟪y, L a⟫ + (2 / 3 * (x0 - x2)) * ⟪y, L (L a)⟫ := fun y => by
        rw [← ls, ← ls']; simp only [inner_sub_right, inner_smul_right]; ring
      have c1 := real_inner_comm a (L a)
      have c2 := real_inner_comm a (L (L a))
      have c3 := real_inner_comm (L a) (L (L a))
      have n1 : ⟪L a, L a⟫ = 1 := hA1 1
      have n2 : ⟪L (L a), L (L a)⟫ = 1 := hA1 2
      rw [k]
      fin_cases i <;> simp only [A, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · rw [show ⟪a, L a⟫ = -1 / 2 by linarith only [i00, c1], show ⟪a, L (L a)⟫ = -1 / 2 by linarith only [i20, i00, c2], ← hx0]; linarith only [hsum]
      · rw [n1, show ⟪L a, L (L a)⟫ = -1 / 2 by linarith only [i10, i00, c3], ← hx1]; linarith only [hsum]
      · rw [n2, j21, ← hx2]; linarith only [hsum]
    · have c1 : ⟪e, L a⟫ = 0 := by rw [real_inner_comm]; exact hAe 1
      have c2 : ⟪e, L (L a)⟫ = 0 := by rw [real_inner_comm]; exact hAe 2
      have c0 : ⟪e, b⟫ = 0 := by rw [real_inner_comm, hbe]
      simp only [inner_sub_right, inner_smul_right, c0, c1, c2]; ring
  have eb1 : L b = l • (s • L (L a) - (1 - s) • a) := by conv_lhs => rw [eb]
                                                         simp only [map_smul, map_sub, hL]
  have eb2 : L (L b) = l • (s • a - (1 - s) • L a) := by rw [eb1]; simp only [map_smul, map_sub, hL]
  have hin : ∀ y z : ℝ³, ⟪l • y, z⟫ = l * ⟪y, z⟫ := fun y z => by rw [inner_smul_left, RCLike.conj_to_real]
  have b0 : ∀ z, ⟪b, z⟫ = l * ⟪s • L a - (1 - s) • L (L a), z⟫ := fun z => by rw [← hin, ← eb]
  have b1 : ∀ z, ⟪L b, z⟫ = l * ⟪s • L (L a) - (1 - s) • a, z⟫ := fun z => by rw [← hin, ← eb1]
  have b2 : ∀ z, ⟪L (L b), z⟫ = l * ⟪s • a - (1 - s) • L a, z⟫ := fun z => by rw [← hin, ← eb2]
  refine isLocallyRupert_of_frame h₁ h₂ h₃ hV hi hA1 hA0 he hAe (p := p) (t' := t') ht hR hD hl0 (s := s)
    (div_nonneg (by linarith only [o1]) h12.le) ((div_le_one h12).2 (by linarith only [o2])) (fun x => ?_) hw (fun i => ?_)
      ((b0 (w - p)) ▸ hw2)
  · rw [hK, b0, b1, b2]
    constructor
    · rintro ⟨h, ⟨x1, x2, x3⟩, y1, y2, y3⟩
      refine ⟨h, fun i => ?_⟩
      fin_cases i
      exacts [⟨x1, y1⟩, ⟨x2, y2⟩, ⟨x3, y3⟩]
    · exact fun ⟨h, k⟩ => ⟨h, ⟨(k 0).1, (k 1).1, (k 2).1⟩, (k 0).2, (k 1).2, (k 2).2⟩
  · fin_cases i
    exacts [hw1.1, hw1.2.1, hw1.2.2]
end Witnesses

end MinimalityExtra.ThreefoldNormalForm
