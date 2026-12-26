module

public import MinimalityExtra
public import MinimalityExtra.PassageSymmetry
public import MinimalityExtra.NearbyPassages
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.TriangularShadow

/-!
# Solids with only local passages

Compactness: If the fits of `v` into itself are close to the trivial poses, then so are the fits of all families near `v`
(`NearbyPassages.lean`).

Example: A solid with a third turn and mirrors, made of the points `k - A e_i`, `k + E + B e_i` and the apex
`k - a` (numbers stand for multiples of `(1, 1, 1)`). The edges from the apex to `k - A e_i` make acute angles if
`a (3 a - 2 A) > 0`, and in a suitable range the acute corner theorem applies
(`isLocallyRupert_threefold`). The Septopert and the SeptopertM18 have right angles there, `a = 0` and
`3 a = 2 A`, and both become acute when the apex is pulled out. This keeps the symmetries
(`mapsTo_of_pull`).
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace MinimalityExtra

theorem fitsNearSymmetryBoundPassages : FitsNearSymmetryBoundPassages := by
  intro n v ε h Ri hRi o Ro hRo hsub
  refine h Ri hRi Ro hRo o (fitsItself_hull_iff.1 ?_)
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hsub
  exact hsub.trans interior_subset

theorem fitsNearSymmetryIsStable : FitsNearSymmetryIsStable := by
  intro n v ε h
  obtain ⟨δ, hδ, H⟩ := fitsNearSymmetryBoundNearbySolids n v ε h
  refine ⟨δ, hδ, fun w hw hs Ri hRi Ro hRo o hf => ?_⟩
  obtain ⟨g, hg, hb, hd⟩ := H _ (areWithin_hull hw) Ri hRi Ro hRo o (fitsItself_hull_iff.2 hf)
  exact ⟨g, hg, hs g hg hb, hd⟩

/-! ## Pulling out the apex keeps the symmetries -/

theorem inner_map_of_orthogonal {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) (x y : ℝ³) :
    ⟪g.toEuclideanLin x, g.toEuclideanLin y⟫ = ⟪x, y⟫ := by
  rw [← Robust.inner_transpose, ← tel_mul, hg]; simp

theorem norm_map_of_orthogonal {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) (x : ℝ³) :
    ‖g.toEuclideanLin x‖ = ‖x‖ := by
  rw [@norm_eq_sqrt_real_inner _ _ _ (g.toEuclideanLin x), inner_map_of_orthogonal hg,
    ← norm_eq_sqrt_real_inner]

/-- Let `s e` be the center of gravity of the points `v`, and let the apex `v 6 = a e` be the only
point at its distance from there. Then each symmetry of `v` fixes the apex and the direction `e`, so it is
also a symmetry after the apex is moved along `e`. -/
theorem mapsTo_of_pull {v w : Fin 7 → ℝ³} {e : ℝ³} {s a t : ℝ} (hinj : Function.Injective v)
    (hsum : ∑ j, v j = (7 * s) • e) (h6 : v 6 = a • e) (has : a ≠ s)
    (hne : ∀ i, i ≠ 6 → ‖v i - s • e‖ ≠ ‖v 6 - s • e‖)
    (hw : ∀ i, i ≠ 6 → w i = v i) (hw6 : w 6 = v 6 + t • e)
    {g : Matrix (Fin 3) (Fin 3) ℝ} (hg : gᵀ * g = 1) {b : ℝ³}
    (hb : Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range v) (Set.range v)) :
    Set.MapsTo (fun x => g.toEuclideanLin x + b) (Set.range w) (Set.range w) := by
  have hx : ∀ i, ∃ j, v j = g.toEuclideanLin (v i) + b := fun i => hb ⟨i, rfl⟩
  choose σ hσ using hx
  have hσi : Function.Injective σ := by
    intro i j hij
    have h1 : g.toEuclideanLin (v i) = g.toEuclideanLin (v j) := by
      have := hσ i
      rw [hij, hσ j] at this
      exact (add_right_cancel this).symm
    have h2 := congrArg gᵀ.toEuclideanLin h1
    rw [← tel_mul, ← tel_mul, hg] at h2
    exact hinj (by simpa using h2)
  have hG : g.toEuclideanLin (s • e) + b = s • e := by
    have h1 : ∑ j, v (σ j) = ∑ j, v j :=
      (Finite.injective_iff_bijective.mp hσi).sum_comp v
    simp only [hσ, Finset.sum_add_distrib, ← map_sum, hsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at h1
    rw [mul_smul, map_smul] at h1
    have h2 : (7 : ℝ) • (g.toEuclideanLin (s • e) + b) = (7 : ℝ) • (s • e) := by
      rw [← h1]; module
    exact smul_right_injective _ (by norm_num : (7 : ℝ) ≠ 0) h2
  have hdiff : ∀ i, v (σ i) - s • e = g.toEuclideanLin (v i - s • e) := by
    intro i
    rw [map_sub, hσ i]
    linear_combination (norm := module) hG
  have hσ6 : σ 6 = 6 := by
    by_contra hcon
    exact hne _ hcon (by rw [hdiff, norm_map_of_orthogonal hg])
  have he : g.toEuclideanLin e = e := by
    have h1 := hdiff 6
    rw [hσ6, h6, ← sub_smul, map_smul] at h1
    exact (smul_right_injective _ (sub_ne_zero.mpr has) h1).symm
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 6
  · refine ⟨6, ?_⟩
    have h1 := hσ 6
    rw [hσ6] at h1
    simp only
    rw [hi, hw6, map_add, map_smul, he]
    nth_rewrite 1 [h1]
    abel
  · have hne' : σ i ≠ 6 := fun h => hi (hσi (h.trans hσ6.symm))
    exact ⟨σ i, by simp only [hw _ hne', hw _ hi, hσ]⟩

/-! ## The acute corner in the threefold family -/

/-- A combination of four points with positive weights is in the relative interior of their hull. The points
need not be different. -/
theorem mem_intrinsicInterior_four {c p q r : ℝ³} {l₀ l₁ l₂ l₃ : ℝ} (h₀ : 0 < l₀) (h₁ : 0 < l₁)
    (h₂ : 0 < l₂) (h₃ : 0 < l₃) (h : l₀ + l₁ + l₂ + l₃ = 1) :
    l₀ • c + l₁ • p + l₂ • q + l₃ • r ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
  classical
  let f : Fin 4 → ℝ³ := ![c, p, q, r]
  let l : Fin 4 → ℝ := ![l₀, l₁, l₂, l₃]
  have hl : ∀ i, 0 < l i := by intro i; fin_cases i <;> simpa [l]
  have hW : ((Finset.univ.image f : Finset ℝ³) : Set ℝ³) = {c, p, q, r} := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, f, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
  have hm : ∀ i ∈ Finset.univ, f i ∈ Finset.univ.image f := fun i _ =>
    Finset.mem_image_of_mem f (Finset.mem_univ i)
  have key := Minimality.TriangularShadow.mem_intrinsicInterior_of_pos_weights (Finset.univ.image f)
    (fun w => ∑ i ∈ Finset.univ.filter (fun i => f i = w), l i) (fun w hw => ?_) ?_
  · rw [hW] at key
    convert key using 1
    have : ∀ w ∈ Finset.univ.image f, (∑ i ∈ Finset.univ.filter (fun i => f i = w), l i) • w =
        ∑ i ∈ Finset.univ.filter (fun i => f i = w), l i • f i := by
      intro w _
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_fiberwise_of_maps_to hm]
    simp [Fin.sum_univ_four, f, l]
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.sum_pos (fun i _ => hl i) ⟨i, by simp⟩
  · rw [Finset.sum_fiberwise_of_maps_to hm]
    simp [Fin.sum_univ_four, l, h]

/-- The solid with the points `k - A e_i`, `k + E + B e_i` and the apex `k - a`. -/
noncomputable def threefold (k A B E a : ℝ) : Fin 7 → ℝ³ :=
  ![!₂[k - A, k, k], !₂[k, k - A, k], !₂[k, k, k - A], !₂[k + E + B, k + E, k + E],
    !₂[k + E, k + E + B, k + E], !₂[k + E, k + E, k + E + B], !₂[k - a, k - a, k - a]]

/-- The acute corner theorem at the apex `c = k - a`, seen along the edge to `k - A e_3`. In the frame of the
three edges at the apex, `k + E + B e_3` has the coordinates `x, x, x - B / A`. -/
theorem isLocallyRupert_threefold {k A B E a x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 < a * (3 * a - 2 * A)) (hx : (A * x + E) * (3 * a - A) = a * (3 * E + B + A))
    (h1 : 1 < 2 * x) (h2 : x < 1) (h3 : B < A * x) :
    IsLocallyRupert (Finset.univ.image (threefold k A B E a)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = x - B / A := ⟨_, rfl⟩
  have hAz : A * z = A * x - B := by rw [hz]; field_simp
  have hz0 : 0 < z := by
    by_contra hcon
    nlinarith only [hA, h3, hAz, hcon]
  have hzx : z < x := by
    have := div_pos hB hA
    linarith
  have hx0 : 0 < x := by linarith
  have hσ : a * (2 * x + z) = A * x + E + a := by
    refine mul_left_cancel₀ hA.ne' ?_
    linear_combination hx + a * hAz
  have hD : 3 * a - A ≠ 0 := by
    intro h0
    have : a = A / 3 := by linarith
    rw [this] at ha
    nlinarith only [hA, ha]
  obtain ⟨c, hc⟩ : ∃ c : ℝ³, c = !₂[k - a, k - a, k - a] := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ³, p = !₂[k - A, k, k] := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ³, r = !₂[k, k - A, k] := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ³, d = !₂[k, k, k - A] := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ³, q = !₂[k + E, k + E, k + E + B] := ⟨_, rfl⟩
  have eq : q = c + x • (p - c) + x • (r - c) + z • (d - c) := by
    rw [hc, hp, hr, hd, hq]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ
    · linear_combination -hσ
    · linear_combination -hσ + hAz
  have e3 : !₂[k + E + B, k + E, k + E] = c + z • (p - c) + x • (r - c) + x • (d - c) := by
    rw [hc, hp, hr, hd]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ + hAz
    · linear_combination -hσ
    · linear_combination -hσ
  have e4 : !₂[k + E, k + E + B, k + E] = c + x • (p - c) + z • (r - c) + x • (d - c) := by
    rw [hc, hp, hr, hd]
    ext i; fin_cases i <;> simp
    · linear_combination -hσ
    · linear_combination -hσ + hAz
    · linear_combination -hσ
  -- a weight for `q`
  obtain ⟨l, hl0, hlz⟩ : ∃ l, max 0 ((x + z - 1) / (2 * x - 1)) < l ∧ l < z / x := by
    refine exists_between (max_lt (div_pos hz0 hx0) ?_)
    rw [div_lt_div_iff₀ (by linarith) hx0]
    linarith only [mul_pos (sub_pos.mpr hzx) (sub_pos.mpr h2)]
  have hl1 : 0 < l := (le_max_left _ _).trans_lt hl0
  have hl2 : x + z - 1 < l * (2 * x - 1) :=
    (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hl0)
  have hl3 : l * x < z := (lt_div_iff₀ hx0).mp hlz
  have hin : ∀ y₁ y₂ : ℝ, l * x < y₁ → l * x < y₂ → y₁ + y₂ - 1 < l * (2 * x - 1) →
      ∃ t : ℝ, c + y₁ • (p - c) + y₂ • (r - c) + x • (d - c) + t • (d - c) ∈
        intrinsicInterior ℝ (convexHull ℝ {c, p, q, r}) := by
    intro y₁ y₂ g1 g2 g3
    refine ⟨l * z - x, ?_⟩
    convert mem_intrinsicInterior_four (c := c) (p := p) (q := q) (r := r)
      (l₀ := 1 - (y₁ - l * x) - l - (y₂ - l * x)) (l₁ := y₁ - l * x) (l₂ := l) (l₃ := y₂ - l * x)
      (by linarith) (by linarith) hl1 (by linarith) (by ring) using 1
    rw [eq]; module
  have hmem : ∀ i, threefold k A B E a i ∈ Finset.univ.image (threefold k A B E a) := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine acuteCornerIsLocallyRupert _ c d p q r (hc ▸ hmem 6) (hp ▸ hmem 0) (hq ▸ hmem 5) (hr ▸ hmem 1)
    ?_ ?_ ?_ (Or.inl ?_)
  · refine Minimality.affineIndependent_of_det3 ?_
    have : Minimality.det3 (p - c) (r - c) (d - c) = A ^ 2 * (3 * a - A) := by
      rw [hc, hp, hr, hd]
      simp [Minimality.det3_expand]; ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero 2 hA.ne') hD
  · refine ⟨c + (1 / (2 * x)) • (q - c), ⟨1 - 1 / (2 * x), 1 / (2 * x), ?_, by positivity, by ring,
      by module⟩, z / (2 * x), by positivity, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩⟩
    · rw [sub_pos, div_lt_one (by linarith)]; exact h1
    · have hxx : 1 / (2 * x) * x = 1 / 2 := by field_simp
      have hzz : z / (2 * x) = 1 / (2 * x) * z := by ring
      rw [eq, hzz]
      linear_combination (norm := module) (-hxx) • (p - c) + (-hxx) • (r - c)
  · intro v hv n1 n2 n3 n4
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    fin_cases i
    · exact absurd hp.symm n2
    · exact absurd hr.symm n4
    · refine Or.inr (Or.inl ⟨1, one_pos, Or.inl (Or.inl ?_)⟩)
      change !₂[k, k, k - A] - (1 : ℝ) • (d - c) = c
      rw [← hd]; module
    · left
      change ∃ t : ℝ, !₂[k + E + B, k + E, k + E] + t • (d - c) ∈ _
      rw [e3]
      exact hin z x hl3 (hl3.trans hzx) (by linarith)
    · left
      change ∃ t : ℝ, !₂[k + E, k + E + B, k + E] + t • (d - c) ∈ _
      rw [e4]
      exact hin x z (hl3.trans hzx) hl3 (by linarith)
    · exact absurd hq.symm n3
    · exact absurd hc.symm n1
  · rw [hc, hp, hd, Robust.inner3]
    simp
    linarith

/-! ## The Septopert and the SeptopertM18 -/

theorem pulledSeptopertIsLocallyRupert : PulledSeptopertIsLocallyRupert := by
  intro h hh
  have e : septopertPulled h = threefold 7 14 7 (-11) (-h) := by
    funext i; ext j; fin_cases i <;> fin_cases j <;> norm_num [septopertPulled, threefold]
  have hpos : 0 < 14 + 3 * h := by linarith
  have hk : 12 * h / (14 + 3 * h) < 4 := by rw [div_lt_iff₀ hpos]; linarith
  have hk0 : 0 < 12 * h / (14 + 3 * h) := by positivity
  rw [e]
  refine isLocallyRupert_threefold (x := (11 - 12 * h / (14 + 3 * h)) / 14) (by norm_num) (by norm_num)
    (by nlinarith only [hh]) ?_ (by linarith) (by linarith) (by linarith)
  field_simp
  ring

theorem pulledSeptopertM18IsLocallyRupert : PulledSeptopertM18IsLocallyRupert := by
  intro h hh hh6
  have e : septopertM18Pulled h = threefold (9/32) (27/32) (14/32) (-6/32) (18/32 + h) := by
    funext i; ext j; fin_cases i <;> fin_cases j <;> norm_num [septopertM18Pulled, threefold] <;> ring
  have hpos : 0 < 27 + 96 * h := by linarith
  have hk : 23 * (18 + 32 * h) / (27 + 96 * h) < 21 := by rw [div_lt_iff₀ hpos]; linarith
  have hk0 : 8 < 23 * (18 + 32 * h) / (27 + 96 * h) := by rw [lt_div_iff₀ hpos]; linarith
  rw [e]
  refine isLocallyRupert_threefold (x := (23 * (18 + 32 * h) / (27 + 96 * h) + 6) / 27) (by norm_num)
    (by norm_num) (by nlinarith only [hh]) ?_ (by linarith) (by linarith) (by linarith)
  field_simp
  ring

theorem norm_smul_ones_le (t : ℝ) : ‖t • (!₂[1, 1, 1] : ℝ³)‖ ≤ 2 * |t| := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  norm_num [Fin.sum_univ_three]

/-- The common part of the two theorems: a family `w h` in which the apex moves along the axis. -/
theorem exists_pull_radius {v : Fin 7 → ℝ³} {w : ℝ → Fin 7 → ℝ³} {s a c : ℝ} (hc : |c| ≤ 1)
    (hinj : Function.Injective v) (hsum : ∑ j, v j = (7 * s) • !₂[1, 1, 1])
    (h6 : v 6 = a • !₂[1, 1, 1]) (has : a ≠ s)
    (hne : ∀ i, i ≠ 6 → ‖v i - s • !₂[1, 1, 1]‖ ≠ ‖v 6 - s • !₂[1, 1, 1]‖)
    (hw : ∀ h i, i ≠ 6 → w h i = v i) (hw6 : ∀ h, w h 6 = v 6 + (c * h) • !₂[1, 1, 1])
    {ε : ℝ} (hfit : ShadowFitsOnlyNearSymmetry v ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → HasOnlyPassagesNearSymmetry (w h) ε := by
  obtain ⟨δ, hδ, H⟩ := fitsNearSymmetryIsStable 7 v ε hfit
  refine ⟨δ / 2, by positivity, fun h hh hhδ => fitsNearSymmetryBoundPassages 7 _ ε (H _ ?_ ?_)⟩
  · intro i
    by_cases hi : i = 6
    · rw [hi, hw6, add_sub_cancel_left]
      refine (norm_smul_ones_le _).trans_lt ?_
      rw [abs_mul, abs_of_pos hh]
      nlinarith only [hc, hh, hhδ]
    · rw [hw h i hi, sub_self, norm_zero]; exact hδ
  · rintro g hg ⟨b, hb⟩
    exact ⟨b, mapsTo_of_pull hinj hsum h6 has hne (hw h) (hw6 h) (orth_iff' hg) hb⟩

theorem norm_ne_of_inner_ne {x y : ℝ³} (h : ⟪x, x⟫ ≠ ⟪y, y⟫) : ‖x‖ ≠ ‖y‖ := by
  intro h0
  exact h (by rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h0])

theorem pulledSeptopertHasOnlyLocalPassages : PulledSeptopertHasOnlyLocalPassages := by
  intro ε hfit
  have key : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      HasOnlyPassagesNearSymmetry (septopertPulled h) ε := by
    refine exists_pull_radius (v := septopertPulled 0) (s := 9 / 7) (a := 7) (c := 1)
      (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ hfit
    · intro i j hij
      have e0 := congrArg (fun x : ℝ³ => x 0) hij
      have e1 := congrArg (fun x : ℝ³ => x 1) hij
      have e2 := congrArg (fun x : ℝ³ => x 2) hij
      revert e0 e1 e2
      fin_cases i <;> fin_cases j <;> norm_num [septopertPulled]
    · ext j; fin_cases j <;> norm_num [septopertPulled, Fin.sum_univ_seven]
    · ext j; fin_cases j <;> norm_num [septopertPulled]
    · intro i hi
      refine norm_ne_of_inner_ne ?_
      rw [Robust.inner3, Robust.inner3]
      revert hi
      fin_cases i <;> norm_num [septopertPulled]
    · intro h i hi
      revert hi
      fin_cases i <;> simp [septopertPulled]
    · intro h
      ext j; fin_cases j <;> simp [septopertPulled]
  obtain ⟨h₀, hh₀, H⟩ := key
  exact ⟨h₀, hh₀, fun h h1 h2 => ⟨pulledSeptopertIsLocallyRupert h h1, H h h1 h2⟩⟩

theorem pulledSeptopertM18HasOnlyLocalPassages : PulledSeptopertM18HasOnlyLocalPassages := by
  intro ε hfit
  have key : ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      HasOnlyPassagesNearSymmetry (septopertM18Pulled h) ε := by
    refine exists_pull_radius (v := septopertM18Pulled 0) (s := 1 / 16) (a := -9 / 32) (c := -1)
      (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ hfit
    · intro i j hij
      have e0 := congrArg (fun x : ℝ³ => x 0) hij
      have e1 := congrArg (fun x : ℝ³ => x 1) hij
      revert e0 e1
      fin_cases i <;> fin_cases j <;> norm_num [septopertM18Pulled]
    · ext j; fin_cases j <;> norm_num [septopertM18Pulled, Fin.sum_univ_seven]
    · ext j; fin_cases j <;> norm_num [septopertM18Pulled]
    · intro i hi
      refine norm_ne_of_inner_ne ?_
      rw [Robust.inner3, Robust.inner3]
      revert hi
      fin_cases i <;> norm_num [septopertM18Pulled]
    · intro h i hi
      revert hi
      fin_cases i <;> simp [septopertM18Pulled]
    · intro h
      ext j; fin_cases j <;> simp [septopertM18Pulled] <;> ring
  obtain ⟨h₀, hh₀, H⟩ := key
  exact ⟨min h₀ 6, lt_min hh₀ (by norm_num), fun h h1 h2 =>
    ⟨pulledSeptopertM18IsLocallyRupert h h1 (h2.trans_le (min_le_right _ _)).le,
      H h h1 (h2.trans_le (min_le_left _ _))⟩⟩

end MinimalityExtra
