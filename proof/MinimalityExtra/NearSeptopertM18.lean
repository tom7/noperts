module

public import MinimalityExtra
public import MinimalityExtra.NearSeptopertM18Statements
public import MinimalityExtra.ThreefoldShape
public import MinimalityExtra.ThreefoldAcute
public import MinimalityExtra.M18Unique

/-!
# The Noperts near the SeptopertM18

A solid near the SeptopertM18 without its symmetry is Rupert (`septopertM18IsLocallyUnique`). With the symmetry it is a solid `a + s • cap x z p`
(`eventually_shape`). If the angles at the apex are acute, it is locally Rupert (`isLocallyRupert_cap`). Otherwise it is not Rupert
(`not_isRupert_near_m18`). The last theorem has two hypotheses about the SeptopertM18, `hfit` and `hrig`, and so do the theorems here that use it.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace EuclideanGeometry Similar Matrix

namespace ThreefoldNear

open Robust ArcCap MinimalityExtra

theorem image_reindex {w v : Fin 7 → ℝ³} (h : ∀ i, w (![6, 0, 1, 2, 3, 4, 5] i) = v i) : Finset.univ.image w = Finset.univ.image v := by
  have hs : ∀ j : Fin 7, ∃ i : Fin 7, ![(6 : Fin 7), 0, 1, 2, 3, 4, 5] i = j := by decide
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hs j
    exact ⟨i, (h i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, h i⟩

theorem angle_iff (a b c : ℝ³) : Real.pi / 2 ≤ ∠ a b c ↔ ⟪a - b, c - b⟫ ≤ 0 :=
  (InnerProductGeometry.inner_nonpos_iff_pi_div_two_le_angle (x := a - b) (y := c - b)).symm

/-- **Symmetric solids near the SeptopertM18 with acute angles at the apex are locally Rupert.** -/
theorem eventually_acute : ∀ᶠ w in 𝓝 m18, Symm w → 0 < ⟪w 0 - w 6, w 1 - w 6⟫ → IsLocallyRupert (Finset.univ.image w) := by
  filter_upwards [eventually_shape (ε := 1 / 100) (by norm_num)] with w H hs hg
  obtain ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, -, hw, hgs⟩ := H hs
  have hg0 : 0 < g := by rw [hgs]; positivity
  rw [abs_lt] at ex ez eg
  rw [image_reindex hw]
  exact isLocallyRupert_cap hs0 hp hg0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

/-- In a symmetric solid near the SeptopertM18 the three angles at the apex are equal. -/
theorem eventually_angles : ∀ᶠ w in 𝓝 m18, Symm w →
    ⟪w 1 - w 6, w 2 - w 6⟫ = ⟪w 0 - w 6, w 1 - w 6⟫ ∧ ⟪w 2 - w 6, w 0 - w 6⟫ = ⟪w 0 - w 6, w 1 - w 6⟫ := by
  filter_upwards [eventually_shape (ε := 1 / 100) (by norm_num)] with w H hs
  obtain ⟨x, z, g, s, p, -, -, -, -, hp, -, hw, -⟩ := H hs
  have h0 : w 0 - w 6 = s • p 0 := by rw [sub_eq_iff_eq_add']; exact hw 1
  have h1 : w 1 - w 6 = s • p 1 := by rw [sub_eq_iff_eq_add']; exact hw 2
  have h2 : w 2 - w 6 = s • p 2 := by rw [sub_eq_iff_eq_add']; exact hw 3
  have E := hp.edges
  have h20 : ⟪p 2, p 0⟫ = g := by rw [real_inner_comm]; exact E.h02
  rw [h0, h1, h2]
  simp only [real_inner_smul_left, real_inner_smul_right, E.h01, E.h12, h20, and_self]

/-- A solid near the SeptopertM18 is not Rupert exactly if it is symmetric and its angles at the apex are not acute. -/
theorem eventually_iff
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (22 / 64) edgesM18 u → RigidAt (cap (64 / 81) (22 / 81) edgesM18) u) :
    ∀ᶠ w in 𝓝 m18, (¬ IsRupert (Finset.univ.image w) ↔ Symm w ∧ ⟪w 0 - w 6, w 1 - w 6⟫ ≤ 0) := by
  obtain ⟨ε, hε, H⟩ := not_isRupert_near_m18 hfit hrig
  obtain ⟨δ, hδ, U⟩ := septopertM18IsLocallyUnique
  have hU : ∀ᶠ w in 𝓝 m18, IsRupert (Finset.univ.image w) ∨ Symm w := by
    refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun w hw => U w fun i => ?_⟩
    have h1 := (dist_pi_lt_iff hδ).1 hw i
    rwa [dist_eq_norm] at h1
  filter_upwards [eventually_shape hε, eventually_acute, hU] with w h1 h2 h3
  constructor
  · intro hn
    have hs := h3.resolve_left hn
    exact ⟨hs, not_lt.1 fun hg => hn (IsLocallyRupert.isRupert (h2 hs hg))⟩
  · rintro ⟨hs, hg⟩
    obtain ⟨x, z, g, s, p, ex, ez, eg, hs0, hp, ep, hw, hgs⟩ := h1 hs
    rw [image_reindex hw]
    exact H x z g s (w 6) p ex ez eg (by rw [hgs]; exact div_nonpos_of_nonpos_of_nonneg hg (by positivity)) hs0 hp ep

/-! ## The family with three parameters -/

theorem family_symm (a c d : ℝ) : Symm (septopertM18Family a c d) :=
  ⟨AffineIsometryEquiv.refl ℝ ℝ³, fun π i => NearSept.fam_perm a 9 c d (-9) π i⟩

theorem continuous_family : Continuous fun t : ℝ × ℝ × ℝ => septopertM18Family t.1 t.2.1 t.2.2 := by
  refine continuous_pi fun i => ?_
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp (f := fun t : ℝ × ℝ × ℝ => (septopertM18Family t.1 t.2.1 t.2.2 i).ofLp)
    (continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp [septopertM18Family] <;> fun_prop

theorem family_m18 : septopertM18Family (-18) 17 3 = m18 := rfl

/-- What is true near the SeptopertM18 is true for the parameters near `(-18, 17, 3)`. -/
theorem exists_radius_family {P : (Fin 7 → ℝ³) → Prop} (h : ∀ᶠ w in 𝓝 m18, P w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a c d : ℝ, |a + 18| < ε → |c - 17| < ε → |d - 3| < ε → P (septopertM18Family a c d) := by
  have h1 := (continuous_family.tendsto (-18, 17, 3)).eventually h
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun a c d ha hc hd => H (y := (a, c, d)) ?_⟩
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_neg_eq_add]
  exact max_lt ha (max_lt hc hd)

theorem family_inner (a c d : ℝ) : ⟪septopertM18Family a c d 0 - septopertM18Family a c d 6,
    septopertM18Family a c d 1 - septopertM18Family a c d 6⟫ = 36 * (a + 18) := by
  rw [inner3]; simp [septopertM18Family]; ring

theorem family_norms (a c d : ℝ) :
    (∀ i, ‖septopertM18Family a c d (up i) - septopertM18Family a c d 6‖ ^ 2 = (a + 9) ^ 2 + 648) ∧
    (∀ i j, i ≠ j → ‖septopertM18Family a c d (up i) - septopertM18Family a c d (up j)‖ ^ 2 = 2 * (a - 9) ^ 2) ∧
    (∀ i j, i ≠ j → ‖septopertM18Family a c d (low i) - septopertM18Family a c d (low j)‖ ^ 2 = 2 * (c - d) ^ 2) ∧
    (∀ i, ‖septopertM18Family a c d (low i) - septopertM18Family a c d 6‖ ^ 2 = (c + 9) ^ 2 + 2 * (d + 9) ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner3]
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> simp [septopertM18Family, up] <;> ring
  · fin_cases i <;> fin_cases j <;> simp [septopertM18Family, up] at h ⊢ <;> ring
  · fin_cases i <;> fin_cases j <;> simp [septopertM18Family, low] at h ⊢ <;> ring
  · fin_cases i <;> simp [septopertM18Family, low] <;> ring

/-- The largest distance almost determines the scale. -/
theorem scale_le {w w' : Fin 7 → ℝ³} (h : Near w) (h' : Near w') {r : ℝ} {σ : Equiv.Perm (Fin 7)}
    (hr : ∀ i j, ‖w i - w j‖ = r * ‖w' (σ i) - w' (σ j)‖) : 1 - 1 / 8000 < r ∧ r < 1 + 1 / 8000 := by
  have big : ∀ {v : Fin 7 → ℝ³}, Near v → 38.18 < ‖v 0 - v 1‖ ∧ ∀ k l, ‖v k - v l‖ < ‖m18 0 - m18 1‖ + 1 / 500 := by
    intro v hv
    have h1 := sq_norm_m18 0 1
    have h2 : ((sqd 0 1 : ℕ) : ℝ) = 1458 := by norm_num [sqd]
    rw [h2] at h1
    refine ⟨?_, fun k l => ?_⟩
    · have h3 : 38.183 < ‖m18 0 - m18 1‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by rw [h1]; norm_num)
      linarith [(abs_lt.1 (hv.dist 0 1)).1]
    · have h3 : ‖m18 k - m18 l‖ ≤ ‖m18 0 - m18 1‖ := by
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [h1, sq_norm_m18]
        exact_mod_cast sqd_le k l
      linarith [(abs_lt.1 (hv.dist k l)).2]
  obtain ⟨b1, b2⟩ := big h
  obtain ⟨b1', b2'⟩ := big h'
  have c1 := (abs_lt.1 (h.dist 0 1)).1
  have c2 := (abs_lt.1 (h'.dist 0 1)).1
  have e1 := hr 0 1
  have e2 := hr (σ.symm 0) (σ.symm 1)
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at e2
  have f1 := b2' (σ 0) (σ 1)
  have f2 := b2 (σ.symm 0) (σ.symm 1)
  have n1 := norm_nonneg (w' (σ 0) - w' (σ 1))
  have hr0 : 0 < r := by
    by_contra hcon
    nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- **No two solids of the family are similar.** -/
theorem family_inj {a c d a' c' d' : ℝ} (h : Near (septopertM18Family a c d)) (h' : Near (septopertM18Family a' c' d'))
    {σ : Equiv.Perm (Fin 7)} (hσ : septopertM18Family a c d ∼ septopertM18Family a' c' d' ∘ σ) : a = a' ∧ c = c' ∧ d = d' := by
  obtain ⟨r, -, hr⟩ := similar_iff_exists_dist_eq.1 hσ
  simp only [dist_eq_norm, Function.comp] at hr
  obtain ⟨r1, r2⟩ := scale_le h h' hr
  have hD : ∀ i j, sqd (σ i) (σ j) = sqd i j := by
    intro i j
    refine sqd_eq h h' ?_
    have h1 := norm_m18_le (σ i) (σ j)
    have h2 := (abs_lt.1 (h'.dist (σ i) (σ j))).2
    have h3 := norm_nonneg (septopertM18Family a' c' d' (σ i) - septopertM18Family a' c' d' (σ j))
    rw [hr, abs_lt]
    constructor <;> nlinarith
  obtain ⟨h6, ρ, hρ⟩ := exists_label_perm hD
  obtain ⟨n1, n2, n3, n4⟩ := family_norms a c d
  obtain ⟨m1, m2, m3, m4⟩ := family_norms a' c' d'
  have ne : ρ 0 ≠ ρ 1 := fun h => absurd (ρ.injective h) (by decide)
  have k1 := n1 0
  have k2 := n2 0 1 (by decide)
  have k3 := n3 0 1 (by decide)
  have k4 := n4 0
  rw [hr, mul_pow, (hρ 0).1, h6, m1] at k1
  rw [hr, mul_pow, (hρ 0).1, (hρ 1).1, m2 _ _ ne] at k2
  rw [hr, mul_pow, (hρ 0).2, (hρ 1).2, m3 _ _ ne] at k3
  rw [hr, mul_pow, (hρ 0).2, h6, m4] at k4
  -- the coordinates are close to the given ones
  have co : ∀ {v : Fin 7 → ℝ³}, Near v → ∀ i k, |v i k - m18 i k| < 1 / 1000 := fun hv i k =>
    (PiLp.norm_apply_le _ k).trans_lt (hv i)
  have a1 : |a - -18| < 1 / 1000 := co h 0 0
  have a2 : |c - 17| < 1 / 1000 := co h 3 0
  have a3 : |d - 3| < 1 / 1000 := co h 3 1
  have a1' : |a' - -18| < 1 / 1000 := co h' 0 0
  have a2' : |c' - 17| < 1 / 1000 := co h' 3 0
  have a3' : |d' - 3| < 1 / 1000 := co h' 3 1
  rw [abs_lt] at a1 a2 a3 a1' a2' a3'
  generalize (r : ℝ) = r at *
  have r0 : 0 < r := by linarith
  have q1 : 9 - a = r * (9 - a') := by
    refine (pow_left_inj₀ (by linarith) (mul_nonneg r0.le (by linarith)) two_ne_zero).1 ?_
    linear_combination -k2 / 2
  have q2 : (1 - r) * (r * (9 - a') - 27 * (1 + r)) = 0 := by
    have : a = 9 - r * (9 - a') := by linarith
    rw [this] at k1
    linear_combination k1 / 36
  have hr1 : r = 1 := by
    rcases mul_eq_zero.1 q2 with h0 | h0
    · linarith
    · rw [← q1] at h0; linarith
  subst hr1
  have q3 : c - d = c' - d' := by
    refine (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 ?_
    linear_combination -k3 / 2
  have q4 : (d - d') * (3 * (d + d' + 18) + 2 * (c - d)) = 0 := by
    have e1 : c' = c - d + d' := by linarith
    rw [e1] at k4
    linear_combination -k4
  have hd : d = d' := by
    rcases mul_eq_zero.1 q4 with h0 | h0
    · linarith
    · linarith
  exact ⟨by linarith, by linarith, hd⟩

/-! ## Fits of symmetric solids -/

/-- Let `v` be a copy of a solid `cap x z p` with angles of at least 90 degrees at the apex. If all fits of this solid permute the shadows of the three
edges at the apex, then every fit of `v` is a trivial pose. -/
theorem shadowFitsOnlyNearSymmetry_of_cap {v : Fin 7 → ℝ³} {a : ℝ³} {s x z g : ℝ} {p : Fin 3 → ℝ³} (hs0 : s ≠ 0) (hg : -(1 / 10) ≤ g)
    (hg0 : g ≤ 0) (hp : Sym g p) (eI : ∀ i, v (![6, 0, 1, 2, 3, 4, 5] i) = a + s • cap x z p i)
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap x z p i) ∈ convexHull ℝ (Set.range fun j => sh Ro (cap x z p j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (p i) = sh Ro (p (π i))) {ε : ℝ} (hε : 0 < ε) :
    ShadowFitsOnlyNearSymmetry v ε := by
  intro Ri hRi Ro hRo o hf
  let u : Fin 7 → ℝ³ := cap x z p
  change ∀ i, v (![6, 0, 1, 2, 3, 4, 5] i) = a + s • u i at eI
  have hsi : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0
  have hs : ∀ j : Fin 7, ∃ i : Fin 7, ![(6 : Fin 7), 0, 1, 2, 3, 4, 5] i = j := by decide
  -- the fit of the scaled solid
  have hF : ∀ i, s⁻¹ • (o + sh Ri a - sh Ro a) + sh Ri (u i) ∈ convexHull ℝ (Set.range fun j => sh Ro (u j)) := by
    intro i
    let L : ℝ² →ᵃ[ℝ] ℝ² := s⁻¹ • (AffineMap.id ℝ ℝ² - AffineMap.const ℝ ℝ² (sh Ro a))
    have hL : ∀ y, L y = s⁻¹ • (y - sh Ro a) := fun y => rfl
    have h1 : L (o + sh Ri (v (![6, 0, 1, 2, 3, 4, 5] i))) ∈
        L '' convexHull ℝ (Set.range fun j => sh Ro (v j)) := Set.mem_image_of_mem _ (hf _)
    rw [AffineMap.image_convexHull, hL, eI, ArcCap.sh_add_right, sh_smul_right] at h1
    have h2 : s⁻¹ • (o + (sh Ri a + s • sh Ri (u i)) - sh Ro a) =
        s⁻¹ • (o + sh Ri a - sh Ro a) + sh Ri (u i) := by
      linear_combination (norm := module) hsi • sh Ri (u i)
    rw [h2] at h1
    refine convexHull_mono ?_ h1
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := hs j
    refine ⟨k, ?_⟩
    simp only
    rw [hL, eI, ArcCap.sh_add_right, sh_smul_right]
    linear_combination (norm := module) (-hsi) • sh Ro (u k)
  obtain ⟨π, hπ⟩ := hfit Ri hRi Ro hRo _ hF
  obtain ⟨G, hG, hGp⟩ := exists_orth (abs_le.2 ⟨by linarith, by linarith⟩) hp (hp.perm π)
  refine ⟨G, hG, ⟨a - G.toEuclideanLin a, ?_⟩, fun i j => ?_⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, rfl⟩ := hs j
    obtain ⟨k, hk⟩ := cap_perm x z p π i
    refine ⟨![6, 0, 1, 2, 3, 4, 5] k, ?_⟩
    simp only
    have h1 : G.toEuclideanLin (u i) = u k := by
      rw [map_cap]; refine Eq.trans ?_ hk; congr 1; ext l : 1; exact hGp l
    rw [eI, eI, map_add, map_smul, h1]; abel
  · have hG' : Gᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := MinimalityExtra.orth_iff.2 (by
      rw [Matrix.transpose_transpose]; exact MinimalityExtra.orth_iff' hG)
    have hQ := MinimalityExtra.new_rot hG' hRo
    rw [Matrix.det_transpose, Matrix.transpose_transpose] at hQ
    have hsh : ∀ i, sh Ri (p i) = sh (Matrix.diagonal ![1, 1, G.det] * Ro * G) (p i) := by
      intro i
      rw [hπ, Matrix.mul_assoc]
      refine Eq.trans ?_ (MinimalityExtra.proj_diag _ _ _).symm
      rw [MinimalityExtra.tel_mul, hGp]; rfl
    have E := hp.edges
    have hR := eq_of_sh_eq hg hg0 E.h0 E.h1 E.h2 E.h01 E.h02 E.h12 hRi hQ (hsh 0) (hsh 1) (hsh 2)
    rw [← hR, sub_self]
    simpa using hε

/-- If `hfit` holds, then every fit of the SeptopertM18 is a trivial pose. -/
theorem shadowFitsOnlyNearSymmetry_m18
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i))) {ε : ℝ} (hε : 0 < ε) :
    ShadowFitsOnlyNearSymmetry (septopertM18Pulled 0) ε :=
  shadowFitsOnlyNearSymmetry_of_cap (by norm_num) (by norm_num) le_rfl sym_edgesM18 septopertM18_eq hfit hε

end ThreefoldNear

namespace MinimalityExtra

open ThreefoldNear Robust

theorem acuteSolidsNearSeptopertM18AreLocallyRupert : AcuteSolidsNearSeptopertM18AreLocallyRupert := by
  obtain ⟨ε, hε, H⟩ := exists_radius_of_eventually eventually_acute
  refine ⟨ε, hε, fun w hw hs ha => H w hw hs ?_⟩
  by_contra hcon
  exact ha.not_ge ((angle_iff _ _ _).2 (not_lt.1 hcon))

theorem nopertsNearSeptopertM18
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (22 / 64) edgesM18 u → RigidAt (cap (64 / 81) (22 / 81) edgesM18) u) :
    NopertsNearSeptopertM18 := by
  obtain ⟨ε, hε, H⟩ := exists_radius_of_eventually ((eventually_iff hfit hrig).and eventually_angles)
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨h1, h2⟩ := H w hw
  rw [h1, angle_iff, angle_iff, angle_iff]
  constructor
  · rintro ⟨hs, hg⟩
    exact ⟨hs, hg, (h2 hs).1.trans_le hg, (h2 hs).2.trans_le hg⟩
  · rintro ⟨hs, hg, -⟩
    exact ⟨hs, hg⟩

theorem septopertM18FamilyOfNoperts
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i)))
    (hrig : ∀ u, u ≠ 0 → ¬ Degenerate (22 / 64) edgesM18 u → RigidAt (cap (64 / 81) (22 / 81) edgesM18) u) :
    SeptopertM18FamilyOfNoperts := by
  obtain ⟨ε, hε, H⟩ := exists_radius_family ((eventually_iff hfit hrig).and eventually_near)
  refine ⟨ε, hε, fun a c d ha hc hd => ?_, fun a c d a' c' d' ha hc hd ha' hc' hd' ⟨σ, hσ⟩ =>
    family_inj (H a c d ha hc hd).2 (H a' c' d' ha' hc' hd').2 hσ⟩
  rw [(H a c d ha hc hd).1, family_inner]
  constructor
  · rintro ⟨-, h⟩; linarith
  · exact fun h => ⟨family_symm a c d, by linarith⟩

theorem passagesOfPulledSeptopertM18Shrink
    (hfit : ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, ∀ o : ℝ², (∀ i, o + sh Ri (cap (64 / 81) (22 / 81) edgesM18 i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (cap (64 / 81) (22 / 81) edgesM18 j))) →
      ∃ π : Equiv.Perm (Fin 3), ∀ i, sh Ri (edgesM18 i) = sh Ro (edgesM18 (π i))) :
    PassagesOfPulledSeptopertM18Shrink :=
  fun ε hε => pulledSeptopertM18HasOnlyLocalPassages ε (shadowFitsOnlyNearSymmetry_m18 hfit hε)

end MinimalityExtra
