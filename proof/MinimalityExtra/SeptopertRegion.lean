module

public import MinimalityExtra
public import MinimalityExtra.SymmetricNoperts
public import MinimalityExtra.FamilyDomain
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The region of the symmetric Noperts with the faces of the Septopert

Proofs of `SymmetricSeptopertHasFaces`, `OutsideSeptopertRegionIsLocallyRupert`, `SymmetricNopertsLieInRegion`, `SeptopertClassicIsInRegion` and
`SeptopertRegionIsEnclosed`.

* `mem_region` puts the walls together: `isLocallyRupert_cap`, `isLocallyRupert_cap_small`, `isLocallyRupert_cap_edge`, `isLocallyRupert_cap_face`.
* `region_subset_shapes`: The conditions of the region are not strict, but they imply the strict inequalities for the faces. The main step is
  `faceK_pos`: the wall `face` at `r = 1`, and at some `r < 1` if the first is an equality.
* `isClosed_region`, `isOpen_shapes`: The region is closed and the set of all solids with the right faces is open. So a path cannot leave the region
  without a solid that has the right faces and is outside (`exists_lt_one`).
* The last section allows for one more wall, given by any closed set.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SeptopertRegion

open Robust ArcCap ThreefoldNear ThreefoldEdge ThreefoldFace NearSept.Domain MinimalityExtra Set

/-! ## The region contains only solids with the right faces -/

theorem cos_mul (m : ℝ) : septopertCos m * (m ^ 2 + 2) = 1 - 2 * m := div_mul_cancel₀ _ (by positivity)

theorem cos_nonpos {m : ℝ} (h : 1 / 2 ≤ m) : septopertCos m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem cos_ge (m : ℝ) : -(1 / 2) ≤ septopertCos m := by
  rw [septopertCos, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (m - 2)]

theorem face_iff {x z g : ℝ} (H : SeptopertWalls x z g) (r : ℝ) (hT : 0 < faceT x z g r) : 0 ≤ faceF x z g r := H.face r hT

/-- `F (1)` is a positive multiple of `K`. -/
theorem factor_pos {x z g : ℝ} (hg : g ≤ 0) (hg' : -(1 / 2) ≤ g) (hz : 0 ≤ z) (hx : x ≤ 1) (h : 1 / 2 ≤ x - z) :
    0 < 2 * (x + z) + g * (6 * x + 2 * z - 4) := by
  rcases le_total (6 * x + 2 * z - 4) 0 with h1 | h1
  · linarith only [hz, h, mul_nonneg_of_nonpos_of_nonpos hg h1]
  · linarith only [hz, hx, mul_le_mul_of_nonneg_right hg' h1]

theorem faceT_one {x z g : ℝ} (hg : g ≤ 0) (hg' : -(1 / 2) ≤ g) (h : 1 / 2 ≤ x - z) : 0 < faceT x z g 1 := by
  have h0 : 0 < 3 * x ^ 2 - 3 * x + 1 - z := by linarith only [h, sq_nonneg (3 * x - 2)]
  have h1 : 0 < (x - z) ^ 2 + (x - z) := by nlinarith only [h]
  have e : faceT x z g 1 = (1 + 2 * g) * (3 * x ^ 2 - 3 * x + 1 - z) + (-g) * ((x - z) ^ 2 + (x - z)) := by
    simp only [faceT, faceα, faceβ]; ring
  rw [e]
  rcases eq_or_lt_of_le hg with rfl | hg0
  · simpa using h0
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0.le) (mul_pos (by linarith) h1)

/-- In the region, `w 1` is higher than `p 0` in the direction of `p 0 + p 1`. -/
theorem faceK_pos {x z g : ℝ} (hg : g ≤ 0) (hg' : -(1 / 2) ≤ g) (hz : 0 ≤ z) (hx : x ≤ 1) (H : SeptopertWalls x z g) : 0 < faceK x z g := by
  have h := H.half
  by_contra! hK
  have e : faceF x z g 1 = faceK x z g * (2 * (x + z) + g * (6 * x + 2 * z - 4)) := by simp only [faceF, faceK, faceA, faceB, faceC]; ring
  have h1 := face_iff H 1 (faceT_one hg hg' h)
  rw [e] at h1
  have hK0 : faceK x z g = 0 := le_antisymm hK (nonneg_of_mul_nonneg_left h1 (factor_pos hg hg' hz hx h))
  -- the corner `x = 1`, `z = 0`, `g = 0`
  have corner : x = 1 → z = 0 → g = 0 → False := by
    rintro rfl rfl rfl
    have := face_iff H (1 / 2) (by norm_num [faceT, faceα, faceβ])
    norm_num [faceF, faceA, faceB, faceC] at this
  rcases eq_or_lt_of_le hz with rfl | hz0
  · simp only [faceK] at hK0
    have h2 : g * (3 * x - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg (by linarith only [h])
    have hx1 : x = 1 := by linarith only [hx, hK0, h2]
    subst hx1
    exact corner rfl rfl (by linarith only [hg, hK0])
  rcases eq_or_lt_of_le hx with rfl | hx1
  · have hE := H.edge
    simp only [faceK] at hK0
    have h2 : g * (2 + z) = -z := by linear_combination hK0
    have h3 : z * (1 - z ^ 2) ≤ 0 := by
      have : z * (1 - z ^ 2) = (2 + z) * ((1 - g) * (1 ^ 2 + 2 * 1 * z - 1 - z) + g * (2 * 1 + z - 1) ^ 2) := by
        linear_combination (-(1 + z + z ^ 2)) * h2
      rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hE
    linarith only [h3, mul_pos hz0 (by nlinarith only [hz0, h, h3] : 0 < 1 - z ^ 2)]
  · obtain ⟨r, hF, hT⟩ := exists_ratio ⟨hz0, h, hx1, hg, hK0.ge⟩ hK0
    exact absurd (face_iff H r hT) (not_le.2 hF)

/-- The triples for which the solid has the faces of the Septopert. -/
def shapes : Set (ℝ × ℝ × ℝ) := {c | -1 < c.2.2 ∧ c.2.2 < 2 ∧ 0 < c.2.1 ∧ c.2.1 < c.1 ∧ 1 < 2 * c.1 + c.2.1}

theorem region_subset_shapes : septopertRegion ⊆ shapes := by
  rintro ⟨x, z, m⟩ ⟨⟨h1, h2⟩, hz, hx, H⟩
  dsimp only at h1 h2 hz hx H
  have h := H.half
  have hg := cos_nonpos h1
  have hK := faceK_pos hg (cos_ge m) hz hx H
  simp only [faceK] at hK
  have hz0 : 0 < z := by
    refine lt_of_le_of_ne hz fun h0 => ?_
    subst h0
    linarith only [hx, hK, mul_nonpos_of_nonpos_of_nonneg hg (by linarith : 0 ≤ 3 * x + 0 - 1)]
  have hm : m < 2 := by
    refine lt_of_le_of_ne h2 fun h0 => ?_
    rw [h0, show septopertCos 2 = -(1 / 2) by norm_num [septopertCos]] at hK
    linarith
  exact ⟨by dsimp only; linarith, hm, hz0, by dsimp only; linarith, by dsimp only; linarith⟩

theorem isOpen_shapes : IsOpen shapes := by
  change IsOpen ({c : ℝ × ℝ × ℝ | -1 < c.2.2} ∩ ({c | c.2.2 < 2} ∩ ({c | 0 < c.2.1} ∩ ({c | c.2.1 < c.1} ∩ {c | 1 < 2 * c.1 + c.2.1}))))
  refine IsOpen.inter (isOpen_lt ?_ ?_) (IsOpen.inter (isOpen_lt ?_ ?_) (IsOpen.inter (isOpen_lt ?_ ?_)
    (IsOpen.inter (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)))) <;> fun_prop

theorem isClosed_region : IsClosed septopertRegion := by
  have hc : Continuous fun c : ℝ × ℝ × ℝ => septopertCos c.2.2 := by
    unfold septopertCos
    exact Continuous.div (by fun_prop) (by fun_prop) fun c => by positivity
  have e : septopertRegion = {c | 1 / 2 ≤ c.2.2} ∩ {c | c.2.2 ≤ 2} ∩ {c | 0 ≤ c.2.1} ∩ {c | c.1 ≤ 1} ∩ {c | 1 / 2 ≤ c.1 - c.2.1} ∩
      {c | (1 - septopertCos c.2.2) * (c.1 ^ 2 + 2 * c.1 * c.2.1 - c.1 - c.2.1) + septopertCos c.2.2 * (2 * c.1 + c.2.1 - 1) ^ 2 ≤ 0} ∩
      ⋂ r : ℝ, ({c | faceT c.1 c.2.1 (septopertCos c.2.2) r ≤ 0} ∪ {c | 0 ≤ faceF c.1 c.2.1 (septopertCos c.2.2) r}) := by
    ext c
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4, H⟩
      exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, H.half⟩, H.edge⟩, fun r => (le_or_gt _ _).imp_right (face_iff H r)⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
      exact ⟨⟨h1, h2⟩, h3, h4, h5, h6, fun r hr => (h7 r).resolve_left (not_le.2 hr)⟩
  rw [e]
  refine ((((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
    (isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter (isClosed_iInter fun r => (isClosed_le ?_ ?_).union (isClosed_le ?_ ?_)) <;>
    (try simp only [faceT, faceF, faceA, faceB, faceC, faceα, faceβ]) <;> fun_prop

/-- The region is bounded and closed. -/
theorem isCompact_region : IsCompact septopertRegion := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)))).of_isClosed_subset isClosed_region ?_
  rintro ⟨x, z, m⟩ ⟨⟨h1, h2⟩, hz, hx, H⟩
  have h := H.half
  dsimp only at h1 h2 hz hx h
  exact ⟨⟨by linarith, hx⟩, ⟨hz, by dsimp only; linarith⟩, by dsimp only; linarith, h2⟩

/-! ## Outside the region -/

/-- The walls for `x` and `g`, for the solid in the form `a + s • cap x z P`. -/
theorem half_and_nonpos {a : ℝ³} {s x z g : ℝ} {P : Fin 3 → ℝ³} (hs : 0 < s) (hP : Sym g P) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hz : 0 < z)
    (hzx : z < x) (hn : 1 < 2 * x + z) (hL : ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z P i)) :
    1 / 2 ≤ x - z ∧ x < 1 ∧ g ≤ 0 := by
  have h1 : 1 / 2 ≤ x - z := by
    by_contra! h
    exact hL (isLocallyRupert_cap_small hs hP hg hg' hzx h)
  have h2 : x < 1 := by
    by_contra! h
    exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inl h))
  refine ⟨h1, h2, ?_⟩
  by_contra! h
  exact hL (isLocallyRupert_cap hs hP h hg hz hzx (by linarith) h2)

/-- The walls together, for the solid in the form `a + s • cap x z P`. -/
theorem mem_region {a : ℝ³} {s x z g m : ℝ} {P : Fin 3 → ℝ³} (hs : 0 < s) (hP : Sym g P) (hg : g < 1) (hg' : 0 < 1 + 2 * g) (hz : 0 < z)
    (hzx : z < x) (hn : 1 < 2 * x + z) (hm : g * (m ^ 2 + 2) = 1 - 2 * m) (hm2 : m ≤ 2)
    (hL : ¬ IsLocallyRupert (Finset.univ.image fun i => a + s • cap x z P i)) : (x, z, m) ∈ septopertRegion := by
  obtain ⟨hxz, hx1, hg0⟩ := half_and_nonpos hs hP hg hg' hz hzx hn hL
  have ec : septopertCos m = g := by rw [septopertCos, ← hm, mul_div_cancel_right₀ _ (by positivity)]
  have hm1 : 1 / 2 ≤ m := by linarith [mul_nonpos_of_nonpos_of_nonneg hg0 (by positivity : 0 ≤ m ^ 2 + 2)]
  refine ⟨⟨hm1, hm2⟩, hz.le, hx1.le, ?_⟩
  dsimp only
  rw [ec]
  refine ⟨hxz, ?_, fun r hr => ?_⟩
  · by_contra! h
    exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inr h))
  · by_contra! h
    exact hL (isLocallyRupert_cap_face hs hP hg hg' hz hzx hn (Or.inr ⟨r, h, hr⟩))

/-- The seven points as a set, with the apex first. -/
theorem image_eq {a : ℝ³} {s x z : ℝ} {p q P : Fin 3 → ℝ³} (hp : ∀ k, p k = a + s • P k)
    (hq : ∀ k, q k = a + s • (x • ∑ j, P j + (z - x) • P k)) :
    ({a, p 0, p 1, p 2, q 0, q 1, q 2} : Finset ℝ³) = Finset.univ.image fun i => a + s • cap x z P i := by
  have e0 : a = a + s • cap x z P 0 := by change a = a + s • (0 : ℝ³); rw [smul_zero, add_zero]
  have e4 : q 0 = a + s • cap x z P 4 := by
    rw [hq, Fin.sum_univ_three]; change _ = a + s • (z • P 0 + x • P 1 + x • P 2); module
  have e5 : q 1 = a + s • cap x z P 5 := by
    rw [hq, Fin.sum_univ_three]; change _ = a + s • (x • P 0 + z • P 1 + x • P 2); module
  have e6 : q 2 = a + s • cap x z P 6 := by
    rw [hq, Fin.sum_univ_three]; change _ = a + s • (x • P 0 + x • P 1 + z • P 2); module
  have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [hu]
  simp only [Finset.image_insert, Finset.image_singleton]
  rw [← e0, ← e4, ← e5, ← e6, hp 0, hp 1, hp 2]
  rfl

theorem solid_eq (x z m : ℝ) : symmetricSeptopert (x, z, m) = raw x z m := by
  funext i
  ext k
  fin_cases i <;> fin_cases k <;> simp [symmetricSeptopert, raw, e, Fin.sum_univ_three] <;> ring

theorem image_solid (v : Fin 7 → ℝ³) : Finset.univ.image v = {v 6, v 0, v 1, v 2, v 3, v 4, v 5} := by
  have hu : (Finset.univ : Finset (Fin 7)) = {6, 0, 1, 2, 3, 4, 5} := by decide
  rw [hu]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- If the solid with the numbers `x, z, m` is not locally Rupert, then the numbers are in the region. -/
theorem mem_region_of_not {x z m : ℝ} (h1 : -1 < m) (h2 : m < 2) (hz : 0 < z) (hzx : z < x) (hn : 1 < 2 * x + z)
    (hL : ¬ IsLocallyRupert (Finset.univ.image (symmetricSeptopert (x, z, m)))) : (x, z, m) ∈ septopertRegion := by
  have hD : 0 < m ^ 2 + 2 := by positivity
  have hr := Real.sqrt_pos.2 hD
  have hrr : √(m ^ 2 + 2) * √(m ^ 2 + 2) = m ^ 2 + 2 := Real.mul_self_sqrt hD.le
  generalize √(m ^ 2 + 2) = r at hr hrr
  have hP : Sym (septopertCos m) fun k => r⁻¹ • e m k := fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right, inner_e (cos_mul m), ← hrr]
    field_simp
  refine mem_region (a := 0) hr hP ?_ ?_ hz hzx hn (cos_mul m) h2.le ?_
  · rw [septopertCos, div_lt_one hD]; nlinarith only [h1]
  · have : 1 + 2 * septopertCos m = (m - 2) ^ 2 / (m ^ 2 + 2) := by rw [septopertCos]; field_simp; ring
    rw [this]; exact div_pos (pow_pos_of_ne h2.ne) hD
  · rw [← image_eq (a := 0) (s := r) (x := x) (z := z) (p := e m) (q := fun k => x • ∑ j, e m j + (z - x) • e m k)]
    · rw [image_solid, solid_eq] at hL
      exact hL
    · intro k; rw [zero_add, smul_inv_smul₀ hr.ne']
    · intro k; rw [zero_add, ← Finset.smul_sum, smul_comm x, smul_comm (z - x), ← smul_add, smul_inv_smul₀ hr.ne']
where
  pow_pos_of_ne {m : ℝ} (h : m ≠ 2) : 0 < (m - 2) ^ 2 := by
    have := sub_ne_zero.2 h
    positivity

theorem _root_.MinimalityExtra.outsideSeptopertRegionIsLocallyRupert : OutsideSeptopertRegionIsLocallyRupert :=
  fun _ _ _ h1 h2 hz hzx hn h => not_not.1 fun hL => h (mem_region_of_not h1 h2 hz hzx hn hL)

theorem _root_.MinimalityExtra.symmetricNopertsLieInRegion : SymmetricNopertsLieInRegion := by
  intro a p q H hL
  obtain ⟨n, f0, f1, f2, -⟩ := id H.face_app
  obtain ⟨s, g, x, z, P, hs, hg, hg', hP, hp, hq⟩ := SymmetricNoperts.exists_cap H.symmetry f0 f1 f2
  obtain ⟨hz, hzx, hn⟩ := SymmetricNoperts.shape_of_faces hs hp hq H.face_app
    (by obtain ⟨n, h1, h2, h3, -, h4, -⟩ := H.face_ppq; exact ⟨n, h1, h2, h3, h4⟩)
    (by obtain ⟨n, h1, h2, h3, h4⟩ := H.face_qqq; exact ⟨n, h1, h2, h3, h4 0⟩)
  have hp' : ∀ k, p k = a + s • P k := fun k => eq_add_of_sub_eq' (hp k)
  have hq' : ∀ k, q k = a + s • (x • ∑ j, P j + (z - x) • P k) := fun k => eq_add_of_sub_eq' (hq k)
  rw [image_eq hp' hq'] at hL
  obtain ⟨-, -, hg0⟩ := half_and_nonpos hs hP hg hg' hz hzx hn hL
  obtain ⟨m, hm, hm', hgm⟩ := exists_m hg0 hg'
  refine ⟨(x, z, m), mem_region hs hP hg hg' hz hzx hn hgm hm' hL, ?_⟩
  -- the isometry
  have hD : 0 < m ^ 2 + 2 := by positivity
  have hr := Real.sqrt_pos.2 hD
  have hrr : √(m ^ 2 + 2) * √(m ^ 2 + 2) = m ^ 2 + 2 := Real.mul_self_sqrt hD.le
  generalize √(m ^ 2 + 2) = r at hr hrr
  obtain ⟨Λ, hΛ⟩ := exists_isometry_of_inner (u := fun k => r • P k) (v := e m) (fun i j => by
    rw [real_inner_smul_left, real_inner_smul_right, hP, inner_e hgm, ← hrr, mul_assoc]) (by
    have : Minimality.det3 (e m 0) (e m 1) (e m 2) = (m + 1) ^ 2 * (2 - m) := by
      simp [e, Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    rw [this]
    have : m ≠ 2 := by rintro rfl; norm_num at hgm; linarith
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 this.symm))
  have hΛ : ∀ k, P k = r⁻¹ • Λ (e m k) := fun k => by rw [← hΛ, inv_smul_smul₀ hr.ne']
  refine ⟨s * r⁻¹, Λ.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ a), by positivity, fun i => ?_⟩
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, map_smul, solid_eq]
  have hP' : ∀ k, a + s • P k = a + (s * r⁻¹) • Λ (e m k) := fun k => by rw [hΛ, smul_smul]
  have hQ' : ∀ k, a + s • (x • ∑ j, P j + (z - x) • P k) = a + (s * r⁻¹) • Λ (x • ∑ j, e m j + (z - x) • e m k) := fun k => by
    simp only [Fin.sum_univ_three, map_add, map_smul, hΛ]; module
  fin_cases i
  · exact (hp' 0).trans (hP' 0)
  · exact (hp' 1).trans (hP' 1)
  · exact (hp' 2).trans (hP' 2)
  · exact (hq' 0).trans (hQ' 0)
  · exact (hq' 1).trans (hQ' 1)
  · exact (hq' 2).trans (hQ' 2)
  · change a = a + (s * r⁻¹) • Λ 0
    rw [map_zero, smul_zero, add_zero]

/-! ## The faces -/

theorem symmetric (x z m : ℝ) (π : Equiv.Perm (Fin 3)) : ∃ g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³, g (raw x z m 6) = raw x z m 6 ∧
    ∀ k, g (e m k) = e m (π k) ∧ g (x • ∑ j, e m j + (z - x) • e m k) = x • ∑ j, e m j + (z - x) • e m (π k) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have he : ∀ k, L (e m k) = e m (π k) := by
    have e1 : ∀ k j : Fin 3, e m k j = if j = k then -m else 1 := by
      intro k j; fin_cases k <;> fin_cases j <;> simp [e]
    intro k
    ext i
    simp only [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, e1, Equiv.symm_apply_eq]
  refine ⟨L.toAffineIsometryEquiv, L.map_zero, fun k => ⟨he k, ?_⟩⟩
  change L _ = _
  rw [map_add, map_smul, map_smul, map_sum, he]
  simp only [he]
  rw [Equiv.sum_comp π (e m)]

theorem _root_.MinimalityExtra.symmetricSeptopertHasFaces : SymmetricSeptopertHasFaces := by
  refine ⟨fun x z m h1 h2 hz hzx hn => ?_, fun c hc => (region_subset_shapes hc).2⟩
  have k1 : 0 < (2 - m) * (m + 1) := mul_pos (by linarith) (by linarith)
  have k2 : 0 < (2 - m) * (2 * x + z - 1) := mul_pos (by linarith) (by linarith)
  have k3 : 0 < (m + 1) * ((2 - m) * (2 * x + z - 1)) := mul_pos (by linarith) k2
  have k4 : 0 < (x - z) * ((m + 1) * ((2 - m) * (2 * x + z - 1))) := mul_pos (by linarith) k3
  have k5 : 0 < z * ((2 - m) * (m + 1)) := mul_pos hz k1
  have k6 : 0 < x * ((2 - m) * (m + 1)) := mul_pos (by linarith) k1
  have k7 : 0 < (2 - m) * (2 * x + z) := mul_pos (by linarith) (by linarith)
  refine ⟨fun π => ?_, ⟨!₂[-1, -1, 1 - m], ?_⟩,
    ⟨!₂[-(2 * x - m * z - 1), -(2 * x - m * z - 1), 2 * (z + x * (1 - m)) + m - 1], ?_⟩, ⟨!₂[1, 1, 1], ?_⟩⟩
  · obtain ⟨g, h0, h⟩ := symmetric x z m π
    rw [solid_eq]
    refine ⟨g, h0, fun k => ?_⟩
    have ep : ∀ k, (![raw x z m 0, raw x z m 1, raw x z m 2] : Fin 3 → ℝ³) k = e m k := by intro k; fin_cases k <;> rfl
    have eq : ∀ k, (![raw x z m 3, raw x z m 4, raw x z m 5] : Fin 3 → ℝ³) k = x • ∑ j, e m j + (z - x) • e m k := by
      intro k; fin_cases k <;> rfl
    rw [ep, ep, eq, eq]
    exact h k
  · simp [symmetricSeptopert, inner3, Fin.forall_fin_succ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [k1, k6, k5]
  · simp [symmetricSeptopert, inner3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [k5, k3, k4]
  · simp [symmetricSeptopert, inner3, Fin.forall_fin_succ]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h2, k2]

/-! ## Septopert Classic -/

theorem _root_.MinimalityExtra.septopertClassicIsInRegion : SeptopertClassicIsInRegion := by
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun r _ => ?_⟩, fun i => ?_⟩
  · norm_num [septopertClassicNumbers]
  · norm_num [septopertClassicNumbers]
  · norm_num [septopertClassicNumbers]
  · norm_num [septopertClassicNumbers]
  · norm_num [septopertClassicNumbers]
  · norm_num [septopertClassicNumbers, septopertCos]
  · -- the discriminant is negative
    have key : ∀ A B C : ℝ, 0 < C → B ^ 2 < 4 * A * C → 0 ≤ A + B * r + C * r ^ 2 := fun A B C hC h => by
      have : 0 ≤ 4 * C * (A + B * r + C * r ^ 2) := by linarith only [h, sq_nonneg (2 * C * r + B)]
      exact nonneg_of_mul_nonneg_right this (by linarith)
    refine key _ _ _ ?_ ?_ <;> norm_num [septopertClassicNumbers, septopertCos]
  · ext k
    fin_cases i <;> fin_cases k <;> simp [symmetricSeptopert, septopertClassicNumbers] <;> norm_num

/-! ## The region is enclosed -/

/-- A connected set that meets a closed set `R` is in `R`, if it contains no point of `T \ R`, where `T` is an open set around `R`. -/
theorem subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {R T S : Set X} (hR : IsClosed R) (hT : IsOpen T) (hRT : R ⊆ T)
    (hS : IsPreconnected S) (hSR : (S ∩ R).Nonempty) (h : ∀ c ∈ S, c ∈ T → c ∈ R) : S ⊆ R := by
  by_contra hn
  obtain ⟨c, hc, hcR⟩ := not_subset.1 hn
  obtain ⟨d, hd, hdT, hdR⟩ := hS T Rᶜ hT hR.isOpen_compl (fun y _ => (em (y ∈ R)).imp_left fun h => hRT h)
    (hSR.mono (inter_subset_inter_right S hRT)) ⟨c, hc, hcR⟩
  exact hdR (h d hd hdT)

/-- A path that starts in a closed set `R` and ends outside meets `T \ R` before the end, where `T` is an open set around `R`. -/
theorem exists_lt_one {X : Type*} [TopologicalSpace X] {R T : Set X} (hR : IsClosed R) (hT : IsOpen T) (hRT : R ⊆ T) {γ : unitInterval → X}
    (hγ : Continuous γ) (h0 : γ 0 ∈ R) (h1 : γ 1 ∉ R) : ∃ t < 1, γ t ∈ T ∧ γ t ∉ R := by
  by_contra! h
  have h01 : (0 : unitInterval) < 1 := zero_lt_one
  have hS := subset_of_isPreconnected hR hT hRT (isPreconnected_Iio.image γ hγ.continuousOn) ⟨γ 0, mem_image_of_mem γ h01, h0⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)
  have h2 : (1 : unitInterval) ∈ closure (Iio 1) := by rw [closure_Iio' (a := (1 : unitInterval)) ⟨0, h01⟩]; exact le_refl _
  exact h1 (closure_minimal hS hR (image_closure_subset_closure_image hγ (mem_image_of_mem γ h2)))

theorem _root_.MinimalityExtra.septopertRegionIsEnclosed : SeptopertRegionIsEnclosed := by
  have key : ∀ c ∈ shapes, c ∉ septopertRegion → IsLocallyRupert (Finset.univ.image (symmetricSeptopert c)) :=
    fun ⟨x, z, m⟩ ⟨h1, h2, h3, h4, h5⟩ h => outsideSeptopertRegionIsLocallyRupert x z m h1 h2 h3 h4 h5 h
  constructor
  · intro γ hγ h0 h1
    obtain ⟨t, ht, hT, hR⟩ := exists_lt_one isClosed_region isOpen_shapes region_subset_shapes hγ h0 h1
    exact ⟨t, ht, key _ hT hR⟩
  · intro S hS hSR hL
    exact subset_of_isPreconnected isClosed_region isOpen_shapes region_subset_shapes hS hSR
      fun c hc hT => not_not.1 fun h => hL c hc (key c hT h)

/-! ## One more wall

Suppose that the solids of the region outside a closed set `C` are Rupert. Then the theorems hold for the smaller region `septopertRegion ∩ C`, with
"Rupert" in place of "locally Rupert". For example, `C` can be given by one more inequality. -/

section OneMoreWall

variable {C : Set (ℝ × ℝ × ℝ)} (hC : ∀ c ∈ septopertRegion, c ∉ C → IsRupert (Finset.univ.image (symmetricSeptopert c)))
include hC

theorem isRupert_of_notMem {c : ℝ × ℝ × ℝ} (hc : c ∈ shapes) (h : c ∉ septopertRegion ∩ C) :
    IsRupert (Finset.univ.image (symmetricSeptopert c)) := by
  by_cases hR : c ∈ septopertRegion
  · exact hC c hR fun h' => h ⟨hR, h'⟩
  · obtain ⟨x, z, m⟩ := c
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    exact IsLocallyRupert.isRupert (outsideSeptopertRegionIsLocallyRupert x z m h1 h2 h3 h4 h5 hR)

theorem exists_mem_of_not_isRupert {a : ℝ³} {p q : Fin 3 → ℝ³} (H : IsSymmetricSeptopertType a p q)
    (hL : ¬ IsRupert {a, p 0, p 1, p 2, q 0, q 1, q 2}) : ∃ c ∈ septopertRegion ∩ C, ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧
      ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • symmetricSeptopert c i) := by
  obtain ⟨c, hc, s, g, hs, h⟩ := symmetricNopertsLieInRegion a p q H fun h => hL (IsLocallyRupert.isRupert h)
  refine ⟨c, ⟨hc, ?_⟩, s, g, hs, h⟩
  by_contra hcC
  have h1 := Noperts.isRupert_image_smul s hs.ne' _ (hC c hc hcC)
  rw [Finset.image_image] at h1
  have h2 := image_affine g h1
  have e : (fun i => g (((fun v => s • v) ∘ symmetricSeptopert c) i)) = ![p 0, p 1, p 2, q 0, q 1, q 2, a] := funext fun i => (h i).symm
  rw [e, image_solid] at h2
  exact hL h2

theorem exists_isRupert_of_path (hC' : IsClosed C) {γ : unitInterval → ℝ × ℝ × ℝ} (hγ : Continuous γ) (h0 : γ 0 ∈ septopertRegion ∩ C)
    (h1 : γ 1 ∉ septopertRegion ∩ C) : ∃ t < 1, IsRupert (Finset.univ.image (symmetricSeptopert (γ t))) := by
  obtain ⟨t, ht, hT, hR⟩ := exists_lt_one (isClosed_region.inter hC') isOpen_shapes (inter_subset_left.trans region_subset_shapes) hγ h0 h1
  exact ⟨t, ht, isRupert_of_notMem hC hT hR⟩

theorem subset_of_noperts (hC' : IsClosed C) {S : Set (ℝ × ℝ × ℝ)} (hS : IsPreconnected S) (hSR : (S ∩ (septopertRegion ∩ C)).Nonempty)
    (hL : ∀ c ∈ S, ¬ IsRupert (Finset.univ.image (symmetricSeptopert c))) : S ⊆ septopertRegion ∩ C :=
  subset_of_isPreconnected (isClosed_region.inter hC') isOpen_shapes (inter_subset_left.trans region_subset_shapes) hS hSR
    fun c hc hT => not_not.1 fun h => hL c hc (isRupert_of_notMem hC hT h)

end OneMoreWall

end SeptopertRegion
