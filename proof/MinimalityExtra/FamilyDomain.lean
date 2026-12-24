module

public import MathlibSubset
public import MinimalityExtra
public import MinimalityExtra.SymmetricNoperts
public import MinimalityExtra.FamilyCubes
public import Pipeline.Similarity
public import MinimalityExtra.FamilyDomainSound
public import MinimalityExtra.FamilyDomainTree

/-!
# Symmetric Noperts with the faces of the Septopert lie in the 49 cubes

Proof of `SymmetricNopertsLieInCubes`, and of `SymmetricNopertsAreLocallyUnique` from the tables for the cubes.

The solid is `a + s • cap x z P` with unit vectors `P k` that have the same product `g` for any two of them (`SymmetricNoperts.exists_cap`).
We write `g = (1 - 2 m) / (m² + 2)` with `1/2 ≤ m ≤ 2`. Then, up to a rotation or reflection, `P k` is `(-m, 1, 1)` or a permutation of it,
divided by its length. So the solid is similar to `raw x z m`, whose coordinates have no square roots, and this is similar to a member of the
Septopert's family (`raw_eq`).
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace NearSept.Domain

open Robust ArcCap ThreefoldNear ThreefoldEdge ThreefoldFace MinimalityExtra

/-! ## The parameter `m` -/

theorem exists_m {g : ℝ} (hg : g ≤ 0) (hg' : 0 < 1 + 2 * g) : ∃ m, 1 / 2 ≤ m ∧ m ≤ 2 ∧ g * (m ^ 2 + 2) = 1 - 2 * m := by
  have hc : ContinuousOn (fun m : ℝ => (1 - 2 * m) - g * (m ^ 2 + 2)) (Set.Icc (1 / 2) 2) := by fun_prop
  obtain ⟨m, hm, h⟩ := intermediate_value_Icc' (by norm_num) hc (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨by norm_num; linarith, by norm_num; linarith⟩)
  exact ⟨m, hm.1, hm.2, by simp only at h; linarith⟩

theorem edge_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyEP.ev x z m - polyEN.ev x z m =
    (m ^ 2 + 2) * ((1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2) := by
  simp only [polyEP, polyEN, Poly.ev, T3.ev, V5.ev]; push_cast
  linear_combination ((x ^ 2 + 2 * x * z - x - z) - (2 * x + z - 1) ^ 2) * h

theorem low_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyKP.ev x z m - polyKN.ev x z m = (m ^ 2 + 2) * faceK x z g := by
  simp only [polyKP, polyKN, Poly.ev, T3.ev, V5.ev, faceK]; push_cast
  linear_combination (-(3 * x + z - 1)) * h

theorem A_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyAP.ev x z m - polyAN.ev x z m = (m ^ 2 + 2) ^ 2 * faceA x z g := by
  simp only [polyAP, polyAN, Poly.ev, T3.ev, V5.ev, faceA]; push_cast
  linear_combination (-((g * (m ^ 2 + 2) + (1 - 2 * m)) * (2 * x ^ 2 - 3 * x + z + 1) +
    (m ^ 2 + 2) * (4 * x ^ 2 + 6 * x * z - 2 * x + z ^ 2 - 5 * z))) * h

theorem B_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyBP.ev x z m - polyBN.ev x z m = (m ^ 2 + 2) ^ 2 * faceB x z g := by
  simp only [polyBP, polyBN, Poly.ev, T3.ev, V5.ev, faceB]; push_cast
  linear_combination (-((g * (m ^ 2 + 2) + (1 - 2 * m)) * (14 * x ^ 2 + 12 * x * z - 13 * x + 2 * z ^ 2 - 7 * z + 2) +
    (m ^ 2 + 2) * (4 * x ^ 2 + 4 * x * z - 6 * x + 2 * z ^ 2 + 4))) * h

theorem C_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyCP.ev x z m - polyCN.ev x z m = (m ^ 2 + 2) ^ 2 * faceC x z g := by
  simp only [polyCP, polyCN, Poly.ev, T3.ev, V5.ev, faceC]; push_cast
  linear_combination (-((g * (m ^ 2 + 2) + (1 - 2 * m)) * (2 * x ^ 2 - 2 * x + 1) +
    (m ^ 2 + 2) * (4 * x ^ 2 + 6 * x * z - 4 * x + z ^ 2 - 3 * z))) * h

theorem α_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyαP.ev x z m - polyαN.ev x z m = (m ^ 2 + 2) * faceα x z g := by
  simp only [polyαP, polyαN, Poly.ev, T3.ev, V5.ev, faceα]; push_cast
  linear_combination (-(x * (1 - x) - (1 - x - z ^ 2))) * h

theorem β_ev {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) : polyβP.ev x z m - polyβN.ev x z m = (m ^ 2 + 2) * faceβ x z g := by
  simp only [polyβP, polyβN, Poly.ev, T3.ev, V5.ev, faceβ]; push_cast
  linear_combination (-(4 * x ^ 2 + 2 * x * z - 5 * x - z + 1)) * h

/-- The conditions of the checker follow if the solid is not locally Rupert. -/
theorem cond_of_not {x z m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) (hxz : 1 / 2 ≤ x - z)
    (hE : (1 - g) * (x ^ 2 + 2 * x * z - x - z) + g * (2 * x + z - 1) ^ 2 ≤ 0) (hK : 0 < faceK x z g)
    (hF : ∀ r, faceF x z g r < 0 → faceT x z g r ≤ 0) : Cond x z m := by
  have hD : 0 < m ^ 2 + 2 := by positivity
  refine ⟨hxz, ?_, ?_, fun r hr => ?_⟩
  · rw [edge_ev h]; exact mul_nonpos_of_nonneg_of_nonpos hD.le hE
  · rw [low_ev h]; exact mul_pos hD hK
  · rw [A_ev h, B_ev h, C_ev h] at hr
    rw [α_ev h, β_ev h]
    have e : (m ^ 2 + 2) * faceβ x z g * r - (m ^ 2 + 2) * faceα x z g = (m ^ 2 + 2) * faceT x z g r := by rw [faceT]; ring
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos hD.le (hF r ?_)
    rw [faceF]
    exact neg_of_mul_neg_right (lt_of_eq_of_lt (by ring) hr) (sq_nonneg (m ^ 2 + 2))

/-! ## Coordinates -/

/-- The neighbors of the apex `0`. -/
def e (m : ℝ) : Fin 3 → ℝ³ := ![!₂[-m, 1, 1], !₂[1, -m, 1], !₂[1, 1, -m]]

/-- The solid, with the apex at the end. -/
noncomputable def raw (x z m : ℝ) : Fin 7 → ℝ³ :=
  ![e m 0, e m 1, e m 2, x • ∑ j, e m j + (z - x) • e m 0, x • ∑ j, e m j + (z - x) • e m 1, x • ∑ j, e m j + (z - x) • e m 2, 0]

/-- The solid is similar to a member of the family. -/
theorem raw_eq {x z m : ℝ} (h : 0 < rowS.ev x z m) : ∃ (A t : ℝ), 0 < A ∧ ∀ i,
    raw x z m i = A • septopertFamilyMember (par x z m) i + t • !₂[1, 1, 1] := by
  refine ⟨rowS.ev x z m / 2050254183777578450200, (rowS.ev x z m * 51420700 + rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 -
    rowR.ev x z m * 15230) / 2050254183777578450200, by positivity, ?_⟩
  have e0 : rowS.ev x z m * par x z m 0 = rowP.ev x z m := mul_div_cancel₀ _ h.ne'
  have e1 : rowS.ev x z m * par x z m 1 = rowQ.ev x z m := mul_div_cancel₀ _ h.ne'
  have e2 : rowS.ev x z m * par x z m 2 = rowR.ev x z m := mul_div_cancel₀ _ h.ne'
  generalize par x z m = p at e0 e1 e2
  have key : ∀ (y u v c₀ c₁ c₂ c₃ : ℝ), u = c₀ + c₁ * p 0 + c₂ * p 1 + c₃ * p 2 →
      y * 2050254183777578450200 = c₀ * rowS.ev x z m + c₁ * rowP.ev x z m + c₂ * rowQ.ev x z m + c₃ * rowR.ev x z m + v →
      y = rowS.ev x z m / 2050254183777578450200 * u + v / 2050254183777578450200 := fun y u v c₀ c₁ c₂ c₃ hu hy => by
    rw [hu, ← e0, ← e1, ← e2] at *
    linear_combination hy / 2050254183777578450200
  have ka : ∀ y, y = -m → y = rowS.ev x z m / 2050254183777578450200 * (-94063800 + 17512 * p 0) + (rowS.ev x z m * 51420700 +
      rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 := fun y hy =>
    key y _ _ (-94063800) 17512 0 0 (by ring) (by rw [hy]; simp only [V4.ev, rowS, rowP, rowQ, rowR]; push_cast; ring)
  have kb : ∀ y, y = 1 → y = rowS.ev x z m / 2050254183777578450200 * (32765100 + 1029 * p 0 + 15463 * p 1) + (rowS.ev x z m * 51420700 +
      rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 := fun y hy =>
    key y _ _ 32765100 1029 15463 0 (by ring) (by rw [hy]; simp only [V4.ev, rowS, rowP, rowQ, rowR]; push_cast; ring)
  have kc : ∀ y, y = 2 * x - z * m → y = rowS.ev x z m / 2050254183777578450200 * (70396800 + 9724 * p 0 - 14470 * p 1 + 13044 * p 2) +
      (rowS.ev x z m * 51420700 + rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 := fun y hy =>
    key y _ _ 70396800 9724 (-14470) 13044 (by ring) (by rw [hy]; simp only [V4.ev, rowS, rowP, rowQ, rowR]; push_cast; ring)
  have kd : ∀ y, y = z + x * (1 - m) → y = rowS.ev x z m / 2050254183777578450200 * (4778800 - 5437 * p 0 - 7481 * p 1 - 14137 * p 2) +
      (rowS.ev x z m * 51420700 + rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 := fun y hy =>
    key y _ _ 4778800 (-5437) (-7481) (-14137) (by ring) (by rw [hy]; simp only [V4.ev, rowS, rowP, rowQ, rowR]; push_cast; ring)
  have kh : ∀ y, y = 0 → y = rowS.ev x z m / 2050254183777578450200 * (-51420700 - 18421 * p 0 - 1495 * p 1 + 15230 * p 2) +
      (rowS.ev x z m * 51420700 + rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 := fun y hy =>
    key y _ _ (-51420700) (-18421) (-1495) 15230 (by ring) (by rw [hy]; ring)
  generalize rowS.ev x z m / 2050254183777578450200 = A at *
  generalize (rowS.ev x z m * 51420700 + rowP.ev x z m * 18421 + rowQ.ev x z m * 1495 - rowR.ev x z m * 15230) / 2050254183777578450200 = t at *
  intro i
  ext k
  fin_cases i <;> fin_cases k <;> simp [raw, e, septopertFamilyMember, Fin.sum_univ_three] <;>
    first | exact ka _ (by ring) | exact kb _ (by ring) | exact kc _ (by ring) | exact kd _ (by ring) | exact kh _ (by ring)

/-! ## The isometry -/

/-- An orthogonal matrix as a linear isometry equivalence. -/
theorem exists_isometry {M : Matrix (Fin 3) (Fin 3) ℝ} (h : Mᵀ * M = 1) : ∃ L : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ v, L v = M.toEuclideanLin v := by
  have h' : M * Mᵀ = 1 := mul_eq_one_comm.1 h
  refine ⟨LinearEquiv.isometryOfInner (LinearEquiv.ofLinearMap M.toEuclideanLin Mᵀ.toEuclideanLin ?_ ?_) fun x y => ?_, fun v => rfl⟩
  · ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h']
  · ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
  · change ⟪M.toEuclideanLin x, M.toEuclideanLin y⟫ = _
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]
    congr 1
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]

/-- Two bases with the same inner products are images of each other. -/
theorem exists_isometry_of_inner {u v : Fin 3 → ℝ³} (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) (hv : Minimality.det3 (v 0) (v 1) (v 2) ≠ 0) :
    ∃ L : ℝ³ ≃ₗᵢ[ℝ] ℝ³, ∀ k, u k = L (v k) := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => u k i
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => v k i
  have hUV : Uᵀ * U = Vᵀ * V := by
    ext i j
    have := h j i
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
    simpa [Matrix.mul_apply, U, V] using this
  have hdet : IsUnit V.det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hv ?_
    rw [Matrix.det_fin_three] at h0
    simp only [V, Matrix.of_apply] at h0
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    simp
    linarith
  have hM : (U * V⁻¹)ᵀ * (U * V⁻¹) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hUV, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one,
      ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.transpose_one]
  obtain ⟨L, hL⟩ := exists_isometry hM
  refine ⟨L, fun k => ?_⟩
  have h1 : U * V⁻¹ * V = U := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [hL]
  ext i
  have := congrFun (congrFun h1 i) k
  rw [Matrix.mul_apply] at this
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, U, V] using this.symm

theorem inner_e {m g : ℝ} (h : g * (m ^ 2 + 2) = 1 - 2 * m) (i j : Fin 3) : ⟪e m i, e m j⟫ = (m ^ 2 + 2) * if i = j then 1 else g := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [e] <;> linarith

/-! ## The theorems -/

/-- For any list of cubes with a tree that passes the test. -/
theorem exists_member {L : List Cb} {t : Tree} (ht : ∀ b, check L b t root = true) {a : ℝ³} {p q : Fin 3 → ℝ³} (H : IsSymmetricSeptopertType a p q)
    (hL : ¬ IsLocallyRupert {a, p 0, p 1, p 2, q 0, q 1, q 2}) : ∃ c ∈ L, ∃ t : Fin 3 → ℝ, c.Mem t ∧
      ∃ (s : ℝ) (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³), 0 < s ∧ ∀ i, (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = g (s • septopertFamilyMember t i) := by
  obtain ⟨n, f0, f1, f2, -⟩ := id H.face_app
  obtain ⟨s, g, x, z, P, hs, hg, hg', hP, hp, hq⟩ := SymmetricNoperts.exists_cap H.symmetry f0 f1 f2
  obtain ⟨hz, hzx, hn⟩ := SymmetricNoperts.shape_of_faces hs hp hq H.face_app
    (by obtain ⟨n, h1, h2, h3, -, h4, -⟩ := H.face_ppq; exact ⟨n, h1, h2, h3, h4⟩)
    (by obtain ⟨n, h1, h2, h3, h4⟩ := H.face_qqq; exact ⟨n, h1, h2, h3, h4 0⟩)
  have hp' : ∀ k, p k = a + s • P k := fun k => eq_add_of_sub_eq' (hp k)
  have hq' : ∀ k, q k = a + s • (x • ∑ j, P j + (z - x) • P k) := fun k => eq_add_of_sub_eq' (hq k)
  have hV : ({a, p 0, p 1, p 2, q 0, q 1, q 2} : Finset ℝ³) = Finset.univ.image fun i => a + s • cap x z P i := by
    have e0 : a = a + s • cap x z P 0 := by change a = a + s • (0 : ℝ³); rw [smul_zero, add_zero]
    have e4 : q 0 = a + s • cap x z P 4 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (z • P 0 + x • P 1 + x • P 2); module
    have e5 : q 1 = a + s • cap x z P 5 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (x • P 0 + z • P 1 + x • P 2); module
    have e6 : q 2 = a + s • cap x z P 6 := by
      rw [hq', Fin.sum_univ_three]; change _ = a + s • (x • P 0 + x • P 1 + z • P 2); module
    have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [hu]
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [← e0, ← e4, ← e5, ← e6, hp' 0, hp' 1, hp' 2]
    rfl
  rw [hV] at hL
  have hx1 : x < 1 := by
    by_contra! h
    exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inl h))
  have hxz : 1 / 2 ≤ x - z := by
    by_contra! h
    exact hL (isLocallyRupert_cap_small hs hP hg hg' hzx h)
  have hg0 : g ≤ 0 := by
    by_contra! h
    exact hL (isLocallyRupert_cap hs hP h hg hz hzx (by linarith) hx1)
  obtain ⟨m, hm, hm', hgm⟩ := exists_m hg0 hg'
  have hc : Cond x z m := cond_of_not hgm hxz
    (by by_contra! h; exact hL (isLocallyRupert_cap_edge hs hP hg hg' hz hzx hn (Or.inr h)))
    (by by_contra! h; exact hL (isLocallyRupert_cap_face hs hP hg hg' hz hzx hn (Or.inl h)))
    (fun r hr => by by_contra! h; exact hL (isLocallyRupert_cap_face hs hP hg hg' hz hzx hn (Or.inr ⟨r, hr, h⟩)))
  obtain ⟨h0, c, hcL, hcm⟩ := check_sound hc t root ht (by constructor <;> simp only [root] <;> push_cast <;> linarith)
  obtain ⟨A, τ, hA, hraw⟩ := raw_eq h0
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
  refine ⟨c, hcL, par x z m, hcm, s * r⁻¹ * A, Λ.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³
    (a + (s * r⁻¹ * τ) • Λ !₂[1, 1, 1])), by positivity, fun i => ?_⟩
  have h1 : (![p 0, p 1, p 2, q 0, q 1, q 2, a] : Fin 7 → ℝ³) i = a + (s * r⁻¹) • Λ (raw x z m i) := by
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
  rw [h1, hraw]
  simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, map_add, map_smul]
  module

theorem mem_cubes : ∀ c ∈ cubes, (c.x, c.y, c.z) ∈ septopertFamilyCubes ∧ c.h = 16 := by decide +kernel

theorem _root_.MinimalityExtra.symmetricNopertsLieInCubes : SymmetricNopertsLieInCubes := by
  intro a p q H hL
  obtain ⟨c, hc, t, ht, h⟩ := exists_member check_tree H hL
  obtain ⟨h1, h2⟩ := mem_cubes c hc
  refine ⟨_, h1, t, ?_, h⟩
  simpa [Cb.Mem, h2] using ht

/-! ## Local uniqueness -/

theorem image_affine {w : Fin 7 → ℝ³} (g : ℝ³ ≃ᵃⁱ[ℝ] ℝ³) (h : IsRupert (Finset.univ.image w)) : IsRupert (Finset.univ.image fun i => g (w i)) := by
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix B B g.linearIsometryEquiv.toLinearEquiv.toLinearMap
  have hM : ∀ v, M.toEuclideanLin v = g.linearIsometryEquiv v := fun v => by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.congr_fun (Matrix.toLin_toMatrix B B _) v
  have hO : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    exact LinearIsometryEquiv.toMatrix_mem_unitaryGroup _ _ _
  have := Noperts.Pipeline.isRupert_image_similarity (g 0) 1 one_pos M hO _ h
  rw [Finset.image_image] at this
  convert this using 2
  funext i
  simp only [Function.comp_apply, hM, one_smul]
  have := g.map_vadd 0 (w i)
  simp only [vadd_eq_add, add_zero] at this
  rw [this, add_comm]

/-- The edge between two vertices of the family is not too long. -/
theorem edge_le : ∀ c ∈ septopertFamilyCubes, |c.1| ≤ 1000 ∧ |c.2.1| ≤ 1000 := by decide +kernel

theorem dist_member {c : ℤ × ℤ × ℤ} (hc : c ∈ septopertFamilyCubes) {t : Fin 3 → ℝ} (h0 : |t 0 - c.1| ≤ 16) (h1 : |t 1 - c.2.1| ≤ 16) :
    dist (septopertFamilyMember t 0) (septopertFamilyMember t 1) ≤ 400000000 := by
  obtain ⟨b0, b1⟩ := edge_le c hc
  have b0 : |(c.1 : ℝ)| ≤ 1000 := by exact_mod_cast b0
  have b1 : |(c.2.1 : ℝ)| ≤ 1000 := by exact_mod_cast b1
  rw [abs_le] at *
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  simp [septopertFamilyMember]
  have k : ∀ y : ℝ, -200000000 ≤ y → y ≤ 200000000 → y ^ 2 ≤ 200000000 ^ 2 := fun y h h' => sq_le_sq' h h'
  have k1 := k (-94063800 + 17512 * t 0 - (32765100 + 1029 * t 0 + 15463 * t 1)) (by linarith) (by linarith)
  have k2 := k (32765100 + 1029 * t 0 + 15463 * t 1 - (-94063800 + 17512 * t 0)) (by linarith) (by linarith)
  linarith

/-- This follows from local uniqueness in the cubes. -/
theorem _root_.MinimalityExtra.symmetricNopertsAreLocallyUnique_of_family (h : SeptopertFamilyIsLocallyUnique) :
    SymmetricNopertsAreLocallyUnique := by
  obtain ⟨ε, hε, H⟩ := h
  refine ⟨ε / 400000000, by positivity, fun a p q hS hL w hw => ?_⟩
  obtain ⟨c, hc, t, ht, s, g, hs, hv⟩ := symmetricNopertsLieInCubes a p q hS hL
  have hd : dist (p 0) (p 1) ≤ s * 400000000 := by
    have e0 : p 0 = g (s • septopertFamilyMember t 0) := hv 0
    have e1 : p 1 = g (s • septopertFamilyMember t 1) := hv 1
    rw [e0, e1, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (dist_member hc ht.1 ht.2.1) hs.le
  let w' : Fin 7 → ℝ³ := fun i => s⁻¹ • g.symm (w i)
  have ew : ∀ i, w i = g (s • w' i) := fun i => by
    simp only [w', smul_inv_smul₀ hs.ne', AffineIsometryEquiv.apply_symm_apply]
  have h1 : ∀ i, ‖w' i - septopertFamilyMember t i‖ < ε := fun i => by
    have h2 := hw i
    rw [hv, ew, ← dist_eq_norm, g.dist_map, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs] at h2
    rw [← dist_eq_norm]
    have h3 : ε / 400000000 * dist (p 0) (p 1) ≤ s * ε :=
      (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)
    exact lt_of_mul_lt_mul_left (h2.trans_le h3) hs.le
  rcases H c hc t ht w' h1 with h2 | ⟨f, hf⟩
  · left
    have h3 := image_affine g (w := fun i => s • w' i) (by
      have := Noperts.Pipeline.isRupert_image_smul s hs.ne' _ h2
      rwa [Finset.image_image] at this)
    simpa only [← ew] using h3
  · right
    refine ⟨g.symm.trans (f.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (s • f 0))), fun π i => ?_⟩
    obtain ⟨j, hj⟩ := hf π i
    refine ⟨j, fun k => ?_⟩
    have key : ∀ i, (g.symm.trans (f.linearIsometryEquiv.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ ℝ³ (s • f 0)))) (w i) =
        s • f (w' i) := fun i => by
      have h3 := f.map_vadd 0 (w' i)
      simp only [vadd_eq_add, add_zero] at h3
      rw [ew i, h3]
      simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply, AffineIsometryEquiv.symm_apply_apply,
        LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, map_smul, smul_add]
      rw [add_comm]
    rw [key, key]
    simp only [PiLp.smul_apply, hj k]

/-- **One `ε` for all symmetric Noperts with the faces of the Septopert**, given the checked tables. -/
theorem _root_.MinimalityExtra.symmetricNopertsAreLocallyUnique_of_tables (hT : NearSept.Cube.CubeTablesValid) :
    SymmetricNopertsAreLocallyUnique :=
  symmetricNopertsAreLocallyUnique_of_family (septopertFamilyIsLocallyUnique_of_tables hT)

end NearSept.Domain
