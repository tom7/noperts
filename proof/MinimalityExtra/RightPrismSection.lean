module

public import MinimalityExtra.UprightRectangle

/-!
# Right prisms with a wide section, also without some of the corners

The section through `p`, `q` and the corners above them is a rectangle. It is wider than the prism in a direction close to `q - p`, if all other corners are strictly between `p` and `q` in the
direction of `q - p`.

- `isRupert_of_prism`: A right prism over any polygon with such a diagonal or side `pq`, with any of the other corners left out in the bottom and in the top.
- `isRupert_near_kite`: Solids near the right prism over a kite with two right angles, without a corner. The distance is explicit.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Minimality Filter

namespace MinimalityExtra.UprightRectangle

/-! ## The frame of the section -/

/-- Three orthonormal vectors, two of them in the directions of two given perpendicular vectors. -/
theorem exists_frame {d r : ℝ³} (hd : d ≠ 0) (hr : r ≠ 0) (h : ⟪d, r⟫ = 0) :
    ∃ u : OrthonormalBasis (Fin 3) ℝ ℝ³, ‖d‖ • u 0 = d ∧ ‖r‖ • u 2 = r := by
  have hd' := norm_ne_zero_iff.2 hd
  have hr' := norm_ne_zero_iff.2 hr
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := ℝ³) (ι := Fin 3) (by simp)
    (v := ![‖d‖⁻¹ • d, 0, ‖r‖⁻¹ • r]) (s := {0, 2}) (by
      rw [orthonormal_iff_ite]
      have n1 : ⟪‖d‖⁻¹ • d, ‖d‖⁻¹ • d⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd', one_pow]
      have n2 : ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • r⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr', one_pow]
      have n3 : ⟪‖d‖⁻¹ • d, ‖r‖⁻¹ • r⟫ = 0 := by rw [real_inner_smul_left, real_inner_smul_right, h]; ring
      have n4 : ⟪‖r‖⁻¹ • r, ‖d‖⁻¹ • d⟫ = 0 := by rw [real_inner_comm, n3]
      rintro ⟨i, rfl | rfl⟩ ⟨j, rfl | rfl⟩
      · simpa using n1
      · exact n3.trans (ite_eq_right fun h => by simpa using congrArg Subtype.val h).symm
      · exact n4.trans (ite_eq_right fun h => by simpa using congrArg Subtype.val h).symm
      · simpa using n2)
  refine ⟨b, ?_, ?_⟩
  · rw [hb 0 (by simp)]; exact smul_inv_smul₀ hd' d
  · rw [hb 2 (by simp)]; exact smul_inv_smul₀ hr' r

/-- A vector in the coordinates of a frame. -/
theorem expand (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (x : ℝ³) : x = ⟪u 0, x⟫ • u 0 + ⟪u 1, x⟫ • u 1 + ⟪u 2, x⟫ • u 2 := by
  conv_lhs => rw [← u.sum_repr x]
  simp [Fin.sum_univ_three, u.repr_apply_apply]

/-! ## A direction in which the section is wider than the solid -/

/-- The difference of two points is shorter than `D` in all directions close to the axis: Either this is so on the axis, or it is `D u 0` up to a multiple of `u 2`. -/
theorem eventually_shorter {D x y : ℝ} (hD : 0 < D) (h : x < D ∨ x = D ∧ y = 0) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.cos t * x + Real.sin t * y < D := by
  rcases h with h | ⟨rfl, rfl⟩
  · have hc : Continuous fun t : ℝ => Real.cos t * x + Real.sin t * y := by fun_prop
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using h)).filter_mono nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have : Real.cos t < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
    nlinarith

theorem norm_turned (u : OrthonormalBasis (Fin 3) ℝ ℝ³) (t : ℝ) : ‖Real.cos t • u 0 + Real.sin t • u 1‖ = 1 := by
  have h : ⟪Real.cos t • u 0 + Real.sin t • u 1, Real.cos t • u 0 + Real.sin t • u 1⟫ = 1 := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_u u.orthonormal]
    simp; linarith only [Real.sin_sq_add_cos_sq t]
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (Real.cos t • u 0 + Real.sin t • u 1)]

/-! ## Prisms -/

/-- **A right prism, possibly without some corners.** The bottom has the corners `B`, and the top the corners `x + r`, for `x` in `T`. -/
theorem isRupert_of_prism [DecidableEq ℝ³] {B T : Finset ℝ³} {p q r : ℝ³} (hr : r ≠ 0) (hpB : p ∈ B) (hqB : q ∈ B) (hpT : p ∈ T) (hqT : q ∈ T)
    (hperp : ∀ x ∈ B ∪ T, ⟪r, x - p⟫ = 0) (hbetween : ∀ x ∈ B ∪ T, x = p ∨ x = q ∨ 0 < ⟪x - p, q - p⟫ ∧ ⟪x - p, q - p⟫ < ‖q - p‖ ^ 2)
    (hoff : ∃ x ∈ B ∪ T, ∀ t : ℝ, x ≠ p + t • (q - p)) : IsRupert (B ∪ T.image (· + r)) := by
  obtain ⟨z, hz, hz'⟩ := hoff
  have hd : q - p ≠ 0 := by
    intro h
    rcases hbetween z hz with h1 | h1 | h1
    · exact hz' 0 (by simp [h1])
    · exact hz' 1 (by simp [h1])
    · rw [h, inner_zero_right] at h1; exact h1.1.false
  have hD : 0 < ‖q - p‖ := norm_pos_iff.2 hd
  obtain ⟨u, hu0, hu2⟩ := exists_frame hd hr (by rw [real_inner_comm]; exact hperp q (Finset.mem_union_left _ hqB))
  set D := ‖q - p‖ with hDdef
  set h := ‖r‖ with hh
  have hh0 : 0 < h := norm_pos_iff.2 hr
  have hon := u.orthonormal
  -- the coordinates of the corners
  have c2 : ∀ x ∈ B ∪ T, ⟪u 2, x - p⟫ = 0 := fun x hx => by
    have := hperp x hx
    rw [← hu2, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left hh0.ne'
  have ex : ∀ x ∈ B ∪ T, x = p + (⟪u 0, x - p⟫ • u 0 + ⟪u 1, x - p⟫ • u 1) := fun x hx => by
    have := expand u (x - p)
    rw [c2 x hx, zero_smul, add_zero] at this
    rw [← this]; abel
  have c0 : ∀ x ∈ B ∪ T, x = p ∨ x = q ∨ 0 < ⟪u 0, x - p⟫ ∧ ⟪u 0, x - p⟫ < D := fun x hx => by
    refine (hbetween x hx).imp_right (Or.imp_right fun h1 => ?_)
    rw [← hu0, real_inner_smul_right, real_inner_comm] at h1
    exact ⟨(mul_pos_iff_of_pos_left hD).1 h1.1, by nlinarith only [hD, h1.2]⟩
  have q0 : ⟪u 0, q - p⟫ = D := by rw [← hu0, real_inner_smul_right, inner_u hon]; simp
  have q1 : ⟪u 1, q - p⟫ = 0 := by rw [← hu0, real_inner_smul_right, inner_u hon]; simp
  have ur0 : ⟪u 0, r⟫ = 0 := by rw [← hu2, real_inner_smul_right, inner_u hon]; simp
  have ur1 : ⟪u 1, r⟫ = 0 := by rw [← hu2, real_inner_smul_right, inner_u hon]; simp
  have ur2 : ⟪u 2, r⟫ = h := by rw [← hu2, real_inner_smul_right, inner_u hon]; simp
  -- a direction in which the prism is narrower than the section
  have pairs : ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, ⟪u 0, x - p⟫ - ⟪u 0, y - p⟫ < D ∨
      ⟪u 0, x - p⟫ - ⟪u 0, y - p⟫ = D ∧ ⟪u 1, x - p⟫ - ⟪u 1, y - p⟫ = 0 := by
    intro x hx y hy
    rcases c0 x hx with rfl | rfl | h1 <;> rcases c0 y hy with rfl | rfl | h2 <;> try simp only [sub_self, inner_zero_right, q0, q1]
    · left; linarith
    · left; linarith
    · left; linarith
    · right; simp
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T,
      Real.cos t * (⟪u 0, x - p⟫ - ⟪u 0, y - p⟫) + Real.sin t * (⟪u 1, x - p⟫ - ⟪u 1, y - p⟫) < D := by
    rw [Finset.eventually_all]; intro x hx
    rw [Finset.eventually_all]; intro y hy
    exact eventually_shorter hD (pairs x hx y hy)
  obtain ⟨t, ht⟩ := ev.exists
  -- the points of the prism
  have pts : ∀ v ∈ B ∪ T.image (· + r), ∃ x ∈ B ∪ T, v = x ∨ v = x + r := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · exact ⟨v, Finset.mem_union_left _ hv, Or.inl rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨x, Finset.mem_union_right _ hx, Or.inr rfl⟩
  have val : ∀ v ∈ B ∪ T.image (· + r), ∃ x ∈ B ∪ T, ⟪u 0, v⟫ = ⟪u 0, x⟫ ∧ ⟪u 1, v⟫ = ⟪u 1, x⟫ := by
    intro v hv
    obtain ⟨x, hx, rfl | rfl⟩ := pts v hv
    · exact ⟨_, hx, rfl, rfl⟩
    · exact ⟨x, hx, by rw [inner_add_right, ur0, add_zero], by rw [inner_add_right, ur1, add_zero]⟩
  have hbot : ∀ {v x : ℝ³}, x ∈ B → x = v → v ∈ convexHull ℝ ((B ∪ T.image (· + r) : Finset ℝ³) : Set ℝ³) := fun hx e =>
    e ▸ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
  have htop : ∀ {v x : ℝ³}, x ∈ T → x + r = v → v ∈ convexHull ℝ ((B ∪ T.image (· + r) : Finset ℝ³) : Set ℝ³) := fun hx e =>
    e ▸ subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  have hz1 : ⟪u 1, z - p⟫ ≠ 0 := fun h0 => by
    refine hz' (⟪u 0, z - p⟫ / D) ?_
    have := ex z hz
    rw [h0, zero_smul, add_zero] at this
    rw [← hu0, smul_smul, div_mul_cancel₀ _ hD.ne']
    exact this
  have main : ∀ {x₀ x₁ y₀ y₁ : ℝ}, p + (x₁ • u 0 + y₁ • u 1) ∈ convexHull ℝ ((B ∪ T.image (· + r) : Finset ℝ³) : Set ℝ³) →
      p + (x₀ • u 0 + y₀ • u 1 + h • u 2) ∈ convexHull ℝ ((B ∪ T.image (· + r) : Finset ℝ³) : Set ℝ³) → y₀ ≠ y₁ → IsRupert (B ∪ T.image (· + r)) := by
    intro x₀ x₁ y₀ y₁ hb ht' hy
    refine isRupert_of_rectangle hon (norm_turned u t) ?_ (p := p) (D := D) (h := h) ?_ ?_ (hbot hpB rfl) (hbot hqB (by rw [hu0]; abel))
      (htop hpT (by rw [hu2])) (htop hqT (by rw [hu0, hu2]; abel)) hb ht' hy
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_u hon, inner_u hon]; simp
    · intro v hv
      obtain ⟨x, hx, rfl | rfl⟩ := pts v hv
      · rw [c2 _ hx]; exact ⟨le_rfl, hh0.le⟩
      · rw [add_sub_right_comm, inner_add_right, c2 _ hx, ur2, zero_add]; exact ⟨hh0.le, le_rfl⟩
    · intro v hv w hw
      obtain ⟨x, hx, x0, x1⟩ := val v hv
      obtain ⟨y, hy, y0, y1⟩ := val w hw
      have := ht x hx y hy
      simp only [inner_sub_right, inner_add_left, real_inner_smul_left, x0, x1, y0, y1] at this ⊢
      linarith
  rcases Finset.mem_union.1 hz with hzB | hzT
  · exact main (x₀ := 0) (y₀ := 0) (hbot hzB (ex z hz)) (htop hpT (by rw [hu2]; module)) hz1.symm
  · exact main (x₁ := 0) (y₁ := 0) (hbot hpB (by module)) (htop hzT (by rw [hu2, ← add_assoc, ← ex z hz])) hz1

/-- **A right prism over a tetragon `0`, `p`, `k`, `q`, without the corner above `k`.** -/
theorem isRupert_of_tetragon [DecidableEq ℝ³] {p k q r : ℝ³} (hr : r ≠ 0) (hrp : ⟪r, p⟫ = 0) (hrk : ⟪r, k⟫ = 0) (hrq : ⟪r, q⟫ = 0) (hli : LinearIndependent ℝ ![p, q])
    (h0 : ⟪p, q - p⟫ < 0) (h1 : 0 < ⟪q, q - p⟫) (h2 : ⟪p, q - p⟫ < ⟪k, q - p⟫) (h3 : ⟪k, q - p⟫ < ⟪q, q - p⟫) :
    IsRupert {0, p, k, q, r, p + r, q + r} := by
  have := isRupert_of_prism (B := {0, p, k, q}) (T := {0, p, q}) (p := p) (q := q) hr (by simp) (by simp) (by simp) (by simp) ?_ ?_ ⟨0, by simp, fun t ht => ?_⟩
  · convert this using 1
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, zero_add]
    clear * -; tauto
  · intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> simp [inner_sub_right, hrp, hrk, hrq]
  · have e : ‖q - p‖ ^ 2 = ⟪q, q - p⟫ - ⟪p, q - p⟫ := by rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [e, inner_sub_left]
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
    · right; right; rw [inner_zero_left]; constructor <;> linarith
    · left; rfl
    · right; right; constructor <;> linarith
    · right; left; rfl
    · right; right; rw [inner_zero_left]; constructor <;> linarith
    · left; rfl
    · right; left; rfl
  · have := LinearIndependent.pair_iff.1 hli (1 - t) t (by rw [ht]; module)
    linarith [this.1, this.2]

/-! ## Near the prism over a kite with two right angles -/

/-- The frame of the section: along the diagonal, perpendicular to it, and along the height. -/
theorem orthonormal_kite {p q r : ℝ³} {S C : ℝ} (hS : 0 < S) (hC : 0 < C) (hSC : S ^ 2 + C ^ 2 = 1) (pp : ⟪p, p⟫ = 1) (qq : ⟪q, q⟫ = 1) (hpq : ⟪p, q⟫ = 2 * C ^ 2 - 1) (hr : r ≠ 0)
    (hrp : ⟪r, p⟫ = 0) (hrq : ⟪r, q⟫ = 0) : Orthonormal ℝ ![(2 * S)⁻¹ • (q - p), -(2 * C)⁻¹ • (p + q), ‖r‖⁻¹ • r] := by
  have qp : ⟪q, p⟫ = 2 * C ^ 2 - 1 := by rw [real_inner_comm, hpq]
  have pr : ⟪p, r⟫ = 0 := by rw [real_inner_comm, hrp]
  have qr : ⟪q, r⟫ = 0 := by rw [real_inner_comm, hrq]
  have hr' : ‖r‖ ≠ 0 := norm_ne_zero_iff.2 hr
  have k00 : ⟪(2 * S)⁻¹ • (q - p), (2 * S)⁻¹ • (q - p)⟫ = 1 := by
    have : ⟪q - p, q - p⟫ = 4 * S ^ 2 := by simp only [inner_sub_left, inner_sub_right, pp, qq, hpq, qp]; linarith
    rw [real_inner_smul_left, real_inner_smul_right, this]; field_simp; norm_num
  have k11 : ⟪-(2 * C)⁻¹ • (p + q), -(2 * C)⁻¹ • (p + q)⟫ = 1 := by
    have : ⟪p + q, p + q⟫ = 4 * C ^ 2 := by simp only [inner_add_left, inner_add_right, pp, qq, hpq, qp]; ring
    rw [real_inner_smul_left, real_inner_smul_right, this]; field_simp; norm_num
  have k22 : ⟪‖r‖⁻¹ • r, ‖r‖⁻¹ • r⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have k01 : ⟪(2 * S)⁻¹ • (q - p), -(2 * C)⁻¹ • (p + q)⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_add_right, pp, qq, hpq, qp]; ring
  have k02 : ⟪(2 * S)⁻¹ • (q - p), ‖r‖⁻¹ • r⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, pr, qr]; ring
  have k12 : ⟪-(2 * C)⁻¹ • (p + q), ‖r‖⁻¹ • r⟫ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, pr, qr]; ring
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact k00
  · exact k01
  · exact k02
  · exact (real_inner_comm _ _).trans k01
  · exact k11
  · exact k12
  · exact (real_inner_comm _ _).trans k02
  · exact (real_inner_comm _ _).trans k12
  · exact k22

/-- A direction in which a kite is narrower than its diagonal `pq`, which has the length `2 S`. It is perpendicular to one of the longer sides. -/
theorem kite_width {p q r : ℝ³} {S C : ℝ} (hS : 0 < S) (hC : 0 < C) (hSC : S ^ 2 + C ^ 2 = 1) (pp : ⟪p, p⟫ = 1) (qq : ⟪q, q⟫ = 1) (hpq : ⟪p, q⟫ = 2 * C ^ 2 - 1)
    (hrp : ⟪r, p⟫ = 0) (hrq : ⟪r, q⟫ = 0) : ∃ (n : ℝ³) (c : ℝ), ‖n‖ = 1 ∧ ⟪n, r⟫ = 0 ∧
      ∀ x ∈ ({0, p, (2 * C ^ 2)⁻¹ • (p + q), q} : Set ℝ³), c ≤ ⟪n, x⟫ ∧ ⟪n, x⟫ ≤ c + 2 * S * max S C := by
  have qp : ⟪q, p⟫ = 2 * C ^ 2 - 1 := by rw [real_inner_comm, hpq]
  have pr : ⟪p, r⟫ = 0 := by rw [real_inner_comm, hrp]
  have qr : ⟪q, r⟫ = 0 := by rw [real_inner_comm, hrq]
  have hS2 : S ^ 2 = 1 - C ^ 2 := by linarith
  have norm_one : ∀ {n : ℝ³}, ⟪n, n⟫ = 1 → ‖n‖ = 1 := fun h => by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hSC0 : 0 < S * C := mul_pos hS hC
  rcases le_total S C with hle | hle
  · -- the view along `p`
    have hsq := pow_le_pow_left₀ hS.le hle 2
    set m := (2 * S * C)⁻¹ • (q - (2 * C ^ 2 - 1) • p) with hm
    have vp : ⟪m, p⟫ = 0 := by
      simp only [hm, real_inner_smul_left, inner_sub_left, pp, qp]; ring
    have vq : ⟪m, q⟫ = 2 * S * C := by
      have : ⟪q - (2 * C ^ 2 - 1) • p, q⟫ = (2 * S * C) * (2 * S * C) := by
        simp only [real_inner_smul_left, inner_sub_left, qq, hpq]; linear_combination (-4 * C ^ 2) * hS2
      rw [hm, real_inner_smul_left, this, inv_mul_cancel_left₀ (by positivity)]
    have vm : ⟪m, m⟫ = 1 := by
      conv_lhs => rw [hm]
      rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_comm, vq, real_inner_comm, vp, mul_zero, sub_zero, inv_mul_cancel₀ (by positivity)]
    have vk : ⟪m, (2 * C ^ 2)⁻¹ • (p + q)⟫ = S / C := by
      rw [real_inner_smul_right, inner_add_right, vp, vq]; field_simp; ring
    have hk2 : S / C ≤ 2 * S * C := by
      rw [div_le_iff₀ hC, show 2 * S * C * C = S * (2 * C ^ 2) by ring]
      exact le_mul_of_one_le_right hS.le (by linarith)
    have hpos' : 0 < S / C := div_pos hS hC
    refine ⟨m, 0, norm_one vm, by simp only [hm, real_inner_smul_left, inner_sub_left, pr, qr]; ring, ?_⟩
    rw [max_eq_right hle]
    rintro x (rfl | rfl | rfl | rfl)
    · rw [inner_zero_right]; constructor <;> linarith
    · rw [vp]; constructor <;> linarith
    · rw [vk]; constructor <;> linarith
    · rw [vq]; constructor <;> linarith
  · -- the view along the side opposite `0p`
    have hsq := pow_le_pow_left₀ hC.le hle 2
    have hC2 := sq_nonneg C
    have vk : ⟪p, (2 * C ^ 2)⁻¹ • (p + q)⟫ = 1 := by
      rw [real_inner_smul_right, inner_add_right, pp, hpq, show 1 + (2 * C ^ 2 - 1) = 2 * C ^ 2 by ring, inv_mul_cancel₀ (by positivity)]
    refine ⟨p, 2 * C ^ 2 - 1, norm_one pp, pr, ?_⟩
    rw [show 2 * S * max S C = 2 - 2 * C ^ 2 by rw [max_eq_left hle]; linear_combination 2 * hS2]
    rintro x (rfl | rfl | rfl | rfl)
    · rw [inner_zero_right]; constructor <;> linarith
    · rw [pp]; constructor <;> linarith
    · rw [vk]; constructor <;> linarith
    · rw [hpq]; constructor <;> linarith

/-- **Near a right prism over a kite.** -/
theorem isRupert_near_kite [DecidableEq ℝ³] {p q r : ℝ³} {f b ρ : ℝ} {W : Finset ℝ³} (hf0 : 0 < f) (hf1 : f < Real.pi / 2) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpq : ⟪p, q⟫ = Real.cos (2 * f)) (hr : r ≠ 0) (hrp : ⟪r, p⟫ = 0) (hrq : ⟪r, q⟫ = 0) (hb : 0 ≤ b)
    (hρ : 2 * ρ * (2 * √(1 + b ^ 2) + b / (Real.sin f * Real.cos f)) < (1 - max (Real.sin f) (Real.cos f)) * (b / Real.cos f) - (√(1 + b ^ 2) - 1) * ‖r‖)
    (hVW : ∀ x ∈ ({0, p, (1 + Real.cos (2 * f))⁻¹ • (p + q), q, r, p + r, q + r} : Finset ℝ³), ∃ y ∈ W, dist y x ≤ ρ)
    (hWV : ∀ y ∈ W, ∃ x ∈ ({0, p, (1 + Real.cos (2 * f))⁻¹ • (p + q), q, r, p + r, q + r} : Finset ℝ³), dist y x ≤ ρ) : IsRupert W := by
  have hS : 0 < Real.sin f := Real.sin_pos_of_pos_of_lt_pi hf0 (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos f := Real.cos_pos_of_mem_Ioo ⟨by linarith, hf1⟩
  have hSC := Real.sin_sq_add_cos_sq f
  rw [Real.cos_two_mul] at hpq hVW hWV
  set S := Real.sin f
  set C := Real.cos f
  have hk : (1 + (2 * C ^ 2 - 1))⁻¹ = (2 * C ^ 2)⁻¹ := by congr 1; ring
  rw [hk] at hVW hWV
  have pp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have qq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hh0 : 0 < ‖r‖ := norm_pos_iff.2 hr
  have rr : ⟪r, r⟫ = ‖r‖ ^ 2 := real_inner_self_eq_norm_sq r
  have hu := orthonormal_kite hS hC hSC pp qq hpq hr hrp hrq
  obtain ⟨n, c, hn, hnr, hc⟩ := kite_width hS hC hSC pp qq hpq hrp hrq
  set h := ‖r‖
  set k := (2 * C ^ 2)⁻¹ • (p + q) with hkdef
  set V : Finset ℝ³ := {0, p, k, q, r, p + r, q + r} with hV
  set u : Fin 3 → ℝ³ := ![(2 * S)⁻¹ • (q - p), -(2 * C)⁻¹ • (p + q), h⁻¹ • r] with hudef
  have e0 : (2 * S) • u 0 = q - p := smul_inv_smul₀ (by positivity) _
  have e1 : p + q = -(2 * C) • u 1 := by
    change _ = -(2 * C) • (-(2 * C)⁻¹ • (p + q))
    rw [smul_smul, neg_mul_neg, mul_inv_cancel₀ (by positivity), one_smul]
  have e2 : h • u 2 = r := smul_inv_smul₀ hh0.ne' _
  have mem : ∀ {x v : ℝ³}, x ∈ V → x = v → v ∈ convexHull ℝ (V : Set ℝ³) := fun hx e => e ▸ subset_convexHull ℝ _ hx
  have ur : ∀ x : ℝ³, ⟪u 2, x⟫ = h⁻¹ * ⟪r, x⟫ := fun x => real_inner_smul_left _ _ _
  -- the corners in the coordinates of the frame
  have p0 : (0 : ℝ³) = p + (S • u 0 + C • u 1) := by
    have : (2 : ℝ) • (p + (S • u 0 + C • u 1)) = 0 := by
      rw [show (2 : ℝ) • (p + (S • u 0 + C • u 1)) = (2 : ℝ) • p + (2 * S) • u 0 - (-(2 * C) • u 1) by module, e0, ← e1]; module
    exact ((smul_eq_zero.1 this).resolve_left two_ne_zero).symm
  have pk : k = p + (S • u 0 + (C - 1 / C) • u 1) := by
    have : k = -(1 / C) • u 1 := by rw [hkdef, e1, smul_smul]; congr 1; field_simp
    rw [show p + (S • u 0 + (C - 1 / C) • u 1) = p + (S • u 0 + C • u 1) + -(1 / C) • u 1 by module, ← p0, zero_add, this]
  -- all seven corners at once
  have all : ∀ (P : ℝ³ → Prop), P 0 → P p → P k → P q → P r → P (p + r) → P (q + r) → ∀ x ∈ V, P x := by
    intro P h1 h2 h3 h4 h5 h6 h7 x hx
    simp only [hV, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have c1 := hc 0 (by simp); have c2 := hc p (by simp); have c3 := hc k (by simp); have c4 := hc q (by simp)
  have hc' : ∀ x ∈ V, c ≤ ⟪n, x⟫ ∧ ⟪n, x⟫ ≤ c + 2 * S * max S C :=
    all _ c1 c2 c3 c4 (by rw [inner_zero_right] at c1; rwa [hnr]) (by rwa [inner_add_right, hnr, add_zero]) (by rwa [inner_add_right, hnr, add_zero])
  refine isRupert_of_near (V := V) hu hn (by change ⟪n, h⁻¹ • r⟫ = 0; rw [real_inner_smul_right, hnr, mul_zero]) (p := p) (D := 2 * S) (h := h) (w := 2 * S * max S C) (L := S)
    (x₀ := S) (x₁ := S) (y₀ := C) (y₁ := C - 1 / C) (b := b) (r := ρ) ?_ ?_ (mem (x := p) (by simp [hV]) rfl) (mem (x := q) (by simp [hV]) (by rw [e0]; abel))
    (mem (x := p + r) (by simp [hV]) (by rw [e2])) (mem (x := q + r) (by simp [hV]) (by rw [e0, e2]; abel)) (mem (x := k) (by simp [hV]) pk)
    (mem (x := r) (by simp [hV]) (by rw [e2, ← add_assoc, ← p0, zero_add])) le_rfl (by linarith only []) le_rfl (by linarith)
      (by positivity) hb
    (by have : 0 < 1 / C := by positivity
        linarith only [this]) ?_ hVW hWV
  · have kr : ⟪r, k⟫ = 0 := by rw [hkdef, real_inner_smul_right, inner_add_right, hrp, hrq]; ring
    have hrh : h⁻¹ * h ^ 2 = h := by field_simp
    refine all _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [ur, inner_sub_right, inner_add_right, inner_zero_right, hrp, hrq, kr, rr, sub_zero, zero_add, mul_zero, hrh, le_refl, and_true, hh0.le]
  · intro x hx y hy
    have h1 := hc' x hx
    have h2 := hc' y hy
    rw [inner_sub_right]; linarith only [h1, h2]
  · have k1 : b * (C - (C - 1 / C)) / S = b / (S * C) := by field_simp; ring
    have k2 : (2 * S - 2 * S * max S C) / 2 * (b / (S * C)) = (1 - max S C) * (b / C) := by field_simp
    rw [k1, k2]; exact hρ

end MinimalityExtra.UprightRectangle
