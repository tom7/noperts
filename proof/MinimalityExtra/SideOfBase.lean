module

public import MinimalityExtra.LongSide
public import MinimalityExtra.SimpleShapeConditions
public import MinimalityExtra.SideOfBaseNumbers
public import MinimalityExtra.TriangleHoldsShadow

/-!
# A base with a side of six heights

The solid has the type of an octahedron with one capped face: a tip `x 6`, a base `x 0`, `x 1`, `x 2`, and three other vertices. When a side of the base is at
least six times as long as the height of the tip, the solid goes through its own base triangle.

- `core`, `cappedOctahedronGoesThroughItsBaseUpsideDown`: the passage for one side of the base. It needs no faces.
- `cappedOctahedronWithASideOfSixHeights`: the theorem. The inequalities between numbers are in `SideOfBaseNumbers`.
- `footCoordinateBoundForEdgesNotAcute`, `piercingNumberBoundForPiercingSumOne`: a lower bound for the piercing numbers.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace SideOfBase

/-! ## The passage -/

/-- The products of the seven points with the normal `n` of the plane `T B j B k` and with the altitude `g` from `T` in this plane, and the coordinates `m 0`,
`m 1` in the triangle. Here `H`, `s` are the altitude and the side, `l` is the distance of `f` from `B j`, and the two functions are positive multiples of
`⟪m k, v⟫` plus a number. -/
theorem core {T : ℝ³} {B A : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {d : Fin 3 → ℝ} {u : ℝ³} (hA : ∀ l, A l - T = ∑ m, q l m • (B m - T))
    (hd : ∑ l, d l = 1) (hu : u = ∑ l, d l • (B l - T)) (u0 : u ≠ 0) (hh : ∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) {f : ℝ³} (hf : f ∈ segment ℝ (B j) (B k)) (hp : ⟪B i - f, B k - B j⟫ = 0)
    (di : 0 ≤ d i * ‖B i - f‖ ^ 2 + ‖u‖ * ‖f - B j‖) {τ : ℝ} (τ0 : 0 ≤ τ) (hτ : τ ^ 2 = ‖u‖ ^ 2 + d i ^ 2 * ‖B i - f‖ ^ 2)
    (hq : ∀ l, 0 ≤ ∑ m, q l m - 1 ∧ 0 ≤ q l i ∧ q l i ≤ 1)
    (h1 : ∀ l, τ ^ 2 * (∑ m, q l m - 1) ≤ q l i * (d i * ‖B i - f‖ ^ 2 + ‖u‖ * ‖f - B j‖))
    (h2 : τ ^ 2 < ‖B k - B j‖ * (τ - ‖u‖)) (h3 : d i * ‖B i - f‖ ^ 2 - ‖u‖ * ‖f - B k‖ < ‖B k - B j‖ * (τ - ‖u‖)) :
    IsRupert (insert T (univ.image B ∪ univ.image A)) := by
  have hBV : ∀ l, B l ∈ convexHull ℝ ((insert T (univ.image B ∪ univ.image A) : Finset ℝ³) : Set ℝ³) := fun l =>
    subset_convexHull ℝ _ (mem_coe.2 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem B (mem_univ l)))))
  obtain ⟨θ, ⟨θ0, θ1⟩, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, B j + θ • (B k - B j) = f := by
    rw [segment_eq_image'] at hf
    exact hf
  have fj : ‖f - B j‖ = θ * ‖B k - B j‖ := by
    rw [show f - B j = θ • (B k - B j) by rw [← hθ]; module, norm_smul, Real.norm_of_nonneg θ0]
  have fk : ‖f - B k‖ = (1 - θ) * ‖B k - B j‖ := by
    rw [show f - B k = (-(1 - θ)) • (B k - B j) by rw [← hθ]; module, norm_smul, norm_neg, Real.norm_of_nonneg (sub_nonneg.2 θ1)]
  rw [fj] at di h1
  rw [fk] at h3
  obtain ⟨W, hW⟩ : ∃ W, W = ‖u‖ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ‖B i - f‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B k - B j := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖b‖ := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = d i := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; exact norm_pos_iff.2 u0
  have H0' : 0 ≤ H := by rw [hH]; exact norm_nonneg _
  have s0' : 0 ≤ s := by rw [hs]; exact norm_nonneg _
  simp only [← hW, ← hH, ← ep, ← hb, ← hs] at hτ di h1 h2 h3 hh
  have W2 : 0 < W ^ 2 := by positivity
  have τ1 : 0 < τ := by
    refine τ0.lt_of_ne fun h0 => ?_
    rw [← h0] at hτ
    linarith [show 0 ≤ p ^ 2 * H ^ 2 by positivity]
  have sτ : 0 < s * (τ - W) := (by positivity : 0 < τ ^ 2).trans h2
  have s0 : 0 < s := s0'.lt_of_ne fun h0 => by rw [← h0, zero_mul] at sτ; exact lt_irrefl _ sτ
  have H0 : 0 < H := by
    refine H0'.lt_of_ne fun h0 => ?_
    rw [← h0] at hτ
    have : τ = W := (pow_left_inj₀ τ0 W0.le two_ne_zero).1 (by linarith)
    rw [this, sub_self, mul_zero] at sτ
    exact lt_irrefl _ sτ
  obtain ⟨a, ha⟩ : ∃ a, a = B i - f := ⟨_, rfl⟩
  have aa : ⟪a, a⟫ = H ^ 2 := by rw [real_inner_self_eq_norm_sq, ha, hH]
  have bb : ⟪b, b⟫ = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hs]
  have ab : ⟪a, b⟫ = 0 := by rw [ha, hb]; exact hp
  have ba : ⟪b, a⟫ = 0 := by rw [real_inner_comm]; exact ab
  have uu : ⟪u, u⟫ = W ^ 2 := by rw [real_inner_self_eq_norm_sq, hW]
  have eY : B i - B j = a + θ • b := by rw [ha, hb, ← hθ]; module
  have ea : a = (B i - T) - (B j - T) - θ • ((B k - T) - (B j - T)) := by rw [ha, ← hθ]; module
  have ua : ⟪u, a⟫ = 0 := by
    rw [ea]; simp only [inner_sub_right, real_inner_smul_right, hh]; ring
  have au : ⟪a, u⟫ = 0 := by rw [real_inner_comm]; exact ua
  have ajk : ⟪a, B k - T⟫ = ⟪a, B j - T⟫ := by
    have : ⟪a, (B k - T) - (B j - T)⟫ = 0 := by rw [sub_sub_sub_cancel_right, ← hb]; exact ab
    rw [inner_sub_right] at this
    linarith
  have ai : ⟪a, B i - T⟫ = ⟪a, B j - T⟫ + H ^ 2 := by
    nth_rewrite 2 [ea] at aa
    simp only [inner_sub_right, real_inner_smul_right, ajk] at aa
    simp only [inner_sub_right]
    linarith
  have sum3 := RightAngledTipBounds.sum_three d hij hjk hik
  have aj : ⟪a, B j - T⟫ = -(p * H ^ 2) := by
    have h1 := au
    rw [hu, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik] at h1
    simp only [real_inner_smul_right, ajk, ai] at h1
    rw [hd] at sum3
    rw [ep]
    linear_combination h1 + ⟪a, B j - T⟫ * sum3
  rw [aj] at ai ajk
  -- the normal of the plane `T B j B k` and the altitude in this plane
  obtain ⟨g, hg⟩ : ∃ g, g = u - p • a := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = W ^ 2 • a + (p * H ^ 2) • u := ⟨_, rfl⟩
  have gg : ⟪g, g⟫ = τ ^ 2 := by
    rw [hτ, hg]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have nn : ⟪n, n⟫ = W ^ 2 * H ^ 2 * τ ^ 2 := by
    rw [hτ, hn]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have ng : ⟪n, g⟫ = 0 := by
    rw [hg, hn]; simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have gn : ⟪g, n⟫ = 0 := by rw [real_inner_comm]; exact ng
  have gi : ⟪g, B i - T⟫ = τ ^ 2 - p * H ^ 2 := by
    rw [hτ, hg]; simp only [inner_sub_left _ _ (B i - T), real_inner_smul_left, hh, ai]; ring
  have gj : ⟪g, B j - T⟫ = τ ^ 2 := by
    rw [hτ, hg]; simp only [inner_sub_left _ _ (B j - T), real_inner_smul_left, hh, aj]; ring
  have gk : ⟪g, B k - T⟫ = τ ^ 2 := by
    rw [hτ, hg]; simp only [inner_sub_left _ _ (B k - T), real_inner_smul_left, hh, ajk]; ring
  have ni : ⟪n, B i - T⟫ = W ^ 2 * H ^ 2 := by
    rw [hn]; simp only [inner_add_left _ _ (B i - T), real_inner_smul_left, hh, ai]; ring
  have nj : ⟪n, B j - T⟫ = 0 := by
    rw [hn]; simp only [inner_add_left _ _ (B j - T), real_inner_smul_left, hh, aj]; ring
  have nk : ⟪n, B k - T⟫ = 0 := by
    rw [hn]; simp only [inner_add_left _ _ (B k - T), real_inner_smul_left, hh, ajk]; ring
  have cover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    have : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → a ≠ c → l = a ∨ l = b ∨ l = c := by decide
    exact fun l => this i j k l hij hjk hik
  have W1 : 0 ≤ W * (θ * s) := by positivity
  have W1' : 0 ≤ W * ((1 - θ) * s) := mul_nonneg W0.le (mul_nonneg (sub_nonneg.2 θ1) s0')
  -- all points, by the value `U` of the normal and the depth `F`
  have table : ∀ v ∈ (insert T (univ.image B ∪ univ.image A) : Finset ℝ³), ∃ U F : ℝ, ⟪n, v - T⟫ = W ^ 2 * H ^ 2 * U ∧ ⟪g, v - T⟫ = τ ^ 2 - F ∧
      U ≤ 1 ∧ 0 ≤ F + W * (θ * s) * U ∧ F - W * ((1 - θ) * s) * U < s * (τ - W) := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · exact ⟨0, τ ^ 2, by simp, by simp, zero_le_one, by rw [mul_zero, add_zero]; positivity, by rw [mul_zero, sub_zero]; exact h2⟩
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    · rcases cover l with rfl | rfl | rfl
      · exact ⟨1, p * H ^ 2, by rw [ni, mul_one], gi, le_rfl, by rw [mul_one]; exact di, by rw [mul_one]; exact h3⟩
      · exact ⟨0, 0, by rw [nj, mul_zero], by rw [gj, sub_zero], zero_le_one, by simp, by simpa using sτ⟩
      · exact ⟨0, 0, by rw [nk, mul_zero], by rw [gk, sub_zero], zero_le_one, by simp, by simpa using sτ⟩
    · obtain ⟨R0, q0, q1⟩ := hq l
      refine ⟨q l i, p * H ^ 2 * q l i - τ ^ 2 * (∑ m, q l m - 1), ?_, ?_, q1, by linarith [h1 l], ?_⟩
      · rw [hA, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik]
        simp only [real_inner_smul_right, ni, nj, nk]; ring
      · rw [hA, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik, RightAngledTipBounds.sum_three _ hij hjk hik]
        simp only [real_inner_smul_right, gi, gj, gk]; ring
      · have a1 : 0 ≤ τ ^ 2 * (∑ m, q l m - 1) := by positivity
        have a2 : (p * H ^ 2 - W * ((1 - θ) * s)) * q l i < s * (τ - W) := by
          rcases le_total (p * H ^ 2 - W * ((1 - θ) * s)) 0 with c | c
          · exact (mul_nonpos_of_nonpos_of_nonneg c q0).trans_lt sτ
          · exact (mul_le_of_le_one_right c q1).trans_lt h3
        linarith
  -- the coordinates in the two triangles
  refine isRupert_of_weights (P := B j) (Q := B k) (Y := B i) (hBV j) (hBV k) (hBV i)
    (m := ![(s * τ)⁻¹ • ((θ * s / (W * H ^ 2)) • n - g), (-(τ * W * H ^ 2)⁻¹) • n]) (m' := ![(s ^ 2)⁻¹ • b - (θ / H ^ 2) • a, (H ^ 2)⁻¹ • a]) ?_ ?_ ?_ ?_ ?_
    ![τ / s - ⟪(s * τ)⁻¹ • ((θ * s / (W * H ^ 2)) • n - g), T⟫, W / τ - ⟪(-(τ * W * H ^ 2)⁻¹) • n, T⟫] fun v hv => ?_
  · intro i' j'
    fin_cases i' <;> fin_cases j' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        aa, bb, ab, ba, gg, nn, ng, gn] <;> field_simp <;> ring
  · rw [← hb]
    simp only [Matrix.cons_val_zero, inner_sub_left, real_inner_smul_left, bb, ab]; field_simp; ring
  · rw [← hb]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, ab, mul_zero]
  · rw [eY]
    simp only [Matrix.cons_val_zero, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ab, ba]; field_simp; ring
  · rw [eY]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right, real_inner_smul_left, real_inner_smul_right, aa, ab]; field_simp; ring
  · obtain ⟨U, F, hU, hF, t1, t2, t3⟩ := table v hv
    have e0 : ⟪(s * τ)⁻¹ • ((θ * s / (W * H ^ 2)) • n - g), v⟫ + (τ / s - ⟪(s * τ)⁻¹ • ((θ * s / (W * H ^ 2)) • n - g), T⟫) = (F + W * (θ * s) * U) / (s * τ) := by
      have : ⟪(s * τ)⁻¹ • ((θ * s / (W * H ^ 2)) • n - g), v - T⟫ = (s * τ)⁻¹ * (θ * s / (W * H ^ 2) * (W ^ 2 * H ^ 2 * U) - (τ ^ 2 - F)) := by
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hU, hF]
      rw [inner_sub_right] at this
      rw [add_sub_left_comm, this]
      field_simp; ring
    have e1 : ⟪(-(τ * W * H ^ 2)⁻¹) • n, v⟫ + (W / τ - ⟪(-(τ * W * H ^ 2)⁻¹) • n, T⟫) = W * (1 - U) / τ := by
      have : ⟪(-(τ * W * H ^ 2)⁻¹) • n, v - T⟫ = -(τ * W * H ^ 2)⁻¹ * (W ^ 2 * H ^ 2 * U) := by rw [real_inner_smul_left, hU]
      rw [inner_sub_right] at this
      rw [add_sub_left_comm, this]
      field_simp; ring
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [e0, e1]
    refine ⟨div_nonneg t2 (by positivity), div_nonneg (mul_nonneg W0.le (sub_nonneg.2 t1)) τ0, ?_⟩
    have e : (F + W * (θ * s) * U) / (s * τ) + W * (1 - U) / τ = (F + W * (θ * s) * U + s * (W * (1 - U))) / (s * τ) := by field_simp
    rw [e, div_lt_one (by positivity)]
    linarith

theorem _root_.MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDown : CappedOctahedronGoesThroughItsBaseUpsideDown := by
  intro T B A q d u hA hd hu u0 hh i j k hij hjk hik di f hf hp τ τ0 hτ hq h1 h2 h3
  exact core hA hd hu u0 hh hij hjk hik hf hp (by positivity) τ0 hτ hq h1 h2 h3

theorem _root_.MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot : CappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot := by
  intro T B A q c u hA hc hu u0 hh i j k hij hjk hik ci hq f hf hp τ τ0 hτ h1 h2 h3
  refine cappedOctahedronGoesThroughItsBaseUpsideDown T B A q c u hA hc hu u0 hh i j k hij hjk hik ci f hf hp τ τ0 hτ
    (fun l => ⟨(hq l).1, (mul_nonneg ci (hq l).1).trans (hq l).2.1, (hq l).2.2⟩) (fun l => ?_) h2 h3
  obtain ⟨R0, q1, -⟩ := hq l
  have a := mul_le_mul_of_nonneg_left h1 (norm_nonneg u)
  have e : τ ^ 2 ≤ c i * (c i * ‖B i - f‖ ^ 2 + ‖u‖ * ‖f - B j‖) := by rw [hτ]; linarith
  have b := mul_le_mul_of_nonneg_right e R0
  have g := mul_le_mul_of_nonneg_right q1 (show 0 ≤ c i * ‖B i - f‖ ^ 2 + ‖u‖ * ‖f - B j‖ by positivity)
  linarith

/-! ## The solid -/

open Below TipPiercing LongSide

/-- The distance of the foot of an altitude from an end of the side. -/
theorem foot_dist {P Q S f : ℝ³} (hf : f ∈ segment ℝ Q S) (h : ⟪P - f, S - Q⟫ = 0) : ‖f - Q‖ * ‖S - Q‖ = ⟪P - Q, S - Q⟫ := by
  rw [segment_eq_image'] at hf
  obtain ⟨θ, ⟨θ0, -⟩, rfl⟩ := hf
  rw [show P - (Q + θ • (S - Q)) = (P - Q) - θ • (S - Q) by module, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg θ0]
  linarith

/-- The theorem, for an order of the base such that the first piercing number is the largest one, and the angle at the second corner has the larger product. -/
theorem rupert_of_largest {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³} (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h)
    (hN : ¬ IsLocallyRupert (univ.image x))
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (B : ∀ i l, i ≠ l → q i l < 1) {c : Fin 3 → ℝ} (c0 : ∀ i, 0 < c i) (cR : ∀ i, c i * (∑ l, q i l - 1) = q i i) (sum : ∑ i, c i = 1)
    {u : ℝ³} (hu : u = ∑ l, c l • (![x 0, x 1, x 2] l - x 6)) (u0 : u ≠ 0) (hu' : ∀ l, ⟪u, ![x 0, x 1, x 2] l - x 6⟫ = ‖u‖ ^ 2)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (big : ∀ l, c l ≤ c i)
    (order : ⟪![x 0, x 1, x 2] i - ![x 0, x 1, x 2] k, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫ ≤ ⟪![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫)
    {a b : Fin 3} (long : 6 * ‖u‖ ≤ ‖![x 0, x 1, x 2] a - ![x 0, x 1, x 2] b‖) : IsRupert (univ.image x) := by
  have N := H.nums
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have W0 : 0 < ‖u‖ := norm_pos_iff.2 u0
  have sum' : c i + c j + c k = 1 := by rw [← RightAngledTipBounds.sum_three c hij hjk hik]; exact sum
  obtain ⟨Di, hi⟩ : ∃ D, D = ⟪p j - p i, p k - p i⟫ := ⟨_, rfl⟩
  obtain ⟨Dj, hj⟩ : ∃ D, D = ⟪p i - p j, p k - p j⟫ := ⟨_, rfl⟩
  obtain ⟨Dk, hk⟩ : ∃ D, D = ⟪p i - p k, p j - p k⟫ := ⟨_, rfl⟩
  rw [e2, e2, e2, e2, ← hk, ← hj] at order
  obtain ⟨⟨Di0, Dj0, Dk0⟩, Rj, Rk, Ni, Nj, -⟩ := metric_rows (u := u) (K := ‖u‖ ^ 2) H hh hN ten hq B c0 cR sum hp (by rw [hu, hp]) (fun l => by rw [← e', hu'])
    hij hjk hik big hi hj hk
  obtain ⟨diag, -⟩ := heights_of_cap N B c0 cR sum hij hjk hik big
  -- the long side
  have side : ∀ i j k : Fin 3, ⟪p j - p i, p k - p i⟫ + ⟪p i - p j, p k - p j⟫ = ‖p i - p j‖ ^ 2 := fun i j k => by
    rw [corner, corner, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (p i) (p j)]; ring
  have side_ij : ‖p i - p j‖ ^ 2 = Di + Dj := by rw [hi, hj]; exact (side i j k).symm
  have side_jk : ‖p k - p j‖ ^ 2 = Dj + Dk := by
    have := side j k i
    rw [norm_sub_rev, ← this, hj, hk, real_inner_comm (p i - p j), real_inner_comm (p i - p k)]
  have side_ik : ‖p i - p k‖ ^ 2 = Di + Dk := by
    have := side i k j
    rw [← this, hi, hk, real_inner_comm (p j - p i)]
  have long' : 36 * ‖u‖ ^ 2 ≤ Dk + Dj ∨ 36 * ‖u‖ ^ 2 ≤ Di + Dj ∨ 36 * ‖u‖ ^ 2 ≤ Di + Dk := by
    have h1 : 36 * ‖u‖ ^ 2 ≤ ‖p a - p b‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) long 2
      rw [e2] at this
      linarith
    have cases : ∀ i j k a b : Fin 3, i ≠ j → j ≠ k → i ≠ k → a = b ∨ (a = k ∧ b = j ∨ a = j ∧ b = k) ∨ (a = i ∧ b = k ∨ a = k ∧ b = i) ∨ (a = i ∧ b = j ∨ a = j ∧ b = i) := by decide
    rcases cases i j k a b hij hjk hik with rfl | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [sub_self, norm_zero] at h1
      have := pow_pos W0 2
      linarith
    · left; rw [side_jk] at h1; linarith
    · left; rw [norm_sub_rev, side_jk] at h1; linarith
    · right; right; rwa [side_ik] at h1
    · right; right; rwa [norm_sub_rev, side_ik] at h1
    · right; left; rwa [side_ij] at h1
    · right; left; rwa [norm_sub_rev, side_ij] at h1
  obtain ⟨z, hz, hz0, hz1⟩ := foot (P := ![x 0, x 1, x 2] i) (Q := ![x 0, x 1, x 2] j) (S := ![x 0, x 1, x 2] k) (u := Di) (v := Dj) (w := Dk)
    (by rw [e2, e2]; exact hi) (by rw [e2, e2]; exact hj) (by rw [e2, e2]; exact hk) Dj0 Dk0
  have hz2 := foot_dist hz hz0
  rw [e2 i j, e2 k j, ← hj] at hz2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(‖u‖ ^ 2 + c i ^ 2 * ‖![x 0, x 1, x 2] i - z‖ ^ 2) := ⟨_, rfl⟩
  have τ0 : 0 ≤ τ := by rw [hτ]; exact Real.sqrt_nonneg _
  have τ2 : τ ^ 2 = ‖u‖ ^ 2 + c i ^ 2 * ‖![x 0, x 1, x 2] i - z‖ ^ 2 := by rw [hτ]; exact Real.sq_sqrt (by positivity)
  have s0 : 0 < ‖p k - p j‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at side_jk
    linarith
  obtain ⟨s1, s2, s3⟩ := numbers_scaled W0 (c0 k) (c0 j) (big k) (big j) (by linarith) Di0 Dk0 Dj0 order (by linarith) (by linarith) (by linarith) Nj long'
    (by linarith) s0 (by linarith) τ0 τ2
  rw [vertices x]
  refine cappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot (x 6) ![x 0, x 1, x 2] ![x 3, x 4, x 5] q c u hq sum hu u0 hu'
    i j k hij hjk hik (c0 i).le (fun l => ⟨(N.height l).le, ?_⟩) z hz hz0 τ τ0 τ2 ?_ (by rw [e2]; exact s2) (by rw [e2 k j]; exact (sub_le_self _ (by positivity)).trans_lt s3)
  · rcases eq_or_ne l i with rfl | n
    · exact ⟨(cR l).le, (diag l).le⟩
    · refine ⟨?_, (B l i n).le⟩
      have h1 := N.pierce i l n.symm
      rw [← cR i] at h1
      have h2 := N.height i
      exact (lt_of_mul_lt_mul_right (by linarith) h2.le).le
  · refine le_of_mul_le_mul_right ?_ s0
    rw [mul_assoc, hz2]
    exact s1

theorem _root_.MinimalityExtra.cappedOctahedronWithASideOfSixHeights : CappedOctahedronWithASideOfSixHeights := by
  intro x q ten hq B sum f hf a b long
  by_contra hR
  have hN : ¬ IsLocallyRupert (univ.image x) := fun h => hR h.isRupert
  obtain ⟨n, hn⟩ := ten {3, 4, 5} (by decide)
  obtain ⟨t, f', g, H⟩ := exists_solid (AcuteBase.nine_of_ten ten) hq
  obtain ⟨c, hc⟩ : ∃ c : Fin 3 → ℝ, ∀ i, c i = q i i / (∑ l, q i l - 1) := ⟨_, fun _ => rfl⟩
  have cR : ∀ i, c i * (∑ l, q i l - 1) = q i i := fun i => by rw [hc]; exact div_mul_cancel₀ _ (H.nums.height i).ne'
  simp only [← hc] at sum
  obtain ⟨u, hu⟩ : ∃ u, u = ∑ l, c l • (![x 0, x 1, x 2] l - x 6) := ⟨_, rfl⟩
  obtain ⟨hh, -, c0, W0⟩ := SimpleShape.sum_one ten hq B hc sum hu hN
  have hu' : ∀ l, ⟪u, ![x 0, x 1, x 2] l - x 6⟫ = ‖u‖ ^ 2 := fun l => by rw [real_inner_comm]; exact hh l
  have W := height_le (T := x 6) (u := u) (s := {x 0, x 1, x 2}) (fun v hv => by
    rcases hv with rfl | rfl | rfl
    exacts [hu' 0, hu' 1, hu' 2]) W0 hf
  obtain ⟨i, hi⟩ := Finite.exists_max c
  obtain ⟨j, k, hij, hjk, hik⟩ := RightAngledComparison.others i
  have u0 := norm_pos_iff.1 W0
  rcases le_total ⟪![x 0, x 1, x 2] i - ![x 0, x 1, x 2] k, ![x 0, x 1, x 2] j - ![x 0, x 1, x 2] k⟫
    ⟪![x 0, x 1, x 2] i - ![x 0, x 1, x 2] j, ![x 0, x 1, x 2] k - ![x 0, x 1, x 2] j⟫ with o | o
  · exact hR (rupert_of_largest H hn hN ten hq B c0 cR sum hu u0 hu' hij hjk hik hi o (by linarith))
  · exact hR (rupert_of_largest H hn hN ten hq B c0 cR sum hu u0 hu' hik hjk.symm hij hi o (by linarith))

/-! ## The piercing numbers are not small -/

theorem _root_.MinimalityExtra.footCoordinateBoundForEdgesNotAcute : FootCoordinateBoundForEdgesNotAcute := by
  intro p c D u m c0 hs hu hh hg hD hm k
  obtain ⟨i, j, hki, hij, hkj⟩ := RightAngledComparison.others k
  have row : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → ‖u‖ ^ 2 + c i ^ 2 * D i ≤ c j * (1 - c j) * D j + c k * (1 - c k) * D k := by
    intro i j k hij hjk hik
    have hs3 : c i + c j + c k = 1 := by rw [← SimpleShape.sum3 c hij hjk hik]; exact hs
    have hl : ∀ l, c i * ⟪p l, p i⟫ + c j * ⟪p l, p j⟫ + c k * ⟪p l, p k⟫ = ‖u‖ ^ 2 := fun l => by
      rw [← hh l]; conv_rhs => rw [hu, SimpleShape.sum3 _ hij hjk hik]
      simp only [inner_add_right, real_inner_smul_right]
    have h1 := hl i
    have h2 := hl j
    have h3 := hl k
    simp only [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at h1 h2 h3
    have D0 := hD i j k hij hjk hik
    have D1 := hD j i k hij.symm hik hjk
    have D2 := hD k i j hik.symm hij hjk.symm
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j), real_inner_comm (p j) (p k)] at D0 D1 D2
    have o := SimpleShape.off hs3 h1 h2 h3
    have ei : D i = ⟪p j, p k⟫ - ⟪p i, p j⟫ - ⟪p i, p k⟫ + ⟪p i, p i⟫ := by rw [D0]; ring
    have ej : D j = ⟪p i, p k⟫ - ⟪p i, p j⟫ - ⟪p j, p k⟫ + ⟪p j, p j⟫ := by rw [D1]; ring
    have ek : D k = ⟪p i, p j⟫ - ⟪p i, p k⟫ - ⟪p j, p k⟫ + ⟪p k, p k⟫ := by rw [D2]; ring
    rw [← ei, ← ej, ← ek] at o
    linarith [hg j k hjk]
  exact third_ge (c0 i) (c0 j) (c0 k) (by rw [← hs, SimpleShape.sum3 c hki hij hkj]; ring) (sq_nonneg _) (hm i) (hm j) (hm k) (row i j k hij hkj.symm hki.symm)
    (row j i k hij.symm hki.symm hkj.symm)

theorem _root_.MinimalityExtra.piercingNumberBoundForPiercingSumOne : PiercingNumberBoundForPiercingSumOne := by
  intro x q c D u m h hq B hc hs p hu hD hm hN
  obtain ⟨hh, hg, cpos, -⟩ := SimpleShape.sum_one h hq B hc hs hu hN
  exact footCoordinateBoundForEdgesNotAcute p c D u m (fun l => (cpos l).le) hs hu hh hg hD hm

/-! ## Examples -/

/-- The conditions of `FootCoordinateBoundForEdgesNotAcute` can be satisfied: three perpendicular edges of length one. Then `‖u‖ ^ 2 = 1 / 3`, and the bound is
`4 / 9`. -/
example : ‖∑ l, (1 / 3 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ l)‖ ^ 2 ≤ 4 / 9 := by
  set p : Fin 3 → ℝ³ := fun l => EuclideanSpace.basisFun (Fin 3) ℝ l with hp
  have ip : ∀ i j, ⟪p i, p j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j
  set u : ℝ³ := ∑ l, (1 / 3 : ℝ) • p l with hu
  have pu : ∀ l, ⟪p l, u⟫ = 1 / 3 := fun l => by
    simp only [hu, inner_sum, real_inner_smul_right, ip, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have uu : ‖u‖ ^ 2 = 1 / 3 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; rw [hu]
    rw [sum_inner]
    simp only [real_inner_smul_left, pu, Fin.sum_univ_three]
    norm_num
  refine (footCoordinateBoundForEdgesNotAcute p (fun _ => 1 / 3) (fun _ => 1) u 1 (fun _ => by norm_num) (by norm_num [Fin.sum_univ_three]) rfl
    (fun l => by rw [pu, uu]) (fun i j h => by rw [ip, ite_eq_right h]) ?_ (fun _ => le_rfl) 0).trans (by norm_num)
  intro i j k hij hjk hik
  simp only [inner_sub_left, inner_sub_right, ip, ite_eq_right hij.symm, ite_eq_right hik, ite_eq_right hjk, ite_true]
  norm_num

/-- The conditions of `CappedOctahedronWithASideOfSixHeights` can be satisfied. -/
example : IsRupert (univ.image longExample) := by
  refine cappedOctahedronWithASideOfSixHeights longExample longExampleCoordinates longExample_faces longExample_coordinates ?_ ?_ !₂[0, 0, 1] ?_ 1 2 ?_
  · intro i l h
    simp only [longExampleCoordinates, ite_eq_right h]
    norm_num
  · simp [longExampleCoordinates, Fin.sum_univ_three]
    norm_num
  · have h0 : longExample 0 ∈ affineSpan ℝ {longExample 0, longExample 1, longExample 2} := subset_affineSpan ℝ _ (by simp)
    have h1 : longExample 1 ∈ affineSpan ℝ {longExample 0, longExample 1, longExample 2} := subset_affineSpan ℝ _ (by simp)
    have h2 : longExample 2 ∈ affineSpan ℝ {longExample 0, longExample 1, longExample 2} := subset_affineSpan ℝ _ (by simp)
    convert AffineSubspace.smul_vsub_vadd_mem _ (1 / 3 : ℝ) h1 h0 (AffineSubspace.smul_vsub_vadd_mem _ (1 / 3 : ℝ) h2 h0 h0) using 1
    ext n
    fin_cases n <;> simp [longExample]
    norm_num
  · have e1 : ‖longExample 6 - !₂[0, 0, 1]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [longExample]
    have e2 : ‖longExample 1 - longExample 2‖ = 12 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample] <;> norm_num
    rw [e1]
    show 6 * 1 ≤ ‖longExample 1 - longExample 2‖
    rw [e2]; norm_num

/-- The conditions of `CappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot` can be satisfied. Here the altitude is `6`. -/
example : IsRupert (univ.image longExample) := by
  have nu : ‖(!₂[0, 0, 1] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  have nh : ‖longExample 0 - !₂[0, -2, 1]‖ = 6 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample] <;> norm_num
  have ns : ‖longExample 2 - longExample 1‖ = 12 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample]
    norm_num
  have n1 : ‖(!₂[0, -2, 1] : ℝ³) - longExample 1‖ = 6 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample]
    norm_num
  have n2 : ‖(!₂[0, -2, 1] : ℝ³) - longExample 2‖ = 6 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample]
    norm_num
  have R : ∀ l, ∑ m, longExampleCoordinates l m - 1 = 1 := fun l => by
    fin_cases l <;> simp [longExampleCoordinates, Fin.sum_univ_three] <;> norm_num
  have r5 : (2.2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have r5' : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [vertices]
  refine cappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot (longExample 6) _ _ longExampleCoordinates (fun _ => 1 / 3) !₂[0, 0, 1] longExample_coordinates
    (by simp) ?_ (norm_pos_iff.1 (by rw [nu]; norm_num)) ?_ 0 1 2 (by decide) (by decide) (by decide) (by norm_num) (fun l => ?_)
    !₂[0, -2, 1] ?_ ?_ √5 (Real.sqrt_nonneg _) ?_ ?_ ?_ ?_
  · rw [Fin.sum_univ_three]
    ext n
    fin_cases n <;> simp [longExample] <;> norm_num
  · intro l
    rw [nu]
    fin_cases l <;> simp [longExample, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [R]
    fin_cases l <;> simp [longExampleCoordinates] <;> norm_num
  · rw [segment_eq_image']
    refine ⟨1 / 2, by norm_num, ?_⟩
    ext n
    fin_cases n <;> simp [longExample]
    norm_num
  · simp [longExample, PiLp.inner_apply, Fin.sum_univ_three]
  · show √5 ^ 2 = ‖(!₂[0, 0, 1] : ℝ³)‖ ^ 2 + (1 / 3) ^ 2 * ‖longExample 0 - !₂[0, -2, 1]‖ ^ 2
    rw [nu, nh, r5']; norm_num
  · show ‖(!₂[0, 0, 1] : ℝ³)‖ ≤ 1 / 3 * ‖(!₂[0, -2, 1] : ℝ³) - longExample 1‖
    rw [nu, n1]; norm_num
  · show √5 ^ 2 < ‖longExample 2 - longExample 1‖ * (√5 - ‖(!₂[0, 0, 1] : ℝ³)‖)
    rw [nu, ns, r5']; linarith
  · show 1 / 3 * ‖longExample 0 - !₂[0, -2, 1]‖ ^ 2 - ‖(!₂[0, 0, 1] : ℝ³)‖ * ‖(!₂[0, -2, 1] : ℝ³) - longExample 2‖ <
      ‖longExample 2 - longExample 1‖ * (√5 - ‖(!₂[0, 0, 1] : ℝ³)‖)
    rw [nu, nh, ns, n2]; linarith

end SideOfBase

end MinimalityExtra

/-- info: 'MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDown' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDown

/-- info: 'MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronGoesThroughItsBaseUpsideDownOverTheFoot

/-- info: 'MinimalityExtra.cappedOctahedronWithASideOfSixHeights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronWithASideOfSixHeights

/-- info: 'MinimalityExtra.footCoordinateBoundForEdgesNotAcute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.footCoordinateBoundForEdgesNotAcute

/-- info: 'MinimalityExtra.piercingNumberBoundForPiercingSumOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.piercingNumberBoundForPiercingSumOne
