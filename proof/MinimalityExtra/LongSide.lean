module

public import MinimalityExtra.AcuteBase
public import MinimalityExtra.CyclicTriangle
public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.MirrorSection
public import MinimalityExtra.OverItsBase

/-!
# A base with a long side

The solid has the type of an octahedron with one capped face: a tip `x 6`, a base `x 0`, `x 1`, `x 2`, and three other vertices. When the base has a
side that is long in comparison with the height of the tip, the solid goes through its own base triangle. This file has one such passage and the
inequalities for the metric. The theorem is `cappedOctahedronWithASideOfSixHeights` in `SideOfBase`.

- `core`, `cappedOctahedronGoesThroughItsBaseOverASide`: the passage for one side of the base. It needs no faces.
- `diagonal_lt`: a bound for the height of a vertex of the cap, by the face that contains one vertex of the base.
- `guard`, `row`: the altitude in a face at the tip, for an edge with the largest piercing number.
- `metric_rows`: the inequalities for the products of the sides at the corners of the base.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra

namespace LongSide

/-! ## The passage -/

/-- The passage, where all points are between `m` and `m + Q` along `τ d`. -/
theorem core {T : ℝ³} {B A : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {u : ℝ³} (hA : ∀ l, A l - T = ∑ m, q l m • (B m - T))
    (hc : ∑ l, c l = 1) (hu : u = ∑ l, c l • (B l - T)) (u0 : u ≠ 0) (hh : ∀ l, ⟪u, B l - T⟫ = ‖u‖ ^ 2)
    (hsol : (interior (convexHull ℝ ((insert T (univ.image B ∪ univ.image A) : Finset ℝ³) : Set ℝ³))).Nonempty)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (ci : 0 ≤ c i) {ρ : ℝ} (hR : ∀ l, 0 ≤ ∑ m, q l m - 1 ∧ ∑ m, q l m - 1 ≤ ρ)
    (hq : ∀ l, c i * (∑ m, q l m - 1) ≤ q l i ∧ q l i ≤ 1) {f : ℝ³} (hf : f ∈ segment ℝ (B j) (B k)) (hp : ⟪B i - f, B k - B j⟫ = 0)
    {τ : ℝ} (τ0 : 0 ≤ τ) (hτ : τ ^ 2 = ‖u‖ ^ 2 + c i ^ 2 * ‖B i - f‖ ^ 2) {m Q : ℝ} (m0 : m ≤ 0)
    (m1 : m ≤ ‖u‖ ^ 2 + c i ^ 2 * ‖B i - f‖ ^ 2 - c i * ‖B i - f‖ ^ 2) (m2 : ‖u‖ ^ 2 * (1 + ρ) + c i ^ 2 * ‖B i - f‖ ^ 2 ≤ m + Q)
    (h : Q < ‖B k - B j‖ * (τ - ‖u‖)) : IsRupert (insert T (univ.image B ∪ univ.image A)) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ‖u‖ := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = ‖B i - f‖ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = ‖B k - B j‖ := ⟨_, rfl⟩
  obtain ⟨p, ep⟩ : ∃ p, p = c i := ⟨_, rfl⟩
  have W0 : 0 < W := by rw [hW]; exact norm_pos_iff.2 u0
  have H0' : 0 ≤ H := by rw [hH]; exact norm_nonneg _
  have s0 : 0 ≤ s := by rw [hs]; exact norm_nonneg _
  have ρ0 : 0 ≤ ρ := (hR i).1.trans (hR i).2
  rw [← hW, ← hH, ← ep] at hτ m1 m2
  rw [← hs, ← hW] at h
  rw [← hW] at hh
  rw [← ep] at ci
  have W2 : 0 < W ^ 2 := by positivity
  have Wρ : 0 ≤ W ^ 2 * ρ := by positivity
  have pH : 0 ≤ p * H ^ 2 := by positivity
  have pH2 : 0 ≤ p ^ 2 * H ^ 2 := by positivity
  have Q0 : 0 < Q := by linarith
  have H0 : 0 < H := by
    refine H0'.lt_of_ne fun h0 => ?_
    rw [← h0] at hτ
    have : τ = W := (pow_left_inj₀ τ0 W0.le two_ne_zero).1 (by linarith)
    rw [this, sub_self, mul_zero] at h
    linarith
  have τ1 : 0 < τ := by
    refine τ0.lt_of_ne fun h0 => ?_
    rw [← h0] at hτ
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = B i - f := ⟨_, rfl⟩
  have aa : ⟪a, a⟫ = H ^ 2 := by rw [real_inner_self_eq_norm_sq, ha, hH]
  have uu : ⟪u, u⟫ = W ^ 2 := by rw [real_inner_self_eq_norm_sq, hW]
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) 1, B j + θ • (B k - B j) = f := by
    rw [segment_eq_image'] at hf
    exact hf
  have ea : a = (B i - T) - (B j - T) - θ • ((B k - T) - (B j - T)) := by rw [ha, ← hθ]; module
  have ua : ⟪u, a⟫ = 0 := by
    rw [ea]; simp only [inner_sub_right, real_inner_smul_right, hh]; ring
  have au : ⟪a, u⟫ = 0 := by rw [real_inner_comm]; exact ua
  have ajk : ⟪a, B k - T⟫ = ⟪a, B j - T⟫ := by
    have : ⟪a, (B k - T) - (B j - T)⟫ = 0 := by rw [sub_sub_sub_cancel_right, ha]; exact hp
    rw [inner_sub_right] at this
    linarith
  have ai : ⟪a, B i - T⟫ = ⟪a, B j - T⟫ + H ^ 2 := by
    nth_rewrite 2 [ea] at aa
    simp only [inner_sub_right, real_inner_smul_right, ajk] at aa
    simp only [inner_sub_right]
    linarith
  have sum3 := RightAngledTipBounds.sum_three c hij hjk hik
  have aj : ⟪a, B j - T⟫ = -(p * H ^ 2) := by
    have h1 := au
    rw [hu, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik] at h1
    simp only [real_inner_smul_right, ajk, ai] at h1
    rw [hc] at sum3
    rw [ep]
    linear_combination h1 + ⟪a, B j - T⟫ * sum3
  rw [aj] at ai ajk
  obtain ⟨g, hg⟩ : ∃ g, g = u - p • a := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = W ^ 2 • a + (p * H ^ 2) • u := ⟨_, rfl⟩
  have gg : ⟪g, g⟫ = τ ^ 2 := by
    rw [hτ, hg]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have nn : ⟪n, n⟫ = (W * H * τ) ^ 2 := by
    rw [mul_pow, hτ, hn]; simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have ng : ⟪n, g⟫ = 0 := by
    rw [hg, hn]; simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, uu, ua, au, aa]; ring
  have gi : ⟪g, B i - T⟫ = W ^ 2 + p ^ 2 * H ^ 2 - p * H ^ 2 := by
    rw [hg]; simp only [inner_sub_left _ _ (B i - T), real_inner_smul_left, hh, ai]; ring
  have gj : ⟪g, B j - T⟫ = W ^ 2 + p ^ 2 * H ^ 2 := by
    rw [hg]; simp only [inner_sub_left _ _ (B j - T), real_inner_smul_left, hh, aj]; ring
  have gk : ⟪g, B k - T⟫ = W ^ 2 + p ^ 2 * H ^ 2 := by
    rw [hg]; simp only [inner_sub_left _ _ (B k - T), real_inner_smul_left, hh, ajk]; ring
  have ni : ⟪n, B i - T⟫ = W ^ 2 * H ^ 2 := by
    rw [hn]; simp only [inner_add_left _ _ (B i - T), real_inner_smul_left, hh, ai]; ring
  have nj : ⟪n, B j - T⟫ = 0 := by
    rw [hn]; simp only [inner_add_left _ _ (B j - T), real_inner_smul_left, hh, aj]; ring
  have nk : ⟪n, B k - T⟫ = 0 := by
    rw [hn]; simp only [inner_add_left _ _ (B k - T), real_inner_smul_left, hh, ajk]; ring
  have N0 : 0 < W * H * τ := by positivity
  have unit : ∀ (v : ℝ³) (r : ℝ), 0 < r → ⟪v, v⟫ = r ^ 2 → ‖r⁻¹ • v‖ = 1 := fun v r r0 e => by
    rw [real_inner_self_eq_norm_sq] at e
    have : ‖v‖ = r := (pow_left_inj₀ (norm_nonneg _) r0.le two_ne_zero).1 e
    rw [norm_smul, this, norm_inv, Real.norm_of_nonneg r0.le, inv_mul_cancel₀ r0.ne']
  have cover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    have : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → a ≠ c → l = a ∨ l = b ∨ l = c := by decide
    exact fun l => this i j k l hij hjk hik
  have box : ∀ v ∈ (insert T (univ.image B ∪ univ.image A) : Finset ℝ³), m ≤ ⟪g, v - T⟫ ∧ ⟪g, v - T⟫ ≤ m + Q := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · rw [sub_self, inner_zero_right]; exact ⟨m0, by linarith⟩
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    · rcases cover l with rfl | rfl | rfl
      · rw [gi]; constructor <;> linarith
      · rw [gj]; constructor <;> linarith
      · rw [gk]; constructor <;> linarith
    · obtain ⟨q1, q2⟩ := hq l
      obtain ⟨R0, R1⟩ := hR l
      have e : ⟪g, A l - T⟫ = (1 + (∑ m, q l m - 1)) * W ^ 2 + p ^ 2 * H ^ 2 - p * H ^ 2 * (q l i - p * (∑ m, q l m - 1)) := by
        rw [hA, inner_sum, RightAngledTipBounds.sum_three _ hij hjk hik, RightAngledTipBounds.sum_three _ hij hjk hik]
        simp only [real_inner_smul_right, gi, gj, gk]; ring
      rw [← ep] at q1
      rw [e]
      have h1 := mul_nonneg pH (sub_nonneg.2 q1)
      have h2 := mul_nonneg pH (sub_nonneg.2 q2)
      have h3 := mul_nonneg pH (mul_nonneg ci R0)
      have h4 := mul_nonneg W2.le R0
      have h5 := mul_le_mul_of_nonneg_left R1 W2.le
      constructor <;> linarith
  refine cappedOctahedronGoesThroughItsBase T B A q hA hsol i j k (fun l => ⟨?_, (hq l).2⟩) f hf hp ((W * H * τ)⁻¹ • n) (τ⁻¹ • g)
    (unit n _ N0 nn) ?_ ?_ (unit g _ τ1 gg) ?_ (⟪τ⁻¹ • g, T⟫ + τ⁻¹ * m) (τ⁻¹ * Q) (fun v hv => ?_) ?_
  · exact (mul_nonneg (ep ▸ ci) (hR l).1).trans (hq l).1
  · rw [real_inner_smul_left, nj, mul_zero]
  · rw [real_inner_smul_left, nk, mul_zero]
  · rw [real_inner_smul_left, real_inner_smul_right, ng, mul_zero, mul_zero]
  · obtain ⟨b1, b2⟩ := box v hv
    have τi := (inv_pos.2 τ1).le
    have e : ⟪τ⁻¹ • g, v⟫ = ⟪τ⁻¹ • g, T⟫ + τ⁻¹ * ⟪g, v - T⟫ := by
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left b1 τi
    have h2 := mul_le_mul_of_nonneg_left b2 τi
    constructor <;> linarith
  · rw [real_inner_smul_left, ni, ← hH, ← hs]
    have e : (W * H * τ)⁻¹ * (W ^ 2 * H ^ 2) = τ⁻¹ * (W * H) := by field_simp
    rw [e, abs_of_nonneg (by positivity)]
    have h1 := mul_lt_mul_of_pos_left (show Q + W * s < s * τ by linarith) (mul_pos (inv_pos.2 τ1) H0)
    have h2 : τ⁻¹ * H * (s * τ) = s * H := by field_simp
    rw [h2] at h1
    linarith

theorem _root_.MinimalityExtra.cappedOctahedronGoesThroughItsBaseOverASide : CappedOctahedronGoesThroughItsBaseOverASide := by
  intro T B A q c u hA hc hu u0 hh V hsol i j k hij hjk hik ci ρ hR hq f hf hp τ τ0 hτ h1 h2
  rcases le_total 0 (‖u‖ ^ 2 + c i ^ 2 * ‖B i - f‖ ^ 2 - c i * ‖B i - f‖ ^ 2) with a | a
  · exact core hA hc hu u0 hh hsol hij hjk hik ci hR hq hf hp τ0 hτ le_rfl a (by linarith) h1
  · exact core hA hc hu u0 hh hsol hij hjk hik ci hR hq hf hp τ0 hτ a le_rfl (by linarith) h2

/-! ## The shape -/

open Below TipPiercing

section Shape

variable {q b : Fin 3 → Fin 3 → ℝ} {c : Fin 3 → ℝ} {i j k : Fin 3}

/-- The normal of the face with one vertex `j` of the base: the number `1 - b j i` in terms of the other data, and a bound for it. -/
theorem normal_bound (N : Nums q b) (B : ∀ i l, i ≠ l → q i l < 1) (cR : ∀ i, c i * (∑ l, q i l - 1) = q i i) (sum : c i + c j + c k = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (∑ l, q k l - 1) * (c i * b j i + c j + c k * b j k) = (q k i - c i * (∑ l, q k l - 1)) * (1 - b j i) ∧ 0 < c i * b j i + c j + c k * b j k ∧
      c j * (1 - b j i) < c i * b j i + c j + c k * b j k := by
  have R0 := N.height k
  have F := N.face j k hjk
  have P := N.pierce i k hik
  have n1 := N.below j i hij.symm
  have q1 := B k j hjk.symm
  have e := cR k
  have e' := cR i
  rw [← e'] at P
  rw [RightAngledTipBounds.sum_three _ hij hjk hik, N.diag j] at F
  have S := RightAngledTipBounds.sum_three (q k) hij hjk hik
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ l, q k l - 1 := ⟨_, rfl⟩
  have S' : q k i + q k j + q k k = R + 1 := by rw [hR, S]; ring
  have P' : 0 < q k i - c i * R := by
    have h := N.height i
    have h1 : 0 < (q k i - c i * R) * (∑ l, q i l - 1) := by rw [hR]; linarith
    exact pos_of_mul_pos_left h1 h.le
  rw [← hR] at e R0 ⊢
  have E : R * (c i * b j i + c j + c k * b j k) = (q k i - c i * R) * (1 - b j i) := by
    have ck : c k = 1 - c i - c j := by linarith
    rw [← e] at S' F
    linear_combination F - S' + R * sum
  refine ⟨E, pos_of_mul_pos_right (by rw [E]; exact mul_pos P' (sub_pos.2 n1)) R0.le, ?_⟩
  refine lt_of_mul_lt_mul_left ?_ R0.le
  rw [E]
  have h : c j * R < q k i - c i * R := by
    have h1 : c k * R = R - c i * R - c j * R := by linear_combination R * sum
    linarith
  linarith [mul_lt_mul_of_pos_right h (sub_pos.2 n1)]

/-- **A bound for the height of a vertex of the cap.** The number on the diagonal is less than one. -/
theorem diagonal_lt (N : Nums q b) (B : ∀ i l, i ≠ l → q i l < 1) (cR : ∀ i, c i * (∑ l, q i l - 1) = q i i) (c0 : ∀ i, 0 < c i) (sum : c i + c j + c k = 1)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : q j j < 1 := by
  obtain ⟨-, θ0, h1⟩ := normal_bound N B cR sum hij hjk hik
  obtain ⟨-, -, h2⟩ := normal_bound (c := c) (i := k) (j := j) (k := i) N B cR (by linarith) hjk.symm hij.symm hik.symm
  have O := N.opposite j
  have pi := N.pierce i j hij
  have pk := N.pierce k j hjk.symm
  rw [RightAngledTipBounds.sum_three _ hij hjk hik, N.diag j] at O
  have S := RightAngledTipBounds.sum_three (q j) hij hjk hik
  have e := cR j
  rw [← cR i] at pi
  rw [← cR k] at pk
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ l, q j l - 1 := ⟨_, rfl⟩
  have pi' : 0 < q j i - c i * R := by
    have h1 : 0 < (q j i - c i * R) * (∑ l, q i l - 1) := by rw [hR]; linarith
    exact pos_of_mul_pos_left h1 (N.height i).le
  have pk' : 0 < q j k - c k * R := by
    have h1 : 0 < (q j k - c k * R) * (∑ l, q k l - 1) := by rw [hR]; linarith
    exact pos_of_mul_pos_left h1 (N.height k).le
  have S' : q j i + q j j + q j k = R + 1 := by rw [hR, S]; ring
  rw [← hR] at e
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = c i * b j i + c j + c k * b j k := ⟨_, rfl⟩
  have hθ' : θ = c k * b j k + c j + c i * b j i := by rw [hθ]; ring
  rw [← hθ] at θ0 h1
  rw [← hθ'] at h2
  have E : R * θ < (q j i - c i * R) * (1 - b j i) + (q j k - c k * R) * (1 - b j k) := by
    have h : (q j i - c i * R) + (q j k - c k * R) = 1 := by linear_combination S' + e - R * sum
    rw [hθ]
    linarith
  refine lt_of_mul_lt_mul_right ?_ θ0.le
  have h3 := mul_lt_mul_of_pos_left E (c0 j)
  have h4 := mul_lt_mul_of_pos_left h1 pi'
  have h5 := mul_lt_mul_of_pos_left h2 pk'
  have h : (q j i - c i * R) + (q j k - c k * R) = 1 := by linear_combination S' + e - R * sum
  have h6 : (q j i - c i * R) * θ + (q j k - c k * R) * θ = θ := by rw [← add_mul, h, one_mul]
  rw [← e]
  linarith

/-- The heights of the three vertices of the cap. -/
theorem heights_of_cap (N : Nums q b)
    (B : ∀ i l, i ≠ l → q i l < 1) {c : Fin 3 → ℝ} (c0 : ∀ i, 0 < c i) (cR : ∀ i, c i * (∑ l, q i l - 1) = q i i) (sum : ∑ i, c i = 1)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (big : ∀ l, c l ≤ c i) :
    (∀ l, q l l < 1) ∧ ∃ ρ, (∀ l, ∑ m, q l m - 1 ≤ ρ) ∧ ρ * c i ≤ 1 ∧ ρ * (1 - c i) ≤ 1 := by
  have sum' : c i + c j + c k = 1 := by rw [← RightAngledTipBounds.sum_three c hij hjk hik]; exact sum
  have diag : ∀ l, q l l < 1 := fun l => by
    have cover : ∀ a b c l : Fin 3, a ≠ b → b ≠ c → a ≠ c → l = a ∨ l = b ∨ l = c := by decide
    rcases cover i j k l hij hjk hik with rfl | rfl | rfl
    · exact diagonal_lt (c := c) (i := k) (k := j) N B cR c0 (by linarith) hik.symm hij hjk.symm
    · exact diagonal_lt (c := c) (i := i) (k := k) N B cR c0 sum' hij hjk hik
    · exact diagonal_lt (c := c) (i := i) (k := j) N B cR c0 (by linarith) hik hjk.symm hij
  have cap : ∀ l, (1 - c l) * (∑ m, q l m - 1) < 1 := fun l => by
    obtain ⟨a, b, h1, h2, h3⟩ := RightAngledComparison.others l
    have := cR l
    rw [sub_mul, this, one_mul, RightAngledTipBounds.sum_three _ h1 h2 h3]
    linarith [B l a h1, B l b h3]
  obtain ⟨m, hm⟩ := Finite.exists_max fun l => ∑ n, q l n - 1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ∑ n, q m n - 1 := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; exact N.height m
  have ρ1 : ρ * c i ≤ 1 ∧ ρ * (1 - c i) ≤ 1 := by
    have h1 := cap m
    rw [← hρ] at h1
    have h2 := mul_le_mul_of_nonneg_right (big m) ρ0.le
    rcases eq_or_ne m i with e | n
    · have h3 := cR m
      have h4 := diag m
      rw [← hρ] at h3
      rw [e] at h1 h3 h4
      constructor <;> linarith
    · have h3 : c i ≤ 1 - c m := by
        obtain ⟨n', h4, h5⟩ := RightAngledComparison.third n
        have h6 := RightAngledTipBounds.sum_three c n h4 h5
        rw [sum] at h6
        linarith [c0 n']
      have h7 := mul_le_mul_of_nonneg_right h3 ρ0.le
      constructor <;> linarith
  exact ⟨diag, ρ, fun l => by rw [hρ]; exact hm l, ρ1⟩

end Shape

/-! ## The metric -/

section Metric

variable {ci cj ck K Gii Gjj Gkk Gij Gik Gjk Di Dj Dk : ℝ}

/-- The products of the edges at the tip, in terms of the products of the sides at the corners of the base. -/
theorem gram (sum : ci + cj + ck = 1) (Ei : ci * Gii + cj * Gij + ck * Gik = K) (Ej : ci * Gij + cj * Gjj + ck * Gjk = K)
    (Ek : ci * Gik + cj * Gjk + ck * Gkk = K) (hi : Di = Gjk - Gij - Gik + Gii) (hj : Dj = Gik - Gij - Gjk + Gjj) (hk : Dk = Gij - Gik - Gjk + Gkk) :
    Gij = K + ck * Dk - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk) ∧
      Gii = K + cj * (Di + Dj) + ck * (Di + Dk) - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk) := by
  obtain rfl : ck = 1 - ci - cj := by linarith
  subst hi hj hk
  constructor
  · linear_combination Ei + Ej - ci * Ei - cj * Ej - (1 - ci - cj) * Ek
  · linear_combination 2 * Ei - ci * Ei - cj * Ej - (1 - ci - cj) * Ek

/-- The altitude in the face with the edges `i` and `j` bounds the altitude of the base from the corner `k`. -/
theorem row {R qi qj qk : ℝ} (ck0 : 0 < ck) (R0 : 0 < R) (D0 : 0 < Di * Dj + Dj * Dk + Dk * Di) (sum : ci + cj + ck = 1)
    (gij : Gij = K + ck * Dk - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gik : Gik = K + cj * Dj - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gjk : Gjk = K + ci * Di - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gii : Gii = K + cj * (Di + Dj) + ck * (Di + Dk) - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gjj : Gjj = K + ci * (Di + Dj) + ck * (Dj + Dk) - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (hqi : qi = ci * R) (hs : qi + qj + qk = R + 1) (hqj : qj < 1)
    (A : 0 ≤ (qi + qj - 1) * (Gii * Gjj - Gij ^ 2) + qk * ((Gjj - Gij) * Gik + (Gii - Gij) * Gjk)) :
    cj * ck * (Di * Dj + Dj * Dk + Dk * Di) ≤ K * (Di + Dj) := by
  obtain rfl : cj = 1 - ci - ck := by linarith
  obtain rfl : qj = R + 1 - qi - qk := by linarith
  have e : (qi + (R + 1 - qi - qk) - 1) * (Gii * Gjj - Gij ^ 2) + qk * ((Gjj - Gij) * Gik + (Gii - Gij) * Gjk) =
      R * (K * (Di + Dj)) - ck * (qk - ck * R) * (Di * Dj + Dj * Dk + Dk * Di) := by
    subst gij gik gjk gii gjj hqi; ring
  rw [e] at A
  refine le_of_mul_le_mul_left ?_ R0
  have h : (1 - ci - ck) * R ≤ qk - ck * R := by rw [hqi] at hqj; linarith
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ck0.le) D0.le
  linarith

/-- The outer normal with the edge `j` has a positive product with the altitude, if `j` has a larger piercing number than `k`. -/
theorem guard {n m : ℝ} (Di0 : 0 < Di) (Dj0 : 0 < Dj) (ck0 : 0 < ck) (sum : ci + cj + ck = 1) (kj : ck ≤ cj)
    (gij : Gij = K + ck * Dk - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gii : Gii = K + cj * (Di + Dj) + ck * (Di + Dk) - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (gjj : Gjj = K + ci * (Di + Dj) + ck * (Dj + Dk) - (ci * (1 - ci) * Di + cj * (1 - cj) * Dj + ck * (1 - ck) * Dk))
    (n1 : n < 1) (m1 : m < 1) (h : cj * (1 - n) < ci * n + cj + ck * m) : 0 < (Gjj - Gij) * n + (Gii - Gij) := by
  have h1 : (ci + cj) * (1 - n) < 1 := by
    have e : ci * n + cj + ck * m = 1 - ci * (1 - n) - ck * (1 - m) := by linear_combination sum
    linarith [mul_pos ck0 (sub_pos.2 m1)]
  have h2 := mul_lt_mul_of_pos_right h1 (add_pos Di0 Dj0)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.2 kj) (sub_pos.2 n1).le) Dj0.le
  have h4 := mul_nonneg (mul_nonneg (ck0.le.trans kj) (sub_pos.2 n1).le) Di0.le
  have e : (Gjj - Gij) * n + (Gii - Gij) = (Di + Dj) - (1 - n) * (ci * (Di + Dj) + ck * Dj) := by
    obtain rfl : cj = 1 - ci - ck := by linarith
    subst gij gii gjj; ring
  rw [e]
  linarith

end Metric

/-! ## The solid -/

section Solid

variable {x : Fin 7 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {t f g : Fin 3 → ℝ³}

theorem independent (H : Solid x q t f g) : LinearIndependent ℝ ![x 0 - x 6, x 1 - x 6, x 2 - x 6] := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := H.tip
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have h (m : ℝ³) := congrArg (fun v => ⟪m, v⟫) hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_zero_right, TipPiercing.comb] at h
  have h0 := h (t 0)
  have h1 := h (t 1)
  have h2 := h (t 2)
  rw [H.nt0, a1, a2] at h0
  rw [H.nt1, b1, b2] at h1
  rw [H.nt2, c1, c2] at h2
  intro l
  fin_cases l
  · show w 0 = 0
    linarith
  · show w 1 = 0
    linarith
  · show w 2 = 0
    linarith

theorem solid_interior (H : Solid x q t f g) : (interior (convexHull ℝ ((univ.image x : Finset ℝ³) : Set ℝ³))).Nonempty :=
  MirrorSection.interior_nonempty_of_det (p := x 6) (q := x 0) (r := x 1) (s := x 2) (mem_image_of_mem x (mem_univ _)) (mem_image_of_mem x (mem_univ _))
    (mem_image_of_mem x (mem_univ _)) (mem_image_of_mem x (mem_univ _)) (Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent (independent H))

/-- The squared altitude of a triangle, by the products of its sides. -/
theorem foot {P Q S : ℝ³} {u v w : ℝ} (hu : u = ⟪Q - P, S - P⟫) (hv : v = ⟪P - Q, S - Q⟫) (hw : w = ⟪P - S, Q - S⟫) (v0 : 0 < v) (w0 : 0 < w) :
    ∃ f ∈ segment ℝ Q S, ⟪P - f, S - Q⟫ = 0 ∧ ‖P - f‖ ^ 2 * (v + w) = u * v + v * w + w * u := by
  have n : v + w ≠ 0 := (add_pos v0 w0).ne'
  obtain ⟨a, ha⟩ : ∃ a, a = P - Q := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S - Q := ⟨_, rfl⟩
  have e1 : Q - P = -a := by rw [ha]; module
  have e2 : S - P = b - a := by rw [ha, hb]; module
  have e3 : P - S = a - b := by rw [ha, hb]; module
  have e4 : Q - S = -b := by rw [hb]; module
  rw [e1, e2] at hu
  rw [← ha, ← hb] at hv
  rw [e3, e4] at hw
  simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right] at hu hw
  have bb : ⟪b, b⟫ = v + w := by linarith
  have aa : ⟪a, a⟫ = u + v := by linarith
  have ba : ⟪b, a⟫ = v := by rw [real_inner_comm]; exact hv.symm
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = v / (v + w) := ⟨_, rfl⟩
  have θe : θ * (v + w) = v := by rw [hθ]; exact div_mul_cancel₀ _ n
  have ef : P - (Q + θ • (S - Q)) = a - θ • b := by rw [ha, hb]; module
  refine ⟨Q + θ • (S - Q), ?_, ?_, ?_⟩
  · rw [segment_eq_image']
    exact ⟨θ, ⟨by rw [hθ]; positivity, by rw [hθ, div_le_one (add_pos v0 w0)]; linarith⟩, rfl⟩
  · rw [ef, ← hb, inner_sub_left, real_inner_smul_left, bb, ← hv]
    linarith
  · rw [ef, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa, bb, ba, ← hv]
    linear_combination (θ * (v + w) - v) * θe

/-- The products of the sides at the corners of the base. -/
theorem corner (p : Fin 3 → ℝ³) (i j k : Fin 3) : ⟪p j - p i, p k - p i⟫ = ⟪p j, p k⟫ - ⟪p i, p j⟫ - ⟪p i, p k⟫ + ⟪p i, p i⟫ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (p i) (p j)]; ring

/-- The distance of the tip from the plane of the base is at most the distance from a point of the plane. -/
theorem height_le {T u f : ℝ³} {s : Set ℝ³} (h : ∀ v ∈ s, ⟪u, v - T⟫ = ‖u‖ ^ 2) (u0 : 0 < ‖u‖) (hf : f ∈ affineSpan ℝ s) : ‖u‖ ≤ ‖T - f‖ := by
  have e : ⟪u, f - T⟫ = ‖u‖ ^ 2 := by
    refine affineSpan_induction (p := fun v => ⟪u, v - T⟫ = ‖u‖ ^ 2) hf h fun r a b d ha hb hd => ?_
    have : (r • (a -ᵥ b) +ᵥ d) - T = r • ((a - T) - (b - T)) + (d - T) := by
      rw [vsub_eq_sub, vadd_eq_add]; module
    rw [this, inner_add_right, real_inner_smul_right, inner_sub_right, ha, hb, hd]; ring
  have h1 := real_inner_le_norm u (f - T)
  rw [e, norm_sub_rev] at h1
  exact le_of_mul_le_mul_left (by linarith) u0

theorem vertices (x : Fin 7 → ℝ³) : univ.image x = insert (x 6) (univ.image ![x 0, x 1, x 2] ∪ univ.image ![x 3, x 4, x 5]) := by
  ext v
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_union, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
  simp [eq_comm]
  tauto

/-- The inequalities for the products of the sides at the corners of the base. -/
theorem metric_rows (H : Solid x q t f g) {h : ℝ³} (hh : IsOuterNormal x {3, 4, 5} h) (hN : ¬ IsLocallyRupert (univ.image x))
    (ten : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (hq : ∀ i, ![x 3, x 4, x 5] i - x 6 = ∑ j, q i j • (![x 0, x 1, x 2] j - x 6))
    (B : ∀ i l, i ≠ l → q i l < 1) {c : Fin 3 → ℝ} (c0 : ∀ i, 0 < c i) (cR : ∀ i, c i * (∑ l, q i l - 1) = q i i) (sum : ∑ i, c i = 1)
    {p : Fin 3 → ℝ³} (hp : p = fun l => ![x 0, x 1, x 2] l - x 6) {u : ℝ³} (hu : u = ∑ l, c l • p l) {K : ℝ} (hu' : ∀ l, ⟪u, p l⟫ = K)
    {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (big : ∀ l, c l ≤ c i) {Di Dj Dk : ℝ}
    (hi : Di = ⟪p j - p i, p k - p i⟫) (hj : Dj = ⟪p i - p j, p k - p j⟫) (hk : Dk = ⟪p i - p k, p j - p k⟫) :
    (0 < Di ∧ 0 < Dj ∧ 0 < Dk) ∧ c i * c j * (Di * Dj + Dj * Dk + Dk * Di) ≤ K * (Dk + Di) ∧ c i * c k * (Di * Dj + Dj * Dk + Dk * Di) ≤ K * (Dj + Di) ∧
      K + c i ^ 2 * Di ≤ c j * (1 - c j) * Dj + c k * (1 - c k) * Dk ∧ K + c j ^ 2 * Dj ≤ c i * (1 - c i) * Di + c k * (1 - c k) * Dk ∧
      K + c k ^ 2 * Dk ≤ c i * (1 - c i) * Di + c j * (1 - c j) * Dj := by
  have N := H.nums
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have sum' : c i + c j + c k = 1 := by rw [← RightAngledTipBounds.sum_three c hij hjk hik]; exact sum
  -- the products of the edges
  have E : ∀ l, c i * ⟪p i, p l⟫ + c j * ⟪p j, p l⟫ + c k * ⟪p k, p l⟫ = K := fun l => by
    have h1 := hu' l
    rw [hu, sum_inner, RightAngledTipBounds.sum_three _ hij hjk hik] at h1
    simp only [real_inner_smul_left] at h1
    exact h1
  have acute : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → 0 < ⟪p j - p i, p k - p i⟫ := fun i j k h1 h2 h3 => by
    have := (baseIsAcuteForCoordinatesBelowOne x q ten hq B hN i j k h1 h2 h3).2
    rwa [e2, e2] at this
  have Di0 : 0 < Di := by rw [hi]; exact acute i j k hij hjk hik
  have Dj0 : 0 < Dj := by rw [hj]; exact acute j i k hij.symm hik hjk
  have Dk0 : 0 < Dk := by rw [hk]; exact acute k i j hik.symm hij hjk.symm
  have M0 : 0 < Di * Dj + Dj * Dk + Dk * Di := by positivity
  have hi' := hi.trans (corner p i j k)
  have hj' := hj.trans (corner p j i k)
  have hk' := hk.trans (corner p k i j)
  have Ei := E i
  have Ej := E j
  have Ek := E k
  rw [real_inner_comm (p i) (p j), real_inner_comm (p i) (p k)] at Ei
  rw [real_inner_comm (p j) (p k)] at Ej
  rw [real_inner_comm (p i) (p j)] at hj'
  rw [real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at hk'
  obtain ⟨gij, gii⟩ := gram sum' Ei Ej Ek hi' hj' hk'
  obtain ⟨gik, gkk⟩ := gram (ci := c k) (cj := c i) (ck := c j) (Gii := ⟪p k, p k⟫) (Gjj := ⟪p i, p i⟫) (Gkk := ⟪p j, p j⟫) (Gij := ⟪p i, p k⟫)
    (Gik := ⟪p j, p k⟫) (Gjk := ⟪p i, p j⟫) (K := K) (Di := Dk) (Dj := Di) (Dk := Dj) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨gjk, gjj⟩ := gram (ci := c j) (cj := c k) (ck := c i) (Gii := ⟪p j, p j⟫) (Gjj := ⟪p k, p k⟫) (Gkk := ⟪p i, p i⟫) (Gij := ⟪p j, p k⟫)
    (Gik := ⟪p i, p j⟫) (Gjk := ⟪p i, p k⟫) (K := K) (Di := Dj) (Dj := Dk) (Dk := Di) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  -- the angles at the tip
  have n1 : ⟪p i, p j⟫ ≤ 0 := by rw [hp]; exact AcuteBase.no_acute_perm hij hjk hik H hh hN B
  have n2 : ⟪p i, p k⟫ ≤ 0 := by rw [hp]; exact AcuteBase.no_acute_perm hik hjk.symm hij H hh hN B
  have n3 : ⟪p j, p k⟫ ≤ 0 := by rw [hp]; exact AcuteBase.no_acute_perm hjk hik.symm hij.symm H hh hN B
  -- the altitudes in the two faces
  have S : ∀ m, q m i + q m j + q m k = (∑ l, q m l - 1) + 1 := fun m => by rw [RightAngledTipBounds.sum_three _ hij hjk hik]; ring
  have prod_eq : ∀ l m, prod x g l m = ⟪g l, p m⟫ := fun l m => by rw [hp]; rfl
  have Rj : c i * c j * (Di * Dj + Dj * Dk + Dk * Di) ≤ K * (Dk + Di) := by
    have nb := (normal_bound (c := c) (i := k) (j := i) (k := j) N B cR (by linarith) hik.symm hij hjk.symm).2.2
    have G := guard (ci := c k) (cj := c i) (ck := c j) (K := K) (Gii := ⟪p k, p k⟫) (Gjj := ⟪p i, p i⟫) (Gij := ⟪p i, p k⟫) (Di := Dk) (Dj := Di) (Dk := Dj)
      Dk0 Di0 (c0 j) (by linarith) (big j) (by linarith) (by linarith) (by linarith) (N.below i k hik) (N.below i j hij) nb
    rw [prod_eq] at G
    have A := (AcuteBase.altitude_any H hh hN B hp hik.symm hij hjk.symm rfl rfl (by rw [real_inner_comm (p i) (p k)]; exact G)).2
    rw [real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)] at A
    have := row (ci := c k) (cj := c i) (ck := c j) (K := K) (Gii := ⟪p k, p k⟫) (Gjj := ⟪p i, p i⟫) (Gij := ⟪p i, p k⟫) (Gik := ⟪p j, p k⟫) (Gjk := ⟪p i, p j⟫)
      (Di := Dk) (Dj := Di) (Dk := Dj) (c0 j) (N.height k) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (cR k).symm (by linarith [S k]) (B k i hik.symm) A
    linarith
  have Rk : c i * c k * (Di * Dj + Dj * Dk + Dk * Di) ≤ K * (Dj + Di) := by
    have nb := (normal_bound (c := c) (i := j) (j := i) (k := k) N B cR (by linarith) hij.symm hik hjk).2.2
    have G := guard (ci := c j) (cj := c i) (ck := c k) (K := K) (Gii := ⟪p j, p j⟫) (Gjj := ⟪p i, p i⟫) (Gij := ⟪p i, p j⟫) (Di := Dj) (Dj := Di) (Dk := Dk)
      Dj0 Di0 (c0 k) (by linarith) (big k) (by linarith) (by linarith) (by linarith) (N.below i j hij) (N.below i k hik) nb
    rw [prod_eq] at G
    have A := (AcuteBase.altitude_any H hh hN B hp hij.symm hik hjk rfl rfl (by rw [real_inner_comm (p i) (p j)]; exact G)).2
    rw [real_inner_comm (p i) (p j)] at A
    have := row (ci := c j) (cj := c i) (ck := c k) (K := K) (Gii := ⟪p j, p j⟫) (Gjj := ⟪p i, p i⟫) (Gij := ⟪p i, p j⟫) (Gik := ⟪p j, p k⟫) (Gjk := ⟪p i, p k⟫)
      (Di := Dj) (Dj := Di) (Dk := Dk) (c0 k) (N.height j) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (cR j).symm (by linarith [S j]) (B j i hij.symm) A
    linarith
  refine ⟨⟨Di0, Dj0, Dk0⟩, Rj, Rk, ?_, ?_, ?_⟩
  · rw [gjk] at n3; linarith
  · rw [gik] at n2; linarith
  · rw [gij] at n1; linarith

end Solid

/-! ## An example

The tip is at distance `1` from the plane of the base, and one side of the base has length `12`. -/

/-- A solid with all ten faces, and with the same numbers `q` as a solid with threefold symmetry. -/
noncomputable def longExample : Fin 7 → ℝ³ :=
  ![!₂[0, 4, 1], !₂[-6, -2, 1], !₂[6, -2, 1], !₂[0, -2, 2], !₂[3, 1, 2], !₂[-3, 1, 2], !₂[0, 0, 0]]

/-- The coordinates from the tip. -/
noncomputable def longExampleCoordinates (i l : Fin 3) : ℝ := if i = l then 1 / 3 else 5 / 6

theorem longExample_normal {s : Finset (Fin 7)} {a b c : ℝ} (w : Fin 7 → ℝ)
    (hw : ![4 * b + c, -6 * a - 2 * b + c, 6 * a - 2 * b + c, -2 * b + 2 * c, 3 * a + b + 2 * c, -3 * a + b + 2 * c, 0] = w)
    (h : ∀ i ∈ s, ∀ j, (j ∈ s → w j = w i) ∧ (j ∉ s → w j < w i)) : ∃ m, IsOuterNormal longExample s m := by
  have e : ∀ i, ⟪(!₂[a, b, c] : ℝ³), longExample i⟫ = w i := fun i => by
    rw [← hw]
    fin_cases i <;> simp [longExample, PiLp.inner_apply, Fin.sum_univ_three] <;> ring
  refine ⟨!₂[a, b, c], fun i hi j => ?_⟩
  rw [e, e]
  exact h i hi j

theorem longExample_faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal longExample t m := by
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine longExample_normal (a := 0) (b := -1) (c := -2) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 1) (b := 1) (c := -4) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := -1) (b := 1) (c := -4) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 0) (b := -1) (c := 0) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 1) (b := 1) (c := 0) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := -1) (b := 1) (c := 0) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 0) (b := 1) (c := 3) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := -1) (b := -1) (c := 6) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 1) (b := -1) (c := 6) _ rfl ?_
    simp [Fin.forall_fin_succ]; norm_num
  · refine longExample_normal (a := 0) (b := 0) (c := 1) _ rfl ?_
    simp [Fin.forall_fin_succ]

theorem longExample_coordinates (i : Fin 3) : ![longExample 3, longExample 4, longExample 5] i - longExample 6 =
    ∑ j, longExampleCoordinates i j • (![longExample 0, longExample 1, longExample 2] j - longExample 6) := by
  rw [Fin.sum_univ_three]
  ext n
  fin_cases i <;> fin_cases n <;> simp [longExample, longExampleCoordinates] <;> norm_num

/-- The conditions of `CappedOctahedronGoesThroughItsBaseOverASide` can be satisfied. Here the altitude is `6`. -/
example : IsRupert (univ.image longExample) := by
  obtain ⟨t, f, g, H⟩ := exists_solid (AcuteBase.nine_of_ten longExample_faces) longExample_coordinates
  have hsol := solid_interior H
  rw [vertices] at hsol ⊢
  have nu : ‖(!₂[0, 0, 1] : ℝ³)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  have nh : ‖longExample 0 - !₂[0, -2, 1]‖ = 6 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample] <;> norm_num
  have ns : ‖longExample 2 - longExample 1‖ = 12 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [longExample]
    norm_num
  have R : ∀ l, ∑ m, longExampleCoordinates l m - 1 = 1 := fun l => by
    fin_cases l <;> simp [longExampleCoordinates, Fin.sum_univ_three] <;> norm_num
  have r5 : (2.2 : ℝ) ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  refine cappedOctahedronGoesThroughItsBaseOverASide (longExample 6) _ _ longExampleCoordinates (fun _ => 1 / 3) !₂[0, 0, 1] longExample_coordinates
    (by simp) ?_ (norm_pos_iff.1 (by rw [nu]; norm_num)) ?_ hsol 0 1 2 (by decide) (by decide) (by decide) (by norm_num) 1 (fun l => by rw [R]; norm_num) ?_
    !₂[0, -2, 1] ?_ ?_ √5 (Real.sqrt_nonneg _) ?_ ?_ ?_
  · rw [Fin.sum_univ_three]
    ext n
    fin_cases n <;> simp [longExample] <;> norm_num
  · intro l
    rw [nu]
    fin_cases l <;> simp [longExample, PiLp.inner_apply, Fin.sum_univ_three]
  · intro l
    rw [R]
    fin_cases l <;> simp [longExampleCoordinates] <;> norm_num
  · rw [segment_eq_image']
    refine ⟨1 / 2, by norm_num, ?_⟩
    ext n
    fin_cases n <;> simp [longExample]
    norm_num
  · simp [longExample, PiLp.inner_apply, Fin.sum_univ_three]
  · show √5 ^ 2 = ‖(!₂[0, 0, 1] : ℝ³)‖ ^ 2 + (1 / 3) ^ 2 * ‖longExample 0 - !₂[0, -2, 1]‖ ^ 2
    rw [nu, nh, Real.sq_sqrt (by norm_num)]; norm_num
  · show ‖(!₂[0, 0, 1] : ℝ³)‖ ^ 2 * (1 + 1) + (1 / 3) ^ 2 * ‖longExample 0 - !₂[0, -2, 1]‖ ^ 2 < ‖longExample 2 - longExample 1‖ * (√5 - ‖(!₂[0, 0, 1] : ℝ³)‖)
    rw [nu, nh, ns]; linarith
  · show ‖(!₂[0, 0, 1] : ℝ³)‖ ^ 2 * 1 + 1 / 3 * ‖longExample 0 - !₂[0, -2, 1]‖ ^ 2 < ‖longExample 2 - longExample 1‖ * (√5 - ‖(!₂[0, 0, 1] : ℝ³)‖)
    rw [nu, nh, ns]; linarith

end LongSide

end MinimalityExtra

/-- info: 'MinimalityExtra.cappedOctahedronGoesThroughItsBaseOverASide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms MinimalityExtra.cappedOctahedronGoesThroughItsBaseOverASide
