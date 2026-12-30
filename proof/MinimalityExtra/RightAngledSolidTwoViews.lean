module

public import MinimalityExtra
public import MinimalityExtra.ContactPassage
public import MinimalityExtra.ContactSlide
public import MinimalityExtra.RightAngledSolidTwoBumps

/-!
# A right-angled solid is Rupert by two views with the same apex angle

The solid and a copy of it are looked at along two different vectors. In both views the outline is the quadrilateral of the triangle `p 0 p 1 p 2` with one bump. If the two shadows of the triangle have the
same angle at one corner, and the two sides at that corner are shorter in the second shadow, then the two shadows are put on top of each other at this corner.

* `isRupert_of_two_screens`: A passage with two screens in which all points of the copy are inside, or on a half open segment from one point of the outer shadow.
* `isRupert_of_two_views`: The passage for the right-angled solid.
* `rightAngledSolidIsRupertByTwoViewsWithTheSameApexAngle`: The theorem.
* `TwoViewsExample.isRupert`: An example with three different lengths.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace TwoViews

open scoped RealInnerProductSpace Topology
open Finset Matrix Filter Minimality ExchangedAxes TwoBumps MinimalityExtra

/-- **A passage with two screens.** Every point of the inner copy is inside the outer shadow, or on the segment from one point `s` of the outer shadow to a second one, without the second end. -/
theorem isRupert_of_two_screens (V : Finset ℝ³) (P Q : Matrix (Fin 2) (Fin 3) ℝ) (hPQ : P * Pᵀ = Q * Qᵀ) (b s : Fin 2 → ℝ)
    (hs : s ∈ convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³))) (hne : (interior (convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)))).Nonempty)
    (h : ∀ x ∈ V, Q *ᵥ x.ofLp + b ∈ interior (convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³))) ∨
      ∃ t ∈ convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)), ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ Q *ᵥ x.ofLp + b = s + c • (t - s)) :
    IsRupert V := by
  set K := convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³)) with hK
  have hKc : Convex ℝ K := convex_convexHull ℝ _
  obtain ⟨z, hz⟩ := hne
  have hev : ∀ x ∈ V, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Q *ᵥ x.ofLp + b + ε • (z - s) ∈ interior K := by
    intro x hx
    rcases h x hx with h1 | ⟨t, ht, c, c0, c1, h1⟩
    · have hc : Continuous fun ε : ℝ => Q *ᵥ x.ofLp + b + ε • (z - s) := by fun_prop
      have h2 : Tendsto (fun ε : ℝ => Q *ᵥ x.ofLp + b + ε • (z - s)) (𝓝 0) (𝓝 (Q *ᵥ x.ofLp + b)) := by simpa using hc.tendsto 0
      exact (h2.eventually (isOpen_interior.mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 c1)] with ε hε
      have d0 : 0 < ε + c := by linarith [hε.1]
      have d1 : ε + c < 1 := by linarith [hε.2]
      -- a point of the segment from `z` to `t`, and then from `s` towards it
      have m : (ε / (ε + c)) • z + (c / (ε + c)) • t ∈ interior K :=
        hKc.combo_interior_self_mem_interior hz ht (div_pos hε.1 d0) (div_nonneg c0 d0.le) (by field_simp)
      have := hKc.add_smul_sub_mem_interior hs m (t := ε + c) ⟨d0, d1.le⟩
      convert this using 1
      rw [h1]
      funext n
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
  obtain ⟨ε, hε⟩ := ((eventually_all_finset V).2 hev).exists
  have he : ∀ i j : Fin 3, ⟪(EuclideanSpace.single i 1 : ℝ³), EuclideanSpace.single j 1⟫ = if i = j then 1 else 0 := fun i j => by
    simp [PiLp.inner_apply, eq_comm]
  have hc : ∀ (x : ℝ³) (k : Fin 3), ⟪(EuclideanSpace.single k 1 : ℝ³), x - 0⟫ = x.ofLp k := fun x k => by
    simp [EuclideanSpace.inner_single_left]
  have hr : Set.range (fun j : V => P *ᵥ (j : ℝ³).ofLp) = (fun y : ℝ³ => P *ᵥ y.ofLp) '' (V : Set ℝ³) := by
    ext w; simp
  have hV : univ.image (Subtype.val : V → ℝ³) = V := by ext; simp
  rw [← hV]
  refine ContactSlide.isRupert_of_frames (v := Subtype.val) (f := fun k => EuclideanSpace.single k 1) (g := fun k => EuclideanSpace.single k 1) (r := 1) he he
    (x₀ := 0) (y₀ := 0) (cin := fun i => (i : ℝ³).ofLp) (cout := fun i => (i : ℝ³).ofLp) (fun _ _ => hc _ _) (fun _ _ => hc _ _) hPQ
    (b + ε • (z - s)) fun i => ?_
  rw [hr, ← hK, ← add_assoc]
  exact hε i i.2

/-- The coordinate function `f j - s (f 0 + f 1 + f 2)` of a shadow, applied to the point with the coordinates `c`. -/
theorem value {p f : Fin 3 → ℝ³} (hf : ∀ (c : Fin 3 → ℝ) n, ⟪f n, ∑ m, c m • p m⟫ = c n) (c : Fin 3 → ℝ) (s : ℝ) {i j k n : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪f n - s • ∑ l, f l, ∑ m, c m • p m⟫ = c n - s * (c i + c j + c k) := by
  rw [sum3 f hij hjk hik, inner_sub_left, real_inner_smul_left, inner_add_left, inner_add_left, hf, hf, hf, hf]

theorem gram_same {f : Fin 3 → ℝ³} {w : Fin 3 → ℝ} (hf : ∀ a b, ⟪f a, f b⟫ = if a = b then w a else 0) (s : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪f j - s • ∑ l, f l, f j - s • ∑ l, f l⟫ = (1 - s) ^ 2 * w j + s ^ 2 * (w i + w k) := by
  rw [sum3 f hij hjk hik]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hf, ite_eq_right hij, ite_eq_right hij.symm, ite_eq_right hjk,
    ite_eq_right hjk.symm, ite_eq_right hik, ite_eq_right hik.symm, ite_true]
  ring

theorem gram_other {f : Fin 3 → ℝ³} {w : Fin 3 → ℝ} (hf : ∀ a b, ⟪f a, f b⟫ = if a = b then w a else 0) (s t : ℝ) {i j k : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪f j - s • ∑ l, f l, f k - t • ∑ l, f l⟫ = s * t * w i - (1 - s) * t * w j - s * (1 - t) * w k := by
  rw [sum3 f hij hjk hik]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hf, ite_eq_right hij, ite_eq_right hij.symm, ite_eq_right hjk,
    ite_eq_right hjk.symm, ite_eq_right hik, ite_eq_right hik.symm, ite_true]
  ring

/-- `TwoBumps.side`, where the view may be on the boundary `vj = 0` or `vk = 0`. -/
theorem side' {qii qij qik αi αk vi vj vk Ri x_i x_j x_k Rr : ℝ} (hv : vi + vj + vk = 1) (qii0 : 0 < qii) (Ri0 : 0 < Ri) (hRi : Ri = qii + qij + qik - 1) (hR : Rr = x_i + x_j + x_k - 1)
    (D0 : 0 < Ri * vi - qii) (W0 : 0 < qik - Ri * vk) (vi0 : 0 < vi) (vj0 : 0 ≤ vj) (vk0 : 0 ≤ vk) (ai0 : 0 < αi) (ak0 : 0 < αk)
    (h1 : αi * qii + qij + αk * qik = 1) (low : qii * Rr < Ri * x_i) (h : αi * x_i + x_j + αk * x_k ≤ 1) :
    (Rr * vi - x_i) * (qik - Ri * vk) < (Ri * vi - qii) * (x_k - Rr * vk) := by
  obtain ⟨S, hS⟩ : ∃ S, S = αi * vi + vj + αk * vk := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = Ri * vi - qii := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = -(Ri * S - D * (αi - 1)) := ⟨_, rfl⟩
  have S0 : 0 < S := by
    rw [hS]; linarith [mul_pos ai0 vi0, mul_nonneg ak0.le vk0]
  have Ψ0 : Ψ < 0 := by
    have e : Ψ = -(αi * qii + Ri * vj + Ri * αk * vk + D) := by rw [hΨ, hS, hD]; ring
    have : 0 < αi * qii + Ri * vj + Ri * αk * vk + D := by
      rw [hD]; linarith [mul_pos ai0 qii0, mul_nonneg Ri0.le vj0, mul_nonneg (mul_nonneg Ri0.le ak0.le) vk0]
    linarith
  have id1 : -D * Ψ + (qik - Ri * vk) * (D * (αk - 1)) = 0 := by
    rw [hΨ, hS, hD]
    linear_combination (Ri * vi - qii) * (Ri * hv + h1 + hRi)
  have id2 : -(Rr * vi - x_i) * Ψ + (x_k - Rr * vk) * (D * (αk - 1)) = S * (qii * Rr - Ri * x_i) + D * (αi * x_i + x_j + αk * x_k - 1) := by
    rw [hΨ, hS, hD]
    linear_combination (Ri * vi - qii) * (Rr * hv + hR)
  have neg : S * (qii * Rr - Ri * x_i) + D * (αi * x_i + x_j + αk * x_k - 1) < 0 :=
    add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg S0 (by linarith)) (mul_nonpos_of_nonneg_of_nonpos (hD ▸ D0.le) (by linarith))
  rw [← id2] at neg
  have e : (qik - Ri * vk) * (-(Rr * vi - x_i) * Ψ + (x_k - Rr * vk) * (D * (αk - 1))) = Ψ * (D * (x_k - Rr * vk) - (Rr * vi - x_i) * (qik - Ri * vk)) := by
    linear_combination (x_k - Rr * vk) * id1
  have := mul_neg_of_pos_of_neg W0 neg
  rw [e] at this
  have := pos_of_mul_neg_right this Ψ0.le
  rw [← hD]; linarith

/-- `TwoBumps.good_row`, where the view may be on the boundary `v j = 0` or `v k = 0`. -/
theorem good_row' {q : Fin 3 → Fin 3 → ℝ} (F : Faces q) {v : Fin 3 → ℝ} {i j k r : Fin 3} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hv : v i + v j + v k = 1) (vj : 0 ≤ v j) (vk : 0 ≤ v k)
    (hi : q i i < height q i * v i) (hj : height q j * v j < q j j) (hk : height q k * v k < q k k) (hr : r ≠ i) :
    Good (bary q v i j) (bary q v i k) (-bary q v i i) (bary q v r j) (bary q v r k) := by
  have vi : 0 < v i := pos_of_mul_pos_right ((F.pos i i).trans hi) (F.up i).le
  have s := bary_sum q v r hij hjk hik hv
  have E : bary q v r j + bary q v r k - 1 = -bary q v r i := by linarith
  have U0 : 0 < bary q v i j := by
    have := lt_of_view F (l := i) hj
    simp only [bary]; linarith
  have W0 : 0 < bary q v i k := by
    have := lt_of_view F (l := i) hk
    simp only [bary]; linarith
  have D0 : 0 < -bary q v i i := by
    simp only [bary]; linarith
  have half : ∀ j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → r ≠ i → v i + v j + v k = 1 → 0 ≤ v j → 0 ≤ v k → 0 < bary q v i k →
      -bary q v r i * bary q v i k < -bary q v i i * bary q v r k := by
    intro j k hij hjk hik hr hv vj vk W0
    obtain ⟨α, aj, a0, a1, a2⟩ := F.high j
    have h1 := a1 i hij
    have h2 : ∑ m, α m * q r m ≤ 1 := by
      by_cases h : r = j
      exacts [h ▸ a2, (a1 r h).le]
    rw [sum3 _ hij hjk hik, aj, one_mul] at h1 h2
    have Dc' := D0
    simp only [bary] at Dc' W0 ⊢
    have := side' (x_i := q r i) (x_j := q r j) (x_k := q r k) hv (F.pos i i) (F.up i) (height_eq q i hij hjk hik) (height_eq q r hij hjk hik)
      (by linarith) W0 vi vj vk (a0 i) (a0 k) h1 (F.low i r hr) h2
    linear_combination this
  have h1 := half j k hij hjk hik hr hv vj vk W0
  have h2 := half k j hik hjk.symm hij hr (by linarith) vk vj U0
  refine ⟨?_, ?_, E ▸ h2, E ▸ h1⟩
  · have := lt_of_view F (l := r) hj
    simp only [bary]; linarith
  · have := lt_of_view F (l := r) hk
    simp only [bary]; linarith

/-- The point scaled by `a`, `b` is in the outer quadrilateral if it is a combination of the corners of the scaled quadrilateral. -/
theorem good_scaled {U W D U' W' D' X Y a b : ℝ} (U0 : 0 < U) (W0 : 0 < W) (D0 : 0 < D) (hs : U + W = 1 + D) (U0' : 0 < U') (W0' : 0 < W') (D0' : 0 < D') (hs' : U' + W' = 1 + D')
    (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1) (h1 : (1 - W) * (a * U') + U * (b * W') < U) (h2 : W * (a * U') + (1 - U) * (b * W') < W)
    (h : Good U' W' D' X Y) : Good U W D (a * X) (b * Y) := by
  have X0 := h.1
  have Y0 := h.2.1
  obtain ⟨α, β, γ, μ, α0, β0, γ0, μ0, sum, hX, hY, -⟩ := weights U0' W0' D0' hs' h
  have aW : a * (1 - W) < U := by
    have e : U - a * (1 - W) = (1 - a) * U + a * D := by linear_combination a * hs
    linarith [mul_pos (sub_pos.2 a1) U0, mul_pos a0 D0]
  have bU : b * (1 - U) < W := by
    have e : W - b * (1 - U) = (1 - b) * W + b * D := by linear_combination b * hs
    linarith [mul_pos (sub_pos.2 b1) W0, mul_pos b0 D0]
  have k1 : (1 - W) * (a * X) + U * (b * Y) < U := by
    have e : U - ((1 - W) * (a * X) + U * (b * Y)) = α * U + β * (U - a * (1 - W)) + γ * (U * (1 - b)) + μ * (U - ((1 - W) * (a * U') + U * (b * W'))) := by
      rw [hX, hY]; linear_combination (-U) * sum
    linarith [mul_pos α0 U0, mul_pos β0 (sub_pos.2 aW), mul_pos γ0 (mul_pos U0 (sub_pos.2 b1)), mul_pos μ0 (sub_pos.2 h1)]
  have k2 : W * (a * X) + (1 - U) * (b * Y) < W := by
    have e : W - (W * (a * X) + (1 - U) * (b * Y)) = α * W + β * (W * (1 - a)) + γ * (W - b * (1 - U)) + μ * (W - (W * (a * U') + (1 - U) * (b * W'))) := by
      rw [hX, hY]; linear_combination (-W) * sum
    linarith [mul_pos α0 W0, mul_pos β0 (mul_pos W0 (sub_pos.2 a1)), mul_pos γ0 (sub_pos.2 bU), mul_pos μ0 (sub_pos.2 h2)]
  have eD : D = U + W - 1 := by linarith
  refine ⟨mul_pos a0 X0, mul_pos b0 Y0, ?_, ?_⟩
  · rw [eD]; linear_combination k1
  · rw [eD]; linear_combination k2

/-- **The passage.** The inner copy is the solid itself, looked at along the second view. -/
theorem isRupert_of_two_views {p : Fin 3 → ℝ³} {q : Fin 3 → Fin 3 → ℝ} {L v v' w : Fin 3 → ℝ} {π : Equiv.Perm (Fin 3)} {i j k : Fin 3} {a b : ℝ} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hL : ∀ l, L l ≠ 0) (hp : ∀ a b, ⟪p a, p b⟫ = if a = b then L a ^ 2 else 0) (F : Faces q) (hw : ∀ l, w l = (L l ^ 2)⁻¹)
    (hv : v i + v j + v k = 1) (hv' : v' i + v' j + v' k = 1) (vj' : 0 ≤ v' j) (vk' : 0 ≤ v' k)
    (hi : q i i < height q i * v i) (hU : 0 < bary q v i j) (hW : 0 < bary q v i k)
    (hi' : q (π i) (π i) < height q (π i) * v' i) (hj' : height q (π j) * v' j < q (π j) (π j)) (hk' : height q (π k) * v' k < q (π k) (π k))
    (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b) (b1 : b < 1)
    (G11 : (1 - v j) ^ 2 * w j + v j ^ 2 * (w i + w k) = a ^ 2 * ((1 - v' j) ^ 2 * w (π j) + v' j ^ 2 * (w (π i) + w (π k))))
    (G12 : v j * v k * w i - (1 - v j) * v k * w j - v j * (1 - v k) * w k =
      a * b * (v' j * v' k * w (π i) - (1 - v' j) * v' k * w (π j) - v' j * (1 - v' k) * w (π k)))
    (G22 : (1 - v k) ^ 2 * w k + v k ^ 2 * (w i + w j) = b ^ 2 * ((1 - v' k) ^ 2 * w (π k) + v' k ^ 2 * (w (π i) + w (π j))))
    (s1 : (1 - bary q v i k) * (a * bary q (v' ∘ π.symm) (π i) (π j)) + bary q v i j * (b * bary q (v' ∘ π.symm) (π i) (π k)) < bary q v i j)
    (s2 : bary q v i k * (a * bary q (v' ∘ π.symm) (π i) (π j)) + (1 - bary q v i j) * (b * bary q (v' ∘ π.symm) (π i) (π k)) < bary q v i k)
    {t : Fin 3 → ℝ} (t0 : ∀ l, 0 ≤ t l) (t1 : ∑ l, t l ≤ 1) :
    IsRupert ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℝ³, S = ({∑ l, t l • p l, p 0, p 1, p 2} ∪ Finset.univ.image fun l => ∑ m, q l m • p m) := ⟨_, rfl⟩
  rw [← hS]
  have hij' := π.injective.ne hij
  have hjk' := π.injective.ne hjk
  have hik' := π.injective.ne hik
  -- the dual basis
  obtain ⟨f, fdef⟩ : ∃ f : Fin 3 → ℝ³, ∀ l, f l = w l • p l := ⟨_, fun _ => rfl⟩
  have wL : ∀ l, w l * L l ^ 2 = 1 := fun l => by rw [hw]; exact inv_mul_cancel₀ (pow_ne_zero 2 (hL l))
  have ff : ∀ a b, ⟪f a, f b⟫ = if a = b then w a else 0 := fun a b => by
    rw [fdef, fdef, real_inner_smul_left, real_inner_smul_right, hp]
    split_ifs with h
    · subst h; linear_combination w a * wL a
    · ring
  have fp : ∀ (c : Fin 3 → ℝ) n, ⟪f n, ∑ m, c m • p m⟫ = c n := fun c n => by
    rw [fdef, real_inner_smul_left, inner_sum]
    simp only [real_inner_smul_right, hp, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    linear_combination c n * wL n
  -- the two screens
  obtain ⟨r, rdef⟩ : ∃ r : Fin 2 → ℝ³, r = ![f j - v j • ∑ l, f l, f k - v k • ∑ l, f l] := ⟨_, rfl⟩
  obtain ⟨r', r'def⟩ : ∃ r' : Fin 2 → ℝ³, r' = ![a • (f (π j) - v' j • ∑ l, f l), b • (f (π k) - v' k • ∑ l, f l)] := ⟨_, rfl⟩
  obtain ⟨P, Pdef⟩ : ∃ P : Matrix (Fin 2) (Fin 3) ℝ, P = Matrix.of fun n m => (r n).ofLp m := ⟨_, rfl⟩
  obtain ⟨Q, Qdef⟩ : ∃ Q : Matrix (Fin 2) (Fin 3) ℝ, Q = Matrix.of fun n m => (r' n).ofLp m := ⟨_, rfl⟩
  have inn : ∀ x y : ℝ³, ⟪x, y⟫ = ∑ m, x.ofLp m * y.ofLp m := fun x y => by
    simp [PiLp.inner_apply, mul_comm]
  have Pap : ∀ x : ℝ³, P *ᵥ x.ofLp = fun n => ⟪r n, x⟫ := fun x => by
    funext n; rw [inn, Pdef]; rfl
  have Qap : ∀ x : ℝ³, Q *ᵥ x.ofLp = fun n => ⟪r' n, x⟫ := fun x => by
    funext n; rw [inn, Qdef]; rfl
  have PP : ∀ n m, (P * Pᵀ) n m = ⟪r n, r m⟫ := fun n m => by
    rw [inn, Pdef]; rfl
  have QQ : ∀ n m, (Q * Qᵀ) n m = ⟪r' n, r' m⟫ := fun n m => by
    rw [inn, Qdef]; rfl
  have fsum : ∑ l, f l = f (π i) + f (π j) + f (π k) := sum3 f hij' hjk' hik'
  have gram : P * Pᵀ = Q * Qᵀ := by
    have e11 : ⟪r 0, r 0⟫ = ⟪r' 0, r' 0⟫ := by
      simp only [rdef, r'def, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right]
      rw [gram_same ff (v j) hij hjk hik, gram_same ff (v' j) hij' hjk' hik', G11]; ring
    have e12 : ⟪r 0, r 1⟫ = ⟪r' 0, r' 1⟫ := by
      simp only [rdef, r'def, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left, real_inner_smul_right]
      rw [gram_other ff (v j) (v k) hij hjk hik, gram_other ff (v' j) (v' k) hij' hjk' hik', G12]; ring
    have e22 : ⟪r 1, r 1⟫ = ⟪r' 1, r' 1⟫ := by
      simp only [rdef, r'def, Matrix.cons_val_one, Matrix.cons_val_zero, real_inner_smul_left, real_inner_smul_right]
      rw [gram_same ff (v k) hik hjk.symm hij, gram_same ff (v' k) hik' hjk'.symm hij', G22]; ring
    ext n m
    rw [PP, QQ]
    fin_cases n <;> fin_cases m
    exacts [e11, e12, (real_inner_comm _ _).trans (e12.trans (real_inner_comm _ _)), e22]
  -- the two pictures, in the coordinates of the outer triangle
  let img (X Y : ℝ) : Fin 2 → ℝ := ![X - v j, Y - v k]
  have outer : ∀ c : Fin 3 → ℝ, P *ᵥ (∑ m, c m • p m).ofLp = img (c j - (c i + c j + c k - 1) * v j) (c k - (c i + c j + c k - 1) * v k) := fun c => by
    rw [Pap]
    funext n
    fin_cases n <;> simp only [rdef, img, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      rw [value fp c _ hij hjk hik] <;> ring
  obtain ⟨bv, bvdef⟩ : ∃ bv : Fin 2 → ℝ, bv = ![a * v' j - v j, b * v' k - v k] := ⟨_, rfl⟩
  have copy : ∀ c : Fin 3 → ℝ, Q *ᵥ (∑ m, c m • p m).ofLp + bv =
      img (a * (c (π j) - (c (π i) + c (π j) + c (π k) - 1) * v' j)) (b * (c (π k) - (c (π i) + c (π j) + c (π k) - 1) * v' k)) := fun c => by
    rw [Qap]
    funext n
    fin_cases n <;> simp only [r'def, bvdef, img, Pi.add_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      rw [real_inner_smul_left, value fp c _ hij' hjk' hik'] <;> ring
  -- the outer shadow
  obtain ⟨K, Kdef⟩ : ∃ K, K = convexHull ℝ ((fun y : ℝ³ => P *ᵥ y.ofLp) '' (S : Set ℝ³)) := ⟨_, rfl⟩
  have hK : Convex ℝ K := Kdef ▸ convex_convexHull ℝ _
  have memV : ∀ x ∈ S, P *ᵥ x.ofLp ∈ K := fun x hx => Kdef ▸ subset_convexHull ℝ _ ⟨x, hx, rfl⟩
  have one : ∀ l, ∑ m, (Pi.single l 1 : Fin 3 → ℝ) m • p m = p l := fun l => by
    simp [Pi.single_apply, ite_smul]
  have ones : ∀ l, (Pi.single l 1 : Fin 3 → ℝ) i + (Pi.single l 1 : Fin 3 → ℝ) j + (Pi.single l 1 : Fin 3 → ℝ) k = 1 := fun l => by
    rw [← sum3 _ hij hjk hik]; simp
  have memp : ∀ l, p l ∈ S := fun l => by subst hS; fin_cases l <;> simp
  have corner : ∀ l, img ((Pi.single l 1 : Fin 3 → ℝ) j) ((Pi.single l 1 : Fin 3 → ℝ) k) ∈ K := fun l => by
    have := memV _ (memp l)
    rw [← one l, outer, ones] at this
    simpa using this
  have c00 : img 0 0 ∈ K := by
    have := corner i
    rwa [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm] at this
  have c10 : img 1 0 ∈ K := by
    have := corner j
    rwa [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm] at this
  have c01 : img 0 1 ∈ K := by
    have := corner k
    rwa [Pi.single_eq_same, Pi.single_eq_of_ne hjk] at this
  have tri : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y → X + Y ≤ 1 → img X Y ∈ K := fun X Y hX hY hs => by
    have := hK.sum_mem (t := univ) (w := ![1 - X - Y, X, Y]) (z := ![img 0 0, img 1 0, img 0 1])
      (fun n _ => by fin_cases n <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring) (fun n _ => by fin_cases n <;> simpa)
    convert this using 1
    funext n
    fin_cases n <;> simp [img, Fin.sum_univ_three] <;> ring
  have tri' : ∀ X Y : ℝ, 0 < X → 0 < Y → X + Y < 1 → img X Y ∈ interior K := fun X Y hX hY hs => by
    let T : Set (Fin 2 → ℝ) := {y | 0 < y 0 + v j ∧ 0 < y 1 + v k ∧ y 0 + v j + (y 1 + v k) < 1}
    have To : IsOpen T :=
      (isOpen_lt continuous_const ((continuous_apply 0).add continuous_const)).inter ((isOpen_lt continuous_const ((continuous_apply 1).add continuous_const)).inter
        (isOpen_lt (((continuous_apply 0).add continuous_const).add ((continuous_apply 1).add continuous_const)) continuous_const))
    have sub : T ⊆ K := fun y ⟨h1, h2, h3⟩ => by
      have e : img (y 0 + v j) (y 1 + v k) = y := by
        funext n; fin_cases n <;> simp [img]
      exact e ▸ tri _ _ h1.le h2.le h3.le
    refine interior_maximal sub To ?_
    refine ⟨?_, ?_, ?_⟩ <;> simp [img] <;> assumption
  -- the outer bump
  have D0 : 0 < -bary q v i i := by simp only [bary]; linarith
  have sv := bary_sum q v i hij hjk hik hv
  have cA : img (bary q v i j) (bary q v i k) ∈ K := by
    have := memV (∑ m, q i m • p m) (by subst hS; exact mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    rwa [outer, ← height_eq q i hij hjk hik] at this
  have good : ∀ X Y : ℝ, Good (bary q v i j) (bary q v i k) (-bary q v i i) X Y → img X Y ∈ interior K := fun X Y h => by
    obtain ⟨α, β, γ, μ, α0, β0, γ0, μ0, sum, hX, hY, -⟩ := weights hU hW D0 (by linarith) h
    have m : 0 < 1 - μ := by linarith
    have i1 := tri' (β / (1 - μ)) (γ / (1 - μ)) (div_pos β0 m) (div_pos γ0 m) (by rw [← add_div, div_lt_one m]; linarith)
    have := hK.combo_interior_self_mem_interior i1 cA m μ0.le (by ring)
    convert this using 1
    funext n
    fin_cases n <;> simp [img, hX, hY] <;> field_simp <;> ring
  -- the bump of the copy
  have c' : ∀ l, (v' ∘ π.symm) (π l) = v' l := fun l => by simp
  have U0' : 0 < bary q (v' ∘ π.symm) (π i) (π j) := by
    have := lt_of_view F (v := v' ∘ π.symm) (a := π j) (l := π i) (by rwa [c'])
    simp only [bary, c'] at this ⊢; linarith
  have W0' : 0 < bary q (v' ∘ π.symm) (π i) (π k) := by
    have := lt_of_view F (v := v' ∘ π.symm) (a := π k) (l := π i) (by rwa [c'])
    simp only [bary, c'] at this ⊢; linarith
  have D0' : 0 < -bary q (v' ∘ π.symm) (π i) (π i) := by
    simp only [bary, c']; linarith
  have hsum' : (v' ∘ π.symm) (π i) + (v' ∘ π.symm) (π j) + (v' ∘ π.symm) (π k) = 1 := by simpa only [c'] using hv'
  have sv' := bary_sum q (v' ∘ π.symm) (π i) hij' hjk' hik' hsum'
  have vi' : 0 < v' i := pos_of_mul_pos_right ((F.pos _ _).trans hi') (F.up _).le
  -- the copy
  have c0 : 0 < max a b := a0.trans_le (le_max_left _ _)
  have c1 : max a b < 1 := max_lt a1 b1
  have seg : ∀ X Y c : ℝ, img (c * X) (c * Y) = img 0 0 + c • (img X Y - img 0 0) := fun X Y c => by
    funext n; fin_cases n <;> simp [img] <;> ring
  have inner : ∀ x ∈ S, Q *ᵥ x.ofLp + bv ∈ interior K ∨ ∃ y ∈ K, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ Q *ᵥ x.ofLp + bv = img 0 0 + c • (y - img 0 0) := by
    intro x hx
    rw [hS] at hx
    have axis : ∀ l, Q *ᵥ (p l).ofLp + bv ∈ interior K ∨ ∃ y ∈ K, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ Q *ᵥ (p l).ofLp + bv = img 0 0 + c • (y - img 0 0) := by
      intro l
      right
      obtain ⟨m, rfl⟩ := π.surjective l
      have e : ∀ n, (Pi.single (π m) 1 : Fin 3 → ℝ) (π n) = (Pi.single m 1 : Fin 3 → ℝ) n := fun n => by
        simp [Pi.single_apply, π.injective.eq_iff]
      rw [← one (π m), copy]
      simp only [e, ones, sub_self, zero_mul, sub_zero]
      have cases : m = i ∨ m = j ∨ m = k := by
        clear * - hij hjk hik
        revert i j k m; decide
      rcases cases with rfl | rfl | rfl
      · refine ⟨_, c00, 0, le_rfl, zero_lt_one, ?_⟩
        rw [Pi.single_eq_of_ne hij.symm, Pi.single_eq_of_ne hik.symm]; simp
      · refine ⟨_, c10, a, a0.le, a1, ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk.symm, ← seg]; simp
      · refine ⟨_, c01, b, b0.le, b1, ?_⟩
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hjk, ← seg]; simp
    rcases mem_union.1 hx with h | h
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl
      rotate_left
      exacts [axis 0, axis 1, axis 2, by
        right
        rw [copy]
        have ts : t (π i) + t (π j) + t (π k) = ∑ l, t l := by
          rw [← sum3 (fun m => t (π m)) hij hjk hik, Equiv.sum_comp π t]
        rw [ts]
        have T : 0 ≤ 1 - ∑ l, t l := by linarith
        obtain ⟨X, hX⟩ : ∃ X, X = t (π j) - (∑ l, t l - 1) * v' j := ⟨_, rfl⟩
        obtain ⟨Y, hY⟩ : ∃ Y, Y = t (π k) - (∑ l, t l - 1) * v' k := ⟨_, rfl⟩
        rw [← hX, ← hY]
        have X0 : 0 ≤ X := by
          have e : X = t (π j) + (1 - ∑ l, t l) * v' j := by rw [hX]; ring
          rw [e]; exact add_nonneg (t0 _) (mul_nonneg T vj')
        have Y0 : 0 ≤ Y := by
          have e : Y = t (π k) + (1 - ∑ l, t l) * v' k := by rw [hY]; ring
          rw [e]; exact add_nonneg (t0 _) (mul_nonneg T vk')
        have XY : X + Y ≤ 1 := by
          have e : 1 - (X + Y) = t (π i) + (1 - ∑ l, t l) * v' i := by
            rw [hX, hY]; linear_combination (-1) * ts - (1 - ∑ l, t l) * hv'
          linarith [t0 (π i), mul_nonneg T vi'.le]
        have le : ∀ c z : ℝ, c ≤ max a b → 0 ≤ z → c * z / max a b ≤ z := fun c z hc hz => by
          rw [div_le_iff₀ c0, mul_comm z]; exact mul_le_mul_of_nonneg_right hc hz
        refine ⟨img (a * X / max a b) (b * Y / max a b), tri _ _ (div_nonneg (mul_nonneg a0.le X0) c0.le) (div_nonneg (mul_nonneg b0.le Y0) c0.le)
          ((add_le_add (le a X (le_max_left _ _) X0) (le b Y (le_max_right _ _) Y0)).trans XY), max a b, c0.le, c1, ?_⟩
        rw [← seg _ _ (max a b), mul_div_cancel₀ _ c0.ne', mul_div_cancel₀ _ c0.ne']]
    · obtain ⟨n, -, rfl⟩ := mem_image.1 h
      left
      rw [copy, ← height_eq q n hij' hjk' hik']
      have e : ∀ m, q n (π m) - height q n * v' m = bary q (v' ∘ π.symm) n (π m) := fun m => by simp only [bary, c']
      rw [e, e]
      refine good _ _ ?_
      by_cases hn : n = π i
      · subst hn
        have E : bary q (v' ∘ π.symm) (π i) (π j) + bary q (v' ∘ π.symm) (π i) (π k) - 1 = -bary q (v' ∘ π.symm) (π i) (π i) := by linarith
        have eD : -bary q v i i = bary q v i j + bary q v i k - 1 := by linarith
        refine ⟨mul_pos a0 U0', mul_pos b0 W0', ?_, ?_⟩
        · rw [eD]; linear_combination s1
        · rw [eD]; linear_combination s2
      · exact good_scaled hU hW D0 (by linarith) U0' W0' D0' (by linarith) a0 a1 b0 b1 s1 s2
          (good_row' F hij' hjk' hik' hsum' (by rwa [c']) (by rwa [c']) (by rwa [c']) (by rwa [c']) (by rwa [c']) hn)
  have hint : (interior K).Nonempty := ⟨_, tri' (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)⟩
  subst Kdef
  exact isRupert_of_two_screens S P Q gram bv (img 0 0) c00 hint inner

end TwoViews

namespace MinimalityExtra

open TwoViews TwoBumps

/-- `RightAngledSolidIsRupertByTwoViewsWithTheSameApexAngle` is true. -/
theorem rightAngledSolidIsRupertByTwoViewsWithTheSameApexAngle : RightAngledSolidIsRupertByTwoViewsWithTheSameApexAngle := by
  intro p q L π i j k hij hjk hik hL hp x hx hf hs R v v' w a b hR hw hv hv' vj vk hi hU hW hi' hj' hk' a0 a1 b0 b1 G11 G12 G22 U W U' W' s1 s2 t t0 t1
  obtain rfl : R = height q := funext hR
  have F := faces_of_type hx hf hs
  have c : ∀ l, (v' ∘ π.symm) (π l) = v' l := fun l => by simp
  refine isRupert_of_two_views (v := v) (v' := v') (π := π) hij hjk hik hL hp F hw hv hv' vj vk hi (sub_pos.2 hU) (sub_pos.2 hW) hi' hj' hk' a0 a1 b0 b1 G11 G12 G22 ?_ ?_ t0 t1
  · simp only [bary, c]; exact s1
  · simp only [bary, c]; exact s2

end MinimalityExtra

namespace TwoViewsExample

open scoped RealInnerProductSpace
open Finset TwoBumps.Example

/-- The lengths. -/
noncomputable def L : Fin 3 → ℝ := ![1 / 3, 1, 1 / 4]
noncomputable def pt (l : Fin 3) : ℝ³ := EuclideanSpace.single l (L l)
noncomputable def y : Fin 7 → ℝ³ := ![pt 0, pt 1, pt 2, ∑ m, q 0 m • pt m, ∑ m, q 1 m • pt m, ∑ m, q 2 m • pt m, 0]

theorem L0 (l : Fin 3) : L l ≠ 0 := by
  fin_cases l <;> norm_num [L]

theorem hpt (a b : Fin 3) : ⟪pt a, pt b⟫ = if a = b then L a ^ 2 else 0 := by
  simp only [pt, EuclideanSpace.inner_single_left, PiLp.single_apply]
  split_ifs with h
  · subst h; simp [sq]
  · simp

theorem normal_y (n : Fin 3 → ℝ) (r : Fin 7) : ⟪WithLp.toLp 2 (fun l => n l / L l), y r⟫ = n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 := by
  have h : ∀ l, ⟪WithLp.toLp 2 (fun l => n l / L l), pt l⟫ = n l := fun l => by
    have := L0 l
    simp only [pt, EuclideanSpace.inner_single_right, conj_trivial]
    field_simp
  fin_cases r <;> simp [y, co, h, inner_add_right, real_inner_smul_right, Fin.sum_univ_three] <;> ring

theorem faces : ∀ t ∈ ({{1, 2, 6}, {0, 2, 6}, {0, 1, 6}, {1, 2, 3}, {0, 2, 4}, {0, 1, 5}, {0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∃ m, MinimalityExtra.IsOuterNormal y t m := by
  have check : ∀ (t : Finset (Fin 7)) (n : Fin 3 → ℝ) (H : ℝ), (∀ r ∈ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 = H) → (∀ r ∉ t, n 0 * co r 0 + n 1 * co r 1 + n 2 * co r 2 < H) →
      ∃ m, MinimalityExtra.IsOuterNormal y t m := fun t n H on off =>
    ⟨WithLp.toLp 2 (fun l => n l / L l), fun a ha b => by
      simp only [normal_y]
      exact ⟨fun hb => (on b hb).trans (on a ha).symm, fun hb => (off b hb).trans_eq (on a ha).symm⟩⟩
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine check _ ![-1, 0, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, -1, 0] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![0, 0, -1] 0 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q]
  · refine check _ ![-55 / 31, 1, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, -11 / 6, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1, -11 / 6] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![1, 1 / 6, 1 / 4] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![85 / 338, 1, 55 / 338] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num
  · refine check _ ![85 / 507, 251 / 1014, 1] 1 ?_ ?_ <;> intro r <;> fin_cases r <;> simp [co, q] <;> norm_num

theorem signs : ∀ t ∈ ({{0, 4, 5}, {1, 3, 5}, {2, 3, 4}} : Finset (Finset (Fin 7))), ∀ m, MinimalityExtra.IsOuterNormal y t m → ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), 0 < ⟪m, y i - y 6⟫ := by
  intro t ht m hm i hi
  have x6 : y 6 = 0 := rfl
  have xA : ∀ l : Fin 3, ⟪m, ∑ n, q l n • pt n⟫ = q l 0 * ⟪m, y 0⟫ + q l 1 * ⟪m, y 1⟫ + q l 2 * ⟪m, y 2⟫ := fun l => by
    simp only [Fin.sum_univ_three, inner_add_right, real_inner_smul_right]
    rfl
  have x3 : ⟪m, y 3⟫ = _ := xA 0
  have x4 : ⟪m, y 4⟫ = _ := xA 1
  have x5 : ⟪m, y 5⟫ = _ := xA 2
  simp only [q, Matrix.cons_val] at x3 x4 x5
  rw [x6, sub_zero]
  simp only [mem_insert, mem_singleton] at ht hi
  rcases ht with rfl | rfl | rfl
  · have h4 := (hm 0 (by decide) 4).1 (by decide)
    have h5 := (hm 0 (by decide) 5).1 (by decide)
    have h6 := (hm 0 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 1 (by decide) 3).1 (by decide)
    have h5 := (hm 1 (by decide) 5).1 (by decide)
    have h6 := (hm 1 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith
  · have h3 := (hm 2 (by decide) 3).1 (by decide)
    have h4 := (hm 2 (by decide) 4).1 (by decide)
    have h6 := (hm 2 (by decide) 6).2 (by decide)
    rw [x6, inner_zero_right] at h6
    rcases hi with rfl | rfl | rfl <;> linarith

/-- The hypotheses of the theorem can hold, with three different lengths: the lengths are `1/3`, `1`, `1/4`, the permutation exchanges the first two axes, the views are `(2/5, 0, 3/5)` and `(3/4, 0, 1/4)`,
`a = 1/3`, `b = 4/5`, the tip is the origin, and the rows of `q` are `(31, 80, 75)`, `(75, 30, 80)`, `(80, 75, 30)`, divided by 100. -/
theorem isRupert : IsRupert ({∑ l : Fin 3, (0 : ℝ) • pt l, pt 0, pt 1, pt 2} ∪ univ.image fun l => ∑ m, q l m • pt m) := by
  have s0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
  have s1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
  have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  refine MinimalityExtra.rightAngledSolidIsRupertByTwoViewsWithTheSameApexAngle pt q L (Equiv.swap 0 1) 0 1 2 (by decide) (by decide) (by decide) L0 hpt y rfl faces signs
    (fun l => q l 0 + q l 1 + q l 2 - 1) ![2 / 5, 0, 3 / 5] ![3 / 4, 0, 1 / 4] ![9, 1, 16] (1 / 3) (4 / 5) (fun _ => rfl) (fun l => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_ ?_ (fun _ => 0) (fun _ => le_rfl) (by simp)
  · fin_cases l <;> norm_num [L]
  all_goals try simp only [s0, s1, s2]
  all_goals norm_num [q]

end TwoViewsExample
