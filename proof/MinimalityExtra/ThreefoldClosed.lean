module

public import MinimalityExtra.ThreefoldHexagon

/-!
# Solids with a threefold axis: the limit cases

The boxes of `ThreefoldBoxes` contain the limits `g = 1`, `β = 0` and `s = 1`, where vertices come together or faces become parallel to the axis.
The rows are strict there, too. Here we show that the rows are enough also in these cases.

At a vertex with more than three faces the cone of the normals is a union of cones over three normals. What we need is only that the cones of all labels
together cover the space. This condition does not depend on `g`, and it is closed, so it holds for the limits.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace MinimalityExtra.ThreefoldBoxes

/-- If a linear form is constant on the points of a solid, then it is zero. -/
theorem eq_zero_of_const {V : Finset ℝ³} (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {y : ℝ³} {r : ℝ}
    (h : ∀ v ∈ V, ⟪y, v⟫ = r) : y = 0 := by
  obtain ⟨o, ho⟩ := hi
  have hK : ∀ x ∈ convexHull ℝ (V : Set ℝ³), ⟪y, x⟫ = r := by
    intro x hx
    rw [Finset.mem_convexHull'] at hx
    obtain ⟨a, -, ha1, rfl⟩ := hx
    rw [inner_sum, Finset.sum_congr rfl fun v hv => by rw [inner_smul_right, h v hv], ← Finset.sum_mul, ha1, one_mul]
  have hc : Filter.Tendsto (fun t : ℝ => o + t • y) (nhdsWithin 0 (Set.Ioi 0)) (nhds o) := by
    have : Continuous fun t : ℝ => o + t • y := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := ((hc.eventually (mem_interior_iff_mem_nhds.1 ho)).and self_mem_nhdsWithin).exists
  have h1 := hK _ ht
  rw [inner_add_right, inner_smul_right, hK o (interior_subset ho)] at h1
  have h2 : t * ⟪y, y⟫ = 0 := by linarith
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (ne_of_gt ht0))

/-- In every direction the shadow of a solid contains a triangle. -/
theorem exists_det3_ne_zero {V : Finset ℝ³} (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {u : ℝ³} (hu : u ≠ 0) :
    ∃ a ∈ V, ∃ b ∈ V, ∃ c ∈ V, Minimality.det3 (b - a) (c - a) u ≠ 0 := by
  by_contra hc
  push Not at hc
  have hne : V.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact hi.mono interior_subset
  obtain ⟨a, ha⟩ := hne
  have h1 : ∀ b ∈ V, Minimality.cross (b - a) u = 0 := fun b hb => eq_zero_of_const hi (r := ⟪Minimality.cross (b - a) u, a⟫) fun c hc' => by
    have := hc a ha b hb c hc'
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, RCLike.conj_to_real,
      PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
    linarith
  -- so all points lie on a line in the direction of `u`
  have h2 : ∀ i, u i = 0 := by
    have e : ∀ b ∈ V, b 1 * u 2 - b 2 * u 1 = a 1 * u 2 - a 2 * u 1 ∧ b 2 * u 0 - b 0 * u 2 = a 2 * u 0 - a 0 * u 2 := fun b hb => by
      have e0 := congrArg (fun x : ℝ³ => x 0) (h1 b hb)
      have e1 := congrArg (fun x : ℝ³ => x 1) (h1 b hb)
      simp only [Minimality.cross, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at e0 e1
      constructor <;> linarith
    have z0 := eq_zero_of_const hi (y := !₂[0, u 2, -u 1]) (r := a 1 * u 2 - a 2 * u 1) fun b hb => by
      rw [← (e b hb).1]; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have z1 := eq_zero_of_const hi (y := !₂[-u 2, 0, u 0]) (r := a 2 * u 0 - a 0 * u 2) fun b hb => by
      rw [← (e b hb).2]; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have a1 := congrArg (fun x : ℝ³ => x 1) z0
    have a2 := congrArg (fun x : ℝ³ => x 2) z0
    have a3 := congrArg (fun x : ℝ³ => x 2) z1
    simp at a1 a2 a3
    intro i; fin_cases i <;> simp <;> assumption
  exact hu (by ext i; simpa using h2 i)

theorem three_le_card_of_interior {V : Finset ℝ³} (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) : 3 ≤ V.card := by
  obtain ⟨a, ha, b, hb, c, hc, h⟩ := exists_det3_ne_zero hi (u := !₂[1, 0, 0]) (fun h => by simpa using congrArg (fun x : ℝ³ => x 0) h)
  refine Finset.two_lt_card.2 ⟨a, ha, b, hb, c, hc, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;>
    simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- **The rows are enough, also at vertices with more than three faces.** The points `P v` lie on three planes each. Different labels `v` may give the same point,
and not every `P v` has to be a vertex. The cones over the three normals of the labels cover the space. -/
theorem hasInwardMotion_of_cover {ι κ : Type} [Finite ι] {n : κ → ℝ³} {c : κ → ℝ} {P : ι → ℝ³} {fc : ι → Fin 3 → κ}
    (hle : ∀ f v, ⟪n f, P v⟫ ≤ c f) (hon : ∀ v i, ⟪n (fc v i), P v⟫ = c (fc v i))
    (hcov : ∀ x : ℝ³, ∃ (v : ι) (α : Fin 3 → ℝ), (∀ i, 0 ≤ α i) ∧ x = α 0 • n (fc v 0) + α 1 • n (fc v 1) + α 2 • n (fc v 2))
    {o : ℝ³} (ho : ∀ f, ⟪n f, o⟫ < c f)
    {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hS : convexHull ℝ (V : Set ℝ³) = {x | ∀ f, ⟪n f, x⟫ ≤ c f}) {u ω τ : ℝ³} (hu0 : u ≠ 0) (hu : ∀ f, ⟪n f, u⟫ ≠ 0)
    (h : ∀ v i j, 0 < ⟪n (fc v i), u⟫ → ⟪n (fc v j), u⟫ < 0 →
      ⟪n (fc v i), u⟫ * ⟪n (fc v j), Minimality.cross ω (P v) + τ⟫ - ⟪n (fc v j), u⟫ * ⟪n (fc v i), Minimality.cross ω (P v) + τ⟫ < 0) :
    Minimality.HasInwardMotion V := by
  obtain ⟨a, ha, b, hb, d, hd, hdet⟩ := exists_det3_ne_zero hi hu0
  refine Minimality.EdgeShadow.hasInwardMotion_of_normals (ω := ω) (τ := τ) hu0 ha hb hd hdet ?_
  intro p hp θ hθ hθu hmax
  have hpK : ∀ f, ⟪n f, p⟫ ≤ c f := by
    have : p ∈ convexHull ℝ (V : Set ℝ³) := subset_convexHull ℝ _ hp
    rwa [hS] at this
  -- a linear form that is largest only at `p`
  obtain ⟨y, hy⟩ : ∃ y : ℝ³, ∀ q ∈ V, q ≠ p → ⟪y, q⟫ < ⟪y, p⟫ := by
    have h1 := convexIndependent_set_iff_notMem_convexHull_sdiff.1 hV p hp
    have hf : ((V : Set ℝ³) \ {p}).Finite := V.finite_toSet.sdiff
    obtain ⟨φ, r, h2, h3⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (hf.isClosed_convexHull ℝ) h1
    refine ⟨(InnerProductSpace.toDual ℝ ℝ³).symm φ, fun q hq hqp => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    exact (h2 q (subset_convexHull ℝ _ ⟨hq, hqp⟩)).trans h3
  -- a bound for the coefficients
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ (v : ι) (i : Fin 3), δ ≤ c (fc v i) - ⟪n (fc v i), o⟫ := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun v => (hι.false v).elim⟩
    · obtain ⟨w, hw⟩ := Finite.exists_min fun w : ι × Fin 3 => c (fc w.1 w.2) - ⟪n (fc w.1 w.2), o⟫
      exact ⟨_, sub_pos.2 (ho _), fun v i => hw (v, i)⟩
  set M := (‖θ‖ + ‖y‖) * ‖p - o‖ / δ with hM
  let D : Set ℝ³ := ⋃ v : {v : ι // P v = p},
    (fun α : Fin 3 → ℝ => α 0 • n (fc v 0) + α 1 • n (fc v 1) + α 2 • n (fc v 2)) '' Set.Icc 0 (fun _ => M)
  have hD : IsClosed D := by
    refine (isCompact_iUnion fun v => ?_).isClosed
    exact isCompact_Icc.image (by fun_prop)
  have hmem : ∀ k : ℕ, θ + (1 / ((k : ℝ) + 1)) • y ∈ D := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨v, α, hα, hx⟩ := hcov (θ + ε • y)
    have ev : ∀ z, ⟪θ + ε • y, z⟫ = α 0 * ⟪n (fc v 0), z⟫ + α 1 * ⟪n (fc v 1), z⟫ + α 2 * ⟪n (fc v 2), z⟫ := fun z => by
      rw [hx]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have hlt : ∀ q ∈ V, q ≠ p → ⟪θ + ε • y, q⟫ < ⟪θ + ε • y, p⟫ := fun q hq hqp => by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
      linarith [hmax q hq, mul_lt_mul_of_pos_left (hy q hq hqp) hε0]
    have hge : ⟪θ + ε • y, p⟫ ≤ ⟪θ + ε • y, P v⟫ := by
      rw [ev, ev, hon, hon, hon]
      linarith [mul_le_mul_of_nonneg_left (hpK (fc v 0)) (hα 0), mul_le_mul_of_nonneg_left (hpK (fc v 1)) (hα 1),
        mul_le_mul_of_nonneg_left (hpK (fc v 2)) (hα 2)]
    have hPv : P v = p := by
      have h1 : P v ∈ convexHull ℝ (V : Set ℝ³) := by rw [hS]; exact fun f => hle f v
      rw [Finset.mem_convexHull'] at h1
      obtain ⟨w, hw, hw1, hwx⟩ := h1
      have h2 : ∑ q ∈ V, w q * (⟪θ + ε • y, p⟫ - ⟪θ + ε • y, q⟫) = ⟪θ + ε • y, p⟫ - ⟪θ + ε • y, P v⟫ := by
        rw [← hwx, inner_sum]; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul, inner_smul_right]
      have h3 : ∀ q ∈ V, 0 ≤ w q * (⟪θ + ε • y, p⟫ - ⟪θ + ε • y, q⟫) := fun q hq => by
        by_cases e : q = p
        · simp [e]
        · exact mul_nonneg (hw q hq) (sub_nonneg.2 (hlt q hq e).le)
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm (h2.trans_le (sub_nonpos.2 hge)) (Finset.sum_nonneg h3))
      have h5 : ∀ q ∈ V, q ≠ p → w q = 0 := fun q hq e => (mul_eq_zero.1 (h4 q hq)).resolve_right (sub_pos.2 (hlt q hq e)).ne'
      rw [Finset.sum_eq_single p h5 (fun e => absurd hp e)] at hw1
      rw [← hwx, Finset.sum_eq_single p (fun q hq e => by rw [h5 q hq e, zero_smul]) (fun e => absurd hp e), hw1, one_smul]
    refine Set.mem_iUnion.2 ⟨⟨v, hPv⟩, α, ⟨fun i => hα i, fun i => ?_⟩, hx.symm⟩
    have h1 : ⟪θ + ε • y, p - o⟫ ≤ (‖θ‖ + ‖y‖) * ‖p - o‖ := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      linarith [mul_le_mul_of_nonneg_right hε1 (norm_nonneg y)]
    rw [ev, ← hPv] at h1
    simp only [inner_sub_right, hon] at h1
    rw [hM, le_div_iff₀ hδ0]
    have h2 := fun j => mul_le_mul_of_nonneg_left (hδ v j) (hα j)
    have h3 := fun j => mul_nonneg (hα j) hδ0.le
    rw [hPv] at h1
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [h2 0, h2 1, h2 2, h3 0, h3 1, h3 2]
  have hlim : Filter.Tendsto (fun k : ℕ => θ + (1 / ((k : ℝ) + 1)) • y) Filter.atTop (nhds θ) := by
    simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const y)
  obtain ⟨⟨w, rfl⟩, α, hα, e⟩ := Set.mem_iUnion.1 (hD.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))
  simp only at e
  have h1 := neg_of_rows (p := fun i => ⟪n (fc w i), u⟫) (m := fun i => ⟪n (fc w i), Minimality.cross ω (P w) + τ⟫) (α := α)
    (fun i => hu _) (fun i => hα.1 i) (by rw [← hθu, ← e]; simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]) (by
      by_contra hc
      push Not at hc
      rw [← e, hc 0, hc 1, hc 2] at hθ
      simp at hθ) (h w)
  rw [← e]
  simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real] using h1

/-! ### The cones cover the space -/

/-- The cones over the normals of the ten labels cover the space. The normals do not depend on `g`. -/
def Cover (β s h : ℝ) : Prop := ∀ x : ℝ³, ∃ (v : Fin 10) (α : Fin 3 → ℝ), (∀ i, 0 ≤ α i) ∧
  x = α 0 • normal 1 β 1 s h (faceTable v 0) + α 1 • normal 1 β 1 s h (faceTable v 1) + α 2 • normal 1 β 1 s h (faceTable v 2)

theorem bound_of_mem {g β s h : ℝ} (hh : 0 < h) {x : ℝ³} (hx : x ∈ sevenFaces g β s h) : |x 0| ≤ 2 ∧ |x 1| ≤ 2 ∧ 0 ≤ x 2 ∧ x 2 ≤ h := by
  obtain ⟨h0, h1⟩ := hx
  have a0 := (h1 0).1
  have a1 := (h1 1).1
  have a2 := (h1 2).1
  simp [third, PiLp.inner_apply, Fin.sum_univ_three] at a0 a1 a2
  have hz : 0 ≤ x 2 / h := by positivity
  have h3 : 3 / 2 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hz1 : x 2 / h ≤ 1 := by linarith
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨?_, ?_⟩, h0, (div_le_one hh).1 hz1⟩
  · by_contra hc; nlinarith [mul_pos (sub_pos.2 h3) (show 0 < -2 - x 1 by linarith)]
  · by_contra hc; nlinarith [mul_pos (sub_pos.2 h3) (show 0 < x 1 - 2 by linarith)]

/-- The point in the middle of the axis is at a distance from all faces. -/
theorem slack_axis (g β s : ℝ) {h : ℝ} (hh : 0 < h) (f : Fin 7) :
    ⟪normal g β 1 s h f, (!₂[0, 0, h / 2] : ℝ³)⟫ = if f.1 < 3 then 1 / 2 else if f.1 < 6 then -(β / 2) else -(1 / 2) := by
  rw [normal, inner_nrm']
  fin_cases f <;> simp [cov, mkPar, twice] <;> field_simp

theorem cover_open {β s h : ℝ} (hβ : 0 < β) (hs : 0 ≤ s) (hs1 : s < 1) (hh : 0 < h) (x : ℝ³) :
    ∃ (v : Fin 10) (α : Fin 3 → ℝ), (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ 8 * (2 * |x 0| + 2 * |x 1| + 2 * h * |x 2|)) ∧
      x = α 0 • normal 1 β 1 s h (faceTable v 0) + α 1 • normal 1 β 1 s h (faceTable v 1) + α 2 • normal 1 β 1 s h (faceTable v 2) := by
  have H : Range (1 / 2) β 1 s h := ⟨by norm_num, hβ, one_pos, hs, hs1, by norm_num, hh⟩
  have S := simple H
  obtain ⟨v, hv⟩ := Finite.exists_max fun v => ⟪x, vertex (1 / 2) β 1 s h v⟫
  obtain ⟨α, hα, hx⟩ := S.cone v hv
  refine ⟨v, α, hα, ?_, hx⟩
  set p := vertex (1 / 2) β 1 s h v with hp
  have hpK : p ∈ sevenFaces (1 * (1 / 2)) (1 * β) s h := by rw [sevenFaces_eq H]; exact fun f => S.le f v
  obtain ⟨b0, b1, b2, b3⟩ := bound_of_mem hh hpK
  have h1 : ⟪x, p - !₂[0, 0, h / 2]⟫ ≤ 2 * |x 0| + 2 * |x 1| + 2 * h * |x 2| := by
    have e : ⟪x, p - !₂[0, 0, h / 2]⟫ = x 0 * p 0 + x 1 * p 1 + x 2 * (p 2 - h / 2) := by
      simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have b2' : |p 2 - h / 2| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    have k : ∀ y z B : ℝ, |z| ≤ B → y * z ≤ |y| * B := fun y z B hz =>
      (le_abs_self _).trans ((abs_mul y z).trans_le (mul_le_mul_of_nonneg_left hz (abs_nonneg _)))
    rw [e]
    nlinarith [k (x 0) _ _ b0, k (x 1) _ _ b1, k (x 2) _ _ b2', mul_nonneg hh.le (abs_nonneg (x 2))]
  have hsl : ∀ f : Fin 7, 1 / 8 ≤ con (mkPar (1 / 2) β 1 s) f - ⟪normal (1 / 2) β 1 s h f, (!₂[0, 0, h / 2] : ℝ³)⟫ := fun f => by
    have hq : 1 / 8 ≤ 1 / 2 * (1 - s + s * s) / (2 - s) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (s - 1 / 2)]
    rw [slack_axis _ _ _ hh]
    fin_cases f <;> simp [con, mkPar] <;> norm_num at hq ⊢ <;> linarith
  rw [hx] at h1
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right] at h1
  rw [S.on v 0, S.on v 1, S.on v 2] at h1
  have h2 := fun j => mul_le_mul_of_nonneg_left (hsl (faceTable v j)) (hα j)
  intro i
  rw [← hx] at h1
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith [h2 0, h2 1, h2 2, hα 0, hα 1, hα 2]

theorem continuous_normal (β s h : ℝ) (f : Fin 7) : Continuous fun t : ℝ => normal 1 (β + t) 1 (s * (1 - t)) h f := by
  unfold normal nrm pl
  fin_cases f <;> simp only [cov, mkPar, twice] <;> fun_prop

theorem cover {β s h : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h) : Cover β s h := by
  intro x
  set M := 8 * (2 * |x 0| + 2 * |x 1| + 2 * h * |x 2|) with hM
  let N : ℝ → Fin 7 → ℝ³ := fun t => normal 1 (β + t) 1 (s * (1 - t)) h
  let E : Set (ℝ × ℝ³) := ⋃ v : Fin 10, (fun q : ℝ × (Fin 3 → ℝ) =>
    (q.1, q.2 0 • N q.1 (faceTable v 0) + q.2 1 • N q.1 (faceTable v 1) + q.2 2 • N q.1 (faceTable v 2))) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 (fun _ => M))
  have hN : ∀ f, Continuous fun q : ℝ × (Fin 3 → ℝ) => N q.1 f := fun f => (continuous_normal β s h f).comp continuous_fst
  have hE : IsClosed E := by
    refine (isCompact_iUnion fun v => (isCompact_Icc.prod isCompact_Icc).image ?_).isClosed
    have h0 := hN (faceTable v 0)
    have h1 := hN (faceTable v 1)
    have h2 := hN (faceTable v 2)
    have k : ∀ i : Fin 3, Continuous fun q : ℝ × (Fin 3 → ℝ) => q.2 i := fun i => (continuous_apply i).comp continuous_snd
    exact continuous_fst.prodMk ((((k 0).smul h0).add ((k 1).smul h1)).add ((k 2).smul h2))
  have hmem : ∀ k : ℕ, ((1 / ((k : ℝ) + 1), x) : ℝ × ℝ³) ∈ E := by
    intro k
    set ε : ℝ := 1 / ((k : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨v, α, hα, hαM, hx⟩ := cover_open (β := β + ε) (s := s * (1 - ε)) (by linarith) (mul_nonneg hs (by linarith)) (by nlinarith) hh x
    exact Set.mem_iUnion.2 ⟨v, (ε, α), ⟨⟨hε0.le, hε1⟩, fun i => hα i, fun i => hαM i⟩, Prod.ext rfl hx.symm⟩
  have hlim : Filter.Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1), x) : ℝ × ℝ³)) Filter.atTop (nhds (0, x)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).prodMk_nhds tendsto_const_nhds
  obtain ⟨v, ⟨t, α⟩, ⟨-, hα⟩, e⟩ := Set.mem_iUnion.1 (hE.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem))
  obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 e
  refine ⟨v, α, fun i => hα.1 i, ?_⟩
  simpa [N] using e2.symm

/-! ### The closed range of the parameters -/

/-- The parameters with their limits. -/
structure ClosedRange (a' b' r' s' h' : ℝ) : Prop where
  a : 0 < a'
  b : 0 ≤ b'
  r : 0 < r'
  s : 0 ≤ s'
  s1 : s' ≤ 1
  g : r' * a' ≤ 1
  h : 0 < h'

namespace ClosedRange
variable {a b r s h : ℝ}

theorem facts (H : ClosedRange a b r s h) : 0 < (mkPar a b r s).m ∧ 0 < (mkPar a b r s).q ∧ 0 < (mkPar a b r s).h ∧
    0 ≤ 1 - (mkPar a b r s).g ∧ 0 ≤ (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * s) ∧
    0 ≤ (mkPar a b r s).m * (mkPar a b r s).m - (mkPar a b r s).g * (mkPar a b r s).q ∧ 0 < (mkPar a b r s).g ∧ 0 ≤ (mkPar a b r s).β := by
  obtain ⟨ha, hb, hr, hs, hs1, hg, hh⟩ := H
  have hm : 0 < 2 - s := by linarith
  have hq : 0 < 1 - s + s * s := by nlinarith
  have hg0 := mul_pos hr ha
  simp only [mkPar, Int.cast_ofNat, Int.cast_one]
  refine ⟨hm, hq, by positivity, by linarith, ?_, ?_, hg0, mul_nonneg hr.le hb⟩
  · rcases le_total 0 (1 - 2 * s) with h1 | h1
    · linarith [mul_nonneg hg0.le h1]
    · nlinarith
  · nlinarith

theorem slack_eq (H : ClosedRange a b r s h) (f : Fin 7) (v : Fin 10) :
    let P := mkPar a b r s
    let N := cov P f
    let X := vert P v
    con P f * X.2.2.2 - (N.1 * X.1 + N.2.1 * X.2.1 + N.2.2 * X.2.2.1) / 2 = slack P f v := by
  have hm : 2 - s ≠ 0 := by linarith [H.s1]
  fin_cases f <;> fin_cases v <;> simp [con, slack, cov, vert, mkPar, twice] <;> field_simp <;> ring

theorem vert_pos (H : ClosedRange a b r s h) (v : Fin 10) : 0 < (vert (mkPar a b r s) v).2.2.2 := by
  obtain ⟨hm, hq, -, -, -, -, -, hβ⟩ := H.facts
  fin_cases v <;> simp only [vert, Int.cast_one, zero_lt_one] <;> positivity

theorem slack_nonneg (H : ClosedRange a b r s h) (f : Fin 7) (v : Fin 10) : 0 ≤ slack (mkPar a b r s) f v := by
  obtain ⟨hm, hq, hh, hg, h1, h2, hg0, -⟩ := H.facts
  have hs1 : 0 ≤ 1 - (mkPar a b r s).s := sub_nonneg.2 H.s1
  have hs0 : 0 ≤ (mkPar a b r s).s := H.s
  have ha : 0 < (mkPar a b r s).a := H.a
  have hr : 0 < (mkPar a b r s).ρ := H.r
  replace h1 : 0 ≤ (mkPar a b r s).m + (mkPar a b r s).g * (1 - 2 * (mkPar a b r s).s) := h1
  generalize mkPar a b r s = P at *
  fin_cases f <;> fin_cases v <;> simp [slack] <;> first | done | assumption | positivity | linarith

theorem inner_vertex (H : ClosedRange a b r s h) (f : Fin 7) (v : Fin 10) :
    ⟪normal a b r s h f, vertex a b r s h v⟫ =
      con (mkPar a b r s) f - slack (mkPar a b r s) f v / (vert (mkPar a b r s) v).2.2.2 := by
  have hW := (H.vert_pos v).ne'
  rw [normal, vertex, pt, inner_nrm H.r.ne' H.h.ne', ← H.slack_eq f v]
  field_simp; ring

theorem sevenFaces_eq (H : ClosedRange a b r s h) :
    sevenFaces (r * a) (r * b) s h = {x | ∀ f : Fin 7, ⟪normal a b r s h f, x⟫ ≤ con (mkPar a b r s) f} := by
  have hr := H.r
  have hh := H.h
  have hm : 0 < 2 - s := by linarith [H.s1]
  ext x
  simp only [sevenFaces, Set.mem_ofPred_eq]
  have q0 : ⟪normal a b r s h 0, x⟫ = ⟪third 0, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q1 : ⟪normal a b r s h 1, x⟫ = ⟪third 1, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have q2 : ⟪normal a b r s h 2, x⟫ = ⟪third 2, x⟫ + x 2 / h := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p0 : r * ⟪normal a b r s h 3, x⟫ = ⟪s • third 1 - (1 - s) • third 2, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p1 : r * ⟪normal a b r s h 4, x⟫ = ⟪s • third 2 - (1 - s) • third 0, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have p2 : r * ⟪normal a b r s h 5, x⟫ = ⟪s • third 0 - (1 - s) • third 1, x⟫ - r * b * (x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov, mkPar, twice, third, PiLp.inner_apply, Fin.sum_univ_three]; field_simp; ring
  have t0 : ⟪normal a b r s h 6, x⟫ = -(x 2 / h) := by
    rw [normal, inner_nrm']
    simp [cov]; field_simp
  have hc : ∀ y : ℝ, y ≤ a * (1 - s + s * s) / (2 - s) ↔ r * y ≤ r * a * (1 - s + s * s) / (2 - s) := fun y => by
    rw [show r * a * (1 - s + s * s) / (2 - s) = r * (a * (1 - s + s * s) / (2 - s)) by ring, mul_le_mul_iff_right₀ hr]
  have hz : 0 ≤ x 2 ↔ -(x 2 / h) ≤ 0 := by
    refine ⟨fun h1 => neg_nonpos.2 (div_nonneg h1 hh.le), fun h1 => ?_⟩
    have := mul_nonneg (neg_nonpos.1 h1) hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  have c0 : ∀ f : Fin 7, f.1 < 3 → con (mkPar a b r s) f = 1 := fun f hf => by simp [con, hf]
  have c1 : ∀ f : Fin 7, 3 ≤ f.1 → f.1 < 6 → con (mkPar a b r s) f = a * (1 - s + s * s) / (2 - s) := fun f h1 h2 => by
    simp [con, not_lt.2 h1, h2, mkPar]
  have c2 : con (mkPar a b r s) (6 : Fin 7) = 0 := by simp [con]
  constructor
  · rintro ⟨h1, h2⟩ f
    fin_cases f
    · exact (q0.trans_le (h2 0).1).trans_eq (c0 0 (by decide)).symm
    · exact (q1.trans_le (h2 1).1).trans_eq (c0 1 (by decide)).symm
    · exact (q2.trans_le (h2 2).1).trans_eq (c0 2 (by decide)).symm
    · exact ((hc _).2 (p0.trans_le (h2 0).2)).trans_eq (c1 3 (by decide) (by decide)).symm
    · exact ((hc _).2 (p1.trans_le (h2 1).2)).trans_eq (c1 4 (by decide) (by decide)).symm
    · exact ((hc _).2 (p2.trans_le (h2 2).2)).trans_eq (c1 5 (by decide) (by decide)).symm
    · exact (t0.trans_le (hz.1 h1)).trans_eq c2.symm
  · intro H
    refine ⟨hz.2 (t0.symm.trans_le ((H 6).trans_eq c2)), fun i => ?_⟩
    fin_cases i
    · exact ⟨q0.symm.trans_le ((H 0).trans_eq (c0 0 (by decide))), p0.symm.trans_le ((hc _).1 ((H 3).trans_eq (c1 3 (by decide) (by decide))))⟩
    · exact ⟨q1.symm.trans_le ((H 1).trans_eq (c0 1 (by decide))), p1.symm.trans_le ((hc _).1 ((H 4).trans_eq (c1 4 (by decide) (by decide))))⟩
    · exact ⟨q2.symm.trans_le ((H 2).trans_eq (c0 2 (by decide))), p2.symm.trans_le ((hc _).1 ((H 5).trans_eq (c1 5 (by decide) (by decide))))⟩


/-- The normals for a number `r` are positive multiples of those for `r = 1`. -/
theorem normal_scale (H : ClosedRange a b r s h) (f : Fin 7) : ∃ μ : ℝ, 0 < μ ∧ normal 1 (r * b) 1 s h f = μ • normal a b r s h f := by
  have hr := H.r
  have key : ∀ μ : ℝ, (∀ x : ℝ³, ⟪normal 1 (r * b) 1 s h f, x⟫ = μ * ⟪normal a b r s h f, x⟫) →
      normal 1 (r * b) 1 s h f = μ • normal a b r s h f := fun μ hμ => ext_inner_right ℝ fun x => by
    rw [hμ, inner_smul_left, RCLike.conj_to_real]
  by_cases hf : 3 ≤ f.1 ∧ f.1 < 6
  · refine ⟨r, hr, key r fun x => ?_⟩
    rw [normal, normal, inner_nrm', inner_nrm']
    fin_cases f <;> first | (exfalso; revert hf; decide) | (simp [cov, mkPar, twice]; field_simp)
  · refine ⟨1, one_pos, key 1 fun x => ?_⟩
    rw [normal, normal, inner_nrm', inner_nrm']
    fin_cases f <;> first | (exfalso; revert hf; decide) | (simp [cov, mkPar, twice]; done) | (simp [cov, mkPar, twice]; field_simp)

theorem cover' (H : ClosedRange a b r s h) (x : ℝ³) : ∃ (v : Fin 10) (α : Fin 3 → ℝ), (∀ i, 0 ≤ α i) ∧
    x = α 0 • normal a b r s h (faceTable v 0) + α 1 • normal a b r s h (faceTable v 1) + α 2 • normal a b r s h (faceTable v 2) := by
  obtain ⟨v, α, hα, hx⟩ := cover (mul_nonneg H.r.le H.b) H.s H.s1 H.h x
  choose μ hμ e using H.normal_scale
  refine ⟨v, fun i => α i * μ (faceTable v i), fun i => mul_nonneg (hα i) (hμ _).le, ?_⟩
  simpa only [e, smul_smul] using hx

/-- The rows of a witness give a strictly inward motion, also at the limits. -/
theorem hasInwardMotion_of_free (H : ClosedRange a b r s h) {l : ℝ} (hl : r * r * l = h * h * (1 - l)) {W : Wit ℝ} {fr : ℕ → Bool}
    (hF : Free (mkPar a b r s) l W fr) {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³))
    (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces (r * a) (r * b) s h) : Minimality.HasInwardMotion V := by
  have hw : ∀ f : Fin 7, ⟪normal a b r s h f, pl r h W.u₀ W.u₁ W.u₂⟫ = wall (mkPar a b r s) W f / 2 := fun f => by
    rw [normal, inner_nrm H.r.ne' H.h.ne', wall]
  have hm : ∀ (f : Fin 7) (v : Fin 10), ⟪normal a b r s h f, Minimality.cross (turn r h l W) (vertex a b r s h v) + pl r h W.t₀ W.t₁ W.t₂⟫ =
      pair (cov (mkPar a b r s) f) (vel l W (vert (mkPar a b r s) v)) / (4 * (vert (mkPar a b r s) v).2.2.2) := fun f v => by
    have hX := (H.vert_pos v).ne'
    rw [normal, vertex, velocity H.r.ne' H.h.ne' hl W _ hX, inner_nrm H.r.ne' H.h.ne', pair]
    field_simp; ring
  have hon : ∀ (v : Fin 10) (i : Fin 3), OnFace (faceTable v i) v := by decide
  have hu : ∀ f : Fin 7, ⟪normal a b r s h f, pl r h W.u₀ W.u₁ W.u₂⟫ ≠ 0 := fun f => by
    have h1 := hF.1 f f.2
    rw [hw]
    split at h1
    · exact (half_pos h1).ne'
    · exact (div_neg_of_neg_of_pos h1 two_pos).ne
  have ho : ∀ f : Fin 7, ⟪normal a b r s h f, (!₂[0, 0, h / 2] : ℝ³)⟫ < con (mkPar a b r s) f := fun f => by
    have hh := H.h
    have hb := H.b
    have hq : 0 < a * (1 - s + s * s) / (2 - s) :=
      div_pos (mul_pos H.a (by nlinarith [sq_nonneg (s - 1 / 2)])) (by linarith [H.s1])
    rw [normal, inner_nrm']
    have e : ∀ y : ℝ, 1 / h * (y / 2 * (h / 2)) = y / 4 := fun y => by field_simp; ring
    fin_cases f <;> simp only [cov, mkPar, twice, con, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      add_zero, zero_add, e] <;> norm_num
    all_goals exact lt_of_le_of_lt (by linarith) hq
  refine hasInwardMotion_of_cover (n := normal a b r s h) (c := fun f => con (mkPar a b r s) f) (P := vertex a b r s h) (fc := faceTable)
    (fun f v => ?_) (fun v i => ?_) H.cover' ho hV hi (hS.trans H.sevenFaces_eq) (u := pl r h W.u₀ W.u₁ W.u₂) (ω := turn r h l W)
    (τ := pl r h W.t₀ W.t₁ W.t₂) (fun e => hu 0 (by rw [e, inner_zero_right])) hu fun v i j hi hj => ?_
  · rw [H.inner_vertex]; exact sub_le_self _ (div_nonneg (H.slack_nonneg f v) (H.vert_pos v).le)
  · rw [H.inner_vertex, slack_zero _ _ v (hon v i), zero_div, sub_zero]
  · rw [hw] at hi hj
    have ti : fr (faceTable v i) = true := by
      by_contra hc
      have h1 := hF.1 (faceTable v i) (Fin.is_lt _)
      simp only [hc] at h1
      simp only [ite_false] at h1; linarith
    have tj : fr (faceTable v j) = false := by
      by_contra hc
      have h1 := hF.1 (faceTable v j) (Fin.is_lt _)
      simp only [Bool.not_eq_false] at hc
      simp only [hc, ite_true] at h1; linarith
    have h1 := hF.2 v v.2 _ _ (hon v i) (hon v j) ti tj
    rw [hw, hw, hm, hm]
    have hX := H.vert_pos v
    have h2 : ∀ p q x y z : ℝ, z ≠ 0 → p / 2 * (y / (4 * z)) - q / 2 * (x / (4 * z)) = (p * y - q * x) / (8 * z) := by
      intro p q x y z hz; field_simp; ring
    rw [h2 _ _ _ _ _ hX.ne']
    exact div_neg_of_neg_of_pos h1 (by positivity)
end ClosedRange

/-- If the checker accepts the two trees, then the solids with `0 < g ≤ 1`, `0 ≤ s ≤ 1` are locally Rupert, for all `β`. -/
theorem isLocallyRupert_of_check_closed {T₁ T₂ : Tree} (h₁ : check true T₁ (root true) = true) (h₂ : check false T₂ (root false) = true)
    {V : Finset ℝ³} {g β s h : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hh : 0 < h)
    (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hS : convexHull ℝ (V : Set ℝ³) = sevenFaces g β s h) : IsLocallyRupert V := by
  have hs0 : 0 < 1 + s := by linarith
  have hcard := three_le_card_of_interior hi
  rcases lt_or_ge β 0 with hβ | hβ
  · exact isLocallyRupert_of_neg hh hβ hV hcard hS
  rcases lt_or_ge (1 + s) β with hst | hst
  · exact isLocallyRupert_of_steep' hs hh hst hV hcard hS
  have fin : ∀ {a b r l : ℝ} {W : Wit ℝ} {fr : ℕ → Bool}, ClosedRange a b r s h → r * a = g → r * b = β → r * r * l = h * h * (1 - l) →
      Free (mkPar a b r s) l W fr → IsLocallyRupert V := by
    intro a b r l W fr H e1 e2 hl hF
    exact (H.hasInwardMotion_of_free hl hF hV hi (by rw [e1, e2]; exact hS)).isLocallyRupert
  have hc := check_sound (first := true) (g := g) (B' := β / (1 + s)) (s := s) (l := h * h / (1 + h * h)) (by positivity) hs T₁ _
    (mem_root_true hg.le hg1 (by positivity) ((div_le_one hs0).2 hst) hs hs1 (by positivity)
      ((div_le_one (by positivity)).2 (by linarith))) h₁
  rw [div_mul_cancel₀ _ hs0.ne'] at hc
  rcases hc with ⟨-, hsm⟩ | ⟨W, fr, hF⟩
  · set r := g + β with hr
    have hr0 : 0 < r := by linarith
    have hc := check_sound (first := false) (g := r) (B' := β / r) (s := s) (l := h * h / (r * r + h * h)) (by positivity) hs T₂ _
      (mem_root_false hr0.le hsm (by positivity) ((div_le_one hr0).2 (by linarith)) hs hs1 (by positivity)
        ((div_le_one (by positivity)).2 (by nlinarith))) h₂
    rcases hc with ⟨hc, -⟩ | ⟨W, fr, hF⟩
    · exact absurd hc (by decide)
    · have e1 : r * (1 - β / r) = g := by field_simp; linarith
      simp only [par, Bool.false_eq_true, ite_false, Int.cast_one] at hF
      refine fin ⟨?_, by positivity, hr0, hs, hs1, by rw [e1]; exact hg1, hh⟩ e1 (by field_simp) (by field_simp; ring) hF
      exact pos_of_mul_pos_right (by rw [e1]; exact hg) hr0.le
  · simp only [par, ite_true, Int.cast_one, div_mul_cancel₀ _ hs0.ne'] at hF
    exact fin ⟨hg, hβ, one_pos, hs, hs1, by linarith, hh⟩ (one_mul _) (one_mul _) (by field_simp; ring) hF

end MinimalityExtra.ThreefoldBoxes
