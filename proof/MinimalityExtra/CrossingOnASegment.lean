module

public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.AnEdgeAndOneMoreView

/-!
# A corner that passes between two others along a segment of views

* `cornerThatPassesBetweenTwoOthersIsLocallyRupert`: The crossing, for one solid.
* `crossing`: A variant with any number of corners. It uses more heights and no turns.
* `sumsOfRowsAreNonnegative`, `crossingFromRowsIsLocallyRupert`: The heights are compared by sums of rows. Then all linear images are locally Rupert.
* `front_diagonal`: In a quadrilateral outline, the ends of the front diagonal are above the ends of the other one. These are rows.
* `aBipyramidWithACrossingIsLocallyRupert`: An example. `faces` is about its type.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.CrossingOnASegment

open _root_.MinimalityExtra.LeverPentagon (S)
open _root_.MinimalityExtra.PentagonOutline (turns_of_outline)
open _root_.MinimalityExtra.PairOfOutlines (turn turn_smul turn_map turn_pos outline_map isOuterNormal)
open _root_.MinimalityExtra.EdgeRow (outline_of_sign locallyRupert_of_near)

/-! ### The crossing -/

/-- The numbers `s` and `d` move linearly. `s` is positive at both ends, and `d` goes from `d₀ ≤ 0` to `d₁ > 0`. At some time, `0 < d < s`. -/
theorem time {s₀ s₁ d₀ d₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hd₀ : d₀ ≤ 0) (hd₁ : 0 < d₁) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < (1 - t) * d₀ + t * d₁ ∧ (1 - t) * d₀ + t * d₁ < (1 - t) * s₀ + t * s₁ := by
  -- `d` has the value `a` at the time `t`
  obtain ⟨a, a0, ad, a1, a2⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ d₁ ∧ a < s₀ ∧ a < s₁ := by
    refine ⟨min d₁ (min s₀ s₁) / 2, ?_, ?_, ?_, ?_⟩
    all_goals have h : 0 < min d₁ (min s₀ s₁) := lt_min hd₁ (lt_min hs₀ hs₁)
    · linarith
    · linarith [min_le_left d₁ (min s₀ s₁)]
    · linarith [min_le_right d₁ (min s₀ s₁), min_le_left s₀ s₁]
    · linarith [min_le_right d₁ (min s₀ s₁), min_le_right s₀ s₁]
  have hd : 0 < d₁ - d₀ := by linarith
  have e : (a - d₀) / (d₁ - d₀) * (d₁ - d₀) = a - d₀ := div_mul_cancel₀ _ hd.ne'
  have t0 : 0 < (a - d₀) / (d₁ - d₀) := div_pos (by linarith) hd
  have t1 : (a - d₀) / (d₁ - d₀) ≤ 1 := (div_le_one hd).2 (by linarith)
  set t := (a - d₀) / (d₁ - d₀)
  have ea : (1 - t) * d₀ + t * d₁ = a := by linear_combination e
  refine ⟨t, t0, t1, by rw [ea]; exact a0, ?_⟩
  rw [ea]
  have h1 := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 a1.le)
  have h2 := mul_pos t0 (sub_pos.2 a2)
  linarith

/-- **An outline with any number of corners.** The corners `r 0, r 1, …, r (k + 1)` are a chain, and the last corner `r (k + 2)` may have any height. The corner `r (i + 1)` of the chain passes between its two neighbors.
Without it, the chain is increasing at both ends of the segment. -/
theorem crossing {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n} {w₀ w₁ : ℝ³} (hr : Function.Injective r)
    (hs : segment ℝ w₀ w₁ ⊆ closure {w | HasOutline x w r}) (i : Fin (k + 3))
    (h : ∀ j : Fin (k + 3), j.val ≤ k → j ≠ i → j ≠ i + 1 → ⟪w₀, x (r j)⟫ ≤ ⟪w₀, x (r (j + 1))⟫ ∧ ⟪w₁, x (r j)⟫ < ⟪w₁, x (r (j + 1))⟫)
    (h₀ : ⟪w₀, x (r i)⟫ < ⟪w₀, x (r (i + 2))⟫) (h₁ : ⟪w₁, x (r i)⟫ < ⟪w₁, x (r (i + 2))⟫)
    (e₀ : ⟪w₀, x (r (i + 2))⟫ ≤ ⟪w₀, x (r (i + 1))⟫) (e₁ : ⟪w₁, x (r (i + 1))⟫ < ⟪w₁, x (r (i + 2))⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨t, t0, t1, a, b⟩ := time (sub_pos.2 h₀) (sub_pos.2 h₁) (sub_nonpos.2 e₀) (sub_pos.2 e₁)
  have e2 : i + 1 + 1 = i + 2 := by rw [add_assoc]; exact congrArg (i + ·) (Fin.ext (Nat.add_mod 1 1 (k + 3)).symm)
  have ht : ∀ v : ℝ³, ⟪(1 - t) • w₀ + t • w₁, v⟫ = (1 - t) * ⟪w₀, v⟫ + t * ⟪w₁, v⟫ := fun v => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have rise : ∀ j : Fin (k + 3), j.val ≤ k → ⟪(1 - t) • w₀ + t • w₁, x (r j)⟫ < ⟪(1 - t) • w₀ + t • w₁, x (r (j + 1))⟫ := fun j hj => by
    simp only [ht]
    by_cases j1 : j = i
    · subst j1; linarith
    by_cases j2 : j = i + 1
    · subst j2; rw [e2]; linarith
    · obtain ⟨p, q⟩ := h j hj j1 j2
      have := mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 p)
      have := mul_pos t0 (sub_pos.2 q)
      linarith
  refine locallyRupert_of_near (k := k + 2) (by omega) hr (hs ⟨1 - t, t, by linarith, t0.le, by ring, rfl⟩) ⟨⟨k + 1, by omega⟩, fun j j1 j2 => .inr (rise j ?_)⟩
  have v1 : j.val ≠ k + 1 := fun e => j1 (Fin.ext e)
  have v2 : j.val ≠ k + 2 := fun e => j2 (Fin.ext (by
    rw [e, Fin.val_add]
    change k + 2 = (k + 1 + 1 % (k + 3)) % (k + 3)
    rw [Nat.mod_eq_of_lt (by omega : 1 < k + 3), Nat.mod_eq_of_lt (by omega)]))
  have := j.2
  omega

/-- **A corner that passes between two others.** At a view next to the crossing, `p < e < q`. If the solid is not locally Rupert, then also `c < b`. -/
theorem _root_.MinimalityExtra.cornerThatPassesBetweenTwoOthersIsLocallyRupert : CornerThatPassesBetweenTwoOthersIsLocallyRupert := by
  intro n x b c p e q w₀ w₁ r a hr hs h₀ e₀ h₁ e₁
  by_contra hL
  obtain ⟨t, t0, t1, a1, a2⟩ := time (sub_pos.2 h₀) (sub_pos.2 h₁) (sub_nonpos.2 e₀) (sub_pos.2 e₁)
  have ht : ∀ v : ℝ³, ⟪(1 - t) • w₀ + t • w₁, v⟫ = (1 - t) * ⟪w₀, v⟫ + t * ⟪w₁, v⟫ := fun v => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have pe : ⟪(1 - t) • w₀ + t • w₁, x p⟫ < ⟪(1 - t) • w₀ + t • w₁, x e⟫ := by simp only [ht]; linarith
  have eq : ⟪(1 - t) • w₀ + t • w₁, x e⟫ < ⟪(1 - t) • w₀ + t • w₁, x q⟫ := by simp only [ht]; linarith
  have near : ∀ y z : ℝ³, ⟪(1 - t) • w₀ + t • w₁, y⟫ < ⟪(1 - t) • w₀ + t • w₁, z⟫ → ∀ᶠ w in 𝓝 ((1 - t) • w₀ + t • w₁), ⟪w, y⟫ < ⟪w, z⟫ :=
    fun y z h => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  obtain ⟨w, ⟨ho, hz⟩, pe, eq⟩ := ((mem_closure_iff_frequently.1 (hs ⟨1 - t, t, by linarith, t0.le, by ring, rfl⟩)).and_eventually ((near _ _ pe).and (near _ _ eq))).exists
  -- the points `b` and `c` are different
  have ne : x b - x c ≠ 0 := by
    intro h
    obtain ⟨m, -, -, h3⟩ := ho.2 1
    have b1 : b ≠ c := fun e => absurd (@hr 0 1 e) (by decide)
    have b2 : b ≠ p := fun e => absurd (@hr 0 2 e) (by decide)
    have := h3 b b1 b2
    change ⟪m, x b - x c⟫ < 0 at this
    rw [h, inner_zero_right] at this
    exact lt_irrefl _ this
  have bc := (consecutiveCornersOfAnOutline n 2 x r hr hL (x b - x c)).1 w ho hz ne
  rw [inner_sub_right, sub_pos] at bc
  refine hL (locallyRupert_of_near (k := 4) (by norm_num) hr (subset_closure ho) ⟨4, fun i i1 i2 => ?_⟩)
  fin_cases i
  exacts [absurd rfl i2, .inl bc, .inr pe, .inr eq, absurd rfl i1]

/-! ### Rows -/

section Rows
variable {n : ℕ} {x : Fin n → ℝ³} {u v w d z : ℝ³}

theorem turn_continuous {k : ℕ} {r : Fin (k + 3) → Fin n} (i : Fin (k + 3)) : Continuous (turn x r i) := by
  unfold turn det3; fun_prop

theorem row_nonneg (h : IsRow x u z) (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i))) : 0 ≤ ⟪A u, A z⟫ := by
  obtain ⟨c, hc, rfl⟩ | ⟨k, r, hr, hu⟩ := h
  · rw [map_smul, real_inner_smul_right]; exact mul_nonneg hc real_inner_self_nonneg
  obtain ⟨d, hd⟩ := turn_map x r A
  have c : Continuous A := (A : ℝ³ →ₗ[ℝ] ℝ³).continuous_of_finiteDimensional
  refine (consecutiveCornersOfAnOutline n k _ r hr hL (A z)).2 _ (map_mem_closure c hu fun w hw => ⟨outline_map A hw.1, fun i => ?_⟩)
  change 0 ≤ turn (fun i => A (x i)) r i (A w) * turn (fun i => A (x i)) r i (A z)
  rw [hd, hd]
  calc 0 ≤ d * d * (turn x r i w * turn x r i z) := mul_nonneg (mul_self_nonneg d) (hw.2 i)
    _ = _ := by ring

theorem row_pos (h : IsStrictRow x u z) (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i))) : 0 < ⟪A u, A z⟫ := by
  obtain ⟨u0, z0, ⟨c, hc, rfl⟩ | ⟨k, r, hr, hu, h⟩⟩ := h
  · rw [map_smul, real_inner_smul_right]
    exact mul_pos (lt_of_le_of_ne hc fun e => z0 (by rw [← e, zero_smul])) (real_inner_self_pos.2 fun h => u0 (A.map_eq_zero_iff.1 h))
  change u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} at hu
  change _ ∨ ∀ i, turn x r i z ≠ 0 at h
  rcases h with ho | hz
  · obtain ⟨d, hd⟩ := turn_map x r A
    have h : ∀ i, 0 ≤ turn x r i u * turn x r i z := fun i =>
      closure_minimal (s := {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z}) (t := {u' | 0 ≤ turn x r i u' * turn x r i z}) (fun w hw => hw.2 i) (isClosed_le continuous_const ((turn_continuous i).mul continuous_const)) hu
    refine (consecutiveCornersOfAnOutline n k _ r hr hL (A z)).1 _ (outline_map A ho) (fun i => ?_) (fun e => z0 (A.map_eq_zero_iff.1 e))
    change 0 ≤ turn (fun i => A (x i)) r i (A u) * turn (fun i => A (x i)) r i (A z)
    rw [hd, hd]
    calc 0 ≤ d * d * (turn x r i u * turn x r i z) := mul_nonneg (mul_self_nonneg d) (h i)
      _ = _ := by ring
  · -- `z` can move a little toward `-u`
    have near : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, 0 < turn x r i z * turn x r i (z - e • u) := by
      refine eventually_all.2 fun i => ?_
      have c : Continuous fun e : ℝ => turn x r i z * turn x r i (z - e • u) := continuous_const.mul ((turn_continuous i).comp (by fun_prop))
      refine (c.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds ?_)
      simpa using mul_self_pos.2 (hz i)
    obtain ⟨e, he, e0⟩ := (near.and self_mem_nhdsWithin).exists
    have e0 : 0 < e := e0
    have s : {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} ⊆ {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i (z - e • u)} := by
      refine fun w hw => ⟨hw.1, fun i => ?_⟩
      refine nonneg_of_mul_nonneg_left (b := turn x r i z * turn x r i z) ?_ (mul_self_pos.2 (hz i))
      calc 0 ≤ (turn x r i w * turn x r i z) * (turn x r i z * turn x r i (z - e • u)) := mul_nonneg (hw.2 i) (he i).le
        _ = _ := by ring
    have h := row_nonneg (.inr ⟨k, r, hr, closure_mono s hu⟩) A hL
    have p : 0 < ⟪A u, A u⟫ := real_inner_self_pos.2 fun h => u0 (A.map_eq_zero_iff.1 h)
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h
    have := mul_pos e0 p
    linarith

/-- A symmetric bilinear form of two vectors, in coordinates. -/
theorem two_mul_inner (A : ℝ³ →ₗ[ℝ] ℝ³) (v w : ℝ³) :
    2 * ⟪A v, A w⟫ = ∑ s, ∑ t, (v s * w t + v t * w s) * ⟪A (EuclideanSpace.single s 1), A (EuclideanSpace.single t 1)⟫ := by
  have e : ∀ v : ℝ³, v = ∑ s, v s • EuclideanSpace.single s (1 : ℝ) := fun v => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have e2 : ∀ v w : ℝ³, ⟪A v, A w⟫ = ∑ s, ∑ t, v s * w t * ⟪A (EuclideanSpace.single s 1), A (EuclideanSpace.single t 1)⟫ := fun v w => by
    conv_lhs => rw [e v, e w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have t : 2 * ⟪A v, A w⟫ = ⟪A v, A w⟫ + ⟪A w, A v⟫ := by linarith [real_inner_comm (A v) (A w)]
  rw [t, e2 v w, e2 w v, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- An identity of symmetric matrices gives an identity of inner products, for each linear image. -/
theorem inner_eq_sum {m : ℕ} {u z : Fin m → ℝ³} (h : ∀ s t, w s * d t + w t * d s = ∑ j, (u j s * z j t + u j t * z j s)) (A : ℝ³ →ₗ[ℝ] ℝ³) :
    ⟪A w, A d⟫ = ∑ j, ⟪A (u j), A (z j)⟫ := by
  have : 2 * ⟪A w, A d⟫ = 2 * ∑ j, ⟪A (u j), A (z j)⟫ := by
    rw [Finset.mul_sum]
    simp only [two_mul_inner, h, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
  linarith

theorem _root_.MinimalityExtra.sumsOfRowsAreNonnegative : SumsOfRowsAreNonnegative := by
  refine fun n x w d A hL => ⟨?_, ?_⟩
  · rintro ⟨m, u, z, h, e⟩
    have := inner_eq_sum e (A : ℝ³ →ₗ[ℝ] ℝ³)
    exact this.symm ▸ Finset.sum_nonneg fun j _ => row_nonneg (h j) A hL
  · rintro ⟨m, u, z, h, ⟨j, hj⟩, e⟩
    have := inner_eq_sum e (A : ℝ³ →ₗ[ℝ] ℝ³)
    exact this.symm ▸ Finset.sum_pos' (fun j _ => row_nonneg (h j) A hL) ⟨j, mem_univ j, row_pos hj A hL⟩

theorem _root_.MinimalityExtra.crossingFromRowsIsLocallyRupert : CrossingFromRowsIsLocallyRupert := by
  intro n x b c p e q w₀ w₁ r a hr hs h₀ e₀ h₁ e₁ A
  by_contra hL
  have strict : ∀ {w i j}, IsStrictSumOfRows x w (x i - x j) → ⟪A w, A (x j)⟫ < ⟪A w, A (x i)⟫ := fun h => by
    have := (sumsOfRowsAreNonnegative n x _ _ A hL).2 h
    rwa [map_sub, inner_sub_right, sub_pos] at this
  have weak : ⟪A w₀, A (x q)⟫ ≤ ⟪A w₀, A (x e)⟫ := by
    have := (sumsOfRowsAreNonnegative n x _ _ A hL).1 e₀
    rwa [map_sub, inner_sub_right, sub_nonneg] at this
  refine hL (cornerThatPassesBetweenTwoOthersIsLocallyRupert n (fun i => A (x i)) b c p e q (A w₀) (A w₁) hr ?_ (strict h₀) weak (strict h₁) (strict e₁))
  rintro _ ⟨s, t, s0, t0, st, rfl⟩
  obtain ⟨d, hd⟩ := turn_map (k := 2) x r A
  have co : Continuous A := (A : ℝ³ →ₗ[ℝ] ℝ³).continuous_of_finiteDimensional
  have := map_mem_closure (t := {w | HasOutline (fun i => A (x i)) w r ∧ ∀ i, 0 ≤ turn (k := 2) (fun i => A (x i)) r i w * turn (k := 2) (fun i => A (x i)) r i (A (x b) - A (x c))})
    co (hs ⟨s, t, s0, t0, st, rfl⟩) fun w hw => ⟨outline_map A hw.1, fun i => by
      rw [← map_sub, hd, hd]
      calc 0 ≤ d * d * (turn (k := 2) x r i w * turn (k := 2) x r i (x b - x c)) := mul_nonneg (mul_self_nonneg d) (hw.2 i)
        _ = _ := by ring⟩
  rwa [map_add, map_smul, map_smul] at this

/-- **The front diagonal of a quadrilateral.** The outline is the quadrilateral `r 0, r 1, r 2, r 3`. The second condition says that the diagonal from `r 0` to `r 2` is in front of the other one. Then the two ends of the front diagonal
are above the two ends of the other diagonal: these four comparisons of heights are rows. -/
theorem front_diagonal {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hu : u ∈ closure {u' | HasOutline x u' r ∧ 0 ≤ det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u' * det3 (x (r 2) - x (r 0)) (x (r 1) - x (r 0)) (x (r 3) - x (r 0))}) :
    ∀ i ∈ ({0, 2} : Finset (Fin 4)), ∀ j ∈ ({1, 3} : Finset (Fin 4)), IsRow x u (x (r i) - x (r j)) := by
  intro i hi j hj
  set V := det3 (x (r 2) - x (r 0)) (x (r 1) - x (r 0)) (x (r 3) - x (r 0)) with hV
  refine .inr ⟨1, r, hr, closure_mono (s := {u' | HasOutline x u' r ∧ 0 ≤ det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u' * V}) (t := {u' | HasOutline x u' r ∧ ∀ l, 0 ≤ turn (k := 1) x r l u' * turn (k := 1) x r l (x (r i) - x (r j))}) (fun u' h => ⟨h.1, fun l => ?_⟩) hu⟩
  obtain ⟨s, hs⟩ := turns_of_outline (k := 3) (by norm_num) hr h.1
  have p := turn_pos (k := 1) hr hs
  have ss : s * s = 1 := by rcases hs.1 with rfl | rfl <;> norm_num
  change 0 ≤ turn (k := 1) x r l u' * turn (k := 1) x r l (x (r i) - x (r j))
  have e0 : det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 0)) u' = turn (k := 1) x r 0 u' := by
    change _ = det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 1)) u'
    simp only [det3, PiLp.sub_apply]; ring
  have h2 := h.2
  rw [e0] at h2
  -- `V` has the sign `s`
  have sV : 0 ≤ s * V := by
    refine nonneg_of_mul_nonneg_right (a := s * turn (k := 1) x r 0 u') ?_ (p 0)
    calc 0 ≤ (s * s) * (turn (k := 1) x r 0 u' * V) := by rw [ss, one_mul]; exact h2
      _ = _ := by ring
  have ez : turn (k := 1) x r l (x (r i) - x (r j)) = 0 ∨ turn (k := 1) x r l (x (r i) - x (r j)) = V := by
    have t0 : ∀ z, turn (k := 1) x r 0 z = det3 (x (r 1) - x (r 0)) (x (r 2) - x (r 1)) z := fun _ => rfl
    have t1 : ∀ z, turn (k := 1) x r 1 z = det3 (x (r 2) - x (r 1)) (x (r 3) - x (r 2)) z := fun _ => rfl
    have t2 : ∀ z, turn (k := 1) x r 2 z = det3 (x (r 3) - x (r 2)) (x (r 0) - x (r 3)) z := fun _ => rfl
    have t3 : ∀ z, turn (k := 1) x r 3 z = det3 (x (r 0) - x (r 3)) (x (r 1) - x (r 0)) z := fun _ => rfl
    have hl : ∀ l : Fin (1 + 3), l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rcases hl l with rfl | rfl | rfl | rfl
    all_goals simp only [t0, t1, t2, t3, hV, det3, PiLp.sub_apply]
    all_goals first | (left; ring1) | (right; ring1)
  rcases ez with e | e <;> rw [e]
  · rw [mul_zero]
  · calc 0 ≤ (s * turn (k := 1) x r l u') * (s * V) := mul_nonneg (p l).le sV
      _ = (s * s) * (turn (k := 1) x r l u' * V) := by ring
      _ = _ := by rw [ss, one_mul]

end Rows

/-! ### Limits of views -/

section Closed
variable {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n} {u v : ℝ³}

/-- All other points are to the left of each side of `r`, or on it. -/
def Weak (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (u : ℝ³) : Prop := ∀ i j, 0 ≤ S x u (r i) (r (i + 1)) j

/-- All other points are strictly to the left of each side of `r`. -/
def Strict (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (v : ℝ³) : Prop := ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < S x v (r i) (r (i + 1)) j

theorem S_comb (s t : ℝ) (i j l : Fin n) : S x (s • u + t • v) i j l = s * S x u i j l + t * S x v i j l := by
  simp only [S, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem strict_ne (hr : Function.Injective r) (h : Strict x r v) : v ≠ 0 := by
  rintro rfl
  have := h 0 (r 2) (hr.ne (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < k + 3)])) (hr.ne (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < k + 3)]))
  simp [S, det3] at this

/-- `u` is a limit of points of `s`, if the points next to `u` toward `v` are in `s`. -/
theorem limit {s : Set ℝ³} (h : ∀ t : ℝ, 0 < t → u + t • v ∈ s) : u ∈ closure s := by
  have c : Filter.Tendsto (fun t : ℝ => u + t • v) (𝓝[>] 0) (𝓝 u) := by
    have : Continuous fun t : ℝ => u + t • v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto c (Filter.mem_of_superset self_mem_nhdsWithin fun t t0 => h t t0)

theorem outline_of_strict (hr : Function.Injective r) (h : Strict x r v) : HasOutline x v r :=
  outline_of_sign (k := k + 2) (σ := 1) (strict_ne hr h) fun i j j1 j2 => by rw [one_mul]; exact h i j j1 j2

/-- If `v` is a view with the outline `r`, then there are views with this outline next to `u`. -/
theorem outline_add (hr : Function.Injective r) (hv : Strict x r v) (hu : Weak x r u) {t : ℝ} (t0 : 0 < t) : HasOutline x (u + t • v) r := by
  refine outline_of_strict hr fun i j j1 j2 => ?_
  have := S_comb (x := x) (u := u) (v := v) 1 t (r i) (r (i + 1)) j
  rw [one_smul, one_mul] at this
  rw [this]
  exact add_pos_of_nonneg_of_pos (hu i j) (mul_pos t0 (hv i j j1 j2))

theorem turn_eq (i : Fin (k + 3)) (z : ℝ³) : turn x r i z = S x z (r i) (r (i + 1)) (r (i + 2)) := by
  simp only [turn, S, det3, PiLp.sub_apply]; ring

/-- `u` is a limit of views with the outline `r`, if the outline is counterclockwise and no turn is negative at `z`. -/
theorem mem (hr : Function.Injective r) (hv : Strict x r v) (hu : Weak x r u) {z : ℝ³} (hz : ∀ i, 0 ≤ turn x r i z) :
    u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} := by
  refine limit (v := v) fun t t0 => ⟨outline_add hr hv hu t0, fun i => mul_nonneg ?_ (hz i)⟩
  have h := turn_pos hr (s := 1) (u := v) ⟨.inl rfl, by rw [one_smul]; exact hv⟩ i
  have e := S_comb (x := x) (u := u) (v := v) 1 t (r i) (r (i + 1)) (r (i + 2))
  rw [one_smul, one_mul, ← turn_eq, ← turn_eq, ← turn_eq] at e
  have h' : 0 ≤ turn x r i v := by linarith
  have hu' : 0 ≤ turn x r i u := by rw [turn_eq]; exact hu i _
  rw [e]
  exact add_nonneg hu' (mul_nonneg t0.le h')

theorem row (hr : Function.Injective r) (hv : Strict x r v) (hu : Weak x r u) {z : ℝ³} (hz : ∀ i, 0 ≤ turn x r i z) : IsRow x u z :=
  .inr ⟨k, r, hr, mem hr hv hu hz⟩

theorem strictRow (hr : Function.Injective r) (hu : Strict x r u) {z : ℝ³} (hz : ∀ i, 0 ≤ turn x r i z) (z0 : z ≠ 0) : IsStrictRow x u z := by
  have h : ∀ i, 0 ≤ turn x r i u * turn x r i z := fun i => by
    have h := turn_pos hr (s := 1) (u := u) ⟨.inl rfl, by rw [one_smul]; exact hu⟩ i
    rw [one_mul] at h
    exact mul_nonneg h.le (hz i)
  exact ⟨strict_ne hr hu, z0, .inr ⟨k, r, hr, subset_closure ⟨outline_of_strict hr hu, h⟩, .inl (outline_of_strict hr hu)⟩⟩

theorem segment_subset (hr : Function.Injective r) (hv : Strict x r v) {w₀ w₁ z : ℝ³} (h₀ : Weak x r w₀) (h₁ : Weak x r w₁) (hz : ∀ i, 0 ≤ turn x r i z) :
    segment ℝ w₀ w₁ ⊆ closure {w | HasOutline x w r ∧ ∀ i, 0 ≤ turn x r i w * turn x r i z} := by
  rintro _ ⟨s, t, s0, t0, -, rfl⟩
  refine mem hr hv (fun i j => ?_) hz
  rw [S_comb]
  exact add_nonneg (mul_nonneg s0 (h₀ i j)) (mul_nonneg t0 (h₁ i j))

end Closed

/-! ### The example

All tests are about integers. -/

section Example

/-- A vector with integer coordinates. -/
noncomputable def int (v : Fin 3 → ℤ) : ℝ³ := !₂[(v 0 : ℝ), (v 1 : ℝ), (v 2 : ℝ)]

/-- The corners of `bipyramidWithACrossing`. -/
def X : Fin 7 → Fin 3 → ℤ := ![![19, -2, 2], ![0, -21, -1], ![-20, -3, 1], ![-16, -2, 17], ![15, -3, 21], ![2, 19, 1], ![-1, -22, 0]]

/-- The area `S` for integers. -/
def SX (u : Fin 3 → ℤ) (i j k : Fin 7) : ℤ :=
  let a := fun s => X j s - X i s
  let b := fun s => X k s - X i s
  a 0 * (b 1 * u 2 - b 2 * u 1) - a 1 * (b 0 * u 2 - b 2 * u 0) + a 2 * (b 0 * u 1 - b 1 * u 0)

theorem corner (i : Fin 7) : bipyramidWithACrossing i = int (X i) := by
  fin_cases i <;> ext s <;> fin_cases s <;> simp [bipyramidWithACrossing, int, X]

theorem int_apply (v : Fin 3 → ℤ) (s : Fin 3) : int v s = v s := by fin_cases s <;> simp [int]

theorem corner_sub (i j : Fin 7) : bipyramidWithACrossing i - bipyramidWithACrossing j = int fun s => X i s - X j s := by
  ext s; rw [PiLp.sub_apply, corner, corner, int_apply, int_apply, int_apply]; push_cast; rfl

theorem S_int (u : Fin 3 → ℤ) (i j k : Fin 7) : S bipyramidWithACrossing (int u) i j k = SX u i j k := by
  simp only [S, corner_sub, det3, int_apply, SX]; push_cast; ring

section
variable {k : ℕ} {r : Fin (k + 3) → Fin 7}

theorem weak_int {u : Fin 3 → ℤ} (h : ∀ i j, 0 ≤ SX u (r i) (r (i + 1)) j) : Weak bipyramidWithACrossing r (int u) := fun i j => by
  rw [S_int]; exact_mod_cast h i j

theorem strict_int {u : Fin 3 → ℤ} (h : ∀ i j, j ≠ r i → j ≠ r (i + 1) → 0 < SX u (r i) (r (i + 1)) j) : Strict bipyramidWithACrossing r (int u) := fun i j j1 j2 => by
  rw [S_int]; exact_mod_cast h i j j1 j2

theorem turn_int {i j : Fin 7} (h : ∀ l, 0 ≤ SX (fun s => X i s - X j s) (r l) (r (l + 1)) (r (l + 2))) (l : Fin (k + 3)) :
    0 ≤ turn bipyramidWithACrossing r l (bipyramidWithACrossing i - bipyramidWithACrossing j) := by
  rw [corner_sub, turn_eq, S_int]; exact_mod_cast h l

end

/-- A multiple of a row is a row. -/
theorem smul_row {n : ℕ} {x : Fin n → ℝ³} {u z : ℝ³} {c : ℝ} (hc : 0 ≤ c) (h : IsRow x u z) : IsRow x u (c • z) := by
  obtain ⟨s, hs, rfl⟩ | ⟨k, r, hr, hu⟩ := h
  · exact .inl ⟨c * s, mul_nonneg hc hs, (mul_smul _ _ _).symm⟩
  refine .inr ⟨k, r, hr, ?_⟩
  change u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} at hu
  change u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i (c • z)}
  have s : {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} ⊆ {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i (c • z)} := fun w hw => ⟨hw.1, fun i => by
    rw [turn_smul]
    calc 0 ≤ c * (turn x r i w * turn x r i z) := mul_nonneg hc (hw.2 i)
      _ = _ := by ring⟩
  exact closure_mono s hu

theorem smul_strictRow {k : ℕ} {r : Fin (k + 3) → Fin 7} {u z : ℝ³} {c : ℝ} (hc : 0 < c) (hr : Function.Injective r) (hu : Strict bipyramidWithACrossing r u)
    (hz : ∀ i, 0 ≤ turn bipyramidWithACrossing r i z) (z0 : z ≠ 0) : IsStrictRow bipyramidWithACrossing u (c • z) :=
  strictRow hr hu (fun i => by rw [turn_smul]; exact mul_nonneg hc.le (hz i)) (smul_ne_zero hc.ne' z0)

/-- A sum of rows with integer factors `c j`, divided by `N`. The vectors `z j` are the differences of the corners `(i j).1` and `(i j).2`. The row `j₀` is strict. -/
theorem sum_int {m k : ℕ} {w : Fin 3 → ℤ} {p q : Fin 7} (N : ℤ) (c : Fin m → ℤ) (u : Fin m → Fin 3 → ℤ) (i : Fin m → Fin 7 × Fin 7) (hN : 0 < N) (hc : ∀ j, 0 < c j)
    (e : ∀ s t, N * (w s * (X p t - X q t) + w t * (X p s - X q s)) = ∑ j, c j * (u j s * (X (i j).1 t - X (i j).2 t) + u j t * (X (i j).1 s - X (i j).2 s)))
    (h : ∀ j, IsRow bipyramidWithACrossing (int (u j)) (bipyramidWithACrossing (i j).1 - bipyramidWithACrossing (i j).2))
    (j₀ : Fin m) {r : Fin (k + 3) → Fin 7} (hr : Function.Injective r) (hu : Strict bipyramidWithACrossing r (int (u j₀)))
    (hz : ∀ l, 0 ≤ turn bipyramidWithACrossing r l (bipyramidWithACrossing (i j₀).1 - bipyramidWithACrossing (i j₀).2)) (z0 : ∃ s, X (i j₀).1 s ≠ X (i j₀).2 s) :
    IsStrictSumOfRows bipyramidWithACrossing (int w) (bipyramidWithACrossing p - bipyramidWithACrossing q) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc' : ∀ j, (0 : ℝ) < c j / N := fun j => div_pos (by exact_mod_cast hc j) hN'
  refine ⟨m, fun j => int (u j), fun j => ((c j : ℝ) / N) • (bipyramidWithACrossing (i j).1 - bipyramidWithACrossing (i j).2), fun j => smul_row (hc' j).le (h j),
    ⟨j₀, smul_strictRow (hc' j₀) hr hu hz fun h0 => ?_⟩, fun s t => ?_⟩
  · obtain ⟨s, hs⟩ := z0
    rw [corner_sub] at h0
    have := congrArg (fun v : ℝ³ => v s) h0
    simp only [int_apply, PiLp.zero_apply] at this
    exact hs (sub_eq_zero.1 (by exact_mod_cast this))
  · have e' : (N : ℝ) * ((w s : ℝ) * (X p t - X q t) + w t * (X p s - X q s)) = ∑ j, (c j : ℝ) * (u j s * (X (i j).1 t - X (i j).2 t) + u j t * (X (i j).1 s - X (i j).2 s)) := by
      exact_mod_cast e s t
    simp only [corner_sub, int_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    refine mul_left_cancel₀ hN'.ne' (e'.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

/-! The rows. `pent` is about the outline `0, 1, 2, 3, 4`, `quad` is `6, 2, 5, 0` and `quad'` is `1, 5, 4, 6`. All are counterclockwise. -/

theorem pent {u : Fin 3 → ℤ} (h : ∀ i j, 0 ≤ SX u ((![0, 1, 2, 3, 4] : Fin (2 + 3) → Fin 7) i) ((![0, 1, 2, 3, 4] : Fin (2 + 3) → Fin 7) (i + 1)) j) :
    IsRow bipyramidWithACrossing (int u) (bipyramidWithACrossing 2 - bipyramidWithACrossing 1) :=
  row (k := 2) (by decide) (strict_int (u := ![0, 1, 0]) (by decide)) (weak_int h) (turn_int (by decide))

theorem quad {u : Fin 3 → ℤ} (h : ∀ i j, 0 ≤ SX u ((![6, 2, 5, 0] : Fin (1 + 3) → Fin 7) i) ((![6, 2, 5, 0] : Fin (1 + 3) → Fin 7) (i + 1)) j) {i j : Fin 7}
    (hi : i = 5 ∨ i = 6) (hj : j = 0 ∨ j = 2) : IsRow bipyramidWithACrossing (int u) (bipyramidWithACrossing i - bipyramidWithACrossing j) := by
  refine row (k := 1) (r := ![6, 2, 5, 0]) (by decide) (strict_int (u := ![0, -1, -7]) (by decide)) (weak_int h) (turn_int ?_)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

theorem quad' {u : Fin 3 → ℤ} (h : ∀ i j, 0 ≤ SX u ((![1, 5, 4, 6] : Fin (1 + 3) → Fin 7) i) ((![1, 5, 4, 6] : Fin (1 + 3) → Fin 7) (i + 1)) j) {i j : Fin 7}
    (hi : i = 1 ∨ i = 4) (hj : j = 5 ∨ j = 6) : IsRow bipyramidWithACrossing (int u) (bipyramidWithACrossing i - bipyramidWithACrossing j) := by
  refine row (k := 1) (r := ![1, 5, 4, 6]) (by decide) (strict_int (u := ![1, 0, 0]) (by decide)) (weak_int h) (turn_int ?_)
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

/-- The corner `5` is lower than `6` at `w₀`. -/
theorem low₀ : IsStrictSumOfRows bipyramidWithACrossing (int ![293, -68, -19]) (bipyramidWithACrossing 6 - bipyramidWithACrossing 5) := by
  refine sum_int (k := 2) (r := ![0, 1, 2, 3, 4]) 204 ![309, 6798, 2530, 46968, 82, 2248] ![![-1, -1, -11], ![0, 0, -1], ![0, 4, -1], ![1, 0, 0], ![1, 11, -1], ![2, 9, -1]]
    ![(6, 0), (6, 2), (2, 1), (1, 5), (2, 1), (2, 1)] (by decide) (by decide) (by decide) (fun j => ?_) 2 (by decide) (strict_int (by decide)) (turn_int (by decide)) (by decide)
  fin_cases j
  exacts [quad (by decide) (by decide) (by decide), quad (by decide) (by decide) (by decide), pent (by decide), quad' (by decide) (by decide) (by decide), pent (by decide), pent (by decide)]

/-- The corner `5` is lower than `6` at `w₁`. -/
theorem low₁ : IsStrictSumOfRows bipyramidWithACrossing (int ![8, -1, -1]) (bipyramidWithACrossing 6 - bipyramidWithACrossing 5) := by
  refine sum_int (k := 2) (r := ![0, 1, 2, 3, 4]) 4266 ![6373, 959, 806, 32097, 3420, 4633] ![![0, 0, -1], ![0, 3, -1], ![1, 0, -7], ![1, 0, 0], ![1, 2, -1], ![10, 0, 1]]
    ![(6, 2), (2, 1), (6, 0), (1, 5), (2, 1), (1, 6)] (by decide) (by decide) (by decide) (fun j => ?_) 1 (by decide) (strict_int (by decide)) (turn_int (by decide)) (by decide)
  fin_cases j
  exacts [quad (by decide) (by decide) (by decide), pent (by decide), quad (by decide) (by decide) (by decide), quad' (by decide) (by decide) (by decide), pent (by decide),
    quad' (by decide) (by decide) (by decide)]

/-- The corner `4` is lower than `6` at `w₁`. -/
theorem passed : IsStrictSumOfRows bipyramidWithACrossing (int ![8, -1, -1]) (bipyramidWithACrossing 6 - bipyramidWithACrossing 4) := by
  refine sum_int (k := 1) (r := ![1, 5, 4, 6]) 47652 ![186318, 16890, 49088, 238986, 42317, 3762] ![![1, 1, 0], ![-1, -1, -8], ![-1, -1, -7], ![0, 0, -1], ![1, 1, -9], ![10, 1, 0]]
    ![(2, 1), (5, 2), (5, 2), (6, 2), (6, 0), (1, 5)] (by decide) (by decide) (by decide) (fun j => ?_) 5 (by decide) (strict_int (by decide)) (turn_int (by decide)) (by decide)
  fin_cases j
  exacts [pent (by decide), quad (by decide) (by decide) (by decide), quad (by decide) (by decide) (by decide), quad (by decide) (by decide) (by decide), quad (by decide) (by decide) (by decide),
    quad' (by decide) (by decide) (by decide)]

/-- The corner `4` is not lower than `6` at `w₀`. This is one row. -/
theorem before : IsSumOfRows bipyramidWithACrossing (int ![293, -68, -19]) (bipyramidWithACrossing 4 - bipyramidWithACrossing 6) :=
  ⟨1, fun _ => int ![293, -68, -19], fun _ => bipyramidWithACrossing 4 - bipyramidWithACrossing 6, fun _ => quad' (by decide) (.inr rfl) (.inr rfl), fun s t => by rw [Fin.sum_univ_one]⟩

theorem _root_.MinimalityExtra.aBipyramidWithACrossingIsLocallyRupert : ABipyramidWithACrossingIsLocallyRupert :=
  crossingFromRowsIsLocallyRupert 7 bipyramidWithACrossing 1 2 5 4 6 (int ![293, -68, -19]) (int ![8, -1, -1]) (by decide)
    (segment_subset (k := 2) (r := ![1, 2, 5, 4, 6]) (by decide) (strict_int (u := ![2, 0, -1]) (by decide)) (weak_int (by decide)) (weak_int (by decide)) (turn_int (by decide)))
    low₀ before low₁ passed

/-- The solid has the ten faces of a bipyramid over a pentagon. -/
theorem faces : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal bipyramidWithACrossing t m := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine ⟨!₂[41, 16, -361], isOuterNormal (25) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-1, 1, -19], isOuterNormal (-2) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-16, 16, 3], isOuterNormal (275) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-68, 568, 669], isOuterNormal (11325) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[398, 327, 101], isOuterNormal (7110) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[1, -1, 0], isOuterNormal (21) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-10, -9, -19], isOuterNormal (208) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-303, -308, 95], isOuterNormal (7079) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[-97, -587, 605], isOuterNormal (13011) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num
  · refine ⟨!₂[191, -194, 30], isOuterNormal (4077) fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithACrossing] <;> norm_num

end Example

end MinimalityExtra.CrossingOnASegment
