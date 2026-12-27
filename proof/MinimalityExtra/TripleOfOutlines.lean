module

public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.AnEdgeAndOneMoreView

/-!
# Three or more outlines of a solid, without lengths and angles

* `severalOutlinesWithBalancedTurnsAreLocallyRupert`: Any number of outlines, for all linear images of the solid.
* `middle`, `cycle`: The two simplest cases with three outlines. The case of two outlines is an `example`.
* `aBipyramidWithThreeOutlinesIsLocallyRupert`: A solid that needs three outlines. `faces` is about its type.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.TripleOfOutlines

open _root_.MinimalityExtra.LeverPentagon (S)
open _root_.MinimalityExtra.PairOfOutlines (turn turn_smul turn_map outline_map isOuterNormal)
open _root_.MinimalityExtra.EdgeRow (outline_of_sign)

section Product
variable {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n} {u z : ℝ³}

theorem turn_continuous (i : Fin (k + 3)) : Continuous (turn x r i) := by
  unfold turn det3; fun_prop

/-- One product is nonnegative, for each linear image of the solid. -/
theorem product_nonneg (hr : Function.Injective r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i)))
    (hu : u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z}) : 0 ≤ ⟪A u, A z⟫ := by
  obtain ⟨d, hd⟩ := turn_map x r A
  have c : Continuous A := (A : ℝ³ →ₗ[ℝ] ℝ³).continuous_of_finiteDimensional
  refine (consecutiveCornersOfAnOutline n k _ r hr hL (A z)).2 _ (map_mem_closure c hu fun w hw => ⟨outline_map A hw.1, fun i => ?_⟩)
  change 0 ≤ turn (fun i => A (x i)) r i (A w) * turn (fun i => A (x i)) r i (A z)
  rw [hd, hd]
  calc 0 ≤ d * d * (turn x r i w * turn x r i z) := mul_nonneg (mul_self_nonneg d) (hw.2 i)
    _ = _ := by ring

/-- The product is positive if `u` is a view with the outline `r`. -/
theorem product_pos_of_view (hr : Function.Injective r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i)))
    (hu : u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z}) (ho : HasOutline x u r) (hz : z ≠ 0) : 0 < ⟪A u, A z⟫ := by
  obtain ⟨d, hd⟩ := turn_map x r A
  have h : ∀ i, 0 ≤ turn x r i u * turn x r i z := fun i => by
    have s : {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z} ⊆ {u' | 0 ≤ turn x r i u' * turn x r i z} := fun w hw => hw.2 i
    exact closure_minimal s (isClosed_le continuous_const ((turn_continuous i).mul continuous_const)) hu
  refine (consecutiveCornersOfAnOutline n k _ r hr hL (A z)).1 _ (outline_map A ho) (fun i => ?_) (fun e => hz (A.map_eq_zero_iff.1 e))
  change 0 ≤ turn (fun i => A (x i)) r i (A u) * turn (fun i => A (x i)) r i (A z)
  rw [hd, hd]
  calc 0 ≤ d * d * (turn x r i u * turn x r i z) := mul_nonneg (mul_self_nonneg d) (h i)
    _ = _ := by ring

/-- The product is also positive if no turn is zero at `z`: then `z` can move a little toward `-u`. -/
theorem product_pos_of_turns (hr : Function.Injective r) (A : ℝ³ ≃ₗ[ℝ] ℝ³) (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i)))
    (hu : u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z}) (h0 : u ≠ 0) (hz : ∀ i, turn x r i z ≠ 0) : 0 < ⟪A u, A z⟫ := by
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
  have h := product_nonneg hr A hL (closure_mono s hu)
  have p : 0 < ⟪A u, A u⟫ := real_inner_self_pos.2 fun h => h0 (A.map_eq_zero_iff.1 h)
  rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right] at h
  have := mul_pos e0 p
  linarith

end Product

/-- If the sum of the symmetric matrices `u j * (z j)ᵀ + z j * (u j)ᵀ` is zero, then the sum of the products is zero for each linear image. -/
theorem sum_eq_zero {m : ℕ} {u z : Fin m → ℝ³} (h : ∀ p q, ∑ j, (u j p * z j q + u j q * z j p) = 0) (A : ℝ³ →ₗ[ℝ] ℝ³) : ∑ j, ⟪A (u j), A (z j)⟫ = 0 := by
  have e : ∀ v : ℝ³, v = ∑ p, v p • EuclideanSpace.single p (1 : ℝ) := fun v => by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have e2 : ∀ v w : ℝ³, ⟪A v, A w⟫ = ∑ p, ∑ q, v p * w q * ⟪A (EuclideanSpace.single p 1), A (EuclideanSpace.single q 1)⟫ := fun v w => by
    conv_lhs => rw [e v, e w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have s : ∀ v w : ℝ³, 2 * ⟪A v, A w⟫ = ∑ p, ∑ q, (v p * w q + v q * w p) * ⟪A (EuclideanSpace.single p 1), A (EuclideanSpace.single q 1)⟫ := fun v w => by
    have t : 2 * ⟪A v, A w⟫ = ⟪A v, A w⟫ + ⟪A w, A v⟫ := by linarith [real_inner_comm (A v) (A w)]
    rw [t, e2 v w, e2 w v, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have : 2 * ∑ j, ⟪A (u j), A (z j)⟫ = 0 := by
    rw [Finset.mul_sum]
    simp only [s]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← Finset.sum_mul, h, zero_mul]
  linarith

theorem _root_.MinimalityExtra.severalOutlinesWithBalancedTurnsAreLocallyRupert : SeveralOutlinesWithBalancedTurnsAreLocallyRupert := by
  intro n m x k r u z hr b hu hs h0 A
  by_contra hL
  have h1 : ∀ j ∈ univ, 0 ≤ ⟪A (u j), A (z j)⟫ := fun j _ => product_nonneg (hr j) A hL (hu j)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 (sum_eq_zero hs (A : ℝ³ →ₗ[ℝ] ℝ³))
  obtain ⟨j, ⟨ho, hz⟩ | ⟨hu0, hz⟩⟩ := h0
  · exact (product_pos_of_view (hr j) A hL (hu j) ho hz).ne' (h2 j (mem_univ j))
  · exact (product_pos_of_turns (hr j) A hL (hu j) hu0 hz).ne' (h2 j (mem_univ j))

/-! ### Special cases -/

section Special
variable {n k l m : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 3) → Fin n} {r' : Fin (l + 3) → Fin n} {r'' : Fin (m + 3) → Fin n} {u v w : ℝ³}

/-- `u` is a view with the outline `r`, or a limit of such views, and no turn of `r` at `z` has the wrong sign. -/
def Fits (x : Fin n → ℝ³) (r : Fin (k + 3) → Fin n) (u z : ℝ³) : Prop :=
  u ∈ closure {u' | HasOutline x u' r ∧ ∀ i, 0 ≤ turn x r i u' * turn x r i z}

theorem fits_of_view (h : HasOutline x u r) {z : ℝ³} (hz : ∀ i, 0 ≤ turn x r i u * turn x r i z) : Fits x r u z := subset_closure ⟨h, hz⟩

/-- Three outlines with a balanced triple of products. -/
theorem three {u₁ u₂ u₃ z₁ z₂ z₃ : ℝ³} (hr : Function.Injective r) (hr' : Function.Injective r') (hr'' : Function.Injective r'')
    (h1 : Fits x r u₁ z₁) (h2 : Fits x r' u₂ z₂) (h3 : Fits x r'' u₃ z₃) (ho : HasOutline x u₁ r) (h0 : z₁ ≠ 0)
    (hs : ∀ p q, u₁ p * z₁ q + u₁ q * z₁ p + (u₂ p * z₂ q + u₂ q * z₂ p) + (u₃ p * z₃ q + u₃ q * z₃ p) = 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (x i)) := by
  refine severalOutlinesWithBalancedTurnsAreLocallyRupert n 3 x ![k, l, m] (fun j => match j with | 0 => r | 1 => r' | 2 => r'') ![u₁, u₂, u₃] ![z₁, z₂, z₃]
    (fun j => ?_) (fun j => ?_) (fun p q => ?_) ⟨0, Or.inl ⟨ho, h0⟩⟩ A
  · fin_cases j; exacts [hr, hr', hr'']
  · fin_cases j; exacts [h1, h2, h3]
  · rw [Fin.sum_univ_three]; exact hs p q

/-- **A middle outline.** `u` is a view with the outline `r`, and no turn of `r` at `v + w` has the sign that it has at `u`. At `u`, no turn of the other two outlines has the wrong sign. -/
theorem middle (hr : Function.Injective r) (hr' : Function.Injective r') (hr'' : Function.Injective r'')
    (ho : HasOutline x u r) (h1 : ∀ i, turn x r i u * turn x r i (v + w) ≤ 0) (h0 : v + w ≠ 0)
    (h2 : Fits x r' v u) (h3 : Fits x r'' w u) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  refine three (z₁ := -(v + w)) hr hr' hr'' (fits_of_view ho fun i => ?_) h2 h3 ho (neg_ne_zero.2 h0) (fun p q => ?_) A
  · rw [← neg_one_smul ℝ, turn_smul]; linarith [h1 i]
  · simp only [PiLp.neg_apply, PiLp.add_apply]; ring

/-- **A cycle of three outlines.** At the difference of two of the views, no turn of the third outline has the wrong sign. -/
theorem cycle (hr : Function.Injective r) (hr' : Function.Injective r') (hr'' : Function.Injective r'')
    (ho : HasOutline x u r) (h0 : v ≠ w) (h1 : Fits x r u (v - w)) (h2 : Fits x r' v (w - u)) (h3 : Fits x r'' w (u - v)) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (x i)) :=
  three hr hr' hr'' h1 h2 h3 ho (sub_ne_zero.2 h0) (fun p q => by simp only [PiLp.sub_apply]; ring) A

/-- **Two outlines** are a special case, too. -/
example : TwoOutlinesWithOppositeTurnsAreLocallyRupert := by
  intro n k l x r r' v w hr hr' b b' hv h h0 hw A
  refine severalOutlinesWithBalancedTurnsAreLocallyRupert n 2 x ![k, l] (fun j => match j with | 0 => r | 1 => r') ![v, w] ![w, -v]
    (fun j => ?_) (fun j => ?_) (fun p q => ?_) ⟨0, Or.inl ⟨hv, h0⟩⟩ A
  · fin_cases j; exacts [hr, hr']
  · fin_cases j
    · exact fits_of_view hv h
    · have s : {w' | HasOutline x w' r' ∧ ∀ i, b' i v * b' i w' ≤ 0} ⊆ {w' | HasOutline x w' r' ∧ ∀ i, 0 ≤ turn x r' i w' * turn x r' i (-v)} := by
        refine fun w' hw' => ⟨hw'.1, fun i => ?_⟩
        have h : turn x r' i v * turn x r' i w' ≤ 0 := hw'.2 i
        have e : turn x r' i (-v) = -turn x r' i v := by rw [← neg_one_smul ℝ v, turn_smul, neg_one_mul]
        rw [e]; linarith
      exact closure_mono s hw
  · rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.neg_apply]; ring

end Special

/-! ### The example -/

section Example

theorem outline_u : HasOutline bipyramidWithThreeOutlines !₂[21, 26, -2] ![0, 1, 2, 3, 4] := by
  refine outline_of_sign (σ := 1) (fun e => by simpa using congrArg (fun v : ℝ³ => v 0) e) fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [S, det3, bipyramidWithThreeOutlines] <;> norm_num

theorem outline_v : HasOutline bipyramidWithThreeOutlines !₂[18, -1, -2] ![1, 5, 4, 6] := by
  refine outline_of_sign (σ := 1) (fun e => by simpa using congrArg (fun v : ℝ³ => v 0) e) fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [S, det3, bipyramidWithThreeOutlines] <;> norm_num

theorem outline_w : HasOutline bipyramidWithThreeOutlines !₂[26, -6, 3] ![1, 5, 3, 6] := by
  refine outline_of_sign (σ := 1) (fun e => by simpa using congrArg (fun v : ℝ³ => v 0) e) fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [S, det3, bipyramidWithThreeOutlines] <;> norm_num

theorem _root_.MinimalityExtra.aBipyramidWithThreeOutlinesIsLocallyRupert : ABipyramidWithThreeOutlinesIsLocallyRupert := by
  refine cycle (k := 2) (l := 1) (m := 1) (by decide) (by decide) (by decide) outline_u (fun e => by simpa using congrArg (fun v : ℝ³ => v 0) e)
    (fits_of_view outline_u fun i => ?_) (fits_of_view outline_v fun i => ?_) (fits_of_view outline_w fun i => ?_)
  all_goals fin_cases i <;> simp [turn, det3, bipyramidWithThreeOutlines] <;> norm_num

/-- The solid has the ten faces of a bipyramid over a pentagon. -/
theorem faces : ∀ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {0, 4, 5}, {0, 1, 6}, {1, 2, 6}, {2, 3, 6}, {3, 4, 6}, {0, 4, 6}} : Finset (Finset (Fin 7))),
    ∃ m, IsOuterNormal bipyramidWithThreeOutlines t m := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · refine ⟨!₂[101, 23, -819], isOuterNormal 483 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[-101, 19, -861], isOuterNormal 399 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[-384, 394, 105], isOuterNormal 8274 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[2, 13, 13], isOuterNormal 273 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[414, 436, 231], isOuterNormal 9156 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[25, -23, -21], isOuterNormal 483 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[-25, -19, -63], isOuterNormal 399 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[-372, -394, 231], isOuterNormal 8274 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[-4, -13, 13], isOuterNormal 273 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num
  · refine ⟨!₂[426, -436, 105], isOuterNormal 9156 fun j => ?_⟩
    fin_cases j <;> simp [FacePlane.in3, bipyramidWithThreeOutlines] <;> norm_num

end Example

end MinimalityExtra.TripleOfOutlines
