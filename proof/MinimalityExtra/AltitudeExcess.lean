module

public import MinimalityExtra.AcuteBase

/-!
# Locally Rupert, if two coordinates have a sum below one

The solid has the type of the Septopert with all ten faces, and `q i l < 1` for `i ≠ l`. If `q i i + q i j < 1` and a sign condition on one normal holds, then the solid is locally Rupert for all angles and lengths at the tip.

- `locallyRupertForTwoCoordinatesWithSumBelowOne`: the theorem. It combines `altitudeForCoordinatesBelowOneAtAnyMetric` and `piercingNumberAndSideForCoordinatesBelowOne`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace MinimalityExtra.AcuteBase

open TipPiercing Below

theorem _root_.MinimalityExtra.locallyRupertForTwoCoordinatesWithSumBelowOne : LocallyRupertForTwoCoordinatesWithSumBelowOne := by
  intro x q h hq B i j k hij hjk hik hs m hm hg
  by_contra hN
  obtain ⟨n, hn⟩ := h {3, 4, 5} (by decide)
  obtain ⟨t, f, g, H⟩ := exists_solid (nine_of_ten h) hq
  obtain ⟨p, hp⟩ : ∃ p, p = fun l => ![x 0, x 1, x 2] l - x 6 := ⟨_, rfl⟩
  have e' : ∀ l, ![x 0, x 1, x 2] l - x 6 = p l := fun l => by rw [hp]
  have e2 : ∀ l m, ![x 0, x 1, x 2] l - ![x 0, x 1, x 2] m = p l - p m := fun l m => by rw [hp]; exact (sub_sub_sub_cancel_right _ _ _).symm
  have G1 : ⟪p i, p j⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hij hjk hik H hn hN B
  have G2 : ⟪p i, p k⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hik hjk.symm hij H hn hN B
  have G3 : ⟪p j, p k⟫ ≤ 0 := by rw [hp]; exact no_acute_perm hjk hik.symm hij.symm H hn hN B
  have L : ∀ l, 0 < ⟪p l, p l⟫ := fun l => by
    rw [hp]; exact real_inner_self_pos.2 (sub_ne_zero.2 (by fin_cases l <;> exact H.injective.ne (by decide)))
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪p j, p j - p i⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪p i, p i - p j⟫ := ⟨_, rfl⟩
  have α0 : 0 < α := by rw [hα, inner_sub_right, real_inner_comm (p i) (p j)]; linarith only [L j, G1]
  have β0 : 0 < β := by rw [hβ, inner_sub_right]; linarith only [L i, G1]
  -- the piercing number of `x (3 + j)` puts `u` far enough on the side of `p j`
  have N := H.nums
  have R := N.height j
  have P := MinimalityExtra.piercingNumberAndSideForCoordinatesBelowOne x q (fun l => ∑ m, q l m - 1) (fun l => q l l / (∑ m, q l m - 1)) h hq (fun _ => rfl) (fun _ => rfl) B hN j i hij.symm
  have nn : ‖p j - p i‖ ^ 2 = α + β := by
    rw [hα, hβ, ← real_inner_self_eq_norm_sq]; simp only [inner_sub_left, inner_sub_right, real_inner_comm (p i) (p j)]; ring
  simp only [e', e2] at P
  rw [nn, ← hβ, div_mul_eq_mul_div, div_le_iff₀ R, RightAngledTipBounds.sum_three _ hij.symm hik hjk] at P
  have P' : q j j * α ≤ (q j i + q j k - 1) * β := by linarith only [P]
  have s0 : 0 < q j i + q j k - 1 := pos_of_mul_pos_left ((mul_pos (N.pos j j) α0).trans_le P') β0.le
  have b0 : 0 < ⟪m, p j⟫ := by
    obtain ⟨m0, t', f', g', H', hg'⟩ := exists_solid_with (nine_of_ten h) hq j hm
    have d : ⟪g' j, p j⟫ = 1 := by rw [← e']; exact H'.nums.diag j
    rw [hg', real_inner_smul_left] at d
    exact pos_of_mul_pos_right (d ▸ one_pos) (inv_pos.2 m0).le
  obtain ⟨u, hu⟩ : ∃ u, u = α • p i + β • p j := ⟨_, rfl⟩
  have mu : 0 < ⟪m, u⟫ := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    simp only [e', inner_add_right, real_inner_smul_right] at hg
    by_cases a : 0 ≤ ⟪m, p i⟫
    · linarith only [mul_nonneg α0.le a, mul_pos β0 b0]
    · replace hg := hg.resolve_left a
      refine pos_of_mul_pos_right (a := q j i + q j k - 1) ?_ s0.le
      linarith only [mul_pos α0 hg, mul_le_mul_of_nonneg_right P' b0.le]
  have A := MinimalityExtra.altitudeForCoordinatesBelowOneAtAnyMetric x q h hq B hN i j hij u m
    (by rw [hu, hα, hβ]; simp only [e', e2]) hm mu
  -- the two edges have the same height, and the third one is not above the tip
  have same : ⟪p j, u⟫ = ⟪p i, u⟫ := by
    rw [hu]; simp only [inner_add_right, real_inner_smul_right, hα, hβ, inner_sub_right, real_inner_comm (p i) (p j)]; ring
  have hpos : 0 < ⟪p i, u⟫ := by
    have U : 0 < ⟪u, u⟫ := real_inner_self_pos.2 fun z => by rw [z, inner_zero_right] at mu; exact lt_irrefl _ mu
    have e : ⟪u, u⟫ = (α + β) * ⟪p i, u⟫ := by
      nth_rewrite 1 [hu]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, same]; ring
    exact pos_of_mul_pos_right (e ▸ U) (add_pos α0 β0).le
  have low : ⟪p k, u⟫ ≤ 0 := by
    rw [hu, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm (p i) (p k), real_inner_comm (p j) (p k)]
    linarith only [mul_nonneg α0.le (neg_nonneg.2 G2), mul_nonneg β0.le (neg_nonneg.2 G3)]
  have ea : ![x 3, x 4, x 5] i - ![x 0, x 1, x 2] i = q i i • p i + q i j • p j + q i k • p k - p i := by
    rw [← sub_sub_sub_cancel_right (![x 3, x 4, x 5] i) (![x 0, x 1, x 2] i) (x 6), hp]
    exact congrArg (· - (![x 0, x 1, x 2] i - x 6)) (H.perm hij hjk hik).a0
  rw [ea] at A
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, same] at A
  linarith only [A, mul_pos (sub_pos.2 hs) hpos, mul_nonneg (N.pos i k).le (neg_nonneg.2 low)]

/-! ## An example -/

/-- The tip is the origin, the angles at the tip are right angles, and the outer normal of the face `x 1`, `x 3`, `x 5` has a negative product with `x 0`. -/
example : IsLocallyRupert (Finset.univ.image (![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1/8, 11/24, 7/8], !₂[1/2, 1/12, 7/8], !₂[3/4, 11/12, 1/4], !₂[0, 0, 0]] : Fin 7 → ℝ³)) := by
  have h1 : IsOuterNormal ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1/8, 11/24, 7/8], !₂[1/2, 1/12, 7/8], !₂[3/4, 11/12, 1/4], !₂[0, 0, 0]] {1, 3, 5} !₂[-1/10, 1, 19/30] := by
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  refine locallyRupertForTwoCoordinatesWithSumBelowOne _ ![![1/8, 11/24, 7/8], ![1/2, 1/12, 7/8], ![3/4, 11/12, 1/4]] (fun t ht => ?_) (fun i => ?_) (fun i l h => ?_) 0 1 2 (by decide) (by decide) (by decide) (by norm_num) _ h1 (.inr ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨!₂[-1, 0, 0], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, -1, 0], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[0, 0, -1], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · refine ⟨!₂[-8/3, 1, 1], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · refine ⟨!₂[1, -9/2, 1], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · refine ⟨!₂[1, 1, -8/3], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · refine ⟨!₂[1, 3/25, 14/25], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · exact ⟨_, h1⟩
    · refine ⟨!₂[3/14, 3/14, 1], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · refine ⟨!₂[10/21, 10/21, 52/63], fun i hi j => ?_⟩
      fin_cases hi <;> fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · ext k
    fin_cases i <;> fin_cases k <;> simp [Fin.sum_univ_three]
  · fin_cases i <;> fin_cases l <;> first | exact absurd rfl h | (simp; norm_num)
  · simp [PiLp.inner_apply, Fin.sum_univ_three]; norm_num

end MinimalityExtra.AcuteBase
