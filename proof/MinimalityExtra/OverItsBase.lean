module

public import MinimalityExtra.CappedOctahedron.Statements9
public import MinimalityExtra.PerpendicularChords

/-!
# A capped octahedron goes through its own base triangle

The two propositions are about seven points: a tip `T`, a base `B 0`, `B 1`, `B 2`, and three points `A i` with
`A i - T = ∑ l, q i l • (B l - T)`. This is the type of an octahedron with one capped face, but no face is assumed. The
reason is `PerpendicularChordsAreRupert`: one chord is the side of the base, the other one is the altitude over this side.
-/

@[expose] public section

namespace MinimalityExtra

open scoped RealInnerProductSpace
open Finset

theorem cappedOctahedronGoesThroughItsBase : CappedOctahedronGoesThroughItsBase := by
  intro T B A q hA V hsol a b c hq f hf hperp nu d hnu hb hc hd hnd e₀ E hbox h
  have hTV : T ∈ V := mem_insert_self _ _
  have hBV : ∀ l, B l ∈ V := fun l =>
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem B (mem_univ l)))
  have hull : ∀ v ∈ V, v ∈ convexHull ℝ (V : Set ℝ³) := fun v hv => subset_convexHull ℝ _ (mem_coe.2 hv)
  have hfV : f ∈ convexHull ℝ (V : Set ℝ³) :=
    (convex_convexHull ℝ _).segment_subset (hull _ (hBV b)) (hull _ (hBV c)) hf
  set W := |⟪nu, B a - T⟫| with hW
  have hE0 : 0 ≤ E := by
    have := hbox T hTV
    linarith
  have hW0 : 0 ≤ W := abs_nonneg _
  -- The two chords are not points, so the three indices are different.
  have hH : 0 < ‖B a - f‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h
    nlinarith [mul_nonneg hW0 (norm_nonneg (B c - B b))]
  have hL : 0 < ‖B c - B b‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h
    nlinarith [mul_nonneg hE0 (norm_nonneg (B a - f))]
  have hbc : b ≠ c := by
    rintro rfl
    simp at hL
  obtain ⟨t, -, hft⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, B b + t • (B c - B b) = f := by
    rw [segment_eq_image'] at hf
    exact hf
  have hu : ⟪B c - B b, B c - B b⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hab : a ≠ b := by
    rintro rfl
    have h1 : B a - f = (-t) • (B c - B a) := by rw [← hft]; module
    rw [h1, real_inner_smul_left] at hperp
    have ht : t = 0 := neg_eq_zero.1 ((mul_eq_zero.1 hperp).resolve_right hu)
    rw [h1, ht] at hH
    simp at hH
  have hac : a ≠ c := by
    rintro rfl
    have h1 : B a - f = (1 - t) • (B a - B b) := by rw [← hft]; module
    rw [h1, real_inner_smul_left] at hperp
    have ht : 1 - t = 0 := (mul_eq_zero.1 hperp).resolve_right hu
    rw [h1, ht] at hH
    simp at hH
  have hcover : ∀ l : Fin 3, l = a ∨ l = b ∨ l = c := by
    have : ∀ a b c l : Fin 3, a ≠ b → a ≠ c → b ≠ c → l = a ∨ l = b ∨ l = c := by decide
    exact fun l => this a b c l hab hac hbc
  -- The normal of the face, pointing to the side of `B a`.
  obtain ⟨e, he, hed, heb, hec, hea⟩ : ∃ e : ℝ³, ‖e‖ = 1 ∧ ⟪d, e⟫ = 0 ∧ ⟪e, B b - T⟫ = 0 ∧ ⟪e, B c - T⟫ = 0 ∧
      ⟪e, B a - T⟫ = W := by
    have hdn : ⟪d, nu⟫ = 0 := by rw [real_inner_comm]; exact hnd
    rcases le_total 0 ⟪nu, B a - T⟫ with hs | hs
    · exact ⟨nu, hnu, hdn, hb, hc, by rw [hW, abs_of_nonneg hs]⟩
    · refine ⟨-nu, by rwa [norm_neg], by rw [inner_neg_right, hdn, neg_zero], ?_, ?_, ?_⟩
      · rw [inner_neg_left, hb, neg_zero]
      · rw [inner_neg_left, hc, neg_zero]
      · rw [inner_neg_left, hW, abs_of_nonpos hs]
  have hBe : ∀ l, ⟪e, B l - T⟫ = if l = a then W else 0 := by
    intro l
    split_ifs with hl
    · rw [hl, hea]
    · rcases hcover l with rfl | rfl | rfl
      · exact absurd rfl hl
      · exact heb
      · exact hec
  have hAe : ∀ i, ⟪e, A i - T⟫ = q i a * W := by
    intro i
    rw [hA i, inner_sum]
    simp only [real_inner_smul_right, hBe, mul_ite, mul_zero]
    rw [sum_ite_eq' univ a, ite_eq_left (mem_univ a)]
  have hslab : ∀ v ∈ V, 0 ≤ ⟪e, v - T⟫ ∧ ⟪e, v - T⟫ ≤ W := by
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · simpa using hW0
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨l, -, rfl⟩ := mem_image.1 hv
    · rw [hBe]
      split_ifs <;> simp [hW0]
    · rw [hAe]
      exact ⟨mul_nonneg (hq l).1 hW0, mul_le_of_le_one_left hW0 (hq l).2⟩
  have unit : ∀ x : ℝ³, ‖x‖ = 1 → ⟪x, x⟫ = 1 := fun x hx => by
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  refine isRupert_of_perpendicular_chords V hsol (B b) (B c) f (B a) (hull _ (hBV b)) (hull _ (hBV c)) hfV
    (hull _ (hBV a)) (by rw [real_inner_comm]; exact hperp) d e (unit d hd) (unit e he) hed e₀ ⟪e, T⟫ E W ?_ h
  intro v hv
  have h1 := hslab v hv
  rw [inner_sub_right] at h1
  exact ⟨(hbox v hv).1, (hbox v hv).2, by linarith, by linarith⟩

theorem cappedOctahedronGoesThroughItsBaseAlongTheLongestSide :
    CappedOctahedronGoesThroughItsBaseAlongTheLongestSide := by
  intro T B A q hA V hsol a b c hq hab hac f t hft hperp nu d hnu hb hc hd hnd e₀ E hbox h
  refine cappedOctahedronGoesThroughItsBase T B A q hA hsol a b c hq f ?_ hperp nu d hnu hb hc hd hnd e₀ E hbox h
  have hE0 : 0 ≤ E := by
    have := hbox T (mem_insert_self _ _)
    linarith
  have hL : 0 < ‖B c - B b‖ := by
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h
    nlinarith [mul_nonneg hE0 (norm_nonneg (B a - f))]
  set u := B c - B b with hu
  set w := B a - B b with hw
  have htu : ⟪w, u⟫ = t * ‖u‖ ^ 2 := by
    have h1 : B a - f = w - t • u := by rw [hft, hw]; module
    rw [h1, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hperp
    linarith
  have hac' : ‖w - u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : B a - B c = w - u := by rw [hu, hw]; module
    rw [h1] at hac
    exact pow_le_pow_left₀ (norm_nonneg _) hac 2
  have hab' : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
  rw [norm_sub_sq_real, htu] at hac'
  have hL2 : 0 < ‖u‖ ^ 2 := by positivity
  have ht0 : 0 ≤ t := by
    refine nonneg_of_mul_nonneg_left ?_ hL2
    nlinarith [sq_nonneg ‖w‖]
  have ht1 : t ≤ 1 := by
    -- `⟪w, u⟫ ≤ ‖w‖ ‖u‖ ≤ ‖u‖ ^ 2`
    have h1 := real_inner_le_norm w u
    have h2 : ‖w‖ * ‖u‖ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right hab hL.le
    refine le_of_mul_le_mul_right ?_ hL2
    rw [one_mul, ← htu, sq]
    exact h1.trans h2
  rw [segment_eq_image']
  exact ⟨t, ⟨ht0, ht1⟩, by rw [hft]⟩

/-! An exact example for the hypotheses: a side of length `12` and a tip `1` below the plane of the base. -/

example : ∃ (T : ℝ³) (B A : Fin 3 → ℝ³), IsRupert (insert T (univ.image B ∪ univ.image A)) := by
  let T : ℝ³ := !₂[0, -12 / 5, 0]
  let B : Fin 3 → ℝ³ := ![!₂[0, 1, 1], !₂[-6, 0, 1], !₂[6, 0, 1]]
  let q : Fin 3 → Fin 3 → ℝ := fun i l => if i = l then 1 / 8 else 3 / 8
  let A : Fin 3 → ℝ³ := fun i => T + ∑ l, q i l • (B l - T)
  have hA : ∀ i, A i - T = ∑ l, q i l • (B l - T) := fun i => add_sub_cancel_left _ _
  have hq : ∀ i l, 0 ≤ q i l ∧ q i l ≤ 1 := by
    intro i l
    simp only [q]
    split_ifs <;> norm_num
  refine ⟨T, B, A, ?_⟩
  have hsol : (interior (convexHull ℝ ((insert T (univ.image B ∪ univ.image A) : Finset ℝ³) : Set ℝ³))).Nonempty := by
    rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
    intro y _
    set S : Set ℝ³ := ((insert T (univ.image B ∪ univ.image A) : Finset ℝ³) : Set ℝ³) with hS
    have hT : T ∈ affineSpan ℝ S := subset_affineSpan ℝ _ (mem_coe.2 (mem_insert_self _ _))
    have hB : ∀ l, B l ∈ affineSpan ℝ S := fun l => subset_affineSpan ℝ _
      (mem_coe.2 (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem B (mem_univ l)))))
    set α := y 1 + 12 / 5 - 12 / 5 * y 2 with hα
    set β := (y 2 - α - y 0 / 6) / 2 with hβ
    set γ := (y 2 - α + y 0 / 6) / 2 with hγ
    have h1 := (affineSpan ℝ S).smul_vsub_vadd_mem α (hB 0) hT hT
    have h2 := (affineSpan ℝ S).smul_vsub_vadd_mem β (hB 1) hT h1
    have h3 := (affineSpan ℝ S).smul_vsub_vadd_mem γ (hB 2) hT h2
    convert h3 using 1
    ext k
    fin_cases k <;> simp [T, B, hα, hβ, hγ] <;> ring
  refine cappedOctahedronGoesThroughItsBase T B A q hA hsol 0 1 2 (fun i => hq i 0) !₂[0, 0, 1] ?_ ?_
    !₂[0, -5 / 13, 12 / 13] !₂[0, 12 / 13, 5 / 13] ?_ ?_ ?_ ?_ ?_ (-144 / 65) (229 / 65) ?_ ?_
  · rw [segment_eq_image']
    refine ⟨1 / 2, by norm_num, ?_⟩
    ext k
    fin_cases k <;> simp [B]
    norm_num
  · simp [B, PiLp.inner_apply, Fin.sum_univ_three]
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  · simp [B, T, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · simp [B, T, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num
  · intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · simp [T, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨l, -, rfl⟩ := mem_image.1 hv <;> fin_cases l <;>
      simp [A, q, B, T, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
  · have h1 : ‖B 0 - !₂[0, 0, 1]‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [B]
    have h2 : ‖B 2 - B 1‖ = 12 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_iff_mul_self_eq] <;> simp [B]
      norm_num
    have h3 : ⟪(!₂[0, -5 / 13, 12 / 13] : ℝ³), B 0 - T⟫ = -(5 / 13) := by
      simp [B, T, PiLp.inner_apply, Fin.sum_univ_three]
      norm_num
    rw [h1, h2, h3, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 13)]
    norm_num

end MinimalityExtra
