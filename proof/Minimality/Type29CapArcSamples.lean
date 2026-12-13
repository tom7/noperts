module

public import Minimality.Type29CapArc

@[expose] public section

open Finset

namespace Minimality.H29

noncomputable def arcBreaks (C : Finset ℝ) : Finset ℝ :=
  insert 0 (insert 1 (C.filter fun c => c ∈ Set.Icc (0 : ℝ) 1))

noncomputable def arcMidpoint (B : Finset ℝ) (l : ℝ) : ℝ :=
  if h : (B.filter (l < ·)).Nonempty then (l + (B.filter (l < ·)).min' h) / 2 else l

/-- Test the breakpoints and the midpoint to each breakpoint's successor. -/
noncomputable def capArcSamples (C : Finset ℝ) : Finset ℝ := by
  classical
  exact arcBreaks C ∪ (arcBreaks C).image (arcMidpoint (arcBreaks C))

theorem capArcSamples_card_le (C : Finset ℝ) :
    (capArcSamples C).card ≤ 2 * C.card + 4 := by
  classical
  have hB : (arcBreaks C).card ≤ C.card + 2 := by
    unfold arcBreaks
    have h0 := card_insert_le 0 (insert 1 (C.filter fun c => c ∈ Set.Icc (0 : ℝ) 1))
    have h1 := card_insert_le 1 (C.filter fun c => c ∈ Set.Icc (0 : ℝ) 1)
    have hC := card_filter_le C (fun c => c ∈ Set.Icc (0 : ℝ) 1)
    omega
  unfold capArcSamples
  have hi : ((arcBreaks C).image (arcMidpoint (arcBreaks C))).card ≤ (arcBreaks C).card :=
    card_image_le
  exact (card_union_le _ _).trans (by omega)

theorem capArcSamples_cover (C : Finset ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples C, s ∈ Set.Icc (0 : ℝ) 1 ∧
      (s = t ∨ ∀ z ∈ C, (z < s ∧ z < t) ∨ (s < z ∧ t < z)) := by
  classical
  let B := arcBreaks C
  have h0 : 0 ∈ B := by simp [B, arcBreaks]
  have h1 : 1 ∈ B := by simp [B, arcBreaks]
  have hBI : ∀ b ∈ B, b ∈ Set.Icc (0 : ℝ) 1 := by
    intro b hb
    rcases (show b = 0 ∨ b = 1 ∨ b ∈ C ∧ b ∈ Set.Icc (0 : ℝ) 1 from by
      simpa [B, arcBreaks] using hb) with rfl | rfl | hb
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hb.2
  by_cases htB : t ∈ B
  · exact ⟨t, mem_union_left _ htB, ht, Or.inl rfl⟩
  let L := B.filter (· < t)
  have hL : L.Nonempty := ⟨0, mem_filter.mpr ⟨h0, ht.1.lt_of_ne (fun h => htB (h ▸ h0))⟩⟩
  let l := L.max' hL
  have hl := mem_filter.mp (max'_mem L hL)
  have ht1 : t < 1 := ht.2.lt_of_ne (fun h => htB (h ▸ h1))
  let U := B.filter (l < ·)
  have hU : U.Nonempty := ⟨1, mem_filter.mpr ⟨h1, hl.2.trans ht1⟩⟩
  let u := U.min' hU
  have hu := mem_filter.mp (min'_mem U hU)
  have htu : t < u := by
    by_contra! h
    refine (not_le_of_gt hu.2) (L.le_max' u ?_)
    exact mem_filter.mpr ⟨hu.1, h.lt_of_ne (fun he => htB (he ▸ hu.1))⟩
  let s := (l + u) / 2
  have hls : l < s := by dsimp [s]; linarith only [hu.2]
  have hsu : s < u := by dsimp [s]; linarith only [hu.2]
  have hm : arcMidpoint B l = s := dite_eq_left hU
  refine ⟨s, mem_union_right _ (mem_image.mpr ⟨l, hl.1, hm⟩),
    ⟨(hBI l hl.1).1.trans hls.le, hsu.le.trans (hBI u hu.1).2⟩, Or.inr ?_⟩
  intro z hz
  by_cases hzI : z ∈ Set.Icc (0 : ℝ) 1
  · have hzB : z ∈ B := mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hz, hzI⟩))
    by_cases hzt : z < t
    · exact Or.inl ⟨(L.le_max' z (mem_filter.mpr ⟨hzB, hzt⟩)).trans_lt hls, hzt⟩
    · have hzU : z ∈ U := mem_filter.mpr ⟨hzB, hl.2.trans_le (le_of_not_gt hzt)⟩
      exact Or.inr ⟨hsu.trans_le (U.min'_le z hzU), htu.trans_le (U.min'_le z hzU)⟩
  · simp only [Set.mem_Icc, not_and_or, not_le] at hzI
    exact hzI.elim
      (fun hz0 => Or.inl ⟨hz0.trans_le ((hBI l hl.1).1.trans hls.le), hz0.trans_le ht.1⟩)
      (fun hz1 => Or.inr ⟨(hsu.le.trans (hBI u hu.1).2).trans_lt hz1, ht.2.trans_lt hz1⟩)

/-- The projected orientations of all twenty unordered triples are
represented by at most forty-four sample parameters. -/
theorem capArcOrientationSamples_card_le (x : Fin 6 → ℝ³) (u v : ℝ³) :
    (capArcSamples (capArcCuts x u v)).card ≤ 44 := by
  have h := capArcSamples_card_le (capArcCuts x u v)
  have hc := capArcCuts_card_le x u v
  omega

theorem capArcOrientationSamples_cover (x : Fin 6 → ℝ³) (u v : ℝ³) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples (capArcCuts x u v), s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ i j k : Fin 6, i < j → j < k →
        (0 < capArcOrient x (capArcView u v s) (i,j,k) ↔
          0 < capArcOrient x (capArcView u v t) (i,j,k)) ∧
        (capArcOrient x (capArcView u v s) (i,j,k) < 0 ↔
          capArcOrient x (capArcView u v t) (i,j,k) < 0) := by
  obtain ⟨s, hs, hsI, hcut⟩ := capArcSamples_cover (capArcCuts x u v) ht
  refine ⟨s, hs, hsI, fun i j k hij hjk => ?_⟩
  rcases hcut with rfl | hcut
  · simp
  rcases le_total s t with h | h
  · exact capArcOrient_signStable x u v hij hjk h
      (fun z hz => (hcut z hz).elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  · have hh := capArcOrient_signStable x u v hij hjk h
      (fun z hz => (hcut z hz).elim (fun h => Or.inl h.2) (fun h => Or.inr h.1))
    exact ⟨hh.1.symm, hh.2.symm⟩

/-- Nonconstant rows are cut at their unique zero. Each row is a
pair of intercept and slope. -/
noncomputable def capAffineCuts (R : Finset (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact (R.filter fun r => r.2 ≠ 0).image fun r => -r.1 / r.2

theorem capAffineSamples_card_le (R : Finset (ℝ × ℝ)) :
    (capArcSamples (capAffineCuts R)).card ≤ 2 * R.card + 4 := by
  classical
  have h : (capAffineCuts R).card ≤ R.card :=
    card_image_le.trans (card_filter_le _ _)
  calc
    _ ≤ 2 * (capAffineCuts R).card + 4 := capArcSamples_card_le _
    _ ≤ _ := by omega

/-- The sample set realizes every affine sign pattern on the closed arc,
including equalities at cut points and rows that vanish identically. -/
theorem capAffineSamples_cover (R : Finset (ℝ × ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples (capAffineCuts R), s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ r ∈ R, (0 < r.1 + r.2 * s ↔ 0 < r.1 + r.2 * t) ∧
        (r.1 + r.2 * s < 0 ↔ r.1 + r.2 * t < 0) := by
  classical
  obtain ⟨s, hs, hsI, hst⟩ := capArcSamples_cover (capAffineCuts R) ht
  refine ⟨s, hs, hsI, fun r hr => ?_⟩
  rcases hst with rfl | hst
  · simp
  by_cases hb : r.2 = 0
  · simp [hb]
  let z := -r.1 / r.2
  have hz : z ∈ capAffineCuts R := mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, hb⟩, rfl⟩
  have hroot : z * r.2 = -r.1 := div_mul_cancel₀ _ hb
  have fact (v : ℝ) : r.1 + r.2 * v = (v - z) * r.2 := by linear_combination hroot
  rw [fact s, fact t]
  rcases hst z hz with ⟨hsz, htz⟩ | ⟨hsz, htz⟩
  · simp [mul_neg_iff, sub_pos.mpr hsz, sub_pos.mpr htz,
      (sub_pos.mpr hsz).not_gt, (sub_pos.mpr htz).not_gt]
  · simp [mul_pos_iff, mul_neg_iff, sub_neg.mpr hsz, sub_neg.mpr htz,
      (sub_neg.mpr hsz).not_gt, (sub_neg.mpr htz).not_gt]

end Minimality.H29
