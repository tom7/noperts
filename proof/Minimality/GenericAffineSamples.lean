module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Finite test sets for a segment of parameters.  Given finitely many cut points `C`, the cuts in
`[a, b]`, the two ends and one midpoint per gap (at most `2 |C| + 4` values) meet every cell of
`[a, b]` cut at `C`.  Hence a finite family of affine rows `p + q t` realizes on these samples every
sign pattern it has anywhere on `[a, b]`.  Any linearly ordered field; only order and arithmetic are
used (no geometry).  Instances: `Type29.CapArcSamples` (views on a segment). -/

set_option autoImplicit false
open Finset

namespace Minimality.GenericAffineSamples

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The two ends and the cuts between them. -/
def breaks (a b : K) (C : Finset K) : Finset K :=
  insert a (insert b (C.filter fun c => c ∈ Set.Icc a b))

/-- The midpoint from `l` to its successor in `B` (`l` itself if there is none). -/
def midpoint (B : Finset K) (l : K) : K :=
  if h : (B.filter (l < ·)).Nonempty then (l + (B.filter (l < ·)).min' h) / 2 else l

/-- Test the breakpoints and the midpoint to each breakpoint's successor. -/
def samples (a b : K) (C : Finset K) : Finset K :=
  breaks a b C ∪ (breaks a b C).image (midpoint (breaks a b C))

omit [IsStrictOrderedRing K] in
theorem samples_card_le (a b : K) (C : Finset K) :
    (samples a b C).card ≤ 2 * C.card + 4 := by
  have hB : (breaks a b C).card ≤ C.card + 2 := by
    unfold breaks
    have h0 := card_insert_le a (insert b (C.filter fun c => c ∈ Set.Icc a b))
    have h1 := card_insert_le b (C.filter fun c => c ∈ Set.Icc a b)
    have hC := card_filter_le C (fun c => c ∈ Set.Icc a b)
    omega
  unfold samples
  have hi : ((breaks a b C).image (midpoint (breaks a b C))).card ≤ (breaks a b C).card :=
    card_image_le
  exact (card_union_le _ _).trans (by omega)

/-- Every `t` in `[a, b]` is a sample or lies in the same cell (same side of every cut) as one. -/
theorem samples_cover (C : Finset K) {a b t : K} (ht : t ∈ Set.Icc a b) :
    ∃ s ∈ samples a b C, s ∈ Set.Icc a b ∧
      (s = t ∨ ∀ z ∈ C, (z < s ∧ z < t) ∨ (s < z ∧ t < z)) := by
  have hab : a ≤ b := ht.1.trans ht.2
  let B := breaks a b C
  have h0 : a ∈ B := by simp [B, breaks]
  have h1 : b ∈ B := by simp [B, breaks]
  have hBI : ∀ c ∈ B, c ∈ Set.Icc a b := by
    intro c hc
    rcases (show c = a ∨ c = b ∨ c ∈ C ∧ c ∈ Set.Icc a b from by
      simpa [B, breaks] using hc) with rfl | rfl | hc
    · exact ⟨le_rfl, hab⟩
    · exact ⟨hab, le_rfl⟩
    · exact hc.2
  by_cases htB : t ∈ B
  · exact ⟨t, mem_union_left _ htB, ht, Or.inl rfl⟩
  let L := B.filter (· < t)
  have hL : L.Nonempty := ⟨a, mem_filter.mpr ⟨h0, ht.1.lt_of_ne (fun h => htB (h ▸ h0))⟩⟩
  let l := L.max' hL
  have hl := mem_filter.mp (max'_mem L hL)
  have ht1 : t < b := ht.2.lt_of_ne (fun h => htB (h ▸ h1))
  let U := B.filter (l < ·)
  have hU : U.Nonempty := ⟨b, mem_filter.mpr ⟨h1, hl.2.trans ht1⟩⟩
  let u := U.min' hU
  have hu := mem_filter.mp (min'_mem U hU)
  have htu : t < u := by
    by_contra! h
    refine (not_le_of_gt hu.2) (L.le_max' u ?_)
    exact mem_filter.mpr ⟨hu.1, h.lt_of_ne (fun he => htB (he ▸ hu.1))⟩
  let s := (l + u) / 2
  have hls : l < s := left_lt_add_div_two.mpr hu.2
  have hsu : s < u := add_div_two_lt_right.mpr hu.2
  have hm : midpoint B l = s := dite_eq_left hU
  refine ⟨s, mem_union_right _ (mem_image.mpr ⟨l, hl.1, hm⟩),
    ⟨(hBI l hl.1).1.trans hls.le, hsu.le.trans (hBI u hu.1).2⟩, Or.inr ?_⟩
  intro z hz
  by_cases hzI : z ∈ Set.Icc a b
  · have hzB : z ∈ B := mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hz, hzI⟩))
    by_cases hzt : z < t
    · exact Or.inl ⟨(L.le_max' z (mem_filter.mpr ⟨hzB, hzt⟩)).trans_lt hls, hzt⟩
    · have hzU : z ∈ U := mem_filter.mpr ⟨hzB, hl.2.trans_le (le_of_not_gt hzt)⟩
      exact Or.inr ⟨hsu.trans_le (U.min'_le z hzU), htu.trans_le (U.min'_le z hzU)⟩
  · simp only [Set.mem_Icc, not_and_or, not_le] at hzI
    exact hzI.elim
      (fun hz0 => Or.inl ⟨hz0.trans_le ((hBI l hl.1).1.trans hls.le), hz0.trans_le ht.1⟩)
      (fun hz1 => Or.inr ⟨(hsu.le.trans (hBI u hu.1).2).trans_lt hz1, ht.2.trans_lt hz1⟩)

/-- Nonconstant rows are cut at their unique zero. Each row is a
pair of intercept and slope. -/
def affineCuts (R : Finset (K × K)) : Finset K :=
  (R.filter fun r => r.2 ≠ 0).image fun r => -r.1 / r.2

omit [IsStrictOrderedRing K] in
theorem affineSamples_card_le (a b : K) (R : Finset (K × K)) :
    (samples a b (affineCuts R)).card ≤ 2 * R.card + 4 := by
  classical
  have h : (affineCuts R).card ≤ R.card :=
    card_image_le.trans (card_filter_le _ _)
  calc
    _ ≤ 2 * (affineCuts R).card + 4 := samples_card_le _ _ _
    _ ≤ _ := by omega

/-- The sample set realizes every affine sign pattern on the closed arc,
including equalities at cut points and rows that vanish identically. -/
theorem affineSamples_cover (R : Finset (K × K)) {a b t : K}
    (ht : t ∈ Set.Icc a b) :
    ∃ s ∈ samples a b (affineCuts R), s ∈ Set.Icc a b ∧
      ∀ r ∈ R, (0 < r.1 + r.2 * s ↔ 0 < r.1 + r.2 * t) ∧
        (r.1 + r.2 * s < 0 ↔ r.1 + r.2 * t < 0) := by
  classical
  obtain ⟨s, hs, hsI, hst⟩ := samples_cover (affineCuts R) ht
  refine ⟨s, hs, hsI, fun r hr => ?_⟩
  rcases hst with rfl | hst
  · simp
  by_cases hb : r.2 = 0
  · simp [hb]
  let z := -r.1 / r.2
  have hz : z ∈ affineCuts R := mem_image.mpr ⟨r, mem_filter.mpr ⟨hr, hb⟩, rfl⟩
  have hroot : z * r.2 = -r.1 := div_mul_cancel₀ _ hb
  have fact (v : K) : r.1 + r.2 * v = (v - z) * r.2 := by linear_combination hroot
  rw [fact s, fact t]
  rcases hst z hz with ⟨hsz, htz⟩ | ⟨hsz, htz⟩
  · simp [mul_neg_iff, sub_pos.mpr hsz, sub_pos.mpr htz,
      (sub_pos.mpr hsz).not_gt, (sub_pos.mpr htz).not_gt]
  · simp [mul_pos_iff, mul_neg_iff, sub_neg.mpr hsz, sub_neg.mpr htz,
      (sub_neg.mpr hsz).not_gt, (sub_neg.mpr htz).not_gt]

end Minimality.GenericAffineSamples
