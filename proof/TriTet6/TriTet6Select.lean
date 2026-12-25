module

public import TriTet6.TriTet6Modes

/-!
# The four vertices

Take one interval between two labels of each group, one below the other. The
shorter one is `AC`, and the longer one `QP`, after a change of all signs if the
shorter one is the upper one. Only the inner ends `C` and `Q` need modes, in
different groups, and `AC` must be shorter than 1. We always find such intervals
where `C` and `Q` are middle labels.
-/

@[expose] public section

namespace TriTet6

/-- The four selected vertices. Nothing is needed about the mode of `P`. -/
structure Selected (H : Fin 7 → ℝ) (Mt : Fin 7 → Prop) (μ : Fin 7 → Fin 7)
    (A C Q P : Fin 7) : Prop where
  sAC : Same A C
  sQP : Same Q P
  opp : ¬ Same C Q
  AC : H A < H C
  CQ : H C ≤ H Q
  QP : H Q < H P
  half : H C - H A ≤ H P - H C
  long : (H A - H C) ^ 2 < 1
  mQ : Mt Q
  modes : ¬ Same (μ C) (μ Q)

variable {H : Fin 7 → ℝ} {Mt : Fin 7 → Prop} {μ : Fin 7 → Fin 7} {a b c d e f g : Fin 7}

/-- The four vertices from two intervals. -/
theorem exists_selected_of_lt {i j k l : Fin 7} (ij : Same i j)
    (kl : Same k l) (opp : ¬ Same j k) (h1 : H i < H j) (h2 : H j ≤ H k) (h3 : H k < H l)
    (short : H j - H i < 1 ∨ H l - H k < 1) (mj : Mt j) (mk : Mt k)
    (modes : ¬ Same (μ j) (μ k)) :
    (∃ A C Q P, Selected H Mt μ A C Q P) ∨ ∃ A C Q P, Selected (fun i => -H i) Mt μ A C Q P := by
  rcases le_total (H j - H i) (H l - H k) with le | le
  · have lt : H j - H i < 1 := short.elim id fun h => le.trans_lt h
    exact .inl ⟨i, j, k, l, ij, kl, opp, h1, h2, h3, by linarith, by nlinarith, mk, modes⟩
  · have lt : H l - H k < 1 := short.elim (fun h => le.trans_lt h) id
    exact .inr ⟨l, k, j, i, kl.symm, ij.symm, fun o => opp o.symm, neg_lt_neg h3, neg_le_neg h2,
      neg_lt_neg h1, by linarith, by nlinarith, mj, fun o => modes o.symm⟩

/-- The choice of the vertices if the mode of `e` is opposite to that of `b`. -/
theorem exists_selected_of_e (S : Sorted H a b c d e f g) (M : Modes H Mt μ)
    (op : ¬ Same (μ b) (μ e)) :
    (∃ A C Q P, Selected H Mt μ A C Q P) ∨ ∃ A C Q P, Selected (fun i => -H i) Mt μ A C Q P := by
  have h := S.heights
  obtain ⟨mb, me, mf⟩ := middle_modes S M
  obtain ⟨s1, s2, -, s3⟩ := h.short
  have obe := S.opp
  have obf : ¬ Same b f := fun o => obe (o.trans S.sef.symm)
  rcases le_total (H e) (H b) with le | le
  · by_cases ly : H e - H d < 1 ∨ H c - H b < 1
    · exact exists_selected_of_lt S.sde S.sbc (fun o => obe o.symm) h.de le h.bc ly me mb
        fun o => op o.symm
    · -- Now `f` has a mode in the same group as `e`.
      push Not at ly
      have m : H f - H e < 1 := s2.resolve_left (not_lt.mpr ly.1)
      have x : H b - H a < 1 := s1.resolve_right (not_lt.mpr ly.2)
      have ef := (M.lt_edge S.sef h.ef m).2.2.2
      have op' : ¬ Same (μ b) (μ f) := fun o => op (o.trans ef.symm)
      rcases le_total (H f) (H b) with le' | le'
      · exact exists_selected_of_lt S.sef S.sbc (fun o => obf o.symm) h.ef le' h.bc (.inl m) mf mb
          fun o => op' o.symm
      · exact exists_selected_of_lt S.sab S.sfg obf h.ab le' h.fg (.inl x) mb mf op'
  · have xm : H b - H a < 1 ∨ H f - H e < 1 := by
      by_contra! w
      exact (h.lt_of_double_gap w.1 w.2).not_ge le
    exact exists_selected_of_lt S.sab S.sef obe h.ab le h.ef xm mb me op

/-- The four vertices always exist, for one of the two signs of the heights. -/
theorem exists_selected (S : Sorted H a b c d e f g) (M : Modes H Mt μ) :
    (∃ A C Q P, Selected H Mt μ A C Q P) ∨ ∃ A C Q P, Selected (fun i => -H i) Mt μ A C Q P := by
  rcases exists_opposite S M with op | op
  · exact exists_selected_of_e S M op
  · have k := exists_selected_of_e S.neg M.neg op
    simp only [neg_neg] at k
    exact k.symm

end TriTet6
