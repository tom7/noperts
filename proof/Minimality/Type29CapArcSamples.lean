module

public import Minimality.Type29CapArc
public import Minimality.GenericAffineSamples

@[expose] public section

open Finset

namespace Minimality.H29

/-- The samples of `GenericAffineSamples` on the unit arc. -/
noncomputable abbrev capArcSamples (C : Finset ℝ) : Finset ℝ :=
  GenericAffineSamples.samples 0 1 C

theorem capArcSamples_card_le (C : Finset ℝ) :
    (capArcSamples C).card ≤ 2 * C.card + 4 :=
  GenericAffineSamples.samples_card_le 0 1 C

theorem capArcSamples_cover (C : Finset ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples C, s ∈ Set.Icc (0 : ℝ) 1 ∧
      (s = t ∨ ∀ z ∈ C, (z < s ∧ z < t) ∨ (s < z ∧ t < z)) :=
  GenericAffineSamples.samples_cover C ht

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
noncomputable abbrev capAffineCuts (R : Finset (ℝ × ℝ)) : Finset ℝ :=
  GenericAffineSamples.affineCuts R

theorem capAffineSamples_card_le (R : Finset (ℝ × ℝ)) :
    (capArcSamples (capAffineCuts R)).card ≤ 2 * R.card + 4 :=
  GenericAffineSamples.affineSamples_card_le 0 1 R

/-- The sample set realizes every affine sign pattern on the closed arc,
including equalities at cut points and rows that vanish identically. -/
theorem capAffineSamples_cover (R : Finset (ℝ × ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ capArcSamples (capAffineCuts R), s ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ r ∈ R, (0 < r.1 + r.2 * s ↔ 0 < r.1 + r.2 * t) ∧
        (r.1 + r.2 * s < 0 ↔ r.1 + r.2 * t < 0) :=
  GenericAffineSamples.affineSamples_cover R ht

end Minimality.H29
