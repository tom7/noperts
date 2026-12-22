module

public import Minimality.ChordTop

@[expose] public section

/-!
# The Turning Lemma (TL)

Pure 2D polygon lemma.  `p : ZMod k → ℝ²` strictly convex ccw, `z` injective, and an arc
`A = p (l), …, p (l + m)` (`m < k`, so `A` is the whole rim iff `m = k - 1`) with

* (U) `z` strictly unimodal on `A` (rises strictly up to an index `t`, falls strictly after),
* (S) every vertex outside `A` is strictly below every vertex of `A`,
* (T) `turn(A) ≥ π`, in cross form `cross2 (d (l-1)) (d (l+m)) ≤ 0`, `d i = p (i+1) - p i`.

Then some edge `a` and some vertex `c ∈ A` form a depth-separated pair (`IsDepthSeparatedPair`).
No angle is used: the superlevel arcs `A_j` of `z` in `A` are built greedily; the first one
whose turn crosses `π` (as a sign change of `cross2 (d (u-1)) (d w)`) gives `c` and `a`.
For `A` the whole rim, (S) is vacuous and (T) is automatic (`cross2 d d = 0`):
`isDepthSeparatedPair_of_unimodal`.
-/

namespace Minimality

open scoped RealInnerProductSpace

namespace TL

theorem up_mono {f : ℕ → ℝ} {t : ℕ} (h : ∀ s, s < t → f s < f (s + 1)) :
    ∀ s r, r < s → s ≤ t → f r < f s := by
  intro s
  induction s with
  | zero => intro r hr; omega
  | succ s ih =>
    intro r hr hs
    have h1 := h s (by omega)
    by_cases h2 : r < s
    · exact lt_trans (ih r h2 (by omega)) h1
    · have : r = s := by omega
      subst this; exact h1

theorem down_mono {f : ℕ → ℝ} {t m : ℕ} (h : ∀ s, t ≤ s → s < m → f (s + 1) < f s) :
    ∀ s r, t ≤ r → r < s → s ≤ m → f s < f r := by
  intro s
  induction s with
  | zero => intro r _ hr; omega
  | succ s ih =>
    intro r htr hr hs
    have h1 := h s (by omega) (by omega)
    by_cases h2 : r < s
    · exact lt_trans h1 (ih r htr h2 (by omega))
    · have : r = s := by omega
      subst this; exact h1

/-- A strictly unimodal sequence has no interior strict local minimum. -/
theorem no_valley {f : ℕ → ℝ} {t m : ℕ} (hu : ∀ s, s < t → f s < f (s + 1))
    (hd : ∀ s, t ≤ s → s < m → f (s + 1) < f s) {r1 r2 r3 : ℕ} (h12 : r1 < r2) (h23 : r2 < r3)
    (h3 : r3 ≤ m) : ¬ (f r2 < f r1 ∧ f r2 < f r3) := by
  rintro ⟨a, b⟩
  by_cases h : r2 ≤ t
  · have := up_mono hu r2 r1 h12 h; linarith
  · have := down_mono hd r3 r2 (by omega) h23 h3; linarith

theorem peak {f : ℕ → ℝ} {t m : ℕ} (hu : ∀ s, s < t → f s < f (s + 1))
    (hd : ∀ s, t ≤ s → s < m → f (s + 1) < f s) {r : ℕ} (hr : r ≤ m) (hrt : r ≠ t) :
    f r < f t := by
  by_cases h : r < t
  · exact up_mono hu t r h le_rfl
  · exact down_mono hd r t le_rfl (by omega) hr

/-- `[i, j]` is a top arc of `[0, m]`: contiguous, and above everything else in `[0, m]`. -/
def Inv (f : ℕ → ℝ) (m i j : ℕ) : Prop :=
  i ≤ j ∧ j ≤ m ∧ ∀ s, i ≤ s → s ≤ j → ∀ r, r ≤ m → (r < i ∨ j < r) → f r < f s

/-- Growing a top arc by its highest neighbour. -/
theorem step {f : ℕ → ℝ} {t m i j : ℕ} (hu : ∀ s, s < t → f s < f (s + 1))
    (hd : ∀ s, t ≤ s → s < m → f (s + 1) < f s)
    (hinj : ∀ r s, r ≤ m → s ≤ m → f r = f s → r = s)
    (hI : Inv f m i j) (hne : ¬ (i = 0 ∧ j = m)) :
    (j + 1 ≤ m ∧ Inv f m i (j + 1)) ∨ (∃ i', i = i' + 1 ∧ Inv f m i' j) := by
  obtain ⟨hij, hjm, hB⟩ := hI
  classical
  have hne' : ((Finset.range (m + 1)).filter (fun r => r < i ∨ j < r)).Nonempty := by
    by_cases hi : i = 0
    · have : j < m := by omega
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr this⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (by omega)⟩⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image _ f hne'
  have hv' := Finset.mem_filter.mp hv
  have hvm : v ≤ m := by have := Finset.mem_range.mp hv'.1; omega
  have hmax' : ∀ r, r ≤ m → (r < i ∨ j < r) → r ≠ v → f r < f v := by
    intro r hr hr' hne
    have := hmax r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hr'⟩)
    exact lt_of_le_of_ne this (fun h => hne (hinj r v hr hvm h))
  rcases hv'.2 with hvi | hvj
  · -- v < i
    by_cases hv1 : v = i - 1
    · right
      refine ⟨i - 1, by omega, by omega, hjm, ?_⟩
      intro s hs1 hs2 r hr hr'
      by_cases hsi : i ≤ s
      · exact hB s hsi hs2 r hr (by omega)
      · have : s = v := by omega
        subst this
        exact hmax' r hr (by omega) (by omega)
    · exfalso
      refine no_valley hu hd (r1 := v) (r2 := i - 1) (r3 := i) (by omega) (by omega)
        (by omega) ⟨?_, ?_⟩
      · exact hmax' (i - 1) (by omega) (Or.inl (by omega)) (by omega)
      · exact hB i le_rfl hij (i - 1) (by omega) (Or.inl (by omega))
  · by_cases hv1 : v = j + 1
    · subst hv1
      left
      refine ⟨hvm, by omega, hvm, ?_⟩
      intro s hs1 hs2 r hr hr'
      by_cases hsj : s ≤ j
      · exact hB s hs1 hsj r hr (by omega)
      · have : s = j + 1 := by omega
        subst this
        exact hmax' r hr (by omega) (by omega)
    · exfalso
      refine no_valley hu hd (r1 := j) (r2 := j + 1) (r3 := v) (by omega) (by omega) hvm ⟨?_, ?_⟩
      · exact hB j hij le_rfl (j + 1) (by omega) (Or.inr (by omega))
      · exact hmax' (j + 1) (by omega) (Or.inr (by omega)) (by omega)

/-- The discrete induction: from a top arc with `T > 0`, grow until `T` becomes `≤ 0`. -/
theorem induct {f : ℕ → ℝ} {t m : ℕ} (hu : ∀ s, s < t → f s < f (s + 1))
    (hd : ∀ s, t ≤ s → s < m → f (s + 1) < f s)
    (hinj : ∀ r s, r ≤ m → s ≤ m → f r = f s → r = s) (Tf : ℕ → ℕ → ℝ) (G : Prop)
    (hR : ∀ i j, Inv f m i j → Inv f m i (j + 1) → 0 < Tf i j → Tf i (j + 1) ≤ 0 → G)
    (hL : ∀ i j, Inv f m (i + 1) j → Inv f m i j → 0 < Tf (i + 1) j → Tf i j ≤ 0 → G)
    (hT : Tf 0 m ≤ 0) : ∀ n i j, i + (m - j) = n → Inv f m i j → 0 < Tf i j → G := by
  intro n
  induction n with
  | zero =>
    intro i j hn hI hpos
    obtain ⟨_, hjm, _⟩ := hI
    obtain rfl : i = 0 := by omega
    obtain rfl : j = m := by omega
    exact absurd hT (not_le.mpr hpos)
  | succ n ih =>
    intro i j hn hI hpos
    rcases step hu hd hinj hI (by omega) with ⟨h1, hI'⟩ | ⟨i', rfl, hI'⟩
    · by_cases hT' : Tf i (j + 1) ≤ 0
      · exact hR i j hI hI' hpos hT'
      · exact ih i (j + 1) (by omega) hI' (not_le.mp hT')
    · by_cases hT' : Tf i' j ≤ 0
      · exact hL i' j hI hI' hpos hT'
      · exact ih i' j (by omega) hI' (not_le.mp hT')

/-! ### Geometry -/

/-- Edge direction `d x = p (x+1) - p x`. -/
def dd {k : ℕ} (p : ZMod k → ℝ²) (x : ZMod k) : ℝ² := p (x + 1) - p x

/-- `cross2 (d (l+i-1)) (d (l+j))`: the turn of the arc `l+i … l+j` is `≥ π` iff this is `≤ 0`. -/
def Tn {k : ℕ} (p : ZMod k → ℝ²) (l : ZMod k) (i j : ℕ) : ℝ :=
  cross2 (dd p (l + (i : ZMod k) - 1)) (dd p (l + (j : ZMod k)))

end TL

end Minimality
