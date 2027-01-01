module

public import MinimalityExtra.NegativeDepthTransfer

@[expose] public section

/-!
# Task 39 (complete): Open-interval crossing theorem from one outline at `E`

Joins `NegativeDepthTransfer` and `NegativeDepthInterval` into a single
end-to-end theorem starting from **one** strict, covering outline
`E, B, X, C, A, D` at the endpoint `E` (with NO assumed transfer at `L`):

1. `negDepth_open_interval_of_outline_at_E`: For every `h` in
   `max (min zE zF) (max zA (max zC zD)) < h < min (max zE zF) (min 0 zX)`,
   concludes `IsLocallyRupert V`.
2. `negDepth_closed_bound_of_outline_at_E`: By contraposition, if
   `¬ IsLocallyRupert V`, then
   `min (max zE zF) (min 0 zX) ≤ max (min zE zF) (max zA (max zC zD))`.
-/

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.NegativeDepth MinimalityExtra.NegativeDepthInterval
open MinimalityExtra.NegativeDepthTransfer

namespace MinimalityExtra.NegativeDepthComplete

/-- **End-to-end open-interval crossing theorem from one strict outline at `E` (Task 39):**
Requires strict sides, shadow coverage, `horient`, `hK`, and the two `A`
inequalities only at the single endpoint `E` (with `E, F ∈ convexHull ℝ V`).
Transfers everything to the interior lift `L` at depth `h` and returns
`IsLocallyRupert V`. -/
theorem negDepth_open_interval_of_outline_at_E
    {V : Finset ℝ³}
    {u w B E F X C A D : ℝ³} {s h : ℝ} {i j : ZMod 6}
    (hw : w = C - X) (hpar : F - E = s • u)
    (hlo : min ⟪u, E - B⟫ ⟪u, F - B⟫ < h)
    (hhi : h < max ⟪u, E - B⟫ ⟪u, F - B⟫)
    (hA_lt : ⟪u, A - B⟫ < h)
    (hC_lt : ⟪u, C - B⟫ < h)
    (hD_lt : ⟪u, D - B⟫ < h)
    (hh_lt_0 : h < 0)
    (hh_lt_X : h < ⟪u, X - B⟫)
    (m : ZMod 6 → ℝ³)
    (hmu : ∀ q, ⟪m q, u⟫ = 0)
    (hm_XC : m 2 = cross u w)
    (hw_LB : 0 < ⟪m 0, w⟫) (hw_BX : 0 < ⟪m 1, w⟫)
    (hw_CA : ⟪m 3, w⟫ < 0) (hw_AD : ⟪m 4, w⟫ < 0) (hw_DL : ⟪m 5, w⟫ < 0)
    (hc1_XCC : 0 < ⟪cross u w, cross (C - E) u⟫)
    (hA_EB : 0 < ⟪m 0, A - E⟫)
    (hA_DE : 0 < ⟪m 5, A - E⟫)
    (hE_ne : E ≠ B ∧ E ≠ X ∧ E ≠ C ∧ E ≠ A ∧ E ≠ D)
    (hFV : F ∈ convexHull ℝ (V : Set ℝ³))
    (hWEV : (({E, B, X, C, A, D} : Finset ℝ³) : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³))
    (hshE : ∀ v ∈ V, ∃ t : ℝ, v + t • u ∈
      convexHull ℝ (({E, B, X, C, A, D} : Finset ℝ³) : Set ℝ³))
    (hsE : ∀ q : ZMod 6,
      let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      IsStrictSide ({E, B, X, C, A, D} : Finset ℝ³) (rE q) (rE (q + 1)) u)
    (hKE : let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      det3 (rE (i + 1) - rE i) (rE (j + 1) - rE j) u ≠ 0)
    (horientE : ∀ q (v : ℝ³),
      let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      det3 (rE (q + 1) - rE q) v u = ⟪m q, v⟫) :
    IsLocallyRupert V := by
  classical
  obtain ⟨ht0, ht1, hEL, _⟩ := lift_at_depth_eq hpar hlo hhi
  set t := (h - ⟪u, E - B⟫) / (⟪u, F - B⟫ - ⟪u, E - B⟫)
  set L := E + t • (F - E)
  set T : Set ℝ³ := (({B, X, C, A, D} : Finset ℝ³) : Set ℝ³)
  set WE : Finset ℝ³ := {E, B, X, C, A, D}
  set WL : Finset ℝ³ := {L, B, X, C, A, D}
  have hL_hull : L ∈ convexHull ℝ (V : Set ℝ³) := by
    have hE_hull : E ∈ convexHull ℝ (V : Set ℝ³) :=
      hWEV (by simp [WE])
    have heq : L = (1 - t) • E + t • F := by dsimp [L]; module
    rw [heq]
    exact (convex_convexHull ℝ (V : Set ℝ³)) hE_hull hFV (by linarith) ht0.le (by ring)
  have hWLV : (WL : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³) := by
    intro p hp
    simp only [WL, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hL_hull
    · exact hWEV (by simp [WE])
    · exact hWEV (by simp [WE])
    · exact hWEV (by simp [WE])
    · exact hWEV (by simp [WE])
    · exact hWEV (by simp [WE])
  have hshL : ∀ v ∈ V, ∃ r : ℝ, v + r • u ∈ convexHull ℝ (WL : Set ℝ³) := by
    intro v hv
    obtain ⟨r₀, hr₀⟩ := hshE v hv
    have hr₀' : v + r₀ • u ∈ convexHull ℝ (insert E T) := by
      convert hr₀ using 2; ext p; simp [WE, T]
    obtain ⟨β, hβ⟩ := shadow_cover_replace_vertex hEL hr₀'
    refine ⟨r₀ + β, ?_⟩
    have heq : v + (r₀ + β) • u = (v + r₀ • u) + β • u := by module
    rw [heq]
    convert hβ using 2; ext p; simp [WL, T]
  have hA_LB : 0 < ⟪m 0, A - L⟫ := by rwa [inner_sub_shift_eq hEL (hmu 0)]
  have hA_DL : 0 < ⟪m 5, A - L⟫ := by rwa [inner_sub_shift_eq hEL (hmu 5)]
  let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
  let rL : ZMod 6 → ℝ³ := ![L, B, X, C, A, D]
  have hr_eq : ∀ q : ZMod 6, rL q ∈ WL := by
    intro q; fin_cases q <;> simp [rL, WL]
  have hLE_shift : ∀ q : ZMod 6, ∃ α : ℝ, rL q = rE q + α • u := by
    intro q
    fin_cases q
    · refine ⟨t * s, ?_⟩
      show L = E + (t * s) • u
      have : L = E - (-t * s) • u := by rw [← hEL]; abel
      rw [this]; module
    · exact ⟨0, by simp [rL, rE]⟩
    · exact ⟨0, by simp [rL, rE]⟩
    · exact ⟨0, by simp [rL, rE]⟩
    · exact ⟨0, by simp [rL, rE]⟩
    · exact ⟨0, by simp [rL, rE]⟩
  have hdet_eq : ∀ (q₁ q₂ : ZMod 6) (v : ℝ³),
      det3 (rL q₂ - rL q₁) v u = det3 (rE q₂ - rE q₁) v u := by
    intro q₁ q₂ v
    obtain ⟨α₁, hα₁⟩ := hLE_shift q₁
    obtain ⟨α₂, hα₂⟩ := hLE_shift q₂
    rw [hα₁, hα₂]
    have hsub : (rE q₂ + α₂ • u) - (rE q₁ + α₁ • u) =
                (rE q₂ - rE q₁) + (α₂ - α₁) • u := by module
    rw [hsub, det3_shift_first]
  have hne_LE : ∀ a b : ZMod 6, rL a ≠ rL b → rE a ≠ rE b := by
    intro a b hab heq
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb; exact hab rfl
      · fin_cases b
        · exact hb rfl
        · exact hE_ne.1 heq
        · exact hE_ne.2.1 heq
        · exact hE_ne.2.2.1 heq
        · exact hE_ne.2.2.2.1 heq
        · exact hE_ne.2.2.2.2 heq
    · by_cases hb : b = 0
      · subst hb
        fin_cases a
        · exact ha rfl
        · exact hE_ne.1 heq.symm
        · exact hE_ne.2.1 heq.symm
        · exact hE_ne.2.2.1 heq.symm
        · exact hE_ne.2.2.2.1 heq.symm
        · exact hE_ne.2.2.2.2 heq.symm
      · have hLa : rL a = rE a := by fin_cases a <;> first | exact (ha rfl).elim | rfl
        have hLb : rL b = rE b := by fin_cases b <;> first | exact (hb rfl).elim | rfl
        exact hab (by rw [hLa, hLb, heq])
  have hsL : ∀ q : ZMod 6, IsStrictSide WL (rL q) (rL (q + 1)) u := by
    intro q p hp hp0 hp1
    simp only [WL, Finset.mem_insert, Finset.mem_singleton] at hp
    have hmap : ∃ k : ZMod 6, rL k = p := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    obtain ⟨k, rfl⟩ := hmap
    obtain ⟨αk, hαk⟩ := hLE_shift k
    obtain ⟨αq, hαq⟩ := hLE_shift q
    have hstep1 : det3 (rL (q + 1) - rL q) (rL k - rL q) u =
                  det3 (rE (q + 1) - rE q) (rE k - rE q) u := by
      rw [hdet_eq, hαk, hαq]
      have : (rE k + αk • u) - (rE q + αq • u) =
             (rE k - rE q) + (αk - αq) • u := by module
      rw [this, det3_shift_second]
    rw [hstep1]
    have hmemE : rE k ∈ WE := by fin_cases k <;> simp [rE, WE]
    exact hsE q (rE k) hmemE (hne_LE k q hp0) (hne_LE k (q + 1) hp1)
  have hKL : det3 (rL (i + 1) - rL i) (rL (j + 1) - rL j) u ≠ 0 := by
    rw [hdet_eq]
    obtain ⟨α₁, hα₁⟩ := hLE_shift (j + 1)
    obtain ⟨α₂, hα₂⟩ := hLE_shift j
    rw [hα₁, hα₂]
    have : (rE (j + 1) + α₁ • u) - (rE j + α₂ • u) =
           (rE (j + 1) - rE j) + (α₁ - α₂) • u := by module
    rw [this, det3_shift_second]
    exact hKE
  have horientL : ∀ (q : ZMod 6) (v : ℝ³), det3 (rL (q + 1) - rL q) v u = ⟪m q, v⟫ :=
    fun q v => by rw [hdet_eq]; exact horientE q v
  exact negDepth_open_interval_isLocallyRupert
    (V := V) (W := WL) (u := u) (w := w) (B := B) (E := E) (F := F)
    (X := X) (C := C) (A := A) (D := D) (s := s) (h := h) (i := i) (j := j)
    hw hpar hlo hhi hA_lt hC_lt hD_lt hh_lt_0 hh_lt_X m hmu hm_XC
    hw_LB hw_BX hw_CA hw_AD hw_DL hc1_XCC hA_LB hA_DL hWLV hshL hr_eq hsL hKL horientL

/-- **Necessary closure bound from one strict outline at `E` (Task 39):**
If `¬ IsLocallyRupert V` under the hypotheses of
`negDepth_open_interval_of_outline_at_E`, then the open interval must be empty:
`min (max zE zF) (min 0 zX) ≤ max (min zE zF) (max zA (max zC zD))`. -/
theorem negDepth_closed_bound_of_outline_at_E
    {V : Finset ℝ³}
    {u w B E F X C A D : ℝ³} {s : ℝ} {i j : ZMod 6}
    (hw : w = C - X) (hpar : F - E = s • u)
    (m : ZMod 6 → ℝ³)
    (hmu : ∀ q, ⟪m q, u⟫ = 0)
    (hm_XC : m 2 = cross u w)
    (hw_LB : 0 < ⟪m 0, w⟫) (hw_BX : 0 < ⟪m 1, w⟫)
    (hw_CA : ⟪m 3, w⟫ < 0) (hw_AD : ⟪m 4, w⟫ < 0) (hw_DL : ⟪m 5, w⟫ < 0)
    (hc1_XCC : 0 < ⟪cross u w, cross (C - E) u⟫)
    (hA_EB : 0 < ⟪m 0, A - E⟫)
    (hA_DE : 0 < ⟪m 5, A - E⟫)
    (hE_ne : E ≠ B ∧ E ≠ X ∧ E ≠ C ∧ E ≠ A ∧ E ≠ D)
    (hFV : F ∈ convexHull ℝ (V : Set ℝ³))
    (hWEV : (({E, B, X, C, A, D} : Finset ℝ³) : Set ℝ³) ⊆ convexHull ℝ (V : Set ℝ³))
    (hshE : ∀ v ∈ V, ∃ t : ℝ, v + t • u ∈
      convexHull ℝ (({E, B, X, C, A, D} : Finset ℝ³) : Set ℝ³))
    (hsE : ∀ q : ZMod 6,
      let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      IsStrictSide ({E, B, X, C, A, D} : Finset ℝ³) (rE q) (rE (q + 1)) u)
    (hKE : let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      det3 (rE (i + 1) - rE i) (rE (j + 1) - rE j) u ≠ 0)
    (horientE : ∀ q (v : ℝ³),
      let rE : ZMod 6 → ℝ³ := ![E, B, X, C, A, D]
      det3 (rE (q + 1) - rE q) v u = ⟪m q, v⟫)
    (hnot : ¬ IsLocallyRupert V) :
    min (max ⟪u, E - B⟫ ⟪u, F - B⟫) (min 0 ⟪u, X - B⟫) ≤
      max (min ⟪u, E - B⟫ ⟪u, F - B⟫) (max ⟪u, A - B⟫ (max ⟪u, C - B⟫ ⟪u, D - B⟫)) := by
  refine closed_implies_interval_empty (fun h hlo' hhi' => ?_) hnot
  exact negDepth_open_interval_of_outline_at_E
    hw hpar
    (lt_of_le_of_lt (le_max_left _ _) hlo')
    (lt_of_lt_of_le hhi' (min_le_left _ _))
    (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlo')
    (lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hlo')
    (lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hlo')
    (lt_of_lt_of_le hhi' ((min_le_right _ _).trans (min_le_left _ _)))
    (lt_of_lt_of_le hhi' ((min_le_right _ _).trans (min_le_right _ _)))
    m hmu hm_XC hw_LB hw_BX hw_CA hw_AD hw_DL hc1_XCC hA_EB hA_DE hE_ne
    hFV hWEV hshE hsE hKE horientE

end MinimalityExtra.NegativeDepthComplete
