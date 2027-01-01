module

public import MinimalityExtra.TricappedThreeCapRows
public import MinimalityExtra.PlaneView
public import MinimalityExtra.LeverPentagon
public import MinimalityExtra.TricappedInequalities.Statements1
public import MinimalityExtra.TricappedInequalities.Statements2

/-!
# Views perpendicular to an edge at the hub

Proof of `TricappedPositiveProductHubEdgeLocally`.

A tetrahedron with three caps whose first cap number satisfies `1 ≤ d₁`. The vertex `0` is the hub, `123` is the base, the cap `4` is
on `012`, `5` on `023` and `6` on `013`. Write `l`, `m`, `w` for the edges from the hub to the corners `1`, `2`, `3`. The views
`u = m - I l - N w` with `u ⟂ l` and `d₃ / b₃₂ < N < b₂₃ / d₂` are looked at, after a small turn which lifts the corner `1` above the hub.
`locallyRupert_of_view` is the geometric step for one such view, with no condition on the lengths and angles. The lemmas `of_outline`
(an outline with one valley) and `row` are used for other views too.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.TricappedRows
  Minimality.NextToAHubEdge

namespace MinimalityExtra.TricappedEdgeViewPencil

/-- **An outline with one valley.** The heights `g j` are those of the vertices over the hub. Each corner, except the neighbors `q` and
`q + 1`, has a lower neighbor, and all corners other than `a`, `b`, `c` are below the corner `b`. -/
theorem of_outline {x : Fin 7 → ℝ³} {u : ℝ³} (hx : Function.Injective x) {k : ℕ} (hk : 2 ≤ k) (r : ZMod (k + 1) → Fin 7)
    (hr : Function.Injective r) (h : HasOutline (n := 7) x u (k := k) r) (g : Fin 7 → ℝ) (hg : ∀ j, g j = ⟪u, x j - x 0⟫)
    (a b c q : ZMod (k + 1)) (hz : ∀ i, i = a ∨ i = b ∨ i = c ∨ g (r i) < g (r b))
    (hq : ∀ i, i ≠ q → i ≠ q + 1 → g (r (i - 1)) < g (r i) ∨ g (r (i + 1)) < g (r i)) :
    IsLocallyRupert (univ.image x) := by
  have val : ∀ j, ⟪u, x j⟫ = g j + ⟪u, x 0⟫ := fun j => by rw [hg, inner_sub_right]; ring
  obtain ⟨p, hp⟩ : ∃ p, ∀ i, g (r i) ≤ g (r p) := Finite.exists_max fun i => g (r i)
  have card : #{i | g (r i) = g (r p)} ≤ 3 := by
    have sub : ({i | g (r i) = g (r p)} : Finset (ZMod (k + 1))) ⊆ {a, b, c} := fun i hi => by
      rw [mem_filter] at hi
      rcases hz i with e | e | e | e
      · simp [e]
      · simp [e]
      · simp [e]
      · linarith [hp b, hi.2]
    exact (card_le_card sub).trans card_le_three
  have level : ∀ i, (⟪u, x (r i)⟫ = g (r p) + ⟪u, x 0⟫) = (g (r i) = g (r p)) := fun i => by
    rw [val]; exact propext (add_left_inj _)
  have mem : ∀ j, x j ∈ univ.image x := fun j => mem_image_of_mem _ (mem_univ _)
  have main : ∀ (w : ℝ³) (s : ZMod (k + 1) → Fin 7), LeverPentagon.Ccw x w s →
      ∀ i, ∀ v ∈ univ.image x, v ≠ x (s i) → v ≠ x (s (i + 1)) → 0 < det3 (x (s (i + 1)) - x (s i)) (v - x (s i)) w := by
    intro w s hw i v hv v1 v2
    obtain ⟨j, -, rfl⟩ := mem_image.1 hv
    exact hw i j (fun e => v1 (e ▸ rfl)) fun e => v2 (e ▸ rfl)
  have top : ∀ i j : ZMod (k + 1), g (r p) + ⟪u, x 0⟫ < ⟪u, x (r i)⟫ → False := fun i _ hi => by
    rw [val (r i)] at hi; linarith [hp i]
  rcases LeverPentagon.ccw_or hk hr h with hw | hw
  · refine planeViewLocally _ u (g (r p) + ⟪u, x 0⟫) (k + 1) inferInstance (fun i => x (r i)) (by omega) (hx.comp hr)
      (fun i => mem _) (main u r hw) ?_ ⟨p, (val (r p)).ge, fun i hi _ _ => (top i i hi).elim⟩ ⟨q, fun i _ i1 i2 => ?_⟩
    · exact le_trans (le_of_eq (congrArg Finset.card (filter_congr fun i _ => Iff.of_eq (level i)))) card
    · rw [val (r i), val (r (i - 1)), val (r (i + 1)), add_lt_add_iff_right, add_lt_add_iff_right]
      exact hq i i1 i2
  · -- the same outline in the other direction
    have rev : LeverPentagon.Ccw x u (fun i : ZMod (k + 1) => r (-i)) := by
      intro (i : ZMod (k + 1)) j j1 j2
      have a : -(i + 1) + 1 = -i := by abel
      have j1' : j ≠ r (-i) := j1
      have j2' : j ≠ r (-(i + 1)) := j2
      have := hw (-(i + 1) : ZMod (k + 1)) j j2'
      change (j ≠ r (-(i + 1) + 1) → 0 < MinimalityExtra.det3 (x (r (-(i + 1) + 1)) - x (r (-(i + 1)))) (x j - x (r (-(i + 1)))) (-u)) at this
      rw [a] at this
      have this := this j1'
      have e : MinimalityExtra.det3 (x (r (-i)) - x (r (-(i + 1)))) (x j - x (r (-(i + 1)))) (-u) =
          MinimalityExtra.det3 (x (r (-(i + 1))) - x (r (-i))) (x j - x (r (-i))) u := by
        simp only [MinimalityExtra.det3, PiLp.sub_apply, PiLp.neg_apply]; ring
      rw [e] at this
      exact this
    have hr' : Function.Injective fun i : ZMod (k + 1) => r (-i) := hr.comp neg_injective
    refine planeViewLocally _ u (g (r p) + ⟪u, x 0⟫) (k + 1) inferInstance (fun i => x (r (-i))) (by omega) (hx.comp hr')
      (fun i => mem _) (main u _ rev) ?_ ⟨-p, ?_, fun i hi _ _ => (top (-i) i hi).elim⟩ ⟨-(q + 1), fun i _ i1 i2 => ?_⟩
    · refine le_trans (card_le_card_of_injOn (fun i => -i) (fun i hi => ?_) neg_injective.injOn) card
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
      rwa [level] at hi
    · rw [neg_neg]; exact (val (r p)).ge
    · rw [val (r (-i)), val (r (-(i - 1))), val (r (-(i + 1))), add_lt_add_iff_right, add_lt_add_iff_right]
      have n1 : -i ≠ q := fun k => i2 (by rw [← neg_neg i, k]; abel)
      have n2 : -i ≠ q + 1 := fun k => i1 (by rw [← neg_neg i, k])
      have a1 : -(i - 1) = -i + 1 := by abel
      have a2 : -(i + 1) = -i - 1 := by abel
      rw [a1, a2]
      exact (hq (-i) n1 n2).symm

/-- Each corner of an outline is one of three given ones, or it is lower than one of them. -/
local macro "zones " i:ident : tactic => `(tactic| (fin_cases $i:term <;> first
  | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inr (Or.inr (Or.inr (by assumption)))))

/-- Each corner, except two neighboring ones, has a lower neighbor. -/
local macro "valley " i:ident i1:ident i2:ident : tactic => `(tactic| (fin_cases $i:term <;> first
  | exact absurd rfl $i1 | exact absurd rfl $i2 | exact Or.inl (by assumption) | exact Or.inr (by assumption)))

/-- **The outlines if the face `235` is hidden.** The heights `g j` are those of the vertices over the hub. -/
private theorem outlines_hidden (x : Fin 7 → ℝ³) (u : ℝ³) (hx : Function.Injective x) (U0 : u ≠ 0) (g : Fin 7 → ℝ) (hg : ∀ j, g j = ⟪u, x j - x 0⟫)
    {n016 n014 n024 n025 n035 n036 n123 n124 n136 n235 : ℝ³}
    (h016 : IsOuterNormal x {0, 1, 6} n016)
    (h014 : IsOuterNormal x {0, 1, 4} n014)
    (h024 : IsOuterNormal x {0, 2, 4} n024)
    (h025 : IsOuterNormal x {0, 2, 5} n025)
    (h035 : IsOuterNormal x {0, 3, 5} n035)
    (h036 : IsOuterNormal x {0, 3, 6} n036)
    (h123 : IsOuterNormal x {1, 2, 3} n123)
    (h124 : IsOuterNormal x {1, 2, 4} n124)
    (h136 : IsOuterNormal x {1, 3, 6} n136)
    (h235 : IsOuterNormal x {2, 3, 5} n235)
    (s123 : ⟪n123, u⟫ < 0) (s016 : ⟪n016, u⟫ < 0) (s014 : 0 < ⟪n014, u⟫) (s024 : 0 < ⟪n024, u⟫) (s025 : 0 < ⟪n025, u⟫) (s136 : ⟪n136, u⟫ < 0)
    (F1 : ⟪n235, u⟫ < 0) (n5 : ⟪n035, u⟫ ≠ 0) (n6 : ⟪n036, u⟫ ≠ 0) (n4 : ⟪n124, u⟫ ≠ 0)
    (l1 : g 0 < g 1) (z3 : g 3 < g 1) (z5 : g 5 < g 1) (z6 : g 6 < g 1) (w0 : g 3 < g 0) (L0 : g 5 < g 0) (M1 : g 6 < g 0) (Lm : g 5 < g 2)
    (lW : g 1 < g 4) (wLM' : g 3 < g 5 ∨ g 3 < g 6) :
    IsLocallyRupert (univ.image x) := by
  have finish : ∀ (k : ℕ) (r : ZMod (k + 1) → Fin 7) (a b c q : ZMod (k + 1)), 2 ≤ k → Function.Injective r →
      HasOutline (n := 7) x u (k := k) r → (∀ i, i = a ∨ i = b ∨ i = c ∨ g (r i) < g (r b)) →
      (∀ i, i ≠ q → i ≠ q + 1 → g (r (i - 1)) < g (r i) ∨ g (r (i + 1)) < g (r i)) → IsLocallyRupert (univ.image x) :=
    fun _ r a b c q hk hr o hz hq => of_outline hx hk r hr o g hg a b c q hz hq
  have T10 : Side x u 1 0 := side h014 h016 s014 s016 1 0
  have S12' : 0 < ⟪n124, u⟫ → Side x u 2 1 := fun c => side h124 h123 c s123 2 1
  rcases lt_or_gt_of_ne n5 with F5 | F5
  · have T05 : Side x (u) 0 5 := side h025 h035 s025 F5 0 5
    have T52 : Side x (u) 5 2 := side h025 h235 s025 F1 5 2
    rcases lt_or_gt_of_ne n4 with F4 | F4
    · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
      have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
      exact finish 4 ![0, 5, 2, 4, 1] 2 4 3 1 (by norm_num)
          (show Function.Injective (![0, 5, 2, 4, 1] : Fin 5 → Fin 7) by decide)
          ⟨U0, fun i => by fin_cases i <;> assumption⟩
          (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T21 : Side x (u) 2 1 := S12' F4
      exact finish 3 ![0, 5, 2, 1] 2 3 3 1 (by norm_num)
          (show Function.Injective (![0, 5, 2, 1] : Fin 4 → Fin 7) by decide)
          ⟨U0, fun i => by fin_cases i <;> assumption⟩
          (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
  · have T35 : Side x (u) 3 5 := side h035 h235 F5 F1 3 5
    have T52 : Side x (u) 5 2 := side h025 h235 s025 F1 5 2
    rcases lt_or_gt_of_ne n6 with F6 | F6
    · have T03 : Side x (u) 0 3 := side h035 h036 F5 F6 0 3
      rcases lt_or_gt_of_ne n4 with F4 | F4
      · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
        have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
        exact finish 5 ![0, 3, 5, 2, 4, 1] 3 5 4 1 (by norm_num)
            (show Function.Injective (![0, 3, 5, 2, 4, 1] : Fin 6 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T21 : Side x (u) 2 1 := S12' F4
        exact finish 4 ![0, 3, 5, 2, 1] 3 4 4 1 (by norm_num)
            (show Function.Injective (![0, 3, 5, 2, 1] : Fin 5 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T06 : Side x (u) 0 6 := side h036 h016 F6 s016 0 6
      have T63 : Side x (u) 6 3 := side h036 h136 F6 s136 6 3
      rcases lt_or_gt_of_ne n4 with F4 | F4
      · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
        have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
        rcases lt_or_ge (g 3) (g 5) with wL | Lw
        · exact finish 6 ![0, 6, 3, 5, 2, 4, 1] 4 6 5 1 (by norm_num)
            (show Function.Injective (![0, 6, 3, 5, 2, 4, 1] : Fin 7 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have wM : g 3 < g 6 := wLM'.resolve_left (not_lt.2 Lw)
          exact finish 6 ![0, 6, 3, 5, 2, 4, 1] 4 6 5 2 (by norm_num)
              (show Function.Injective (![0, 6, 3, 5, 2, 4, 1] : Fin 7 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T21 : Side x (u) 2 1 := S12' F4
        rcases lt_or_ge (g 3) (g 5) with wL | Lw
        · exact finish 5 ![0, 6, 3, 5, 2, 1] 4 5 5 1 (by norm_num)
            (show Function.Injective (![0, 6, 3, 5, 2, 1] : Fin 6 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have wM : g 3 < g 6 := wLM'.resolve_left (not_lt.2 Lw)
          exact finish 5 ![0, 6, 3, 5, 2, 1] 4 5 5 2 (by norm_num)
              (show Function.Injective (![0, 6, 3, 5, 2, 1] : Fin 6 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
/-- **The outlines if the face `235` is visible.** -/
private theorem outlines_visible (x : Fin 7 → ℝ³) (u : ℝ³) (hx : Function.Injective x) (U0 : u ≠ 0) (g : Fin 7 → ℝ) (hg : ∀ j, g j = ⟪u, x j - x 0⟫)
    {n016 n014 n024 n025 n035 n036 n123 n124 n136 n235 : ℝ³}
    (h016 : IsOuterNormal x {0, 1, 6} n016)
    (h014 : IsOuterNormal x {0, 1, 4} n014)
    (h024 : IsOuterNormal x {0, 2, 4} n024)
    (h025 : IsOuterNormal x {0, 2, 5} n025)
    (h035 : IsOuterNormal x {0, 3, 5} n035)
    (h036 : IsOuterNormal x {0, 3, 6} n036)
    (h123 : IsOuterNormal x {1, 2, 3} n123)
    (h124 : IsOuterNormal x {1, 2, 4} n124)
    (h136 : IsOuterNormal x {1, 3, 6} n136)
    (h235 : IsOuterNormal x {2, 3, 5} n235)
    (s123 : ⟪n123, u⟫ < 0) (s016 : ⟪n016, u⟫ < 0) (s014 : 0 < ⟪n014, u⟫) (s024 : 0 < ⟪n024, u⟫) (s025 : 0 < ⟪n025, u⟫) (s136 : ⟪n136, u⟫ < 0)
    (F1 : 0 < ⟪n235, u⟫) (n5 : ⟪n035, u⟫ ≠ 0) (n6 : ⟪n036, u⟫ ≠ 0) (n4 : ⟪n124, u⟫ ≠ 0)
    (l1 : g 0 < g 1) (z3 : g 3 < g 1) (z5 : g 5 < g 1) (z6 : g 6 < g 1) (w0 : g 3 < g 0) (L0 : g 5 < g 0) (M1 : g 6 < g 0)
    (wm : g 3 < g 2) (lW : g 1 < g 4) :
    IsLocallyRupert (univ.image x) := by
  have finish : ∀ (k : ℕ) (r : ZMod (k + 1) → Fin 7) (a b c q : ZMod (k + 1)), 2 ≤ k → Function.Injective r →
      HasOutline (n := 7) x u (k := k) r → (∀ i, i = a ∨ i = b ∨ i = c ∨ g (r i) < g (r b)) →
      (∀ i, i ≠ q → i ≠ q + 1 → g (r (i - 1)) < g (r i) ∨ g (r (i + 1)) < g (r i)) → IsLocallyRupert (univ.image x) :=
    fun _ r a b c q hk hr o hz hq => of_outline hx hk r hr o g hg a b c q hz hq
  have T10 : Side x u 1 0 := side h014 h016 s014 s016 1 0
  have S12' : 0 < ⟪n124, u⟫ → Side x u 2 1 := fun c => side h124 h123 c s123 2 1
  have T32 : Side x u 3 2 := side h235 h123 F1 s123 3 2
  rcases lt_or_gt_of_ne n5 with F5 | F5
  · have T05 : Side x (u) 0 5 := side h025 h035 s025 F5 0 5
    have T53 : Side x (u) 5 3 := side h235 h035 F1 F5 5 3
    rcases lt_or_gt_of_ne n4 with F4 | F4
    · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
      have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
      exact finish 5 ![0, 5, 3, 2, 4, 1] 3 5 4 1 (by norm_num)
          (show Function.Injective (![0, 5, 3, 2, 4, 1] : Fin 6 → Fin 7) by decide)
          ⟨U0, fun i => by fin_cases i <;> assumption⟩
          (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T21 : Side x (u) 2 1 := S12' F4
      exact finish 4 ![0, 5, 3, 2, 1] 3 4 4 1 (by norm_num)
          (show Function.Injective (![0, 5, 3, 2, 1] : Fin 5 → Fin 7) by decide)
          ⟨U0, fun i => by fin_cases i <;> assumption⟩
          (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
  · rcases lt_or_gt_of_ne n6 with F6 | F6
    · have T03 : Side x (u) 0 3 := side h035 h036 F5 F6 0 3
      rcases lt_or_gt_of_ne n4 with F4 | F4
      · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
        have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
        exact finish 4 ![0, 3, 2, 4, 1] 2 4 3 1 (by norm_num)
            (show Function.Injective (![0, 3, 2, 4, 1] : Fin 5 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T21 : Side x (u) 2 1 := S12' F4
        exact finish 3 ![0, 3, 2, 1] 2 3 3 1 (by norm_num)
            (show Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T06 : Side x (u) 0 6 := side h036 h016 F6 s016 0 6
      have T63 : Side x (u) 6 3 := side h036 h136 F6 s136 6 3
      rcases lt_or_gt_of_ne n4 with F4 | F4
      · have T24 : Side x (u) 2 4 := side h024 h124 s024 F4 2 4
        have T41 : Side x (u) 4 1 := side h014 h124 s014 F4 4 1
        exact finish 5 ![0, 6, 3, 2, 4, 1] 3 5 4 1 (by norm_num)
            (show Function.Injective (![0, 6, 3, 2, 4, 1] : Fin 6 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T21 : Side x (u) 2 1 := S12' F4
        exact finish 4 ![0, 6, 3, 2, 1] 3 4 4 1 (by norm_num)
            (show Function.Injective (![0, 6, 3, 2, 1] : Fin 5 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
/-- **The geometry of the pencil.** `u = m - I₀ l - N w` is perpendicular to `l`, where `N` is between `d₃ / b₃₂` and `b₂₃ / d₂`, and
`1 - N < I₀`. If in this view the cap `5` is below the hub and the cap `4` is above the hub, the solid is locally Rupert. There is no
condition on the lengths and angles.

Why: Turn the view a little, so that the corner `1` is above the hub. The outline is one of twelve polygons. The only possible second
valley is next to the corner `3`, between the caps `5` and `6`, and these two caps are not both at or below this corner. -/
theorem locallyRupert_of_view (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ N I₀ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : 1 ≤ d₁) (h23 : b₂₃ < d₂)
    (hN1 : d₃ / b₃₂ < N) (hN2 : N < b₂₃ / d₂) (hI : 1 - N < I₀)
    (perp : ⟪(x 2 - x 0) - I₀ • (x 1 - x 0) - N • (x 3 - x 0), x 1 - x 0⟫ = 0)
    (low : ⟪(x 2 - x 0) - I₀ • (x 1 - x 0) - N • (x 3 - x 0), x 5 - x 0⟫ < 0)
    (high : 0 < ⟪(x 2 - x 0) - I₀ • (x 1 - x 0) - N • (x 3 - x 0), x 4 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have hx := hS.injective
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set v4 := x 4 - x 0 with h4v
  set v5 := x 5 - x 0 with h5v
  set v6 := x 6 - x 0 with h6v
  obtain ⟨d, b, Tn⟩ := tent_of_solid hS
  obtain ⟨a1, a2, a3⟩ := numbers Tn n1
  obtain ⟨a4, a5, a6⟩ := numbers Tn.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers Tn.rot n3
  have d10 : 0 < d₁ := a1 ▸ Tn.ci.d0
  have d20 : 0 < d₂ := a4 ▸ Tn.cj.d0
  have d30 : 0 < d₃ := a7 ▸ Tn.ck.d0
  have b120 : 0 < b₁₂ := a2 ▸ Tn.ci.b0
  have b130 : 0 < b₁₃ := a3 ▸ Tn.ci.b1
  have b210 : 0 < b₂₁ := a5 ▸ Tn.cj.b0
  have b310 : 0 < b₃₁ := a8 ▸ Tn.ck.b0
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have p12 : d₁ * d₂ < b₁₂ * b₂₁ := by rw [a1, a2, a4, a5]; exact Tn.ij
  set D₁ := 1 - d₁ + b₁₂ + b₁₃ with hD1
  set D₂ := 1 - d₂ + b₂₁ + b₂₃ with hD2
  set D₃ := 1 - d₃ + b₃₁ + b₃₂ with hD3
  have D10 : 0 < D₁ := by
    have k := one_lt_D Tn.rot hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [hD1, a1, a2, a3]; linarith
  have D20 : 0 < D₂ := by
    have k := one_lt_D Tn hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [hD2, a4, a5, a6]; linarith
  have D30 : 0 < D₃ := by
    have k := one_lt_D Tn.rot.rot hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [hD3, a7, a8, a9]; linarith
  have E1 : b₁₂ • m + b₁₃ • w = d₁ • l + D₁ • v5 := by
    have k : x 0 + b₁₂ • x 2 + b₁₃ • x 3 = d₁ • x 1 + (1 + b₁₂ + b₁₃ - d₁) • x 5 := n1
    rw [hm, hw, hl, h5v, hD1]; linear_combination (norm := module) k
  have E2 : b₂₁ • l + b₂₃ • w = d₂ • m + D₂ • v6 := by
    have k : x 0 + b₂₁ • x 1 + b₂₃ • x 3 = d₂ • x 2 + (1 + b₂₁ + b₂₃ - d₂) • x 6 := n2
    rw [hm, hw, hl, h6v, hD2]; linear_combination (norm := module) k
  have E3 : b₃₁ • l + b₃₂ • m = d₃ • w + D₃ • v4 := by
    have k : x 0 + b₃₁ • x 1 + b₃₂ • x 2 = d₃ • x 3 + (1 + b₃₁ + b₃₂ - d₃) • x 4 := n3
    rw [hm, hw, hl, h4v, hD3]; linear_combination (norm := module) k
  -- the normals
  have diff : ∀ (n : ℝ³) (i k : Fin 7), ⟪n, x i - x k⟫ = ⟪n, x i - x 0⟫ - ⟪n, x k - x 0⟫ := fun n i k => by
    rw [← inner_sub_right, sub_sub_sub_cancel_right]
  have zero : ∀ n : ℝ³, ⟪n, x 0 - x 0⟫ = 0 := fun n => by rw [sub_self, inner_zero_right]
  have app : ∀ (n u v u' v' : ℝ³) (α β γ δ : ℝ), α • u + β • v = γ • u' + δ • v' →
      α * ⟪n, u⟫ + β * ⟪n, v⟫ = γ * ⟪n, u'⟫ + δ * ⟪n, v'⟫ := fun n u v u' v' α β γ δ e => by
    have := congrArg (fun y => ⟪n, y⟫) e
    simpa only [inner_add_right, real_inner_smul_right] using this
  obtain ⟨n016, h016⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨n014, h014⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨n024, h024⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨n025, h025⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨n035, h035⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨n036, h036⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨n123, h123⟩ := hS {1, 2, 3} (by decide)
  obtain ⟨n124, h124⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨n136, h136⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨n235, h235⟩ := hS {2, 3, 5} (by decide)
  set r := b₂₃ / d₂ with hr
  set h := d₃ / b₃₂ with hh
  set s := d₂ / b₂₁ with hs
  set p := b₁₂ / d₁ with hp
  set q := b₁₃ / d₁ with hq
  set t := d₃ / b₃₁ with ht
  have h0 : 0 < h := div_pos d30 b320
  have r1 : r < 1 := (div_lt_one d20).2 h23
  have t0 : 0 < t := div_pos d30 b310
  have s0 : 0 < s := div_pos d20 b210
  have p0 : 0 < p := div_pos b120 d10
  have q0 : 0 < q := div_pos b130 d10
  have sp : s < p := by
    rw [hs, hp, div_lt_div_iff₀ b210 d10]; linarith
  have r2 : b₂₃ = r * d₂ := by rw [hr, div_mul_cancel₀ _ d20.ne']
  have s2 : d₂ = s * b₂₁ := by rw [hs, div_mul_cancel₀ _ b210.ne']
  have h3 : d₃ = h * b₃₂ := by rw [hh, div_mul_cancel₀ _ b320.ne']
  have t3 : d₃ = t * b₃₁ := by rw [ht, div_mul_cancel₀ _ b310.ne']
  have p2 : b₁₂ = p * d₁ := by rw [hp, div_mul_cancel₀ _ d10.ne']
  have q2 : b₁₃ = q * d₁ := by rw [hq, div_mul_cancel₀ _ d10.ne']
  have f136 : ∃ c : ℝ, 0 < c ∧ ⟪n136, l⟫ = c ∧ ⟪n136, w⟫ = c ∧ d₂ * ⟪n136, m⟫ = (d₂ - 1) * c := by
    have o3 := on h136 3 1
    have o6 := on h136 6 1
    have o0 := off h136 0 1
    rw [diff, ← hw, ← hl] at o3
    rw [diff, ← h6v, ← hl] at o6
    rw [diff, zero, ← hl] at o0
    have k := app n136 _ _ _ _ _ _ _ _ E2
    have e3 : ⟪n136, w⟫ = ⟪n136, l⟫ := by linarith
    have e6 : ⟪n136, v6⟫ = ⟪n136, l⟫ := by linarith
    rw [e3, e6] at k
    exact ⟨_, by linarith, rfl, e3, by rw [hD2] at k; linear_combination -k⟩
  have f016 : ∃ c : ℝ, c < 0 ∧ ⟪n016, l⟫ = 0 ∧ ⟪n016, w⟫ = c ∧ ⟪n016, m⟫ = r * c := by
    have o1 := on h016 1 0
    have o6 := on h016 6 0
    have o3 := off h016 3 0
    rw [← hl] at o1
    rw [← h6v] at o6
    rw [← hw] at o3
    have k := app n016 _ _ _ _ _ _ _ _ E2
    rw [o1, o6, r2] at k
    exact ⟨_, o3, o1, rfl, mul_left_cancel₀ d20.ne' (by linear_combination -k)⟩
  have f036 : ∃ c : ℝ, c < 0 ∧ ⟪n036, w⟫ = 0 ∧ ⟪n036, m⟫ = c ∧ ⟪n036, l⟫ = s * c := by
    have o3 := on h036 3 0
    have o6 := on h036 6 0
    have o2 := off h036 2 0
    rw [← hw] at o3
    rw [← h6v] at o6
    rw [← hm] at o2
    have k := app n036 _ _ _ _ _ _ _ _ E2
    rw [o3, o6] at k
    exact ⟨_, o2, o3, rfl, mul_left_cancel₀ b210.ne' (by linear_combination k + ⟪n036, m⟫ * s2)⟩
  have f123 : ∃ c : ℝ, 0 < c ∧ ⟪n123, l⟫ = c ∧ ⟪n123, m⟫ = c ∧ ⟪n123, w⟫ = c := by
    have o2 := on h123 2 1
    have o3 := on h123 3 1
    have o0 := off h123 0 1
    rw [diff, ← hm, ← hl] at o2
    rw [diff, ← hw, ← hl] at o3
    rw [diff, zero, ← hl] at o0
    exact ⟨_, by linarith, rfl, by linarith, by linarith⟩
  have f235 : ∃ c : ℝ, 0 < c ∧ ⟪n235, m⟫ = c ∧ ⟪n235, w⟫ = c ∧ d₁ * ⟪n235, l⟫ = (d₁ - 1) * c := by
    have o3 := on h235 3 2
    have o5 := on h235 5 2
    have o0 := off h235 0 2
    rw [diff, ← hw, ← hm] at o3
    rw [diff, ← h5v, ← hm] at o5
    rw [diff, zero, ← hm] at o0
    have k := app n235 _ _ _ _ _ _ _ _ E1
    have e3 : ⟪n235, w⟫ = ⟪n235, m⟫ := by linarith
    have e5 : ⟪n235, v5⟫ = ⟪n235, m⟫ := by linarith
    rw [e3, e5] at k
    exact ⟨_, by linarith, rfl, e3, by rw [hD1] at k; linear_combination -k⟩
  have f124 : ∃ c : ℝ, 0 < c ∧ ⟪n124, l⟫ = c ∧ ⟪n124, m⟫ = c ∧ d₃ * ⟪n124, w⟫ = (d₃ - 1) * c := by
    have o2 := on h124 2 1
    have o4 := on h124 4 1
    have o0 := off h124 0 1
    rw [diff, ← hm, ← hl] at o2
    rw [diff, ← h4v, ← hl] at o4
    rw [diff, zero, ← hl] at o0
    have k := app n124 _ _ _ _ _ _ _ _ E3
    have e2 : ⟪n124, m⟫ = ⟪n124, l⟫ := by linarith
    have e4 : ⟪n124, v4⟫ = ⟪n124, l⟫ := by linarith
    rw [e2, e4] at k
    exact ⟨_, by linarith, rfl, e2, by rw [hD3] at k; linear_combination -k⟩
  have f024 : ∃ c : ℝ, c < 0 ∧ ⟪n024, m⟫ = 0 ∧ ⟪n024, l⟫ = c ∧ t * ⟪n024, w⟫ = c := by
    have o2 := on h024 2 0
    have o4 := on h024 4 0
    have o1 := off h024 1 0
    rw [← hm] at o2
    rw [← h4v] at o4
    rw [← hl] at o1
    have k := app n024 _ _ _ _ _ _ _ _ E3
    rw [o2, o4] at k
    exact ⟨_, o1, o2, rfl, mul_left_cancel₀ b310.ne' (by linear_combination -k - ⟪n024, w⟫ * t3)⟩
  have f014 : ∃ c : ℝ, c < 0 ∧ ⟪n014, l⟫ = 0 ∧ ⟪n014, w⟫ = c ∧ ⟪n014, m⟫ = h * c := by
    have o1 := on h014 1 0
    have o4 := on h014 4 0
    have o3 := off h014 3 0
    rw [← hl] at o1
    rw [← h4v] at o4
    rw [← hw] at o3
    have k := app n014 _ _ _ _ _ _ _ _ E3
    rw [o1, o4] at k
    exact ⟨_, o3, o1, rfl, mul_left_cancel₀ b320.ne' (by linear_combination k + ⟪n014, w⟫ * h3)⟩
  have f025 : ∃ c : ℝ, c < 0 ∧ ⟪n025, m⟫ = 0 ∧ ⟪n025, w⟫ = c ∧ ⟪n025, l⟫ = q * c := by
    have o2 := on h025 2 0
    have o5 := on h025 5 0
    have o3 := off h025 3 0
    rw [← hm] at o2
    rw [← h5v] at o5
    rw [← hw] at o3
    have k := app n025 _ _ _ _ _ _ _ _ E1
    rw [o2, o5] at k
    exact ⟨_, o3, o2, rfl, mul_left_cancel₀ d10.ne' (by linear_combination -k + ⟪n025, w⟫ * q2)⟩
  have f035 : ∃ c : ℝ, c < 0 ∧ ⟪n035, w⟫ = 0 ∧ ⟪n035, m⟫ = c ∧ ⟪n035, l⟫ = p * c := by
    have o3 := on h035 3 0
    have o5 := on h035 5 0
    have o2 := off h035 2 0
    rw [← hw] at o3
    rw [← h5v] at o5
    rw [← hm] at o2
    have k := app n035 _ _ _ _ _ _ _ _ E1
    rw [o3, o5] at k
    exact ⟨_, o2, o3, rfl, mul_left_cancel₀ d10.ne' (by linear_combination -k + ⟪n035, m⟫ * p2)⟩
  -- the heights of the corners and the caps in the view `m - I l - N w`
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ³, U = fun I => m - I • l - N • w := ⟨_, rfl⟩
  have nU : ∀ (n : ℝ³) I, ⟪n, U I⟫ = ⟪n, m⟫ - I * ⟪n, l⟫ - N * ⟪n, w⟫ := fun n I => by
    simp only [hU, inner_sub_right, real_inner_smul_right]
  have e5 : ∀ I, D₁ * ⟪U I, v5⟫ = -d₁ * ⟪U I, l⟫ + b₁₂ * ⟪U I, m⟫ + b₁₃ * ⟪U I, w⟫ := fun I => by
    linear_combination -(app (U I) _ _ _ _ _ _ _ _ E1)
  have e6 : ∀ I, D₂ * ⟪U I, v6⟫ = b₂₁ * ⟪U I, l⟫ - d₂ * ⟪U I, m⟫ + b₂₃ * ⟪U I, w⟫ := fun I => by
    linear_combination -(app (U I) _ _ _ _ _ _ _ _ E2)
  have cU : ∀ z : ℝ³, Continuous fun I => ⟪U I, z⟫ := fun z => by rw [hU]; fun_prop
  replace perp : ⟪U I₀, l⟫ = 0 := by rw [hU]; exact perp
  replace low : ⟪U I₀, v5⟫ < 0 := by rw [hU]; exact low
  replace high : 0 < ⟪U I₀, v4⟫ := by rw [hU]; exact high
  have N1 : N < 1 := hN2.trans r1
  have N0 : 0 < N := h0.trans hN1
  have U00 : U I₀ ≠ 0 := fun k => by
    rw [k, inner_zero_left] at high; exact high.false
  -- the signs at the limit
  have sq : 0 < ⟪U I₀, m⟫ - N * ⟪U I₀, w⟫ := by
    have k := real_inner_self_pos.2 U00
    rwa [nU, perp, mul_zero, sub_zero] at k
  have b0 : ⟪U I₀, w⟫ < 0 := by
    by_contra c
    rw [not_lt] at c
    have k5 := mul_neg_of_pos_of_neg D10 low
    rw [e5, perp, mul_zero, zero_add] at k5
    have := mul_nonneg b130.le c
    have := mul_nonneg N0.le c
    have := mul_nonneg b120.le (show 0 ≤ ⟪U I₀, m⟫ by linarith)
    linarith
  have ab : ⟪U I₀, w⟫ < ⟪U I₀, m⟫ := by
    have := mul_neg_of_pos_of_neg (sub_pos.2 N1) b0
    linear_combination sq + this
  have M0 : ⟪U I₀, v6⟫ < 0 := by
    refine neg_of_mul_neg_right (?_ : D₂ * ⟪U I₀, v6⟫ < 0) D20.le
    rw [e6, perp, r2]
    have k := mul_neg_of_pos_of_neg (sub_pos.2 hN2) b0
    have := mul_pos d20 (show 0 < ⟪U I₀, m⟫ - r * ⟪U I₀, w⟫ by linear_combination sq + k)
    linear_combination this
  have La : ⟪U I₀, v5⟫ < ⟪U I₀, m⟫ := by
    rcases lt_or_ge ⟪U I₀, m⟫ 0 with a0 | a0
    swap
    · exact low.trans_le a0
    refine lt_of_mul_lt_mul_left ?_ D10.le
    rw [e5, perp, hD1]
    have h1 := mul_pos b130 (sub_pos.2 ab)
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 c1) a0.le
    linear_combination h2 + h1
  have wLM : ⟪U I₀, w⟫ < ⟪U I₀, v5⟫ ∨ ⟪U I₀, w⟫ < ⟪U I₀, v6⟫ := by
    rcases lt_or_ge ⟪U I₀, w⟫ ⟪U I₀, v5⟫ with k | k
    · exact Or.inl k
    refine Or.inr (sub_pos.1 (pos_of_mul_pos_right (?_ : 0 < b₁₂ * D₂ * (⟪U I₀, v6⟫ - ⟪U I₀, w⟫)) (mul_pos b120 D20).le))
    have k5 := mul_le_mul_of_nonneg_left k D10.le
    rw [e5, perp, mul_zero, zero_add] at k5
    have k6 := e6 I₀
    rw [perp, mul_zero, zero_sub] at k6
    have h1 := mul_le_mul_of_nonneg_left k5 d20.le
    have h2 := mul_neg_of_pos_of_neg (show 0 < d₂ + b₁₂ + (b₁₂ * b₂₁ - d₁ * d₂) by linarith) b0
    rw [hD1] at h1
    rw [hD2] at k6 ⊢
    linear_combination h1 + h2 - b₁₂ * k6
  -- a small turn
  have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f I₀ < g I₀ → ∀ᶠ I in 𝓝[<] I₀, f I < g I := fun f g cf cg k =>
    (cf.continuousAt.eventually_lt cg.continuousAt k).filter_mono nhdsWithin_le_nhds
  have ne : ∀ z : ℝ, ∀ᶠ I in 𝓝[<] I₀, I ≠ z := fun z => by
    rcases eq_or_ne z I₀ with rfl | k
    · filter_upwards [self_mem_nhdsWithin] with I hI using ne_of_lt hI
    · exact (eventually_ne_nhds k.symm).filter_mono nhdsWithin_le_nhds
  have ne1 : ∀ᶠ I in 𝓝[<] I₀, 1 - N - I * ((d₁ - 1) / d₁) ≠ 0 := by
    rcases eq_or_ne ((d₁ - 1) / d₁) 0 with k | k
    · exact Eventually.of_forall fun I => by rw [k, mul_zero, sub_zero]; exact (sub_pos.2 N1).ne'
    · filter_upwards [ne ((1 - N) / ((d₁ - 1) / d₁))] with I hI c
      exact hI (by rw [eq_div_iff k]; linarith)
  have evw : ∀ᶠ I in 𝓝[<] I₀, ⟪U I, w⟫ < ⟪U I, v5⟫ ∨ ⟪U I, w⟫ < ⟪U I, v6⟫ := by
    rcases wLM with k | k
    · exact (ev _ _ (cU w) (cU v5) k).mono fun _ => Or.inl
    · exact (ev _ _ (cU w) (cU v6) k).mono fun _ => Or.inr
  have all : ∀ᶠ I in 𝓝[<] I₀, I < I₀ ∧ 1 - N < I ∧ ⟪U I, v5⟫ < 0 ∧ (⟪U I, w⟫ < ⟪U I, v5⟫ ∨ ⟪U I, w⟫ < ⟪U I, v6⟫) ∧ ⟪U I, v6⟫ < 0 ∧
      ⟪U I, v5⟫ < ⟪U I, m⟫ ∧ ⟪U I, w⟫ < ⟪U I, m⟫ ∧ ⟪U I, w⟫ < 0 ∧ 0 < ⟪U I, v4⟫ ∧ ⟪U I, l⟫ < ⟪U I, v4⟫ ∧ I ≠ 1 / p ∧ I ≠ 1 / s ∧
      1 - N - I * ((d₁ - 1) / d₁) ≠ 0 ∧ I ≠ 1 - N * ((d₃ - 1) / d₃) := by
    filter_upwards [self_mem_nhdsWithin, ev (fun _ => 1 - N) id continuous_const continuous_id hI,
      ev _ (fun _ => 0) (cU v5) continuous_const low, evw, ev _ (fun _ => 0) (cU v6) continuous_const M0,
      ev _ _ (cU v5) (cU m) La, ev _ _ (cU w) (cU m) ab, ev _ (fun _ => 0) (cU w) continuous_const b0, ev (fun _ => 0) _ continuous_const (cU v4) high,
      ev _ _ (cU l) (cU v4) (perp ▸ high), ne (1 / p), ne (1 / s), ne1, ne (1 - N * ((d₃ - 1) / d₃))]
      with I q1 q2 q3 q4 q5 q6 q7 wb q8 q9 q10 q11 q12 q13
    exact ⟨q1, q2, q3, q4, q5, q6, q7, wb, q8, q9, q10, q11, q12, q13⟩
  obtain ⟨I, II, IN, L0, wLM', M1, Lm, wm, w0, W0, lW, ip, is, i1, i3⟩ := all.exists
  have l0 : 0 < ⟪U I, l⟫ := by
    have T : 0 < ⟪l, l⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
    have e : ⟪U I, l⟫ = ⟪U I₀, l⟫ + (I₀ - I) * ⟪l, l⟫ := by
      simp only [real_inner_comm l, nU]; ring
    rw [e, perp, zero_add]
    exact mul_pos (sub_pos.2 II) T
  have I0 : 0 < I := (sub_pos.2 N1).trans IN
  -- the faces
  have s123 : ⟪n123, U I⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f123
    have e : ⟪n123, U I⟫ = c * (1 - N - I) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_neg_of_pos_of_neg c0 (by linarith)
  have U0 : U I ≠ 0 := fun k => by rw [k, inner_zero_right] at s123; exact s123.false
  have s016 : ⟪n016, U I⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f016
    have e : ⟪n016, U I⟫ = c * (r - N) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_neg_of_neg_of_pos c0 (sub_pos.2 hN2)
  have s014 : 0 < ⟪n014, U I⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f014
    have e : ⟪n014, U I⟫ = c * (h - N) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_pos_of_neg_of_neg c0 (sub_neg.2 hN1)
  have s024 : 0 < ⟪n024, U I⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f024
    refine pos_of_mul_pos_right (?_ : 0 < t * ⟪n024, U I⟫) t0.le
    have e : t * ⟪n024, U I⟫ = -c * (I * t + N) := by rw [nU, e1, e2]; linear_combination (-N) * e3
    rw [e]; exact mul_pos (neg_pos.2 c0) (add_pos (mul_pos I0 t0) N0)
  have s025 : 0 < ⟪n025, U I⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f025
    have e : ⟪n025, U I⟫ = -c * (I * q + N) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_pos (neg_pos.2 c0) (add_pos (mul_pos I0 q0) N0)
  have s136 : ⟪n136, U I⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f136
    refine neg_of_mul_neg_right (?_ : d₂ * ⟪n136, U I⟫ < 0) d20.le
    have e : d₂ * ⟪n136, U I⟫ = c * (d₂ * (1 - N - I) - 1) := by
      rw [nU, e1, e2]; linear_combination e3
    rw [e]
    have := mul_neg_of_pos_of_neg d20 (show 1 - N - I < 0 by linarith)
    exact mul_neg_of_pos_of_neg c0 (by linarith)
  have s235 : ∃ c : ℝ, 0 < c ∧ ⟪n235, U I⟫ = c * (1 - N - I * ((d₁ - 1) / d₁)) := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f235
    have e4 : ⟪n235, l⟫ = (d₁ - 1) / d₁ * c := by
      rw [div_mul_eq_mul_div, eq_div_iff d10.ne', mul_comm, e3]
    exact ⟨c, c0, by rw [nU, e1, e2, e4]; ring⟩
  have s124 : ∃ c : ℝ, 0 < c ∧ ⟪n124, U I⟫ = c * (1 - N * ((d₃ - 1) / d₃) - I) := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f124
    have e4 : ⟪n124, w⟫ = (d₃ - 1) / d₃ * c := by
      rw [div_mul_eq_mul_div, eq_div_iff d30.ne', mul_comm, e3]
    exact ⟨c, c0, by rw [nU, e1, e2, e4]; ring⟩
  have s035 : ∃ c : ℝ, c < 0 ∧ ⟪n035, U I⟫ = c * (1 - p * I) := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f035
    exact ⟨c, c0, by rw [nU, e1, e2, e3]; ring⟩
  have s036 : ∃ c : ℝ, c < 0 ∧ ⟪n036, U I⟫ = c * (1 - s * I) := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f036
    exact ⟨c, c0, by rw [nU, e1, e2, e3]; ring⟩
  -- the heights
  obtain ⟨g, hg⟩ : ∃ g : Fin 7 → ℝ, ∀ j, g j = ⟪U I, x j - x 0⟫ := ⟨_, fun _ => rfl⟩
  have g0 : g 0 = 0 := by rw [hg, zero]
  have g1 : g 1 = ⟪U I, l⟫ := hg 1
  have g2 : g 2 = ⟪U I, m⟫ := hg 2
  have g3 : g 3 = ⟪U I, w⟫ := hg 3
  have g4 : g 4 = ⟪U I, v4⟫ := hg 4
  have g5 : g 5 = ⟪U I, v5⟫ := hg 5
  have g6 : g 6 = ⟪U I, v6⟫ := hg 6
  rw [← g0, ← g5] at L0
  rw [← g3, ← g5, ← g6] at wLM'
  rw [← g3, ← g0] at w0
  rw [← g6, ← g0] at M1
  rw [← g5, ← g2] at Lm
  rw [← g3, ← g2] at wm
  rw [← g1, ← g4] at lW
  have l1 : g 0 < g 1 := by rw [g0, g1]; exact l0
  have z3 : g 3 < g 1 := w0.trans l1
  have z5 : g 5 < g 1 := L0.trans l1
  have z6 : g 6 < g 1 := M1.trans l1
  -- the outlines
  obtain ⟨c5, c50, e5'⟩ := s035
  obtain ⟨c6, c60, e6'⟩ := s036
  obtain ⟨c1', c10, e1'⟩ := s235
  obtain ⟨c3', c30, e3'⟩ := s124
  have n1 : ⟪n235, U I⟫ ≠ 0 := by rw [e1']; exact mul_ne_zero c10.ne' i1
  have n5 : ⟪n035, U I⟫ ≠ 0 := by
    rw [e5']; exact mul_ne_zero c50.ne (sub_ne_zero.2 fun k => ip (by rw [eq_div_iff p0.ne', mul_comm]; exact k.symm))
  have n6 : ⟪n036, U I⟫ ≠ 0 := by
    rw [e6']; exact mul_ne_zero c60.ne (sub_ne_zero.2 fun k => is (by rw [eq_div_iff s0.ne', mul_comm]; exact k.symm))
  have n4 : ⟪n124, U I⟫ ≠ 0 := by
    rw [e3']; exact mul_ne_zero c30.ne' fun k => i3 (by linarith)
  rcases lt_or_gt_of_ne n1 with F1 | F1
  · exact hN (outlines_hidden x (U I) hx U0 g hg h016 h014 h024 h025 h035 h036 h123 h124 h136 h235
      s123 s016 s014 s024 s025 s136 F1 n5 n6 n4 l1 z3 z5 z6 w0 L0 M1 Lm lW wLM')
  · exact hN (outlines_visible x (U I) hx U0 g hg h016 h014 h024 h025 h035 h036 h123 h124 h136 h235
      s123 s016 s014 s024 s025 s136 F1 n5 n6 n4 l1 z3 z5 z6 w0 L0 M1 wm lW)

/-- One row. Let `j` be a corner of the base and `i`, `k` the other two, `T = d_k / b_kj` and `q = b_jk / d_j`. If `T < q ≤ 1` and the
solid is not locally Rupert, then the corner `i` is not below the hub in the view `x_j - (1 - T) x_i - T x_k`. -/
theorem row {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7} (H : Tent x d b i j k p q r)
    (hx : Function.Injective x) (hN : ¬ IsLocallyRupert (univ.image x)) (Tq : d k / b k j < b j k / d j) (q1 : b j k ≤ d j) :
    0 ≤ ⟪x i - x 0, view x i j k (1 - d k / b k j) (d k / b k j)⟫ := by
  have di := H.ci.d0
  have dj := H.cj.d0
  have dk := H.ck.d0
  have bij := H.ci.b0
  have bkj := H.ck.b1
  have bji := H.cj.b0
  have fold := folds H hx hN
  have sp : d i / b i j < b j i / d j := by rw [div_lt_div_iff₀ bij dj]; linarith [H.ij]
  have T1 : d k / b k j < 1 := Tq.trans_le ((div_le_one dj).2 q1)
  have T0 : 0 < d k / b k j := div_pos dk bkj
  have u1 : b i j * (d i / b i j) = d i := mul_div_cancel₀ _ bij.ne'
  have u2 : b k j * (d k / b k j) = d k := mul_div_cancel₀ _ bkj.ne'
  have u3 : d j * (b j i / d j) = b j i := mul_div_cancel₀ _ dj.ne'
  have u4 : d j * (b j k / d j) = b j k := mul_div_cancel₀ _ dj.ne'
  set s := d i / b i j
  set T := d k / b k j
  have c : Continuous fun ε : ℝ => ⟪x i - x 0, view x i j k (1 - T - 2 * ε) (T + ε)⟫ := by unfold view; fun_prop
  have pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have k := Minimality.TricappedInterval.lim0 c (by
    filter_upwards [pos, ev0 (f := fun ε => 1 - T - 2 * ε) (by fun_prop) (by simp only [mul_zero, sub_zero]; linarith),
      ev0 (f := fun ε => b j k / d j - (T + ε)) (by fun_prop) (by simp only [add_zero]; linarith),
      ev0 (f := fun ε => 1 - d j * ε) (by fun_prop) (by simp)] with ε e0 e1 e2 e3
    refine (quad H hN (α := 1 - T - 2 * ε) (β := T + ε) ⟨e1, add_pos T0 e0, by linarith, ?_⟩ ?_ ?_ ?_ ?_).1
    · rw [show 1 - (1 - T - 2 * ε) - (T + ε) = ε by ring]; linarith
    · have h := mul_lt_mul_of_pos_left (show 1 - T - 2 * ε < s by linarith) bij
      rwa [u1] at h
    · have h := mul_lt_mul_of_pos_left (show T < T + ε by linarith) bkj
      rwa [u2] at h
    · have h := mul_lt_mul_of_pos_left (show 1 - T - 2 * ε < b j i / d j by linarith) dj
      rwa [u3] at h
    · have h := mul_lt_mul_of_pos_left (show T + ε < b j k / d j by linarith) dj
      rwa [u4] at h)
  simpa only [mul_zero, sub_zero, add_zero] using k

/-- **A tetrahedron with three caps with `1 ≤ d₁`** is locally Rupert, if `b₁₂ < d₁`, `b₁₃ < d₁`, `b₂₃ < d₂`, and
the projections of the caps `5` and `6` perpendicular to the edge `01` have a positive product.

Why: Look perpendicular to that edge, along `m - N w - I l` for `N` between `d₃ / b₃₂` and `b₂₃ / d₂`. The product of the two caps says
that the cap `5` is below the hub at the upper end. So there is an `N` in this range in which the cap `5` is below the hub and the cap `4`
is above it, and `locallyRupert_of_view` applies: the inequalities that hold for every solid which is not locally Rupert give
`1 - N < I`. -/
private theorem locallyRupert (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ)
    (hS : ∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} :
      Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c1 : 1 ≤ d₁) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂)
    (pos : ⟪x 5 - x 0, x 1 - x 0⟫ * ⟪x 6 - x 0, x 1 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 1 - x 0, x 1 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have hS' : Solid x := hS
  have hx := hS'.injective
  set L : Letters := ⟨d₁, b₁₂, b₁₃, d₂, b₂₁, b₂₃, d₃, b₃₁, b₃₂, ⟪x 1 - x 0, x 1 - x 0⟫, ⟪x 2 - x 0, x 2 - x 0⟫,
    ⟪x 3 - x 0, x 3 - x 0⟫, ⟪x 1 - x 0, x 2 - x 0⟫, ⟪x 1 - x 0, x 3 - x 0⟫, ⟪x 2 - x 0, x 3 - x 0⟫⟩ with hL
  have M : Model x L := ⟨hx, hS', n1, n2, n3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have G := M.gram
  obtain ⟨d, b, Tn⟩ := tent_of_solid hS'
  obtain ⟨a1, a2, a3⟩ := numbers Tn n1
  obtain ⟨a4, a5, a6⟩ := numbers Tn.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers Tn.rot n3
  have d10 : 0 < d₁ := a1 ▸ Tn.ci.d0
  have d20 : 0 < d₂ := a4 ▸ Tn.cj.d0
  have d30 : 0 < d₃ := a7 ▸ Tn.ck.d0
  have b120 : 0 < b₁₂ := a2 ▸ Tn.ci.b0
  have b130 : 0 < b₁₃ := a3 ▸ Tn.ci.b1
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have p23 : d₂ * d₃ < b₂₃ * b₃₂ := by rw [a4, a6, a7, a9]; exact Tn.jk
  have hr' : d₃ / b₃₂ < b₂₃ / d₂ := by rw [div_lt_div_iff₀ b320 d20]; linarith
  -- the two metric inequalities
  have y0 : ⟪x 1 - x 0, x 3 - x 0⟫ < ⟪x 1 - x 0, x 2 - x 0⟫ :=
    (Minimality.PathInTheBasePlane.order Tn hx hN (by rw [← a2, ← a1]; exact h12.le) (by rw [← a3, ← a1]; exact h13.le)
      (by rw [← a6, ← a4]; exact h23.le)).2.1.1
  have rowB := row Tn hx hN (by rw [← a7, ← a9, ← a6, ← a4]; exact hr') (by rw [← a6, ← a4]; exact h23.le)
  rw [← a7, ← a9] at rowB
  set l := x 1 - x 0 with hl
  set m := x 2 - x 0 with hm
  set w := x 3 - x 0 with hw
  set v4 := x 4 - x 0 with h4v
  set v5 := x 5 - x 0 with h5v
  set v6 := x 6 - x 0 with h6v
  set h := d₃ / b₃₂ with hh
  set r := b₂₃ / d₂ with hr
  have h0 : 0 < h := div_pos d30 b320
  have r1 : r < 1 := (div_lt_one d20).2 h23
  have h1 : h < 1 := hr'.trans r1
  have B : (1 - h) * (⟪l, l⟫ - ⟪l, w⟫) ≤ ⟪l, m⟫ - ⟪l, w⟫ := by
    have k : 0 ≤ ⟪l, m - (1 - h) • l - h • w⟫ := rowB
    simp only [inner_sub_right, real_inner_smul_right] at k
    linear_combination k
  set T := ⟪l, l⟫ with hT
  have T0 : 0 < T := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  clear_value l m w v4 v5 v6 T
  -- the pencil `a - N c` of views perpendicular to `l`
  set a := m - (⟪l, m⟫ / T) • l with ha
  set c := w - (⟪l, w⟫ / T) • l with hc
  have pe : ∀ N : ℝ, a - N • c = m - (⟪l, m - N • w⟫ / T) • l - N • w := fun N => by
    rw [ha, hc, inner_sub_right, real_inner_smul_right]; module
  have perp : ∀ N : ℝ, ⟪a - N • c, l⟫ = 0 := fun N => by
    rw [pe, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, ← hT, div_mul_cancel₀ _ T0.ne',
      inner_sub_right, real_inner_smul_right, real_inner_comm l m, real_inner_comm l w]
    ring
  have far : ∀ N : ℝ, h < N → N < 1 → 1 - N < ⟪l, m - N • w⟫ / T := fun N hN1 hN2 => by
    rw [lt_div_iff₀ T0, inner_sub_right, real_inner_smul_right]
    rcases le_or_gt (T - ⟪l, w⟫) 0 with k | k
    · have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hN2.le) k
      linear_combination this + y0
    · have := mul_lt_mul_of_pos_right (show 1 - N < 1 - h by linarith) k
      linear_combination this + B
  have E1 : b₁₂ • m + b₁₃ • w = d₁ • l + (1 - d₁ + b₁₂ + b₁₃) • v5 := by
    have k : x 0 + b₁₂ • x 2 + b₁₃ • x 3 = d₁ • x 1 + (1 + b₁₂ + b₁₃ - d₁) • x 5 := n1
    rw [hm, hw, hl, h5v]; linear_combination (norm := module) k
  have E2 : b₂₁ • l + b₂₃ • w = d₂ • m + (1 - d₂ + b₂₁ + b₂₃) • v6 := by
    have k : x 0 + b₂₁ • x 1 + b₂₃ • x 3 = d₂ • x 2 + (1 + b₂₁ + b₂₃ - d₂) • x 6 := n2
    rw [hm, hw, hl, h6v]; linear_combination (norm := module) k
  have E3 : b₃₁ • l + b₃₂ • m = d₃ • w + (1 - d₃ + b₃₁ + b₃₂) • v4 := by
    have k : x 0 + b₃₁ • x 1 + b₃₂ • x 2 = d₃ • x 3 + (1 + b₃₁ + b₃₂ - d₃) • x 4 := n3
    rw [hm, hw, hl, h4v]; linear_combination (norm := module) k
  have D1 : 0 < 1 - d₁ + b₁₂ + b₁₃ := by
    have k := one_lt_D Tn.rot hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [a1, a2, a3]; linarith
  have D2 : 0 < 1 - d₂ + b₂₁ + b₂₃ := by
    have k := one_lt_D Tn hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [a4, a5, a6]; linarith
  have D3 : 0 < 1 - d₃ + b₃₁ + b₃₂ := by
    have k := one_lt_D Tn.rot.rot hx hN
    simp only [Minimality.TricappedInterval.D] at k
    rw [a7, a8, a9]; linarith
  have e5 : ∀ N : ℝ, (1 - d₁ + b₁₂ + b₁₃) * ⟪a - N • c, v5⟫ = b₁₂ * ⟪a - N • c, m⟫ + b₁₃ * ⟪a - N • c, w⟫ := fun N => by
    have k := congrArg (fun y => ⟪a - N • c, y⟫) E1
    simp only [inner_add_right, real_inner_smul_right, perp] at k
    linear_combination -k
  have e4 : ∀ N : ℝ, (1 - d₃ + b₃₁ + b₃₂) * ⟪a - N • c, v4⟫ = b₃₂ * (⟪a - N • c, m⟫ - h * ⟪a - N • c, w⟫) := fun N => by
    have k := congrArg (fun y => ⟪a - N • c, y⟫) E3
    simp only [inner_add_right, real_inner_smul_right, perp] at k
    have e : b₃₂ * h = d₃ := mul_div_cancel₀ _ b320.ne'
    linear_combination -k + ⟪a - N • c, w⟫ * e
  have sq : ∀ N : ℝ, 0 < ⟪a - N • c, m⟫ - N * ⟪a - N • c, w⟫ := fun N => by
    have ne : a - N • c ≠ 0 := fun k => by
      have q := G (-(⟪l, m - N • w⟫ / T)) 1 (-N) (fun k => one_ne_zero k.2.1)
      have z : ⟪a - N • c, a - N • c⟫ = 0 := by rw [k, inner_zero_left]
      rw [pe] at z
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm l m,
        real_inner_comm l w, real_inner_comm m w, ← hT] at z q
      simp only [hL] at q
      linarith
    have k := real_inner_self_pos.2 ne
    have e : ⟪a - N • c, a - N • c⟫ = ⟪a - N • c, m⟫ - N * ⟪a - N • c, w⟫ := by
      conv_lhs => arg 3; rw [pe]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, perp]; ring
    rwa [e] at k
  have neg : ∀ N : ℝ, 0 < N → ⟪a - N • c, v5⟫ ≤ 0 → ⟪a - N • c, w⟫ < 0 := fun N N0 k => by
    by_contra q
    rw [not_lt] at q
    have k1 := mul_nonpos_of_nonneg_of_nonpos D1.le k
    rw [e5] at k1
    have := mul_nonneg b130.le q
    have := mul_nonneg N0.le q
    have := mul_pos b120 (show 0 < ⟪a - N • c, m⟫ by linarith [sq N])
    linarith
  -- the product of the two caps is the height of the cap `5` at the end `r` of the pencil
  have Fr : ⟪a - r • c, v5⟫ < 0 := by
    have e : d₂ • (a - r • c) = -((1 - d₂ + b₂₁ + b₂₃) • (v6 - (⟪l, v6⟫ / T) • l)) := by
      have k := congrArg (fun y => ⟪l, y⟫) E2
      simp only [inner_add_right, real_inner_smul_right, ← hT] at k
      have q : b₂₁ + b₂₃ * (⟪l, w⟫ / T) - d₂ * (⟪l, m⟫ / T) - (1 - d₂ + b₂₁ + b₂₃) * (⟪l, v6⟫ / T) = 0 := by
        field_simp
        linear_combination k
      have dr : b₂₃ - d₂ * r = 0 := sub_eq_zero.2 (mul_div_cancel₀ _ d20.ne').symm
      have z1 : (b₂₃ - d₂ * r) • c = (0 : ℝ³) := by rw [dr, zero_smul]
      have z2 : (b₂₁ + b₂₃ * (⟪l, w⟫ / T) - d₂ * (⟪l, m⟫ / T) - (1 - d₂ + b₂₁ + b₂₃) * (⟪l, v6⟫ / T)) • l = (0 : ℝ³) := by
        rw [q, zero_smul]
      rw [hc] at z1
      rw [ha, hc]
      linear_combination (norm := module) z1 + z2 - E2
    have k := congrArg (fun y => ⟪v5, y⟫) e
    simp only [real_inner_smul_right, inner_neg_right, inner_sub_right] at k
    have q : 0 < ⟪v5, v6⟫ - ⟪l, v6⟫ / T * ⟪v5, l⟫ := by
      rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ T0, mul_comm ⟪l, v6⟫, real_inner_comm v6 l]
      exact pos
    refine neg_of_mul_neg_right (?_ : d₂ * ⟪a - r • c, v5⟫ < 0) d20.le
    rw [real_inner_comm, inner_sub_right, real_inner_smul_right]
    have := mul_pos D2 q
    linarith
  have aff : ∀ (N : ℝ) (z : ℝ³), ⟪a - N • c, z⟫ = ⟪a, z⟫ - N * ⟪c, z⟫ := fun N z => by
    rw [inner_sub_left, real_inner_smul_left]
  have cont : ∀ z : ℝ³, Continuous fun N : ℝ => ⟪a - N • c, z⟫ := fun z => by fun_prop
  have ev : ∀ (N₀ : ℝ) (f g : ℝ → ℝ), Continuous f → Continuous g → f N₀ < g N₀ → ∀ᶠ N in 𝓝[>] N₀, f N < g N :=
    fun N₀ f g cf cg k => (cf.continuousAt.eventually_lt cg.continuousAt k).filter_mono nhdsWithin_le_nhds
  -- a view with all three conditions
  have key : ∃ N, h < N ∧ N < r ∧ ⟪a - N • c, v5⟫ < 0 ∧ 0 < ⟪a - N • c, v4⟫ := by
    have high : ∀ N : ℝ, 0 < ⟪a - N • c, m⟫ - h * ⟪a - N • c, w⟫ → 0 < ⟪a - N • c, v4⟫ := fun N k =>
      pos_of_mul_pos_right (e4 N ▸ mul_pos b320 k) D3.le
    -- from a view `N₀` with the cap `4` above the hub, and the cap `5` below it just after `N₀`
    have step : ∀ N₀, h ≤ N₀ → N₀ < r → 0 < ⟪a - N₀ • c, v4⟫ → (∀ᶠ N in 𝓝[>] N₀, ⟪a - N • c, v5⟫ < 0) →
        ∃ N, h < N ∧ N < r ∧ ⟪a - N • c, v5⟫ < 0 ∧ 0 < ⟪a - N • c, v4⟫ := fun N₀ lo up high low => by
      have below : ∀ᶠ N in 𝓝[>] N₀, N < r := (eventually_lt_nhds up).filter_mono nhdsWithin_le_nhds
      have all : ∀ᶠ N in 𝓝[>] N₀, h < N ∧ N < r ∧ ⟪a - N • c, v5⟫ < 0 ∧ 0 < ⟪a - N • c, v4⟫ := by
        filter_upwards [self_mem_nhdsWithin, below, low, ev N₀ (fun _ => 0) _ continuous_const (cont v4) high] with N p1 p2 p3 p4
        exact ⟨lo.trans_lt p1, p2, p3, p4⟩
      exact all.exists
    rcases lt_or_ge ⟪a - h • c, v5⟫ 0 with Fh | Fh
    · exact step h le_rfl hr' (high h (sq h)) (ev h _ (fun _ => 0) (cont v5) continuous_const Fh)
    · -- the zero of the height of the cap `5`
      set F := fun N : ℝ => ⟪a - N • c, v5⟫ with hF
      have Fr' : F r < 0 := Fr
      have Fh' : 0 ≤ F h := Fh
      have d : 0 < F h - F r := by linarith
      set N₀ := h + (r - h) * (F h / (F h - F r)) with hN₀
      have q0 : 0 ≤ F h / (F h - F r) := div_nonneg Fh' d.le
      have q1 : F h / (F h - F r) < 1 := (div_lt_one d).2 (by linarith)
      have lo : h ≤ N₀ := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hr'.le) q0)
      have up : N₀ < r := by
        have := mul_lt_mul_of_pos_left q1 (sub_pos.2 hr')
        rw [hN₀]; linarith
      have lin : ∀ N, F N = (N₀ - N) * ((F h - F r) / (r - h)) := fun N => by
        have rh : r - h ≠ 0 := (sub_pos.2 hr').ne'
        have dn := d.ne'
        have e : F N = F h + (N - h) / (r - h) * (F r - F h) := by
          simp only [hF, aff]; field_simp; ring
        rw [e, hN₀]; field_simp; ring
      have F0 : F N₀ = 0 := by rw [lin, sub_self, zero_mul]
      have bN := neg N₀ (h0.trans_le lo) F0.le
      have Q : 0 < ⟪a - N₀ • c, m⟫ - h * ⟪a - N₀ • c, w⟫ := by
        have k := e5 N₀
        rw [show ⟪a - N₀ • c, v5⟫ = 0 from F0, mul_zero] at k
        have a0 : 0 < ⟪a - N₀ • c, m⟫ :=
          pos_of_mul_pos_right (show 0 < b₁₂ * ⟪a - N₀ • c, m⟫ by linarith [mul_neg_of_pos_of_neg b130 bN]) b120.le
        linear_combination a0 + mul_neg_of_pos_of_neg h0 bN
      refine step N₀ lo up (high N₀ Q) ?_
      filter_upwards [self_mem_nhdsWithin] with N p1
      change F N < 0
      rw [lin]
      exact mul_neg_of_neg_of_pos (sub_neg.2 p1) (div_pos d (sub_pos.2 hr'))
  obtain ⟨N, k1, k2, k3, k4⟩ := key
  have pp := perp N
  have f := far N k1 (k2.trans r1)
  rw [pe] at pp k3 k4
  subst hl hm hw h4v h5v
  exact hN (locallyRupert_of_view x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ N _ hS' n1 n2 n3 c1 h23 k1 k2 f pp k3 k4)

/-- A solid that satisfies all conditions of `locallyRupert`. -/
private noncomputable def sample : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[4/7, 4/7, -2/7], !₂[-5/6, 1/3, 2/3], !₂[5/6, -5/24, 1/6]]

private theorem sample_face (t : Finset (Fin 7)) (m : ℝ³) (h : ∀ i ∈ t, ∀ j, (j ∈ t → ⟪m, sample j⟫ = ⟪m, sample i⟫) ∧
    (j ∉ t → ⟪m, sample j⟫ < ⟪m, sample i⟫)) : ∃ m, IsOuterNormal sample t m := ⟨m, h⟩

example : ∃ x : Fin 7 → ℝ³, (∀ t ∈ ({{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6}, {2, 3, 5}} :
      Finset (Finset (Fin 7))), ∃ m, IsOuterNormal x t m) ∧
    IsCapWithNumbers x 1 2 3 5 1 (2/5) (4/5) ∧ IsCapWithNumbers x 2 1 3 6 1 4 (4/5) ∧
    IsCapWithNumbers x 3 1 2 4 2 4 4 ∧
    ⟪x 5 - x 0, x 1 - x 0⟫ * ⟪x 6 - x 0, x 1 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 1 - x 0, x 1 - x 0⟫  := by
  refine ⟨sample, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine sample_face _ !₂[0, -2/7, -4/7] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[0, -1/6, -5/24] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-2/7, 0, -4/7] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-2/3, 0, -5/6] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-1/3, -5/6, 0] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[-5/24, -5/6, 0] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[1, 1, 1] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[2/7, 2/7, 1/7] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[5/24, 0, 5/24] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
    · refine sample_face _ !₂[0, 5/6, 5/6] fun i hi j => ?_
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl <;> fin_cases j <;> simp [sample, inner3] <;> norm_num
  iterate 3
    unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num
  · simp [sample, inner3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num

end MinimalityExtra.TricappedEdgeViewPencil

namespace MinimalityExtra

theorem tricappedPositiveProductHubEdgeLocally : TricappedPositiveProductHubEdgeLocally :=
  TricappedEdgeViewPencil.locallyRupert

end MinimalityExtra
