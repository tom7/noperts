module

public import MinimalityExtra.TricappedEdgeViewPencil
public import MinimalityExtra.CapNotBeyondTheMiddleCorner

/-!
# Two products of opposite sign along a second edge at the hub

The solid and the numbers of the caps are those of `TricappedWithPositiveProductAlongAHubEdgeIsLocallyRupert`. Let `l`, `m`, `w` be the
vectors from the hub to `1`, `2`, `3`, and `L`, `M`, `W` the vectors from the hub to the caps `5`, `6`, `4`. Let `'` be the projection
perpendicular to `m`. If `L'·M' > 0 > L'·W'`, then the solid is locally Rupert. The same holds with `w` in place of `m` and with `M` and
`W` exchanged.

Proof of `TricappedWithTwoProductsOfOppositeSignAlongTheSecondHubEdgeIsLocallyRupert` and
`TricappedWithTwoProductsOfOppositeSignAlongTheThirdHubEdgeIsLocallyRupert`.

`locallyRupert_of_high` is the geometric step for both. It has no condition on the scalar products of the edges at the hub, except one
inequality for the view.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.TricappedInterval Minimality.TricappedRows
  Minimality.NextToAHubEdge MinimalityExtra.TricappedEdgeViewPencil

namespace MinimalityExtra.TricappedHubEdgeTwoProducts

/-- A nonconstant affine function is not zero just above `0`. -/
private theorem eventually_ne_zero (α β : ℝ) (h : β ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), α + β * t ≠ 0 := by
  rcases eq_or_ne α 0 with k | k
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [k, zero_add]
    exact mul_ne_zero h (ne_of_gt ht)
  · have c : Continuous fun t : ℝ => α + β * t := by fun_prop
    exact (c.continuousAt.eventually_ne (by simpa using k)).filter_mono nhdsWithin_le_nhds

/-- Each corner of an outline is one of three given ones, or it is lower than one of them. -/
local macro "zones " i:ident : tactic => `(tactic| (fin_cases $i:term <;> first
  | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inr (Or.inr (Or.inr (by assumption)))))

/-- Each corner, except two neighboring ones, has a lower neighbor. -/
local macro "valley " i:ident i1:ident i2:ident : tactic => `(tactic| (fin_cases $i:term <;> first
  | exact absurd rfl $i1 | exact absurd rfl $i2 | assumption | exact Or.inl (by assumption) | exact Or.inr (by assumption)))

/-- **The outlines.** `g j` is the height of the vertex `j` over the hub. The signs of the outer faces `016`, `014`, `024`, `025`,
`123` are fixed. The other five faces give the twelve outlines. -/
private theorem outlines (x : Fin 7 → ℝ³) (u : ℝ³) (hx : Function.Injective x) (U0 : u ≠ 0) (g : Fin 7 → ℝ)
    (hg : ∀ j, g j = ⟪u, x j - x 0⟫)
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
    (s016 : ⟪n016, u⟫ < 0) (s014 : ⟪n014, u⟫ < 0) (s024 : ⟪n024, u⟫ < 0) (s025 : 0 < ⟪n025, u⟫) (s123 : 0 < ⟪n123, u⟫)
    (s235 : 0 < ⟪n235, u⟫) (n6 : ⟪n036, u⟫ ≠ 0) (n5 : ⟪n035, u⟫ ≠ 0) (j6 : ⟪n136, u⟫ ≠ 0) (j4 : ⟪n124, u⟫ ≠ 0)
    (order : ⟪n036, u⟫ < 0 ∨ 0 < ⟪n035, u⟫)
    (g0 : g 0 = 0) (z2 : g 2 < 0) (z5 : 0 < g 5) (z6 : 0 < g 6) (z3 : 0 < g 3) (z42 : g 4 < g 2)
    (lj : g 1 < g 3) (lA : g 1 < g 6) (two : g 5 < g 3 ∨ g 6 < g 3) :
    IsLocallyRupert (univ.image x) := by
  have finish : ∀ (k : ℕ) (r : ZMod (k + 1) → Fin 7) (a b c q : ZMod (k + 1)), 2 ≤ k → Function.Injective r →
      HasOutline (n := 7) x u (k := k) r → (∀ i, i = a ∨ i = b ∨ i = c ∨ g (r i) < g (r b)) →
      (∀ i, i ≠ q → i ≠ q + 1 → g (r (i - 1)) < g (r i) ∨ g (r (i + 1)) < g (r i)) → IsLocallyRupert (univ.image x) :=
    fun _ r a b c q hk hr o hz hq => of_outline hx hk r hr o g hg a b c q hz hq
  have z05 : g 0 < g 5 := g0 ▸ z5
  have z06 : g 0 < g 6 := g0 ▸ z6
  have z03 : g 0 < g 3 := g0 ▸ z3
  have z20 : g 2 < g 0 := g0 ▸ z2
  have z23 : g 2 < g 3 := z2.trans z3
  have z43 : g 4 < g 3 := z42.trans z23
  have z26 : g 2 < g 6 := z2.trans z6
  have z46 : g 4 < g 6 := z42.trans z26
  have T20 : Side x u 2 0 := side h025 h024 s025 s024 2 0
  -- the lower part of the outline, from `1` to the hub
  have T42 : 0 < ⟪n124, u⟫ → Side x u 4 2 := fun c => side h124 h024 c s024 4 2
  have T14 : 0 < ⟪n124, u⟫ → Side x u 1 4 := fun c => side h124 h014 c s014 1 4
  have T12 : ⟪n124, u⟫ < 0 → Side x u 1 2 := fun c => side h123 h124 s123 c 1 2
  rcases lt_or_gt_of_ne n6 with F6 | F6
  swap
  · -- the cap `6` is next to the hub
    have F5 : 0 < ⟪n035, u⟫ := order.resolve_left (not_lt.2 F6.le)
    have T06 : Side x u 0 6 := side h036 h016 F6 s016 0 6
    rcases lt_or_gt_of_ne j6 with J | J
    · have T63 : Side x u 6 3 := side h036 h136 F6 J 6 3
      have T31 : Side x u 3 1 := side h123 h136 s123 J 3 1
      rcases lt_or_gt_of_ne j4 with F4 | F4
      · have T12' := T12 F4
        exact finish 4 ![0, 6, 3, 1, 2] 1 2 2 3 (by norm_num)
            (show Function.Injective (![0, 6, 3, 1, 2] : Fin 5 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T14' := T14 F4
        have T42' := T42 F4
        exact finish 5 ![0, 6, 3, 1, 4, 2] 1 2 2 3 (by norm_num)
            (show Function.Injective (![0, 6, 3, 1, 4, 2] : Fin 6 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T61 : Side x u 6 1 := side h136 h016 J s016 6 1
      rcases lt_or_gt_of_ne j4 with F4 | F4
      · have T12' := T12 F4
        exact finish 3 ![0, 6, 1, 2] 1 1 1 2 (by norm_num)
            (show Function.Injective (![0, 6, 1, 2] : Fin 4 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T14' := T14 F4
        have T42' := T42 F4
        exact finish 4 ![0, 6, 1, 4, 2] 1 1 1 2 (by norm_num)
            (show Function.Injective (![0, 6, 1, 4, 2] : Fin 5 → Fin 7) by decide)
            ⟨U0, fun i => by fin_cases i <;> assumption⟩
            (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
  · -- the cap `6` is not next to the hub
    rcases lt_or_gt_of_ne n5 with F5 | F5
    · have T05 : Side x u 0 5 := side h025 h035 s025 F5 0 5
      have T53 : Side x u 5 3 := side h235 h035 s235 F5 5 3
      rcases lt_or_gt_of_ne j6 with J | J
      · have T31 : Side x u 3 1 := side h123 h136 s123 J 3 1
        rcases lt_or_gt_of_ne j4 with F4 | F4
        · have T12' := T12 F4
          exact finish 4 ![0, 5, 3, 1, 2] 2 2 1 3 (by norm_num)
              (show Function.Injective (![0, 5, 3, 1, 2] : Fin 5 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have T14' := T14 F4
          have T42' := T42 F4
          exact finish 5 ![0, 5, 3, 1, 4, 2] 2 2 1 3 (by norm_num)
              (show Function.Injective (![0, 5, 3, 1, 4, 2] : Fin 6 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T36 : Side x u 3 6 := side h136 h036 J F6 3 6
        have T61 : Side x u 6 1 := side h136 h016 J s016 6 1
        rcases lt_or_gt_of_ne j4 with F4 | F4
        · have T12' := T12 F4
          exact finish 5 ![0, 5, 3, 6, 1, 2] 3 2 1 4 (by norm_num)
              (show Function.Injective (![0, 5, 3, 6, 1, 2] : Fin 6 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have T14' := T14 F4
          have T42' := T42 F4
          exact finish 6 ![0, 5, 3, 6, 1, 4, 2] 3 2 1 4 (by norm_num)
              (show Function.Injective (![0, 5, 3, 6, 1, 4, 2] : Fin 7 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
    · have T03 : Side x u 0 3 := side h035 h036 F5 F6 0 3
      rcases lt_or_gt_of_ne j6 with J | J
      · have T31 : Side x u 3 1 := side h123 h136 s123 J 3 1
        rcases lt_or_gt_of_ne j4 with F4 | F4
        · have T12' := T12 F4
          exact finish 3 ![0, 3, 1, 2] 1 1 1 2 (by norm_num)
              (show Function.Injective (![0, 3, 1, 2] : Fin 4 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have T14' := T14 F4
          have T42' := T42 F4
          exact finish 4 ![0, 3, 1, 4, 2] 1 1 1 2 (by norm_num)
              (show Function.Injective (![0, 3, 1, 4, 2] : Fin 5 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
      · have T36 : Side x u 3 6 := side h136 h036 J F6 3 6
        have T61 : Side x u 6 1 := side h136 h016 J s016 6 1
        rcases lt_or_gt_of_ne j4 with F4 | F4
        · have T12' := T12 F4
          exact finish 4 ![0, 3, 6, 1, 2] 2 1 1 3 (by norm_num)
              (show Function.Injective (![0, 3, 6, 1, 2] : Fin 5 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)
        · have T14' := T14 F4
          have T42' := T42 F4
          exact finish 5 ![0, 3, 6, 1, 4, 2] 2 1 1 3 (by norm_num)
              (show Function.Injective (![0, 3, 6, 1, 4, 2] : Fin 6 → Fin 7) by decide)
              ⟨U0, fun i => by fin_cases i <;> assumption⟩
              (fun i => by zones i) (fun i i1 i2 => by valley i i1 i2)

/-- **The view along the pencil.** Let `l`, `m`, `w` be the edges from the hub to `1`, `2`, `3`, and `q = b₁₃ / d₁`. Suppose that the view
`q w + y m - l` perpendicular to `m` has `y > 1 - q`, that the projections of the caps `5` and `6` perpendicular to `m` have a positive
product, and those of the caps `5` and `4` a negative one. Then the solid is locally Rupert.

Why: In this view `2` is level with the hub, the caps `5` and `6` are above it and the cap `4` is below it. Turn the view a little, so
that `2` is below the hub. The outline is one of twelve polygons, and each of them has one valley. -/
theorem locallyRupert_of_high (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (h12 : b₁₂ ≤ d₁) (h13 : b₁₃ ≤ d₁) (a12 : d₁ - 1 < b₁₂)
    (high : 0 < ⟪x 2 - x 0, (x 1 - x 0) - (1 - b₁₃ / d₁) • (x 2 - x 0) - (b₁₃ / d₁) • (x 3 - x 0)⟫)
    (pos : ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 6 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫)
    (neg : ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 4 - x 0, x 2 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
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
  have b230 : 0 < b₂₃ := a6 ▸ Tn.cj.b1
  have b310 : 0 < b₃₁ := a8 ▸ Tn.ck.b0
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have p12 : d₁ * d₂ < b₁₂ * b₂₁ := by rw [a1, a2, a4, a5]; exact Tn.ij
  have p13 : d₁ * d₃ < b₁₃ * b₃₁ := by rw [a1, a3, a7, a8]; exact Tn.ik
  have h21 : d₂ < b₂₁ :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right h12 b210.le)) d10.le
  set D₁ := 1 - d₁ + b₁₂ + b₁₃ with hD1
  set D₂ := 1 - d₂ + b₂₁ + b₂₃ with hD2
  set D₃ := 1 - d₃ + b₃₁ + b₃₂ with hD3
  have D10 : 0 < D₁ := by
    have k := Tn.ci.D0
    simp only [Minimality.TricappedInterval.D] at k
    rw [hD1, a1, a2, a3]; linarith
  have D20 : 0 < D₂ := by
    have k := Tn.cj.D0
    simp only [Minimality.TricappedInterval.D] at k
    rw [hD2, a4, a5, a6]; linarith
  have D30 : 0 < D₃ := by
    have k := Tn.ck.D0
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
  set E := (d₂ - 1) / d₂ with hE
  set F := (d₃ - 1) / d₃ with hF
  have r0 : 0 < r := div_pos b230 d20
  have h0 : 0 < h := div_pos d30 b320
  have t0 : 0 < t := div_pos d30 b310
  have s1 : s < 1 := (div_lt_one b210).2 h21
  have q0 : 0 < q := div_pos b130 d10
  have q1 : q ≤ 1 := (div_le_one d10).2 h13
  have E0 : 0 ≤ E := div_nonneg (sub_nonneg.2 c2) d20.le
  have E1' : E < 1 := (div_lt_one d20).2 (by linarith)
  have sp : s < p := by
    rw [hs, hp, div_lt_div_iff₀ b210 d10]; linarith
  have tq : t < q := by
    rw [ht, hq, div_lt_div_iff₀ b310 d10]; linarith
  have s2 : d₂ = s * b₂₁ := by rw [hs, div_mul_cancel₀ _ b210.ne']
  have r2 : b₂₃ = r * d₂ := by rw [hr, div_mul_cancel₀ _ d20.ne']
  have h3 : d₃ = h * b₃₂ := by rw [hh, div_mul_cancel₀ _ b320.ne']
  have t3 : d₃ = t * b₃₁ := by rw [ht, div_mul_cancel₀ _ b310.ne']
  have p2 : b₁₂ = p * d₁ := by rw [hp, div_mul_cancel₀ _ d10.ne']
  have q2 : b₁₃ = q * d₁ := by rw [hq, div_mul_cancel₀ _ d10.ne']
  have f136 : ∃ c : ℝ, 0 < c ∧ ⟪n136, l⟫ = c ∧ ⟪n136, w⟫ = c ∧ ⟪n136, m⟫ = E * c := by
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
    refine ⟨_, by linarith, rfl, e3, ?_⟩
    rw [hE, div_mul_eq_mul_div, eq_div_iff d20.ne']
    rw [hD2] at k; linear_combination -k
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
  have f235 : ∃ c : ℝ, 0 < c ∧ ⟪n235, m⟫ = c ∧ ⟪n235, w⟫ = c ∧ ⟪n235, l⟫ = (d₁ - 1) / d₁ * c := by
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
    refine ⟨_, by linarith, rfl, e3, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff d10.ne']
    rw [hD1] at k; linear_combination -k
  have f124 : ∃ c : ℝ, 0 < c ∧ ⟪n124, l⟫ = c ∧ ⟪n124, m⟫ = c ∧ ⟪n124, w⟫ = F * c := by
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
    refine ⟨_, by linarith, rfl, e2, ?_⟩
    rw [hF, div_mul_eq_mul_div, eq_div_iff d30.ne']
    rw [hD3] at k; linear_combination -k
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
  -- the view `v = y₀ m + q w - l` perpendicular to `m`
  have mm : 0 < ⟪m, m⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (⟪m, l⟫ - q * ⟪m, w⟫) / ⟪m, m⟫ := ⟨_, rfl⟩
  have ym : y * ⟪m, m⟫ = ⟪m, l⟫ - q * ⟪m, w⟫ := by rw [hy, div_mul_cancel₀ _ mm.ne']
  have yq : 1 - q < y := by
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at high
    refine lt_of_mul_lt_mul_right ?_ mm.le
    linear_combination high - ym
  have y0 : 0 < y := lt_of_le_of_lt (sub_nonneg.2 q1) yq
  obtain ⟨v, hv⟩ : ∃ v : ℝ³, v = y • m + q • w - l := ⟨_, rfl⟩
  have vz : ∀ z : ℝ³, ⟪v, z⟫ = y * ⟪m, z⟫ + q * ⟪w, z⟫ - ⟪l, z⟫ := fun z => by
    rw [hv, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have vm : ⟪v, m⟫ = 0 := by rw [vz, real_inner_comm m w, real_inner_comm m l]; linear_combination ym
  have v0 : v ≠ 0 := fun k => by
    obtain ⟨c, c0, e1, e2, e3⟩ := f123
    have e : ⟪n123, v⟫ = c * (y + q - 1) := by
      rw [hv, inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, e1, e2, e3]; ring
    rw [k, inner_zero_right] at e
    have := mul_pos c0 (show 0 < y + q - 1 by linarith)
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ⟪v, l⟫ := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ⟪v, w⟫ := ⟨_, rfl⟩
  have vv : 0 < q * Z - X := by
    have k := real_inner_self_pos.2 v0
    have e : ⟪v, v⟫ = q * Z - X := by
      conv_lhs => arg 3; rw [hv]
      rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, vm, ← hX, ← hZ]; ring
    rwa [e] at k
  -- the heights of the caps in this view
  have v5' : d₁ • v = D₁ • v5 - (D₁ * ⟪v5, m⟫ / ⟪m, m⟫) • m := by
    have k : d₁ • v = D₁ • v5 - (b₁₂ - d₁ * y) • m := by
      have z : (d₁ * q - b₁₃) • w = (0 : ℝ³) := by rw [q2, mul_comm q, sub_self, zero_smul]
      rw [hv]
      linear_combination (norm := module) z + E1
    have e := congrArg (fun z => ⟪z, m⟫) k
    simp only [real_inner_smul_left, inner_sub_left, vm, mul_zero] at e
    have : b₁₂ - d₁ * y = D₁ * ⟪v5, m⟫ / ⟪m, m⟫ := by
      rw [eq_div_iff mm.ne']; linear_combination e
    rwa [this] at k
  have proj : ∀ z : ℝ³, d₁ * ⟪v, z⟫ * ⟪m, m⟫ = D₁ * (⟪v5, z⟫ * ⟪m, m⟫ - ⟪v5, m⟫ * ⟪z, m⟫) := fun z => by
    have e := congrArg (fun u => ⟪u, z⟫) v5'
    simp only [real_inner_smul_left, inner_sub_left] at e
    rw [e, real_inner_comm z m]
    field_simp
  have A0 : 0 < ⟪v, v6⟫ := by
    have k : 0 < d₁ * ⟪v, v6⟫ * ⟪m, m⟫ := by rw [proj]; exact mul_pos D10 (sub_pos.2 pos)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left k mm.le) d10.le
  have B0 : ⟪v, v4⟫ < 0 := by
    have k : d₁ * ⟪v, v4⟫ * ⟪m, m⟫ < 0 := by rw [proj]; exact mul_neg_of_pos_of_neg D10 (sub_neg.2 neg)
    exact neg_of_mul_neg_right (neg_of_mul_neg_left k mm.le) d10.le
  have eA : D₂ * ⟪v, v6⟫ = b₂₁ * X + b₂₃ * Z := by
    have k := app v _ _ _ _ _ _ _ _ E2
    rw [vm, ← hX, ← hZ] at k
    linear_combination -k
  have eL : D₁ * ⟪v, v5⟫ = d₁ * (q * Z - X) := by
    have k := app v _ _ _ _ _ _ _ _ E1
    rw [vm, ← hX, ← hZ] at k
    linear_combination -k + Z * q2
  have Z0 : 0 < Z := by
    have k : 0 < (b₂₁ * q + b₂₃) * Z := by
      have h1 := mul_pos b210 vv
      have h2 : 0 < b₂₁ * X + b₂₃ * Z := eA ▸ mul_pos D20 A0
      linear_combination h1 + h2
    exact pos_of_mul_pos_right k (add_pos (mul_pos b210 q0) b230).le
  have XZ : X < Z := by
    have := mul_le_of_le_one_left Z0.le q1
    linarith
  have L0 : 0 < ⟪v, v5⟫ := pos_of_mul_pos_right (eL ▸ mul_pos d10 vv) D10.le
  have XA : X < ⟪v, v6⟫ := by
    rcases le_or_gt X 0 with k | k
    · exact k.trans_lt A0
    refine lt_of_mul_lt_mul_left ?_ D20.le
    have h1 := mul_pos b230 (sub_pos.2 XZ)
    have h2 := mul_nonneg (sub_nonneg.2 c2) k.le
    rw [eA, hD2]; linear_combination h1 + h2
  have two : ⟪v, v5⟫ < Z ∨ ⟪v, v6⟫ < Z := by
    rcases le_or_gt X 0 with k | k
    · refine Or.inr (lt_of_mul_lt_mul_left ?_ D20.le)
      have h1 := mul_pos (show 0 < 1 - d₂ + b₂₁ by linarith) Z0
      have h2 := mul_nonpos_of_nonneg_of_nonpos b210.le k
      rw [eA, hD2]; linear_combination h1 + h2
    · refine Or.inl (lt_of_mul_lt_mul_left ?_ D10.le)
      have h1 := mul_pos (show 0 < 1 - d₁ + b₁₂ by linarith) Z0
      have h2 := mul_pos d10 k
      rw [eL, hD1]; linear_combination h1 + h2 - Z * q2
  -- a small turn
  obtain ⟨σ, σ0, σm, σF⟩ : ∃ σ : ℝ, σ < 0 ∧ σ * ⟪m, m⟫ < ⟪m, w⟫ ∧ σ < F := by
    refine ⟨min (⟪m, w⟫ / ⟪m, m⟫) (-|F|) - 1, ?_, ?_, ?_⟩
    · linarith [min_le_right (⟪m, w⟫ / ⟪m, m⟫) (-|F|), abs_nonneg F]
    · rw [← lt_div_iff₀ mm]
      linarith [min_le_left (⟪m, w⟫ / ⟪m, m⟫) (-|F|)]
    · linarith [min_le_right (⟪m, w⟫ / ⟪m, m⟫) (-|F|), neg_abs_le F]
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ³, U = fun τ => (y + σ * τ) • m + (q - τ) • w - l := ⟨_, rfl⟩
  have nU : ∀ (n : ℝ³) τ, ⟪n, U τ⟫ = (y + σ * τ) * ⟪n, m⟫ + (q - τ) * ⟪n, w⟫ - ⟪n, l⟫ := fun n τ => by
    simp only [hU, inner_sub_right, inner_add_right, real_inner_smul_right]
  have U00 : U 0 = v := by simp only [hU, mul_zero, add_zero, sub_zero, hv]
  have cU : ∀ z : ℝ³, Continuous fun τ => ⟪U τ, z⟫ := fun z => by rw [hU]; fun_prop
  have ev : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → f 0 < g 0 → ∀ᶠ τ in 𝓝[>] (0 : ℝ), f τ < g τ := fun f g cf cg k =>
    (cf.continuousAt.eventually_lt cg.continuousAt k).filter_mono nhdsWithin_le_nhds
  have c0 : Continuous fun _ : ℝ => (0 : ℝ) := continuous_const
  have evY : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 1 < y + σ * τ + (q - τ) := ev (fun _ => 1) (fun τ => y + σ * τ + (q - τ))
    continuous_const (by fun_prop) (by simp only [mul_zero, add_zero, sub_zero]; linarith)
  have evy : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < y + σ * τ := ev (fun _ => 0) (fun τ => y + σ * τ) c0 (by fun_prop) (by simpa using y0)
  have evt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t < q - τ := ev (fun _ => t) (fun τ => q - τ) continuous_const (by fun_prop) (by simpa using tq)
  have ne : ∀ α β : ℝ, β ≠ 0 → ∀ᶠ τ in 𝓝[>] (0 : ℝ), α + β * τ ≠ 0 := eventually_ne_zero
  have all : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ 1 < y + σ * τ + (q - τ) ∧ 0 < y + σ * τ ∧ t < q - τ ∧
      (y - s) + σ * τ ≠ 0 ∧ (y - p) + σ * τ ≠ 0 ∧ (E * y + q - 1) + (E * σ - 1) * τ ≠ 0 ∧ (y + F * q - 1) + (σ - F) * τ ≠ 0 ∧
      0 < ⟪U τ, v5⟫ ∧ 0 < ⟪U τ, v6⟫ ∧ 0 < ⟪U τ, w⟫ ∧ ⟪U τ, v4⟫ < ⟪U τ, m⟫ ∧ ⟪U τ, l⟫ < ⟪U τ, w⟫ ∧
      ⟪U τ, l⟫ < ⟪U τ, v6⟫ ∧ (⟪U τ, v5⟫ < ⟪U τ, w⟫ ∨ ⟪U τ, v6⟫ < ⟪U τ, w⟫) := by
    have e2 : E * σ - 1 ≠ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos E0 σ0.le
      exact (show E * σ - 1 < 0 by linarith).ne
    have evtwo : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ⟪U τ, v5⟫ < ⟪U τ, w⟫ ∨ ⟪U τ, v6⟫ < ⟪U τ, w⟫ := by
      rcases two with k | k
      · exact (ev _ _ (cU v5) (cU w) (by rwa [U00, ← hZ])).mono fun _ => Or.inl
      · exact (ev _ _ (cU v6) (cU w) (by rwa [U00, ← hZ])).mono fun _ => Or.inr
    filter_upwards [self_mem_nhdsWithin, evY, evy, evt, ne (y - s) σ σ0.ne, ne (y - p) σ σ0.ne, ne (E * y + q - 1) _ e2,
      ne (y + F * q - 1) _ (sub_ne_zero.2 σF.ne), ev _ _ c0 (cU v5) (by rwa [U00]), ev _ _ c0 (cU v6) (by rwa [U00]),
      ev _ _ c0 (cU w) (by rwa [U00, ← hZ]), ev _ _ (cU v4) (cU m) (by rwa [U00, vm]),
      ev _ _ (cU l) (cU w) (by rwa [U00, ← hX, ← hZ]), ev _ _ (cU l) (cU v6) (by rwa [U00, ← hX]), evtwo]
      with τ k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15
    exact ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩
  obtain ⟨τ, τ0, kY, ky, kt, ks, kp, kE, kF, L1, A1, j1, B2, lj, lA, two'⟩ := all.exists
  have low : ⟪U τ, m⟫ < 0 := by
    have e : ⟪U τ, m⟫ = τ * (σ * ⟪m, m⟫ - ⟪m, w⟫) := by
      have e : ⟪U τ, m⟫ = ⟪v, m⟫ + τ * (σ * ⟪m, m⟫ - ⟪w, m⟫) := by
        simp only [hU, hv, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
      rw [e, vm, zero_add, real_inner_comm m w]
    rw [e]; exact mul_neg_of_pos_of_neg τ0 (sub_neg.2 σm)
  -- the faces
  have s123 : 0 < ⟪n123, U τ⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f123
    have e : ⟪n123, U τ⟫ = c * (y + σ * τ + (q - τ) - 1) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_pos c0 (sub_pos.2 kY)
  have U0 : U τ ≠ 0 := fun k => by rw [k, inner_zero_right] at s123; exact s123.false
  have s016 : ⟪n016, U τ⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f016
    have e : ⟪n016, U τ⟫ = c * (r * (y + σ * τ) + (q - τ)) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_neg_of_neg_of_pos c0 (add_pos (mul_pos r0 ky) (t0.trans kt))
  have s014 : ⟪n014, U τ⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f014
    have e : ⟪n014, U τ⟫ = c * (h * (y + σ * τ) + (q - τ)) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_neg_of_neg_of_pos c0 (add_pos (mul_pos h0 ky) (t0.trans kt))
  have s024 : ⟪n024, U τ⟫ < 0 := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f024
    refine neg_of_mul_neg_right (?_ : t * ⟪n024, U τ⟫ < 0) t0.le
    have e : t * ⟪n024, U τ⟫ = c * (q - τ - t) := by rw [nU, e1, e2]; linear_combination (q - τ) * e3
    rw [e]; exact mul_neg_of_neg_of_pos c0 (sub_pos.2 kt)
  have s025 : 0 < ⟪n025, U τ⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f025
    have e : ⟪n025, U τ⟫ = c * (-τ) := by rw [nU, e1, e2, e3]; ring
    rw [e]; exact mul_pos_of_neg_of_neg c0 (neg_neg_of_pos τ0)
  have s235 : 0 < ⟪n235, U τ⟫ := by
    obtain ⟨c, c0, e1, e2, e3⟩ := f235
    have e : ⟪n235, U τ⟫ = c * (y + σ * τ + (q - τ) - (d₁ - 1) / d₁) := by rw [nU, e1, e2, e3]; ring
    have : (d₁ - 1) / d₁ < 1 := (div_lt_one d10).2 (by linarith)
    rw [e]; exact mul_pos c0 (by linarith)
  obtain ⟨c5, c50, e51, e52, e53⟩ := f035
  obtain ⟨c6, c60, e61, e62, e63⟩ := f036
  obtain ⟨cj, cj0, ej1, ej2, ej3⟩ := f136
  obtain ⟨c4, c40, e41, e42, e43⟩ := f124
  have e5 : ⟪n035, U τ⟫ = c5 * ((y - p) + σ * τ) := by rw [nU, e51, e52, e53]; ring
  have e6 : ⟪n036, U τ⟫ = c6 * ((y - s) + σ * τ) := by rw [nU, e61, e62, e63]; ring
  have ej : ⟪n136, U τ⟫ = cj * ((E * y + q - 1) + (E * σ - 1) * τ) := by rw [nU, ej1, ej2, ej3]; ring
  have e4 : ⟪n124, U τ⟫ = c4 * ((y + F * q - 1) + (σ - F) * τ) := by rw [nU, e41, e42, e43]; ring
  have n5 : ⟪n035, U τ⟫ ≠ 0 := e5 ▸ mul_ne_zero c50.ne kp
  have n6 : ⟪n036, U τ⟫ ≠ 0 := e6 ▸ mul_ne_zero c60.ne ks
  have j6 : ⟪n136, U τ⟫ ≠ 0 := ej ▸ mul_ne_zero cj0.ne' kE
  have j4 : ⟪n124, U τ⟫ ≠ 0 := e4 ▸ mul_ne_zero c40.ne' kF
  have order : ⟪n036, U τ⟫ < 0 ∨ 0 < ⟪n035, U τ⟫ := by
    rcases lt_or_ge (y + σ * τ) p with k | k
    · exact Or.inr (e5 ▸ mul_pos_of_neg_of_neg c50 (by linarith))
    · exact Or.inl (e6 ▸ mul_neg_of_neg_of_pos c60 (by linarith))
  -- the heights
  obtain ⟨g, hg⟩ : ∃ g : Fin 7 → ℝ, ∀ j, g j = ⟪U τ, x j - x 0⟫ := ⟨_, fun _ => rfl⟩
  have g0 : g 0 = 0 := by rw [hg, zero]
  have g1 : g 1 = ⟪U τ, l⟫ := hg 1
  have g2 : g 2 = ⟪U τ, m⟫ := hg 2
  have g3 : g 3 = ⟪U τ, w⟫ := hg 3
  have g4 : g 4 = ⟪U τ, v4⟫ := hg 4
  have g5 : g 5 = ⟪U τ, v5⟫ := hg 5
  have g6 : g 6 = ⟪U τ, v6⟫ := hg 6
  rw [← g2] at low
  rw [← g5] at L1
  rw [← g6] at A1
  rw [← g3] at j1
  rw [← g4, ← g2] at B2
  rw [← g1, ← g3] at lj
  rw [← g1, ← g6] at lA
  rw [← g5, ← g6, ← g3] at two'
  exact outlines x (U τ) hx U0 g hg h016 h014 h024 h025 h035 h036 h123 h124 h136 h235
    s016 s014 s024 s025 s123 s235 n6 n5 j6 j4 order g0 low L1 A1 j1 B2 lj lA two'

/-- The row and the strict comparison `i·k < i·i` give the inequality of the view. -/
private theorem high_of_row (l i k : ℝ³) (T q : ℝ) (r : 0 ≤ ⟪i, l - (1 - T) • i - T • k⟫) (ik : ⟪i, k⟫ < ⟪i, i⟫) (Tq : T < q) :
    0 < ⟪i, l - (1 - q) • i - q • k⟫ := by
  simp only [inner_sub_right, real_inner_smul_right] at r ⊢
  have := mul_pos (sub_pos.2 Tq) (sub_pos.2 ik)
  linear_combination r + this

/-- Both `b₁₂` and `b₁₃` are larger than `d₁ - 1`.

Why: If `1 < d₁`, then `TricappedWithSteepCapIsLocallyRupert` gives `(d₁ - b₁₃) b₃₁ + d₁ b₃₂ ≤ b₃₁`. -/
private theorem above (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂) (hN : ¬ IsLocallyRupert (univ.image x)) : d₁ - 1 < b₁₂ ∧ d₁ - 1 < b₁₃ := by
  obtain ⟨d, b, Tn⟩ := tent_of_solid hS
  obtain ⟨a1, a2, a3⟩ := numbers Tn n1
  obtain ⟨a4, a5, a6⟩ := numbers Tn.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers Tn.rot n3
  have b120 : 0 < b₁₂ := a2 ▸ Tn.ci.b0
  have b130 : 0 < b₁₃ := a3 ▸ Tn.ci.b1
  rcases le_or_gt d₁ 1 with d11 | d11
  · constructor <;> linarith
  have d10 : 0 < d₁ := zero_lt_one.trans d11
  have d20 : 0 < d₂ := a4 ▸ Tn.cj.d0
  have d30 : 0 < d₃ := a7 ▸ Tn.ck.d0
  have b210 : 0 < b₂₁ := a5 ▸ Tn.cj.b0
  have b310 : 0 < b₃₁ := a8 ▸ Tn.ck.b0
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have k : (d₁ - b₁₃) * b₃₁ + d₁ * b₃₂ ≤ b₃₁ := by
    by_contra c
    exact hN (tricappedWithSteepCapIsLocallyRupert x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 h12 h13 h23 d11 c2 c3
      (not_le.1 c))
  have p12 : d₁ * d₂ < b₁₂ * b₂₁ := by rw [a1, a2, a4, a5]; exact Tn.ij
  have p23 : d₂ * d₃ < b₂₃ * b₃₂ := by rw [a4, a6, a7, a9]; exact Tn.jk
  have h32 : d₃ < b₃₂ :=
    lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right h23.le b320.le)) d20.le
  have fold : 1 ≤ d₂ / b₂₁ + d₃ / b₃₁ := by
    have k := folds Tn.rot hS.injective hN
    rw [a4, a5, a7, a8]; linarith
  constructor
  · have k1 : d₁ * d₃ < b₃₁ := by
      have h1 := mul_lt_mul_of_pos_left h32 d10
      have h2 := mul_nonneg (show 0 ≤ d₁ - b₁₃ by linarith) b310.le
      linear_combination h1 + k + h2
    have t : d₃ / b₃₁ < 1 / d₁ := by rw [div_lt_div_iff₀ b310 d10]; linarith
    have s : d₂ / b₂₁ < b₁₂ / d₁ := by rw [div_lt_div_iff₀ b210 d10]; linarith
    have e : (d₁ - 1) / d₁ = 1 - 1 / d₁ := by rw [sub_div, div_self d10.ne']
    have q : (d₁ - 1) / d₁ < b₁₂ / d₁ := by rw [e]; linarith
    exact (div_lt_div_iff_of_pos_right d10).1 q
  · by_contra c
    have h1 := mul_nonneg (show 0 ≤ d₁ - b₁₃ - 1 by linarith) b310.le
    have h2 := mul_pos d10 b320
    linarith

/-- **Two products of opposite sign along the edge from the hub to `2`.** Let `m` be this edge, `L`, `M`, `W` the vectors from the hub to
the caps `5`, `6`, `4`, and `'` the projection perpendicular to `m`. If `L'·M' > 0 > L'·W'`, then the solid is locally Rupert. -/
theorem locallyRupert_along_m (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂)
    (pos : ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 6 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫)
    (neg : ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 2 - x 0, x 2 - x 0⟫ < ⟪x 5 - x 0, x 2 - x 0⟫ * ⟪x 4 - x 0, x 2 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have a := above x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 hN
  obtain ⟨d, b, Tn⟩ := tent_of_solid hS
  obtain ⟨a1, a2, a3⟩ := numbers Tn n1
  obtain ⟨a4, a5, a6⟩ := numbers Tn.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers Tn.rot n3
  have d10 : 0 < d₁ := a1 ▸ Tn.ci.d0
  have b310 : 0 < b₃₁ := a8 ▸ Tn.ck.b0
  have tq : d₃ / b₃₁ < b₁₃ / d₁ := by
    have p13 : d₁ * d₃ < b₁₃ * b₃₁ := by rw [a1, a3, a7, a8]; exact Tn.ik
    rw [div_lt_div_iff₀ b310 d10]; linarith
  have r := row Tn.rot.swap hS.injective hN (by rw [← a7, ← a8, ← a3, ← a1]; exact tq) (by rw [← a3, ← a1]; exact h13.le)
  rw [← a7, ← a8] at r
  have o := (Minimality.PathInTheBasePlane.order Tn hS.injective hN (by rw [← a2, ← a1]; exact h12.le)
    (by rw [← a3, ← a1]; exact h13.le) (by rw [← a6, ← a4]; exact h23.le)).1.2
  exact hN (locallyRupert_of_high x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 h12.le h13.le a.1
    (high_of_row _ _ _ _ _ r o tq) pos neg)

/-- **Two products of opposite sign along the edge from the hub to `3`.** Let `w` be this edge and `'` the projection perpendicular to
`w`. If `L'·W' > 0 > L'·M'`, then the solid is locally Rupert. -/
theorem locallyRupert_along_w (x : Fin 7 → ℝ³) (d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ : ℝ) (hS : Solid x)
    (n1 : IsCapWithNumbers x 1 2 3 5 d₁ b₁₂ b₁₃) (n2 : IsCapWithNumbers x 2 1 3 6 d₂ b₂₁ b₂₃)
    (n3 : IsCapWithNumbers x 3 1 2 4 d₃ b₃₁ b₃₂) (c2 : 1 ≤ d₂) (c3 : 1 ≤ d₃) (h12 : b₁₂ < d₁) (h13 : b₁₃ < d₁)
    (h23 : b₂₃ < d₂)
    (pos : ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 4 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 4 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫)
    (neg : ⟪x 5 - x 0, x 6 - x 0⟫ * ⟪x 3 - x 0, x 3 - x 0⟫ < ⟪x 5 - x 0, x 3 - x 0⟫ * ⟪x 6 - x 0, x 3 - x 0⟫) :
    IsLocallyRupert (univ.image x) := by
  by_contra hN
  have a := above x d₁ b₁₂ b₁₃ d₂ b₂₁ b₂₃ d₃ b₃₁ b₃₂ hS n1 n2 n3 c2 c3 h12 h13 h23 hN
  obtain ⟨d, b, Tn⟩ := tent_of_solid hS
  obtain ⟨a1, a2, a3⟩ := numbers Tn n1
  obtain ⟨a4, a5, a6⟩ := numbers Tn.rot.swap n2
  obtain ⟨a7, a8, a9⟩ := numbers Tn.rot n3
  have d10 : 0 < d₁ := a1 ▸ Tn.ci.d0
  have d20 : 0 < d₂ := a4 ▸ Tn.cj.d0
  have b120 : 0 < b₁₂ := a2 ▸ Tn.ci.b0
  have b210 : 0 < b₂₁ := a5 ▸ Tn.cj.b0
  have b320 : 0 < b₃₂ := a9 ▸ Tn.ck.b1
  have p12 : d₁ * d₂ < b₁₂ * b₂₁ := by rw [a1, a2, a4, a5]; exact Tn.ij
  have p23 : d₂ * d₃ < b₂₃ * b₃₂ := by rw [a4, a6, a7, a9]; exact Tn.jk
  have h21 : d₂ < b₂₁ :=
    lt_of_mul_lt_mul_left (p12.trans_le (mul_le_mul_of_nonneg_right h12.le b210.le)) d10.le
  have h32 : d₃ < b₃₂ :=
    lt_of_mul_lt_mul_left (p23.trans_le (mul_le_mul_of_nonneg_right h23.le b320.le)) d20.le
  have sp : d₂ / b₂₁ < b₁₂ / d₁ := by rw [div_lt_div_iff₀ b210 d10]; linarith
  have r := row Tn.rot hS.injective hN (by rw [← a4, ← a5, ← a2, ← a1]; exact sp) (by rw [← a2, ← a1]; exact h12.le)
  rw [← a4, ← a5] at r
  have o := Minimality.PathInTheBasePlane.acute_base Tn hS.injective hN (by rw [← a4, ← a5]; exact h21)
    (by rw [← a7, ← a9]; exact h32)
  have o' : ⟪x 3 - x 0, x 2 - x 0⟫ < ⟪x 3 - x 0, x 3 - x 0⟫ := by rw [real_inner_comm]; exact o
  have high : 0 < ⟪x 3 - x 0, (x 1 - x 0) - (1 - b₁₂ / d₁) • (x 3 - x 0) - (b₁₂ / d₁) • (x 2 - x 0)⟫ :=
    high_of_row _ _ _ _ _ r o' sp
  have ic : univ.image (x ∘ perm132) = univ.image x := by rw [← Finset.image_image, Finset.image_univ_equiv]
  have m1 : IsCapWithNumbers (x ∘ perm132) 1 2 3 5 d₁ b₁₃ b₁₂ := by
    have k := n1
    unfold IsCapWithNumbers at k ⊢
    change x 0 + b₁₃ • x 3 + b₁₂ • x 2 = d₁ • x 1 + (1 + b₁₃ + b₁₂ - d₁) • x 5
    linear_combination (norm := module) k
  have m2 : IsCapWithNumbers (x ∘ perm132) 2 1 3 6 d₃ b₃₁ b₃₂ := n3
  have m3 : IsCapWithNumbers (x ∘ perm132) 3 1 2 4 d₂ b₂₁ b₂₃ := n2
  have hS' : Solid (x ∘ perm132) := Solid.comp hS perm132 (by decide +kernel)
  exact hN (ic ▸ locallyRupert_of_high (x ∘ perm132) d₁ b₁₃ b₁₂ d₃ b₃₁ b₃₂ d₂ b₂₁ b₂₃ hS' m1 m2 m3 c3
    h13.le h12.le a.2 high pos neg)

/-! ### An example -/

/-- One solid that satisfies the conditions of both theorems: the numbers of the caps are `1, 2/5, 4/5`, `1, 4, 4/5` and `2, 4, 4`. -/
private noncomputable def sample : Fin 7 → ℝ³ :=
  ![0, !₂[1, 0, 0], !₂[-1, 4, 0], !₂[-3, -5 / 2, 7], !₂[6 / 7, 3, -2], !₂[-19 / 6, -1 / 3, 14 / 3], !₂[13 / 24, -5 / 4, 7 / 6]]

private theorem sample_solid : Solid sample := by
  have key : ∀ (f : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ f, ∀ j,
      (j ∈ f → ⟪!₂[a, c, e], sample j⟫ = ⟪!₂[a, c, e], sample i⟫) ∧
        (j ∉ f → ⟪!₂[a, c, e], sample j⟫ < ⟪!₂[a, c, e], sample i⟫)) →
      ∃ m, IsOuterNormal sample f m := fun f a c e h => ⟨_, h⟩
  intro f hf
  simp only [faces, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => refine key _ 0 (-2) (-3) ?_
  on_goal 2 => refine key _ 0 (-14) (-15) ?_
  on_goal 3 => refine key _ (-56) (-14) (-45) ?_
  on_goal 4 => refine key _ (-56) (-14) (-39) ?_
  on_goal 5 => refine key _ (-112) (-98) (-83) ?_
  on_goal 6 => refine key _ (-8) (-10) (-7) ?_
  on_goal 7 => refine key _ 4 2 3 ?_
  on_goal 8 => refine key _ 28 14 19 ?_
  on_goal 9 => refine key _ 56 14 37 ?_
  on_goal 10 => refine key _ 0 14 13 ?_
  all_goals
    intro i hi j
    fin_cases hi <;> fin_cases j <;> simp [sample, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num

private theorem sample_caps : IsCapWithNumbers sample 1 2 3 5 1 (2/5) (4/5) ∧ IsCapWithNumbers sample 2 1 3 6 1 4 (4/5) ∧
    IsCapWithNumbers sample 3 1 2 4 2 4 4 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    unfold IsCapWithNumbers
    ext k
    fin_cases k <;> simp [sample] <;> norm_num

example : IsLocallyRupert (univ.image sample) := by
  refine locallyRupert_along_m sample 1 (2/5) (4/5) 1 4 (4/5) 2 4 4 sample_solid sample_caps.1 sample_caps.2.1 sample_caps.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp [sample, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num

example : IsLocallyRupert (univ.image sample) := by
  refine locallyRupert_along_w sample 1 (2/5) (4/5) 1 4 (4/5) 2 4 4 sample_solid sample_caps.1 sample_caps.2.1 sample_caps.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  all_goals
    simp [sample, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num

end MinimalityExtra.TricappedHubEdgeTwoProducts

namespace MinimalityExtra

theorem tricappedWithTwoProductsOfOppositeSignAlongTheSecondHubEdgeIsLocallyRupert :
    TricappedWithTwoProductsOfOppositeSignAlongTheSecondHubEdgeIsLocallyRupert :=
  TricappedHubEdgeTwoProducts.locallyRupert_along_m

theorem tricappedWithTwoProductsOfOppositeSignAlongTheThirdHubEdgeIsLocallyRupert :
    TricappedWithTwoProductsOfOppositeSignAlongTheThirdHubEdgeIsLocallyRupert :=
  TricappedHubEdgeTwoProducts.locallyRupert_along_w

end MinimalityExtra
