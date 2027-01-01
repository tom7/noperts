module

public import MinimalityExtra
public import MinimalityExtra.ThreeLargeFirstPiece

/-!
# Six vertices and a tip, three large coefficients: five conditions

The notation is that of `MinimalityExtra/ThreeLargeFirstPiece.lean`. `rows_S` uses three rows, with the tip on the outline in the view
`X - Z`, and `rows_j` uses two views. The statement
`SixVerticesAndATipWithThreeLargeCoefficientsSatisfyFiveConditionsUnlessLocallyRupert`, which collects these pieces, the first piece with
three rows, the first piece of `MinimalityExtra/TwoRowChain.lean` and the theorem on chains of large coefficients, is in
`MinimalityExtra.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ThreeLarge

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar MinimalityExtra.TwoRowChain

variable {N : Nums} {P : Fin 3 → ℝ³}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Pi.zero_apply, zero_add]; ring))

/-- A point on the left of a side, with the given positive number. -/
local macro "left_of" h:term : tactic => `(tactic| (left; refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A point on the line of a side, on the left after the tilt. -/
local macro "tilt_of" h:term : tactic => `(tactic| (right; constructor; · sidecalc
                                                    · refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A turn that is equal to the given number. -/
local macro "turn_of" h:term : tactic => `(tactic| (refine le_of_le_of_eq $h ?_; sidecalc))

/-- A negative turn: minus the given positive number. -/
local macro "neg_of" h:term : tactic => `(tactic| (refine lt_of_eq_of_lt ?_ (neg_neg_of_pos $h); sidecalc))

/-- **The piece with three rows and the tip on the outline.** `K' = b c₃ - (v - 1) c₁` and `g = 1 - c₂`. -/
theorem rows_S (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : 1 ≤ N.a) (u1 : 1 ≤ N.u) (v1 : 1 ≤ N.v) (b1 : N.b < 1)
    (p1 : N.p < 1) (q1 : N.q < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (hT : N.c₁ * (N.a + N.u - N.q) < N.p * (1 - N.c₂ - N.c₃)) (g K' : ℝ) (hg : g = 1 - N.c₂)
    (hK : K' = N.b * N.c₃ - (N.v - 1) * N.c₁) (h1 : 0 < K' * N.a + (N.u - 1) * N.b * g)
    (h2 : N.p * (N.a - 1) * (N.v - 1) < N.u * N.b * (1 - N.q) →
      (N.b * g * (1 - N.c₁ - N.c₃) - N.c₂ * K') * (N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1)) <
        N.c₂ * (N.p * (N.b + N.v - 1) * (N.u * N.b * g + (N.a - 1) * K')))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have g0 : 0 < g := by rw [hg]; linarith [S.sum, S.c₁, S.c₃]
  obtain ⟨x, k, x1, x2, k0, k1, k2, t⟩ :=
    pick_tip N.a N.u N.b N.v N.p N.q N.c₁ N.c₂ N.c₃ g K' a1 u1 v1 S.b S.p q1 S.c₂ S.c₃ S.sum g0 hg hK S.c₁ S.pq h1 h2
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have q' := sub_pos.2 q1
  have b' := sub_pos.2 b1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 a1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 u1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 v1
  have c23 : 0 < 1 - N.c₂ - N.c₃ := by linarith [S.sum, S.c₁]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.sum, S.c₂]
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have aq : 0 < N.a - N.q := by linarith
  have face : 0 < N.q - N.a * (1 - N.p) := by
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by
      have := mul_pos (mul_pos S.u S.q) b'
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have x_1 : 1 < x := by
    have : 1 * (1 - N.q) < x * (1 - N.q) := by linarith
    exact lt_of_mul_lt_mul_right this q'.le
  have x0 : 0 < x := one_pos.trans x_1
  have xaq : N.p ≤ x * (N.a - N.q) := x1.trans (mul_le_mul_of_nonneg_left (by linarith) x0.le)
  have qx : 0 < N.q * x + N.p - 1 := by
    have := mul_lt_mul_of_pos_left x_1 S.q
    linarith
  have sum2 : 1 < x + k := by linarith
  have gc : N.c₁ < g := by rw [hg]; linarith [S.sum, S.c₃]
  -- the weights
  have den : 0 < K' + g * ((N.v - 1) * x - N.b * k) := by linarith
  obtain ⟨y, hy⟩ : ∃ y, y * (K' + g * ((N.v - 1) * x - N.b * k)) = K' * (N.a - N.q) + g * (N.u * N.b + (N.v - 1) * N.p) :=
    ⟨_, div_mul_cancel₀ _ den.ne'⟩
  have y_ge : N.a - N.q ≤ y := by
    have h3 : N.a * ((N.v - 1) * x - N.b * k) ≤ N.b * (N.u - 1) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg aq.le g0.le)
    have h5 : N.a * ((N.a - N.q) * (K' + g * ((N.v - 1) * x - N.b * k))) ≤
        N.a * (K' * (N.a - N.q) + g * (N.u * N.b + (N.v - 1) * N.p)) := by
      have := mul_nonneg (mul_nonneg (mul_nonneg S.b.le S.q.le) u') g0.le
      have := mul_nonneg (mul_nonneg (mul_nonneg S.a.le S.p.le) v') g0.le
      have := mul_pos (mul_pos S.a S.b) g0
      linarith
    have := le_of_mul_le_mul_left h5 S.a
    rw [← hy] at this
    exact le_of_mul_le_mul_right this den
  have y0 : 0 ≤ y := aq.le.trans y_ge
  obtain ⟨α, hα⟩ : ∃ α, α * g = y - N.a + N.q := ⟨_, div_mul_cancel₀ _ g0.ne'⟩
  have al0 : 0 ≤ α := nonneg_of_mul_nonneg_left (show 0 ≤ α * g by rw [hα]; linarith) g0
  obtain ⟨β, hβ⟩ : ∃ β, β * N.b = x * y - N.p - α * N.c₁ := ⟨_, div_mul_cancel₀ _ S.b.ne'⟩
  have β0 : 0 ≤ β := by
    have h3 : 0 ≤ (x * g - N.c₁) * (y - (N.a - N.q)) :=
      mul_nonneg (by have := mul_lt_mul_of_pos_right x_1 g0; linarith) (sub_nonneg.2 y_ge)
    have h4 := mul_le_mul_of_nonneg_left xaq g0.le
    have h5 : g * (β * N.b) = x * y * g - N.p * g - N.c₁ * (α * g) := by rw [hβ]; ring
    rw [hα] at h5
    have h6 : 0 ≤ g * (β * N.b) := by linarith
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right h6 g0) S.b
  have n12 : 0 < N.a - N.p - N.q + N.u := by linarith [S.pq]
  have n14 : 0 < N.a * N.b - N.b * N.q + N.b * N.u + N.p * N.v - N.p := by
    have := mul_pos S.b (show 0 < N.a - N.q + N.u by linarith [S.u])
    have := mul_nonneg S.p.le v'
    linarith
  have n24 : 0 < N.a * N.b + N.a * N.p * N.v - N.a * N.p + N.b * N.q * N.u - N.b * N.q := by
    have := mul_pos S.a S.b
    have := mul_nonneg (mul_nonneg S.a.le S.p.le) v'
    have := mul_nonneg (mul_nonneg S.b.le S.q.le) u'
    linarith
  have n26 : 0 < -N.a * N.b * N.c₃ + N.a * N.b + N.a * N.c₁ * N.v - N.a * N.c₁ + N.b * N.c₂ * N.u + N.b * N.c₃ * N.q
      - N.b * N.q - N.c₁ * N.q * N.v + N.c₁ * N.q + N.c₂ * N.p * N.v - N.c₂ * N.p := by
    have c3 : 0 < 1 - N.c₃ := by linarith [S.sum, S.c₁, S.c₂]
    have := mul_pos (mul_pos S.b c3) aq
    have := mul_nonneg (mul_nonneg S.c₁.le v') aq.le
    have := mul_pos (mul_pos S.b S.c₂) S.u
    have := mul_nonneg (mul_nonneg S.c₂.le S.p.le) v'
    linarith
  have f0 : 0 < N.a * N.p * N.v - N.a * N.v + N.b * N.q * N.u - N.q * N.u + N.q * N.v := by linarith
  have n41 : 0 < N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u + N.p * N.u - N.p * N.v := by
    have := mul_nonneg (mul_nonneg S.p.le S.v.le) a'
    have := mul_pos S.u (show 0 < N.p - N.b * (1 - N.q) by
      have := mul_lt_mul_of_pos_right b1 q'
      linarith)
    linarith
  have n46 : 0 < N.a * N.b * N.c₃ - N.a * N.c₁ * N.v - N.a * N.c₃ * N.p + N.a * N.p * N.v - N.b * N.c₂ * N.u - N.b * N.c₃ * N.q
      + N.b * N.q * N.u - N.c₁ * N.q * N.u + N.c₁ * N.q * N.v + N.c₂ * N.p * N.u - N.c₂ * N.p * N.v := by
    have om : 0 < N.a * N.p * N.v + N.b * N.q * N.u :=
      add_pos (mul_pos (mul_pos S.a S.p) S.v) (mul_pos (mul_pos S.b S.q) S.u)
    linarith [mul_pos om s0, mul_pos S.c₁ f0, mul_pos S.c₂ n41, mul_pos S.c₃ n24]
  have n51 : 0 < N.u * (N.p + N.q - 1) := mul_pos S.u pq
  have n56 : 0 < N.a * N.c₃ * N.p + N.c₁ * N.q * N.u - N.c₁ * N.u - N.c₂ * N.p * N.u - N.c₃ * N.p + N.p * N.u := by
    have h1 : N.c₁ * (1 - N.q) < N.c₁ * N.p := mul_lt_mul_of_pos_left (by linarith) S.c₁
    have h2 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) S.p
    have h3 := mul_pos S.u (show 0 < N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) by linarith)
    have := mul_nonneg (mul_nonneg S.c₃.le S.p.le) a'
    linarith
  obtain ⟨side1, pos1⟩ := first_view S a1 u1 v1 b1 p1 q1 IYZ x k y x1 x2 k0 k1 t y0
  have n33 : 0 < N.a * N.v + N.q * N.u - N.q * N.v := by
    have := mul_pos S.v aq
    have := mul_pos S.q S.u
    linarith
  have tip : 0 < N.p * (1 - N.c₂ - N.c₃) - N.c₁ * (N.a + N.u - N.q) := sub_pos.2 hT
  have tip' : 0 < -N.a * N.c₁ + N.c₁ * N.q - N.c₁ * N.u - N.c₂ * N.p - N.c₃ * N.p + N.p := by linarith
  have c123 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := s0
  have m60 : 0 < N.a * N.c₃ - N.c₁ * N.u - N.c₂ * N.u - N.c₃ * N.p - N.c₃ * N.q + N.u := by
    have h3 := mul_le_mul_of_nonneg_right u1 (show 0 ≤ 1 - N.c₁ - N.c₂ by linarith [S.c₃])
    have := mul_le_mul_of_nonneg_left a1 S.c₃.le
    have := mul_lt_mul_of_pos_left (show N.p + N.q < 2 by linarith) S.c₃
    linarith [S.sum]
  have m20 : 0 < -N.a * N.c₁ - N.a * N.c₃ + N.a + N.c₁ * N.q - N.c₂ * N.p + N.c₂ * N.u + N.c₃ * N.q - N.q := by
    have := mul_pos aq (show 0 < 1 - N.c₁ - N.c₃ by linarith [S.c₂])
    have := mul_pos S.c₂ (show 0 < N.u - N.p by linarith)
    linarith
  have m64 : 0 < N.a * N.b * N.c₃ - N.a * N.c₁ * N.v - N.b * N.c₂ * N.u - N.b * N.c₃ * N.q + N.b * N.u + N.c₁ * N.q * N.v
      - N.c₁ * N.u - N.c₂ * N.p * N.v - N.c₃ * N.p + N.p * N.v := by
    have den' : 0 < N.a + N.u - N.q := by linarith
    have av : 0 < N.a * N.v + N.u - N.q * N.v := by
      have := mul_pos S.v aq
      linarith [S.u]
    have E : 0 < 1 - N.c₂ - N.c₃ := c23
    have h3 : 0 < (N.a + N.u - N.q) * (N.b * N.u + N.p * N.v) - N.p * (N.a * N.v + N.u - N.q * N.v) := by
      have := mul_pos (mul_pos S.b S.u) den'
      have := mul_nonneg (mul_nonneg S.p.le S.u.le) v'
      linarith
    have h4 : 0 < (N.a + N.u - N.q) * (N.b * N.u + N.p * N.v - N.b * N.q - N.p + N.a * N.b) := by
      have := mul_pos S.b den'
      have := mul_nonneg S.p.le v'
      exact mul_pos den' (by linarith)
    have h5 := mul_lt_mul_of_pos_right hT av
    refine pos_of_mul_pos_right (a := _) ?_ den'.le
    have := mul_pos E h3
    have := mul_pos S.c₃ h4
    linarith
  have m23 : 0 < -N.a * N.c₁ - N.a * N.c₃ * N.p + N.a * N.p - N.c₁ * N.q * N.u + N.c₁ * N.q + N.c₂ * N.p * N.u
      - N.c₂ * N.p := by
    have den' : 0 < N.a + N.u - N.q := by linarith
    have aq' : 0 < N.a + N.q * N.u - N.q := by
      have := mul_nonneg S.q.le u'
      linarith
    have h3 := mul_lt_mul_of_pos_right hT aq'
    have h4 := mul_nonneg (mul_nonneg (mul_nonneg S.p.le c23.le) aq.le) au.le
    have h5 := mul_nonneg (mul_nonneg (mul_nonneg S.p.le S.c₂.le) den'.le) au.le
    have : 0 < (N.a + N.u - N.q) * (-N.a * N.c₁ - N.a * N.c₃ * N.p + N.a * N.p - N.c₁ * N.q * N.u + N.c₁ * N.q
        + N.c₂ * N.p * N.u - N.c₂ * N.p) := by linarith
    exact pos_of_mul_pos_right this den'.le
  have side2 : ∀ i : Fin 5, Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] (![1, 6, 2, 4, 5] i) (![1, 6, 2, 4, 5] (i + 1)) := by
    have s16 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 1 6 := by
      intro j j1 j2
      fin_cases j
      · left_of m60
      · exact absurd rfl j1
      · left_of tip
      · left_of n56
      · left_of m64
      · left_of n56
      · exact absurd rfl j2
    have s62 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 6 2 := by
      intro j j1 j2
      fin_cases j
      · left_of m20
      · left_of tip
      · exact absurd rfl j2
      · left_of m23
      · left_of n26
      · left_of m23
      · exact absurd rfl j1
    have s24 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 2 4 := by
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos aq bv)
      · left_of n14
      · exact absurd rfl j1
      · left_of n24
      · exact absurd rfl j2
      · left_of n24
      · left_of n26
    have s45 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 4 5 := by
      intro j j1 j2
      fin_cases j
      · left_of f0
      · left_of n41
      · left_of n24
      · tilt_of n33
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of n46
    have s51 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 5 1 := by
      intro j j1 j2
      fin_cases j
      · left_of n51
      · exact absurd rfl j2
      · left_of (mul_pos S.p au)
      · tilt_of (mul_pos S.u q')
      · left_of n41
      · exact absurd rfl j1
      · left_of n56
    intro i
    fin_cases i
    exacts [s16, s62, s24, s45, s51]
  have T4 : 0 < N.u * N.b * g + (N.a - 1) * K' := by
    rcases lt_or_ge (N.p * (N.a - 1) * (N.v - 1)) (N.u * N.b * (1 - N.q)) with D | D
    · rcases le_or_gt 0 K' with s | s
      · have := mul_pos (mul_pos S.u S.b) g0
        have := mul_nonneg a' s
        linarith
      · by_contra hc
        have h3 := h2 D
        have h4 : N.c₂ * (N.p * (N.b + N.v - 1) * (N.u * N.b * g + (N.a - 1) * K')) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos S.c₂.le (mul_nonpos_of_nonneg_of_nonpos (mul_pos S.p bv).le (not_lt.1 hc))
        have h5 : 0 < N.b * g * (1 - N.c₁ - N.c₃) - N.c₂ * K' := by
          have := mul_pos (mul_pos S.b g0) c13
          have := mul_pos S.c₂ (neg_pos.2 s)
          linarith
        have := mul_pos h5 (sub_pos.2 D)
        linarith
    · have := mul_pos (mul_pos S.b g0) au
      have h3 := mul_le_mul_of_nonneg_left (show -((N.u - 1) * N.b * g) ≤ K' * N.a by linarith) a'
      have : 0 < N.a * (N.u * N.b * g + (N.a - 1) * K') := by linarith
      exact pos_of_mul_pos_right this S.a.le
  have t1 : 0 ≤ N.b * (1 - N.c₂ - N.c₃) + N.c₁ * (N.v - 1) := add_nonneg (mul_pos S.b c23).le (mul_nonneg S.c₁.le v')
  have t2 : 0 ≤ N.b * (1 - N.c₂ - N.c₃ * N.q) + N.p * (N.v - 1) * (1 - N.c₂) + N.c₁ * N.q * (N.v - 1) := by
    have h3 : 0 < 1 - N.c₂ - N.c₃ * N.q := by
      have := mul_lt_mul_of_pos_left q1 S.c₃
      linarith
    exact add_nonneg (add_nonneg (mul_pos S.b h3).le (mul_nonneg (mul_nonneg S.p.le v') (by linarith [S.c₁, S.c₃, S.sum])))
      (mul_nonneg (mul_pos S.c₁ S.q).le v')
  have t3 : 0 ≤ N.b * N.c₃ * (1 - N.q) - N.c₁ * N.v * (1 - N.q) + N.p * (N.v * (1 - N.c₂) - N.c₃) := by
    have h3 : 0 < N.v * (1 - N.c₂) - N.c₃ := by
      have := mul_le_mul_of_nonneg_right v1 (show 0 ≤ 1 - N.c₂ by linarith [S.c₁, S.c₃, S.sum])
      linarith [S.c₁, S.sum]
    have h4 := mul_le_mul_of_nonneg_right (show 1 - N.q ≤ N.p by linarith [S.pq]) h3.le
    have h5 := mul_le_mul_of_nonneg_right (show N.c₁ * N.v ≤ (1 - N.c₂ - N.c₃) * N.v from
      mul_le_mul_of_nonneg_right (by linarith [S.sum]) S.v.le) q'.le
    have := mul_nonneg (mul_nonneg S.c₃.le v') q'.le
    have := mul_nonneg (mul_pos S.b S.c₃).le q'.le
    linarith
  have pos2 : ∀ i : Fin 5, 0 ≤ cdet (N.e (![1, 6, 2, 4, 5] i)) (N.e (![1, 6, 2, 4, 5] (i + 1))) (N.e (![1, 6, 2, 4, 5] (i + 2)))
      ![-α * N.c₁, α * g, -α * N.c₃] := by
    rw [hg]
    intro i
    fin_cases i
    · turn_of (le_refl (0 : ℝ))
    · turn_of (mul_nonneg al0 t1)
    · turn_of (mul_nonneg al0 t2)
    · turn_of (mul_nonneg al0 t3)
    · turn_of (le_refl (0 : ℝ))
  have side3 : ∀ i : Fin 5, Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] (![1, 6, 2, 4, 3] i) (![1, 6, 2, 4, 3] (i + 1)) := by
    have s16 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 1 6 := by
      intro j j1 j2
      fin_cases j
      · left_of m60
      · exact absurd rfl j1
      · left_of tip
      · left_of n56
      · left_of m64
      · left_of n56
      · exact absurd rfl j2
    have s62 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 6 2 := by
      intro j j1 j2
      fin_cases j
      · left_of m20
      · left_of tip
      · exact absurd rfl j2
      · left_of m23
      · left_of n26
      · left_of m23
      · exact absurd rfl j1
    have s24 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 2 4 := by
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos aq bv)
      · left_of n14
      · exact absurd rfl j1
      · left_of n24
      · exact absurd rfl j2
      · left_of n24
      · left_of n26
    have s43 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 4 3 := by
      intro j j1 j2
      fin_cases j
      · left_of f0
      · left_of n41
      · left_of n24
      · exact absurd rfl j2
      · exact absurd rfl j1
      · tilt_of n33
      · left_of n46
    have s31 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 3 1 := by
      intro j j1 j2
      fin_cases j
      · left_of n51
      · exact absurd rfl j2
      · left_of (mul_pos S.p au)
      · exact absurd rfl j1
      · left_of n41
      · tilt_of (mul_pos S.u q')
      · left_of n56
    intro i
    fin_cases i
    exacts [s16, s62, s24, s43, s31]
  have pos3 : ∀ i : Fin 5, 0 ≤ cdet (N.e (![1, 6, 2, 4, 3] i)) (N.e (![1, 6, 2, 4, 3] (i + 1))) (N.e (![1, 6, 2, 4, 3] (i + 2)))
      ![-β * N.b, 0, β * (1 - N.v)] := by
    have T : 0 ≤ N.b * (N.u * (1 - N.c₂) + (N.a - 1) * N.c₃) - N.c₁ * (N.a - 1) * (N.v - 1) := by
      rw [hg, hK] at T4; linarith
    intro i
    fin_cases i
    · turn_of (mul_nonneg β0 t1)
    · turn_of (le_refl (0 : ℝ))
    · turn_of (le_refl (0 : ℝ))
    · turn_of (mul_nonneg β0 (mul_pos S.b au).le)
    · turn_of (mul_nonneg β0 T)
  have w0 : ∃ i, ![-x, 1, -k] i ≠ 0 := ⟨1, by simp⟩
  have m0 : ∃ i, ![-N.p, N.a - N.q, N.u] i ≠ 0 := ⟨2, by simpa using S.u.ne'⟩
  have e1 : (-y) • vec P ![-N.p, N.a - N.q, N.u] = vec P ![y * N.p, -y * (N.a - N.q), -y * N.u] := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have sum : (-y) • vec P ![-x, 1, -k] + vec P ![-α * N.c₁, α * g, -α * N.c₃] + vec P ![-β * N.b, 0, β * (1 - N.v)] =
      -vec P ![-N.p, N.a - N.q, N.u] := by
    have c0 : y * x - α * N.c₁ - β * N.b = N.p := by linear_combination -hβ
    have c1 : -y + α * g = N.q - N.a := by linear_combination hα
    have c2 : y * k - α * N.c₃ + β * (1 - N.v) = -N.u := by
      refine mul_left_cancel₀ (mul_pos S.b g0).ne' ?_
      linear_combination -hy + (g * (1 - N.v)) * hβ + (-(N.b * N.c₃) - (1 - N.v) * N.c₁) * hα +
        (y - N.a + N.q) * hK
    have e : (-y) • vec P ![-x, 1, -k] + vec P ![-α * N.c₁, α * g, -α * N.c₃] + vec P ![-β * N.b, 0, β * (1 - N.v)] =
        (y * x - α * N.c₁ - β * N.b) • P 0 + (-y + α * g) • P 1 + (y * k - α * N.c₃ + β * (1 - N.v)) • P 2 := by
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [e, c0, c1, c2]
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  exact locallyRupert_of_rows_with_a_common_view (pt N P) ![0, 2, 3, 5] ![1, 6, 2, 4, 5] ![1, 6, 2, 4, 3] (vec P ![-x, 1, -k])
    (vec P ![-N.p, N.a - N.q, N.u]) _ _ (-y) (by decide) (by decide) (by decide) (vec_ne hD m0) sum
    (e1 ▸ tilt_mem hD w0 _ (by decide) side1 _ pos1) (tilt_mem hD m0 _ (by decide) side2 _ pos2)
    (tilt_mem hD m0 _ (by decide) side3 _ pos3) A

/-- **The piece `j`.** The two views are `J`, with the outline `I`, `J`, `X`, `Y`, and a view `(-1, j, k)` in the plane `K X Y`,
  with
the outline `J`, `K`, `X` or `J`, `K`, `X`, `Z`. -/
theorem rows_j (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : 1 ≤ N.a) (u1 : 1 ≤ N.u) (v1 : 1 ≤ N.v) (b1 : N.b < 1)
    (p1 : N.p < 1) (q1 : N.q < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (h : (N.b * (1 - N.c₂ - N.c₃) + (N.v - 1) * N.c₁) * (N.a * N.v + (1 - N.b) * (N.u - 1)) <
      N.c₁ * (N.a + N.u - 1) * (N.b + N.v - 1))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have q' := sub_pos.2 q1
  have p' := sub_pos.2 p1
  have b' := sub_pos.2 b1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 a1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 u1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 v1
  have face : 0 < N.q - N.a * (1 - N.p) := by
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by
      have := mul_pos (mul_pos S.u S.q) b'
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have : N.q * (N.u * (1 - N.b)) < N.q * N.v := by
      have := mul_nonneg (mul_nonneg S.a.le S.v.le) p'.le
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.q.le)
  -- the second view
  obtain ⟨j, k, j0, jl, k0, kM, hk, tip, turn3⟩ : ∃ j k : ℝ, 0 < j ∧ j < 1 ∧ 0 < k ∧ k < N.u ∧
      N.a * N.b * k = N.b * (N.u - 1) * j - N.a * (N.v - 1) ∧ 1 - N.c₂ - N.c₃ < N.c₁ * (j + k) ∧
      (1 - N.b) * k + N.v * j < N.v := by
    have D0 : 0 < N.a * N.v + (1 - N.b) * (N.u - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos S.a S.v) (mul_nonneg b'.le u')
    have ab := mul_pos S.a S.b
    obtain ⟨J, hJ⟩ : ∃ J, J * (N.b * (N.a * N.v + (1 - N.b) * (N.u - 1))) = N.a * (N.b * N.v + (1 - N.b) * (N.v - 1)) :=
      ⟨_, div_mul_cancel₀ _ (mul_pos S.b D0).ne'⟩
    have G : 0 < N.c₁ * (J * (N.b * (N.a + N.u - 1)) - N.a * (N.v - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃) := by
      have : 0 < (N.a * N.v + (1 - N.b) * (N.u - 1)) *
          (N.c₁ * (J * (N.b * (N.a + N.u - 1)) - N.a * (N.v - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃)) := by
        have e : (N.a * N.v + (1 - N.b) * (N.u - 1)) *
            (N.c₁ * (J * (N.b * (N.a + N.u - 1)) - N.a * (N.v - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃)) =
            N.a * (N.c₁ * (N.a + N.u - 1) * (N.b + N.v - 1) -
              (N.b * (1 - N.c₂ - N.c₃) + (N.v - 1) * N.c₁) * (N.a * N.v + (1 - N.b) * (N.u - 1))) := by
          linear_combination (N.c₁ * (N.a + N.u - 1)) * hJ
        rw [e]
        exact mul_pos S.a (sub_pos.2 h)
      exact pos_of_mul_pos_right this D0.le
    have J0 : 0 < J := by
      have : 0 < J * (N.b * (N.a * N.v + (1 - N.b) * (N.u - 1))) := by
        rw [hJ]
        exact mul_pos S.a (add_pos_of_pos_of_nonneg (mul_pos S.b S.v) (mul_nonneg b'.le v'))
      exact pos_of_mul_pos_left this (mul_pos S.b D0).le
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e0 := Lex.ev (m₁ := -1) (Or.inl J0)
    have e1 := Lex.ev (m₁ := -(N.c₁ * (N.b * (N.a + N.u - 1)))) (Or.inl G)
    obtain ⟨τ, τ0, e0, e1⟩ := (H.and (e0.and e1)).exists
    obtain ⟨j, hj⟩ : ∃ j, j = J - τ := ⟨_, rfl⟩
    have j0 : 0 < j := by linarith
    obtain ⟨k, hk⟩ : ∃ k, N.a * N.b * k = N.b * (N.u - 1) * j - N.a * (N.v - 1) := ⟨_, mul_div_cancel₀ _ ab.ne'⟩
    have tip : 1 - N.c₂ - N.c₃ < N.c₁ * (j + k) := by
      refine lt_of_mul_lt_mul_left ?_ ab.le
      have e := congrArg (N.c₁ * ·) hk
      rw [hj] at e ⊢
      linarith
    have turn3 : (1 - N.b) * k + N.v * j < N.v := by
      refine lt_of_mul_lt_mul_left ?_ ab.le
      have e := congrArg ((1 - N.b) * ·) hk
      have f := mul_lt_mul_of_pos_left (show j < J by linarith) (mul_pos S.b D0)
      linarith
    have jk : 1 < j + k := by
      have : N.c₁ * 1 < N.c₁ * (j + k) := by linarith [S.sum]
      exact lt_of_mul_lt_mul_left this S.c₁.le
    have jl : j < 1 := by
      by_contra hc
      have hc' : 0 ≤ j - 1 := sub_nonneg.2 (not_lt.1 hc)
      have h1 := mul_nonneg (show 0 ≤ N.v - (1 - N.b) by linarith) hc'
      have : (1 - N.b) * (j + k) < (1 - N.b) * 1 := by linarith
      have := lt_of_mul_lt_mul_left this b'.le
      linarith
    have kM : k < N.u := by
      have : N.a * N.b * k < N.a * N.b * N.u := by
        have h1 := mul_le_mul_of_nonneg_left jl.le (mul_nonneg S.b.le u')
        have h2 := mul_le_mul_of_nonneg_right a1 (mul_pos S.b S.u).le
        have := mul_nonneg S.a.le v'
        linarith [S.b]
      exact lt_of_mul_lt_mul_left this ab.le
    exact ⟨j, k, j0, jl, by linarith, kM, hk, tip, turn3⟩
  have jk : 1 < j + k := by
    have : N.c₁ * 1 < N.c₁ * (j + k) := by linarith [S.sum]
    exact lt_of_mul_lt_mul_left this S.c₁.le
  have j' := sub_pos.2 jl
  have bj : N.b * j < 1 := by
    have := mul_lt_mul_of_pos_left jl S.b
    linarith
  -- the first view, `J`
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.sum, S.c₂]
  have Y5 : 0 < N.b * N.u - N.p * N.u + N.p * N.v := by
    have h1 := mul_lt_mul_of_pos_left (show N.u - N.v < N.u * N.b by linarith) S.p
    have h2 := mul_le_mul_of_nonneg_right p1.le (mul_pos S.u S.b).le
    linarith
  have Y6 : 0 < -N.b * N.c₃ + N.b * N.u - N.c₁ * N.u + N.c₁ * N.v := by
    have h1 := mul_nonneg S.c₁.le vu.le
    have h2 : 1 * (1 - N.c₁) ≤ N.u * (1 - N.c₁) :=
      mul_le_mul_of_nonneg_right u1 (by linarith [S.sum, S.c₂, S.c₃])
    have := mul_pos S.b (show 0 < N.u * (1 - N.c₁) - N.c₃ by linarith)
    linarith
  have Z6 : 0 < N.b * N.c₃ - N.c₁ * N.v - N.c₃ + N.v := by
    have h2 : 1 * (1 - N.c₁) ≤ N.v * (1 - N.c₁) :=
      mul_le_mul_of_nonneg_right v1 (by linarith [S.sum, S.c₂, S.c₃])
    have := mul_pos S.b S.c₃
    linarith
  have sideJ : ∀ i : Fin 4, Side N ![0, 1, 0] ![1, 0, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
    have s01 : Side N ![0, 1, 0] ![1, 0, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of one_pos
      · left_of S.u
      · left_of S.v
      · tilt_of pq
      · left_of S.c₃
    have s13 : Side N ![0, 1, 0] ![1, 0, -1] 1 3 := by
      intro j j1 j2
      fin_cases j
      · left_of S.u
      · exact absurd rfl j1
      · tilt_of au
      · exact absurd rfl j2
      · left_of (mul_pos S.b S.u)
      · left_of (mul_pos S.p S.u)
      · left_of (mul_pos S.c₁ S.u)
    have s34 : Side N ![0, 1, 0] ![1, 0, -1] 3 4 := by
      intro j j1 j2
      fin_cases j
      · left_of (show 0 < N.b * N.u - N.u + N.v by linarith)
      · left_of (mul_pos S.b S.u)
      · rcases u1.lt_or_eq with w | w
        · left_of (mul_pos S.b (sub_pos.2 w))
        · right; constructor
          · simp only [cdet, Nums.e, ← w, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq (add_pos_of_pos_of_nonneg (mul_pos S.a S.b) (mul_nonneg S.a.le v')) ?_; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of Y5
      · left_of Y6
    have s40 : Side N ![0, 1, 0] ![1, 0, -1] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of S.v
      · left_of bv
      · left_of (show 0 < N.b * N.u - N.u + N.v by linarith)
      · exact absurd rfl j1
      · left_of (mul_pos S.v p')
      · left_of Z6
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
  have posJ : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![0, 1, 0]
    := by
    intro i
    fin_cases i
    · turn_of S.u.le
    · turn_of (mul_pos S.b S.u).le
    · turn_of (show 0 ≤ N.b * N.u - N.u + N.v by linarith)
    · turn_of S.v.le
  have T1 : 0 < N.b * k * (N.a - 1) + (N.a - 1) * N.v + N.u * (1 - N.b * j) :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (mul_pos S.b k0).le a') (mul_nonneg a' S.v.le))
      (mul_pos S.u (sub_pos.2 bj))
  have negU : ∀ i : Fin 4, cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2)))
      ![-1, j, k] < 0 := by
    have T0 : 0 < (N.a - 1) * k + N.u * (1 - j) := add_pos_of_nonneg_of_pos (mul_nonneg a' k0.le) (mul_pos S.u j')
    have T2 : 0 < N.a - N.b * j + j * (N.u - N.v) - N.a * k := by
      have : 0 < N.b * (N.a - N.b * j + j * (N.u - N.v) - N.a * k) := by
        have e : N.b * (N.a - N.b * j + j * (N.u - N.v) - N.a * k) = (N.a - N.b * j) * (N.b + N.v - 1) := by
          linear_combination -hk
        rw [e]
        exact mul_pos (by linarith) bv
      exact pos_of_mul_pos_right this S.b.le
    have T3 : 0 < N.v - ((1 - N.b) * k + N.v * j) := sub_pos.2 turn3
    intro i
    fin_cases i
    · neg_of T0
    · neg_of T1
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos T2)
      simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceAdd]
      linear_combination -hk
    · neg_of T3
  -- the second view, `(-1, j, k)`
  have U6 : 0 < N.c₁ * j + N.c₁ * k + N.c₂ + N.c₃ - 1 := by linarith
  have U5 : 0 < j * N.p + k * N.p + N.q - 1 := by
    have := mul_lt_mul_of_pos_left jk S.p
    linarith
  have U4 : 0 < N.b * j + N.b * k + N.v - 1 := by
    have := mul_lt_mul_of_pos_left jk S.b
    linarith
  have K0 : 0 < N.a + (N.u - 1) * j - N.a * k := by
    have : 0 < N.b * (N.a + (N.u - 1) * j - N.a * k) := by
      have := mul_nonneg S.a.le v'
      have := mul_pos S.a S.b
      linarith
    exact pos_of_mul_pos_right this S.b.le
  have K5 : 0 < -N.a * k * N.p + N.a + j * N.p * N.u - j * N.p + N.q * N.u - N.q := by
    have : 0 < N.b * (-N.a * k * N.p + N.a + j * N.p * N.u - j * N.p + N.q * N.u - N.q) := by
      have e := congrArg (N.p * ·) hk
      have := mul_nonneg (mul_nonneg S.a.le S.p.le) v'
      have := mul_pos S.a S.b
      have := mul_nonneg (mul_nonneg S.b.le S.q.le) u'
      linarith
    exact pos_of_mul_pos_right this S.b.le
  have K6 : 0 < -N.a * N.c₁ * k - N.a * N.c₃ + N.a + N.c₁ * j * N.u - N.c₁ * j + N.c₂ * N.u - N.c₂ := by
    have D : 0 ≤ (N.u - 1) * j - N.a * k := by
      have : 0 ≤ N.b * ((N.u - 1) * j - N.a * k) := by
        have := mul_nonneg S.a.le v'
        linarith
      exact nonneg_of_mul_nonneg_right this S.b
    have := mul_nonneg S.c₁.le D
    have := mul_pos S.a (show 0 < 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
    have := mul_nonneg S.c₂.le u'
    linarith
  have M0 : 0 < N.a * k - j * N.u - k + N.u := by
    have := mul_nonneg k0.le a'
    have := mul_pos S.u j'
    linarith
  have M4 : 0 < N.a * N.b * k + N.a * N.v - N.b * j * N.u - N.b * k + N.u - N.v := by linarith
  have M6 : 0 < N.a * N.c₁ * k + N.a * N.c₃ - N.c₁ * j * N.u - N.c₁ * k - N.c₂ * N.u - N.c₃ + N.u := by
    have h1 : 0 < 1 - N.c₁ * j - N.c₂ := by
      have := mul_lt_mul_of_pos_left jl S.c₁
      linarith [S.sum, S.c₃]
    have := mul_pos S.u h1
    have := mul_nonneg (mul_nonneg S.c₁.le k0.le) a'
    have := mul_nonneg S.c₃.le a'
    linarith
  have tilt4 : 0 < N.a * N.b := mul_pos S.a S.b
  have w0 : ∃ i, (![0, 1, 0] : Fin 3 → ℝ) i ≠ 0 := ⟨1, by simp⟩
  have u0 : ∃ i, ![-1, j, k] i ≠ 0 := ⟨0, by simp⟩
  have s12 : Side N ![-1, j, k] ![0, -N.a, -N.u] 1 2 := by
    intro i i1 i2
    fin_cases i
    · left_of (show 0 < j + k - 1 by linarith)
    · exact absurd rfl i1
    · exact absurd rfl i2
    · left_of au
    · left_of U4
    · left_of U5
    · left_of U6
  have s23 : Side N ![-1, j, k] ![0, -N.a, -N.u] 2 3 := by
    intro i i1 i2
    fin_cases i
    · left_of K0
    · left_of au
    · exact absurd rfl i1
    · exact absurd rfl i2
    · right; constructor
      · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination -hk
      · refine lt_of_lt_of_eq tilt4 ?_; sidecalc
    · left_of K5
    · left_of K6
  rcases le_or_gt 0 (N.p * k * (N.a - 1) + N.u * (1 - N.q - N.p * j)) with Z | Z
  · have s31 : Side N ![-1, j, k] ![0, -N.a, -N.u] 3 1 := by
      intro i i1 i2
      fin_cases i
      · left_of M0
      · exact absurd rfl i2
      · left_of au
      · exact absurd rfl i1
      · left_of M4
      · rcases Z.lt_or_eq with z | z
        · left_of z
        · right; constructor
          · refine Eq.trans ?_ z.symm; sidecalc
          · refine lt_of_lt_of_eq (mul_pos S.p S.u) ?_; sidecalc
      · left_of M6
    have side : ∀ i : Fin 3, Side N ![-1, j, k] ![0, -N.a, -N.u] (![1, 2, 3] i) (![1, 2, 3] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s12, s23, s31]
    have pos' : ∀ i : Fin 3, 0 ≤ cdet (N.e (![1, 2, 3] i)) (N.e (![1, 2, 3] (i + 1))) (N.e (![1, 2, 3] (i + 2))) ![0, 1, 0] := by
      intro i
      fin_cases i <;> turn_of (le_refl (0 : ℝ))
    exact two_views_tilt hD ![0, 1, 0] ![-1, j, k] ![1, 0, -1] ![0, -N.a, -N.u] w0 u0 ![0, 1, 3, 4] ![1, 2, 3] (by decide)
      (by decide) (by decide) (by decide) sideJ side posJ negU pos' A
  · have Z' : 0 < N.p * j + N.q - 1 := by
      have := mul_nonneg (mul_nonneg S.p.le k0.le) a'
      have : 0 < N.u * (N.p * j + N.q - 1) := by linarith
      exact pos_of_mul_pos_right this S.u.le
    have Q1 : 0 < -N.a * k * N.p + j * N.p * N.u + k * N.p + N.q * N.u - N.u := by linarith
    have Q0 : 0 < -N.a * k * N.p + N.a * k + j * N.p * N.u - j * N.u - k * N.q + N.q * N.u := by
      have h1 : N.q - N.a * (1 - N.p) ≤ N.q - j * (1 - N.p) := by
        have := mul_le_mul_of_nonneg_right (show j ≤ N.a by linarith) p'.le
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 S.u.le
      have h3 := mul_lt_mul_of_pos_right kM face
      linarith
    have Q4 : 0 < N.a * N.b * k - N.a * k * N.p + N.a * N.v - N.b * j * N.u - N.b * k * N.q + j * N.p * N.u - j * N.p * N.v
        + N.q * N.u - N.q * N.v := by
      have : 0 < N.a * N.b * (N.a * N.b * k - N.a * k * N.p + N.a * N.v - N.b * j * N.u - N.b * k * N.q + j * N.p * N.u
          - j * N.p * N.v + N.q * N.u - N.q * N.v) := by
        have e : N.a * N.b * (N.a * N.b * k - N.a * k * N.p + N.a * N.v - N.b * j * N.u - N.b * k * N.q + j * N.p * N.u
            - j * N.p * N.v + N.q * N.u - N.q * N.v) =
            (N.a - N.b * j) * (N.a * N.p * (N.v - 1) + N.a * N.b + N.q * N.b * (N.u - 1)) := by
          linear_combination (N.a * N.b - N.a * N.p - N.b * N.q) * hk
        rw [e]
        have h1 := mul_nonneg (mul_pos S.a S.p).le v'
        have h2 := mul_nonneg (mul_pos S.q S.b).le u'
        exact mul_pos (by linarith) (by linarith [mul_pos S.a S.b])
      exact pos_of_mul_pos_right this tilt4.le
    have Q6 : 0 < N.a * N.c₁ * k + N.a * N.c₃ - N.a * k * N.p - N.c₁ * j * N.u - N.c₁ * k * N.q + N.c₂ * k * N.p - N.c₂ * N.u
        - N.c₃ * j * N.p - N.c₃ * N.q + j * N.p * N.u + N.q * N.u := by
      have O : 0 < N.u * (j * N.p + N.q) - N.a * k * N.p := by
        have := mul_lt_mul_of_pos_left p1 k0
        linarith
      have om : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
      have := mul_pos S.c₁ Q0
      have := mul_pos S.c₂ Q1
      have := mul_pos S.c₃ K5
      have := mul_pos om O
      linarith
    have R4 : 0 < N.b * k * N.q - N.b * k + j * N.p * N.v + k * N.p + N.q * N.v - N.v := by
      have h1 := mul_lt_mul_of_pos_left (show 1 - N.q < N.p by linarith) (mul_pos S.b k0)
      have h2 := mul_le_mul_of_nonneg_right b1.le (mul_pos k0 S.p).le
      have := mul_pos S.v Z'
      linarith
    have R6 : 0 < N.c₁ * k * N.q - N.c₁ * k - N.c₂ * k * N.p + N.c₃ * j * N.p + N.c₃ * N.q - N.c₃ + k * N.p := by
      have h1 := mul_lt_mul_of_pos_left (show 1 - N.q < N.p by linarith) S.c₁
      have h2 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) S.p
      have := mul_pos k0 (show 0 < N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) by linarith)
      have := mul_pos S.c₃ Z'
      linarith
    have s35 : Side N ![-1, j, k] ![0, -N.a, -N.u] 3 5 := by
      intro i i1 i2
      fin_cases i
      · left_of Q0
      · left_of Q1
      · left_of K5
      · exact absurd rfl i1
      · left_of Q4
      · exact absurd rfl i2
      · left_of Q6
    have s51 : Side N ![-1, j, k] ![0, -N.a, -N.u] 5 1 := by
      intro i i1 i2
      fin_cases i
      · left_of (mul_pos k0 pq)
      · exact absurd rfl i2
      · left_of U5
      · left_of Q1
      · left_of R4
      · exact absurd rfl i1
      · left_of R6
    have side : ∀ i : Fin 4, Side N ![-1, j, k] ![0, -N.a, -N.u] (![1, 2, 3, 5] i) (![1, 2, 3, 5] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s12, s23, s35, s51]
    have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 3, 5] i)) (N.e (![1, 2, 3, 5] (i + 1))) (N.e (![1, 2, 3, 5] (i + 2)))
        ![0, 1, 0] := by
      intro i
      fin_cases i
      · turn_of (le_refl (0 : ℝ))
      · turn_of (mul_nonneg S.p.le u')
      · turn_of (mul_pos S.p S.u).le
      · turn_of S.p.le
    exact two_views_tilt hD ![0, 1, 0] ![-1, j, k] ![1, 0, -1] ![0, -N.a, -N.u] w0 u0 ![0, 1, 3, 4] ![1, 2, 3, 5] (by decide)
      (by decide) (by decide) (by decide) sideJ side posJ negU pos' A

end MinimalityExtra.ThreeLarge

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar MinimalityExtra.TwoRowChain MinimalityExtra.ThreeLarge

/-! ## The statements about the points -/

/-- **Second piece with three rows**, with the tip on the outline in the view `X - Z`. The notation is that of
`sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert`.

Why: the three views are one with the outline `I`, `K`, `X`, `Z`, and twice `X - Z`, with the outlines `J`, `T`, `K`, `Y`, `Z` and
  `J`, `T`,
`K`, `Y`, `X`. -/
theorem sixVerticesAndATipWithThreeLargeSecondThreeRowPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → 1 ≤ v → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    c₁ * (a + u - q) < p * (1 - c₂ - c₃) →
    0 < (b * c₃ - (v - 1) * c₁) * a + (u - 1) * b * (1 - c₂) →
    (p * (a - 1) * (v - 1) < u * b * (1 - q) →
      (b * (1 - c₂) * (1 - c₁ - c₃) - c₂ * (b * c₃ - (v - 1) * c₁)) * (u * b * (1 - q) - p * (a - 1) * (v - 1)) <
        c₂ * (p * (b + v - 1) * (u * b * (1 - c₂) + (a - 1) * (b * c₃ - (v - 1) * c₁)))) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hT h1 h2
  rw [seven_points]
  exact rows_S (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (base_of a1 v1 (by linarith) b0 b1 p0 p1 q0 IYZ c10 c20 c30 csum) a1 u1 v1 b1 p1 q1 IYZ hT _ _ rfl rfl h1 h2 _

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (11/10 : ℝ) • P 1 + (23/10 : ℝ) • P 2, (7/10 : ℝ) • P 0 + (19/10 : ℝ) • P 2, (7/10 : ℝ) • P 0 + (4/5 : ℝ) •
        P 1,
      (1/10 : ℝ) • P 0 + (1/10 : ℝ) • P 1 + (1/5 : ℝ) • P 2]) :=
  sixVerticesAndATipWithThreeLargeSecondThreeRowPieceIsLocallyRupert P (11/10) (23/10) (7/10) (19/10) (7/10) (4/5) (1/10) (1/10)
    (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **A piece with two rows.** The notation is that of `sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert`.

Why: the two views are `J`, with the outline `I`, `J`, `X`, `Y`, and a view in the plane `K X Y`, with the outline `J`, `K`, `X` or
  `J`,
`K`, `X`, `Z`. -/
theorem sixVerticesAndATipWithThreeLargeTwoRowPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → 1 ≤ v → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (b * (1 - c₂ - c₃) + (v - 1) * c₁) * (a * v + (1 - b) * (u - 1)) < c₁ * (a + u - 1) * (b + v - 1) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h
  rw [seven_points]
  exact rows_j (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (base_of a1 v1 (by linarith) b0 b1 p0 p1 q0 IYZ c10 c20 c30 csum) a1 u1 v1 b1 p1 q1 IYZ h _

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (13/10 : ℝ) • P 1 + (21/10 : ℝ) • P 2, (4/5 : ℝ) • P 0 + (6/5 : ℝ) • P 2, (9/10 : ℝ) • P 0 + (3/10 : ℝ) • P
        1,
      (1/2 : ℝ) • P 0 + (1/10 : ℝ) • P 1 + (1/5 : ℝ) • P 2]) :=
  sixVerticesAndATipWithThreeLargeTwoRowPieceIsLocallyRupert P (13/10) (21/10) (4/5) (6/5) (9/10) (3/10) (1/2) (1/10) (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The theorem on chains of large coefficients, for three large coefficients. -/
private theorem chain_three (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) (hP : LinearIndependent ℝ P) (a1 : 1 ≤ a) (u1 : 1 ≤ u)
    (v1 : 1 ≤ v) (b0 : 0 < b) (b1 : b < 1) (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q) (q1 : q < 1)
    (IYZ : a * v * (1 - p) + u * q * (1 - b) < v * q) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃) (csum : c₁ + c₂ + c₃ < 1)
    (U : a * (1 - p) ≤ q * (b + v - u)) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  have key := sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert P ![a, v, p] ![u, b, q] ![c₁, c₂, c₃] hP
    (by intro l; fin_cases l <;> simp <;> constructor <;> linarith)
    (by simpa using IYZ)
    (by intro l; fin_cases l <;> simpa)
    (by simpa [Fin.sum_univ_three] using csum)
    (by simpa using a1) (by simpa using v1) (by simpa using b1) (by simpa using p1) (by simpa using q1)
    (by
      simp only [Matrix.cons_val]
      linarith [mul_le_mul_of_nonneg_left u1 q0.le, mul_nonneg (zero_le_one.trans a1) (sub_nonneg.2 p1.le)])
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)
  convert key using 1
  ext x
  simp only [mem_image, mem_univ, true_and, mem_union, mem_singleton, Fin.exists_fin_succ, Fin.sum_univ_three, Fin.isValue,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Matrix.cons_val_one,
    Fin.reduceAdd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_add]
  have e1 : b • P 0 + v • P 2 = v • P 2 + b • P 0 := add_comm _ _
  rw [e1]
  tauto

theorem sixVerticesAndATipWithThreeLargeCoefficientsSatisfyFiveConditionsUnlessLocallyRupert :
  SixVerticesAndATipWithThreeLargeCoefficientsSatisfyFiveConditionsUnlessLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  refine ⟨?_, ?_, fun h => ?_, fun h1 h2 => ?_, ?_⟩
  · exact lt_of_not_ge fun h => hN (chain_three P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1
      (zero_lt_one.trans_le u1) b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)
  · exact le_of_not_gt fun k => hN (sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1
      v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h k)
  · have key : ¬ (p * (a - 1) * (v - 1) < u * b * (1 - q) →
        (b * (1 - c₂) * (1 - c₁ - c₃) - c₂ * (b * c₃ - (v - 1) * c₁)) * (u * b * (1 - q) - p * (a - 1) * (v - 1)) <
          c₂ * (p * (b + v - 1) * (u * b * (1 - c₂) + (a - 1) * (b * c₃ - (v - 1) * c₁)))) := fun k =>
      hN (sixVerticesAndATipWithThreeLargeSecondThreeRowPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1
        IYZ c10 c20 c30 csum h1 h2 k)
    rw [Classical.not_imp, not_lt] at key
    exact key
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithThreeLargeTwoRowPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0
      b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)

/-- The conclusion of the five conditions is satisfiable within the hypotheses on the numbers. -/
example :
    let a : ℝ := 11/10; let u : ℝ := 19/10; let b : ℝ := 1/2; let v : ℝ := 13/10; let p : ℝ := 9/10; let q : ℝ := 3/5
    let c₁ : ℝ := 1/10; let c₂ : ℝ := 1/5; let c₃ : ℝ := 1/10
    (1 ≤ a ∧ 1 ≤ u ∧ 1 ≤ v ∧ a * v * (1 - p) + u * q * (1 - b) < v * q ∧ c₁ + c₂ + c₃ < 1) ∧
    q * (b + v - u) < a * (1 - p) ∧
    c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃) ∧
    (c₁ * (a + u - q) < p * (1 - c₂ - c₃) ∧ 0 < (b * c₃ - (v - 1) * c₁) * a + (u - 1) * b * (1 - c₂) ∧
      p * (a - 1) * (v - 1) < u * b * (1 - q) ∧
      c₂ * (p * (b + v - 1) * (u * b * (1 - c₂) + (a - 1) * (b * c₃ - (v - 1) * c₁))) ≤
        (b * (1 - c₂) * (1 - c₁ - c₃) - c₂ * (b * c₃ - (v - 1) * c₁)) * (u * b * (1 - q) - p * (a - 1) * (v - 1))) ∧
    c₁ * (a + u - 1) * (b + v - 1) ≤ (b * (1 - c₂ - c₃) + (v - 1) * c₁) * (a * v + (1 - b) * (u - 1)) := by norm_num

end MinimalityExtra
