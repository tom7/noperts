module

public import MinimalityExtra.TwoRowFaces
public import MinimalityExtra.LargeChain

/-!
# Six vertices and a tip: two large coefficients in a chain

The notation is that of `MinimalityExtra/TwoRowFaces.lean`: `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`, `Y = b I + v K`,
`Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`. Here `a ≥ 1`, `v ≥
  1`,
`u, b, p, q < 1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`). If `q ≤ a (1 - p) + u q`, then
`SixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert` applies. The four pieces here are `chainRow_b`, `chainRow_a`, `chainRow_T` and
`chainRow_c`. The statements about the points are at the end of the file. The statement
`SixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyFiveConditionsUnlessLocallyRupert`, which collects them, is in
`MinimalityExtra.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowChain

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar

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

/-! ## A general test -/

/-- **Three rows.** Let `wᵢ` be views with the outlines `rᵢ`, or limits of such views, and let no turn of `rᵢ` at `αᵢ z` have the wrong sign,
where `αᵢ ≥ 0`, `z ≠ 0` and `α₁ w₁ + α₂ w₂ + α₃ w₃ = -z`. Then the solid is locally Rupert, and so is every linear image of it. -/
theorem locallyRupert_of_three_rows {n k₁ k₂ k₃ : ℕ} (x : Fin n → ℝ³) (r₁ : Fin (k₁ + 3) → Fin n) (r₂ : Fin (k₂ + 3) → Fin n)
    (r₃ : Fin (k₃ + 3) → Fin n) (w₁ w₂ w₃ z : ℝ³) (α₁ α₂ α₃ : ℝ) (hr₁ : Function.Injective r₁) (hr₂ : Function.Injective r₂)
    (hr₃ : Function.Injective r₃) (h0 : z ≠ 0) (sum : α₁ • w₁ + α₂ • w₂ + α₃ • w₃ = -z)
    (h1 : let b := fun i => det3 (x (r₁ (i + 1)) - x (r₁ i)) (x (r₁ (i + 2)) - x (r₁ (i + 1)))
      w₁ ∈ closure {v | HasOutline x v r₁ ∧ ∀ i, 0 ≤ b i v * b i (α₁ • z)})
    (h2 : let b := fun i => det3 (x (r₂ (i + 1)) - x (r₂ i)) (x (r₂ (i + 2)) - x (r₂ (i + 1)))
      w₂ ∈ closure {v | HasOutline x v r₂ ∧ ∀ i, 0 ≤ b i v * b i (α₂ • z)})
    (h3 : let b := fun i => det3 (x (r₃ (i + 1)) - x (r₃ i)) (x (r₃ (i + 2)) - x (r₃ (i + 1)))
      w₃ ∈ closure {v | HasOutline x v r₃ ∧ ∀ i, 0 ≤ b i v * b i (α₃ • z)})
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  dsimp only at h1 h2 h3
  by_contra hL
  have S : IsSumOfRows x z (-z) := by
    refine ⟨3, ![w₁, w₂, w₃], ![α₁ • z, α₂ • z, α₃ • z], fun j => ?_, fun s t => ?_⟩
    · fin_cases j
      · exact Or.inr ⟨k₁, r₁, hr₁, h1⟩
      · exact Or.inr ⟨k₂, r₂, hr₂, h2⟩
      · exact Or.inr ⟨k₃, r₃, hr₃, h3⟩
    · have e : ∀ i, α₁ * w₁ i + α₂ * w₂ i + α₃ * w₃ i = -z i := fun i => by
        simpa using congrArg (fun y : ℝ³ => y i) sum
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination -(z t) * e s - z s * e t
  have h := (sumsOfRowsAreNonnegative n x z (-z) A hL).1 S
  rw [map_neg, inner_neg_right, neg_nonneg, real_inner_self_nonpos] at h
  exact h0 (A.map_eq_zero_iff.1 h)

/-! ## The case -/

/-- Two large coefficients in a chain. The inequality `IYZ` is that of the face `I Y Z`. -/
structure Chain (N : Nums) : Prop extends Base N where
  a1 : 1 ≤ N.a
  v1 : 1 ≤ N.v
  u1 : N.u < 1
  b1 : N.b < 1
  p1 : N.p < 1
  q1 : N.q < 1
  IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q

/-- The base from the ranges: `p + q > 1`, `a + u > 1` and `b + v > 1` follow. Here `u` can be large. -/
theorem base_of {N : Nums} (a1 : 1 ≤ N.a) (v1 : 1 ≤ N.v) (u0 : 0 < N.u) (b0 : 0 < N.b) (b1 : N.b < 1) (p0 : 0 < N.p)
    (p1 : N.p < 1) (q0 : 0 < N.q) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (c10 : 0 < N.c₁) (c20 : 0 < N.c₂) (c30 : 0 < N.c₃) (sum : N.c₁ + N.c₂ + N.c₃ < 1) : Base N := by
  have pq : 1 < N.p + N.q := by
    have h1 : N.v * (1 - N.p) ≤ N.a * N.v * (1 - N.p) := by
      have := mul_nonneg (mul_nonneg (sub_nonneg.2 a1) (show 0 ≤ N.v by linarith)) (sub_pos.2 p1).le
      linarith
    have h2 := mul_pos (mul_pos u0 q0) (sub_pos.2 b1)
    have : N.v * (1 - N.p) < N.v * N.q := by linarith
    have := lt_of_mul_lt_mul_left this (show 0 ≤ N.v by linarith)
    linarith
  exact ⟨by linarith, u0, b0, by linarith, p0, q0, c10, c20, c30, sum, pq, by linarith, by linarith⟩

/-- The case from the ranges. -/
theorem Chain.of {N : Nums} (a1 : 1 ≤ N.a) (v1 : 1 ≤ N.v) (u0 : 0 < N.u) (u1 : N.u < 1) (b0 : 0 < N.b) (b1 : N.b < 1) (p0 : 0 < N.p)
    (p1 : N.p < 1) (q0 : 0 < N.q) (q1 : N.q < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (c10 : 0 < N.c₁) (c20 : 0 < N.c₂) (c30 : 0 < N.c₃) (sum : N.c₁ + N.c₂ + N.c₃ < 1) : Chain N :=
  ⟨base_of a1 v1 u0 b0 b1 p0 p1 q0 IYZ c10 c20 c30 sum, a1, v1, u1, b1, p1, q1, IYZ⟩

/-! ## The piece `b` -/

/-- **Piece `b`.** In the chain case, `a (1 - b) (1 - c₁ - c₃) < c₂ (v - u (1 - b))` gives a locally Rupert solid. The two views are `I`, with
the outline `I`, `J`, `X`, `Y`, and `(0, -1, k)`, with the outline `I`, `Z`, `X`, `K`. The bound `u < 1` is not needed. -/
theorem chainRow_b (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : 1 ≤ N.a) (v1 : 1 ≤ N.v) (b1 : N.b < 1) (p1 : N.p < 1)
    (q1 : N.q < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (h : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.c₂ * (N.v - N.u * (1 - N.b)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have q' := sub_pos.2 q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 v1
  have JX : 0 < N.v * (N.a - 1) + N.u := add_pos_of_nonneg_of_pos (mul_nonneg S.v.le a') S.u
  have side : ∀ i : Fin 4, Side N ![1, 0, 0] ![0, 1, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
    have s01 : Side N ![1, 0, 0] ![0, 1, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of one_pos
      · left_of S.u
      · left_of S.v
      · tilt_of pq
      · left_of S.c₃
    have s13 : Side N ![1, 0, 0] ![0, 1, -1] 1 3 := by
      have T : 0 < N.c₃ * (N.a - 1) + N.u * (1 - N.c₂) :=
        add_pos_of_nonneg_of_pos (mul_nonneg S.c₃.le a') (mul_pos S.u (by linarith [S.sum, S.c₁, S.c₃]))
      intro j j1 j2
      fin_cases j
      · left_of S.u
      · exact absurd rfl j1
      · left_of au
      · exact absurd rfl j2
      · left_of JX
      · left_of (mul_pos S.u q')
      · left_of T
    have s34 : Side N ![1, 0, 0] ![0, 1, -1] 3 4 := by
      have Z : 0 < N.v * (N.a - N.q) + N.q * N.u :=
        add_pos (mul_pos S.v (by linarith [a1, q1])) (mul_pos S.q S.u)
      have T : 0 < N.a * (N.v - N.c₃) - N.c₂ * (N.v - N.u) := by
        have h1 := mul_le_mul_of_nonneg_right a1 (show 0 ≤ N.v - N.c₃ by linarith [v1, S.sum, S.c₁, S.c₂])
        have h2 := mul_le_mul_of_nonneg_right v1 (show 0 ≤ 1 - N.c₂ - N.c₃ by linarith [S.sum, S.c₁])
        have := mul_pos S.c₂ S.u
        have := mul_nonneg S.c₃.le v'
        linarith [S.sum, S.c₁]
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.a S.v)
      · left_of JX
      · rcases v1.lt_or_eq with h1 | h1
        · left_of (mul_pos S.a (sub_pos.2 h1))
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have s40 : Side N ![1, 0, 0] ![0, 1, -1] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of S.v
      · tilt_of bv
      · left_of (mul_pos S.a S.v)
      · exact absurd rfl j1
      · left_of (mul_pos S.q S.v)
      · left_of (mul_pos S.c₂ S.v)
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![1, 0, 0] := by
    intro i
    fin_cases i
    · turn_of S.u.le
    · turn_of JX.le
    · turn_of (mul_pos S.a S.v).le
    · turn_of S.v.le
  have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2))) ![1, 0, 0] := by
    have T : 0 ≤ N.a - N.q + N.q * N.u := by linarith [a1, q1, mul_pos S.q S.u]
    intro i
    fin_cases i
    · turn_of (mul_pos S.q S.u).le
    · turn_of T
    · turn_of S.a.le
    · turn_of S.q.le
  exact second_IZXK hD S a1 b1 p1 IYZ h ![1, 0, 0] ![0, 1, -1] ⟨0, by simp⟩ side pos pos' A

/-! ## The piece `a` -/

/-- **Piece `a`.** In the chain case with `a (1 - p) + u q < q`, the inequality `(1 - c₂ - c₃) (1 - u) p < c₁ (a - q (1 - u))` gives a locally
Rupert solid. The two views are `K`, with the outline `I`, `Z`, `X`, `K`, and `(-i, 1, 0)`, with the outline `J`, `K`, `Y`, `Z`. -/
theorem chainRow_a (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (nU : N.a * (1 - N.p) + N.u * N.q < N.q)
    (h : (1 - N.c₂ - N.c₃) * ((1 - N.u) * N.p) < N.c₁ * (N.a - N.q * (1 - N.u)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have u' := sub_pos.2 S.u1
  have b' := sub_pos.2 S.b1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have c23 : 0 < 1 - N.c₂ - N.c₃ := by linarith [S.sum, S.c₁]
  have D0 : 0 < N.a - N.q * (1 - N.u) := by
    have := mul_pos S.q S.u
    linarith [S.a1, S.q1]
  have G : 0 < N.q - N.a * (1 - N.p) := by linarith [mul_pos S.u S.q]
  have H : 0 < N.a * N.p * (N.v - 1) + N.b * (N.a - N.q * (1 - N.u)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos S.a S.p).le v') (mul_pos S.b D0)
  obtain ⟨i, i1, i2, i3, i4⟩ : ∃ i, (1 - N.u) * N.p < i * (N.a - N.q * (1 - N.u)) ∧ i * (1 - N.c₂ - N.c₃) < N.c₁ ∧ i * (1 - N.q) < N.p ∧
      i * (N.a * N.v - N.q * (N.v - N.u)) < N.p * (N.v - N.u) + N.b * N.u := by
    obtain ⟨n, hn⟩ : ∃ n, n * (N.a - N.q * (1 - N.u)) = (1 - N.u) * N.p := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
    have Y1 : 0 < N.c₁ - n * (1 - N.c₂ - N.c₃) := by
      have : (n * (1 - N.c₂ - N.c₃)) * (N.a - N.q * (1 - N.u)) < N.c₁ * (N.a - N.q * (1 - N.u)) := by
        have e := congrArg (· * (1 - N.c₂ - N.c₃)) hn
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this D0.le)
    have Y2 : 0 < N.p - n * (1 - N.q) := by
      have : (n * (1 - N.q)) * (N.a - N.q * (1 - N.u)) < N.p * (N.a - N.q * (1 - N.u)) := by
        have e := congrArg (· * (1 - N.q)) hn
        have := mul_pos S.p (show 0 < N.a - (1 - N.u) by linarith [S.a1, S.u])
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this D0.le)
    have Y3 : 0 < N.p * (N.v - N.u) + N.b * N.u - n * (N.a * N.v - N.q * (N.v - N.u)) := by
      have : (n * (N.a * N.v - N.q * (N.v - N.u))) * (N.a - N.q * (1 - N.u)) <
          (N.p * (N.v - N.u) + N.b * N.u) * (N.a - N.q * (1 - N.u)) := by
        have e := congrArg (· * (N.a * N.v - N.q * (N.v - N.u))) hn
        have := mul_pos S.u H
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this D0.le)
    have T : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e1 := Lex.ev (m₁ := -(1 - N.c₂ - N.c₃)) (Or.inl Y1)
    have e2 := Lex.ev (m₁ := -(1 - N.q)) (Or.inl Y2)
    have e3 := Lex.ev (m₁ := -(N.a * N.v - N.q * (N.v - N.u))) (Or.inl Y3)
    obtain ⟨τ, τ0, e1, e2, e3⟩ := (T.and (e1.and (e2.and e3))).exists
    have := mul_pos τ0 D0
    exact ⟨n + τ, by linarith, by linarith, by linarith, by linarith⟩
  have i0 : 0 < i := pos_of_mul_pos_left ((mul_pos u' S.p).trans i1) D0.le
  have i1' : 0 < 1 - i := by
    have : i * (1 - N.c₂ - N.c₃) < 1 * (1 - N.c₂ - N.c₃) := by linarith [S.sum]
    exact sub_pos.2 (lt_of_mul_lt_mul_right this c23.le)
  have im : 1 - N.u < i * N.a := by
    have : (1 - N.u) * (N.a - N.q * (1 - N.u)) ≤ (1 - N.u) * (N.a * N.p) := mul_le_mul_of_nonneg_left (by linarith) u'.le
    have : (1 - N.u) * (N.a - N.q * (1 - N.u)) < (i * N.a) * (N.a - N.q * (1 - N.u)) := by
      have := mul_lt_mul_of_pos_left i1 S.a
      linarith
    exact lt_of_mul_lt_mul_right this D0.le
  have iq : 0 < i * N.q + N.p - 1 := by
    have h1 : (1 - N.p) * (N.a - N.q * (1 - N.u)) < (1 - N.u) * N.p * N.q := by linarith
    have : (1 - N.p) * (N.a - N.q * (1 - N.u)) < (i * N.q) * (N.a - N.q * (1 - N.u)) := by
      have := mul_lt_mul_of_pos_left i1 S.q
      linarith
    have := lt_of_mul_lt_mul_right this D0.le
    linarith
  have ip : 0 < N.p - i * (1 - N.q) := sub_pos.2 i3
  have side : ∀ j : Fin 4, Side N ![0, 0, 1] ![N.p, -1, 0] (![0, 5, 3, 2] j) (![0, 5, 3, 2] (j + 1)) := by
    have ZX : 0 < N.a * N.p - N.b * (N.a - N.q) := by
      have h1 := mul_le_mul_of_nonneg_right S.b1.le (show 0 ≤ N.a - N.q by linarith [S.a1, S.q1])
      linarith
    have s05 : Side N ![0, 0, 1] ![N.p, -1, 0] 0 5 := by
      have T : 0 < N.q * (1 - N.c₁) - N.c₂ * (1 - N.p) := by
        have h1 := mul_lt_mul_of_pos_left (show N.c₂ < 1 - N.c₁ by linarith [S.sum, S.c₃]) S.q
        have h2 := mul_pos S.c₂ pq
        linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of pq
      · left_of S.q
      · left_of G
      · left_of (mul_pos S.q b')
      · exact absurd rfl j2
      · left_of T
    have s53 : Side N ![0, 0, 1] ![N.p, -1, 0] 5 3 := by
      have T : 0 < N.p * (N.a - N.c₂) - N.c₁ * (N.a - N.q) := by
        have h1 := mul_le_mul_of_nonneg_left (show N.a - N.q ≤ N.a * N.p by linarith) S.c₁.le
        have h2 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) (mul_pos S.a S.p)
        have h3 := mul_nonneg (mul_nonneg S.c₂.le S.p.le) a'
        linarith
      intro j j1 j2
      fin_cases j
      · left_of G
      · rcases S.a1.lt_or_eq with h1 | h1
        · left_of (mul_pos S.p (sub_pos.2 h1))
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq (mul_pos (mul_pos S.p S.q) S.u) ?_; sidecalc
      · left_of (mul_pos S.a S.p)
      · exact absurd rfl j2
      · left_of ZX
      · exact absurd rfl j1
      · left_of T
    have s32 : Side N ![0, 0, 1] ![N.p, -1, 0] 3 2 := by
      intro j j1 j2
      fin_cases j
      · left_of S.a
      · tilt_of (mul_pos S.p au)
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of (mul_pos S.a S.b)
      · left_of (mul_pos S.a S.p)
      · left_of (mul_pos S.a S.c₁)
    have s20 : Side N ![0, 0, 1] ![N.p, -1, 0] 2 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of one_pos
      · exact absurd rfl j1
      · left_of S.a
      · tilt_of bv
      · left_of S.q
      · left_of S.c₂
    intro j
    fin_cases j
    exacts [s05, s53, s32, s20]
  have side' : ∀ j : Fin 4, Side N ![-i, 1, 0] ![0, 0, 1] (![1, 2, 4, 5] j) (![1, 2, 4, 5] (j + 1)) := by
    have Z : 0 < N.b + (N.v - 1) * (N.p + i * N.q) :=
      add_pos_of_pos_of_nonneg S.b (mul_nonneg v' (add_pos S.p (mul_pos i0 S.q)).le)
    have Yj : 0 < N.b + i * (N.v - 1) := add_pos_of_pos_of_nonneg S.b (mul_nonneg i0.le v')
    have s12 : Side N ![-i, 1, 0] ![0, 0, 1] 1 2 := by
      have T : 0 < N.c₁ - i * (1 - N.c₂ - N.c₃) := sub_pos.2 i2
      intro j j1 j2
      fin_cases j
      · left_of i1'
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of (mul_pos i0 au)
      · left_of Yj
      · left_of ip
      · left_of T
    have s24 : Side N ![-i, 1, 0] ![0, 0, 1] 2 4 := by
      have X : 0 < N.a * i * (N.v - 1) + N.b * (1 - N.u) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos S.a i0).le v') (mul_pos S.b u')
      have T : 0 < N.b * (1 - N.c₃) + (N.v - 1) * (N.c₁ + N.c₂ * i) :=
        add_pos_of_pos_of_nonneg (mul_pos S.b (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg v' (add_pos S.c₁ (mul_pos S.c₂ i0)).le)
      intro j j1 j2
      fin_cases j
      · left_of bv
      · left_of Yj
      · exact absurd rfl j1
      · left_of X
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have piq : 0 < N.p + i * N.q - 1 := by linarith
    have s45 : Side N ![-i, 1, 0] ![0, 0, 1] 4 5 := by
      have X : 0 < N.p * (N.v - N.u) + N.b * N.u - i * (N.a * N.v - N.q * (N.v - N.u)) := sub_pos.2 i4
      have T : 0 < (N.p + i * N.q) * (N.v - N.c₃) - N.v * (N.c₁ + N.c₂ * i) + N.b * N.c₃ := by
        have h0 : 0 ≤ N.v - N.c₃ := by linarith [S.v1, S.sum, S.c₁, S.c₂]
        have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ N.p + i * N.q by linarith) h0
        have h2 := mul_le_mul_of_nonneg_left (show N.c₁ + N.c₂ * i ≤ N.c₁ + N.c₂ by
          have := mul_pos S.c₂ i1'
          linarith) S.v.le
        have h3 := mul_le_mul_of_nonneg_right S.v1 (show 0 ≤ 1 - N.c₁ - N.c₂ by linarith [S.sum, S.c₃])
        have := mul_pos S.b S.c₃
        linarith [S.sum]
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.v piq)
      · left_of (mul_pos S.v ip)
      · left_of Z
      · left_of X
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of T
    have s51 : Side N ![-i, 1, 0] ![0, 0, 1] 5 1 := by
      intro j j1 j2
      fin_cases j
      · tilt_of pq
      · exact absurd rfl j2
      · left_of ip
      · left_of (mul_pos S.u ip)
      · left_of (mul_pos S.v ip)
      · exact absurd rfl j1
      · left_of (mul_pos S.c₃ ip)
    intro j
    fin_cases j
    exacts [s12, s24, s45, s51]
  have pos : ∀ j : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] j)) (N.e (![0, 5, 3, 2] (j + 1))) (N.e (![0, 5, 3, 2] (j + 2))) ![0, 0, 1] := by
    intro j
    fin_cases j
    · turn_of G.le
    · turn_of (mul_pos S.a S.p).le
    · turn_of S.a.le
    · turn_of S.q.le
  have neg : ∀ j : Fin 4, cdet (N.e (![0, 5, 3, 2] j)) (N.e (![0, 5, 3, 2] (j + 1))) (N.e (![0, 5, 3, 2] (j + 2))) ![-i, 1, 0] < 0 := by
    intro j
    fin_cases j
    · neg_of (mul_pos S.u (show 0 < i * N.q + N.p - 1 from iq))
    · neg_of (show 0 < i * (N.a - N.q * (1 - N.u)) - (1 - N.u) * N.p by linarith)
    · neg_of (show 0 < i * N.a - (1 - N.u) by linarith)
    · neg_of iq
  have pos' : ∀ j : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 5] j)) (N.e (![1, 2, 4, 5] (j + 1))) (N.e (![1, 2, 4, 5] (j + 2))) ![0, 0, 1] := by
    have t : 0 ≤ N.p - N.b * (1 - N.q) := by
      have := mul_le_mul_of_nonneg_right S.b1.le q'.le
      linarith
    intro j
    fin_cases j
    · turn_of S.b.le
    · turn_of (mul_pos S.b S.q).le
    · turn_of t
    · turn_of S.p.le
  exact two_views_tilt hD ![0, 0, 1] ![-i, 1, 0] ![N.p, -1, 0] ![0, 0, 1] ⟨2, by simp⟩ ⟨1, by simp⟩ ![0, 5, 3, 2] ![1, 2, 4, 5]
    (by decide) (by decide) (by decide) (by decide) side side' pos neg pos' A

/-! ## The piece `T`: three rows -/

private theorem cdet_mul (A B C s : Fin 3 → ℝ) (t : ℝ) : cdet A B C (fun i => t * s i) = t * cdet A B C s := by
  simp only [cdet]; ring

/-- **Piece `T`.** With `l = p (a - 1) (v - 1)` and `r = u b (1 - q)`, the inequalities `r < l`, `r (1 - u) q (1 - b) < l a v (1 - p)` and
`r (1 - u) (1 - c₁ - c₂) < l a c₃` give a locally Rupert solid. The three views are `(b (1 - u), a (v - 1), 0)` with the outline `I`, `J`,
`X`, `Y`, `-(p (a - 1), 0, u (1 - q))` with the outline `I`, `Y`, `X`, `Z`, and `(0, -1, z)` with the outline `I`, `Y`, `K`, `J`. A positive
combination of the three views is `Y - I`. -/
theorem chainRow_T (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N)
    (h1 : N.u * N.b * (1 - N.q) < N.p * (N.a - 1) * (N.v - 1))
    (h2 : N.u * N.b * (1 - N.q) * ((1 - N.u) * N.q * (1 - N.b)) < N.p * (N.a - 1) * (N.v - 1) * N.a * N.v * (1 - N.p))
    (h3 : N.u * N.b * (1 - N.q) * ((1 - N.u) * (1 - N.c₁ - N.c₂)) < N.p * (N.a - 1) * (N.v - 1) * N.a * N.c₃)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have u' := sub_pos.2 S.u1
  have b' := sub_pos.2 S.b1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have r0 : 0 < N.u * N.b * (1 - N.q) := mul_pos (mul_pos S.u S.b) q'
  have a' : 0 < N.a - 1 := by
    refine (sub_nonneg.2 S.a1).lt_of_ne fun e => ?_
    rw [← e] at h1
    linarith
  have v' : 0 < N.v - 1 := by
    refine (sub_nonneg.2 S.v1).lt_of_ne fun e => ?_
    rw [← e] at h1
    linarith
  have l0 : 0 < N.p * (N.a - 1) * (N.v - 1) := mul_pos (mul_pos S.p a') v'
  have lr : 0 < N.p * (N.a - 1) * (N.v - 1) - N.u * N.b * (1 - N.q) := sub_pos.2 h1
  -- the number `z`
  obtain ⟨z, z1, z2, z3, z4⟩ : ∃ z, (1 - N.u) * (N.u * N.b * (1 - N.q)) < z * (N.a * (N.p * (N.a - 1) * (N.v - 1))) ∧
      z * N.a < 1 - N.u ∧ z * (N.q * (1 - N.b)) < N.v * (1 - N.p) ∧ z * (1 - N.c₁ - N.c₂) < N.c₃ := by
    have al : 0 < N.a * (N.p * (N.a - 1) * (N.v - 1)) := mul_pos S.a l0
    obtain ⟨n, hn⟩ : ∃ n, n * (N.a * (N.p * (N.a - 1) * (N.v - 1))) = (1 - N.u) * (N.u * N.b * (1 - N.q)) :=
      ⟨_, div_mul_cancel₀ _ al.ne'⟩
    have Y1 : 0 < 1 - N.u - n * N.a := by
      have : (n * N.a) * (N.a * (N.p * (N.a - 1) * (N.v - 1))) < (1 - N.u) * (N.a * (N.p * (N.a - 1) * (N.v - 1))) := by
        have e := congrArg (· * N.a) hn
        have := mul_lt_mul_of_pos_left h1 (mul_pos u' S.a)
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this al.le)
    have Y2 : 0 < N.v * (1 - N.p) - n * (N.q * (1 - N.b)) := by
      have : (n * (N.q * (1 - N.b))) * (N.a * (N.p * (N.a - 1) * (N.v - 1))) <
          (N.v * (1 - N.p)) * (N.a * (N.p * (N.a - 1) * (N.v - 1))) := by
        have e := congrArg (· * (N.q * (1 - N.b))) hn
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this al.le)
    have Y3 : 0 < N.c₃ - n * (1 - N.c₁ - N.c₂) := by
      have : (n * (1 - N.c₁ - N.c₂)) * (N.a * (N.p * (N.a - 1) * (N.v - 1))) < N.c₃ * (N.a * (N.p * (N.a - 1) * (N.v - 1))) := by
        have e := congrArg (· * (1 - N.c₁ - N.c₂)) hn
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this al.le)
    have T : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e1 := Lex.ev (m₁ := -N.a) (Or.inl Y1)
    have e2 := Lex.ev (m₁ := -(N.q * (1 - N.b))) (Or.inl Y2)
    have e3 := Lex.ev (m₁ := -(1 - N.c₁ - N.c₂)) (Or.inl Y3)
    obtain ⟨τ, τ0, e1, e2, e3⟩ := (T.and (e1.and (e2.and e3))).exists
    have := mul_pos τ0 al
    exact ⟨n + τ, by linarith, by linarith, by linarith, by linarith⟩
  have z0 : 0 < z := pos_of_mul_pos_left ((mul_pos u' r0).trans z1) (mul_pos S.a l0).le
  have z5 : 0 < 1 - z := by
    have : z * 1 ≤ z * N.a := mul_le_mul_of_nonneg_left S.a1 z0.le
    linarith [S.u]
  -- the first view
  have M : 0 < N.a * (N.v - 1) + N.b * (1 - N.u) := add_pos (mul_pos S.a v') (mul_pos S.b u')
  have side1 : ∀ i : Fin 4, Side N ![N.b * (1 - N.u), N.a * (N.v - 1), 0] ![0, 0, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
    have vu : 0 < N.v - N.u := by linarith [S.v1, S.u1]
    have s01 : Side N ![N.b * (1 - N.u), N.a * (N.v - 1), 0] ![0, 0, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of M
      · left_of (mul_pos S.u M)
      · left_of (mul_pos S.v M)
      · tilt_of pq
      · left_of (mul_pos S.c₃ M)
    have s13 : Side N ![N.b * (1 - N.u), N.a * (N.v - 1), 0] ![0, 0, -1] 1 3 := by
      have Z : 0 < N.u * (N.a * N.p * (N.v - 1) + N.b * (1 - N.q) * (1 - N.u)) :=
        mul_pos S.u (add_pos (mul_pos (mul_pos S.a S.p) v') (mul_pos (mul_pos S.b q') u'))
      have T : 0 < N.a * N.c₁ * N.u * (N.v - 1) + N.b * (1 - N.u) * (N.c₃ * (N.a - 1) + N.u * (1 - N.c₂)) :=
        add_pos (mul_pos (mul_pos (mul_pos S.a S.c₁) S.u) v') (mul_pos (mul_pos S.b u')
          (add_pos (mul_pos S.c₃ a') (mul_pos S.u (by linarith [S.sum, S.c₁, S.c₃]))))
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.u M)
      · exact absurd rfl j1
      · left_of (mul_pos (mul_pos S.b u') au)
      · exact absurd rfl j2
      · left_of (mul_pos (mul_pos S.b vu) au)
      · left_of Z
      · left_of T
    have s34 : Side N ![N.b * (1 - N.u), N.a * (N.v - 1), 0] ![0, 0, -1] 3 4 := by
      have Q : 0 < N.a - N.q * (1 - N.u) := by
        have := mul_pos S.q S.u
        linarith [S.a1, S.q1]
      have Z : 0 < (N.v - N.u) * (N.a * N.p * (N.v - 1) + N.b * (N.a - N.q * (1 - N.u))) :=
        mul_pos vu (add_pos (mul_pos (mul_pos S.a S.p) v') (mul_pos S.b Q))
      have T : 0 < (N.v - N.u) * (N.b * (N.a * (1 - N.c₃) - N.c₂ * (1 - N.u)) + N.a * N.c₁ * (N.v - 1)) := by
        have : 0 < N.a * (1 - N.c₃) - N.c₂ * (1 - N.u) := by
          have := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
          have := mul_pos S.c₂ S.u
          linarith [S.sum, S.c₁]
        exact mul_pos vu (add_pos (mul_pos S.b this) (mul_pos (mul_pos S.a S.c₁) v'))
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos (mul_pos S.a vu) bv)
      · left_of (mul_pos (mul_pos S.b vu) au)
      · tilt_of (mul_pos S.a S.b)
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have s40 : Side N ![N.b * (1 - N.u), N.a * (N.v - 1), 0] ![0, 0, -1] 4 0 := by
      have Z : 0 < N.v * (N.a * (1 - N.p) * (N.v - 1) + N.b * N.q * (1 - N.u)) :=
        mul_pos S.v (add_pos (mul_pos (mul_pos S.a p') v') (mul_pos (mul_pos S.b S.q) u'))
      have T : 0 < N.a * (N.v - 1) * (N.v * (1 - N.c₁) - N.c₃ * (1 - N.b)) + N.b * N.c₂ * N.v * (1 - N.u) := by
        have : 0 < N.v * (1 - N.c₁) - N.c₃ * (1 - N.b) := by
          have h4 := mul_le_mul_of_nonneg_right S.v1 (show 0 ≤ 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
          have := mul_pos S.c₃ S.b
          linarith [S.sum, S.c₂]
        exact add_pos (mul_pos (mul_pos S.a v') this) (mul_pos (mul_pos (mul_pos S.b S.c₂) S.v) u')
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of (mul_pos S.v M)
      · left_of (mul_pos (mul_pos S.a v') bv)
      · left_of (mul_pos (mul_pos S.a vu) bv)
      · exact absurd rfl j1
      · left_of Z
      · left_of T
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
  -- the second view
  have W : 0 < N.p * N.v * (N.a - 1) + N.u * (1 - N.b) * (1 - N.q) :=
    add_pos (mul_pos (mul_pos S.p S.v) a') (mul_pos (mul_pos S.u b') q')
  have side2 : ∀ i : Fin 4, Side N ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] ![1, -(1 - N.q), 0] (![0, 4, 3, 5] i)
      (![0, 4, 3, 5] (i + 1)) := by
    have aq : 0 < N.a - N.q := by linarith [S.a1, S.q1]
    have Q : 0 < N.p - N.b * (1 - N.q) := by
      have := mul_le_mul_of_nonneg_right S.b1.le q'.le
      linarith
    have Y : 0 < N.p * N.v * (N.a - 1) + N.u * (N.p - N.b * (1 - N.q)) :=
      add_pos (mul_pos (mul_pos S.p S.v) a') (mul_pos S.u Q)
    have s04 : Side N ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] ![1, -(1 - N.q), 0] 0 4 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of W
      · tilt_of (mul_pos bv q')
      · left_of (mul_pos S.a W)
      · exact absurd rfl j2
      · left_of (mul_pos S.q W)
      · left_of (mul_pos S.c₂ W)
    have s43 : Side N ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] ![1, -(1 - N.q), 0] 4 3 := by
      have T : 0 < (N.p * (N.a - 1) * (N.v - 1) - N.u * N.b * (1 - N.q)) * (N.a - N.c₂) +
          N.p * (N.a - 1) * (N.a * (1 - N.c₃) - N.c₂ * (1 - N.u)) + N.u * (1 - N.q) * N.a * N.c₁ := by
        have h4 : 0 < N.a * (1 - N.c₃) - N.c₂ * (1 - N.u) := by
          have := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
          have := mul_pos S.c₂ S.u
          linarith [S.sum, S.c₁]
        exact add_pos (add_pos (mul_pos lr (by linarith [S.a1, S.sum, S.c₁, S.c₃])) (mul_pos (mul_pos S.p a') h4))
          (mul_pos (mul_pos (mul_pos S.u q') S.a) S.c₁)
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.a W)
      · left_of (mul_pos a' Y)
      · left_of (mul_pos S.a lr)
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of (mul_pos aq Y)
      · left_of T
    have s35 : Side N ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] ![1, -(1 - N.q), 0] 3 5 := by
      have T : 0 < (N.a - N.q) * (N.c₃ * N.p * (N.a - 1) + N.u * (N.p * (1 - N.c₂) - N.c₁ * (1 - N.q))) := by
        have h4 : 0 < N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) := by
          have h5 := mul_le_mul_of_nonneg_left (show 1 - N.q ≤ N.p by linarith) S.c₁.le
          have h6 := mul_pos S.p (show 0 < 1 - N.c₁ - N.c₂ by linarith [S.sum, S.c₃])
          linarith
        exact mul_pos aq (add_pos (mul_pos (mul_pos S.c₃ S.p) a') (mul_pos S.u h4))
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos (mul_pos S.u aq) pq)
      · tilt_of (mul_pos (mul_pos S.u q') p')
      · left_of (mul_pos (mul_pos S.p aq) au)
      · exact absurd rfl j1
      · left_of (mul_pos aq Y)
      · exact absurd rfl j2
      · left_of T
    have s50 : Side N ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] ![1, -(1 - N.q), 0] 5 0 := by
      have T : 0 < N.c₃ * N.p * N.q * (N.a - 1) + N.u * (1 - N.q) * (N.q * (1 - N.c₁) - N.c₂ * (1 - N.p)) := by
        have h4 : 0 < N.q * (1 - N.c₁) - N.c₂ * (1 - N.p) := by
          have h5 := mul_le_mul_of_nonneg_left (show 1 - N.p ≤ N.q by linarith) S.c₂.le
          have h6 := mul_pos S.q (show 0 < 1 - N.c₁ - N.c₂ by linarith [S.sum, S.c₃])
          linarith
        exact add_pos (mul_pos (mul_pos (mul_pos S.c₃ S.p) S.q) a') (mul_pos (mul_pos S.u q') h4)
      have K : 0 < N.p * N.q * (N.a - 1) + N.q * N.u * (1 - N.q) :=
        add_pos (mul_pos (mul_pos S.p S.q) a') (mul_pos (mul_pos S.q S.u) q')
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of (mul_pos (mul_pos S.u q') pq)
      · left_of K
      · left_of (mul_pos (mul_pos S.u aq) pq)
      · left_of (mul_pos S.q W)
      · exact absurd rfl j1
      · left_of T
    intro i
    fin_cases i
    exacts [s04, s43, s35, s50]
  -- the third view
  have zb : z * (1 - N.b) ≤ 1 - N.b := by
    have := mul_nonneg z5.le b'.le
    linarith
  have Jz : 0 < N.v - z * (1 - N.b) := by linarith [S.v1, S.b]
  have side3 : ∀ i : Fin 4, Side N ![0, -1, z] ![1, 0, 0] (![0, 4, 2, 1] i) (![0, 4, 2, 1] (i + 1)) := by
    have bz : 0 < N.b * (1 - z) := mul_pos S.b z5
    have s04 : Side N ![0, -1, z] ![1, 0, 0] 0 4 := by
      have X : 0 < N.v - N.u * (1 - N.b) - N.a * z * (1 - N.b) := by
        have := mul_lt_mul_of_pos_right (show N.u + N.a * z < 1 by linarith) b'
        linarith [S.v1, S.b]
      have Z : 0 < N.v * (1 - N.p) - N.q * z * (1 - N.b) := by linarith
      have T : 0 < N.v * (1 - N.c₁) - N.c₃ * (1 - N.b) - N.c₂ * z * (1 - N.b) := by
        have h4 := mul_le_mul_of_nonneg_left zb S.c₂.le
        have h5 := mul_le_mul_of_nonneg_right (show 1 - N.b ≤ N.v by linarith [S.v1, S.b])
          (show 0 ≤ 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
        have h6 := mul_pos b' (show 0 < 1 - N.c₁ - N.c₂ - N.c₃ by linarith [S.sum])
        linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of Jz
      · left_of bv
      · left_of X
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have s42 : Side N ![0, -1, z] ![1, 0, 0] 4 2 := by
      have X : 0 < N.b * (1 - N.u - N.a * z) := mul_pos S.b (by linarith)
      have Z : 0 < N.b * (1 - N.q * z) + N.p * (N.v - 1) := by
        have : N.q * z ≤ 1 * z := mul_le_mul_of_nonneg_right S.q1.le z0.le
        exact add_pos (mul_pos S.b (by linarith)) (mul_pos S.p v')
      have T : 0 < N.b * (1 - N.c₃ - N.c₂ * z) + N.c₁ * (N.v - 1) := by
        have : N.c₂ * z ≤ N.c₂ * 1 := mul_le_mul_of_nonneg_left (by linarith) S.c₂.le
        exact add_pos (mul_pos S.b (by linarith [S.sum, S.c₁])) (mul_pos S.c₁ v')
      intro j j1 j2
      fin_cases j
      · left_of bv
      · left_of bz
      · exact absurd rfl j2
      · left_of X
      · exact absurd rfl j1
      · left_of Z
      · left_of T
    have s21 : Side N ![0, -1, z] ![1, 0, 0] 2 1 := by
      intro j j1 j2
      fin_cases j
      · left_of z5
      · exact absurd rfl j2
      · exact absurd rfl j1
      · tilt_of au
      · left_of bz
      · left_of (mul_pos S.p z5)
      · left_of (mul_pos S.c₁ z5)
    have s10 : Side N ![0, -1, z] ![1, 0, 0] 1 0 := by
      have X : 0 < z * (N.a - 1) + N.u := add_pos (mul_pos z0 a') S.u
      have T : 0 < N.c₃ - z * (1 - N.c₁ - N.c₂) := sub_pos.2 z4
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of z5
      · left_of X
      · left_of Jz
      · left_of (mul_pos z0 pq)
      · left_of T
    intro i
    fin_cases i
    exacts [s04, s42, s21, s10]
  -- the combination
  have den : 0 < z * (N.a * (N.p * (N.a - 1) * (N.v - 1))) - (1 - N.u) * (N.u * N.b * (1 - N.q)) := sub_pos.2 z1
  have num : 0 < N.u * (1 - N.q) * (1 - N.b) + N.p * (N.a - 1) * N.v :=
    add_pos (mul_pos (mul_pos S.u q') b') (mul_pos (mul_pos S.p a') S.v)
  obtain ⟨α, α0, hα⟩ : ∃ α, 0 < α ∧ α * (z * (N.a * (N.p * (N.a - 1) * (N.v - 1))) - (1 - N.u) * (N.u * N.b * (1 - N.q))) =
      N.u * (1 - N.q) * (1 - N.b) + N.p * (N.a - 1) * N.v :=
    ⟨_, div_pos num den, div_mul_cancel₀ _ den.ne'⟩
  obtain ⟨β, hβ⟩ : ∃ β, β * (N.u * (1 - N.q)) = α * N.a * (N.v - 1) * z - N.v :=
    ⟨_, div_mul_cancel₀ _ (mul_pos S.u q').ne'⟩
  have β0 : 0 ≤ β := by
    have e : (β * (N.u * (1 - N.q))) * (z * (N.a * (N.p * (N.a - 1) * (N.v - 1))) - (1 - N.u) * (N.u * N.b * (1 - N.q))) =
        (N.a * z * (N.v - 1) * (N.u * (1 - N.q) * (1 - N.b)) + N.v * (1 - N.u) * (N.u * N.b * (1 - N.q))) := by
      rw [hβ]
      linear_combination (N.a * (N.v - 1) * z) * hα
    have : 0 < N.a * z * (N.v - 1) * (N.u * (1 - N.q) * (1 - N.b)) + N.v * (1 - N.u) * (N.u * N.b * (1 - N.q)) :=
      add_pos (mul_pos (mul_pos (mul_pos S.a z0) v') (mul_pos (mul_pos S.u q') b')) (mul_pos (mul_pos S.v u') r0)
    rw [← e] at this
    exact (pos_of_mul_pos_left (pos_of_mul_pos_left this den.le) (mul_pos S.u q').le).le
  have γ0 : 0 ≤ α * N.a * (N.v - 1) := (mul_pos (mul_pos α0 S.a) v').le
  have m0 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2)))
      ![1 - N.b, 0, -N.v] := by
    have t : 0 ≤ N.v * (N.a - 1) + N.u * (1 - N.b) := (add_pos (mul_pos S.v a') (mul_pos S.u b')).le
    intro i
    fin_cases i
    · turn_of t
    · turn_of t
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  have m1 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 3, 5] i)) (N.e (![0, 4, 3, 5] (i + 1))) (N.e (![0, 4, 3, 5] (i + 2)))
      ![1 - N.b, 0, -N.v] := by
    have t : 0 ≤ N.q * (N.v - N.u * (1 - N.b)) - N.a * N.v * (1 - N.p) := by linarith [S.IYZ]
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · turn_of t
    · turn_of t
    · refine le_of_eq ?_; sidecalc
  have m2 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 2, 1] i)) (N.e (![0, 4, 2, 1] (i + 1))) (N.e (![0, 4, 2, 1] (i + 2)))
      ![1 - N.b, 0, -N.v] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · turn_of bv.le
    · turn_of bv.le
    · refine le_of_eq ?_; sidecalc
  have scaled : ∀ (t : ℝ), 0 ≤ t → ∀ c : Fin 4 → Fin 7,
      (∀ i : Fin 4, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) ![1 - N.b, 0, -N.v]) →
      ∀ i : Fin 4, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) (fun j => t * ![1 - N.b, 0, -N.v] j) := by
    intro t t0 c h i
    rw [cdet_mul]
    exact mul_nonneg t0 (h i)
  have e : ∀ t : ℝ, vec P (fun j => t * ![1 - N.b, 0, -N.v] j) = t • vec P ![1 - N.b, 0, -N.v] := fun t => by
    simp only [vec]; module
  have n1 : ∃ i, (![N.b * (1 - N.u), N.a * (N.v - 1), 0] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using (mul_pos S.b u').ne'⟩
  have n2 : ∃ i, (![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] : Fin 3 → ℝ) i ≠ 0 :=
    ⟨0, by simpa using And.intro S.p.ne' a'.ne'⟩
  have n3 : ∃ i, (![0, -1, z] : Fin 3 → ℝ) i ≠ 0 := ⟨1, by simp⟩
  have nz : ∃ i, (![1 - N.b, 0, -N.v] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using b'.ne'⟩
  refine locallyRupert_of_three_rows (pt N P) ![0, 1, 3, 4] ![0, 4, 3, 5] ![0, 4, 2, 1]
    (vec P ![N.b * (1 - N.u), N.a * (N.v - 1), 0]) (vec P ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))]) (vec P ![0, -1, z])
    (vec P ![1 - N.b, 0, -N.v]) α β (α * N.a * (N.v - 1)) (by decide) (by decide) (by decide) (vec_ne hD nz) ?_
    (e α ▸ tilt_mem hD n1 ![0, 1, 3, 4] (by decide) side1 _ (scaled α α0.le _ m0))
    (e β ▸ tilt_mem hD n2 ![0, 4, 3, 5] (by decide) side2 _ (scaled β β0 _ m1))
    (e _ ▸ tilt_mem hD n3 ![0, 4, 2, 1] (by decide) side3 _ (scaled _ γ0 _ m2)) A
  have c1 : α * (N.b * (1 - N.u)) - β * (N.p * (N.a - 1)) = N.b - 1 := by
    have : (α * (N.b * (1 - N.u)) - β * (N.p * (N.a - 1)) - (N.b - 1)) * (N.u * (1 - N.q)) = 0 := by
      linear_combination (-(N.p * (N.a - 1))) * hβ - hα
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (mul_pos S.u q').ne')
  have c2 : -(β * (N.u * (1 - N.q))) + α * N.a * (N.v - 1) * z = N.v := by linear_combination -hβ
  have key : α • vec P ![N.b * (1 - N.u), N.a * (N.v - 1), 0] + β • vec P ![-(N.p * (N.a - 1)), 0, -(N.u * (1 - N.q))] +
      (α * N.a * (N.v - 1)) • vec P ![0, -1, z] =
      (α * (N.b * (1 - N.u)) - β * (N.p * (N.a - 1))) • P 0 + (-(β * (N.u * (1 - N.q))) + α * N.a * (N.v - 1) * z) • P 2 := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  rw [key, c1, c2]
  simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  module

/-! ## The piece `c` -/

private theorem right_one {f : ℝ → ℝ} (c : Continuous f) (h : 0 < f 1) : ∀ᶠ k in 𝓝[>] (1 : ℝ), 0 < f k :=
  nhdsWithin_le_nhds (c.continuousAt.eventually_const_lt h)

/-- The second half of piece `c`, at the number `E = max (u b (1 - q) - p (a - 1) (v - 1)) 0`. -/
private theorem chain_c_at (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (nU : N.a * (1 - N.p) + N.u * N.q < N.q)
    (DA : N.q * (N.b + N.v - N.u) < N.a * (N.b + N.v - N.p))
    (J : N.u * N.b * (1 - N.q) ≤ N.p * (N.a - 1) * (N.v - 1) →
      N.c₁ * ((N.a - 1) * (N.v - 1)) ≤ N.b * (N.u * (1 - N.c₂) + (N.a - 1) * N.c₃))
    (t2 : ((1 - N.c₁ - N.c₃) * N.a - (1 - N.u) * N.c₂) * (N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1)) <
      N.c₂ * (N.p * (N.a + N.u - 1) * (N.b + N.v - 1)))
    (E : ℝ) (E0 : 0 ≤ E) (ED : N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1) ≤ E) (Eub : E ≤ N.u * N.b * (1 - N.q))
    (Ec : E = 0 ∨ E = N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have u' := sub_pos.2 S.u1
  have b' := sub_pos.2 S.b1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have c23 : 0 < 1 - N.c₂ - N.c₃ := by linarith [S.sum, S.c₁]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.sum, S.c₂]
  have c12 : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.sum, S.c₃]
  have D0 : 0 < N.a - N.q * (1 - N.u) := by
    have := mul_pos S.q S.u
    linarith [S.a1, S.q1]
  have G : 0 < N.q * (1 - N.u) - N.a * (1 - N.p) := by linarith
  have G' : 0 < N.q - N.a * (1 - N.p) := by linarith [mul_pos S.u S.q]
  have H : 0 < N.a * N.p * (N.v - 1) + N.b * (N.a - N.q * (1 - N.u)) :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos S.a S.p).le v') (mul_pos S.b D0)
  have Epu : E < N.p * (N.a + N.u - 1) := by
    have h1 : N.u * N.b * (1 - N.q) < N.u * N.b * N.p := mul_lt_mul_of_pos_left (by linarith) (mul_pos S.u S.b)
    have h2 : N.u * N.b * N.p ≤ N.u * 1 * N.p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left S.b1.le S.u.le) S.p.le
    have h3 := mul_le_mul_of_nonneg_left (show N.u ≤ N.a + N.u - 1 by linarith [S.a1]) S.p.le
    linarith
  have Eq : E < N.u * N.b * N.p :=
    Eub.trans_lt (mul_lt_mul_of_pos_left (by linarith) (mul_pos S.u S.b))
  have gap : 0 < N.p * (N.a + N.u - 1) - E := sub_pos.2 Epu
  have EP : 0 < (N.a + N.u - 1) * N.p * (N.b + N.v - 1) := mul_pos (mul_pos au S.p) bv
  -- if `v = 1`, then `E > 0`
  have vE : 0 < (N.a + N.u - 1) * N.p * (N.v - 1) + E * (1 - N.u) := by
    rcases S.v1.lt_or_eq with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos au S.p) (sub_pos.2 h1)) (mul_nonneg E0 u'.le)
    · refine add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos au S.p).le v') (mul_pos ?_ u')
      rw [← h1, sub_self, mul_zero, sub_zero] at ED
      exact (mul_pos (mul_pos S.u S.b) q').trans_le ED
  -- the tip beyond the side `K I`
  have N13 : 0 < (1 - N.c₁ - N.c₃) * N.a - (1 - N.u) * N.c₂ := by
    have := mul_le_mul_of_nonneg_left S.a1 c13.le
    have := mul_pos S.u S.c₂
    linarith [S.sum]
  have KIT : 0 < (N.a + N.u - 1) * N.p * (N.c₂ * (N.b + N.v - 1)) - E * ((1 - N.c₁ - N.c₃) * N.a - (1 - N.u) * N.c₂) := by
    rcases Ec with h | h
    · rw [h, zero_mul, sub_zero]
      exact mul_pos (mul_pos au S.p) (mul_pos S.c₂ bv)
    · rw [h]
      linarith
  -- the tip beyond the side `Z X`
  have ZXT : 0 < (N.a + N.u - 1) * N.p * ((N.v - 1) * (N.p * (N.a - N.c₂) - N.c₁ * (N.a - N.q)) +
        N.b * (N.c₃ * (N.a - N.q) + N.u * (N.q - N.c₂))) +
      E * (N.a * N.p * (1 - N.c₃) - N.c₁ * (N.a - N.q * (1 - N.u)) - N.c₂ * N.p * (1 - N.u)) := by
    have aq : 0 < N.a - N.q := by linarith [S.a1, S.q1]
    have X : 0 < N.p * (N.a - N.c₂) - N.c₁ * (N.a - N.q) := by
      have h1 := mul_le_mul_of_nonneg_left (show N.a - N.q ≤ N.a * N.p by linarith) S.c₁.le
      have h2 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) (mul_pos S.a S.p)
      have h3 := mul_nonneg (mul_nonneg S.c₂.le S.p.le) a'
      linarith
    have K0 : 0 < N.p * N.c₃ * (N.a - 1) + N.u * (N.p * (1 - N.c₂) - N.c₁ * (1 - N.q)) := by
      have h4 : 0 < N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) := by
        have h5 := mul_le_mul_of_nonneg_left (show 1 - N.q ≤ N.p by linarith) S.c₁.le
        have h6 := mul_pos S.p (show 0 < 1 - N.c₁ - N.c₂ from c12)
        linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos S.p S.c₃).le a') (mul_pos S.u h4)
    rcases E0.lt_or_eq with Ep | Ez
    · have h : E = N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1) := Ec.resolve_left Ep.ne'
      have h1 := mul_pos K0 (add_pos_of_pos_of_nonneg (mul_pos Ep D0)
        (mul_nonneg (mul_nonneg (mul_nonneg S.p.le v') au.le) aq.le))
      refine pos_of_mul_pos_right (a := N.u * (1 - N.q)) ?_ (mul_pos S.u q').le
      refine lt_of_lt_of_eq h1 ?_
      rw [h]; ring
    · rw [← Ez, zero_mul, add_zero]
      rw [← Ez] at ED
      have hD' : N.u * N.b * (1 - N.q) ≤ N.p * (N.a - 1) * (N.v - 1) := by linarith
      have a1' : 0 < N.a - 1 := by
        refine a'.lt_of_ne fun e => ?_
        rw [← e, mul_zero, zero_mul] at hD'
        exact absurd hD' (not_le.2 (mul_pos (mul_pos S.u S.b) q'))
      refine mul_pos (mul_pos au S.p) (pos_of_mul_pos_right (a := N.p * (N.a - 1)) ?_ (mul_pos S.p a1').le)
      have h1 := mul_le_mul_of_nonneg_right hD' X.le
      have h2 := mul_pos S.b (mul_pos aq K0)
      linarith
  have side : ∀ j : Fin 4, Side N ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
      ![0, -1, 1] (![0, 5, 3, 2] j) (![0, 5, 3, 2] (j + 1)) := by
    have qv : 0 < (N.v - 1) * (N.q - N.a * (1 - N.p)) + N.q * N.b * N.u :=
      add_pos_of_nonneg_of_pos (mul_nonneg v' G'.le) (mul_pos (mul_pos S.q S.b) S.u)
    have IZX : 0 < (N.a + N.u - 1) * N.p * ((N.v - 1) * (N.q - N.a * (1 - N.p)) + N.q * N.b * N.u) +
        E * (N.q * (1 - N.u) - N.a * (1 - N.p)) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos au S.p) qv) (mul_nonneg E0 G.le)
    have IK : 0 < (N.a + N.u - 1) * N.p * (N.q * (N.b + N.v - 1)) + E * (N.q * (1 - N.u) - N.a * (1 - N.p)) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos au S.p) (mul_pos S.q bv)) (mul_nonneg E0 G.le)
    have s05 : Side N ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
        ![0, -1, 1] 0 5 := by
      have Y : 0 < N.q * (N.b + N.v - 1) * (N.p * (N.a + N.u - 1) - E) +
          E * (N.q * (N.v - N.u * (1 - N.b)) - N.a * N.v * (1 - N.p)) :=
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.q bv) gap) (mul_nonneg E0 (by linarith [S.IYZ]))
      have T : 0 < (N.a + N.u - 1) * N.p * ((N.v - 1) * (N.q * (1 - N.c₁) - N.c₂ * (1 - N.p))) +
          E * ((1 - N.u) * (N.q * (1 - N.c₁) - N.c₂ * (1 - N.p))) +
          N.c₃ * (N.q * N.b * N.p * (N.a + N.u - 1) - E * N.a * (1 - N.p)) := by
        have M : 0 < N.q * (1 - N.c₁) - N.c₂ * (1 - N.p) := by
          have h5 := mul_le_mul_of_nonneg_left (show 1 - N.p ≤ N.q by linarith) S.c₂.le
          have h6 := mul_pos S.q (show 0 < 1 - N.c₁ - N.c₂ from c12)
          linarith
        have L : 0 < N.q * N.b * N.p * (N.a + N.u - 1) - E * N.a * (1 - N.p) := by
          have h1 : E * (N.a * (1 - N.p)) ≤ E * N.q := mul_le_mul_of_nonneg_left (by linarith) E0
          have h2 := mul_lt_mul_of_pos_right Eq S.q
          have h3 := mul_le_mul_of_nonneg_left (show N.u ≤ N.a + N.u - 1 by linarith [S.a1])
            (mul_pos (mul_pos S.b S.p) S.q).le
          linarith
        have := mul_pos vE M
        have := mul_pos S.c₃ L
        linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of (mul_pos pq vE)
      · left_of IK
      · left_of IZX
      · left_of Y
      · exact absurd rfl j2
      · left_of T
    have s53 : Side N ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
        ![0, -1, 1] 5 3 := by
      have K : 0 < (N.a + N.u - 1) * N.p * (N.a * N.p * (N.v - 1) + N.b * (N.a - N.q * (1 - N.u))) := mul_pos (mul_pos au S.p) H
      intro j j1 j2
      fin_cases j
      · left_of IZX
      · rcases ED.lt_or_eq with h1 | h1
        · left_of (mul_pos (mul_pos S.p au) (sub_pos.2 h1))
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq (mul_pos S.p au) ?_
            sidecalc
      · left_of K
      · exact absurd rfl j2
      · left_of (mul_pos gap H)
      · exact absurd rfl j1
      · left_of ZXT
    have s32 : Side N ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
        ![0, -1, 1] 3 2 := by
      have T : 0 < N.b * (N.a * (1 - N.c₃) - N.c₂ * (1 - N.u)) + N.a * N.c₁ * (N.v - 1) := by
        have : 0 < N.a * (1 - N.c₃) - N.c₂ * (1 - N.u) := by
          have := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
          have := mul_pos S.c₂ S.u
          linarith [S.sum, S.c₁]
        exact add_pos_of_pos_of_nonneg (mul_pos S.b this) (mul_nonneg (mul_pos S.a S.c₁).le v')
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos (mul_pos au S.p) (mul_pos S.a bv))
      · left_of (mul_pos (mul_pos au S.p) (mul_pos S.b au))
      · exact absurd rfl j2
      · exact absurd rfl j1
      · tilt_of (mul_pos S.b au)
      · left_of (mul_pos (mul_pos au S.p) H)
      · left_of (mul_pos (mul_pos au S.p) T)
    have s20 : Side N ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
        ![0, -1, 1] 2 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of (mul_pos au (show 0 < N.p * (N.b + N.v - 1) - E by
          have h1 : N.u * N.b * N.p ≤ 1 * N.b * N.p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right S.u1.le S.b.le) S.p.le
          have h2 := mul_le_mul_of_nonneg_left (show N.b ≤ N.b + N.v - 1 by linarith [S.v1]) S.p.le
          linarith))
      · exact absurd rfl j1
      · left_of (mul_pos (mul_pos au S.p) (mul_pos S.a bv))
      · rcases E0.lt_or_eq with h1 | h1
        · left_of (mul_pos h1 (mul_pos S.a bv))
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq bv ?_; sidecalc
      · left_of IK
      · left_of KIT
    intro j
    fin_cases j
    exacts [s05, s53, s32, s20]
  -- the number `k`
  have h3' : 0 < N.a * (N.b + N.v - N.c₁ - N.c₃) - N.c₂ * (N.b + N.v - N.u) := by
    have s13 : 0 < N.b + N.v - N.c₁ - N.c₃ := by linarith [S.sum, S.c₂]
    have h1 := mul_le_mul_of_nonneg_right S.a1 s13.le
    have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ N.b + N.v by linarith) (show 0 ≤ 1 - N.c₂ by linarith [S.sum, S.c₁, S.c₃])
    have := mul_pos S.c₂ S.u
    linarith [S.sum]
  have h6' : 0 < N.q * (1 - N.c₃ - N.c₁) - N.c₂ * (1 - N.p) := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ < 1 - N.c₁ - N.c₃ by linarith [S.sum]) S.q
    have h2 := mul_pos S.c₂ pq
    linarith
  have h8' : 0 < N.b * (1 - N.c₂) - N.c₁ - N.c₃ + N.v * (1 - N.c₂) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ N.b + N.v by linarith) (show 0 ≤ 1 - N.c₂ by linarith [S.sum, S.c₁, S.c₃])
    linarith [S.sum]
  obtain ⟨k, k1, h1, h2, h3, h4, h5, h6, h7, h8⟩ : ∃ k : ℝ, 1 < k ∧ 0 < N.v - k * (1 - N.b) ∧
      0 < N.a * N.v - N.q * N.v + N.q * N.u - k * (N.a * N.p + N.b * N.q - N.a * N.b) ∧
      0 < N.a * N.b * k - N.a * N.c₁ * k - N.a * N.c₃ + N.a * N.v - N.b * N.c₂ * k + N.c₂ * N.u - N.c₂ * N.v ∧
      0 < 1 - N.c₁ * k - N.c₂ - N.c₃ ∧ 0 < N.a - N.a * N.c₁ * k - N.a * N.c₃ - N.c₂ + N.c₂ * N.u ∧
      0 < N.q * (1 - N.c₃ - N.c₁ * k) - N.c₂ * (1 - k * N.p) ∧ 0 < k * (1 - N.c₁ - N.c₂) - N.c₃ ∧
      0 < N.b * k * (1 - N.c₂) - N.c₁ * k - N.c₃ + N.v * (1 - N.c₂) := by
    have e1 := right_one (f := fun k => N.v - k * (1 - N.b)) (by fun_prop) (by linarith)
    have e2 := right_one (f := fun k => N.a * N.v - N.q * N.v + N.q * N.u - k * (N.a * N.p + N.b * N.q - N.a * N.b))
      (by fun_prop) (by linarith)
    have e3 := right_one (f := fun k => N.a * N.b * k - N.a * N.c₁ * k - N.a * N.c₃ + N.a * N.v - N.b * N.c₂ * k + N.c₂ * N.u -
      N.c₂ * N.v) (by fun_prop) (by linarith)
    have e4 := right_one (f := fun k => 1 - N.c₁ * k - N.c₂ - N.c₃) (by fun_prop) (by linarith [S.sum])
    have e5 := right_one (f := fun k => N.a - N.a * N.c₁ * k - N.a * N.c₃ - N.c₂ + N.c₂ * N.u) (by fun_prop) (by linarith)
    have e6 := right_one (f := fun k => N.q * (1 - N.c₃ - N.c₁ * k) - N.c₂ * (1 - k * N.p)) (by fun_prop) (by simpa using h6')
    have e7 := right_one (f := fun k => k * (1 - N.c₁ - N.c₂) - N.c₃) (by fun_prop) (by linarith [S.sum])
    have e8 := right_one (f := fun k => N.b * k * (1 - N.c₂) - N.c₁ * k - N.c₃ + N.v * (1 - N.c₂)) (by fun_prop) (by simpa using h8')
    have e0 : ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k := self_mem_nhdsWithin
    exact (e0.and (e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and e8)))))))).exists
  have k0 : 0 < k := one_pos.trans k1
  have k' : 0 < k - 1 := sub_pos.2 k1
  have bk : 0 < N.b * k + N.v - 1 := by
    have := mul_le_mul_of_nonneg_left k1.le S.b.le
    linarith
  have XJ : 0 < (N.a - 1) * (N.b * k + N.v) + N.u :=
    add_pos_of_nonneg_of_pos (mul_nonneg a' (add_pos (mul_pos S.b k0) (by linarith [S.v1])).le) S.u
  have XT : 0 < N.c₁ * k * (N.a - 1) + N.c₃ * (N.a - 1) + N.u * (1 - N.c₂) :=
    add_pos_of_nonneg_of_pos (add_nonneg (mul_nonneg (mul_pos S.c₁ k0).le a') (mul_nonneg S.c₃.le a'))
      (mul_pos S.u (by linarith [S.sum, S.c₁, S.c₃]))
  have side' : ∀ j : Fin 5, Side N ![1, 0, -k] ![0, -1, 0] (![3, 4, 2, 6, 1] j) (![3, 4, 2, 6, 1] (j + 1)) := by
    have s34 : Side N ![1, 0, -k] ![0, -1, 0] 3 4 := by
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.a h1)
      · left_of XJ
      · left_of (mul_pos S.a bk)
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of h2
      · left_of h3
    have s42 : Side N ![1, 0, -k] ![0, -1, 0] 4 2 := by
      intro j j1 j2
      fin_cases j
      · tilt_of bv
      · left_of bk
      · exact absurd rfl j2
      · left_of (mul_pos S.a bk)
      · exact absurd rfl j1
      · left_of (mul_pos S.q bk)
      · left_of (mul_pos S.c₂ bk)
    have s26 : Side N ![1, 0, -k] ![0, -1, 0] 2 6 := by
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.c₂ k')
      · left_of h4
      · exact absurd rfl j1
      · left_of h5
      · left_of (mul_pos S.c₂ bk)
      · left_of h6
      · exact absurd rfl j2
    have s61 : Side N ![1, 0, -k] ![0, -1, 0] 6 1 := by
      have Z : 0 < k * N.p * (1 - N.c₂) - (1 - N.q) * (N.c₁ * k + N.c₃) := by
        have h9 := mul_le_mul_of_nonneg_left (show N.c₁ * k + N.c₃ ≤ k * (1 - N.c₂) by
          have := mul_le_mul_of_nonneg_left k1.le S.c₃.le
          have := mul_pos k0 (show 0 < 1 - N.c₁ - N.c₂ - N.c₃ by linarith [S.sum])
          linarith) q'.le
        have := mul_pos (mul_pos k0 (show 0 < 1 - N.c₂ by linarith [S.sum, S.c₁, S.c₃])) pq
        linarith
      intro j j1 j2
      fin_cases j
      · left_of h7
      · exact absurd rfl j2
      · left_of h4
      · left_of XT
      · left_of h8
      · left_of Z
      · exact absurd rfl j1
    have s13 : Side N ![1, 0, -k] ![0, -1, 0] 1 3 := by
      intro j j1 j2
      fin_cases j
      · left_of (show 0 < k * (N.a - 1) + N.u from add_pos_of_nonneg_of_pos (mul_nonneg k0.le a') S.u)
      · exact absurd rfl j1
      · left_of au
      · exact absurd rfl j2
      · left_of XJ
      · left_of (show 0 < k * N.p * (N.a - 1) + N.u * (1 - N.q) from
          add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos k0 S.p).le a') (mul_pos S.u q'))
      · left_of XT
    intro j
    fin_cases j
    exacts [s34, s42, s26, s61, s13]
  have pos : ∀ j : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] j)) (N.e (![0, 5, 3, 2] (j + 1))) (N.e (![0, 5, 3, 2] (j + 2)))
      ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E] := by
    have IZX : 0 ≤ (N.a + N.u - 1) * N.p * ((N.v - 1) * (N.q - N.a * (1 - N.p)) + N.q * N.b * N.u) +
        E * (N.q * (1 - N.u) - N.a * (1 - N.p)) :=
      add_nonneg (mul_nonneg (mul_pos au S.p).le (add_nonneg (mul_nonneg v' G'.le) (mul_pos (mul_pos S.q S.b) S.u).le))
        (mul_nonneg E0 G.le)
    have IK : 0 ≤ (N.a + N.u - 1) * N.p * (N.q * (N.b + N.v - 1)) + E * (N.q * (1 - N.u) - N.a * (1 - N.p)) :=
      add_nonneg (mul_pos (mul_pos au S.p) (mul_pos S.q bv)).le (mul_nonneg E0 G.le)
    intro j
    fin_cases j
    · turn_of IZX
    · turn_of (mul_pos (mul_pos au S.p) H).le
    · turn_of (mul_pos (mul_pos au S.p) (mul_pos S.a bv)).le
    · turn_of IK
  have neg : ∀ j : Fin 4, cdet (N.e (![0, 5, 3, 2] j)) (N.e (![0, 5, 3, 2] (j + 1))) (N.e (![0, 5, 3, 2] (j + 2))) ![1, 0, -k] < 0 := by
    have n1 : 0 < k * (N.q - N.a * (1 - N.p)) - N.q * N.u := by
      have := mul_le_mul_of_nonneg_right k1.le G'.le
      linarith
    have n2 : 0 < N.a * k * N.p + N.q - N.a - N.q * N.u := by
      have := mul_le_mul_of_nonneg_left k1.le (mul_pos S.a S.p).le
      linarith
    intro j
    fin_cases j
    · neg_of n1
    · neg_of n2
    · neg_of (mul_pos S.a k')
    · neg_of (mul_pos S.q k')
  have pos' : ∀ j : Fin 5, 0 ≤ cdet (N.e (![3, 4, 2, 6, 1] j)) (N.e (![3, 4, 2, 6, 1] (j + 1))) (N.e (![3, 4, 2, 6, 1] (j + 2)))
      ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E] := by
    have t1 : 0 ≤ E * (N.a * N.b * (1 - N.c₃) + N.a * N.c₁ * (N.v - 1) - N.b * N.c₂ * (1 - N.u)) := by
      refine mul_nonneg E0 ?_
      have h9 := mul_le_mul_of_nonneg_right S.a1 (mul_nonneg S.b.le (show 0 ≤ 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂]))
      have := mul_nonneg S.b.le (show 0 ≤ 1 - N.c₃ - N.c₂ by linarith [S.sum, S.c₁])
      have := mul_pos (mul_pos S.b S.c₂) S.u
      have := mul_nonneg (mul_pos S.a S.c₁).le v'
      linarith
    have cE : N.c₁ * E ≤ N.c₁ * (N.u * N.b * N.p) := mul_le_mul_of_nonneg_left Eq.le S.c₁.le
    have t2' : 0 ≤ N.p * (N.b * (1 - N.c₂ - N.c₃) + N.c₁ * (N.v - 1)) - N.c₁ * E := by
      have h9 : N.u * (N.c₁ * (N.b * N.p)) ≤ 1 * (N.c₁ * (N.b * N.p)) :=
        mul_le_mul_of_nonneg_right S.u1.le (mul_pos S.c₁ (mul_pos S.b S.p)).le
      have := mul_nonneg (mul_pos S.p S.b).le (show 0 ≤ 1 - N.c₂ - N.c₃ - N.c₁ by linarith [S.sum])
      have := mul_nonneg (mul_pos S.p S.c₁).le v'
      linarith
    have t3 : 0 ≤ N.p * (N.b * N.u * (1 - N.c₂) + (N.a - 1) * N.b * N.c₃ - N.c₁ * ((N.a - 1) * (N.v - 1))) - N.c₁ * E := by
      rcases Ec with h | h
      · rw [h, mul_zero, sub_zero]
        refine mul_nonneg S.p.le ?_
        have := J (by rw [h] at ED; linarith)
        linarith
      · have e : N.p * (N.b * N.u * (1 - N.c₂) + (N.a - 1) * N.b * N.c₃ - N.c₁ * ((N.a - 1) * (N.v - 1))) - N.c₁ * E =
            N.b * (N.p * N.u * (1 - N.c₂) + N.p * (N.a - 1) * N.c₃ - N.c₁ * N.u * (1 - N.q)) := by
          rw [h]; ring
        rw [e]
        refine mul_nonneg S.b.le ?_
        have h9 := mul_le_mul_of_nonneg_left (show 1 - N.q ≤ N.p by linarith) (mul_pos S.c₁ S.u).le
        have := mul_nonneg (mul_pos S.p S.u).le (show 0 ≤ 1 - N.c₂ - N.c₁ by linarith [S.sum, S.c₃])
        have := mul_nonneg (mul_nonneg S.p.le a') S.c₃.le
        linarith
    intro j
    fin_cases j
    · refine le_of_eq ?_; sidecalc
    · turn_of t1
    · turn_of (mul_nonneg au.le t2')
    · turn_of (mul_nonneg au.le t3)
    · turn_of (mul_nonneg (mul_pos S.b au).le gap.le)
  exact two_views_tilt hD ![N.p * N.b * (N.a + N.u - 1), -(N.a * E), N.p * (N.v - 1) * (N.a + N.u - 1) + (1 - N.u) * E]
    ![1, 0, -k] ![0, -1, 1] ![0, -1, 0] ⟨0, by simpa using And.intro (And.intro S.p.ne' S.b.ne') au.ne'⟩ ⟨0, by simp⟩
    ![0, 5, 3, 2] ![3, 4, 2, 6, 1] (by decide) (by decide) (by decide) (by decide) side side' pos neg pos' A

/-- **Piece `c`.** In the chain case with `a (1 - p) + u q < q`, suppose that:
* `q (b + v - u) < a (b + v - p)`;
* if `u b (1 - q) ≤ p (a - 1) (v - 1)`, then `c₁ (a - 1) (v - 1) ≤ b (u (1 - c₂) + (a - 1) c₃)`;
* `((1 - c₁ - c₃) a - (1 - u) c₂) (u b (1 - q) - p (a - 1) (v - 1)) < c₂ p (a + u - 1) (b + v - 1)`.

Then the solid is locally Rupert. With `E = max (u b (1 - q) - p (a - 1) (v - 1)) 0`, the two views are
`(p b (a + u - 1), -a E, p (v - 1) (a + u - 1) + (1 - u) E)`, with the outline `I`, `Z`, `X`, `K`, and `(1, 0, -k)` with `k` just above `1`,
with the outline `X`, `Y`, `K`, `T`, `J`. -/
theorem chainRow_c (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (nU : N.a * (1 - N.p) + N.u * N.q < N.q)
    (DA : N.q * (N.b + N.v - N.u) < N.a * (N.b + N.v - N.p))
    (J : N.u * N.b * (1 - N.q) ≤ N.p * (N.a - 1) * (N.v - 1) →
      N.c₁ * ((N.a - 1) * (N.v - 1)) ≤ N.b * (N.u * (1 - N.c₂) + (N.a - 1) * N.c₃))
    (t2 : ((1 - N.c₁ - N.c₃) * N.a - (1 - N.u) * N.c₂) * (N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1)) <
      N.c₂ * (N.p * (N.a + N.u - 1) * (N.b + N.v - 1)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have r0 : 0 ≤ N.u * N.b * (1 - N.q) := (mul_pos (mul_pos S.u S.b) (sub_pos.2 S.q1)).le
  have l0 : 0 ≤ N.p * (N.a - 1) * (N.v - 1) := mul_nonneg (mul_nonneg S.p.le (sub_nonneg.2 S.a1)) (sub_nonneg.2 S.v1)
  rcases le_total (N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1)) 0 with h | h
  · exact chain_c_at hD S nU DA J t2 0 le_rfl h r0 (Or.inl rfl) A
  · exact chain_c_at hD S nU DA J t2 _ h le_rfl (by linarith) (Or.inr rfl) A

end MinimalityExtra.TwoRowChain

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar MinimalityExtra.TwoRowChain

/-! ## The statements about the points -/

private theorem seven_eq (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) =
      univ.image fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  congr 1
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

/-- The theorem on chains of large coefficients, in the present notation. -/
private theorem chain_U (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) (hP : LinearIndependent ℝ P) :
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    q ≤ a * (1 - p) + u * q →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum U
  have hU : a * (1 - p) + u * q ≤ q * (b + v) := by
    have h1 := mul_nonneg (mul_nonneg q0.le (sub_nonneg.2 (show u ≤ v by linarith))) (show 0 ≤ b + v - 1 by linarith)
    refine le_of_mul_le_mul_left ?_ (show 0 < v by linarith)
    linarith
  have key := MinimalityExtra.sixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert P ![a, v, p] ![u, b, q] ![c₁, c₂, c₃] hP
    (by intro l; fin_cases l <;> simp <;> constructor <;> linarith)
    (by simpa using IYZ)
    (by intro l; fin_cases l <;> simpa)
    (by simpa [Fin.sum_univ_three] using csum)
    (by simpa using a1) (by simpa using v1) (by simpa using b1) (by simpa using p1) (by simpa using q1)
    (by simp only [Matrix.cons_val]; linarith)
    (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith)
  convert key using 1
  ext x
  simp only [mem_image, mem_univ, true_and, mem_union, mem_singleton, Fin.exists_fin_succ, Fin.sum_univ_three, Fin.isValue,
    IsEmpty.exists_iff, or_false, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Matrix.cons_val_one,
    Fin.reduceAdd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, zero_add]
  have e1 : b • P 0 + v • P 2 = v • P 2 + b • P 0 := add_comm _ _
  rw [e1]
  tauto

/-- **Two large coefficients in a chain, first piece.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent, and
`X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`. So the origin is the common point of the planes `J K X`, `I K Y` and `I J Z`. The seventh
point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. Here `a` and `v` are at least `1`, `u` is
positive, `b, p, q` are between `0` and `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`). If
`a (1 - b) (1 - c₁ - c₃) < c₂ (v - u (1 - b))`, then the solid is locally Rupert, for all lengths and angles. For instance at
`a, u = 11/10, 1/10`, `b, v = 4/5, 11/10`, `p, q = 9/10, 7/10`, `c₁, c₂, c₃ = 3/10, 1/10, 3/10`.

Why: The two views are `I`, with the outline `I`, `J`, `X`, `Y`, and `-J + k K`, with the outline `I`, `Z`, `X`, `K`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    c₂ * (v - u * (1 - b)) > a * (1 - b) * (1 - c₁ - c₃) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h
  rw [seven_eq]
  exact chainRow_b (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (base_of a1 v1 u0 b0 b1 p0 p1 q0 IYZ c10 c20 c30 csum) a1 v1 b1 p1 q1 IYZ h _

/-- **Second piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert` and `u < 1`: if
`(1 - c₂ - c₃) (1 - u) p < c₁ (a - q (1 - u))`, then the solid is locally Rupert. For instance at `a, u = 6/5, 1/2`, `b, v = 1/10, 11/10`,
`p, q = 4/5, 7/10`, `c₁, c₂, c₃ = 1/10, 1/5, 3/5`.

Why: If `q ≤ a (1 - p) + u q`, this is `SixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert`. Else the two views are `K`, with the
outline `I`, `Z`, `X`, `K`, and `-i I + J`, with the outline `J`, `K`, `Y`, `Z`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainSecondPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (1 - c₂ - c₃) * ((1 - u) * p) < c₁ * (a - q * (1 - u)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h
  rw [seven_eq]
  rcases lt_or_ge (a * (1 - p) + u * q) q with U | U
  · exact chainRow_a (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) U h _
  · rw [← seven_eq]
    exact chain_U P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum U
/-- **A piece with three rows.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert`, let
`l = p (a - 1) (v - 1)` and `r = u b (1 - q)`. If `r < l`, `r (1 - u) q (1 - b) < l a v (1 - p)` and `r (1 - u) (1 - c₁ - c₂) < l a c₃`,
then the solid is locally Rupert. For instance at `a, u = 7/5, 1/2`, `b, v = 1/10, 8/5`, `p, q = 9/10, 3/5`, `c₁, c₂, c₃ = 1/5, 1/5, 1/10`.

Why: There are three views, with the outlines `I`, `J`, `X`, `Y`, then `I`, `Y`, `X`, `Z`, then `I`, `Y`, `K`, `J`. A positive combination
of the views is `Y - I`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainThreeRowPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    u * b * (1 - q) < p * (a - 1) * (v - 1) →
    u * b * (1 - q) * ((1 - u) * q * (1 - b)) < p * (a - 1) * (v - 1) * a * v * (1 - p) →
    u * b * (1 - q) * ((1 - u) * (1 - c₁ - c₂)) < p * (a - 1) * (v - 1) * a * c₃ →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h1 h2 h3
  rw [seven_eq]
  exact chainRow_T (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) h1 h2 h3 _
/-- **Fourth piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert`, let
`l = p (a - 1) (v - 1)` and `r = u b (1 - q)`. Suppose that `q (b + v - u) < a (b + v - p)`, that
`c₁ (a - 1) (v - 1) ≤ b (u (1 - c₂) + (a - 1) c₃)` if `r ≤ l`, and that
`((1 - c₁ - c₃) a - (1 - u) c₂) (r - l) < c₂ p (a + u - 1) (b + v - 1)`. Then the solid is locally Rupert. For instance at
`a, u = 11/10, 1/2`, `b, v = 1/5, 2`, `p, q = 9/10, 1/2`, `c₁, c₂, c₃ = 1/5, 1/5, 1/10`.

Why: If `q ≤ a (1 - p) + u q`, this is `SixVerticesWithAChainOfLargeCoefficientsAreLocallyRupert`. Else the two views are in the planes
`K X Y`, with the outline `I`, `Z`, `X`, `K`, and `I - k K`, with the outline `X`, `Y`, `K`, `T`, `J`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainFourthPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    q * (b + v - u) < a * (b + v - p) →
    (u * b * (1 - q) ≤ p * (a - 1) * (v - 1) → c₁ * ((a - 1) * (v - 1)) ≤ b * (u * (1 - c₂) + (a - 1) * c₃)) →
    ((1 - c₁ - c₃) * a - (1 - u) * c₂) * (u * b * (1 - q) - p * (a - 1) * (v - 1)) < c₂ * (p * (a + u - 1) * (b + v - 1)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h1 h2 h3
  rw [seven_eq]
  rcases lt_or_ge (a * (1 - p) + u * q) q with U | U
  · exact chainRow_c (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
      (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) U h1 h2 h3 _
  · rw [← seven_eq]
    exact chain_U P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum U
example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (11/10 : ℝ) • P 1 + (1/10 : ℝ) • P 2, (4/5 : ℝ) • P 0 + (11/10 : ℝ) • P 2, (9/10 : ℝ) • P 0 + (7/10 : ℝ) • P 1,
      (3/10 : ℝ) • P 0 + (1/10 : ℝ) • P 1 + (3/10 : ℝ) • P 2]) :=
  sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert P (11/10) (1/10) (4/5) (11/10) (9/10) (7/10) (3/10) (1/10) (3/10) hP
     (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (6/5 : ℝ) • P 1 + (1/2 : ℝ) • P 2, (1/10 : ℝ) • P 0 + (11/10 : ℝ) • P 2, (4/5 : ℝ) • P 0 + (7/10 : ℝ) • P 1,
      (1/10 : ℝ) • P 0 + (1/5 : ℝ) • P 1 + (3/5 : ℝ) • P 2]) :=
  sixVerticesAndATipWithTwoLargeInAChainSecondPieceIsLocallyRupert P (6/5) (1/2) (1/10) (11/10) (4/5) (7/10) (1/10) (1/5) (3/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (7/5 : ℝ) • P 1 + (1/2 : ℝ) • P 2, (1/10 : ℝ) • P 0 + (8/5 : ℝ) • P 2, (9/10 : ℝ) • P 0 + (3/5 : ℝ) • P 1,
      (1/5 : ℝ) • P 0 + (1/5 : ℝ) • P 1 + (1/10 : ℝ) • P 2]) :=
  sixVerticesAndATipWithTwoLargeInAChainThreeRowPieceIsLocallyRupert P (7/5) (1/2) (1/10) (8/5) (9/10) (3/5) (1/5) (1/5) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (11/10 : ℝ) • P 1 + (1/2 : ℝ) • P 2, (1/5 : ℝ) • P 0 + (2 : ℝ) • P 2, (9/10 : ℝ) • P 0 + (1/2 : ℝ) • P 1,
      (1/5 : ℝ) • P 0 + (1/5 : ℝ) • P 1 + (1/10 : ℝ) • P 2]) :=
  sixVerticesAndATipWithTwoLargeInAChainFourthPieceIsLocallyRupert P (11/10) (1/2) (1/5) (2) (9/10) (1/2) (1/5) (1/5) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (fun _ => by norm_num) (by norm_num)

theorem sixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyFiveConditionsUnlessLocallyRupert :
    SixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyFiveConditionsUnlessLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine lt_of_not_ge fun U => hN ?_
    exact chain_U P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum U
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInAChainFirstPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1 u0
    b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInAChainSecondPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1
    b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)
  · by_contra h
    simp only [not_or, not_le] at h
    exact hN (sixVerticesAndATipWithTwoLargeInAChainThreeRowPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1
      IYZ c10 c20 c30 csum h.1 h.2.1 h.2.2)
  · by_contra h
    simp only [not_or, not_and, not_le, not_lt] at h
    exact hN (sixVerticesAndATipWithTwoLargeInAChainFourthPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ
      c10 c20 c30 csum h.1 h.2.1 h.2.2)

/-- The hypotheses and the five conditions are jointly satisfiable. -/
example :
    (1 ≤ (11/10 : ℝ)) ∧
    (1 ≤ (13/10 : ℝ)) ∧
    (0 < (2/5 : ℝ)) ∧
    ((2/5 : ℝ) < 1) ∧
    (0 < (2/5 : ℝ)) ∧
    ((2/5 : ℝ) < 1) ∧
    (0 < (9/10 : ℝ)) ∧
    ((9/10 : ℝ) < 1) ∧
    (0 < (9/10 : ℝ)) ∧
    ((9/10 : ℝ) < 1) ∧
    ((11/10 : ℝ) * (13/10 : ℝ) * (1 - (9/10 : ℝ)) + (2/5 : ℝ) * (9/10 : ℝ) * (1 - (2/5 : ℝ)) < (13/10 : ℝ) * (9/10 : ℝ)) ∧
    (0 < (2/5 : ℝ)) ∧
    (0 < (1/10 : ℝ)) ∧
    (0 < (1/10 : ℝ)) ∧
    ((2/5 : ℝ) + (1/10 : ℝ) + (1/10 : ℝ) < 1) ∧
    (    (11/10 : ℝ) * (1 - (9/10 : ℝ)) + (2/5 : ℝ) * (9/10 : ℝ) < (9/10 : ℝ) ∧
    (1/10 : ℝ) * ((13/10 : ℝ) - (2/5 : ℝ) * (1 - (2/5 : ℝ))) ≤ (11/10 : ℝ) * (1 - (2/5 : ℝ)) * (1 - (2/5 : ℝ) - (1/10 : ℝ)) ∧
    (2/5 : ℝ) * ((11/10 : ℝ) - (9/10 : ℝ) * (1 - (2/5 : ℝ))) ≤ (1 - (1/10 : ℝ) - (1/10 : ℝ)) * ((1 - (2/5 : ℝ)) * (9/10 : ℝ)) ∧
    ((9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) ≤ (2/5 : ℝ) * (2/5 : ℝ) * (1 - (9/10 : ℝ)) ∨
      (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) * (11/10 : ℝ) * (13/10 : ℝ) * (1 - (9/10 : ℝ)) ≤ (2/5 : ℝ) * (2/5 : ℝ) * (1 -
        (9/10 : ℝ)) * ((1 - (2/5 : ℝ)) * (9/10 : ℝ) * (1 - (2/5 : ℝ))) ∨
      (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) * (11/10 : ℝ) * (1/10 : ℝ) ≤ (2/5 : ℝ) * (2/5 : ℝ) * (1 - (9/10 : ℝ)) * ((1 - (2/5
        : ℝ)) * (1 - (2/5 : ℝ) - (1/10 : ℝ)))) ∧
    ((11/10 : ℝ) * ((2/5 : ℝ) + (13/10 : ℝ) - (9/10 : ℝ)) ≤ (9/10 : ℝ) * ((2/5 : ℝ) + (13/10 : ℝ) - (2/5 : ℝ)) ∨
      ((2/5 : ℝ) * (2/5 : ℝ) * (1 - (9/10 : ℝ)) ≤ (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) ∧
        (2/5 : ℝ) * ((2/5 : ℝ) * (1 - (1/10 : ℝ)) + ((11/10 : ℝ) - 1) * (1/10 : ℝ)) < (2/5 : ℝ) * (((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1))) ∨
      (1/10 : ℝ) * ((9/10 : ℝ) * ((11/10 : ℝ) + (2/5 : ℝ) - 1) * ((2/5 : ℝ) + (13/10 : ℝ) - 1)) ≤ ((1 - (2/5 : ℝ) - (1/10 : ℝ)) * (11/10 :
        ℝ) - (1 - (2/5 : ℝ)) * (1/10 : ℝ)) * ((2/5 : ℝ) * (2/5 : ℝ) * (1 - (9/10 : ℝ)) - (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) -
        1)))) := by norm_num

end MinimalityExtra
