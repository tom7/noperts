module

public import MinimalityExtra.TwoRowChain
public import MinimalityExtra.FiveRowsTip

/-!
# Six vertices and a tip, two large coefficients in a chain: six views, a common line, a low tip

The origin is the common point of the planes `J K X`, `I K Y`, `I J Z`. Here `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

* `chain_six_rows`: six rows with one free view `-(α I + β K)`. The condition does not contain the tip.
* `chain_common_line`: a box of low tips, from `star_minusK`.
* `chain_low_tip`: two views, the difference `T - J` and a view in the plane `T I K`.

The statement `SixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert` and the statement
`SixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyEightConditionsUnlessLocallyRupert`, which collects the pieces of this file and of
`MinimalityExtra/TwoRowChain.lean`, are in `MinimalityExtra.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair MinimalityExtra.TwoRowChain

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

/-- A turn that is zero. -/
local macro "turn_zero" : tactic => `(tactic| (refine le_of_eq ?_; sidecalc))

/-- A negative turn: minus the given positive number. -/
local macro "neg_of" h:term : tactic => `(tactic| (refine lt_of_eq_of_lt ?_ (neg_neg_of_pos $h); sidecalc))

/-- A point that is on the left of the side, or on it and on the left after the tilt. -/
theorem lex_of_nonneg {m t : ℝ} (h : 0 ≤ m) (ht : 0 < t) : Lex m t := h.lt_or_eq.imp id fun e => ⟨e.symm, ht⟩

/-! ## The outlines -/

/-- The outline `I`, `K`, `X`, `Z` at the view `-K`. -/
theorem outline_minusK (S : Chain N) :
    ∀ i : Fin 4, Side N ![0, 0, -1] ![-N.p, 1, 0] (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have h0 : 0 < N.q - N.a * (1 - N.p) := by
    have : 0 ≤ N.u * N.q * (1 - N.b) := (mul_pos (mul_pos S.u S.q) b').le
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have s02 : Side N ![0, 0, -1] ![-N.p, 1, 0] 0 2 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of one_pos
    · exact absurd rfl j2
    · left_of S.a
    · tilt_of bv
    · left_of S.q
    · left_of S.c₂
  have s23 : Side N ![0, 0, -1] ![-N.p, 1, 0] 2 3 := by
    intro j j1 j2
    fin_cases j
    · left_of S.a
    · tilt_of (mul_pos S.p au)
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of (mul_pos S.a S.b)
    · left_of (mul_pos S.a S.p)
    · left_of (mul_pos S.a S.c₁)
  have s35 : Side N ![0, 0, -1] ![-N.p, 1, 0] 3 5 := by
    have Y : 0 < N.a * N.p - N.a * N.b + N.b * N.q := by
      have := mul_pos S.b h0
      have := mul_pos (mul_pos S.a S.p) b'
      linarith
    have T : 0 < N.a * N.p - N.a * N.c₁ - N.p * N.c₂ + N.q * N.c₁ := by
      have s : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.sum, S.c₃]
      have := mul_pos (mul_pos S.a S.p) s
      have := mul_pos S.c₁ h0
      have := mul_nonneg (mul_nonneg S.p.le S.c₂.le) (sub_nonneg.2 S.a1)
      linarith
    intro j j1 j2
    fin_cases j
    · left_of h0
    · rcases S.a1.lt_or_eq with a1 | a1
      · left_of (mul_pos S.p (sub_pos.2 a1))
      · right; constructor
        · simp only [cdet, Nums.e, ← a1, Fin.mk_one, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        · refine lt_of_lt_of_eq (mul_pos (mul_pos S.p S.q) S.u) ?_; sidecalc
    · left_of (mul_pos S.a S.p)
    · exact absurd rfl j1
    · left_of Y
    · exact absurd rfl j2
    · left_of T
  have s50 : Side N ![0, 0, -1] ![-N.p, 1, 0] 5 0 := by
    have T : 0 < N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1) :=
      add_pos (mul_pos S.q (by linarith [S.sum, S.c₃])) (mul_pos S.c₂ pq)
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of pq
    · left_of S.q
    · left_of h0
    · left_of (mul_pos S.q b')
    · exact absurd rfl j1
    · left_of T
  intro i
  fin_cases i
  exacts [s02, s23, s35, s50]

/-- The outline `I`, `K`, `X`, `Z` at the view `-(α I + β K)`, for `α ≥ 0`, `β > 0`, `α (v - 1) ≤ β b` and
`α u (1 - q) ≤ β p (a - 1)`. -/
theorem outline_JXZ (S : Chain N) (α β : ℝ) (α0 : 0 ≤ α) (β0 : 0 < β) (hY : α * (N.v - 1) ≤ β * N.b)
    (hJ : α * N.u * (1 - N.q) ≤ β * N.p * (N.a - 1)) :
    ∀ i : Fin 4, Side N ![-α, 0, -β] ![-(N.b * (N.a + N.u - 1)), N.a * N.v, -(N.a * N.v)]
      (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have h0 : 0 < N.q - N.a * (1 - N.p) := by
    have : 0 ≤ N.u * N.q * (1 - N.b) := (mul_pos (mul_pos S.u S.q) b').le
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have alq : 0 < α + β := by linarith
  have s02 : Side N ![-α, 0, -β] ![-(N.b * (N.a + N.u - 1)), N.a * N.v, -(N.a * N.v)] 0 2 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of alq
    · exact absurd rfl j2
    · left_of (mul_pos S.a alq)
    · tilt_of (mul_pos (mul_pos S.a S.v) bv)
    · left_of (mul_pos S.q alq)
    · left_of (mul_pos S.c₂ alq)
  have s23 : Side N ![-α, 0, -β] ![-(N.b * (N.a + N.u - 1)), N.a * N.v, -(N.a * N.v)] 2 3 := by
    have J : 0 ≤ α * (N.a + N.u - 1) := mul_nonneg α0 au.le
    have Y : 0 ≤ N.a * (β * N.b - α * (N.v - 1)) :=
      mul_nonneg S.a.le (by linarith)
    have Z : 0 < β * N.a * N.p + α * (N.a - (1 - N.u) * N.q) := by
      have h1 : 0 < N.a - (1 - N.u) * N.q := by
        have := mul_pos S.u S.q
        linarith [S.a1, S.q1]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos β0 S.a) S.p) (mul_nonneg α0 h1.le)
    have T : 0 < N.a * (β) * N.c₁ + α * (N.a * (1 - N.c₃) - (1 - N.u) * N.c₂) := by
      have h1 : 0 < N.a * (1 - N.c₃) - (1 - N.u) * N.c₂ := by
        have h2 := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
        have h3 := mul_pos S.u S.c₂
        linarith [S.sum, S.c₁]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a β0) S.c₁) (mul_nonneg α0 h1.le)
    intro j j1 j2
    fin_cases j
    · left_of (mul_pos S.a alq)
    · refine lex_of_nonneg (le_of_le_of_eq J (by sidecalc)) (lt_of_lt_of_eq (mul_pos S.b (pow_pos au 2)) ?_)
      sidecalc
    · exact absurd rfl j1
    · exact absurd rfl j2
    · refine lex_of_nonneg (le_of_le_of_eq Y (by sidecalc))
        (lt_of_lt_of_eq (mul_pos (mul_pos S.a S.b) au) ?_)
      sidecalc
    · left_of Z
    · left_of T
  have s35 : Side N ![-α, 0, -β] ![-(N.b * (N.a + N.u - 1)), N.a * N.v, -(N.a * N.v)] 3 5 := by
    have I : 0 < β * (N.q - N.a * (1 - N.p)) + α * N.q * N.u :=
      add_pos_of_pos_of_nonneg (mul_pos β0 h0) (mul_nonneg (mul_nonneg α0 S.q.le) S.u.le)
    have K : 0 < α * (N.a - N.q) + β * N.a * N.p + α * N.q * N.u := by
      have h1 : 0 ≤ N.a - N.q := by linarith [S.a1, S.q1]
      have h2 := mul_nonneg α0 h1
      have h3 := mul_pos (mul_pos β0 S.a) S.p
      have h4 := mul_nonneg (mul_nonneg α0 S.q.le) S.u.le
      linarith
    have Y : 0 < β * (N.q * N.b + N.a * N.p - N.a * N.b) + α * ((N.a - N.q) * N.v + N.q * N.u) := by
      have h1 : 0 < N.q * N.b + N.a * N.p - N.a * N.b := by
        have := mul_pos S.b h0
        have := mul_pos (mul_pos S.a S.p) b'
        linarith
      have h2 : 0 ≤ (N.a - N.q) * N.v + N.q * N.u :=
        add_nonneg (mul_nonneg (by linarith [S.a1, S.q1]) S.v.le) (mul_pos S.q S.u).le
      exact add_pos_of_pos_of_nonneg (mul_pos β0 h1) (mul_nonneg α0 h2)
    have T : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (β * N.a * N.p + α * N.q * N.u) +
        N.c₁ * (β * (N.q - N.a * (1 - N.p)) + α * N.q * N.u) +
        N.c₃ * (α * (N.a - N.q) + β * N.a * N.p + α * N.q * N.u) := by
      have h0' : 0 < β * N.a * N.p + α * N.q * N.u :=
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos β0 S.a) S.p)
          (mul_nonneg (mul_nonneg α0 S.q.le) S.u.le)
      exact add_pos (add_pos (mul_pos (by linarith [S.sum]) h0') (mul_pos S.c₁ I)) (mul_pos S.c₃ K)
    intro j j1 j2
    fin_cases j
    · left_of I
    · refine lex_of_nonneg (le_of_le_of_eq (show 0 ≤ β * N.p * (N.a - 1) - α * N.u * (1 - N.q) by linarith) (by sidecalc))
        (lt_of_lt_of_eq (mul_pos au (sub_pos.2 (?_ : N.b * N.u * (1 - N.q) < N.a * N.v * N.p))) ?_)
      · have h1 : N.b * N.u * (1 - N.q) < N.u * N.p := by
          have h2 := mul_lt_mul_of_pos_left (show 1 - N.q < N.p by linarith [S.pq]) (mul_pos S.b S.u)
          have h3 := mul_le_mul_of_nonneg_right S.b1.le (mul_pos S.u S.p).le
          linarith
        have h4 : N.u * N.p ≤ N.a * N.v * N.p := by
          refine mul_le_mul_of_nonneg_right ?_ S.p.le
          have := mul_le_mul S.a1 S.v1 zero_le_one S.a.le
          linarith [S.u1]
        linarith
      · sidecalc
    · left_of K
    · exact absurd rfl j1
    · left_of Y
    · exact absurd rfl j2
    · left_of (add_pos_of_pos_of_nonneg T (mul_nonneg S.c₂.le
        (show 0 ≤ β * N.p * (N.a - 1) - α * N.u * (1 - N.q) by linarith)))
  have s50 : Side N ![-α, 0, -β] ![-(N.b * (N.a + N.u - 1)), N.a * N.v, -(N.a * N.v)] 5 0 := by
    have J : 0 < β * (N.p + N.q - 1) := mul_pos β0 pq
    have K : 0 < α * N.q + β * N.q :=
      add_pos_of_nonneg_of_pos (mul_nonneg α0 S.q.le) (mul_pos β0 S.q)
    have X : 0 < β * (N.q - N.a * (1 - N.p)) + α * N.q * N.u :=
      add_pos_of_pos_of_nonneg (mul_pos β0 h0) (mul_nonneg (mul_nonneg α0 S.q.le) S.u.le)
    have Y : 0 < β * N.q * (1 - N.b) + α * N.q * N.v :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos β0 S.q) b') (mul_nonneg (mul_nonneg α0 S.q.le) S.v.le)
    have T : 0 < β * (N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1)) + α * N.q * N.c₃ := by
      have h1 : 0 < N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1) :=
        add_pos (mul_pos S.q (by linarith [S.sum, S.c₃])) (mul_pos S.c₂ pq)
      exact add_pos_of_pos_of_nonneg (mul_pos β0 h1) (mul_nonneg (mul_nonneg α0 S.q.le) S.c₃.le)
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of J
    · left_of K
    · left_of X
    · left_of Y
    · exact absurd rfl j1
    · left_of T
  intro i
  fin_cases i
  exacts [s02, s23, s35, s50]

/-- The outline `I`, `Y`, `X`, `J` at the view `-I`. -/
theorem outline_minusI (S : Chain N) :
    ∀ i : Fin 4, Side N ![-1, 0, 0] ![0, -1, 1] (![0, 4, 3, 1] i) (![0, 4, 3, 1] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have s04 : Side N ![-1, 0, 0] ![0, -1, 1] 0 4 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of S.v
    · tilt_of bv
    · left_of (mul_pos S.v S.a)
    · exact absurd rfl j2
    · left_of (mul_pos S.v S.q)
    · left_of (mul_pos S.v S.c₂)
  have s43 : Side N ![-1, 0, 0] ![0, -1, 1] 4 3 := by
    have J : 0 < N.u + N.v * (N.a - 1) := add_pos_of_pos_of_nonneg S.u (mul_nonneg S.v.le a')
    have Z : 0 < N.v * (N.a - N.q) + N.u * N.q :=
      add_pos_of_nonneg_of_pos (mul_nonneg S.v.le (by linarith [S.a1, S.q1])) (mul_pos S.u S.q)
    have T : 0 < N.a * (N.v - N.c₃) - N.c₂ * (N.v - N.u) := by
      have h1 := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ N.v - N.c₃ by linarith [S.v1, S.sum, S.c₁, S.c₂])
      have h2 := mul_le_mul_of_nonneg_right S.v1 (show 0 ≤ 1 - N.c₂ - N.c₃ by linarith [S.sum, S.c₁])
      have := mul_pos S.c₂ S.u
      have := mul_nonneg S.c₃.le v'
      linarith [S.sum, S.c₁]
    intro j j1 j2
    fin_cases j
    · left_of (mul_pos S.a S.v)
    · left_of J
    · rcases S.v1.lt_or_eq with h1 | h1
      · left_of (mul_pos S.a (sub_pos.2 h1))
      · right; constructor
        · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; ring
        · refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of Z
    · left_of T
  have s31 : Side N ![-1, 0, 0] ![0, -1, 1] 3 1 := by
    have Y : 0 < N.u + (N.a - 1) * N.v := add_pos_of_pos_of_nonneg S.u (mul_nonneg a' S.v.le)
    have T : 0 < N.u * (1 - N.c₂) + (N.a - 1) * N.c₃ :=
      add_pos_of_pos_of_nonneg (mul_pos S.u (by linarith [S.sum, S.c₁, S.c₃])) (mul_nonneg a' S.c₃.le)
    intro j j1 j2
    fin_cases j
    · left_of S.u
    · exact absurd rfl j2
    · left_of au
    · exact absurd rfl j1
    · left_of Y
    · left_of (mul_pos S.u q')
    · left_of T
  have s10 : Side N ![-1, 0, 0] ![0, -1, 1] 1 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of one_pos
    · left_of S.u
    · left_of S.v
    · tilt_of pq
    · left_of S.c₃
  intro i
  fin_cases i
  exacts [s04, s43, s31, s10]

/-- The outline `J`, `K`, `Y`, `I` at the view `J`, for `v ≥ 1`. -/
theorem outline_J (S : Chain N) : ∀ i : Fin 4, Side N ![0, 1, 0] ![-1, 0, -1] (![1, 2, 4, 0] i) (![1, 2, 4, 0] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have u' := sub_pos.2 S.u1
  have p' := sub_pos.2 S.p1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have s12 : Side N ![0, 1, 0] ![-1, 0, -1] 1 2 := by
    intro j j1 j2
    fin_cases j
    · left_of one_pos
    · exact absurd rfl j1
    · exact absurd rfl j2
    · tilt_of au
    · left_of S.b
    · left_of S.p
    · left_of S.c₁
  have s24 : Side N ![0, 1, 0] ![-1, 0, -1] 2 4 := by
    have Z : 0 < (N.v - 1) * N.p + N.b := add_pos_of_nonneg_of_pos (mul_nonneg v' S.p.le) S.b
    have T : 0 < (N.v - 1) * N.c₁ + N.b * (1 - N.c₃) :=
      add_pos_of_nonneg_of_pos (mul_nonneg v' S.c₁.le) (mul_pos S.b (by linarith [S.sum, S.c₁, S.c₂]))
    intro j j1 j2
    fin_cases j
    · left_of bv
    · left_of S.b
    · exact absurd rfl j1
    · left_of (mul_pos S.b u')
    · exact absurd rfl j2
    · left_of Z
    · left_of T
  have s40 : Side N ![0, 1, 0] ![-1, 0, -1] 4 0 := by
    have K : 0 < N.v - (1 - N.b) := by linarith
    have X : 0 < N.v - (1 - N.b) * N.u := by
      have := mul_lt_mul_of_pos_left S.u1 b'
      linarith
    have T : 0 < N.v * (1 - N.c₁) - (1 - N.b) * N.c₃ := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₃ < 1 - N.c₁ by linarith [S.sum, S.c₂]) b'
      have h2 := mul_le_mul_of_nonneg_right (show 1 - N.b ≤ N.v by linarith) (show 0 ≤ 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
      linarith
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of S.v
    · left_of K
    · left_of X
    · exact absurd rfl j1
    · left_of (mul_pos S.v p')
    · left_of T
  have s01 : Side N ![0, 1, 0] ![-1, 0, -1] 0 1 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of one_pos
    · left_of S.u
    · left_of S.v
    · tilt_of pq
    · left_of S.c₃
  intro i
  fin_cases i
  exacts [s12, s24, s40, s01]

/-! ## The turns -/

/-- The turns of `I`, `K`, `X`, `Z` at `X - Z`, at `I - Z`, at `I - K` and at `X - K`. Here `a (1 - p) + u q < q` is used. -/
theorem turns_IKXZ (nU : N.a * (1 - N.p) + N.u * N.q < N.q) :
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![-N.p, N.a - N.q, N.u]) ∧
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![1 - N.p, -N.q, 0]) ∧
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![0, N.a, N.u - 1]) := by
  have d : 0 ≤ N.q * (1 - N.u) - N.a * (1 - N.p) := by linarith
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · turn_of d
    · turn_zero
    · turn_zero
    · turn_of d
  · fin_cases i
    · turn_of d
    · turn_of d
    · turn_zero
    · turn_zero
  · fin_cases i
    · turn_zero
    · turn_zero
    · turn_of d
    · turn_of d

/-- The turns of `I`, `Y`, `X`, `J` at `Y - I` and at `Y - X`. -/
theorem turns_IYXJ (S : Chain N) :
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 3, 1] i)) (N.e (![0, 4, 3, 1] (i + 1))) (N.e (![0, 4, 3, 1] (i + 2)))
      ![N.b - 1, 0, N.v]) ∧
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 3, 1] i)) (N.e (![0, 4, 3, 1] (i + 1))) (N.e (![0, 4, 3, 1] (i + 2)))
      ![N.b, -N.a, N.v - N.u]) := by
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have b' := sub_pos.2 S.b1
  have u' := sub_pos.2 S.u1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have A : 0 ≤ (1 - N.b) * (N.a * N.v + N.u - N.v) + N.b * N.v * (N.a - 1) := by
    have h1 : 0 ≤ N.a * N.v + N.u - N.v := by
      have := mul_nonneg a' S.v.le
      linarith [S.u]
    exact add_nonneg (mul_nonneg b'.le h1) (mul_nonneg (mul_pos S.b S.v).le a')
  have B : 0 ≤ N.u * (1 - N.b) + (N.a - 1) * N.v := add_nonneg (mul_pos S.u b').le (mul_nonneg a' S.v.le)
  have C : 0 ≤ N.v * (N.a - 1) + N.u * (1 - N.b) := add_nonneg (mul_nonneg S.v.le a') (mul_pos S.u b').le
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · turn_zero
    · turn_of A
    · turn_of B
    · turn_zero
  · fin_cases i
    · turn_zero
    · turn_zero
    · turn_of B
    · turn_of C

/-- The turns of `J`, `K`, `Y`, `I` at `Y - I`. -/
theorem turns_JKYI (S : Chain N) : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 0] i)) (N.e (![1, 2, 4, 0] (i + 1)))
    (N.e (![1, 2, 4, 0] (i + 2))) ![N.b - 1, 0, N.v] := by
  have A : 0 ≤ (N.v - 1) * (1 - N.b) + N.b * N.v :=
    add_nonneg (mul_nonneg (sub_nonneg.2 S.v1) (sub_pos.2 S.b1).le) (mul_pos S.b S.v).le
  have B : 0 ≤ N.b - 1 + N.v := by linarith [S.bv]
  intro i
  fin_cases i
  · turn_of A
  · turn_zero
  · turn_zero
  · turn_of B

/-! ## Six rows -/

/-- One row of a solid that is not locally Rupert. -/
private theorem inner_nonneg_of_row' {n : ℕ} (x : Fin n → ℝ³) (A : ℝ³ ≃ₗ[ℝ] ℝ³)
    (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i))) {w z : ℝ³} (h : IsRow x w z) : 0 ≤ ⟪A w, A z⟫ :=
  (sumsOfRowsAreNonnegative n x w z A hL).1 ⟨1, ![w], ![z], fun j => by fin_cases j; exact h, fun s t => by simp⟩

/-- **Six rows.** In the chain case with `a (1 - p) + u q < q`, let `α ≥ 0` and `β > 0` with `α (v - 1) ≤ β b` and
`α u (1 - q) ≤ β p (a - 1)`, and suppose
`β (1 - b) ((1 - u) a p v - (v - u (1 - b)) (a - (1 - u) q)) < α u (b + v - 1) a v`. Then the solid is locally Rupert. The tip is not used
in the conditions. -/
theorem chain_six_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (nU : N.a * (1 - N.p) + N.u * N.q < N.q)
    (α β : ℝ) (α0 : 0 ≤ α) (β0 : 0 < β) (hY : α * (N.v - 1) ≤ β * N.b) (hJ : α * N.u * (1 - N.q) ≤ β * N.p * (N.a - 1))
    (h : β * (1 - N.b) * ((1 - N.u) * N.a * N.p * N.v - (N.v - N.u * (1 - N.b)) * (N.a - (1 - N.u) * N.q)) <
      α * N.u * (N.b + N.v - 1) * N.a * N.v)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have u' := sub_pos.2 S.u1
  have b' := sub_pos.2 S.b1
  have aq : 0 < N.a - N.q := by linarith [S.a1, S.q1]
  have aq' : 0 < N.a - (1 - N.u) * N.q := by
    have := mul_pos S.q S.u
    linarith
  obtain ⟨T0, T1, T3⟩ := turns_IKXZ nU
  obtain ⟨V0, V1⟩ := turns_IYXJ S
  have R0 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![0, 0, -1]) ⟨2, by simp⟩ ![0, 2, 3, 5] (by decide)
    (by decide) (outline_minusK S) T0 zero_le_one
  have R1 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![0, 0, -1]) ⟨2, by simp⟩ ![0, 2, 3, 5] (by decide)
    (by decide) (outline_minusK S) T1 zero_le_one
  have R2 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![0, 1, 0]) ⟨1, by simp⟩ ![1, 2, 4, 0] (by decide)
    (by decide) (outline_J S) (turns_JKYI S) zero_le_one
  have R3 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![-1, 0, 0]) ⟨0, by simp⟩ ![0, 4, 3, 1] (by decide)
    (by decide) (outline_minusI S) V0 zero_le_one
  have R4 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![-1, 0, 0]) ⟨0, by simp⟩ ![0, 4, 3, 1] (by decide)
    (by decide) (outline_minusI S) V1 zero_le_one
  have R5 := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![-α, 0, -β]) ⟨2, by simpa using β0.ne'⟩ ![0, 2, 3, 5]
    (by decide) (by decide) (outline_JXZ S α β α0 β0 hY hJ) T3 zero_le_one
  by_contra hL
  have vecP : ∀ x y z : ℝ, A (vec P ![x, y, z]) = x • A (P 0) + y • A (P 1) + z • A (P 2) := by
    intro x y z
    simp [vec]
  have nz : A (P 0) ≠ 0 := by
    refine A.map_eq_zero_iff.not.2 fun h => hD ?_
    simp [det3, h]
  have i0 := inner_nonneg_of_row' (pt N P) A hL R0
  have i1 := inner_nonneg_of_row' (pt N P) A hL R1
  have i2 := inner_nonneg_of_row' (pt N P) A hL R2
  have i3 := inner_nonneg_of_row' (pt N P) A hL R3
  have i4 := inner_nonneg_of_row' (pt N P) A hL R4
  have i5 := inner_nonneg_of_row' (pt N P) A hL R5
  simp only [one_smul, vecP] at i0 i1 i2 i3 i4 i5
  have ii : 0 < ⟪A (P 0), A (P 0)⟫ := real_inner_self_pos.2 nz
  have kk := real_inner_self_nonneg (x := A (P 2))
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (A (P 0)) (A (P 1)), real_inner_comm (A (P 0)) (A (P 2)),
    real_inner_comm (A (P 1)) (A (P 2))] at i0 i1 i2 i3 i4 i5
  set II := ⟪A (P 0), A (P 0)⟫
  set KK := ⟪A (P 2), A (P 2)⟫
  set IJ := ⟪A (P 0), A (P 1)⟫
  set IK := ⟪A (P 0), A (P 2)⟫
  set JK := ⟪A (P 1), A (P 2)⟫
  -- `I · K` is not negative
  have be : 0 ≤ IK := by
    have e : N.q * N.u * KK ≤ (N.q - N.a * (1 - N.p)) * IK := by
      have h0 := mul_le_mul_of_nonneg_left (show 0 ≤ N.p * IK - (N.a - N.q) * JK - N.u * KK by linarith) S.q.le
      have h1 := mul_le_mul_of_nonneg_left (show 0 ≤ N.q * JK - (1 - N.p) * IK by linarith) aq.le
      linarith
    have : 0 ≤ (N.q - N.a * (1 - N.p)) * IK := le_trans (mul_nonneg (mul_pos S.q S.u).le kk) e
    have q0 : 0 < N.q - N.a * (1 - N.p) := by
      have := mul_pos S.u S.q
      linarith
    exact nonneg_of_mul_nonneg_right this q0
  obtain ⟨W, hW⟩ : ∃ W, W = N.a * N.v * N.u * α + β * (1 - N.b) * (N.a - (1 - N.u) * N.q) := ⟨_, rfl⟩
  have W0 : 0 < W := hW ▸ add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos (mul_pos S.a S.v) S.u).le α0)
    (mul_pos (mul_pos β0 b') aq')
  -- `I · J` from above
  have al : W * IJ ≤ N.v * (1 - N.u) * (α * N.u + β * N.p) * IK := by
    have h5 := mul_le_mul_of_nonneg_left
      (show 0 ≤ α * ((1 - N.u) * IK - N.a * IJ) + β * ((1 - N.u) * KK - N.a * JK) by linarith) (mul_pos S.u S.v).le
    have h0 := mul_le_mul_of_nonneg_left (show 0 ≤ N.p * IK - (N.a - N.q) * JK - N.u * KK by linarith)
      (mul_pos (mul_pos β0 u') S.v).le
    have h2 := mul_le_mul_of_nonneg_left (show 0 ≤ N.v * JK - (1 - N.b) * IJ by linarith) (mul_pos β0 aq').le
    rw [hW]
    linarith
  obtain ⟨C, hC⟩ : ∃ C, C = N.a * N.v * (1 - N.u) * (α * N.u + β * N.p) + (N.u - N.v) * W := ⟨_, rfl⟩
  have bi : W * (N.b * II) ≤ C * IK := by
    have h4 := mul_le_mul_of_nonneg_left (show N.b * II ≤ N.a * IJ + (N.u - N.v) * IK by linarith) W0.le
    have h1 := mul_le_mul_of_nonneg_left al S.a.le
    rw [hC]
    linarith
  have pos : 0 < W * (N.b * II) := mul_pos W0 (mul_pos S.b ii)
  have C0 : 0 < C := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) be
    linarith
  have neg : C * (1 - N.b) - N.v * N.b * W < 0 := by
    have e : C * (1 - N.b) - N.v * N.b * W =
        β * (1 - N.b) * ((1 - N.u) * N.a * N.p * N.v - (N.v - N.u * (1 - N.b)) * (N.a - (1 - N.u) * N.q)) -
          α * N.u * (N.b + N.v - 1) * N.a * N.v := by
      rw [hC, hW]; ring
    rw [e]
    exact sub_neg.2 h
  have h3 := mul_le_mul_of_nonneg_left (show N.v * IK ≤ (1 - N.b) * II by linarith) C0.le
  have h6 := mul_le_mul_of_nonneg_left bi S.v.le
  have h7 := mul_neg_of_neg_of_pos neg ii
  linarith

/-! ## The common line of `IYZ` and `KXY` -/

/-- **A box of low tips.** With `X = b ((1 - p) a v - (1 - b) (1 - u) q)`, `Y = a q (b + v - 1)`, `Z = v ((1 - u) q b + (1 - p) a (v - 1))`
and `d = 1 - c₁ - c₂ - c₃`: if `X > 0`, `c₂ (X + Z - Y) < d Y`, `d X + c₁ (X + Z - Y) > 0` and `d Z + c₃ (X + Z - Y) > 0`, then the solid
is locally Rupert. This is `star_minusK` at the view `(X, -Y, Z) / Y`. -/
theorem chain_common_line (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (X Y Z : ℝ)
    (hX : X = N.b * ((1 - N.p) * N.a * N.v - (1 - N.b) * (1 - N.u) * N.q)) (hY : Y = N.a * N.q * (N.b + N.v - 1))
    (hZ : Z = N.v * ((1 - N.u) * N.q * N.b + (1 - N.p) * N.a * (N.v - 1))) (X0 : 0 < X)
    (h2 : N.c₂ * (X + Z - Y) < (1 - N.c₁ - N.c₂ - N.c₃) * Y)
    (h1 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * X + N.c₁ * (X + Z - Y))
    (h3 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * Z + N.c₃ * (X + Z - Y))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have a0 := S.a
  have q0 := S.q
  have b0 := S.b
  have v0 := S.v
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have Y0 : 0 < Y := hY ▸ mul_pos (mul_pos a0 q0) bv
  have Z0 : 0 < Z := by
    rw [hZ]
    exact mul_pos v0 (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (sub_pos.2 S.u1) q0) b0)
      (mul_nonneg (mul_nonneg (sub_pos.2 S.p1).le a0.le) (sub_nonneg.2 S.v1)))
  have KXY : N.p * N.a * (1 - N.v) + N.q * N.b * (1 - N.u) < N.a * N.b := by
    have h4 : N.p * N.a * (1 - N.v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos S.p a0).le (sub_nonpos.2 S.v1)
    have h5 : N.q * (1 - N.u) < N.a := by
      have := mul_pos q0 S.u
      linarith [S.q1, S.a1]
    have h6 := mul_lt_mul_of_pos_right h5 b0
    linarith
  refine star_minusK hD S.toBase S.a1 S.b1 S.IYZ KXY (X / Y) (Z / Y) (div_pos X0 Y0) (div_pos Z0 Y0) ?_ ?_ (Or.inl ⟨?_, ?_, ?_⟩) A
  · have := Y0.ne'
    field_simp
    rw [hX, hY, hZ]; ring
  · have := Y0.ne'
    field_simp
    rw [hX, hY, hZ]; ring
  · have e : N.c₂ * (X / Y + Z / Y - 1) = N.c₂ * (X + Z - Y) / Y := by
      have := Y0.ne'
      field_simp
    rw [e, div_lt_iff₀ Y0]
    exact h2
  · have e : (1 - N.c₁ - N.c₂ - N.c₃) * (X / Y) + N.c₁ * (X / Y + Z / Y - 1) =
        ((1 - N.c₁ - N.c₂ - N.c₃) * X + N.c₁ * (X + Z - Y)) / Y := by
      have := Y0.ne'
      field_simp
    rw [e]
    exact div_pos h1 Y0
  · have e : (1 - N.c₁ - N.c₂ - N.c₃) * (Z / Y) + N.c₃ * (X / Y + Z / Y - 1) =
        ((1 - N.c₁ - N.c₂ - N.c₃) * Z + N.c₃ * (X + Z - Y)) / Y := by
      have := Y0.ne'
      field_simp
    rw [e]
    exact div_pos h3 Y0

/-! ## Two views for a low tip -/

/-- **Two views for a low tip.** In the chain case with `a (1 - p) + u q < q`, the inequality
`q u c₁ + (q - a (1 - p)) c₃ < u (1 - p) (1 - c₂)` gives a locally Rupert solid. The two views are `T - J`, with the outline `I`, `Y`, `K`,
`T`, and `(0, -1, (1 - c₁ - c₃) / c₂)`, with the outline `I`, `Z`, `X`, `K`. The inequality of the piece `b` is not used: where it holds,
`chainRow_b` applies, and this is part of the statement about the points. -/
theorem chain_low_tip (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Chain N) (nU : N.a * (1 - N.p) + N.u * N.q < N.q)
    (nb : N.c₂ * (N.v - N.u * (1 - N.b)) ≤ N.a * (1 - N.b) * (1 - N.c₁ - N.c₃))
    (h : N.q * N.u * N.c₁ + (N.q - N.a * (1 - N.p)) * N.c₃ < N.u * (1 - N.p) * (1 - N.c₂))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have a0 := S.a
  have u0 := S.u
  have b' := sub_pos.2 S.b1
  have u' := sub_pos.2 S.u1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have v' : 0 ≤ N.v - 1 := sub_nonneg.2 S.v1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c2' : 0 < 1 - N.c₂ := by linarith [S.sum, S.c₁, S.c₃]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  have qa : 0 < N.q - N.a * (1 - N.p) := by
    have := mul_pos S.u S.q
    linarith
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have := mul_lt_mul_of_pos_left S.u1 b'
    linarith [S.b, S.v1]
  obtain ⟨k, hk⟩ : ∃ k, N.c₂ * k = 1 - N.c₁ - N.c₃ := ⟨(1 - N.c₁ - N.c₃) / N.c₂, mul_div_cancel₀ _ S.c₂.ne'⟩
  have k0 : 0 < k := pos_of_mul_pos_right (hk ▸ c13) S.c₂.le
  have k1 : 0 < k - 1 := by
    have : N.c₂ * 1 < N.c₂ * k := by linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
  have K0 : N.v - N.u * (1 - N.b) ≤ N.a * (1 - N.b) * k := by
    have : N.c₂ * (N.v - N.u * (1 - N.b)) ≤ N.c₂ * (N.a * (1 - N.b) * k) := by
      have e := congrArg (N.a * (1 - N.b) * ·) hk
      linarith
    exact le_of_mul_le_mul_left this S.c₂
  have hk2 : 0 < k * N.q * (1 - N.b) - N.v * (1 - N.p) := by
    have : N.a * (N.v * (1 - N.p)) < N.a * (k * N.q * (1 - N.b)) := by
      have := mul_le_mul_of_nonneg_left K0 S.q.le
      linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.a.le)
  have M : 0 < N.a * N.p + N.b * N.q - N.a * N.b := by
    have := mul_pos S.b qa
    have := mul_pos (mul_pos S.a S.p) b'
    linarith
  have hk3 : 0 < k * (N.a * N.p + N.b * N.q - N.a * N.b) - (N.b * N.u + N.p * N.v - N.p * N.u) := by
    have : N.a * (1 - N.b) * (N.b * N.u + N.p * N.v - N.p * N.u) <
        N.a * (1 - N.b) * (k * (N.a * N.p + N.b * N.q - N.a * N.b)) := by
      have h1 := mul_le_mul_of_nonneg_right K0 M.le
      have := mul_pos S.b (sub_pos.2 S.IYZ)
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this (mul_pos a0 b').le)
  have kq : 0 < k * N.q + N.p - 1 := by
    have := mul_pos k1 S.q
    linarith
  have ha' : 0 < N.a * k + N.u - 1 := by
    have := mul_nonneg k0.le a'
    linarith
  have ha : 0 < N.a * k - k + N.u := by
    have := mul_nonneg k0.le a'
    linarith
  -- the tip is low
  have low13 : N.q * (N.c₁ + N.c₃) < (1 - N.p) * (1 - N.c₂) := by
    have : N.u * (N.q * (N.c₁ + N.c₃)) < N.u * ((1 - N.p) * (1 - N.c₂)) := by
      have h1 : N.u * N.q ≤ N.q - N.a * (1 - N.p) := by linarith
      have := mul_le_mul_of_nonneg_right h1 S.c₃.le
      linarith
    exact lt_of_mul_lt_mul_left this S.u.le
  have lowv : N.q * (N.c₁ * N.v + N.c₃ * (1 - N.b)) < (1 - N.p) * (1 - N.c₂) * N.v := by
    have h1 : 1 - N.b ≤ N.v := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos S.q S.c₃).le
    have h3 := mul_lt_mul_of_pos_right low13 S.v
    linarith
  have lowX : N.a * (N.c₁ * N.v + N.c₃ * (1 - N.b)) < (1 - N.c₂) * (N.v - N.u * (1 - N.b)) := by
    have : N.q * (N.a * (N.c₁ * N.v + N.c₃ * (1 - N.b))) < N.q * ((1 - N.c₂) * (N.v - N.u * (1 - N.b))) := by
      have h1 := mul_lt_mul_of_pos_left lowv S.a
      have h2 : N.a * (1 - N.p) * N.v ≤ N.q * (N.v - N.u * (1 - N.b)) := by linarith [S.IYZ]
      have h3 := mul_le_mul_of_nonneg_left h2 c2'.le
      linarith
    exact lt_of_mul_lt_mul_left this S.q.le
  have lowI : N.a * (N.c₁ + N.c₃) < (1 - N.u) * (1 - N.c₂) := by
    have : N.q * (N.a * (N.c₁ + N.c₃)) < N.q * ((1 - N.u) * (1 - N.c₂)) := by
      have h1 := mul_lt_mul_of_pos_left low13 S.a
      have h2 : N.a * (1 - N.p) ≤ N.q * (1 - N.u) := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 c2'.le
      linarith
    exact lt_of_mul_lt_mul_left this S.q.le
  -- the outline `I`, `Z`, `X`, `K` at `(0, -1, k)`
  have side : ∀ i : Fin 4, Side N ![0, -1, k] ![1, 0, 0] (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
    have T06 : 0 < k * N.q * (1 - N.c₁) - (1 - N.p) * (N.c₂ * k + N.c₃) := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₂ + N.c₃ < 1 - N.c₁ by linarith [S.sum]) (mul_pos k0 S.q)
      have h2 := mul_nonneg (mul_nonneg S.c₂.le k0.le) pq.le
      have h3 := mul_pos S.c₃ kq
      linarith
    have X : 0 < N.a * k * N.p - N.a * k + k * N.q + N.p * N.u - N.u := by
      have : 0 < N.q * (1 - N.b) * (k * (N.q - N.a * (1 - N.p)) - N.u * (1 - N.p)) := by
        have h1 := mul_pos hk2 qa
        have h2 := mul_le_mul_of_nonneg_left S.IYZ.le p'.le
        linarith
      have := pos_of_mul_pos_right this (mul_pos S.q b').le
      linarith
    have s05 : Side N ![0, -1, k] ![1, 0, 0] 0 5 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of (mul_pos k0 pq)
      · left_of kq
      · left_of X
      · left_of (show 0 < k * N.q * (1 - N.b) - N.v * (1 - N.p) from hk2)
      · exact absurd rfl j2
      · left_of T06
    have s53 : Side N ![0, -1, k] ![1, 0, 0] 5 3 := by
      have Y : 0 < -(N.a * N.b * k) + N.a * k * N.p + N.b * k * N.q - N.b * N.u + N.p * N.u - N.p * N.v := by linarith
      have T : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * k * N.p + N.p * N.u) + N.c₁ * (N.a * k * N.p - N.a * k + k * N.q + N.p * N.u - N.u) +
          N.c₂ * (N.p * (N.a * k - k + N.u)) + N.c₃ * (N.p * (N.a * k + N.u - 1)) :=
        add_pos (add_pos (add_pos (mul_pos s0 (add_pos (mul_pos (mul_pos S.a k0) S.p) (mul_pos S.p S.u))) (mul_pos S.c₁ X))
          (mul_pos S.c₂ (mul_pos S.p ha))) (mul_pos S.c₃ (mul_pos S.p ha'))
      intro j j1 j2
      fin_cases j
      · left_of X
      · left_of (mul_pos S.p ha)
      · left_of (mul_pos S.p ha')
      · exact absurd rfl j2
      · left_of Y
      · exact absurd rfl j1
      · left_of T
    have s32 : Side N ![0, -1, k] ![1, 0, 0] 3 2 := by
      intro j j1 j2
      fin_cases j
      · left_of ha'
      · tilt_of au
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of (mul_pos S.b ha')
      · left_of (mul_pos S.p ha')
      · left_of (mul_pos S.c₁ ha')
    have s20 : Side N ![0, -1, k] ![1, 0, 0] 2 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of k1
      · exact absurd rfl j1
      · left_of ha'
      · left_of bv
      · left_of kq
      · refine Or.inr ⟨?_, lt_of_lt_of_eq S.c₂ (by sidecalc)⟩
        have z : N.c₁ + N.c₂ * k + N.c₃ - 1 = 0 := by linarith
        refine Eq.trans ?_ z
        sidecalc
    intro i
    fin_cases i
    exacts [s05, s53, s32, s20]
  -- the outline `I`, `Y`, `K`, `T` at `T - J`
  have side' : ∀ i : Fin 4, Side N ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] (![0, 4, 2, 6] i) (![0, 4, 2, 6] (i + 1)) := by
    have J : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.v + N.b - 1) :=
      add_pos (mul_pos S.v s0) (mul_pos S.c₃ (by linarith))
    have s04 : Side N ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] 0 4 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of J
      · left_of (mul_pos c2' bv)
      · left_of (show 0 < (1 - N.c₂) * (N.v - N.u * (1 - N.b)) - N.a * (N.c₁ * N.v + N.c₃ * (1 - N.b)) by linarith)
      · exact absurd rfl j2
      · have Z : 0 < (1 - N.p) * (1 - N.c₂) * N.v - N.q * (N.c₁ * N.v + N.c₃ * (1 - N.b)) := by linarith
        left_of Z
      · left_of J
    have s42 : Side N ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] 4 2 := by
      have Jt : 0 < N.b * (1 - N.c₂ - N.c₃) + N.c₁ * (N.v - 1) :=
        add_pos_of_pos_of_nonneg (mul_pos S.b (by linarith [S.sum, S.c₁])) (mul_nonneg S.c₁.le v')
      have X : 0 < N.b * ((1 - N.c₂) * (1 - N.u) - N.a * N.c₃) + N.a * N.c₁ * (N.v - 1) := by
        have h1 : 0 < (1 - N.c₂) * (1 - N.u) - N.a * N.c₃ := by
          have := mul_pos S.a S.c₁
          linarith
        exact add_pos_of_pos_of_nonneg (mul_pos S.b h1) (mul_nonneg (mul_pos S.a S.c₁).le v')
      have Z : 0 < (1 - N.c₂) * (N.b + N.p * (N.v - 1)) - N.q * N.b * N.c₃ + N.q * N.c₁ * (N.v - 1) := by
        have h1 := mul_lt_mul_of_pos_left (show N.c₃ < 1 - N.c₂ by linarith [S.sum, S.c₁]) (mul_pos S.q S.b)
        have h2 := mul_le_mul_of_nonneg_right S.q1.le (mul_pos S.b c2').le
        have h3 := mul_nonneg (mul_nonneg c2'.le S.p.le) v'
        have h4 := mul_nonneg (mul_nonneg S.q.le S.c₁.le) v'
        linarith
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos c2' bv)
      · left_of Jt
      · exact absurd rfl j2
      · left_of X
      · exact absurd rfl j1
      · left_of Z
      · left_of Jt
    have s26 : Side N ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] 2 6 := by
      have Z : 0 < N.p * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (N.p + N.q - 1) :=
        add_pos (mul_pos S.p s0) (mul_pos S.c₁ pq)
      have Y : 0 < N.b * (1 - N.c₂ - N.c₃) + N.c₁ * (N.v - 1) :=
        add_pos_of_pos_of_nonneg (mul_pos S.b (by linarith [S.sum, S.c₁])) (mul_nonneg S.c₁.le v')
      intro j j1 j2
      fin_cases j
      · left_of s0
      · refine Or.inr ⟨by sidecalc, lt_of_lt_of_eq (show 0 < 1 - N.c₂ - N.c₃ by linarith [S.sum, S.c₁]) (by sidecalc)⟩
      · exact absurd rfl j1
      · left_of (mul_pos S.c₁ au)
      · left_of Y
      · left_of Z
      · exact absurd rfl j2
    have s60 : Side N ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] 6 0 := by
      have X : 0 < N.c₃ * (N.a + N.u - 1) + N.u * (1 - N.c₁ - N.c₂ - N.c₃) :=
        add_pos (mul_pos S.c₃ au) (mul_pos S.u s0)
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · refine Or.inr ⟨by sidecalc, lt_of_lt_of_eq S.c₃ (by sidecalc)⟩
      · left_of s0
      · left_of X
      · left_of J
      · left_of (mul_pos S.c₃ pq)
      · exact absurd rfl j1
    intro i
    fin_cases i
    exacts [s04, s42, s26, s60]
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2))) ![0, -1, k] := by
    have X : 0 ≤ k * (N.q - N.a * (1 - N.p)) - N.u * (1 - N.p) := by
      have : 0 < N.q * (1 - N.b) * (k * (N.q - N.a * (1 - N.p)) - N.u * (1 - N.p)) := by
        have h1 := mul_pos hk2 qa
        have h2 := mul_le_mul_of_nonneg_left S.IYZ.le p'.le
        linarith
      exact (pos_of_mul_pos_right this (mul_pos S.q b').le).le
    have Y : 0 ≤ N.p * (N.a * k - 1 + N.u) := mul_nonneg S.p.le (by linarith)
    intro i
    fin_cases i
    · turn_of X
    · turn_of Y
    · turn_of (show 0 ≤ N.a * k - 1 + N.u by linarith)
    · turn_of (show 0 ≤ k * N.q - (1 - N.p) by linarith)
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2)))
      ![N.c₁, N.c₂ - 1, N.c₃] < 0 := by
    have t0 : 0 < N.u * (1 - N.p) * (1 - N.c₂) - N.q * N.u * N.c₁ - (N.q - N.a * (1 - N.p)) * N.c₃ := by linarith
    have t1 : 0 < N.p * (1 - N.u) * (1 - N.c₂) - (N.a - N.q * (1 - N.u)) * N.c₁ - N.p * N.a * N.c₃ := by
      have h1 : N.a - N.q * (1 - N.u) ≤ N.p * N.a := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 S.c₁.le
      have h3 := mul_lt_mul_of_pos_left lowI S.p
      linarith
    have t2 : 0 < (1 - N.u) * (1 - N.c₂) - N.a * (N.c₁ + N.c₃) := by linarith
    have t3 : 0 < (1 - N.p) * (1 - N.c₂) - N.q * (N.c₁ + N.c₃) := by linarith
    intro i
    fin_cases i
    · neg_of t0
    · neg_of t1
    · neg_of t2
    · neg_of t3
  have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 2, 6] i)) (N.e (![0, 4, 2, 6] (i + 1))) (N.e (![0, 4, 2, 6] (i + 2))) ![0, -1, k] := by
    intro i
    fin_cases i
    · turn_of bv.le
    · have f : N.b * (1 - N.c₃ - N.c₂ * k) + (N.v - 1) * N.c₁ = N.c₁ * (N.b + N.v - 1) := by
        have g : N.c₂ * k = 1 - N.c₁ - N.c₃ := hk
        rw [g]; ring
      refine le_of_le_of_eq (mul_pos S.c₁ bv).le (f.symm.trans ?_)
      sidecalc
    · have f : 1 - N.c₁ - N.c₃ - N.c₂ * k = 0 := by linarith
      refine le_of_eq (f.symm.trans ?_)
      sidecalc
    · have f : N.v - N.c₁ * N.v - N.c₃ + N.b * N.c₃ - (1 - N.b) * (N.c₂ * k) = (1 - N.c₁) * (N.b + N.v - 1) := by
        rw [hk]; ring
      refine le_of_le_of_eq (mul_pos (show 0 < 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃]) bv).le (f.symm.trans ?_)
      sidecalc
  exact two_views_tilt hD ![0, -1, k] ![N.c₁, N.c₂ - 1, N.c₃] ![1, 0, 0] ![1, 0, 0] ⟨1, by simp⟩ ⟨1, by
    have : N.c₂ - 1 ≠ 0 := by linarith
    simpa using this⟩ ![0, 5, 3, 2] ![0, 4, 2, 6] (by decide) (by decide) (by decide) (by decide) side side' pos neg pos' A

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar MinimalityExtra.TwoRowChain

/-! ## The theorems about the points -/

private theorem chain_points (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

/-- The first five of the eight conditions: the failures of the four pieces of `MinimalityExtra/TwoRowChain.lean` and of the theorem on
chains of large coefficients. -/
private theorem chain_five :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    a * (1 - p) + u * q < q ∧
    c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃) ∧
    c₁ * (a - q * (1 - u)) ≤ (1 - c₂ - c₃) * ((1 - u) * p) ∧
    (p * (a - 1) * (v - 1) ≤ u * b * (1 - q) ∨
      p * (a - 1) * (v - 1) * a * v * (1 - p) ≤ u * b * (1 - q) * ((1 - u) * q * (1 - b)) ∨
      p * (a - 1) * (v - 1) * a * c₃ ≤ u * b * (1 - q) * ((1 - u) * (1 - c₁ - c₂))) ∧
    (a * (b + v - p) ≤ q * (b + v - u) ∨
      (u * b * (1 - q) ≤ p * (a - 1) * (v - 1) ∧ b * (u * (1 - c₂) + (a - 1) * c₃) < c₁ * ((a - 1) * (v - 1))) ∨
      c₂ * (p * (a + u - 1) * (b + v - 1)) ≤ ((1 - c₁ - c₃) * a - (1 - u) * c₂) * (u * b * (1 - q) - p * (a - 1) * (v - 1))) := by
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

/-- Without `a (1 - p) + u q < q` the solid is locally Rupert. -/
private theorem nU_of (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) (hP : LinearIndependent ℝ P)
    (a1 : 1 ≤ a) (v1 : 1 ≤ v) (u0 : 0 < u) (u1 : u < 1) (b0 : 0 < b) (b1 : b < 1) (p0 : 0 < p) (p1 : p < 1) (q0 : 0 < q)
    (q1 : q < 1) (IYZ : a * v * (1 - p) + u * q * (1 - b) < v * q) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃) (csum : c₁ + c₂ + c₃ < 1)
    (hN : ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2])) :
    a * (1 - p) + u * q < q :=
  (chain_five P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0
    b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN).1

/-- **A low tip in a chain.** With the notation and the hypotheses on the numbers of
  `SixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert`: if
`q u c₁ + (q - a (1 - p)) c₃ < u (1 - p) (1 - c₂)`, then the solid is locally Rupert, for all lengths and angles. For instance at
`a, u = 6/5, 1/2`, `b, v = 9/10, 7/5`, `p, q = 7/10, 4/5`, `c₁, c₂, c₃ = 1/10, 1/10, 1/5`.

Why: The two views are `T - J`, with the outline `I`, `Y`, `K`, `T`, and a view in the plane `T I K`, with the outline `I`, `Z`, `X`,
  `K`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainLowTipPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    q * u * c₁ + (q - a * (1 - p)) * c₃ < u * (1 - p) * (1 - c₂) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h
  by_contra hN
  have F5 := chain_five P a u b v p q c₁ c₂ c₃ hP
    a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  rw [chain_points] at hN
  exact hN (chain_low_tip (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) F5.1 F5.2.1 h _)

theorem sixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert :
  SixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ α β hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum α0 β0 hY hJ h
  by_contra hN
  have nU := nU_of P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  rw [chain_points] at hN
  exact hN (chain_six_rows (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) nU α β α0 β0 hY hJ h _)

/-- **A box of low tips in a chain.** With the notation and the hypotheses on the numbers of
  `SixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert`, and with
`X = b ((1 - p) a v - (1 - b) (1 - u) q)`, `Y = a q (b + v - 1)`, `Z = v ((1 - u) q b + (1 - p) a (v - 1))` and `d = 1 - c₁ - c₂ - c₃`: if
`X > 0`, `c₂ (X + Z - Y) < d Y`, `d X + c₁ (X + Z - Y) > 0` and `d Z + c₃ (X + Z - Y) > 0`, then the solid is locally Rupert. For instance
at `a, u = 3/2, 2/5`, `b, v = 7/10, 2`, `p, q = 9/10, 1/5`, `c₁, c₂, c₃ = 1/10, 1/20, 1/10`.

Why: The two views are `-K`, with the outline `I`, `K`, `X`, `Z`, and the common line `(X, -Y, Z)` of the faces `I Y Z` and `K X Y`, with
the outline `I`, `T`, `K`, `Y`. -/
theorem sixVerticesAndATipWithTwoLargeInAChainCommonLinePieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ v → 0 < u → u < 1 → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ∀ X Y Z d : ℝ, X = b * ((1 - p) * a * v - (1 - b) * (1 - u) * q) → Y = a * q * (b + v - 1) →
      Z = v * ((1 - u) * q * b + (1 - p) * a * (v - 1)) → d = 1 - c₁ - c₂ - c₃ →
    0 < X → c₂ * (X + Z - Y) < d * Y → 0 < d * X + c₁ * (X + Z - Y) → 0 < d * Z + c₃ * (X + Z - Y) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum X Y Z d hX hY hZ hd h1 h2 h3 h4
  subst hd
  rw [chain_points]
  exact chain_common_line (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (Chain.of a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum) X Y Z hX hY hZ h1 h2 h3 h4 _

theorem sixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyEightConditionsUnlessLocallyRupert :
    SixVerticesAndATipWithTwoLargeCoefficientsInAChainSatisfyEightConditionsUnlessLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  obtain ⟨h1, h2, h3, h4, h5⟩ := chain_five P a u b v p q
    c₁ c₂ c₃ hP a1 v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hN
  refine ⟨h1, h2, h3, h4, h5, ?_, fun α β α0 β0 hY hJ => ?_, fun X Y Z d hX hY hZ hd k1 k2 k3 => ?_⟩
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInAChainLowTipPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 v1 u0
    u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum h)
  · exact le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ α β hP a1 v1
    u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum α0 β0 hY hJ h)
  · exact le_of_not_gt fun k4 => hN (sixVerticesAndATipWithTwoLargeInAChainCommonLinePieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1
    v1 u0 u1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum X Y Z d hX hY hZ hd k1 k2 k3 k4)

/-! ## The examples of the statements -/

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInAChainLowTipPieceIsLocallyRupert P (6/5) (1/2) (9/10) (7/5) (7/10) (4/5) (1/10) (1/10) (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInAChainSixRowPieceIsLocallyRupert P (6/5) (1/2) (3/5) (13/10) (9/10) (1/2) (3/10) (3/10) (3/10) 1 2 hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInAChainCommonLinePieceIsLocallyRupert P (3/2) (2/5) (7/10) (2) (9/10) (1/5) (1/10) (1/20) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ _ _ rfl rfl rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conclusion of the eight conditions is satisfiable within the hypotheses on the numbers. -/
example :
    (11/10 : ℝ) * (1 - (9/10 : ℝ)) + (1/10 : ℝ) * (3/5 : ℝ) < (3/5 : ℝ) ∧
    (3/10 : ℝ) * ((13/10 : ℝ) - (1/10 : ℝ) * (1 - (1/2 : ℝ))) ≤ (11/10 : ℝ) * (1 - (1/2 : ℝ)) * (1 - (1/10 : ℝ) - (1/10 : ℝ)) ∧
    (1/10 : ℝ) * ((11/10 : ℝ) - (3/5 : ℝ) * (1 - (1/10 : ℝ))) ≤ (1 - (3/10 : ℝ) - (1/10 : ℝ)) * ((1 - (1/10 : ℝ)) * (9/10 : ℝ)) ∧
    ((9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) ≤ (1/10 : ℝ) * (1/2 : ℝ) * (1 - (3/5 : ℝ)) ∨
      (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) * (11/10 : ℝ) * (13/10 : ℝ) * (1 - (9/10 : ℝ)) ≤ (1/10 : ℝ) * (1/2 : ℝ) * (1 -
        (3/5 : ℝ)) * ((1 - (1/10 : ℝ)) * (3/5 : ℝ) * (1 - (1/2 : ℝ))) ∨
      (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) * (11/10 : ℝ) * (1/10 : ℝ) ≤ (1/10 : ℝ) * (1/2 : ℝ) * (1 - (3/5 : ℝ)) * ((1 -
        (1/10 : ℝ)) * (1 - (1/10 : ℝ) - (3/10 : ℝ)))) ∧
    ((11/10 : ℝ) * ((1/2 : ℝ) + (13/10 : ℝ) - (9/10 : ℝ)) ≤ (3/5 : ℝ) * ((1/2 : ℝ) + (13/10 : ℝ) - (1/10 : ℝ)) ∨
      ((1/10 : ℝ) * (1/2 : ℝ) * (1 - (3/5 : ℝ)) ≤ (9/10 : ℝ) * ((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1) ∧ (1/2 : ℝ) * ((1/10 : ℝ) * (1 -
        (3/10 : ℝ)) + ((11/10 : ℝ) - 1) * (1/10 : ℝ)) < (1/10 : ℝ) * (((11/10 : ℝ) - 1) * ((13/10 : ℝ) - 1))) ∨
      (3/10 : ℝ) * ((9/10 : ℝ) * ((11/10 : ℝ) + (1/10 : ℝ) - 1) * ((1/2 : ℝ) + (13/10 : ℝ) - 1)) ≤ ((1 - (1/10 : ℝ) - (1/10 : ℝ)) *
        (11/10 : ℝ) - (1 - (1/10 : ℝ)) * (3/10 : ℝ)) * ((1/10 : ℝ) * (1/2 : ℝ) * (1 - (3/5 : ℝ)) - (9/10 : ℝ) * ((11/10 : ℝ) - 1) *
        ((13/10 : ℝ) - 1))) ∧
    (1/10 : ℝ) * (1 - (9/10 : ℝ)) * (1 - (3/10 : ℝ)) ≤ (3/5 : ℝ) * (1/10 : ℝ) * (1/10 : ℝ) + ((3/5 : ℝ) - (11/10 : ℝ) * (1 - (9/10 :
      ℝ))) * (1/10 : ℝ) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 < β → α * ((13/10 : ℝ) - 1) ≤ β * (1/2 : ℝ) →
      α * (1/10 : ℝ) * (1 - (3/5 : ℝ)) ≤ β * (9/10 : ℝ) * ((11/10 : ℝ) - 1) →
      α * (1/10 : ℝ) * ((1/2 : ℝ) + (13/10 : ℝ) - 1) * (11/10 : ℝ) * (13/10 : ℝ) ≤ β * (1 - (1/2 : ℝ)) *
        ((1 - (1/10 : ℝ)) * (11/10 : ℝ) * (9/10 : ℝ) * (13/10 : ℝ) -
          ((13/10 : ℝ) - (1/10 : ℝ) * (1 - (1/2 : ℝ))) * ((11/10 : ℝ) - (1 - (1/10 : ℝ)) * (3/5 : ℝ))))  ∧
    (∀ X Y Z d : ℝ, X = (1/2 : ℝ) * ((1 - 9/10) * (11/10) * (13/10) - (1 - 1/2) * (1 - 1/10) * (3/5)) →
      Y = (11/10 : ℝ) * (3/5) * (1/2 + 13/10 - 1) → Z = (13/10 : ℝ) * ((1 - 1/10) * (3/5) * (1/2) + (1 - 9/10) * (11/10) * (13/10 - 1)) →
      d = 1 - 1/10 - 3/10 - 1/10 → 0 < X → (3/10 : ℝ) * (X + Z - Y) < d * Y → 0 < d * X + (1/10) * (X + Z - Y) →
      d * Z + (1/10) * (X + Z - Y) ≤ 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun α β h0 h1 h2 h3 => ?_, fun X _ _ _ hX _ _ _ k => absurd
    k (by rw [hX]; norm_num)⟩
  norm_num at h2 h3 ⊢
  linarith

end MinimalityExtra
