module

public import MinimalityExtra.TwoRowSameRow
public import MinimalityExtra.FiveRowsTip

/-!
# Six vertices and a tip, two large coefficients in one row: a solid with a long edge

The origin is the common point of the planes `J K X`, `I K Y`, `I J Z`. Here `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

`sameRow_needle` uses four rows one by one. Three of them hold for every tip and say that `J` and `K` are short against `I` and that
`I · K` is large; the fourth one, from the outline `J`, `T`, `K`, `X` along `T I`, contradicts this.

The statement `SixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyTenConditionsUnlessLocallyRupert`, which collects these pieces and those of
`MinimalityExtra/TwoRowSameRow.lean`, is in `MinimalityExtra.lean`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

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

/-- One row of a solid that is not locally Rupert. -/
private theorem inner_nonneg_of_row {n : ℕ} (x : Fin n → ℝ³) (A : ℝ³ ≃ₗ[ℝ] ℝ³)
    (hL : ¬ IsLocallyRupert (univ.image fun i => A (x i))) {w z : ℝ³} (h : IsRow x w z) : 0 ≤ ⟪A w, A z⟫ :=
  (sumsOfRowsAreNonnegative n x w z A hL).1 ⟨1, ![w], ![z], fun j => by fin_cases j; exact h, fun s t => by simp⟩

/-- A point that is on the left of the side, or on it and on the left after the tilt. -/
private theorem left_or_tilt {m t : ℝ} (h : 0 ≤ m) (ht : 0 < t) : Lex m t := h.lt_or_eq.imp id fun e => ⟨e.symm, ht⟩

/-! ## The outlines -/

/-- The outline `I`, `Z`, `X`, `K` at the view `K`. -/
theorem outline_K (S : SameRow N) : ∀ i : Fin 4, Side N ![0, 0, 1] ![N.p, -1, 0] (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have h0 : 0 < N.q - N.a * (1 - N.p) := by
    have : 0 ≤ N.u * N.q * (1 - N.b) := (mul_pos (mul_pos S.u S.q) b').le
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have s05 : Side N ![0, 0, 1] ![N.p, -1, 0] 0 5 := by
    have T : 0 < N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1) :=
      add_pos (mul_pos S.q (by linarith [S.sum, S.c₃])) (mul_pos S.c₂ pq)
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of pq
    · left_of S.q
    · left_of h0
    · left_of (mul_pos S.q b')
    · exact absurd rfl j2
    · left_of T
  have s53 : Side N ![0, 0, 1] ![N.p, -1, 0] 5 3 := by
    have Y : 0 < N.a * N.p - N.a * N.b + N.b * N.q := by
      have := mul_pos S.b h0
      have := mul_pos (mul_pos S.a S.p) b'
      linarith
    have T : 0 < N.a * N.p - N.a * N.c₁ - N.p * N.c₂ + N.q * N.c₁ := by
      have s : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.sum, S.c₃]
      have := mul_pos (mul_pos S.a S.p) s
      have := mul_pos S.c₁ h0
      have := mul_nonneg (mul_nonneg S.p.le S.c₂.le) a'
      linarith
    intro j j1 j2
    fin_cases j
    · left_of h0
    · refine left_or_tilt (le_of_le_of_eq (mul_nonneg S.p.le a') (by sidecalc))
        (lt_of_lt_of_eq (mul_pos (mul_pos S.p S.q) S.u) ?_)
      sidecalc
    · left_of (mul_pos S.a S.p)
    · exact absurd rfl j2
    · left_of Y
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
  intro i
  fin_cases i
  exacts [s05, s53, s32, s20]

/-- The outline `I`, `J`, `X`, `Y` at the view `J`. -/
theorem outline_J_row (S : SameRow N) : ∀ i : Fin 4, Side N ![0, 1, 0] ![N.b, 0, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have : N.q * (N.u * (1 - N.b)) < N.q * N.v := by
      have h0 : 0 ≤ N.a * N.v * (1 - N.p) := (mul_pos (mul_pos S.a S.v) (sub_pos.2 S.p1)).le
      linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.q.le)
  have s01 : Side N ![0, 1, 0] ![N.b, 0, -1] 0 1 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of one_pos
    · left_of S.u
    · left_of S.v
    · tilt_of pq
    · left_of S.c₃
  have s13 : Side N ![0, 1, 0] ![N.b, 0, -1] 1 3 := by
    intro j j1 j2
    fin_cases j
    · left_of S.u
    · exact absurd rfl j1
    · tilt_of (mul_pos S.b au)
    · exact absurd rfl j2
    · left_of (mul_pos S.u S.b)
    · left_of (mul_pos S.u S.p)
    · left_of (mul_pos S.u S.c₁)
  have s34 : Side N ![0, 1, 0] ![N.b, 0, -1] 3 4 := by
    have J : 0 < N.b * N.u := mul_pos S.b S.u
    have Z : 0 < N.p * N.v + N.u * (N.b - N.p) := by
      have h1 := mul_lt_mul_of_pos_left vu S.p
      have h2 := mul_pos (mul_pos S.u S.b) (sub_pos.2 S.p1)
      linarith
    have T : 0 < (N.v - N.u) * N.c₁ + N.b * (N.u - N.c₃) := by
      have h1 : 0 < N.u * (1 - N.c₁) - N.c₃ := by
        have h2 := mul_le_mul_of_nonneg_right S.u1 (show 0 ≤ 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
        linarith [S.sum, S.c₂]
      have h3 := mul_pos S.b h1
      have h4 := mul_pos S.c₁ vu
      have h5 := mul_nonneg (mul_nonneg S.b.le S.c₃.le) u'
      have h6 : 0 < N.b * (N.u - N.c₃) - N.b * (N.u * (1 - N.c₁) - N.c₃) := by
        have := mul_pos (mul_pos S.b S.u) S.c₁
        linarith
      linarith
    intro j j1 j2
    fin_cases j
    · left_of vu
    · left_of J
    · refine left_or_tilt (le_of_le_of_eq (mul_nonneg S.b.le u') (by sidecalc))
        (lt_of_lt_of_eq (mul_pos (mul_pos S.a S.b) S.v) ?_)
      sidecalc
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of Z
    · left_of T
  have s40 : Side N ![0, 1, 0] ![N.b, 0, -1] 4 0 := by
    have K : 0 < N.v - (1 - N.b) := by linarith
    have T : 0 < N.v * (1 - N.c₁) - (1 - N.b) * N.c₃ := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₃ < 1 - N.c₁ by linarith [S.sum, S.c₂]) b'
      have h2 := mul_le_mul_of_nonneg_right (show 1 - N.b ≤ N.v by linarith) (show 0 ≤ 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
      linarith
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of S.v
    · left_of K
    · left_of (show 0 < N.v - (1 - N.b) * N.u by linarith)
    · exact absurd rfl j1
    · left_of (mul_pos S.v (sub_pos.2 S.p1))
    · left_of T
  intro i
  fin_cases i
  exacts [s01, s13, s34, s40]

/-- The outline `I`, `Z`, `X`, `K` at a view in the plane `J X Z`. -/
theorem outline_JXZ_row (S : SameRow N) :
    ∀ i : Fin 4, Side N ![(N.a - 1) * N.p, 0, (1 - N.q) * N.u] ![N.p, -1, 0] (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have q' := sub_pos.2 S.q1
  have v' := sub_pos.2 S.v1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have h0 : 0 < N.q - N.a * (1 - N.p) := by
    have : 0 ≤ N.u * N.q * (1 - N.b) := (mul_pos (mul_pos S.u S.q) b').le
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  obtain ⟨al, hal⟩ : ∃ al, al = (N.a - 1) * N.p := ⟨_, rfl⟩
  obtain ⟨be, hbe⟩ : ∃ be, be = (1 - N.q) * N.u := ⟨_, rfl⟩
  have al0 : 0 ≤ al := hal ▸ mul_nonneg a' S.p.le
  have be0 : 0 < be := hbe ▸ mul_pos q' S.u
  rw [← hal, ← hbe]
  have alq : 0 < al + be := by linarith
  have aq : 0 ≤ N.a - N.q := by linarith [S.a1, S.q1]
  have auq : 0 < N.a - (1 - N.u) * N.q := by
    have := mul_nonneg u' S.q.le
    linarith [S.a]
  have s05 : Side N ![al, 0, be] ![N.p, -1, 0] 0 5 := by
    have I : 0 < be * (N.p + N.q - 1) := mul_pos be0 pq
    have K : 0 < al * N.q + be * N.q := by
      have := mul_pos alq S.q
      linarith
    have X : 0 < be * (N.q - N.a * (1 - N.p)) + al * N.q * N.u :=
      add_pos_of_pos_of_nonneg (mul_pos be0 h0) (mul_nonneg (mul_nonneg al0 S.q.le) S.u.le)
    have Y : 0 < be * N.q * (1 - N.b) + al * N.q * N.v :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos be0 S.q) b') (mul_nonneg (mul_nonneg al0 S.q.le) S.v.le)
    have T : 0 < be * (N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1)) + al * N.q * N.c₃ := by
      have h1 : 0 < N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1) :=
        add_pos (mul_pos S.q (by linarith [S.sum, S.c₃])) (mul_pos S.c₂ pq)
      exact add_pos_of_pos_of_nonneg (mul_pos be0 h1) (mul_nonneg (mul_nonneg al0 S.q.le) S.c₃.le)
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of I
    · left_of K
    · left_of X
    · left_of Y
    · exact absurd rfl j2
    · left_of T
  have s53 : Side N ![al, 0, be] ![N.p, -1, 0] 5 3 := by
    have I : 0 < be * (N.q - N.a * (1 - N.p)) + al * N.q * N.u :=
      add_pos_of_pos_of_nonneg (mul_pos be0 h0) (mul_nonneg (mul_nonneg al0 S.q.le) S.u.le)
    have K : 0 < al * (N.a - N.q) + be * N.a * N.p + al * N.q * N.u := by
      have h2 := mul_nonneg al0 aq
      have h3 := mul_pos (mul_pos be0 S.a) S.p
      have h4 := mul_nonneg (mul_nonneg al0 S.q.le) S.u.le
      linarith
    have Y : 0 < be * (N.q * N.b + N.a * N.p - N.a * N.b) + al * ((N.a - N.q) * N.v + N.q * N.u) := by
      have h1 : 0 < N.q * N.b + N.a * N.p - N.a * N.b := by
        have := mul_pos S.b h0
        have := mul_pos (mul_pos S.a S.p) b'
        linarith
      have h2 : 0 ≤ (N.a - N.q) * N.v + N.q * N.u := add_nonneg (mul_nonneg aq S.v.le) (mul_pos S.q S.u).le
      exact add_pos_of_pos_of_nonneg (mul_pos be0 h1) (mul_nonneg al0 h2)
    have T : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (be * N.a * N.p + al * N.q * N.u) +
        N.c₁ * (be * (N.q - N.a * (1 - N.p)) + al * N.q * N.u) +
        N.c₃ * (al * (N.a - N.q) + be * N.a * N.p + al * N.q * N.u) := by
      have h0' : 0 < be * N.a * N.p + al * N.q * N.u :=
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos be0 S.a) S.p) (mul_nonneg (mul_nonneg al0 S.q.le) S.u.le)
      exact add_pos (add_pos (mul_pos (by linarith [S.sum]) h0') (mul_pos S.c₁ I)) (mul_pos S.c₃ K)
    intro j j1 j2
    fin_cases j
    · left_of I
    · refine Or.inr ⟨?_, lt_of_lt_of_eq (mul_pos (mul_pos S.u S.p) S.q) ?_⟩
      · have z : be * (N.a - 1) * N.p - al * (1 - N.q) * N.u = 0 := by rw [hal, hbe]; ring
        refine Eq.trans ?_ z
        sidecalc
      · sidecalc
    · left_of K
    · exact absurd rfl j2
    · left_of Y
    · exact absurd rfl j1
    · have z : be * N.p * (N.a - 1) - al * N.u * (1 - N.q) = 0 := by rw [hal, hbe]; ring
      left_of (show 0 < _ + N.c₂ * (be * N.p * (N.a - 1) - al * N.u * (1 - N.q)) by rw [z, mul_zero, add_zero]; exact T)
  have s32 : Side N ![al, 0, be] ![N.p, -1, 0] 3 2 := by
    have I : 0 < N.a * (al + be) := mul_pos S.a alq
    have Y : 0 < N.a * (be * N.b + al * (1 - N.v)) :=
      mul_pos S.a (add_pos_of_pos_of_nonneg (mul_pos be0 S.b) (mul_nonneg al0 v'.le))
    have Z : 0 < be * N.a * N.p + al * (N.a - (1 - N.u) * N.q) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos be0 S.a) S.p) (mul_nonneg al0 auq.le)
    have T : 0 < N.a * be * N.c₁ + al * (N.a * (1 - N.c₃) + (N.u - 1) * N.c₂) := by
      have h1 : 0 ≤ N.a * (1 - N.c₃) + (N.u - 1) * N.c₂ :=
        add_nonneg (mul_nonneg S.a.le (by linarith [S.sum, S.c₁, S.c₂])) (mul_nonneg u' S.c₂.le)
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a be0) S.c₁) (mul_nonneg al0 h1)
    intro j j1 j2
    fin_cases j
    · left_of I
    · refine left_or_tilt (le_of_le_of_eq (mul_nonneg al0 au.le) (by sidecalc))
        (lt_of_lt_of_eq (mul_pos S.p au) ?_)
      sidecalc
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of Y
    · left_of Z
    · left_of T
  have s20 : Side N ![al, 0, be] ![N.p, -1, 0] 2 0 := by
    have X : 0 < (al + be) * N.a := mul_pos alq S.a
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of alq
    · exact absurd rfl j1
    · left_of X
    · tilt_of bv
    · left_of (mul_pos alq S.q)
    · left_of (mul_pos alq S.c₂)
  intro i
  fin_cases i
  exacts [s05, s53, s32, s20]

/-- The outline `J`, `T`, `K`, `X` at the view `T - I`. -/
theorem outline_TI (S : SameRow N)
    (h1 : N.u * N.p * N.c₂ < N.u * (1 - N.q) * (1 - N.c₁) + N.p * (N.a - 1) * N.c₃)
    (h2 : N.a * N.b * N.c₃ < N.a * (1 - N.v) * (1 - N.c₁) + N.b * (N.u - 1) * N.c₂) :
    ∀ i : Fin 4, Side N ![N.c₁ - 1, N.c₂, N.c₃] ![1, 1, 1] (![1, 6, 2, 3] i) (![1, 6, 2, 3] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c12 : 0 < 1 - N.c₁ - N.c₂ := by linarith [S.c₃]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  have c1' : 0 < 1 - N.c₁ := by linarith [S.c₃]
  have s16 : Side N ![N.c₁ - 1, N.c₂, N.c₃] ![1, 1, 1] 1 6 := by
    have X : 0 < N.c₃ * (N.a - 1) + (1 - N.c₁ - N.c₂) * N.u :=
      add_pos_of_nonneg_of_pos (mul_nonneg S.c₃.le a') (mul_pos c12 S.u)
    have Y : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.b + N.v - 1) := add_pos (mul_pos S.v s0) (mul_pos S.c₃ bv)
    intro j j1 j2
    fin_cases j
    · refine Or.inr ⟨by sidecalc, lt_of_lt_of_eq (show 0 < 1 - N.c₁ - N.c₂ + 2 * N.c₃ by linarith [S.c₃]) (by sidecalc)⟩
    · exact absurd rfl j1
    · left_of s0
    · left_of X
    · left_of Y
    · left_of (mul_pos S.c₃ pq)
    · exact absurd rfl j2
  have s62 : Side N ![N.c₁ - 1, N.c₂, N.c₃] ![1, 1, 1] 6 2 := by
    have X : 0 < (1 - N.c₁ - N.c₃) * N.a + N.c₂ * (N.u - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos c13 S.a) (mul_nonneg S.c₂.le u')
    have Z : 0 < N.q * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (N.p + N.q - 1) := add_pos (mul_pos S.q s0) (mul_pos S.c₂ pq)
    intro j j1 j2
    fin_cases j
    · refine Or.inr ⟨by sidecalc, lt_of_lt_of_eq (show 0 < 1 - N.c₁ - N.c₃ + 2 * N.c₂ by linarith [S.c₂]) (by sidecalc)⟩
    · left_of s0
    · exact absurd rfl j2
    · left_of X
    · left_of (mul_pos S.c₂ bv)
    · left_of Z
    · exact absurd rfl j1
  have s23 : Side N ![N.c₁ - 1, N.c₂, N.c₃] ![1, 1, 1] 2 3 := by
    have I : 0 < N.a * (1 - N.c₁ - N.c₃) + N.c₂ * (N.u - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos S.a c13) (mul_nonneg S.c₂.le u')
    have J : 0 < (1 - N.c₁) * (N.a + N.u - 1) := mul_pos c1' au
    have Y : 0 < N.a * (1 - N.v) * (1 - N.c₁) + N.b * (N.u - 1) * N.c₂ - N.a * N.b * N.c₃ := by linarith
    have Z : 0 < (N.u - 1) * (N.c₂ * N.p + N.q * (1 - N.c₁)) + N.a * (1 - N.c₁ - N.p * N.c₃) := by
      have h3 : 0 < 1 - N.c₁ - N.p * N.c₃ := by
        have := mul_le_mul_of_nonneg_right S.p1.le S.c₃.le
        linarith
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg u' (add_nonneg (mul_pos S.c₂ S.p).le (mul_pos S.q c1').le)) (mul_pos S.a h3)
    intro j j1 j2
    fin_cases j
    · left_of I
    · left_of J
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of Y
    · left_of Z
    · left_of I
  have s31 : Side N ![N.c₁ - 1, N.c₂, N.c₃] ![1, 1, 1] 3 1 := by
    have I : 0 < N.u * (1 - N.c₁ - N.c₂) + N.c₃ * (N.a - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos S.u c12) (mul_nonneg S.c₃.le a')
    have K : 0 < (1 - N.c₁) * (N.u + N.a - 1) := mul_pos c1' (by linarith)
    have Y : 0 < (1 - N.c₁) * ((N.a - 1) * N.v + N.u) - N.b * N.c₂ * N.u + N.b * N.c₃ * (N.a - 1) := by
      have h3 : N.b * N.c₂ * N.u < (1 - N.c₁) * N.u := by
        have h4 : N.b * N.c₂ < 1 - N.c₁ := by
          have := mul_le_mul_of_nonneg_right S.b1.le S.c₂.le
          linarith
        exact mul_lt_mul_of_pos_right h4 S.u
      have h5 := mul_nonneg c1'.le (mul_nonneg a' S.v.le)
      have h6 := mul_nonneg (mul_nonneg S.b.le S.c₃.le) a'
      linarith
    have Z : 0 < N.u * (1 - N.q) * (1 - N.c₁) + N.p * (N.a - 1) * N.c₃ - N.u * N.p * N.c₂ := by linarith
    intro j j1 j2
    fin_cases j
    · left_of I
    · exact absurd rfl j2
    · left_of K
    · exact absurd rfl j1
    · left_of Y
    · left_of Z
    · left_of I
  intro i
  fin_cases i
  exacts [s16, s62, s23, s31]

/-! ## The four rows -/

/-- **Four rows, one by one.** In the case of two large coefficients in one row, suppose
`u p c₂ < u (1 - q) (1 - c₁) + p (a - 1) c₃`, `a b c₃ < a (1 - v) (1 - c₁) + b (u - 1) c₂` and
`((a - 1) p v + (1 - q) u (b + v - 1)) (c₁ + 3 c₂ / 2) < (a - 1) p (1 - b) (1 - c₁ - c₂ / 2 - 2 c₃)`. Then the solid is locally Rupert,
and so is every linear image of it. -/
theorem sameRow_needle (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h1 : N.u * N.p * N.c₂ < N.u * (1 - N.q) * (1 - N.c₁) + N.p * (N.a - 1) * N.c₃)
    (h2 : N.a * N.b * N.c₃ < N.a * (1 - N.v) * (1 - N.c₁) + N.b * (N.u - 1) * N.c₂)
    (h3 : ((N.a - 1) * N.p * N.v + (1 - N.q) * N.u * (N.b + N.v - 1)) * (N.c₁ + 3 / 2 * N.c₂) <
      (N.a - 1) * N.p * (1 - N.b) * (1 - N.c₁ - N.c₂ / 2 - 2 * N.c₃))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have q' := sub_pos.2 S.q1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have tK : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2)))
      ![1, 0, -1] := by
    have A1 : 0 ≤ N.a * (1 - N.p) + N.q * (N.u - 1) :=
      add_nonneg (mul_nonneg S.a.le (sub_pos.2 S.p1).le) (mul_nonneg S.q.le u')
    have A2 : 0 ≤ N.a * (1 - N.p) - N.q * (1 - N.u) := by linarith
    intro i
    fin_cases i
    · turn_of A2
    · turn_of A1
    · turn_zero
    · turn_zero
  have tJ : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2)))
      ![1, -1, 0] := by
    have A1 : 0 ≤ (N.a - 1) * N.v + N.u * (1 - N.b) := add_nonneg (mul_nonneg a' S.v.le) (mul_pos S.u b').le
    have A2 : 0 ≤ (N.a - 1) * N.v + N.u - N.u * N.b := by linarith
    intro i
    fin_cases i
    · turn_zero
    · turn_of A2
    · turn_of A1
    · turn_zero
  have tY : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2)))
      ![N.b - 1, 0, N.v] := by
    have vq : 0 < N.v * (N.q - N.a * (1 - N.p)) - N.q * N.u * (1 - N.b) := by linarith [S.IYZ]
    have A2 : 0 ≤ N.p * N.a * N.v - (1 - N.b) * (N.a - N.q + N.q * N.u) := by
      have : 0 ≤ (N.a - N.q) * (N.v - 1 + N.b) := mul_nonneg (by linarith [S.a1, S.q1]) (by linarith)
      linarith [S.IYZ]
    have A3 : 0 ≤ N.a * (N.b + N.v - 1) := mul_nonneg S.a.le bv.le
    have A4 : 0 ≤ N.q * (N.b + N.v - 1) := mul_nonneg S.q.le bv.le
    intro i
    fin_cases i
    · turn_of vq.le
    · turn_of A2
    · turn_of A3
    · turn_of A4
  have tT : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 6, 2, 3] i)) (N.e (![1, 6, 2, 3] (i + 1))) (N.e (![1, 6, 2, 3] (i + 2)))
      ![-N.c₁, -N.c₂, 1 - N.c₃] := by
    have A1 : 0 ≤ N.c₁ * (N.a + N.u - 1) := mul_nonneg S.c₁.le au.le
    intro i
    fin_cases i
    · turn_zero
    · turn_zero
    · turn_of A1
    · turn_of A1
  have RK := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![0, 0, 1]) ⟨2, by simp⟩ ![0, 5, 3, 2] (by decide) (by decide)
    (outline_K S) tK zero_le_one
  have RJ := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![0, 1, 0]) ⟨1, by simp⟩ ![0, 1, 3, 4] (by decide) (by decide)
    (outline_J_row S) tJ zero_le_one
  have RY := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![(N.a - 1) * N.p, 0, (1 - N.q) * N.u])
    ⟨2, by simpa using ⟨q'.ne', S.u.ne'⟩⟩ ![0, 5, 3, 2] (by decide) (by decide) (outline_JXZ_row S) tY zero_le_one
  have RT := row_of_coords (P := P) (E := N.e) (m := 1) hD (r := ![N.c₁ - 1, N.c₂, N.c₃])
    ⟨1, by simpa using S.c₂.ne'⟩ ![1, 6, 2, 3] (by decide) (by decide) (outline_TI S h1 h2) tT zero_le_one
  by_contra hL
  have vecP : ∀ x y z : ℝ, A (vec P ![x, y, z]) = x • A (P 0) + y • A (P 1) + z • A (P 2) := by
    intro x y z
    simp [vec]
  have nz : A (P 0) ≠ 0 := by
    refine A.map_eq_zero_iff.not.2 fun h => hD ?_
    simp [det3, h]
  have iK := inner_nonneg_of_row (pt N P) A hL RK
  have iJ := inner_nonneg_of_row (pt N P) A hL RJ
  have iY := inner_nonneg_of_row (pt N P) A hL RY
  have iT := inner_nonneg_of_row (pt N P) A hL RT
  simp only [one_smul, vecP] at iK iJ iY iT
  have i0 : 0 < ⟪A (P 0), A (P 0)⟫ := real_inner_self_pos.2 nz
  have dIJ := real_inner_self_nonneg (x := A (P 0) - A (P 1))
  have sum1 := real_inner_self_nonneg (x := A (P 1) - A (P 2))
  have tip := real_inner_self_nonneg (x := (N.c₁ : ℝ) • A (P 0) + N.c₂ • A (P 1) + N.c₃ • A (P 2))
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (A (P 0)) (A (P 1)), real_inner_comm (A (P 0)) (A (P 2)),
    real_inner_comm (A (P 1)) (A (P 2))] at iK iJ iY iT dIJ sum1 tip
  set II := ⟪A (P 0), A (P 0)⟫
  set JJ := ⟪A (P 1), A (P 1)⟫
  set KK := ⟪A (P 2), A (P 2)⟫
  set IJ := ⟪A (P 0), A (P 1)⟫
  set IK := ⟪A (P 0), A (P 2)⟫
  set JK := ⟪A (P 1), A (P 2)⟫
  have KIK : KK ≤ IK := by linarith
  have JIJ : JJ ≤ IJ := by linarith
  have IJI : IJ ≤ II := by linarith
  have JKb : JK ≤ (II + IK) / 2 := by linarith
  have al0 : 0 ≤ (N.a - 1) * N.p := mul_nonneg a' S.p.le
  have be0 : 0 < (1 - N.q) * N.u := mul_pos q' S.u
  obtain ⟨M, hM⟩ : ∃ M, M = (N.a - 1) * N.p * N.v + (1 - N.q) * N.u * (N.b + N.v - 1) := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ add_pos_of_nonneg_of_pos (mul_nonneg al0 S.v.le) (mul_pos be0 bv)
  have long : (N.a - 1) * N.p * (1 - N.b) * II ≤ M * IK := by
    have := mul_le_mul_of_nonneg_left KIK (mul_nonneg be0.le S.v.le)
    rw [hM]
    linarith
  have c0 : 0 ≤ N.c₁ + 3 / 2 * N.c₂ := by linarith [S.c₁, S.c₂]
  have short : (1 - N.c₁ - N.c₂ / 2 - 2 * N.c₃) * IK ≤ (N.c₁ + 3 / 2 * N.c₂) * II := by
    have e1 := mul_le_mul_of_nonneg_left IJI S.c₂.le
    have e2 := mul_le_mul_of_nonneg_left JKb S.c₂.le
    have e3 := mul_le_mul_of_nonneg_left KIK S.c₃.le
    linarith
  rw [← hM] at h3
  have D0 : 0 ≤ 1 - N.c₁ - N.c₂ / 2 - 2 * N.c₃ := by
    by_contra h
    have h4 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg al0 b'.le) (not_le.1 h).le
    have h5 := mul_nonneg M0.le c0
    linarith
  have k1 := mul_le_mul_of_nonneg_left long D0
  have k2 := mul_le_mul_of_nonneg_left short M0.le
  have k3 := mul_lt_mul_of_pos_right h3 i0
  linarith

/-- **The mirror image.** The two conditions for the outline are the same; the main inequality is mirrored. -/
theorem sameRow_needle' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h1 : N.u * N.p * N.c₂ < N.u * (1 - N.q) * (1 - N.c₁) + N.p * (N.a - 1) * N.c₃)
    (h2 : N.a * N.b * N.c₃ < N.a * (1 - N.v) * (1 - N.c₁) + N.b * (N.u - 1) * N.c₂)
    (h3 : ((N.u - 1) * N.b * N.q + (1 - N.v) * N.a * (N.p + N.q - 1)) * (N.c₁ + 3 / 2 * N.c₃) <
      (N.u - 1) * N.b * (1 - N.p) * (1 - N.c₁ - N.c₃ / 2 - 2 * N.c₂))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) :=
  of_mirror hD A fun _ hD' => sameRow_needle hD' S.mirrored h2 h1 h3 A

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar

/-! ## The theorems about the points -/

private theorem row_points (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

private theorem row_case {a u b v p q c₁ c₂ c₃ : ℝ} (a1 : 1 ≤ a) (u1 : 1 ≤ u) (b1 : b < 1) (v1 : v < 1) (p1 : p < 1) (q1 : q < 1)
    (bv : 1 < b + v) (pq : 1 < p + q) (IYZ : a * v * (1 - p) + u * q * (1 - b) < v * q) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃)
    (csum : c₁ + c₂ + c₃ < 1) : SameRow ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
  ⟨⟨zero_lt_one.trans_le a1, zero_lt_one.trans_le u1, show 0 < b by linarith, show 0 < v by linarith, show 0 < p by linarith,
    show 0 < q by linarith, c10, c20, c30, csum, pq, show 1 < a + u by linarith, bv⟩, a1, u1, b1, v1, p1, q1, IYZ⟩

/-- **A long edge, two large coefficients in one row.** The six points are `I, J, K = P 0, P 1, P 2`, linearly independent, and
`X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`; the tip is `T = c₁ I + c₂ J + c₃ K`. Here `a, u ≥ 1`, `b, v, p, q < 1`, `b + v` and
  `p + q`
are greater than `1`, and `a v (1 - p) + u q (1 - b) < v q` (the face `I Y Z`). The solid is locally Rupert, for all lengths and angles, if
`u p c₂ < u (1 - q) (1 - c₁) + p (a - 1) c₃`, `a b c₃ < a (1 - v) (1 - c₁) + b (u - 1) c₂` and
`((a - 1) p v + (1 - q) u (b + v - 1)) (c₁ + 3 c₂ / 2) < (a - 1) p (1 - b) (1 - c₁ - c₂ / 2 - 2 c₃)`. For instance at
`a, u = 8/5, 8/5`, `b, v = 4/5, 7/10`, `p, q = 9/10, 2/5`, `c₁, c₂, c₃ = 3/100, 1/20, 1/100`.

Why: Three rows hold for every tip. They give `J · J ≤ I · J ≤ I · I`, `K · K ≤ I · K`, and a lower bound for `I · K` against `I · I`. The
first two conditions give the outline `J`, `T`, `K`, `X` along `T - I`; its row bounds `I · K` from above. -/
theorem sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    u * p * c₂ < u * (1 - q) * (1 - c₁) + p * (a - 1) * c₃ →
    a * b * c₃ < a * (1 - v) * (1 - c₁) + b * (u - 1) * c₂ →
    ((a - 1) * p * v + (1 - q) * u * (b + v - 1)) * (c₁ + 3 / 2 * c₂) < (a - 1) * p * (1 - b) * (1 - c₁ - c₂ / 2 - 2 * c₃) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3
  rw [row_points]
  exact sameRow_needle (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (row_case a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h1 h2 h3 _

/-- **The mirror image.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert`, and
  the same two conditions for the outline: if
`((u - 1) b q + (1 - v) a (p + q - 1)) (c₁ + 3 c₃ / 2) < (u - 1) b (1 - p) (1 - c₁ - c₃ / 2 - 2 c₂)`, then the solid is locally Rupert.
For instance at `a, u = 8/5, 8/5`, `b, v = 9/10, 2/5`, `p, q = 4/5, 7/10`, `c₁, c₂, c₃ = 3/100, 1/100, 1/20`. -/
theorem sixVerticesAndATipWithTwoLargeInARowMirroredNeedlePieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    u * p * c₂ < u * (1 - q) * (1 - c₁) + p * (a - 1) * c₃ →
    a * b * c₃ < a * (1 - v) * (1 - c₁) + b * (u - 1) * c₂ →
    ((u - 1) * b * q + (1 - v) * a * (p + q - 1)) * (c₁ + 3 / 2 * c₃) < (u - 1) * b * (1 - p) * (1 - c₁ - c₃ / 2 - 2 * c₂) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3
  rw [row_points]
  exact sameRow_needle' (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (row_case a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h1 h2 h3 _

/-- The first eight of the ten conditions: the failures of the eight pieces of `MinimalityExtra/TwoRowSameRow.lean`. -/
private theorem row_eight :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    (c₂ * (v - u * (1 - b)) ≤ a * (1 - b) * (1 - c₁ - c₃)) ∧
    (c₃ * (q - a * (1 - p)) ≤ u * (1 - p) * (1 - c₁ - c₂)) ∧
    (c₁ * (a * b * v + a * (1 - v) * (b + v - 1) + b * v * (u - 1)) ≤ (1 - c₂ - c₃) * (b * (a * v + (1 - b) * (u - 1)))) ∧
    (c₁ * (u * p * q + u * (1 - q) * (p + q - 1) + p * q * (a - 1)) ≤ (1 - c₃ - c₂) * (p * (u * q + (1 - p) * (a - 1)))) ∧
    (b < p → b * (a + u - q) < p * (a + u - v) → c₁ * (p * q * u * v + (a - 1) * p * q * v - (1 - p) * (1 - q) * u * v + (1 - b) * (1 - q) * q * u)
        ≤ (1 - c₂ - c₃) * (p * (q * u * (1 - b) + v * (1 - p) * (a - 1)))) ∧
    (p < b → p * (u + a - v) < b * (u + a - q) → c₁ * (b * v * a * q + (u - 1) * b * v * q - (1 - b) * (1 - v) * a * q + (1 - p) * (1 - v) * v * a)
        ≤ (1 - c₃ - c₂) * (b * (v * a * (1 - p) + q * (1 - b) * (u - 1)))) ∧
    (c₁ * (a + u - q) < p * (1 - c₂ - c₃) → (1 - c₁ - c₃) * (1 - q) < c₂ * p → c₂ * (b - p * (1 - v)) ≤ (1 - c₁ - c₃) * (q * (1 - v))) ∧
    (c₁ * (u + a - v) < b * (1 - c₃ - c₂) → (1 - c₁ - c₂) * (1 - v) < c₃ * b → c₃ * (p - b * (1 - q)) ≤ (1 - c₁ - c₂) * (v * (1 - q))) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum hL
  exact ⟨le_of_not_gt fun h => hL (sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq
      IYZ c10 c20 c30 csum h),
    le_of_not_gt fun h => hL (sixVerticesAndATipWithTwoLargeInARowMirroredFirstPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv
        pq IYZ c10 c20 c30 csum h),
    le_of_not_gt fun h => hL (sixVerticesAndATipWithTwoLargeInARowSecondPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ
        c10 c20 c30 csum h),
    le_of_not_gt fun h => hL (sixVerticesAndATipWithTwoLargeInARowMirroredSecondPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv
        pq IYZ c10 c20 c30 csum h),
    fun bp h3 => le_of_not_gt fun h4 => hL (sixVerticesAndATipWithTwoLargeInARowThirdPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1
        q1 bv pq IYZ c10 c20 c30 csum bp h3 h4),
    fun bp h3 => le_of_not_gt fun h4 => hL (sixVerticesAndATipWithTwoLargeInARowMirroredThirdPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1
        b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum bp h3 h4),
    fun h1 h2 => le_of_not_gt fun h3 => hL (sixVerticesAndATipWithTwoLargeInARowFourthPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1
        q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3),
    fun h1 h2 => le_of_not_gt fun h3 => hL (sixVerticesAndATipWithTwoLargeInARowMirroredFourthPieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1 u1
        b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3)⟩

theorem sixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyTenConditionsUnlessLocallyRupert :
  SixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyTenConditionsUnlessLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum hN
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := row_eight
    P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum hN
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8,
    fun h1 h2 => le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert P a u b v p q c₁ c₂ c₃ hP a1
      u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h),
    fun h1 h2 => le_of_not_gt fun h => hN (sixVerticesAndATipWithTwoLargeInARowMirroredNeedlePieceIsLocallyRupert P a u b v p q c₁ c₂ c₃
      hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h)⟩

/-! ## The examples of the statements -/

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowNeedlePieceIsLocallyRupert P (8/5) (8/5) (4/5) (7/10) (9/10) (2/5) (3/100) (1/20) (1/100) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowMirroredNeedlePieceIsLocallyRupert P (8/5) (8/5) (9/10) (2/5) (4/5) (7/10) (3/100) (1/100) (1/20) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conclusion of the ten conditions is satisfiable within the hypotheses on the numbers. -/
example :
    ((3/5 : ℝ) * ((1/2 : ℝ) - (13/10 : ℝ) * (1 - (4/5 : ℝ))) ≤ (3/2 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ) - (1/10 : ℝ))) ∧
    ((1/10 : ℝ) * ((4/5 : ℝ) - (3/2 : ℝ) * (1 - (4/5 : ℝ))) ≤ (13/10 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ) - (3/5 : ℝ))) ∧
    ((1/10 : ℝ) * ((3/2 : ℝ) * (4/5 : ℝ) * (1/2 : ℝ) + (3/2 : ℝ) * (1 - (1/2 : ℝ)) * ((4/5 : ℝ) + (1/2 : ℝ) - 1) + (4/5 : ℝ) * (1/2 : ℝ)
      * ((13/10 : ℝ) - 1)) ≤ (1 - (3/5 : ℝ) - (1/10 : ℝ)) * ((4/5 : ℝ) * ((3/2 : ℝ) * (1/2 : ℝ) + (1 - (4/5 : ℝ)) * ((13/10 : ℝ) - 1)))) ∧
    ((1/10 : ℝ) * ((13/10 : ℝ) * (4/5 : ℝ) * (4/5 : ℝ) + (13/10 : ℝ) * (1 - (4/5 : ℝ)) * ((4/5 : ℝ) + (4/5 : ℝ) - 1) + (4/5 : ℝ) * (4/5
      : ℝ) * ((3/2 : ℝ) - 1)) ≤ (1 - (1/10 : ℝ) - (3/5 : ℝ)) * ((4/5 : ℝ) * ((13/10 : ℝ) * (4/5 : ℝ) + (1 - (4/5 : ℝ)) * ((3/2 : ℝ) -
      1)))) ∧
    ((4/5 : ℝ) < (4/5 : ℝ) → (4/5 : ℝ) * ((3/2 : ℝ) + (13/10 : ℝ) - (4/5 : ℝ)) < (4/5 : ℝ) * ((3/2 : ℝ) + (13/10 : ℝ) - (1/2 : ℝ)) →
      (1/10 : ℝ) * ((4/5 : ℝ) * (4/5 : ℝ) * (13/10 : ℝ) * (1/2 : ℝ) + ((3/2 : ℝ) - 1) * (4/5 : ℝ) * (4/5 : ℝ) * (1/2 : ℝ) - (1 - (4/5 :
      ℝ)) * (1 - (4/5 : ℝ)) * (13/10 : ℝ) * (1/2 : ℝ) + (1 - (4/5 : ℝ)) * (1 - (4/5 : ℝ)) * (4/5 : ℝ) * (13/10 : ℝ))
        ≤ (1 - (3/5 : ℝ) - (1/10 : ℝ)) * ((4/5 : ℝ) * ((4/5 : ℝ) * (13/10 : ℝ) * (1 - (4/5 : ℝ)) + (1/2 : ℝ) * (1 - (4/5 : ℝ)) * ((3/2 :
          ℝ) - 1)))) ∧
    ((4/5 : ℝ) < (4/5 : ℝ) → (4/5 : ℝ) * ((13/10 : ℝ) + (3/2 : ℝ) - (1/2 : ℝ)) < (4/5 : ℝ) * ((13/10 : ℝ) + (3/2 : ℝ) - (4/5 : ℝ)) →
      (1/10 : ℝ) * ((4/5 : ℝ) * (1/2 : ℝ) * (3/2 : ℝ) * (4/5 : ℝ) + ((13/10 : ℝ) - 1) * (4/5 : ℝ) * (1/2 : ℝ) * (4/5 : ℝ) - (1 - (4/5 :
      ℝ)) * (1 - (1/2 : ℝ)) * (3/2 : ℝ) * (4/5 : ℝ) + (1 - (4/5 : ℝ)) * (1 - (1/2 : ℝ)) * (1/2 : ℝ) * (3/2 : ℝ))
        ≤ (1 - (1/10 : ℝ) - (3/5 : ℝ)) * ((4/5 : ℝ) * ((1/2 : ℝ) * (3/2 : ℝ) * (1 - (4/5 : ℝ)) + (4/5 : ℝ) * (1 - (4/5 : ℝ)) * ((13/10 :
          ℝ) - 1)))) ∧
    ((1/10 : ℝ) * ((3/2 : ℝ) + (13/10 : ℝ) - (4/5 : ℝ)) < (4/5 : ℝ) * (1 - (3/5 : ℝ) - (1/10 : ℝ)) → (1 - (1/10 : ℝ) - (1/10 : ℝ)) * (1
      - (4/5 : ℝ)) < (3/5 : ℝ) * (4/5 : ℝ) → (3/5 : ℝ) * ((4/5 : ℝ) - (4/5 : ℝ) * (1 - (1/2 : ℝ))) ≤ (1 - (1/10 : ℝ) - (1/10 : ℝ)) * ((4/5
      : ℝ) * (1 - (1/2 : ℝ)))) ∧
    ((1/10 : ℝ) * ((13/10 : ℝ) + (3/2 : ℝ) - (1/2 : ℝ)) < (4/5 : ℝ) * (1 - (1/10 : ℝ) - (3/5 : ℝ)) → (1 - (1/10 : ℝ) - (3/5 : ℝ)) * (1 -
      (1/2 : ℝ)) < (1/10 : ℝ) * (4/5 : ℝ) → (1/10 : ℝ) * ((4/5 : ℝ) - (4/5 : ℝ) * (1 - (4/5 : ℝ))) ≤ (1 - (1/10 : ℝ) - (3/5 : ℝ)) * ((1/2
      : ℝ) * (1 - (4/5 : ℝ)))) ∧
    ((13/10 : ℝ) * (4/5 : ℝ) * (3/5 : ℝ) < (13/10 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ)) + (4/5 : ℝ) * ((3/2 : ℝ) - 1) * (1/10 : ℝ) →
      (3/2 : ℝ) * (4/5 : ℝ) * (1/10 : ℝ) < (3/2 : ℝ) * (1 - (1/2 : ℝ)) * (1 - (1/10 : ℝ)) + (4/5 : ℝ) * ((13/10 : ℝ) - 1) * (3/5 : ℝ) →
      ((3/2 : ℝ) - 1) * (4/5 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ) - (3/5 : ℝ) / 2 - 2 * (1/10 : ℝ)) ≤ (((3/2 : ℝ) - 1) * (4/5 : ℝ) *
        (1/2 : ℝ) + (1 - (4/5 : ℝ)) * (13/10 : ℝ) * ((4/5 : ℝ) + (1/2 : ℝ) - 1)) * ((1/10 : ℝ) + 3 / 2 * (3/5 : ℝ))) ∧
    ((13/10 : ℝ) * (4/5 : ℝ) * (3/5 : ℝ) < (13/10 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ)) + (4/5 : ℝ) * ((3/2 : ℝ) - 1) * (1/10 : ℝ) →
      (3/2 : ℝ) * (4/5 : ℝ) * (1/10 : ℝ) < (3/2 : ℝ) * (1 - (1/2 : ℝ)) * (1 - (1/10 : ℝ)) + (4/5 : ℝ) * ((13/10 : ℝ) - 1) * (3/5 : ℝ) →
      ((13/10 : ℝ) - 1) * (4/5 : ℝ) * (1 - (4/5 : ℝ)) * (1 - (1/10 : ℝ) - (1/10 : ℝ) / 2 - 2 * (3/5 : ℝ)) ≤ (((13/10 : ℝ) - 1) * (4/5 :
        ℝ) * (4/5 : ℝ) + (1 - (1/2 : ℝ)) * (3/2 : ℝ) * ((4/5 : ℝ) + (4/5 : ℝ) - 1)) * ((1/10 : ℝ) + 3 / 2 * (1/10 : ℝ))) := by norm_num

end MinimalityExtra
