module

public import MinimalityExtra.TwoRowStarTip

/-!
# Six vertices and a tip: two views with no lengths or angles

The origin is the common point of the three planes `J K X`, `I K Y`, `I J Z`. Here `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

Each theorem uses two views and `locallyRupert_of_two_rows`. A view is given by its coordinates in the basis `I, J, K`.

* In `views_minusK` and `star_minusK` the first vector is `-K`, with the outline `I`, `K`, `X`, `Z`. The second one is on or near the common line
  of the faces `IYZ` and `KXY`, with the outline `I`, `Y`, `K`, `T` or `I`, `Y`, `K`, `J`.
* In `views_J` and `star_J` the first vector is `J`, with the outline `I`, `J`, `K`, `Y`. The second one is on or near the common line of the
  faces `IYZ` and `JXZ`, with the outline `I`, `Z`, `J`, `T`.

The main consequence is `SixVerticesAndATipWithALargeCoefficientAndTwoViewsAreLocallyRupert`, the case of `views_minusK`.

At the end: `two_views_tilt`, where both views are tilted, and `second_IZXK`, a second view which `TwoRowSameRow.lean` and
`TwoRowChain.lean` share.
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

/-- The positivity of the coefficients, the tip inside, and the three inequalities `p + q > 1`, `a + u > 1`, `b + v > 1`. -/
structure Base (N : Nums) : Prop where
  a : 0 < N.a
  u : 0 < N.u
  b : 0 < N.b
  v : 0 < N.v
  p : 0 < N.p
  q : 0 < N.q
  c₁ : 0 < N.c₁
  c₂ : 0 < N.c₂
  c₃ : 0 < N.c₃
  sum : N.c₁ + N.c₂ + N.c₃ < 1
  pq : 1 < N.p + N.q
  au : 1 < N.a + N.u
  bv : 1 < N.b + N.v

/-- **Two views.** `w` is a limit (along `d`) of views with the outline `c`, and `u` is a view with the outline `c'`. All turns of `c` are positive
or zero at `w` and negative at `u`, and no turn of `c'` is negative at `w`. -/
theorem two_views (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (w u d : Fin 3 → ℝ) (hw : ∃ i, w i ≠ 0) (hu : ∃ i, u i ≠ 0) {k l : ℕ}
    (c : Fin (k + 3) → Fin 7) (c' : Fin (l + 3) → Fin 7) (hc : Function.Injective c) (hc' : Function.Injective c')
    (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (next' : ∀ i, c' (i + 2) ≠ c' i ∧ c' (i + 2) ≠ c' (i + 1))
    (side : ∀ i, Side N w d (c i) (c (i + 1))) (side' : ∀ i, Side N u 0 (c' i) (c' (i + 1)))
    (pos : ∀ i, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) w)
    (neg : ∀ i, cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) u < 0)
    (pos' : ∀ i, 0 ≤ cdet (N.e (c' i)) (N.e (c' (i + 1))) (N.e (c' (i + 2))) w)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  let B := fun (i : Fin (k + 3)) (z : Fin 3 → ℝ) => cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z
  let lam := ∑ i, B i w / -B i u
  have term : ∀ i, 0 ≤ B i w / -B i u := fun i => div_nonneg (pos i) (neg_nonneg.2 (neg i).le)
  have lam0 : 0 ≤ lam := sum_nonneg fun i _ => term i
  have opp : ∀ i, 0 ≤ B i (fun j => -(w j + lam * u j)) := by
    intro i
    have h : B i w / -B i u ≤ lam := single_le_sum (fun j _ => term j) (mem_univ i)
    rw [div_le_iff₀ (neg_pos.2 (neg i))] at h
    have e : B i (fun j => -(w j + lam * u j)) = lam * -B i u - B i w := by
      simp only [B, cdet]; ring
    rw [e]
    exact sub_nonneg.2 h
  have m : -(vec P w + lam • vec P u) = vec P (fun j => -(w j + lam * u j)) := by
    simp only [vec]
    module
  have z : vec P u + (0 : ℝ) • vec P 0 = vec P u := by simp
  have mem' := tilt_mem (N := N) (P := P) (d := 0) hD hu c' next' side' w pos'
  exact locallyRupert_of_two_rows (pt N P) c c' (vec P w) (vec P u) lam hc hc' lam0 (vec_ne hD hw)
    (m ▸ tilt_mem hD hw c next side _ opp) mem' A

/-! ## The first vector is `-K` -/

/-- The outline `I`, `K`, `X`, `Z` next to the view `-K`, and the turns of this outline at `(r, -1, t)`. -/
private theorem views_minusK_aux (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (ha : 1 ≤ N.a) (hb : N.b < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q) (r t : ℝ)
    (h1 : 1 - N.u < N.a * (r + t)) (h2 : (1 - N.u) * N.p < (N.a - (1 - N.u) * N.q) * r + N.a * N.p * t)
    (h3 : 0 < N.u * (N.q * r - (1 - N.p)) + (N.q - N.a * (1 - N.p)) * t) (h4 : 1 - N.p < N.q * (r + t))
    {l : ℕ} (c' : Fin (l + 3) → Fin 7) (hc' : Function.Injective c') (next' : ∀ i, c' (i + 2) ≠ c' i ∧ c' (i + 2) ≠ c' (i + 1))
    (side' : ∀ i, Side N ![r, -1, t] 0 (c' i) (c' (i + 1)))
    (pos' : ∀ i, 0 ≤ cdet (N.e (c' i)) (N.e (c' (i + 1))) (N.e (c' (i + 2))) ![0, 0, -1])
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 hb
  have h0 : 0 < N.q - N.a * (1 - N.p) := by
    have : 0 ≤ N.u * N.q * (1 - N.b) := (mul_pos (mul_pos S.u S.q) b').le
    have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
  have side : ∀ i : Fin 4, Side N ![0, 0, -1] ![-N.p, 1, 0] (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1)) := by
    have s02 : Side N ![0, 0, -1] ![-N.p, 1, 0] 0 2 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of one_pos
      · exact absurd rfl j2
      · left_of S.a
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq bv ?_; sidecalc
      · left_of S.q
      · left_of S.c₂
    have s23 : Side N ![0, 0, -1] ![-N.p, 1, 0] 2 3 := by
      intro j j1 j2
      fin_cases j
      · left_of S.a
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos S.p au) ?_; sidecalc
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
        have := mul_nonneg (mul_nonneg S.p.le S.c₂.le) (sub_nonneg.2 ha)
        linarith
      intro j j1 j2
      fin_cases j
      · left_of h0
      · rcases ha.lt_or_eq with a1 | a1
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
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2))) ![0, 0, -1] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq S.a.le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.a S.p).le ?_; sidecalc
    · refine le_of_le_of_eq h0.le ?_; sidecalc
    · refine le_of_le_of_eq S.q.le ?_; sidecalc
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2))) ![r, -1, t] < 0 := by
    intro i
    fin_cases i
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (sub_pos.2 h1)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (sub_pos.2 h2)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos h3); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (sub_pos.2 h4)); sidecalc
  exact two_views hD ![0, 0, -1] ![r, -1, t] ![-N.p, 1, 0] ⟨2, by simp⟩ ⟨1, by simp⟩ ![0, 2, 3, 5] c' (by decide) hc'
    (by decide) next' side side' pos neg pos' A

/-- **The vector `-K` and the views `(r, -1, t)`.** Suppose `a ≥ 1` and `b < 1`, and the faces `IYZ` and `KXY` of the solid are as given. Let
`r > 0` and `t > 0` with:
* `eIY` and `eYK`: in the view `(r, -1, t)` the point `Z` is inside of the side `I Y`, and `X` is inside of the side `Y K`;
* `h1` to `h4`: the four turns of `I`, `K`, `X`, `Z` are negative at `(r, -1, t)`;
* `R` and `S` have the same strict sign. If they are positive, `M < 0` is also required (outline `I`, `Y`, `K`, `T`). If they are negative,
  the outline is `I`, `Y`, `K`, `J`.

Here `M = c₁ (r + t - 1) - (1 - c₁ - c₂ - c₃)`, `R = (1 - c₁ - c₂ - c₃) r + c₁ (r + t - 1)` and `S` is the same with `t` and `c₃`. Then the solid
is locally Rupert, and so is every linear image of it. -/
theorem views_minusK (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (ha : 1 ≤ N.a) (hb : N.b < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (KXY : N.p * N.a * (1 - N.v) + N.q * N.b * (1 - N.u) < N.a * N.b) (r t : ℝ) (r0 : 0 < r) (t0 : 0 < t)
    (eIY : N.q * (N.v * r + (1 - N.b) * t) < N.v * (1 - N.p)) (eYK : N.a * ((1 - N.v) * r + N.b * t) < N.b * (1 - N.u))
    (h1 : 1 - N.u < N.a * (r + t)) (h2 : (1 - N.u) * N.p < (N.a - (1 - N.u) * N.q) * r + N.a * N.p * t)
    (h3 : 0 < N.u * (N.q * r - (1 - N.p)) + (N.q - N.a * (1 - N.p)) * t) (h4 : 1 - N.p < N.q * (r + t))
    (RS : (N.c₂ * (r + t - 1) < 1 - N.c₁ - N.c₂ - N.c₃ ∧ 0 < (1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1) ∧
        0 < (1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1)) ∨
      ((1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1) < 0 ∧ (1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1) < 0))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 hb
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  -- `Z` inside of `I Y`, `X` inside of `Y K`, as positive numbers
  have Z : 0 < N.v * (1 - N.p) - N.q * (N.v * r + (1 - N.b) * t) := sub_pos.2 eIY
  have X : 0 < N.b * (1 - N.u) - N.a * ((1 - N.v) * r + N.b * t) := sub_pos.2 eYK
  have J : 0 < N.v * (1 - r) - (1 - N.b) * t := by
    have : N.q * (N.v * r + (1 - N.b) * t) < N.q * N.v := by
      have := mul_pos S.v (sub_pos.2 S.pq)
      linarith
    have := lt_of_mul_lt_mul_left this S.q.le
    linarith
  have J' : 0 < N.b * (1 - t) - (1 - N.v) * r := by
    have : N.a * ((1 - N.v) * r + N.b * t) < N.a * N.b := by
      have := mul_pos S.b au
      linarith
    have := lt_of_mul_lt_mul_left this S.a.le
    linarith
  have IYX : 0 < N.v - N.a * r * N.v - (1 - N.b) * (N.u + N.a * t) := by
    have h : N.q * (N.a * (N.v * r + (1 - N.b) * t)) < N.q * (N.v - N.u * (1 - N.b)) := by
      have := mul_lt_mul_of_pos_left eIY S.a
      linarith
    have := lt_of_mul_lt_mul_left h S.q.le
    linarith
  have YKZ : 0 < N.b * (1 - N.q * t) - (1 - N.v) * (N.p + N.q * r) := by
    have := mul_lt_mul_of_pos_left eYK S.q
    have h : N.a * (N.q * ((1 - N.v) * r + N.b * t)) < N.a * (N.b - N.p * (1 - N.v)) := by linarith
    have := lt_of_mul_lt_mul_left h S.a.le
    linarith
  have IYT : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.b + N.v - 1) + N.c₂ * (N.v * (1 - r) - (1 - N.b) * t) :=
    add_pos (add_pos (mul_pos S.v s0) (mul_pos S.c₃ bv)) (mul_pos S.c₂ J)
  have YKT : 0 < N.b * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (N.b + N.v - 1) + N.c₂ * (N.b * (1 - t) - (1 - N.v) * r) :=
    add_pos (add_pos (mul_pos S.b s0) (mul_pos S.c₁ bv)) (mul_pos S.c₂ J')
  rcases RS with ⟨M, R, T⟩ | ⟨R, T⟩
  · have KTI : 0 < 1 - N.c₁ - N.c₂ - N.c₃ - N.c₂ * (r + t - 1) := sub_pos.2 M
    have KTX : 0 < N.a * ((1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1)) + (N.a + N.u - 1) * (N.c₁ + r * N.c₂) :=
      add_pos (mul_pos S.a R) (mul_pos au (add_pos S.c₁ (mul_pos r0 S.c₂)))
    have KTZ : 0 < N.p * (1 - N.c₁ - N.c₂ - N.c₃ - N.c₂ * (r + t - 1)) + N.q * ((1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1)) +
        (N.p + N.q - 1) * (N.c₁ + r * N.c₂) :=
      add_pos (add_pos (mul_pos S.p KTI) (mul_pos S.q R)) (mul_pos pq (add_pos S.c₁ (mul_pos r0 S.c₂)))
    have TIX : 0 < N.a * ((1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1)) + N.u * (1 - N.c₁ - N.c₂ - N.c₃ - N.c₂ * (r + t - 1)) +
        (N.a + N.u - 1) * (N.c₃ + t * N.c₂) :=
      add_pos (add_pos (mul_pos S.a T) (mul_pos S.u KTI)) (mul_pos au (add_pos S.c₃ (mul_pos t0 S.c₂)))
    have TIZ : 0 < N.q * ((1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1)) + (N.p + N.q - 1) * (N.c₃ + t * N.c₂) :=
      add_pos (mul_pos S.q T) (mul_pos pq (add_pos S.c₃ (mul_pos t0 S.c₂)))
    have s04 : Side N ![r, -1, t] 0 0 4 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of J
      · left_of bv
      · left_of IYX
      · exact absurd rfl j2
      · left_of Z
      · left_of IYT
    have s42 : Side N ![r, -1, t] 0 4 2 := by
      intro j j1 j2
      fin_cases j
      · left_of bv
      · left_of J'
      · exact absurd rfl j2
      · left_of X
      · exact absurd rfl j1
      · left_of YKZ
      · left_of YKT
    have s26 : Side N ![r, -1, t] 0 2 6 := by
      intro j j1 j2
      fin_cases j
      · left_of KTI
      · left_of R
      · exact absurd rfl j1
      · left_of KTX
      · left_of YKT
      · left_of KTZ
      · exact absurd rfl j2
    have s60 : Side N ![r, -1, t] 0 6 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of T
      · left_of KTI
      · left_of TIX
      · left_of IYT
      · left_of TIZ
      · exact absurd rfl j1
    have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 2, 6] i)) (N.e (![0, 4, 2, 6] (i + 1))) (N.e (![0, 4, 2, 6] (i + 2))) ![0, 0, -1] := by
      intro i
      fin_cases i
      · refine le_of_eq ?_; sidecalc
      · refine le_of_le_of_eq (mul_pos S.b S.c₂).le ?_; sidecalc
      · refine le_of_le_of_eq S.c₂.le ?_; sidecalc
      · refine le_of_le_of_eq (mul_pos b' S.c₂).le ?_; sidecalc
    have side' : ∀ i : Fin 4, Side N ![r, -1, t] 0 (![0, 4, 2, 6] i) (![0, 4, 2, 6] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s04, s42, s26, s60]
    exact views_minusK_aux hD S ha hb IYZ r t h1 h2 h3 h4 ![0, 4, 2, 6] (by decide) (by decide) side' pos' A
  · have rt : 0 < 1 - r - t := by
      by_contra h
      have h' : 0 ≤ r + t - 1 := by linarith [not_lt.1 h]
      have := mul_nonneg S.c₁.le h'
      have := mul_pos s0 r0
      linarith
    have KJZ : 0 < N.p * (1 - r - t) + r * (N.p + N.q - 1) := add_pos (mul_pos S.p rt) (mul_pos r0 pq)
    have JIX : 0 < N.u * (1 - r - t) + t * (N.a + N.u - 1) := add_pos (mul_pos S.u rt) (mul_pos t0 au)
    have s04 : Side N ![r, -1, t] 0 0 4 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of J
      · left_of bv
      · left_of IYX
      · exact absurd rfl j2
      · left_of Z
      · left_of IYT
    have s42 : Side N ![r, -1, t] 0 4 2 := by
      intro j j1 j2
      fin_cases j
      · left_of bv
      · left_of J'
      · exact absurd rfl j2
      · left_of X
      · exact absurd rfl j1
      · left_of YKZ
      · left_of YKT
    have s21 : Side N ![r, -1, t] 0 2 1 := by
      intro j j1 j2
      fin_cases j
      · left_of rt
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of (mul_pos r0 au)
      · left_of J'
      · left_of KJZ
      · left_of (neg_pos.2 R)
    have s10 : Side N ![r, -1, t] 0 1 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left_of rt
      · left_of JIX
      · left_of J
      · left_of (mul_pos t0 pq)
      · left_of (neg_pos.2 T)
    have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 4, 2, 1] i)) (N.e (![0, 4, 2, 1] (i + 1))) (N.e (![0, 4, 2, 1] (i + 2))) ![0, 0, -1] := by
      intro i
      fin_cases i
      · refine le_of_eq ?_; sidecalc
      · refine le_of_le_of_eq S.b.le ?_; sidecalc
      · refine le_of_le_of_eq (zero_le_one' ℝ) ?_; sidecalc
      · refine le_of_le_of_eq b'.le ?_; sidecalc
    have side' : ∀ i : Fin 4, Side N ![r, -1, t] 0 (![0, 4, 2, 1] i) (![0, 4, 2, 1] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s04, s42, s21, s10]
    exact views_minusK_aux hD S ha hb IYZ r t h1 h2 h3 h4 ![0, 4, 2, 1] (by decide) (by decide) side' pos' A

/-- The strict inequality stays for a small step. -/
private theorem ev_pos {m : ℝ} (k : ℝ) (h : 0 < m) : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < m + τ * k :=
  Lex.ev (Or.inl h)

/-- **The vector `-K` and the common line of the faces `IYZ` and `KXY`.** The view `(r, -1, t)` on this line is given by `eIY` and `eYK`. Suppose
`a ≥ 1`, `b < 1`, `r > 0`, `t > 0`, and with `M`, `R`, `S` as in `views_minusK`, all strict: `R`, `S` are positive and `M` is negative, or `R`, `S`
are negative. Then the solid is locally Rupert, and so is every linear image of it. -/
theorem star_minusK (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (ha : 1 ≤ N.a) (hb : N.b < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (KXY : N.p * N.a * (1 - N.v) + N.q * N.b * (1 - N.u) < N.a * N.b) (r t : ℝ) (r0 : 0 < r) (t0 : 0 < t)
    (eIY : N.q * (N.v * r + (1 - N.b) * t) = N.v * (1 - N.p)) (eYK : N.a * ((1 - N.v) * r + N.b * t) = N.b * (1 - N.u))
    (RS : (N.c₂ * (r + t - 1) < 1 - N.c₁ - N.c₂ - N.c₃ ∧ 0 < (1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1) ∧
        0 < (1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1)) ∨
      ((1 - N.c₁ - N.c₂ - N.c₃) * r + N.c₁ * (r + t - 1) < 0 ∧ (1 - N.c₁ - N.c₂ - N.c₃) * t + N.c₃ * (r + t - 1) < 0))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 hb
  -- the four turns of `I`, `K`, `X`, `Z` on the line
  have g1 : 0 < N.a * (r + t) - (1 - N.u) := by
    have : 0 < N.b * (N.a * (r + t) - (1 - N.u)) := by
      have := mul_pos (mul_pos S.a r0) bv
      linarith
    exact pos_of_mul_pos_right this S.b.le
  have g4 : 0 < N.q * (r + t) - (1 - N.p) := by
    have : 0 < N.v * (N.q * (r + t) - (1 - N.p)) := by
      have := mul_pos (mul_pos S.q t0) bv
      linarith
    exact pos_of_mul_pos_right this S.v.le
  have g2 : 0 < (N.a - (1 - N.u) * N.q) * r + N.a * N.p * t - (1 - N.u) * N.p := by
    have : 0 < N.b * ((N.a - (1 - N.u) * N.q) * r + N.a * N.p * t - (1 - N.u) * N.p) := by
      have := mul_pos (sub_pos.2 KXY) r0
      have e := congrArg (N.p * ·) eYK
      linarith
    exact pos_of_mul_pos_right this S.b.le
  have g3 : 0 < N.u * (N.q * r - (1 - N.p)) + (N.q - N.a * (1 - N.p)) * t := by
    have : 0 < N.v * (N.u * (N.q * r - (1 - N.p)) + (N.q - N.a * (1 - N.p)) * t) := by
      have := mul_pos (sub_pos.2 IYZ) t0
      have e := congrArg (N.u * ·) eIY
      linarith
    exact pos_of_mul_pos_right this S.v.le
  -- the step `(r - τ b, t - τ v)` goes into the two open half planes
  have key : ∀ᶠ τ : ℝ in 𝓝[>] 0, IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e1 := ev_pos (-N.b) r0
    have e2 := ev_pos (-N.v) t0
    have f1 := ev_pos (-(N.a * (N.b + N.v))) g1
    have f2 := ev_pos (-((N.a - (1 - N.u) * N.q) * N.b + N.a * N.p * N.v)) g2
    have f3 := ev_pos (-(N.u * N.q * N.b + (N.q - N.a * (1 - N.p)) * N.v)) g3
    have f4 := ev_pos (-(N.q * (N.b + N.v))) g4
    rcases RS with ⟨M, R, T⟩ | ⟨R, T⟩
    · have m := ev_pos (N.c₂ * (N.b + N.v)) (sub_pos.2 M)
      have R' := ev_pos (-((1 - N.c₁ - N.c₂ - N.c₃) * N.b + N.c₁ * (N.b + N.v))) R
      have T' := ev_pos (-((1 - N.c₁ - N.c₂ - N.c₃) * N.v + N.c₃ * (N.b + N.v))) T
      filter_upwards [H, e1, e2, f1, f2, f3, f4, m, R', T'] with τ τ0 e1 e2 f1 f2 f3 f4 m R' T'
      have i1 := mul_pos τ0 (mul_pos S.q S.v)
      have i2 := mul_pos τ0 (mul_pos S.a S.b)
      refine views_minusK hD S ha hb IYZ KXY (r + τ * -N.b) (t + τ * -N.v) e1 e2 (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inl ⟨by linarith, by linarith, by linarith⟩) A
    · have R' := ev_pos ((1 - N.c₁ - N.c₂ - N.c₃) * N.b + N.c₁ * (N.b + N.v)) (neg_pos.2 R)
      have T' := ev_pos ((1 - N.c₁ - N.c₂ - N.c₃) * N.v + N.c₃ * (N.b + N.v)) (neg_pos.2 T)
      filter_upwards [H, e1, e2, f1, f2, f3, f4, R', T'] with τ τ0 e1 e2 f1 f2 f3 f4 R' T'
      have i1 := mul_pos τ0 (mul_pos S.q S.v)
      have i2 := mul_pos τ0 (mul_pos S.a S.b)
      refine views_minusK hD S ha hb IYZ KXY (r + τ * -N.b) (t + τ * -N.v) e1 e2 (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (Or.inr ⟨by linarith, by linarith⟩) A
  exact key.exists.choose_spec

/-! ## The first vector is `J` -/

/-- **The vector `J` and the views `(-r, -t, 1)`.** Suppose `u < 1` and `p < 1`, and the faces `IYZ` and `JXZ` of the solid are as given. Let
`r > 0` and `t > 0` with:
* `E1` and `E2`: in the view `(-r, -t, 1)` the point `Y` is on the correct side of the side `I Z`, and `X` of the side `Z J` of the second outline
  `I`, `Z`, `J`, `T`;
* `h2`: the second turn of the first outline `I`, `J`, `K`, `Y` is negative at the view (the other three turns are negative too);
* `TIJ`: the tip is inside of the side `J T`.

Then the solid is locally Rupert, and so is every linear image of it. -/
theorem views_J (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (hu : N.u < 1) (hp : N.p < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (JXZ : N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u) (r t : ℝ) (r0 : 0 < r) (t0 : 0 < t)
    (E1 : 0 < N.q * (1 - N.b - r * N.v) - (1 - N.p) * t * N.v) (E2 : 0 < N.p * (1 - N.a - t * N.u) - (1 - N.q) * r * N.u)
    (h2 : N.b * (1 - t) < (1 - N.v) * r) (TIJ : 0 < 1 - N.c₁ - N.c₂ - N.c₃ * (r + t))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have p' := sub_pos.2 hp
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have rt : 0 < r + t - 1 := by
    have : 0 < N.b * (r + t - 1) := by
      have := mul_pos r0 bv
      linarith
    exact pos_of_mul_pos_right this S.b.le
  have h4 : 0 < N.v * (r + t) - (1 - N.b) := by
    have := mul_pos S.v rt
    linarith
  have KYZ : 0 < N.b - N.p * (1 - N.v) := by
    have : N.p * (1 - N.v) < N.b := by
      rcases le_or_gt N.v 1 with h | h
      · have := mul_le_mul_of_nonneg_right hp.le (sub_nonneg.2 h)
        linarith
      · have := mul_neg_of_pos_of_neg S.p (sub_neg.2 h)
        linarith [S.b]
    linarith
  have KYT : 0 < N.b * (1 - N.c₁ - N.c₂ - N.c₃) + N.b * N.c₂ + N.c₁ * (N.b + N.v - 1) :=
    add_pos (add_pos (mul_pos S.b s0) (mul_pos S.b S.c₂)) (mul_pos S.c₁ bv)
  have YIX : 0 < N.v - N.u * (1 - N.b) := by
    have : N.u * (1 - N.b) < N.v := by
      rcases le_or_gt N.b 1 with h | h
      · have := mul_le_mul_of_nonneg_right hu.le (sub_nonneg.2 h)
        linarith
      · have := mul_neg_of_pos_of_neg S.u (sub_neg.2 h)
        linarith [S.v]
    linarith
  have YIT : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.v * N.c₂ + N.c₃ * (N.b + N.v - 1) :=
    add_pos (add_pos (mul_pos S.v s0) (mul_pos S.v S.c₂)) (mul_pos S.c₃ bv)
  have IZK : 0 < N.q * (1 - r) - (1 - N.p) * t := by
    have : 0 < N.v * (N.q * (1 - r) - (1 - N.p) * t) := by
      have := mul_pos S.q bv
      linarith
    exact pos_of_mul_pos_right this S.v.le
  have ZJK : 0 < N.p * (1 - t) - (1 - N.q) * r := by
    have : 0 < N.u * (N.p * (1 - t) - (1 - N.q) * r) := by
      have := mul_pos S.p au
      linarith
    exact pos_of_mul_pos_right this S.u.le
  have IZX : 0 < N.q - N.a * (1 - N.p) - N.u * (N.q * r + t * (1 - N.p)) := by
    have : 0 < N.v * (N.q - N.a * (1 - N.p) - N.u * (N.q * r + t * (1 - N.p))) := by
      have := mul_pos S.u E1
      linarith
    exact pos_of_mul_pos_right this S.v.le
  have ZJY : 0 < N.p - N.b * (1 - N.q) - N.v * (N.p * t + (1 - N.q) * r) := by
    have : 0 < N.u * (N.p - N.b * (1 - N.q) - N.v * (N.p * t + (1 - N.q) * r)) := by
      have := mul_pos S.v E2
      linarith
    exact pos_of_mul_pos_right this S.u.le
  have IZT : 0 < N.q * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.q * (1 - r) - (1 - N.p) * t) + N.c₂ * (N.p + N.q - 1) :=
    add_pos (add_pos (mul_pos S.q s0) (mul_pos S.c₃ IZK)) (mul_pos S.c₂ pq)
  have ZJT : 0 < N.p * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.p * (1 - t) - (1 - N.q) * r) + N.c₁ * (N.p + N.q - 1) :=
    add_pos (add_pos (mul_pos S.p s0) (mul_pos S.c₃ ZJK)) (mul_pos S.c₁ pq)
  have JTI : 0 < 1 - N.c₁ - N.c₂ - N.c₃ - N.c₃ * (r + t - 1) := by linarith
  have JTK : 0 < r * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (r + t - 1) := add_pos (mul_pos r0 s0) (mul_pos S.c₁ rt)
  have TIK : 0 < t * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (r + t - 1) := add_pos (mul_pos t0 s0) (mul_pos S.c₂ rt)
  have cr : 0 < N.c₁ + r * N.c₃ := add_pos S.c₁ (mul_pos r0 S.c₃)
  have ct : 0 < N.c₂ + t * N.c₃ := add_pos S.c₂ (mul_pos t0 S.c₃)
  have JTX : 0 < N.u * (r * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (r + t - 1)) + (N.a + N.u - 1) * (N.c₁ + r * N.c₃) :=
    add_pos (mul_pos S.u JTK) (mul_pos au cr)
  have JTY : 0 < N.v * (r * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (r + t - 1)) + N.b * (1 - N.c₁ - N.c₂ - N.c₃ - N.c₃ * (r + t - 1)) +
      (N.b + N.v - 1) * (N.c₁ + r * N.c₃) :=
    add_pos (add_pos (mul_pos S.v JTK) (mul_pos S.b JTI)) (mul_pos bv cr)
  have TIX : 0 < N.u * (t * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (r + t - 1)) + N.a * (1 - N.c₁ - N.c₂ - N.c₃ - N.c₃ * (r + t - 1)) +
      (N.a + N.u - 1) * (N.c₂ + t * N.c₃) :=
    add_pos (add_pos (mul_pos S.u TIK) (mul_pos S.a JTI)) (mul_pos au ct)
  have TIY : 0 < N.v * (t * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (r + t - 1)) + (N.b + N.v - 1) * (N.c₂ + t * N.c₃) :=
    add_pos (mul_pos S.v TIK) (mul_pos bv ct)
  have side : ∀ i : Fin 4, Side N ![0, 1, 0] ![-1, 0, -1] (![0, 1, 2, 4] i) (![0, 1, 2, 4] (i + 1)) := by
    have s01 : Side N ![0, 1, 0] ![-1, 0, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of one_pos
      · left_of S.u
      · left_of S.v
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq pq ?_; sidecalc
      · left_of S.c₃
    have s12 : Side N ![0, 1, 0] ![-1, 0, -1] 1 2 := by
      intro j j1 j2
      fin_cases j
      · left_of one_pos
      · exact absurd rfl j1
      · exact absurd rfl j2
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq au ?_; sidecalc
      · left_of S.b
      · left_of S.p
      · left_of S.c₁
    have s24 : Side N ![0, 1, 0] ![-1, 0, -1] 2 4 := by
      intro j j1 j2
      fin_cases j
      · left_of bv
      · left_of S.b
      · exact absurd rfl j1
      · left_of (mul_pos S.b (sub_pos.2 hu))
      · exact absurd rfl j2
      · left_of KYZ
      · left_of KYT
    have s40 : Side N ![0, 1, 0] ![-1, 0, -1] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of S.v
      · left_of bv
      · left_of YIX
      · exact absurd rfl j1
      · left_of (mul_pos S.v p')
      · left_of YIT
    intro i
    fin_cases i
    exacts [s01, s12, s24, s40]
  have side' : ∀ i : Fin 4, Side N ![-r, -t, 1] 0 (![0, 5, 1, 6] i) (![0, 5, 1, 6] (i + 1)) := by
    have t05 : Side N ![-r, -t, 1] 0 0 5 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of pq
      · left_of IZK
      · left_of IZX
      · left_of E1
      · exact absurd rfl j2
      · left_of IZT
    have t51 : Side N ![-r, -t, 1] 0 5 1 := by
      intro j j1 j2
      fin_cases j
      · left_of pq
      · exact absurd rfl j2
      · left_of ZJK
      · left_of E2
      · left_of ZJY
      · exact absurd rfl j1
      · left_of ZJT
    have t16 : Side N ![-r, -t, 1] 0 1 6 := by
      intro j j1 j2
      fin_cases j
      · left_of JTI
      · exact absurd rfl j1
      · left_of JTK
      · left_of JTX
      · left_of JTY
      · left_of ZJT
      · exact absurd rfl j2
    have t60 : Side N ![-r, -t, 1] 0 6 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of JTI
      · left_of TIK
      · left_of TIX
      · left_of TIY
      · left_of IZT
      · exact absurd rfl j1
    intro i
    fin_cases i
    exacts [t05, t51, t16, t60]
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 2, 4] i)) (N.e (![0, 1, 2, 4] (i + 1))) (N.e (![0, 1, 2, 4] (i + 2))) ![0, 1, 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq zero_le_one ?_; sidecalc
    · refine le_of_le_of_eq S.b.le ?_; sidecalc
    · refine le_of_le_of_eq bv.le ?_; sidecalc
    · refine le_of_le_of_eq S.v.le ?_; sidecalc
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 1, 2, 4] i)) (N.e (![0, 1, 2, 4] (i + 1))) (N.e (![0, 1, 2, 4] (i + 2))) ![-r, -t, 1] < 0 := by
    intro i
    fin_cases i
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos rt); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (sub_pos.2 h2)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos t0 bv)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos h4); sidecalc
  have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 1, 6] i)) (N.e (![0, 5, 1, 6] (i + 1))) (N.e (![0, 5, 1, 6] (i + 2))) ![0, 1, 0] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.p S.c₃).le ?_; sidecalc
    · refine le_of_le_of_eq S.c₃.le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos p' S.c₃).le ?_; sidecalc
  exact two_views hD ![0, 1, 0] ![-r, -t, 1] ![-1, 0, -1] ⟨1, by simp⟩ ⟨2, by simp⟩ ![0, 1, 2, 4] ![0, 5, 1, 6] (by decide) (by decide)
    (by decide) (by decide) side side' pos neg pos' A

/-- **The vector `J` and the common line of the faces `IYZ` and `JXZ`.** Let `U = (Ux, Uy, Uz)` be the vector on this line, as given in the
statement. Suppose `u < 1`, `p < 1` and:
* `t2`: the second turn of the outline `I`, `J`, `K`, `Y` is negative at `U`;
* `TIJ`: the tip is inside of the side `J T` of the outline `I`, `Z`, `J`, `T`.

Then the solid is locally Rupert, and so is every linear image of it. -/
theorem star_J (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (hu : N.u < 1) (hp : N.p < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (JXZ : N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u) {Ux Uy Uz : ℝ}
    (hx : Ux = N.p * (N.v * (1 - N.p) * (1 - N.a) - N.u * N.q * (1 - N.b)))
    (hy : Uy = N.q * (N.u * (1 - N.b) * (1 - N.q) - N.v * N.p * (1 - N.a)))
    (hz : Uz = N.u * N.v * (N.p + N.q - 1))
    (t2 : (1 - N.v) * Ux + N.b * (Uy + Uz) < 0) (TIJ : 0 < N.c₃ * (Ux + Uy) + (1 - N.c₁ - N.c₂) * Uz)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have p' := sub_pos.2 hp
  have Uz0 : 0 < Uz := hz ▸ mul_pos (mul_pos S.u S.v) pq
  obtain ⟨r, hr⟩ : ∃ r, r = -Ux / Uz := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = -Uy / Uz := ⟨_, rfl⟩
  have rx : Ux = -(r * Uz) := by rw [hr]; field_simp
  have ty : Uy = -(t * Uz) := by rw [ht]; field_simp
  -- `Y` is on the line `I Z` and `X` is on the line `Z J`
  have E1 : N.q * (1 - N.b - r * N.v) - (1 - N.p) * t * N.v = 0 := by
    rw [hr, ht]
    field_simp
    rw [hx, hy, hz]
    ring
  have E2 : N.p * (1 - N.a - t * N.u) - (1 - N.q) * r * N.u = 0 := by
    rw [hr, ht]
    field_simp
    rw [hx, hy, hz]
    ring
  have h2 : N.b * (1 - t) < (1 - N.v) * r := by
    have : Uz * (N.b * (1 - t) - (1 - N.v) * r) < 0 := by
      rw [rx, ty] at t2
      linarith
    exact sub_neg.1 (neg_of_mul_neg_right this Uz0.le)
  have T : 0 < 1 - N.c₁ - N.c₂ - N.c₃ * (r + t) := by
    have : 0 < Uz * (1 - N.c₁ - N.c₂ - N.c₃ * (r + t)) := by
      rw [rx, ty] at TIJ
      linarith
    exact pos_of_mul_pos_right this Uz0.le
  have t0 : 0 < t := by
    have k : 0 < N.q * N.b - (1 - N.v) * (1 - N.p) := by
      have : (1 - N.v) * (1 - N.p) < N.q * N.b := by
        rcases le_or_gt N.v 1 with h | h
        · exact mul_lt_mul'' (by linarith) (by linarith [S.pq]) (sub_nonneg.2 h) p'.le |>.trans_eq (mul_comm _ _)
        · exact (mul_neg_of_neg_of_pos (sub_neg.2 h) p').trans (mul_pos S.q S.b)
      linarith
    have h : 0 < t * (N.v * (N.q * N.b - (1 - N.v) * (1 - N.p))) := by
      have := mul_pos S.q (sub_pos.2 h2)
      have := mul_pos S.v this
      have := mul_pos S.q bv
      have e := congrArg ((1 - N.v) * ·) E1
      linarith
    exact pos_of_mul_pos_left h (mul_pos S.v k).le
  have ZJK : 0 < N.p * (1 - t) - (1 - N.q) * r := by
    have : 0 < N.u * (N.p * (1 - t) - (1 - N.q) * r) := by
      have := mul_pos S.p au
      linarith
    exact pos_of_mul_pos_right this S.u.le
  have r0 : 0 < r := by
    by_contra hr0
    have r0' : r ≤ 0 := not_lt.1 hr0
    have rt : 0 < 1 - r - t := by
      by_contra h
      have h' : 1 - t ≤ r := by linarith [not_lt.1 h]
      have := mul_le_mul_of_nonneg_left h' S.p.le
      have := mul_nonpos_of_nonneg_of_nonpos pq.le r0'
      linarith
    obtain ⟨d, hd⟩ : ∃ d, N.q * d = 1 - N.p := ⟨(1 - N.p) / N.q, mul_div_cancel₀ _ S.q.ne'⟩
    obtain ⟨h, hh⟩ : ∃ h, N.p * h = 1 - N.q := ⟨(1 - N.q) / N.p, mul_div_cancel₀ _ S.p.ne'⟩
    have d0 : 0 ≤ d := (pos_of_mul_pos_right (hd ▸ p') S.q.le).le
    have d1 : d < 1 := by
      have : N.q * d < N.q * 1 := by linarith [S.pq]
      exact lt_of_mul_lt_mul_left this S.q.le
    have h1 : h < 1 := by
      have : N.p * h < N.p * 1 := by linarith [S.pq]
      exact lt_of_mul_lt_mul_left this S.p.le
    have hd1 : 0 < 1 - h * d := by
      rcases le_or_gt h 0 with h0 | h0
      · linarith [mul_nonpos_of_nonpos_of_nonneg h0 d0]
      · have := mul_le_mul_of_nonneg_left d1.le h0.le
        linarith
    have ve : N.v * (r + d * t) = 1 - N.b := by
      have : N.q * (N.v * (r + d * t)) = N.q * (1 - N.b) := by
        have e : N.q * d * (t * N.v) = (1 - N.p) * (t * N.v) := by rw [hd]
        linear_combination E1.symm + e
      exact mul_left_cancel₀ S.q.ne' this
    -- the face `JXZ`, at `Y` and the side `Z J`
    have G1 : N.v * (t * (1 - h * d)) < 1 - h := by
      have face : 0 < N.p - N.b * (1 - N.q) - N.v * (N.p * t + (1 - N.q) * r) := by
        have : 0 < N.u * (N.p - N.b * (1 - N.q) - N.v * (N.p * t + (1 - N.q) * r)) := by
          have e := congrArg (N.v * ·) E2
          linarith
        exact pos_of_mul_pos_right this S.u.le
      have : N.p * (N.v * (t * (1 - h * d))) < N.p * (1 - h) := by
        have eb : N.b = 1 - N.v * (r + d * t) := by linarith
        rw [eb, ← hh] at face
        linarith
      exact lt_of_mul_lt_mul_left this S.p.le
    have G2 : 1 - r - t < N.v * (-r + (r + d * t) * (1 - t)) := by
      have eb : N.b = 1 - N.v * (r + d * t) := by linarith
      rw [eb] at h2
      linarith
    have G3 : 0 < 1 - t - h * r := by
      have : 0 < N.p * (1 - t - h * r) := by
        have e : N.p * h * r = (1 - N.q) * r := by rw [hh]
        linarith
      exact pos_of_mul_pos_right this S.p.le
    have K : 0 < -r + (r + d * t) * (1 - t) := pos_of_mul_pos_right (rt.trans G2) S.v.le
    have c1 := mul_lt_mul_of_pos_right G2 (mul_pos t0 hd1)
    have c2 := mul_lt_mul_of_pos_left G1 K
    have c3 := mul_pos (mul_pos t0 (sub_pos.2 d1)) G3
    linarith
  -- the step off the two planes
  have key : ∀ᶠ τ : ℝ in 𝓝[>] 0, IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    obtain ⟨x, hx'⟩ : ∃ x, x = N.p * N.u - N.v * (1 - N.p) := ⟨_, rfl⟩
    obtain ⟨y, hy'⟩ : ∃ y, y = N.q * N.v - N.u * (1 - N.q) := ⟨_, rfl⟩
    have e1 := ev_pos (-x) r0
    have e2 := ev_pos (-y) t0
    have e3 := ev_pos (-((1 - N.v) * x + N.b * y)) (sub_pos.2 h2)
    have e4 := ev_pos (N.c₃ * (x + y)) T
    filter_upwards [H, e1, e2, e3, e4] with τ τ0 e1 e2 e3 e4
    have i := mul_pos τ0 (mul_pos (mul_pos S.u S.v) pq)
    refine views_J hD S hu hp IYZ JXZ (r + τ * -x) (t + τ * -y) e1 e2 ?_ ?_ (by linarith) (by linarith) A
    · refine i.trans_eq ?_
      rw [hx', hy']
      linear_combination -E1
    · refine i.trans_eq ?_
      rw [hx', hy']
      linear_combination -E2
  exact key.exists.choose_spec

/-! ## Examples -/

/-- The hypotheses of `views_minusK` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨19 / 10, 7 / 10, 1 / 10, 23 / 10, 7 / 10, 9 / 10, 1 / 10, 3 / 10, 1 / 20⟩ P i)) := by
  refine views_minusK hD ?_ ?_ ?_ ?_ ?_ (212 / 1000) (857 / 1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_, ?_⟩) A
  · constructor <;> norm_num
  all_goals norm_num

/-- The hypotheses of `star_minusK` with `M < 0 < R, S` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨19 / 10, 7 / 10, 1 / 10, 23 / 10, 7 / 10, 9 / 10, 1 / 10, 3 / 10, 1 / 20⟩ P i)) := by
  refine star_minusK hD ?_ ?_ ?_ ?_ ?_ (623 / 2850) (2507 / 2850) ?_ ?_ ?_ ?_ (Or.inl ⟨?_, ?_, ?_⟩) A
  · constructor <;> norm_num
  all_goals norm_num

/-- The hypotheses of `star_minusK` with `R, S < 0` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨13 / 5, 1 / 5, 3 / 10, 8 / 5, 1 / 2, 8 / 5, 1 / 5, 1 / 10, 2 / 5⟩ P i)) := by
  refine star_minusK hD ?_ ?_ ?_ ?_ ?_ (37 / 520) (251 / 520) ?_ ?_ ?_ ?_ (Or.inr ⟨?_, ?_⟩) A
  · constructor <;> norm_num
  all_goals norm_num

/-- The hypotheses of `star_J` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨7 / 10, 2 / 5, 7 / 10, 4 / 5, 3 / 5, 23 / 10, 1 / 10, 3 / 20, 1 / 5⟩ P i)) := by
  refine star_J hD ?_ ?_ ?_ ?_ ?_ rfl rfl rfl ?_ ?_ A
  · constructor <;> norm_num
  all_goals norm_num

/-- A point on the line of a side, on the left after the tilt. -/
local macro "tilt_of" h:term : tactic => `(tactic| (right; constructor; · sidecalc
                                                    · refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A negative turn: minus the given positive number. -/
local macro "neg_of" h:term : tactic => `(tactic| (refine lt_of_eq_of_lt ?_ (neg_neg_of_pos $h); sidecalc))

/-! ## Tilts of both views, and a common half for the two large coefficients -/

/-- `two_views` with tilts of both views. -/
theorem two_views_tilt (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (w u d d' : Fin 3 → ℝ) (hw : ∃ i, w i ≠ 0) (hu : ∃ i, u i ≠ 0) {k l : ℕ}
    (c : Fin (k + 3) → Fin 7) (c' : Fin (l + 3) → Fin 7) (hc : Function.Injective c) (hc' : Function.Injective c')
    (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (next' : ∀ i, c' (i + 2) ≠ c' i ∧ c' (i + 2) ≠ c' (i + 1))
    (side : ∀ i, Side N w d (c i) (c (i + 1))) (side' : ∀ i, Side N u d' (c' i) (c' (i + 1)))
    (pos : ∀ i, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) w)
    (neg : ∀ i, cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) u < 0)
    (pos' : ∀ i, 0 ≤ cdet (N.e (c' i)) (N.e (c' (i + 1))) (N.e (c' (i + 2))) w)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  let B := fun (i : Fin (k + 3)) (z : Fin 3 → ℝ) => cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z
  let lam := ∑ i, B i w / -B i u
  have term : ∀ i, 0 ≤ B i w / -B i u := fun i => div_nonneg (pos i) (neg_nonneg.2 (neg i).le)
  have lam0 : 0 ≤ lam := sum_nonneg fun i _ => term i
  have opp : ∀ i, 0 ≤ B i (fun j => -(w j + lam * u j)) := by
    intro i
    have h : B i w / -B i u ≤ lam := single_le_sum (fun j _ => term j) (mem_univ i)
    rw [div_le_iff₀ (neg_pos.2 (neg i))] at h
    have e : B i (fun j => -(w j + lam * u j)) = lam * -B i u - B i w := by
      simp only [B, cdet]; ring
    rw [e]
    exact sub_nonneg.2 h
  have m : -(vec P w + lam • vec P u) = vec P (fun j => -(w j + lam * u j)) := by
    simp only [vec]
    module
  exact locallyRupert_of_two_rows (pt N P) c c' (vec P w) (vec P u) lam hc hc' lam0 (vec_ne hD hw)
    (m ▸ tilt_mem hD hw c next side _ opp) (tilt_mem (N := N) (P := P) (d := d') hD hu c' next' side' w pos') A

/-- A number just below `(v - u (1 - b)) / (a (1 - b))`. -/
theorem pick_k (S : Base N) (b1 : N.b < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (h : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.c₂ * (N.v - N.u * (1 - N.b))) :
    ∃ k, 1 - N.c₁ - N.c₃ < N.c₂ * k ∧ N.v * (1 - N.p) < k * N.q * (1 - N.b) ∧
      N.b * N.u + N.p * N.v - N.p * N.u < k * (N.a * N.p + N.b * N.q - N.a * N.b) ∧ N.a * (1 - N.b) * k < N.v - N.u * (1 - N.b) := by
  have b' := sub_pos.2 b1
  have a0 := S.a
  obtain ⟨K, hK⟩ : ∃ K, N.a * (1 - N.b) * K = N.v - N.u * (1 - N.b) :=
    ⟨(N.v - N.u * (1 - N.b)) / (N.a * (1 - N.b)), mul_div_cancel₀ _ (mul_pos a0 b').ne'⟩
  have A : 0 < N.c₂ * K - (1 - N.c₁ - N.c₃) := by
    have : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.a * (1 - N.b) * (N.c₂ * K) := by
      linear_combination h - N.c₂ * hK
    exact sub_pos.2 (lt_of_mul_lt_mul_left this (mul_pos a0 b').le)
  have B : 0 < K * N.q * (1 - N.b) - N.v * (1 - N.p) := by
    have : N.a * (N.v * (1 - N.p)) < N.a * (K * N.q * (1 - N.b)) := by
      have e := congrArg (N.q * ·) hK
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this a0.le)
  have C : 0 < K * (N.a * N.p + N.b * N.q - N.a * N.b) - (N.b * N.u + N.p * N.v - N.p * N.u) := by
    have : 0 < N.a * (1 - N.b) * (K * (N.a * N.p + N.b * N.q - N.a * N.b) - (N.b * N.u + N.p * N.v - N.p * N.u)) := by
      have := mul_pos S.b (sub_pos.2 IYZ)
      have e := congrArg ((N.a * N.p + N.b * N.q - N.a * N.b) * ·) hK
      linarith
    exact pos_of_mul_pos_right this (mul_pos a0 b').le
  have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  have e1 := Lex.ev (m₁ := -N.c₂) (Or.inl A)
  have e2 := Lex.ev (m₁ := -(N.q * (1 - N.b))) (Or.inl B)
  have e3 := Lex.ev (m₁ := -(N.a * N.p + N.b * N.q - N.a * N.b)) (Or.inl C)
  obtain ⟨τ, τ0, e1, e2, e3⟩ := (H.and (e1.and (e2.and e3))).exists
  have := mul_pos τ0 (mul_pos a0 b')
  exact ⟨K - τ, by linarith, by linarith, by linarith, by linarith⟩

/-- **A first view with the outline `I`, `J`, `X`, `Y`.** Suppose `a ≥ 1`, `b < 1`, the face `I Y Z`, and
`a (1 - b) (1 - c₁ - c₃) < c₂ (v - u (1 - b))`. Let `w` be a view with the outline `I`, `J`, `X`, `Y`, or a limit of such views, at which no
turn of `I`, `Z`, `X`, `K` is negative. Then the solid is locally Rupert. The second view is `(0, -1, k)` with the outline `I`, `Z`, `X`,
`K`. This serves both `u ≥ 1 > v` (`TwoRowStar.sameRow_one`) and `u < 1 ≤ v` (`chainRow_b`). -/
theorem second_IZXK (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : 1 ≤ N.a) (b1 : N.b < 1) (p1 : N.p < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (h : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.c₂ * (N.v - N.u * (1 - N.b)))
    (w d : Fin 3 → ℝ) (hw : ∃ i, w i ≠ 0)
    (side : ∀ i : Fin 4, Side N w d (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)))
    (pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) w)
    (pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2))) w)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := pick_k S b1 IYZ h
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 b1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  have k0 : 0 < k := pos_of_mul_pos_right (c13.trans hk1) S.c₂.le
  have k1 : 0 < k - 1 := by
    have : N.c₂ * 1 < N.c₂ * k := by linarith [S.sum]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
  have kq : 0 < k * N.q + N.p - 1 := by
    have := mul_pos (show 0 < k - 1 from k1) S.q
    linarith
  have ha : 0 < N.a * k - k + N.u := by
    have := mul_nonneg k0.le (sub_nonneg.2 a1)
    linarith [S.u]
  have ha' : 0 < N.a * k + N.u - 1 := by
    have := mul_nonneg k0.le (sub_nonneg.2 a1)
    linarith [S.u]
  have vk : 0 < N.v - k * (1 - N.b) := by
    have := mul_nonneg (mul_nonneg k0.le b'.le) (sub_nonneg.2 a1)
    have := mul_nonneg S.u.le b'.le
    linarith
  have side' : ∀ i : Fin 4, Side N ![0, -1, k] ![1, 0, 0] (![0, 5, 3, 2] i) (![0, 5, 3, 2] (i + 1)) := by
    have T06 : 0 < k * N.q * (1 - N.c₁) - (1 - N.p) * (N.c₂ * k + N.c₃) := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₂ + N.c₃ < 1 - N.c₁ by linarith [S.sum]) (mul_pos k0 S.q)
      have h2 := mul_nonneg (mul_nonneg S.c₂.le k0.le) pq.le
      have h3 := mul_pos S.c₃ kq
      linarith
    have X : 0 < N.a * k * N.p - N.a * k + k * N.q + N.p * N.u - N.u := by
      have qa : 0 < N.q - N.a * (1 - N.p) := by
        have : N.v * (N.a * (1 - N.p)) < N.v * N.q := by
          have := mul_pos (mul_pos S.u S.q) b'
          linarith
        exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
      have : 0 < N.q * (1 - N.b) * (k * (N.q - N.a * (1 - N.p)) - N.u * (1 - N.p)) := by
        have p' : 0 ≤ 1 - N.p := (sub_pos.2 p1).le
        have h1 := mul_lt_mul_of_pos_right hk2 qa
        have h2 := mul_le_mul_of_nonneg_left IYZ.le p'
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
      · left_of (show 0 < k * N.q * (1 - N.b) - N.v * (1 - N.p) by linarith)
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
      · left_of (show 0 < N.c₁ + N.c₂ * k + N.c₃ - 1 by linarith)
    intro i
    fin_cases i
    exacts [s05, s53, s32, s20]
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![0, -1, k] < 0 := by
    intro i
    fin_cases i
    · neg_of ha
    · neg_of (mul_pos S.b ha)
    · neg_of (show 0 < N.v - N.u * (1 - N.b) - N.a * (1 - N.b) * k by linarith)
    · neg_of vk
  exact two_views_tilt hD w ![0, -1, k] d ![1, 0, 0] hw ⟨1, by simp⟩ ![0, 1, 3, 4] ![0, 5, 3, 2] (by decide) (by decide)
    (by decide) (by decide) side side' pos neg pos' A

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

theorem sixVerticesAndATipWithALargeCoefficientAndTwoViewsAreLocallyRupert :
    SixVerticesAndATipWithALargeCoefficientAndTwoViewsAreLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ r t hP u0 b0 v0 p0 q0 c10 c20 c30 csum pq bv ha hb IYZ KXY r0 t0 eIY eYK h1 h2 h3 h4 RS
  have e : ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i := by
    funext i
    fin_cases i <;> simp [pt, vec, Nums.e]
  have hD : det3 (P 0) (P 1) (P 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [e]
  have S : Base ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
    ⟨zero_lt_one.trans_le ha, u0, b0, v0, p0, q0, c10, c20, c30, csum, pq, lt_add_of_le_of_pos ha u0, bv⟩
  exact views_minusK hD S ha hb IYZ KXY r t r0 t0 eIY eYK h1 h2 h3 h4 RS (LinearEquiv.refl ℝ ℝ³)

end MinimalityExtra
