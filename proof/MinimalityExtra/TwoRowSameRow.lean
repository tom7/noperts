module

public import MinimalityExtra.TwoRowFaces

/-!
# Six vertices and a tip: two large coefficients in one row

The notation is that of `MinimalityExtra/TwoRowFaces.lean`: the origin is the common point of the three planes `J K X`, `I K Y`, `I J Z`, where
`I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are
numbered `I, J, K, X, Y, Z, T` from `0` to `6`. Here `a ≥ 1`, `u ≥ 1` and `b, v, p, q < 1`.

Each of the pieces uses two views and `locallyRupert_of_two_rows`: four theorems `sameRow_one` to `sameRow_four` and their mirror images
(`J ↔ K`, `Y ↔ Z`). The theorems about the points are at the end of the file. The statement
`SixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyEightInequalitiesUnlessLocallyRupert`, which collects
the eight of them, is in `MinimalityExtra.lean`.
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

/-- Two large coefficients in one row. The inequality `IYZ` is that of the face `I Y Z`. -/
structure SameRow (N : Nums) : Prop extends Base N where
  a1 : 1 ≤ N.a
  u1 : 1 ≤ N.u
  b1 : N.b < 1
  v1 : N.v < 1
  p1 : N.p < 1
  q1 : N.q < 1
  IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q

/-- `two_views` with a tilt of the second view. -/
private theorem two_views' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (w u d d' : Fin 3 → ℝ) (hw : ∃ i, w i ≠ 0) (hu : ∃ i, u i ≠ 0) {k l : ℕ}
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

/-! ## The first piece -/

/-- A number just below `(v - u (1 - b)) / (a (1 - b))`. -/
private theorem pick_k (S : SameRow N) (h : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.c₂ * (N.v - N.u * (1 - N.b))) :
    ∃ k, 1 - N.c₁ - N.c₃ < N.c₂ * k ∧ N.v * (1 - N.p) < k * N.q * (1 - N.b) ∧
      N.b * N.u + N.p * N.v - N.p * N.u < k * (N.a * N.p + N.b * N.q - N.a * N.b) ∧ N.a * (1 - N.b) * k < N.v - N.u * (1 - N.b) := by
  have b' := sub_pos.2 S.b1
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
      linarith [S.IYZ]
    exact sub_pos.2 (lt_of_mul_lt_mul_left this a0.le)
  have C : 0 < K * (N.a * N.p + N.b * N.q - N.a * N.b) - (N.b * N.u + N.p * N.v - N.p * N.u) := by
    have : 0 < N.a * (1 - N.b) * (K * (N.a * N.p + N.b * N.q - N.a * N.b) - (N.b * N.u + N.p * N.v - N.p * N.u)) := by
      have := mul_pos S.b (sub_pos.2 S.IYZ)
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

/-- **The first piece.** If `a (1 - b) (1 - c₁ - c₃) < c₂ (v - u (1 - b))`, then the solid is locally Rupert, and so is every linear image of it.
The two views are `(b (u - 1), a (1 - v), 0)`, with the outline `I`, `J`, `X`, `Y`, and `(0, -1, k)`, with the outline `I`, `Z`, `X`, `K`. -/
theorem sameRow_one (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h : N.a * (1 - N.b) * (1 - N.c₁ - N.c₃) < N.c₂ * (N.v - N.u * (1 - N.b)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := pick_k S h
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have v' := sub_pos.2 S.v1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have uv : 0 < N.u - N.v := by linarith [S.u1, S.v1]
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  have k0 : 0 < k := pos_of_mul_pos_right (c13.trans hk1) S.c₂.le
  have k1 : 0 < k - 1 := by
    have : N.c₂ * 1 < N.c₂ * k := by linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
  have kq : 0 < k * N.q + N.p - 1 := by
    have : (1 - N.p) * (1 - N.b) < k * N.q * (1 - N.b) := by
      have := mul_nonneg p'.le (sub_nonneg.2 (show 1 - N.b ≤ N.v by linarith))
      linarith
    have := lt_of_mul_lt_mul_right this b'.le
    linarith
  have ha : 0 < N.a * k - k + N.u := by
    have := mul_nonneg k0.le (sub_nonneg.2 S.a1)
    linarith [S.u]
  have ha' : 0 < N.a * k + N.u - 1 := by
    have := mul_pos S.a k0
    linarith
  have vk : 0 < N.v - k * (1 - N.b) := by
    have := mul_nonneg (mul_nonneg k0.le b'.le) (sub_nonneg.2 S.a1)
    have := mul_nonneg S.u.le b'.le
    linarith
  have W : 0 < N.a * (1 - N.v) + N.b * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos S.a v') (mul_nonneg S.b.le u')
  have bp : 0 < N.b - N.p * (1 - N.v) := by
    have := mul_nonneg p'.le v'.le
    linarith
  have side : ∀ i : Fin 4, Side N ![N.b * (N.u - 1), N.a * (1 - N.v), 0] ![1, 0, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
    have s01 : Side N ![N.b * (N.u - 1), N.a * (1 - N.v), 0] ![1, 0, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of W
      · left_of (mul_pos S.u W)
      · left_of (mul_pos S.v W)
      · tilt_of pq
      · left_of (mul_pos S.c₃ W)
    have s13 : Side N ![N.b * (N.u - 1), N.a * (1 - N.v), 0] ![1, 0, -1] 1 3 := by
      have Z : 0 < N.u * (N.a * N.p * (1 - N.v) + N.b * (N.u - 1) * (1 - N.q)) :=
        mul_pos S.u (add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a S.p) v') (mul_nonneg (mul_nonneg S.b.le u') q'.le))
      have T : 0 < N.b * (N.u - 1) * (N.c₃ * (N.a - 1) + N.u * (1 - N.c₂)) + N.a * N.c₁ * N.u * (1 - N.v) := by
        have c2 : 0 < 1 - N.c₂ := by linarith [S.sum, S.c₁, S.c₃]
        refine add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg S.b.le u') (add_nonneg ?_ (mul_pos S.u c2).le))
          (mul_pos (mul_pos (mul_pos S.a S.c₁) S.u) v')
        exact mul_nonneg S.c₃.le (sub_nonneg.2 S.a1)
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.u W)
      · exact absurd rfl j1
      · rcases S.u1.lt_or_eq with h1 | h1
        · left_of (mul_pos (mul_pos S.b (sub_pos.2 h1)) au)
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq au ?_; sidecalc
      · exact absurd rfl j2
      · left_of (mul_pos (mul_pos S.b uv) au)
      · left_of Z
      · left_of T
    have s34 : Side N ![N.b * (N.u - 1), N.a * (1 - N.v), 0] ![1, 0, -1] 3 4 := by
      have Z : 0 < (N.u - N.v) * (N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1)) :=
        mul_pos uv (add_pos_of_pos_of_nonneg (mul_pos S.a bp) (mul_nonneg (mul_pos S.b S.q).le u'))
      have T : 0 < (N.u - N.v) * (N.a * (N.b * (1 - N.c₃) - N.c₁ * (1 - N.v)) + N.b * N.c₂ * (N.u - 1)) := by
        have : 0 < N.b * (1 - N.c₃) - N.c₁ * (1 - N.v) := by
          have := mul_lt_mul_of_pos_right (show 1 - N.v < N.b by linarith) S.c₁
          have := mul_pos S.b (show 0 < 1 - N.c₁ - N.c₃ from c13)
          linarith
        exact mul_pos uv (add_pos_of_pos_of_nonneg (mul_pos S.a this) (mul_nonneg (mul_pos S.b S.c₂).le u'))
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos (mul_pos S.a uv) bv)
      · left_of (mul_pos (mul_pos S.b uv) au)
      · tilt_of (mul_pos S.a bv)
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have s40 : Side N ![N.b * (N.u - 1), N.a * (1 - N.v), 0] ![1, 0, -1] 4 0 := by
      have Z : 0 < N.v * (N.a * (1 - N.p) * (1 - N.v) + N.b * N.q * (N.u - 1)) :=
        mul_pos S.v (add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a p') v') (mul_nonneg (mul_pos S.b S.q).le u'))
      have T : 0 < N.a * (1 - N.v) * (N.v * (1 - N.c₁) - N.c₃ * (1 - N.b)) + N.b * N.c₂ * N.v * (N.u - 1) := by
        have : 0 < N.v * (1 - N.c₁) - N.c₃ * (1 - N.b) := by
          have := mul_lt_mul_of_pos_left (show 1 - N.b < N.v by linarith) S.c₃
          have := mul_pos S.v c13
          linarith
        exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a v') this) (mul_nonneg (mul_pos (mul_pos S.b S.c₂) S.v).le u')
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of (mul_pos S.v W)
      · left_of (mul_pos (mul_pos S.a v') bv)
      · left_of (mul_pos (mul_pos S.a uv) bv)
      · exact absurd rfl j1
      · left_of Z
      · left_of T
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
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
          linarith [S.IYZ]
        exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
      have : 0 < N.q * (1 - N.b) * (k * (N.q - N.a * (1 - N.p)) - N.u * (1 - N.p)) := by
        have h1 := mul_lt_mul_of_pos_right hk2 qa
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
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2)))
      ![N.b * (N.u - 1), N.a * (1 - N.v), 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq (mul_pos S.u W).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.b uv) au).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.a uv) bv).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.v W).le ?_; sidecalc
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![0, -1, k] < 0 := by
    intro i
    fin_cases i
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos ha); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos S.b ha)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (show 0 < N.v - N.u * (1 - N.b) - N.a * (1 - N.b) * k by linarith)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos vk); sidecalc
  have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] i)) (N.e (![0, 5, 3, 2] (i + 1))) (N.e (![0, 5, 3, 2] (i + 2)))
      ![N.b * (N.u - 1), N.a * (1 - N.v), 0] := by
    have Z : 0 < N.a * (1 - N.p) * (1 - N.v) + N.b * N.q * (N.u - 1) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a p') v') (mul_nonneg (mul_pos S.b S.q).le u')
    intro i
    fin_cases i
    · refine le_of_le_of_eq (mul_pos S.u Z).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_nonneg u' (add_nonneg (mul_pos S.a bp).le (mul_nonneg (mul_pos S.b S.q).le u'))) ?_; sidecalc
    · refine le_of_le_of_eq (mul_nonneg (mul_nonneg S.a.le u') bv.le) ?_; sidecalc
    · refine le_of_le_of_eq Z.le ?_; sidecalc
  have neZ : ∃ i, (![N.b * (N.u - 1), N.a * (1 - N.v), 0] : Fin 3 → ℝ) i ≠ 0 := ⟨1, by simpa using (mul_pos S.a v').ne'⟩
  exact two_views' hD _ ![0, -1, k] ![1, 0, -1] ![1, 0, 0] neZ ⟨1, by simp⟩ ![0, 1, 3, 4] ![0, 5, 3, 2] (by decide) (by decide)
    (by decide) (by decide) side side' pos neg pos' A

/-! ## The second piece -/

/-- The turn of `X`, `Z`, `J` at the second view of the second piece. -/
private def turnZ (N : Nums) (j : ℝ) : ℝ := N.a * N.a * N.p * N.v - N.a * N.a * N.p + N.a * N.b * j * N.p + N.a * N.b * N.q * N.u -
  N.a * N.b * N.u - N.a * N.p * N.v + N.a * N.p + N.b * j * N.p * N.u - N.b * j * N.p

/-- The second piece at a given `j`. The second view is `(-a b, a b j, a (1 - v) + b (u - 1) j)`, with the outline `J`, `K`, `X` or
`J`, `K`, `X`, `Z`. -/
private theorem two_at (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (j : ℝ) (j0 : 0 < j)
    (H : 0 < N.a * (N.b + N.v - 1) - N.b * j * (N.a * N.v + (1 - N.b) * (N.u - 1)))
    (F : 0 < N.a * ((N.a - 1) * (1 - N.v) + N.b * N.u) - N.b * j * (N.a + N.u - 1))
    (ja : 0 < N.a - N.b * j)
    (L1 : 0 < N.a * (1 - N.v) - N.a * N.b * (1 - j) + N.b * j * (N.u - 1))
    (L2 : 0 < N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * j * N.p * (N.a + N.u - 1))
    (L3 : 0 < N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * j * (N.a * N.p * N.v + (N.u - 1) * (N.p - N.b * (1 - N.q))))
    (T : 0 < N.c₁ * (N.a * (1 - N.v) + N.a * N.b * j + N.b * j * (N.u - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃))
    (FI : 0 < N.a * (1 - N.p) * (N.a * (1 - N.v) - N.b * j) + N.q * (N.a * N.b * N.u - N.a * (1 - N.v) - N.b * j * (N.u - 1)))
    (FO : 0 ≤ N.a * (N.b * N.u - N.p * (1 - N.v)) - N.b * j * N.p * (N.u - 1))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have v' := sub_pos.2 S.v1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have : 0 < N.q * (N.v - N.u * (1 - N.b)) := by
      have := mul_pos (mul_pos S.a S.v) p'
      linarith [S.IYZ]
    exact pos_of_mul_pos_right this S.q.le
  have uv : 0 < N.u - N.v := by linarith [S.u1, S.v1]
  have bp : 0 < N.b - N.p * (1 - N.v) := by
    have := mul_nonneg p'.le v'.le
    linarith
  have X5 : 0 < N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos S.a bp) (mul_nonneg (mul_pos S.b S.q).le u')
  have X6 : 0 < N.a * N.b * (1 - N.c₃) - N.a * N.c₁ * (1 - N.v) + N.b * N.c₂ * (N.u - 1) := by
    have : 0 < N.b * (1 - N.c₃) - N.c₁ * (1 - N.v) := by
      have := mul_lt_mul_of_pos_right (show 1 - N.v < N.b by linarith) S.c₁
      have := mul_pos S.b c13
      linarith
    have := add_pos_of_pos_of_nonneg (mul_pos S.a this) (mul_nonneg (mul_pos S.b S.c₂).le u')
    linarith
  have JI : 0 < N.a * (1 - N.v) + N.b * j * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos S.a v') (mul_nonneg (mul_pos S.b j0).le u')
  have side : ∀ i : Fin 4, Side N ![0, 1, 0] ![1, 0, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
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
      have Z : 0 < N.b * N.u - N.p * N.u + N.p * N.v := by
        have : 0 < (1 - N.b) * (N.b * N.u - N.p * N.u + N.p * N.v) := by
          rcases le_or_gt N.p N.b with h | h
          · have := mul_pos b' (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h) S.u.le) (mul_pos S.p S.v))
            linarith
          · have := mul_pos (sub_pos.2 h) vu
            have := mul_pos (mul_pos S.b S.v) p'
            linarith
        exact pos_of_mul_pos_right this b'.le
      have T : 0 < N.b * (N.u - N.c₃) - N.c₁ * (N.u - N.v) := by
        have h1 := mul_le_mul_of_nonneg_left (show N.u - N.v ≤ N.u * N.b by linarith) S.c₁.le
        have h2 : 0 < N.b * (N.u * (1 - N.c₁) - N.c₃) := by
          have := mul_nonneg u' (show 0 ≤ 1 - N.c₁ by linarith [S.c₂, S.c₃])
          exact mul_pos S.b (by linarith [S.c₂])
        linarith
      intro j j1 j2
      fin_cases j
      · left_of (show 0 < N.b * N.u - N.u + N.v by linarith)
      · left_of (mul_pos S.b S.u)
      · rcases S.u1.lt_or_eq with h1 | h1
        · left_of (mul_pos S.b (sub_pos.2 h1))
        · right; constructor
          · simp only [cdet, Nums.e, ← h1, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; ring
          · refine lt_of_lt_of_eq (mul_pos S.a bv) ?_; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of Z
      · left_of T
    have s40 : Side N ![0, 1, 0] ![1, 0, -1] 4 0 := by
      have T : 0 < N.v * (1 - N.c₁) - N.c₃ * (1 - N.b) := by
        have := mul_lt_mul_of_pos_left (show 1 - N.b < N.v by linarith) S.c₃
        have := mul_pos S.v c13
        linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of S.v
      · left_of bv
      · left_of vu
      · exact absurd rfl j1
      · left_of (mul_pos S.v p')
      · left_of T
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![0, 1, 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq S.u.le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.b S.u).le ?_; sidecalc
    · refine le_of_le_of_eq (show 0 ≤ N.b * N.u - N.u + N.v by linarith) ?_; sidecalc
    · refine le_of_le_of_eq S.v.le ?_; sidecalc
  have neg : ∀ i : Fin 4, cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2)))
      ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] < 0 := by
    intro i
    fin_cases i
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos F); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos (mul_pos S.b ja) au)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos (mul_pos S.a ja) bv)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos H); sidecalc
  have side12 : Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0] 1 2 := by
    intro i j1 j2
    fin_cases i
    · left_of L1
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of (mul_pos (mul_pos S.a S.b) au)
    · left_of (mul_pos (mul_pos (mul_pos S.b S.b) j0) au)
    · left_of L2
    · left_of T
  have side23 : Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0] 2 3 := by
    intro i j1 j2
    fin_cases i
    · left_of (mul_pos (mul_pos S.a S.a) bv)
    · left_of (mul_pos (mul_pos S.a S.b) au)
    · exact absurd rfl j1
    · exact absurd rfl j2
    · tilt_of (mul_pos S.a v')
    · left_of (mul_pos S.a X5)
    · left_of (mul_pos S.a X6)
  have ne : ∃ i, (![0, 1, 0] : Fin 3 → ℝ) i ≠ 0 := ⟨1, by simp⟩
  have neU : ∃ i, (![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] : Fin 3 → ℝ) i ≠ 0 :=
    ⟨0, by simpa using And.intro S.a.ne' S.b.ne'⟩
  rcases lt_or_ge 0 (turnZ N j) with E | E
  · unfold turnZ at E
    have side35 : Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0] 3 5 := by
      have FOp : 0 < N.a * N.b * (j * N.p + N.q * N.u) - N.a * N.a * N.p * (1 - N.v) := by linarith
      have T35 : 0 < N.c₁ * (N.a * (1 - N.p) * (N.a * (1 - N.v) - N.b * j) + N.q * (N.a * N.b * N.u - N.a * (1 - N.v) - N.b * j * (N.u - 1))) +
          N.c₂ * turnZ N j + N.c₃ * (N.a * (N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1))) +
          (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.b * (j * N.p + N.q * N.u) - N.a * N.a * N.p * (1 - N.v)) := by
        unfold turnZ
        exact add_pos (add_pos (add_pos (mul_pos S.c₁ FI) (mul_pos S.c₂ E)) (mul_pos S.c₃ (mul_pos S.a X5))) (mul_pos s0 FOp)
      unfold turnZ at T35
      intro i j1 j2
      fin_cases i
      · left_of FI
      · left_of E
      · left_of (mul_pos S.a X5)
      · exact absurd rfl j1
      · left_of (mul_pos ja X5)
      · exact absurd rfl j2
      · left_of T35
    have side51 : Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0] 5 1 := by
      have T51 : 0 < N.c₁ * ((N.p + N.q - 1) * (N.a * (1 - N.v) + N.b * j * (N.u - 1))) +
          N.c₃ * (N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * j * N.p * (N.a + N.u - 1)) +
          (1 - N.c₁ - N.c₂ - N.c₃) * (N.p * (N.a * (1 - N.v) + N.b * j * (N.u - 1))) :=
        add_pos (add_pos (mul_pos S.c₁ (mul_pos pq JI)) (mul_pos S.c₃ L2)) (mul_pos s0 (mul_pos S.p JI))
      intro i j1 j2
      fin_cases i
      · left_of (mul_pos pq JI)
      · exact absurd rfl j2
      · left_of L2
      · left_of E
      · left_of L3
      · exact absurd rfl j1
      · left_of T51
    have side' : ∀ i : Fin 4, Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0]
        (![1, 2, 3, 5] i) (![1, 2, 3, 5] (i + 1)) := by
      intro i
      fin_cases i
      exacts [side12, side23, side35, side51]
    have pos' : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 3, 5] i)) (N.e (![1, 2, 3, 5] (i + 1))) (N.e (![1, 2, 3, 5] (i + 2))) ![0, 1, 0] := by
      intro i
      fin_cases i
      · refine le_of_eq ?_; sidecalc
      · refine le_of_le_of_eq (mul_nonneg S.p.le u') ?_; sidecalc
      · refine le_of_le_of_eq (mul_pos S.p S.u).le ?_; sidecalc
      · refine le_of_le_of_eq S.p.le ?_; sidecalc
    exact two_views' hD ![0, 1, 0] _ ![1, 0, -1] ![-1, 0, 0] ne neU ![0, 1, 3, 4] ![1, 2, 3, 5] (by decide) (by decide)
      (by decide) (by decide) side side' pos neg pos' A
  · have E' : 0 ≤ -turnZ N j := neg_nonneg.2 E
    have side31 : Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0] 3 1 := by
      have T31 : 0 < N.c₁ * (N.a * ((N.a - 1) * (1 - N.v) + N.b * N.u) - N.b * j * (N.a + N.u - 1)) +
          N.c₃ * (N.a * N.b * (N.a + N.u - 1)) + (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.b * N.u) :=
        add_pos (add_pos (mul_pos S.c₁ F) (mul_pos S.c₃ (mul_pos (mul_pos S.a S.b) au))) (mul_pos s0 (mul_pos (mul_pos S.a S.b) S.u))
      have Ep : 0 < -turnZ N j ∨ turnZ N j = 0 := by
        rcases E.lt_or_eq with h | h
        · exact Or.inl (neg_pos.2 h)
        · exact Or.inr h
      intro i j1 j2
      fin_cases i
      · left_of F
      · exact absurd rfl j2
      · left_of (mul_pos (mul_pos S.a S.b) au)
      · exact absurd rfl j1
      · left_of (mul_pos (mul_pos S.b ja) au)
      · rcases Ep with h | h
        · unfold turnZ at h; left_of h
        · unfold turnZ at h
          right; constructor
          · refine Eq.trans ?_ (neg_eq_zero.2 h); sidecalc
          · refine lt_of_lt_of_eq (mul_pos S.u q') ?_; sidecalc
      · left_of T31
    have side' : ∀ i : Fin 3, Side N ![-(N.a * N.b), N.a * N.b * j, N.a * (1 - N.v) + N.b * (N.u - 1) * j] ![-1, 0, 0]
        (![1, 2, 3] i) (![1, 2, 3] (i + 1)) := by
      intro i
      fin_cases i
      exacts [side12, side23, side31]
    have pos' : ∀ i : Fin 3, 0 ≤ cdet (N.e (![1, 2, 3] i)) (N.e (![1, 2, 3] (i + 1))) (N.e (![1, 2, 3] (i + 2))) ![0, 1, 0] := by
      intro i
      fin_cases i
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc
    exact two_views' hD ![0, 1, 0] _ ![1, 0, -1] ![-1, 0, 0] ne neU ![0, 1, 3, 4] ![1, 2, 3] (by decide) (by decide)
      (by decide) (by decide) side side' pos neg pos' A

/-- **The second piece.** If `c₁ (a b v + a (1 - v) (b + v - 1) + b v (u - 1)) > (1 - c₂ - c₃) b (a v + (1 - b) (u - 1))`, then the solid is
locally Rupert, and so is every linear image of it. The two views are `J`, with the outline `I`, `J`, `X`, `Y`, and
`(-a b, a b j, a (1 - v) + b (u - 1) j)` for `j` just below `a (b + v - 1) / (b (a v + (1 - b) (u - 1)))`, with the outline `J`, `K`, `X`
or `J`, `K`, `X`, `Z`. -/
theorem sameRow_two (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h : (1 - N.c₂ - N.c₃) * (N.b * (N.a * N.v + (1 - N.b) * (N.u - 1))) <
      N.c₁ * (N.a * N.b * N.v + N.a * (1 - N.v) * (N.b + N.v - 1) + N.b * N.v * (N.u - 1)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have v' := sub_pos.2 S.v1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  obtain ⟨D, hD'⟩ : ∃ D, D = N.a * N.v + (1 - N.b) * (N.u - 1) := ⟨_, rfl⟩
  have D0 : 0 < D := hD' ▸ add_pos_of_pos_of_nonneg (mul_pos S.a S.v) (mul_nonneg b'.le u')
  obtain ⟨J, hJ⟩ : ∃ J, N.b * J * D = N.a * (N.b + N.v - 1) :=
    ⟨N.a * (N.b + N.v - 1) / (N.b * D), by
      have := S.b.ne'
      have := D0.ne'
      field_simp⟩
  have bJ : 0 < N.b * J := pos_of_mul_pos_left (hJ ▸ mul_pos S.a bv) D0.le
  have J0 : 0 < J := pos_of_mul_pos_right bJ S.b.le
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have : 0 < N.q * (N.v - N.u * (1 - N.b)) := by
      have := mul_pos (mul_pos S.a S.v) p'
      linarith [S.IYZ]
    exact pos_of_mul_pos_right this S.q.le
  -- the inequalities at `J`
  have ja : 0 < N.a - N.b * J := by
    have : 0 < D * (N.a - N.b * J) := by
      have : 0 < N.a * ((N.a - 1) * N.v + N.u * (1 - N.b)) :=
        mul_pos S.a (add_pos_of_nonneg_of_pos (mul_nonneg a' S.v.le) (mul_pos S.u b'))
      subst hD'
      linarith
    exact pos_of_mul_pos_right this D0.le
  have F : 0 < N.a * ((N.a - 1) * (1 - N.v) + N.b * N.u) - N.b * J * (N.a + N.u - 1) := by
    have G : 0 < ((N.a - 1) * (1 - N.v) + N.b * N.u) * D - (N.b + N.v - 1) * (N.a + N.u - 1) := by
      have w0 := v'
      have h1 : 0 ≤ (N.a - 1) * (N.a - 1) * ((1 - N.v) * N.v) := mul_nonneg (mul_self_nonneg _) (mul_pos w0 S.v).le
      have h2 : 0 ≤ (N.a - 1) * (N.u - 1) * (N.b * N.v + (1 - N.v) * (1 - N.b)) :=
        mul_nonneg (mul_nonneg a' u') (add_nonneg (mul_pos S.b S.v).le (mul_pos w0 b').le)
      have h3 : 0 ≤ (N.a - 1) * ((1 - N.v) * (N.v + 1 - N.b)) :=
        mul_nonneg a' (mul_nonneg w0.le (by linarith [S.v]))
      have h4 : 0 ≤ (N.u - 1) * (N.u - 1) * (N.b * (1 - N.b)) := mul_nonneg (mul_self_nonneg _) (mul_pos S.b b').le
      have h5 : 0 ≤ (N.u - 1) * ((1 - N.b) * (N.b + 1 - N.v)) := mul_nonneg u' (mul_nonneg b'.le (by linarith [S.b]))
      have h6 : 0 < (1 - N.v) * (1 - N.b) := mul_pos w0 b'
      subst hD'
      linarith
    have : 0 < D * (N.a * ((N.a - 1) * (1 - N.v) + N.b * N.u) - N.b * J * (N.a + N.u - 1)) := by
      have := mul_pos S.a G
      have e := congrArg (· * (N.a + N.u - 1)) hJ
      linarith
    exact pos_of_mul_pos_right this D0.le
  have k : 0 < N.a + N.u - 1 - D := by
    have := mul_pos S.a v'
    have := mul_nonneg S.b.le u'
    subst hD'
    linarith
  have L1 : 0 < N.a * (1 - N.v) - N.a * N.b * (1 - J) + N.b * J * (N.u - 1) := by
    have : 0 < D * (N.a * (1 - N.v) - N.a * N.b * (1 - J) + N.b * J * (N.u - 1)) := by
      have := mul_pos (mul_pos S.a bv) k
      have e := congrArg (· * (N.a + N.u - 1)) hJ
      linarith
    exact pos_of_mul_pos_right this D0.le
  have L2 : 0 < N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * J * N.p * (N.a + N.u - 1) := by
    have : 0 < D * (N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * J * N.p * (N.a + N.u - 1)) := by
      have := mul_nonneg (mul_pos (mul_pos S.a S.p) bv).le k.le
      have := mul_pos (mul_pos (mul_pos S.a S.b) D0) (show 0 < N.p - (1 - N.q) by linarith [S.pq])
      have e := congrArg (· * (N.p * (N.a + N.u - 1))) hJ
      linarith
    exact pos_of_mul_pos_right this D0.le
  have L3 : 0 < N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * J * (N.a * N.p * N.v + (N.u - 1) * (N.p - N.b * (1 - N.q))) := by
    have : 0 < D * (N.a * N.p * (1 - N.v) - N.a * N.b * (1 - N.q) + N.b * J * (N.a * N.p * N.v + (N.u - 1) * (N.p - N.b * (1 - N.q)))) := by
      have h : 0 < N.a * N.b * (D + (N.b + N.v - 1) * (N.u - 1)) * (N.p - (1 - N.q)) :=
        mul_pos (mul_pos (mul_pos S.a S.b) (add_pos_of_pos_of_nonneg D0 (mul_nonneg bv.le u'))) (by linarith [S.pq])
      have e := congrArg (· * (N.a * N.p * N.v + (N.u - 1) * (N.p - N.b * (1 - N.q)))) hJ
      subst hD'
      linarith
    exact pos_of_mul_pos_right this D0.le
  have T : 0 < N.c₁ * (N.a * (1 - N.v) + N.a * N.b * J + N.b * J * (N.u - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃) := by
    have : 0 < D * (N.c₁ * (N.a * (1 - N.v) + N.a * N.b * J + N.b * J * (N.u - 1)) - N.a * N.b * (1 - N.c₂ - N.c₃)) := by
      have := mul_lt_mul_of_pos_left h S.a
      have e := congrArg (· * (N.c₁ * (N.a + N.u - 1))) hJ
      subst hD'
      linarith
    exact pos_of_mul_pos_right this D0.le
  have FI : 0 < N.a * (1 - N.p) * (N.a * (1 - N.v) - N.b * J) + N.q * (N.a * N.b * N.u - N.a * (1 - N.v) - N.b * J * (N.u - 1)) := by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = N.a * N.v * (N.b + N.v - 1) + N.b * (N.u - 1) * ((N.a - 1) * N.v + (1 - N.b) * N.u) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = (1 - N.v) * D - (N.b + N.v - 1) := ⟨_, rfl⟩
    have Q0 : 0 < Q := hQ ▸ add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a S.v) bv)
      (mul_nonneg (mul_nonneg S.b.le u') (add_nonneg (mul_nonneg a' S.v.le) (mul_nonneg b'.le S.u.le)))
    have key : 0 < N.q * Q + N.a * (1 - N.p) * R := by
      rcases le_or_gt 0 R with r | r
      · exact add_pos_of_pos_of_nonneg (mul_pos S.q Q0) (mul_nonneg (mul_pos S.a p').le r)
      · have G : N.v * Q + (N.v - N.u * (1 - N.b)) * R = N.u * (N.b + N.v - 1) * ((N.a - 1) * N.v + N.u * (1 - N.b)) := by
          rw [hQ, hR, hD']; ring
        have G0 : 0 < N.v * Q + (N.v - N.u * (1 - N.b)) * R := G ▸ mul_pos (mul_pos S.u bv)
          (add_pos_of_nonneg_of_pos (mul_nonneg a' S.v.le) (mul_pos S.u b'))
        have : 0 < N.v * (N.q * Q + N.a * (1 - N.p) * R) := by
          have := mul_pos S.q G0
          have := mul_lt_mul_of_neg_right (show N.a * N.v * (1 - N.p) < N.q * (N.v - N.u * (1 - N.b)) by linarith [S.IYZ]) r
          linarith
        exact pos_of_mul_pos_right this S.v.le
    have : 0 < D * (N.a * (1 - N.p) * (N.a * (1 - N.v) - N.b * J) + N.q * (N.a * N.b * N.u - N.a * (1 - N.v) - N.b * J * (N.u - 1))) := by
      have := mul_pos S.a key
      have e := congrArg (· * (N.a * (1 - N.p) + N.q * (N.u - 1))) hJ
      rw [hQ, hR] at this
      subst hD'
      linarith
    exact pos_of_mul_pos_right this D0.le
  have FO : 0 < N.a * (N.b * N.u - N.p * (1 - N.v)) - N.b * J * N.p * (N.u - 1) := by
    have : 0 < D * (N.a * (N.b * N.u - N.p * (1 - N.v)) - N.b * J * N.p * (N.u - 1)) := by
      have Q : 0 < N.a * N.v * (N.b + N.v - 1) + N.b * (N.u - 1) * ((N.a - 1) * N.v + (1 - N.b) * N.u) :=
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a S.v) bv)
          (mul_nonneg (mul_nonneg S.b.le u') (add_nonneg (mul_nonneg a' S.v.le) (mul_nonneg b'.le S.u.le)))
      have := mul_pos S.a Q
      have := mul_nonneg (mul_nonneg S.a.le p'.le) (add_nonneg (mul_nonneg v'.le D0.le) (mul_nonneg u' bv.le))
      have e := congrArg (· * (N.p * (N.u - 1))) hJ
      subst hD'
      linarith
    exact pos_of_mul_pos_right this D0.le
  -- a step below `J`
  have small : ∀ (m k : ℝ), 0 < m → ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < m + τ * k := fun m k h => Lex.ev (Or.inl h)
  have key : ∀ᶠ τ : ℝ in 𝓝[>] 0, IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    filter_upwards [H, small J (-1) J0, small _ (N.b * (N.a + N.u - 1)) F, small _ N.b ja, small _ (-(N.a * N.b + N.b * (N.u - 1))) L1,
      small _ (-(N.b * N.p * (N.a + N.u - 1))) L2, small _ (-(N.b * (N.a * N.p * N.v + (N.u - 1) * (N.p - N.b * (1 - N.q))))) L3,
      small _ (-(N.c₁ * (N.a * N.b + N.b * (N.u - 1)))) T, small _ (N.a * (1 - N.p) * N.b + N.q * N.b * (N.u - 1)) FI,
      small _ (N.b * N.p * (N.u - 1)) FO] with τ τ0 j0 F ja L1 L2 L3 T FI FO
    have Hj : 0 < N.a * (N.b + N.v - 1) - N.b * (J + τ * -1) * (N.a * N.v + (1 - N.b) * (N.u - 1)) := by
      have := mul_pos (mul_pos τ0 S.b) D0
      subst hD'
      linarith
    exact two_at hD S (J + τ * -1) j0 Hj (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) A
  exact key.exists.choose_spec

/-! ## The mirror image -/

/-- The exchange `J ↔ K`, `Y ↔ Z`. -/
def mirror (N : Nums) : Nums := ⟨N.u, N.p, N.a, N.q, N.b, N.v, N.c₁, N.c₃, N.c₂⟩

theorem SameRow.mirrored (S : SameRow N) : SameRow (mirror N) := by
  refine ⟨⟨S.u, S.a, S.p, S.q, S.b, S.v, S.c₁, S.c₃, S.c₂, ?_, S.bv, by simpa [TwoRowStar.mirror, add_comm] using S.au, S.pq⟩,
    S.u1, S.a1, S.p1, S.q1, S.b1, S.v1, ?_⟩
  · have := S.sum
    change N.c₁ + N.c₃ + N.c₂ < 1
    linarith
  · have := S.IYZ
    change N.u * N.q * (1 - N.b) + N.a * N.v * (1 - N.p) < N.q * N.v
    linarith

/-- A statement about the mirrored numbers gives the statement about `N`. -/
theorem of_mirror (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³)
    (h : ∀ P' : Fin 3 → ℝ³, det3 (P' 0) (P' 1) (P' 2) ≠ 0 → IsLocallyRupert (univ.image fun i => A (pt (mirror N) P' i))) :
    IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have hD' : det3 (![P 0, P 2, P 1] 0) (![P 0, P 2, P 1] 1) (![P 0, P 2, P 1] 2) ≠ 0 := by
    have e : det3 (P 0) (P 2) (P 1) = -det3 (P 0) (P 1) (P 2) := by simp only [det3]; ring
    simpa [e] using hD
  have e : ∀ i : Fin 7, pt (mirror N) ![P 0, P 2, P 1] i = pt N P (![0, 2, 1, 3, 5, 4, 6] i) := by
    intro i
    fin_cases i <;> simp [pt, vec, Nums.e, TwoRowStar.mirror] <;> module
  have im : (univ.image fun i => A (pt (mirror N) ![P 0, P 2, P 1] i)) = univ.image fun i => A (pt N P i) := by
    have s : univ.image (![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) = univ := by decide
    conv_rhs => rw [← s, image_image]
    simp only [e, Function.comp_def]
  exact im ▸ h _ hD'

/-- **The mirror image of the first piece.** If `u (1 - p) (1 - c₁ - c₂) < c₃ (q - a (1 - p))`, then the solid is locally Rupert. -/
theorem sameRow_one' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h : N.u * (1 - N.p) * (1 - N.c₁ - N.c₂) < N.c₃ * (N.q - N.a * (1 - N.p)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) :=
  of_mirror hD A fun _ hD' => sameRow_one hD' S.mirrored h A

/-- **The mirror image of the second piece.** -/
theorem sameRow_two' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h : (1 - N.c₃ - N.c₂) * (N.p * (N.u * N.q + (1 - N.p) * (N.a - 1))) <
      N.c₁ * (N.u * N.p * N.q + N.u * (1 - N.q) * (N.p + N.q - 1) + N.p * N.q * (N.a - 1)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) :=
  of_mirror hD A fun _ hD' => sameRow_two hD' S.mirrored h A

/-! ## The third piece -/

/-- The third piece where the mirror image of the first one does not apply. The first view is edge-on to the faces `IYZ` and `JXZ`, with the
outline `J`, `Z`, `Y`, `K`; the second one is `(0, y, -1)`, with the outline `I`, `T`, `J`, `X`, `Z`. -/
private theorem three_core (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (bp : N.b < N.p)
    (h3 : N.b * (N.a + N.u - N.q) < N.p * (N.a + N.u - N.v))
    (h4 : (1 - N.c₂ - N.c₃) * (N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1))) <
      N.c₁ * (N.p * N.q * N.u * N.v + (N.a - 1) * N.p * N.q * N.v - (1 - N.p) * (1 - N.q) * N.u * N.v +
        (1 - N.b) * (1 - N.q) * N.q * N.u))
    (n1 : N.c₃ * (N.q - N.a * (1 - N.p)) ≤ N.u * (1 - N.p) * (1 - N.c₁ - N.c₂))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have v' := sub_pos.2 S.v1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have pb := sub_pos.2 bp
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  obtain ⟨E, hE⟩ : ∃ E, E = N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1) := ⟨_, rfl⟩
  have E0 : 0 < E := hE ▸ add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.q S.u) b') (mul_nonneg (mul_pos S.v p').le a')
  obtain ⟨G, hG⟩ : ∃ G, G = N.q * N.v - N.q * N.u * (1 - N.b) - N.a * N.v * (1 - N.p) := ⟨_, rfl⟩
  have G0 : 0 < G := by linarith [S.IYZ]
  have vu : 0 < N.v - N.u * (1 - N.b) := by
    have : 0 < N.q * (N.v - N.u * (1 - N.b)) := by
      have := mul_pos (mul_pos S.a S.v) p'
      linarith [S.IYZ]
    exact pos_of_mul_pos_right this S.q.le
  have F0 : 0 < N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u + N.p * N.u - N.p * N.v := by
    have := mul_nonneg (mul_pos S.p S.v).le a'
    have := mul_pos S.u (show 0 < N.p - N.b * (1 - N.q) by
      have := mul_pos S.b S.q
      linarith)
    linarith
  have bpv : 0 < N.b - N.p * (1 - N.v) := by
    have := mul_nonneg p'.le v'.le
    linarith
  have X5 : 0 < N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos S.a bpv) (mul_nonneg (mul_pos S.b S.q).le u')
  obtain ⟨Bn, hBn⟩ : ∃ B, B = N.b * N.u + N.p * N.v - N.p * N.u := ⟨_, rfl⟩
  obtain ⟨Dn, hDn⟩ : ∃ D, D = N.a * N.p + N.b * N.q - N.a * N.b := ⟨_, rfl⟩
  have Bn0 : 0 < Bn := by
    have : 0 < (1 - N.b) * Bn := by
      have := mul_pos pb vu
      have := mul_pos (mul_pos S.b S.v) p'
      subst hBn
      linarith
    exact pos_of_mul_pos_right this b'.le
  have DB : Bn < Dn := by subst hBn hDn; linarith
  -- the number `y`
  obtain ⟨y, y1, y2, y3, y4⟩ : ∃ y, 1 < y ∧ N.q * N.b < y * (N.b - N.p * (1 - N.v)) ∧ N.p - N.b * (1 - N.q) < y * (N.p * N.v) ∧
      y * Bn < Dn := by
    obtain ⟨Y, hY⟩ : ∃ Y, Y * Bn = Dn := ⟨Dn / Bn, div_mul_cancel₀ _ Bn0.ne'⟩
    have Y1 : 0 < Y - 1 := by
      have : 1 * Bn < Y * Bn := by linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_right this Bn0.le)
    have Y2 : 0 < Y * (N.b - N.p * (1 - N.v)) - N.q * N.b := by
      have : 0 < Bn * (Y * (N.b - N.p * (1 - N.v)) - N.q * N.b) := by
        have := mul_pos pb X5
        have e := congrArg (· * (N.b - N.p * (1 - N.v))) hY
        subst hBn hDn
        linarith
      exact pos_of_mul_pos_right this Bn0.le
    have Y3 : 0 < Y * (N.p * N.v) - (N.p - N.b * (1 - N.q)) := by
      have : 0 < Bn * (Y * (N.p * N.v) - (N.p - N.b * (1 - N.q))) := by
        have := mul_pos pb F0
        have e := congrArg (· * (N.p * N.v)) hY
        subst hBn hDn
        linarith
      exact pos_of_mul_pos_right this Bn0.le
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e1 := Lex.ev (m₁ := -1) (Or.inl Y1)
    have e2 := Lex.ev (m₁ := -(N.b - N.p * (1 - N.v))) (Or.inl Y2)
    have e3 := Lex.ev (m₁ := -(N.p * N.v)) (Or.inl Y3)
    obtain ⟨τ, τ0, e1, e2, e3⟩ := (H.and (e1.and (e2.and e3))).exists
    have := mul_pos τ0 Bn0
    exact ⟨Y - τ, by linarith, by linarith, by linarith, by linarith⟩
  have y0 : 0 < y := zero_lt_one.trans y1
  have yu : y * (N.u * (1 - N.p)) < N.q - N.a * (1 - N.p) := by
    have : Bn * (y * (N.u * (1 - N.p))) < Bn * (N.q - N.a * (1 - N.p)) := by
      have h := mul_lt_mul_of_pos_right y4 (mul_pos S.u p')
      have := mul_pos S.p G0
      subst hBn hDn hG
      linarith
    exact lt_of_mul_lt_mul_left this Bn0.le
  have yv : y * (N.v * (1 - N.p)) < N.q * (1 - N.b) := by
    have : Bn * (y * (N.v * (1 - N.p))) < Bn * (N.q * (1 - N.b)) := by
      have h := mul_lt_mul_of_pos_right y4 (mul_pos S.v p')
      have := mul_pos pb G0
      subst hBn hDn hG
      linarith
    exact lt_of_mul_lt_mul_left this Bn0.le
  have yp : y * (1 - N.p) < N.q := by
    have := mul_le_mul_of_nonneg_left (show 1 - N.p ≤ N.u * (1 - N.p) by
      have := mul_nonneg u' p'.le
      linarith) y0.le
    have := mul_pos S.a p'
    linarith
  have t3 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ * y := by
    have : N.u * (1 - N.p) * (N.c₃ * y) < N.u * (1 - N.p) * (1 - N.c₁ - N.c₂) := by
      have := mul_lt_mul_of_pos_left yu S.c₃
      linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this (mul_pos S.u p').le)
  -- the first view
  have Ev : E < N.v * (N.p + N.q - 1) := by
    have := S.IYZ
    subst hE
    linarith
  have T1 : 0 < E * (N.b * (1 - N.q) - N.p * (1 - N.v)) + N.b * (N.p + N.q - 1) * N.v * (N.a + N.u - 1) := by
    have h : 0 < N.v * (N.p + N.q - 1) * (N.b * (N.a + N.u - 1)) := mul_pos (mul_pos S.v pq) (mul_pos S.b au)
    rcases le_or_gt 0 (N.b * (1 - N.q) - N.p * (1 - N.v)) with r | r
    · have := mul_nonneg E0.le r
      linarith
    · have h1 := mul_lt_mul_of_neg_right Ev r
      have h2 : 0 < N.v * (N.p + N.q - 1) * (N.b * (N.a + N.u - 1) + (N.b * (1 - N.q) - N.p * (1 - N.v))) := by
        have := mul_nonneg S.b.le (show 0 ≤ N.a + N.u - 2 by linarith)
        have := mul_nonneg p'.le v'.le
        have := mul_nonneg S.b.le q'.le
        exact mul_pos (mul_pos S.v pq) (by linarith)
      linarith
  have T3 : 0 < N.b * N.v * (N.p + N.q - 1) * (N.a + N.u - 1) - E * (N.a * N.p * (1 - N.v) + N.b * (N.u - 1) * (1 - N.q)) := by
    have c : 0 < N.a * N.p * (1 - N.v) + N.b * (N.u - 1) * (1 - N.q) :=
      add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a S.p) v') (mul_nonneg (mul_nonneg S.b.le u') q'.le)
    have h1 := mul_lt_mul_of_pos_right Ev c
    have h2 : 0 < N.v * (N.p + N.q - 1) * (N.a * (N.b - N.p * (1 - N.v)) + N.b * (N.u - 1) * N.q) :=
      mul_pos (mul_pos S.v pq) (by linarith)
    linarith
  have T40 : 0 < N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u - N.p * N.v - N.q * N.u + N.u := by
    have := mul_nonneg (mul_pos S.p S.v).le a'
    have := mul_pos S.u (mul_pos q' b')
    linarith
  have S21 : 0 < N.p * N.v * (N.a - 1) + N.u * (N.v - N.q * (1 - N.b)) := by
    have := mul_nonneg (mul_pos S.p S.v).le a'
    have := mul_nonneg b'.le q'.le
    have := mul_pos S.u (show 0 < N.v - N.q * (1 - N.b) by
      have := mul_le_mul_of_nonneg_right S.q1.le b'.le
      linarith)
    linarith
  obtain ⟨W1, hW1⟩ : ∃ W, W = (1 - N.q) * E + (N.a - 1) * (N.p + N.q - 1) * N.v := ⟨_, rfl⟩
  have W10 : 0 < W1 := hW1 ▸ add_pos_of_pos_of_nonneg (mul_pos q' E0) (mul_nonneg (mul_nonneg a' pq.le) S.v.le)
  have N0 : 0 < N.p * N.u * (1 - N.c₂) - N.c₁ * N.u * (1 - N.q) + N.c₃ * N.p * (N.a - 1) := by
    have h : 0 < N.u * (N.p * (1 - N.c₂) - N.c₁ * (1 - N.q)) := by
      have := mul_lt_mul_of_pos_right (show 1 - N.q < N.p by linarith) S.c₁
      have := mul_pos S.p (show 0 < 1 - N.c₁ - N.c₂ by linarith [S.c₃])
      exact mul_pos S.u (by linarith)
    have := mul_nonneg (mul_pos S.c₃ S.p).le a'
    linarith
  have cv : 0 < N.q * N.v * (1 - N.c₁) - N.c₃ * N.q * (1 - N.b) - N.c₂ * N.v * (1 - N.p) := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ + N.c₃ < 1 - N.c₁ by linarith) (mul_pos S.q S.v)
    have h2 := mul_nonneg (mul_nonneg S.c₂.le S.v.le) pq.le
    have h3 := mul_nonneg (mul_nonneg S.c₃.le S.q.le) bv.le
    linarith
  subst hW1 hE
  have side15 : Side N ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a
      - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] ![-(1 - N.b), 0, 2 * N.v] 1 5 := by
    intro i j1 j2
    fin_cases i
    · left_of (mul_pos (mul_pos S.u S.v) (mul_pos pq pq))
    · exact absurd rfl j1
    · left_of (mul_pos (mul_pos S.p S.v) (mul_pos au pq))
    · tilt_of (show 0 < N.u * (1 - N.q) * (1 - N.b) + 2 * N.p * N.v * (N.a - 1) from
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.u q') b') (mul_nonneg (mul_pos (mul_pos two_pos S.p) S.v).le a'))
    · left_of (mul_pos (mul_pos S.v pq) F0)
    · exact absurd rfl j2
    · left_of (mul_pos (mul_pos S.v pq) N0)
  have side54 : Side N ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a
      - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] ![-(1 - N.b), 0, 2 * N.v] 5 4 := by
    intro i j1 j2
    fin_cases i
    · tilt_of (mul_pos (mul_pos S.q S.v) b')
    · left_of (mul_pos (mul_pos S.v pq) F0)
    · left_of (mul_pos (mul_pos S.q bv) F0)
    · subst hG; left_of (mul_pos G0 F0)
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of (mul_pos F0 cv)
  have side42 : Side N ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a
      - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] ![-(1 - N.b), 0, 2 * N.v] 4 2 := by
    have T6 : 0 < N.c₁ * (N.q * (N.b + N.v - 1) * (N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u - N.p * N.v - N.q * N.u + N.u)) +
        N.c₂ * ((N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)) * (N.b * (1 - N.q) - N.p * (1 - N.v)) + N.b * (N.p + N.q - 1) * N.v * (N.a +
            N.u - 1)) +
        (1 - N.c₁ - N.c₂ - N.c₃) * (N.b * ((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v))
            :=
      add_pos (add_pos (mul_pos S.c₁ (mul_pos (mul_pos S.q bv) T40)) (mul_pos S.c₂ T1)) (mul_pos s0 (mul_pos S.b W10))
    intro i j1 j2
    fin_cases i
    · left_of (mul_pos (mul_pos S.q bv) T40)
    · left_of T1
    · exact absurd rfl j2
    · left_of T3
    · exact absurd rfl j1
    · left_of (mul_pos (mul_pos S.q bv) F0)
    · left_of T6
  have side21 : Side N ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a
      - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] ![-(1 - N.b), 0, 2 * N.v] 2 1 := by
    have T6 : 0 < N.c₁ * (N.p * N.q * N.u * N.v + (N.a - 1) * N.p * N.q * N.v - (1 - N.p) * (1 - N.q) * N.u * N.v +
        (1 - N.b) * (1 - N.q) * N.q * N.u) - (1 - N.c₂ - N.c₃) * (N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1))) := by
      linarith
    intro i j1 j2
    fin_cases i
    · left_of (mul_pos pq S21)
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of (mul_pos (mul_pos S.p au) E0)
    · left_of T1
    · left_of (mul_pos (mul_pos S.p S.v) (mul_pos au pq))
    · left_of T6
  have side : ∀ i : Fin 4, Side N ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 -
      N.p) * (N.a - 1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] ![-(1 - N.b), 0, 2 * N.v]
      (![1, 5, 4, 2] i) (![1, 5, 4, 2] (i + 1)) := by
    intro i
    fin_cases i
    exacts [side15, side54, side42, side21]
  have pos : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 5, 4, 2] i)) (N.e (![1, 5, 4, 2] (i + 1))) (N.e (![1, 5, 4, 2] (i + 2)))
      ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)) + (N.a -
          1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq (mul_pos (mul_pos S.v pq) F0).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.q bv) F0).le ?_; sidecalc
    · refine le_of_le_of_eq T1.le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.p S.v) (mul_pos au pq)).le ?_; sidecalc
  -- the second view
  have U0 : 0 < y * (N.p * N.v) - (N.p - N.b * (1 - N.q)) := sub_pos.2 y3
  have U1 : 0 < y * (N.b - N.p * (1 - N.v)) - N.q * N.b := sub_pos.2 y2
  have neg : ∀ i : Fin 4, cdet (N.e (![1, 5, 4, 2] i)) (N.e (![1, 5, 4, 2] (i + 1))) (N.e (![1, 5, 4, 2] (i + 2)))
      ![0, y, -1] < 0 := by
    intro i
    fin_cases i
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos U0); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos U1); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos S.b (sub_pos.2 y1))); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos S.p (sub_pos.2 y1))); sidecalc
  have a1y : 0 < N.a + N.u * y - 1 := by
    have := mul_pos S.u y0
    linarith [S.a1]
  have q1 : 0 < N.q - N.a * (1 - N.p) - y * (N.u * (1 - N.p)) := by linarith
  have c1y : 0 < y * (1 - N.c₁ - N.c₃) - N.c₂ := by
    have := mul_lt_mul_of_pos_right y1 (show 0 < 1 - N.c₁ - N.c₃ by linarith [S.c₂])
    linarith
  have q5 : 0 < N.q * (1 - N.c₁) - N.c₂ * (1 - N.p) - N.c₃ * (y * (1 - N.p)) := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ + N.c₃ * y < 1 - N.c₁ by linarith) p'
    have h2 := mul_le_mul_of_nonneg_right (show 1 - N.p ≤ N.q by linarith) (show 0 ≤ 1 - N.c₁ by linarith [S.c₂, S.c₃])
    linarith
  have side06 : Side N ![0, y, -1] ![1, 0, 0] 0 6 := by
    have j3 : 0 < N.a * (1 - N.c₁) - N.c₂ + y * (N.u * (1 - N.c₁) - N.c₃) := by
      have h1 := mul_le_mul_of_nonneg_right S.a1 (show 0 ≤ 1 - N.c₁ by linarith [S.c₂, S.c₃])
      have h2 := mul_le_mul_of_nonneg_right S.u1 (show 0 ≤ 1 - N.c₁ by linarith [S.c₂, S.c₃])
      have := mul_pos y0 (show 0 < N.u * (1 - N.c₁) - N.c₃ by linarith [S.c₂])
      linarith [S.c₃]
    have j4 : 0 < y * (N.v * (1 - N.c₁) - N.c₃ * (1 - N.b)) - N.c₂ * (1 - N.b) := by
      have h : 0 < N.v * (1 - N.c₁) - N.c₃ * (1 - N.b) - N.c₂ * (1 - N.b) := by
        have h1 := mul_lt_mul_of_pos_left (show N.c₂ + N.c₃ < 1 - N.c₁ by linarith) S.v
        have h2 := mul_le_mul_of_nonneg_right (show 1 - N.b ≤ N.v by linarith) (add_pos S.c₂ S.c₃).le
        linarith
      have := mul_pos y0 h
      have := mul_nonneg (mul_nonneg S.c₂.le b'.le) (sub_pos.2 y1).le
      linarith
    intro i j1 j2
    fin_cases i
    · exact absurd rfl j1
    · left_of t3
    · left_of c1y
    · left_of j3
    · left_of j4
    · left_of q5
    · exact absurd rfl j2
  have side61 : Side N ![0, y, -1] ![1, 0, 0] 6 1 := by
    have j4 : 0 < N.b * (1 - N.c₂ - N.c₃ * y) - N.c₁ * (1 - N.v * y) := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₁ < 1 - N.c₂ - N.c₃ * y by linarith) S.b
      have h2 : 0 < N.c₁ * (N.b + N.v * y - 1) := by
        have := mul_lt_mul_of_pos_left y1 S.v
        exact mul_pos S.c₁ (by linarith)
      linarith
    have j5 : 0 < N.p * (1 - N.c₂ - N.c₃ * y) - N.c₁ * (1 - N.q) := by
      have h1 := mul_lt_mul_of_pos_left (show N.c₁ < 1 - N.c₂ - N.c₃ * y by linarith) S.p
      have h2 := mul_pos S.c₁ pq
      linarith
    intro i j1 j2
    fin_cases i
    · left_of t3
    · exact absurd rfl j2
    · left_of (mul_pos S.c₁ (sub_pos.2 y1))
    · left_of (mul_pos S.c₁ a1y)
    · left_of j4
    · left_of j5
    · exact absurd rfl j1
  have side13 : Side N ![0, y, -1] ![1, 0, 0] 1 3 := by
    intro i j1 j2
    fin_cases i
    · left_of a1y
    · exact absurd rfl j1
    · tilt_of au
    · exact absurd rfl j2
    · left_of (mul_pos S.b a1y)
    · left_of (mul_pos S.p a1y)
    · left_of (mul_pos S.c₁ a1y)
  have side35 : Side N ![0, y, -1] ![1, 0, 0] 3 5 := by
    have a2 : 0 < N.a + N.u * y - y := by
      have := mul_nonneg u' y0.le
      linarith [S.a]
    have j4 : 0 < Dn - y * Bn := sub_pos.2 y4
    have T : 0 < N.c₁ * (N.q - N.a * (1 - N.p) - y * (N.u * (1 - N.p))) + N.c₂ * (N.p * (N.a + N.u * y - 1)) +
        N.c₃ * (N.p * (N.a + N.u * y - y)) + (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.p + N.p * N.u * y) :=
      add_pos (add_pos (add_pos (mul_pos S.c₁ q1) (mul_pos S.c₂ (mul_pos S.p a1y))) (mul_pos S.c₃ (mul_pos S.p a2)))
        (mul_pos s0 (add_pos (mul_pos S.a S.p) (mul_pos (mul_pos S.p S.u) y0)))
    intro i j1 j2
    fin_cases i
    · left_of q1
    · left_of (mul_pos S.p a1y)
    · left_of (mul_pos S.p a2)
    · exact absurd rfl j1
    · subst hBn hDn; left_of j4
    · exact absurd rfl j2
    · left_of T
  have side50 : Side N ![0, y, -1] ![1, 0, 0] 5 0 := by
    intro i j1 j2
    fin_cases i
    · exact absurd rfl j2
    · left_of pq
    · left_of (show 0 < N.q - y * (1 - N.p) by linarith)
    · left_of q1
    · left_of (show 0 < N.q * (1 - N.b) - y * (N.v * (1 - N.p)) by linarith)
    · exact absurd rfl j1
    · left_of q5
  have side' : ∀ i : Fin 5, Side N ![0, y, -1] ![1, 0, 0] (![0, 6, 1, 3, 5] i) (![0, 6, 1, 3, 5] (i + 1)) := by
    intro i
    fin_cases i
    exacts [side06, side61, side13, side35, side50]
  have pos' : ∀ i : Fin 5, 0 ≤ cdet (N.e (![0, 6, 1, 3, 5] i)) (N.e (![0, 6, 1, 3, 5] (i + 1))) (N.e (![0, 6, 1, 3, 5] (i + 2)))
      ![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)) + (N.a -
          1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] := by
    have w0 : 0 ≤ N.u * N.v * (1 - N.c₁ - N.c₂) + N.c₃ * (N.p * N.v * (N.a - 1) - N.q * N.u * (1 - N.b)) := by
      have h1 := mul_lt_mul_of_pos_right (show N.c₃ < 1 - N.c₁ - N.c₂ by linarith) (mul_pos S.u S.v)
      have h2 : N.q * (1 - N.b) ≤ N.v := by
        have := mul_le_mul_of_nonneg_right S.q1.le b'.le
        linarith
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 S.u.le) S.c₃.le
      have := mul_nonneg (mul_nonneg S.c₃.le (mul_pos S.p S.v).le) a'
      linarith
    intro i
    fin_cases i
    · refine le_of_le_of_eq (mul_nonneg pq.le w0) ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos N0 E0).le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.u pq) G0).le ?_; subst hG; sidecalc
    · refine le_of_le_of_eq (mul_pos (mul_pos S.u pq) cv).le ?_; sidecalc
  have ne : ∃ i, (![N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1)), -((1 - N.q) * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a -
      1)) + (N.a - 1) * (N.p + N.q - 1) * N.v), -((N.p + N.q - 1) * N.v * N.u)] : Fin 3 → ℝ) i ≠ 0 :=
    ⟨0, by simpa using And.intro S.p.ne' E0.ne'⟩
  exact two_views' hD _ ![0, y, -1] ![-(1 - N.b), 0, 2 * N.v] ![1, 0, 0] ne ⟨2, by simp⟩ ![1, 5, 4, 2] ![0, 6, 1, 3, 5]
    (by decide) (by decide) (by decide) (by decide) side side' pos neg pos' A

/-- **The third piece.** Suppose `b < p`, `b (a + u - q) < p (a + u - v)`, and the inequality `h4` (the tip is beyond the side `J K`). Then the
solid is locally Rupert, and so is every linear image of it. Either the mirror image of the first piece applies, or one uses a view edge-on to
the faces `IYZ` and `JXZ`, with the outline `J`, `Z`, `Y`, `K`, and a view `(0, y, -1)`, with the outline `I`, `T`, `J`, `X`, `Z`. -/
theorem sameRow_three (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (bp : N.b < N.p)
    (h3 : N.b * (N.a + N.u - N.q) < N.p * (N.a + N.u - N.v))
    (h4 : (1 - N.c₂ - N.c₃) * (N.p * (N.q * N.u * (1 - N.b) + N.v * (1 - N.p) * (N.a - 1))) <
      N.c₁ * (N.p * N.q * N.u * N.v + (N.a - 1) * N.p * N.q * N.v - (1 - N.p) * (1 - N.q) * N.u * N.v +
        (1 - N.b) * (1 - N.q) * N.q * N.u))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  rcases lt_or_ge (N.u * (1 - N.p) * (1 - N.c₁ - N.c₂)) (N.c₃ * (N.q - N.a * (1 - N.p))) with h | h
  · exact sameRow_one' hD S h A
  · exact three_core hD S bp h3 h4 h A

/-- **The mirror image of the third piece.** -/
theorem sameRow_three' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N) (bp : N.p < N.b)
    (h3 : N.p * (N.u + N.a - N.v) < N.b * (N.u + N.a - N.q))
    (h4 : (1 - N.c₃ - N.c₂) * (N.b * (N.v * N.a * (1 - N.p) + N.q * (1 - N.b) * (N.u - 1))) <
      N.c₁ * (N.b * N.v * N.a * N.q + (N.u - 1) * N.b * N.v * N.q - (1 - N.b) * (1 - N.v) * N.a * N.q +
        (1 - N.p) * (1 - N.v) * N.v * N.a))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) :=
  of_mirror hD A fun _ hD' => sameRow_three hD' S.mirrored bp h3 h4 A

/-! ## The fourth piece -/

/-- **The fourth piece.** Suppose that the tip is beyond the side `J K` (the inequality `h1`), and `h2`, `h3`. Then the solid is locally Rupert,
and so is every linear image of it. The two views are `X - Z`, with the outline `J`, `T`, `K`, `Y`, `Z`, and `(i, -1, 0)` with `i` just above
`(1 - c₁ - c₃) / c₂`, with the outline `I`, `Z`, `X`, `K`. -/
theorem sameRow_four (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h1 : N.c₁ * (N.a + N.u - N.q) < N.p * (1 - N.c₂ - N.c₃))
    (h2 : (1 - N.c₁ - N.c₃) * (1 - N.q) < N.c₂ * N.p)
    (h3 : (1 - N.c₁ - N.c₃) * (N.q * (1 - N.v)) < N.c₂ * (N.b - N.p * (1 - N.v)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have b' := sub_pos.2 S.b1
  have v' := sub_pos.2 S.v1
  have p' := sub_pos.2 S.p1
  have q' := sub_pos.2 S.q1
  have u' : 0 ≤ N.u - 1 := sub_nonneg.2 S.u1
  have a' : 0 ≤ N.a - 1 := sub_nonneg.2 S.a1
  have aq : 0 < N.a - N.q := by linarith [S.a1, S.q1]
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have c13 : 0 < 1 - N.c₁ - N.c₃ := by linarith [S.c₂]
  -- the number `i`
  obtain ⟨i, i1, i2, i3⟩ : ∃ i, 1 - N.c₁ - N.c₃ < N.c₂ * i ∧ i * (1 - N.q) < N.p ∧ i * (N.q * (1 - N.v)) < N.b - N.p * (1 - N.v) := by
    obtain ⟨I, hI⟩ : ∃ I, N.c₂ * I = 1 - N.c₁ - N.c₃ := ⟨_, mul_div_cancel₀ _ S.c₂.ne'⟩
    have Y1 : 0 < N.p - I * (1 - N.q) := by
      have : N.c₂ * (I * (1 - N.q)) < N.c₂ * N.p := by
        have e := congrArg (· * (1 - N.q)) hI
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
    have Y2 : 0 < N.b - N.p * (1 - N.v) - I * (N.q * (1 - N.v)) := by
      have : N.c₂ * (I * (N.q * (1 - N.v))) < N.c₂ * (N.b - N.p * (1 - N.v)) := by
        have e := congrArg (· * (N.q * (1 - N.v))) hI
        linarith
      exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e1 := Lex.ev (m₁ := -(1 - N.q)) (Or.inl Y1)
    have e2 := Lex.ev (m₁ := -(N.q * (1 - N.v))) (Or.inl Y2)
    obtain ⟨τ, τ0, e1, e2⟩ := (H.and (e1.and e2)).exists
    have := mul_pos τ0 S.c₂
    exact ⟨I + τ, by linarith, by linarith, by linarith⟩
  have i0 : 0 < i := pos_of_mul_pos_right (c13.trans i1) S.c₂.le
  have i1' : 0 < i - 1 := by
    have : N.c₂ * 1 < N.c₂ * i := by linarith
    exact sub_pos.2 (lt_of_mul_lt_mul_left this S.c₂.le)
  have iq : 0 < i * N.q + N.p - 1 := by
    have := mul_le_mul_of_nonneg_right (show 1 ≤ i by linarith) S.q.le
    linarith
  have ip : 0 < N.p - i * (1 - N.q) := sub_pos.2 i2
  have iv : i * (1 - N.v) < N.b := by
    have := mul_le_mul_of_nonneg_right i2.le v'.le
    linarith
  -- the first view
  have bpv : 0 < N.b - N.p * (1 - N.v) := by
    have := mul_nonneg p'.le v'.le
    linarith
  have X5 : 0 < N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (mul_pos S.a bpv) (mul_nonneg (mul_pos S.b S.q).le u')
  have F0 : 0 < N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u + N.p * N.u - N.p * N.v := by
    have := mul_nonneg (mul_pos S.p S.v).le a'
    have := mul_pos S.u (show 0 < N.p - N.b * (1 - N.q) by
      have := mul_le_mul_of_nonneg_right S.b1.le q'.le
      linarith [S.pq])
    linarith
  have N0 : 0 < N.p * N.u * (1 - N.c₂) - N.c₁ * N.u * (1 - N.q) + N.c₃ * N.p * (N.a - 1) := by
    have h : 0 < N.u * (N.p * (1 - N.c₂) - N.c₁ * (1 - N.q)) := by
      have := mul_lt_mul_of_pos_right (show 1 - N.q < N.p by linarith) S.c₁
      have := mul_pos S.p (show 0 < 1 - N.c₁ - N.c₂ by linarith [S.c₃])
      exact mul_pos S.u (by linarith)
    have := mul_nonneg (mul_pos S.c₃ S.p).le a'
    linarith
  have G0 : 0 < N.q * N.v - N.q * N.u * (1 - N.b) - N.a * N.v * (1 - N.p) := by linarith [S.IYZ]
  have bup : 0 < N.b * N.u - N.p * (1 - N.v) := by
    have := mul_le_mul_of_nonneg_left S.u1 S.b.le
    linarith
  have T1 : 0 < (N.a - N.q) * (N.b * (1 - N.c₃) - N.c₁ * (1 - N.v)) + N.c₂ * (N.b * N.u - N.p * (1 - N.v)) := by
    have : 0 < N.b * (1 - N.c₃) - N.c₁ * (1 - N.v) := by
      have := mul_lt_mul_of_pos_right (show 1 - N.v < N.b by linarith) S.c₁
      have := mul_pos S.b c13
      linarith
    exact add_pos (mul_pos aq this) (mul_pos S.c₂ bup)
  have Tb : 0 < N.p * (1 - N.c₂ - N.c₃) - N.c₁ * (N.a + N.u - N.q) := sub_pos.2 h1
  have side16 : Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] 1 6 := by
    have j0 : 0 < N.u * (1 - N.c₁ - N.c₂) + N.c₃ * (N.a - N.p - N.q) := by
      have h := mul_le_mul_of_nonneg_right S.u1 (show 0 ≤ 1 - N.c₁ - N.c₂ by linarith [S.c₃])
      have := mul_pos S.c₃ (show 0 < N.a - N.p - N.q + 1 by linarith [S.a1, S.p1, S.q1])
      linarith
    have j4 : 0 < N.b * (N.u * (1 - N.c₂) + N.c₃ * (N.a - N.q)) - N.c₁ * (N.v * (N.a - N.q) + N.u) + N.p * N.v * (1 - N.c₂) - N.c₃ * N.p := by
      have h := mul_le_mul_of_nonneg_left (show N.v * (N.a - N.q) ≤ N.a - N.q by
        have := mul_le_mul_of_nonneg_right S.v1.le aq.le
        linarith) S.c₁.le
      have := mul_pos (show 0 < 1 - N.c₂ by linarith [S.c₁, S.c₃]) bup
      have := mul_pos (mul_pos S.b S.c₃) aq
      linarith
    intro j j1 j2
    fin_cases j
    · left_of j0
    · exact absurd rfl j1
    · left_of Tb
    · left_of N0
    · left_of j4
    · left_of N0
    · exact absurd rfl j2
  have side62 : Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] 6 2 := by
    have j0 : 0 < (N.a - N.q) * (1 - N.c₁ - N.c₃) + N.c₂ * (N.u - N.p) :=
      add_pos (mul_pos aq c13) (mul_pos S.c₂ (by linarith [S.u1, S.p1]))
    have j3 : 0 < N.a * N.p * (1 - N.c₃) - N.a * N.c₁ - N.c₁ * N.q * (N.u - 1) + N.c₂ * N.p * (N.u - 1) := by
      have h := mul_le_mul_of_nonneg_left (show N.q * (N.u - 1) ≤ N.u - N.q by
        have := mul_le_mul_of_nonneg_right S.q1.le S.u.le
        linarith) S.c₁.le
      have := mul_nonneg (mul_nonneg S.p.le (show 0 ≤ 1 - N.c₃ by linarith [S.c₁, S.c₂])) a'
      have := mul_pos (mul_pos S.c₂ S.p) S.u
      linarith
    intro j j1 j2
    fin_cases j
    · left_of j0
    · left_of Tb
    · exact absurd rfl j2
    · left_of j3
    · left_of T1
    · left_of j3
    · exact absurd rfl j1
  have side24 : Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] 2 4 := by
    intro j j1 j2
    fin_cases j
    · left_of (mul_pos aq bv)
    · left_of (show 0 < N.b * (N.a - N.q) + (N.b * N.u - N.p * (1 - N.v)) from add_pos (mul_pos S.b aq) bup)
    · exact absurd rfl j1
    · left_of X5
    · exact absurd rfl j2
    · left_of X5
    · left_of T1
  have side45 : Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] 4 5 := by
    have Z : 0 < N.b * N.u - N.p * N.u + N.p * N.v := by
      have vu : 0 < N.v - N.u * (1 - N.b) := by
        have : 0 < N.q * (N.v - N.u * (1 - N.b)) := by
          have := mul_pos (mul_pos S.a S.v) p'
          linarith [S.IYZ]
        exact pos_of_mul_pos_right this S.q.le
      have : 0 < (1 - N.b) * (N.b * N.u - N.p * N.u + N.p * N.v) := by
        rcases le_or_gt N.p N.b with h | h
        · have := mul_pos b' (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 h) S.u.le) (mul_pos S.p S.v))
          linarith
        · have := mul_pos (sub_pos.2 h) vu
          have := mul_pos (mul_pos S.b S.v) p'
          linarith
      exact pos_of_mul_pos_right this b'.le
    have T : 0 < N.c₁ * (N.q * N.v - N.q * N.u * (1 - N.b) - N.a * N.v * (1 - N.p)) +
        N.c₂ * (N.a * N.p * N.v + N.b * N.q * N.u - N.b * N.u + N.p * N.u - N.p * N.v) +
        N.c₃ * (N.a * (N.b - N.p * (1 - N.v)) + N.b * N.q * (N.u - 1)) +
        (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.p * N.v + N.b * N.q * N.u) :=
      add_pos (add_pos (add_pos (mul_pos S.c₁ G0) (mul_pos S.c₂ F0)) (mul_pos S.c₃ X5))
        (mul_pos s0 (add_pos (mul_pos (mul_pos S.a S.p) S.v) (mul_pos (mul_pos S.b S.q) S.u)))
    intro j j1 j2
    fin_cases j
    · left_of G0
    · left_of F0
    · left_of X5
    · tilt_of Z
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of T
  have side51 : Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] 5 1 := by
    intro j j1 j2
    fin_cases j
    · left_of (mul_pos S.u pq)
    · exact absurd rfl j2
    · left_of (mul_pos S.p au)
    · tilt_of (mul_pos S.p S.u)
    · left_of F0
    · exact absurd rfl j1
    · left_of N0
  have side : ∀ j : Fin 5, Side N ![-N.p, N.a - N.q, N.u] ![0, 1, 0] (![1, 6, 2, 4, 5] j) (![1, 6, 2, 4, 5] (j + 1)) := by
    intro j
    fin_cases j
    exacts [side16, side62, side24, side45, side51]
  have pos : ∀ j : Fin 5, 0 ≤ cdet (N.e (![1, 6, 2, 4, 5] j)) (N.e (![1, 6, 2, 4, 5] (j + 1))) (N.e (![1, 6, 2, 4, 5] (j + 2)))
      ![-N.p, N.a - N.q, N.u] := by
    intro j
    fin_cases j
    · refine le_of_le_of_eq Tb.le ?_; sidecalc
    · refine le_of_le_of_eq T1.le ?_; sidecalc
    · refine le_of_le_of_eq X5.le ?_; sidecalc
    · refine le_of_le_of_eq F0.le ?_; sidecalc
    · refine le_of_le_of_eq N0.le ?_; sidecalc
  -- the second view
  have neg : ∀ j : Fin 5, cdet (N.e (![1, 6, 2, 4, 5] j)) (N.e (![1, 6, 2, 4, 5] (j + 1))) (N.e (![1, 6, 2, 4, 5] (j + 2)))
      ![i, -1, 0] < 0 := by
    have n0 : 0 < i * (1 - N.c₂ - N.c₃) - N.c₁ := by
      have := mul_lt_mul_of_pos_right (show 1 < i by linarith) (show 0 < 1 - N.c₂ - N.c₃ by linarith [S.c₁])
      linarith
    have n1 : 0 < N.b * (1 - N.c₃) - N.c₁ * (1 - N.v) - N.c₂ * (i * (1 - N.v)) := by
      have h1 := mul_lt_mul_of_pos_left iv S.c₂
      have h2 := mul_le_mul_of_nonneg_left (show 1 - N.v ≤ N.b by linarith) S.c₁.le
      have h3 := mul_pos S.b s0
      linarith
    have n2 : 0 < N.b - N.p * (1 - N.v) - i * (N.q * (1 - N.v)) := sub_pos.2 i3
    intro j
    fin_cases j
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos n0); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos n1); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos n2); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos S.v ip)); sidecalc
    · refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_pos S.c₃ ip)); sidecalc
  have a1i : 0 < N.a * i + N.u - 1 := by
    have := mul_pos S.a i0
    linarith [S.u1]
  have k2 : 0 < N.a * i + i * N.q * (N.u - 1) + N.p * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos S.a i0) (mul_nonneg (mul_pos i0 S.q).le u')) (mul_nonneg S.p.le u')
  have side05 : Side N ![i, -1, 0] ![0, 0, 1] 0 5 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · tilt_of pq
    · left_of iq
    · left_of (mul_pos S.u iq)
    · left_of (mul_pos S.v iq)
    · exact absurd rfl j2
    · left_of (mul_pos S.c₃ iq)
  have side53 : Side N ![i, -1, 0] ![0, 0, 1] 5 3 := by
    have j4 : 0 < i * (N.a * N.v + N.q * (N.u - N.v)) - N.b * N.u + N.p * (N.u - N.v) := by
      have h := mul_le_mul_of_nonneg_right (show 1 - N.p ≤ i * N.q by linarith) (show 0 ≤ N.u - N.v by linarith [S.u1, S.v1])
      have h' := mul_le_mul_of_nonneg_right (show 1 ≤ i * N.a by
        have := mul_le_mul (show 1 ≤ i by linarith) S.a1 zero_le_one i0.le
        linarith) S.v.le
      have := mul_pos S.u b'
      linarith
    have T : 0 < N.c₁ * (N.u * (i * N.q + N.p - 1)) + N.c₂ * (N.u * (N.p - i * (1 - N.q))) +
        N.c₃ * (N.a * i + i * N.q * (N.u - 1) + N.p * (N.u - 1)) + (1 - N.c₁ - N.c₂ - N.c₃) * (i * N.q * N.u + N.p * N.u) :=
      add_pos (add_pos (add_pos (mul_pos S.c₁ (mul_pos S.u iq)) (mul_pos S.c₂ (mul_pos S.u ip))) (mul_pos S.c₃ k2))
        (mul_pos s0 (add_pos (mul_pos (mul_pos i0 S.q) S.u) (mul_pos S.p S.u)))
    intro j j1 j2
    fin_cases j
    · left_of (mul_pos S.u iq)
    · left_of (mul_pos S.u ip)
    · left_of k2
    · exact absurd rfl j2
    · left_of j4
    · exact absurd rfl j1
    · left_of T
  have side32 : Side N ![i, -1, 0] ![0, 0, 1] 3 2 := by
    have j4 : 0 < N.a * i * (1 - N.v) + N.b * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a i0) v') (mul_nonneg S.b.le u')
    have T : 0 < N.a * i * (1 - N.c₃) + N.c₁ * (N.u - 1) + N.c₂ * i * (N.u - 1) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a i0) (show 0 < 1 - N.c₃ by linarith [S.c₁, S.c₂]))
        (mul_nonneg S.c₁.le u')) (mul_nonneg (mul_pos S.c₂ i0).le u')
    intro j j1 j2
    fin_cases j
    · left_of a1i
    · left_of (mul_pos i0 au)
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of j4
    · left_of k2
    · left_of T
  have side20 : Side N ![i, -1, 0] ![0, 0, 1] 2 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of i1'
    · exact absurd rfl j1
    · left_of a1i
    · left_of bv
    · left_of iq
    · left_of (show 0 < N.c₁ + N.c₂ * i + N.c₃ - 1 by linarith)
  have side' : ∀ j : Fin 4, Side N ![i, -1, 0] ![0, 0, 1] (![0, 5, 3, 2] j) (![0, 5, 3, 2] (j + 1)) := by
    intro j
    fin_cases j
    exacts [side05, side53, side32, side20]
  have pos' : ∀ j : Fin 4, 0 ≤ cdet (N.e (![0, 5, 3, 2] j)) (N.e (![0, 5, 3, 2] (j + 1))) (N.e (![0, 5, 3, 2] (j + 2)))
      ![-N.p, N.a - N.q, N.u] := by
    have w : 0 ≤ N.q * (N.u - 1) + N.a * (1 - N.p) := add_nonneg (mul_nonneg S.q.le u') (mul_pos S.a p').le
    intro j
    fin_cases j
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq w ?_; sidecalc
    · refine le_of_le_of_eq w ?_; sidecalc
  have ne : ∃ j, (![-N.p, N.a - N.q, N.u] : Fin 3 → ℝ) j ≠ 0 := ⟨2, by simpa using S.u.ne'⟩
  exact two_views' hD _ ![i, -1, 0] ![0, 1, 0] ![0, 0, 1] ne ⟨1, by simp⟩ ![1, 6, 2, 4, 5] ![0, 5, 3, 2]
    (by decide) (by decide) (by decide) (by decide) side side' pos neg pos' A

/-- **The mirror image of the fourth piece.** -/
theorem sameRow_four' (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : SameRow N)
    (h1 : N.c₁ * (N.u + N.a - N.v) < N.b * (1 - N.c₃ - N.c₂))
    (h2 : (1 - N.c₁ - N.c₂) * (1 - N.v) < N.c₃ * N.b)
    (h3 : (1 - N.c₁ - N.c₂) * (N.v * (1 - N.q)) < N.c₃ * (N.p - N.b * (1 - N.q)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) :=
  of_mirror hD A fun _ hD' => sameRow_four hD' S.mirrored h1 h2 h3 A

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

private theorem seven_eq (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

private theorem sameRow_of {a u b v p q c₁ c₂ c₃ : ℝ} (a1 : 1 ≤ a) (u1 : 1 ≤ u) (b1 : b < 1) (v1 : v < 1) (p1 : p < 1) (q1 : q < 1) (bv : 1 < b + v)
    (pq : 1 < p + q) (IYZ : a * v * (1 - p) + u * q * (1 - b) < v * q) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃) (csum : c₁ + c₂ + c₃ < 1) :
    SameRow ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
  ⟨⟨zero_lt_one.trans_le a1, zero_lt_one.trans_le u1, show 0 < b by linarith, show 0 < v by linarith, show 0 < p by linarith,
    show 0 < q by linarith, c10, c20, c30, csum, pq, show 1 < a + u by linarith, bv⟩, a1, u1, b1, v1, p1, q1, IYZ⟩

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

/-- **Two large coefficients in one row.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly independent, and `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`. The seventh point, the *tip*, is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`.
Suppose that `a, u ≥ 1`, that `b, v, p, q < 1`, that `b + v` and `p + q` are greater than `1`, and that `a v (1 - p) + u q (1 - b) < v q`.

The solid is locally Rupert, for all lengths and angles, if
* `a * (1 - b) * (1 - c₁ - c₃) < c₂ * (v - u * (1 - b))`

All hypotheses hold for `a, u = 8/5, 6/5`, `b, v = 9/10, 9/10`, `p, q = 4/5, 9/10`, `c₁, c₂, c₃ = 2/5, 3/10, 1/10`. -/
theorem sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    a * (1 - b) * (1 - c₁ - c₃) < c₂ * (v - u * (1 - b)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h
  rw [seven_eq]
  exact sameRow_one (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h _

/-- **First, mirrored, piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `u * (1 - p) * (1 - c₁ - c₂) < c₃ * (q - a * (1 - p))`

All hypotheses hold for `a, u = 6/5, 8/5`, `b, v = 4/5, 9/10`, `p, q = 9/10, 9/10`, `c₁, c₂, c₃ = 2/5, 1/10, 3/10`. -/
theorem sixVerticesAndATipWithTwoLargeInARowMirroredFirstPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    u * (1 - p) * (1 - c₁ - c₂) < c₃ * (q - a * (1 - p)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h
  rw [seven_eq]
  exact sameRow_one' (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h _

/-- **Second piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `(1 - c₂ - c₃) * (b * (a * v + (1 - b) * (u - 1))) < c₁ * (a * b * v + a * (1 - v) * (b + v - 1) + b * v * (u - 1))`

All hypotheses hold for `a, u = 11/10, 9/5`, `b, v = 9/10, 3/10`, `p, q = 4/5, 4/5`, `c₁, c₂, c₃ = 3/10, 1/5, 3/10`. -/
theorem sixVerticesAndATipWithTwoLargeInARowSecondPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (1 - c₂ - c₃) * (b * (a * v + (1 - b) * (u - 1))) < c₁ * (a * b * v + a * (1 - v) * (b + v - 1) + b * v * (u - 1)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h
  rw [seven_eq]
  exact sameRow_two (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h _

/-- **Second, mirrored, piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `(1 - c₃ - c₂) * (p * (u * q + (1 - p) * (a - 1))) < c₁ * (u * p * q + u * (1 - q) * (p + q - 1) + p * q * (a - 1))`

All hypotheses hold for `a, u = 9/5, 11/10`, `b, v = 4/5, 4/5`, `p, q = 9/10, 3/10`, `c₁, c₂, c₃ = 3/10, 3/10, 1/5`. -/
theorem sixVerticesAndATipWithTwoLargeInARowMirroredSecondPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    (1 - c₃ - c₂) * (p * (u * q + (1 - p) * (a - 1))) < c₁ * (u * p * q + u * (1 - q) * (p + q - 1) + p * q * (a - 1)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h
  rw [seven_eq]
  exact sameRow_two' (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h _

/-- **Third piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `b < p`
* `b * (a + u - q) < p * (a + u - v)`
*
  `(1 - c₂ - c₃) * (p * (q * u * (1 - b) + v * (1 - p) * (a - 1))) < c₁ * (p * q * u * v + (a - 1) * p * q * v - (1 - p) * (1 - q) * u * v + (1 -
  b) * (1 - q) * q * u)`

All hypotheses hold for `a, u = 3/2, 2`, `b, v = 7/10, 4/5`, `p, q = 9/10, 4/5`, `c₁, c₂, c₃ = 2/5, 1/5, 1/10`. -/
theorem sixVerticesAndATipWithTwoLargeInARowThirdPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    b < p →
    b * (a + u - q) < p * (a + u - v) →
    (1 - c₂ - c₃) * (p * (q * u * (1 - b) + v * (1 - p) * (a - 1))) < c₁ * (p * q * u * v + (a - 1) * p * q * v - (1 - p) * (1 - q) * u * v + (1 -
        b) * (1 - q) * q * u) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum bp h3 h4
  rw [seven_eq]
  exact sameRow_three (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) bp h3 h4 _

/-- **Third, mirrored, piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `p < b`
* `p * (u + a - v) < b * (u + a - q)`
*
  `(1 - c₃ - c₂) * (b * (v * a * (1 - p) + q * (1 - b) * (u - 1))) < c₁ * (b * v * a * q + (u - 1) * b * v * q - (1 - b) * (1 - v) * a * q + (1 -
  p) * (1 - v) * v * a)`

All hypotheses hold for `a, u = 2, 3/2`, `b, v = 9/10, 4/5`, `p, q = 7/10, 4/5`, `c₁, c₂, c₃ = 2/5, 1/10, 1/5`. -/
theorem sixVerticesAndATipWithTwoLargeInARowMirroredThirdPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    p < b →
    p * (u + a - v) < b * (u + a - q) →
    (1 - c₃ - c₂) * (b * (v * a * (1 - p) + q * (1 - b) * (u - 1))) < c₁ * (b * v * a * q + (u - 1) * b * v * q - (1 - b) * (1 - v) * a * q + (1 -
        p) * (1 - v) * v * a) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum bp h3 h4
  rw [seven_eq]
  exact sameRow_three' (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) bp h3 h4 _

/-- **Fourth piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `c₁ * (a + u - q) < p * (1 - c₂ - c₃)`
* `(1 - c₁ - c₃) * (1 - q) < c₂ * p`
* `(1 - c₁ - c₃) * (q * (1 - v)) < c₂ * (b - p * (1 - v))`

All hypotheses hold for `a, u = 8/5, 3/2`, `b, v = 7/10, 4/5`, `p, q = 4/5, 9/10`, `c₁, c₂, c₃ = 1/10, 1/2, 1/10`. -/
theorem sixVerticesAndATipWithTwoLargeInARowFourthPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    c₁ * (a + u - q) < p * (1 - c₂ - c₃) →
    (1 - c₁ - c₃) * (1 - q) < c₂ * p →
    (1 - c₁ - c₃) * (q * (1 - v)) < c₂ * (b - p * (1 - v)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3
  rw [seven_eq]
  exact sameRow_four (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h1 h2 h3 _

/-- **Fourth, mirrored, piece.** With the notation and the hypotheses of `sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert`:

The solid is locally Rupert, for all lengths and angles, if
* `c₁ * (u + a - v) < b * (1 - c₃ - c₂)`
* `(1 - c₁ - c₂) * (1 - v) < c₃ * b`
* `(1 - c₁ - c₂) * (v * (1 - q)) < c₃ * (p - b * (1 - q))`

All hypotheses hold for `a, u = 3/2, 8/5`, `b, v = 4/5, 9/10`, `p, q = 7/10, 4/5`, `c₁, c₂, c₃ = 1/10, 1/10, 1/2`. -/
theorem sixVerticesAndATipWithTwoLargeInARowMirroredFourthPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → b < 1 → v < 1 → p < 1 → q < 1 → 1 < b + v → 1 < p + q → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    c₁ * (u + a - v) < b * (1 - c₃ - c₂) →
    (1 - c₁ - c₂) * (1 - v) < c₃ * b →
    (1 - c₁ - c₂) * (v * (1 - q)) < c₃ * (p - b * (1 - q)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum h1 h2 h3
  rw [seven_eq]
  exact sameRow_four' (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (sameRow_of a1 u1 b1 v1 p1 q1 bv pq IYZ c10 c20 c30 csum) h1 h2 h3 _

theorem sixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyEightInequalitiesUnlessLocallyRupert :
    SixVerticesAndATipWithTwoLargeCoefficientsInARowSatisfyEightInequalitiesUnlessLocallyRupert := by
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

/-! ## The examples of the statements -/

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowFirstPieceIsLocallyRupert P (8/5) (6/5) (9/10) (9/10) (4/5) (9/10) (2/5) (3/10) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowMirroredFirstPieceIsLocallyRupert P (6/5) (8/5) (4/5) (9/10) (9/10) (9/10) (2/5) (1/10) (3/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowSecondPieceIsLocallyRupert P (11/10) (9/5) (9/10) (3/10) (4/5) (4/5) (3/10) (1/5) (3/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowMirroredSecondPieceIsLocallyRupert P (9/5) (11/10) (4/5) (4/5) (9/10) (3/10) (3/10) (3/10) (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowThirdPieceIsLocallyRupert P (3/2) (2) (7/10) (4/5) (9/10) (4/5) (2/5) (1/5) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowMirroredThirdPieceIsLocallyRupert P (2) (3/2) (9/10) (4/5) (7/10) (4/5) (2/5) (1/10) (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowFourthPieceIsLocallyRupert P (8/5) (3/2) (7/10) (4/5) (4/5) (9/10) (1/10) (1/2) (1/10) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :=
  sixVerticesAndATipWithTwoLargeInARowMirroredFourthPieceIsLocallyRupert P (3/2) (8/5) (4/5) (9/10) (7/10) (4/5) (1/10) (1/10) (1/2) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The conclusion of the last statement holds at its example. -/
example : (((1/10:ℝ)) * (((9/10:ℝ)) - ((19/10:ℝ)) * (1 - ((4/5:ℝ)))) ≤ ((17/10:ℝ)) * (1 - ((4/5:ℝ))) * (1 - ((3/10:ℝ)) - ((1/5:ℝ)))) ∧
    (((1/5:ℝ)) * (((3/5:ℝ)) - ((17/10:ℝ)) * (1 - ((4/5:ℝ)))) ≤ ((19/10:ℝ)) * (1 - ((4/5:ℝ))) * (1 - ((3/10:ℝ)) - ((1/10:ℝ)))) ∧
    (((3/10:ℝ)) * (((17/10:ℝ)) * ((4/5:ℝ)) * ((9/10:ℝ)) + ((17/10:ℝ)) * (1 - ((9/10:ℝ))) * (((4/5:ℝ)) + ((9/10:ℝ)) - 1) + ((4/5:ℝ)) * ((9/10:ℝ)) *
        (((19/10:ℝ)) - 1)) ≤ (1 - ((1/10:ℝ)) - ((1/5:ℝ))) * (((4/5:ℝ)) * (((17/10:ℝ)) * ((9/10:ℝ)) + (1 - ((4/5:ℝ))) * (((19/10:ℝ)) - 1)))) ∧
    (((3/10:ℝ)) * (((19/10:ℝ)) * ((4/5:ℝ)) * ((3/5:ℝ)) + ((19/10:ℝ)) * (1 - ((3/5:ℝ))) * (((4/5:ℝ)) + ((3/5:ℝ)) - 1) + ((4/5:ℝ)) * ((3/5:ℝ)) *
        (((17/10:ℝ)) - 1)) ≤ (1 - ((1/5:ℝ)) - ((1/10:ℝ))) * (((4/5:ℝ)) * (((19/10:ℝ)) * ((3/5:ℝ)) + (1 - ((4/5:ℝ))) * (((17/10:ℝ)) - 1)))) ∧
    (((4/5:ℝ)) < ((4/5:ℝ)) → ((4/5:ℝ)) * (((17/10:ℝ)) + ((19/10:ℝ)) - ((3/5:ℝ))) < ((4/5:ℝ)) * (((17/10:ℝ)) + ((19/10:ℝ)) - ((9/10:ℝ))) →
        ((3/10:ℝ)) * (((4/5:ℝ)) * ((3/5:ℝ)) * ((19/10:ℝ)) * ((9/10:ℝ)) + (((17/10:ℝ)) - 1) * ((4/5:ℝ)) * ((3/5:ℝ)) * ((9/10:ℝ)) - (1 - ((4/5:ℝ))) *
        (1 - ((3/5:ℝ))) * ((19/10:ℝ)) * ((9/10:ℝ)) + (1 - ((4/5:ℝ))) * (1 - ((3/5:ℝ))) * ((3/5:ℝ)) * ((19/10:ℝ))) ≤ (1 - ((1/10:ℝ)) - ((1/5:ℝ))) *
        (((4/5:ℝ)) * (((3/5:ℝ)) * ((19/10:ℝ)) * (1 - ((4/5:ℝ))) + ((9/10:ℝ)) * (1 - ((4/5:ℝ))) * (((17/10:ℝ)) - 1)))) ∧
    (((4/5:ℝ)) < ((4/5:ℝ)) → ((4/5:ℝ)) * (((19/10:ℝ)) + ((17/10:ℝ)) - ((9/10:ℝ))) < ((4/5:ℝ)) * (((19/10:ℝ)) + ((17/10:ℝ)) - ((3/5:ℝ))) →
        ((3/10:ℝ)) * (((4/5:ℝ)) * ((9/10:ℝ)) * ((17/10:ℝ)) * ((3/5:ℝ)) + (((19/10:ℝ)) - 1) * ((4/5:ℝ)) * ((9/10:ℝ)) * ((3/5:ℝ)) - (1 - ((4/5:ℝ))) *
        (1 - ((9/10:ℝ))) * ((17/10:ℝ)) * ((3/5:ℝ)) + (1 - ((4/5:ℝ))) * (1 - ((9/10:ℝ))) * ((9/10:ℝ)) * ((17/10:ℝ))) ≤ (1 - ((1/5:ℝ)) - ((1/10:ℝ)))
        * (((4/5:ℝ)) * (((9/10:ℝ)) * ((17/10:ℝ)) * (1 - ((4/5:ℝ))) + ((3/5:ℝ)) * (1 - ((4/5:ℝ))) * (((19/10:ℝ)) - 1)))) ∧
    (((3/10:ℝ)) * (((17/10:ℝ)) + ((19/10:ℝ)) - ((3/5:ℝ))) < ((4/5:ℝ)) * (1 - ((1/10:ℝ)) - ((1/5:ℝ))) → (1 - ((3/10:ℝ)) - ((1/5:ℝ))) * (1 -
        ((3/5:ℝ))) < ((1/10:ℝ)) * ((4/5:ℝ)) → ((1/10:ℝ)) * (((4/5:ℝ)) - ((4/5:ℝ)) * (1 - ((9/10:ℝ)))) ≤ (1 - ((3/10:ℝ)) - ((1/5:ℝ))) * (((3/5:ℝ)) *
        (1 - ((9/10:ℝ))))) ∧
    (((3/10:ℝ)) * (((19/10:ℝ)) + ((17/10:ℝ)) - ((9/10:ℝ))) < ((4/5:ℝ)) * (1 - ((1/5:ℝ)) - ((1/10:ℝ))) → (1 - ((3/10:ℝ)) - ((1/10:ℝ))) * (1 -
        ((9/10:ℝ))) < ((1/5:ℝ)) * ((4/5:ℝ)) → ((1/5:ℝ)) * (((4/5:ℝ)) - ((4/5:ℝ)) * (1 - ((3/5:ℝ)))) ≤ (1 - ((3/10:ℝ)) - ((1/10:ℝ))) * (((9/10:ℝ)) *
        (1 - ((3/5:ℝ))))) := by
  norm_num

end MinimalityExtra
