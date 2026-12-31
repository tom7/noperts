module

public import MinimalityExtra.TwoRowStar
public import MinimalityExtra.TieInAPairViews

/-!
# Six vertices and a tip: two instances of the test with two rows

The notation is that of `MinimalityExtra/TieInAPair.lean`. The origin is the common point of three planes, `I, J, K = P 0, P 1, P 2`, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

The first vector is `w = J - X`, with the outline `I`, `K`, `X`, `Z`. The second one is

- in `star_edge_KY`: `Y - K`, with the outline `I`, `J`, `X`, `Y`;
- in `star_line_IKY_IJT`: the common line of the faces `IKY` and `IJT`, with the outline `T`, `J`, `X`, `Y`, `I`.

In both cases `u = (x, 0, y)` in the coordinates, and `-(w + λ u) = (-λ x, a - 1, u - λ y)`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair

variable {N : Nums} {P : Fin 3 → ℝ³} {r d : Fin 3 → ℝ}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, zero_add]; ring))

theorem turn_eq (N : Nums) (P : Fin 3 → ℝ³) (i j k : Fin 7) (s : Fin 3 → ℝ) :
    det3 (pt N P j - pt N P i) (pt N P k - pt N P j) (vec P s) = det3 (P 0) (P 1) (P 2) * cdet (N.e i) (N.e j) (N.e k) s := by
  simp only [pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **A view and its outline, from the signs.** If all tilts of `r` by a small multiple of `d` have the outline `c`, and no turn of `c` at `z` is
negative in the coordinates, then `r` is a limit of views with the outline `c` whose turns have no wrong sign at `z`. -/
theorem tilt_mem (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hr : ∃ i, r i ≠ 0) {k : ℕ} (c : Fin (k + 3) → Fin 7)
    (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (h : ∀ i, Side N r d (c i) (c (i + 1))) (z : Fin 3 → ℝ)
    (hz : ∀ i, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z) :
    let b := fun i => det3 (pt N P (c (i + 1)) - pt N P (c i)) (pt N P (c (i + 2)) - pt N P (c (i + 1)))
    vec P r ∈ closure {u | HasOutline (pt N P) u c ∧ ∀ i, 0 ≤ b i u * b i (vec P z)} := by
  intro b
  have pos := eventually_all.2 fun i => (h i _ (next i).1 (next i).2).ev
  refine mem_closure_of_tendsto (tends _ (vec P d)) ?_
  filter_upwards [outline_ev hD hr h, pos] with τ o p
  refine ⟨o, fun i => ?_⟩
  have e : b i (vec P r + τ • vec P d) = det3 (P 0) (P 1) (P 2) *
      (cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) r + τ * cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) d) := by
    simp only [b, pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have ez : b i (vec P z) = det3 (P 0) (P 1) (P 2) * cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z := turn_eq N P _ _ _ z
  rw [e, ez]
  have := mul_nonneg (mul_nonneg (mul_self_nonneg (det3 (P 0) (P 1) (P 2))) (p i).le) (hz i)
  linear_combination this

/-- The inequalities that both instances use. They say that `I`, `K`, `X`, `Z` is the outline next to the view `J - X`
(`F1` is the inequality of the face `IKY`), and `turn` that the second outline has no wrong turn at `J - X`. -/
structure Shape (N : Nums) : Prop where
  a : 0 < N.a
  b : 0 < N.b
  v : 0 < N.v
  p : 0 < N.p
  q : 0 < N.q
  c₁ : 0 < N.c₁
  c₂ : 0 < N.c₂
  c₃ : 0 < N.c₃
  sum : N.c₁ + N.c₂ + N.c₃ < 1
  pq : 1 < N.p + N.q
  a1 : N.a < 1
  au : 1 < N.a + N.u
  bv : 1 < N.b + N.v
  F1 : N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u
  tipXZ : N.c₁ * N.u * (1 - N.q) + N.c₃ * N.p * (1 - N.a) < N.p * N.u * (1 - N.c₂)
  tipIK : (1 - N.a) * (1 - N.c₁ - N.c₃) < N.c₂ * N.u
  sideY : N.v * (1 - N.a) * (1 - N.p) < N.q * N.u * (1 - N.b)
  tipZI : N.c₃ * (1 - N.a) * (1 - N.p) < N.u * (N.q * (1 - N.c₁) - N.c₂ * (1 - N.p))
  turn : N.u * (1 - N.b) ≤ N.v * (1 - N.a)

theorem Shape.u (S : Shape N) : 0 < N.u := by linarith [S.a1, S.au]

/-- **Both instances.** The second vector is `(x, 0, y)` with `0 < x + y`, and `r'` is its outline. The inequalities `t0` to `t3` say that the four turns of
`I`, `K`, `X`, `Z` have no wrong sign at `-(w + λ u)`. -/
theorem star (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Shape N) (x y lam : ℝ) (xy : 0 < x + y)
    (t0 : N.a + N.u - 1 ≤ lam * (N.a * (x + y)))
    (t1 : N.p * (N.a + N.u - 1) ≤ lam * (N.a * (x + N.p * y) - N.q * x * (1 - N.u)))
    (t2 : N.u * (N.p + N.q - 1) ≤ lam * (N.q * N.u * x + y * (N.q - N.a * (1 - N.p))))
    (t3 : N.q * N.u - (1 - N.a) * (1 - N.p) ≤ lam * (N.q * (x + y)))
    {l : ℕ} (r' : Fin (l + 3) → Fin 7) (hr' : Function.Injective r')
    (h2 : let b' := fun i => det3 (pt N P (r' (i + 1)) - pt N P (r' i)) (pt N P (r' (i + 2)) - pt N P (r' (i + 1)))
      vec P ![x, 0, y] ∈ closure {v | HasOutline (pt N P) v r' ∧ ∀ i, 0 ≤ b' i v * b' i (vec P ![0, 1 - N.a, -N.u])})
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have a' := sub_pos.2 S.a1
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have lam0 : 0 ≤ lam := (pos_of_mul_pos_left (au.trans_le t0) (mul_pos S.a xy).le).le
  have side : ∀ i : Fin 4, Side N ![0, 1 - N.a, -N.u] ![-N.p, 1, 0] (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1)) := by
    have YIK : 0 < (1 - N.a) * (N.b + N.v - 1) := mul_pos a' bv
    have ZIK : 0 < N.q * N.u - (1 - N.a) * (1 - N.p) := by
      have h : (1 - N.b) * (N.q * N.u) < N.v * (N.q * N.u) := mul_lt_mul_of_pos_right (by linarith) (mul_pos S.q S.u)
      have : N.v * ((1 - N.a) * (1 - N.p)) < N.v * (N.q * N.u) := by linarith [S.sideY]
      exact sub_pos.2 (lt_of_mul_lt_mul_left this S.v.le)
    have s02 : Side N ![0, 1 - N.a, -N.u] ![-N.p, 1, 0] 0 2 := by
      have T : 0 < N.c₂ * N.u - (1 - N.a) * (1 - N.c₁ - N.c₃) := sub_pos.2 S.tipIK
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq au ?_; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq au ?_; sidecalc
      · left; refine lt_of_lt_of_eq YIK ?_; sidecalc
      · left; refine lt_of_lt_of_eq ZIK ?_; sidecalc
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    have s23 : Side N ![0, 1 - N.a, -N.u] ![-N.p, 1, 0] 2 3 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq au ?_; sidecalc
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos S.p au) ?_; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.p au) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₁ au) ?_; sidecalc
    have s35 : Side N ![0, 1 - N.a, -N.u] ![-N.p, 1, 0] 3 5 := by
      have Y : 0 < N.p * N.u - N.v * N.p * (1 - N.a) - N.b * N.u * (1 - N.q) := by linarith [S.F1]
      have T : 0 < N.p * N.u * (1 - N.c₂) - N.c₁ * N.u * (1 - N.q) - N.c₃ * N.p * (1 - N.a) := by linarith [S.tipXZ]
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq (mul_pos S.u pq) ?_; sidecalc
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos (mul_pos S.p S.u) S.q) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.p au) ?_; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq Y ?_; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    have s50 : Side N ![0, 1 - N.a, -N.u] ![-N.p, 1, 0] 5 0 := by
      have Y : 0 < N.q * N.u * (1 - N.b) - N.v * (1 - N.a) * (1 - N.p) := sub_pos.2 S.sideY
      have T : 0 < N.u * (N.q * (1 - N.c₁) - N.c₂ * (1 - N.p)) - N.c₃ * (1 - N.a) * (1 - N.p) := sub_pos.2 S.tipZI
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos S.u pq) ?_; sidecalc
      · left; refine lt_of_lt_of_eq ZIK ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.u pq) ?_; sidecalc
      · left; refine lt_of_lt_of_eq Y ?_; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    intro i
    fin_cases i
    exacts [s02, s23, s35, s50]
  have turns : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![-(lam * x), N.a - 1, N.u - lam * y] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq (sub_nonneg.2 t0) ?_; sidecalc
    · refine le_of_le_of_eq (sub_nonneg.2 t1) ?_; sidecalc
    · refine le_of_le_of_eq (sub_nonneg.2 t2) ?_; sidecalc
    · refine le_of_le_of_eq (sub_nonneg.2 t3) ?_; sidecalc
  have ne : ∃ i, (![0, 1 - N.a, -N.u] : Fin 3 → ℝ) i ≠ 0 := ⟨2, by simpa using S.u.ne'⟩
  have m : -(vec P ![0, 1 - N.a, -N.u] + lam • vec P ![x, 0, y]) = vec P ![-(lam * x), N.a - 1, N.u - lam * y] := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  exact locallyRupert_of_two_rows (pt N P) ![0, 2, 3, 5] r' (vec P ![0, 1 - N.a, -N.u]) (vec P ![x, 0, y]) lam (by decide) hr' lam0 (vec_ne hD ne)
    (m ▸ tilt_mem hD ne ![0, 2, 3, 5] (by decide) side _ turns) h2 A

/-- **The edge `KY` as the second vector.** With the inequalities of `Shape`, the solid is locally Rupert, and so is every linear image of it, if `v < 1`, `low` (the inequality of the face `IJZ`) holds,
the two
inequalities `tipIJ` and `sideZ` hold (they say that `I`, `J`, `X`, `Y` is the outline next to the view `Y - K`), and `λ` satisfies `t0` to `t3`. -/
theorem star_edge_KY (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Shape N) (v1 : N.v < 1)
    (low : N.p * (1 - N.v) * N.a + N.q * (1 - N.u) * N.b < N.a * N.b) (tipIJ : (1 - N.v) * (1 - N.c₁ - N.c₂) < N.b * N.c₃)
    (sideZ : (1 - N.a) * N.p * (1 - N.v) < N.b * N.u * (1 - N.q)) (lam : ℝ)
    (t0 : N.a + N.u - 1 ≤ lam * (N.a * (N.b + N.v - 1)))
    (t1 : N.p * (N.a + N.u - 1) ≤ lam * (N.a * (N.b - N.p * (1 - N.v)) - N.q * N.b * (1 - N.u)))
    (t2 : N.u * (N.p + N.q - 1) ≤ lam * (N.q * N.u * N.b - (1 - N.v) * (N.q - N.a * (1 - N.p))))
    (t3 : N.q * N.u - (1 - N.a) * (1 - N.p) ≤ lam * (N.q * (N.b + N.v - 1)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have a' := sub_pos.2 S.a1
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have v' := sub_pos.2 v1
  have s' : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have XI : 0 < N.b * N.u - (1 - N.a) * (1 - N.v) := by
    have h : (1 - N.v) * (N.a + N.u - 1) > 0 := mul_pos v' au
    linarith [S.turn]
  have low' : 0 < N.a * N.b - N.p * (1 - N.v) * N.a - N.q * (1 - N.u) * N.b := by linarith
  have side : ∀ i : Fin 4, Side N ![N.b, 0, N.v - 1] ![0, N.a, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
    have s01 : Side N ![N.b, 0, N.v - 1] ![0, N.a, -1] 0 1 := by
      have Z : 0 < (N.p + N.q - 1) * (1 - N.v) := mul_pos pq v'
      have T : 0 < N.b * N.c₃ - (1 - N.v) * (1 - N.c₁ - N.c₂) := sub_pos.2 tipIJ
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq bv ?_; sidecalc
      · left; refine lt_of_lt_of_eq XI ?_; sidecalc
      · left; refine lt_of_lt_of_eq bv ?_; sidecalc
      · left; refine lt_of_lt_of_eq Z ?_; sidecalc
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    have s13 : Side N ![N.b, 0, N.v - 1] ![0, N.a, -1] 1 3 := by
      have Z : 0 < N.b * N.u * (1 - N.q) - (1 - N.a) * N.p * (1 - N.v) := sub_pos.2 sideZ
      have T : 0 < N.b * (N.a + N.u - 1) * (1 - N.c₂) + (1 - N.a) * (N.b * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (N.b + N.v - 1)) :=
        add_pos (mul_pos (mul_pos S.b au) (by linarith [S.sum, S.c₁, S.c₃])) (mul_pos a' (add_pos (mul_pos S.b s') (mul_pos S.c₁ bv)))
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq XI ?_; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
      · left; refine lt_of_lt_of_eq Z ?_; sidecalc
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    have s34 : Side N ![N.b, 0, N.v - 1] ![0, N.a, -1] 3 4 := by
      have T : 0 < N.c₁ * (N.a * (N.b + N.v - 1)) + N.c₂ * (N.b * (N.a + N.u - 1)) + (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.b) :=
        add_pos (add_pos (mul_pos S.c₁ (mul_pos S.a bv)) (mul_pos S.c₂ (mul_pos S.b au))) (mul_pos s' (mul_pos S.a S.b))
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq (mul_pos S.a bv) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.b au) ?_; sidecalc
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos (mul_pos S.a S.b) S.u) ?_; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq low' ?_; sidecalc
      · left; refine lt_of_lt_of_eq T ?_; sidecalc
    have s40 : Side N ![N.b, 0, N.v - 1] ![0, N.a, -1] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq bv ?_; sidecalc
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos S.a bv) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.a bv) ?_; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos S.q bv) ?_; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₂ bv) ?_; sidecalc
    intro i
    fin_cases i
    exacts [s01, s13, s34, s40]
  have turns : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) ![0, 1 - N.a, -N.u] := by
    have w : 0 ≤ N.v * (1 - N.a) - N.u * (1 - N.b) := sub_nonneg.2 S.turn
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq w ?_; sidecalc
    · refine le_of_le_of_eq w ?_; sidecalc
  have ne : ∃ i, (![N.b, 0, N.v - 1] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using S.b.ne'⟩
  have y : N.b + (N.v - 1) = N.b + N.v - 1 := by ring
  refine star hD S N.b (N.v - 1) lam (by linarith) (t0.trans_eq (by rw [y])) (t1.trans_eq (by ring)) (t2.trans_eq (by ring)) (t3.trans_eq (by rw [y])) ![0, 1, 3, 4] (by decide)
    (tilt_mem hD ne ![0, 1, 3, 4] (by decide) side _ turns) A

/-- **The common line of the faces `IKY` and `IJT` as the second vector.** With `s = 1 - c₁ - c₂` this vector is `s I - c₃ K`. With the inequalities of
`Shape`, the solid is locally Rupert, and so is every linear image of it, if the five inequalities `tipX`, `tipY`, `sideJX`, `sideZ`, `lowZ` hold (they say that
`T`, `J`, `X`, `Y`, `I` is the outline next to the vector) and `λ` satisfies `t0` to `t3`. -/
theorem star_line_IKY_IJT (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Shape N)
    (tipY : N.c₃ * (1 - N.b) < N.v * (1 - N.c₁ - N.c₂)) (tipX : (1 - N.v) * (1 - N.c₁ - N.c₂) < N.b * N.c₃)
    (sideJX : (1 - N.a) * (N.v * (1 - N.c₁ - N.c₂) + N.b * N.c₃) < N.u * (1 - N.c₁ - N.c₂))
    (sideZ : N.c₃ * N.p * (1 - N.a) < N.u * (1 - N.q) * (1 - N.c₁ - N.c₂))
    (lowZ : N.c₃ * (N.b * (N.q - N.a) + N.a * N.p) < (1 - N.c₁ - N.c₂) * (N.q * N.u - N.v * (N.q - N.a))) (lam : ℝ)
    (t0 : N.a + N.u - 1 ≤ lam * (N.a * (1 - N.c₁ - N.c₂ - N.c₃)))
    (t1 : N.p * (N.a + N.u - 1) ≤ lam * (N.a * (1 - N.c₁ - N.c₂ - N.p * N.c₃) - N.q * (1 - N.c₁ - N.c₂) * (1 - N.u)))
    (t2 : N.u * (N.p + N.q - 1) ≤ lam * (N.q * N.u * (1 - N.c₁ - N.c₂) - N.c₃ * (N.q - N.a * (1 - N.p))))
    (t3 : N.q * N.u - (1 - N.a) * (1 - N.p) ≤ lam * (N.q * (1 - N.c₁ - N.c₂ - N.c₃)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - N.c₁ - N.c₂ := ⟨_, rfl⟩
  rw [← hs] at tipY tipX sideJX sideZ lowZ t0 t1 t2 t3
  have a' := sub_pos.2 S.a1
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have s3 : 0 < s - N.c₃ := by linarith [S.sum]
  have s0 : 0 < s := s3.trans (sub_lt_self _ S.c₃)
  have c2 : 0 < 1 - N.c₂ := by linarith [S.sum, S.c₁, S.c₃]
  have Y : 0 < N.v * s - N.c₃ * (1 - N.b) := sub_pos.2 tipY
  have JX : 0 < N.u * s - (1 - N.a) * (N.v * s + N.b * N.c₃) := sub_pos.2 sideJX
  have X : 0 < N.u * s - N.c₃ * (1 - N.a) := by
    have := mul_le_mul_of_nonneg_left (show N.c₃ ≤ N.v * s + N.b * N.c₃ by linarith) a'.le
    linarith
  have side : ∀ i : Fin 5, Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] (![6, 1, 3, 4, 0] i) (![6, 1, 3, 4, 0] (i + 1)) := by
    have tie : 0 < N.c₃ * s := mul_pos S.c₃ s0
    have s61 : Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] 6 1 := by
      intro j j1 j2
      fin_cases j
      · right; constructor
        · subst hs; sidecalc
        · refine lt_of_lt_of_eq tie ?_; subst hs; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos c2 s3) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos c2 X) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos c2 Y) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos (mul_pos S.c₃ pq) c2) ?_; subst hs; sidecalc
      · exact absurd rfl j1
    have s13 : Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] 1 3 := by
      have Z : 0 < N.u * (1 - N.q) * s - N.c₃ * N.p * (1 - N.a) := sub_pos.2 sideZ
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq X ?_; subst hs; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos s0 au) ?_; subst hs; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq JX ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq Z ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos c2 X) ?_; subst hs; sidecalc
    have s34 : Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] 3 4 := by
      have K : 0 < N.a * (N.b * N.c₃ - (1 - N.v) * s) := mul_pos S.a (sub_pos.2 tipX)
      have Z : 0 < s * (N.q * N.u - N.v * (N.q - N.a)) - N.c₃ * (N.b * (N.q - N.a) + N.a * N.p) := sub_pos.2 lowZ
      have T : 0 < (1 - N.c₂) * (N.a * (N.v * s - N.c₃ * (1 - N.b))) + N.c₂ * (N.u * s - (1 - N.a) * (N.v * s + N.b * N.c₃)) :=
        add_pos (mul_pos c2 (mul_pos S.a Y)) (mul_pos S.c₂ JX)
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq (mul_pos S.a Y) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq JX ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq K ?_; subst hs; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq Z ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq T ?_; subst hs; sidecalc
    have s40 : Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq Y ?_; subst hs; sidecalc
      · right; constructor
        · sidecalc
        · refine lt_of_lt_of_eq (mul_pos s0 bv) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.a Y) ?_; subst hs; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos S.q Y) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₂ Y) ?_; subst hs; sidecalc
    have s06 : Side N ![s, 0, -N.c₃] ![0, s, -(2 * N.c₃)] 0 6 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · right; constructor
        · subst hs; sidecalc
        · refine lt_of_lt_of_eq tie ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₂ s3) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₂ X) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos S.c₂ Y) ?_; subst hs; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos (mul_pos S.c₂ S.c₃) pq) ?_; subst hs; sidecalc
      · exact absurd rfl j2
    intro i
    fin_cases i
    exacts [s61, s13, s34, s40, s06]
  have turns : ∀ i : Fin 5, 0 ≤ cdet (N.e (![6, 1, 3, 4, 0] i)) (N.e (![6, 1, 3, 4, 0] (i + 1))) (N.e (![6, 1, 3, 4, 0] (i + 2)))
      ![0, 1 - N.a, -N.u] := by
    have w : 0 ≤ N.v * (1 - N.a) - N.u * (1 - N.b) := sub_nonneg.2 S.turn
    have w3 : 0 ≤ (1 - N.a) * (N.v * s - N.c₃ * (1 - N.b)) + N.c₂ * (N.v * (1 - N.a) - N.u * (1 - N.b)) :=
      add_nonneg (mul_nonneg a'.le Y.le) (mul_nonneg S.c₂.le w)
    intro i
    fin_cases i
    · refine le_of_eq ?_; subst hs; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq w ?_; sidecalc
    · refine le_of_le_of_eq w3 ?_; subst hs; sidecalc
    · refine le_of_le_of_eq X.le ?_; subst hs; sidecalc
  have ne : ∃ i, (![s, 0, -N.c₃] : Fin 3 → ℝ) i ≠ 0 := ⟨0, by simpa using s0.ne'⟩
  refine star hD S s (-N.c₃) lam (by linarith) (t0.trans_eq (by rw [hs]; ring)) (t1.trans_eq (by ring)) (t2.trans_eq (by ring)) (t3.trans_eq (by rw [hs]; ring))
    ![6, 1, 3, 4, 0] (by decide) (tilt_mem hD ne ![6, 1, 3, 4, 0] (by decide) side _ turns) A

/-! ## An example -/

/-- `a = 39 / 1000`, `u = 4913 / 5000`, `b = 41 / 1000`, `v = 9817 / 10000`, `p = 121 / 250`, `q = 53 / 100`, tip `(1037 / 2000, 2353 / 5000, 27 / 2500)`. -/
noncomputable def example34 : Nums := ⟨39 / 1000, 41 / 1000, 4913 / 5000, 9817 / 10000, 121 / 250, 53 / 100, 1037 / 2000, 2353 / 5000, 27 / 2500⟩

theorem example34_shape : Shape example34 := by
  constructor <;> norm_num [example34]

/-- The first instance applies to `example34`, with `λ = 200`. -/
theorem example34_edge (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt example34 P i)) := by
  refine star_edge_KY hD example34_shape ?_ ?_ ?_ ?_ 200 ?_ ?_ ?_ ?_ A <;> norm_num [example34]

/-- The second instance applies to `example34`, with `λ = 6000`. -/
theorem example34_line (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt example34 P i)) := by
  refine star_line_IKY_IJT hD example34_shape ?_ ?_ ?_ ?_ ?_ 6000 ?_ ?_ ?_ ?_ A <;> norm_num [example34]

end MinimalityExtra.TwoRowStar
