module

public import MinimalityExtra.TwoRowFaces
public import MinimalityExtra.LeverPentagon

/-!
# Six vertices and a tip: two large coefficients and a view along the edge `I Z`

The origin is the common point of the planes `J K X`, `I K Y`, `I J Z`. Here `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.
The coefficients `u` and `v` are at least `1`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair
open MinimalityExtra.LeverPentagon (locallyRupert_of_outline)

variable {N : Nums} {P : Fin 3 → ℝ³}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Nums.e, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Pi.zero_apply, zero_add]; ring))

/-- A point on the left of a side, with the given positive number. -/
local macro "left_of" h:term : tactic => `(tactic| (left; refine lt_of_lt_of_eq $h ?_; sidecalc))

/-- A point on the line of a side, which goes to the left under the tilt. -/
local macro "tilt_of" h:term : tactic => `(tactic| (right; constructor; (· sidecalc); (· refine lt_of_lt_of_eq $h ?_; sidecalc)))

/-- A turn that is not negative, with the given number. -/
local macro "turn_of" h:term : tactic => `(tactic| (refine le_of_le_of_eq $h ?_; sidecalc))

/-- A positive affine function of the tip: its values at the origin and at `I, J, K`. -/
private theorem tip_pos {c₁ c₂ c₃ o x y z : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃) (s : c₁ + c₂ + c₃ < 1)
    (ho : 0 < o) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 < (1 - c₁ - c₂ - c₃) * o + c₁ * x + c₂ * y + c₃ * z := by
  have : 0 < 1 - c₁ - c₂ - c₃ := by linarith
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos this ho) (mul_nonneg h₁.le hx))
    (mul_nonneg h₂.le hy)) (mul_nonneg h₃.le hz)

/-- **A row, for all small tilts.** The turns of the outline are not negative at `z`, so `z` has a positive inner product with the view. -/
private theorem ev_row (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) {r d z : Fin 3 → ℝ}
    (hr : ∃ i, r i ≠ 0) (hz : ∃ i, z i ≠ 0) {k : ℕ} (c : Fin (k + 3) → Fin 7) (hc : Function.Injective c)
    (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (side : ∀ i, Side N r d (c i) (c (i + 1)))
    (turn : ∀ i, 0 ≤ cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) z) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪vec P r + τ • vec P d, vec P z⟫ := by
  have pos := eventually_all.2 fun i => (side i _ (next i).1 (next i).2).ev
  filter_upwards [outline_ev hD hr side, pos] with τ o p
  refine (consecutiveCornersOfAnOutline 7 k (pt N P) c hc hL (vec P z)).1 _ o (fun i => ?_) (vec_ne hD hz)
  have e : det3 (pt N P (c (i + 1)) - pt N P (c i)) (pt N P (c (i + 2)) - pt N P (c (i + 1))) (vec P r + τ • vec P d) =
      det3 (P 0) (P 1) (P 2) * (cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) r +
        τ * cdet (N.e (c i)) (N.e (c (i + 1))) (N.e (c (i + 2))) d) := by
    simp only [pt, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  dsimp only
  rw [e, turn_eq]
  have := mul_nonneg (mul_nonneg (mul_self_nonneg (det3 (P 0) (P 1) (P 2))) (p i).le) (turn i)
  linear_combination this

/-- The limit of a row. -/
private theorem lim_row {V M z : ℝ³} (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪V + τ • M, z⟫) : 0 ≤ ⟪V, z⟫ := by
  have c : Continuous fun w : ℝ³ => ⟪w, z⟫ := by fun_prop
  exact ge_of_tendsto ((c.tendsto V).comp (tends V M)) (h.mono fun _ h => h.le)

/-- A row with a tilt `-m`, so that the view itself has a positive product. -/
private theorem strict_row {V M z : ℝ³} (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪V + τ • M, z⟫) (hM : ⟪M, z⟫ ≤ 0) : 0 < ⟪V, z⟫ := by
  obtain ⟨τ, h, t0⟩ := (h.and self_mem_nhdsWithin).exists
  rw [inner_add_left, real_inner_smul_left] at h
  have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt (t0 : 0 < τ)) hM
  linarith

private theorem ev_inner {V M z : ℝ³} (h : 0 < ⟪V, z⟫) : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪V + τ • M, z⟫ := by
  have c : Continuous fun w : ℝ³ => ⟪w, z⟫ := by fun_prop
  exact ((c.tendsto V).comp (tends V M)).eventually_const_lt h

private theorem vec3 (P : Fin 3 → ℝ³) (x y z : ℝ) : vec P ![x, y, z] = x • P 0 + y • P 1 + z • P 2 := by
  simp [vec]

/-- The outline `I`, `Z`, `J`, `K` next to the view `K`. -/
private theorem side_atK (S : Base N) (a1 : N.a < 1) (b1 : N.b < 1) (p1 : N.p < 1) (q1 : N.q < 1) :
    ∀ i : Fin 4, Side N ![0, 0, 1] ![-1, -1, 0] (![0, 5, 1, 2] i) (![0, 5, 1, 2] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have a' := sub_pos.2 a1
  have b' := sub_pos.2 b1
  have p' := sub_pos.2 p1
  have q' := sub_pos.2 q1
  have X : 0 < N.q - N.a * (1 - N.p) := by
    have := mul_pos p' a'
    linarith
  have Y : 0 < N.p - N.b * (1 - N.q) := by
    have := mul_pos q' b'
    linarith
  have T : 0 < N.q * (1 - N.c₁ - N.c₂) + N.c₂ * (N.p + N.q - 1) :=
    add_pos (mul_pos S.q (by linarith [S.sum, S.c₃])) (mul_pos S.c₂ pq)
  have T' : 0 < N.p * (1 - N.c₁ - N.c₂) + N.c₁ * (N.p + N.q - 1) :=
    add_pos (mul_pos S.p (by linarith [S.sum, S.c₃])) (mul_pos S.c₁ pq)
  have s05 : Side N ![0, 0, 1] ![-1, -1, 0] 0 5 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of pq
    · left_of S.q
    · left_of X
    · left_of (mul_pos S.q b')
    · exact absurd rfl j2
    · left_of T
  have s51 : Side N ![0, 0, 1] ![-1, -1, 0] 5 1 := by
    intro j j1 j2
    fin_cases j
    · left_of pq
    · exact absurd rfl j2
    · left_of S.p
    · left_of (mul_pos S.p a')
    · left_of Y
    · exact absurd rfl j1
    · left_of T'
  have s12 : Side N ![0, 0, 1] ![-1, -1, 0] 1 2 := by
    intro j j1 j2
    fin_cases j
    · left_of one_pos
    · exact absurd rfl j1
    · exact absurd rfl j2
    · tilt_of au
    · left_of S.b
    · left_of S.p
    · left_of S.c₁
  have s20 : Side N ![0, 0, 1] ![-1, -1, 0] 2 0 := by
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
  exacts [s05, s51, s12, s20]

/-- The sides from `J` to `X` and from `X` to `Y` of the outlines next to the view `I`. -/
private theorem side_XY (S : Base N) (q1 : N.q < 1) (v1 : 1 < N.v) (a1 : N.a < 1) (au : 0 < N.u - N.v * (1 - N.a))
    (d : Fin 3 → ℝ) : Side N ![1, 0, 0] d 1 3 ∧ Side N ![1, 0, 0] d 3 4 := by
  have au' : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have q' := sub_pos.2 q1
  have v' := sub_pos.2 v1
  have a' := sub_pos.2 a1
  have T : 0 < N.u * (1 - N.c₂ - N.c₃) + N.c₃ * (N.a + N.u - 1) :=
    add_pos (mul_pos S.u (by linarith [S.sum, S.c₁])) (mul_pos S.c₃ au')
  have Z : 0 < N.a * N.v + N.q * N.u - N.q * N.v := by
    have := mul_pos S.q au
    have := mul_pos (mul_pos S.a S.v) q'
    linarith
  have T' : 0 < N.c₂ * (N.u - N.v * (1 - N.a)) + N.a * N.v * (1 - N.c₂ - N.c₃) + N.a * N.c₃ * (N.v - 1) :=
    add_pos (add_pos (mul_pos S.c₂ au) (mul_pos (mul_pos S.a S.v) (by linarith [S.sum, S.c₁])))
      (mul_pos (mul_pos S.a S.c₃) v')
  constructor
  · intro j j1 j2
    fin_cases j
    · left_of S.u
    · exact absurd rfl j1
    · left_of au'
    · exact absurd rfl j2
    · left_of au
    · left_of (mul_pos S.u q')
    · left_of T
  · intro j j1 j2
    fin_cases j
    · left_of (mul_pos S.a S.v)
    · left_of au
    · left_of (mul_pos S.a v')
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of Z
    · left_of T'

/-- The outline `I`, `Z`, `J`, `X`, `Y` next to the view `I`. -/
private theorem side_atI (S : Base N) (a1 : N.a < 1) (q1 : N.q < 1) (v1 : 1 < N.v) (au : 0 < N.u - N.v * (1 - N.a)) :
    ∀ i : Fin 5, Side N ![1, 0, 0] ![0, 1, 1] (![0, 5, 1, 3, 4] i) (![0, 5, 1, 3, 4] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have q' := sub_pos.2 q1
  have s05 : Side N ![1, 0, 0] ![0, 1, 1] 0 5 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · tilt_of pq
    · left_of S.q
    · left_of (mul_pos S.q S.u)
    · left_of (mul_pos S.q S.v)
    · exact absurd rfl j2
    · left_of (mul_pos S.q S.c₃)
  have s51 : Side N ![1, 0, 0] ![0, 1, 1] 5 1 := by
    intro j j1 j2
    fin_cases j
    · tilt_of pq
    · exact absurd rfl j2
    · left_of q'
    · left_of (mul_pos S.u q')
    · left_of (mul_pos S.v q')
    · exact absurd rfl j1
    · left_of (mul_pos S.c₃ q')
  have s40 : Side N ![1, 0, 0] ![0, 1, 1] 4 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of S.v
    · tilt_of bv
    · left_of (mul_pos S.a S.v)
    · exact absurd rfl j1
    · left_of (mul_pos S.q S.v)
    · left_of (mul_pos S.v S.c₂)
  obtain ⟨s13, s34⟩ := side_XY S q1 v1 a1 au ![0, 1, 1]
  intro i
  fin_cases i
  exacts [s05, s51, s13, s34, s40]

/-- The outline `I`, `J`, `X`, `Y` next to the view `I`. -/
private theorem side_atI' (S : Base N) (a1 : N.a < 1) (q1 : N.q < 1) (v1 : 1 < N.v) (au : 0 < N.u - N.v * (1 - N.a)) :
    ∀ i : Fin 4, Side N ![1, 0, 0] ![0, 1, -1] (![0, 1, 3, 4] i) (![0, 1, 3, 4] (i + 1)) := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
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
  have s40 : Side N ![1, 0, 0] ![0, 1, -1] 4 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of S.v
    · tilt_of bv
    · left_of (mul_pos S.a S.v)
    · exact absurd rfl j1
    · left_of (mul_pos S.q S.v)
    · left_of (mul_pos S.v S.c₂)
  obtain ⟨s13, s34⟩ := side_XY S q1 v1 a1 au ![0, 1, -1]
  intro i
  fin_cases i
  exacts [s01, s13, s34, s40]

/-- The comparison `Z > Y` in the view `Z - I`, for `b > p`: the outlines next to the view `Z - Y`. -/
private theorem ZY_large (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) (S : Base N)
    (p1 : N.p < 1) (q1 : N.q < 1) (u1 : 1 ≤ N.u) (v1 : 1 < N.v) (pb : N.p < N.b)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (JXZ : N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u) (b1 : N.b < 1) (a1 : N.a < 1)
    (au : N.v * (1 - N.a) < N.q * N.u) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪vec P ![N.p - N.b, N.q, -N.v] + τ • vec P ![-1, -1, 0], vec P ![N.p - 1, N.q, 0]⟫ := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have a' := sub_pos.2 a1
  have p' := sub_pos.2 p1
  have q' := sub_pos.2 q1
  have v' := sub_pos.2 v1
  have u' := sub_nonneg.2 u1
  have bp := sub_pos.2 pb
  have vq : 0 < N.v - N.q := by linarith
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have hr : ∃ i, ![N.p - N.b, N.q, -N.v] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have hz : ∃ i, ![N.p - 1, N.q, 0] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have j23 : 0 < N.a * (N.b - N.p) + N.a * N.v + N.q * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (add_pos (mul_pos S.a bp) (mul_pos S.a S.v)) (mul_nonneg S.q.le u')
  have j231 : 0 < (N.b - N.p) * (N.a + N.u - 1) := mul_pos bp (sub_pos.2 S.au)
  have j234 : 0 < N.a * (N.b - N.p) + N.a * N.p * N.v + N.b * N.q * (N.u - 1) :=
    add_pos_of_pos_of_nonneg (add_pos (mul_pos S.a bp) (mul_pos (mul_pos S.a S.p) S.v)) (mul_nonneg (mul_pos S.b S.q).le u')
  have X : 0 < N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith
  have Y : 0 < N.u * (N.p - N.b * (1 - N.q)) - N.p * N.v * (1 - N.a) := by linarith
  have tilt : 0 < N.a * N.v + N.u * (N.b - N.p) + N.v * N.p - N.q * (N.v - N.u) := by
    have h1 : 0 < N.v * (1 + N.p - N.q) := mul_pos S.v (by linarith [S.p])
    have h2 := mul_pos S.u bp
    linarith
  have j236 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * (N.b - N.p)) + N.c₁ * (N.a * (N.b - N.p) + N.a * N.v + N.q * (N.u - 1)) +
      N.c₂ * ((N.b - N.p) * (N.a + N.u - 1)) + N.c₃ * 0 :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (mul_pos S.a bp) j23.le j231.le le_rfl
  have j356 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.p * N.v + N.b * N.q * N.u) +
      N.c₁ * (N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b)) +
      N.c₂ * (N.u * (N.p - N.b * (1 - N.q)) - N.p * N.v * (1 - N.a)) +
      N.c₃ * (N.a * (N.b - N.p) + N.a * N.p * N.v + N.b * N.q * (N.u - 1)) :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (add_pos (mul_pos (mul_pos S.a S.p) S.v) (mul_pos (mul_pos S.b S.q) S.u)) X.le Y.le j234.le
  have j501 : 0 < N.v * (N.p + N.q - 1) := mul_pos S.v pq
  have j502 : 0 < N.q * (N.b + N.v - 1) := mul_pos S.q bv
  have j506 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.q * N.v) + N.c₁ * 0 + N.c₂ * (N.v * (N.p + N.q - 1)) +
      N.c₃ * (N.q * (N.b + N.v - 1)) :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (mul_pos S.q S.v) le_rfl j501.le j502.le
  have s23 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 2 3 := by
    intro j j1 j2
    fin_cases j
    · left_of j23
    · left_of j231
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of j234
    · left_of j234
    · left_of j236
  have s35 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 3 5 := by
    intro j j1 j2
    fin_cases j
    · left_of X
    · left_of Y
    · left_of j234
    · exact absurd rfl j1
    · tilt_of tilt
    · exact absurd rfl j2
    · left_of j356
  have s50 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 5 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of j501
    · left_of j502
    · left_of X
    · tilt_of (mul_pos S.v (show 0 < 1 + N.q - N.p by linarith [S.q]))
    · exact absurd rfl j1
    · left_of j506
  have turnK : 0 < N.a * (1 - N.p) + N.q * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos S.a p') (mul_nonneg S.q.le u')
  rcases lt_or_ge 0 (N.q * (1 - N.c₁ - N.c₃) - N.c₂ * (N.v + N.b - N.p)) with F | F
  · have c3q : N.c₃ < 1 - N.c₁ - N.c₂ := by linarith
    have s06 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 0 6 := by
      have h1 : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.v + N.b - N.p - N.q) :=
        add_pos (mul_pos S.v s0) (mul_pos S.c₃ (by linarith))
      have h3 : 0 < N.u * (N.q * (1 - N.c₁ - N.c₃) - N.c₂ * (N.v + N.b - N.p)) + N.a * N.c₃ * (N.b - N.p) +
          N.a * N.v * (1 - N.c₁) + N.q * N.c₃ * (N.u - 1) + N.v * N.c₂ * (N.u - 1) := by
        have := mul_pos S.u F
        have := mul_pos (mul_pos S.a S.c₃) bp
        have := mul_pos (mul_pos S.a S.v) (show 0 < 1 - N.c₁ by linarith [S.sum, S.c₂, S.c₃])
        have := mul_nonneg (mul_pos S.q S.c₃).le u'
        have := mul_nonneg (mul_pos S.v S.c₂).le u'
        linarith
      have h4 : 0 < N.v * (N.q * (1 - N.c₁) - (1 - N.p) * N.c₂) - N.q * N.c₃ * (1 - N.b) := by
        have h : N.q * N.c₃ < N.q * (1 - N.c₁ - N.c₂) := mul_lt_mul_of_pos_left c3q S.q
        have m : 0 ≤ N.c₂ * (N.p + N.q - 1) := (mul_pos S.c₂ pq).le
        have l1 : N.q * N.c₃ < N.q * (1 - N.c₁) - (1 - N.p) * N.c₂ := by linarith
        have l0 : 0 < N.q * (1 - N.c₁) - (1 - N.p) * N.c₂ := (mul_pos S.q S.c₃).trans l1
        have l2 := mul_lt_mul_of_pos_right v1 l0
        have := mul_pos (mul_pos S.q S.c₃) S.b
        linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of h1
      · left_of F
      · left_of h3
      · left_of h4
      · left_of h4
      · exact absurd rfl j2
    have s62 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 6 2 := by
      have h1 : 0 < (N.b - N.p) * (1 - N.c₂ - N.c₃) + N.c₁ * (N.v - N.q) :=
        add_pos (mul_pos bp (by linarith [S.sum, S.c₁])) (mul_pos S.c₁ vq)
      have h3 : 0 < N.a * (N.b - N.p) * (1 - N.c₃) + N.a * N.v * N.c₁ + N.c₂ * (N.b - N.p) * (N.u - 1) +
          N.q * N.c₁ * (N.u - 1) :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos (mul_pos (mul_pos S.a bp) (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_pos (mul_pos S.a S.v) S.c₁)) (mul_nonneg (mul_pos S.c₂ bp).le u')) (mul_nonneg (mul_pos S.q S.c₁).le u')
      have h4 : 0 < N.b * (N.q * (1 - N.c₁ - N.c₃) - N.c₂ * (N.v + N.b - N.p)) +
          (N.b - N.p) * (N.v + N.b - 1) * N.c₂ + N.q * N.c₁ * (N.v + N.b - 1) := by
        have bv' : 0 < N.v + N.b - 1 := by linarith
        exact add_pos (add_pos (mul_pos S.b F) (mul_pos (mul_pos bp bv') S.c₂)) (mul_pos (mul_pos S.q S.c₁) bv')
      intro j j1 j2
      fin_cases j
      · left_of F
      · left_of h1
      · exact absurd rfl j2
      · left_of h3
      · left_of h4
      · left_of h4
      · exact absurd rfl j1
    refine ev_row hD hL hr hz ![0, 6, 2, 3, 5] (by decide) (by decide) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      exacts [s06, s62, s23, s35, s50]
    · have t0 : 0 ≤ N.q * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (N.p + N.q - 1) :=
        (add_pos (mul_pos S.q s0) (mul_pos S.c₂ pq)).le
      have t1 : 0 ≤ N.a * (1 - N.p) * (1 - N.c₃) + N.c₂ * (N.u - 1) * (1 - N.p) + N.q * N.c₁ * (N.u - 1) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_pos S.a p').le (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg (mul_nonneg S.c₂.le u') p'.le)) (mul_nonneg (mul_pos S.q S.c₁).le u')
      fin_cases i
      · turn_of t0
      · turn_of t1
      · turn_of turnK.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc
  · have s02 : Side N ![N.p - N.b, N.q, -N.v] ![-1, -1, 0] 0 2 := by
      have h1 : 0 < N.b - N.p - N.q + N.v := by linarith
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of h1
      · exact absurd rfl j2
      · left_of j23
      · left_of j502
      · left_of j502
      · rcases F.lt_or_eq with F | F
        · left_of (neg_pos.2 F)
        · right; constructor
          · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; linear_combination -F
          · refine lt_of_lt_of_eq (add_pos S.c₂ (show 0 < 1 - N.c₁ - N.c₃ by linarith [S.sum, S.c₂])) ?_; sidecalc
    refine ev_row hD hL hr hz ![0, 2, 3, 5] (by decide) (by decide) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      exacts [s02, s23, s35, s50]
    · fin_cases i
      · turn_of turnK.le
      · turn_of turnK.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc

/-- The same for `b ≤ p`: the outlines next to the view `q J - v K`. -/
private theorem ZY_small (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) (S : Base N)
    (p1 : N.p < 1) (q1 : N.q < 1) (u1 : 1 ≤ N.u) (v1 : 1 < N.v) (bp : N.b ≤ N.p)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q) (au : N.v * (1 - N.a) < N.q * N.u) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪vec P ![0, N.q, -N.v] + τ • vec P ![-1, -1, 0], vec P ![N.p - 1, N.q, 0]⟫ := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au' : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have p' := sub_pos.2 p1
  have q' := sub_pos.2 q1
  have v' := sub_pos.2 v1
  have u' := sub_nonneg.2 u1
  have bp' := sub_nonneg.2 bp
  have vq : 0 < N.v - N.q := by linarith
  have pv : 0 < N.p + N.v - 1 := by linarith [S.p]
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have hr : ∃ i, ![0, N.q, -N.v] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have hz : ∃ i, ![N.p - 1, N.q, 0] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have j23 : 0 < N.a * N.v + N.q * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos S.a S.v) (mul_nonneg S.q.le u')
  have j234 : 0 < N.b * (N.a * N.v + N.q * (N.u - 1)) := mul_pos S.b j23
  have j235 : 0 < N.p * (N.a * N.v + N.q * (N.u - 1)) := mul_pos S.p j23
  have j236 : 0 < N.c₁ * (N.a * N.v + N.q * N.u - N.q) :=
    mul_pos S.c₁ (by linarith)
  have X : 0 < N.q * N.v - (1 - N.p) * (N.a * N.v + N.q * N.u) := by
    have h : (1 - N.p) * (N.u * N.q) ≤ (1 - N.b) * (N.u * N.q) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_pos S.u S.q).le
    linarith
  have Y : 0 < N.p * (N.q * N.u - N.v * (1 - N.a)) := mul_pos S.p (sub_pos.2 au)
  have base : 0 < N.a * N.v + N.q * N.u - N.q * N.v := by
    have := mul_pos S.v q'
    linarith
  have j354 : 0 ≤ (N.p - N.b) * (N.a * N.v + N.q * N.u - N.q * N.v) := mul_nonneg bp' base.le
  have tilt : 0 < N.a * N.v + N.p * N.v + N.q * N.u - N.q * N.v := by
    have := mul_pos S.p S.v
    linarith
  have j356 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.a * N.p * N.v + N.p * N.q * N.u) +
      N.c₁ * (N.q * N.v - (1 - N.p) * (N.a * N.v + N.q * N.u)) + N.c₂ * (N.p * (N.q * N.u - N.v * (1 - N.a))) +
      N.c₃ * (N.p * (N.a * N.v + N.q * (N.u - 1))) :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (add_pos (mul_pos (mul_pos S.a S.p) S.v) (mul_pos (mul_pos S.p S.q) S.u)) X.le Y.le j235.le
  have j501 : 0 < N.v * (N.p + N.q - 1) := mul_pos S.v pq
  have j502 : 0 < N.q * (N.p + N.v - 1) := mul_pos S.q pv
  have j504 : 0 ≤ N.q * N.v * (N.p - N.b) := mul_nonneg (mul_pos S.q S.v).le bp'
  have j506 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.q * N.v) + N.c₁ * 0 + N.c₂ * (N.v * (N.p + N.q - 1)) +
      N.c₃ * (N.q * (N.p + N.v - 1)) :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (mul_pos S.q S.v) le_rfl j501.le j502.le
  have s23 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 2 3 := by
    intro j j1 j2
    fin_cases j
    · left_of j23
    · tilt_of au'
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of j234
    · left_of j235
    · left_of j236
  have s35 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 3 5 := by
    intro j j1 j2
    fin_cases j
    · left_of X
    · left_of Y
    · left_of j235
    · exact absurd rfl j1
    · rcases j354.lt_or_eq with h | h
      · left_of h
      · have e : N.b = N.p := by
          rcases mul_eq_zero.1 h.symm with h | h
          · linarith
          · exact absurd h base.ne'
        right; constructor
        · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, e]; ring
        · refine lt_of_lt_of_eq tilt ?_
          simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, e]; ring
    · exact absurd rfl j2
    · left_of j356
  have s50 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 5 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of j501
    · left_of j502
    · left_of X
    · rcases j504.lt_or_eq with h | h
      · left_of h
      · have e : N.b = N.p := by
          rcases mul_eq_zero.1 h.symm with h | h
          · exact absurd h (mul_pos S.q S.v).ne'
          · linarith
        right; constructor
        · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, e]; ring
        · refine lt_of_lt_of_eq (mul_pos S.v (show 0 < 1 + N.q - N.p by linarith [S.q])) ?_
          simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; ring
    · exact absurd rfl j1
    · left_of j506
  have turnK : 0 < N.a * (1 - N.p) + N.q * (N.u - 1) := add_pos_of_pos_of_nonneg (mul_pos S.a p') (mul_nonneg S.q.le u')
  rcases lt_or_ge 0 (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) with F | F
  · have c3q : N.c₃ < 1 - N.c₁ := by
      have h : 0 < N.q * (1 - N.c₁ - N.c₃) := (mul_pos S.v S.c₂).trans (sub_pos.1 F)
      have := pos_of_mul_pos_right h S.q.le
      linarith
    have s06 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 0 6 := by
      have h1 : 0 < N.v * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₃ * (N.v - N.q) := add_pos (mul_pos S.v s0) (mul_pos S.c₃ vq)
      have h3 : 0 < N.u * (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) + N.a * N.v * (1 - N.c₁) + N.q * N.c₃ * (N.u - 1) +
          N.v * N.c₂ * (N.u - 1) := by
        have := mul_pos S.u F
        have := mul_pos (mul_pos S.a S.v) (show 0 < 1 - N.c₁ by linarith [S.c₃])
        have := mul_nonneg (mul_pos S.q S.c₃).le u'
        have := mul_nonneg (mul_pos S.v S.c₂).le u'
        linarith
      have bv : 0 < N.v + N.b - 1 := by linarith [S.bv]
      have h4 : 0 < N.v * (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) + (N.q * N.c₃ + N.v * N.c₂) * (N.v + N.b - 1) :=
        add_pos (mul_pos S.v F) (mul_pos (add_pos (mul_pos S.q S.c₃) (mul_pos S.v S.c₂)) bv)
      have h5 : 0 < N.v * (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) + (N.p + N.v - 1) * (N.q * N.c₃ + N.v * N.c₂) :=
        add_pos (mul_pos S.v F) (mul_pos pv (add_pos (mul_pos S.q S.c₃) (mul_pos S.v S.c₂)))
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of h1
      · left_of F
      · left_of h3
      · left_of h4
      · left_of h5
      · exact absurd rfl j2
    have s62 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 6 2 := by
      have h1 : 0 < N.c₁ * (N.v - N.q) := mul_pos S.c₁ vq
      have h3 : 0 < N.c₁ * (N.a * N.v + N.q * (N.u - 1)) := mul_pos S.c₁ j23
      have h4 : 0 < N.b * (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) + N.q * N.c₁ * (N.b + N.v - 1) :=
        add_pos (mul_pos S.b F) (mul_pos (mul_pos S.q S.c₁) (sub_pos.2 S.bv))
      have h5 : 0 < N.p * (N.q * (1 - N.c₁ - N.c₃) - N.v * N.c₂) + N.q * N.c₁ * (N.p + N.v - 1) :=
        add_pos (mul_pos S.p F) (mul_pos (mul_pos S.q S.c₁) pv)
      intro j j1 j2
      fin_cases j
      · left_of F
      · left_of h1
      · exact absurd rfl j2
      · left_of h3
      · left_of h4
      · left_of h5
      · exact absurd rfl j1
    refine ev_row hD hL hr hz ![0, 6, 2, 3, 5] (by decide) (by decide) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      exacts [s06, s62, s23, s35, s50]
    · have t0 : 0 ≤ N.q * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (N.p + N.q - 1) :=
        (add_pos (mul_pos S.q s0) (mul_pos S.c₂ pq)).le
      have t1 : 0 ≤ N.a * (1 - N.p) * (1 - N.c₃) + N.c₂ * (N.u - 1) * (1 - N.p) + N.q * N.c₁ * (N.u - 1) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_pos S.a p').le (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg (mul_nonneg S.c₂.le u') p'.le)) (mul_nonneg (mul_pos S.q S.c₁).le u')
      fin_cases i
      · turn_of t0
      · turn_of t1
      · turn_of turnK.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc
  · have s02 : Side N ![0, N.q, -N.v] ![-1, -1, 0] 0 2 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of vq
      · exact absurd rfl j2
      · left_of j23
      · left_of (mul_pos S.q (sub_pos.2 S.bv))
      · left_of j502
      · rcases F.lt_or_eq with F | F
        · left_of (neg_pos.2 F)
        · right; constructor
          · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; linear_combination -F
          · refine lt_of_lt_of_eq (add_pos S.c₂ (show 0 < 1 - N.c₁ - N.c₃ by linarith [S.sum, S.c₂])) ?_; sidecalc
    refine ev_row hD hL hr hz ![0, 2, 3, 5] (by decide) (by decide) (fun i => ?_) (fun i => ?_)
    · fin_cases i
      exacts [s02, s23, s35, s50]
    · fin_cases i
      · turn_of turnK.le
      · turn_of turnK.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc

/-- **The view along the edge `I Z`.** The two comparisons of heights in the view `Z - I` and the condition on the three coefficients
`a, b, p` give an outline with one peak next to this view. -/
private theorem along_IZ (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) (S : Base N)
    (a1 : N.a < 1) (p1 : N.p < 1) (q1 : N.q < 1) (u1 : 1 ≤ N.u) (v1 : 1 < N.v)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (xy : N.q * N.b * (N.u - 1) ≤ (1 - N.p) * N.a * (N.v - 1))
    (YK : 0 < ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.b, 0, N.v - 1]⟫)
    (ZY : 0 < ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.p - N.b, N.q, -N.v]⟫) : False := by
  have pq : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have p' := sub_pos.2 p1
  have q' := sub_pos.2 q1
  have v' := sub_pos.2 v1
  have u' := sub_nonneg.2 u1
  have a' := sub_pos.2 a1
  have s0 : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have hr : ∃ i, ![N.p - 1, N.q, 0] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have hz : ∃ i, ![-N.p, 1 - N.q, 0] i ≠ 0 := ⟨0, by simpa using S.p.ne'⟩
  have k0 : 0 < N.q * (N.b + N.v - 1) := mul_pos S.q bv
  have k1 : 0 < (1 - N.p) * (N.v - 1) + N.b * N.q := add_pos (mul_pos p' v') (mul_pos S.b S.q)
  have k3 : 0 ≤ N.a * (1 - N.p) * (N.v - 1) - N.b * N.q * (N.u - 1) := by linarith
  have k6 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.b * N.q) + N.c₁ * (N.q * (N.b + N.v - 1)) +
      N.c₂ * ((1 - N.p) * (N.v - 1) + N.b * N.q) + N.c₃ * 0 :=
    tip_pos S.c₁ S.c₂ S.c₃ S.sum (mul_pos S.b S.q) k0.le k1.le le_rfl
  have s24 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 2 4 := by
    intro j j1 j2
    fin_cases j
    · left_of k0
    · left_of k1
    · exact absurd rfl j1
    · rcases k3.lt_or_eq with h | h
      · left_of h
      · right; constructor
        · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]; linear_combination -h
        · refine lt_of_lt_of_eq (mul_pos S.a bv) ?_; sidecalc
    · exact absurd rfl j2
    · left_of k0
    · left_of k6
  have c1' : 0 ≤ N.c₃ * (N.p + N.q - 1) := (mul_pos S.c₃ pq).le
  have s45 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 4 5 := by
    have t0 : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.q * N.v) + N.c₁ * 0 + N.c₂ * (N.v * (N.p + N.q - 1)) +
        N.c₃ * (N.q * (N.b + N.v - 1)) :=
      tip_pos S.c₁ S.c₂ S.c₃ S.sum (mul_pos S.q S.v) le_rfl (mul_pos S.v pq).le k0.le
    have X : 0 < N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith
    intro j j1 j2
    fin_cases j
    · tilt_of k0
    · left_of (mul_pos S.v pq)
    · left_of k0
    · left_of X
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of t0
  have s51 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 5 1 := by
    intro j j1 j2
    fin_cases j
    · tilt_of pq
    · exact absurd rfl j2
    · left_of pq
    · left_of (mul_pos S.u pq)
    · left_of (mul_pos S.v pq)
    · exact absurd rfl j1
    · left_of (mul_pos S.c₃ pq)
  have u0 : 0 < N.u := S.u
  have turnZ : 0 < N.b * (1 - N.q) + N.p * (N.v - 1) := add_pos (mul_pos S.b q') (mul_pos S.p v')
  have turnY : 0 ≤ N.b * (1 - N.q) - N.p + N.p * N.v := by linarith
  -- the outline next to the view `Z - I`, with one peak at the corner `J` or at the next one
  have j24 : 0 < N.b * N.q + (1 - N.p) * (N.v - 1) := by linarith
  have key : ∀ {k : ℕ}, 2 ≤ k → ∀ (c : Fin (k + 1) → Fin 7), Function.Injective c →
      (∀ i, Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] (c i) (c (i + 1))) → (∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) →
      (∀ u : ℝ³, 0 < ⟪u, pt N P 1 - pt N P 5⟫ → 0 < ⟪u, pt N P 4 - pt N P 2⟫ → 0 < ⟪u, pt N P 5 - pt N P 4⟫ →
        ∀ i, i ≠ 0 → i ≠ 0 + 1 → ⟪pt N P (c i), u⟫ < ⟪pt N P (c (i - 1)), u⟫ ∨ ⟪pt N P (c i), u⟫ < ⟪pt N P (c (i + 1)), u⟫) →
      (∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < ⟪vec P ![N.p - 1, N.q, 0] + τ • vec P ![-1, 0, 1], vec P ![-N.p, 1 - N.q, 0]⟫) → False := by
    intro k hk c hc side _ peak JZ
    have e1 : pt N P 1 - pt N P 5 = vec P ![-N.p, 1 - N.q, 0] := by
      simp only [pt, vec, Nums.e, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    have e2 : pt N P 4 - pt N P 2 = vec P ![N.b, 0, N.v - 1] := by
      simp only [pt, vec, Nums.e, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    have e3 : pt N P 5 - pt N P 4 = vec P ![N.p - N.b, N.q, -N.v] := by
      simp only [pt, vec, Nums.e, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; module
    have YK' := ev_inner (M := vec P ![-1, 0, 1]) YK
    have ZY' := ev_inner (M := vec P ![-1, 0, 1]) ZY
    obtain ⟨τ, ho, h1, h2, h3⟩ := ((outline_ev hD hr side).and (JZ.and (YK'.and ZY'))).exists
    rw [← e1] at h1
    rw [← e2] at h2
    rw [← e3] at h3
    exact hL (locallyRupert_of_outline hk hc ho 0 (peak _ h1 h2 h3))
  have lt_of : ∀ (u : ℝ³) (i j : Fin 7), 0 < ⟪u, pt N P j - pt N P i⟫ → ⟪pt N P i, u⟫ < ⟪pt N P j, u⟫ := by
    intro u i j h
    rw [inner_sub_right] at h
    rw [real_inner_comm u (pt N P i), real_inner_comm u (pt N P j)]
    linarith
  rcases le_or_gt 0 ((1 - N.p) * (1 - N.c₂ - N.c₃) - N.q * N.c₁) with G | G
  · have X' : 0 < (1 - N.p) * (N.a + N.u - 1) := mul_pos p' au
    have s16 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 1 6 := by
      have h3 : 0 < N.u * ((1 - N.p) * (1 - N.c₂ - N.c₃) - N.q * N.c₁) + N.c₃ * ((1 - N.p) * (N.a + N.u - 1)) := by
        exact add_pos_of_nonneg_of_pos (mul_nonneg u0.le G) (mul_pos S.c₃ X')
      have h4 : 0 < N.v * ((1 - N.p) * (1 - N.c₂ - N.c₃) - N.q * N.c₁) + N.c₃ * (N.b * N.q + (1 - N.p) * (N.v - 1)) :=
        add_pos_of_nonneg_of_pos (mul_nonneg S.v.le G) (mul_pos S.c₃ j24)
      intro j j1 j2
      fin_cases j
      · left_of (mul_pos S.c₃ pq)
      · exact absurd rfl j1
      · rcases G.lt_or_eq with h | h
        · left_of h
        · right; constructor
          · simp only [cdet, Nums.e, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; linear_combination -h
          · refine lt_of_lt_of_eq (show 0 < 1 - N.c₁ - N.c₂ - N.c₃ by linarith) ?_; sidecalc
      · left_of h3
      · left_of h4
      · left_of (mul_pos S.c₃ pq)
      · exact absurd rfl j2
    have s62 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 6 2 := by
      have h0 : 0 < N.q * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₂ * (N.p + N.q - 1) :=
        add_pos (mul_pos S.q s0) (mul_pos S.c₂ pq)
      have h3 : 0 < N.a * (1 - N.p) * (1 - N.c₃) + N.c₂ * (N.u - 1) * (1 - N.p) + N.q * N.c₁ * (N.u - 1) :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.a p') (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg (mul_nonneg S.c₂.le u') p'.le)) (mul_nonneg (mul_pos S.q S.c₁).le u')
      have h4 : 0 < N.b * N.q * (1 - N.c₃) + (1 - N.p) * (N.v - 1) * N.c₂ + N.q * N.c₁ * (N.v - 1) :=
        add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (mul_pos S.b S.q) (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg (mul_nonneg p'.le v'.le) S.c₂.le)) (mul_nonneg (mul_pos S.q S.c₁).le v'.le)
      intro j j1 j2
      fin_cases j
      · left_of h0
      · rcases G.lt_or_eq with h | h
        · left_of h
        · right; constructor
          · simp only [cdet, Nums.e, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val]; linear_combination -h
          · refine lt_of_lt_of_eq (show 0 < 1 - N.c₁ - N.c₂ - N.c₃ by linarith) ?_; sidecalc
      · exact absurd rfl j2
      · left_of h3
      · left_of h4
      · left_of h0
      · exact absurd rfl j1
    have side : ∀ i : Fin 5, Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] (![1, 6, 2, 4, 5] i) (![1, 6, 2, 4, 5] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s16, s62, s24, s45, s51]
    refine key (k := 4) (by norm_num) ![1, 6, 2, 4, 5] (by decide) side (by decide) (fun u h1 h2 h3 i i0 i1 => ?_)
      (ev_row hD hL hr hz ![1, 6, 2, 4, 5] (by decide) (by decide) side fun i => ?_)
    · fin_cases i
      · exact absurd rfl i0
      · exact absurd rfl i1
      · exact Or.inr (lt_of u 2 4 h2)
      · exact Or.inr (lt_of u 4 5 h3)
      · exact Or.inr (lt_of u 5 1 h1)
    · have t0 : 0 ≤ N.p * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (N.p + N.q - 1) :=
        (add_pos (mul_pos S.p s0) (mul_pos S.c₁ pq)).le
      have t1 : 0 ≤ N.b * (1 - N.q) * (1 - N.c₃) + N.p * N.c₂ * (N.v - 1) + N.c₁ * (N.v - 1) * (1 - N.q) :=
        add_nonneg (add_nonneg (mul_nonneg (mul_pos S.b q').le (by linarith [S.sum, S.c₁, S.c₂]))
          (mul_nonneg (mul_pos S.p S.c₂).le v'.le)) (mul_nonneg (mul_nonneg S.c₁.le v'.le) q'.le)
      fin_cases i
      · turn_of t0
      · turn_of t1
      · turn_of turnZ.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc
  · have X' : 0 < (1 - N.p) * (N.a + N.u - 1) := mul_pos p' au
    have s12 : Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] 1 2 := by
      intro j j1 j2
      fin_cases j
      · left_of pq
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of X'
      · left_of j24
      · left_of pq
      · left_of (neg_pos.2 G)
    have side : ∀ i : Fin 4, Side N ![N.p - 1, N.q, 0] ![-1, 0, 1] (![1, 2, 4, 5] i) (![1, 2, 4, 5] (i + 1)) := by
      intro i
      fin_cases i
      exacts [s12, s24, s45, s51]
    refine key (k := 3) (by norm_num) ![1, 2, 4, 5] (by decide) side (by decide) (fun u h1 h2 h3 i i0 i1 => ?_)
      (ev_row hD hL hr hz ![1, 2, 4, 5] (by decide) (by decide) side fun i => ?_)
    · fin_cases i
      · exact absurd rfl i0
      · exact absurd rfl i1
      · exact Or.inr (lt_of u 4 5 h3)
      · exact Or.inr (lt_of u 5 1 h1)
    · fin_cases i
      · turn_of turnZ.le
      · turn_of turnZ.le
      · refine le_of_eq ?_; sidecalc
      · refine le_of_eq ?_; sidecalc

/-- The inner product of the view `Z - I` with `J` is positive. -/
private theorem J_pos (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (p1 : N.p < 1)
    (h : 0 ≤ ⟪vec P ![1, 0, 0], vec P ![N.p - 1, N.q, 0]⟫) : 0 < ⟪vec P ![0, 1, 0], vec P ![N.p - 1, N.q, 0]⟫ := by
  have pos : 0 < ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.p - 1, N.q, 0]⟫ :=
    real_inner_self_pos.2 (vec_ne hD ⟨1, by simpa using S.q.ne'⟩)
  have e : ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.p - 1, N.q, 0]⟫ =
      (N.p - 1) * ⟪vec P ![1, 0, 0], vec P ![N.p - 1, N.q, 0]⟫ + N.q * ⟪vec P ![0, 1, 0], vec P ![N.p - 1, N.q, 0]⟫ := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left]
    congr 1
    simp only [vec3]; module
  have h1 : 0 ≤ (1 - N.p) * ⟪vec P ![1, 0, 0], vec P ![N.p - 1, N.q, 0]⟫ := mul_nonneg (sub_pos.2 p1).le h
  refine pos_of_mul_pos_right (a := N.q) ?_ S.q.le
  linarith

/-- **Two large coefficients and a view along the edge `I Z`**, for a basis `I, J, K` and the coefficients `N`. -/
theorem large_along_IZ (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : N.a < 1) (b1 : N.b < 1) (p1 : N.p < 1)
    (q1 : N.q < 1) (u1 : 1 ≤ N.u) (v1 : 1 < N.v)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (JXZ : N.v * N.p * (1 - N.a) + N.b * N.u * (1 - N.q) < N.p * N.u)
    (xy : N.q * N.b * (N.u - 1) ≤ (1 - N.p) * N.a * (N.v - 1))
    (vl : N.v * (1 - N.a) < N.q * N.u)
    (low : (1 - N.p) * (N.u - N.v * (1 - N.a)) ≤ N.q * N.u * N.b) : IsLocallyRupert (univ.image (pt N P)) := by
  by_contra hL
  have au : 0 < N.u - N.v * (1 - N.a) := by
    have := mul_lt_mul_of_pos_right q1 S.u
    linarith
  have d0 : ∃ i, ![N.p - 1, N.q, 0] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  -- the view `I`
  have R1 : 0 ≤ ⟪vec P ![1, 0, 0], vec P ![N.p - 1, N.q, 0]⟫ := by
    refine lim_row (ev_row hD hL ⟨0, by simp⟩ d0 ![0, 5, 1, 3, 4] (by decide) (by decide)
      (side_atI S a1 q1 v1 au) fun i => ?_)
    have t2 : 0 ≤ N.q * N.u * N.b - (1 - N.p) * (N.u - N.v * (1 - N.a)) := by linarith
    have t3 : 0 ≤ N.v * N.q - N.a * N.v * (1 - N.p) - N.u * N.q * (1 - N.b) := by linarith
    have t1 : 0 ≤ N.u * (N.p + N.q - 1) := (mul_pos S.u (sub_pos.2 S.pq)).le
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · turn_of t1
    · turn_of t2
    · turn_of t3
    · refine le_of_eq ?_; sidecalc
  have J := J_pos hD S p1 R1
  -- the view `K`
  have K : 0 < ⟪vec P ![0, 0, 1], vec P ![N.p - 1, N.q, 0]⟫ := by
    have pq : 0 ≤ N.p + N.q - 1 := (sub_pos.2 S.pq).le
    have row := ev_row hD hL ⟨2, by simp⟩ d0 ![0, 5, 1, 2] (by decide) (by decide)
      (side_atK S a1 b1 p1 q1) fun i => by
        fin_cases i
        · refine le_of_eq ?_; sidecalc
        · turn_of pq
        · turn_of pq
        · refine le_of_eq ?_; sidecalc
    obtain ⟨τ, h, t0⟩ := (row.and self_mem_nhdsWithin).exists
    have e : vec P ![0, 0, 1] + τ • vec P ![-1, -1, 0] =
        vec P ![0, 0, 1] - τ • vec P ![1, 0, 0] - τ • vec P ![0, 1, 0] := by
      simp only [vec3]; module
    rw [e, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
    have t0' : 0 < τ := t0
    have h1 := mul_nonneg t0'.le R1
    have h2 := mul_pos t0' J
    linarith
  -- `Y` is higher than `K`
  have YK : 0 < ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.b, 0, N.v - 1]⟫ := by
    have e : vec P ![N.b, 0, N.v - 1] = N.b • vec P ![1, 0, 0] + (N.v - 1) • vec P ![0, 0, 1] := by
      simp only [vec3]; module
    rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, real_inner_comm (vec P ![0, 0, 1])]
    exact add_pos_of_nonneg_of_pos (mul_nonneg S.b.le R1) (mul_pos (sub_pos.2 v1) K)
  -- `Z` is higher than `Y`
  have down : ⟪vec P ![-1, -1, 0], vec P ![N.p - 1, N.q, 0]⟫ ≤ 0 := by
    have e : vec P ![-1, -1, 0] = -(vec P ![1, 0, 0]) - vec P ![0, 1, 0] := by
      simp only [vec3]; module
    rw [e, inner_sub_left, inner_neg_left]
    linarith
  have ZY : 0 < ⟪vec P ![N.p - 1, N.q, 0], vec P ![N.p - N.b, N.q, -N.v]⟫ := by
    rw [real_inner_comm]
    rcases le_or_gt N.b N.p with bp | pb
    · have h := strict_row (ZY_small hD hL S p1 q1 u1 v1 bp IYZ vl) down
      have e : vec P ![N.p - N.b, N.q, -N.v] = vec P ![0, N.q, -N.v] + (N.p - N.b) • vec P ![1, 0, 0] := by
        simp only [vec3]; module
      rw [e, inner_add_left, real_inner_smul_left]
      exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.2 bp) R1)
    · exact strict_row (ZY_large hD hL S p1 q1 u1 v1 pb IYZ JXZ b1 a1 vl) down
  exact along_IZ hD hL S a1 p1 q1 u1 v1 IYZ xy YK ZY

/-- The hypotheses of `large_along_IZ` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) :
    IsLocallyRupert (univ.image (pt ⟨2 / 3, 2 / 3, 1, 6 / 5, 2 / 3, 2 / 3, 1 / 4, 1 / 4, 1 / 4⟩ P)) := by
  refine large_along_IZ hD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num
  all_goals norm_num

/-- **One comparison on the common line of the faces `I Y Z` and `K X Y`**, for a basis `I, J, K` and the coefficients `N`. -/
theorem compare_YK (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : N.a < 1) (b1 : N.b < 1) (p1 : N.p < 1)
    (q1 : N.q < 1) (v1 : 1 < N.v) (vl : N.v * (1 - N.a) < N.u)
    (xy : (1 - N.p) * N.a * (N.v - 1) ≤ N.q * N.b * (N.u - 1))
    (lr : (1 - N.b) * N.u ≤ (1 - N.a) * N.v) (hL : ¬ IsLocallyRupert (univ.image (pt N P))) :
    0 < ⟪vec P ![-(N.b * ((1 - N.p) * N.a * N.v + (1 - N.b) * N.q * (N.u - 1))), N.a * N.q * (N.b + N.v - 1),
      N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))], vec P ![N.b, 0, N.v - 1]⟫ := by
  have au : 0 < N.u - N.v * (1 - N.a) := sub_pos.2 vl
  have d0 : ∃ i, ![N.p - 1, N.q, 0] i ≠ 0 := ⟨1, by simpa using S.q.ne'⟩
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have p' := sub_pos.2 p1
  have q' := sub_pos.2 q1
  have v' := sub_pos.2 v1
  have pq : 0 ≤ N.p + N.q - 1 := (sub_pos.2 S.pq).le
  have lr' : 0 ≤ N.v * (1 - N.a) - N.u * (1 - N.b) := by linarith
  -- the view `I`
  have atI : ∀ z : Fin 3 → ℝ, (∃ i, z i ≠ 0) →
      (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 1, 3, 4] i)) (N.e (![0, 1, 3, 4] (i + 1))) (N.e (![0, 1, 3, 4] (i + 2))) z) →
      0 ≤ ⟪vec P ![1, 0, 0], vec P z⟫ := fun z hz h =>
    lim_row (ev_row hD hL ⟨0, by simp⟩ hz ![0, 1, 3, 4] (by decide) (by decide) (side_atI' S a1 q1 v1 au) h)
  have IJ : 0 ≤ ⟪vec P ![1, 0, 0], vec P ![-1, 1, 0]⟫ := by
    refine atI _ ⟨1, by simp⟩ fun i => ?_
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · turn_of lr'
    · turn_of lr'
    · refine le_of_eq ?_; sidecalc
  have IY : 0 ≤ ⟪vec P ![1, 0, 0], vec P ![N.b - 1, 0, N.v]⟫ := by
    refine atI _ ⟨2, by simpa using S.v.ne'⟩ fun i => ?_
    fin_cases i
    · turn_of lr'
    · turn_of lr'
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  -- the view `K`
  have atK : ∀ z : Fin 3 → ℝ, (∃ i, z i ≠ 0) →
      (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 5, 1, 2] i)) (N.e (![0, 5, 1, 2] (i + 1))) (N.e (![0, 5, 1, 2] (i + 2))) z) →
      0 ≤ ⟪vec P ![0, 0, 1], vec P z⟫ := fun z hz h =>
    lim_row (ev_row hD hL ⟨2, by simp⟩ hz ![0, 5, 1, 2] (by decide) (by decide) (side_atK S a1 b1 p1 q1) h)
  have Kd : 0 ≤ ⟪vec P ![0, 0, 1], vec P ![N.p - 1, N.q, 0]⟫ := by
    refine atK _ d0 fun i => ?_
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · turn_of pq
    · turn_of pq
    · refine le_of_eq ?_; sidecalc
  have KK : 0 ≤ ⟪vec P ![0, 0, 1], vec P ![-1, 0, 1]⟫ := by
    refine atK _ ⟨2, by simp⟩ fun i => ?_
    fin_cases i
    · turn_of pq
    · turn_of pq
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  -- the Gram entries
  have I0 : 0 < ⟪vec P ![1, 0, 0], vec P ![1, 0, 0]⟫ := real_inner_self_pos.2 (vec_ne hD ⟨0, by simp⟩)
  have s : ∀ x y z : ℝ, vec P ![x, y, z] = x • vec P ![1, 0, 0] + y • vec P ![0, 1, 0] + z • vec P ![0, 0, 1] := by
    intro x y z; simp only [vec3]; module
  rw [s (N.b - 1), ] at IY
  rw [s (-1) 1] at IJ
  rw [s (N.p - 1)] at Kd
  rw [s (-1) 0] at KK
  rw [s (-(N.b * ((1 - N.p) * N.a * N.v + (1 - N.b) * N.q * (N.u - 1)))), s N.b]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, zero_smul, add_zero] at IY IJ Kd KK ⊢
  rw [real_inner_comm (vec P ![1, 0, 0]) (vec P ![0, 1, 0]), real_inner_comm (vec P ![1, 0, 0]) (vec P ![0, 0, 1]),
    real_inner_comm (vec P ![0, 1, 0]) (vec P ![0, 0, 1])] at *
  revert I0 IY IJ Kd KK
  generalize ⟪vec P ![1, 0, 0], vec P ![1, 0, 0]⟫ = g11
  generalize ⟪vec P ![1, 0, 0], vec P ![0, 1, 0]⟫ = g12
  generalize ⟪vec P ![1, 0, 0], vec P ![0, 0, 1]⟫ = g13
  generalize ⟪vec P ![0, 1, 0], vec P ![0, 0, 1]⟫ = g23
  generalize ⟪vec P ![0, 0, 1], vec P ![0, 0, 1]⟫ = g33
  generalize ⟪vec P ![0, 1, 0], vec P ![0, 1, 0]⟫ = g22
  intro I0 IY IJ Kd KK
  -- the identity
  have n0 : 0 ≤ N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1)) := mul_nonneg S.v.le (sub_nonneg.2 xy)
  have h13 : 0 ≤ g13 := by
    have h : 0 < N.v * g13 ∨ 0 ≤ N.v * g13 := Or.inr (by
      have := mul_nonneg (sub_nonneg.2 b1.le) I0.le
      linarith)
    exact nonneg_of_mul_nonneg_right (h.elim le_of_lt id) S.v
  have h33 : g13 ≤ g33 := by linarith
  have nIY : 0 ≤ N.v * g13 - (1 - N.b) * g11 := by linarith
  have rk : 0 ≤ N.v * g33 - (1 - N.b) * g13 := by
    have h1 := mul_le_mul_of_nonneg_left h33 S.v.le
    have h2 : (1 - N.b) * g13 ≤ N.v * g13 := mul_le_mul_of_nonneg_right (by linarith [S.b]) h13
    linarith
  have key : N.v * (((-(N.b * ((1 - N.p) * N.a * N.v + (1 - N.b) * N.q * (N.u - 1)))) * (N.b * g11 + (N.v - 1) * g13) +
      N.a * N.q * (N.b + N.v - 1) * (N.b * g12 + (N.v - 1) * g23) +
      N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1)) * (N.b * g13 + (N.v - 1) * g33))) =
      N.b * (N.a * N.q * N.v * (N.b + N.v - 1) * (-g11 + g12) +
        N.a * N.v * (N.b + N.v - 1) * (N.p + N.q - 1) * g11 +
        (N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))) * (N.v * g13 - (1 - N.b) * g11) +
        N.a * (N.v - 1) * (N.b + N.v - 1) * N.v * ((N.p - 1) * g13 + N.q * g23) / N.b +
        (N.v - 1) * (N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))) * (N.v * g33 - (1 - N.b) * g13) / N.b) := by
    have := S.b.ne'
    field_simp
    ring
  have pos : 0 < N.a * N.v * (N.b + N.v - 1) * (N.p + N.q - 1) * g11 :=
    mul_pos (mul_pos (mul_pos (mul_pos S.a S.v) bv) (sub_pos.2 S.pq)) I0
  have t1 : 0 ≤ N.a * N.q * N.v * (N.b + N.v - 1) * (-g11 + g12) :=
    mul_nonneg (mul_pos (mul_pos (mul_pos S.a S.q) S.v) bv).le (by linarith)
  have t2 := mul_nonneg n0 nIY
  have t3 : 0 ≤ N.a * (N.v - 1) * (N.b + N.v - 1) * N.v * ((N.p - 1) * g13 + N.q * g23) / N.b :=
    div_nonneg (mul_nonneg (mul_pos (mul_pos (mul_pos S.a v') bv) S.v).le (by linarith)) S.b.le
  have t4 : 0 ≤ (N.v - 1) * (N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))) *
      (N.v * g33 - (1 - N.b) * g13) / N.b := div_nonneg (mul_nonneg (mul_nonneg v'.le n0) rk) S.b.le
  have rhs : 0 < N.b * (N.a * N.q * N.v * (N.b + N.v - 1) * (-g11 + g12) +
      N.a * N.v * (N.b + N.v - 1) * (N.p + N.q - 1) * g11 +
      (N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))) * (N.v * g13 - (1 - N.b) * g11) +
      N.a * (N.v - 1) * (N.b + N.v - 1) * N.v * ((N.p - 1) * g13 + N.q * g23) / N.b +
      (N.v - 1) * (N.v * (N.q * N.b * (N.u - 1) - (1 - N.p) * N.a * (N.v - 1))) * (N.v * g33 - (1 - N.b) * g13) / N.b) :=
    mul_pos S.b (by linarith)
  rw [← key] at rhs
  have := pos_of_mul_pos_right rhs S.v.le
  linarith

/-- The inequalities of `compare_YK` hold here (with equality in the last two). -/
example : Base ⟨2 / 3, 2 / 3, 6 / 5, 6 / 5, 2 / 3, 2 / 3, 1 / 4, 1 / 4, 1 / 4⟩ ∧ (6 / 5 : ℝ) * (1 - 2 / 3) < 6 / 5 ∧
    (1 - 2 / 3 : ℝ) * (2 / 3) * (6 / 5 - 1) ≤ 2 / 3 * (2 / 3) * (6 / 5 - 1) ∧ (1 - 2 / 3 : ℝ) * (6 / 5) ≤ (1 - 2 / 3) * (6 / 5) := by
  refine ⟨?_, by norm_num, by norm_num, le_rfl⟩
  constructor <;> norm_num

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

private theorem points (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i := by
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

theorem sixVerticesAndATipWithTwoLargeCoefficientsAndAViewAlongAnEdgeAreLocallyRupert :
    SixVerticesAndATipWithTwoLargeCoefficientsAndAViewAlongAnEdgeAreLocallyRupert := by
  intro P a u b v p q c₁ c₂ c₃ hP a0 b0 p0 q0 a1 b1 p1 q1 u1 v1 pq c10 c20 c30 csum IYZ JXZ xy vl low
  have hD : det3 (P 0) (P 1) (P 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [points]
  have S : Base ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
    ⟨a0, by change 0 < u; linarith, b0, by change 0 < v; linarith, p0, q0, c10, c20, c30, csum, pq,
      by change 1 < a + u; linarith, by change 1 < b + v; linarith⟩
  exact large_along_IZ hD S a1 b1 p1 q1 u1 v1 IYZ JXZ xy vl low

/-- **The other side of the first inequality: one comparison.** The points are as in
`SixVerticesAndATipWithTwoLargeCoefficientsAndAViewAlongAnEdgeAreLocallyRupert`. Suppose that `a, b, p, q` are less than `1`, that
`p + q > 1`, `a + u > 1`, `v > 1`, `v (1 - a) < u`, and:
* `q b (u - 1) ≥ (1 - p) a (v - 1)`;
* `(1 - a) v ≥ (1 - b) u`.

If the solid is not locally Rupert, then `Y` is higher than `K` in the view
`-b ((1 - p) a v + (1 - b) q (u - 1)) I + a q (b + v - 1) J + v (q b (u - 1) - (1 - p) a (v - 1)) K`. This is a view on the common
line of the planes of the faces `I Y Z` and `K X Y`, as seen from the origin. There is no condition on the tip.

Why: One outline next to the view `I` and one next to the view `K` give four inequalities between lengths and angles. A combination of
them with nonnegative coefficients is the claim. -/
theorem sixVerticesAndATipWithTwoLargeCoefficientsCompareTwoCorners :
    ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    0 < a → 0 < b → 0 < u → 0 < p → 0 < q → a < 1 → b < 1 → p < 1 → q < 1 → 1 < a + u → 1 < v → 1 < p + q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    v * (1 - a) < u →
    (1 - p) * a * (v - 1) ≤ q * b * (u - 1) →
    (1 - b) * u ≤ (1 - a) * v →
    ¬ IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) →
    0 < ⟪(-(b * ((1 - p) * a * v + (1 - b) * q * (u - 1)))) • P 0 + (a * q * (b + v - 1)) • P 1 +
      (v * (q * b * (u - 1) - (1 - p) * a * (v - 1))) • P 2, (b • P 0 + v • P 2) - P 2⟫ := by
  intro P a u b v p q c₁ c₂ c₃ hP a0 b0 u0 p0 q0 a1 b1 p1 q1 au v1 pq c10 c20 c30 csum vl xy lr hL
  have hD : det3 (P 0) (P 1) (P 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [points] at hL
  have S : Base ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
    ⟨a0, u0, b0, by change 0 < v; linarith, p0, q0, c10, c20, c30, csum, pq, au, by change 1 < b + v; linarith⟩
  have h := compare_YK hD S a1 b1 p1 q1 v1 vl xy lr hL
  have e : (b • P 0 + v • P 2) - P 2 = vec P ![b, 0, v - 1] := by
    simp only [vec3]; module
  rw [e, ← vec3]
  exact h

end MinimalityExtra
