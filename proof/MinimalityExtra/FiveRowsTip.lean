module

public import MinimalityExtra.TwoRowFaces
public import MinimalityExtra.CappedOctahedron.Statements5

/-!
# Six vertices and a tip: two views parallel to the plane of `I, J, K` and five rows

The origin is the common point of the planes `J K X`, `I K Y`, `I J Z`. Here `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`,
`Y = b I + v K`, `Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

The two views `(r, 1 - r, -1)`, for `r = r₀` and `r = r₁`, have the outline `J`, `Z`, `I`, `T`. Together with the outline `J`, `K`, `Y`, `I` at the
view `J` and the outline `J`, `X`, `K`, `I` at the view `I`, they give rows whose sum is a negative multiple of `(I - J) (I - J)ᵀ`.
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

/-- A point on the line of a side, which goes to the left under the tilt. -/
local macro "tilt_of" h:term : tactic => `(tactic| (right; constructor; (· sidecalc); (· refine lt_of_lt_of_eq $h ?_; sidecalc)))

section Coords

open MinimalityExtra.LeverPentagon (S)
open MinimalityExtra.EdgeRow (outline_of_sign)

variable {r d : Fin 3 → ℝ} {E : Fin 7 → Fin 3 → ℝ}

/-- `Lex` with equal numbers. -/
theorem lex_congr {m₀ m₁ n₀ n₁ : ℝ} (h₀ : m₀ = n₀) (h₁ : m₁ = n₁) (h : Lex n₀ n₁) : Lex m₀ m₁ := by
  rw [h₀, h₁]; exact h

/-- All other points are on the left of the line from `s` to `t` in the view `r`, tilted by `d`, for points with the coordinates `E`. -/
def SideOf (E : Fin 7 → Fin 3 → ℝ) (r d : Fin 3 → ℝ) (s t : Fin 7) : Prop :=
  ∀ j, j ≠ s → j ≠ t → Lex (cdet (E s) (E t) (E j) r) (cdet (E s) (E t) (E j) d)

/-- A row from an outline, with a nonnegative factor on the second vector, for points with the coordinates `E`. -/
theorem row_of_coords (hD : det3 (P 0) (P 1) (P 2) ≠ 0) {z : Fin 3 → ℝ} (hr : ∃ i, r i ≠ 0) (c : Fin 4 → Fin 7)
    (hc : Function.Injective c) (next : ∀ i, c (i + 2) ≠ c i ∧ c (i + 2) ≠ c (i + 1)) (side : ∀ i, SideOf E r d (c i) (c (i + 1)))
    (turn : ∀ i, 0 ≤ cdet (E (c i)) (E (c (i + 1))) (E (c (i + 2))) z) {m : ℝ} (hm : 0 ≤ m) :
    IsRow (fun i => vec P (E i)) (vec P r) (vec P (m • z)) := by
  have Seq : ∀ (τ : ℝ) (i j k : Fin 7), S (fun i => vec P (E i)) (vec P r + τ • vec P d) i j k =
      det3 (P 0) (P 1) (P 2) * (cdet (E i) (E j) (E k) r + τ * cdet (E i) (E j) (E k) d) := by
    intro τ i j k
    simp only [S, vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have all := eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun j1 =>
    eventually_imp_distrib_left.2 fun j2 => (side i j j1 j2).ev
  have pos := eventually_all.2 fun i => (side i _ (next i).1 (next i).2).ev
  refine Or.inr ⟨1, c, hc, mem_closure_of_tendsto (tends _ (vec P d)) ?_⟩
  filter_upwards [all, pos, (tends _ (vec P d)).eventually_ne (vec_ne hD hr)] with τ h1 p h2
  refine ⟨outline_of_sign (σ := det3 (P 0) (P 1) (P 2)) h2 fun i j j1 j2 => ?_, fun i => ?_⟩
  · rw [Seq, ← mul_assoc]
    exact mul_pos (mul_self_pos.2 hD) (h1 i j j1 j2)
  have e : det3 (vec P (E (c (i + 1))) - vec P (E (c i))) (vec P (E (c (i + 2))) - vec P (E (c (i + 1)))) (vec P r + τ • vec P d) =
      det3 (P 0) (P 1) (P 2) *
      (cdet (E (c i)) (E (c (i + 1))) (E (c (i + 2))) r + τ * cdet (E (c i)) (E (c (i + 1))) (E (c (i + 2))) d) := by
    simp only [vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have ez : det3 (vec P (E (c (i + 1))) - vec P (E (c i))) (vec P (E (c (i + 2))) - vec P (E (c (i + 1)))) (vec P (m • z)) =
      det3 (P 0) (P 1) (P 2) * (m * cdet (E (c i)) (E (c (i + 1))) (E (c (i + 2))) z) := by
    simp only [vec, det3, cdet, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, ez]
  have := mul_nonneg (mul_nonneg (mul_self_nonneg (det3 (P 0) (P 1) (P 2))) (p i).le) (mul_nonneg hm (turn i))
  linear_combination this

end Coords

/-- The outline `J`, `Z`, `I`, `T` next to the view `(r, 1 - r, -1)`, tilted by `(-δ, δ, 0)`. -/
private theorem side_horizontal (S : Base N) (r δ : ℝ) (r0 : 0 < r) (r1 : r < 1)
    (hX : Lex (N.u * r * (N.p + N.q - 1) - N.p * (N.a + N.u - 1)) (-(δ * (N.u * (N.p + N.q - 1)))))
    (hY : Lex (N.q * (1 - N.b) - N.v * (1 - N.p) - N.v * r * (N.p + N.q - 1)) (δ * (N.v * (N.p + N.q - 1))))
    (JY : 0 < N.v * r * (N.p + N.q - 1) + N.p * (1 - N.v) - N.b * (1 - N.q))
    (IX : 0 < (N.p + N.q - 1) * (1 - N.u * r) - (1 - N.p) * (N.a + N.u - 1)) (p1 : N.p < 1) :
    ∀ i : Fin 4, Side N ![r, 1 - r, -1] ![-δ, δ, 0] (![1, 5, 0, 6] i) (![1, 5, 0, 6] (i + 1)) := by
  have z : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have s : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have r' : 0 < 1 - r := sub_pos.2 r1
  have JZT : 0 < N.p * (1 - N.c₁ - N.c₂ - N.c₃) + N.c₁ * (N.p + N.q - 1) + N.c₃ * r * (N.p + N.q - 1) :=
    add_pos (add_pos (mul_pos S.p s) (mul_pos S.c₁ z)) (mul_pos (mul_pos S.c₃ r0) z)
  have ZIT : 0 < (N.p + N.q - 1) * (1 - N.c₁ - N.c₃ * r) + (1 - N.c₁ - N.c₂ - N.c₃) * (1 - N.p) := by
    have : 0 < 1 - N.c₁ - N.c₃ * r := by
      have := mul_lt_mul_of_pos_left r1 S.c₃
      linarith [S.c₂]
    exact add_pos (mul_pos z this) (mul_pos s (sub_pos.2 p1))
  have ITX : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.a + N.u * (1 - r)) + N.c₂ * (N.a + N.u - 1) + N.c₃ * (1 - r) * (N.a + N.u - 1) :=
    add_pos (add_pos (mul_pos s (add_pos S.a (mul_pos S.u r'))) (mul_pos S.c₂ au)) (mul_pos (mul_pos S.c₃ r') au)
  have ITY : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.v * (1 - r)) + N.c₂ * (N.b + N.v - 1) + N.c₃ * (1 - r) * (N.b + N.v - 1) :=
    add_pos (add_pos (mul_pos s (mul_pos S.v r')) (mul_pos S.c₂ bv)) (mul_pos (mul_pos S.c₃ r') bv)
  have TJX : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.u * r) + N.c₁ * (N.a + N.u - 1) + N.c₃ * r * (N.a + N.u - 1) :=
    add_pos (add_pos (mul_pos s (mul_pos S.u r0)) (mul_pos S.c₁ au)) (mul_pos (mul_pos S.c₃ r0) au)
  have TJY : 0 < (1 - N.c₁ - N.c₂ - N.c₃) * (N.v * r + N.b) + N.c₁ * (N.b + N.v - 1) + N.c₃ * r * (N.b + N.v - 1) :=
    add_pos (add_pos (mul_pos s (add_pos (mul_pos S.v r0) S.b)) (mul_pos S.c₁ bv)) (mul_pos (mul_pos S.c₃ r0) bv)
  have s15 : Side N ![r, 1 - r, -1] ![-δ, δ, 0] 1 5 := by
    intro j j1 j2
    fin_cases j
    · left_of z
    · exact absurd rfl j1
    · left_of (mul_pos r0 z)
    · refine lex_congr ?_ ?_ hX
      · sidecalc
      · sidecalc
    · left_of JY
    · exact absurd rfl j2
    · left_of JZT
  have s50 : Side N ![r, 1 - r, -1] ![-δ, δ, 0] 5 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of z
    · left_of (mul_pos r' z)
    · left_of IX
    · refine lex_congr ?_ ?_ hY
      · sidecalc
      · sidecalc
    · exact absurd rfl j1
    · left_of ZIT
  have s06 : Side N ![r, 1 - r, -1] ![-δ, δ, 0] 0 6 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · left_of s
    · left_of (mul_pos r' s)
    · left_of ITX
    · left_of ITY
    · left_of ZIT
    · exact absurd rfl j2
  have s61 : Side N ![r, 1 - r, -1] ![-δ, δ, 0] 6 1 := by
    intro j j1 j2
    fin_cases j
    · left_of s
    · exact absurd rfl j2
    · left_of (mul_pos r0 s)
    · left_of TJX
    · left_of TJY
    · left_of JZT
    · exact absurd rfl j1
  intro i
  fin_cases i
  exacts [s15, s50, s06, s61]

/-- The outline `J`, `K`, `Y`, `I` next to the view `J`. -/
private theorem side_J (S : Base N) (u1 : N.u < 1) (v1 : N.v < 1) (p1 : N.p < 1) :
    ∀ i : Fin 4, Side N ![0, 1, 0] ![-1, 0, -1] (![1, 2, 4, 0] i) (![1, 2, 4, 0] (i + 1)) := by
  have z : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have s : 0 < 1 - N.c₁ - N.c₂ - N.c₃ := by linarith [S.sum]
  have KYZ : 0 < N.b - N.p * (1 - N.v) := by
    have := mul_le_mul_of_nonneg_right p1.le (sub_nonneg.2 v1.le)
    linarith
  have YIX : 0 < N.v - N.u * (1 - N.b) := by
    have b1 : 0 < 1 - N.b ∨ 1 - N.b ≤ 0 := lt_or_ge 0 (1 - N.b)
    rcases b1 with h | h
    · have := mul_lt_mul_of_pos_right u1 h
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos S.u.le h
      linarith [S.v]
  have KYT : 0 < N.b * (1 - N.c₁ - N.c₃) + N.c₁ * (N.b + N.v - 1) :=
    add_pos (mul_pos S.b (by linarith [S.c₂])) (mul_pos S.c₁ bv)
  have YIT : 0 < N.v * (1 - N.c₁ - N.c₃) + N.c₃ * (N.b + N.v - 1) :=
    add_pos (mul_pos S.v (by linarith [S.c₂])) (mul_pos S.c₃ bv)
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
    intro j j1 j2
    fin_cases j
    · left_of bv
    · left_of S.b
    · exact absurd rfl j1
    · left_of (mul_pos S.b (sub_pos.2 u1))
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
    · left_of (mul_pos S.v (sub_pos.2 p1))
    · left_of YIT
  have s01 : Side N ![0, 1, 0] ![-1, 0, -1] 0 1 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of one_pos
    · left_of S.u
    · left_of S.v
    · tilt_of z
    · left_of S.c₃
  intro i
  fin_cases i
  exacts [s12, s24, s40, s01]

/-- The outline `J`, `X`, `K`, `I` next to the view `I`. -/
private theorem side_I (S : Base N) (u1 : N.u < 1) (v1 : N.v < 1) (q1 : N.q < 1) :
    ∀ i : Fin 4, Side N ![1, 0, 0] ![0, -1, -1] (![1, 3, 2, 0] i) (![1, 3, 2, 0] (i + 1)) := by
  have z : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have XKZ : 0 < N.a - N.q * (1 - N.u) := by
    have := mul_le_mul_of_nonneg_right q1.le (sub_nonneg.2 u1.le)
    linarith
  have JXY : 0 < N.u - N.v * (1 - N.a) := by
    rcases lt_or_ge 0 (1 - N.a) with h | h
    · have := mul_lt_mul_of_pos_right v1 h
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos S.v.le h
      linarith [S.u]
  have JXT : 0 < N.u * (1 - N.c₂ - N.c₃) + N.c₃ * (N.a + N.u - 1) :=
    add_pos (mul_pos S.u (by linarith [S.sum, S.c₁])) (mul_pos S.c₃ au)
  have XKT : 0 < N.a * (1 - N.c₂ - N.c₃) + N.c₂ * (N.a + N.u - 1) :=
    add_pos (mul_pos S.a (by linarith [S.sum, S.c₁])) (mul_pos S.c₂ au)
  have s13 : Side N ![1, 0, 0] ![0, -1, -1] 1 3 := by
    intro j j1 j2
    fin_cases j
    · left_of S.u
    · exact absurd rfl j1
    · left_of au
    · exact absurd rfl j2
    · left_of JXY
    · left_of (mul_pos S.u (sub_pos.2 q1))
    · left_of JXT
  have s32 : Side N ![1, 0, 0] ![0, -1, -1] 3 2 := by
    intro j j1 j2
    fin_cases j
    · left_of S.a
    · left_of au
    · exact absurd rfl j2
    · exact absurd rfl j1
    · left_of (mul_pos S.a (sub_pos.2 v1))
    · left_of XKZ
    · left_of XKT
  have s20 : Side N ![1, 0, 0] ![0, -1, -1] 2 0 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j2
    · left_of one_pos
    · exact absurd rfl j1
    · left_of S.a
    · tilt_of bv
    · left_of S.q
    · left_of S.c₂
  have s01 : Side N ![1, 0, 0] ![0, -1, -1] 0 1 := by
    intro j j1 j2
    fin_cases j
    · exact absurd rfl j1
    · exact absurd rfl j2
    · left_of one_pos
    · left_of S.u
    · left_of S.v
    · tilt_of z
    · left_of S.c₃
  intro i
  fin_cases i
  exacts [s13, s32, s20, s01]

/-- **Two views parallel to the plane of `I, J, K` and five rows**, for a basis `I, J, K` and the coefficients `N`. -/
theorem five_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (u1 : N.u < 1) (v1 : N.v < 1) (p1 : N.p < 1) (q1 : N.q < 1)
    (r₀ r₁ : ℝ) (IYZ : N.q * (N.v * r₁ - (1 - N.b)) + N.v * (1 - N.p) * (1 - r₁) ≤ 0)
    (JXZ : N.p * (N.u * (1 - r₀) - (1 - N.a)) + N.u * (1 - N.q) * r₀ ≤ 0)
    (IX : (1 - N.p) * (N.a + N.u - 1) < (N.p + N.q - 1) * (1 - N.u * r₁))
    (JY : N.b * (1 - N.q) < N.p * (1 - N.v) + N.v * (N.p + N.q - 1) * r₀)
    (hI : (N.p + N.q - 1) * (N.q * r₁) < (r₁ - r₀) * N.p * N.q)
    (hJ : (N.p + N.q - 1) * (N.p * (1 - r₀)) < (r₁ - r₀) * N.p * N.q)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  have z : 0 < N.p + N.q - 1 := sub_pos.2 S.pq
  have au : 0 < N.a + N.u - 1 := sub_pos.2 S.au
  have bv : 0 < N.b + N.v - 1 := sub_pos.2 S.bv
  have X0 : 0 ≤ N.u * r₀ * (N.p + N.q - 1) - N.p * (N.a + N.u - 1) := by linarith
  have Y1 : 0 ≤ N.q * (1 - N.b) - N.v * (1 - N.p) - N.v * r₁ * (N.p + N.q - 1) := by linarith
  have r00 : 0 < r₀ := by
    have h : 0 < N.u * (N.p + N.q - 1) * r₀ := by
      have := mul_pos S.p au
      linarith
    exact pos_of_mul_pos_right h (mul_pos S.u z).le
  have r11 : r₁ < 1 := by
    have h : N.v * (N.p + N.q - 1) * r₁ < N.v * (N.p + N.q - 1) * 1 := by
      have := mul_pos S.q bv
      linarith
    exact lt_of_mul_lt_mul_left h (mul_pos S.v z).le
  have r10 : 0 < r₁ := by
    have h : N.p * r₀ < (1 - N.q) * r₁ := by
      have : N.q * ((N.p + N.q - 1) * r₁) < N.q * ((r₁ - r₀) * N.p) := by linarith
      have := lt_of_mul_lt_mul_left this S.q.le
      linarith
    exact pos_of_mul_pos_right ((mul_pos S.p r00).trans h) (sub_pos.2 q1).le
  have r01 : r₀ < r₁ := by
    have h : 0 < (r₁ - r₀) * (N.p * N.q) := by
      have := mul_pos z (mul_pos S.q r10)
      linarith
    exact sub_pos.1 (pos_of_mul_pos_left h (mul_pos S.p S.q).le)
  have X1 : 0 < N.u * r₁ * (N.p + N.q - 1) - N.p * (N.a + N.u - 1) := by
    have := mul_lt_mul_of_pos_left r01 (mul_pos S.u z)
    linarith
  have Y0 : 0 < N.q * (1 - N.b) - N.v * (1 - N.p) - N.v * r₀ * (N.p + N.q - 1) := by
    have := mul_lt_mul_of_pos_left r01 (mul_pos S.v z)
    linarith
  have JY0 : 0 < N.v * r₀ * (N.p + N.q - 1) + N.p * (1 - N.v) - N.b * (1 - N.q) := by linarith
  have JY1 : 0 < N.v * r₁ * (N.p + N.q - 1) + N.p * (1 - N.v) - N.b * (1 - N.q) := by
    have := mul_lt_mul_of_pos_left r01 (mul_pos S.v z)
    linarith
  have IX1 : 0 < (N.p + N.q - 1) * (1 - N.u * r₁) - (1 - N.p) * (N.a + N.u - 1) := sub_pos.2 IX
  have IX0 : 0 < (N.p + N.q - 1) * (1 - N.u * r₀) - (1 - N.p) * (N.a + N.u - 1) := by
    have := mul_lt_mul_of_pos_left r01 (mul_pos S.u z)
    linarith
  -- the two views parallel to the plane of `I, J, K`
  have side1 := side_horizontal S r₁ 1 r10 r11 (Or.inl X1)
    (Y1.lt_or_eq.imp id fun h => ⟨h.symm, by rw [one_mul]; exact mul_pos S.v z⟩) JY1 IX1 p1
  have side0 := side_horizontal S r₀ (-1) r00 (r01.trans r11)
    (X0.lt_or_eq.imp id fun h => ⟨h.symm, by rw [neg_one_mul, neg_neg]; exact mul_pos S.u z⟩) (Or.inl Y0) JY0 IX0 p1
  -- the turns
  have turnJZ : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 5, 0, 6] i)) (N.e (![1, 5, 0, 6] (i + 1))) (N.e (![1, 5, 0, 6] (i + 2)))
      ![-N.p, 1 - N.q, 0] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.c₃ z).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.c₃ z).le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  have turnIZ : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 5, 0, 6] i)) (N.e (![1, 5, 0, 6] (i + 1))) (N.e (![1, 5, 0, 6] (i + 2)))
      ![1 - N.p, -N.q, 0] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.c₃ z).le ?_; sidecalc
    · refine le_of_le_of_eq (mul_pos S.c₃ z).le ?_; sidecalc
  have turnJK : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 0] i)) (N.e (![1, 2, 4, 0] (i + 1))) (N.e (![1, 2, 4, 0] (i + 2))) ![0, 1, -1] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq bv.le ?_; sidecalc
    · refine le_of_le_of_eq bv.le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  have turnJI : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 0] i)) (N.e (![1, 2, 4, 0] (i + 1))) (N.e (![1, 2, 4, 0] (i + 2))) ![-1, 1, 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq bv.le ?_; sidecalc
    · refine le_of_le_of_eq bv.le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  have turnIK : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 3, 2, 0] i)) (N.e (![1, 3, 2, 0] (i + 1))) (N.e (![1, 3, 2, 0] (i + 2))) ![1, 0, -1] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq au.le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_le_of_eq au.le ?_; sidecalc
  have turnIJ : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 3, 2, 0] i)) (N.e (![1, 3, 2, 0] (i + 1))) (N.e (![1, 3, 2, 0] (i + 2))) ![1, -1, 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq au.le ?_; sidecalc
    · refine le_of_le_of_eq au.le ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
    · refine le_of_eq ?_; sidecalc
  -- the weights
  obtain ⟨M, MI, MJ, MD⟩ : ∃ M, (N.p + N.q - 1) * (N.q * r₁) ≤ M ∧ (N.p + N.q - 1) * (N.p * (1 - r₀)) ≤ M ∧
      M < (r₁ - r₀) * N.p * N.q :=
    ⟨_, le_max_left _ _, le_max_right _ _, max_lt hI hJ⟩
  set D := (r₁ - r₀) * N.p * N.q - M with hDM
  have D0 : 0 < D := sub_pos.2 MD
  have R1 := row_of_coords (P := P) (E := N.e) (m := N.q) hD (r := ![r₁, 1 - r₁, -1]) ⟨2, by simp⟩ ![1, 5, 0, 6] (by decide) (by decide)
    side1 turnJZ S.q.le
  have R2 := row_of_coords (P := P) (E := N.e) (m := N.p) hD (r := ![r₀, 1 - r₀, -1]) ⟨2, by simp⟩ ![1, 5, 0, 6] (by decide) (by decide)
    side0 turnIZ S.p.le
  have R3 := row_of_coords (P := P) (E := N.e) (m := (N.p + N.q - 1) * N.q) hD (r := ![0, 1, 0]) ⟨1, by simp⟩ ![1, 2, 4, 0] (by decide)
    (by decide) (side_J S u1 v1 p1) turnJK (mul_pos z S.q).le
  have R4 := row_of_coords (P := P) (E := N.e) (m := (N.p + N.q - 1) * N.p) hD (r := ![1, 0, 0]) ⟨0, by simp⟩ ![1, 3, 2, 0] (by decide)
    (by decide) (side_I S u1 v1 q1) turnIK (mul_pos z S.p).le
  have R5 := row_of_coords (P := P) (E := N.e) (m := M - (N.p + N.q - 1) * (N.q * r₁)) hD (r := ![0, 1, 0]) ⟨1, by simp⟩ ![1, 2, 4, 0]
    (by decide) (by decide) (side_J S u1 v1 p1) turnJI (sub_nonneg.2 MI)
  have R6 := row_of_coords (P := P) (E := N.e) (m := M - (N.p + N.q - 1) * (N.p * (1 - r₀))) hD (r := ![1, 0, 0]) ⟨0, by simp⟩ ![1, 3, 2, 0]
    (by decide) (by decide) (side_I S u1 v1 q1) turnIJ (sub_nonneg.2 MJ)
  by_contra hL
  have sum : IsSumOfRows (pt N P) (D • vec P ![1, -1, 0]) (-vec P ![1, -1, 0]) := by
    refine ⟨6, ![vec P ![r₁, 1 - r₁, -1], vec P ![r₀, 1 - r₀, -1], vec P ![0, 1, 0], vec P ![1, 0, 0], vec P ![0, 1, 0], vec P ![1, 0, 0]],
      ![vec P (N.q • ![-N.p, 1 - N.q, 0]), vec P (N.p • ![1 - N.p, -N.q, 0]), vec P (((N.p + N.q - 1) * N.q) • ![0, 1, -1]),
        vec P (((N.p + N.q - 1) * N.p) • ![1, 0, -1]), vec P ((M - (N.p + N.q - 1) * (N.q * r₁)) • ![-1, 1, 0]),
        vec P ((M - (N.p + N.q - 1) * (N.p * (1 - r₀))) • ![1, -1, 0])], fun j => ?_, fun s t => ?_⟩
    · fin_cases j
      exacts [R1, R2, R3, R4, R5, R6]
    · simp only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vec, PiLp.neg_apply, PiLp.add_apply,
        PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hDM]
      ring
  have h := (sumsOfRowsAreNonnegative 7 (pt N P) _ _ A hL).1 sum
  have nz : vec P ![1, -1, 0] ≠ 0 := vec_ne hD ⟨0, by simp⟩
  rw [map_smul, map_neg, real_inner_smul_left, inner_neg_right] at h
  have pos : 0 < ⟪A (vec P ![1, -1, 0]), A (vec P ![1, -1, 0])⟫ := real_inner_self_pos.2 (A.map_eq_zero_iff.not.2 nz)
  have := mul_pos D0 pos
  linarith

/-- The hypotheses of `five_rows` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (pt ⟨1 / 2, 1 / 2, 201 / 400, 101 / 200, 3 / 4, 103 / 400, 33 / 100, 33 / 100, 33 / 100⟩ P i)) := by
  refine five_rows hD ?_ ?_ ?_ ?_ ?_ (100 / 201) (200 / 303) ?_ ?_ ?_ ?_ ?_ ?_ A
  · constructor <;> norm_num
  all_goals norm_num

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

theorem sixTipWithTwoViewsAndFiveRowsLocally :
    SixTipWithTwoViewsAndFiveRowsLocally := by
  intro P a u b v p q c₁ c₂ c₃ r₀ r₁ hP u0 v0 p0 q0 u1 v1 p1 q1 pq au bv c10 c20 c30 csum IYZ JXZ IX JY hI hJ
  have e : ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2] =
      fun i => pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i := by
    funext i
    fin_cases i <;> simp [pt, vec, Nums.e]
  have hD : det3 (P 0) (P 1) (P 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [e]
  have S : Base ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ :=
    ⟨by change 0 < a; linarith, u0, by change 0 < b; linarith, v0, p0, q0, c10, c20, c30, csum, pq, au, bv⟩
  exact five_rows hD S u1 v1 p1 q1 r₀ r₁ IYZ JXZ IX JY hI hJ (LinearEquiv.refl ℝ ℝ³)

end MinimalityExtra
