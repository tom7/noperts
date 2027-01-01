module

public import MinimalityExtra.TwoRowChain

/-!
# Six vertices and a tip, three large coefficients: general tools and the first piece with three rows

The notation is that of `MinimalityExtra/TwoRowFaces.lean`: `I, J, K = P 0, P 1, P 2` are a basis, `X = a J + u K`, `Y = b I + v K`,
`Z = p I + q J`, and the tip is `T = c₁ I + c₂ J + c₃ K`. Here `a, u, v ≥ 1` and `b, p, q < 1`.

`locallyRupert_of_rows_with_a_common_view` is a test with three rows, two of them with the same view. `rows_s` uses it with one view near
the common line of two faces, and twice `X - Z`. `first_view` and `pick_tip` also serve the piece with the tip on the outline, which is in
`MinimalityExtra/ThreeLargeFiveConditions.lean` together with the piece with two rows.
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

/-- **Three rows, two with the same view `m`.** The vectors are `α m`, `z₂` and `z₃`, and `α w + z₂ + z₃ = -m`. -/
theorem locallyRupert_of_rows_with_a_common_view {n k₁ k₂ k₃ : ℕ} (x : Fin n → ℝ³) (r₁ : Fin (k₁ + 3) → Fin n)
    (r₂ : Fin (k₂ + 3) → Fin n) (r₃ : Fin (k₃ + 3) → Fin n) (w m z₂ z₃ : ℝ³) (α : ℝ) (hr₁ : Function.Injective r₁)
    (hr₂ : Function.Injective r₂) (hr₃ : Function.Injective r₃) (h0 : m ≠ 0) (sum : α • w + z₂ + z₃ = -m)
    (h1 : let b := fun i => det3 (x (r₁ (i + 1)) - x (r₁ i)) (x (r₁ (i + 2)) - x (r₁ (i + 1)))
      w ∈ closure {v | HasOutline x v r₁ ∧ ∀ i, 0 ≤ b i v * b i (α • m)})
    (h2 : let b := fun i => det3 (x (r₂ (i + 1)) - x (r₂ i)) (x (r₂ (i + 2)) - x (r₂ (i + 1)))
      m ∈ closure {v | HasOutline x v r₂ ∧ ∀ i, 0 ≤ b i v * b i z₂})
    (h3 : let b := fun i => det3 (x (r₃ (i + 1)) - x (r₃ i)) (x (r₃ (i + 2)) - x (r₃ (i + 1)))
      m ∈ closure {v | HasOutline x v r₃ ∧ ∀ i, 0 ≤ b i v * b i z₃})
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (x i)) := by
  dsimp only at h1 h2 h3
  by_contra hL
  have S : IsSumOfRows x m (-m) := by
    refine ⟨3, ![w, m, m], ![α • m, z₂, z₃], fun j => ?_, fun s t => ?_⟩
    · fin_cases j
      · exact Or.inr ⟨k₁, r₁, hr₁, h1⟩
      · exact Or.inr ⟨k₂, r₂, hr₂, h2⟩
      · exact Or.inr ⟨k₃, r₃, hr₃, h3⟩
    · have e : ∀ i, α * w i + z₂ i + z₃ i = -m i := fun i => by
        simpa using congrArg (fun y : ℝ³ => y i) sum
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.neg_apply,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination -(m t) * e s - m s * e t
  have h := (sumsOfRowsAreNonnegative n x m (-m) A hL).1 S
  rw [map_neg, inner_neg_right, neg_nonneg, real_inner_self_nonpos] at h
  exact h0 (A.map_eq_zero_iff.1 h)

/-- The two free numbers of the first view. -/
theorem pick (a u b v p q c₁ c₂ c₃ : ℝ) (a1 : 1 ≤ a) (u1 : 1 ≤ u) (v1 : 1 ≤ v) (b0 : 0 < b) (p0 : 0 < p) (q1 : q < 1)
    (c20 : 0 < c₂) (sum : c₁ + c₂ + c₃ < 1)
    (h : (1 - c₁ - c₂ - c₃) * (u * b * (1 - q) - p * (a - 1) * (v - 1)) < c₂ * (p * (a + u - 1) * (b + v - 1))) :
    ∃ x k : ℝ, p ≤ x * (1 - q) ∧ x * u * (1 - q) ≤ p * (u + k * (a - 1)) ∧ 0 < k ∧ a * (v - 1) * x < a * b * k + b * (u - 1) ∧
      b * k < (v - 1) * x + b ∧ 1 - c₁ - c₃ < c₂ * (x + k) := by
  have q' := sub_pos.2 q1
  have a0 : 0 < a := by linarith
  have u0 : 0 < u := by linarith
  have a' : 0 ≤ a - 1 := sub_nonneg.2 a1
  have u' : 0 ≤ u - 1 := sub_nonneg.2 u1
  have v' : 0 ≤ v - 1 := sub_nonneg.2 v1
  have t0 : 0 < 1 - c₁ - c₃ := by linarith
  rcases le_or_gt (u * b * (1 - q)) (p * (a - 1) * (v - 1)) with D | D
  · obtain ⟨t, ht⟩ : ∃ t, c₂ * t = 1 - c₁ - c₃ := ⟨_, mul_div_cancel₀ _ c20.ne'⟩
    obtain ⟨s, hs⟩ : ∃ s, s * (1 - q) = p := ⟨_, div_mul_cancel₀ _ q'.ne'⟩
    have tp : 0 < t := pos_of_mul_pos_right (ht ▸ t0) c20.le
    have sp : 0 < s := pos_of_mul_pos_left (hs ▸ p0) q'.le
    obtain ⟨x, hx⟩ : ∃ x, x = t + s + 1 := ⟨_, rfl⟩
    have x0 : 0 < x := by linarith
    obtain ⟨k, hk⟩ : ∃ k, b * k = (v - 1) * x + b / 2 := ⟨_, mul_div_cancel₀ _ b0.ne'⟩
    have k0 : 0 < k := by
      have : 0 < b * k := by
        have := mul_nonneg v' x0.le
        linarith
      exact pos_of_mul_pos_right this b0.le
    refine ⟨x, k, ?_, ?_, k0, ?_, by linarith, ?_⟩
    · have := mul_pos (show 0 < t + 1 by linarith) q'
      rw [hx]; linarith
    · have h1 := mul_le_mul_of_nonneg_left D x0.le
      have h2 : b * (x * u * (1 - q)) ≤ b * (p * (u + k * (a - 1))) := by
        have e := congrArg (p * (a - 1) * ·) hk
        have := mul_nonneg (mul_nonneg b0.le p0.le) u0.le
        have := mul_nonneg (mul_nonneg p0.le a') b0.le
        linarith
      exact le_of_mul_le_mul_left h2 b0
    · have e := congrArg (a * ·) hk
      have := mul_pos a0 b0
      have := mul_nonneg b0.le u'
      linarith
    · have : c₂ * t < c₂ * (x + k) := mul_lt_mul_of_pos_left (by linarith) c20
      linarith
  · obtain ⟨D', hD'⟩ : ∃ D', D' = u * b * (1 - q) - p * (a - 1) * (v - 1) := ⟨_, rfl⟩
    have D0 : 0 < D' := by linarith
    obtain ⟨K, hK⟩ : ∃ K, D' * K = u * (p * (v - 1) + b * (1 - q)) := ⟨_, mul_div_cancel₀ _ D0.ne'⟩
    have K0 : 0 < K := by
      have : 0 < D' * K := by
        rw [hK]
        exact mul_pos u0 (add_pos_of_nonneg_of_pos (mul_nonneg p0.le v') (mul_pos b0 q'))
      exact pos_of_mul_pos_right this D0.le
    -- the two strict conditions at `k = K`
    have A : 0 < a * D' * K - (a * (v - 1) * p * u - u * (1 - q) * b * (u - 1)) := by
      have : 0 < a * u * b * (1 - q) + u * (1 - q) * b * (u - 1) :=
        add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos a0 u0) b0) q') (mul_nonneg (mul_nonneg (mul_pos u0 q').le b0.le) u')
      have e := congrArg (a * ·) hK
      linarith
    have B : 0 < c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q)) := by
      have : 0 < D' * (c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q))) := by
        have e : D' * (c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q))) =
            u * (1 - q) * (c₂ * (p * (a + u - 1) * (b + v - 1)) - (1 - c₁ - c₂ - c₃) * D') := by
          rw [hD'] at hK ⊢
          linear_combination (c₂ * (p * (a - 1) + u * (1 - q))) * hK
        rw [e, hD']
        exact mul_pos (mul_pos u0 q') (sub_pos.2 h)
      exact pos_of_mul_pos_right this D0.le
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e0 := Lex.ev (m₁ := -1) (Or.inl K0)
    have e1 := Lex.ev (m₁ := -(a * D')) (Or.inl A)
    have e2 := Lex.ev (m₁ := -(c₂ * (p * (a - 1) + u * (1 - q)))) (Or.inl B)
    obtain ⟨τ, τ0, e0, e1, e2⟩ := (H.and (e0.and (e1.and e2))).exists
    obtain ⟨k, hk⟩ : ∃ k, k = K - τ := ⟨_, rfl⟩
    have k0 : 0 < k := by linarith
    obtain ⟨x, hx⟩ : ∃ x, x * (u * (1 - q)) = p * (u + k * (a - 1)) := ⟨_, div_mul_cancel₀ _ (mul_pos u0 q').ne'⟩
    have U := mul_pos u0 q'
    have Dk : D' * k < u * (p * (v - 1) + b * (1 - q)) := by
      have := mul_lt_mul_of_pos_left (show k < K by linarith) D0
      linarith
    refine ⟨x, k, ?_, ?_, k0, ?_, ?_, ?_⟩
    · have : u * p ≤ u * (x * (1 - q)) := by
        have := mul_nonneg (mul_nonneg p0.le k0.le) a'
        linarith
      exact le_of_mul_le_mul_left this u0
    · linarith
    · refine lt_of_mul_lt_mul_right ?_ U.le
      have e := congrArg (a * (v - 1) * ·) hx
      have f : a * D' * (K - τ) = a * D' * k := by rw [hk]
      rw [hD'] at e1 f
      linarith
    · refine lt_of_mul_lt_mul_right ?_ U.le
      have e := congrArg ((v - 1) * ·) hx
      rw [hD'] at Dk
      linarith
    · refine lt_of_mul_lt_mul_right ?_ U.le
      have e := congrArg (c₂ * ·) hx
      rw [hk] at e ⊢
      linarith

/-- **The first view**, `(-x, 1, -k)`, with the outline `I`, `K`, `X`, `Z`. -/
theorem first_view (S : Base N) (a1 : 1 ≤ N.a) (u1 : 1 ≤ N.u) (v1 : 1 ≤ N.v) (b1 : N.b < 1) (p1 : N.p < 1) (q1 : N.q < 1)
    (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q) (x k y : ℝ) (x1 : N.p ≤ x * (1 - N.q))
    (x2 : x * N.u * (1 - N.q) ≤ N.p * (N.u + k * (N.a - 1))) (k0 : 0 < k) (k1 : N.a * (N.v - 1) * x < N.a * N.b * k + N.b * (N.u -
      1))
    (t : 1 - N.c₁ - N.c₃ < N.c₂ * (x + k)) (y0 : 0 ≤ y) :
    (∀ i : Fin 4, Side N ![-x, 1, -k] ![0, 1, 0] (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1))) ∧
    (∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![y * N.p, -y * (N.a - N.q), -y * N.u]) := by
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
  have n06 : 0 < N.c₁ + N.c₂ * k + N.c₂ * x + N.c₃ - 1 := by linarith
  have A03 : 0 < N.a * k + N.a * x + N.u - 1 := by
    have := mul_pos S.a (add_pos k0 x0)
    linarith
  have A05 : 0 < k * N.q + N.p + N.q * x - 1 := by
    have := mul_pos S.q k0
    linarith
  have A24 : 0 < N.a * N.b * k - N.a * N.v * x + N.a * x + N.b * N.u - N.b := by linarith
  have A25 : 0 < N.a * k * N.p + N.a * x + N.p * N.u - N.p + N.q * N.u * x - N.q * x := by
    have := mul_pos (mul_pos S.a k0) S.p
    have := mul_pos x0 (show 0 < N.a - N.q + N.q * N.u by linarith [mul_pos S.q S.u])
    have := mul_nonneg S.p.le u'
    linarith
  have A26 : 0 < N.a * N.c₁ * k - N.a * N.c₃ * x + N.a * x + N.c₁ * N.u - N.c₁ + N.c₂ * N.u * x - N.c₂ * x := by
    have := mul_pos (mul_pos S.a S.c₁) k0
    have := mul_pos (mul_pos S.a x0) (show 0 < 1 - N.c₃ by linarith [S.sum, S.c₁, S.c₂])
    have := mul_nonneg S.c₁.le u'
    have := mul_nonneg (mul_nonneg S.c₂.le x0.le) u'
    linarith
  have A30 : 0 < N.a * k * N.p - N.a * k + k * N.q + N.p * N.u + N.q * N.u * x - N.u := by
    have := mul_pos k0 face
    have := mul_pos S.u qx
    linarith
  have A31 : 0 ≤ N.a * k * N.p - k * N.p + N.p * N.u + N.q * N.u * x - N.u * x := by linarith
  have A34 : 0 < -N.a * N.b * k + N.a * k * N.p + N.a * N.v * x + N.b * k * N.q - N.b * N.u + N.p * N.u - N.p * N.v
      + N.q * N.u * x - N.q * N.v * x := by
    have hk : 0 < N.a * N.p + N.b * N.q - N.a * N.b := by
      have h1 : N.a * (1 - N.p) < N.q := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 S.b
      have h3 := mul_le_mul_of_nonneg_right b1.le (mul_pos S.a S.p).le
      have h4 : N.a * N.b * (1 - N.p) = N.b * (N.a * (1 - N.p)) := by ring
      linarith
    have := mul_pos k0 hk
    have h5 := mul_le_mul_of_nonneg_right xaq S.v.le
    have := mul_pos S.u (show 0 < N.q * x + N.p - N.b by linarith)
    linarith
  have A36 : 0 < -N.a * N.c₁ * k + N.a * N.c₃ * x + N.a * k * N.p + N.c₁ * k * N.q - N.c₁ * N.u - N.c₂ * k * N.p
      - N.c₂ * N.u * x - N.c₃ * N.p - N.c₃ * N.q * x + N.p * N.u + N.q * N.u * x := by
    obtain ⟨cX, hcX⟩ : ∃ cX, cX = N.c₃ * (N.a - N.q) + N.u * (N.q - N.c₂) := ⟨_, rfl⟩
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = N.u * (N.p - N.c₁) - N.c₃ * N.p := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = x * N.u + N.p * k := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = N.u + k * (N.a - N.q) := ⟨_, rfl⟩
    have B0 : 0 < B := by rw [hB]; exact add_pos S.u (mul_pos k0 aq)
    have lo : N.p * B ≤ X * (N.a - N.q) := by
      have := mul_le_mul_of_nonneg_right xaq S.u.le
      rw [hB, hX]; linarith
    have hi : X * (1 - N.q) ≤ N.p * B := by rw [hB, hX]; linarith
    have Flo : 0 < cX * N.p + c0 * (N.a - N.q) := by
      have : 0 < N.p * (N.a - N.c₂) - N.c₁ * (N.a - N.q) := by
        have h1 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) aq
        have h2 := mul_pos (show 0 < 1 - N.c₂ by linarith [S.sum, S.c₁, S.c₃]) face
        have h3 := mul_nonneg (mul_nonneg S.c₂.le S.p.le) a'
        linarith
      have := mul_pos S.u this
      rw [hcX, hc0]; linarith
    have Fhi : 0 < cX * N.p + c0 * (1 - N.q) := by
      have h1 : N.c₁ * (1 - N.q) < N.c₁ * N.p := mul_lt_mul_of_pos_left (by linarith) S.c₁
      have h2 := mul_lt_mul_of_pos_right (show N.c₁ < 1 - N.c₂ by linarith [S.sum, S.c₃]) S.p
      have h3 := mul_pos S.u (show 0 < N.p * (1 - N.c₂) - N.c₁ * (1 - N.q) by linarith)
      have := mul_nonneg (mul_nonneg S.c₃.le S.p.le) a'
      rw [hcX, hc0]; linarith
    have G : 0 < cX * X + c0 * B := by
      rcases le_or_gt 0 cX with s | s
      · have h1 := mul_le_mul_of_nonneg_left lo s
        have h2 := mul_pos Flo B0
        have : 0 < (N.a - N.q) * (cX * X + c0 * B) := by linarith
        exact pos_of_mul_pos_right this aq.le
      · have h1 := mul_le_mul_of_nonpos_left hi s.le
        have h2 := mul_pos Fhi B0
        have : 0 < (1 - N.q) * (cX * X + c0 * B) := by linarith
        exact pos_of_mul_pos_right this q'.le
    refine pos_of_mul_pos_right (lt_of_lt_of_eq G ?_) S.u.le
    rw [hcX, hc0, hX, hB]; ring
  have A51 : 0 < k * (N.p + N.q - 1) := mul_pos k0 pq
  have A52 : 0 < k * N.q + N.p + N.q * x - 1 := A05
  have A54 : 0 < -N.b * k * N.q + k * N.q + N.p * N.v + N.q * N.v * x - N.v := by
    have := mul_pos (mul_pos k0 S.q) b'
    have := mul_pos S.v qx
    linarith
  have A56 : 0 < -N.c₁ * k * N.q + N.c₂ * k * N.p - N.c₂ * k + N.c₃ * N.p + N.c₃ * N.q * x - N.c₃ + k * N.q := by
    have h1 := mul_lt_mul_of_pos_left (show N.c₂ < 1 - N.c₁ by linarith [S.sum, S.c₃]) S.q
    have h2 := mul_pos S.c₂ pq
    have := mul_pos k0 (show 0 < N.q * (1 - N.c₁) - N.c₂ * (1 - N.p) by linarith)
    have := mul_pos S.c₃ qx
    linarith
  have side1 : ∀ i : Fin 4, Side N ![-x, 1, -k] ![0, 1, 0] (![0, 2, 3, 5] i) (![0, 2, 3, 5] (i + 1)) := by
    have s02 : Side N ![-x, 1, -k] ![0, 1, 0] 0 2 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left_of (show 0 < k + x - 1 by linarith)
      · exact absurd rfl j2
      · left_of A03
      · left_of bv
      · left_of A05
      · left_of n06
    have s23 : Side N ![-x, 1, -k] ![0, 1, 0] 2 3 := by
      intro j j1 j2
      fin_cases j
      · left_of A03
      · left_of (mul_pos x0 au)
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of A24
      · left_of A25
      · left_of A26
    have s35 : Side N ![-x, 1, -k] ![0, 1, 0] 3 5 := by
      intro j j1 j2
      fin_cases j
      · left_of A30
      · rcases A31.lt_or_eq with h1 | h1
        · left_of h1
        · right; constructor
          · refine Eq.trans ?_ h1.symm; sidecalc
          · refine lt_of_lt_of_eq (mul_pos S.p S.u) ?_; sidecalc
      · left_of A25
      · exact absurd rfl j1
      · left_of A34
      · exact absurd rfl j2
      · left_of A36
    have s50 : Side N ![-x, 1, -k] ![0, 1, 0] 5 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left_of A51
      · left_of A52
      · left_of A30
      · left_of A54
      · exact absurd rfl j1
      · left_of A56
    intro i
    fin_cases i
    exacts [s02, s23, s35, s50]
  have turn : 0 ≤ N.a - N.a * N.p + N.q * N.u - N.q := by
    have := mul_nonneg S.a.le (sub_nonneg.2 p1.le)
    have := mul_nonneg S.q.le u'
    linarith
  have pos1 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![0, 2, 3, 5] i)) (N.e (![0, 2, 3, 5] (i + 1))) (N.e (![0, 2, 3, 5] (i + 2)))
      ![y * N.p, -y * (N.a - N.q), -y * N.u] := by
    intro i
    fin_cases i
    · turn_of (mul_nonneg y0 turn)
    · turn_of (le_refl (0 : ℝ))
    · turn_of (le_refl (0 : ℝ))
    · turn_of (mul_nonneg y0 turn)
  exact ⟨side1, pos1⟩

/-- **The piece with three rows.** `a, u, v ≥ 1`, `b, q < 1`, the face `I Y Z`, the tip hidden in the view `X - Z`, and one more
inequality. -/
theorem rows_s (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (S : Base N) (a1 : 1 ≤ N.a) (u1 : 1 ≤ N.u) (v1 : 1 ≤ N.v) (b1 : N.b < 1)
    (p1 : N.p < 1)
    (q1 : N.q < 1) (IYZ : N.a * N.v * (1 - N.p) + N.u * N.q * (1 - N.b) < N.v * N.q)
    (hT : N.p * (1 - N.c₂ - N.c₃) < N.c₁ * (N.a + N.u - N.q))
    (h : (1 - N.c₁ - N.c₂ - N.c₃) * (N.u * N.b * (1 - N.q) - N.p * (N.a - 1) * (N.v - 1)) <
      N.c₂ * (N.p * (N.a + N.u - 1) * (N.b + N.v - 1)))
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (pt N P i)) := by
  obtain ⟨x, k, x1, x2, k0, k1, k2, t⟩ :=
    pick N.a N.u N.b N.v N.p N.q N.c₁ N.c₂ N.c₃ a1 u1 v1 S.b S.p q1 S.c₂ S.sum h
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
  -- the weights
  obtain ⟨y, hy⟩ : ∃ y, y * ((N.v - 1) * x + N.b - N.b * k) = N.b * (N.a + N.u - N.q) + N.p * (N.v - 1) :=
    ⟨_, div_mul_cancel₀ _ (show 0 < (N.v - 1) * x + N.b - N.b * k by linarith).ne'⟩
  have den : 0 < (N.v - 1) * x + N.b - N.b * k := by linarith
  have y_ge : N.a - N.q ≤ y := by
    have h1 : N.a * ((N.v - 1) * x - N.b * k) ≤ N.b * (N.u - 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 aq.le
    have h3 : N.a * ((N.a - N.q) * ((N.v - 1) * x + N.b - N.b * k)) ≤
        N.a * (N.b * (N.a + N.u - N.q) + N.p * (N.v - 1)) := by
      have := mul_nonneg (mul_nonneg S.b.le S.q.le) u'
      have := mul_nonneg (mul_nonneg S.a.le S.p.le) v'
      have := mul_pos S.a S.b
      linarith
    have := le_of_mul_le_mul_left h3 S.a
    rw [← hy] at this
    exact le_of_mul_le_mul_right this den
  have y0 : 0 ≤ y := aq.le.trans y_ge
  have al0 : 0 ≤ y - N.a + N.q := by linarith
  have xy : N.p ≤ x * y := xaq.trans (mul_le_mul_of_nonneg_left y_ge x0.le)
  obtain ⟨β, hβ⟩ : ∃ β, β * N.b = x * y - N.p := ⟨_, div_mul_cancel₀ _ S.b.ne'⟩
  have β0 : 0 ≤ β := by
    have : 0 ≤ β * N.b := by rw [hβ]; exact sub_nonneg.2 xy
    exact nonneg_of_mul_nonneg_left this S.b
  -- positive numbers which occur several times
  have n06 : 0 < N.c₁ + N.c₂ * k + N.c₂ * x + N.c₃ - 1 := by linarith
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
  -- the view `X - Z`, with the tip inside
  have tip : 0 < N.a * N.c₁ - N.c₁ * N.q + N.c₁ * N.u + N.c₂ * N.p + N.c₃ * N.p - N.p := by linarith
  have n33 : 0 < N.a * N.v + N.q * N.u - N.q * N.v := by
    have := mul_pos S.v aq
    have := mul_pos S.q S.u
    linarith
  have side2 : ∀ i : Fin 4, Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] (![1, 2, 4, 5] i) (![1, 2, 4, 5] (i + 1)) := by
    have s12 : Side N ![-N.p, N.a - N.q, N.u] ![1, 0, 0] 1 2 := by
      intro j j1 j2
      fin_cases j
      · left_of n12
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of (mul_pos S.p au)
      · left_of n14
      · left_of (mul_pos S.p au)
      · left_of tip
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
    exacts [s12, s24, s45, s51]
  have t2 : 0 ≤ N.b * (1 - N.q) + N.p * (N.v - 1) := add_nonneg (mul_pos S.b q').le (mul_nonneg S.p.le v')
  have pos2 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 5] i)) (N.e (![1, 2, 4, 5] (i + 1))) (N.e (![1, 2, 4, 5] (i + 2)))
      ![0, y - N.a + N.q, -(y - N.a + N.q)] := by
    intro i
    fin_cases i
    · turn_of (le_refl (0 : ℝ))
    · turn_of (mul_nonneg al0 t2)
    · turn_of (mul_nonneg al0 t2)
    · turn_of (le_refl (0 : ℝ))
  have side3 : ∀ i : Fin 4, Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] (![1, 2, 4, 3] i) (![1, 2, 4, 3] (i + 1)) := by
    have s12 : Side N ![-N.p, N.a - N.q, N.u] ![-1, 0, 0] 1 2 := by
      intro j j1 j2
      fin_cases j
      · left_of n12
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left_of (mul_pos S.p au)
      · left_of n14
      · left_of (mul_pos S.p au)
      · left_of tip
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
    exacts [s12, s24, s43, s31]
  have pos3 : ∀ i : Fin 4, 0 ≤ cdet (N.e (![1, 2, 4, 3] i)) (N.e (![1, 2, 4, 3] (i + 1))) (N.e (![1, 2, 4, 3] (i + 2)))
      ![-β * N.b, 0, β * (1 - N.v)] := by
    intro i
    fin_cases i
    · turn_of (le_refl (0 : ℝ))
    · turn_of (le_refl (0 : ℝ))
    · turn_of (mul_nonneg β0 (mul_pos S.b au).le)
    · turn_of (mul_nonneg β0 (mul_pos S.b au).le)
  have w0 : ∃ i, ![-x, 1, -k] i ≠ 0 := ⟨1, by simp⟩
  have m0 : ∃ i, ![-N.p, N.a - N.q, N.u] i ≠ 0 := ⟨2, by simpa using S.u.ne'⟩
  have e1 : (-y) • vec P ![-N.p, N.a - N.q, N.u] = vec P ![y * N.p, -y * (N.a - N.q), -y * N.u] := by
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have sum : (-y) • vec P ![-x, 1, -k] + vec P ![0, y - N.a + N.q, -(y - N.a + N.q)] + vec P ![-β * N.b, 0, β * (1 - N.v)] =
      -vec P ![-N.p, N.a - N.q, N.u] := by
    have c0 : y * x - β * N.b = N.p := by linear_combination -hβ
    have c2 : y * k - (y - N.a + N.q) + β * (1 - N.v) = -N.u := by
      refine mul_left_cancel₀ S.b.ne' ?_
      linear_combination -hy + (1 - N.v) * hβ
    have e : (-y) • vec P ![-x, 1, -k] + vec P ![0, y - N.a + N.q, -(y - N.a + N.q)] + vec P ![-β * N.b, 0, β * (1 - N.v)] =
        (y * x - β * N.b) • P 0 + (-N.a + N.q) • P 1 + (y * k - (y - N.a + N.q) + β * (1 - N.v)) • P 2 := by
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [e, c0, c2]
    simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  exact locallyRupert_of_rows_with_a_common_view (pt N P) ![0, 2, 3, 5] ![1, 2, 4, 5] ![1, 2, 4, 3] (vec P ![-x, 1, -k])
    (vec P ![-N.p, N.a - N.q, N.u]) _ _ (-y) (by decide) (by decide) (by decide) (vec_ne hD m0) sum
    (e1 ▸ tilt_mem hD w0 _ (by decide) side1 _ pos1) (tilt_mem hD m0 _ (by decide) side2 _ pos2)
    (tilt_mem hD m0 _ (by decide) side3 _ pos3) A

/-- The two free numbers of the first view, with the tip on the outline. Here `k < R x + K' / (b g)`. -/
theorem pick_tip (a u b v p q c₁ c₂ c₃ g K' : ℝ) (a1 : 1 ≤ a) (u1 : 1 ≤ u) (v1 : 1 ≤ v) (b0 : 0 < b) (p0 : 0 < p) (q1 : q < 1)
    (c20 : 0 < c₂) (c30 : 0 < c₃) (sum : c₁ + c₂ + c₃ < 1) (g0 : 0 < g) (hg : g = 1 - c₂) (hK : K' = b * c₃ - (v - 1) * c₁)
      (c10 : 0 < c₁)
    (pq : 1 < p + q) (h1 : 0 < K' * a + (u - 1) * b * g)
    (h2 : p * (a - 1) * (v - 1) < u * b * (1 - q) →
      (b * g * (1 - c₁ - c₃) - c₂ * K') * (u * b * (1 - q) - p * (a - 1) * (v - 1)) <
        c₂ * (p * (b + v - 1) * (u * b * g + (a - 1) * K'))) :
    ∃ x k : ℝ, p ≤ x * (1 - q) ∧ x * u * (1 - q) ≤ p * (u + k * (a - 1)) ∧ 0 < k ∧ a * (v - 1) * x < a * b * k + b * (u - 1) ∧
      b * g * k < (v - 1) * g * x + K' ∧ 1 - c₁ - c₃ < c₂ * (x + k) := by
  have q' := sub_pos.2 q1
  have a0 : 0 < a := by linarith
  have u0 : 0 < u := by linarith
  have a' : 0 ≤ a - 1 := sub_nonneg.2 a1
  have u' : 0 ≤ u - 1 := sub_nonneg.2 u1
  have v' : 0 ≤ v - 1 := sub_nonneg.2 v1
  have t0 : 0 < 1 - c₁ - c₃ := by linarith
  have bg := mul_pos b0 g0
  rcases le_or_gt (u * b * (1 - q)) (p * (a - 1) * (v - 1)) with D | D
  · have v2 : 0 < v - 1 := by
      have : 0 < p * (a - 1) * (v - 1) := (mul_pos (mul_pos u0 b0) q').trans_le D
      exact pos_of_mul_pos_right this (mul_nonneg p0.le a')
    obtain ⟨t, ht⟩ : ∃ t, c₂ * t = 1 - c₁ - c₃ := ⟨_, mul_div_cancel₀ _ c20.ne'⟩
    obtain ⟨s, hs⟩ : ∃ s, s * (1 - q) = p := ⟨_, div_mul_cancel₀ _ q'.ne'⟩
    obtain ⟨W, hW⟩ : ∃ W, (v - 1) * W = b * (u - 1) := ⟨_, mul_div_cancel₀ _ v2.ne'⟩
    have tp : 0 < t := pos_of_mul_pos_right (ht ▸ t0) c20.le
    have sp : 0 < s := pos_of_mul_pos_left (hs ▸ p0) q'.le
    have W0 : 0 ≤ W := nonneg_of_mul_nonneg_right (hW ▸ mul_nonneg b0.le u') v2
    obtain ⟨x, hx⟩ : ∃ x, x = t + s + 1 + W := ⟨_, rfl⟩
    have x0 : 0 < x := by linarith
    have abg : 0 < a * b * g := mul_pos (mul_pos a0 b0) g0
    obtain ⟨k, hk⟩ : ∃ k, a * b * g * k = a * (v - 1) * g * x + (a * K' - (u - 1) * b * g) / 2 :=
      ⟨_, mul_div_cancel₀ _ abg.ne'⟩
    have k0 : 0 < k := by
      have : 0 < a * b * g * k := by
        have h3 : b * (u - 1) ≤ (v - 1) * x := by
          rw [← hW]; exact mul_le_mul_of_nonneg_left (by linarith) v'
        have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos a0 g0).le
        have h5 := mul_le_mul_of_nonneg_left a1 (mul_nonneg (mul_nonneg b0.le u') g0.le)
        linarith
      exact pos_of_mul_pos_right this abg.le
    refine ⟨x, k, ?_, ?_, k0, ?_, ?_, ?_⟩
    · have := mul_pos (show 0 < t + 1 + W by linarith) q'
      rw [hx]; linarith
    · have h3 := mul_le_mul_of_nonneg_left D (mul_pos (mul_pos x0 a0) g0).le
      have h4 : 0 ≤ p * (a * b * g * u + (a - 1) * ((a * K' - (u - 1) * b * g) / 2)) := by
        refine mul_nonneg p0.le ?_
        have h5 : -((u - 1) * b * g) ≤ (a * K' - (u - 1) * b * g) / 2 := by linarith
        have h6 := mul_le_mul_of_nonneg_left h5 a'
        have := mul_pos bg (show 0 < a + u - 1 by linarith)
        linarith
      have h7 : a * b * g * (x * u * (1 - q)) ≤ a * b * g * (p * (u + k * (a - 1))) := by
        have e := congrArg (p * (a - 1) * ·) hk
        linarith
      exact le_of_mul_le_mul_left h7 abg
    · refine lt_of_mul_lt_mul_left ?_ g0.le
      linarith
    · refine lt_of_mul_lt_mul_left ?_ a0.le
      linarith
    · have : c₂ * t < c₂ * (x + k) := mul_lt_mul_of_pos_left (by linarith) c20
      linarith
  · obtain ⟨D', hD'⟩ : ∃ D', D' = u * b * (1 - q) - p * (a - 1) * (v - 1) := ⟨_, rfl⟩
    have D0 : 0 < D' := by linarith
    have gD := mul_pos g0 D0
    obtain ⟨K, hK'⟩ : ∃ K, g * D' * K = u * (g * p * (v - 1) + K' * (1 - q)) := ⟨_, mul_div_cancel₀ _ gD.ne'⟩
    have K0 : 0 < K := by
      have : 0 < g * D' * K := by
        rw [hK']
        refine mul_pos u0 ?_
        have h3 : c₁ * (1 - q) ≤ g * p :=
          mul_le_mul (by linarith) (by linarith) q'.le g0.le
        have h4 := mul_nonneg v' (sub_nonneg.2 h3)
        have := mul_pos (mul_pos b0 c30) q'
        rw [hK]; linarith
      exact pos_of_mul_pos_right this gD.le
    have A : 0 < a * g * D' * K - g * (a * (v - 1) * p * u - u * (1 - q) * b * (u - 1)) := by
      have : 0 < u * (1 - q) * (K' * a + (u - 1) * b * g) := mul_pos (mul_pos u0 q') h1
      have e := congrArg (a * ·) hK'
      linarith
    have B : 0 < c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q)) := by
      have : 0 < g * D' * b * (c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q))) := by
        have e : g * D' * b * (c₂ * (p * (u + K * (a - 1)) + K * u * (1 - q)) - (1 - c₁ - c₃) * (u * (1 - q))) =
            u * (1 - q) * (c₂ * (p * (b + v - 1) * (u * b * g + (a - 1) * K')) - (b * g * (1 - c₁ - c₃) - c₂ * K') * D') := by
          rw [hD'] at hK' ⊢
          linear_combination (b * c₂ * (p * (a - 1) + u * (1 - q))) * hK'
        rw [e, hD']
        exact mul_pos (mul_pos u0 q') (sub_pos.2 (h2 D))
      exact pos_of_mul_pos_right this (mul_pos gD b0).le
    have H : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
    have e0 := Lex.ev (m₁ := -1) (Or.inl K0)
    have e1 := Lex.ev (m₁ := -(a * g * D')) (Or.inl A)
    have e2 := Lex.ev (m₁ := -(c₂ * (p * (a - 1) + u * (1 - q)))) (Or.inl B)
    obtain ⟨τ, τ0, e0, e1, e2⟩ := (H.and (e0.and (e1.and e2))).exists
    obtain ⟨k, hk⟩ : ∃ k, k = K - τ := ⟨_, rfl⟩
    have k0 : 0 < k := by linarith
    obtain ⟨x, hx⟩ : ∃ x, x * (u * (1 - q)) = p * (u + k * (a - 1)) := ⟨_, div_mul_cancel₀ _ (mul_pos u0 q').ne'⟩
    have U := mul_pos u0 q'
    have Dk : g * D' * k < u * (g * p * (v - 1) + K' * (1 - q)) := by
      have := mul_lt_mul_of_pos_left (show k < K by linarith) gD
      linarith
    refine ⟨x, k, ?_, ?_, k0, ?_, ?_, ?_⟩
    · have : u * p ≤ u * (x * (1 - q)) := by
        have := mul_nonneg (mul_nonneg p0.le k0.le) a'
        linarith
      exact le_of_mul_le_mul_left this u0
    · linarith
    · refine lt_of_mul_lt_mul_right ?_ (mul_pos g0 U).le
      have e := congrArg (a * (v - 1) * g * ·) hx
      have f : a * g * D' * (K - τ) = a * g * D' * k := by rw [hk]
      rw [hD'] at e1 f
      linarith
    · refine lt_of_mul_lt_mul_right ?_ U.le
      have e := congrArg ((v - 1) * g * ·) hx
      rw [hD'] at Dk
      linarith
    · refine lt_of_mul_lt_mul_right ?_ U.le
      have e := congrArg (c₂ * ·) hx
      rw [hk] at e ⊢
      linarith

theorem seven_points (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ) :
    (univ.image ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) =
      univ.image fun i => (LinearEquiv.refl ℝ ℝ³) (pt ⟨a, b, u, v, p, q, c₁, c₂, c₃⟩ P i) := by
  congr 1
  funext i
  fin_cases i <;> simp [pt, vec, Nums.e]

end MinimalityExtra.ThreeLarge

namespace MinimalityExtra

open MinimalityExtra.TiePair MinimalityExtra.TwoRowStar MinimalityExtra.TwoRowChain MinimalityExtra.ThreeLarge

/-! ## The statement about the points -/

/-- **Three large coefficients, first piece with three rows.** The six points are three points `I, J, K = P 0, P 1, P 2`, linearly
independent, and `X = a J + u K`, `Y = b I + v K`, `Z = p I + q J` with `a, u, v ≥ 1` and `b, p, q` between `0` and `1`, and the
  face
`I Y Z`. The tip is `T = c₁ I + c₂ J + c₃ K` with positive `c₁, c₂, c₃` and `c₁ + c₂ + c₃ < 1`. The solid is locally Rupert if the
  tip is
hidden in the view `X - Z` and one more inequality holds.

Why: the three views are one with the outline `I`, `K`, `X`, `Z`, and twice `X - Z`, with the outlines `J`, `K`, `Y`, `Z` and `J`,
  `K`, `Y`,
`X`. -/
theorem sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert :
  ∀ (P : Fin 3 → ℝ³) (a u b v p q c₁ c₂ c₃ : ℝ), LinearIndependent ℝ P →
    1 ≤ a → 1 ≤ u → 1 ≤ v → 0 < b → b < 1 → 0 < p → p < 1 → 0 < q → q < 1 → a * v * (1 - p) + u * q * (1 - b) < v * q →
    0 < c₁ → 0 < c₂ → 0 < c₃ → c₁ + c₂ + c₃ < 1 →
    p * (1 - c₂ - c₃) < c₁ * (a + u - q) →
    (1 - c₁ - c₂ - c₃) * (u * b * (1 - q) - p * (a - 1) * (v - 1)) < c₂ * (p * (a + u - 1) * (b + v - 1)) →
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, a • P 1 + u • P 2, b • P 0 + v • P 2, p • P 0 + q • P 1, c₁ • P 0 + c₂ • P 1 + c₃ • P 2]) := by
  intro P a u b v p q c₁ c₂ c₃ hP a1 u1 v1 b0 b1 p0 p1 q0 q1 IYZ c10 c20 c30 csum hT h
  rw [seven_points]
  exact rows_s (DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide))
    (base_of a1 v1 (by linarith) b0 b1 p0 p1 q0 IYZ c10 c20 c30 csum) a1 u1 v1 b1 p1 q1 IYZ hT h _

example (P : Fin 3 → ℝ³) (hP : LinearIndependent ℝ P) :
    IsLocallyRupert (Finset.univ.image
      ![P 0, P 1, P 2, (6/5 : ℝ) • P 1 + (21/10 : ℝ) • P 2, (1/2 : ℝ) • P 0 + (9/5 : ℝ) • P 2, (9/10 : ℝ) • P 0 + (2/5 : ℝ) • P 1,
      (1/2 : ℝ) • P 0 + (1/5 : ℝ) • P 1 + (1/5 : ℝ) • P 2]) :=
  sixVerticesAndATipWithThreeLargeFirstThreeRowPieceIsLocallyRupert P (6/5) (21/10) (1/2) (9/5) (9/10) (2/5) (1/2) (1/5) (1/5) hP
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MinimalityExtra
