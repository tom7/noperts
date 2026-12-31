module

public import MinimalityExtra.TricappedParallelFaceRows
public import MinimalityExtra.TricappedParallelFacePolynomials

/-!
# The seven inequalities of the parallel-face case contradict each other

Put `d = a - b` and `z = b + w`. The seven inequalities are linear in the six numbers `λ = -d·z`, `m = b·z - λ`,
`b₀ = |b|² - b·z`, `ζ = |z|² - b·z`, `Z = |d|² - λ`, `a₀ = -λ - d·b - (1 - s) b₀`, which describe the products of `d, b, z`.
Nonnegative combinations of them give in turn `λ > 0`, `m < m₁ λ`, `b₀ ≥ 0`, `Z ≥ 0` and `m ≥ (1 - s) b₀ + a₀`, and then a
linear inequality `g₀ λ + g₁ m ≤ 0`. It contradicts a lower and an upper bound `m₀ λ ≤ m < m₁ λ` at whose two ends
`g₀ + g₁ m / λ` is positive.

* `sevenRows_false`: the seven inequalities are contradictory when `a - b` and `b + w` are not zero.
-/

@[expose] public section

open scoped RealInnerProductSpace
open MinimalityExtra

namespace Minimality.ParallelFace

/-! ### General steps -/

/-- A linear form in `λ` and `m` that is positive at both ends of a range of `m / λ` is positive in that range. -/
theorem two_ends {lam m num den K n1 g0 g1 : ℝ} (lam0 : 0 < lam) (den0 : 0 < den) (K0 : 0 < K) (lo : num * lam ≤ den * m)
    (hi : m * K ≤ n1 * lam) (Q : g0 * lam + g1 * m ≤ 0) (e0 : 0 < g0 * den + g1 * num) (e1 : 0 < g0 * K + g1 * n1) : False := by
  rcases le_total 0 g1 with h | h
  · have := mul_nonneg h (sub_nonneg.2 lo)
    have := mul_pos e0 lam0
    have := mul_nonpos_of_nonneg_of_nonpos den0.le Q
    linarith
  · have := mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hi)
    have := mul_pos e1 lam0
    have := mul_nonpos_of_nonneg_of_nonpos K0.le Q
    linarith

/-- The two rows `E` and `F` combined so that `ζ` drops out. -/
theorem rowR {s u r q c j lam m b0 a0 ζ Z : ℝ} (s0 : 0 < s) (s1 : s < 1) (es : s = 1 - u) (r0 : 0 < r) (r1 : r < 1)
    (q0 : 0 < q) (q1 : q < 1) (ec : c = u + s * r) (ej : j = r + q - q * r)
    (E : 0 ≤ r * Z - s * q * lam + u * (q + r) * m + r * (s * q - u) * b0 - r * (1 + q) * a0 - s * j * ζ)
    (F : 0 ≤ r * Z - s * lam + u * (1 + r) * m - r * (u + s ^ 2 * r) * b0 - r * (1 - s * r) * a0 + c * ζ) :
    ∃ ρ κ η : ℝ, q ≤ ρ ∧ ρ ≤ 1 ∧ u ≤ κ ∧ 0 ≤ η ∧
      0 ≤ r * Z - s * ρ * lam + u * (ρ + r) * m - (r * u ^ 2 + η) * b0 - r * κ * a0 := by
  have u0 : 0 < u := by linarith
  have c0 : 0 < c := by rw [ec]; positivity
  have j0 : 0 < j := by
    have := mul_pos q0 (sub_pos.2 r1)
    rw [ej]; linarith
  have n0 : 0 < c + s * j := by positivity
  obtain ⟨d, hd, d0⟩ : ∃ d : ℝ, d * (c + s * j) = 1 ∧ 0 < d := ⟨(c + s * j)⁻¹, inv_mul_cancel₀ n0.ne', inv_pos.2 n0⟩
  have sr : u ≤ 1 - s * r := by
    have := mul_nonneg s0.le (sub_nonneg.2 r1.le)
    linarith
  refine ⟨d * (q * c + s * j), d * (c * (1 + q) + s * j * (1 - s * r)), d * (r * s * c ^ 2 * (1 - q)), ?_, ?_, ?_, ?_, ?_⟩
  · have := mul_nonneg d0.le (mul_nonneg (mul_nonneg s0.le j0.le) (sub_nonneg.2 q1.le))
    linear_combination this - q * hd
  · have := mul_nonneg d0.le (mul_nonneg c0.le (sub_nonneg.2 q1.le))
    linear_combination this + hd
  · have h1 := mul_nonneg d0.le (mul_nonneg c0.le (show 0 ≤ 1 + q - u by linarith))
    have h2 := mul_nonneg d0.le (mul_nonneg (mul_nonneg s0.le j0.le) (sub_nonneg.2 sr))
    linear_combination h1 + h2 - u * hd
  · have := sub_pos.2 q1
    positivity
  · have h := mul_nonneg d0.le (add_nonneg (mul_nonneg c0.le E) (mul_nonneg (mul_pos s0 j0).le F))
    refine h.trans_eq ?_
    subst ec ej
    have : u = 1 - s := by linarith
    subst this
    linear_combination (r * Z - r * (1 - s) ^ 2 * b0 + (1 - s) * r * m) * hd

/-- The number `Z` is nonnegative. -/
theorem rowZ {s u r q c W N P lam m Z ρ : ℝ} (s0 : 0 < s) (es : s = 1 - u) (u0 : 0 < u) (r0 : 0 < r) (r1 : r < 1)
    (q0 : 0 < q) (ec : c = u + s * r) (W0 : 0 < W) (N0 : 0 < N) (hW : W * (1 + q) ≤ N) (uq : u < q)
    (hP : P * (1 + u) ≤ s * N) (qρ : q ≤ ρ) (ρ1 : ρ ≤ 1) (lam0 : 0 ≤ lam)
    (R : 0 ≤ r * Z - s * ρ * lam + u * (ρ + r) * m)
    (S : 0 ≤ W * r * Z - (s * W - c * P) * lam - (c * N - W * u * (1 + r)) * m) : 0 ≤ Z := by
  have c0 : 0 < c := by rw [ec]; positivity
  have ρ0 : 0 < ρ := q0.trans_le qρ
  have l0 : 0 < c * N - W * u * (1 + r) := by
    have cu : u * (1 + r) < c * (1 + u) := by
      have : 0 < u ^ 2 + r * (1 - u - u ^ 2) := by
        have a := mul_pos (sub_pos.2 r1) (mul_pos u0 u0)
        have b := mul_pos r0 (show 0 < 1 - u by linarith)
        linear_combination a + b
      subst ec es; linear_combination this
    have h1 := mul_le_mul_of_nonneg_left hW c0.le
    have h2 := mul_lt_mul_of_pos_left (show 1 + u < 1 + q by linarith) (mul_pos c0 W0)
    have h3 := mul_lt_mul_of_pos_left cu W0
    linarith
  have L1 : 0 < u * (ρ + r) := by positivity
  have key : 0 < (c * N - W * u * (1 + r)) * (s * ρ) + u * (ρ + r) * (s * W - c * P) := by
    have h1 : 0 ≤ W * s * u * r * (1 - ρ) := by
      have := sub_nonneg.2 ρ1
      positivity
    have h2 : 0 < N * s * ρ - P * u * (ρ + r) := by
      have d : 0 < ρ * (1 + u) - u * (ρ + r) := by
        have := mul_lt_mul_of_pos_left (show r < 1 from r1) u0
        linarith
      rcases le_or_gt P 0 with h | h
      · have := mul_nonpos_of_nonpos_of_nonneg h L1.le
        have := mul_pos (mul_pos N0 s0) ρ0
        linarith
      · have := mul_le_mul_of_nonneg_right hP ρ0.le
        have := mul_pos h d
        linarith
    have := mul_pos c0 h2
    have e : (c * N - W * u * (1 + r)) * (s * ρ) + u * (ρ + r) * (s * W - c * P) =
        W * s * u * r * (1 - ρ) + c * (N * s * ρ - P * u * (ρ + r)) := by
      rw [es]; ring
    linarith
  have h := add_nonneg (mul_nonneg l0.le R) (mul_nonneg L1.le S)
  have h' : 0 ≤ Z * (r * (c * N - W * u * (1 + r) + u * (ρ + r) * W)) := by
    have := mul_nonneg key.le lam0
    linear_combination h + this
  exact nonneg_of_mul_nonneg_left h' (mul_pos r0 (add_pos l0 (mul_pos L1 W0)))

/-- The upper end: the sign of the linear form at `m = m₁ λ`, where `D = m₁ + 1`. -/
theorem upperEnd {u v q r y D fb : ℝ} (u0 : 0 < u) (uq : u < q) (r0 : 0 < r) (r1 : r < 1) (y1 : y ≤ 1)
    (D0 : 0 < D) (Du : D * u < 1) (vD : v * D < 1) (fb0 : 0 ≤ fb) :
    0 < (q - u) * (1 - r * y + u * r - r * (2 * u - 1) * D) + fb * (1 - v * D) := by
  have h1 : 0 < 1 - r * y := by
    have := mul_le_mul_of_nonneg_left y1 r0.le
    linarith
  have h2 : 0 < 1 - r * y + u * r - r * (2 * u - 1) * D := by
    rcases le_total (2 * u) 1 with h | h
    · have := mul_nonneg (mul_nonneg r0.le (sub_nonneg.2 h)) D0.le
      have := mul_pos u0 r0
      linarith
    · have k : (2 * u - 1) * D ≤ u := by
        refine le_of_mul_le_mul_right ?_ u0
        have := mul_le_mul_of_nonneg_left Du.le (sub_nonneg.2 h)
        have := mul_self_nonneg (1 - u)
        linarith
      have := mul_le_mul_of_nonneg_left k r0.le
      linarith
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 uq) h2) (mul_nonneg fb0 (sub_nonneg.2 vD.le))

/-! ### The elimination -/

/-- The seven inequalities written with the six numbers contradict each other. -/
theorem noSixNumbers (s t h p q r x k lam m b0 a0 ζ Z : ℝ) (Rg : Ranges s t h p q r) (hx : x * h = t) (hk : k = p + min q x)
    (A : 0 ≤ a0) (B : 0 ≤ -(1 - h) * Z + h * (m - (1 - s) * b0 - a0))
    (E : 0 ≤ r * Z - s * q * lam + (1 - s) * (q + r) * m + r * (s * q - (1 - s)) * b0 - r * (1 + q) * a0 -
      s * (r + q - q * r) * ζ)
    (F : 0 ≤ r * Z - s * lam + (1 - s) * (1 + r) * m - r * (1 - s + s ^ 2 * r) * b0 - r * (1 - s * r) * a0 + (1 - s + s * r) * ζ)
    (G : 0 ≤ -Z + x * lam + t * (1 - s) * b0 + t * a0)
    (C : 0 ≤ (q - (1 - s)) * b0 + (1 - p) * m - p * lam - a0)
    (H : 0 ≤ ((1 + x) * p - k * x) * lam - ((1 + x) * (1 - p + k)) * m -
      ((1 + x) * (1 - p + k) - (q * (1 + x) + k * t)) * ζ)
    (X : 0 < Z + lam) (J : 0 < ζ + lam + m) : False := by
  obtain ⟨s0, sp, p1, t0, tq, q1, h0, hr, r1, st⟩ := Rg
  obtain ⟨u, es⟩ : ∃ u : ℝ, s = 1 - u := ⟨1 - s, by ring⟩
  obtain ⟨v, ep⟩ : ∃ v : ℝ, p = 1 - v := ⟨1 - p, by ring⟩
  obtain ⟨c, ec⟩ : ∃ c : ℝ, c = u + s * r := ⟨_, rfl⟩
  have eu : 1 - s = u := by linarith
  have ev : 1 - p = v := by linarith
  rw [eu] at B E F G C
  rw [ev] at H C
  rw [← ec] at F
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have vu : v < u := by linarith
  have ut : u ≤ t := by linarith
  have uq : u < q := ut.trans_lt tq
  have q0 : 0 < q := t0.trans tq
  have r0 : 0 < r := h0.trans hr
  have h1 : h < 1 := hr.trans r1
  have s1 : s < 1 := sp.trans p1
  have tx : t < x := by
    have x0 : 0 < x := pos_of_mul_pos_left (hx ▸ t0) h0.le
    have := mul_lt_mul_of_pos_left h1 x0
    linarith
  have x0 : 0 < x := t0.trans tx
  have k0 : 0 < k := by
    have := lt_min q0 x0
    linarith
  -- the signs of `K`, `W`, `M - K`, `N`
  obtain ⟨K, eK⟩ : ∃ K : ℝ, K = q * (1 + x) + k * t := ⟨_, rfl⟩
  obtain ⟨N, eN⟩ : ∃ N : ℝ, N = (1 + x) * (v + k) := ⟨_, rfl⟩
  obtain ⟨W, eW⟩ : ∃ W : ℝ, W = N - K := ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = 1 + x + k := ⟨_, rfl⟩
  obtain ⟨P, eP⟩ : ∃ P : ℝ, P = M - N := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [eK]; positivity
  have N0 : 0 < N := by rw [eN]; positivity
  have Kq : q * (1 + x) ≤ K := by
    have := mul_pos k0 t0
    linarith
  have shape : (x ≤ q ∧ k = p + x ∧ N = (1 + x) * (1 + x) ∧ P = p - x * x) ∨
      (q ≤ x ∧ k = p + q ∧ N = (1 + x) * (1 + q) ∧ P = p - q * x) := by
    rcases le_total x q with h | h
    · have ek : k = p + x := by rw [hk, min_eq_right h]
      have eN' : N = (1 + x) * (1 + x) := by rw [eN, ek, ep]; ring
      exact Or.inl ⟨h, ek, eN', by rw [eP, eM, eN', ek]; ring⟩
    · have ek : k = p + q := by rw [hk, min_eq_left h]
      have eN' : N = (1 + x) * (1 + q) := by rw [eN, ek, ep]; ring
      exact Or.inr ⟨h, ek, eN', by rw [eP, eM, eN', ek]; ring⟩
  have hNW : W * (1 + q) ≤ N ∧ 0 < W ∧ P * (1 + u) ≤ s * N := by
    have x1 : (0:ℝ) < 1 + x := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have : q * N ≤ K * (1 + q) := by
        have h2 := mul_le_mul_of_nonneg_right Kq (show 0 ≤ 1 + q by linarith)
        rcases shape with ⟨h, -, e, -⟩ | ⟨-, -, e, -⟩
        · have := mul_le_mul_of_nonneg_left (show 1 + x ≤ 1 + q by linarith) (mul_pos q0 x1).le
          rw [e]; linarith
        · rw [e]; linarith
      rw [eW]; linarith
    · rw [eW]
      rcases shape with ⟨h, ek, e, -⟩ | ⟨h, ek, e, -⟩
      · have h2 := mul_nonneg x1.le (show 0 ≤ x - t by linarith)
        have h3 := mul_nonneg x1.le (show 0 ≤ 1 - q by linarith)
        have h4 := mul_pos (show 0 < 1 - p by linarith) t0
        rw [e, eK, ek]; linarith
      · have h2 := mul_lt_mul_of_pos_right (show p + q < 2 by linarith) t0
        rw [e, eK, ek]; linarith
    · have h2 : P * (1 + x) ≤ N * (1 - x) ∧ x ≤ q ∨ P * (1 + q) ≤ N * (1 - q) ∧ q ≤ x := by
        rcases shape with ⟨h, -, e, e'⟩ | ⟨h, -, e, e'⟩
        · refine Or.inl ⟨?_, h⟩
          have := mul_le_mul_of_nonneg_right (show p - x * x ≤ (1 - x) * (1 + x) by linarith) x1.le
          rw [e, e']; linarith
        · refine Or.inr ⟨?_, h⟩
          have := mul_le_mul_of_nonneg_right (show p - q * x ≤ (1 - q) * (1 + x) by linarith) (show 0 ≤ 1 + q by linarith)
          rw [e, e']; linarith
      have key : ∀ y : ℝ, 0 ≤ y → u ≤ y → P * (1 + y) ≤ N * (1 - y) → P * (1 + u) ≤ s * N := by
        intro y y0 uy k
        have su : 0 ≤ s * N := (mul_pos s0 N0).le
        rcases le_total P 0 with h | h
        · exact (mul_nonpos_of_nonpos_of_nonneg h (by linarith)).trans su
        · refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 1 + y by linarith)
          have a := mul_le_mul_of_nonneg_right k (show 0 ≤ 1 + u by linarith)
          have b : (1 - y) * (1 + u) ≤ s * (1 + y) := by rw [es]; linarith
          have := mul_le_mul_of_nonneg_left b N0.le
          linarith
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact key x x0.le (by linarith) h
      · exact key q q0.le uq.le h
  obtain ⟨hW, W0, hP⟩ := hNW
  have MK : 0 < M - K := by
    have h2 := mul_pos (show 0 < 1 - q by linarith) (show 0 < 1 + x by linarith)
    have h3 := mul_nonneg k0.le (show 0 ≤ 1 - t by linarith)
    rw [eM, eK]; linarith
  have KtM : t * M < K := by
    have := mul_pos (sub_pos.2 tq) (show 0 < 1 + x by linarith)
    rw [eM, eK]; linarith
  have eH : (1 + x) * p - k * x = P := by rw [eP, eM, eN, ep]; ring
  rw [eH, ← eN, ← eK, ← eW] at H
  -- `λ` and the upper bound of `m`
  have U : 0 < (M - K) * lam - K * m := by
    have := add_pos_of_nonneg_of_pos H (mul_pos W0 J)
    refine this.trans_eq ?_
    rw [eP, eW]; ring
  have lam0 : 0 < lam := by
    have B' : 0 < (1 - h) * lam + h * (m - u * b0 - a0) := by
      have := add_pos_of_nonneg_of_pos B (mul_pos (sub_pos.2 h1) X)
      linear_combination this
    have G' : 0 < (1 + x) * lam + t * u * b0 + t * a0 := by
      have := add_pos_of_nonneg_of_pos G X
      linear_combination this
    have S : 0 < ((1 - h) * t * K + (1 + x) * h * K + (M - K) * h * t) * lam := by
      have h2 := add_pos (add_pos (mul_pos (mul_pos t0 K0) B') (mul_pos (mul_pos h0 K0) G')) (mul_pos (mul_pos h0 t0) U)
      linear_combination h2
    refine pos_of_mul_pos_right S ?_
    have h2 := mul_pos (mul_pos (sub_pos.2 h1) t0) K0
    have h3 := mul_pos (mul_pos (show 0 < 1 + x by linarith) h0) K0
    have h4 := mul_pos (mul_pos MK h0) t0
    linarith
  have vM : v * M < K := by
    have := mul_le_mul_of_nonneg_right (vu.le.trans ut) (show 0 ≤ M by linarith)
    linarith
  have qu : 0 < q - u := sub_pos.2 uq
  have b00 : 0 ≤ b0 := by
    have h2 := add_nonneg (add_nonneg (mul_nonneg K0.le (add_nonneg C A)) (mul_nonneg v0.le U.le))
      (mul_nonneg (sub_nonneg.2 vM.le) lam0.le)
    have h3 : 0 ≤ b0 * (K * (q - u)) := by
      refine h2.trans_eq ?_
      rw [ep]; ring
    exact nonneg_of_mul_nonneg_left h3 (mul_pos K0 qu)
  -- `Z` and the first lower bound of `m`
  obtain ⟨ρ, κ, η, qρ, ρ1, uκ, η0, R0⟩ := rowR (u := u) (c := c) (j := r + q - q * r) (lam := lam) (m := m) (b0 := b0) (a0 := a0)
    (ζ := ζ) (Z := Z) s0 s1 es r0 r1 q0 q1 ec rfl E F
  have c0 : 0 < c := by rw [ec]; positivity
  have Z0 : 0 ≤ Z := by
    refine rowZ (s := s) (u := u) (r := r) (q := q) (c := c) (W := W) (N := N) (P := P) (lam := lam) (m := m) (ρ := ρ) s0 es u0
      r0 r1 q0 ec W0 N0 hW uq hP qρ ρ1 lam0.le ?_ ?_
    · have h2 := mul_nonneg (add_nonneg (mul_nonneg r0.le (sq_nonneg u)) η0) b00
      have h3 := mul_nonneg (mul_nonneg r0.le (u0.le.trans uκ)) A
      linarith
    · have su : 0 ≤ u + s ^ 2 * r := by positivity
      have sr : 0 ≤ 1 - s * r := by
        have := mul_lt_mul'' s1 r1 s0.le r0.le
        linarith
      have h2 := add_nonneg (add_nonneg (add_nonneg (mul_nonneg W0.le F) (mul_nonneg c0.le H))
        (mul_nonneg (mul_nonneg (mul_nonneg W0.le r0.le) su) b00)) (mul_nonneg (mul_nonneg (mul_nonneg W0.le r0.le) sr) A)
      refine h2.trans_eq ?_
      ring
  have V : 0 ≤ m - u * b0 - a0 := by
    have := add_nonneg B (mul_nonneg (sub_nonneg.2 h1.le) Z0)
    exact nonneg_of_mul_nonneg_right (show 0 ≤ h * (m - u * b0 - a0) by linear_combination this) h0
  have m0 : 0 ≤ m := by
    have := mul_nonneg u0.le b00
    linarith
  -- the upper end
  have DK : M / K * K = M := div_mul_cancel₀ M K0.ne'
  have D0 : 0 < M / K := div_pos (by linarith) K0
  have Du : M / K * u < 1 := by
    have h2 := mul_le_mul_of_nonneg_right ut (show 0 ≤ M by linarith)
    have : u * M / K < 1 := (div_lt_one K0).2 (by linarith)
    calc M / K * u = u * M / K := by ring
      _ < 1 := this
  have vD : v * (M / K) < 1 := by
    rw [← mul_div_assoc, div_lt_one K0]; exact vM
  -- it remains to find a row combination and a lower bound
  have finish : ∀ g0 g1 num den y fb : ℝ, 0 < den → num * lam ≤ den * m → g0 * lam + g1 * m ≤ 0 → 0 < g0 * den + g1 * num →
      y ≤ 1 → 0 ≤ fb →
      g0 * K + g1 * (M - K) =
        W * K * ((q - u) * (1 - r * y + u * r - r * (2 * u - 1) * (M / K)) + fb * (1 - v * (M / K))) → False := by
    intro g0 g1 num den y fb den0 lo Q e0 y1 fb0 e1
    refine two_ends (m := m) lam0 den0 K0 lo (show m * K ≤ (M - K) * lam by linarith) Q e0 ?_
    rw [e1]
    exact mul_pos (mul_pos W0 K0) (upperEnd u0 uq r0 r1 y1 D0 Du vD fb0)
  have su : 0 ≤ u + s ^ 2 * r := by positivity
  -- the combination with the row `G`, for `t ≤ h`
  have caseG : x ≤ 1 → ∀ num den : ℝ, 0 < den → num * lam ≤ den * m →
      0 < (W * (s - r * x) - c * P) * den + (c * N - W * u * (1 + r)) * num +
        r * W * (u * (1 - t) + s * s * r) * (p * den - v * num) / (q - u) → False := by
    intro x1 num den den0 lo pos
    obtain ⟨f0, ef0⟩ : ∃ f0 : ℝ, f0 = W * (s - r * x) - c * P := ⟨_, rfl⟩
    obtain ⟨fm, efm⟩ : ∃ fm : ℝ, fm = c * N - W * u * (1 + r) := ⟨_, rfl⟩
    obtain ⟨fb, efb⟩ : ∃ fb : ℝ, fb = r * W * (u * (1 - t) + s * s * r) := ⟨_, rfl⟩
    rw [← ef0, ← efm, ← efb] at pos
    have t1 : 0 ≤ 1 - t := by linarith
    have fb0 : 0 ≤ fb := by rw [efb]; positivity
    refine finish ((q - u) * f0 + fb * p) ((q - u) * fm - fb * v) num den x (r * (u * (1 - t) + s * s * r)) den0 lo ?_ ?_ x1
      (by positivity) ?_
    · have fa : 0 ≤ r * W * (q * (1 - t) + s * r * (1 - q)) := by
        have := sub_pos.2 q1
        positivity
      have h2 := add_nonneg (add_nonneg
        (mul_nonneg qu.le (add_nonneg (mul_nonneg W0.le (add_nonneg F (mul_nonneg r0.le G))) (mul_nonneg c0.le H)))
        (mul_nonneg fb0 C)) (mul_nonneg fa A)
      refine nonpos_of_neg_nonneg (h2.trans_eq ?_)
      rw [ef0, efm, efb, ec, es, ep]; ring
    · have e : ((q - u) * f0 + fb * p) * den + ((q - u) * fm - fb * v) * num =
          (q - u) * (f0 * den + fm * num + fb * (p * den - v * num) / (q - u)) := by
        have := qu.ne'
        field_simp
        ring
      rw [e]; exact mul_pos qu pos
    · generalize eD : M / K = D
      rw [eD] at DK
      rw [ef0, efm, efb, eW, show P = M - N from eP, ← DK, ec, es, ep]; ring
  rcases le_or_gt x 1 with x1 | x1
  swap
  · -- `h < t`: the combination with the row `B`, at `m₀ = 0`
    have ht : h < t := by
      have := mul_lt_mul_of_pos_right x1 h0
      linarith
    have qx : q ≤ x := by linarith
    obtain ⟨h2, ek, eN', eP'⟩ | ⟨-, ek, eN', eP'⟩ := shape
    · exfalso; linarith
    obtain ⟨n, en⟩ : ∃ n : ℝ, n = 1 - h := ⟨_, rfl⟩
    rw [← en] at B
    have n0 : 0 < n := by linarith
    obtain ⟨i, hi, i0⟩ : ∃ i : ℝ, i * n = 1 ∧ 0 < i := ⟨n⁻¹, inv_mul_cancel₀ n0.ne', inv_pos.2 n0⟩
    obtain ⟨f0, ef0⟩ : ∃ f0 : ℝ, f0 = W * s - c * P := ⟨_, rfl⟩
    obtain ⟨fm, efm⟩ : ∃ fm : ℝ, fm = c * N - W * (u * (1 + r) + r * h * i) := ⟨_, rfl⟩
    obtain ⟨fb, efb⟩ : ∃ fb : ℝ, fb = r * W * (u * i + s * s * r) := ⟨_, rfl⟩
    have fb0 : 0 ≤ fb := by rw [efb]; positivity
    have pos : 0 < (q - u) * f0 + fb * p := by
      have c1 : 0 < 1 - c := by
        have := mul_pos s0 (sub_pos.2 r1)
        rw [ec]; linarith
      have g : 0 < W * s - c * P + r * W * u * i := by
        rcases le_total (1 / 2) h with hh | hh
        · have PW : P ≤ W := by
            have := mul_nonneg x0.le (show 0 ≤ 1 + q by linarith)
            have := mul_le_mul_of_nonneg_left tq.le k0.le
            have := mul_le_mul_of_nonneg_left (show t ≤ x by linarith) k0.le
            have h2 : k * t ≤ x * (1 + q) := by
              have := mul_le_mul_of_nonneg_right (show k ≤ 1 + q by linarith) t0.le
              have := mul_le_mul_of_nonneg_left (show t ≤ x by linarith) (show 0 ≤ 1 + q by linarith)
              linarith
            rw [eW, eP, eM, eK]; linarith
          have ri : 1 ≤ r * i := by
            have := mul_le_mul_of_nonneg_right (show n ≤ r by linarith) i0.le
            linarith
          have h2 := mul_le_mul_of_nonneg_left PW c0.le
          have h3 := mul_le_mul_of_nonneg_right ri (mul_pos W0 u0).le
          have h4 := mul_pos W0 c1
          have e : 1 - c = s - c + u := by rw [es]; ring
          rw [e] at h4
          linarith
        · have PW : P ≤ (1 - t) * W := by
            have b : 0 ≤ 1 + q - h - t - k * h * (1 - t) := by
              have := mul_le_mul_of_nonneg_right (mul_le_mul (show k ≤ 1 + q by linarith) hh h0.le (by linarith))
                (show 0 ≤ 1 - t by linarith)
              have := mul_nonneg q0.le t0.le
              linarith
            have h2 : 0 ≤ h * ((1 - t) * W - P) := by
              have := add_nonneg (mul_pos v0 h0).le (mul_nonneg t0.le b)
              refine this.trans_eq ?_
              have eW' : W = 1 + x - k * t := by rw [eW, eN', eK, ek]; ring
              rw [eW', eP', ← hx, ek, ep]; ring
            have := nonneg_of_mul_nonneg_right h2 h0
            linarith
          have h2 := mul_le_mul_of_nonneg_left PW c0.le
          have h3 := mul_pos (mul_pos W0 (show 0 < 1 - t by linarith)) c1
          have h4 := mul_le_mul_of_nonneg_left (show 1 - t ≤ s by linarith) W0.le
          have h5 : 0 ≤ r * W * u * i := by positivity
          linarith
      have h2 := mul_pos qu g
      have h3 := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg r0.le W0.le) u0.le) i0.le) (show 0 ≤ p - (q - u) by linarith)
      have h4 : 0 ≤ r * W * (s * s * r) * p := by
        have : 0 ≤ p := by linarith
        positivity
      rw [ef0, efb]; linarith
    refine finish ((q - u) * f0 + fb * p) ((q - u) * fm - fb * v) 0 1 (h * (M / K - 1) * i) (r * (u * i + s * s * r)) one_pos
      (by linarith) ?_ (by linarith) ?_ (by positivity) ?_
    · have fa : 0 ≤ r * W * (1 - s * r + h * i) := by
        have : 0 ≤ 1 - s * r := by
          have := mul_lt_mul'' s1 r1 s0.le r0.le
          linarith
        positivity
      have h2 := add_nonneg (add_nonneg
        (mul_nonneg qu.le (add_nonneg (mul_nonneg W0.le (add_nonneg F (mul_nonneg (mul_nonneg r0.le i0.le) B)))
          (mul_nonneg c0.le H)))
        (mul_nonneg fb0 C)) (mul_nonneg (add_nonneg (mul_nonneg qu.le fa) fb0) A)
      refine nonpos_of_neg_nonneg (h2.trans_eq ?_)
      rw [ef0, efm, efb, ec, es, ep]
      have eh : h = 1 - n := by linarith
      rw [eh]
      linear_combination ((q - u) * W * r * (u * b0 - Z)) * hi
    · have hm : h * (M / K - 1) < n := by
        have a : M / K * t < 1 := by
          have : t * M / K < 1 := (div_lt_one K0).2 KtM
          calc M / K * t = t * M / K := by ring
            _ < 1 := this
        have b : h * (M / K - 1) * t < n * t := by
          have := mul_lt_mul_of_pos_left a h0
          rw [en]; linarith
        exact lt_of_mul_lt_mul_right b t0.le
      have := mul_lt_mul_of_pos_right hm i0
      linarith
    · generalize eD : M / K = D
      rw [eD] at DK
      rw [ef0, efm, efb, eW, show P = M - N from eP, ← DK, ec, es, ep]; ring
  have r1' : r < 1 := r1
  rcases lt_or_ge x q with xq | qx
  · -- `x < q`
    obtain ⟨-, ek, eN', eP'⟩ | ⟨h2, -⟩ := shape
    swap
    · linarith
    have h2 : 0 ≤ -(s * q - r * x) * lam + (u + r * t) * m := by
      have a := add_nonneg (add_nonneg (add_nonneg (add_nonneg R0 (mul_nonneg r0.le G))
        (mul_nonneg (mul_nonneg r0.le (sub_nonneg.2 ut)) V)) (mul_nonneg η0 b00)) (mul_nonneg (mul_nonneg r0.le (sub_nonneg.2 uκ)) A)
      have b := mul_nonneg (mul_nonneg s0.le (sub_nonneg.2 qρ)) lam0.le
      have d := mul_nonneg (mul_nonneg u0.le (sub_nonneg.2 ρ1)) m0
      linear_combination a + b + d
    obtain ⟨l, el⟩ : ∃ l : ℝ, l = 1 + x + (1 - q) := ⟨_, rfl⟩
    have l0 : 0 < l := by linarith
    obtain ⟨A2, eA⟩ : ∃ A2 : ℝ, A2 = s * q * 1 - x * 1 * r + (s * q * 1 - x * 1 * r) := ⟨_, rfl⟩
    obtain ⟨B2, eB⟩ : ∃ B2 : ℝ, B2 = 1 * (u * 1 + t * r + (u * 1 + t * r) + l * r) := ⟨_, rfl⟩
    obtain ⟨C2, eC⟩ : ∃ C2 : ℝ, C2 = u * l * r := ⟨_, rfl⟩
    have C0 : 0 ≤ C2 := by rw [eC]; positivity
    have B0 : 0 < B2 := by rw [eB]; have := l0; positivity
    have R3 : 0 ≤ -A2 * lam + B2 * m - C2 * b0 := by
      have a := mul_nonneg (mul_nonneg r0.le l0.le) (add_nonneg V A)
      rw [eA, eB, eC]; linear_combination 2 * h2 + a
    have den0 : 0 < B2 * (q - u) + C2 * v := add_pos_of_pos_of_nonneg (mul_pos B0 qu) (mul_nonneg C0 v0.le)
    have lo : (A2 * (q - u) + C2 * p) * lam ≤ (B2 * (q - u) + C2 * v) * m := by
      have a := add_nonneg (mul_nonneg qu.le R3) (mul_nonneg C0 (add_nonneg C A))
      rw [← sub_nonneg]
      refine a.trans_eq ?_
      ring
    refine caseG (by linarith) _ _ den0 lo ?_
    have N' := mainBody_pos (u := u) (v := v) (t := t) (x := x) (q := q) (p := p) (s := s) (r := r) (c := c) v0 vu.le ut tx.le
      xq.le q1.le r0 r1' ep es ec
    have eW' : W = (1 + x) * (1 + x - q) - (p + x) * t := by rw [eW, eN', eK, ek]; ring
    refine N'.trans_eq ?_
    simp only [mainBody]
    rw [← el, ← eA, ← eB, ← eC, ← eW', show p * 1 - x * x = P by rw [eP']; ring, ← eN']
    have := qu.ne'
    field_simp
    ring
  · -- `q ≤ x` and `t ≤ h`
    have qshape : k = p + q ∧ N = (1 + x) * (1 + q) ∧ P = p - q * x := by
      obtain ⟨h2, ek, eN', eP'⟩ | ⟨-, ek, eN', eP'⟩ := shape
      · have e : x = q := le_antisymm h2 qx
        exact ⟨by rw [ek, e], by rw [eN', e], by rw [eP', e]⟩
      · exact ⟨ek, eN', eP'⟩
    obtain ⟨ek, eN', eP'⟩ := qshape
    have up : u * p < q := by
      have := mul_lt_mul_of_pos_left p1 u0
      linarith [show 0 < p by linarith]
    obtain ⟨L2, eL⟩ : ∃ L2 : ℝ, L2 = q * 1 - u * p := ⟨_, rfl⟩
    have L0 : 0 < L2 := by linarith
    have lo : u * p * lam ≤ L2 * m := by
      have a := add_nonneg (mul_nonneg qu.le (add_nonneg V A)) (mul_nonneg u0.le (add_nonneg C A))
      rw [← sub_nonneg]
      refine a.trans_eq ?_
      rw [eL, ep]; ring
    refine caseG x1 _ _ L0 lo ?_
    have ends : ∀ y, y = q ∨ y = 1 → 0 < endBody 1 1 u t q p s r c y := fun y hy =>
      endBody_pos (v := v) v0 vu.le ut tq.le q1.le r0.le r1' ep es ec hy
    have mid : 0 < endBody 1 1 u t q p s r c x := by
      have e : (1 - q) * endBody 1 1 u t q p s r c x = (1 - x) * endBody 1 1 u t q p s r c q +
          (x - q) * endBody 1 1 u t q p s r c 1 + (1 - q) * r * (q - u * p) * (x - q) * (1 - x) := by
        simp only [endBody]; ring
      have q1' : 0 < 1 - q := by linarith
      have a : 0 ≤ (1 - q) * r * (q - u * p) * (x - q) * (1 - x) := by
        have := sub_nonneg.2 qx
        have := sub_nonneg.2 x1
        have := sub_pos.2 up
        positivity
      have b : 0 < (1 - x) * endBody 1 1 u t q p s r c q + (x - q) * endBody 1 1 u t q p s r c 1 := by
        rcases x1.lt_or_eq with h | h
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (ends q (Or.inl rfl)))
            (mul_nonneg (sub_nonneg.2 qx) (ends 1 (Or.inr rfl)).le)
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 x1) (ends q (Or.inl rfl)).le)
            (mul_pos (by linarith) (ends 1 (Or.inr rfl)))
      exact pos_of_mul_pos_right (e ▸ add_pos_of_pos_of_nonneg b a) q1'.le
    have eW' : W = 1 * (1 + x) - (p + q) * t := by rw [eW, eN', eK, ek]; ring
    have eM' : M = 1 + x + (p + q) := by rw [eM, ek]
    refine mid.trans_eq ?_
    simp only [endBody]
    rw [← eW', ← eM', ← show P = p * 1 - x * q by rw [eP']; ring, ← eL]
    have eN3 : N = M * 1 - P := by linarith
    have := qu.ne'
    field_simp
    rw [eN3, eL, ep]; ring

/-! ### The seven inequalities -/

/-- The seven inequalities contradict each other already when `a - b` and `b + w` are not zero. -/
theorem sevenRows_false {s t h p q r : ℝ} (Rg : Ranges s t h p q r) {a b w : ℝ³} (d0 : a - b ≠ 0) (z0 : b + w ≠ 0)
    (S : SevenRows s t h p q r (p + min q (t / h)) a b w) : False := by
  have h0 := Rg.h0
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x * h = t := ⟨t / h, div_mul_cancel₀ t h0.ne'⟩
  have ex : t / h = x := by rw [← hx, mul_div_cancel_right₀ x h0.ne']
  -- the six numbers
  obtain ⟨lam, el⟩ : ∃ y : ℝ, y = -⟪a - b, b + w⟫ := ⟨_, rfl⟩
  obtain ⟨m, em⟩ : ∃ y : ℝ, y = ⟪b, b + w⟫ - lam := ⟨_, rfl⟩
  obtain ⟨b0, eb⟩ : ∃ y : ℝ, y = ⟪b, b⟫ - ⟪b, b + w⟫ := ⟨_, rfl⟩
  obtain ⟨ζ, ez⟩ : ∃ y : ℝ, y = ⟪b + w, b + w⟫ - ⟪b, b + w⟫ := ⟨_, rfl⟩
  obtain ⟨Z, eZ⟩ : ∃ y : ℝ, y = ⟪a - b, a - b⟫ - lam := ⟨_, rfl⟩
  obtain ⟨a0, ea⟩ : ∃ y : ℝ, y = -lam - ⟪a - b, b⟫ - (1 - s) * b0 := ⟨_, rfl⟩
  have X : 0 < Z + lam := by
    have := real_inner_self_pos.2 d0
    linarith
  have J : 0 < ζ + lam + m := by
    have := real_inner_self_pos.2 z0
    linarith
  obtain ⟨A, B, E, F, G, C, H⟩ := S
  rw [ex] at H
  refine noSixNumbers s t h p q r x _ lam m b0 a0 ζ Z Rg hx rfl ?A ?B ?E ?F ?G ?C ?H X J
  all_goals
    subst ea ez eZ eb em el
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_neg_right, real_inner_comm a b, real_inner_comm a w, real_inner_comm b w] at A B E F G C H ⊢
  case A => linear_combination A
  case B => linear_combination B
  case E => linear_combination E
  case F => linear_combination F
  case G =>
    refine nonneg_of_mul_nonneg_right (a := h) ?_ h0
    rw [← hx] at G ⊢
    linear_combination G
  case C => linear_combination C
  case H =>
    refine nonneg_of_mul_nonneg_right (a := h) ?_ h0
    rw [← hx] at H ⊢
    linear_combination H

end Minimality.ParallelFace
