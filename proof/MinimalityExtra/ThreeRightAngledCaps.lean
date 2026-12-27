module

public import MinimalityExtra.OuterFaceOrder

/-!
# A tetrahedron with three right-angled caps

Proof of `TetrahedraWithThreeRightAngledCapsAreLocallyRupert`. The notation is that of `MinimalityExtra.TricappedInterval`: The hub is `0`, the base is `ijk`, the caps `p`, `q`, `r` are opposite
to `i`, `j`, `k`.

* `algebra`: Two inequalities for the lengths that contradict each other.
* `end_view`: The view `r₀`, in which the hub, `i` and the cap `p` have the same height. The cap `q` is higher than `k`. Here the vectors start at the hub, `C` is the cap `p` and `C'` is the cap `q`.
* `exists_ratio`: The choice of `r`.
* `box_view`: The view with the outline `0 i j p`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset MinimalityExtra Minimality.TricappedViews

namespace Minimality.TricappedInterval

/-! ### The view at the end of the interval -/

/-- `a`, `b`, `c` are the squares of the edges at the cap `p`, `P`, `L - P` are two of the squares at the cap `q`, and `s ^ 2 = c * e`. -/
theorem algebra {a b s e x y P L : ℝ} (a0 : 0 < a) (b0 : 0 < b) (s0 : 0 < s) (e0 : 0 < e) (x0 : 0 < x) (y1 : 1 ≤ y) (h : y * b < x * a) (hP : P = s + y * b)
    (hL : L = x ^ 2 * a + y ^ 2 * b + e) (h1 : y * P ≤ x * (L - s - x * a)) (h2 : (x ^ 2 * a + y ^ 2 * b) * P * (L - P) ≤ x ^ 2 * a * b * L) : False := by
  have y0 : 0 < y := by linarith
  have yb := mul_pos y0 b0
  have P0 : 0 < P := by rw [hP]; linarith
  have X0 : 0 < x ^ 2 * a := by positivity
  have k1 : x ^ 2 * a + y * s + y ^ 2 * b ≤ x * (L - s) := by rw [hP] at h1; linarith
  have k2 : 0 < L - s := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) k1) x0.le
  have k3 : y * b * (x ^ 2 * a + y * s + y ^ 2 * b) ≤ x ^ 2 * a * (L - s) := by
    have := mul_le_mul_of_nonneg_left k1 yb.le
    have := mul_pos (mul_pos x0 k2) (sub_pos.2 h)
    linarith
  -- the first inequality, without `x`
  have k4 : 0 ≤ (L - P) * (x ^ 2 * a) - y ^ 2 * b * P := by rw [hP]; linarith
  have k5 : 0 < P - b := by rw [hP]; linarith [mul_nonneg (sub_nonneg.2 y1) b0.le]
  have k6 := mul_nonneg k4 k5.le
  have y2 : 0 ≤ y ^ 2 - 1 := by nlinarith only [y1]
  have k7 : 0 < y ^ 2 * (L - b) - x ^ 2 * a := by
    have L0 : 0 < L := by rw [hL]; positivity
    have := mul_nonneg y2 L0.le
    linarith only [e0, hL, this]
  have k8 := mul_pos (mul_pos P0 b0) k7
  linarith only [h2, k6, k8]

/-- `end_view` in terms of the scalar products of the vectors: `L₁`, `L₂`, `L₃` are the squares of the lengths, `g = ⟪B₁, B₂⟫`, `s = ⟪B₁, C⟫`, `s' = ⟪B₂, C'⟫` and `κ = ⟪C, C'⟫`. The height of
`C'` at the view `r₀` is a multiple of `h`. -/
theorem end_scalar {L₁ L₂ L₃ g c P s s' κ a b x y M τ σ N : ℝ} (M0 : 0 < M) (N0 : 0 < N) (ha : L₂ = a + c) (hb : L₃ = b + c) (f1 : M * s = -L₁ + x * g + y * P)
    (f2 : M * c = -g + x * L₂ + y * c) (f3 : M * c = -P + x * c + y * L₃) (f4 : M * c = -s + x * c + y * c) (f5 : M * κ = -P + x * s' + y * P)
    (g1 : N * P = -g + τ * L₁ + σ * P) (g2 : N * s' = -L₂ + τ * g + σ * c) (g3 : N * P = -c + τ * P + σ * L₃) (g4 : N * P = -s' + τ * P + σ * P) (g5 : N * κ = -c + τ * s + σ * c)
    (cs : (c - κ) * (c - κ) ≤ c * (L₃ - P)) (c0 : 0 < c) (P0 : 0 < P) (a0 : 0 < a) (b0 : 0 < b) (Q0 : 0 < L₁ - P) (γ0 : 0 < b + c - P) (x0 : 0 < x) (y1 : 1 ≤ y) (σ0 : 0 < σ) (hf : 1 < x * τ) (t1 : τ ≤ 1) (hg : P < g) :
    y * b < x * a ∧ x * a * M - (x * a - y * b) * y < σ * (y * b * M + (x * a - y * b) * x) := by
  subst ha hb
  have y0 : 0 < y := by linarith
  obtain rfl : g = s + x * a := by linarith only [f4, f2]
  obtain rfl : P = s + y * b := by linarith
  have w0 : 0 < x * a - y * b := by linarith
  have Yb := mul_pos y0 b0
  have Xa := mul_pos x0 a0
  have hL : L₁ = x ^ 2 * a + y ^ 2 * b + s ^ 2 / c := by
    field_simp
    linear_combination c * f1 - s * f4
  have hs : 0 < s := by
    have k1 : κ < s := by
      have : 0 < M * (s - κ) := by
        have := mul_pos Q0 (sub_pos.2 hf)
        linear_combination this - f1 + f5 - x * (g1 - g4)
      exact sub_pos.1 (pos_of_mul_pos_right this M0.le)
    by_contra! k2
    have k3 : (c - s) * (c - s) < (c - κ) * (c - κ) := by nlinarith only [c0, k1, k2]
    have k4 : (c - s) * (c - s) < c * (c - s) := by
      refine (k3.trans_le cs).trans_le (mul_le_mul_of_nonneg_left ?_ c0.le)
      linarith [mul_nonneg (sub_nonneg.2 y1) b0.le]
    nlinarith only [c0, k2, k4]
  refine ⟨by linarith, ?_⟩
  by_contra! hn
  -- the coordinates of the view, in the box at `C'`
  obtain ⟨h, hh⟩ : ∃ h, h = x * a * (s + y * b - κ) - y * b * (s' - κ) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = x * a * M - (x * a - y * b) * y - σ * (y * b * M + (x * a - y * b) * x) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p + N * (y * b * M + (x * a - y * b) * x) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; linarith
  have pq : p < q := by rw [hq]; linarith [mul_pos N0 (add_pos (mul_pos Yb M0) (mul_pos w0 x0))]
  have e1 : N * h = a * b * (y + σ * x) := by rw [hh]; linear_combination x * a * g3 - y * b * g2 - (x * a - y * b) * g5
  have h0 : 0 < h := pos_of_mul_pos_right (by rw [e1]; exact mul_pos (mul_pos a0 b0) (add_pos y0 (mul_pos σ0 x0))) N0.le
  have e2 : M * (x * a * b - h) = (b + c - (s + y * b)) * p := by
    rw [hh, hp]; linear_combination (x * a - y * b) * (f5 - f4) - (y * b * M + (x * a - y * b) * x) * (g3 - g4)
  have h1 : h ≤ x * a * b := by
    exact sub_nonneg.1 (nonneg_of_mul_nonneg_right (e2 ▸ mul_nonneg γ0.le p0) M0)
  have e3 : q * ((s + y * b) * (L₁ - (s + y * b))) = M * h * L₁ := by
    have k1 : M * h = (L₁ - (s + y * b)) * (τ * (y * b * M + (x * a - y * b) * x) - (x * a - y * b)) := by
      rw [hh]; linear_combination (x * a - y * b) * (f1 - f5) + (y * b * M + (x * a - y * b) * x) * (g1 - g4)
    have k2 : M * h = (s + y * b) * ((x * a - y * b) + (x * a * M - (x * a - y * b) * y) + (N - τ - σ) * (y * b * M + (x * a - y * b) * x)) := by
      rw [hh]; linear_combination -(x * a - y * b) * f5 - (y * b * M + (x * a - y * b) * x) * g4
    rw [hq, hp]; linear_combination -(s + y * b) * k1 - (L₁ - (s + y * b)) * k2
  have e4 : M * (a * b * (x ^ 2 * a + y ^ 2 * b)) = h * q + (x * a * b - h) * p := by
    rw [hq, hp]; linear_combination -(y * b * M + (x * a - y * b) * x) * e1
  -- the first inequality
  have i1 : y ≤ x * (N - σ) := by
    have := mul_le_mul_of_nonneg_left h1 N0.le
    rw [e1] at this
    refine le_of_mul_le_mul_left (a := a * b) ?_ (mul_pos a0 b0)
    linarith only [this]
  have i2 : y * (s + y * b) ≤ x * (L₁ - s - x * a) := by
    have L0 : 0 < L₁ := by linarith
    have k1 := mul_le_mul_of_nonneg_right i1 P0.le
    have k2 := mul_nonneg x0.le (mul_nonneg (sub_nonneg.2 t1) L0.le)
    linear_combination k1 + k2 + x * g1
  -- the second inequality
  have i3 : (x ^ 2 * a + y ^ 2 * b) * (s + y * b) * (L₁ - (s + y * b)) ≤ x ^ 2 * a * b * L₁ := by
    have L0 : 0 < L₁ := by linarith
    have B0 : 0 < x * a * b := by positivity
    have k1 : M * (a * b * (x ^ 2 * a + y ^ 2 * b)) ≤ x * a * b * q := by
      rw [e4]; linarith only [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 pq).le]
    have k2 := mul_le_mul_of_nonneg_right k1 (mul_pos P0 Q0).le
    have k3 : x * a * b * (M * h * L₁) ≤ x * a * b * (M * (x * a * b) * L₁) := by gcongr
    refine le_of_mul_le_mul_left (a := M * (a * b)) ?_ (by positivity)
    linear_combination k2 + k3 + x * a * b * e3
  exact algebra a0 b0 hs (div_pos (pow_pos hs 2) c0) x0 y1 (by linarith only [hg]) rfl hL i2 i3

/-- The view `r₀`. The numbers `M`, `N` are positive because the caps are outside the tetrahedron. -/
theorem end_view {B₁ B₂ B₃ C C' : ℝ³} {x y M τ σ N : ℝ} (M0 : 0 < M) (N0 : 0 < N) (e : M • C = -B₁ + x • B₂ + y • B₃) (e' : N • C' = -B₂ + τ • B₁ + σ • B₃)
    (c1 : ⟪B₂, C⟫ = ⟪C, C⟫) (c2 : ⟪B₃, C⟫ = ⟪C, C⟫) (c3 : ⟪B₂, B₃⟫ = ⟪C, C⟫) (d1 : ⟪B₁, C'⟫ = ⟪C', C'⟫) (d2 : ⟪B₃, C'⟫ = ⟪C', C'⟫) (d3 : ⟪B₁, B₃⟫ = ⟪C', C'⟫)
    (c0 : 0 < ⟪C, C⟫) (P0 : 0 < ⟪C', C'⟫) (a0 : 0 < ⟪B₂, B₂⟫ - ⟪C, C⟫) (b0 : 0 < ⟪B₃, B₃⟫ - ⟪C, C⟫) (Q0 : 0 < ⟪B₁, B₁⟫ - ⟪C', C'⟫) (γ0 : 0 < ⟪B₃, B₃⟫ - ⟪C', C'⟫)
    (x0 : 0 < x) (y1 : 1 ≤ y) (σ0 : 0 < σ) (hf : 1 < x * τ) (t1 : τ ≤ 1) (hg : ⟪B₁, B₃⟫ < ⟪B₁, B₂⟫) :
    y * (⟪B₃, B₃⟫ - ⟪C, C⟫) < x * (⟪B₂, B₂⟫ - ⟪C, C⟫) ∧
    x * (⟪B₂, B₂⟫ - ⟪C, C⟫) * M - (x * (⟪B₂, B₂⟫ - ⟪C, C⟫) - y * (⟪B₃, B₃⟫ - ⟪C, C⟫)) * y <
      σ * (y * (⟪B₃, B₃⟫ - ⟪C, C⟫) * M + (x * (⟪B₂, B₂⟫ - ⟪C, C⟫) - y * (⟪B₃, B₃⟫ - ⟪C, C⟫)) * x) := by
  have E : ∀ m : ℝ³, M * ⟪m, C⟫ = -⟪m, B₁⟫ + x * ⟪m, B₂⟫ + y * ⟪m, B₃⟫ := fun m => by
    have := congrArg (fun z => ⟪m, z⟫) e
    simpa only [inner_add_right, inner_neg_right, real_inner_smul_right] using this
  have E' : ∀ m : ℝ³, N * ⟪m, C'⟫ = -⟪m, B₂⟫ + τ * ⟪m, B₁⟫ + σ * ⟪m, B₃⟫ := fun m => by
    have := congrArg (fun z => ⟪m, z⟫) e'
    simpa only [inner_add_right, inner_neg_right, real_inner_smul_right] using this
  have cs : ⟪C, B₃ - C'⟫ * ⟪C, B₃ - C'⟫ ≤ ⟪C, C⟫ * ⟪B₃ - C', B₃ - C'⟫ := real_inner_mul_inner_self_le _ _
  have f1 := E B₁
  have f2 := E B₂
  have f3 := E B₃
  have f4 := E C
  have f5 := E C'
  have g2 := E' B₂
  have g5 := E' C
  have g1 := E' B₁
  have g3 := E' B₃
  have g4 := E' C'
  simp only [inner_sub_left, inner_sub_right, real_inner_comm B₂ B₁, real_inner_comm B₃ B₁, real_inner_comm B₃ B₂, real_inner_comm B₁ C, real_inner_comm B₂ C, real_inner_comm B₃ C,
    real_inner_comm B₁ C', real_inner_comm B₂ C', real_inner_comm B₃ C', real_inner_comm C' C] at cs f1 f2 f3 f4 f5 g1 g2 g3 g4 g5 c1 c2 c3 d1 d2 d3 hg ⊢
  simp only [c1, c2, c3, d1, d2, d3] at cs f1 f2 f3 f4 f5 g1 g2 g3 g4 g5 hg
  exact end_scalar M0 N0 (by ring) (by ring) f1 f2 f3 f4 f5 g1 g2 g3 g4 g5 (by linarith) c0 P0 a0 b0 Q0 (by linarith) x0 y1 σ0 hf t1 hg

/-! ### The choice of the view -/

/-- `x + r (M - x)` and `M - (1 - r) y` are the coordinates of the view. The first condition holds at `r₀` and not at `1`. -/
theorem exists_ratio {σ θ M x y r₀ : ℝ} (h : 1 < σ * θ) (M0 : 0 < M) (x0 : 0 < x) (r0 : 0 < r₀) (r1 : r₀ < 1) (σ1 : σ ≤ 1)
    (h0 : M - (1 - r₀) * y < σ * (r₀ * M + (1 - r₀) * x)) :
    ∃ r, r₀ < r ∧ r < 1 ∧ M - (1 - r) * y < σ * (r * M + (1 - r) * x) ∧ r * M + (1 - r) * x < θ * (M - (1 - r) * y) := by
  obtain ⟨F, hF⟩ : ∃ F, F = σ * (r₀ * M + (1 - r₀) * x) - (M - (1 - r₀) * y) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - σ) * M := ⟨_, rfl⟩
  have F0 : 0 < F := by rw [hF]; linarith
  have G0 : 0 ≤ G := by rw [hG]; exact mul_nonneg (by linarith) M0.le
  have S0 : 0 < F + G := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = F / (F + G) := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact div_pos F0 S0
  have l1 : l ≤ 1 := by rw [hl, div_le_one S0]; linarith
  have l2 : l * (F + G) = F := by rw [hl]; field_simp
  -- the root
  obtain ⟨z, hz⟩ : ∃ z, z = r₀ + l * (1 - r₀) := ⟨_, rfl⟩
  have z0 : r₀ < z := by rw [hz]; linarith [mul_pos l0 (sub_pos.2 r1)]
  have z1 : z ≤ 1 := by rw [hz]; linarith [mul_nonneg (sub_nonneg.2 l1) (sub_pos.2 r1).le]
  have root : M - (1 - z) * y = σ * (z * M + (1 - z) * x) := by
    rw [hF, hG] at l2; rw [hz]; linear_combination l2
  have A0 : 0 < z * M + (1 - z) * x := by linarith [mul_pos (r0.trans z0) M0, mul_nonneg (sub_nonneg.2 z1) x0.le]
  have g0 : 0 < θ * (M - (1 - z) * y) - (z * M + (1 - z) * x) := by
    rw [root]; linarith [mul_pos (sub_pos.2 h) A0]
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, t0, t1, t2⟩ := (pos.and ((eventually_pos (-1) one_pos).and
    (eventually_pos ((θ * (M - (1 - r₀) * y) - (r₀ * M + (1 - r₀) * x)) - (θ * (M - (1 - z) * y) - (z * M + (1 - z) * x))) g0))).exists
  have v1 : 0 < 1 - t := by linarith
  refine ⟨z - t * (z - r₀), ?_, ?_, ?_, ?_⟩
  · linarith [mul_pos v1 (sub_pos.2 z0)]
  · linarith [mul_pos t0 (sub_pos.2 z0)]
  · have := mul_pos t0 F0
    rw [hF] at this
    linear_combination this + (1 - t) * root
  · linarith

/-! ### The outline -/

section
variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- The edges at a cap are perpendicular. -/
def RightAngled (x : Fin 7 → ℝ³) (j k p : Fin 7) : Prop := ⟪x 0 - x p, x j - x p⟫ = 0 ∧ ⟪x 0 - x p, x k - x p⟫ = 0 ∧ ⟪x j - x p, x k - x p⟫ = 0

theorem RightAngled.symm (h : RightAngled x j k p) : RightAngled x k j p := ⟨h.2.1, h.1, by rw [real_inner_comm]; exact h.2.2⟩

/-- The scalar products at the hub. -/
theorem RightAngled.hub (h : RightAngled x j k p) : ⟪x j - x 0, x p - x 0⟫ = ⟪x p - x 0, x p - x 0⟫ ∧ ⟪x k - x 0, x p - x 0⟫ = ⟪x p - x 0, x p - x 0⟫ ∧
    ⟪x j - x 0, x k - x 0⟫ = ⟪x p - x 0, x p - x 0⟫ := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : ∀ a c, ⟪x a - x p, x c - x p⟫ = ⟪x a - x 0, x c - x 0⟫ - ⟪x a - x 0, x p - x 0⟫ - ⟪x c - x 0, x p - x 0⟫ + ⟪x p - x 0, x p - x 0⟫ := fun a c => by
    rw [show x a - x p = (x a - x 0) - (x p - x 0) by abel, show x c - x p = (x c - x 0) - (x p - x 0) by abel]
    simp only [inner_sub_left (x a - x 0), inner_sub_right _ (x c - x 0) (x p - x 0), real_inner_comm (x c - x 0) (x p - x 0)]; ring
  rw [e] at h1 h2 h3
  simp only [sub_self, inner_zero_left] at h1 h2
  exact ⟨by linarith, by linarith, by linarith⟩

theorem RightAngled.pos (h : RightAngled x j k p) (hx : Function.Injective x) (h0 : p ≠ 0) (h1 : j ≠ p) : 0 < ⟪x p - x 0, x p - x 0⟫ ∧
    0 < ⟪x j - x 0, x j - x 0⟫ - ⟪x p - x 0, x p - x 0⟫ := by
  refine ⟨real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne h0)), ?_⟩
  have e : ⟪x j - x p, x j - x p⟫ = ⟪x j - x 0, x j - x 0⟫ - 2 * ⟪x j - x 0, x p - x 0⟫ + ⟪x p - x 0, x p - x 0⟫ := by
    rw [show x j - x p = (x j - x 0) - (x p - x 0) by abel, real_inner_sub_sub_self]
  have := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne h1))
  rw [e, h.hub.1] at this
  linarith

/-- The equation of a cap, with positive fold ratios. -/
theorem Cap.scaled (h : Cap x d b i j k p) : (D d b i j k / d i) • (x p - x 0) = -(x i - x 0) + (b i j / d i) • (x j - x 0) + (b i k / d i) • (x k - x 0) := by
  have e : (d i)⁻¹ • (D d b i j k • (x p - x 0)) = (d i)⁻¹ • (-(d i) • (x i - x 0) + b i j • (x j - x 0) + b i k • (x k - x 0)) := by rw [h.eq]
  rw [smul_smul, inv_mul_eq_div] at e
  rw [e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div, neg_div, div_self h.d0.ne', neg_smul, one_smul]

theorem inner_of_scaled {A B₁ B₂ B₃ m : ℝ³} {M s t : ℝ} (h : M • A = -B₁ + s • B₂ + t • B₃) : M * ⟪m, A⟫ = -⟪m, B₁⟫ + s * ⟪m, B₂⟫ + t * ⟪m, B₃⟫ := by
  have := congrArg (fun z => ⟪m, z⟫) h
  simpa only [inner_add_right, inner_neg_right, real_inner_smul_right] using this

/-- **The view.** The cap `p` is opposite to the corner `i` with the two smaller scalar products. -/
theorem box_view (H : Tent x d b i j k p q r) (hx : Function.Injective x) (hp : RightAngled x j k p) (hq : RightAngled x i k q) (hr : RightAngled x i j r)
    (h1 : ∃ m, IsOuterNormal x {0, i, q} m) (h2 : ∃ m, IsOuterNormal x {0, i, r} m) (h3 : ∃ m, IsOuterNormal x {i, j, k} m) (h4 : ∃ m, IsOuterNormal x {i, j, r} m)
    (h5 : ∃ m, IsOuterNormal x {j, k, p} m) (h6 : ∃ m, IsOuterNormal x {0, j, p} m) (h7 : ∃ m, IsOuterNormal x {0, k, p} m)
    (hg : ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫) (t1 : d i ≤ b i k) (t2 : b j i ≤ d j) (t3 : b j k ≤ d j) : IsLocallyRupert (univ.image x) := by
  have hn := H.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hn
  have di := H.ci.d0
  have dj := H.cj.d0
  have dk := H.ck.d0
  obtain ⟨p1, p2, p3⟩ := hp.hub
  obtain ⟨q1, q2, q3⟩ := hq.hub
  obtain ⟨r1, r2, r3⟩ := hr.hub
  obtain ⟨c0, a0⟩ := hp.pos hx (by grind) (by grind)
  have b0 := (hp.symm.pos hx (by grind) (by grind)).2
  obtain ⟨P0, Q0⟩ := hq.pos hx (by grind) (by grind)
  obtain ⟨R0, -⟩ := hr.pos hx (by grind) (by grind)
  have ep := H.ci.scaled
  have eq := H.cj.scaled
  have er := H.ck.scaled
  have M0 := div_pos H.ci.D0 di
  have N0 := div_pos H.cj.D0 dj
  have K0 := div_pos H.ck.D0 dk
  have x0 := div_pos H.ci.b0 di
  have y1 : 1 ≤ b i k / d i := (one_le_div di).2 t1
  have fij : 1 < b i j / d i * (b j i / d j) := by rw [div_mul_div_comm, one_lt_div (mul_pos di dj)]; exact H.ij
  have fjk : 1 < b j k / d j * (b k j / d k) := by rw [div_mul_div_comm, one_lt_div (mul_pos dj dk)]; exact H.jk
  have τ1 : b j i / d j ≤ 1 := (div_le_one dj).2 t2
  have σ1 : b j k / d j ≤ 1 := (div_le_one dj).2 t3
  have σ0 := div_pos H.cj.b1 dj
  have ρ0 := div_pos H.ck.b0 dk
  obtain ⟨g1, g2⟩ := end_view M0 N0 ep eq p1 p2 p3 q1 q2 q3 c0 P0 a0 b0 Q0 (hq.symm.pos hx (by grind) (by grind)).2 x0 y1 σ0 fij τ1 hg
  generalize D d b i j k / d i = M at *
  generalize D d b j i k / d j = N at *
  generalize D d b k i j / d k = K at *
  generalize b i j / d i = X at *
  generalize b i k / d i = Y at *
  generalize b j i / d j = τ at *
  generalize b j k / d j = σ at *
  generalize b k i / d k = ρ at *
  generalize b k j / d k = θ at *
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪x j - x 0, x j - x 0⟫ - ⟪x p - x 0, x p - x 0⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪x k - x 0, x k - x 0⟫ - ⟪x p - x 0, x p - x 0⟫ := ⟨_, rfl⟩
  rw [← hα] at a0 g1 g2
  rw [← hβ] at b0 g1 g2
  have Xa := mul_pos x0 a0
  have Yb := mul_pos (by linarith : 0 < Y) b0
  obtain ⟨s₀, hs⟩ : ∃ s₀, s₀ = Y * β / (X * α) := ⟨_, rfl⟩
  have s1 : s₀ * (X * α) = Y * β := by rw [hs]; field_simp
  obtain ⟨s, s2, s3, s4, s5⟩ := exists_ratio (r₀ := s₀) (y := Y) fjk M0 x0 (by rw [hs]; exact div_pos Yb Xa) (by rw [hs, div_lt_one Xa]; exact g1) σ1 (by
    refine lt_of_mul_lt_mul_right (a := X * α) ?_ Xa.le
    refine lt_of_eq_of_lt ?_ (g2.trans_eq ?_)
    · linear_combination Y * s1
    · linear_combination (-σ * M + σ * X) * s1)
  have s0 : 0 < s := lt_trans (by rw [hs]; exact div_pos Yb Xa) s2
  have s6 : 0 < 1 - s := by linarith
  -- the view
  obtain ⟨u, hu⟩ : ∃ u, u = (x k - x p) - s • (x j - x p) := ⟨_, rfl⟩
  have U : ∀ m : ℝ³, ⟪m, u⟫ = (⟪m, x k - x 0⟫ - ⟪m, x p - x 0⟫) - s * (⟪m, x j - x 0⟫ - ⟪m, x p - x 0⟫) := fun m => by
    have e : ∀ a, ⟪m, x a - x p⟫ = ⟪m, x a - x 0⟫ - ⟪m, x p - x 0⟫ := fun a => by rw [← inner_sub_right]; congr 1; abel
    rw [hu, inner_sub_right _ (x k - x p), real_inner_smul_right, e, e]
  have UM : ∀ m : ℝ³, M * ⟪m, u⟫ = (1 - s) * ⟪m, x i - x 0⟫ - (s * M + (1 - s) * X) * ⟪m, x j - x 0⟫ + (M - (1 - s) * Y) * ⟪m, x k - x 0⟫ := fun m => by
    rw [U]; linear_combination (s - 1) * inner_of_scaled (m := m) ep
  have A0 : 0 < s * M + (1 - s) * X := by linarith [mul_pos s0 M0, mul_pos s6 x0]
  have θ0 : 0 < θ := pos_of_mul_pos_right (one_pos.trans fjk) σ0.le
  have E0 : 0 < M - (1 - s) * Y := pos_of_mul_pos_right (A0.trans s5) θ0.le
  have w : ∀ (m : ℝ³) (a c : Fin 7), ⟪m, x a - x c⟫ = ⟪m, x a - x 0⟫ - ⟪m, x c - x 0⟫ := fun m a c => by rw [← inner_sub_right]; congr 1; abel
  -- the heights
  have Hp : ⟪x p - x 0, u⟫ = 0 := by
    rw [U, real_inner_comm, p2, real_inner_comm (x j - x 0), p1]; ring
  have Hj : ⟪x j - x 0, u⟫ < 0 := by
    rw [U, p3, p1]
    have := mul_pos s0 a0
    rw [hα] at this; linarith
  have Hi : ⟪x i - x 0, u⟫ < 0 := by
    have i1 : ⟪x i - x 0, x j - x 0⟫ - ⟪x i - x 0, x p - x 0⟫ = X * α := by
      have e1 := inner_of_scaled (m := x j - x 0) ep
      have e2 := inner_of_scaled (m := x p - x 0) ep
      rw [p1, p3, real_inner_comm (x i - x 0) (x j - x 0)] at e1
      rw [real_inner_comm (x i - x 0), real_inner_comm (x j - x 0), real_inner_comm (x k - x 0), p1, p2] at e2
      rw [hα]; linarith only [e1, e2]
    have i2 : ⟪x i - x 0, x k - x 0⟫ - ⟪x i - x 0, x p - x 0⟫ = Y * β := by
      have e1 := inner_of_scaled (m := x k - x 0) ep
      have e2 := inner_of_scaled (m := x p - x 0) ep
      rw [p2, real_inner_comm (x j - x 0) (x k - x 0), p3, real_inner_comm (x i - x 0) (x k - x 0)] at e1
      rw [real_inner_comm (x i - x 0), real_inner_comm (x j - x 0), real_inner_comm (x k - x 0), p1, p2] at e2
      rw [hβ]; linarith only [e1, e2]
    rw [U, i1, i2, ← s1]
    linarith only [mul_pos (sub_pos.2 s2) Xa]
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  obtain ⟨n3, h3⟩ := h3
  obtain ⟨n4, h4⟩ := h4
  obtain ⟨n5, h5⟩ := h5
  obtain ⟨n6, h6⟩ := h6
  obtain ⟨n7, h7⟩ := h7
  -- the signs of the faces
  have S1 : 0 < ⟪n1, u⟫ := by
    have o1 := on h1 i 0 (by simp) (by simp)
    have o2 := on h1 q 0 (by simp) (by simp)
    have o3 := off h1 k 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    have o4 := inner_of_scaled (m := n1) eq
    have := UM n1
    rw [o1, o2] at o4
    refine pos_of_mul_pos_right (a := M) ?_ M0.le
    rw [UM, o1]
    linear_combination mul_pos (sub_pos.2 s4) (neg_pos.2 o3) + (s * M + (1 - s) * X) * o4
  have S2 : ⟪n2, u⟫ < 0 := by
    have o1 := on h2 i 0 (by simp) (by simp)
    have o2 := on h2 r 0 (by simp) (by simp)
    have o3 := off h2 j 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    have o4 := inner_of_scaled (m := n2) er
    rw [o1, o2] at o4
    refine neg_of_mul_neg_right (a := M) ?_ M0.le
    rw [UM, o1]
    linear_combination mul_pos (sub_pos.2 s5) (neg_pos.2 o3) + (M - (1 - s) * Y) * o4
  have S3 : 0 < ⟪n3, u⟫ := by
    have o1 := on h3 j k (by simp) (by simp)
    have o2 := off h3 p k (by simp only [mem_insert, mem_singleton]; grind) (by simp)
    rw [w] at o1 o2
    rw [U, show ⟪n3, x j - x 0⟫ = ⟪n3, x k - x 0⟫ by linarith only [o1]]
    linarith [mul_pos s6 (neg_pos.2 o2)]
  have S4 : ⟪n4, u⟫ < 0 := by
    have o1 := on h4 i r (by simp) (by simp)
    have o2 := on h4 j r (by simp) (by simp)
    have o3 := off' h4 r 0 (by simp) (by simp only [mem_insert, mem_singleton]; grind)
    rw [w] at o1 o2
    have o4 := inner_of_scaled (m := n4) er
    have o5 := inner_of_scaled (m := x r - x 0) er
    have o6 := UM (x r - x 0)
    have o7 := UM (x j - x 0)
    have o8 := inner_of_scaled (m := x j - x 0) er
    rw [real_inner_comm (x i - x 0), real_inner_comm (x j - x 0), r1, r2] at o5 o6
    rw [real_inner_comm (x i - x 0), r3] at o7 o8
    rw [r2] at o8
    -- the cap `r` is lower than `j`
    have h1 : ⟪x r - x 0, u⟫ < 0 := by
      have k := mul_pos (sub_pos.2 s5) (hr.symm.pos hx (by grind) (by grind)).2
      refine neg_of_mul_neg_right (a := M) ?_ M0.le
      linear_combination k + mul_neg_of_pos_of_neg M0 Hj + o6 - o7 + (M - (1 - s) * Y) * (o5 - o8)
    have h2 : M * ⟪x r - x 0, u⟫ * ⟪n4, x r - x 0⟫ = M * ⟪n4, u⟫ * ⟪x r - x 0, x r - x 0⟫ := by
      rw [show ⟪n4, x i - x 0⟫ = ⟪n4, x r - x 0⟫ by linarith only [o1], show ⟪n4, x j - x 0⟫ = ⟪n4,
        x r - x 0⟫ by linarith only [o2]] at o4
      rw [o6, UM n4, show ⟪n4, x i - x 0⟫ = ⟪n4, x r - x 0⟫ by linarith only [o1], show ⟪n4, x j - x 0⟫ = ⟪n4,
        x r - x 0⟫ by linarith only [o2]]
      linear_combination (M - (1 - s) * Y) * (⟪n4, x r - x 0⟫ * o5 - ⟪x r - x 0, x r - x 0⟫ * o4)
    have h3 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg M0 h1) o3
    rw [h2] at h3
    exact neg_of_mul_neg_right (neg_of_mul_neg_left h3 R0.le) M0.le
  have S5 : ⟪n5, u⟫ = 0 := by
    have o1 := on h5 j p (by simp) (by simp)
    have o2 := on h5 k p (by simp) (by simp)
    rw [w] at o1 o2
    rw [U, o1, o2]; ring
  have S5' : 0 < ⟪n5, x p - x 0⟫ := off' h5 p 0 (by simp) (by simp only [mem_insert, mem_singleton]; grind)
  have S6 : ⟪n6, u⟫ < 0 := by
    rw [U, on h6 j 0 (by simp) (by simp), on h6 p 0 (by simp) (by simp)]
    linarith [off h6 k 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)]
  have S7 : 0 < ⟪n7, u⟫ := by
    rw [U, on h7 k 0 (by simp) (by simp), on h7 p 0 (by simp) (by simp)]
    linarith [mul_pos s0 (neg_pos.2 (off h7 j 0 (by simp only [mem_insert, mem_singleton]; grind) (by simp)))]
  -- the tilted view
  have V : ∀ (m : ℝ³) (t : ℝ), ⟪m, u + t • (x p - x 0)⟫ = ⟪m, u⟫ + t * ⟪m, x p - x 0⟫ := fun m t => by rw [inner_add_right, real_inner_smul_right]
  have neg : ∀ m : ℝ³, ⟪m, u⟫ < 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪m, u + t • (x p - x 0)⟫ < 0 := fun m h =>
    (eventually_pos (-⟪m, x p - x 0⟫) (neg_pos.2 h)).mono fun t ht => by rw [V]; linarith
  have pos : ∀ m : ℝ³, 0 < ⟪m, u⟫ → ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < ⟪m, u + t • (x p - x 0)⟫ := fun m h =>
    (eventually_pos ⟪m, x p - x 0⟫ h).mono fun t ht => by rw [V]; exact ht
  have pos0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, v0, v1, v2, v3, v4, v6, v7, vi, vj⟩ := (pos0.and ((pos _ S1).and ((neg _ S2).and ((pos _ S3).and ((neg _ S4).and ((neg _ S6).and ((pos _ S7).and
    ((neg _ Hi).and (neg _ Hj))))))))).exists
  have v5 : 0 < ⟪n5, u + t • (x p - x 0)⟫ := by rw [V, S5, zero_add]; exact mul_pos v0 S5'
  have vp : 0 < ⟪x p - x 0, u + t • (x p - x 0)⟫ := by rw [V, Hp, zero_add]; exact mul_pos v0 c0
  have ne : u + t • (x p - x 0) ≠ 0 := fun h => by rw [h, inner_zero_right] at vp; exact vp.false
  have inj : Function.Injective ![0, i, j, p] := by
    intro a c; fin_cases a <;> fin_cases c <;> simp <;> grind
  refine LeverPentagon.locallyRupert_of_outline (k := 3) (by norm_num) inj (u := u + t • (x p - x 0)) ⟨ne, fun l => ?_⟩ 3 fun l l1 l2 => ?_
  · fin_cases l
    · exact side h1 h2 v1 v2 0 i (by simp only [mem_insert, mem_singleton]; grind)
    · exact side h3 h4 v3 v4 i j (by simp only [mem_insert, mem_singleton]; grind)
    · exact side h5 h6 v5 v6 j p (by simp only [mem_insert, mem_singleton]; grind)
    · exact side h7 h6 v7 v6 p 0 (by simp only [mem_insert, mem_singleton]; grind)
  · rw [inner_sub_left] at vi vj vp
    fin_cases l
    exacts [absurd rfl l2, Or.inl (sub_neg.1 vi), Or.inr (show ⟪x j, _⟫ < ⟪x p, _⟫ by linarith only [vj, vp]), absurd rfl l1]

end

/-! ### The theorem -/

theorem _root_.MinimalityExtra.tetrahedraWithThreeRightAngledCapsAreLocallyRupert : TetrahedraWithThreeRightAngledCapsAreLocallyRupert := by
  intro x h hb
  replace h : Solid x := h
  by_contra hN
  have hx := h.injective
  obtain ⟨d, b, T⟩ := tent_of_solid h
  have b4 : RightAngled x 1 2 4 := hb (4, 0, 1, 2) (by decide)
  have b5 : RightAngled x 2 3 5 := hb (5, 0, 2, 3) (by decide)
  have b6 : RightAngled x 1 3 6 := hb (6, 0, 1, 3) (by decide)
  -- the ranking gives the comparisons
  have key : ∀ {i j k p q r : Fin 7}, Tent x d b i j k p q r → RightAngled x j k p → RightAngled x i k q → RightAngled x i j r → {0, i, q} ∈ faces → {0, i, r} ∈ faces → {i, j, k} ∈ faces →
      {i, j, r} ∈ faces → {j, k, p} ∈ faces → {0, j, p} ∈ faces → {0, k, p} ∈ faces → ⟪x i - x 0, x k - x 0⟫ < ⟪x i - x 0, x j - x 0⟫ → ⟪x i - x 0, x j - x 0⟫ < ⟪x j - x 0, x k - x 0⟫ → False := by
    intro i j k p q r H hp hq hr f1 f2 f3 f4 f5 f6 f7 g1 g2
    refine hN (box_view H hx hp hq hr (h _ f1) (h _ f2) (h _ f3) (h _ f4) (h _ f5) (h _ f6) (h _ f7) g1 ?_ ?_ ?_)
    · exact ((lt_iff_inner_lt H.rot.rot hx hN).1.2 (by rw [real_inner_comm]; exact g2)).le
    · refine not_lt.1 fun l => lt_asymm ((lt_iff_inner_lt H.rot hx hN).1.1 l) ?_
      rw [real_inner_comm, real_inner_comm (x j - x 0)]; exact g1.trans g2
    · exact not_lt.1 fun l => lt_asymm ((lt_iff_inner_lt H.rot.rot.swap hx hN).1.1 l) g1
  have c12 := real_inner_comm (x 1 - x 0) (x 2 - x 0)
  have c13 := real_inner_comm (x 1 - x 0) (x 3 - x 0)
  have c23 := real_inner_comm (x 2 - x 0) (x 3 - x 0)
  have k1 := key T b5 b6 b4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k2 := key T.rot.rot.swap b5.symm b4 b6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k3 := key T.rot.rot b6.symm b4.symm b5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k4 := key T.rot.swap b6 b5 b4.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k5 := key T.rot b4 b5.symm b6.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have k6 := key T.swap b4.symm b6.symm b5.symm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have n1 := (lt_iff_inner_lt T hx hN).2
  have n2 := (lt_iff_inner_lt T.rot hx hN).2
  have n3 := (lt_iff_inner_lt T.rot.rot hx hN).2
  rcases lt_or_gt_of_ne n1 with a | a <;> rcases lt_or_gt_of_ne n2 with b | b <;> rcases lt_or_gt_of_ne n3 with c | c <;>
    first | linarith | exact k1 (by linarith) (by linarith) | exact k2 (by linarith) (by linarith) | exact k3 (by linarith) (by linarith) | exact k4 (by linarith) (by linarith) | exact k5 (by linarith) (by linarith) | exact k6 (by linarith) (by linarith)

/-! ### An example -/

/-- A tetrahedron with three right-angled caps. -/
noncomputable def exampleBoxes : Fin 7 → ℝ³ := ![0, !₂[9, 6, 6], !₂[6, 9, 6], !₂[6, 6, 9], !₂[8, 8, 4], !₂[4, 8, 8], !₂[8, 4, 8]]

/-- Check the values of a linear function at the seven vertices. -/
local macro "example_face" : tactic => `(tactic| (intro i hi j; fin_cases i <;> first | (exact absurd hi (by decide)) | (fin_cases j <;> simp [exampleBoxes, inner3] <;> norm_num)))

theorem exampleBoxes_solid : Solid exampleBoxes := by
  intro t ht
  have key : ∀ (t : Finset (Fin 7)) (a c e : ℝ), (∀ i ∈ t, ∀ j, (j ∈ t → ⟪!₂[a, c, e], exampleBoxes j⟫ = ⟪!₂[a, c, e], exampleBoxes i⟫) ∧
      (j ∉ t → ⟪!₂[a, c, e], exampleBoxes j⟫ < ⟪!₂[a, c, e], exampleBoxes i⟫)) → ∃ m, IsOuterNormal exampleBoxes t m := fun t a c e h => ⟨_, h⟩
  simp only [faces, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine key _ 2 (-1) (-2) ?_; example_face
  · refine key _ 2 (-2) (-1) ?_; example_face
  · refine key _ (-1) 2 (-2) ?_; example_face
  · refine key _ (-2) 2 (-1) ?_; example_face
  · refine key _ (-2) (-1) 2 ?_; example_face
  · refine key _ (-1) (-2) 2 ?_; example_face
  · refine key _ 1 1 1 ?_; example_face
  · refine key _ 2 2 1 ?_; example_face
  · refine key _ 2 1 2 ?_; example_face
  · refine key _ 1 2 2 ?_; example_face

theorem exampleBoxes_rightAngled : RightAngled exampleBoxes 1 2 4 ∧ RightAngled exampleBoxes 2 3 5 ∧ RightAngled exampleBoxes 1 3 6 := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [exampleBoxes, inner3]

theorem exampleBoxes_isLocallyRupert : IsLocallyRupert (univ.image exampleBoxes) := by
  refine tetrahedraWithThreeRightAngledCapsAreLocallyRupert _ exampleBoxes_solid fun s hs => ?_
  simp only [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  exacts [exampleBoxes_rightAngled.1, exampleBoxes_rightAngled.2.1, exampleBoxes_rightAngled.2.2]

end Minimality.TricappedInterval
