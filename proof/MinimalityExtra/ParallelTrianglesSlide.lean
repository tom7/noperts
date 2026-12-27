module

public import MinimalityExtra.ParallelTrianglesPassages

/-!
# The sliding passage of two parallel triangles and a tip

- `isRupert_of_inward`: a rigid motion that starts at the solid itself. Each vertex is a corner of the shadow and gets a velocity that points strictly between the two neighbouring corners, or it is strictly inside the
  shadow after a small tilt of the view. The tilt can be chosen after the motion. This is a statement about any solid.
- `exists_slide`: an infinitesimal rotation, seen along `a + r b`. It is the sum of a rotation about an axis in the screen and of a spin of the screen.
- `isRupert_of_slide`: the solid `ParallelTriangles.solid a b c h₀ h₁ h₂ m` with equal products. The shadow along `a + r b` is a pentagon. The upper corners move upwards with the same velocity, and one of them slides along the side to `c`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.ParallelTriangles

open ContactPassage ContactMirror AffineFamily

variable {a b c w : ℝ³} {h₀ h₁ h₂ m t : ℝ} {V : Finset ℝ³}

/-- Prove a polynomial identity between inner products, cross products and determinants. -/
local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;>
  ring))

local macro "vcoords" : tactic => `(tactic| (
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords))

/-! ## Motions that start at the solid -/

/-- A velocity that points strictly between two sides moves the corner strictly inside. -/
theorem under_inward (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) {k₀ k₁ k₂ v : ℝ³} (m0 : k₀ ∈ V) (m1 : k₁ ∈ V) (m2 : k₂ ∈ V)
    (hD : det3 (k₁ - k₀) (k₂ - k₀) w ≠ 0) {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hv : v = α • (k₁ - k₀) + β • (k₂ - k₀) + s • w) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Under V w (k₀ + ε • v) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (α + β)⁻¹ by positivity)] with ε hε
  have h1 : ε * (α + β) < 1 := by
    have := mul_lt_mul_of_pos_right hε.2 (add_pos hα hβ)
    rwa [inv_mul_cancel₀ (add_pos hα hβ).ne'] at this
  exact under_tri hV m0 m1 m2 hD (X := ε * α) (Y := ε * β) (r := ε * s) (by rw [hv]; module) (mul_pos hε.1 hα) (mul_pos hε.1 hβ) (by linarith)

/-- **A motion that starts at the solid.** Look along `w`. Each vertex `x` is a corner of the shadow, and the velocity `ω × x + τ` points strictly between the sides from `x` to two other vertices `k₁` and `k₂`. Or `x` is strictly
inside the shadow for all views `w + δ w'` with small `δ > 0`. Then the solid is Rupert. -/
theorem isRupert_of_inward (hV : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hw : w ≠ 0) (w' ω τ : ℝ³)
    (h : ∀ x ∈ V, (∀ᶠ δ in 𝓝[>] (0 : ℝ), Under V (w + δ • w') x) ∨
      ∃ k₁ ∈ V, ∃ k₂ ∈ V, det3 (k₁ - x) (k₂ - x) w ≠ 0 ∧ ∃ α β s : ℝ, 0 < α ∧ 0 < β ∧ cross ω x + τ = α • (k₁ - x) + β • (k₂ - x) + s • w) : IsRupert V := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ x ∈ V, (∀ᶠ δ in 𝓝[>] (0 : ℝ), Under V (w + δ • w') x) ∨ Under V w (x + ε • (cross ω x + τ)) := by
    refine ((eventually_all_finset V).2 fun x hx => ?_ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, _).exists
    rcases h x hx with h | ⟨k₁, m1, k₂, m2, hD, α, β, s, hα, hβ, hv⟩
    · exact .of_forall fun _ => .inl h
    · exact (under_inward hV hx m1 m2 hD hα hβ hv).mono fun _ h => .inr h
  have ht := tendsto_view w w'
  obtain ⟨δ, h1, h2⟩ : ∃ δ : ℝ, w + δ • w' ≠ 0 ∧ ∀ x ∈ V, Under V (w + δ • w') x ∨ Under V (w + δ • w') (x + ε • (cross ω x + τ)) := by
    refine ((ht.eventually_ne hw).and ((eventually_all_finset V).2 fun x hx => ?_)).exists
    rcases hε x hx with h | h
    · exact h.mono fun _ h => .inl h
    · exact (h.eventually ht tendsto_const_nhds).mono fun _ h => .inr h
  refine isRupert_of_motion (g := id) isometry_id h1 (ω := ε • ω) (τ := ε • τ) fun x hx => (h2 x hx).imp id fun h => ⟨subset_convexHull ℝ _ hx, ?_⟩
  have : cross (ε • ω) x = ε • cross ω x := by vcoords
  simp only [id, this]
  rwa [← smul_add]

/-! ## The velocity -/

theorem cross_wedge (p q x : ℝ³) : cross (cross p q) x = ⟪p, x⟫ • q - ⟪q, x⟫ • p := by vcoords

/-- **The infinitesimal rotation.** The products of `a`, `b`, `c` are `y` times the matrix `diag (l, 1, w) - t`. The view is `a + ρ l b`. The point `x₀ a + x₁ b + x₂ c` is seen at the place `(x₁ - ρ l x₀, x₂)`, with the depth
`D = l x₀ + ρ l x₁ - t (1 + ρ l) (x₀ + x₁ + x₂)`. The number `σ = (1 - ρ) e` is the shear that makes the two screen coordinates orthogonal, and `(W - e) κ` is the ratio of their squared norms. -/
theorem exists_slide {y l W t ρ e σ κ : ℝ} (hy : y ≠ 0) (hl : l ≠ 0) (haa : ⟪a, a⟫ = y * (l - t)) (hbb : ⟪b, b⟫ = y * (1 - t)) (hcc : ⟪c, c⟫ = y * (W - t))
    (hab : ⟪a, b⟫ = -(y * t)) (hbc : ⟪b, c⟫ = -(y * t)) (hac : ⟪a, c⟫ = -(y * t)) (he : e * (l - t * (1 + l)) = t * l) (hσ : σ = (1 - ρ) * e)
    (hκ : κ = 1 + ρ ^ 2 * l + (1 - ρ) * σ) (lam N : ℝ) :
    ∃ ω : ℝ³, ∀ x₀ x₁ x₂ : ℝ, ∃ s : ℝ, cross ω (x₀ • a + x₁ • b + x₂ • c) =
      ((lam + σ) * (l * x₀ + ρ * l * x₁ - t * (1 + ρ * l) * (x₀ + x₁ + x₂)) + N * σ * (x₁ - ρ * l * x₀ - σ * x₂) - N * ((W - e) * κ) * x₂) • b +
      (l * x₀ + ρ * l * x₁ - t * (1 + ρ * l) * (x₀ + x₁ + x₂) + N * (x₁ - ρ * l * x₀ - σ * x₂)) • c + s • (a + (ρ * l) • b) := by
  have hba := (real_inner_comm a b).trans hab
  have hcb := (real_inner_comm b c).trans hbc
  have hca := (real_inner_comm a c).trans hac
  obtain ⟨e', he'⟩ : ∃ e', e' = e / l := ⟨_, rfl⟩
  have hel : e = e' * l := by rw [he']; field_simp
  obtain ⟨s', hs'⟩ : ∃ s', s' = σ / l := ⟨_, rfl⟩
  have hsl : σ = s' * l := by rw [hs']; field_simp
  have hse : s' = (1 - ρ) * e' := mul_right_cancel₀ hl (by rw [← hsl, hσ, hel]; ring)
  have he2 : e' * (l - t * (1 + l)) = t := mul_right_cancel₀ hl (by rw [← he, hel]; ring)
  -- the two orthogonal screen coordinates
  let gx : ℝ³ := (s' - ρ) • a + (1 + σ) • b
  let gy : ℝ³ := e' • a + e • b + c
  have x1 : ⟪gx, a⟫ = y * (-(ρ * l)) := by
    simp only [gx, inner_add_left, real_inner_smul_left, haa, hba]; rw [hsl, hse]; linear_combination y * (1 - ρ) * he2
  have x2 : ⟪gx, b⟫ = y := by
    simp only [gx, inner_add_left, real_inner_smul_left, hbb, hab]; rw [hsl, hse]; linear_combination y * (1 - ρ) * he2
  have x3 : ⟪gx, c⟫ = y * (-σ) := by
    simp only [gx, inner_add_left, real_inner_smul_left, hac, hbc]; rw [hsl, hse]; linear_combination y * (1 - ρ) * he2
  have y1 : ⟪gy, a⟫ = 0 := by
    simp only [gy, inner_add_left, real_inner_smul_left, haa, hba, hca]; rw [hel]; linear_combination y * he2
  have y2 : ⟪gy, b⟫ = 0 := by
    simp only [gy, inner_add_left, real_inner_smul_left, hbb, hab, hcb]; rw [hel]; linear_combination y * he2
  have y3 : ⟪gy, c⟫ = y * (W - e) := by
    simp only [gy, inner_add_left, real_inner_smul_left, hac, hbc, hcc]; rw [hel]; linear_combination y * he2
  refine ⟨y⁻¹ • (cross (a + (ρ * l) • b) ((lam + σ) • b + c) + N • cross gx gy), fun x₀ x₁ x₂ => ?_⟩
  have e1 : ∀ x : ℝ³, cross (y⁻¹ • (cross (a + (ρ * l) • b) ((lam + σ) • b + c) + N • cross gx gy)) x =
      y⁻¹ • (cross (cross (a + (ρ * l) • b) ((lam + σ) • b + c)) x + N • cross (cross gx gy) x) := fun x => by vcoords
  have d1 : ⟪a + (ρ * l) • b, x₀ • a + x₁ • b + x₂ • c⟫ = y * (l * x₀ + ρ * l * x₁ - t * (1 + ρ * l) * (x₀ + x₁ + x₂)) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa, hbb, hab, hac, hbc, hba]; ring
  have d2 : ⟪gx, x₀ • a + x₁ • b + x₂ • c⟫ = y * (x₁ - ρ * l * x₀ - σ * x₂) := by
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, x1, x2, x3]; ring
  have d3 : ⟪gy, x₀ • a + x₁ • b + x₂ • c⟫ = y * ((W - e) * x₂) := by
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, y1, y2, y3]; ring
  obtain ⟨S, hS⟩ : ∃ S, ⟪(lam + σ) • b + c, x₀ • a + x₁ • b + x₂ • c⟫ = y * S := ⟨y⁻¹ * _, (mul_inv_cancel_left₀ hy _).symm⟩
  refine ⟨-S + N * (x₁ - ρ * l * x₀ - σ * x₂) * e' - N * ((W - e) * x₂) * (s' - ρ), ?_⟩
  have q1 : gy = σ • b + c + e' • (a + (ρ * l) • b) := by
    simp only [gy]; rw [hσ, hel]; module
  have q2 : gx = κ • b + (s' - ρ) • (a + (ρ * l) • b) := by
    simp only [gx]
    have : κ = 1 + σ - (s' - ρ) * (ρ * l) := by rw [hκ, hsl]; ring
    rw [this]; module
  rw [e1, cross_wedge, cross_wedge, d1, d2, d3, hS, inv_smul_eq_iff₀ hy]
  rw [q2, q1]
  module

/-! ## The choice of the free velocities -/

/-- The upper left side slides along itself. The other tests are then the three inequalities. -/
theorem exists_free {l r c γ σ N K F V J I P Q : ℝ} (hγ : 0 < γ) (hc : c = 1 - γ) (hN : 0 < N) (hQ0 : 0 < Q) (hIJ : 0 < I + J) (hQ : Q = K * (1 + F) + N * J)
    (hP : Q - P = N * (I + J)) (hl : l - K = N * (r - σ)) (hr : r - K = -(N * (1 + σ))) (h8 : K ^ 2 * (F * (1 + F)) < N * J * K - N ^ 2 * V * γ ^ 2)
    (h9 : l * (J ^ 2 + V * γ ^ 2) < ((r - σ) * J + V * γ) * Q) (h10 : V * γ * Q < (1 + σ) * J * Q + r * (J ^ 2 + V * γ ^ 2)) :
    ∃ lam C : ℝ, lam * r + C < 0 ∧ 0 < lam * l + C ∧ γ * (C - N * V) = -(J * K) ∧ γ * (lam * Q - N * V * c + C) = J * (F * K) ∧
      γ * (lam * P - N * V * c + C) + I * (F * K) < 0 := by
  obtain ⟨L, hL⟩ : ∃ L, L = (J - N * (J ^ 2 + V * γ ^ 2) / Q) / γ := ⟨_, rfl⟩
  have hL1 : γ * L * Q = J * Q - N * (J ^ 2 + V * γ ^ 2) := by rw [hL]; field_simp
  obtain ⟨C, hC⟩ : ∃ C, C = N * V - J * K / γ := ⟨_, rfl⟩
  have hC1 : γ * C = γ * (N * V) - J * K := by rw [hC]; field_simp
  have hγQ := mul_pos hγ hQ0
  refine ⟨L, C, ?_, ?_, by linarith only [hC1], ?_, ?_⟩
  · have : (L * r + C) * (γ * Q) = N * (V * γ * Q - ((1 + σ) * J * Q + r * (J ^ 2 + V * γ ^ 2))) := by
      linear_combination r * hL1 + Q * hC1 + J * Q * hr
    have h' := mul_pos hN (sub_pos.2 h10)
    by_contra! h
    linarith only [this, h', mul_nonneg h hγQ.le]
  · have : (L * l + C) * (γ * Q) = N * (((r - σ) * J + V * γ) * Q - l * (J ^ 2 + V * γ ^ 2)) := by
      linear_combination l * hL1 + Q * hC1 + J * Q * hl
    exact pos_of_mul_pos_left (by rw [this]; exact mul_pos hN (sub_pos.2 h9)) hγQ.le
  · rw [hc]; linear_combination hL1 + hC1 + J * hQ
  · have e1 : γ * (L * P - N * V * c + C) + I * (F * K) = (I + J) * (F * K - N * (γ * L)) := by
      rw [hc]; linear_combination hL1 + hC1 + J * hQ - γ * L * hP
    have e2 : (F * K - N * (γ * L)) * Q = K ^ 2 * (F * (1 + F)) - (N * J * K - N ^ 2 * V * γ ^ 2) := by
      linear_combination -N * hL1 + (F * K - N * J) * hQ
    have : F * K - N * (γ * L) < 0 := by
      by_contra! h
      linarith only [h8, e2, mul_nonneg h hQ0.le]
    rw [e1]; exact mul_neg_of_pos_of_neg hIJ this

/-- A small change of the velocities makes a weak inequality strict. -/
theorem eventually_add_pos (P s q : ℝ) (h : 0 < P ∨ (0 ≤ P ∧ 0 < s)) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < P + ε * s + ε ^ 2 * q := by
  rcases h with h | ⟨h, hs⟩
  · have : ContinuousAt (fun ε : ℝ => P + ε * s + ε ^ 2 * q) 0 := by fun_prop
    exact (this.eventually (lt_mem_nhds (a := 0) (by simpa using h))).filter_mono nhdsWithin_le_nhds
  · have : ContinuousAt (fun ε : ℝ => s + ε * q) 0 := by fun_prop
    filter_upwards [(this.eventually (lt_mem_nhds (a := 0) (by simpa using hs))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε h1 h2
    have := mul_pos (Set.mem_Ioi.1 h2) h1
    linarith only [h, this]

/-- A corner of the shadow, in the coordinates of the screen. The two neighbours are `k₁` (the next one) and `k₂` (the one before), at the places `(u₁, v₁)` and `(u₂, v₂)` relative to the corner. The velocity is `(dx, dy)`. -/
theorem corner (hdet : det3 a b c ≠ 0) {r x₀ x₁ x₂ p₀ p₁ p₂ q₀ q₁ q₂ u₁ v₁ u₂ v₂ dx dy s : ℝ} {x k₁ k₂ v : ℝ³} (hx : x = x₀ • a + x₁ • b + x₂ • c) (hk₁ : k₁ = p₀ • a + p₁ • b + p₂ • c)
    (hk₂ : k₂ = q₀ • a + q₁ • b + q₂ • c) (m1 : k₁ ∈ V) (m2 : k₂ ∈ V) (hv : v = dx • b + dy • c + s • (a + r • b)) (hu₁ : u₁ = p₁ - x₁ - r * (p₀ - x₀)) (hv₁ : v₁ = p₂ - x₂)
    (hu₂ : u₂ = q₁ - x₁ - r * (q₀ - x₀)) (hv₂ : v₂ = q₂ - x₂) (hΔ : 0 < u₁ * v₂ - u₂ * v₁) (h1 : 0 < dx * v₂ - u₂ * dy) (h2 : 0 < u₁ * dy - dx * v₁) :
    ∃ k₁ ∈ V, ∃ k₂ ∈ V, det3 (k₁ - x) (k₂ - x) (a + r • b) ≠ 0 ∧ ∃ α β s : ℝ, 0 < α ∧ 0 < β ∧ v = α • (k₁ - x) + β • (k₂ - x) + s • (a + r • b) := by
  refine ⟨k₁, m1, k₂, m2, ?_, (dx * v₂ - u₂ * dy) / (u₁ * v₂ - u₂ * v₁), (u₁ * dy - dx * v₁) / (u₁ * v₂ - u₂ * v₁),
    s - (dx * v₂ - u₂ * dy) / (u₁ * v₂ - u₂ * v₁) * (p₀ - x₀) - (u₁ * dy - dx * v₁) / (u₁ * v₂ - u₂ * v₁) * (q₀ - x₀), div_pos h1 hΔ, div_pos h2 hΔ, ?_⟩
  · have : det3 (k₁ - x) (k₂ - x) (a + r • b) = (u₁ * v₂ - u₂ * v₁) * det3 a b c := by rw [hx, hk₁, hk₂, hu₁, hu₂, hv₁, hv₂]; coords
    rw [this]; exact mul_ne_zero hΔ.ne' hdet
  · have e1 : k₁ - x = u₁ • b + v₁ • c + (p₀ - x₀) • (a + r • b) := by rw [hx, hk₁, hu₁, hv₁]; module
    have e2 : k₂ - x = u₂ • b + v₂ • c + (q₀ - x₀) • (a + r • b) := by rw [hx, hk₂, hu₂, hv₂]; module
    obtain ⟨α, hα⟩ : ∃ α, α = (dx * v₂ - u₂ * dy) / (u₁ * v₂ - u₂ * v₁) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = (u₁ * dy - dx * v₁) / (u₁ * v₂ - u₂ * v₁) := ⟨_, rfl⟩
    have f1 : dx = α * u₁ + β * u₂ := by rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ.ne']; ring
    have f2 : dy = α * v₁ + β * v₂ := by rw [hα, hβ, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ.ne']; ring
    rw [← hα, ← hβ, e1, e2, hv]
    nth_rewrite 1 [f1]
    rw [f2]; module

set_option maxHeartbeats 2000000 in
/-- **The sliding passage.** Let the products of `a`, `b`, `c` be `y` times the matrix `diag (l, 1, W) - t`, and look along `a + ρ l b`. The shadow is the pentagon `a`, `b`, `H - m a`, `c`, `H - m b`, with `H = h₀ a + h₁ b + h₂ c`.
The number `F` is the excess in the condition that the view with equal heights of `a` and `b` has more than one hill. The tests are `h8` (for the upper right side), `h9` and `h10` (for the corners `a` and `b`). The numbers `J` and `Q` are
the horizontal distance from `c` to `H - m b` in orthogonal coordinates, and the depth of `H - m b`.

Why: Turn about an axis in the screen, so that `a` and `b` move horizontally. Then the two upper corners move upwards with the same velocity, proportional to `F`. A spin and a horizontal turn are still free. Choose them such that `c` and
`H - m b` move along the side between them. If `F` is small, then `H - m a` and `c` still get below the other upper side. -/
theorem isRupert_of_slide (hdet : det3 a b c ≠ 0) {y l W ρ e σ κ F J Q V : ℝ} (hy : 0 < y) (hl : 0 < l) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (haa : ⟪a, a⟫ = y * (l - t)) (hbb : ⟪b, b⟫ = y * (1 - t)) (hcc : ⟪c, c⟫ = y * (W - t)) (hab : ⟪a, b⟫ = -(y * t)) (hbc : ⟪b, c⟫ = -(y * t)) (hac : ⟪a, c⟫ = -(y * t))
    (he : e * (l - t * (1 + l)) = t * l) (hσ : σ = (1 - ρ) * e) (hσ0 : 0 ≤ σ) (hκ : κ = 1 + ρ ^ 2 * l + (1 - ρ) * σ) (hV : V = (W - e) * κ)
    (hm : 0 < m) (h2 : m < h₂) (h2' : h₂ < 1)
    (hF : F * l = (h₀ + h₁ - m - 1) * l - (1 + l) * (t * (h₀ + h₁ + h₂ - m - 1))) (hF0 : 0 ≤ F)
    (hX : 1 - h₂ < h₁ - ρ * l * (h₀ - m)) (hZ : (1 - h₂) * (ρ * l) < ρ * l * h₀ - (h₁ - m))
    (hi0 : h₀ + h₁ + h₂ - m - 1 < h₀ * (1 + ρ * l)) (hi1 : ρ * l * (h₀ + h₁ + h₂ - m - 1) < h₁ * (1 + ρ * l))
    (hJ : J = ρ * l * h₀ - (h₁ - m) - σ * (1 - h₂)) (hJ0 : 0 < J) (hQ : Q = l * h₀ + ρ * l * (h₁ - m) - t * (h₀ + h₁ + h₂ - m - 1) * (1 + ρ * l))
    (h8 : κ * (F * (1 + F)) < (1 - ρ) * (J - (1 - ρ) * (W - e) * (1 - h₂) ^ 2))
    (h9 : l * (J ^ 2 + V * (1 - h₂) ^ 2) < ((ρ * l - σ) * J + V * (1 - h₂)) * Q)
    (h10 : V * (1 - h₂) * Q < (1 + σ) * J * Q + ρ * l * (J ^ 2 + V * (1 - h₂) ^ 2)) : IsRupert (solid a b c h₀ h₁ h₂ m) := by
  obtain ⟨r, hr⟩ : ∃ r, r = ρ * l := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = h₀ + h₁ + h₂ - m - 1 := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 1 - h₂ := ⟨_, rfl⟩
  obtain ⟨X, hX'⟩ : ∃ X, X = h₁ - r * (h₀ - m) := ⟨_, rfl⟩
  obtain ⟨Z, hZ'⟩ : ∃ Z, Z = r * h₀ - (h₁ - m) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact mul_pos hρ0 hl
  have hr1 : 0 < 1 + r := by linarith only [hm, h2, h2', hr0]
  have hrl : 0 < l - r := by rw [hr]; linarith only [mul_pos hl (sub_pos.2 hρ1)]
  have hc : h₂ = 1 - γ := by linarith only [hγ]
  have hγ0 : 0 < γ := by linarith
  have hc0 : 0 < h₂ := by linarith
  rw [← hr, ← hR] at hi0 hi1 hQ
  rw [← hR] at hF
  rw [← hr, ← hγ] at hX hZ hJ h9 h10
  rw [← hγ] at h8
  rw [← hX'] at hX
  rw [← hZ'] at hZ hJ
  have hκ0 : 0 < κ := by rw [hκ]; have := mul_nonneg (sub_pos.2 hρ1).le hσ0; positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (l - r) / (1 + r) := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; exact div_pos hrl hr1
  have hN1 : N * (1 + r) = l - r := by rw [hN]; exact div_mul_cancel₀ _ hr1.ne'
  obtain ⟨K, hK⟩ : ∃ K, K = r + N + N * σ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; have := mul_nonneg hN0.le hσ0; linarith
  have hK1 : K * (1 + r) = l * κ := by
    rw [hK, hκ]; linear_combination (1 + σ) * hN1 + (r + ρ * l - σ) * hr
  have hXZ : X + Z = m * (1 + r) := by rw [hX', hZ']; ring
  -- the first test in terms of the velocities
  have h8' : K ^ 2 * (F * (1 + F)) < N * J * K - N ^ 2 * V * γ ^ 2 := by
    have hp : 0 < l / (1 + r) := div_pos hl hr1
    have e1 : K = l / (1 + r) * κ := by rw [div_mul_eq_mul_div, eq_div_iff hr1.ne', hK1]
    have e2 : N = l / (1 + r) * (1 - ρ) := by rw [div_mul_eq_mul_div, eq_div_iff hr1.ne', hN1, hr]; ring
    rw [e1, e2, hV]
    generalize l / (1 + r) = p at hp ⊢
    have := mul_lt_mul_of_pos_left h8 (mul_pos (mul_pos hp hp) hκ0)
    linarith only [this]
  -- the common upward velocity
  have hE : e * (h₂ + F) = t * R := by
    refine mul_right_cancel₀ hl.ne' ?_
    linear_combination R * he + e * hF - e * l * hR
  have hE1 : (h₀ + h₁ - m - 1 - F) * (r + N) = t * R * (1 + r) + N * ((1 - ρ) * (t * R)) := by
    refine mul_right_cancel₀ hl.ne' ?_
    linear_combination -(r + N) * hF + t * R * hN1 - t * R * N * hr
  have hE2 : N * σ * (h₂ + F) = N * ((1 - ρ) * (t * R)) := by rw [hσ]; linear_combination N * (1 - ρ) * hE
  have dyA : l * (h₀ - m) + r * h₁ - t * (1 + r) * R + N * (X - σ * h₂) - (r + N) = F * K := by
    rw [hX', hK]; linear_combination hE1 - hE2 - (h₀ - m) * hN1
  have dyA' : l * h₀ + r * (h₁ - m) - t * (1 + r) * R + N * (-Z - σ * h₂) - (r + N) = F * K := by
    linear_combination dyA - N * hXZ - m * hN1
  have hQ1 : Q = K * (1 + F) + N * J := by
    rw [hQ, hJ]; linear_combination dyA' - hK + N * σ * hc
  have hQ0 : 0 < Q := by rw [hQ1]; have := mul_pos hN0 hJ0; positivity
  obtain ⟨I, hI⟩ : ∃ I, I = X + σ * γ := ⟨_, rfl⟩
  have hσγ := mul_nonneg hσ0 hγ0.le
  have hIJ : 0 < I + J := by rw [hI, hJ]; linarith only [hi0, hR, hγ, hX, hZ']
  obtain ⟨P, hP⟩ : ∃ P, P = l * (h₀ - m) + r * h₁ - t * (1 + r) * R := ⟨_, rfl⟩
  have hP1 : Q - P = N * (I + J) := by
    rw [hP, hQ, hI, hJ]; linear_combination -N * hXZ - m * hN1
  obtain ⟨lam, C, g1, g2, g3, g4, g5⟩ := exists_free (l := l) (r := r) (c := h₂) (γ := γ) (σ := σ) (N := N) (K := K) (F := F) (V := V) (J := J) (I := I) (P := P) (Q := Q)
    hγ0 hc hN0 hQ0 hIJ hQ1 hP1 (by rw [hK]; linear_combination -hN1) (by rw [hK]; ring) h8' h9 h10
  have hFK : 0 ≤ F * K := mul_nonneg hF0 hK0.le
  -- the weak inequalities at the corners, in the coordinates of the screen
  have A1 : γ * (lam * P - N * V * h₂ + C + σ * (F * K)) + X * (F * K) < 0 := by rw [hI] at g5; linarith only [g5]
  have A2 : 0 < -(h₂ * (lam * P - N * V * h₂ + C + σ * (F * K))) - (1 - X) * (F * K) := by
    have h : 0 ≤ (F * K) * (X - γ) := mul_nonneg hFK (by linarith only [hX])
    refine pos_of_mul_pos_right (a := γ) ?_ hγ0.le
    have := mul_lt_mul_of_pos_left A1 hc0
    rw [hc] at this ⊢
    linarith only [h, this]
  have B1 : γ * (C - N * V - σ * K) + X * -K < 0 := by
    have := mul_pos hIJ hK0
    rw [hI] at this; linarith only [g3, this]
  have B2 : γ * (C - N * V - σ * K) - Z * -K = 0 := by rw [hJ] at g3; linarith only [g3]
  have C1 : γ * (lam * Q - N * V * h₂ + C + σ * (F * K)) - Z * (F * K) = 0 := by rw [hJ] at g4; linarith only [g4]
  have C2 : 0 ≤ (Z - r) * (F * K) + h₂ * (lam * Q - N * V * h₂ + C + σ * (F * K)) := by
    refine nonneg_of_mul_nonneg_right (a := γ) ?_ hγ0
    have : γ * ((Z - r) * (F * K) + h₂ * (lam * Q - N * V * h₂ + C + σ * (F * K))) = (F * K) * (Z - γ * r) := by
      rw [hc] at C1 ⊢; linear_combination (1 - γ) * C1
    rw [this]; exact mul_nonneg hFK (by linarith only [hZ])
  -- a small additional translation
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨E1, E2⟩, E3⟩, E4⟩, E5⟩, E6⟩, E7⟩, E8⟩, hε⟩ := (((((((((eventually_add_pos ((lam * l + C) * h₂) h₂ (-(r - Z)) (.inl (mul_pos g2 hc0))).and
    (eventually_add_pos (-(lam * r + C) * h₂) (-h₂) (X - 1) (.inl (mul_pos (by linarith only [g1]) hc0)))).and
    (eventually_add_pos _ (-h₂) (-(1 - X)) (.inl A2))).and
    (eventually_add_pos (-(γ * (lam * P - N * V * h₂ + C + σ * (F * K)) + X * (F * K))) (-γ) (-X) (.inl (by linarith only [A1])))).and
    (eventually_add_pos (-(γ * (C - N * V - σ * K) + X * -K)) (-γ) (-X) (.inl (by linarith only [B1])))).and
    (eventually_add_pos (γ * (C - N * V - σ * K) - Z * -K) γ (-Z) (.inr ⟨B2.ge, hγ0⟩))).and
    (eventually_add_pos (γ * (lam * Q - N * V * h₂ + C + σ * (F * K)) - Z * (F * K)) γ (-Z) (.inr ⟨C1.ge, hγ0⟩))).and
    (eventually_add_pos ((Z - r) * (F * K) + h₂ * (lam * Q - N * V * h₂ + C + σ * (F * K))) h₂ (Z - r) (.inr ⟨C2, hc0⟩))).and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε
  have hε2 : 0 < ε ^ 2 := by positivity
  obtain ⟨ω, hω⟩ := exists_slide (W := W) hy.ne' hl.ne' haa hbb hcc hab hbc hac he hσ hκ lam N
  rw [← hr, ← hV] at hω
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ³, τ = ((lam + σ) * (t * (1 + r)) + C - σ * (r + N) + ε) • b + (t * (1 + r) - (r + N) + ε ^ 2) • c := ⟨_, rfl⟩
  have vel : ∀ (x : ℝ³) (x₀ x₁ x₂ D dy : ℝ), x = x₀ • a + x₁ • b + x₂ • c → D = l * x₀ + r * x₁ - t * (1 + r) * (x₀ + x₁ + x₂ - 1) → D + N * (x₁ - r * x₀ - σ * x₂) - (r + N) = dy →
      ∃ s : ℝ, cross ω x + τ = (lam * D - N * V * x₂ + C + σ * dy + ε) • b + (dy + ε ^ 2) • c + s • (a + r • b) := by
    intro x x₀ x₁ x₂ D dy hx hD hdy
    obtain ⟨s, hs⟩ := hω x₀ x₁ x₂
    refine ⟨s, ?_⟩
    rw [hx, hs, hτ, ← hdy, hD]; module
  have hdw : det3 (b - a) (c - a) (a + r • b) = (1 + r) * det3 a b c := by coords
  have hV0 := solid_interior (h₀ := h₀) (h₁ := h₁) (h₂ := h₂) (m := m) hdet
  have ma : a ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mb : b ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mc : c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mA : (h₀ - m) • a + h₁ • b + h₂ • c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have mA' : h₀ • a + (h₁ - m) • b + h₂ • c ∈ solid a b c h₀ h₁ h₂ m := by simp [solid]
  have ea : a = (1 : ℝ) • a + (0 : ℝ) • b + (0 : ℝ) • c := by module
  have eb : b = (0 : ℝ) • a + (1 : ℝ) • b + (0 : ℝ) • c := by module
  have ec : c = (0 : ℝ) • a + (0 : ℝ) • b + (1 : ℝ) • c := by module
  have hw : a + r • b ≠ 0 := fun h => by rw [h] at hdw; exact mul_ne_zero hr1.ne' hdet (by rw [← hdw]; simp [det3])
  refine isRupert_of_inward hV0 hw c ω τ fun x hx => ?_
  simp only [solid, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx | hx | hx | hx | hx <;> rw [hx]
  · -- the tip is on the lower side, and strictly inside after the tilt
    left
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    have hS : 0 < 1 + r + δ := by linarith only [hm, h2, h2', hr0, hδ]
    refine under_tri hV0 ma mb mc (X := r / (1 + r + δ)) (Y := δ / (1 + r + δ)) (r := -(1 / (1 + r + δ))) ?_ ?_ (by positivity) (by positivity) ?_
    · have : det3 (b - a) (c - a) (a + r • b + δ • c) = (1 + r + δ) * det3 a b c := by coords
      rw [this]; exact mul_ne_zero hS.ne' hdet
    · match_scalars <;> field_simp <;> ring
    · rw [← add_div, div_lt_one hS]; linarith only [hm, h2, h2']
  · obtain ⟨s, hs⟩ := vel a 1 0 0 l 0 ea (by ring) (by linear_combination -hN1)
    refine .inr (corner hdet (dx := lam * l - N * V * 0 + C + σ * 0 + ε) (dy := 0 + ε ^ 2) (u₁ := 1 + r) (v₁ := 0) (u₂ := r - Z) (v₂ := h₂) ea eb rfl mb mA' hs (by ring) (by ring) (by rw [hZ']; ring) (by ring) ?_ ?_ ?_)
    · have := mul_pos hr1 hc0; linarith only [this]
    · linarith only [E1]
    · have := mul_pos hr1 hε2; linarith only [this]
  · obtain ⟨s, hs⟩ := vel b 0 1 0 r 0 eb (by ring) (by ring)
    refine .inr (corner hdet (dx := lam * r - N * V * 0 + C + σ * 0 + ε) (dy := 0 + ε ^ 2) (u₁ := X - 1) (v₁ := h₂) (u₂ := -(1 + r)) (v₂ := 0) eb rfl ea mA ma hs (by rw [hX']; ring) (by ring) (by ring) (by ring) ?_ ?_ ?_)
    · have := mul_pos hr1 hc0; linarith only [this]
    · have := mul_pos hr1 hε2; linarith only [this]
    · linarith only [E2]
  · obtain ⟨s, hs⟩ := vel c 0 0 1 0 (-K) ec (by ring) (by rw [hK]; ring)
    refine .inr (corner hdet (dx := lam * 0 - N * V * 1 + C + σ * -K + ε) (dy := -K + ε ^ 2) (u₁ := -Z) (v₁ := -γ) (u₂ := X) (v₂ := -γ) ec rfl rfl mA' mA hs (by rw [hZ']; ring) (by rw [hγ]; ring) (by rw [hX']; ring) (by rw [hγ]; ring) ?_ ?_ ?_)
    · have := mul_pos hγ0 (mul_pos hm hr1); rw [← hXZ] at this; linarith only [this]
    · linarith only [E5]
    · linarith only [B2, C1, E7]
  · obtain ⟨s, hs⟩ := vel _ (h₀ - m) h₁ h₂ P (F * K) rfl (by rw [hP, hR]; ring) (by rw [← dyA, hP, hX'])
    refine .inr (corner hdet (dx := lam * P - N * V * h₂ + C + σ * (F * K) + ε) (dy := F * K + ε ^ 2) (u₁ := -X) (v₁ := γ) (u₂ := 1 - X) (v₂ := -h₂) rfl ec eb mc mb hs (by rw [hX']; ring) (by rw [hγ]) (by rw [hX']; ring) (by ring) ?_ ?_ ?_)
    · have : -X * -h₂ - (1 - X) * γ = X - γ := by rw [hc]; ring
      rw [this]; linarith only [hX]
    · linarith only [E3]
    · linarith only [E4]
  · obtain ⟨s, hs⟩ := vel _ h₀ (h₁ - m) h₂ Q (F * K) rfl (by rw [hQ, hR]; ring) (by rw [← dyA', hQ, hZ']; ring)
    refine .inr (corner hdet (dx := lam * Q - N * V * h₂ + C + σ * (F * K) + ε) (dy := F * K + ε ^ 2) (u₁ := Z - r) (v₁ := -h₂) (u₂ := Z) (v₂ := γ) rfl ea ec ma mc hs (by rw [hZ']; ring) (by ring) (by rw [hZ']; ring) (by rw [hγ]) ?_ ?_ ?_)
    · have : (Z - r) * γ - Z * -h₂ = Z - γ * r := by rw [hc]; ring
      rw [this]; linarith only [hZ]
    · linarith only [E7]
    · linarith only [E8]
  · -- the lowest vertex of the second triangle is strictly inside the shadow of `a b c`
    left
    have : Under (solid a b c h₀ h₁ h₂ m) (a + r • b) (h₀ • a + h₁ • b + (h₂ - m) • c) := by
      have k0 : R / (1 + r) < h₀ := by rw [div_lt_iff₀ hr1]; exact hi0
      have k1 : r * (R / (1 + r)) < h₁ := by rw [← mul_div_assoc, div_lt_iff₀ hr1]; exact hi1
      have k2 : R / (1 + r) * (1 + r) = h₀ + h₁ + h₂ - m - 1 := by rw [div_mul_cancel₀ _ hr1.ne', hR]
      obtain ⟨S, hS⟩ : ∃ S, S = R / (1 + r) := ⟨_, rfl⟩
      rw [← hS] at k0 k1 k2
      refine under_tri hV0 ma mb mc (by rw [hdw]; exact mul_ne_zero hr1.ne' hdet) (X := h₁ - r * S) (Y := h₂ - m) (r := S) ?_
        (by linarith only [k1]) (by linarith only [h2]) (by linarith only [k2, k0])
      have : h₀ = 1 - (h₁ - r * S) - (h₂ - m) + S := by linarith only [k2]
      nth_rewrite 1 [this]; module
    exact this.eventually (tendsto_view _ _) tendsto_const_nhds

/-- The third weight is larger than the number `e`, since the products come from vectors. -/
theorem lt_weight (hdet : det3 a b c ≠ 0) {y l W e : ℝ} (hy : 0 < y) (hl : l ≠ 0) (haa : ⟪a, a⟫ = y * (l - t)) (hbb : ⟪b, b⟫ = y * (1 - t)) (hcc : ⟪c, c⟫ = y * (W - t))
    (hab : ⟪a, b⟫ = -(y * t)) (hbc : ⟪b, c⟫ = -(y * t)) (hac : ⟪a, c⟫ = -(y * t)) (he : e * (l - t * (1 + l)) = t * l) : e < W := by
  have hba := (real_inner_comm a b).trans hab
  have hcb := (real_inner_comm b c).trans hbc
  have hca := (real_inner_comm a c).trans hac
  obtain ⟨e', he'⟩ : ∃ e', e' = e / l := ⟨_, rfl⟩
  have hel : e = e' * l := by rw [he']; field_simp
  have he2 : e' * (l - t * (1 + l)) = t := mul_right_cancel₀ hl (by rw [← he, hel]; ring)
  have h0 : e' • a + e • b + c ≠ 0 := fun h => hdet (by
    have : det3 a b (e' • a + e • b + c) = det3 a b c := by coords
    rw [← this, h]; simp [det3])
  have h1 := real_inner_self_pos.2 h0
  have h2 : ⟪e' • a + e • b + c, e' • a + e • b + c⟫ = y * (W - e) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, haa, hbb, hcc, hab, hbc, hac, hba, hcb, hca]
    rw [hel]; linear_combination y * (e' + e' * l + 1) * he2
  rw [h2] at h1
  linarith [pos_of_mul_pos_right h1 hy.le]

end MinimalityExtra.ParallelTriangles

end
