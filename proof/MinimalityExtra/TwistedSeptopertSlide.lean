module

public import MinimalityExtra.TwistedSeptopertSplit

/-!
# Twisted solids: motions with vertices that slide along the shadow

This module continues `MinimalityExtra.TwistedSeptopert` and `MinimalityExtra.TwistedSeptopertSplit`: an apex `O` and two triangles
`A₁ A₂ A₃`, `B₁ B₂ B₃`, seen along `A₂ A₃`. The shadow is the pentagon `O, A, B₁, B₂, A₁`. Here are the solids whose sides `A B₁` and
`B₂ A₁` do not converge downward (`Level.wide`), and the solids where `O A₁` is perpendicular to both `O A` and `A₁ B₂`
(`Level.nearRight`). For some of them the view along `A₂ A₃` has no inward motion. Then a motion in this view moves some vertices
along sides of the shadow and the others inward. It becomes inward after a small tilt of the view and a small correction of the
motion (`hasInwardMotion_of_slide`).
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality Minimality.EdgeShadow

@[expose] public section

namespace MinimalityExtra.TwistedSeptopert

/-! ### Motions near a view -/

/-- **Motions near a view, where vertices slide along sides.** The view `d` is tilted to `d + ε v`. The motion moves the point `x` by
`m x = ⟪x - o, d⟫ u + ρ d × (x - o)`, with corrections of the order of `ε`: from the tilt, and from `u'`, `ρ'`, `t`. For each
vertex `x` and each normal `n` of `d` one of four reasons shows that near `n` the motion is inward at `x`, or that `x` is not on the rim
there. The last reason is for a vertex `x` that moves at `ε = 0` along the rim, in the direction of another vertex `y`. (Or it does not
move, if `σ = 0`.) Then the terms of order `ε` decide. -/
theorem hasInwardMotion_of_slide {V : Finset ℝ³} {o d u u' v t p₁ p₂ p₃ : ℝ³} {ρ ρ' : ℝ} (hd : d ≠ 0)
    (h1 : p₁ ∈ V) (h2 : p₂ ∈ V) (h3 : p₃ ∈ V) (hdet : Minimality.det3 (p₂ - p₁) (p₃ - p₁) d ≠ 0)
    (h : ∀ x ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ⟪n, d⟫ = 0 →
      (∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫) ∨
      (∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s * ⟪n, v⟫ < 0) ∨
      ⟪n, ⟪x - o, d⟫ • u + ρ • Minimality.cross d (x - o)⟫ < 0 ∨
      (∃ y ∈ V, ∃ σ δ : ℝ, 0 ≤ σ ∧ ⟪x - o, d⟫ • u + ρ • Minimality.cross d (x - o) = σ • (y - x) - δ • d ∧
        ⟪x - o, v⟫ * ⟪n, u⟫ + δ * ⟪n, v⟫ + ⟪n, ⟪x - o, d⟫ • u' + ρ' • Minimality.cross d (x - o) + t⟫ < 0)) :
    HasInwardMotion V := by
  classical
  have ex : ∀ (n x : ℝ³), ⟪n, ⟪x - o, d⟫ • u + ρ • Minimality.cross d (x - o)⟫ =
      ⟪x - o, d⟫ * ⟪n, u⟫ + ρ * ⟪n, Minimality.cross d (x - o)⟫ := fun n x => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ex' : ∀ (n x : ℝ³), ⟪n, ⟪x - o, d⟫ • u' + ρ' • Minimality.cross d (x - o) + t⟫ =
      ⟪x - o, d⟫ * ⟪n, u'⟫ + ρ' * ⟪n, Minimality.cross d (x - o)⟫ + ⟪n, t⟫ := fun n x => by
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- the statement near one normal
  have loc : ∀ n ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ∀ x ∈ V, 0 < z.1 →
      ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) →
      ⟪x - o, d + z.1 • v⟫ * ⟪z.2, u + z.1 • u'⟫ + (ρ + z.1 * ρ') * ⟪z.2, Minimality.cross d (x - o)⟫ +
        z.1 * ⟪z.2, t⟫ < 0 := by
    intro n hn
    have hn1 : ‖n‖ = 1 := by simpa using hn
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, n) < 0 → ∀ᶠ z in 𝓝 ((0 : ℝ), n), g z < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hnd : ⟪n, d⟫ = 0
    swap
    · have : ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ⟪z.2, d + z.1 • v⟫ ≠ 0 := by
        have hc : Continuous fun z : ℝ × ℝ³ => ⟪z.2, d + z.1 • v⟫ := by fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using hnd)
      exact this.mono fun z hz _ h0 => absurd h0 hz
    have hnv : ∀ z : ℝ × ℝ³, ⟪z.2, d + z.1 • v⟫ = 0 → ⟪z.2, d⟫ = -(z.1 * ⟪z.2, v⟫) := by
      intro z hz
      rw [inner_add_right, real_inner_smul_right] at hz
      linarith
    rcases h x hx n hn1 hnd with ⟨y, hy, hlt⟩ | ⟨y, hy, s, hs, hlt⟩ | hlt | ⟨y, hy, σ, δ, hσ, he, hlt⟩
    · have := pos (fun z => ⟪z.2, x⟫ - ⟪z.2, y⟫) (by fun_prop) (by simpa using hlt)
      exact this.mono fun z hz _ _ hmax => absurd (hmax y hy) (by linarith)
    · have := pos (fun z => s * ⟪z.2, v⟫) (by fun_prop) hlt
      refine this.mono fun z hz h0 hw hmax => ?_
      have h1 := le_of_mem_convexHull hy hmax
      have h2 : ⟪z.2, y - x⟫ = s * ⟪z.2, d⟫ := by rw [hs, real_inner_smul_right]
      rw [inner_sub_right, hnv z hw] at h2
      nlinarith only [hz, h0, h1, h2]
    · refine (pos (fun z => ⟪x - o, d + z.1 • v⟫ * ⟪z.2, u + z.1 • u'⟫ +
        (ρ + z.1 * ρ') * ⟪z.2, Minimality.cross d (x - o)⟫ + z.1 * ⟪z.2, t⟫) (by fun_prop) ?_).mono fun z hz _ _ _ => hz
      rw [ex] at hlt
      simpa only [zero_smul, add_zero, zero_mul] using hlt
    · rw [ex'] at hlt
      refine (pos (fun z => ⟪x - o, v⟫ * ⟪z.2, u⟫ + δ * ⟪z.2, v⟫ + (⟪x - o, d⟫ * ⟪z.2, u'⟫ +
        ρ' * ⟪z.2, Minimality.cross d (x - o)⟫ + ⟪z.2, t⟫) + z.1 * (⟪x - o, v⟫ * ⟪z.2, u'⟫)) (by fun_prop)
        (by simpa only [zero_mul, add_zero] using hlt)).mono fun z hz' h0 hw hmax => ?_
      have h4 : ⟪x - o, d⟫ * ⟪z.2, u⟫ + ρ * ⟪z.2, Minimality.cross d (x - o)⟫ =
          σ * (⟪z.2, y⟫ - ⟪z.2, x⟫) + δ * (z.1 * ⟪z.2, v⟫) := by
        rw [← ex, he, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right, hnv z hw]
        ring
      have h5 := mul_nonneg hσ (sub_nonneg.2 (hmax y hy))
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have := mul_neg_of_pos_of_neg h0 hz'
      linarith
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε n => ∀ x ∈ V, 0 < ε → ⟪n, d + ε • v⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) →
      ⟪x - o, d + ε • v⟫ * ⟪n, u + ε • u'⟫ + (ρ + ε * ρ') * ⟪n, Minimality.cross d (x - o)⟫ + ε * ⟪n, t⟫ < 0) loc)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, d + ε • v ≠ 0 := by
    have hc : Continuous fun ε : ℝ => d + ε • v := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hd)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, Minimality.det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => Minimality.det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) := by
      simp only [Minimality.det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set ω := Minimality.cross (d + ε • v) (u + ε • u') + (ρ + ε * ρ') • d with hω
  refine hasInwardMotion_of_normals (ω := ω) (τ := ε • t - Minimality.cross ω o) hε2 h1 h2 h3 hε3
    fun x hx n hn hw hmax => ?_
  have e : Minimality.cross ω x + (ε • t - Minimality.cross ω o) = Minimality.cross ω (x - o) + ε • t := by
    ext i; fin_cases i <;> simp [Minimality.cross] <;> ring
  rw [e, hω, inner_turnVel _ _ _ _ _ _ _ _ hw]
  exact hε1 n (by simpa using hn) x hx hε hw hmax

/-! ### The conditions at a corner, in the plane -/

/-- The vector `(m₁, m₂)` is inside the angle from `(a₁, a₂)` to `(b₁, b₂)`. -/
def Inside (a₁ a₂ b₁ b₂ m₁ m₂ : ℝ) : Prop := 0 < a₁ * m₂ - a₂ * m₁ ∧ 0 < m₁ * b₂ - m₂ * b₁

/-- The data of `hasInwardMotion_of_slide` in the coordinates of the plane: the point `(X₀, Z₀)` and the depth `D₀` that do not move,
the direction `(u₁, u₂)` of high points, the speed `ρ` of the turn, the tilt `(v₁, v₂)`, and the corrections `u'`, `ρ'`, `t`. -/
structure Motion where
  (X₀ D₀ Z₀ u₁ u₂ ρ v₁ v₂ u₁' u₂' ρ' t₁ t₂ : ℝ)

namespace Motion

/-- The velocity at a point, first coordinate. -/
def m₁ (M : Motion) (D Z : ℝ) : ℝ := (D - M.D₀) * M.u₁ - M.ρ * (Z - M.Z₀)
/-- The velocity at a point, second coordinate. -/
def m₂ (M : Motion) (X D : ℝ) : ℝ := (D - M.D₀) * M.u₂ + M.ρ * (X - M.X₀)
/-- The correction at a point, first coordinate. The slide along a side contributes `δ v`. -/
def w₁ (M : Motion) (G X D Z δ : ℝ) : ℝ :=
  G * ((X - M.X₀) * M.v₁ + (Z - M.Z₀) * M.v₂) * M.u₁ + δ * M.v₁ + ((D - M.D₀) * M.u₁' - M.ρ' * (Z - M.Z₀) + M.t₁)
/-- The correction at a point, second coordinate. -/
def w₂ (M : Motion) (G X D Z δ : ℝ) : ℝ :=
  G * ((X - M.X₀) * M.v₁ + (Z - M.Z₀) * M.v₂) * M.u₂ + δ * M.v₂ + ((D - M.D₀) * M.u₂' + M.ρ' * (X - M.X₀) + M.t₂)

/-- The motion is inward at the corner `(X, Z)`, depth `D`, whose neighbours are `(Xa, Za)` and `(Xb, Zb)`. Either the velocity is
inside the angle, or it is `0` and the correction is inside, or it has the direction of a side and the correction points to the inner side. -/
def InwardAt (M : Motion) (G X D Z Xa Da Za Xb Db Zb : ℝ) : Prop :=
  Inside (Xa - X) (Za - Z) (Xb - X) (Zb - Z) (M.m₁ D Z) (M.m₂ X D) ∨
  (M.m₁ D Z = 0 ∧ M.m₂ X D = 0 ∧ Inside (Xa - X) (Za - Z) (Xb - X) (Zb - Z) (M.w₁ G X D Z 0) (M.w₂ G X D Z 0)) ∨
  (∃ σ, 0 < σ ∧ M.m₁ D Z = σ * (Xa - X) ∧ M.m₂ X D = σ * (Za - Z) ∧
    M.w₁ G X D Z (σ * (Da - D)) * (Za - Z) - M.w₂ G X D Z (σ * (Da - D)) * (Xa - X) < 0) ∨
  (∃ σ, 0 < σ ∧ M.m₁ D Z = σ * (Xb - X) ∧ M.m₂ X D = σ * (Zb - Z) ∧
    M.w₂ G X D Z (σ * (Db - D)) * (Xb - X) - M.w₁ G X D Z (σ * (Db - D)) * (Zb - Z) < 0)

end Motion

/-- A normal of the corner that is perpendicular to the side `a` is a positive multiple of `(a₂, -a₁)`. -/
theorem ray_fst {a₁ a₂ b₁ b₂ x z : ℝ} (hn : x ≠ 0 ∨ z ≠ 0) (ha : a₁ * x + a₂ * z = 0) (hb : b₁ * x + b₂ * z ≤ 0)
    (h : 0 < a₁ * b₂ - a₂ * b₁) : ∃ r, 0 < r ∧ x = r * a₂ ∧ z = -(r * a₁) := by
  have e1 : (a₁ * b₂ - a₂ * b₁) * x = -(b₁ * x + b₂ * z) * a₂ := by linear_combination b₂ * ha
  have e2 : (a₁ * b₂ - a₂ * b₁) * z = (b₁ * x + b₂ * z) * a₁ := by linear_combination -b₁ * ha
  refine ⟨-(b₁ * x + b₂ * z) / (a₁ * b₂ - a₂ * b₁), div_pos ?_ h, ?_, ?_⟩
  · refine neg_pos.2 (lt_of_le_of_ne hb fun h0 => ?_)
    rw [h0] at e1 e2
    exact hn.elim (· ((mul_eq_zero.1 (by linarith)).resolve_left h.ne'))
      (· ((mul_eq_zero.1 (by linarith)).resolve_left h.ne'))
  · rw [div_mul_eq_mul_div, eq_div_iff h.ne']; linarith
  · rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff h.ne']; linarith

theorem ray_snd {a₁ a₂ b₁ b₂ x z : ℝ} (hn : x ≠ 0 ∨ z ≠ 0) (ha : a₁ * x + a₂ * z ≤ 0) (hb : b₁ * x + b₂ * z = 0)
    (h : 0 < a₁ * b₂ - a₂ * b₁) : ∃ r, 0 < r ∧ x = -(r * b₂) ∧ z = r * b₁ := by
  obtain ⟨r, hr, h1, h2⟩ := ray_fst (a₁ := -b₁) (a₂ := -b₂) (b₁ := a₁) (b₂ := a₂) hn (by linarith) ha (by linarith)
  exact ⟨r, hr, by linarith, by linarith⟩

theorem Motion.InwardAt.neg {M : Motion} {G X D Z Xa Da Za Xb Db Zb x z : ℝ} (h : M.InwardAt G X D Z Xa Da Za Xb Db Zb)
    (hn : x ≠ 0 ∨ z ≠ 0) (ha : (Xa - X) * x + (Za - Z) * z ≤ 0) (hb : (Xb - X) * x + (Zb - Z) * z ≤ 0)
    (hc : 0 < (Xa - X) * (Zb - Z) - (Za - Z) * (Xb - X)) :
    M.m₁ D Z * x + M.m₂ X D * z < 0 ∨
    (∃ σ, 0 ≤ σ ∧ M.m₁ D Z = σ * (Xa - X) ∧ M.m₂ X D = σ * (Za - Z) ∧
      M.w₁ G X D Z (σ * (Da - D)) * x + M.w₂ G X D Z (σ * (Da - D)) * z < 0) ∨
    (∃ σ, 0 ≤ σ ∧ M.m₁ D Z = σ * (Xb - X) ∧ M.m₂ X D = σ * (Zb - Z) ∧
      M.w₁ G X D Z (σ * (Db - D)) * x + M.w₂ G X D Z (σ * (Db - D)) * z < 0) := by
  rcases h with h | ⟨h1, h2, h⟩ | ⟨σ, hσ, h1, h2, h⟩ | ⟨σ, hσ, h1, h2, h⟩
  · exact Or.inl (neg_of_cone hn ha hb h.1 h.2 hc)
  · refine Or.inr (Or.inl ⟨0, le_rfl, by rw [h1, zero_mul], by rw [h2, zero_mul], ?_⟩)
    rw [zero_mul]
    exact neg_of_cone hn ha hb h.1 h.2 hc
  · rcases ha.lt_or_eq with ha' | ha'
    · left
      rw [h1, h2]
      linarith [mul_neg_of_pos_of_neg hσ ha']
    · refine Or.inr (Or.inl ⟨σ, hσ.le, h1, h2, ?_⟩)
      obtain ⟨r, hr, e1, e2⟩ := ray_fst hn ha' hb hc
      generalize M.w₁ G X D Z _ = W₁ at *
      generalize M.w₂ G X D Z _ = W₂ at *
      rw [e1, e2]
      linarith [mul_neg_of_pos_of_neg hr h]
  · rcases hb.lt_or_eq with hb' | hb'
    · left
      rw [h1, h2]
      linarith [mul_neg_of_pos_of_neg hσ hb']
    · refine Or.inr (Or.inr ⟨σ, hσ.le, h1, h2, ?_⟩)
      obtain ⟨r, hr, e1, e2⟩ := ray_snd hn ha hb' hc
      generalize M.w₁ G X D Z _ = W₁ at *
      generalize M.w₂ G X D Z _ = W₂ at *
      rw [e1, e2]
      linarith [mul_neg_of_pos_of_neg hr h]

/-! ### A corner and a side -/

theorem eventually_pos_of_continuous {X : Type*} [TopologicalSpace X] {F : X → ℝ} (hF : Continuous F) {x : X} (h : 0 < F x) :
    ∀ᶠ y in 𝓝 x, 0 < F y := hF.continuousAt.eventually (lt_mem_nhds h)

/-- **A corner that rests and a side that slides along itself.** The corner is `0`; the side goes from `(L, 0)`, with depth `Δ` over the corner, to
`(L + a, k)`, with depth `-D` over the corner. There is a motion for which both ends of the side move along the side,
the lower one up and the upper one down, with a correction that pushes both ends to the inner side and moves the corner
in the given direction `(x, z)`. (The tilt is `(0, 1)`.) The motion is as close as we want to the motion of high points in the direction `(a, k)`.

If the forces at the corner and at the side cannot balance, no tilt is needed. If they do (`W = 0` in the proof), then `a < 0`, and we add a small
multiple of the motion that does not move the side to first order. -/
theorem cornerSide {L k a Δ D G : ℝ} (hL : 0 < L) (hk : 0 < k) (hΔ : 0 < Δ) (hD : 0 < D) (hG : 0 < G) (x z : ℝ)
    {P : ℝ × ℝ × ℝ → Prop} (hP : ∀ᶠ y in 𝓝 (a, k, 0), P y) :
    ∃ u₁ u₂ ρ α₁ α₂ ρ' η κ₁ κ₂ : ℝ, P (u₁, u₂, ρ) ∧ 0 < η ∧ 0 < κ₁ ∧ 0 < κ₂ ∧
      Δ * u₁ = κ₁ * a ∧ Δ * u₂ + ρ * L = κ₁ * k ∧ -D * u₁ - ρ * k = -κ₂ * a ∧ -D * u₂ + ρ * (L + a) = -κ₂ * k ∧
      (Δ * α₁ + η * x) * k - (-κ₁ * (D + Δ) + Δ * α₂ + ρ' * L + η * z) * a < 0 ∧
      (G * k * u₁ - D * α₁ - ρ' * k + η * x) * k -
        (G * k * u₂ + κ₂ * (D + Δ) - D * α₂ + ρ' * (L + a) + η * z) * a < 0 := by
  have hl : 0 < a ^ 2 + k ^ 2 := by positivity
  rcases eq_or_ne (Δ * (L * a + (a ^ 2 + k ^ 2)) + D * (L * a)) 0 with hW | hW
  · have ha : a < 0 := by
      by_contra hc
      push Not at hc
      have h1 := mul_nonneg hL.le hc
      linarith [mul_nonneg hD.le h1, mul_nonneg hΔ.le h1, mul_pos hΔ hl]
    have hc : Tendsto (fun ε : ℝ => (a + ε * (L * a * k), k - ε * (L * a * a), ε * (Δ * (a ^ 2 + k ^ 2)))) (𝓝[>] 0)
        (𝓝 (a, k, 0)) := by
      have : Continuous fun ε : ℝ => (a + ε * (L * a * k), k - ε * (L * a * a), ε * (Δ * (a ^ 2 + k ^ 2))) := by fun_prop
      have h1 := this.tendsto 0
      simp only [zero_mul, add_zero, sub_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h1 := eventually_pos (F := fun ε => D - ε * (Δ * k * L)) (by fun_prop) (by simpa using hD)
    obtain ⟨ε, ⟨hε, κ0⟩, ε0⟩ := (((hc.eventually hP).and h1).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    replace ε0 : 0 < ε := ε0
    -- the two rows without corrections, and their sum with the weights of the balance
    obtain ⟨b₁, hb₁⟩ : ∃ b, b = Δ * (1 + ε * (L * k)) * (D + Δ) * a := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂⟩ : ∃ b, b = -((D - ε * (Δ * k * L)) * (D + Δ) * a) + G * k * (ε * (L * a) * (a ^ 2 + k ^ 2)) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = -(D * b₁ + Δ * b₂) := ⟨_, rfl⟩
    have s0 : 0 < s := by
      have h2 : s = ε * Δ * L * k * ((D + Δ) ^ 2 + G * (a ^ 2 + k ^ 2)) * -a := by rw [hs, hb₁, hb₂]; ring
      rw [h2]
      have : 0 < -a := by linarith
      positivity
    obtain ⟨y, hy⟩ : ∃ y, y * (Δ * (a ^ 2 + k ^ 2)) = -s / (2 * D) - b₁ := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have hy₂ : -(D * y * (a ^ 2 + k ^ 2)) + b₂ = -s / (2 * Δ) := by
      have h3 : Δ * (-(D * y * (a ^ 2 + k ^ 2)) + b₂) = -s / 2 := by
        have h4 : D * (-s / (2 * D)) = -s / 2 := by field_simp
        linear_combination (-D) * hy - h4 + hs
      field_simp
      linarith only [h3]
    obtain ⟨η, ⟨r₁, r₂⟩, η0⟩ := (((eventually_pos (F := fun η => s / (2 * D) - η * (x * k - z * a)) (by fun_prop)
      (by simp; positivity)).and (eventually_pos (F := fun η => s / (2 * Δ) - η * (x * k - z * a)) (by fun_prop)
      (by simp; positivity))).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    refine ⟨_, _, _, y * k, -(y * a), 0, η, Δ * (1 + ε * (L * k)), D - ε * (Δ * k * L), hε, η0, by positivity, κ0,
      by ring, by ring, ?_, ?_, ?_, ?_⟩
    · linear_combination (-(ε * k)) * hW
    · linear_combination (ε * a) * hW
    · refine lt_of_eq_of_lt (b := -(s / (2 * D) - η * (x * k - z * a))) ?_ (by linarith only [r₁])
      linear_combination hy - hb₁
    · refine lt_of_eq_of_lt (b := -(s / (2 * Δ) - η * (x * k - z * a))) ?_ (by linarith only [r₂])
      linear_combination hy₂ - hb₂
  · obtain ⟨W, hW'⟩ : ∃ W, W = Δ * (L * a + (a ^ 2 + k ^ 2)) + D * (L * a) := ⟨_, rfl⟩
    rw [← hW'] at hW
    obtain ⟨c₁, hc₁⟩ : ∃ c, c = -1 - (x * k - z * a) - Δ * (D + Δ) * a := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c, c = -1 - (x * k - z * a) + D * (D + Δ) * a := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r * W = -(D * c₁ + Δ * c₂) := ⟨_, div_mul_cancel₀ _ hW⟩
    obtain ⟨y, hy⟩ : ∃ y, y * ((a ^ 2 + k ^ 2) * W) = (L * a + (a ^ 2 + k ^ 2)) * c₁ - L * a * c₂ :=
      ⟨_, div_mul_cancel₀ _ (mul_ne_zero hl.ne' hW)⟩
    have e₁ : Δ * (y * (a ^ 2 + k ^ 2)) - r * (L * a) = c₁ := by
      refine mul_right_cancel₀ hW ?_
      linear_combination Δ * hy - L * a * hr - c₁ * hW'
    have e₂ : -(D * (y * (a ^ 2 + k ^ 2))) - r * (L * a + (a ^ 2 + k ^ 2)) = c₂ := by
      refine mul_right_cancel₀ hW ?_
      linear_combination (-D) * hy - (L * a + (a ^ 2 + k ^ 2)) * hr - c₂ * hW'
    refine ⟨a, k, 0, y * k, -(y * a), r, 1, Δ, D, hP.self_of_nhds, one_pos, hΔ, hD, by ring, by ring, by ring,
      by ring, ?_, ?_⟩
    · refine lt_of_eq_of_lt (b := -1) ?_ (by norm_num)
      linear_combination e₁ + hc₁
    · refine lt_of_eq_of_lt (b := -1) ?_ (by norm_num)
      linear_combination e₂ + hc₂

/-! ### The frame -/

/-- `e`, `f`, `d` are perpendicular, and `e`, `f` have the same length. -/
structure Frame (e f d : ℝ³) (l : ℝ) : Prop where
  he : Minimality.cross d e = l • f
  hf : Minimality.cross d f = (-l) • e
  hl : l ≠ 0
  he0 : e ≠ 0

namespace Frame

variable {c e f d : ℝ³} {l : ℝ}

theorem ed (S : Frame e f d l) : ⟪e, d⟫ = 0 := by
  have := inner_cross_left d f
  rw [S.hf, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left (neg_ne_zero.2 S.hl)

theorem fd (S : Frame e f d l) : ⟪f, d⟫ = 0 := by
  have := inner_cross_left d e
  rw [S.he, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left S.hl

theorem fe (S : Frame e f d l) : ⟪f, e⟫ = 0 := by
  have := inner_cross_right d e
  rw [S.he, real_inner_smul_left] at this
  exact (mul_eq_zero.1 this).resolve_left S.hl

theorem ff (S : Frame e f d l) : ⟪f, f⟫ = ⟪e, e⟫ := by
  have h1 : ⟪Minimality.cross d e, f⟫ = -⟪Minimality.cross d f, e⟫ := by
    simp only [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [S.he, S.hf, real_inner_smul_left, real_inner_smul_left] at h1
  exact mul_left_cancel₀ S.hl (by linarith)

theorem ee (S : Frame e f d l) : 0 < ⟪e, e⟫ := real_inner_self_pos.2 S.he0

theorem hd (S : Frame e f d l) : d ≠ 0 := by
  rintro rfl
  have h1 : Minimality.cross (0 : ℝ³) e = 0 := by ext i; fin_cases i <;> simp [Minimality.cross]
  have h2 := S.he
  rw [h1] at h2
  have h3 : f = 0 := (smul_eq_zero.1 h2.symm).resolve_left S.hl
  have h4 := S.ff
  rw [h3, inner_zero_left] at h4
  exact S.ee.ne h4

theorem det (S : Frame e f d l) : Minimality.det3 e f d ≠ 0 := by
  have h1 : Minimality.det3 e f d = ⟪Minimality.cross d e, f⟫ := by
    simp only [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [h1, S.he, real_inner_smul_left, S.ff]
  exact mul_ne_zero S.hl S.ee.ne'

theorem ne (S : Frame e f d l) {n : ℝ³} (hn : ‖n‖ = 1) (hnd : ⟪n, d⟫ = 0) : ⟪n, e⟫ ≠ 0 ∨ ⟪n, f⟫ ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨r, s, t, h⟩ := EdgeShadow.exists_coords S.det n
  have h3 : ⟪n, n⟫ = 0 := by
    nth_rw 2 [h]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hnd, hc.1, hc.2]
    ring
  rw [inner_self_eq_zero.1 h3, norm_zero] at hn
  exact zero_ne_one hn

theorem depth (S : Frame e f d l) (X D Z : ℝ) : ⟪X • e + D • d + Z • f, d⟫ = D * ⟪d, d⟫ := by
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, S.ed, S.fd]
  ring

theorem tilt (S : Frame e f d l) (X D Z v₁ v₂ : ℝ) :
    ⟪X • e + D • d + Z • f, v₁ • e + v₂ • f⟫ = ⟪e, e⟫ * (X * v₁ + Z * v₂) := by
  have h1 : ⟪d, e⟫ = 0 := by rw [real_inner_comm]; exact S.ed
  have h2 : ⟪d, f⟫ = 0 := by rw [real_inner_comm]; exact S.fd
  have h3 : ⟪e, f⟫ = 0 := by rw [real_inner_comm]; exact S.fe
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3, S.fe, S.ff]
  ring

/-- The velocity of a point, in the frame. -/
theorem vel (S : Frame e f d l) (X D Z u₁ u₂ ρ : ℝ) :
    ⟪X • e + D • d + Z • f, d⟫ • ((1 / ⟪d, d⟫) • (u₁ • e + u₂ • f)) + (ρ / l) • Minimality.cross d (X • e + D • d + Z • f) =
      (D * u₁ - ρ * Z) • e + (D * u₂ + ρ * X) • f := by
  have h1 : Minimality.cross d (X • e + D • d + Z • f) = X • Minimality.cross d e + Z • Minimality.cross d f := by
    ext i; fin_cases i <;> simp [Minimality.cross] <;> ring
  have h2 : ⟪d, d⟫ ≠ 0 := (real_inner_self_pos.2 S.hd).ne'
  have hl := S.hl
  rw [S.depth, h1, S.he, S.hf]
  match_scalars
  · field_simp; ring
  · field_simp

/-- The conditions of `hasInwardMotion_of_slide` at a corner, from the conditions in the plane. -/
theorem corner (S : Frame e f d l) {M : Motion} {n : ℝ³} (hne : ⟪n, e⟫ ≠ 0 ∨ ⟪n, f⟫ ≠ 0) (hnd : ⟪n, d⟫ = 0)
    {V : Finset ℝ³} {X D Z Xa Da Za Xb Db Zb : ℝ} (ha : pt c e f d Xa Da Za ∈ V) (hb : pt c e f d Xb Db Zb ∈ V)
    (hmax : ∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, pt c e f d X D Z⟫)
    (hc : 0 < (Xa - X) * (Zb - Z) - (Za - Z) * (Xb - X))
    (h : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) X D Z Xa Da Za Xb Db Zb) :
    ⟪n, ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, d⟫ • ((1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f)) +
      (M.ρ / l) • Minimality.cross d (pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀)⟫ < 0 ∨
    ∃ y ∈ V, ∃ σ δ : ℝ, 0 ≤ σ ∧ ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, d⟫ • ((1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f)) +
      (M.ρ / l) • Minimality.cross d (pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀) = σ • (y - pt c e f d X D Z) - δ • d ∧
      ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, M.v₁ • e + M.v₂ • f⟫ * ⟪n, (1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f)⟫ +
        δ * ⟪n, M.v₁ • e + M.v₂ • f⟫ +
        ⟪n, ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, d⟫ • ((1 / ⟪d, d⟫) • (M.u₁' • e + M.u₂' • f)) +
          (M.ρ' / l) • Minimality.cross d (pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀) + (M.t₁ • e + M.t₂ • f)⟫ < 0 := by
  have ip : ∀ a b : ℝ, ⟪n, a • e + b • f⟫ = a * ⟪n, e⟫ + b * ⟪n, f⟫ := fun a b => by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have oa := hmax _ ha
  have ob := hmax _ hb
  rw [inner_pt hnd, inner_pt hnd] at oa ob
  have fin : ∀ (Y E Z' σ : ℝ), M.m₁ D Z = σ * (Y - X) → M.m₂ X D = σ * (Z' - Z) →
      M.w₁ (⟪e, e⟫ / ⟪d, d⟫) X D Z (σ * (E - D)) * ⟪n, e⟫ + M.w₂ (⟪e, e⟫ / ⟪d, d⟫) X D Z (σ * (E - D)) * ⟪n, f⟫ < 0 →
      (⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, d⟫ • ((1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f)) +
      (M.ρ / l) • Minimality.cross d (pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀) =
        σ • (pt c e f d Y E Z' - pt c e f d X D Z) - (σ * (E - D)) • d ∧
      ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, M.v₁ • e + M.v₂ • f⟫ * ⟪n, (1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f)⟫ +
        (σ * (E - D)) * ⟪n, M.v₁ • e + M.v₂ • f⟫ +
        ⟪n, ⟪pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀, d⟫ • ((1 / ⟪d, d⟫) • (M.u₁' • e + M.u₂' • f)) +
          (M.ρ' / l) • Minimality.cross d (pt c e f d X D Z - pt c e f d M.X₀ M.D₀ M.Z₀) + (M.t₁ • e + M.t₂ • f)⟫ < 0) := by
    intro Y E Z' σ h1 h2 h3
    unfold Motion.m₁ at h1
    unfold Motion.m₂ at h2
    unfold Motion.w₁ Motion.w₂ at h3
    rw [pt_sub, pt_sub, S.vel, S.vel, S.tilt, h1, h2]
    refine ⟨by module, lt_of_eq_of_lt ?_ h3⟩
    simp only [inner_add_right, real_inner_smul_right]
    ring
  rcases h.neg hne (by linarith) (by linarith) hc with h | ⟨σ, hσ, h1, h2, h3⟩ | ⟨σ, hσ, h1, h2, h3⟩
  · left
    unfold Motion.m₁ Motion.m₂ at h
    rwa [pt_sub, S.vel, ip]
  · exact Or.inr ⟨_, ha, σ, _, hσ, fin _ _ _ _ h1 h2 h3⟩
  · exact Or.inr ⟨_, hb, σ, _, hσ, fin _ _ _ _ h1 h2 h3⟩

end Frame

/-! ### The solids -/

namespace Level

variable {V : Finset ℝ³} {c e f d : ℝ³} {l h k p q m E D₁ D₂ D₃ : ℝ}

theorem frame (S : Level V c e f d l h k p q m E D₁ D₂ D₃) : Frame e f d l := ⟨S.he, S.hf, S.hl, S.he0⟩

/-- `B₃` is over or under a point of the side `B₁ B₂`. -/
theorem hideB₃ (S : Level V c e f d l h k p q m E D₁ D₂ D₃) :
    ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, 0 < s ∧ y - pt c e f d m (-D₃) (-k) = s • d := by
  have h1 := S.pm
  have h2 := S.mq
  have h3 := S.D₁0
  have h4 := S.D₂0
  have h5 := S.D₃0
  have hpq : 0 < p + q := by linarith
  have ha : 0 < (q - m) / (p + q) := div_pos (by linarith) hpq
  have hb : 0 < (m + p) / (p + q) := div_pos (by linarith) hpq
  have hab : (q - m) / (p + q) + (m + p) / (p + q) = 1 := by field_simp; ring
  refine ⟨((q - m) / (p + q)) • pt c e f d (-p) D₁ (-k) + ((m + p) / (p + q)) • pt c e f d q D₂ (-k),
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ S.hB₁) (subset_convexHull ℝ _ S.hB₂) ha.le hb.le hab,
    (q - m) / (p + q) * D₁ + (m + p) / (p + q) * D₂ + D₃, by positivity, ?_⟩
  have e1 : m = -p + (m + p) / (p + q) * (p + q) := by field_simp; ring
  have e2 : (q - m) / (p + q) = 1 - (m + p) / (p + q) := by linarith only [hab]
  rw [e2]
  generalize (m + p) / (p + q) = t at e1
  rw [e1]
  unfold pt
  module

/-- `hasInwardMotion_of_slide` for this shadow, with all conditions in the coordinates of the plane. The tilt hides one of
`A₂`, `A₃`; the other one has depth `a`. -/
theorem of_motion (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hq : h * (q - 1) < k) (M : Motion) {a : ℝ}
    (hv : 0 < M.v₂)
    (ha : (a = E ∧ Inside (1 / 2 - p) (-k) (1 / 2) h M.v₁ M.v₂) ∨
      (a = -E ∧ Inside (1 / 2 - p) (-k) (1 / 2) h (-M.v₁) (-M.v₂)))
    (hO : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) 0 0 h (-1 / 2) a 0 1 0 0)
    (hA₁ : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) 1 0 0 0 0 h q D₂ (-k))
    (hA : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) (-1 / 2) a 0 (-p) D₁ (-k) 0 0 h)
    (hB₁ : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) (-p) D₁ (-k) q D₂ (-k) (-1 / 2) a 0)
    (hB₂ : M.InwardAt (⟪e, e⟫ / ⟪d, d⟫) q D₂ (-k) 1 0 0 (-p) D₁ (-k)) :
    HasInwardMotion V := by
  have F := S.frame
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  have cA : 0 < (1 / 2 - p) * h - -k * (1 / 2) := by linarith only [S.face]
  have haV : pt c e f d (-1 / 2) a 0 ∈ V := by
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [S.hA₃, S.hA₂]
  have hdet : Minimality.det3 (pt c e f d 1 0 0 - pt c e f d 0 0 h) (pt c e f d (-1 / 2) E 0 - pt c e f d 0 0 h) d ≠ 0 := by
    have h1 : Minimality.det3 (pt c e f d 1 0 0 - pt c e f d 0 0 h) (pt c e f d (-1 / 2) E 0 - pt c e f d 0 0 h) d =
        -(3 / 2 * h) * Minimality.det3 e f d := by
      simp only [pt, Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
        conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    exact mul_ne_zero (by simp; positivity) F.det
  refine hasInwardMotion_of_slide (o := pt c e f d M.X₀ M.D₀ M.Z₀) (d := d) (u := (1 / ⟪d, d⟫) • (M.u₁ • e + M.u₂ • f))
    (u' := (1 / ⟪d, d⟫) • (M.u₁' • e + M.u₂' • f)) (v := M.v₁ • e + M.v₂ • f) (t := M.t₁ • e + M.t₂ • f)
    (ρ := M.ρ / l) (ρ' := M.ρ' / l) F.hd S.hO S.hA₁ S.hA₃ hdet fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  have hne := F.ne hn hnd
  have iv : ⟪n, M.v₁ • e + M.v₂ • f⟫ = M.v₁ * ⟪n, e⟫ + M.v₂ * ⟪n, f⟫ := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- the vertex with depth `-a` is hidden
  have hide : ∀ y, y = pt c e f d (-1 / 2) (-a) 0 → (∀ z ∈ V, ⟪n, z⟫ ≤ ⟪n, y⟫) →
      ∃ z ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, z - y = s • d ∧ s * ⟪n, M.v₁ • e + M.v₂ • f⟫ < 0 := by
    rintro y rfl hy
    refine ⟨_, subset_convexHull ℝ _ haV, 2 * a, by unfold pt; module, ?_⟩
    have o1 := hy _ S.hO
    have o2 := hy _ S.hB₁
    rw [inner_pt hnd, inner_pt hnd] at o1 o2
    rw [iv]
    rcases ha with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · have := neg_of_cone hne (by linarith only [o2]) (by linarith only [o1]) hc.1 hc.2 cA
      exact mul_neg_of_pos_of_neg (by linarith only [E0]) this
    · have := neg_of_cone hne (by linarith only [o2]) (by linarith only [o1]) hc.1 hc.2 cA
      exact mul_neg_of_neg_of_pos (by linarith only [E0]) (by linarith only [this])
  have hx' : x = pt c e f d 0 0 h ∨ x = pt c e f d 1 0 0 ∨ x = pt c e f d (-1 / 2) a 0 ∨
      x = pt c e f d (-1 / 2) (-a) 0 ∨ x = pt c e f d (-p) D₁ (-k) ∨ x = pt c e f d q D₂ (-k) ∨
      x = pt c e f d m (-D₃) (-k) := by
    rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · have := S.cover x hx; clear * - hne this; tauto
    · rw [neg_neg]; exact S.cover x hx
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (F.corner hne hnd haV S.hA₁ hmax (by linarith only [h0]) hO)
  · exact Or.inr (F.corner hne hnd S.hO S.hB₂ hmax (by linarith) hA₁)
  · exact Or.inr (F.corner hne hnd S.hB₁ S.hO hmax (by linarith) hA)
  · exact Or.inl (hide _ rfl hmax)
  · exact Or.inr (F.corner hne hnd S.hB₂ haV hmax (by linarith [mul_pos pq k0]) hB₁)
  · exact Or.inr (F.corner hne hnd S.hA₁ S.hB₁ hmax (by linarith [mul_pos pq k0]) hB₂)
  · left
    obtain ⟨y, hy, r, hr, e1⟩ := S.hideB₃
    refine ⟨y, hy, r, e1, mul_neg_of_pos_of_neg hr ?_⟩
    have o1 := hmax _ S.hO
    have o4 := hmax _ S.hB₁
    have o5 := hmax _ S.hB₂
    rw [inner_pt hnd, inner_pt hnd] at o1 o4 o5
    have h1 := S.pm
    have h2 := S.mq
    have hX : ⟪n, e⟫ = 0 := by
      apply le_antisymm
      · by_contra hc
        push Not at hc
        linarith only [o5, mul_pos (sub_pos.2 h2) hc]
      · by_contra hc
        push Not at hc
        linarith only [o4, mul_neg_of_pos_of_neg (show 0 < m + p by linarith only [h1]) hc]
    have hZ : ⟪n, f⟫ ≠ 0 := hne.resolve_left (not_not.2 hX)
    rw [hX] at o1
    rw [iv, hX, mul_zero, zero_add]
    refine mul_neg_of_pos_of_neg hv (lt_of_le_of_ne ?_ hZ)
    by_contra hc
    push Not at hc
    linarith only [o1, mul_pos (add_pos h0 k0) hc]

/-! ### The cases -/

/-- Unfolds the conditions at a corner. -/
local macro "corner_simp" : tactic =>
  `(tactic| simp only [Motion.m₁, Motion.m₂, Motion.w₁, Motion.w₂, Inside])

/-- **Right angles at `O` and `A₁`** (in the shadow, `O A` and `B₂ A₁` are perpendicular to `O A₁`). All points move
along the direction `(1 / 2, h)` of `A O`: the points `O`, `A₁` down, the others up. -/
theorem nearRight (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hh : 2 * h ^ 2 = 1) (hN : k = 2 * h * (1 - q))
    (hD : D₂ < 2 * E * (1 - q)) : HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have hf := S.face
  have pq : 0 < p + q := by linarith [S.pm, S.mq]
  have q1 : 0 < 1 - q := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg h0.le (sub_nonneg.2 (show 1 - q ≤ 0 from hc))]
  -- `D₂ = 2 (1 - q) w` with `w < E`
  obtain ⟨w, hw⟩ : ∃ w, D₂ = 2 * (1 - q) * w := ⟨D₂ / (2 * (1 - q)), by field_simp⟩
  have w0 : 0 < w := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg q1.le (neg_nonneg.2 hc)]
  have wE : w < E := by
    by_contra hc
    push Not at hc
    linarith [mul_nonneg q1.le (sub_nonneg.2 hc)]
  obtain ⟨y, y0, y1⟩ : ∃ y, 0 < y ∧ y < min D₁ (min D₂ E) := exists_between (lt_min D₁0 (lt_min D₂0 E0))
  obtain ⟨y1, y2, y3⟩ : y < D₁ ∧ y < D₂ ∧ y < E := by simpa using y1
  have hk2 : k * h = 1 - q := by rw [hN]; linear_combination (1 - q) * hh
  -- `α = (E + w) h / 2`, `ρ' = -(2 / 3) E w h`, `T` is the shift
  have hv := S.of_motion (a := E) (by linarith [mul_pos h0 q1])
    { X₀ := 0, D₀ := y, Z₀ := 0, u₁ := 1 / 2, u₂ := h, ρ := 0, v₁ := 1, v₂ := h,
      u₁' := 4 / 3 * ((E + w) * (h / 2)) * h, u₂' := -(4 / 3 * ((E + w) * (h / 2)) * (1 / 2)),
      ρ' := -(4 / 3 * (E * w * (h / 2))),
      t₁ := 4 / 3 * (-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) + y * ((E + w) * (h / 2))) * h,
      t₂ := -(4 / 3 * (-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) + y * ((E + w) * (h / 2))) * (1 / 2)) }
  have g0 : 0 < y * (E - w) := mul_pos y0 (by linarith)
  have g1 := mul_pos g0 h0
  have g2 := mul_pos g1 q1
  refine hv h0 (Or.inl ⟨rfl, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ <;> clear hv
  · dsimp only; linarith
  · dsimp only; linarith
  · refine Or.inr (Or.inr (Or.inl ⟨y, y0, ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -(y * (E - w) * h) / 4) ?_ (by linarith)
      linear_combination ((y * ((E + w) * (h / 2)) - (-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) +
        y * ((E + w) * (h / 2)))) * (2 / 3) + (-(4 / 3 * (E * w * (h / 2)))) / 2) * hh
  · refine Or.inr (Or.inr (Or.inr ⟨y / (2 * (1 - q)), by positivity, ?_, ?_, ?_⟩)) <;> corner_simp
    · field_simp; ring
    · rw [hN]; field_simp; ring
    · rw [show y / (2 * (1 - q)) * (D₂ - 0) = y * w by rw [hw]; field_simp; ring, hN]
      refine lt_of_eq_of_lt (b := -(y * (E - w) * h * (1 - q)) / 2) ?_ (by linarith)
      linear_combination (2 * (1 - q) * ((-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) +
        y * ((E + w) * (h / 2))) - y * ((E + w) * (h / 2))) * (2 / 3)) * hh
  · refine Or.inr (Or.inr (Or.inr ⟨E - y, by linarith, ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -(y * (E - w) * h) / 4) ?_ (by linarith)
      linear_combination (-(((E - y) * ((E + w) * (h / 2)) + (-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) +
        y * ((E + w) * (h / 2)))) * (2 / 3))) * hh
  · left
    corner_simp
    have := mul_pos (sub_pos.2 y1) (mul_pos pq h0)
    have := mul_pos (sub_pos.2 y1) (show 0 < h + k - 2 * h * p by linarith)
    constructor <;> linarith
  · refine Or.inr (Or.inr (Or.inl ⟨(D₂ - y) / (2 * (1 - q)), div_pos (by linarith) (by linarith), ?_, ?_, ?_⟩)) <;> corner_simp
    · field_simp; ring
    · rw [hN]; field_simp; ring
    · rw [show (D₂ - y) / (2 * (1 - q)) * (0 - D₂) = -(D₂ - y) * w by rw [hw]; field_simp; ring, hw, hN]
      refine lt_of_eq_of_lt (b := -(y * (E - w) * h * (1 - q)) / 2) ?_ (by linarith)
      linear_combination (2 * (1 - q) * (((2 * (1 - q) * w - y) * ((E + w) * (h / 2)) + (-(2 / 3 * (E * w * (h / 2))) - y * (h / 2) * ((w + E) / 2) +
        y * ((E + w) * (h / 2)))) * (2 / 3) + (-(4 / 3 * (E * w * (h / 2)))) * (1 - q))) * hh

/-- **The sides `A B₁` and `B₂ A₁` are parallel.** All points move along their direction: `O`, `A₁`, `A` down, `B₁`, `B₂` up. The tilt pushes both
sides to the inner side. -/
theorem parallel (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hp : 1 / 2 < p) (hP : p + q = 3 / 2) :
    HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have D₂0 := S.D₂0
  have hf := S.face
  obtain rfl : p = 3 / 2 - q := by linarith only [hP]
  have q1 : 0 < 1 - q := by linarith only [hp]
  obtain ⟨y, y0, y1⟩ : ∃ y, 0 < y ∧ y < min D₁ (min D₂ (E * D₂ / (E + D₁))) :=
    exists_between (lt_min D₁0 (lt_min D₂0 (by positivity)))
  obtain ⟨y1, y2, y3⟩ : y < D₁ ∧ y < D₂ ∧ y < E * D₂ / (E + D₁) := by simpa using y1
  rw [lt_div_iff₀ (by linarith only [E0, y0, y1])] at y3
  have hL : 0 < (1 - q) ^ 2 + k ^ 2 := by positivity
  obtain ⟨H, hH⟩ : ∃ H, H = ((1 - q) ^ 2 + k ^ 2) * (q - 1) * (y * (E + D₁ - D₂) - E * D₂) +
    3 / 2 * (q - 1) ^ 2 * (D₂ * (E + D₁)) := ⟨_, rfl⟩
  have H0 : 0 < H := by
    have h1 : 0 < E * D₂ - y * (E + D₁ - D₂) := by linarith only [y3, mul_pos y0 D₂0]
    have h2 := mul_pos (mul_pos hL q1) h1
    have h3 : 0 < 3 / 2 * (q - 1) ^ 2 * (D₂ * (E + D₁)) := by
      have : q - 1 ≠ 0 := by linarith only [q1]
      positivity
    rw [hH]; linarith only [h2, h3]
  obtain ⟨T, hT⟩ : ∃ T, T * k = -H / 2 - (y * D₂ * ((1 - q) ^ 2 + k ^ 2) * (q - 1) -
      y * ((q - 1) * (E + D₁ + D₂)) * ((1 - q) ^ 2 + k ^ 2) - (q - 1) * D₂ * (E + D₁) * (q - 1)) :=
    ⟨_, div_mul_cancel₀ _ k0.ne'⟩
  have hv := S.of_motion (a := -E) (by linarith only [k0, mul_pos h0 q1])
    { X₀ := 0, D₀ := y, Z₀ := 0, u₁ := 1 - q, u₂ := k, ρ := 0, v₁ := 0, v₂ := (1 - q) ^ 2 + k ^ 2,
      u₁' := (q - 1) * (E + D₁ + D₂) * k, u₂' := (q - 1) * (E + D₁ + D₂) * (q - 1),
      ρ' := -((q - 1) * D₂ * (E + D₁)), t₁ := T, t₂ := 0 }
  have g1 := mul_pos hL q1
  refine hv hL (Or.inr ⟨rfl, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ <;> clear hv
  · dsimp only; linarith only [g1]
  · dsimp only; linarith only [hL]
  · left
    corner_simp
    have := mul_pos y0 (show 0 < h + k - 2 * h * (3 / 2 - q) by linarith only [hf])
    have := mul_pos y0 (mul_pos h0 q1)
    have := mul_pos y0 k0
    constructor <;> linarith
  · refine Or.inr (Or.inr (Or.inr ⟨y, y0, ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -H / 2) ?_ (by linarith only [H0])
      linear_combination hT
  · refine Or.inr (Or.inr (Or.inl ⟨E + y, by linarith only [E0, y0], ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -H / 2) ?_ (by linarith only [H0])
      linear_combination -hT + hH
  · refine Or.inr (Or.inr (Or.inr ⟨D₁ - y, by linarith only [y1], ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -H / 2) ?_ (by linarith only [H0])
      linear_combination -hT + hH
  · refine Or.inr (Or.inr (Or.inl ⟨D₂ - y, by linarith only [y2], ?_, ?_, ?_⟩)) <;> corner_simp
    · ring
    · ring
    · refine lt_of_eq_of_lt (b := -H / 2) ?_ (by linarith only [H0])
      linear_combination hT

/-- **`B₁` and `B₂` have the same depth.** They rest, the other points move down in a direction between those of the sides `A B₁` and `B₂ A₁`. The
tilt moves `B₁` and `B₂` toward each other. -/
theorem sameDepth (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hp : 1 / 2 < p) (hq : h * (q - 1) < k)
    (hP : 3 / 2 < p + q) (hD : D₂ = D₁) : HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have hf := S.face
  subst hD
  have G0 : 0 < ⟪e, e⟫ / ⟪d, d⟫ := div_pos S.frame.ee (real_inner_self_pos.2 S.frame.hd)
  obtain ⟨x, hx, x2⟩ : ∃ x, max 0 (1 - q) < x ∧ x < p - 1 / 2 := exists_between (max_lt (by linarith only [hp]) (by linarith))
  obtain ⟨x0, x1⟩ := max_lt_iff.1 hx
  have hv := S.of_motion (a := -E) hq
  generalize ⟪e, e⟫ / ⟪d, d⟫ = G at hv G0
  have pq : 0 < p + q := by linarith
  have pq1 : 0 < p + q - 1 := by linarith
  obtain ⟨η, hη⟩ : ∃ η, η * (p + q - 1) = G * (p + q) * x / 2 := ⟨_, div_mul_cancel₀ _ pq1.ne'⟩
  have hGx : 0 < G * (p + q) * x := by positivity
  have η0 : 0 < η := by
    by_contra hc
    push Not at hc
    linarith only [hη, hGx, mul_nonneg (neg_nonneg.2 hc) pq1.le]
  have ηk := mul_pos η0 k0
  have j1 : 0 < k / 2 - h * x := by linarith only [hf, mul_pos h0 (sub_pos.2 x2)]
  have j2 : 0 < h * x + k := by positivity
  have j3 : 0 < k * (x + q - 1) := mul_pos k0 (by linarith only [x1])
  have j4 : 0 < k * (p - 1 / 2 - x) := mul_pos k0 (by linarith only [x2])
  replace hv := hv
    { X₀ := -p, D₀ := D₂, Z₀ := -k, u₁ := x, u₂ := k, ρ := 0, v₁ := -1, v₂ := 1,
      u₁' := 0, u₂' := 0, ρ' := G * k, t₁ := η * p, t₂ := η * k }
  refine hv one_pos (Or.inr ⟨rfl, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ <;> clear hv
  · dsimp only; linarith only [k0, x2, x0]
  · dsimp only; linarith only [h0]
  · left
    corner_simp
    constructor <;> linarith [mul_pos D₁0 j1, mul_pos D₁0 j2]
  · left
    corner_simp
    constructor <;> linarith only [mul_pos D₁0 j3, mul_pos D₁0 j2]
  · left
    corner_simp
    constructor <;> linarith [mul_pos (add_pos E0 D₁0) j4, mul_pos (add_pos E0 D₁0) j1]
  · right; left
    corner_simp
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linarith only [mul_pos pq ηk]
    · linarith only [ηk]
  · right; left
    corner_simp
    refine ⟨by ring, by ring, ?_, ?_⟩
    · refine lt_of_lt_of_eq (mul_pos k0 (half_pos hGx)) ?_
      linear_combination k * hη
    · linarith only [mul_pos pq ηk]

/-- **`B₂` is higher than `B₁`.** `B₁` rests, and the side `B₂ A₁` slides along itself. -/
theorem higher₂ (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hp : 1 / 2 < p) (hq : h * (q - 1) < k)
    (hP : 3 / 2 < p + q) (hD : D₁ < D₂) : HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₁0 := S.D₁0
  have hf := S.face
  have G0 : 0 < ⟪e, e⟫ / ⟪d, d⟫ := div_pos S.frame.ee (real_inner_self_pos.2 S.frame.hd)
  have hv := S.of_motion (a := -E) hq
  generalize ⟪e, e⟫ / ⟪d, d⟫ = G at hv G0
  have pq : 0 < p + q := by linarith only [hP]
  have j1 : 0 < k / 2 - h * (1 - q) := by linarith only [hf, mul_pos h0 (sub_pos.2 hP)]
  have j2 : 0 < h * (1 - q) + k := by linarith only [hq]
  have j4 : 0 < k * (p + q - 3 / 2) := mul_pos k0 (by linarith)
  have P₁ := eventually_pos_of_continuous (x := (1 - q, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    -1 / 2 * (-D₁ * y.2.1 + y.2.2 * p) + h * (-D₁ * y.1 - y.2.2 * (h + k))) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₁0 j1])
  have P₂ := eventually_pos_of_continuous (x := (1 - q, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    (-D₁ * y.1 - y.2.2 * (h + k)) * -h - (-D₁ * y.2.1 + y.2.2 * p)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₁0 j2])
  have P₃ := eventually_pos_of_continuous (x := (1 - q, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    (1 / 2 - p) * (-(E + D₁) * y.2.1 + y.2.2 * (p - 1 / 2)) + k * (-(E + D₁) * y.1 - y.2.2 * k)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos (add_pos E0 D₁0) j4])
  have P₄ := eventually_pos_of_continuous (x := (1 - q, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    (-(E + D₁) * y.1 - y.2.2 * k) * h - (-(E + D₁) * y.2.1 + y.2.2 * (p - 1 / 2)) * (1 / 2)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos (add_pos E0 D₁0) j1])
  obtain ⟨u₁, u₂, ρ, α₁, α₂, ρ', η, κ₁, κ₂, ⟨P₁, P₂, P₃, P₄⟩, η0, κ₁0, κ₂0, a₁, a₂, a₃, a₄, a₅, a₆⟩ :=
    cornerSide pq k0 (sub_pos.2 hD) D₁0 G0 p k (P₁.and (P₂.and (P₃.and P₄)))
  dsimp only at P₁ P₂ P₃ P₄
  have ηk := mul_pos η0 k0
  replace hv := hv
    { X₀ := -p, D₀ := D₁, Z₀ := -k, u₁ := u₁, u₂ := u₂, ρ := ρ, v₁ := 0, v₂ := 1,
      u₁' := α₁, u₂' := α₂, ρ' := ρ', t₁ := η * p, t₂ := η * k }
  refine hv one_pos (Or.inr ⟨rfl, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ <;> clear hv
  · dsimp only; linarith only [hp]
  · dsimp only; linarith only []
  · left
    corner_simp
    constructor <;> linarith only [P₁, P₂]
  · refine Or.inr (Or.inr (Or.inr ⟨κ₂, κ₂0, ?_, ?_, ?_⟩)) <;> corner_simp
    · linear_combination a₃
    · linear_combination a₄
    · refine lt_of_eq_of_lt ?_ a₆
      ring
  · left
    corner_simp
    constructor <;> linarith
  · right; left
    corner_simp
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linarith only [mul_pos pq ηk]
    · linarith only [ηk]
  · refine Or.inr (Or.inr (Or.inl ⟨κ₁, κ₁0, ?_, ?_, ?_⟩)) <;> corner_simp
    · linear_combination a₁
    · linear_combination a₂
    · refine lt_of_eq_of_lt ?_ a₅
      ring

/-- **`B₁` is higher than `B₂`.** `B₂` rests, and the side `B₁ A` slides along itself. This is `cornerSide` in the mirror. -/
theorem higher₁ (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hp : 1 / 2 < p) (hq : h * (q - 1) < k)
    (hP : 3 / 2 < p + q) (hD : D₂ < D₁) : HasInwardMotion V := by
  have h0 := S.h0
  have k0 := S.k0
  have E0 := S.E0
  have D₂0 := S.D₂0
  have hf := S.face
  have G0 : 0 < ⟪e, e⟫ / ⟪d, d⟫ := div_pos S.frame.ee (real_inner_self_pos.2 S.frame.hd)
  have hv := S.of_motion (a := -E) hq
  generalize ⟪e, e⟫ / ⟪d, d⟫ = G at hv G0
  have pq : 0 < p + q := by linarith only [hP]
  have j1 : 0 < k / 2 - h * (p - 1 / 2) := by linarith
  have j2 : 0 < h * (p - 1 / 2) + k := by linarith only [k0, mul_pos h0 (sub_pos.2 hp)]
  have j4 : 0 < k * (p + q - 3 / 2) := mul_pos k0 (by linarith only [hP])
  have P₁ := eventually_pos_of_continuous (x := (1 / 2 - p, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    -1 / 2 * (-D₂ * y.2.1 + y.2.2 * q) + h * (D₂ * y.1 + y.2.2 * (h + k))) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₂0 j1])
  have P₂ := eventually_pos_of_continuous (x := (1 / 2 - p, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    (D₂ * y.1 + y.2.2 * (h + k)) * -h - (-D₂ * y.2.1 + y.2.2 * q)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₂0 j2])
  have P₃ := eventually_pos_of_continuous (x := (1 / 2 - p, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    -(-D₂ * y.2.1 + y.2.2 * (q - 1)) - h * (D₂ * y.1 + y.2.2 * k)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₂0 j2])
  have P₄ := eventually_pos_of_continuous (x := (1 / 2 - p, k, (0 : ℝ))) (F := fun y : ℝ × ℝ × ℝ =>
    (D₂ * y.1 + y.2.2 * k) * -k - (-D₂ * y.2.1 + y.2.2 * (q - 1)) * (q - 1)) (by fun_prop)
    (by dsimp only; linarith only [mul_pos D₂0 j4])
  obtain ⟨u₁, u₂, ρ, α₁, α₂, ρ', η, κ₁, κ₂, ⟨P₁, P₂, P₃, P₄⟩, η0, κ₁0, κ₂0, a₁, a₂, a₃, a₄, a₅, a₆⟩ :=
    cornerSide pq k0 (sub_pos.2 hD) (add_pos E0 D₂0) G0 q k (P₁.and (P₂.and (P₃.and P₄)))
  dsimp only at P₁ P₂ P₃ P₄
  have ηk := mul_pos η0 k0
  replace hv := hv
    { X₀ := q, D₀ := D₂, Z₀ := -k, u₁ := -u₁, u₂ := u₂, ρ := -ρ, v₁ := 0, v₂ := 1,
      u₁' := -α₁, u₂' := α₂, ρ' := -ρ', t₁ := -(η * q), t₂ := η * k }
  refine hv one_pos (Or.inr ⟨rfl, ?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ <;> clear hv
  · dsimp only; linarith only [hp]
  · dsimp only; linarith only []
  · left
    corner_simp
    constructor <;> linarith only [P₁, P₂]
  · left
    corner_simp
    constructor <;> linarith only [P₃, P₄]
  · refine Or.inr (Or.inr (Or.inl ⟨κ₂, κ₂0, ?_, ?_, ?_⟩)) <;> corner_simp
    · linear_combination -a₃
    · linear_combination a₄
    · refine lt_of_eq_of_lt ?_ a₆
      ring
  · refine Or.inr (Or.inr (Or.inr ⟨κ₁, κ₁0, ?_, ?_, ?_⟩)) <;> corner_simp
    · linear_combination -a₁
    · linear_combination a₂
    · refine lt_of_eq_of_lt ?_ a₅
      ring
  · right; left
    corner_simp
    refine ⟨by ring, by ring, ?_, ?_⟩
    · linarith only [ηk]
    · linarith only [mul_pos pq ηk]

/-- **The sides `A B₁` and `B₂ A₁` do not converge downward** (`3 / 2 ≤ p + q`). The condition `hq` says that the shadow is convex at `A₁`. -/
theorem wide (S : Level V c e f d l h k p q m E D₁ D₂ D₃) (hp : 1 / 2 < p) (hq : h * (q - 1) < k)
    (hP : 3 / 2 ≤ p + q) : HasInwardMotion V := by
  rcases hP.eq_or_lt with hP | hP
  · exact S.parallel hp hP.symm
  · rcases lt_trichotomy D₁ D₂ with hD | hD | hD
    exacts [S.higher₂ hp hq hP hD, S.sameDepth hp hq hP hD.symm, S.higher₁ hp hq hP hD]

end Level

/-- **Every solid of this kind is locally Rupert.** Only the face condition `hface` is used: `B₁` is below the plane `O A₂ A₃`. -/
theorem twistedSeptopert_all {r h k ψ : ℝ} (hr : 0 < r) (h0 : 0 < h) (k0 : 0 < k) (hψ : 0 < |ψ|)
    (hψ' : |ψ| < Real.pi / 3) (hface : 2 * h * (r * Real.cos ψ) < h + k) :
    IsLocallyRupert (insert !₂[0, 0, h]
      ((univ.image fun j : Fin 3 => !₂[Real.cos (2 * Real.pi * j / 3), Real.sin (2 * Real.pi * j / 3), 0]) ∪
        univ.image fun j : Fin 3 => !₂[r * Real.cos (Real.pi + ψ + 2 * Real.pi * j / 3),
          r * Real.sin (Real.pi + ψ + 2 * Real.pi * j / 3), -k])) :=
  twistedSeptopert_of (fun _ _ _ _ _ _ _ _ _ _ _ _ hh hN hD S => S.nearRight hh hN hD)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hP hp hq S => S.wide hp hq hP) hr h0 k0 hψ hψ' hface

theorem _root_.MinimalityExtra.twistedSeptopertIsLocallyRupert : MinimalityExtra.TwistedSeptopertIsLocallyRupert :=
  fun _ _ _ _ hr h0 k0 hψ hψ' hface => MinimalityExtra.TwistedSeptopert.twistedSeptopert_all hr h0 k0 hψ hψ' hface

end MinimalityExtra.TwistedSeptopert
