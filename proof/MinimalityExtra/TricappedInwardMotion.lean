module

public import MinimalityExtra.TricappedShearAndRotation

@[expose] public section

/-!
# Inward motions for outlines with six corners

Proof of `HexagonalOutlinesWithFourContactsThatCanBeReleasedAreLocallyRupert`, and two further tests. Any solid with a known outline:

* `inwardMotion_of_outline`, `inwardMotion_of_covectors`: an inward motion from the velocities seen perpendicular to the view, at both ends of
  every side.
* `isLocallyRupert_of_contacts`: an outline `l M w L m W`, a motion with four contacts which are then released; eight strict inequalities.
* `isLocallyRupert_of_shear`: the same outline, a shear about the level of `M`.

For a tetrahedron `0123` with three caps, in the letters of `TricappedRowsOfSixNumberings`: `l = 1`, `m = 2`, `w = 3`, `W = 4`, `L = 5`,
`M = 6` are vertices.

* `outline_pencil`: the outline is `2 5 3 6 1 4` in the views `l + y m + z w` with `y, z ≥ 0`, where `l`, `m`, `w` are here the edges from
  the hub `0`; `isLocallyRupert_of_contacts_pencil` there.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews

namespace MinimalityExtra.ThreeCapMotion

open MinimalityExtra.ShearAndRotation
open MinimalityExtra.LeverPentagon (S Ccw ccw_or)

/-! ### Any solid -/

/-- The inner product of the parts of `a` and `y` perpendicular to `u`, times `⟪u, u⟫`. -/
noncomputable def perp (u a y : ℝ³) : ℝ := ⟪u, u⟫ * ⟪a, y⟫ - ⟪a, u⟫ * ⟪u, y⟫

theorem det3_velocity (a p u β γ : ℝ³) (lam : ℝ) :
    det3 a (Minimality.cross (-(lam • u) + (⟪u, u⟫ • β - ⟪u, β⟫ • u)) p + -Minimality.cross u γ) u = -perp u a (lam • p + ⟪u, p⟫ • β + γ) := by
  simp only [perp, det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.sub_apply,
    PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **A motion given by the velocities on the screen.** Let `r` be the outline in the view `u`. A side of the outline is taken from its end to its
    beginning, and the velocity
of a vertex `v` is `lam x v + ⟪u, x v⟫ β + γ`, seen perpendicular to `u`. If the velocities point to these sides at both ends, the solid has an
    inward motion. -/
theorem inwardMotion_of_outline {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n} (hk : 2 ≤ k) (hr : Function.Injective r) {u β γ : ℝ³} {lam : ℝ}
    (hO : HasOutline x u r) (h : ∀ i, ∀ v, v = r i ∨ v = r (i + 1) → 0 < perp u (x (r i) - x (r (i + 1))) (lam • x v + ⟪u, x v⟫ • β + γ)) :
    Minimality.HasInwardMotion (univ.image x) := by
  have flip : ∀ a b : ℝ³, ∀ v, perp u (a - b) v = -perp u (b - a) v := fun a b v => by
    unfold perp; rw [← neg_sub b a, inner_neg_left, inner_neg_left]; ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω = -(lam • u) + (⟪u, u⟫ • β - ⟪u, β⟫ • u) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -Minimality.cross u γ := ⟨_, rfl⟩
  have key : ∀ i v, det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + τ) u =
      perp u (x (r i) - x (r (i + 1))) (lam • x v + ⟪u, x v⟫ • β + γ) := fun i v => by
    rw [hω, hτ, det3_velocity, flip (x (r i))]
  rcases ccw_or hk hr hO with hC | hC
  · refine motion_of_ccw hk hr hC (ω := ω) (τ := τ) fun i => ?_
    exact ⟨(key i _).symm ▸ h i _ (Or.inl rfl), (key i _).symm ▸ h i _ (Or.inr rfl)⟩
  · have neg : ∀ a p : ℝ³, det3 a (Minimality.cross (-ω) p + -τ) (-u) = det3 a (Minimality.cross ω p + τ) u := fun a p => by
      simp only [det3, Minimality.cross, PiLp.add_apply, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    refine motion_of_ccw hk hr hC (ω := -ω) (τ := -τ) fun i => ?_
    rw [neg, neg]
    exact ⟨(key i _).symm ▸ h i _ (Or.inl rfl), (key i _).symm ▸ h i _ (Or.inr rfl)⟩

/-- The comparison of the vertex `v` with the side `d`, for the motion that is given by `lam`, `c`, `f`, with the vertex `p` as the origin. -/
noncomputable def comparison (u c f p d v : ℝ³) (lam : ℝ) : ℝ := lam * ⟪d, v - p⟫ - ⟪c, d⟫ * ⟪u, v - p⟫ + ⟪f, d⟫

/-- **A motion given by two linear functionals.** Let `r` be the outline in the view `u`, and let `c`, `f` be vectors with `⟪c, u⟫ = lam` and
    `⟪f, u⟫ = 0`. A side of
the outline is taken from its end to its beginning. If `comparison` is positive for every side at both of its ends, the solid has an inward motion
    (and so is locally
Rupert). The rotation is `-c`, and `f` is a translation. -/
theorem inwardMotion_of_covectors {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n} (hk : 2 ≤ k) (hr : Function.Injective r) {u c f p : ℝ³}
    {lam : ℝ}
    (hO : HasOutline x u r) (cu : ⟪c, u⟫ = lam) (fu : ⟪f, u⟫ = 0)
    (h : ∀ i, ∀ v, v = r i ∨ v = r (i + 1) → 0 < comparison u c f p (x (r i) - x (r (i + 1))) (x v) lam) :
    Minimality.HasInwardMotion (univ.image x) := by
  have u0 : (0 : ℝ) < ⟪u, u⟫ := real_inner_self_pos.2 hO.1
  refine inwardMotion_of_outline hk hr (β := -c) (γ := f - lam • p + ⟪u, p⟫ • c) (lam := lam) hO fun i v hv => ?_
  have y : lam • x v + ⟪u, x v⟫ • -c + (f - lam • p + ⟪u, p⟫ • c) = lam • (x v - p) - ⟪u, x v - p⟫ • c + f := by
    rw [inner_sub_right]; module
  have z : ⟪u, lam • (x v - p) - ⟪u, x v - p⟫ • c + f⟫ = 0 := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm c u, cu, real_inner_comm f u, fu]; ring
  have e : perp u (x (r i) - x (r (i + 1))) (lam • (x v - p) - ⟪u, x v - p⟫ • c + f) = ⟪u, u⟫ * comparison u c f p (x (r i) - x (r (i + 1))) (x v)
      lam := by
    rw [perp, z, mul_zero, sub_zero, comparison, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm c,
      real_inner_comm f]
    ring
  rw [y, e]
  exact mul_pos u0 (h i v hv)

/-! ### Outlines with six corners -/

/-- Vectors of the screen with given products with two independent vectors. -/
theorem exists_screen {a b u : ℝ³} (h : det3 a b u ≠ 0) (α β : ℝ) : ∃ g : ℝ³, ⟪g, a⟫ = α ∧ ⟪g, b⟫ = β ∧ ⟪g, u⟫ = 0 := by
  refine ⟨(det3 a b u)⁻¹ • (α • Minimality.cross b u + β • Minimality.cross u a), ?_, ?_, ?_⟩
  all_goals
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, inv_mul_eq_iff_eq_mul₀ h]
    simp only [det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one,
      Matrix.cons_val]
    ring

/-- Two consecutive sides of an outline are independent on the screen. -/
theorem sides_independent {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n} (hk : 2 ≤ k) (hr : Function.Injective r) {u : ℝ³}
    (hO : HasOutline x u r) (i j : Fin (k + 1)) (j1 : j ≠ i) (j2 : j ≠ i + 1) : det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u ≠ 0 := by
  rcases ccw_or hk hr hO with hC | hC
  · exact (show 0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u from hC i (r j) (hr.ne j1) (hr.ne j2)).ne'
  · have h : 0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (-u) := hC i (r j) (hr.ne j1) (hr.ne j2)
    intro e
    have neg : ∀ a b : ℝ³, det3 a b (-u) = -det3 a b u := fun a b => by simp only [det3, PiLp.neg_apply]; ring
    rw [neg, e, neg_zero] at h
    exact lt_irrefl _ h

/-- **A motion that keeps four contacts, then releases them.** The outline is `l M w L m W`; here `r` lists it as `m L w M l W`. Let `c` with
    `⟪c, u⟫ = 1` be such
that the velocity of `M` is parallel to the side `lM`, and the velocity of `L` to the side `Lm` (the two equations `cA`, `cB`; with `f = 0` also the
    velocity of `m`
is parallel to both of its sides). If the other eight comparisons are positive, the solid is locally Rupert. -/
theorem isLocallyRupert_of_contacts {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} (hr : Function.Injective r) {u c l M w L m W : ℝ³}
    (hO : HasOutline x u r) (hx : (fun i => x (r i)) = ![m, L, w, M, l, W]) (cu : ⟪c, u⟫ = 1)
    (ZT : ⟪u, m - M⟫ ≠ 0) (ZB : ⟪u, m - L⟫ ≠ 0) (indep : det3 (l - M) (m - L) u ≠ 0)
    (cA : ⟪c, l - M⟫ * ⟪u, m - M⟫ = ⟪l - M, m - M⟫) (cB : ⟪c, m - L⟫ * ⟪u, m - L⟫ = ⟪m - L, m - L⟫)
    (lA : 0 < comparison u c 0 m (M - l) l 1) (MJ : 0 < comparison u c 0 m (w - M) M 1) (wJ : 0 < comparison u c 0 m (w - M) w 1)
    (wC : 0 < comparison u c 0 m (L - w) w 1) (LC : 0 < comparison u c 0 m (L - w) L 1) (WN : 0 < comparison u c 0 m (W - m) W 1)
    (WE : 0 < comparison u c 0 m (l - W) W 1) (lE : 0 < comparison u c 0 m (l - W) l 1) : IsLocallyRupert (univ.image x) := by
  have p : ∀ i, x (r i) = ![m, L, w, M, l, W] i := fun i => congrFun hx i
  have D : det3 (m - L) (W - m) u ≠ 0 := by
    have h := sides_independent (k := 5) (by norm_num) hr hO 0 5 (by decide) (by decide)
    rw [p, p, p] at h
    have e : det3 (L - m) (W - m) u = -det3 (m - L) (W - m) u := by simp only [det3, PiLp.sub_apply]; ring
    change det3 (L - m) (W - m) u ≠ 0 at h
    rw [e] at h
    exact neg_ne_zero.1 h
  obtain ⟨g, gB, gN, gu⟩ := exists_screen D 1 1
  obtain ⟨gA, a1, a2, a3⟩ := exists_screen indep 1 0
  obtain ⟨gb, b1, b2, b3⟩ := exists_screen indep 0 1
  -- the comparisons at `ε`
  let f : ℝ → ℝ³ := fun ε => ε • g
  let c' : ℝ → ℝ³ := fun ε => c + ((⟪l - M, m - M⟫ - ⟪f ε, l - M⟫ - ε) / ⟪u, m - M⟫ - ⟪c, l - M⟫) • gA +
    ((⟪m - L, m - L⟫ - ⟪f ε, m - L⟫ + ε) / ⟪u, m - L⟫ - ⟪c, m - L⟫) • gb
  have e1 : (⟪l - M, m - M⟫ - ⟪f 0, l - M⟫ - 0) / ⟪u, m - M⟫ - ⟪c, l - M⟫ = 0 := by
    simp only [f, zero_smul, inner_zero_left, sub_zero]; rw [← cA, mul_div_cancel_right₀ _ ZT, sub_self]
  have e2 : (⟪m - L, m - L⟫ - ⟪f 0, m - L⟫ + 0) / ⟪u, m - L⟫ - ⟪c, m - L⟫ = 0 := by
    simp only [f, zero_smul, inner_zero_left, sub_zero, add_zero]; rw [← cB, mul_div_cancel_right₀ _ ZB, sub_self]
  have c0 : c' 0 = c := by
    simp only [c']; rw [e1, e2, zero_smul, zero_smul, add_zero, add_zero]
  have f0 : f 0 = 0 := zero_smul _ _
  have keep : ∀ d v, 0 < comparison u c 0 m d v 1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < comparison u (c' ε) (f ε) m d v 1 := fun d v h => by
    have h' : 0 < comparison u (c' 0) (f 0) m d v 1 := by rwa [c0, f0]
    have cf : Continuous f := by fun_prop
    have cc : Continuous c' := by fun_prop
    have k : Continuous fun ε => comparison u (c' ε) (f ε) m d v 1 := by unfold comparison; fun_prop
    exact nhdsWithin_le_nhds ((k.tendsto 0).eventually (lt_mem_nhds h'))
  obtain ⟨ε, ⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, ε0⟩ := ((((((((keep _ _ lA).and (keep _ _ MJ)).and (keep _ _ wJ)).and
    (keep _ _ wC)).and (keep _ _ LC)).and (keep _ _ WN)).and (keep _ _ WE)).and (keep _ _ lE)).and self_mem_nhdsWithin |>.exists
  replace ε0 : 0 < ε := ε0
  have cu' : ⟪c' ε, u⟫ = 1 := by
    simp only [c', inner_add_left, real_inner_smul_left, a3, b3, mul_zero, add_zero, cu]
  have fu : ⟪f ε, u⟫ = 0 := by simp only [f, real_inner_smul_left, gu, mul_zero]
  have vA : ⟪c' ε, l - M⟫ = (⟪l - M, m - M⟫ - ⟪f ε, l - M⟫ - ε) / ⟪u, m - M⟫ := by
    simp only [c', inner_add_left, real_inner_smul_left, a1, b1]; ring
  have vB : ⟪c' ε, m - L⟫ = (⟪m - L, m - L⟫ - ⟪f ε, m - L⟫ + ε) / ⟪u, m - L⟫ := by
    simp only [c', inner_add_left, real_inner_smul_left, a2, b2]; ring
  have MA : 0 < comparison u (c' ε) (f ε) m (M - l) M 1 := by
    have e : comparison u (c' ε) (f ε) m (M - l) M 1 = ε := by
      have h : ⟪c' ε, l - M⟫ * ⟪u, m - M⟫ = ⟪l - M, m - M⟫ - ⟪f ε, l - M⟫ - ε := by rw [vA, div_mul_cancel₀ _ ZT]
      unfold comparison
      rw [show M - l = -(l - M) by abel, show M - m = -(m - M) by abel]
      simp only [inner_neg_left, inner_neg_right]; linear_combination -h
    rw [e]; exact ε0
  have LB : 0 < comparison u (c' ε) (f ε) m (m - L) L 1 := by
    have e : comparison u (c' ε) (f ε) m (m - L) L 1 = ε := by
      have h : ⟪c' ε, m - L⟫ * ⟪u, m - L⟫ = ⟪m - L, m - L⟫ - ⟪f ε, m - L⟫ + ε := by rw [vB, div_mul_cancel₀ _ ZB]
      unfold comparison
      rw [show L - m = -(m - L) by abel]
      simp only [inner_neg_right]; linear_combination h
    rw [e]; exact ε0
  have mB : 0 < comparison u (c' ε) (f ε) m (m - L) m 1 := by
    have e : comparison u (c' ε) (f ε) m (m - L) m 1 = ε := by
      simp only [comparison, sub_self, inner_zero_right, mul_zero, zero_add, f, real_inner_smul_left, gB, mul_one]
    rw [e]; exact ε0
  have mN : 0 < comparison u (c' ε) (f ε) m (W - m) m 1 := by
    have e : comparison u (c' ε) (f ε) m (W - m) m 1 = ε := by
      simp only [comparison, sub_self, inner_zero_right, mul_zero, zero_add, f, real_inner_smul_left, gN, mul_one]
    rw [e]; exact ε0
  refine (inwardMotion_of_covectors (k := 5) (by norm_num) hr (p := m) hO cu' fu fun i v hv => ?_).isLocallyRupert
  fin_cases i <;> rcases hv with rfl | rfl <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, p, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [mB, LB, k5, k4, k3, k2, MA, k1, k8, k7, k6, mN]

/-- **A shear about the level of `M`.** The outline is `l M w L m W`; here `r` lists it as `m L w M l W`. Let `n` vanish on `u` and on the side
    `Lm`, and let the shear
with the velocities `(Z - Z M) n` open the sides `Wm`, `lM`, `Mw`, `wL`, `Wl` (the signs below), where `Z` is the height in the view `u`, with `Z w,
    Z L < Z M < Z l,
Z m, Z W`. Then the solid is locally Rupert, unless one number vanishes. -/
theorem isLocallyRupert_of_shear {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} (hr : Function.Injective r) {u ν l M w L m W : ℝ³}
    (hO : HasOutline x u r) (hx : (fun i => x (r i)) = ![m, L, w, M, l, W]) (νu : ⟪ν, u⟫ = 0) (νB : ⟪ν, m - L⟫ = 0)
    (νN : 0 < ⟪ν, W - m⟫) (νA : 0 < ⟪ν, M - l⟫) (νJ : ⟪ν, w - M⟫ < 0) (νC : ⟪ν, L - w⟫ < 0) (νE : 0 < ⟪ν, l - W⟫)
    (ZL : ⟪u, L⟫ < ⟪u, M⟫) (Zw : ⟪u, w⟫ < ⟪u, M⟫) (Zl : ⟪u, M⟫ < ⟪u, l⟫) (Zm : ⟪u, M⟫ < ⟪u, m⟫) (ZW : ⟪u, M⟫ < ⟪u, W⟫)
    (ne : ⟪m - L, m - M⟫ * ⟪u, m - L⟫ ≠ ⟪m - L, m - L⟫ * ⟪u, m - M⟫) : IsLocallyRupert (univ.image x) := by
  have p : ∀ i, x (r i) = ![m, L, w, M, l, W] i := fun i => congrFun hx i
  have ZT : 0 < ⟪u, m - M⟫ := by rw [inner_sub_right]; linarith
  have D : det3 (M - l) (w - M) u ≠ 0 := by
    have h := sides_independent (k := 5) (by norm_num) hr hO 3 2 (by decide) (by decide)
    rw [p, p, p] at h
    have e : det3 (l - M) (w - M) u = -det3 (M - l) (w - M) u := by simp only [det3, PiLp.sub_apply]; ring
    change det3 (l - M) (w - M) u ≠ 0 at h
    rw [e] at h
    exact neg_ne_zero.1 h
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⟪m - L, m - M⟫ * ⟪u, m - L⟫ - ⟪m - L, m - L⟫ * ⟪u, m - M⟫ := ⟨_, rfl⟩
  have σ0 : σ ≠ 0 := by rw [hσ]; exact sub_ne_zero.2 ne
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ³, c0 = (σ / ⟪u, m - M⟫) • (m - M) := ⟨_, rfl⟩
  have c0u : ⟪c0, u⟫ = σ := by rw [hc0, real_inner_smul_left, real_inner_comm u (m - M), div_mul_cancel₀ _ ZT.ne']
  have c0d : ∀ d : ℝ³, ⟪c0, d⟫ = σ / ⟪u, m - M⟫ * ⟪d, m - M⟫ := fun d => by rw [hc0, real_inner_smul_left, real_inner_comm d (m - M)]
  have LB0 : 0 < comparison u c0 0 m (m - L) L σ := by
    have e : comparison u c0 0 m (m - L) L σ = σ ^ 2 / ⟪u, m - M⟫ := by
      have k : comparison u c0 0 m (m - L) L σ = σ / ⟪u, m - M⟫ * (⟪m - L, m - M⟫ * ⟪u, m - L⟫ - ⟪m - L, m - L⟫ * ⟪u, m - M⟫) := by
        unfold comparison
        rw [c0d, show L - m = -(m - L) by abel, inner_zero_left]
        simp only [inner_neg_right]
        have := ZT.ne'
        field_simp
        ring
      rw [k, ← hσ]; ring
    rw [e]; exact div_pos (pow_two_pos_of_ne_zero σ0) ZT
  -- a small correction opens the four contacts
  obtain ⟨g, gB, -, gu⟩ : ∃ g : ℝ³, ⟪g, m - L⟫ = 1 ∧ True ∧ ⟪g, u⟫ = 0 := by
    have B0 : det3 (m - L) (W - m) u ≠ 0 := by
      have h := sides_independent (k := 5) (by norm_num) hr hO 0 5 (by decide) (by decide)
      rw [p, p, p] at h
      have e : det3 (L - m) (W - m) u = -det3 (m - L) (W - m) u := by simp only [det3, PiLp.sub_apply]; ring
      change det3 (L - m) (W - m) u ≠ 0 at h
      rw [e] at h
      exact neg_ne_zero.1 h
    obtain ⟨g, a, -, c⟩ := exists_screen B0 1 0
    exact ⟨g, a, trivial, c⟩
  obtain ⟨gA, a1, a2, a3⟩ := exists_screen D 1 0
  obtain ⟨gJ, b1, b2, b3⟩ := exists_screen D 0 1
  let f : ℝ → ℝ³ := fun ε => ε • g
  let c : ℝ → ℝ³ := fun ε => c0 + ((ε - ⟪f ε, M - l⟫) / ⟪u, m - M⟫) • gA + ((ε - ⟪f ε, w - M⟫) / ⟪u, m - M⟫) • gJ
  obtain ⟨ε, LB, ε0⟩ : ∃ ε, 0 < comparison u (c ε) (f ε) m (m - L) L σ ∧ 0 < ε := by
    have cf : Continuous f := by fun_prop
    have cc : Continuous c := by fun_prop
    have k : Continuous fun ε => comparison u (c ε) (f ε) m (m - L) L σ := by unfold comparison; fun_prop
    have h : 0 < comparison u (c 0) (f 0) m (m - L) L σ := by
      have f0 : f 0 = 0 := zero_smul _ _
      have c00 : c 0 = c0 := by simp only [c, f0, inner_zero_left, sub_zero, zero_div, zero_smul, add_zero]
      rwa [c00, f0]
    exact (Eventually.and (nhdsWithin_le_nhds ((k.tendsto 0).eventually (lt_mem_nhds h))) self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _).exists
  have cu : ⟪c ε, u⟫ = σ := by simp only [c, inner_add_left, real_inner_smul_left, a3, b3, mul_zero, add_zero, c0u]
  have fu : ⟪f ε, u⟫ = 0 := by simp only [f, real_inner_smul_left, gu, mul_zero]
  have atM : ∀ d : ℝ³, ⟪c ε, d⟫ * ⟪u, m - M⟫ = σ * ⟪d, m - M⟫ + (ε - ⟪f ε, M - l⟫) * ⟪gA, d⟫ + (ε - ⟪f ε, w - M⟫) * ⟪gJ, d⟫ →
      comparison u (c ε) (f ε) m d M σ = (ε - ⟪f ε, M - l⟫) * ⟪gA, d⟫ + (ε - ⟪f ε, w - M⟫) * ⟪gJ, d⟫ + ⟪f ε, d⟫ := fun d h => by
    unfold comparison
    rw [show M - m = -(m - M) by abel]
    simp only [inner_neg_right]; linear_combination h
  have expand : ∀ d : ℝ³, ⟪c ε, d⟫ * ⟪u, m - M⟫ = σ * ⟪d, m - M⟫ + (ε - ⟪f ε, M - l⟫) * ⟪gA, d⟫ + (ε - ⟪f ε, w - M⟫) * ⟪gJ, d⟫ := fun d => by
    have := ZT.ne'
    simp only [c, inner_add_left, real_inner_smul_left, c0d]
    field_simp
  have MA : comparison u (c ε) (f ε) m (M - l) M σ = ε := by rw [atM _ (expand _), a1, b1]; ring
  have MJ : comparison u (c ε) (f ε) m (w - M) M σ = ε := by rw [atM _ (expand _), a2, b2]; ring
  have mB : comparison u (c ε) (f ε) m (m - L) m σ = ε := by
    simp only [comparison, sub_self, inner_zero_right, mul_zero, zero_add, f, real_inner_smul_left, gB, mul_one]
  -- then a large multiple of the shear
  have shear : ∀ K d v, comparison u (c ε - K • ν) (f ε + (K * ⟪u, m - M⟫) • ν) m d v σ =
      comparison u (c ε) (f ε) m d v σ + K * ((⟪u, v⟫ - ⟪u, M⟫) * ⟪ν, d⟫) := fun K d v => by
    simp only [comparison, inner_sub_left, inner_add_left, real_inner_smul_left, inner_sub_right]; ring
  have big : ∀ d v, 0 < (⟪u, v⟫ - ⟪u, M⟫) * ⟪ν, d⟫ → ∀ᶠ K in atTop, 0 < comparison u (c ε - K • ν) (f ε + (K * ⟪u, m - M⟫) • ν) m d v σ := by
    intro d v h
    have t : Tendsto (fun K => comparison u (c ε) (f ε) m d v σ + K * ((⟪u, v⟫ - ⟪u, M⟫) * ⟪ν, d⟫)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const h)
    simpa only [shear] using t.eventually_gt_atTop 0
  obtain ⟨K, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ((big (M - l) l (mul_pos (sub_pos.2 Zl) νA)).and
    ((big (w - M) w (mul_pos_of_neg_of_neg (sub_neg.2 Zw) νJ)).and ((big (L - w) w (mul_pos_of_neg_of_neg (sub_neg.2 Zw) νC)).and
    ((big (L - w) L (mul_pos_of_neg_of_neg (sub_neg.2 ZL) νC)).and ((big (W - m) W (mul_pos (sub_pos.2 ZW) νN)).and
    ((big (W - m) m (mul_pos (sub_pos.2 Zm) νN)).and ((big (l - W) W (mul_pos (sub_pos.2 ZW) νE)).and
    (big (l - W) l (mul_pos (sub_pos.2 Zl) νE))))))))).exists
  have still : ∀ d v, (⟪u, v⟫ - ⟪u, M⟫) * ⟪ν, d⟫ = 0 → 0 < comparison u (c ε) (f ε) m d v σ →
      0 < comparison u (c ε - K • ν) (f ε + (K * ⟪u, m - M⟫) • ν) m d v σ := fun d v z h => by
    rwa [shear, z, mul_zero, add_zero]
  have s1 := still (M - l) M (by rw [sub_self, zero_mul]) (by rwa [MA])
  have s2 := still (w - M) M (by rw [sub_self, zero_mul]) (by rwa [MJ])
  have s3 := still (m - L) m (by rw [νB, mul_zero]) (by rwa [mB])
  have s4 := still (m - L) L (by rw [νB, mul_zero]) LB
  refine (inwardMotion_of_covectors (k := 5) (by norm_num) hr (p := m) (c := c ε - K • ν) (f := f ε + (K * ⟪u, m - M⟫) • ν) (lam := σ) hO
    (by rw [inner_sub_left, cu, real_inner_smul_left, νu, mul_zero, sub_zero]) (by rw [inner_add_left, fu, real_inner_smul_left, νu, mul_zero,
        add_zero])
    fun i v hv => ?_).isLocallyRupert
  fin_cases i <;> rcases hv with rfl | rfl <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, p, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  exacts [s3, s4, k4, k3, k2, s2, s1, k1, k8, k7, k5, k6]

end MinimalityExtra.ThreeCapMotion

namespace Minimality.TricappedRows

open MinimalityExtra.ShearAndRotation MinimalityExtra.ThreeCapMotion
open Minimality.TricappedInterval Minimality.HubInFront Minimality.NextToAHubEdge

variable {x : Fin 7 → ℝ³} {L : Letters}

/-- **The outline `2 5 3 6 1 4` in the views `l + y m + z w`** with `y, z ≥ 0` and `y + z > 0`, when the three outer faces are hidden there (for
`1 ≤ d₁, d₂, d₃` they always are). -/
theorem outline_pencil (M : Model x L) {y z : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (yz : 0 < y + z) (o1 : 1 < L.d1 * (1 + y + z))
    (o2 : y < L.d2 * (1 + y + z))
    (o3 : z < L.d3 * (1 + y + z)) : HasOutline x (U x 1 y z) ![2, 5, 3, 6, 1, 4] := by
  have P := M.numbers_pos
  have hS := M.solid
  obtain ⟨d, b, e, f, g, F⟩ := exists_frame hS
  obtain ⟨a1, -, -⟩ := numbers F.T M.k1
  obtain ⟨a4, -, -⟩ := numbers F.T.rot.swap M.k2
  obtain ⟨a7, -, -⟩ := numbers F.T.rot M.k3
  have ip : ∀ m : ℝ³, ⟪m, U x 1 y z⟫ = ⟪m, x 1 - x 0⟫ + y * ⟪m, x 2 - x 0⟫ + z * ⟪m, x 3 - x 0⟫ := fun m => by
    rw [U, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
  have ue : ⟪e, U x 1 y z⟫ = 1 := by rw [ip, F.e1, F.e2, F.e3]; ring
  have uf : ⟪f, U x 1 y z⟫ = y := by rw [ip, F.f1, F.f2, F.f3]; ring
  have ug : ⟪g, U x 1 y z⟫ = z := by rw [ip, F.g1, F.g2, F.g3]; ring
  obtain ⟨-, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := F.signs
  obtain ⟨m2, n2⟩ := hS {0, 3, 5} (by decide)
  obtain ⟨m3, n3⟩ := hS {0, 2, 5} (by decide)
  obtain ⟨m4, n4⟩ := hS {0, 3, 6} (by decide)
  obtain ⟨m5, n5⟩ := hS {0, 1, 6} (by decide)
  obtain ⟨m6, n6⟩ := hS {0, 2, 4} (by decide)
  obtain ⟨m7, n7⟩ := hS {0, 1, 4} (by decide)
  obtain ⟨m8, n8⟩ := hS {2, 3, 5} (by decide)
  obtain ⟨m9, n9⟩ := hS {1, 3, 6} (by decide)
  obtain ⟨m10, n10⟩ := hS {1, 2, 4} (by decide)
  obtain ⟨K2, K20, k2⟩ := s2 _ n2
  obtain ⟨K3, K30, k3⟩ := s3 _ n3
  obtain ⟨K4, K40, k4⟩ := s4 _ n4
  obtain ⟨K5, K50, k5⟩ := s5 _ n5
  obtain ⟨K6, K60, k6⟩ := s6 _ n6
  obtain ⟨K7, K70, k7⟩ := s7 _ n7
  obtain ⟨K8, K80, k8⟩ := s8 _ n8
  obtain ⟨K9, K90, k9⟩ := s9 _ n9
  obtain ⟨K10', K100, k10⟩ := s10 _ n10
  have ci := F.T.ci
  have cj := F.T.cj
  have ck := F.T.ck
  have pair : ∀ a b : ℝ, 0 < a → 0 < b → 0 < a * y + b * z := fun a b a0 b0 => by
    rcases y0.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos a0 h) (mul_nonneg b0.le z0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg a0.le y0) (mul_pos b0 (by linarith))
  have p2 : ⟪m2, U x 1 y z⟫ < 0 := by rw [k2, ue, uf]; linarith [mul_nonneg K20.le (mul_nonneg ci.d0.le y0), mul_pos K20 ci.b0]
  have p3 : ⟪m3, U x 1 y z⟫ < 0 := by rw [k3, ue, ug]; linarith [mul_nonneg K30.le (mul_nonneg ci.d0.le z0), mul_pos K30 ci.b1]
  have p4 : ⟪m4, U x 1 y z⟫ < 0 := by rw [k4, ue, uf]; linarith [mul_nonneg K40.le (mul_nonneg cj.b0.le y0), mul_pos K40 cj.d0]
  have p5 : ⟪m5, U x 1 y z⟫ < 0 := by rw [k5, uf, ug]; linarith [mul_pos K50 (pair _ _ cj.b1 cj.d0)]
  have p6 : ⟪m6, U x 1 y z⟫ < 0 := by rw [k6, ue, ug]; linarith [mul_nonneg K60.le (mul_nonneg ck.b0.le z0), mul_pos K60 ck.d0]
  have p7 : ⟪m7, U x 1 y z⟫ < 0 := by rw [k7, uf, ug]; linarith [mul_pos K70 (pair _ _ ck.d0 ck.b1)]
  have p8 : 0 < ⟪m8, U x 1 y z⟫ := by
    rw [k8, ue, uf, ug, ← a1]; linarith [mul_pos K80 (sub_pos.2 o1)]
  have p9 : 0 < ⟪m9, U x 1 y z⟫ := by
    rw [k9, E2, ue, uf, ug, ← a4]; linarith [mul_pos K90 (sub_pos.2 o2)]
  have p10 : 0 < ⟪m10, U x 1 y z⟫ := by rw [k10, ue, uf, ug, ← a7]; linarith [mul_pos K100 (sub_pos.2 o3)]
  refine ⟨fun h => by rw [h, inner_zero_right] at p8; exact lt_irrefl _ p8, fun l => ?_⟩
  fin_cases l
  exacts [side n8 n3 p8 p3 2 5, side n8 n2 p8 p2 5 3, side n9 n4 p9 p4 3 6, side n9 n5 p9 p5 6 1, side n10 n7 p10 p7 1 4, side n10 n6 p10 p6 4 2]

/-! ### The motion with four contacts in the views `l + y m + z w` -/

/-- **Eight strict inequalities in a view `u = l + y m + z w`.** The vertices are `l = x 1`, `M = x 6`, `w = x 3`, `L = x 5`, `m = x 2`, `W = x 4`,
    and `c` is the vector
with `⟪c, u⟫ = 1` for which the velocity of `M` is parallel to the side `lM` and that of `L` to the side `Lm`. -/
theorem isLocallyRupert_of_contacts_pencil (M : Model x L) {y z : ℝ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (yz : 0 < y + z) (o1 : 1 < L.d1 * (1 + y + z))
    (o2 : y < L.d2 * (1 + y + z)) (o3 : z < L.d3 * (1 + y + z)) {u c : ℝ³} (hu : u = U x 1 y z) (cu : ⟪c, u⟫ = 1)
    (ZT : ⟪u, x 2 - x 6⟫ ≠ 0) (ZB : ⟪u, x 2 - x 5⟫ ≠ 0) (indep : MinimalityExtra.det3 (x 1 - x 6) (x 2 - x 5) u ≠ 0)
    (cA : ⟪c, x 1 - x 6⟫ * ⟪u, x 2 - x 6⟫ = ⟪x 1 - x 6, x 2 - x 6⟫) (cB : ⟪c, x 2 - x 5⟫ * ⟪u, x 2 - x 5⟫ = ⟪x 2 - x 5, x 2 - x 5⟫)
    (lA : 0 < comparison u c 0 (x 2) (x 6 - x 1) (x 1) 1) (MJ : 0 < comparison u c 0 (x 2) (x 3 - x 6) (x 6) 1)
    (wJ : 0 < comparison u c 0 (x 2) (x 3 - x 6) (x 3) 1) (wC : 0 < comparison u c 0 (x 2) (x 5 - x 3) (x 3) 1)
    (LC : 0 < comparison u c 0 (x 2) (x 5 - x 3) (x 5) 1) (WN : 0 < comparison u c 0 (x 2) (x 4 - x 2) (x 4) 1)
    (WE : 0 < comparison u c 0 (x 2) (x 1 - x 4) (x 4) 1) (lE : 0 < comparison u c 0 (x 2) (x 1 - x 4) (x 1) 1) : IsLocallyRupert (univ.image x) := by
  have O := outline_pencil M y0 z0 yz o1 o2 o3
  rw [← hu] at O
  exact isLocallyRupert_of_contacts (r := ![2, 5, 3, 6, 1, 4]) (by decide) O (by ext i : 1; fin_cases i <;> rfl) cu ZT ZB indep cA cB lA MJ wJ wC LC
      WN WE lE

/-! ### Examples: the tests can be satisfied -/

section examples
open Minimality.LevelCornerViews (exSolid)

/-- Four contacts, at the view `l + (3 / 10) m`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[0, 1, 0] !₂[-1, 0, -3] !₂[-1, 0, 0])) := by
  have M := exSolid_model (l := !₂[0, 1, 0]) (m := !₂[-1, 0, -3]) (w := !₂[-1, 0, 0]) (E := !₂[0, 1, 0]) (F := !₂[0, 0, -1 / 3])
      (G := !₂[-1, 0, 1 / 3])
    (g₁₁ := 1) (g₂₂ := 10) (g₃₃ := 1) (g₁₂ := 0) (g₁₃ := 0) (g₂₃ := 1)
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
        (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
  refine isLocallyRupert_of_contacts_pencil M (y := 3 / 10) (z := 0) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (c := !₂[-64350 / 53841, -6020 / 17947, -19480 / 17947]) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, comparison, MinimalityExtra.det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

/-- A shear about the level of `M`, at the view `l + m`. -/
example : IsLocallyRupert (univ.image (exSolid !₂[-1, 1, 1] !₂[0, 1, 0] !₂[0, -1, -1])) := by
  have M := exSolid_model (l := !₂[-1, 1, 1]) (m := !₂[0, 1, 0]) (w := !₂[0, -1, -1]) (E := !₂[-1, 0, 0]) (F := !₂[0, 1, -1]) (G := !₂[-1, 0, -1])
    (g₁₁ := 3) (g₂₂ := 1) (g₃₃ := 2) (g₁₂ := 1) (g₁₃ := -2) (g₂₃ := -1)
    (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
        (by simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)
  have O := outline_pencil M (y := 1) (z := 0) zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine isLocallyRupert_of_shear (r := ![2, 5, 3, 6, 1, 4]) (by decide) O (ν := !₂[-2 / 3, -2 / 5, 2 / 15]) (by ext i : 1; fin_cases i <;> rfl)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [U, exSolid, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; norm_num)

end examples

end Minimality.TricappedRows

namespace MinimalityExtra

theorem hexagonalOutlinesWithFourContactsThatCanBeReleasedAreLocallyRupert :
    HexagonalOutlinesWithFourContactsThatCanBeReleasedAreLocallyRupert :=
  fun _ _ _ _ _ _ _ _ _ _ _ hr hO hx cu ZT ZB indep cA cB lA MJ wJ wC LC WN WE lE =>
    have k : ∀ {u c m d v : ℝ³}, 0 < ⟪d, v - m⟫ - ⟪c, d⟫ * ⟪u, v - m⟫ → 0 < ThreeCapMotion.comparison u c 0 m d v 1 := fun h => by
      simpa only [ThreeCapMotion.comparison, one_mul, inner_zero_left, add_zero] using h
    ThreeCapMotion.isLocallyRupert_of_contacts hr hO hx cu ZT ZB indep cA cB (k lA) (k MJ) (k wJ) (k wC) (k LC) (k WN) (k WE) (k lE)

end MinimalityExtra
