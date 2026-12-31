module

public import MinimalityExtra.TricappedInwardMotion

/-!
# Inward motions near two limit views of an outline with six corners

The outline is `l M w L m W`. Write `A = l - M`, `C = w - L`, `N = W - m`, `E = l - W`, and `Z = ⟪u, ·⟫` for the height in the view `u`. In the
view `u` the points `m`, `M` have the same height, and `Z L < Z m < Z l`, `Z m < Z w`.

* `HexagonalOutlinesAtAViewWithThreeCornersAtOneHeightAreLocallyRupert`: `W` has the height of `m` and `M` too. Then the solid is locally Rupert,
  unless one number vanishes.
* `HexagonalOutlinesAtAViewWithTwoParallelSidesAreLocallyRupert`: `W` is lower and the sides `Wl`, `wL` are parallel on the screen. Then the solid
  is locally Rupert, unless another number vanishes.

The motions are inward motions for views `u + δ v` with small `δ > 0`: `of_views` reduces them to twelve inequalities in `δ`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra

namespace MinimalityExtra.LimitViews

open MinimalityExtra.ThreeCapMotion MinimalityExtra.ShearAndRotation
open MinimalityExtra.LeverPentagon (S Ccw ccw_or)

/-! ### Motions given by covectors, for a known orientation -/

/-- `inwardMotion_of_covectors`, with the orientation of the outline instead of `HasOutline`. -/
private theorem motion {n k : ℕ} {x : Fin n → ℝ³} {r : Fin (k + 1) → Fin n} (hk : 2 ≤ k) (hr : Function.Injective r)
    {u c f p : ℝ³} {lam o : ℝ}
    (o1 : o * o = 1) (hC : Ccw x (o • u) r) (u0 : u ≠ 0) (cu : ⟪c, u⟫ = lam) (fu : ⟪f, u⟫ = 0)
    (h : ∀ i, ∀ v, v = r i ∨ v = r (i + 1) → 0 < comparison u c f p (x (r i) - x (r (i + 1))) (x v) lam) :
    Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ³, β = -c := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = f - lam • p + ⟪u, p⟫ • c := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω, ω = -(lam • u) + (⟪u, u⟫ • β - ⟪u, β⟫ • u) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = -Minimality.cross u γ := ⟨_, rfl⟩
  have key : ∀ i v, v = r i ∨ v = r (i + 1) → 0 < det3 (x (r (i + 1)) - x (r i)) (Minimality.cross ω (x v) + τ) u := fun i v hv => by
    have flip : ∀ a b w : ℝ³, -perp u (a - b) w = perp u (b - a) w := fun a b w => by
      unfold perp; rw [← neg_sub b a, inner_neg_left, inner_neg_left]; ring
    have y : lam • x v + ⟪u, x v⟫ • β + γ = lam • (x v - p) - ⟪u, x v - p⟫ • c + f := by
      rw [hβ, hγ, inner_sub_right]; module
    have z : ⟪u, lam • (x v - p) - ⟪u, x v - p⟫ • c + f⟫ = 0 := by
      rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm c u, cu, real_inner_comm f u, fu]; ring
    have e : perp u (x (r i) - x (r (i + 1))) (lam • (x v - p) - ⟪u, x v - p⟫ • c + f) =
        ⟪u, u⟫ * comparison u c f p (x (r i) - x (r (i + 1))) (x v) lam := by
      rw [perp, z, mul_zero, sub_zero, comparison, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm c, real_inner_comm f]
      ring
    rw [hω, hτ, det3_velocity, flip, y, e]
    exact mul_pos (real_inner_self_pos.2 u0) (h i v hv)
  have sgn : ∀ a q : ℝ³, det3 a (Minimality.cross (o • ω) q + o • τ) (o • u) = det3 a (Minimality.cross ω q + τ) u := fun a q => by
    have e : det3 a (Minimality.cross (o • ω) q + o • τ) (o • u) = o * o * det3 a (Minimality.cross ω q + τ) u := by
      simp only [det3, Minimality.cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    rw [e, o1, one_mul]
  refine motion_of_ccw hk hr hC (ω := o • ω) (τ := o • τ) fun i => ?_
  rw [sgn, sgn]
  exact ⟨key i _ (Or.inl rfl), key i _ (Or.inr rfl)⟩

/-! ### The views `u + δ v` -/

/-- The comparison of the vertex `p` with the side `A = l - M`. -/
private noncomputable def tA (u v A M : ℝ³) (σ X : ℝ) (p : ℝ³) (δ : ℝ) : ℝ := σ * ⟪A, p - M⟫ + δ⁻¹ * ⟪u + δ • v, p - M⟫ + X

/-- The comparison of the vertex `p` with the side `C = w - L`. -/
private noncomputable def tC (u v C L : ℝ³) (σ ε : ℝ) (p : ℝ³) (δ : ℝ) : ℝ :=
  σ * ⟪C, p - L⟫ - σ * ⟪C, C⟫ * ⟪u + δ • v, p - L⟫ / ⟪u + δ • v, C⟫ + ε

/-- The comparison of the vertex `p` with the side `d`: its coordinates in `A`, `C` modulo the view, times `tA`, `tC`. -/
private noncomputable def test (u v A C M L : ℝ³) (σ X ε : ℝ) (d p : ℝ³) (δ : ℝ) : ℝ :=
  det3 d C (u + δ • v) / det3 A C (u + δ • v) * tA u v A M σ X p δ + det3 A d (u + δ • v) / det3 A C (u + δ • v) * tC u v C L σ ε p δ

/-- Cramer's rule. -/
private theorem cramer (a c u d : ℝ³) : det3 a c u • d = det3 d c u • a + det3 a d u • c + det3 a c d • u := by
  ext i
  fin_cases i <;> simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The three term identity for the determinants in a fixed view. -/
private theorem plucker (a b c x u : ℝ³) : det3 a c u * det3 x b u - det3 x a u * det3 b c u = det3 a b u * det3 x c u := by
  unfold det3; ring

/-- A continuous lower witness. -/
private theorem eventually_of {F g : ℝ → ℝ} (hg : ContinuousAt g 0) (h0 : 0 < g 0) (h : ∀ δ, 0 < δ → 0 < g δ → 0 < F δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < F δ := by
  have a : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < g δ := nhdsWithin_le_nhds (hg.tendsto.eventually (lt_mem_nhds h0))
  filter_upwards [a, self_mem_nhdsWithin] with δ h1 h2
  exact h δ h2 h1

private theorem cont_det (a b u v : ℝ³) : Continuous fun δ : ℝ => det3 a b (u + δ • v) := by unfold det3; fun_prop

private theorem cont_quot (a b A C u v : ℝ³) (D0 : det3 A C u ≠ 0) :
    ContinuousAt (fun δ : ℝ => det3 a b (u + δ • v) / det3 A C (u + δ • v)) 0 :=
  (cont_det a b u v).continuousAt.div (cont_det A C u v).continuousAt (by simpa using D0)

private theorem cont_tC {u v C L p : ℝ³} {σ ε : ℝ} (Z : ⟪u, C⟫ ≠ 0) : ContinuousAt (fun δ : ℝ => tC u v C L σ ε p δ) 0 := by
  have Z' : ⟪u + (0 : ℝ) • v, C⟫ ≠ 0 := by simpa using Z
  unfold tC; fun_prop (disch := exact Z')

private theorem cont_line (u v q : ℝ³) (c : ℝ) : ContinuousAt (fun δ : ℝ => δ * c + ⟪u + δ • v, q⟫) 0 := by fun_prop

/-- At `δ = 0` the comparisons with `C` do not depend on the direction `v`. -/
private theorem tC_zero (u v C L p : ℝ³) (σ ε : ℝ) : tC u v C L σ ε p 0 = tC u 0 C L σ ε p 0 := by simp [tC]

/-- The solid is locally Rupert if all twelve tests are positive for small `δ > 0`. -/
private theorem of_views {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} (hr : Function.Injective r) {u v l M w L m W : ℝ³} {σ X ε o : ℝ}
    (hx : (fun i => x (r i)) = ![l, M, w, L, m, W]) (o1 : o * o = 1) (hC : Ccw x (o • u) r)
    (D0 : det3 (l - M) (w - L) u ≠ 0) (Z0 : ⟪u, w - L⟫ ≠ 0)
    (h : ∀ d p, (d, p) ∈ [(l - M, l), (l - M, M), (M - w, M), (M - w, w), (w - L, w), (w - L, L), (L - m, L), (L - m, m), (m - W, m),
        (m - W, W), (W - l, W), (W - l, l)] → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L σ X ε d p δ) :
    IsLocallyRupert (univ.image x) := by
  have p : ∀ i, x (r i) = ![l, M, w, L, m, W] i := fun i => congrFun hx i
  -- the outline and the two determinants persist
  have hC' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ccw x (o • (u + δ • v)) r := by
    unfold Ccw
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases j1 : j = r i
    · exact Eventually.of_forall fun _ h => absurd j1 h
    by_cases j2 : j = r (i + 1)
    · exact Eventually.of_forall fun _ _ h => absurd j2 h
    have c : Continuous fun δ : ℝ => S x (o • (u + δ • v)) (r i) (r (i + 1)) j := by unfold S det3; fun_prop
    have h0 : 0 < S x (o • (u + (0 : ℝ) • v)) (r i) (r (i + 1)) j := by
      rw [zero_smul, add_zero]; exact hC i j j1 j2
    filter_upwards [eventually_of (F := fun δ => S x (o • (u + δ • v)) (r i) (r (i + 1)) j) c.continuousAt h0 fun _ _ h => h] with δ hδ
    exact fun _ _ => hδ
  have hD : ∀ᶠ δ in 𝓝[>] (0 : ℝ), det3 (l - M) (w - L) (u + δ • v) ≠ 0 := by
    have c : Continuous fun δ : ℝ => det3 (l - M) (w - L) (u + δ • v) := by unfold det3; fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually_ne (by simpa using D0))
  have hZ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ⟪u + δ • v, w - L⟫ ≠ 0 := by
    have c : Continuous fun δ : ℝ => ⟪u + δ • v, w - L⟫ := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually_ne (by simpa using Z0))
  have hT : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ [(l - M, l), (l - M, M), (M - w, M), (M - w, w), (w - L, w), (w - L, L), (L - m, L), (L - m, m),
      (m - W, m), (m - W, W), (W - l, W), (W - l, l)], 0 < test u v (l - M) (w - L) M L σ X ε q.1 q.2 δ := by
    refine (eventually_all_finite (List.finite_toSet _)).2 fun q hq => h q.1 q.2 hq
  obtain ⟨δ, k1, k2, k3, k4⟩ := (hC'.and (hD.and (hZ.and hT))).exists
  obtain ⟨y, hy⟩ : ∃ y, y = u + δ • v := ⟨_, rfl⟩
  have y0 : y ≠ 0 := fun e => k2 (by rw [← hy, e]; simp [det3])
  have yy : ⟪y, y⟫ ≠ 0 := (real_inner_self_pos.2 y0).ne'
  obtain ⟨g, gA, gC, gu⟩ := exists_screen (a := l - M) (b := w - L) (u := y) (hy ▸ k2)
    (-δ⁻¹ - σ / ⟪y, y⟫ * ⟪y, l - M⟫) (σ * ⟪w - L, w - L⟫ / ⟪y, w - L⟫ - σ / ⟪y, y⟫ * ⟪y, w - L⟫)
  obtain ⟨f, fA, fC, fu⟩ := exists_screen (a := l - M) (b := w - L) (u := y) (hy ▸ k2) X
    (ε + σ * ⟪w - L, M - L⟫ - σ * ⟪w - L, w - L⟫ * ⟪y, M - L⟫ / ⟪y, w - L⟫)
  obtain ⟨c, hc⟩ : ∃ c, c = (σ / ⟪y, y⟫) • y + g := ⟨_, rfl⟩
  have cu : ⟪c, y⟫ = σ := by rw [hc, inner_add_left, real_inner_smul_left, gu, add_zero, div_mul_cancel₀ _ yy]
  have cA : ⟪c, l - M⟫ = -δ⁻¹ := by rw [hc, inner_add_left, real_inner_smul_left, gA]; ring
  have cC : ⟪c, w - L⟫ = σ * ⟪w - L, w - L⟫ / ⟪y, w - L⟫ := by rw [hc, inner_add_left, real_inner_smul_left, gC]; ring
  have key : ∀ d q : ℝ³, comparison y c f M d q σ = test u v (l - M) (w - L) M L σ X ε d q δ := fun d q => by
    have vA : comparison y c f M (l - M) q σ = tA u v (l - M) M σ X q δ := by
      rw [comparison, cA, fA, tA, ← hy]; ring
    have vC : comparison y c f M (w - L) q σ = tC u v (w - L) L σ ε q δ := by
      rw [comparison, cC, fC, tC, ← hy, show q - L = (q - M) + (M - L) by abel, inner_add_right, inner_add_right]; ring
    have vy : comparison y c f M y q σ = 0 := by
      rw [comparison, cu, fu, add_zero, sub_self]
    have lin : det3 (l - M) (w - L) y * comparison y c f M d q σ = det3 d (w - L) y * comparison y c f M (l - M) q σ +
        det3 (l - M) d y * comparison y c f M (w - L) q σ + det3 (l - M) (w - L) d * comparison y c f M y q σ := by
      have lin : ∀ (a b : ℝ) (s t : ℝ³), comparison y c f M (a • s + b • t) q σ =
          a * comparison y c f M s q σ + b * comparison y c f M t q σ :=
        fun a b s t => by simp only [comparison, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
      have z : ∀ (a : ℝ) (s : ℝ³), comparison y c f M (a • s) q σ = a * comparison y c f M s q σ := fun a s => by
        simp only [comparison, real_inner_smul_left, real_inner_smul_right]; ring
      have add : ∀ s t : ℝ³, comparison y c f M (s + t) q σ = comparison y c f M s q σ + comparison y c f M t q σ := fun s t => by
        simp only [comparison, inner_add_left, inner_add_right]; ring
      rw [← z, cramer, add, lin, z]
    rw [vA, vC, vy, mul_zero, add_zero] at lin
    have D : det3 (l - M) (w - L) y ≠ 0 := hy ▸ k2
    rw [test, ← hy]
    field_simp
    linear_combination lin
  refine (motion (k := 5) (by norm_num) hr (p := M) (c := c) (f := f) (u := y) (lam := σ) o1 (hy ▸ k1) y0 cu fu fun i q hq => ?_).isLocallyRupert
  rw [key]
  fin_cases i <;> rcases hq with rfl | rfl <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, p, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> exact k4 (_, _) (by simp)

/-! ### The tests near a view in which `m` and `M` have the same height -/

private theorem tA_level {u v A M p : ℝ³} {σ X δ : ℝ} (hp : ⟪u, p - M⟫ = 0) (d : 0 < δ) : tA u v A M σ X p δ =
    σ * ⟪A, p - M⟫ + ⟪v, p - M⟫ + X := by
  rw [tA, inner_add_left, real_inner_smul_left, hp, zero_add, inv_mul_cancel_left₀ d.ne']

private theorem tA_mul {u v A M p : ℝ³} {σ X δ : ℝ} (d : 0 < δ) : δ * tA u v A M σ X p δ =
    δ * (σ * ⟪A, p - M⟫ + X) + ⟪u + δ • v, p - M⟫ := by
  unfold tA; field_simp; ring

private theorem tC_at_C {u v C L : ℝ³} {σ ε δ : ℝ} (h : ⟪u + δ • v, C⟫ ≠ 0) {w : ℝ³} (e : w - L = C) : tC u v C L σ ε w δ = ε := by
  rw [tC, e, mul_div_cancel_right₀ _ h]; ring

private theorem tC_at_L (u v C L : ℝ³) (σ ε δ : ℝ) : tC u v C L σ ε L δ = ε := by simp [tC]

/-- What both theorems use: the orientation and the signs of the determinants at the view `u`. -/
private structure Turns (o : ℝ) (u l M w L m W : ℝ³) : Prop where
  D : 0 < o * det3 (l - M) (w - L) u
  J1 : 0 < o * det3 (M - w) (w - L) u
  J2 : 0 < o * det3 (l - M) (M - w) u
  B : o * det3 (L - m) (w - L) u < 0
  N : o * det3 (m - W) (w - L) u < 0
  AE : o * det3 (l - M) (W - l) u < 0
  NE : 0 < o * det3 (m - W) (W - l) u

private theorem turns {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} (hr : Function.Injective r) {u l M w L m W : ℝ³} {o : ℝ} (o1 : o * o = 1)
    (hC : Ccw x (o • u) r) (hx : (fun i => x (r i)) = ![l, M, w, L, m, W])
    (hD : det3 (l - M) (w - M) u * det3 (l - M) (w - L) u < 0) (hN : det3 (l - M) (w - M) u * det3 (W - m) (w - L) u < 0) :
    Turns o u l M w L m W ∧ det3 (m - M) (W - M) u ≠ 0 := by
  have p : ∀ i, x (r i) = ![l, M, w, L, m, W] i := fun i => congrFun hx i
  have t : ∀ i j : Fin 6, j ≠ i → j ≠ i + 1 → 0 < o * det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u := fun i j j1 j2 => by
    have h : 0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (o • u) := hC i (r j) (hr.ne j1) (hr.ne j2)
    have e : ∀ a b : ℝ³, det3 a b (o • u) = o * det3 a b u := fun a b => by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rwa [e] at h
  have t0 := t 0 2 (by decide) (by decide)
  have t1 := t 1 3 (by decide) (by decide)
  have t2 := t 2 4 (by decide) (by decide)
  have t4 := t 4 0 (by decide) (by decide)
  have t5 := t 5 1 (by decide) (by decide)
  have t4' := t 4 1 (by decide) (by decide)
  simp only [Fin.reduceAdd, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at t0 t1 t2 t4 t5 t4'
  have AJ : 0 < -(o * det3 (l - M) (w - M) u) := by
    have e : det3 (M - l) (w - l) u = -det3 (l - M) (w - M) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e] at t0; linarith
  have prod : ∀ a : ℝ, det3 (l - M) (w - M) u * a < 0 → 0 < o * a := fun a h => by
    refine pos_of_mul_pos_right (a := -(o * det3 (l - M) (w - M) u)) ?_ AJ.le
    have e : -(o * det3 (l - M) (w - M) u) * (o * a) = -(o * o * (det3 (l - M) (w - M) u * a)) := by ring
    rw [e, o1, one_mul]; exact neg_pos.2 h
  have flipN : det3 (m - W) (w - L) u = -det3 (W - m) (w - L) u := by simp only [det3, PiLp.sub_apply]; ring
  refine ⟨⟨prod _ hD, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun e => ?_⟩
  · have e : det3 (w - M) (L - M) u = det3 (M - w) (w - L) u := by simp only [det3, PiLp.sub_apply]; ring
    rwa [e] at t1
  · have e : det3 (l - M) (M - w) u = -det3 (l - M) (w - M) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e]; linarith
  · have e : det3 (L - w) (m - w) u = -det3 (L - m) (w - L) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e] at t2; linarith
  · rw [flipN]; linarith [prod _ hN]
  · have e : det3 (l - W) (M - W) u = -det3 (l - M) (W - l) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e] at t5; linarith
  · have e : det3 (W - m) (l - m) u = det3 (m - W) (W - l) u := by simp only [det3, PiLp.sub_apply]; ring
    rwa [e] at t4
  · have e' : det3 (W - m) (M - m) u = det3 (m - M) (W - M) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e', e, mul_zero] at t4'
    exact lt_irrefl _ t4'

/-- Signs of quotients of determinants. -/
private theorem quot_pos {o a D : ℝ} (hD : 0 < o * D) (ha : 0 < o * a) : 0 < a / D := by
  have o0 : o ≠ 0 := by rintro rfl; simp at hD
  rw [← mul_div_mul_left a D o0]; exact div_pos ha hD

private theorem quot_neg {o a D : ℝ} (hD : 0 < o * D) (ha : o * a < 0) : a / D < 0 := by
  have o0 : o ≠ 0 := by rintro rfl; simp at hD
  rw [← mul_div_mul_left a D o0]; exact div_neg_of_neg_of_pos ha hD

/-- The nine tests that are the same for both theorems. `x0 = X`, `jm` is the value of `tA` at `m`. -/
private theorem common {u v l M w L m W : ℝ³} {o σ X ε jm : ℝ} (T : Turns o u l M w L m W) (hm : ⟪u, m - M⟫ = 0) (hl : 0 < ⟪u, l - M⟫)
    (hw : 0 < ⟪u, w - M⟫) (hL : ⟪u, L - M⟫ < 0) (Z : 0 < ⟪u, w - L⟫) (eps : 0 < ε) (X0 : 0 < X)
    (MJ : 0 < det3 (M - w) (w - L) u / det3 (l - M) (w - L) u * X +
      det3 (l - M) (M - w) u / det3 (l - M) (w - L) u * tC u v (w - L) L σ ε M 0)
    (vm : σ * ⟪l - M, m - M⟫ + ⟪v, m - M⟫ + X = jm)
    (mB : 0 < det3 (L - m) (w - L) u / det3 (l - M) (w - L) u * jm +
      det3 (l - M) (L - m) u / det3 (l - M) (w - L) u * tC u v (w - L) L σ ε m 0)
    (mN : 0 < det3 (m - W) (w - L) u / det3 (l - M) (w - L) u * jm +
      det3 (l - M) (m - W) u / det3 (l - M) (w - L) u * tC u v (w - L) L σ ε m 0) :
    ∀ d p, (d, p) ∈ [(l - M, l), (l - M, M), (M - w, M), (M - w, w), (w - L, w), (w - L, L), (L - m, L), (L - m, m), (m - W, m)] →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L σ X ε d p δ := by
  intro d p h
  have D0 : det3 (l - M) (w - L) u ≠ 0 := fun e => by have := T.D; simp [e] at this
  have D0' : det3 (l - M) (w - L) (u + (0 : ℝ) • v) ≠ 0 := by simpa using D0
  have Z' : ⟪u + (0 : ℝ) • v, w - L⟫ ≠ 0 := by simpa using Z.ne'
  have cq : ∀ a b : ℝ³, ContinuousAt (fun δ : ℝ => det3 a b (u + δ • v) / det3 (l - M) (w - L) (u + δ • v)) 0 :=
    fun a b => cont_quot a b _ _ u v D0
  have cC : ∀ p : ℝ³, ContinuousAt (fun δ : ℝ => tC u v (w - L) L σ ε p δ) 0 := fun p => cont_tC Z.ne'
  have hZ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ⟪u + δ • v, w - L⟫ ≠ 0 := by
    have c : Continuous fun δ : ℝ => ⟪u + δ • v, w - L⟫ := by fun_prop
    exact nhdsWithin_le_nhds (c.continuousAt.eventually_ne Z')
  have hD : ∀ᶠ δ in 𝓝[>] (0 : ℝ), det3 (l - M) (w - L) (u + δ • v) ≠ 0 :=
    nhdsWithin_le_nhds ((cont_det _ _ u v).continuousAt.eventually_ne D0')
  -- a test at a point of another height, multiplied by `δ`
  have far : ∀ d p : ℝ³, 0 < det3 d (w - L) u / det3 (l - M) (w - L) u * ⟪u, p - M⟫ →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L σ X ε d p δ := fun d p h => by
    refine eventually_of (g := fun δ => det3 d (w - L) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) *
        (δ * (σ * ⟪l - M, p - M⟫ + X) + ⟪u + δ • v, p - M⟫) +
        δ * (det3 (l - M) d (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L σ ε p δ)) ?_ (by simpa using h) ?_
    · have c1 := cont_line u v (p - M) (σ * ⟪l - M, p - M⟫ + X)
      exact ((cq _ _).mul c1).add (continuousAt_id.mul ((cq _ _).mul (cC p)))
    · intro δ d0 hg
      refine pos_of_mul_pos_right (a := δ) (lt_of_lt_of_eq hg ?_) d0.le
      rw [← tA_mul d0, test]; ring
  -- a test at a point of the same height
  have near : ∀ d p : ℝ³, ⟪u, p - M⟫ = 0 → 0 < det3 d (w - L) u / det3 (l - M) (w - L) u * (σ * ⟪l - M, p - M⟫ + ⟪v, p - M⟫ + X) +
      det3 (l - M) d u / det3 (l - M) (w - L) u * tC u v (w - L) L σ ε p 0 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L σ X ε d p δ := fun d p hp h => by
    refine eventually_of (g := fun δ => det3 d (w - L) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) *
        (σ * ⟪l - M, p - M⟫ + ⟪v, p - M⟫ + X) +
        det3 (l - M) d (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L σ ε p δ) ?_ (by simpa using h) ?_
    · exact ((cq _ _).mul continuousAt_const).add ((cq _ _).mul (cC p))
    · intro δ d0 hg
      rwa [test, tA_level hp d0]
  have selfA : ∀ δ : ℝ, det3 (l - M) (l - M) (u + δ • v) = 0 := fun δ => by unfold det3; ring
  have selfC : ∀ δ : ℝ, det3 (w - L) (w - L) (u + δ • v) = 0 := fun δ => by unfold det3; ring
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
  all_goals rw [e]
  · refine far _ _ ?_
    rw [div_self D0, one_mul]; exact hl
  · refine near _ _ (by simp) ?_
    have a : det3 (l - M) (l - M) u = 0 := by simpa using selfA 0
    rw [div_self D0, a]; simpa using X0
  · refine near _ _ (by simp) ?_
    simpa using MJ
  · exact far _ _ (mul_pos (quot_pos T.D T.J1) hw)
  · filter_upwards [hZ, hD] with δ h1 h2
    rw [test, selfC, zero_div, zero_mul, zero_add, div_self h2, one_mul, tC_at_C h1 rfl]; exact eps
  · filter_upwards [hD] with δ h2
    rw [test, selfC, zero_div, zero_mul, zero_add, div_self h2, one_mul, tC_at_L]; exact eps
  · exact far _ _ (mul_pos_of_neg_of_neg (quot_neg T.D T.B) hL)
  · refine near _ _ hm ?_
    rwa [vm]
  · refine near _ _ hm ?_
    rwa [vm]

/-! ### Proofs -/


/-- Values of `X` and `jm` for `common`. -/
private theorem choose_values {a b aB bB aN bN hM hm : ℝ} (ha : 0 < a) (hB : aB < 0) (hN : aN < 0) :
    ∃ X jm : ℝ, 0 < X ∧ 0 < a * X + b * hM ∧ 0 < aB * jm + bB * hm ∧ 0 < aN * jm + bN * hm := by
  have big : ∀ c d : ℝ, 0 < c → ∀ X, -d / c < X → 0 < c * X + d := fun c d hc X h => by
    rw [div_lt_iff₀ hc] at h; linarith
  refine ⟨max 0 (-(b * hM) / a) + 1, -(max (-(bB * hm) / -aB) (-(bN * hm) / -aN) + 1), by positivity, ?_, ?_, ?_⟩
  · exact big _ _ ha _ (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))
  · rw [show ∀ t : ℝ, aB * -t = -aB * t from fun t => by ring]
    exact big _ _ (neg_pos.2 hB) _ (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))
  · rw [show ∀ t : ℝ, aN * -t = -aN * t from fun t => by ring]
    exact big _ _ (neg_pos.2 hN) _ (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))

/-- The orientation. -/
private theorem orient {n : ℕ} {x : Fin n → ℝ³} {r : Fin 6 → Fin n} (hr : Function.Injective r) {u : ℝ³} (hO : HasOutline x u r) :
    ∃ o : ℝ, o * o = 1 ∧ Ccw x (o • u) r := by
  rcases ccw_or (k := 5) (by norm_num) hr hO with h | h
  · exact ⟨1, one_mul _, by rwa [one_smul]⟩
  · exact ⟨-1, by norm_num, by rwa [neg_one_smul]⟩

theorem _root_.MinimalityExtra.hexagonalOutlinesAtAViewWithThreeCornersAtOneHeightAreLocallyRupert :
    HexagonalOutlinesAtAViewWithThreeCornersAtOneHeightAreLocallyRupert := by
  intro n x r u l M w L m W hr hO hx hm hW hLm hml hmw hD hN hE hG
  obtain ⟨o, o1, hC⟩ := orient hr hO
  obtain ⟨T, ind⟩ := turns hr o1 hC hx hD hN
  have D0 : det3 (l - M) (w - L) u ≠ 0 := fun e => by have := T.D; simp [e] at this
  have mM : ⟪u, m⟫ = ⟪u, M⟫ := by rw [inner_sub_right] at hm; linarith
  have WM : ⟪u, W⟫ = ⟪u, M⟫ := by rw [inner_sub_right] at hW; linarith
  have Zl : 0 < ⟪u, l - M⟫ := by rw [inner_sub_right]; linarith
  have Zw : 0 < ⟪u, w - M⟫ := by rw [inner_sub_right]; linarith
  have ZL : ⟪u, L - M⟫ < 0 := by rw [inner_sub_right]; linarith
  have Z : 0 < ⟪u, w - L⟫ := by rw [inner_sub_right]; linarith
  have rN : det3 (m - W) (w - L) u / det3 (l - M) (w - L) u < 0 := quot_neg T.D T.N
  have rE : 0 < det3 (W - l) (w - L) u / det3 (l - M) (w - L) u := by
    refine quot_pos T.D ?_
    have e : det3 (W - l) (w - L) u = -det3 (l - W) (w - L) u := by simp only [det3, PiLp.sub_apply]; ring
    have AJ : det3 (l - M) (M - w) u = -det3 (l - M) (w - M) u := by simp only [det3, PiLp.sub_apply]; ring
    have h := T.J2
    rw [AJ] at h
    rw [e]
    refine pos_of_mul_pos_right (a := o * -det3 (l - M) (w - M) u) (lt_of_lt_of_eq hE ?_) h.le
    linear_combination (-(det3 (l - M) (w - M) u * det3 (l - W) (w - L) u)) * o1
  have rAE : det3 (l - M) (W - l) u / det3 (l - M) (w - L) u < 0 := quot_neg T.D T.AE
  -- the number
  obtain ⟨G, hG'⟩ : ∃ G, G = ⟪w - L, W - L⟫ - ⟪w - L, w - L⟫ * ⟪u, W - L⟫ / ⟪u, w - L⟫ := ⟨_, rfl⟩
  have G0 : G ≠ 0 := by
    refine fun e => hG ?_
    have z : ⟪u, W - L⟫ = ⟪u, m⟫ - ⟪u, L⟫ := by rw [inner_sub_right, WM, mM]
    have z' : ⟪u, w⟫ - ⟪u, L⟫ = ⟪u, w - L⟫ := by rw [inner_sub_right]
    rw [z', ← sub_sub, inner_sub_right _ (W - L), real_inner_smul_right, ← z, ← e, hG']; ring
  have hW0 : ∀ v : ℝ³, tC u v (w - L) L (-G) (G ^ 2 / 2) W 0 = -(G ^ 2 / 2) := fun v => by
    simp only [tC, zero_smul, add_zero]
    rw [show -G * ⟪w - L, w - L⟫ * ⟪u, W - L⟫ / ⟪u, w - L⟫ = -G * (⟪w - L, w - L⟫ * ⟪u, W - L⟫ / ⟪u, w - L⟫) by ring]
    linear_combination G * hG'
  have G2 : 0 < G ^ 2 / 2 := by positivity
  have h0 : ∀ v v' p : ℝ³, ∀ σ ε, tC u v (w - L) L σ ε p 0 = tC u v' (w - L) L σ ε p 0 := fun v v' p σ ε => by simp [tC]
  obtain ⟨X, jm, X0, MJ, mB, mN⟩ := choose_values (a := det3 (M - w) (w - L) u / det3 (l - M) (w - L) u)
    (b := det3 (l - M) (M - w) u / det3 (l - M) (w - L) u) (aB := det3 (L - m) (w - L) u / det3 (l - M) (w - L) u)
    (bB := det3 (l - M) (L - m) u / det3 (l - M) (w - L) u) (aN := det3 (m - W) (w - L) u / det3 (l - M) (w - L) u)
    (bN := det3 (l - M) (m - W) u / det3 (l - M) (w - L) u) (hM := tC u 0 (w - L) L (-G) (G ^ 2 / 2) M 0)
    (hm := tC u 0 (w - L) L (-G) (G ^ 2 / 2) m 0) (quot_pos T.D T.J1) (quot_neg T.D T.B) rN
  -- the value `j` at `W`
  have pl : det3 (m - W) (w - L) u / det3 (l - M) (w - L) u * (det3 (l - M) (W - l) u / det3 (l - M) (w - L) u) -
      det3 (l - M) (m - W) u / det3 (l - M) (w - L) u * (det3 (W - l) (w - L) u / det3 (l - M) (w - L) u) =
      det3 (m - W) (W - l) u / det3 (l - M) (w - L) u := by
    rw [div_mul_div_comm, div_mul_div_comm, div_sub_div_same, div_eq_div_iff (mul_ne_zero D0 D0) D0]
    linear_combination det3 (l - M) (w - L) u * plucker (m - W) (W - l) (w - L) (l - M) u
  have pl0 := quot_pos T.D T.NE
  rw [← pl] at pl0
  obtain ⟨j, j1, j2⟩ : ∃ j, 0 < det3 (m - W) (w - L) u / det3 (l - M) (w - L) u * j +
        det3 (l - M) (m - W) u / det3 (l - M) (w - L) u * -(G ^ 2 / 2) ∧
      0 < det3 (W - l) (w - L) u / det3 (l - M) (w - L) u * j +
        det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * -(G ^ 2 / 2) := by
    generalize det3 (m - W) (w - L) u / det3 (l - M) (w - L) u = p at rN pl0 ⊢
    generalize det3 (l - M) (m - W) u / det3 (l - M) (w - L) u = q at pl0 ⊢
    generalize det3 (W - l) (w - L) u / det3 (l - M) (w - L) u = s at rE pl0 ⊢
    generalize det3 (l - M) (W - l) u / det3 (l - M) (w - L) u = t at pl0 ⊢
    have p0 := rN.ne
    have s0 := rE.ne'
    have gap : t / s * (G ^ 2 / 2) - q / p * (G ^ 2 / 2) = (p * t - q * s) / (p * s) * (G ^ 2 / 2) := by field_simp
    have neg : (p * t - q * s) / (p * s) * (G ^ 2 / 2) < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg pl0 (mul_neg_of_neg_of_pos rN rE)) G2
    refine ⟨(t / s * (G ^ 2 / 2) + q / p * (G ^ 2 / 2)) / 2, ?_, ?_⟩
    · have e : p * ((t / s * (G ^ 2 / 2) + q / p * (G ^ 2 / 2)) / 2) + q * -(G ^ 2 / 2) =
          p / 2 * (t / s * (G ^ 2 / 2) - q / p * (G ^ 2 / 2)) := by field_simp; ring
      rw [e, gap]; exact mul_pos_of_neg_of_neg (by linarith) neg
    · have e : s * ((t / s * (G ^ 2 / 2) + q / p * (G ^ 2 / 2)) / 2) + t * -(G ^ 2 / 2) =
          -(s / 2) * (t / s * (G ^ 2 / 2) - q / p * (G ^ 2 / 2)) := by field_simp; ring
      rw [e, gap]; exact mul_pos_of_neg_of_neg (by linarith) neg
  -- the direction of the views
  obtain ⟨v, v1, v2, -⟩ := exists_screen ind (jm - X - -G * ⟪l - M, m - M⟫) (j - X - -G * ⟪l - M, W - M⟫)
  have vm : -G * ⟪l - M, m - M⟫ + ⟪v, m - M⟫ + X = jm := by rw [v1]; ring
  have vW : -G * ⟪l - M, W - M⟫ + ⟪v, W - M⟫ + X = j := by rw [v2]; ring
  have cm := common (v := v) (σ := -G) (ε := G ^ 2 / 2) (X := X) (jm := jm) T hm Zl Zw ZL Z G2 X0 (by rw [tC_zero u v]; exact MJ) vm
    (by rw [tC_zero u v]; exact mB) (by rw [tC_zero u v]; exact mN)
  refine of_views hr (v := v) (σ := -G) (X := X) (ε := G ^ 2 / 2) hx o1 hC D0 Z.ne' fun d p h => ?_
  have D0' : det3 (l - M) (w - L) (u + (0 : ℝ) • v) ≠ 0 := by simpa using D0
  have Z' : ⟪u + (0 : ℝ) • v, w - L⟫ ≠ 0 := by simpa using Z.ne'
  have cq : ∀ a b : ℝ³, ContinuousAt (fun δ : ℝ => det3 a b (u + δ • v) / det3 (l - M) (w - L) (u + δ • v)) 0 :=
    fun a b => cont_quot a b _ _ u v D0
  have cC : ∀ p : ℝ³, ContinuousAt (fun δ : ℝ => tC u v (w - L) L (-G) (G ^ 2 / 2) p δ) 0 := fun p => cont_tC Z.ne'
  -- the two tests at `W`
  have atW : ∀ d : ℝ³, 0 < det3 d (w - L) u / det3 (l - M) (w - L) u * j +
      det3 (l - M) d u / det3 (l - M) (w - L) u * -(G ^ 2 / 2) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L (-G) X (G ^ 2 / 2) d W δ := fun d h => by
    refine eventually_of (g := fun δ => det3 d (w - L) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * j +
        det3 (l - M) d (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L (-G) (G ^ 2 / 2) W δ)
      (((cq _ _).mul continuousAt_const).add ((cq _ _).mul (cC W))) (by simp only [zero_smul, add_zero]; rw [hW0]; exact h) fun δ d0 hg => ?_
    rwa [test, tA_level hW d0, vW]
  by_cases h9 : (d, p) ∈ [(l - M, l), (l - M, M), (M - w, M), (M - w, w), (w - L, w), (w - L, L), (L - m, L), (L - m, m), (m - W, m)]
  · exact cm d p h9
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h h9
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := h9
  simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, false_or] at h
  rcases h with e | e | e
  all_goals rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · exact atW _ j1
  · exact atW _ j2
  · -- the test at `l` on `Wl`
    refine eventually_of (g := fun δ => det3 (W - l) (w - L) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) *
        (δ * (-G * ⟪l - M, l - M⟫ + X) + ⟪u + δ • v, l - M⟫) +
        δ * (det3 (l - M) (W - l) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L (-G) (G ^ 2 / 2) l δ)) ?_
      (by simpa using mul_pos rE Zl) fun δ d0 hg => ?_
    · have c1 := cont_line u v (l - M) (-G * ⟪l - M, l - M⟫ + X)
      exact ((cq _ _).mul c1).add (continuousAt_id.mul ((cq _ _).mul (cC l)))
    · refine pos_of_mul_pos_right (a := δ) (lt_of_lt_of_eq hg ?_) d0.le
      rw [← tA_mul d0, test]; ring

theorem _root_.MinimalityExtra.hexagonalOutlinesAtAViewWithTwoParallelSidesAreLocallyRupert :
    HexagonalOutlinesAtAViewWithTwoParallelSidesAreLocallyRupert := by
  intro n x r u l M w L m W hr hO hx hm hLm hml hmw hWm hE hD hN hind hG
  obtain ⟨o, o1, hC⟩ := orient hr hO
  obtain ⟨T, -⟩ := turns hr o1 hC hx hD hN
  have D0 : det3 (l - M) (w - L) u ≠ 0 := fun e => by have := T.D; simp [e] at this
  have mM : ⟪u, m⟫ = ⟪u, M⟫ := by rw [inner_sub_right] at hm; linarith
  have Zl : 0 < ⟪u, l - M⟫ := by rw [inner_sub_right]; linarith
  have Zw : 0 < ⟪u, w - M⟫ := by rw [inner_sub_right]; linarith
  have ZW : ⟪u, W - M⟫ < 0 := by rw [inner_sub_right]; linarith
  have ZL : ⟪u, L - M⟫ < 0 := by rw [inner_sub_right]; linarith
  have Z : 0 < ⟪u, w - L⟫ := by rw [inner_sub_right]; linarith
  have ZE : ⟪u, l - W⟫ = ⟪u, l - M⟫ - ⟪u, W - M⟫ := by simp only [inner_sub_right]; ring
  have ZE0 : ⟪u, l - W⟫ ≠ 0 := by rw [ZE]; linarith
  have rN : det3 (m - W) (w - L) u / det3 (l - M) (w - L) u < 0 := quot_neg T.D T.N
  have rAE : det3 (l - M) (W - l) u / det3 (l - M) (w - L) u < 0 := quot_neg T.D T.AE
  have E0 : det3 (W - l) (w - L) u = 0 := by
    have e : det3 (W - l) (w - L) u = -det3 (l - W) (w - L) u := by simp only [det3, PiLp.sub_apply]; ring
    rw [e, hE, neg_zero]
  -- the number
  obtain ⟨H, hH⟩ : ∃ H : ℝ³ → ℝ, ∀ q, H q =
      ⟪w - L, q - L⟫ - ⟪w - L, w - L⟫ * ⟪u, q - L⟫ / ⟪u, w - L⟫ := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG'⟩ : ∃ G, G = (⟪u, l - M⟫ * H W - ⟪u, W - M⟫ * H l) / ⟪u, l - W⟫ := ⟨_, rfl⟩
  have G0 : G ≠ 0 := by
    refine fun e => hG ?_
    have z' : ⟪u, w⟫ - ⟪u, L⟫ = ⟪u, w - L⟫ := by rw [inner_sub_right]
    have z'' : ⟪u, l⟫ - ⟪u, W⟫ = ⟪u, l - W⟫ := by rw [inner_sub_right]
    have z1 : ⟪u, m⟫ - ⟪u, L⟫ = -⟪u, L - M⟫ := by rw [inner_sub_right, mM]; ring
    have z2 : ⟪u, m⟫ - ⟪u, W⟫ = -⟪u, W - M⟫ := by rw [inner_sub_right, mM]; ring
    have zW : ⟪u, W - L⟫ = ⟪u, W - M⟫ - ⟪u, L - M⟫ := by simp only [inner_sub_right]; ring
    have zl : ⟪u, l - L⟫ = ⟪u, l - M⟫ - ⟪u, L - M⟫ := by simp only [inner_sub_right]; ring
    have k : ⟪w - L, W + (-⟪u, W - M⟫ / ⟪u, l - W⟫) • (l - W) - (L + (-⟪u, L - M⟫ / ⟪u, w - L⟫) • (w - L))⟫ = G := by
      have a : ∀ s t : ℝ, ⟪w - L, W + s • (l - W) - (L + t • (w - L))⟫ =
          (1 - s) * ⟪w - L, W - L⟫ + s * ⟪w - L, l - L⟫ - t * ⟪w - L, w - L⟫ := fun s t => by
        rw [show W + s • (l - W) - (L + t • (w - L)) = (1 - s) • (W - L) + s • (l - L) - t • (w - L) by module,
          inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
      have d : ⟪u, l - M⟫ - ⟪u, W - M⟫ ≠ 0 := ZE ▸ ZE0
      rw [a, hG', hH, hH, zW, zl, ZE]
      field_simp
      ring
    rw [z', z'', z1, z2, k, e]
  have G2 : 0 < G ^ 2 / 2 := by positivity
  have hq : ∀ v q : ℝ³, tC u v (w - L) L (-G) (G ^ 2 / 2) q 0 = -G * H q + G ^ 2 / 2 := fun v q => by
    simp only [tC, zero_smul, add_zero, hH]; ring
  have mix : ⟪u, l - M⟫ * (-G * H W + G ^ 2 / 2) - ⟪u, W - M⟫ * (-G * H l + G ^ 2 / 2) = -(⟪u, l - W⟫ * (G ^ 2 / 2)) := by
    have k : ⟪u, l - M⟫ * H W - ⟪u, W - M⟫ * H l = G * ⟪u, l - W⟫ := by rw [hG', div_mul_cancel₀ _ ZE0]
    rw [ZE] at k ⊢
    linear_combination (-G) * k
  have h0 : ∀ v v' p : ℝ³, ∀ σ ε, tC u v (w - L) L σ ε p 0 = tC u v' (w - L) L σ ε p 0 := fun v v' p σ ε => by simp [tC]
  obtain ⟨X, jm, X0, MJ, mB, mN⟩ := choose_values (a := det3 (M - w) (w - L) u / det3 (l - M) (w - L) u)
    (b := det3 (l - M) (M - w) u / det3 (l - M) (w - L) u) (aB := det3 (L - m) (w - L) u / det3 (l - M) (w - L) u)
    (bB := det3 (l - M) (L - m) u / det3 (l - M) (w - L) u) (aN := det3 (m - W) (w - L) u / det3 (l - M) (w - L) u)
    (bN := det3 (l - M) (m - W) u / det3 (l - M) (w - L) u) (hM := tC u 0 (w - L) L (-G) (G ^ 2 / 2) M 0)
    (hm := tC u 0 (w - L) L (-G) (G ^ 2 / 2) m 0) (quot_pos T.D T.J1) (quot_neg T.D T.B) rN
  -- the direction of the views, with the slope `k` of the coordinate of `E`
  obtain ⟨v, k, vm, ek, j1, j2⟩ : ∃ v : ℝ³, ∃ k : ℝ, -G * ⟪l - M, m - M⟫ + ⟪v, m - M⟫ + X = jm ∧
      det3 (W - l) (w - L) v = k * det3 (l - M) (w - L) u ∧
      0 < k * ⟪u, W - M⟫ + det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * (-G * H W + G ^ 2 / 2) ∧
      0 < k * ⟪u, l - M⟫ + det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * (-G * H l + G ^ 2 / 2) := by
    have cr : ∀ z : ℝ³, det3 (W - l) (w - L) z = -⟪cross (l - W) (w - L), z⟫ := fun z => by
      simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    by_cases par : cross (l - W) (w - L) = 0
    · -- the two sides are parallel in space
      have prop : ⟪u, w - L⟫ • (l - W) = ⟪u, l - W⟫ • (w - L) := by
        have c0 := congrArg (fun z : ℝ³ => z 0) par
        have c1 := congrArg (fun z : ℝ³ => z 1) par
        have c2 := congrArg (fun z : ℝ³ => z 2) par
        simp only [cross, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at c0 c1 c2
        ext i
        fin_cases i <;> simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
        · linear_combination u 1 * c2 - u 2 * c1
        · linear_combination u 2 * c0 - u 0 * c2
        · linear_combination u 0 * c1 - u 1 * c0
      have same : H l = H W := by
        have a : H l - H W = ⟪w - L, l - W⟫ - ⟪w - L, w - L⟫ * ⟪u, l - W⟫ / ⟪u, w - L⟫ := by
          rw [hH, hH]; simp only [inner_sub_right]; ring
        have b := congrArg (fun z => ⟪w - L, z⟫) prop
        simp only [real_inner_smul_right] at b
        have c : ⟪w - L, l - W⟫ = ⟪w - L, w - L⟫ * ⟪u, l - W⟫ / ⟪u, w - L⟫ := by
          rw [eq_div_iff Z.ne']; linear_combination b
        rw [c, sub_self] at a
        exact sub_eq_zero.1 a
      have neg : -G * H W + G ^ 2 / 2 < 0 := by
        have e : ⟪u, l - W⟫ * (-G * H W + G ^ 2 / 2) = -(⟪u, l - W⟫ * (G ^ 2 / 2)) := by rw [← mix, same, ZE]; ring
        rw [← mul_neg] at e
        rw [mul_left_cancel₀ ZE0 e]; linarith
      obtain ⟨v, v1, -, -⟩ : ∃ v : ℝ³, ⟪v, m - M⟫ = jm - X - -G * ⟪l - M, m - M⟫ ∧ True ∧ True := by
        have mm : m - M ≠ 0 := fun e => by
          have h := (turns hr o1 hC hx hD hN).2
          exact h (by rw [e]; simp [det3])
        refine ⟨((jm - X - -G * ⟪l - M, m - M⟫) / ⟪m - M, m - M⟫) • (m - M), ?_, trivial, trivial⟩
        rw [real_inner_smul_left, div_mul_cancel₀ _ (real_inner_self_pos.2 mm).ne']
      refine ⟨v, 0, by rw [v1]; ring, by rw [cr, par, inner_zero_left, neg_zero, zero_mul], ?_, ?_⟩
      · rw [zero_mul, zero_add]; exact mul_pos_of_neg_of_neg rAE neg
      · rw [zero_mul, zero_add, same]; exact mul_pos_of_neg_of_neg rAE neg
    · have ind := hind.resolve_left par
      obtain ⟨k, k1, k2⟩ : ∃ k, 0 < k * ⟪u, W - M⟫ + det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * (-G * H W + G ^ 2 / 2) ∧
          0 < k * ⟪u, l - M⟫ + det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * (-G * H l + G ^ 2 / 2) := by
        generalize det3 (l - M) (W - l) u / det3 (l - M) (w - L) u = s at rAE ⊢
        generalize -G * H W + G ^ 2 / 2 = a at mix ⊢
        generalize -G * H l + G ^ 2 / 2 = b at mix ⊢
        have W0 := ZW.ne
        have l0 := Zl.ne'
        have gap : -s * a / ⟪u, W - M⟫ - -s * b / ⟪u, l - M⟫ =
            s * (⟪u, l - W⟫ * (G ^ 2 / 2)) / (⟪u, W - M⟫ * ⟪u, l - M⟫) := by
          field_simp
          linear_combination (-2 * s) * mix
        have pos : 0 < s * (⟪u, l - W⟫ * (G ^ 2 / 2)) / (⟪u, W - M⟫ * ⟪u, l - M⟫) :=
          div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos rAE (mul_pos (by rw [ZE]; linarith) G2)) (mul_neg_of_neg_of_pos ZW Zl)
        refine ⟨(-s * a / ⟪u, W - M⟫ + -s * b / ⟪u, l - M⟫) / 2, ?_, ?_⟩
        · have e : (-s * a / ⟪u, W - M⟫ + -s * b / ⟪u, l - M⟫) / 2 * ⟪u, W - M⟫ + s * a =
              -⟪u, W - M⟫ / 2 * (-s * a / ⟪u, W - M⟫ - -s * b / ⟪u, l - M⟫) := by field_simp; ring
          rw [e, gap]; exact mul_pos (by linarith) pos
        · have e : (-s * a / ⟪u, W - M⟫ + -s * b / ⟪u, l - M⟫) / 2 * ⟪u, l - M⟫ + s * b =
              ⟪u, l - M⟫ / 2 * (-s * a / ⟪u, W - M⟫ - -s * b / ⟪u, l - M⟫) := by field_simp; ring
          rw [e, gap]; exact mul_pos (by linarith) pos
      obtain ⟨v, v1, v2, -⟩ := exists_screen ind (jm - X - -G * ⟪l - M, m - M⟫) (-(k * det3 (l - M) (w - L) u))
      refine ⟨v, k, by rw [v1]; ring, ?_, k1, k2⟩
      rw [cr, real_inner_comm, v2, neg_neg]
  have cm := common (v := v) (σ := -G) (ε := G ^ 2 / 2) (X := X) (jm := jm) T hm Zl Zw ZL Z G2 X0 (by rw [tC_zero u v]; exact MJ) vm
    (by rw [tC_zero u v]; exact mB) (by rw [tC_zero u v]; exact mN)
  refine of_views hr (v := v) (σ := -G) (X := X) (ε := G ^ 2 / 2) hx o1 hC D0 Z.ne' fun d p h => ?_
  have D0' : det3 (l - M) (w - L) (u + (0 : ℝ) • v) ≠ 0 := by simpa using D0
  have Z' : ⟪u + (0 : ℝ) • v, w - L⟫ ≠ 0 := by simpa using Z.ne'
  have cq : ∀ a b : ℝ³, ContinuousAt (fun δ : ℝ => det3 a b (u + δ • v) / det3 (l - M) (w - L) (u + δ • v)) 0 :=
    fun a b => cont_quot a b _ _ u v D0
  have cC : ∀ p : ℝ³, ContinuousAt (fun δ : ℝ => tC u v (w - L) L (-G) (G ^ 2 / 2) p δ) 0 := fun p => cont_tC Z.ne'
  have cT : ∀ p : ℝ³, ContinuousAt (fun δ : ℝ => δ * (-G * ⟪l - M, p - M⟫ + X) + ⟪u + δ • v, p - M⟫) 0 := fun p =>
    cont_line u v (p - M) _
  -- the test on `mW` at `W`
  have WN : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L (-G) X (G ^ 2 / 2) (m - W) W δ := by
    refine eventually_of (g := fun δ => det3 (m - W) (w - L) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) *
        (δ * (-G * ⟪l - M, W - M⟫ + X) + ⟪u + δ • v, W - M⟫) +
        δ * (det3 (l - M) (m - W) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L (-G) (G ^ 2 / 2) W δ))
      (((cq _ _).mul (cT W)).add (continuousAt_id.mul ((cq _ _).mul (cC W)))) (by simpa using mul_pos_of_neg_of_neg rN ZW)
      fun δ d0 hg => ?_
    refine pos_of_mul_pos_right (a := δ) (lt_of_lt_of_eq hg ?_) d0.le
    rw [← tA_mul d0, test]; ring
  -- the two tests on `Wl`
  have onE : ∀ p : ℝ³, 0 < k * ⟪u, p - M⟫ + det3 (l - M) (W - l) u / det3 (l - M) (w - L) u * (-G * H p + G ^ 2 / 2) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < test u v (l - M) (w - L) M L (-G) X (G ^ 2 / 2) (W - l) p δ := fun p h => by
    have lin : ∀ δ, det3 (W - l) (w - L) (u + δ • v) = δ * (k * det3 (l - M) (w - L) u) := fun δ => by
      have e : det3 (W - l) (w - L) (u + δ • v) = det3 (W - l) (w - L) u + δ * det3 (W - l) (w - L) v := by
        simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e, E0, ek, zero_add]
    have c1 : ContinuousAt (fun δ : ℝ => k * det3 (l - M) (w - L) u / det3 (l - M) (w - L) (u + δ • v)) 0 :=
      continuousAt_const.div (cont_det _ _ u v).continuousAt (by simpa using D0)
    refine eventually_of (g := fun δ => k * det3 (l - M) (w - L) u / det3 (l - M) (w - L) (u + δ • v) *
        (δ * (-G * ⟪l - M, p - M⟫ + X) + ⟪u + δ • v, p - M⟫) +
        det3 (l - M) (W - l) (u + δ • v) / det3 (l - M) (w - L) (u + δ • v) * tC u v (w - L) L (-G) (G ^ 2 / 2) p δ)
      ((c1.mul (cT p)).add ((cq _ _).mul (cC p))) ?_ fun δ d0 hg => ?_
    · simp only [zero_smul, add_zero, zero_mul, zero_add, mul_div_cancel_right₀ _ D0, hq]
      exact h
    · rw [test, lin]
      rw [← tA_mul d0] at hg
      exact lt_of_lt_of_eq hg (by ring)
  by_cases h9 : (d, p) ∈ [(l - M, l), (l - M, M), (M - w, M), (M - w, w), (w - L, w), (w - L, L), (L - m, L), (L - m, m), (m - W, m)]
  · exact cm d p h9
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h h9
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := h9
  simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, false_or] at h
  rcases h with e | e | e
  all_goals rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
  · exact WN
  · exact onE _ j1
  · exact onE _ j2

/-! ### Examples: the hypotheses can be satisfied -/

/-- A hexagon with heights: `l M w L m W`. -/
private def ex1 : Fin 6 → ℝ³ := ![!₂[0, 2, 1], !₂[2, 1, 0], !₂[2, -1, 1], !₂[0, -2, -1], !₂[-2, -1, 0], !₂[-3, 1, 0]]

example : IsLocallyRupert (univ.image ex1) := by
  have O : HasOutline (k := 5) ex1 !₂[0, 0, 1] id := by
    refine ⟨fun h => by simpa using congrArg (fun z : ℝ³ => z 2) h, fun i => ?_⟩
    refine ⟨![!₂[1, 2, 0], !₂[2, 0, 0], !₂[1, -2, 0], !₂[-1, -2, 0], !₂[-2, -1, 0], !₂[-1, 3, 0]] i, ?_, ?_, fun j h1 h2 => ?_⟩
    · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · fin_cases i <;> simp [ex1, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [ex1, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 ⊢ <;> norm_num
  refine hexagonalOutlinesAtAViewWithThreeCornersAtOneHeightAreLocallyRupert 6 ex1 id _ _ _ _ _ _ _ Function.injective_id O rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp [det3, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

/-- A hexagon with two parallel sides. -/
private def ex2 : Fin 6 → ℝ³ := ![!₂[0, 2, 1], !₂[2, 1, 0], !₂[2, -1, 2], !₂[0, -2, -1], !₂[-2, -1, 0], !₂[-2, 1, -1]]

example : IsLocallyRupert (univ.image ex2) := by
  have O : HasOutline (k := 5) ex2 !₂[0, 0, 1] id := by
    refine ⟨fun h => by simpa using congrArg (fun z : ℝ³ => z 2) h, fun i => ?_⟩
    refine ⟨![!₂[1, 2, 0], !₂[2, 0, 0], !₂[1, -2, 0], !₂[-1, -2, 0], !₂[-2, 0, 0], !₂[-1, 2, 0]] i, ?_, ?_, fun j h1 h2 => ?_⟩
    · fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three]
    · fin_cases i <;> simp [ex2, PiLp.inner_apply, Fin.sum_univ_three] <;> norm_num
    · fin_cases i <;> fin_cases j <;> simp [ex2, PiLp.inner_apply, Fin.sum_univ_three] at h1 h2 ⊢ <;> norm_num
  refine hexagonalOutlinesAtAViewWithTwoParallelSidesAreLocallyRupert 6 ex2 id _ _ _ _ _ _ _ Function.injective_id O rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr ?_) ?_
  all_goals simp [det3, cross, PiLp.inner_apply, Fin.sum_univ_three]
  all_goals norm_num

end MinimalityExtra.LimitViews
