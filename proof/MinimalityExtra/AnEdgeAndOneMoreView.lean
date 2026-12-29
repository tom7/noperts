module

public import MinimalityExtra
public import MinimalityExtra.TwoFacesAtAPole

/-!
# An edge with a quadrilateral or pentagon shadow, and one more view

Proofs of `QuadrilateralAtAnEdgeIsPerpendicular`, `QuadrilateralAtAnEdgeWithARowIsLocallyRupert`, `PentagonAtAnEdgeIsLocallyRupert` and `PentagonAtAnEdgeWithARowIsLocallyRupert`.

- `near_edge`: Next to a view along an edge, each of the two ends can be the corner of the outline. (Any number of corners and points.)
- `meet`: If the plane of `B`, `Q`, `E` meets the edge at `s`, then the segments `s Q` and `B E` meet in space.
- `twoPeaks_iff`: when both pentagons at the edge have two peaks.
- `twoFaces_of_pentagon`: `TwoFacesAtAPoleWithAnIntervalIsLocallyRupert` is a case of the pentagon at an edge.
- `pentagon_example`, `square_isLocallyRupert`: examples that satisfy the hypotheses.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace EdgeRow

open LeverPentagon (S ccw_or S_neg index_ne locallyRupert_of_outline)
open LeverAlongAnEdge (outline_of_cross)
open FoldedRoof (Dual dual)
open TwoFaces (UnimodalOutline Shape rises)

variable {n k : ℕ} {x : Fin n → ℝ³} {a u r : ℝ³}

/-! ### Outlines next to the edge -/

/-- An outline, from the orientation of its triangles. -/
theorem outline_of_sign {c : Fin (k + 1) → Fin n} {σ : ℝ} (hu : u ≠ 0) (h : ∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * S x u (c i) (c (i + 1)) j) : HasOutline x u c := by
  have ic : ∀ a b c : ℝ³, ⟪cross a b, c⟫ = det3 a b c := fun a b c => by simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring
  refine ⟨hu, fun i => ⟨(-σ) • cross u (x (c (i + 1)) - x (c i)), ?_, ?_, fun j j1 j2 => ?_⟩⟩
  · rw [real_inner_smul_left, ic]; simp only [det3]; ring
  · rw [real_inner_smul_left, ic]; simp only [det3]; ring
  · rw [real_inner_smul_left, ic]
    have := h i j j1 j2
    have e : S x u (c i) (c (i + 1)) j = det3 u (x (c (i + 1)) - x (c i)) (x j - x (c i)) := by simp only [S, det3]; ring
    rw [e] at this
    linarith

theorem exists_sign (hk : 2 ≤ k) {c : Fin (k + 1) → Fin n} (hc : Function.Injective c) (h : HasOutline x u c) :
    ∃ σ : ℝ, ∀ i j, j ≠ c i → j ≠ c (i + 1) → 0 < σ * S x u (c i) (c (i + 1)) j := by
  rcases ccw_or hk hc h with w | w
  · exact ⟨1, fun i j j1 j2 => by rw [one_mul]; exact w i j j1 j2⟩
  · exact ⟨-1, fun i j j1 j2 => by have := w i j j1 j2; rw [S_neg] at this; linarith⟩

/-- The outline `c` with another first corner `b`. -/
def corner (c : Fin (k + 1) → Fin n) (b : Fin (n + 1)) (i : Fin (k + 1)) : Fin (n + 1) := if i = 0 then b else (c i).succ

theorem corner_injective {c : Fin (k + 1) → Fin n} (hc : Function.Injective c) {b : Fin (n + 1)} (hb : b = 0 ∨ b = (c 0).succ) : Function.Injective (corner c b) := by
  intro i j
  simp only [corner]
  split_ifs with h1 h2 h2
  · intro _; rw [h1, h2]
  · rcases hb with rfl | rfl
    · intro e; exact absurd e.symm (Fin.succ_ne_zero _)
    · intro e; rw [h1]; exact hc (Fin.succ_injective _ e)
  · rcases hb with rfl | rfl
    · intro e; exact absurd e (Fin.succ_ne_zero _)
    · intro e; rw [h2]; exact hc (Fin.succ_injective _ e)
  · intro e; exact hc (Fin.succ_injective _ e)

/-- Next to the edge from `x (c 0)` to `a`, each of the two ends can be the corner of the outline. The other end is then strictly inside. -/
theorem near_edge (hk : 2 ≤ k) {c : Fin (k + 1) → Fin n} (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c) {b : Fin (n + 1)}
    (hb : b = 0 ∨ b = (c 0).succ) : a - x (c 0) ∈ closure {w | HasOutline (Fin.cons a x : Fin (n + 1) → ℝ³) w (corner c b)} := by
  obtain ⟨σ, hσ⟩ := exists_sign hk hc h
  have d0 := h.1
  obtain ⟨d, hd⟩ : ∃ d, d = a - x (c 0) := ⟨_, rfl⟩
  obtain rfl : a = x (c 0) + d := by rw [hd]; abel
  rw [← hd] at hσ d0 ⊢
  have i1 := index_ne hk (-1 : Fin (k + 1))
  rw [neg_add_cancel, zero_add] at i1
  have T := hσ 0 (c (-1)) (hc.ne i1.1) (hc.ne (by rw [zero_add]; exact i1.2))
  have one0 : (0 + 1 : Fin (k + 1)) ≠ 0 := (index_ne hk 0).1.symm
  obtain ⟨v, hv⟩ : ∃ v, v = -((x (c (0 + 1)) - x (c 0)) + (x (c (-1)) - x (c 0))) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (b = 0 → δ = -1) ∧ (b = (c 0).succ → δ = 1) := by
    rcases hb with rfl | rfl
    · exact ⟨-1, fun _ => rfl, fun e => absurd e.symm (Fin.succ_ne_zero _)⟩
    · exact ⟨1, fun e => absurd e (Fin.succ_ne_zero _), fun _ => rfl⟩
  let X : Fin (n + 1) → ℝ³ := Fin.cons (x (c 0) + d) x
  let π : Fin (n + 1) → Fin n := Fin.cons (c 0) id
  have hX : ∀ j, ∃ s : ℝ, X j = x (π j) + s • d := by
    refine Fin.cases ⟨1, by simp [X, π]⟩ fun j => ⟨0, by simp [X, π]⟩
  have hπ : ∀ i, π (corner c b i) = c i := by
    intro i
    by_cases i0 : i = 0
    · subst i0; rcases hb with rfl | rfl <;> simp [corner, π]
    · simp [corner, π, i0]
  have cont : Continuous fun ε : ℝ => d + (δ * ε) • v := by fun_prop
  have key : ∀ i j, j ≠ corner c b i → j ≠ corner c b (i + 1) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < σ * S X (d + (δ * ε) • v) (corner c b i) (corner c b (i + 1)) j := by
    intro i j j1 j2
    have ex : ∀ i', j ≠ corner c b i' → π j = c i' → i' = 0 ∧ ((b = 0 ∧ j = (c 0).succ) ∨ (b = (c 0).succ ∧ j = 0)) := by
      intro i' ne e
      induction j using Fin.cases with
      | zero =>
        have i0 : i' = 0 := (hc (by simpa [π] using e)).symm
        subst i0
        exact ⟨rfl, .inr ⟨hb.resolve_left fun q => ne (by simp [corner, q]), rfl⟩⟩
      | succ j =>
        have e : j = c i' := by simpa [π] using e
        subst e
        by_cases i0 : i' = 0
        · subst i0
          exact ⟨rfl, .inl ⟨hb.resolve_right fun q => ne (by simp [corner, q]), rfl⟩⟩
        · exact absurd (by simp [corner, i0]) ne
    by_cases e1 : π j = c i
    · obtain ⟨rfl, e⟩ := ex i j1 e1
      filter_upwards [self_mem_nhdsWithin] with ε ε0
      have := mul_pos (show 0 < ε from ε0) T
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hδ.1 rfl]
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right one0, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
      · rw [hδ.2 rfl]
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right one0, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
    by_cases e2 : π j = c (i + 1)
    · obtain ⟨i0, e⟩ := ex (i + 1) j2 e2
      obtain rfl : i = -1 := eq_neg_of_add_eq_zero_left i0
      rw [neg_add_cancel]
      filter_upwards [self_mem_nhdsWithin] with ε ε0
      have := mul_pos (show 0 < ε from ε0) T
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hδ.1 rfl]
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right i1.1, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
      · rw [hδ.2 rfl]
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right i1.1, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
        ring
    · refine nhdsWithin_le_nhds ?_
      have c2 : Continuous fun ε : ℝ => σ * S X (d + (δ * ε) • v) (corner c b i) (corner c b (i + 1)) j := by
        simp only [S, det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; fun_prop
      refine c2.continuousAt.eventually_const_lt ?_
      refine (hσ i (π j) e1 e2).trans_eq ?_
      obtain ⟨s1, h1⟩ := hX (corner c b i)
      obtain ⟨s2, h2⟩ := hX (corner c b (i + 1))
      obtain ⟨s3, h3⟩ := hX j
      rw [hπ] at h1 h2
      simp only [S, h1, h2, h3, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  have lim : Tendsto (fun ε : ℝ => d + (δ * ε) • v) (𝓝[>] 0) (𝓝 d) := by
    simpa using (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto lim ?_
  have all := eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun j1 => eventually_imp_distrib_left.2 fun j2 => key i j j1 j2
  filter_upwards [all, lim.eventually_ne d0] with ε h1 h2
  exact outline_of_sign h2 h1

/-- If the heights in the view `u` are unimodal along an outline next to `u`, then the solid is locally Rupert. -/
theorem locallyRupert_of_near (hk : 2 ≤ k) {c : Fin (k + 1) → Fin n} (hc : Function.Injective c) (h : u ∈ closure {w | HasOutline x w c})
    (hp : ∃ p, ∀ i, i ≠ p → i ≠ p + 1 → ⟪u, x (c i)⟫ < ⟪u, x (c (i - 1))⟫ ∨ ⟪u, x (c i)⟫ < ⟪u, x (c (i + 1))⟫) : IsLocallyRupert (univ.image x) := by
  obtain ⟨p, hp⟩ := hp
  have near : ∀ a b : ℝ³, ⟪u, a⟫ < ⟪u, b⟫ → ∀ᶠ w in 𝓝 u, ⟪a, w⟫ < ⟪b, w⟫ := fun a b h => by
    rw [real_inner_comm, real_inner_comm b] at h
    exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h
  have ev : ∀ᶠ w in 𝓝 u, ∀ i, i ≠ p → i ≠ p + 1 → ⟪x (c i), w⟫ < ⟪x (c (i - 1)), w⟫ ∨ ⟪x (c i), w⟫ < ⟪x (c (i + 1)), w⟫ :=
    eventually_all.2 fun i => eventually_imp_distrib_left.2 fun i1 => eventually_imp_distrib_left.2 fun i2 =>
      (hp i i1 i2).elim (fun h => (near _ _ h).mono fun _ => .inl) fun h => (near _ _ h).mono fun _ => .inr
  obtain ⟨w, ho, hw⟩ := ((mem_closure_iff_frequently.1 h).and_eventually ev).exists
  exact locallyRupert_of_outline hk hc ho p hw

/-! ### The plane that separates the ends of the edge -/

/-- The plane of `B`, `Q`, `E` meets the edge from `p` to `a` at `s`. Then the segments `s Q` and `B E` meet in space, not only in the shadow. -/
theorem meet {p B Q E s : ℝ³} {σ : ℝ} (h1 : 0 < σ * det3 (B - p) (Q - p) (a - p)) (h2 : 0 < σ * det3 (Q - p) (E - p) (a - p))
    (h3 : 0 < σ * det3 (B - p) (E - p) (a - p)) (h4 : 0 < σ * det3 (Q - B) (E - B) (a - p)) (hs : s ∈ segment ℝ p a)
    (hs' : s ∈ affineSpan ℝ {B, Q, E}) : ∃ y ∈ openSegment ℝ s Q, y ∈ openSegment ℝ B E := by
  obtain ⟨y, ⟨α, β, α0, β0, αβ, rfl⟩, z, hz, t, e⟩ := ReciprocalViews.cross4 h1 h2 h3 h4
  obtain ⟨γ, θ, -, -, γθ, rfl⟩ := hs
  refine ⟨_, ⟨α, β, α0, β0, αβ, rfl⟩, ?_⟩
  have F : ∀ y ∈ affineSpan ℝ {B, Q, E}, det3 (Q - B) (E - B) (y - B) = 0 := fun y hy => by
    refine affineSpan_induction (p := fun y => det3 (Q - B) (E - B) (y - B) = 0) hy ?_ fun c u v w hu hv hw => ?_
    · rintro y (rfl | rfl | rfl) <;> simp only [det3, PiLp.sub_apply] <;> ring
    · have : det3 (Q - B) (E - B) ((c • (u -ᵥ v) +ᵥ w) - B) = c * (det3 (Q - B) (E - B) (u - B) - det3 (Q - B) (E - B) (v - B)) + det3 (Q - B) (E - B) (w - B) := by
        simp only [det3, vsub_eq_sub, vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hu, hv, hw]; ring
  have Fs := F _ hs'
  obtain ⟨γ', δ', γ0, δ0, γδ, rfl⟩ := hz
  obtain rfl : α = 1 - β := by linarith
  obtain rfl : γ = 1 - θ := by linarith
  obtain rfl : γ' = 1 - δ' := by linarith
  have e' : (1 - β) • ((1 - θ) • p + θ • a) + β • Q - ((1 - δ') • B + δ' • E) = (t + (1 - β) * θ) • (a - p) := by
    rw [add_smul, ← e]; module
  have z0 : (t + (1 - β) * θ) * det3 (Q - B) (E - B) (a - p) = 0 := by
    calc _ = det3 (Q - B) (E - B) ((t + (1 - β) * θ) • (a - p)) := by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
      _ = (1 - β) * det3 (Q - B) (E - B) ((1 - θ) • p + θ • a - B) := by
        rw [← e']; simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [Fs, mul_zero]
  rcases mul_eq_zero.1 z0 with z0 | z0
  · rw [z0, zero_smul, sub_eq_zero] at e'
    exact ⟨_, _, γ0, δ0, γδ, e'.symm⟩
  · rw [z0, mul_zero] at h4; exact absurd h4 (lt_irrefl _)

/-- The heights of the three points and of the point `s`. -/
theorem heights {B Q E s y : ℝ³} (m : ℝ³) (h1 : y ∈ openSegment ℝ s Q) (h2 : y ∈ openSegment ℝ B E) :
    ∃ β δ : ℝ, 0 < β ∧ β < 1 ∧ 0 < δ ∧ δ < 1 ∧ (1 - β) * ⟪m, s⟫ + β * ⟪m, Q⟫ = (1 - δ) * ⟪m, B⟫ + δ * ⟪m, E⟫ := by
  obtain ⟨α, β, α0, β0, αβ, rfl⟩ := h1
  obtain ⟨γ', δ, γ0', δ0, γδ, e⟩ := h2
  obtain rfl : α = 1 - β := by linarith
  obtain rfl : γ' = 1 - δ := by linarith
  have := congrArg (fun z => ⟪m, z⟫) e
  simp only [inner_add_right, real_inner_smul_right] at this
  exact ⟨β, δ, β0, by linarith, δ0, by linarith, this.symm⟩

/-- Two segments meet, and the ends of one are not higher than the ends of the other. Then all four have the same height. -/
theorem level {s q b e β δ M : ℝ} (β0 : 0 < β) (β1 : β < 1) (δ0 : 0 < δ) (δ1 : δ < 1) (h : (1 - β) * s + β * q = (1 - δ) * b + δ * e)
    (h1 : s ≤ M) (h2 : q ≤ M) (h3 : M ≤ b) (h4 : M ≤ e) : s = M ∧ q = M ∧ b = M ∧ e = M := by
  have a1 := mul_nonneg (sub_pos.2 β1).le (sub_nonneg.2 h1)
  have a2 := mul_nonneg β0.le (sub_nonneg.2 h2)
  have a3 := mul_nonneg (sub_pos.2 δ1).le (sub_nonneg.2 h3)
  have a4 := mul_nonneg δ0.le (sub_nonneg.2 h4)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - β) * (M - s) = 0)).resolve_left (sub_pos.2 β1).ne')).symm
  · exact (sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : β * (M - q) = 0)).resolve_left β0.ne')).symm
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - δ) * (b - M) = 0)).resolve_left (sub_pos.2 δ1).ne')
  · exact sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : δ * (e - M) = 0)).resolve_left δ0.ne')

/-! ### The quadrilateral -/

theorem apart_of_near (hL : ¬ IsLocallyRupert (univ.image x)) {c : Fin 4 → Fin n} (hc : Function.Injective c) (h : u ∈ closure {w | HasOutline x w c}) :
    (max ⟪u, x (c 1)⟫ ⟪u, x (c 3)⟫ ≤ min ⟪u, x (c 0)⟫ ⟪u, x (c 2)⟫) ∨ (max ⟪u, x (c 0)⟫ ⟪u, x (c 2)⟫ ≤ min ⟪u, x (c 1)⟫ ⟪u, x (c 3)⟫) := by
  by_contra k
  refine hL (locallyRupert_of_near (by decide) hc h (LeverInAnyDirection.unimodal_of_not_apart (y := fun i => x (c i)) fun A => k ?_))
  simpa only [ReciprocalViews.Apart, real_inner_comm u] using A

/-- If the two quadrilaterals `P, b, q, e` and `A, b, q, e` both have two peaks, then `b`, `q`, `e` are level. -/
theorem level_of_apart {A P t b q e β δ : ℝ} (β0 : 0 < β) (β1 : β < 1) (δ0 : 0 < δ) (δ1 : δ < 1) (h : (1 - β) * t + β * q = (1 - δ) * b + δ * e) (s1 : P ≤ t) (s2 : t ≤ A) (hP : max b e ≤ min P q ∨ max P q ≤ min b e) (hA : max b e ≤ min A q ∨ max A q ≤ min b e) : b = q ∧ e = q := by
  rcases hP with hP | hP
  · obtain ⟨c1, c2, -, c4⟩ := level δ0 δ1 β0 β1 h.symm (le_max_left b e) (le_max_right b e) ((hP.trans (min_le_left _ _)).trans s1) (hP.trans (min_le_right _ _))
    constructor <;> linarith
  rcases hA with hA | hA
  · simp only [max_le_iff, le_min_iff] at hP hA
    exact ⟨le_antisymm hA.2.1 hP.1.2, le_antisymm hA.2.2 hP.2.2⟩
  · obtain ⟨-, c2, c3, c4⟩ := level β0 β1 δ0 δ1 h (s2.trans ((le_max_left _ _).trans hA)) ((le_max_right _ _).trans hA) (min_le_left b e) (min_le_right b e)
    constructor <;> linarith

theorem _root_.MinimalityExtra.quadrilateralAtAnEdgeIsPerpendicular : QuadrilateralAtAnEdgeIsPerpendicular := by
  rintro n x a c hc h ⟨s, hs, hs'⟩ hL
  have Ap := apart_of_near hL (corner_injective hc (.inr rfl)) (near_edge (by decide) hc h (.inr rfl))
  have Aa := apart_of_near hL (corner_injective hc (.inl rfl)) (near_edge (by decide) hc h (.inl rfl))
  obtain ⟨σ, hσ⟩ := exists_sign (by decide) hc h
  have g1 := hσ 0 (c 2) (hc.ne (by decide)) (hc.ne (by decide))
  have g2 := hσ 3 (c 2) (hc.ne (by decide)) (hc.ne (by decide))
  have g3 := hσ 0 (c 3) (hc.ne (by decide)) (hc.ne (by decide))
  have g4 := hσ 1 (c 3) (hc.ne (by decide)) (hc.ne (by decide))
  obtain ⟨y, y1, y2⟩ := meet g1 (g2.trans_eq (by simp only [S, det3, PiLp.sub_apply, show (3 + 1 : Fin 4) = 0 from rfl]; ring)) g3 g4 hs hs'
  obtain ⟨β, δ, β0, β1, δ0, δ1, e⟩ := heights (a - x (c 0)) y1 y2
  have N : ⟪a - x (c 0), x (c 0)⟫ < ⟪a - x (c 0), a⟫ := by rw [← sub_pos, ← inner_sub_right]; exact real_inner_self_pos.2 h.1
  obtain ⟨s1, s2⟩ : ⟪a - x (c 0), x (c 0)⟫ ≤ ⟪a - x (c 0), s⟫ ∧ ⟪a - x (c 0), s⟫ ≤ ⟪a - x (c 0), a⟫ := by
    obtain ⟨γ, θ, γ0, θ0, γθ, rfl⟩ := hs
    obtain rfl : γ = 1 - θ := by linarith
    simp only [inner_add_right, real_inner_smul_right]
    exact ⟨by linarith [mul_nonneg θ0 (sub_pos.2 N).le], by linarith [mul_nonneg γ0 (sub_pos.2 N).le]⟩
  obtain ⟨k1, k2⟩ := level_of_apart β0 β1 δ0 δ1 e s1 s2 Ap Aa
  rw [inner_sub_right, inner_sub_right]
  exact ⟨sub_eq_zero.2 k1, sub_eq_zero.2 k2⟩

theorem row_nonneg {m d : ℝ³} (h : ∀ u, RisesInView x u d → 0 < ⟪m, u⟫) (hr : r ∈ closure {u | RisesInView x u d}) : 0 ≤ ⟪m, r⟫ :=
  closure_minimal (t := {u | 0 ≤ ⟪m, u⟫}) (fun u hu => (h u hu).le) (isClosed_le continuous_const (by fun_prop)) hr

theorem _root_.MinimalityExtra.quadrilateralAtAnEdgeWithARowIsLocallyRupert : QuadrilateralAtAnEdgeWithARowIsLocallyRupert := by
  intro n x a r c hc h hs hr hd
  by_contra hL
  obtain ⟨k1, k2⟩ := quadrilateralAtAnEdgeIsPerpendicular n x a c hc h hs hL
  have k3 := row_nonneg (fun u hu => hu.pos hL h.1) hr
  have R := congrArg (fun z => ⟪a - x (c 0), z⟫) (LeverPentagon.cramer4 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) r (a - x (c 0)))
  simp only [inner_add_right, real_inner_smul_right, k1, k2, mul_zero, add_zero] at R
  have N := real_inner_self_pos.2 h.1
  generalize ⟪a - x (c 0), a - x (c 0)⟫ = N' at *
  generalize ⟪a - x (c 0), r⟫ = K at *
  generalize det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) (a - x (c 0)) = D at *
  have := mul_nonneg (mul_self_nonneg D) k3
  have := mul_neg_of_neg_of_pos hd N
  have : D * (D * K) = D * (det3 (x (c 1) - x (c 2)) (x (c 3) - x (c 2)) r * N') := by rw [R]
  linarith

/-! ### The pentagon -/

theorem not_unimodalOutline {a b c d e : ℝ} : ¬ UnimodalOutline ![a, b, c, d, e] ↔
    (e ≤ a ∧ b ≤ a ∧ b ≤ c ∧ d ≤ c) ∨ (e ≤ a ∧ b ≤ a ∧ c ≤ d ∧ e ≤ d) ∨ (a ≤ b ∧ c ≤ b ∧ c ≤ d ∧ e ≤ d) ∨ (a ≤ b ∧ c ≤ b ∧ d ≤ e ∧ a ≤ e) ∨ (b ≤ c ∧ d ≤ c ∧ d ≤ e ∧ a ≤ e) := by
  have H : UnimodalOutline ![a, b, c, d, e] ↔ ((c < b ∨ c < d) ∧ (d < c ∨ d < e) ∧ (e < d ∨ e < a)) ∨ ((a < e ∨ a < b) ∧ (d < c ∨ d < e) ∧ (e < d ∨ e < a)) ∨
      ((a < e ∨ a < b) ∧ (b < a ∨ b < c) ∧ (e < d ∨ e < a)) ∨ ((a < e ∨ a < b) ∧ (b < a ∨ b < c) ∧ (c < b ∨ c < d)) ∨ ((b < a ∨ b < c) ∧ (c < b ∨ c < d) ∧ (d < c ∨ d < e)) := by
    constructor
    · rintro ⟨p, hp⟩
      fin_cases p
      · exact .inl ⟨hp 2 (by decide) (by decide), hp 3 (by decide) (by decide), hp 4 (by decide) (by decide)⟩
      · exact .inr (.inl ⟨hp 0 (by decide) (by decide), hp 3 (by decide) (by decide), hp 4 (by decide) (by decide)⟩)
      · exact .inr (.inr (.inl ⟨hp 0 (by decide) (by decide), hp 1 (by decide) (by decide), hp 4 (by decide) (by decide)⟩))
      · exact .inr (.inr (.inr (.inl ⟨hp 0 (by decide) (by decide), hp 1 (by decide) (by decide), hp 2 (by decide) (by decide)⟩)))
      · exact .inr (.inr (.inr (.inr ⟨hp 1 (by decide) (by decide), hp 2 (by decide) (by decide), hp 3 (by decide) (by decide)⟩)))
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨0, LeverPentagon.fin5 (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => h1) (fun _ _ => h2) fun _ _ => h3⟩
      · exact ⟨1, LeverPentagon.fin5 (fun _ _ => h1) (fun h => absurd rfl h) (fun _ h => absurd rfl h) (fun _ _ => h2) fun _ _ => h3⟩
      · exact ⟨2, LeverPentagon.fin5 (fun _ _ => h1) (fun _ _ => h2) (fun h => absurd rfl h) (fun _ h => absurd rfl h) fun _ _ => h3⟩
      · exact ⟨3, LeverPentagon.fin5 (fun _ _ => h1) (fun _ _ => h2) (fun _ _ => h3) (fun h => absurd rfl h) fun _ h => absurd rfl h⟩
      · exact ⟨4, LeverPentagon.fin5 (fun _ h => absurd rfl h) (fun _ _ => h1) (fun _ _ => h2) (fun _ _ => h3) fun h => absurd rfl h⟩
  rw [H]
  grind

/-- The two pentagons, with the corner at `p` and at `q`, have two peaks each exactly in the four cases. -/
theorem twoPeaks_iff {p q b c d e : ℝ} (pq : p < q) : TwoPeaksAtAnEdge p q b c d e ↔ ¬ UnimodalOutline ![p, b, c, d, e] ∧ ¬ UnimodalOutline ![q, b, c, d, e] := by
  rw [not_unimodalOutline, not_unimodalOutline]
  unfold TwoPeaksAtAnEdge
  constructor
  · rintro (h | h | h | h) <;> constructor <;> grind
  · rintro ⟨h1 | h1 | h1 | h1 | h1, h2 | h2 | h2 | h2 | h2⟩ <;> grind

theorem _root_.MinimalityExtra.pentagonAtAnEdgeIsLocallyRupert : PentagonAtAnEdgeIsLocallyRupert := by
  intro n x a c hc h H
  refine leverInAnyDirectionIsLocallyRupert (n + 1) _ _ h.1 fun m m0 hm => ?_
  have pq : ⟪m, x (c 0)⟫ < ⟪m, a⟫ := by rw [inner_sub_right] at m0; linarith
  have e : ∀ b, ∀ i, ⟪m, (Fin.cons a x : Fin (n + 1) → ℝ³) (corner c b i)⟫ =
      (![⟪m, (Fin.cons a x : Fin (n + 1) → ℝ³) b⟫, ⟪m, x (c 1)⟫, ⟪m, x (c 2)⟫, ⟪m, x (c 3)⟫, ⟪m, x (c 4)⟫] : Fin 5 → ℝ) i := by
    intro b i; fin_cases i <;> rfl
  by_contra k
  refine H m m0 hm ((twoPeaks_iff pq).2 ⟨fun ⟨p, hp⟩ => k ?_, fun ⟨p, hp⟩ => k ?_⟩)
  · exact ⟨2, _, corner_injective hc (.inr rfl), near_edge (by decide) hc h (.inr rfl), p, fun i i1 i2 => by simp only [e]; exact hp i i1 i2⟩
  · exact ⟨2, _, corner_injective hc (.inl rfl), near_edge (by decide) hc h (.inl rfl), p, fun i i1 i2 => by simp only [e]; exact hp i i1 i2⟩

/-- If the plane of `B`, `Q`, `E` passes between `p` and `a`, then `Q` is not the highest one with `B`, `E` below `p`, and not the lowest one with `B`, `E` above `a`. -/
theorem not_beyond {p B Q E m : ℝ³} {σ : ℝ} (h1 : 0 < σ * det3 (B - p) (Q - p) (a - p)) (h2 : 0 < σ * det3 (Q - p) (E - p) (a - p))
    (h3 : 0 < σ * det3 (B - p) (E - p) (a - p)) (h4 : 0 < σ * det3 (Q - B) (E - B) (a - p))
    (hs : (openSegment ℝ p a ∩ affineSpan ℝ {B, Q, E}).Nonempty) (hm : ⟪m, p⟫ < ⟪m, a⟫) :
    ¬ (⟪m, B⟫ ≤ ⟪m, p⟫ ∧ ⟪m, E⟫ ≤ ⟪m, p⟫ ∧ ⟪m, B⟫ ≤ ⟪m, Q⟫ ∧ ⟪m, E⟫ ≤ ⟪m, Q⟫) ∧
    ¬ (⟪m, a⟫ ≤ ⟪m, B⟫ ∧ ⟪m, a⟫ ≤ ⟪m, E⟫ ∧ ⟪m, Q⟫ ≤ ⟪m, B⟫ ∧ ⟪m, Q⟫ ≤ ⟪m, E⟫) := by
  obtain ⟨s, hs, hs'⟩ := hs
  obtain ⟨y, y1, y2⟩ := meet h1 h2 h3 h4 (openSegment_subset_segment ℝ _ _ hs) hs'
  obtain ⟨β, δ, β0, β1, δ0, δ1, e2⟩ := heights m y1 y2
  obtain ⟨s1, s2⟩ : ⟪m, p⟫ < ⟪m, s⟫ ∧ ⟪m, s⟫ < ⟪m, a⟫ := by
    obtain ⟨γ, θ, γ0, θ0, γθ, rfl⟩ := hs
    obtain rfl : γ = 1 - θ := by linarith
    simp only [inner_add_right, real_inner_smul_right]
    exact ⟨by linarith [mul_pos θ0 (sub_pos.2 hm)], by linarith [mul_pos γ0 (sub_pos.2 hm)]⟩
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    have := level δ0 δ1 β0 β1 e2.symm (le_max_left ⟪m, B⟫ ⟪m, E⟫) (le_max_right _ _) ((max_le a1 a2).trans s1.le) (max_le a3 a4)
    linarith [max_le a1 a2]
  · rintro ⟨a1, a2, a3, a4⟩
    have := level β0 β1 δ0 δ1 e2 (s2.le.trans (le_min a1 a2)) (le_min a3 a4) (min_le_left ⟪m, B⟫ ⟪m, E⟫) (min_le_right _ _)
    linarith [le_min a1 a2]

theorem _root_.MinimalityExtra.pentagonAtAnEdgeWithARowIsLocallyRupert : PentagonAtAnEdgeWithARowIsLocallyRupert := by
  intro n x a r c f g h s k l hc ho p1 p2 f0 g0 h0 e1 hr s0 k0 l0 e2
  refine pentagonAtAnEdgeIsLocallyRupert n x a c hc ho fun m m0 hm => ?_
  have r0 := row_nonneg hm hr
  obtain ⟨σ, hσ⟩ := exists_sign (by decide) hc ho
  have G := fun i j (h1 : j ≠ i) (h2 : j ≠ i + 1) => hσ i (c j) (hc.ne h1) (hc.ne h2)
  have pq : ⟪m, x (c 0)⟫ < ⟪m, a⟫ := by rw [inner_sub_right] at m0; linarith
  have B1 := not_beyond (B := x (c 1)) (Q := x (c 2)) (E := x (c 4)) (G 0 2 (by decide) (by decide))
    ((G 4 2 (by decide) (by decide)).trans_eq (by simp only [S, det3, PiLp.sub_apply, show (4 + 1 : Fin 5) = 0 from rfl]; ring)) (G 0 4 (by decide) (by decide))
    (G 1 4 (by decide) (by decide)) p1 pq
  have B2 := not_beyond (B := x (c 1)) (Q := x (c 3)) (E := x (c 4)) (G 0 3 (by decide) (by decide))
    ((G 4 3 (by decide) (by decide)).trans_eq (by simp only [S, det3, PiLp.sub_apply, show (4 + 1 : Fin 5) = 0 from rfl]; ring)) (G 0 4 (by decide) (by decide))
    ((G 3 1 (by decide) (by decide)).trans_eq (by simp only [S, det3, PiLp.sub_apply, show (3 + 1 : Fin 5) = 4 from rfl]; ring)) p2 pq
  have E1 := congrArg (fun z => ⟪m, z⟫) e1
  have E2 := congrArg (fun z => ⟪m, z⟫) e2
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right] at E1 E2
  have R0 := mul_nonneg s0 r0
  rintro (⟨a1, a2, ⟨a3, a4, a5⟩ | ⟨a3, a4, a5⟩⟩ | ⟨a1, a2, ⟨a3, a4, a5⟩ | ⟨a3, a4, a5⟩⟩ | ⟨a1, a2, a3, -⟩ | ⟨a1, a2, a3, -⟩)
  · exact B1.1 ⟨a1, a2, a3, a5.trans a4⟩
  · exact B2.1 ⟨a1, a2, a5.trans a4, a3⟩
  · exact B1.2 ⟨a1, a2, a3, a4.trans a5⟩
  · exact B2.2 ⟨a1, a2, a4.trans a5, a3⟩
  · linarith [mul_nonneg k0 (sub_nonneg.2 a1), mul_nonneg l0 (sub_nonneg.2 a2)]
  · linarith [mul_nonneg f0 (sub_nonneg.2 a3), mul_nonneg g0 (sub_nonneg.2 a2), mul_nonneg h0 (sub_nonneg.2 a1)]

/-! ### Two faces at a pole -/

section TwoFaces

variable {A D W : ℝ³} {m n r l t k u v h : ℝ}

/-- The shadow along the edge from `A` to `P = 0`. -/
theorem outline_twoFaces (L : Dual A D W) (H : Shape m n r l t k u v h) :
    HasOutline (![A, m • A + W, r • D + n • W, D, l • A + t • D - k • W, u • A + v • D + h • W] : Fin 6 → ℝ³) (0 - A) (![0, 1, 2, 3, 4] : Fin 5 → Fin 6) := by
  have n0 := H.n0
  have v1 := H.v1
  have t1 := H.t1
  obtain ⟨m0, m1, r0, r1, nr, l0, t0, k0, v0, h0, uv, e1, e2, q1, q2⟩ := H
  have w1 := mul_pos r0 k0
  have w2 := mul_pos t0 (by linarith : 0 < n + r - 1)
  have w3 := mul_pos r0 (sub_pos.2 t1)
  have w4 := mul_pos n0 (sub_pos.2 t1)
  have w5 := mul_pos k0 (sub_pos.2 r1)
  have w6 := mul_pos k0 (sub_pos.2 v1)
  have w7 := mul_nonneg (sub_pos.2 t1).le h0
  have w9 := mul_pos t0 n0
  have w10 := mul_pos k0 v0
  have w11 := mul_nonneg t0.le h0
  obtain ⟨m₁, b1, b2, b3⟩ := L 0 0 1
  obtain ⟨m₂, c1, c2, c3⟩ := L 0 1 0
  obtain ⟨m₃, d1, -, -⟩ := L 1 0 0
  refine outline_of_cross ![0, 1, n, 0, -k, h] ![0, 0, r, 1, t, v] (m₁ := m₁) (m₂ := m₂) ?_ ?_ ?_ ?_ ?_ fun i j j1 j2 => ?_
  · intro e
    have := congrArg (fun z => ⟪m₃, z⟫) e
    simp [d1] at this
  · simp [b1]
  · simp [c1]
  · intro j; fin_cases j <;> simp [inner_add_right, inner_sub_right, inner_smul_right, b1, b2, b3]
  · intro j; fin_cases j <;> simp [inner_add_right, inner_sub_right, inner_smul_right, c1, c2, c3]
  · revert j1 j2
    fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The common direction `W` of the two faces is a limit of views in which the direction from `A` to `P` rises. -/
theorem row_twoFaces (L : Dual A D W) (H : Shape m n r l t k u v h) : W ∈ closure {w | RisesInView (twoFacesAtAPole A D W m n r l t k u v h) w (0 - A)} := by
  have c : Tendsto (fun ε : ℝ => W - ε • (A + D)) (𝓝[>] 0) (𝓝 W) := by
    have : Continuous fun ε : ℝ => W - ε • (A + D) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_sub]
  exact mem_closure_of_tendsto c (rises L H)

theorem not_twoPeaks (H : Shape m n r l t k u v h) (F : ∀ X, 0 ≤ X → X ≤ m → l + t + k * X ≤ 1 → 0 < r * (l + k * X) + (1 - t) * ((1 - n) * X - m)) {a y z : ℝ}
    (a0 : 0 < a) (z0 : 0 ≤ z) : ¬ TwoPeaksAtAnEdge (-a) 0 (z - m * a) (r * y + n * z) y (-(l * a) + t * y - k * z) := by
  have n0 := H.n0
  have t1 := H.t1
  obtain ⟨m0, m1, r0, r1, nr, l0, t0, k0, -, -, -, -, -, -, -⟩ := H
  have la := mul_pos l0 a0
  have kz := mul_nonneg k0.le z0
  have nz := mul_nonneg n0.le z0
  have ma := mul_pos m0 a0
  have AB : -a < z - m * a := by linarith [mul_pos (sub_pos.2 m1) a0]
  rcases le_or_gt 0 y with y0 | y0
  · have ED : -(l * a) + t * y - k * z < y := by linarith [mul_nonneg (sub_pos.2 t1).le y0]
    rintro (⟨g, -⟩ | ⟨-, -, ⟨-, -, g⟩ | ⟨g, -⟩⟩ | ⟨g, c, -⟩ | ⟨g, -⟩)
    · linarith
    · linarith
    · linarith
    · rcases le_or_gt 1 n with n1 | n1
      · linarith [mul_nonneg (sub_nonneg.2 n1) z0, mul_nonneg r0.le y0]
      · linarith [mul_nonneg n0.le (sub_nonneg.2 g), mul_nonneg (sub_pos.2 n1).le (sub_nonneg.2 c), mul_pos n0 ma, mul_nonneg (by linarith : 0 ≤ n + r - 1) y0]
    · linarith
  · have DC : y < r * y + n * z := by linarith [mul_neg_of_pos_of_neg (sub_pos.2 r1) y0]
    have EP : -(l * a) + t * y - k * z < 0 := by linarith [mul_neg_of_pos_of_neg t0 y0]
    rintro (⟨g, -⟩ | ⟨-, g, -⟩ | ⟨-, g, -⟩ | ⟨g3, -, g2, g | g | ⟨g4, g1⟩⟩)
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    have s1 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 g4)
    have s2 := mul_nonneg t0.le (sub_nonneg.2 g3)
    have s3 := mul_nonneg r0.le (sub_nonneg.2 g3)
    have s4 := mul_nonneg (sub_pos.2 t1).le (sub_nonneg.2 g2)
    obtain ⟨X, rfl⟩ : ∃ X, z = X * a := ⟨z / a, (div_mul_cancel₀ z a0.ne').symm⟩
    have X0 : 0 ≤ X := nonneg_of_mul_nonneg_left z0 a0
    have X1 : X ≤ m := le_of_mul_le_mul_right (by linarith) a0
    have X2 : l + t + k * X ≤ 1 := le_of_mul_le_mul_right (by linarith) a0
    linarith [mul_pos (F X X0 X1 X2) a0]

/-- `TwoFacesAtAPoleWithAnIntervalIsLocallyRupert` is a case of the pentagon at an edge. -/
theorem twoFaces_of_pentagon (H : PentagonAtAnEdgeIsLocallyRupert) : TwoFacesAtAPoleWithAnIntervalIsLocallyRupert := by
  intro A D W m n r l t k u v h L m0 m1 r0 r1 nr l0 t0 k0 v0 h0 uv e1 e2 q1 q2 F
  have L := dual L
  have H' : Shape m n r l t k u v h := ⟨m0, m1, r0, r1, nr, l0, t0, k0, v0, h0, uv, e1, e2, q1, q2⟩
  refine H 6 ![A, m • A + W, r • D + n • W, D, l • A + t • D - k • W, u • A + v • D + h • W] 0 ![0, 1, 2, 3, 4] (by decide) (outline_twoFaces L H') fun w w0 hw => ?_
  have z0 := row_nonneg hw (row_twoFaces L H')
  have a0 : 0 < -⟪w, A⟫ := by have w0 : 0 < ⟪w, 0 - A⟫ := w0; simpa using w0
  have := not_twoPeaks H' F (y := ⟪w, D⟫) a0 z0
  convert this using 1; simp [inner_add_right, inner_sub_right, inner_smul_right]; ring_nf

end TwoFaces

/-! ### Examples -/

theorem mem_plane {B Q E : ℝ³} {β γ δ : ℝ} {s : ℝ³} (h : β + γ + δ = 1) (e : s = β • B + γ • Q + δ • E) : s ∈ affineSpan ℝ {B, Q, E} := by
  have hB : B ∈ affineSpan ℝ {B, Q, E} := subset_affineSpan ℝ _ (by simp)
  have hQ : Q ∈ affineSpan ℝ {B, Q, E} := subset_affineSpan ℝ _ (by simp)
  have hE : E ∈ affineSpan ℝ {B, Q, E} := subset_affineSpan ℝ _ (by simp)
  have := AffineSubspace.smul_vsub_vadd_mem _ β hB hQ (AffineSubspace.smul_vsub_vadd_mem _ δ hE hQ hQ)
  rw [e]
  convert this using 1
  obtain rfl : γ = 1 - β - δ := by linarith
  simp only [vsub_eq_sub, vadd_eq_add]; module

/-- An example for `PentagonAtAnEdgeWithARowIsLocallyRupert`, with seven points and the row `W`. -/
theorem pentagon_example {A D W : ℝ³} (L : LinearIndependent ℝ ![A, D, W]) :
    IsLocallyRupert (univ.image (twoFacesAtAPole A D W (1 / 2) 1 (4 / 5) (3 / 5) (3 / 5) 1 (4 / 5) (4 / 5) (1 / 10))) := by
  have L := dual L
  have H : Shape (1 / 2) 1 (4 / 5) (3 / 5) (3 / 5) 1 (4 / 5) (4 / 5) (1 / 10) := by constructor <;> norm_num
  refine pentagonAtAnEdgeWithARowIsLocallyRupert 6 _ 0 W ![0, 1, 2, 3, 4] (10 / 3) (40 / 9) (40 / 9) 8 2 8 (by decide) (outline_twoFaces L H)
    ⟨(59 / 80 : ℝ) • A, ⟨59 / 80, 21 / 80, by norm_num, by norm_num, by norm_num, by simp⟩, ?_⟩
    ⟨(11 / 14 : ℝ) • A, ⟨11 / 14, 3 / 14, by norm_num, by norm_num, by norm_num, by simp⟩, ?_⟩ (by norm_num) (by norm_num) (by norm_num) ?_ (row_twoFaces L H)
    (by norm_num) (by norm_num) (by norm_num) ?_
  · exact mem_plane (B := (1 / 2 : ℝ) • A + W) (Q := (4 / 5 : ℝ) • D + (1 : ℝ) • W) (E := (3 / 5 : ℝ) • A + (3 / 5 : ℝ) • D - (1 : ℝ) • W)
      (by norm_num : (7 / 8 : ℝ) + -3 / 8 + 1 / 2 = 1) (by module)
  · exact mem_plane (B := (1 / 2 : ℝ) • A + W) (Q := D) (E := (3 / 5 : ℝ) • A + (3 / 5 : ℝ) • D - (1 : ℝ) • W) (by norm_num : (5 / 7 : ℝ) + -3 / 7 + 5 / 7 = 1) (by module)
  · simp; module
  · simp; module

/-- An example for the two statements about a quadrilateral, with six points: The edge is from `0` to `2 Z`, and the shadow is a square. -/
noncomputable def square (X Y Z : ℝ³) : Fin 5 → ℝ³ := ![0, 2 • X + Z, 2 • X + 2 • Y + Z, 2 • Y + Z, (9 / 8 : ℝ) • X + (7 / 8 : ℝ) • Y - (2 : ℝ) • Z]

theorem square_shape {X Y Z : ℝ³} (L : Dual X Y Z) : HasOutline (square X Y Z) ((2 : ℝ) • Z - square X Y Z (![0, 1, 2, 3] 0)) ![0, 1, 2, 3] ∧
    (segment ℝ (square X Y Z (![0, 1, 2, 3] 0)) ((2 : ℝ) • Z) ∩ affineSpan ℝ {square X Y Z (![0, 1, 2, 3] 1), square X Y Z (![0, 1, 2, 3] 2), square X Y Z (![0, 1, 2, 3] 3)}).Nonempty := by
  constructor
  · obtain ⟨m₁, b1, b2, b3⟩ := L 1 0 0
    obtain ⟨m₂, c1, c2, c3⟩ := L 0 1 0
    obtain ⟨m₃, d1, d2, d3⟩ := L 0 0 1
    refine outline_of_cross ![0, 2, 2, 0, 9 / 8] ![0, 0, 2, 2, 7 / 8] (m₁ := m₁) (m₂ := m₂) ?_ ?_ ?_ ?_ ?_ fun i j j1 j2 => ?_
    · intro e
      have := congrArg (fun z => ⟪m₃, z⟫) e
      simp [square, inner_smul_right, d3] at this
    · simp [square, inner_smul_right, b3]
    · simp [square, inner_smul_right, c3]
    · intro j; fin_cases j <;> simp [square, two_smul, inner_add_right, inner_sub_right, inner_smul_right, b1, b2, b3] <;> norm_num
    · intro j; fin_cases j <;> simp [square, two_smul, inner_add_right, inner_sub_right, inner_smul_right, c1, c2, c3] <;> norm_num
    · revert j1 j2
      fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · refine ⟨Z, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [square, smul_smul]⟩, ?_⟩
    exact mem_plane (B := 2 • X + Z) (Q := 2 • X + 2 • Y + Z) (E := 2 • Y + Z) (by norm_num : (1 : ℝ) + -1 + 1 = 1) (by module)

theorem square_row {X Y Z : ℝ³} (L : Dual X Y Z) :
    RisesInView (Fin.cons ((2 : ℝ) • Z) (square X Y Z) : Fin 6 → ℝ³) ((8 : ℝ) • X - (8 : ℝ) • Y - (2 : ℝ) • Z) ((2 : ℝ) • Z - square X Y Z (![0, 1, 2, 3] 0)) := by
  obtain ⟨m₁, b1, b2, b3⟩ := L 1 1 0
  obtain ⟨m₂, c1, c2, c3⟩ := L 1 (-1) 8
  obtain ⟨m₃, d1, d2, d3⟩ := L 1 0 0
  refine ⟨![0, 1, 5, 3], by decide, ?_, ⟨(79 / 143 : ℝ) • ((2 : ℝ) • Z) + (64 / 143 : ℝ) • ((9 / 8 : ℝ) • X + (7 / 8 : ℝ) • Y - (2 : ℝ) • Z),
      ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩, (111 / 143 : ℝ) • (0 : ℝ³) + (32 / 143 : ℝ) • (2 • X + 2 • Y + Z), ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩,
      1 / 143, by norm_num, by module⟩, _, left_mem_segment ℝ _ _, _, left_mem_segment ℝ _ _, 1, one_pos, (one_smul ℝ _).symm⟩
  refine outline_of_cross ![0, 0, 2, 4, 2, 2] ![16, 0, 10, 8, 6, -63 / 4] (m₁ := m₁) (m₂ := m₂) ?_ ?_ ?_ ?_ ?_ fun i j j1 j2 => ?_
  · intro e
    have := congrArg (fun z => ⟪m₃, z⟫) e
    simp [inner_sub_right, inner_smul_right, d1, d2, d3] at this
  · simp [inner_sub_right, inner_smul_right, b1, b2, b3]
  · simp [inner_sub_right, inner_smul_right, c1, c2, c3]; norm_num
  · intro j; fin_cases j <;> simp [square, two_smul, inner_add_right, inner_sub_right, inner_smul_right, b1, b2, b3] <;> norm_num
  · intro j; fin_cases j <;> simp [square, two_smul, inner_add_right, inner_sub_right, inner_smul_right, c1, c2, c3] <;> norm_num
  · revert j1 j2
    fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem square_isLocallyRupert {X Y Z : ℝ³} (L : LinearIndependent ℝ ![X, Y, Z]) : IsLocallyRupert (univ.image (Fin.cons ((2 : ℝ) • Z) (square X Y Z) : Fin 6 → ℝ³)) := by
  have L := dual L
  obtain ⟨h1, h2⟩ := square_shape L
  refine quadrilateralAtAnEdgeWithARowIsLocallyRupert 5 (square X Y Z) _ _ ![0, 1, 2, 3] (by decide) h1 h2 (subset_closure (square_row L)) ?_
  obtain ⟨σ, hσ⟩ := exists_sign (by decide) (by decide) h1
  have g := hσ 1 3 (by decide) (by decide)
  have g0 : S (square X Y Z) ((2 : ℝ) • Z - square X Y Z (![0, 1, 2, 3] 0)) 1 2 3 ≠ 0 := fun e => by
    change 0 < σ * S (square X Y Z) ((2 : ℝ) • Z - square X Y Z (![0, 1, 2, 3] 0)) 1 2 3 at g
    rw [e, mul_zero] at g; exact lt_irrefl _ g
  refine lt_of_eq_of_lt ?_ (neg_neg_of_pos (mul_self_pos.2 g0))
  simp [S, det3, square, two_smul]
  ring

end EdgeRow

end MinimalityExtra
