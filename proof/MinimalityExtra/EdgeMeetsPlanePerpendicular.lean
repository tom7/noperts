module

public import MinimalityExtra.EdgeMeetsPlaneCases

/-!
# An edge that is perpendicular to the plane of the other three corners

Next to the view along the edge, the outline has only one end of the edge, and we can choose the direction of the tilt (`tilt_edge`). If the solid is not locally Rupert, then the plane passes between the ends, and the
angles at `A` and `C` are at least 90 degrees (`angles`). Then we choose coordinates and use `locallyRupert_solid`. The result is `perpendicular`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeMeetsPlane

open _root_.MinimalityExtra.LeverPentagon (S index_ne cramer4)
open _root_.MinimalityExtra.EdgeRow (corner corner_injective outline_of_sign exists_sign apart_of_near)

/-! ### Views next to the edge -/

section NearEdge
variable {n k : ℕ} {x : Fin n → ℝ³} {a : ℝ³}

/-- This is `EdgeRow.near_edge` with a given tilt `K`. The horizontal part of `K` is any vector strictly inside the angle at the corner. -/
theorem tilt_edge (hk : 2 ≤ k) {c : Fin (k + 1) → Fin n} (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c) {b : Fin (n + 1)} {δ α β : ℝ} (γ : ℝ)
    (hb : b = 0 ∧ δ = 1 ∨ b = (c 0).succ ∧ δ = -1) (α0 : 0 < α) (β0 : 0 < β) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasOutline (Fin.cons a x : Fin (n + 1) → ℝ³) (a - x (c 0) + (δ * ε) • (α • (x (c (0 + 1)) - x (c 0)) + β • (x (c (-1)) - x (c 0)) - γ • (a - x (c 0)))) (corner c b) := by
  obtain ⟨σ, hσ⟩ := exists_sign hk hc h
  have d0 := h.1
  obtain ⟨d, hd⟩ : ∃ d, d = a - x (c 0) := ⟨_, rfl⟩
  obtain rfl : a = x (c 0) + d := by rw [hd]; abel
  rw [← hd] at hσ d0 ⊢
  have i1 := index_ne hk (-1 : Fin (k + 1))
  rw [neg_add_cancel, zero_add] at i1
  have T := hσ 0 (c (-1)) (hc.ne i1.1) (hc.ne (by rw [zero_add]; exact i1.2))
  have one0 : (0 + 1 : Fin (k + 1)) ≠ 0 := (index_ne hk 0).1.symm
  obtain ⟨v, hv⟩ : ∃ v, v = α • (x (c (0 + 1)) - x (c 0)) + β • (x (c (-1)) - x (c 0)) - γ • d := ⟨_, rfl⟩
  rw [← hv]
  let X : Fin (n + 1) → ℝ³ := Fin.cons (x (c 0) + d) x
  let π : Fin (n + 1) → Fin n := Fin.cons (c 0) id
  have hX : ∀ j, ∃ s : ℝ, X j = x (π j) + s • d := by
    refine Fin.cases ⟨1, by simp [X, π]⟩ fun j => ⟨0, by simp [X, π]⟩
  have hπ : ∀ i, π (corner c b i) = c i := by
    intro i
    by_cases i0 : i = 0
    · subst i0; rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [corner, π]
    · simp [corner, π, i0]
  have cont : Continuous fun ε : ℝ => d + (δ * ε) • v := by fun_prop
  have key : ∀ i j, j ≠ corner c b i → j ≠ corner c b (i + 1) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < σ * S X (d + (δ * ε) • v) (corner c b i) (corner c b (i + 1)) j := by
    intro i j j1 j2
    have ex : ∀ i', j ≠ corner c b i' → π j = c i' → i' = 0 ∧ ((b = 0 ∧ δ = 1 ∧ j = (c 0).succ) ∨ (b = (c 0).succ ∧ δ = -1 ∧ j = 0)) := by
      intro i' ne e
      induction j using Fin.cases with
      | zero =>
        have i0 : i' = 0 := (hc (by simpa [π] using e)).symm
        subst i0
        have := hb.resolve_left fun q => ne (by simp [corner, q.1])
        exact ⟨rfl, .inr ⟨this.1, this.2, rfl⟩⟩
      | succ j =>
        have e : j = c i' := by simpa [π] using e
        subst e
        by_cases i0 : i' = 0
        · subst i0
          have := hb.resolve_right fun q => ne (by simp [corner, q.1])
          exact ⟨rfl, .inl ⟨this.1, this.2, rfl⟩⟩
        · exact absurd (by simp [corner, i0]) ne
    by_cases e1 : π j = c i
    · obtain ⟨rfl, e⟩ := ex i j1 e1
      filter_upwards [self_mem_nhdsWithin] with ε ε0
      have := mul_pos β0 (mul_pos (show 0 < ε from ε0) T)
      rcases e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right one0, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
    by_cases e2 : π j = c (i + 1)
    · obtain ⟨i0, e⟩ := ex (i + 1) j2 e2
      obtain rfl : i = -1 := eq_neg_of_add_eq_zero_left i0
      rw [neg_add_cancel]
      filter_upwards [self_mem_nhdsWithin] with ε ε0
      have := mul_pos α0 (mul_pos (show 0 < ε from ε0) T)
      rcases e with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      all_goals
        refine this.trans_eq ?_
        simp only [S, X, corner, ite_true, ite_eq_right i1.1, Fin.cons_zero, Fin.cons_succ, hv, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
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
  have all := eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun j1 => eventually_imp_distrib_left.2 fun j2 => key i j j1 j2
  filter_upwards [all, lim.eventually_ne d0] with ε h1 h2
  exact outline_of_sign h2 h1

end NearEdge

theorem nonneg_of_small {u v : ℝ} (h : ∀ β : ℝ, 0 < β → 0 ≤ u + β * v) : 0 ≤ u := by
  by_contra k
  push Not at k
  obtain ⟨β, h1, h2⟩ := ((ev_small (neg_pos.2 k) v).and self_mem_nhdsWithin).exists
  linarith [h β h2]

section Angles
variable {n : ℕ} {x : Fin n → ℝ³} {a : ℝ³} {c : Fin 4 → Fin n} {d A C Q : ℝ³} {l s t : ℝ}

/-- The heights next to the edge. The ends of the edge are `p` and `p + d`, and the corners `B`, `Q`, `E` of the shadow are `A`, `Q`, `C` plus the foot `p + l d`. -/
theorem near_heights (hL : ¬ IsLocallyRupert (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))) (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c) (hd : a = x (c 0) + d)
    (h1 : x (c 1) = x (c 0) + l • d + A) (h2 : x (c 2) = x (c 0) + l • d + Q) (h3 : x (c 3) = x (c 0) + l • d + C) (dA : ⟪d, A⟫ = 0) (dQ : ⟪d, Q⟫ = 0) (dC : ⟪d, C⟫ = 0)
    {α β : ℝ} (α0 : 0 < α) (β0 : 0 < β) {K : ℝ³} (hK : K = α • A + β • C) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), (l * ⟪d, d⟫ - ε * ⟪K, A⟫ ≤ 0 ∧ ⟪K, Q⟫ ≤ ⟪K, A⟫ ∧ ⟪K, Q⟫ ≤ ⟪K, C⟫) ∨ (0 ≤ l * ⟪d, d⟫ - ε * ⟪K, A⟫ ∧ ⟪K, A⟫ ≤ ⟪K, Q⟫ ∧ ⟪K, C⟫ ≤ ⟪K, Q⟫)) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), (l * ⟪d, d⟫ + ε * ⟪K, A⟫ ≤ ⟪d, d⟫ ∧ ⟪K, A⟫ ≤ ⟪K, Q⟫ ∧ ⟪K, C⟫ ≤ ⟪K, Q⟫) ∨ (⟪d, d⟫ ≤ l * ⟪d, d⟫ + ε * ⟪K, A⟫ ∧ ⟪K, Q⟫ ≤ ⟪K, A⟫ ∧ ⟪K, Q⟫ ≤ ⟪K, C⟫)) := by
  have ad : a - x (c 0) = d := by rw [hd]; abel
  have Kd : ⟪K, d⟫ = 0 := by rw [hK, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm, dA, real_inner_comm, dC]; ring
  have eK : α • (x (c (0 + 1)) - x (c 0)) + β • (x (c (-1)) - x (c 0)) - ((α + β) * l) • (a - x (c 0)) = K := by
    rw [show (0 + 1 : Fin 4) = 1 from rfl, show (-1 : Fin 4) = 3 from rfl, h1, h3, ad, hK]; module
  have H : ∀ {b : Fin 5 → Fin (n + 1)} {δ : ℝ} {b0 : Fin (n + 1)}, (b0 = 0 ∧ δ = 1 ∨ b0 = (c 0).succ ∧ δ = -1) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ HasOutline (Fin.cons a x : Fin (n + 1) → ℝ³) (d + (δ * ε) • K) (corner c b0) := fun {b δ b0} hb => by
    have := tilt_edge (by decide) hc h ((α + β) * l) hb α0 β0
    rw [eK, ad] at this
    filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2 using ⟨h2, h1⟩
  have hx : ∀ w : ℝ³, ⟪w, x (c 1)⟫ = ⟪w, x (c 0)⟫ + l * ⟪w, d⟫ + ⟪w, A⟫ ∧ ⟪w, x (c 2)⟫ = ⟪w, x (c 0)⟫ + l * ⟪w, d⟫ + ⟪w, Q⟫ ∧ ⟪w, x (c 3)⟫ = ⟪w, x (c 0)⟫ + l * ⟪w, d⟫ + ⟪w, C⟫ ∧
      ⟪w, a⟫ = ⟪w, x (c 0)⟫ + ⟪w, d⟫ := fun w => by
    rw [h1, h2, h3, hd]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [inner_add_right, real_inner_smul_right]
  have wd : ∀ r : ℝ, ⟪d + r • K, d⟫ = ⟪d, d⟫ ∧ ⟪d + r • K, A⟫ = r * ⟪K, A⟫ ∧ ⟪d + r • K, Q⟫ = r * ⟪K, Q⟫ ∧ ⟪d + r • K, C⟫ = r * ⟪K, C⟫ := fun r => by
    simp only [inner_add_left, real_inner_smul_left, Kd, dA, dQ, dC]; exact ⟨by ring, by ring, by ring, by ring⟩
  constructor
  · filter_upwards [H (b := fun _ => 0) (δ := -1) (b0 := (c 0).succ) (.inr ⟨rfl, rfl⟩)] with ε ⟨ε0, ho⟩
    have := apart_of_near hL (corner_injective hc (.inr rfl)) (subset_closure ho)
    simp only [corner, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_true, ite_false, Fin.cons_succ,
      (hx _).1, (hx _).2.1, (hx _).2.2.1, (wd _).1, (wd _).2.1, (wd _).2.2.1, (wd _).2.2.2, max_le_iff, le_min_iff] at this
    rcases this with ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
    · exact .inl ⟨by linarith, le_of_mul_le_mul_left (by linarith) ε0, le_of_mul_le_mul_left (by linarith) ε0⟩
    · exact .inr ⟨by linarith, le_of_mul_le_mul_left (by linarith) ε0, le_of_mul_le_mul_left (by linarith) ε0⟩
  · filter_upwards [H (b := fun _ => 0) (δ := 1) (b0 := 0) (.inl ⟨rfl, rfl⟩)] with ε ⟨ε0, ho⟩
    have := apart_of_near hL (corner_injective hc (.inl rfl)) (subset_closure ho)
    simp only [corner, Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, ite_true, ite_false, Fin.cons_succ, Fin.cons_zero,
      (hx _).1, (hx _).2.1, (hx _).2.2.1, (hx _).2.2.2, (wd _).1, (wd _).2.1, (wd _).2.2.1, (wd _).2.2.2, max_le_iff, le_min_iff] at this
    rcases this with ⟨⟨k1, k2⟩, k3, k4⟩ | ⟨⟨k1, k2⟩, k3, k4⟩
    · exact .inl ⟨by linarith, le_of_mul_le_mul_left (by linarith) ε0, le_of_mul_le_mul_left (by linarith) ε0⟩
    · exact .inr ⟨by linarith, le_of_mul_le_mul_left (by linarith) ε0, le_of_mul_le_mul_left (by linarith) ε0⟩

/-- **The first step.** The plane passes strictly between the ends of the edge, and the angles at `A` and `C` are at least 90 degrees. -/
theorem angles (hL : ¬ IsLocallyRupert (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³))) (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c) (hd : a = x (c 0) + d)
    (h1 : x (c 1) = x (c 0) + l • d + A) (h2 : x (c 2) = x (c 0) + l • d + Q) (h3 : x (c 3) = x (c 0) + l • d + C) (dA : ⟪d, A⟫ = 0) (dQ : ⟪d, Q⟫ = 0) (dC : ⟪d, C⟫ = 0)
    (hQ : Q = s • A + t • C) (s0 : 0 < s) (t0 : 0 < t) (st : 1 < s + t) (AC : ⟪A, C⟫ * ⟪A, C⟫ < ⟪A, A⟫ * ⟪C, C⟫) :
    0 < l ∧ l < 1 ∧ ⟪A, A⟫ ≤ ⟪A, Q⟫ ∧ ⟪C, C⟫ ≤ ⟪C, Q⟫ := by
  have N : 0 < ⟪d, d⟫ := real_inner_self_pos.2 fun e => h.1 (by rw [hd, e]; simp)
  have A0 : 0 < ⟪A, A⟫ := lt_of_le_of_ne real_inner_self_nonneg fun e => by rw [← e] at AC; nlinarith [mul_self_nonneg ⟪A, C⟫]
  have C0 : 0 < ⟪C, C⟫ := lt_of_le_of_ne real_inner_self_nonneg fun e => by rw [← e] at AC; nlinarith [mul_self_nonneg ⟪A, C⟫]
  have H := fun {α β : ℝ} (α0 : 0 < α) (β0 : 0 < β) => near_heights hL hc h hd h1 h2 h3 dA dQ dC α0 β0 rfl
  have CA : ⟪C, A⟫ = ⟪A, C⟫ := real_inner_comm _ _
  -- a tilt that has acute angles with `A` and `C`
  obtain ⟨α, β, α0, β0, kA, kC⟩ : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 0 < ⟪α • A + β • C, A⟫ ∧ 0 < ⟪α • A + β • C, C⟫ := by
    simp only [inner_add_left, real_inner_smul_left, CA]
    rcases le_or_gt 0 ⟪A, C⟫ with g | g
    · exact ⟨1, 1, one_pos, one_pos, by linarith, by linarith⟩
    · refine ⟨⟪C, C⟫ - ⟪A, C⟫, ⟪A, A⟫ - ⟪A, C⟫, by linarith, by linarith, ?_, ?_⟩ <;> linarith
  obtain ⟨P, R⟩ := H α0 β0
  have big : ¬ (⟪α • A + β • C, Q⟫ ≤ ⟪α • A + β • C, A⟫ ∧ ⟪α • A + β • C, Q⟫ ≤ ⟪α • A + β • C, C⟫) := by
    rintro ⟨g1, g2⟩
    have e : ⟪α • A + β • C, Q⟫ = s * ⟪α • A + β • C, A⟫ + t * ⟪α • A + β • C, C⟫ := by rw [hQ, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have m1 := mul_nonneg s0.le (sub_nonneg.2 g1)
    have m2 := mul_nonneg t0.le (sub_nonneg.2 g2)
    have m3 := mul_pos s0 kA
    have m4 := mul_pos t0 kC
    have m5 := mul_pos (sub_pos.2 st) (show 0 < ⟪α • A + β • C, Q⟫ by linarith)
    linarith
  obtain ⟨ε, hP, ε0⟩ := (P.and self_mem_nhdsWithin).exists
  obtain ⟨ε', hR, ε0'⟩ := (R.and self_mem_nhdsWithin).exists
  have l0 : 0 < l := by
    rcases hP with g | g
    · exact absurd g.2 big
    · have := mul_pos (show 0 < ε from ε0) kA
      exact pos_of_mul_pos_left (show 0 < l * ⟪d, d⟫ by linarith) N.le
  have l1 : l < 1 := by
    rcases hR with g | g
    · have := mul_pos (show 0 < ε' from ε0') kA
      have : 0 < (1 - l) * ⟪d, d⟫ := by linarith
      linarith [pos_of_mul_pos_left this N.le]
    · exact absurd g.2 big
  -- now every tilt gives the same inequalities
  have G : ∀ {α β : ℝ}, 0 < α → 0 < β → ⟪α • A + β • C, A⟫ ≤ ⟪α • A + β • C, Q⟫ ∧ ⟪α • A + β • C, C⟫ ≤ ⟪α • A + β • C, Q⟫ := fun {α β} α0 β0 => by
    obtain ⟨ε, g, g'⟩ := ((H α0 β0).1.and (ev_small (mul_pos l0 N) ⟪α • A + β • C, A⟫)).exists
    rcases g with g | g
    · linarith [g.1]
    · exact g.2
  refine ⟨l0, l1, ?_, ?_⟩
  · have : 0 ≤ ⟪A, Q⟫ - ⟪A, A⟫ := nonneg_of_small (v := ⟪C, Q⟫ - ⟪C, A⟫) fun β β0 => by
      have := (G one_pos β0).1
      simp only [inner_add_left, real_inner_smul_left] at this
      linarith
    linarith
  · have : 0 ≤ ⟪C, Q⟫ - ⟪C, C⟫ := nonneg_of_small (v := ⟪A, Q⟫ - ⟪A, C⟫) fun α α0 => by
      have := (G α0 one_pos).2
      simp only [inner_add_left, real_inner_smul_left] at this
      linarith
    linarith

end Angles

/-! ### From vectors to coordinates -/

/-- Three perpendicular unit vectors. -/
structure Unit3 (f g e : ℝ³) : Prop where
  ff : ⟪f, f⟫ = 1
  gg : ⟪g, g⟫ = 1
  ee : ⟪e, e⟫ = 1
  fg : ⟪f, g⟫ = 0
  fe : ⟪f, e⟫ = 0
  ge : ⟪g, e⟫ = 0

/-- It is enough to look at the coordinates. -/
theorem locallyRupert_of_coordinates {f g e : ℝ³} (F : Unit3 f g e) (o : ℝ³) {V : Finset ℝ³} (h : IsLocallyRupert (V.image fun x => pt ⟪f, x - o⟫ ⟪g, x - o⟫ ⟪e, x - o⟫)) : IsLocallyRupert V := by
  have ex : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b => by simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![f 0, f 1, f 2; g 0, g 1, g 2; e 0, e 1, e 2]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := F
  rw [ex] at h1 h2 h3 h4 h5 h6
  have h7 : M * M.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have h8 : M.transpose * M = 1 := mul_eq_one_comm.1 h7
  have := isLocallyRupert_image_similarity o (1 : ℝ) one_ne_zero M.transpose (by rw [Matrix.mem_orthogonalGroup_iff]; exact h8) _ h
  rw [Finset.image_image] at this
  have q : ((fun x : ℝ³ => o + (1 : ℝ) • Matrix.toEuclideanLin M.transpose x) ∘ fun x => pt ⟪f, x - o⟫ ⟪g, x - o⟫ ⟪e, x - o⟫) = id := ?_
  · rw [q, Finset.image_id] at this; exact this
  funext x
  have e0 : ∀ i j, (M.transpose * M) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun i j => by rw [h8]
  have q := fun i j => e0 i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] at q
  have q00 := q 0 0; have q01 := q 0 1; have q02 := q 0 2; have q11 := q 1 1; have q12 := q 1 2; have q22 := q 2 2
  simp [M] at q00 q01 q02 q11 q12 q22
  ext i
  simp only [Function.comp, one_smul, id, ex, PiLp.add_apply, PiLp.sub_apply]
  fin_cases i
  · simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (x 0 - o 0) * q00 + (x 1 - o 1) * q01 + (x 2 - o 2) * q02
  · simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (x 0 - o 0) * q01 + (x 1 - o 1) * q11 + (x 2 - o 2) * q12
  · simp [M, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (x 0 - o 0) * q02 + (x 1 - o 1) * q12 + (x 2 - o 2) * q22

theorem pt_eta (x : ℝ³) : pt (x 0) (x 1) (x 2) = x := by ext i; fin_cases i <;> rfl

section Few
variable {b p q a₁ a₂ c₁ c₂ : ℝ}

/-- At most two points besides the five. Points strictly inside the kite can be added without changing the hull. -/
theorem locallyRupert_of_few (K : Kite b p q a₁ a₂ c₁ c₂) {R : Finset ℝ³} (hR : R.card ≤ 2) (I : ∀ r ∈ R, In q a₁ a₂ c₁ c₂ (r 0) (r 1)) {V : Finset ℝ³}
    (hV : ∀ x, x ∈ V ↔ x = pt 0 0 (-b) ∨ x = pt 0 0 p ∨ x = pt q 0 0 ∨ x = pt a₁ a₂ 0 ∨ x = pt c₁ (-c₂) 0 ∨ x ∈ R) : IsLocallyRupert V := by
  have b0 := K.b0; have p0 := K.p0; have q0 := K.q0
  have diag : ∀ r : ℝ, 0 < r → r < q → In q a₁ a₂ c₁ c₂ r 0 := fun r r0 r1 => by
    have := mul_pos K.a0 r0; have := mul_pos K.c0 r0; have := mul_pos K.a0 (sub_pos.2 r1); have := mul_pos K.c0 (sub_pos.2 r1)
    constructor <;> linarith
  have O : pt 0 0 0 ∈ convexHull ℝ (V : Set ℝ³) := by
    rw [foot_eq b0 p0]
    have bp : 0 < b + p := add_pos b0 p0
    exact convex_convexHull ℝ _ (mem_hull ((hV _).2 (.inl rfl))) (mem_hull ((hV _).2 (.inr (.inl rfl)))) (sub_nonneg.2 ((div_le_one bp).2 (by linarith))) (div_pos b0 bp).le (by ring)
  have line : ∀ r : ℝ, 0 < r → r < 1 → pt (r * q) 0 0 ∈ convexHull ℝ (V : Set ℝ³) := fun r r0 r1 => by
    have e : pt (r * q) 0 0 = (1 - r) • pt 0 0 0 + r • pt q 0 0 := by ext i; fin_cases i <;> simp [pt]
    rw [e]
    exact convex_convexHull ℝ _ O (mem_hull ((hV _).2 (.inr (.inr (.inl rfl))))) (by linarith) r0.le (by ring)
  -- two different points `D`, `E`
  have main : ∀ D E : ℝ³, D ≠ E → In q a₁ a₂ c₁ c₂ (D 0) (D 1) → In q a₁ a₂ c₁ c₂ (E 0) (E 1) → D ∈ convexHull ℝ (V : Set ℝ³) → E ∈ convexHull ℝ (V : Set ℝ³) → (∀ r ∈ R, r = D ∨ r = E) → IsLocallyRupert V := by
    intro D E ne iD iE hD hE h
    have := locallyRupert_solid (d₃ := D 2) (e₃ := E 2) K iD iE (by rwa [pt_eta, pt_eta])
    rw [pt_eta, pt_eta] at this
    refine isLocallyRupert_of_convexHull_eq (subset_antisymm (convexHull_min ?_ (convex_convexHull ℝ _)) (convexHull_mono ?_)) this
    · intro x hx
      simp only [solid, mem_coe, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [mem_hull ((hV _).2 (by tauto)), mem_hull ((hV _).2 (by tauto)), mem_hull ((hV _).2 (by tauto)), mem_hull ((hV _).2 (by tauto)), mem_hull ((hV _).2 (by tauto)), hD, hE]
    · intro x hx
      simp only [solid, mem_coe, mem_insert, mem_singleton]
      rcases (hV x).1 hx with h' | h' | h' | h' | h' | h'
      · tauto
      · tauto
      · tauto
      · tauto
      · tauto
      · rcases h x h' with h' | h' <;> tauto
  have half := line (1 / 2) (by norm_num) (by norm_num)
  have third := line (1 / 3) (by norm_num) (by norm_num)
  have ihalf := diag (1 / 2 * q) (by linarith) (by linarith)
  have ithird := diag (1 / 3 * q) (by linarith) (by linarith)
  have ne : pt (1 / 2 * q) 0 0 ≠ pt (1 / 3 * q) 0 0 := fun e => by
    have := congrArg (fun x : ℝ³ => x 0) e
    simp only [pt_0] at this; linarith
  have hr : ∀ {r}, r ∈ R → r ∈ convexHull ℝ (V : Set ℝ³) := fun h => mem_hull ((hV _).2 (by tauto))
  have h : R.card = 0 ∨ R.card = 1 ∨ R.card = 2 := by omega
  rcases h with h | h | h
  · exact main _ _ ne ihalf ithird half third (by rw [Finset.card_eq_zero.1 h]; simp)
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 h
    by_cases k : r = pt (1 / 2 * q) 0 0
    · exact main _ _ ne ihalf ithird half third (by simp [k])
    · exact main r _ k (I r (by simp)) ihalf (hr (by simp)) half (by simp)
  · obtain ⟨r, r', k, rfl⟩ := Finset.card_eq_two.1 h
    exact main r r' k (I r (by simp)) (I r' (by simp)) (hr (by simp)) (hr (by simp)) (by simp)

end Few

/-! ### The theorems -/

/-- **An edge that is perpendicular to the plane of the other three corners of its shadow.** The shadow along the edge from `p = x (c 0)` to `a` is a convex quadrilateral `p, A, Q, C`, and all other points are strictly
inside. The edge is perpendicular to the plane of `A`, `Q`, `C`. There are at most seven points. Then the solid is locally Rupert. The plane does not need to meet the edge. -/
theorem perpendicular {n : ℕ} {x : Fin n → ℝ³} {a : ℝ³} {c : Fin 4 → Fin n} (hn : n ≤ 6) (hc : Function.Injective c) (h : HasOutline x (a - x (c 0)) c)
    (k1 : ⟪a - x (c 0), x (c 1) - x (c 2)⟫ = 0) (k3 : ⟪a - x (c 0), x (c 3) - x (c 2)⟫ = 0) : IsLocallyRupert (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³)) := by
  classical
  by_contra hL
  obtain ⟨d, hd⟩ : ∃ d, d = a - x (c 0) := ⟨_, rfl⟩
  have ha : a = x (c 0) + d := by rw [hd]; abel
  have d0 : d ≠ 0 := hd ▸ h.1
  have N : 0 < ⟪d, d⟫ := real_inner_self_pos.2 d0
  obtain ⟨σ, hσ⟩ := exists_sign (by decide) hc h
  rw [← hd] at k1 k3 hσ
  obtain ⟨l, hl⟩ : ∃ l, l = ⟪d, x (c 2) - x (c 0)⟫ / ⟪d, d⟫ := ⟨_, rfl⟩
  have lN : l * ⟪d, d⟫ = ⟪d, x (c 2) - x (c 0)⟫ := by rw [hl, div_mul_cancel₀ _ N.ne']
  obtain ⟨o, ho⟩ : ∃ o, o = x (c 0) + l • d := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = x (c 1) - o := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = x (c 2) - o := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = x (c 3) - o := ⟨_, rfl⟩
  have h1 : x (c 1) = x (c 0) + l • d + A := by rw [hA, ho]; abel
  have h2 : x (c 2) = x (c 0) + l • d + Q := by rw [hQ, ho]; abel
  have h3 : x (c 3) = x (c 0) + l • d + C := by rw [hC, ho]; abel
  have dQ : ⟪d, Q⟫ = 0 := by rw [hQ, ho, ← sub_sub, inner_sub_right, real_inner_smul_right, lN, sub_self]
  have dA : ⟪d, A⟫ = 0 := by
    have : A = (x (c 1) - x (c 2)) + Q := by rw [hA, hQ]; abel
    rw [this, inner_add_right, k1, dQ, add_zero]
  have dC : ⟪d, C⟫ = 0 := by
    have : C = (x (c 3) - x (c 2)) + Q := by rw [hC, hQ]; abel
    rw [this, inner_add_right, k3, dQ, add_zero]
  -- the signs of the quadrilateral
  have s0 : 0 < σ * det3 A Q d := (hσ 0 (c 2) (hc.ne (by decide)) (hc.ne (by decide))).trans_eq (by
    simp only [S, show (0 + 1 : Fin 4) = 1 from rfl, h1, h2, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have s1 : 0 < σ * det3 A C d := (hσ 0 (c 3) (hc.ne (by decide)) (hc.ne (by decide))).trans_eq (by
    simp only [S, show (0 + 1 : Fin 4) = 1 from rfl, h1, h3, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have s2 : 0 < σ * det3 Q C d := (hσ 3 (c 2) (hc.ne (by decide)) (hc.ne (by decide))).trans_eq (by
    simp only [S, show (3 + 1 : Fin 4) = 0 from rfl, h2, h3, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have s3 : 0 < σ * (det3 A Q d + det3 Q C d - det3 A C d) := (hσ 1 (c 3) (hc.ne (by decide)) (hc.ne (by decide))).trans_eq (by
    simp only [S, show (1 + 1 : Fin 4) = 2 from rfl, h1, h2, h3, det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have ACd : det3 A C d ≠ 0 := fun e => by rw [e, mul_zero] at s1; exact lt_irrefl _ s1
  have eQ : det3 A C d • Q = det3 Q C d • A + det3 A Q d • C := by
    have cr := cramer4 A C Q d
    have z : det3 A C Q = 0 := by
      have := congrArg (fun z => ⟪d, z⟫) cr
      simp only [inner_add_right, real_inner_smul_right, dA, dC, dQ, mul_zero, add_zero] at this
      exact (mul_eq_zero.1 (by linarith : det3 A C Q * ⟪d, d⟫ = 0)).resolve_right N.ne'
    rw [z] at cr
    have e1 : det3 C Q d = - det3 Q C d := by simp only [det3]; ring
    have e2 : det3 Q A d = - det3 A Q d := by simp only [det3]; ring
    simp only [e1, e2] at cr
    ext i
    have := congrFun (congrArg WithLp.ofLp cr) i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this ⊢
    linarith
  have hQs : Q = (det3 Q C d / det3 A C d) • A + (det3 A Q d / det3 A C d) • C := by
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← eQ, inv_smul_smul₀ ACd]
  have dv : ∀ {y}, 0 < σ * y → 0 < y / det3 A C d := fun {y} hy => by
    have σ0 : σ ≠ 0 := fun e => by rw [e, zero_mul] at hy; exact lt_irrefl _ hy
    have := div_pos hy s1
    rwa [mul_div_mul_left _ _ σ0] at this
  have cs : ⟪A, C⟫ * ⟪A, C⟫ < ⟪A, A⟫ * ⟪C, C⟫ := by
    have e : (⟪A, A⟫ * ⟪C, C⟫ - ⟪A, C⟫ * ⟪A, C⟫) * ⟪d, d⟫ = det3 A C d ^ 2 + (⟪A, A⟫ * ⟪d, C⟫ - ⟪A, C⟫ * ⟪d, A⟫) * ⟪d, C⟫ - (⟪A, C⟫ * ⟪d, C⟫ - ⟪C, C⟫ * ⟪d, A⟫) * ⟪d, A⟫ := by
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    rw [dA, dC] at e
    have := pow_pos (abs_pos.2 ACd) 2
    rw [sq_abs] at this
    have : 0 < (⟪A, A⟫ * ⟪C, C⟫ - ⟪A, C⟫ * ⟪A, C⟫) * ⟪d, d⟫ := by rw [e]; linarith
    linarith [pos_of_mul_pos_left this N.le]
  obtain ⟨l0, l1, aA, aC⟩ := angles hL hc h ha h1 h2 h3 dA dQ dC hQs (dv s2) (dv s0) (by
    have := dv s3
    rw [sub_div, add_div, div_self ACd] at this
    linarith) cs
  -- the coordinates
  have Q0 : Q ≠ 0 := fun e => by rw [e] at s0; simp [det3] at s0
  have q0 : 0 < ‖Q‖ := norm_pos_iff.2 Q0
  have n0 : 0 < ‖d‖ := norm_pos_iff.2 d0
  obtain ⟨f, hf⟩ : ∃ f, f = ‖Q‖⁻¹ • Q := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = ‖d‖⁻¹ • d := ⟨_, rfl⟩
  have Qf : Q = ‖Q‖ • f := by rw [hf, smul_inv_smul₀ q0.ne']
  have de : d = ‖d‖ • e := by rw [he, smul_inv_smul₀ n0.ne']
  have ff : ⟪f, f⟫ = 1 := by rw [hf, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have ee : ⟪e, e⟫ = 1 := by rw [he, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have ef : ⟪e, f⟫ = 0 := by rw [hf, he, real_inner_smul_left, real_inner_smul_right, dQ]; ring
  have eA : ⟪e, A⟫ = 0 := by rw [he, real_inner_smul_left, dA, mul_zero]
  have eC : ⟪e, C⟫ = 0 := by rw [he, real_inner_smul_left, dC, mul_zero]
  -- the third vector, on the side of `A`
  have ic : ∀ u v w : ℝ³, ⟪cross u v, w⟫ = det3 u v w := fun u v w => by simp [cross, det3, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have sq : det3 e f (cross e f) = 1 := by
    have : det3 e f (cross e f) = ⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ * ⟪e, f⟫ := by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; simp [cross, det3]; ring
    rw [this, ee, ff, ef]; ring
  have hA0 : det3 e f A ≠ 0 := fun z => ACd (by
    have k : det3 A Q d = ‖Q‖ * ‖d‖ * -det3 e f A := by
      conv_lhs => rw [Qf, de]
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [k, z] at s0; simp at s0)
  obtain ⟨τ, hτ, τA⟩ : ∃ τ : ℝ, τ * τ = 1 ∧ 0 < τ * det3 e f A := by
    rcases lt_or_gt_of_ne hA0 with z | z
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨g, hg⟩ : ∃ g, g = τ • cross e f := ⟨_, rfl⟩
  have gi : ∀ w, ⟪g, w⟫ = τ * det3 e f w := fun w => by rw [hg, real_inner_smul_left, ic]
  have F : Unit3 f g e := by
    refine ⟨ff, ?_, ee, ?_, by rw [real_inner_comm, ef], ?_⟩
    · rw [gi, hg]
      have : det3 e f (τ • cross e f) = τ * det3 e f (cross e f) := by simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, sq, mul_one, hτ]
    · rw [real_inner_comm, gi]; simp only [det3]; ring
    · rw [gi]; simp only [det3]; ring
  have fQ : ⟪f, Q⟫ = ‖Q‖ := by rw [Qf, real_inner_smul_right, ff, ← Qf, mul_one]
  have gQ : ⟪g, Q⟫ = 0 := by rw [Qf, real_inner_smul_right, real_inner_comm, F.fg, mul_zero]
  have eQ0 : ⟪e, Q⟫ = 0 := by rw [Qf, real_inner_smul_right, ef, mul_zero]
  have fd : ⟪f, d⟫ = 0 := by rw [de, real_inner_smul_right, F.fe, mul_zero]
  have gd : ⟪g, d⟫ = 0 := by rw [de, real_inner_smul_right, F.ge, mul_zero]
  have ed : ⟪e, d⟫ = ‖d‖ := by rw [de, real_inner_smul_right, ee, ← de, mul_one]
  -- products in coordinates
  have pars : ∀ v w : ℝ³, ⟪e, v⟫ = 0 → ⟪v, w⟫ = ⟪f, v⟫ * ⟪f, w⟫ + ⟪g, v⟫ * ⟪g, w⟫ := fun v w hv => by
    have k : ⟪v, w⟫ * (⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ * ⟪e, f⟫) = det3 e f v * det3 e f w + ⟪f, v⟫ * ⟪f, w⟫ * ⟪e, e⟫ + ⟪e, v⟫ * ⟪e, w⟫ * ⟪f, f⟫ - ⟪e, f⟫ * (⟪e, v⟫ * ⟪f, w⟫ + ⟪f, v⟫ * ⟪e, w⟫) := by
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    rw [ee, ff, ef, hv] at k
    rw [gi, gi]
    linear_combination k - det3 e f v * det3 e f w * hτ
  have dets : ∀ v w : ℝ³, det3 v w d = ‖d‖ * τ * (⟪f, v⟫ * ⟪g, w⟫ - ⟪g, v⟫ * ⟪f, w⟫) := fun v w => by
    have k : det3 v w e * (⟪e, e⟫ * ⟪f, f⟫ - ⟪e, f⟫ * ⟪e, f⟫) = (⟪f, v⟫ * ⟪e, e⟫ - ⟪e, f⟫ * ⟪e, v⟫) * det3 e f w - (⟪f, w⟫ * ⟪e, e⟫ - ⟪e, f⟫ * ⟪e, w⟫) * det3 e f v := by
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    rw [ee, ff, ef] at k
    have k' : det3 v w d = ‖d‖ * det3 v w e := by
      conv_lhs => rw [de]
      simp only [det3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [k', gi, gi]
    linear_combination ‖d‖ * k - ‖d‖ * (⟪f, v⟫ * det3 e f w - ⟪f, w⟫ * det3 e f v) * hτ
  have gA : 0 < ⟪g, A⟫ := by rw [gi]; exact τA
  have στ : σ * (‖d‖ * τ) < 0 := by
    have k := dets A Q
    rw [gQ, fQ] at k
    rw [k] at s0
    have : 0 < -(σ * (‖d‖ * τ)) * (⟪g, A⟫ * ‖Q‖) := by linarith
    linarith [pos_of_mul_pos_left this (mul_pos gA q0).le]
  have neg : ∀ {y}, 0 < σ * (‖d‖ * τ * y) → y < 0 := fun {y} hy => by
    by_contra k; push Not at k
    linarith [mul_nonneg (neg_pos.2 στ).le k]
  have gC : ⟪g, C⟫ < 0 := by
    rw [dets, gQ, fQ] at s2
    have := neg s2
    have : ‖Q‖ * ⟪g, C⟫ < 0 := by linarith
    exact neg_of_mul_neg_right this q0.le
  have K : Kite (l * ‖d‖) ((1 - l) * ‖d‖) ‖Q‖ ⟪f, A⟫ ⟪g, A⟫ ⟪f, C⟫ (-⟪g, C⟫) := by
    refine ⟨mul_pos l0 n0, mul_pos (by linarith) n0, q0, gA, by linarith, ?_, ?_⟩
    · rw [pars A A eA, pars A Q eA, gQ, fQ] at aA; linarith
    · rw [pars C C eC, pars C Q eC, gQ, fQ] at aC; linarith
  -- all other points are strictly inside
  let co : ℝ³ → ℝ³ := fun y => pt ⟪f, y - o⟫ ⟪g, y - o⟫ ⟪e, y - o⟫
  have xo : ∀ i, x i = o + (x i - o) := fun i => by abel
  have p0 : x (c 0) - o = -(l • d) := by rw [ho]; abel
  have inside : ∀ j, (∀ i, j ≠ c i) → In ‖Q‖ ⟪f, A⟫ ⟪g, A⟫ ⟪f, C⟫ (-⟪g, C⟫) ⟪f, x j - o⟫ ⟪g, x j - o⟫ := fun j hj => by
    have t : ∀ i i' : Fin 4, i + 1 = i' → (⟪f, x (c i') - o⟫ - ⟪f, x (c i) - o⟫) * (⟪g, x j - o⟫ - ⟪g, x (c i) - o⟫) - (⟪g, x (c i') - o⟫ - ⟪g, x (c i) - o⟫) * (⟪f, x j - o⟫ - ⟪f, x (c i) - o⟫) < 0 := by
      rintro i _ rfl
      have k := hσ i j (hj i) (hj (i + 1))
      have g1 : ∀ v i j, ⟪v, x i - x j⟫ = ⟪v, x i - o⟫ - ⟪v, x j - o⟫ := fun v i j => by rw [← inner_sub_right, sub_sub_sub_cancel_right]
      rw [S, dets] at k; simp only [g1] at k
      exact neg k
    have t0 := t 0 1 rfl
    have t1 := t 1 2 rfl
    have t2 := t 2 3 rfl
    have t3 := t 3 0 rfl
    simp only [p0, ← hA, ← hQ, ← hC, inner_neg_right, real_inner_smul_right, fd, gd, fQ, gQ, mul_zero, neg_zero, sub_zero, zero_sub] at t0 t1 t2 t3
    constructor <;> linarith
  refine hL (locallyRupert_of_coordinates F o (locallyRupert_of_few K (R := (univ.filter fun j => ∀ i, j ≠ c i).image fun j => co (x j)) ?_ ?_ fun y => ?_))
  · refine Finset.card_image_le.trans ?_
    have e : (univ.filter fun j => ∀ i, j ≠ c i) = univ \ univ.image c := by
      ext j; simp only [mem_filter, mem_univ, true_and, Finset.mem_sdiff, mem_image, not_exists]; exact forall_congr' fun i => ne_comm
    rw [e, Finset.card_sdiff_of_subset (subset_univ _), Finset.card_image_of_injective _ hc]
    simp; omega
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    exact inside j (mem_filter.1 hj).2
  · have ca : co a = pt 0 0 ((1 - l) * ‖d‖) := by
      have : a - o = (1 - l) • d := by rw [ha, ho]; module
      simp only [co, this, real_inner_smul_right, fd, gd, ed, mul_zero]
    have c0 : co (x (c 0)) = pt 0 0 (-(l * ‖d‖)) := by simp only [co, p0, inner_neg_right, real_inner_smul_right, fd, gd, ed, mul_zero, neg_zero]
    have c1 : co (x (c 1)) = pt ⟪f, A⟫ ⟪g, A⟫ 0 := by simp only [co, ← hA, eA]
    have c2 : co (x (c 2)) = pt ‖Q‖ 0 0 := by simp only [co, ← hQ, fQ, gQ, eQ0]
    have c3 : co (x (c 3)) = pt ⟪f, C⟫ (- -⟪g, C⟫) 0 := by simp only [co, ← hC, eC, neg_neg]
    rw [← ca, ← c0, ← c1, ← c2, ← c3]
    have mem : ∀ i, co ((Fin.cons a x : Fin (n + 1) → ℝ³) i) ∈ (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³)).image co := fun i => mem_image_of_mem _ (mem_image_of_mem _ (mem_univ _))
    change y ∈ (univ.image (Fin.cons a x : Fin (n + 1) → ℝ³)).image co ↔ _
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_image.1 h
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      induction i using Fin.cases with
      | zero => exact .inr (.inl rfl)
      | succ j =>
        rw [Fin.cons_succ]
        by_cases hj : ∀ i, j ≠ c i
        · exact .inr (.inr (.inr (.inr (.inr (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩)))))
        · push Not at hj
          obtain ⟨i, rfl⟩ := hj
          fin_cases i
          exacts [.inl rfl, .inr (.inr (.inr (.inl rfl))), .inr (.inr (.inl rfl)), .inr (.inr (.inr (.inr (.inl rfl))))]
    · rintro (rfl | rfl | rfl | rfl | rfl | h)
      · exact mem (c 0).succ
      · exact mem 0
      · exact mem (c 2).succ
      · exact mem (c 1).succ
      · exact mem (c 3).succ
      · obtain ⟨j, -, rfl⟩ := mem_image.1 h
        exact mem j.succ

end MinimalityExtra.EdgeMeetsPlane
