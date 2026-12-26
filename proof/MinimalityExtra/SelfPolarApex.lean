module

public import MinimalityExtra.QuadOutline
public import MinimalityExtra.ShadowLevelChord
public import MinimalityExtra.TricappedWideAngle

/-!
# A self-polar apex and a quadrilateral outline

The vectors from the apex `5` to its neighbors are `x 0 - x 5, …, x 4 - x 5`, and any two that are not neighbors are perpendicular. So each of them is a negative multiple of the outer
normal of the opposite face (`opposite`). The outline `5 0 1 2` then gives the signs of their heights (`opp`, `relation`), and `move` turns the view until `0` or `2` is as high as the apex.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter MinimalityExtra Minimality.TricappedViews Minimality.QuadOutline

namespace Minimality.SelfPolarApex

theorem cramer (a b c y : ℝ³) :
    MinimalityExtra.det3 a b c • y = MinimalityExtra.det3 b c y • a + MinimalityExtra.det3 c a y • b + MinimalityExtra.det3 a b y • c := by
  ext i; fin_cases i <;> simp [MinimalityExtra.det3] <;> ring

theorem gram' (F G H a b c : ℝ³) : MinimalityExtra.det3 F G H * MinimalityExtra.det3 a b c =
    ⟪F, a⟫ * (⟪G, b⟫ * ⟪H, c⟫ - ⟪G, c⟫ * ⟪H, b⟫) - ⟪F, b⟫ * (⟪G, a⟫ * ⟪H, c⟫ - ⟪G, c⟫ * ⟪H, a⟫) +
      ⟪F, c⟫ * (⟪G, a⟫ * ⟪H, b⟫ - ⟪G, b⟫ * ⟪H, a⟫) := by
  simp only [MinimalityExtra.det3, inner3]; ring

/-- An edge that is perpendicular to the edges `p` and `q` of a face is a negative multiple of the outer normal `m` of this face. The other two normals belong to the next faces. -/
theorem opposite {m m' m'' p q s : ℝ³} (h1 : ⟪m, p⟫ = 0) (h2 : ⟪m, q⟫ = 0) (h3 : ⟪m, s⟫ < 0) (h4 : ⟪m', p⟫ < 0) (h5 : ⟪m', q⟫ = 0)
    (h6 : ⟪m'', p⟫ = 0) (h7 : ⟪m'', q⟫ < 0) (sp : ⟪s, p⟫ = 0) (sq : ⟪s, q⟫ = 0) : ∃ k : ℝ, 0 < k ∧ ∀ z, ⟪s, z⟫ = -k * ⟪m, z⟫ := by
  have hd : MinimalityExtra.det3 p q s ≠ 0 := by
    intro h0
    have := gram' m m' m'' p q s
    rw [h0, h1, h2, h5, h6] at this
    have := mul_neg_of_neg_of_pos h3 (mul_pos_of_neg_of_neg h4 h7)
    linarith
  have s0 : 0 < ⟪s, s⟫ := real_inner_self_pos.2 (by rintro rfl; simp at h3)
  set k := -(⟪s, s⟫ / ⟪m, s⟫) with hk
  have k0 : 0 < k := neg_pos.2 (div_neg_of_pos_of_neg s0 h3)
  have ks : k * ⟪m, s⟫ = -⟪s, s⟫ := by rw [hk]; field_simp [h3.ne]
  have iw : ∀ z, ⟪s + k • m, z⟫ = ⟪s, z⟫ + k * ⟪m, z⟫ := fun z => by rw [inner_add_left, real_inner_smul_left]
  have w0 : s + k • m = 0 := by
    have a1 : ⟪s + k • m, p⟫ = 0 := by rw [iw, sp, h1]; ring
    have a2 : ⟪s + k • m, q⟫ = 0 := by rw [iw, sq, h2]; ring
    have a3 : ⟪s + k • m, s⟫ = 0 := by rw [iw, ks]; ring
    generalize s + k • m = w at *
    have e := congrArg (fun z => ⟪w, z⟫) (cramer p q s w)
    simp only [inner_add_right, real_inner_smul_right, a1, a2, a3, mul_zero, add_zero] at e
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hd)
  refine ⟨k, k0, fun z => ?_⟩
  have := iw z
  rw [w0, inner_zero_left] at this; linarith

/-- Five vectors in a cycle, perpendicular if they are not neighbors, and with positive products of neighbors. The vector `q` is between `p` and `r`. -/
theorem relation {p q r s t : ℝ³} (pr : ⟪p, r⟫ = 0) (ps : ⟪p, s⟫ = 0) (qs : ⟪q, s⟫ = 0) (qt : ⟪q, t⟫ = 0) (rt : ⟪r, t⟫ = 0)
    (pq : 0 < ⟪p, q⟫) (rs : 0 < ⟪r, s⟫) (st : 0 < ⟪s, t⟫) (pt : 0 < ⟪p, t⟫) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∀ z, ⟪q, z⟫ = a * ⟪p, z⟫ + b * ⟪r, z⟫ - c * ⟪s, z⟫ := by
  have p0 : 0 < ⟪p, p⟫ := real_inner_self_pos.2 (by rintro rfl; simp at pq)
  have s0 : 0 < ⟪s, s⟫ := real_inner_self_pos.2 (by rintro rfl; simp at st)
  have dep : ¬ LinearIndependent ℝ ![p, q, r, s] := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 dep
  have e : ∀ z, g 0 * ⟪p, z⟫ + g 1 * ⟪q, z⟫ + g 2 * ⟪r, z⟫ + g 3 * ⟪s, z⟫ = 0 := fun z => by
    have := congrArg (fun y => ⟪y, z⟫) hg
    simpa [Fin.sum_univ_four, inner_add_left, real_inner_smul_left] using this
  have ep := e p
  have es := e s
  have et := e t
  rw [real_inner_comm p q, real_inner_comm p r, pr, real_inner_comm p s, ps] at ep
  rw [ps, qs] at es
  rw [qt, rt] at et
  have g1 : g 1 ≠ 0 := by
    intro h1
    have h0 : g 0 = 0 := (mul_eq_zero.1 (by rw [h1] at ep; linarith : g 0 * ⟪p, p⟫ = 0)).resolve_right p0.ne'
    have h3 : g 3 = 0 := (mul_eq_zero.1 (by rw [h0] at et; linarith : g 3 * ⟪s, t⟫ = 0)).resolve_right st.ne'
    have h2 : g 2 = 0 := (mul_eq_zero.1 (by rw [h3] at es; linarith : g 2 * ⟪r, s⟫ = 0)).resolve_right rs.ne'
    fin_cases i
    exacts [hi h0, hi h1, hi h2, hi h3]
  have ha : -(g 0 / g 1) = ⟪p, q⟫ / ⟪p, p⟫ := by field_simp; linarith
  have hc : g 3 / g 1 = -(g 0 / g 1) * ⟪p, t⟫ / ⟪s, t⟫ := by field_simp; linarith
  have hb : -(g 2 / g 1) = g 3 / g 1 * ⟪s, s⟫ / ⟪r, s⟫ := by field_simp; linarith
  have a0 : 0 < -(g 0 / g 1) := by rw [ha]; positivity
  have c0 : 0 < g 3 / g 1 := by rw [hc]; positivity
  have b0 : 0 < -(g 2 / g 1) := by rw [hb]; positivity
  refine ⟨_, _, _, a0, b0, c0, fun z => ?_⟩
  have := e z
  field_simp; linarith only [this]

/-- The two faces at a side `a b` of the shadow are on different sides: One is visible, and the other is hidden. Here `p` and `q` are the third corners, and `b c` is the next side. -/
theorem opp {x : Fin 7 → ℝ³} {u m₁ m₂ : ℝ³} {t₁ t₂ : Finset (Fin 7)} (n₁ : IsOuterNormal x t₁ m₁) (n₂ : IsOuterNormal x t₂ m₂) (hu : u ≠ 0) (a b c p q : Fin 7)
    (s : Side x u a b) (s' : Side x u b c)
    (h : a ∈ t₁ ∧ b ∈ t₁ ∧ p ∈ t₁ ∧ q ∉ t₁ ∧ a ∈ t₂ ∧ b ∈ t₂ ∧ q ∈ t₂ ∧ p ∉ t₂ ∧ a ≠ b ∧ a ≠ c := by decide) : ⟪m₁, u⟫ * ⟪m₂, u⟫ < 0 := by
  obtain ⟨a1, b1, p1, q1, a2, b2, q2, p2, ab, ac⟩ := h
  obtain ⟨m, mu, me, ms⟩ := s
  obtain ⟨m', mu', -, ms'⟩ := s'
  have me' : ⟪m', x b - x a⟫ ≠ 0 := fun h0 => by
    have := ms' a ab ac
    rw [inner_sub_right] at this h0; linarith
  have mp := ms p (fun e => p2 (e ▸ a2)) (fun e => p2 (e ▸ b2))
  have mq := ms q (fun e => q1 (e ▸ a1)) (fun e => q1 (e ▸ b1))
  have e1 := on n₁ b a b1 a1
  have e2 := on n₂ b a b2 a2
  have f1 := on n₁ p a p1 a1
  have f2 := on n₂ q a q2 a2
  have g1 := off n₁ q a q1 a1
  have g2 := off n₂ p a p2 a2
  generalize x b - x a = e at *
  generalize x p - x a = p at *
  generalize x q - x a = q at *
  have e0 : 0 < ⟪e, e⟫ := real_inner_self_pos.2 (by rintro rfl; simp at me')
  have hd : MinimalityExtra.det3 e p q ≠ 0 := by
    intro h0
    have := gram' m₁ m₂ e e p q
    rw [h0, e1, f1, e2, f2] at this
    have := mul_pos (mul_pos_of_neg_of_neg g1 g2) e0
    linarith
  have cr := cramer e p q u
  have c := fun w : ℝ³ => congrArg (fun z => ⟪w, z⟫) cr
  simp only [inner_add_right, real_inner_smul_right] at c
  have c0 := c m
  have c1 := c m₁
  have c2 := c m₂
  have c3 := c m'
  rw [mu, me] at c0
  rw [e1, f1] at c1
  rw [e2, f2] at c2
  rw [mu'] at c3
  generalize MinimalityExtra.det3 e p q = d at *
  generalize MinimalityExtra.det3 p q u = A at *
  generalize MinimalityExtra.det3 q e u = B at *
  generalize MinimalityExtra.det3 e p u = C at *
  have B0 : B ≠ 0 := by
    rintro rfl
    have hC : C = 0 := (mul_eq_zero.1 (by linarith : C * ⟪m, q⟫ = 0)).resolve_right mq.ne
    subst hC
    have hA : A = 0 := (mul_eq_zero.1 (by linarith : A * ⟪m', e⟫ = 0)).resolve_right me'
    subst hA
    simp only [zero_smul, add_zero] at cr
    exact hu ((smul_eq_zero.1 cr).resolve_left hd)
  have hBC : B * C < 0 := by
    have h1 : B * C * (⟪m, q⟫ * ⟪m, q⟫) = -(B * B * (⟪m, p⟫ * ⟪m, q⟫)) := by linear_combination -B * ⟪m, q⟫ * c0
    have h2 : 0 < B * B * (⟪m, p⟫ * ⟪m, q⟫) := mul_pos (mul_self_pos.2 B0) (mul_pos_of_neg_of_neg mp mq)
    by_contra h0
    linarith [mul_nonneg (not_lt.1 h0) (mul_self_nonneg ⟪m, q⟫)]
  have h1 : d * d * (⟪m₁, u⟫ * ⟪m₂, u⟫) = B * C * (⟪m₁, q⟫ * ⟪m₂, p⟫) := by linear_combination (d * ⟪m₂, u⟫) * c1 + C * ⟪m₁, q⟫ * c2
  have h2 := mul_neg_of_neg_of_pos hBC (mul_pos_of_neg_of_neg g1 g2)
  by_contra h0
  linarith [mul_nonneg (mul_self_nonneg d) (not_lt.1 h0)]

/-- An inequality between two functions of degree one, up to the end of an interval. -/
theorem to_end {a b c d T : ℝ} (hT : 0 < T) (h : ∀ t, 0 < t → t < T → a + t * b ≤ c + t * d) : a + T * b ≤ c + T * d := by
  have lim : ∀ a b : ℝ, Tendsto (fun t => a + t * b) (𝓝[<] T) (𝓝 (a + T * b)) := fun a b =>
    ((by fun_prop : Continuous fun t : ℝ => a + t * b).tendsto T).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (lim a b) (lim c d) ?_
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht using h t ht.1 ht.2

theorem injective_of_faces {x : Fin 7 → ℝ³} {m₀ m₁ m₂ m₃ m₄ : ℝ³} (n₀ : IsOuterNormal x {0, 1, 5} m₀) (n₁ : IsOuterNormal x {1, 2, 5} m₁) (n₂ : IsOuterNormal x {2, 3, 5} m₂)
    (n₃ : IsOuterNormal x {3, 4, 5} m₃) (n₄ : IsOuterNormal x {4, 0, 5} m₄) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have sep : ∀ {t : Finset (Fin 7)} {m : ℝ³}, IsOuterNormal x t m → (i ∈ t ∧ j ∉ t ∨ j ∈ t ∧ i ∉ t) → False := by
    rintro t m n (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := (n i h1 j).2 h2; rw [hij] at this; exact this.false
    · have := (n j h1 i).2 h2; rw [hij] at this; exact this.false
  have all : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ ({{0, 1, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}, {4, 0, 5}} : Finset (Finset (Fin 7))), i ∈ t ∧ j ∉ t ∨ j ∈ t ∧ i ∉ t := by
    decide +kernel
  obtain ⟨t, ht, h⟩ := all i j hne
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  exacts [sep n₀ h, sep n₁ h, sep n₂ h, sep n₃ h, sep n₄ h]

/-- The statement for `i = 0`. The normals `n₀, …, n₄` belong to the faces at `5`, and `g₀`, `g₁` to the two faces at `6`. -/
theorem core {x : Fin 7 → ℝ³} {m₀ m₁ m₂ m₃ m₄ k₀ k₁ : ℝ³} (n₀ : IsOuterNormal x {0, 1, 5} m₀) (n₁ : IsOuterNormal x {1, 2, 5} m₁) (n₂ : IsOuterNormal x {2, 3, 5} m₂)
    (n₃ : IsOuterNormal x {3, 4, 5} m₃) (n₄ : IsOuterNormal x {4, 0, 5} m₄) (g₀ : IsOuterNormal x {0, 1, 6} k₀) (g₁ : IsOuterNormal x {1, 2, 6} k₁)
    (o0 : ⟪x 0 - x 5, x 2 - x 5⟫ = 0) (o1 : ⟪x 1 - x 5, x 3 - x 5⟫ = 0) (o2 : ⟪x 2 - x 5, x 4 - x 5⟫ = 0) (o3 : ⟪x 3 - x 5, x 0 - x 5⟫ = 0)
    (o4 : ⟪x 4 - x 5, x 1 - x 5⟫ = 0) {u : ℝ³} (h : HasOutline x u ![5, 0, 1, 2]) : IsLocallyRupert (univ.image x) := by
  have o0' := (real_inner_comm (x 0 - x 5) (x 2 - x 5)).trans o0
  have o1' := (real_inner_comm (x 1 - x 5) (x 3 - x 5)).trans o1
  have o2' := (real_inner_comm (x 2 - x 5) (x 4 - x 5)).trans o2
  have o3' := (real_inner_comm (x 3 - x 5) (x 0 - x 5)).trans o3
  have o4' := (real_inner_comm (x 4 - x 5) (x 1 - x 5)).trans o4
  -- each edge is perpendicular to the opposite face
  obtain ⟨c3, c3p, v3⟩ := opposite (on n₀ 0 5) (on n₀ 1 5) (off n₀ 3 5) (off n₁ 0 5) (on n₁ 1 5) (on n₄ 0 5) (off n₄ 1 5) o3 o1'
  obtain ⟨c4, c4p, v4⟩ := opposite (on n₁ 1 5) (on n₁ 2 5) (off n₁ 4 5) (off n₂ 1 5) (on n₂ 2 5) (on n₀ 1 5) (off n₀ 2 5) o4 o2'
  obtain ⟨c0, c0p, v0⟩ := opposite (on n₂ 2 5) (on n₂ 3 5) (off n₂ 0 5) (off n₃ 2 5) (on n₃ 3 5) (on n₁ 2 5) (off n₁ 3 5) o0 o3'
  obtain ⟨c2, c2p, v2⟩ := opposite (on n₄ 4 5) (on n₄ 0 5) (off n₄ 2 5) (off n₀ 4 5) (on n₀ 0 5) (on n₃ 4 5) (off n₃ 0 5) o2 o0'
  have neg : ∀ {c y : ℝ}, 0 < c → y < 0 → 0 < -c * y := fun hc hy => mul_pos_of_neg_of_neg (neg_neg_of_pos hc) hy
  have p01 : 0 < ⟪x 0 - x 5, x 1 - x 5⟫ := by rw [v0]; exact neg c0p (off n₂ 1 5)
  have p04 : 0 < ⟪x 0 - x 5, x 4 - x 5⟫ := by rw [v0]; exact neg c0p (off n₂ 4 5)
  have p21 : 0 < ⟪x 2 - x 5, x 1 - x 5⟫ := by rw [v2]; exact neg c2p (off n₄ 1 5)
  have p23 : 0 < ⟪x 2 - x 5, x 3 - x 5⟫ := by rw [v2]; exact neg c2p (off n₄ 3 5)
  have p34 : 0 < ⟪x 3 - x 5, x 4 - x 5⟫ := by rw [v3]; exact neg c3p (off n₀ 4 5)
  have p32 : 0 < ⟪x 3 - x 5, x 2 - x 5⟫ := by rw [v3]; exact neg c3p (off n₀ 2 5)
  obtain ⟨a, b, c, a0, b0, c0', R1⟩ := relation o0 o3' o1 o4' o2 p01 p23 p34 p04
  obtain ⟨a', b', c', a0', b0', c0'', R4⟩ := relation o3' o0 o2' o4 o1' p04 p32 p21 p01
  have hx := injective_of_faces n₀ n₁ n₂ n₃ n₄
  -- the axis from `5` to `6`
  have q0 : 0 < ⟪x 0 - x 5, x 6 - x 5⟫ := by rw [v0]; exact neg c0p (off n₂ 6 5)
  have q2 : 0 < ⟪x 2 - x 5, x 6 - x 5⟫ := by rw [v2]; exact neg c2p (off n₄ 6 5)
  -- turn the view
  have move : ∀ u : ℝ³, ⟪m₀, u⟫ < 0 → ⟪m₁, u⟫ < 0 → 0 < ⟪m₂, u⟫ → 0 < ⟪m₄, u⟫ → 0 < ⟪k₀, u⟫ → 0 < ⟪k₁, u⟫ → IsLocallyRupert (univ.image x) := by
    intro u s0 s1 s2 s4 r0 r1
    by_contra hL
    have h0 : ⟪x 0 - x 5, u⟫ < 0 := by rw [v0]; linarith only [mul_pos c0p s2]
    have h2 : ⟪x 2 - x 5, u⟫ < 0 := by rw [v2]; linarith [mul_pos c2p s4]
    have h3 : 0 < ⟪x 3 - x 5, u⟫ := by rw [v3]; exact neg c3p s0
    have q3 : 0 < ⟪x 3 - x 5, x 6 - x 5⟫ := by rw [v3]; exact neg c3p (off n₀ 6 5)
    have ad : ∀ (z : ℝ³) (t : ℝ), ⟪z, u + t • (x 6 - x 5)⟫ = ⟪z, u⟫ + t * ⟪z, x 6 - x 5⟫ := fun z t => by rw [inner_add_right, real_inner_smul_right]
    -- as long as `0` and `2` are lower than `5`, they are not higher than `1`
    have stay : ∀ t, 0 < t → ⟪x 0 - x 5, u⟫ + t * ⟪x 0 - x 5, x 6 - x 5⟫ < 0 → ⟪x 2 - x 5, u⟫ + t * ⟪x 2 - x 5, x 6 - x 5⟫ < 0 →
        ⟪x 0 - x 5, u⟫ + t * ⟪x 0 - x 5, x 6 - x 5⟫ ≤ ⟪x 1 - x 5, u⟫ + t * ⟪x 1 - x 5, x 6 - x 5⟫ ∧
          ⟪x 2 - x 5, u⟫ + t * ⟪x 2 - x 5, x 6 - x 5⟫ ≤ ⟪x 1 - x 5, u⟫ + t * ⟪x 1 - x 5, x 6 - x 5⟫ := by
      intro t ht t0 t2
      simp only [← ad] at t0 t2 ⊢
      have w0 : ⟪m₀, u + t • (x 6 - x 5)⟫ < 0 := by rw [ad]; linarith [mul_neg_of_pos_of_neg ht (off n₀ 6 5)]
      have w1 : ⟪m₁, u + t • (x 6 - x 5)⟫ < 0 := by rw [ad]; linarith only [s1, mul_neg_of_pos_of_neg ht (off n₁ 6 5)]
      have w2 : 0 < ⟪m₂, u + t • (x 6 - x 5)⟫ := by
        rw [v0] at t0; by_contra hn; linarith only [t0, mul_nonneg c0p.le (neg_nonneg.2 (not_lt.1 hn))]
      have w4 : 0 < ⟪m₄, u + t • (x 6 - x 5)⟫ := by
        rw [v2] at t2; by_contra hn; linarith [mul_nonneg c2p.le (neg_nonneg.2 (not_lt.1 hn))]
      have z0 : 0 < ⟪k₀, u + t • (x 6 - x 5)⟫ := by rw [ad]; linarith [mul_pos ht (off' g₀ 6 5)]
      have z1 : 0 < ⟪k₁, u + t • (x 6 - x 5)⟫ := by rw [ad]; linarith [mul_pos ht (off' g₁ 6 5)]
      have hu : u + t • (x 6 - x 5) ≠ 0 := fun e => by rw [e, inner_zero_right] at z0; exact z0.false
      have alt := quadrilateralOutlineAlternates x _ ![5, 0, 1, 2] hx (by decide)
        (outline4 hu (side n₄ n₀ w4 w0 5 0) (side g₀ n₀ z0 w0 0 1) (side g₁ n₁ z1 w1 1 2) (side n₂ n₁ w2 w1 2 5)) hL
      simp only [inner_sub_left] at t0 t2 ⊢
      simp only [max_le_iff, le_min_iff] at alt
      rcases alt with ⟨-, e1, e2⟩ | ⟨⟨e1, -⟩, -⟩
      · have e1 : ⟪x 0, u + t • (x 6 - x 5)⟫ ≤ ⟪x 1, u + t • (x 6 - x 5)⟫ := e1
        have e2 : ⟪x 2, u + t • (x 6 - x 5)⟫ ≤ ⟪x 1, u + t • (x 6 - x 5)⟫ := e2
        exact ⟨by linarith, by linarith only [e2]⟩
      · have e1 : ⟪x 5, u + t • (x 6 - x 5)⟫ ≤ ⟪x 0, u + t • (x 6 - x 5)⟫ := e1
        linarith
    -- the first time when `0` or `2` is as high as `5`
    set T0 := -⟪x 0 - x 5, u⟫ / ⟪x 0 - x 5, x 6 - x 5⟫ with hT0
    set T2 := -⟪x 2 - x 5, u⟫ / ⟪x 2 - x 5, x 6 - x 5⟫ with hT2
    have E0 : T0 * ⟪x 0 - x 5, x 6 - x 5⟫ = -⟪x 0 - x 5, u⟫ := div_mul_cancel₀ _ q0.ne'
    have E2 : T2 * ⟪x 2 - x 5, x 6 - x 5⟫ = -⟪x 2 - x 5, u⟫ := div_mul_cancel₀ _ q2.ne'
    have T0p : 0 < T0 := div_pos (neg_pos.2 h0) q0
    have T2p : 0 < T2 := div_pos (neg_pos.2 h2) q2
    have hT : 0 < min T0 T2 := lt_min T0p T2p
    have low0 : ∀ t, t < min T0 T2 → ⟪x 0 - x 5, u⟫ + t * ⟪x 0 - x 5, x 6 - x 5⟫ < 0 := fun t ht => by
      linarith [mul_lt_mul_of_pos_right (ht.trans_le (min_le_left _ _)) q0]
    have low2 : ∀ t, t < min T0 T2 → ⟪x 2 - x 5, u⟫ + t * ⟪x 2 - x 5, x 6 - x 5⟫ < 0 := fun t ht => by
      linarith [mul_lt_mul_of_pos_right (ht.trans_le (min_le_right _ _)) q2]
    have f0 := to_end hT fun t t0 tT => (stay t t0 (low0 t tT) (low2 t tT)).1
    have f2 := to_end hT fun t t0 tT => (stay t t0 (low0 t tT) (low2 t tT)).2
    have l0 := mul_le_mul_of_nonneg_right (min_le_left T0 T2) q0.le
    have l2 := mul_le_mul_of_nonneg_right (min_le_right T0 T2) q2.le
    have R := R1 (u + min T0 T2 • (x 6 - x 5))
    simp only [ad] at R
    have j3 := mul_pos c0' (add_pos h3 (mul_pos hT q3))
    have j0 := mul_nonpos_of_nonneg_of_nonpos a0.le (by linarith : ⟪x 0 - x 5, u⟫ + min T0 T2 * ⟪x 0 - x 5, x 6 - x 5⟫ ≤ 0)
    have j2 := mul_nonpos_of_nonneg_of_nonpos b0.le (by linarith : ⟪x 2 - x 5, u⟫ + min T0 T2 * ⟪x 2 - x 5, x 6 - x 5⟫ ≤ 0)
    rcases min_choice T0 T2 with e | e
    · rw [e] at f0 R j0 j2 j3; linarith
    · rw [e] at f2 R j0 j2 j3; linarith
  -- the signs of the faces at the view `u`, or at `-u`
  have start : ∀ u : ℝ³, HasOutline x u ![5, 0, 1, 2] → ⟪m₀, u⟫ < 0 → IsLocallyRupert (univ.image x) := by
    intro u h s0
    obtain ⟨hu, h⟩ := h
    have h1 : Side x u 5 0 := h 0
    have h2 : Side x u 0 1 := h 1
    have h3 : Side x u 1 2 := h 2
    have h4 : Side x u 2 5 := h 3
    have i1 := opp n₀ n₄ hu 5 0 1 1 4 h1 h2
    have i2 := opp n₀ g₀ hu 0 1 2 5 6 h2 h3
    have i3 := opp n₁ g₁ hu 1 2 5 5 6 h3 h4
    have i4 := opp n₁ n₂ hu 2 5 0 1 3 h4 h1
    have pos : ∀ {a b : ℝ}, a < 0 → a * b < 0 → 0 < b := fun ha hab => by
      by_contra hn; linarith [mul_nonneg_of_nonpos_of_nonpos ha.le (not_lt.1 hn)]
    have s4 := pos s0 i1
    have s1 : ⟪m₁, u⟫ < 0 := by
      by_contra hn
      have k1 : 0 < ⟪m₁, u⟫ := lt_of_le_of_ne (not_lt.1 hn) fun e => by rw [← e, zero_mul] at i3; exact i3.false
      have k2 : ⟪m₂, u⟫ < 0 := by by_contra hn; linarith [mul_nonneg k1.le (not_lt.1 hn)]
      have R := R4 u
      rw [v4, v0, v3, v2] at R
      have t1 := mul_pos c4p k1
      have t2 := mul_pos a0' (neg c0p k2)
      have t3 := mul_pos b0' (neg c3p s0)
      have t4 := mul_pos c0'' (mul_pos c2p s4)
      linarith
    exact move u s0 s1 (pos s1 i4) s4 (pos s0 i2) (pos s1 i3)
  rcases lt_trichotomy ⟪m₀, u⟫ 0 with s | s | s
  · exact start u h s
  · have i1 := opp n₀ n₄ h.1 5 0 1 1 4 (h.2 0) (h.2 1)
    rw [s, zero_mul] at i1; exact absurd i1 (lt_irrefl _)
  · exact start (-u) h.neg (by rw [inner_neg_right]; linarith)

theorem _root_.MinimalityExtra.selfPolarApexIsLocallyRupert : SelfPolarApexIsLocallyRupert := by
  intro x u i r hn ho hg hg' h
  have R : ∀ i : Fin 5, let π := rot (i + 2)
      ({0, 1, 5} : Finset (Fin 7)).map π.toEmbedding = {r i, r (i + 1), 5} ∧ ({1, 2, 5} : Finset (Fin 7)).map π.toEmbedding = {r (i + 1), r (i + 1 + 1), 5} ∧
      ({2, 3, 5} : Finset (Fin 7)).map π.toEmbedding = {r (i + 2), r (i + 2 + 1), 5} ∧ ({3, 4, 5} : Finset (Fin 7)).map π.toEmbedding = {r (i + 3), r (i + 3 + 1), 5} ∧
      ({4, 0, 5} : Finset (Fin 7)).map π.toEmbedding = {r (i + 4), r (i + 4 + 1), 5} ∧ ({0, 1, 6} : Finset (Fin 7)).map π.toEmbedding = {r i, r (i + 1), 6} ∧
      ({1, 2, 6} : Finset (Fin 7)).map π.toEmbedding = {r (i + 1), r (i + 2), 6} := by decide +kernel
  have P : ∀ i : Fin 5, let π := rot (i + 2)
      π 0 = r i ∧ π 1 = r (i + 1) ∧ π 2 = r (i + 2) ∧ π 3 = r (i + 3) ∧ π 4 = r (i + 4) ∧ π 5 = 5 ∧ i + 1 + 2 = i + 3 ∧ i + 2 + 2 = i + 4 ∧ i + 3 + 2 = i ∧ i + 4 + 2 = i + 1 := by
    decide +kernel
  obtain ⟨R0, R1, R2, R3, R4, R5, R6⟩ := R i
  obtain ⟨P0, P1, P2, P3, P4, P5, I1, I2, I3, I4⟩ := P i
  obtain ⟨m₀, n₀⟩ := hn i
  obtain ⟨m₁, n₁⟩ := hn (i + 1)
  obtain ⟨m₂, n₂⟩ := hn (i + 2)
  obtain ⟨m₃, n₃⟩ := hn (i + 3)
  obtain ⟨m₄, n₄⟩ := hn (i + 4)
  obtain ⟨k₀, g₀⟩ := hg
  obtain ⟨k₁, g₁⟩ := hg'
  have im : univ.image (x ∘ rot (i + 2)) = univ.image x := by
    rw [← image_image, image_univ_of_surjective (rot (i + 2)).surjective]
  have o0 := ho i
  have o1 := ho (i + 1)
  have o2 := ho (i + 2)
  have o3 := ho (i + 3)
  have o4 := ho (i + 4)
  rw [I1] at o1; rw [I2] at o2; rw [I3] at o3; rw [I4] at o4
  rw [← im]
  refine core (u := u) (outer_perm _ n₀ R0) (outer_perm _ n₁ R1) (outer_perm _ n₂ R2) (outer_perm _ n₃ R3) (outer_perm _ n₄ R4) (outer_perm _ g₀ R5) (outer_perm _ g₁ R6)
    ?_ ?_ ?_ ?_ ?_ (WideAngle.outline_comp h fun j => ?_)
  · simpa only [Function.comp_apply, P0, P2, P5] using o0
  · simpa only [Function.comp_apply, P1, P3, P5] using o1
  · simpa only [Function.comp_apply, P2, P4, P5] using o2
  · simpa only [Function.comp_apply, P3, P0, P5] using o3
  · simpa only [Function.comp_apply, P4, P1, P5] using o4
  · fin_cases j
    exacts [P5, P0, P1, P2]

end Minimality.SelfPolarApex
