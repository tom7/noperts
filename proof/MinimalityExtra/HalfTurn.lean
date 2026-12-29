module

public import MinimalityExtra.HalfTurnAlgebra
public import MinimalityExtra.HalfTurnEdge
public import MinimalityExtra.HalfTurnViews
public import MinimalityExtra.HalfTurnSpin
public import MinimalityExtra.HalfTurnPlane

/-!
# Pentagonal bipyramids with a half-turn

The half-turn swaps the apexes `5`, `6` and fixes one vertex `v` of the pentagon, so its axis leaves through the
midpoint of the opposite edge `d d'` (`exists_pairs`). In the coordinates of `Pairs`, the solid has the vertices `h n`, `±e₁ + ta n`,
`±e₂ + mu n` and `±(x e₁ + y e₂)`.

`Pairs.isLocallyRupert`: If the three pairs can be named with acute angles, the spin about the axis works. Otherwise we can name
them such that the angles between `d`, `e₁`, `-e₂` are not acute in the other sense: `a, b, g ≥ 0`. Then a horizontal view
works unless four inequalities hold (`H1` to `H4`). They imply `y mu < x ta`. If `y < 1`, the view through the edge
`d' m` works, and if `1 ≤ y`, `EdgeData.isLocallyRupert` applies.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra.HalfTurn

/-- A solid with a half-turn about the axis `n`, in the coordinates of `solid`. The last condition says that the four planes through
`v`, one of `±e₁ + ta n` and one of `±e₂ + mu n` pass above the points `±(x e₁ + y e₂)`. -/
structure Pairs (e₁ e₂ n : ℝ³) (x y mu ta h : ℝ) : Prop where
  hn : ⟪n, n⟫ = 1
  h1n : ⟪e₁, n⟫ = 0
  h2n : ⟪e₂, n⟫ = 0
  det : Minimality.det3 e₁ e₂ n ≠ 0
  mu_pos : 0 < mu
  mu_lt : mu < h
  ta_pos : 0 < ta
  ta_lt : ta < h
  ne : x ≠ 0 ∨ y ≠ 0
  below : |x| * (h - ta) + |y| * (h - mu) < h

variable {e₁ e₂ n : ℝ³} {x y mu ta h : ℝ}

theorem solid_neg_fst : solid (-e₁) e₂ n (-x) y mu ta h = solid e₁ e₂ n x y mu ta h := by
  ext z; simp only [solid, neg_smul, smul_neg, neg_neg, mem_insert, mem_singleton]; tauto

theorem solid_neg_snd : solid e₁ (-e₂) n x (-y) mu ta h = solid e₁ e₂ n x y mu ta h := by
  ext z; simp only [solid, neg_smul, smul_neg, neg_neg, mem_insert, mem_singleton]; tauto

theorem solid_swap : solid e₂ e₁ n y x ta mu h = solid e₁ e₂ n x y mu ta h := by
  ext z; simp only [solid, mem_insert, mem_singleton, add_comm (y • e₂)]; tauto

namespace Pairs

theorem neg_fst (H : Pairs e₁ e₂ n x y mu ta h) : Pairs (-e₁) e₂ n (-x) y mu ta h where
  hn := H.hn
  h1n := by rw [inner_neg_left, H.h1n, neg_zero]
  h2n := H.h2n
  det := by
    have : Minimality.det3 (-e₁) e₂ n = -Minimality.det3 e₁ e₂ n := by
      simp only [det3_expand, PiLp.neg_apply]; ring
    rw [this]; exact neg_ne_zero.2 H.det
  mu_pos := H.mu_pos
  mu_lt := H.mu_lt
  ta_pos := H.ta_pos
  ta_lt := H.ta_lt
  ne := H.ne.imp neg_ne_zero.2 id
  below := by rw [abs_neg]; exact H.below

theorem swap (H : Pairs e₁ e₂ n x y mu ta h) : Pairs e₂ e₁ n y x ta mu h where
  hn := H.hn
  h1n := H.h2n
  h2n := H.h1n
  det := by
    have : Minimality.det3 e₂ e₁ n = -Minimality.det3 e₁ e₂ n := by simp only [det3_expand]; ring
    rw [this]; exact neg_ne_zero.2 H.det
  mu_pos := H.ta_pos
  mu_lt := H.ta_lt
  ta_pos := H.mu_pos
  ta_lt := H.mu_lt
  ne := H.ne.symm
  below := by linarith only [H.below]

theorem neg_snd (H : Pairs e₁ e₂ n x y mu ta h) : Pairs e₁ (-e₂) n x (-y) mu ta h := H.swap.neg_fst.swap

theorem gram_pos (H : Pairs e₁ e₂ n x y mu ta h) : 0 < ⟪e₁, e₁⟫ * ⟪e₂, e₂⟫ - ⟪e₁, e₂⟫ * ⟪e₁, e₂⟫ := by
  have key : Minimality.det3 e₁ e₂ n ^ 2 = ⟪e₁, e₁⟫ * ⟪e₂, e₂⟫ * ⟪n, n⟫
      + 2 * ⟪e₁, e₂⟫ * ⟪e₂, n⟫ * ⟪e₁, n⟫ - ⟪e₁, e₁⟫ * ⟪e₂, n⟫ ^ 2 - ⟪e₂, e₂⟫ * ⟪e₁, n⟫ ^ 2
      - ⟪n, n⟫ * ⟪e₁, e₂⟫ ^ 2 := by
    have e : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    simp only [e, det3_expand]; ring
  rw [H.hn, H.h1n, H.h2n] at key
  have := pow_pos (abs_pos.2 H.det) 2
  rw [sq_abs] at this
  linarith only [key, this]

/-- Linear combinations of `e₁` and `e₂` have unique coefficients. -/
theorem unique (H : Pairs e₁ e₂ n x y mu ta h) {a b : ℝ} (e : a • e₁ + b • e₂ = 0) : a = 0 ∧ b = 0 := by
  have h1 : a * Minimality.det3 e₁ e₂ n = Minimality.det3 (a • e₁ + b • e₂) e₂ n := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : b * Minimality.det3 e₁ e₂ n = Minimality.det3 e₁ (a • e₁ + b • e₂) n := by
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have z1 : Minimality.det3 0 e₂ n = 0 := by simp [det3_expand]
  have z2 : Minimality.det3 e₁ 0 n = 0 := by simp [det3_expand]
  rw [e, z1] at h1
  rw [e, z2] at h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right H.det, (mul_eq_zero.1 h2).resolve_right H.det⟩

theorem ne_fst (H : Pairs e₁ e₂ n x y mu ta h) : h • e₁ ≠ (h - ta) • (x • e₁ + y • e₂) := by
  intro e
  obtain ⟨h1, -⟩ := H.unique (a := h - (h - ta) * x) (b := -((h - ta) * y))
    (by rw [← sub_eq_zero] at e; rw [← e]; module)
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self x) (sub_pos.2 H.ta_lt).le
  have h3 := mul_nonneg (abs_nonneg y) (sub_pos.2 H.mu_lt).le
  linarith [H.below]

theorem ne_snd (H : Pairs e₁ e₂ n x y mu ta h) : h • e₂ ≠ (h - mu) • (x • e₁ + y • e₂) := by
  rw [add_comm]; exact H.swap.ne_fst

/-! ### The view through the edge `d' m` -/

theorem isLocallyRupert_of_lt_one {K L g : ℝ} (H : Pairs e₁ e₂ n x y mu ta h) (h11 : ⟪e₁, e₁⟫ = K)
    (h12 : ⟪e₁, e₂⟫ = -g) (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1)
    (hmt : mu < ta) (hT1 : y * mu < x * ta) (ha : 0 < x * K - y * g) (hb : 0 < y * L - x * g) (hg : 0 < g)
    (H3 : (x * K - y * g) * (ta - mu) + K * mu ≤ g * ta) (H4 : L * (h - ta) ≤ g * (h - mu)) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  have hmu := H.mu_pos
  have hK : 0 < K := h11 ▸ real_inner_self_pos.2 (by rintro rfl; exact H.det (by simp [det3_expand]))
  obtain ⟨w, hw⟩ : ∃ w, w = mu * y / x := ⟨_, rfl⟩
  have hwx : w * x = mu * y := by rw [hw]; field_simp
  have hw0 : 0 < w := by rw [hw]; positivity
  have hwt : 0 < ta - w := by
    refine pos_of_mul_pos_left (?_ : 0 < (ta - w) * x) hx.le
    linarith
  have hS : solid e₁ e₂ n x y mu ta h = {ThirdTurn.Q 0 e₁ e₂ n 0 0 h, ThirdTurn.Q 0 e₁ e₂ n x y 0,
      ThirdTurn.Q 0 e₁ e₂ n (-x) (-y) 0, ThirdTurn.Q 0 e₁ e₂ n 0 1 mu, ThirdTurn.Q 0 e₁ e₂ n 0 (-1) mu,
      ThirdTurn.Q 0 e₁ e₂ n 1 0 ta, ThirdTurn.Q 0 e₁ e₂ n (-1) 0 ta} := by
    rw [show ThirdTurn.Q 0 e₁ e₂ n 0 0 h = h • n by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n x y 0 = x • e₁ + y • e₂ by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n (-x) (-y) 0 = -(x • e₁ + y • e₂) by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n 0 1 mu = e₂ + mu • n by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n 0 (-1) mu = -e₂ + mu • n by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n 1 0 ta = e₁ + ta • n by simp only [ThirdTurn.Q]; module,
      show ThirdTurn.Q 0 e₁ e₂ n (-1) 0 ta = -e₁ + ta • n by simp only [ThirdTurn.Q]; module]
    rfl
  have h21 : ⟪e₂, e₁⟫ = -g := by rw [real_inner_comm, h12]
  have hn1 : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm, H.h1n]
  have dep : ∀ X Y Z : ℝ, ⟪ThirdTurn.Q 0 e₁ e₂ n X Y Z, e₁ + (-w) • n⟫ = X * K - Y * g - w * Z := by
    intro X Y Z
    simp only [ThirdTurn.Q, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h11, h21,
      hn1, H.hn, H.h1n, H.h2n, inner_zero_left]
    ring
  have w1 := w_high (w := w) hmu hmt ha H3
  have w2 := w_low (w := w) hmu hmt hK H3
  have w3 := w_low_top hx hy hmu hmt H.ta_lt hg hb.le H3 H4
  rw [← hw] at w3
  have hwh : 0 < w * (h - mu) := mul_pos hw0 (sub_pos.2 H.mu_lt)
  rw [hS]
  refine HasInwardMotion.isLocallyRupert ?_
  rcases lt_or_ge (ta + w) h with c | c
  · refine hasInwardMotion_throughEdge (e₁ := e₁) (e₂ := e₂) (n := n) (x := x) (y := y) (mu := mu) (ta := ta) (w := w)
      (X₀ := 0) (Z₀ := h) (X₁ := 1) (Z₁ := ta) H.det hx hy hy1 hmu hwx (by linarith [H.mu_lt]) (by linarith only [hmt, hmu, hw0])
      (.inl (by linarith)) hwt (by linarith) (by simp) (by simp) (by simp) (by simp) ?_ ?_
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h | h | h | h | h
      exacts [.inl h, .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h)))),
        .inr (.inr (.inr (.inr (.inr (.inl h))))), .inr (.inl h), .inr (.inr (.inr (.inr (.inr (.inr (h))))))]
    · rw [Minimality.QuadrilateralShadow.nonAlt_iff]
      simp only [dep]
      refine ⟨?_, ?_⟩
      · by_contra hc
        simp only [not_or, not_lt] at hc
        linarith only [hg, hwh, hc.1]
      · by_contra hc
        simp only [not_or, not_lt] at hc
        exact w3 (by linarith only [hc.2.2.2]) (by linarith only [hc.2.1])
  · refine hasInwardMotion_throughEdge (e₁ := e₁) (e₂ := e₂) (n := n) (x := x) (y := y) (mu := mu) (ta := ta) (w := w)
      (X₀ := 1) (Z₀ := ta) (X₁ := 0) (Z₁ := h) H.det hx hy hy1 hmu hwx (by linarith) (by linarith [H.ta_pos, H.ta_lt])
      ?_ hwt (by linarith) (by simp) (by simp) (by simp) (by simp) ?_ ?_
    · rcases c.lt_or_eq with c | c
      · exact .inl (by linarith)
      · exact .inr ⟨by linarith, one_pos⟩
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h | h | h | h | h | h
      exacts [.inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr (.inl h)))),
        .inr (.inr (.inr (.inr (.inr (.inl h))))), .inl h, .inr (.inr (.inr (.inr (.inr (.inr (h))))))]
    · rw [Minimality.QuadrilateralShadow.nonAlt_iff]
      simp only [dep]
      refine ⟨?_, ?_⟩
      · by_contra hc
        simp only [not_or, not_lt] at hc
        exact w1 (by linarith only [hc.2.2.1]) (by linarith only [hc.1])
      · by_contra hc
        simp only [not_or, not_lt] at hc
        exact w2 (by linarith only [hc.2.2.2]) (by linarith only [hc.2.1])

/-! ### The four horizontal views -/

/-- The case in which the four horizontal views have two peaks. -/
theorem isLocallyRupert_of_all {K L g : ℝ} (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³)) (H : Pairs e₁ e₂ n x y mu ta h)
    (hmt : mu ≤ ta) (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (ha : 0 < x * K - y * g) (hb : 0 < y * L - x * g)
    (H2 : (x * (x * K - y * g) + y * (y * L - x * g)) * (ta - mu) + (x * K - y * g) * mu ≤ (y * L - x * g) * ta)
    (H3 : (x * K - y * g) * (ta - mu) + K * mu ≤ g * ta) (H4 : L * (h - ta) ≤ g * (h - mu)) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  have hG := H.gram_pos
  rw [h11, h22, h12, neg_mul_neg] at hG
  have hj := sub_pos.2 H.mu_lt
  have hmu := H.mu_pos
  have hta := H.ta_pos
  have hKp : 0 < K := h11 ▸ real_inner_self_pos.2 (by rintro rfl; exact H.det (by simp [det3_expand]))
  have hLp : 0 < L := h22 ▸ real_inner_self_pos.2 (by rintro rfl; exact H.det (by simp [det3_expand]))
  -- now `0 < g`, `mu < ta`, `0 < x`, `0 < y`
  have hg0 : 0 < g := by
    have : 0 < g * ta := lt_of_lt_of_le (by have := mul_pos hKp hmu; linarith only [this, mul_nonneg ha.le (sub_nonneg.2 hmt)]) H3
    exact pos_of_mul_pos_left this hta.le
  have hmt' : mu < ta := by
    refine lt_of_le_of_ne hmt fun e => ?_
    subst e
    have e1 : K ≤ g := le_of_mul_le_mul_right (by linarith) hmu
    have e2 : L ≤ g := le_of_mul_le_mul_right H4 hj
    linarith only [hG, mul_le_mul e1 e2 hLp.le hg0.le]
  have hx : 0 < x := by
    refine pos_of_mul_pos_left (?_ : 0 < x * (K * L - g * g)) hG.le
    linarith only [mul_pos ha hLp, mul_pos hb hg0]
  have hy : 0 < y := by
    refine pos_of_mul_pos_left (?_ : 0 < y * (K * L - g * g)) hG.le
    linarith only [mul_pos hb hKp, mul_pos ha hg0]
  have hT1 : y * mu < x * ta := by
    have u1 : 0 < g * ta - K * mu := by linarith only [H3, mul_pos ha (sub_pos.2 hmt')]
    have u2 : 0 < L * ta - g * mu := by
      refine pos_of_mul_pos_right (?_ : 0 < g * _) hg0.le
      linarith only [mul_pos hLp u1, mul_pos hG hmu]
    refine sub_pos.1 (pos_of_mul_pos_left (?_ : 0 < (x * ta - y * mu) * (K * L - g * g)) hG.le)
    linarith only [mul_pos ha u2, mul_pos hb u1]
  have hT2 := H.below
  rw [abs_of_pos hx, abs_of_pos hy] at hT2
  rcases lt_or_ge y 1 with hy1 | hy1
  · exact H.isLocallyRupert_of_lt_one h11 h12 hx hy hy1 hmt' hT1 ha hb hg0 H3 H4
  · exact EdgeData.isLocallyRupert ⟨H.det, hx, hy1, hmu, hmt', H.ta_lt, hT1, by linarith⟩ hV h11 h22 h12 H.h1n
      H.h2n H.hn hG hg0.le ha hb.le H2

/-- The case in which no naming of the pairs gives three acute angles, except in special position. -/
theorem isLocallyRupert_of_nonneg (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³)) (H : Pairs e₁ e₂ n x y mu ta h) (hmt : mu ≤ ta)
    (ha : 0 ≤ ⟪x • e₁ + y • e₂, e₁⟫) (hb : 0 ≤ ⟪x • e₁ + y • e₂, e₂⟫) (hg : ⟪e₁, e₂⟫ ≤ 0) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  obtain ⟨K, h11⟩ : ∃ K, ⟪e₁, e₁⟫ = K := ⟨_, rfl⟩
  obtain ⟨L, h22⟩ : ∃ L, ⟪e₂, e₂⟫ = L := ⟨_, rfl⟩
  obtain ⟨g, h12⟩ : ∃ g, ⟪e₁, e₂⟫ = -g := ⟨-⟪e₁, e₂⟫, by ring⟩
  have h21 : ⟪e₂, e₁⟫ = -g := by rw [real_inner_comm, h12]
  have hG := H.gram_pos
  have hdn : ⟪x • e₁ + y • e₂, n⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, H.h1n, H.h2n]; ring
  have hd0 : x • e₁ + y • e₂ ≠ 0 := fun e => by
    obtain ⟨e1, e2⟩ := H.unique e
    exact H.ne.elim (fun h => h e1) fun h => h e2
  have hdd := real_inner_self_pos.2 hd0
  have eA : ⟪x • e₁ + y • e₂, e₁⟫ = x * K - y * g := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]; ring
  have eB : ⟪x • e₁ + y • e₂, e₂⟫ = y * L - x * g := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h12, h22]; ring
  have eD : ⟪x • e₁ + y • e₂, x • e₁ + y • e₂⟫ = x * (x * K - y * g) + y * (y * L - x * g) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, eA, eB]
  have eA' : ⟪e₁, x • e₁ + y • e₂⟫ = x * K - y * g := by rw [real_inner_comm, eA]
  have eB' : ⟪e₂, x • e₁ + y • e₂⟫ = y * L - x * g := by rw [real_inner_comm, eB]
  have hk := sub_pos.2 H.ta_lt
  have hj := sub_pos.2 H.mu_lt
  have hmu := H.mu_pos
  have hta := H.ta_pos
  have n1 : ⟪-e₁, n⟫ = 0 := by rw [inner_neg_left, H.h1n, neg_zero]
  have n2 : ⟪-e₂, n⟫ = 0 := by rw [inner_neg_left, H.h2n, neg_zero]
  rw [h11, h22, h12] at hG
  rw [h12] at hg
  rw [eA] at ha
  rw [eB] at hb
  rw [eD] at hdd
  -- `H1`
  rcases lt_or_ge ((x * K - y * g) * (h - mu)) ((y * L - x * g) * (h - ta)) with H1 | H1
  · exact (hasInwardMotion_horizontal (n := n) (c := x • e₁ + y • e₂) (p := e₂) (q := e₁) H.hn hdn H.h2n H.h1n (.inl rfl)
      (by rwa [eD]) (by rwa [eB']) (by rwa [eA']) hmu H.mu_lt hta H.ta_lt H.ne_snd
      (.inr (.inl ⟨hmt, by rwa [eA', eB']⟩)) rfl).isLocallyRupert
  have hS1 : solid e₁ e₂ n x y mu ta h = {h • n, x • e₁ + y • e₂, -(x • e₁ + y • e₂), e₁ + ta • n, -e₁ + ta • n,
      e₂ + mu • n, -e₂ + mu • n} := by
    ext z; simp only [solid, mem_insert, mem_singleton]; clear * -; tauto
  -- `H2`
  rcases lt_or_ge ((y * L - x * g) * ta)
    ((x * (x * K - y * g) + y * (y * L - x * g)) * (ta - mu) + (x * K - y * g) * mu) with H2 | H2
  · exact (hasInwardMotion_horizontal (n := n) (c := x • e₁ + y • e₂) (p := e₁) (q := e₂) H.hn hdn H.h1n H.h2n (.inl rfl)
      (by rwa [eD]) (by rwa [eA']) (by rwa [eB']) hta H.ta_lt hmu H.mu_lt H.ne_fst
      (.inl ⟨hmt, by rwa [eA', eB', eD]⟩) hS1).isLocallyRupert
  -- `m` and `t` over the axis
  rcases hb.eq_or_lt with b0 | hb
  · refine (hasInwardMotion_horizontal (n := n) (c := x • e₁ + y • e₂) (p := e₁) (q := e₂) H.hn hdn H.h1n H.h2n (.inl rfl)
      (by rwa [eD]) (by rwa [eA']) (by rw [eB', ← b0]) hta H.ta_lt hmu H.mu_lt H.ne_fst
      (.inr (.inr ?_)) hS1).isLocallyRupert
    rw [eB', eD, ← b0, zero_mul]; rw [← b0, mul_zero, add_zero] at hdd; rw [mul_zero, add_zero]; exact mul_pos hdd hj
  rcases ha.eq_or_lt with a0 | ha
  · rw [← a0] at H1
    linarith only [H1, mul_pos hb hk]
  -- `H3`
  have hKp : 0 < K := h11 ▸ real_inner_self_pos.2 (by rintro rfl; exact H.det (by simp [det3_expand]))
  have hLp : 0 < L := h22 ▸ real_inner_self_pos.2 (by rintro rfl; exact H.det (by simp [det3_expand]))
  rcases lt_or_ge (g * ta) ((x * K - y * g) * (ta - mu) + K * mu) with H3 | H3
  · refine (hasInwardMotion_horizontal (n := n) (c := x • e₁ + y • e₂) (p := e₁) (q := -e₂) H.hn hdn H.h1n n2 (.inr rfl)
      (by rwa [eA]) (by rw [h11]; exact hKp.le) (by rw [inner_neg_left, h21]; linarith) hta H.ta_lt hmu H.mu_lt H.ne_fst
      (.inl ⟨hmt, by rw [inner_neg_left, h21, neg_neg, eA, h11]; exact H3⟩) ?_).isLocallyRupert
    ext z; simp only [solid, mem_insert, mem_singleton, neg_neg]; clear * -; tauto
  -- `H4`
  rcases lt_or_ge (g * (h - mu)) (L * (h - ta)) with H4 | H4
  · refine (hasInwardMotion_horizontal (n := n) (c := x • e₁ + y • e₂) (p := e₂) (q := -e₁) H.hn hdn H.h2n n1 (.inr rfl)
      (by rwa [eB]) (by rw [h22]; exact hLp.le) (by rw [inner_neg_left, h12]; linarith) hmu H.mu_lt hta H.ta_lt H.ne_snd
      (.inr (.inl ⟨hmt, by rw [inner_neg_left, h12, neg_neg, h22]; exact H4⟩)) ?_).isLocallyRupert
    ext z; simp only [solid, mem_insert, mem_singleton, neg_neg]; clear * -; tauto
  exact H.isLocallyRupert_of_all hV hmt h11 h22 h12 ha hb H2 H3 H4

/-! ### The names of the pairs -/

theorem isLocallyRupert_aux (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³)) (H : Pairs e₁ e₂ n x y mu ta h) (hmt : mu ≤ ta)
    (ha : 0 ≤ ⟪x • e₁ + y • e₂, e₁⟫) (hb : 0 ≤ ⟪x • e₁ + y • e₂, e₂⟫) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  rcases le_or_gt ⟪e₁, e₂⟫ 0 with hg | hg
  · exact H.isLocallyRupert_of_nonneg hV hmt ha hb hg
  rcases ha.eq_or_lt with a0 | ha
  · rw [← solid_neg_fst] at hV ⊢
    refine H.neg_fst.isLocallyRupert_of_nonneg hV hmt ?_ ?_ ?_
    · rw [neg_smul_neg, inner_neg_right, ← a0, neg_zero]
    · rwa [neg_smul_neg]
    · rw [inner_neg_left]; linarith
  rcases hb.eq_or_lt with b0 | hb
  · rw [← solid_neg_snd] at hV ⊢
    refine H.neg_snd.isLocallyRupert_of_nonneg hV hmt ?_ ?_ ?_
    · rw [neg_smul_neg]; exact ha.le
    · rw [neg_smul_neg, inner_neg_right, ← b0, neg_zero]
    · rw [inner_neg_right]; linarith
  have c : ∀ z : ℝ³, ⟪z, n⟫ = 0 → ⟪n, z⟫ = 0 := fun z hz => by rw [real_inner_comm]; exact hz
  exact isLocallyRupert_of_acute H.hn (c _ (by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, H.h1n, H.h2n]; ring)) (c _ H.h2n) (c _ H.h1n) hb ha
    (by rw [real_inner_comm]; exact hg) H.mu_pos H.mu_lt H.ta_pos H.ta_lt rfl

theorem isLocallyRupert_of_le (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³)) (H : Pairs e₁ e₂ n x y mu ta h) (hmt : mu ≤ ta) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  have key : ∀ {e₁ e₂ : ℝ³} {x y : ℝ}, Pairs e₁ e₂ n x y mu ta h →
      ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³) → 0 ≤ ⟪x • e₁ + y • e₂, e₁⟫ →
      IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
    intro e₁ e₂ x y H hV ha
    rcases le_total 0 ⟪x • e₁ + y • e₂, e₂⟫ with hb | hb
    · exact H.isLocallyRupert_aux hV hmt ha hb
    · rw [← solid_neg_snd] at hV ⊢
      refine H.neg_snd.isLocallyRupert_aux hV hmt ?_ ?_
      · rwa [neg_smul_neg]
      · rw [neg_smul_neg, inner_neg_right]; linarith
  rcases le_total 0 ⟪x • e₁ + y • e₂, e₁⟫ with ha | ha
  · exact key H hV ha
  · rw [← solid_neg_fst] at hV ⊢
    refine key H.neg_fst hV ?_
    rw [neg_smul_neg, inner_neg_right]; linarith

/-- **Solids with a half-turn and three pairs.** -/
theorem isLocallyRupert (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³)) (H : Pairs e₁ e₂ n x y mu ta h) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  rcases le_total mu ta with hmt | hmt
  · exact H.isLocallyRupert_of_le hV hmt
  · rw [← solid_swap] at hV ⊢; exact H.swap.isLocallyRupert_of_le hV hmt

end Pairs

/-! ## From the faces to the coordinates -/

/-- The coordinates, if the axis points up. The three functionals belong to the faces `v a p`, `v a p'` and `d d' p`, where
`a = e₁ + ta n`, `p = e₂ + mu n`, `d = D`. -/
theorem pairs_of_functionals {D : ℝ³} (hn : ⟪n, n⟫ = 1) (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hDn : ⟪D, n⟫ = 0)
    (hD0 : D ≠ 0) (hh : 0 < h) (l₁ l₂ l₃ : ℝ³ →ₗ[ℝ] ℝ) (k₁ k₂ k₃ : ℝ)
    (a1 : h * l₁ n + k₁ = 0) (a2 : l₁ e₁ + ta * l₁ n + k₁ = 0) (a3 : l₁ e₂ + mu * l₁ n + k₁ = 0)
    (a4 : -l₁ e₁ + ta * l₁ n + k₁ < 0) (a5 : -l₁ e₂ + mu * l₁ n + k₁ < 0) (a6 : l₁ D + k₁ < 0) (a7 : -l₁ D + k₁ < 0)
    (b1 : h * l₂ n + k₂ = 0) (b2 : l₂ e₁ + ta * l₂ n + k₂ = 0) (b3 : -l₂ e₂ + mu * l₂ n + k₂ = 0)
    (b6 : l₂ D + k₂ < 0) (b7 : -l₂ D + k₂ < 0)
    (c1 : l₃ D + k₃ = 0) (c2 : -l₃ D + k₃ = 0) (c3 : h * l₃ n + k₃ < 0) (c4 : l₃ e₁ + ta * l₃ n + k₃ < 0)
    (c5 : -l₃ e₁ + ta * l₃ n + k₃ < 0) (c6 : l₃ e₂ + mu * l₃ n + k₃ = 0) (c7 : -l₃ e₂ + mu * l₃ n + k₃ < 0) :
    ∃ x y : ℝ, D = x • e₁ + y • e₂ ∧ Pairs e₁ e₂ n x y mu ta h := by
  have hL3 : l₃ n < 0 := by
    have : h * l₃ n < 0 := by linarith
    exact neg_of_mul_neg_right this hh.le
  have hta : 0 < ta := by by_contra hc; linarith only [c1, c2, c4, c5, mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (neg_pos.2 hL3).le]
  have hmu : 0 < mu := by by_contra hc; linarith only [c1, c2, c6, c7, mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (neg_pos.2 hL3).le]
  have hL1 : 0 < l₁ n := by
    have : 0 < h * l₁ n := by linarith
    exact pos_of_mul_pos_right this hh.le
  have hL2 : 0 < l₂ n := by
    have : 0 < h * l₂ n := by linarith
    exact pos_of_mul_pos_right this hh.le
  have hk : 0 < h - ta := by
    refine pos_of_mul_pos_left (?_ : 0 < (h - ta) * l₁ n) hL1.le; linarith
  have hj : 0 < h - mu := by
    refine pos_of_mul_pos_left (?_ : 0 < (h - mu) * l₁ n) hL1.le; linarith
  have hdet : Minimality.det3 e₁ e₂ n ≠ 0 := by
    apply Minimality.EdgeShadow.det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
    have e1 := congrArg (fun z => ⟪z, n⟫) hc
    simp only [inner_add_left, real_inner_smul_left, h1n, h2n, hn, inner_zero_left] at e1
    have c2 : c 2 = 0 := by linarith only [e1]
    have e2 := congrArg l₁ hc
    have e3 := congrArg l₂ hc
    simp only [map_add, map_smul, smul_eq_mul, map_zero, c2, zero_mul, add_zero] at e2 e3
    have f1 : (c 0 * (h - ta) + c 1 * (h - mu)) * l₁ n = 0 := by
      linear_combination e2 - c 0 * (a2 - a1) - c 1 * (a3 - a1)
    have f2 : (c 0 * (h - ta) - c 1 * (h - mu)) * l₂ n = 0 := by
      linear_combination e3 - c 0 * (b2 - b1) + c 1 * (b3 - b1)
    have g1 := (mul_eq_zero.1 f1).resolve_right hL1.ne'
    have g2 := (mul_eq_zero.1 f2).resolve_right hL2.ne'
    have i0 : c 0 = 0 := (mul_eq_zero.1 (by linarith only [g1, g2] : c 0 * (h - ta) = 0)).resolve_right hk.ne'
    have i1 : c 1 = 0 := (mul_eq_zero.1 (by linarith only [g1, g2] : c 1 * (h - mu) = 0)).resolve_right hj.ne'
    intro i; fin_cases i
    exacts [i0, i1, c2]
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, D = x • e₁ + y • e₂ := by
    have cr : Minimality.det3 e₁ e₂ n • D = Minimality.det3 D e₂ n • e₁ + Minimality.det3 e₁ D n • e₂ +
        Minimality.det3 e₁ e₂ D • n := by
      ext i
      fin_cases i <;> simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] <;> ring
    have e1 := congrArg (fun z => ⟪z, n⟫) cr
    simp only [inner_add_left, real_inner_smul_left, h1n, h2n, hn, hDn] at e1
    have e2 : Minimality.det3 e₁ e₂ D = 0 := by linarith only [e1]
    refine ⟨Minimality.det3 D e₂ n / Minimality.det3 e₁ e₂ n, Minimality.det3 e₁ D n / Minimality.det3 e₁ e₂ n, ?_⟩
    rw [e2, zero_smul, add_zero] at cr
    rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← cr, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  refine ⟨x, y, hxy, hn, h1n, h2n, hdet, hmu, sub_pos.1 hj, hta, sub_pos.1 hk, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    exact hD0 (by rw [hxy, hc.1, hc.2]; simp)
  · have d1 : l₁ D = (x * (h - ta) + y * (h - mu)) * l₁ n := by
      rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination x * (a2 - a1) + y * (a3 - a1)
    have d2 : l₂ D = (x * (h - ta) - y * (h - mu)) * l₂ n := by
      rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination x * (b2 - b1) - y * (b3 - b1)
    have f1 : x * (h - ta) + y * (h - mu) < h := lt_of_mul_lt_mul_right (by linarith) hL1.le
    have f2 : -(x * (h - ta) + y * (h - mu)) < h := lt_of_mul_lt_mul_right (by linarith) hL1.le
    have f3 : x * (h - ta) - y * (h - mu) < h := lt_of_mul_lt_mul_right (by linarith) hL2.le
    have f4 : -(x * (h - ta) - y * (h - mu)) < h := lt_of_mul_lt_mul_right (by linarith) hL2.le
    rcases abs_cases x with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases y with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;> linarith

/-- Every point of `V` is a vertex: Some affine function is zero there and negative at the other points. -/
def AllVertices (V : Finset ℝ³) : Prop := ∀ z ∈ V, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ z = 0 ∧ ∀ w ∈ V, w ≠ z → φ w < 0

theorem AllVertices.convexIndependent {V : Finset ℝ³} (h : AllVertices V) : ConvexIndependent ℝ ((↑) : V → ℝ³) := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨φ, h0, h1⟩ := h i i.2
  have : convexHull ℝ (((↑) : V → ℝ³) '' (s \ {i})) ⊆ φ ⁻¹' Set.Iio 0 := by
    refine convexHull_min ?_ ((convex_Iio 0).affine_preimage φ)
    rintro _ ⟨j, hj, rfl⟩
    exact h1 j j.2 fun e => hj.2 (Subtype.ext e)
  have := this hi
  rw [Set.mem_preimage, h0] at this
  exact lt_irrefl _ this

theorem AllVertices.image_add {V : Finset ℝ³} (h : AllVertices V) (o : ℝ³) : AllVertices (V.image fun z => o + z) := by
  intro z hz'
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
  obtain ⟨φ, h0, h1⟩ := h z hz
  refine ⟨φ.comp (AffineEquiv.constVAdd ℝ ℝ³ (-o)).toAffineMap, by simpa using h0, fun w hw' hne => ?_⟩
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hw'
  simpa using h1 w hw fun e => hne (by rw [e])

/-- The points `s` lie on a face: Some affine function is zero at these points and negative at the points `r`. -/
def Supp (s r : List ℝ³) : Prop := ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, (∀ z ∈ s, φ z = 0) ∧ ∀ z ∈ r, φ z < 0

/-- **Three faces and the half-turn** about the line through `c` in the direction `n`. -/
theorem isLocallyRupert_of_faces {c v a a' p p' d d' : ℝ³} (hn : ⟪n, n⟫ = 1)
    (hv : (2 : ℝ) • (c + ⟪n, v - c⟫ • n) - v = v) (ha : (2 : ℝ) • (c + ⟪n, a - c⟫ • n) - a = a')
    (hp : (2 : ℝ) • (c + ⟪n, p - c⟫ • n) - p = p') (hd : (2 : ℝ) • (c + ⟪n, d - c⟫ • n) - d = d') (hdd : d ≠ d')
    (F₁ : Supp [v, a, p] [a', p', d, d']) (F₂ : Supp [v, a, p'] [d, d'])
    (F₃ : Supp [d, d', p] [v, a, a', p']) (hV : AllVertices {v, a, a', p, p', d, d'}) :
    IsLocallyRupert {v, a, a', p, p', d, d'} := by
  classical
  obtain ⟨o, ho⟩ : ∃ o, o = c + ⟪n, d - c⟫ • n := ⟨_, rfl⟩
  -- heights and horizontal parts, relative to `o`
  have dec : ∀ z : ℝ³, ∃ t : ℝ, ∃ e : ℝ³, ⟪e, n⟫ = 0 ∧ z = o + (e + t • n) ∧
      (2 : ℝ) • (c + ⟪n, z - c⟫ • n) - z = o + (-e + t • n) := by
    intro z
    refine ⟨⟪n, z - c⟫ - ⟪n, d - c⟫, z - c - ⟪n, z - c⟫ • n, ?_, ?_, ?_⟩
    · rw [inner_sub_left, real_inner_smul_left, hn, mul_one, real_inner_comm, sub_self]
    · rw [ho]; module
    · rw [ho]; module
  obtain ⟨h, ev, v1, v2, v3⟩ := dec v
  obtain ⟨ta, e₁, t1, t2, t3⟩ := dec a
  obtain ⟨mu, e₂, m1, m2, m3⟩ := dec p
  have dD : d = o + (d - o) := by abel
  have dD' : d' = o + -(d - o) := by rw [← hd, ho]; module
  have dn : ⟪d - o, n⟫ = 0 := by
    rw [ho, show d - (c + ⟪n, d - c⟫ • n) = (d - c) - ⟪n, d - c⟫ • n by abel, inner_sub_left, real_inner_smul_left, hn,
      mul_one, real_inner_comm, sub_self]
  have d0 : d - o ≠ 0 := fun e => hdd (by rw [dD', e, neg_zero, add_zero]; exact sub_eq_zero.1 e)
  rw [ha] at t3
  rw [hp] at m3
  have v4 : v = o + h • n := by
    have e : ev = 0 := by
      have e1 : o + (ev + h • n) = o + (-ev + h • n) := by rw [← v2, ← v3, hv]
      have e2 : (2 : ℝ) • ev = 0 := by
        have := sub_eq_zero.2 e1
        rw [← this]; module
      exact (smul_eq_zero.1 e2).resolve_left two_ne_zero
    rw [e, zero_add] at v2; exact v2
  generalize d - o = D at dD dD' dn d0
  obtain ⟨φ₁, z1, w1⟩ := F₁
  obtain ⟨φ₂, z2, w2⟩ := F₂
  obtain ⟨φ₃, z3, w3⟩ := F₃
  have ex : ∀ (φ : ℝ³ →ᵃ[ℝ] ℝ) (z : ℝ³), φ (o + z) = φ.linear z + φ o := fun φ z => by
    have := φ.map_vadd o z
    rwa [vadd_eq_add, vadd_eq_add, add_comm z o] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z1 w1 z2 w2 z3 w3
  subst v4 t2 t3 m2 m3 dD dD'
  simp only [ex, map_add, map_neg, map_smul, smul_eq_mul] at z1 w1 z2 w2 z3 w3
  obtain ⟨i1, i2, i3⟩ := z1
  obtain ⟨i4, i5, i6, i7⟩ := w1
  obtain ⟨j1, j2, j3⟩ := z2
  obtain ⟨j6, j7⟩ := w2
  obtain ⟨k1, k2, k6⟩ := z3
  obtain ⟨k3, k4, k5, k7⟩ := w3
  have sol : ∀ {n : ℝ³} {x y mu ta h : ℝ}, D = x • e₁ + y • e₂ → Pairs e₁ e₂ n x y mu ta h →
      AllVertices {o + h • n, o + (e₁ + ta • n), o + (-e₁ + ta • n), o + (e₂ + mu • n), o + (-e₂ + mu • n), o + D,
        o + -D} → IsLocallyRupert {o + h • n, o + (e₁ + ta • n), o + (-e₁ + ta • n), o + (e₂ + mu • n), o + (-e₂ + mu • n), o + D,
        o + -D} := by
    intro n x y mu ta h e H hV
    refine isLocallyRupert_of_isLocallyRupert_image_add (-o) _ ?_
    have hV' := hV.image_add (-o)
    have eq : ({o + h • n, o + (e₁ + ta • n), o + (-e₁ + ta • n), o + (e₂ + mu • n), o + (-e₂ + mu • n), o + D,
        o + -D} : Finset ℝ³).image (fun z => -o + z) = solid e₁ e₂ n x y mu ta h := by
      ext z
      simp only [solid, image_insert, image_singleton, neg_add_cancel_left, ← e, mem_insert, mem_singleton]
      clear * -; tauto
    rw [eq] at hV' ⊢
    exact H.isLocallyRupert hV'.convexIndependent
  rcases lt_trichotomy h 0 with hh | hh | hh
  · -- the axis points down
    obtain ⟨x, y, e, H⟩ := pairs_of_functionals (e₁ := e₁) (e₂ := e₂) (n := -n) (h := -h) (ta := -ta) (mu := -mu) (D := D)
      (by rw [inner_neg_neg, hn]) (by rw [inner_neg_right, t1, neg_zero]) (by rw [inner_neg_right, m1, neg_zero])
      (by rw [inner_neg_right, dn, neg_zero]) d0 (by linarith) φ₁.linear φ₂.linear φ₃.linear (φ₁ o) (φ₂ o) (φ₃ o)
      (by simpa using i1) (by simpa using i2) (by simpa using i3) (by simpa using i4) (by simpa using i5) i6 i7
      (by simpa using j1) (by simpa using j2) (by simpa using j3) j6 j7
      k1 k2 (by simpa using k3) (by simpa using k4) (by simpa using k5) (by simpa using k6) (by simpa using k7)
    have := sol e H (by simpa only [neg_smul_neg] using hV)
    simpa only [neg_smul_neg] using this
  · rw [hh] at k3; linarith
  · obtain ⟨x, y, e, H⟩ := pairs_of_functionals (e₁ := e₁) (e₂ := e₂) (n := n) (h := h) (ta := ta) (mu := mu) (D := D)
      hn t1 m1 dn d0 hh φ₁.linear φ₂.linear φ₃.linear (φ₁ o) (φ₂ o) (φ₃ o)
      i1 i2 i3 i4 i5 i6 i7 j1 j2 j3 j6 j7 k1 k2 k3 k4 k5 k6 k7
    exact sol e H hV

end MinimalityExtra.HalfTurn
