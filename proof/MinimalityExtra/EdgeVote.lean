module

public import MinimalityExtra
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.EdgeQuadShadow
public import MinimalityExtra.OnlyLocal

/-!
# An edge decides where the angles of its two faces are

Look along an edge `pq` of a solid that is not locally Rupert, and suppose that the shadow is a quadrilateral `p`, `a`, `c`, `b`. The positions
of the points (not the lengths and angles) decide which of three cases holds: both triangles `pqa`, `pqb` have a right or obtuse angle at `p`, or both at
`q`, or both have acute angles at `p` and `q` (`edgeWithAQuadrilateralShadowOfANopert`). In the last case `a`, `b`, `c` have the same height, and
four more inequalities follow (`EdgeVote.rows_of_level`).

A triangle has at most one angle of at least 90 degrees, so two edges of a triangle cannot disagree (`twoEdgesThatDisagreeAreLocallyRupert`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Filter Topology

namespace Minimality.EdgeVote

open MinimalityExtra Minimality.EdgeQuad

/-- If the segment `ab` passes through the triangle `pqc` and the three heights are equal, one wrong inequality gives an inward motion. The corner that is kept is `p`. -/
theorem hasInwardMotion_of_row {V : Finset ℝ³} {p q a b c : ℝ³} (hp : p ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hD : det3 (a - p) (b - p) (q - p) ≠ 0) {l n g : ℝ} (e : c - p = l • (a - p) + n • (b - p) + g • (q - p))
    (hl : 0 < l) (hn : 0 < n) (hln : 1 < l + n)
    (hV : ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c →
      ∃ s : ℝ, v + s • (q - p) ∈ intrinsicInterior ℝ (convexHull ℝ {p, a, c, b}))
    (hpa : 0 < ⟪a - p, q - p⟫) (h1 : ⟪a - c, q - p⟫ = 0) (h2 : ⟪b - c, q - p⟫ = 0) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h : ⟪s₁ • (a - p) + s₂ • (b - p), c - a⟫ < 0 ∨ ⟪s₁ • (a - p) + s₂ • (b - p), c - b⟫ < 0) : HasInwardMotion V := by
  set w := s₁ • (a - p) + s₂ • (b - p) with hw
  have small : ∀ x y : ℝ, 0 < x → ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < x + ε * y := fun x y hx => by
    have : Tendsto (fun ε : ℝ => x + ε * y) (𝓝 0) (𝓝 (x + 0 * y)) := Continuous.tendsto (by fun_prop) 0
    exact (this.mono_left nhdsWithin_le_nhds).eventually_const_lt (by simpa using hx)
  have hid : ∀ v ∈ V, ∀ᶠ ε : ℝ in 𝓝[>] 0, v ≠ p → v ≠ a → v ≠ c → v ≠ b →
      AcuteCorner.Hidden p a c b (q - p - ε • w) v := by
    intro v hv
    by_cases hq : v = q
    · filter_upwards [small 1 (-(s₁ + s₂)) one_pos, self_mem_nhdsWithin] with ε h1 h0 _ _ _ _
      have h0 : 0 < ε := h0
      exact ⟨1 + ε * -(s₁ + s₂), ε * s₁, 0, ε * s₂, -1, h1.le, by positivity, le_rfl, by positivity, by ring,
        by rw [hq, hw]; module, .inr (.inr (by norm_num)), .inl h1, .inl h1, .inr (.inr (by norm_num))⟩
    by_cases hd : v = p ∨ v = a ∨ v = b ∨ v = c
    · exact .of_forall fun ε a1 a2 a3 a4 => by tauto
    push Not at hd
    obtain ⟨s, hs⟩ := hV v hv hd.1 hq hd.2.1 hd.2.2.1 hd.2.2.2
    obtain ⟨m₀, m₁, m₂, m₃, k0, k1, k2, k3, hm, e1⟩ := AcuteCorner.pos_weights4 hs
    filter_upwards [small m₀ (s * (s₁ + s₂)) k0, small m₁ (-(s * s₁)) k1, small m₃ (-(s * s₂)) k3] with ε j0 j1 j3 _ _ _ _
    exact ⟨_, _, m₂, _, s, j0.le, j1.le, k2.le, j3.le, by linear_combination hm,
      by rw [hw]; linear_combination (norm := module) e1, .inl k2, .inl j0, .inl j0, .inl j1⟩
  obtain ⟨ε, hε, k1, k2, k3, k4, k5⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    ((small l (g * s₁) hl).and ((small n (g * s₂) hn).and ((small (l + n - 1) (g * (s₁ + s₂)) (by linarith)).and
      ((small ⟪a - p, q - p⟫ (-⟪a - p, w⟫) hpa).and ((Finset.eventually_all V).2 hid)))))).exists
  refine hasInwardMotion_of_corner (u := q - p - ε • w) hp ha hb hc ?_ (l := l + ε * (g * s₁)) (m := n + ε * (g * s₂)) (g := g)
    (by rw [e, hw]; module) k1 k2 (by linarith) k5 ⟨.inl ?_, ?_⟩
  · have : det3 (a - p) (b - p) (q - p - ε • w) = det3 (a - p) (b - p) (q - p) := by
      rw [hw]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rwa [this]
  · rw [← sub_pos, ← inner_sub_left, inner_sub_right, inner_smul_right]; linear_combination k4
  · have key : ∀ x : ℝ³, ⟪x - c, q - p⟫ = 0 → ⟪w, c - x⟫ < 0 → ⟪x, q - p - ε • w⟫ < ⟪c, q - p - ε • w⟫ := fun x h0 h => by
      have h3 : ⟪c - x, q - p⟫ = 0 := by rw [← neg_sub, inner_neg_left, h0, neg_zero]
      rw [← sub_pos, ← inner_sub_left, inner_sub_right, inner_smul_right, h3, real_inner_comm w]
      linarith only [mul_pos hε (neg_pos.2 h)]
    exact h.elim (fun h => .inr (.inr (.inl (key a h1 h)))) fun h => .inr (.inr (.inr (key b h2 h)))

/-- The four inequalities. -/
theorem rows_of_level {V : Finset ℝ³} {p q a b c : ℝ³} (hp : p ∈ V) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hD : det3 (a - p) (b - p) (q - p) ≠ 0) {l n g : ℝ} (e : c - p = l • (a - p) + n • (b - p) + g • (q - p))
    (hl : 0 < l) (hn : 0 < n) (hln : 1 < l + n)
    (hV : ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c →
      ∃ s : ℝ, v + s • (q - p) ∈ intrinsicInterior ℝ (convexHull ℝ {p, a, c, b}))
    (hpa : 0 < ⟪a - p, q - p⟫) (h1 : ⟪a - c, q - p⟫ = 0) (h2 : ⟪b - c, q - p⟫ = 0) (hR : ¬ HasInwardMotion V) :
    ⟪p - a, c - a⟫ ≤ 0 ∧ ⟪p - b, c - b⟫ ≤ 0 ∧ ⟪p - b, c - a⟫ ≤ 0 ∧ ⟪p - a, c - b⟫ ≤ 0 := by
  have H : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → 0 ≤ s₁ * ⟪a - p, c - a⟫ + s₂ * ⟪b - p, c - a⟫ ∧
      0 ≤ s₁ * ⟪a - p, c - b⟫ + s₂ * ⟪b - p, c - b⟫ := fun s₁ s₂ h₁ h₂ => by
    by_contra hcon
    refine hR (hasInwardMotion_of_row hp ha hb hc hD e hl hn hln hV hpa h1 h2 h₁ h₂ ?_)
    simp only [inner_add_left, real_inner_smul_left]
    rwa [not_and_or, not_le, not_le] at hcon
  have lim : ∀ x y : ℝ, (∀ s : ℝ, 0 < s → 0 ≤ x + s * y) → 0 ≤ x := fun x y h => by
    have : Tendsto (fun ε : ℝ => x + ε * y) (𝓝[>] 0) (𝓝 (x + 0 * y)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto this (by filter_upwards [self_mem_nhdsWithin] with s hs using h s hs)
    simpa using this
  have neg : ∀ x y : ℝ³, ⟪p - x, y⟫ = -⟪x - p, y⟫ := fun x y => by rw [← inner_neg_left, neg_sub]
  simp only [neg, neg_nonpos]
  exact ⟨lim _ _ fun s hs => by simpa using (H 1 s one_pos hs).1, lim _ _ fun s hs => by simpa [add_comm] using (H s 1 hs one_pos).2,
    lim _ _ fun s hs => by simpa [add_comm] using (H s 1 hs one_pos).1, lim _ _ fun s hs => by simpa using (H 1 s one_pos hs).2⟩

end Minimality.EdgeVote

namespace MinimalityExtra

open Minimality.EdgeVote

theorem edgeWithAQuadrilateralShadowOfANopert : EdgeWithAQuadrilateralShadowOfANopert := by
  rintro V p q a b c m t ⟨⟨hp, hq, ha, hb, hc⟩, hi, hm, hm1, hy, hV⟩ hR
  have hD := Minimality.AcuteCorner.det3_ne_zero_of_affineIndependent hi
  have flip : ∀ x : ℝ³, ⟪x, p - q⟫ = -⟪x, q - p⟫ := fun x => by rw [← inner_neg_right, neg_sub]
  have pq : 0 < ⟪q - p, q - p⟫ := real_inner_self_pos.2 fun h => hD (by rw [h]; simp [Minimality.det3])
  refine ⟨fun ht => ?_, fun ht => ?_, fun h0 h1 => ?_⟩
  · have := mt (quadrilateralCornerIsLocallyRupert V p q a c b hp ha hc hb hi
      ⟨(1 - m) • p + m • c, ⟨1 - m, m, by linarith, hm, by ring, rfl⟩, -t, by linarith, by rwa [neg_smul, sub_neg_eq_add]⟩ ?_) hR
    · simp only [min_lt_iff, lt_max_iff, not_or, not_lt] at this
      simp only [inner_sub_left a, inner_sub_left b, sub_nonpos]
      tauto
    · intro v hv v1 v2 v3 v4
      by_cases v5 : v = q
      · exact .inr (.inl ⟨1, one_pos, .inl (.inl (by rw [v5]; simp))⟩)
      · exact .inl (hV v hv v1 v5 v2 v4 v3)
  · have hi' : AffineIndependent ℝ ![q, a, b, p] := by
      have := hi.comp_embedding (Equiv.swap (0 : Fin 4) 3).toEmbedding
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := mt (quadrilateralCornerIsLocallyRupert V q p a c b hq ha hc hb hi'
      ⟨(1 - m) • q + m • c, ⟨1 - m, m, by linarith, hm, by ring, rfl⟩, t - (1 - m), by linarith, by
        convert hy using 1; module⟩ ?_) hR
    · simp only [min_lt_iff, lt_max_iff, not_or, not_lt, flip, neg_le_neg_iff] at this
      simp only [flip, inner_sub_left a, inner_sub_left b, sub_nonneg, neg_nonpos]
      tauto
    · intro v hv v1 v2 v3 v4
      by_cases v5 : v = p
      · exact .inr (.inl ⟨1, one_pos, .inl (.inl (by rw [v5]; simp))⟩)
      · obtain ⟨s, hs⟩ := hV v hv v5 v1 v2 v4 v3
        obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e⟩ := Minimality.AcuteCorner.pos_weights4 hs
        refine .inl ⟨-(s + m₀), ?_⟩
        have := MinimalityExtra.mem_intrinsicInterior_four (c := q) (p := a) (q := c) (r := b) h0 h1 h2 h3 hm
        convert this using 1
        linear_combination (norm := module) e
  · obtain ⟨s₁, s₂, hs₁, hs₂, hs, e⟩ := hy
    have lev : ⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0 := by
      by_contra hne
      refine hR (Minimality.EdgeQuad.hasInwardMotion_of_weights hp hq ha hb hc hD hs₁ hs₂ hs
        (w₁ := 1 - m - t) (w₂ := t) (w₃ := m) (by linarith) h0 hm (by ring) (by rw [e]; module) hV hne).isLocallyRupert
    have ea : ⟪a - p, q - p⟫ = ⟪c - p, q - p⟫ := by linarith [lev.1, inner_sub_left (𝕜 := ℝ) a c (q - p), inner_sub_left (𝕜 := ℝ) a p (q - p), inner_sub_left (𝕜 := ℝ) c p (q - p)]
    have eb : ⟪b - p, q - p⟫ = ⟪c - p, q - p⟫ := by linarith [lev.2, inner_sub_left (𝕜 := ℝ) b c (q - p), inner_sub_left (𝕜 := ℝ) b p (q - p), inner_sub_left (𝕜 := ℝ) c p (q - p)]
    have e' : s₁ • (a - p) + s₂ • (b - p) = m • (c - p) + t • (q - p) := by
      have : s₁ = 1 - s₂ := by linarith
      rw [this] at e ⊢
      linear_combination (norm := module) e
    have e₁ := congrArg (fun z => ⟪z, q - p⟫) e'
    simp only [inner_add_left, real_inner_smul_left, ea, eb] at e₁
    have e₂ : (1 - m) * ⟪c - p, q - p⟫ = t * ⟪q - p, q - p⟫ := by linear_combination e₁ - ⟪c - p, q - p⟫ * hs
    have pc : 0 < ⟪c - p, q - p⟫ := (mul_pos_iff_of_pos_left (show 0 < 1 - m by linarith)).1 (by rw [e₂]; positivity)
    have cq : ⟪c - p, q - p⟫ < ⟪q - p, q - p⟫ := by nlinarith only [hm1, pq, h1, e₂]
    have aq : ∀ x : ℝ³, ⟪x - q, p - q⟫ = ⟪q - p, q - p⟫ - ⟪x - p, q - p⟫ := fun x => by
      rw [flip, ← inner_sub_left, ← inner_neg_left]; congr 1; abel
    refine ⟨⟨by rwa [ea], by rwa [eb], by rw [aq, ea]; linarith, by rw [aq, eb]; linarith⟩, lev, ?_⟩
    refine rows_of_level hp ha hb hc hD (l := s₁ / m) (n := s₂ / m) (g := -(t / m)) ?_ (by positivity) (by positivity)
      (by rw [← add_div, hs]; exact (one_lt_div hm).2 hm1) hV (by rwa [ea]) lev.1 lev.2 fun h => hR h.isLocallyRupert
    have : m • (c - p) = s₁ • (a - p) + s₂ • (b - p) - t • (q - p) := by rw [e']; abel
    rw [← inv_smul_smul₀ hm.ne' (c - p), this]
    module

theorem twoEdgesThatDisagreeAreLocallyRupert : TwoEdgesThatDisagreeAreLocallyRupert := by
  intro V p q r b c b' c' m t m' t' h ht h'
  by_contra hR
  have h1 := ((edgeWithAQuadrilateralShadowOfANopert V p q r b c m t h hR).1 ht).1
  have hne : ∀ {x y z w : ℝ³}, AffineIndependent ℝ ![x, y, z, w] → 0 < ⟪w - x, w - x⟫ := fun hi =>
    real_inner_self_pos.2 fun h0 => Minimality.AcuteCorner.det3_ne_zero_of_affineIndependent hi (by rw [h0]; simp [Minimality.det3])
  have hpq := hne h.2.1
  rcases h' with ⟨h', ht'⟩ | ⟨h', ht'⟩
  · obtain ⟨A, B, -⟩ := edgeWithAQuadrilateralShadowOfANopert V q r p b' c' m' t' h' hR
    rcases ht' with ht' | ht'
    · have h2 := (A ht').1
      have : ⟪r - p, q - p⟫ + ⟪p - q, r - q⟫ = ⟪q - p, q - p⟫ := by simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
      linarith
    · have h2 := (B ht').1
      have h3 := hne h'.2.1
      have h4 : ⟪r - p, q - p⟫ + ⟪p - r, q - r⟫ = ⟪r - p, r - p⟫ := by simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
      have h5 : ⟪r - p, r - p⟫ ≤ 0 := by linarith
      have h6 := inner_self_eq_zero.1 (le_antisymm h5 real_inner_self_nonneg)
      rw [sub_eq_zero] at h6
      have h7 := h.2.1.injective.ne (show (0 : Fin 4) ≠ 1 by decide)
      exact h7 (by simpa using h6.symm)
  · obtain ⟨-, B, C⟩ := edgeWithAQuadrilateralShadowOfANopert V p r q b' c' m' t' h' hR
    rcases lt_or_ge t' (1 - m') with h2 | h2
    · have := (C ht' h2).1.1
      rw [real_inner_comm] at this; linarith
    · have h3 := (B h2).1
      have h4 : ⟪r - p, q - p⟫ + ⟪q - r, p - r⟫ = ⟪r - p, r - p⟫ := by simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
      linarith [hne h'.2.1]

end MinimalityExtra
