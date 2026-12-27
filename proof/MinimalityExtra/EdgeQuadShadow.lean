module

public import MinimalityExtra
public import MinimalityExtra.AcuteCorner
public import MinimalityExtra.EdgeShadow

/-!
# A quadrilateral shadow along an edge

Look along an edge `pq` of a solid, and suppose that the shadow is a quadrilateral with the corners `p`, `a`, `c`,
`b`, where `p` and `q` have the same shadow. If the segment `ab` passes through the triangle `pqc`, the
solid is locally Rupert (`quadrilateralEdgeShadowIsLocallyRupert`).

After a small tilt either `p` or `q` is the corner, and we may choose. A rim with four corners has
two peaks only if one pair of opposite corners is above the other pair. Suppose that this happens for both choices. The
triangle is seen as the segment from `p` to `c`. At its crossing with `ab` its height is strictly between the lowest and
the highest height of `p`, `q`, `c`. So `a` and `b` are not both below all three, and not both above all three. What
remains is that `a`, `b` and `c` have the same height (`heights`).
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality

namespace Minimality.EdgeQuad

/-- One of the two choices gives a rim with one peak. The capital letters are the heights of the points. -/
theorem heights {P Q A B C s₁ s₂ w₁ w₂ w₃ : ℝ} (hPQ : P < Q) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw : w₁ + w₂ + w₃ = 1)
    (e : s₁ * A + s₂ * B = w₁ * P + w₂ * Q + w₃ * C) (hne : ¬ (A = C ∧ B = C)) :
    ((P < A ∨ P < B) ∧ (A < P ∨ B < P ∨ A < C ∨ B < C)) ∨
      ((A < Q ∨ B < Q) ∧ (Q < A ∨ Q < B ∨ C < A ∨ C < B)) := by
  -- `X` is the height of the crossing
  obtain ⟨X, hX⟩ : ∃ X, X = s₁ * A + s₂ * B := ⟨_, rfl⟩
  have le : ∀ M, A ≤ M → B ≤ M → X ≤ M := fun M h1 h2 => by
    have : M = s₁ * M + s₂ * M := by rw [← add_mul, hs, one_mul]
    linarith only [hX, this, mul_le_mul_of_nonneg_left h1 hs₁.le, mul_le_mul_of_nonneg_left h2 hs₂.le]
  have ge : ∀ M, M ≤ A → M ≤ B → M ≤ X := fun M h1 h2 => by
    have : M = s₁ * M + s₂ * M := by rw [← add_mul, hs, one_mul]
    linarith only [hX, this, mul_le_mul_of_nonneg_left h1 hs₁.le, mul_le_mul_of_nonneg_left h2 hs₂.le]
  have e' : w₁ * (P - X) + w₂ * (Q - X) + w₃ * (C - X) = 0 := by
    linear_combination -e - hX - X * hw
  by_contra hcon
  simp only [not_or, not_and_or, not_lt] at hcon
  obtain ⟨h1, h2⟩ := hcon
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2, b3, b4⟩
  · linarith
  · have x1 := le P a1 a2
    have x2 := le C b3 b4
    have := mul_nonneg hw₁.le (sub_nonneg.2 x1)
    have := mul_pos hw₂ (show 0 < Q - X by linarith)
    have := mul_nonneg hw₃.le (sub_nonneg.2 x2)
    linarith
  · have x1 := ge Q b1 b2
    have x2 := ge C a3 a4
    have := mul_pos hw₁ (show 0 < X - P by linarith)
    have := mul_nonneg hw₂.le (sub_nonneg.2 x1)
    have := mul_nonneg hw₃.le (sub_nonneg.2 x2)
    linarith
  · exact hne ⟨le_antisymm b3 a3, le_antisymm b4 a4⟩

/-- The rim `p a c b` with the corner `p`, for both orientations. -/
theorem hasInwardMotion_of_corner {V : Finset ℝ³} {p a b c u : ℝ³} (hp : p ∈ V) (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hD : det3 (a - p) (b - p) u ≠ 0) {l m g : ℝ}
    (e : c - p = l • (a - p) + m • (b - p) + g • u) (hl : 0 < l) (hm : 0 < m) (hlm : 1 < l + m)
    (hV : ∀ v ∈ V, v ≠ p → v ≠ a → v ≠ c → v ≠ b → AcuteCorner.Hidden p a c b u v)
    (h : (⟪p, u⟫ < ⟪a, u⟫ ∨ ⟪p, u⟫ < ⟪b, u⟫) ∧
      (⟪a, u⟫ < ⟪p, u⟫ ∨ ⟪b, u⟫ < ⟪p, u⟫ ∨ ⟪a, u⟫ < ⟪c, u⟫ ∨ ⟪b, u⟫ < ⟪c, u⟫)) : HasInwardMotion V := by
  rcases lt_or_gt_of_ne hD with hD | hD
  · refine AcuteCorner.hasInwardMotion_of_quad (a := m) (b := l) (g := g) hp hb hc ha ?_ ?_ hm hl (by linarith)
      (fun v hv v1 v2 v3 v4 => (hV v hv v1 v4 v3 v2).swap) (by tauto) (by clear * - h; tauto)
    · linarith [AcuteCorner.det3_swap (b - p) (a - p) u]
    · rw [e]; abel
  · exact AcuteCorner.hasInwardMotion_of_quad hp ha hc hb hD e hl hm hlm hV (by tauto) h.2

/-- A quadrilateral shadow along `pq`, with weights for the crossing of `ab` and the triangle `pqc`. -/
theorem hasInwardMotion_of_weights {V : Finset ℝ³} {p q a b c : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hD : det3 (a - p) (b - p) (q - p) ≠ 0) {s₁ s₂ w₁ w₂ w₃ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs : s₁ + s₂ = 1) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃)
    (hw : w₁ + w₂ + w₃ = 1) (e : s₁ • a + s₂ • b = w₁ • p + w₂ • q + w₃ • c)
    (hV : ∀ v ∈ V, v ≠ p → v ≠ q → v ≠ a → v ≠ b → v ≠ c →
      ∃ t : ℝ, v + t • (q - p) ∈ intrinsicInterior ℝ (convexHull ℝ {p, a, c, b}))
    (hne : ¬ (⟪a - c, q - p⟫ = 0 ∧ ⟪b - c, q - p⟫ = 0)) : HasInwardMotion V := by
  have hpq : 0 < ⟪q - p, q - p⟫ := real_inner_self_pos.2 fun h0 => hD (by rw [h0]; simp [det3])
  have hs1 : s₁ = 1 - s₂ := by linarith
  have hw1 : w₁ = 1 - w₂ - w₃ := by linarith
  have h3 : w₃ < 1 := by linarith
  have hl : 0 < s₁ / w₃ := by positivity
  have hm : 0 < s₂ / w₃ := by positivity
  have hlm : 1 < s₁ / w₃ + s₂ / w₃ := by rw [← add_div, hs]; exact (one_lt_div hw₃).2 h3
  have e₀ := congrArg (fun z => ⟪z, q - p⟫) e
  simp only [inner_add_left, real_inner_smul_left] at e₀
  rcases heights (P := ⟪p, q - p⟫) (Q := ⟪q, q - p⟫) (A := ⟪a, q - p⟫) (B := ⟪b, q - p⟫) (C := ⟪c, q - p⟫)
    (by rw [inner_sub_left] at hpq; linarith) hs₁ hs₂ hs hw₁ hw₂ hw₃ hw e₀
    (by simpa only [inner_sub_left, sub_eq_zero] using hne) with h | h
  · -- `p` is the corner
    refine hasInwardMotion_of_corner hp ha hb hc hD (g := -(w₂ / w₃)) ?_ hl hm hlm (fun v hv v1 v2 v3 v4 => ?_) h
    · have : w₃ • (c - p) = s₁ • (a - p) + s₂ • (b - p) - w₂ • (q - p) := by
        rw [hs1]; rw [hs1, hw1] at e
        linear_combination (norm := module) -e
      rw [← inv_smul_smul₀ hw₃.ne' (c - p), this]
      module
    · by_cases v5 : v = q
      · refine ⟨1, 0, 0, 0, -1, by simp, by simp, by simp, by simp, by simp, by rw [v5]; module, ?_⟩
        norm_num
      · obtain ⟨t, ht⟩ := hV v hv v1 v5 v2 v4 v3
        exact AcuteCorner.hidden_of_position (.inl ⟨t, ht⟩)
  · -- `q` is the corner
    have hD' : det3 (a - q) (b - q) (p - q) ≠ 0 := by
      have : det3 (a - q) (b - q) (p - q) = -det3 (a - p) (b - p) (q - p) := by
        simp only [det3_expand, PiLp.sub_apply]; ring
      rw [this]; exact neg_ne_zero.2 hD
    have hn : ∀ y : ℝ³, ⟪y, p - q⟫ = -⟪y, q - p⟫ := fun y => by rw [← inner_neg_right, neg_sub]
    refine hasInwardMotion_of_corner hq ha hb hc hD' (g := -(w₁ / w₃)) ?_ hl hm hlm (fun v hv v1 v2 v3 v4 => ?_)
      (by simpa only [hn, neg_lt_neg_iff] using h)
    · have : w₃ • (c - q) = s₁ • (a - q) + s₂ • (b - q) - w₁ • (p - q) := by
        rw [hs1, hw1]; rw [hs1, hw1] at e
        linear_combination (norm := module) -e
      rw [← inv_smul_smul₀ hw₃.ne' (c - q), this]
      module
    · by_cases v5 : v = p
      · refine ⟨1, 0, 0, 0, -1, by simp, by simp, by simp, by simp, by simp, by rw [v5]; module, ?_⟩
        norm_num
      · obtain ⟨t, ht⟩ := hV v hv v5 v1 v2 v4 v3
        obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e1⟩ := AcuteCorner.pos_weights4 ht
        exact ⟨m₀, m₁, m₂, m₃, -(t + m₀), h0.le, h1.le, h2.le, h3.le, hm,
          by linear_combination (norm := module) e1, .inl h2, .inl h0, .inl h0, .inl h1⟩

end Minimality.EdgeQuad

namespace MinimalityExtra

theorem quadrilateralEdgeShadowIsLocallyRupert : QuadrilateralEdgeShadowIsLocallyRupert := by
  intro V p q a b c hp hq ha hb hc hi ⟨y, ⟨s₁, s₂, hs₁, hs₂, hs, hy⟩, hy'⟩ hV hne
  rw [show ({p, q, c} : Set ℝ³) = {p, q, c, c} by simp] at hy'
  obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e⟩ := Minimality.AcuteCorner.pos_weights4 hy'
  exact (Minimality.EdgeQuad.hasInwardMotion_of_weights hp hq ha hb hc
    (Minimality.AcuteCorner.det3_ne_zero_of_affineIndependent hi) hs₁ hs₂ hs h0 h1 (add_pos h2 h3)
    (by linarith) (by rw [hy, e]; module) hV hne).isLocallyRupert

/-- **A tetrahedron with three caps, seen along an edge of the base.** Let `0123` be the tetrahedron, with the
caps `4` on `012`, `5` on `023` and `6` on `013`, so that `123` is a face of the solid. Look along `12`. If `5`
and `6` project into the interior of the shadow, and `0`, `3`, `4` do not all have the same height, then the solid is
locally Rupert. The shadow has the corners `1`, `4`, `0`, `3`. The cap `4` is beyond the face `012` only, so the
segment from `4` to `3` passes through this triangle.

Only four of the ten faces are used. -/
theorem isLocallyRupert_of_tricapped_edgeView (x : Fin 7 → ℝ³)
    (hf : ∀ f ∈ ([{0, 1, 4}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4}] : List (Finset (Fin 7))),
      ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0))
    (h5 : ∃ t : ℝ, x 5 + t • (x 2 - x 1) ∈ intrinsicInterior ℝ (convexHull ℝ {x 1, x 4, x 0, x 3}))
    (h6 : ∃ t : ℝ, x 6 + t • (x 2 - x 1) ∈ intrinsicInterior ℝ (convexHull ℝ {x 1, x 4, x 0, x 3}))
    (hne : ¬ (⟪x 4 - x 0, x 2 - x 1⟫ = 0 ∧ ⟪x 3 - x 0, x 2 - x 1⟫ = 0)) :
    IsLocallyRupert (univ.image x) := by
  obtain ⟨φ, hφ⟩ := hf {0, 1, 4} (by simp)
  obtain ⟨χ, hχ⟩ := hf {0, 2, 4} (by simp)
  obtain ⟨ψ, hψ⟩ := hf {1, 2, 3} (by simp)
  obtain ⟨ρ, hρ⟩ := hf {1, 2, 4} (by simp)
  have lin : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ) (y : ℝ³), f y = f.linear y + f 0 := fun f y => by
    simpa using f.map_vadd 0 y
  have comb : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ) (a b c d : ℝ), a * f (x 1) + b * f (x 4) + c * f (x 3) + d * f (x 2) =
      f.linear (a • x 1 + b • x 4 + c • x 3 + d • x 2) + (a + b + c + d) * f 0 := fun f a b c d => by
    rw [lin f (x 1), lin f (x 4), lin f (x 3), lin f (x 2)]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  have f1 := (hφ 1).1 (by simp)
  have f4 := (hφ 4).1 (by simp)
  have f0 := (hφ 0).1 (by simp)
  have f2 := (hφ 2).2 (by decide)
  have f3 := (hφ 3).2 (by decide)
  have g0 := (hχ 0).1 (by simp)
  have g2 := (hχ 2).1 (by simp)
  have g4 := (hχ 4).1 (by simp)
  have g1 := (hχ 1).2 (by decide)
  have g3 := (hχ 3).2 (by decide)
  have k1 := (hψ 1).1 (by simp)
  have k2 := (hψ 2).1 (by simp)
  have k3 := (hψ 3).1 (by simp)
  have k0 := (hψ 0).2 (by decide)
  have k4 := (hψ 4).2 (by decide)
  have r1 := (hρ 1).1 (by simp)
  have r2 := (hρ 2).1 (by simp)
  have r4 := (hρ 4).1 (by simp)
  have r0 := (hρ 0).2 (by decide)
  have r3 := (hρ 3).2 (by decide)
  have hi : AffineIndependent ℝ ![x 1, x 4, x 3, x 2] := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hw'
    rw [univ.weightedVSub_eq_linear_combination hw] at hw'
    simp only [Fin.sum_univ_four, Matrix.cons_val] at hw hw'
    have c1 := comb φ (w 0) (w 1) (w 2) (w 3)
    have c2 := comb χ (w 0) (w 1) (w 2) (w 3)
    have c3 := comb ρ (w 0) (w 1) (w 2) (w 3)
    rw [hw, hw', map_zero] at c1 c2 c3
    simp only [f1, f4, g2, g4, r1, r2, r4, mul_zero, zero_mul, add_zero, zero_add] at c1 c2 c3
    have w2 : w 2 = 0 := (mul_eq_zero.1 c3).resolve_right r3.ne
    rw [w2, zero_mul, zero_add] at c1
    rw [w2, zero_mul, add_zero] at c2
    have w3 : w 3 = 0 := (mul_eq_zero.1 c1).resolve_right f2.ne
    have w0 : w 0 = 0 := (mul_eq_zero.1 c2).resolve_right g1.ne
    have w1 : w 1 = 0 := by linarith only [hw, w2, w3, w0]
    intro i; fin_cases i <;> assumption
  have hD := Minimality.AcuteCorner.det3_ne_zero_of_affineIndependent hi
  obtain ⟨α, β, γ, e⟩ := Minimality.EdgeShadow.exists_coords hD (x 0 - x 1)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - α - β - γ := ⟨_, rfl⟩
  have e0 : x 0 = δ • x 1 + α • x 4 + β • x 3 + γ • x 2 := by
    rw [hδ]; linear_combination (norm := module) e
  have val : ∀ f : ℝ³ →ᵃ[ℝ] ℝ, f (x 0) = δ * f (x 1) + α * f (x 4) + β * f (x 3) + γ * f (x 2) := fun f => by
    rw [comb, ← e0, lin f (x 0), hδ]; ring
  have v1 := val φ
  have v2 := val χ
  have v3 := val ψ
  have v4 := val ρ
  simp only [f0, f1, f4, g0, g2, g4, k1, k2, k3, r1, r2, r4, mul_zero, add_zero, zero_add] at v1 v2 v3 v4
  have hα : 0 < α := by by_contra h; linarith only [k0, v3, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) k4.le]
  have hβ : 0 < β := by by_contra h; linarith only [r0, v4, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) r3.le]
  have hβf := mul_neg_of_pos_of_neg hβ f3
  have hβg := mul_neg_of_pos_of_neg hβ g3
  have hγ : γ < 0 := by by_contra h; linarith only [v1, hβf, mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) f2.le]
  have hδ0 : δ < 0 := by by_contra h; linarith only [v2, hβg, mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h) g1.le]
  have hs : 0 < α + β := by linarith
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  refine (Minimality.EdgeQuad.hasInwardMotion_of_weights (mem 1) (mem 2) (mem 4) (mem 3) (mem 0) hD
    (s₁ := α / (α + β)) (s₂ := β / (α + β)) (w₁ := -δ / (α + β)) (w₂ := -γ / (α + β)) (w₃ := 1 / (α + β))
    (by positivity) (by positivity) (by field_simp) (div_pos (by linarith) hs) (div_pos (by linarith) hs)
    (by positivity) (by field_simp; linarith) ?_ ?_ hne).isLocallyRupert
  · rw [e0]; module
  · intro v hv n1 n2 n4 n3 n0
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    fin_cases i
    exacts [absurd rfl n0, absurd rfl n1, absurd rfl n2, absurd rfl n3, absurd rfl n4, h5, h6]

end MinimalityExtra

end
