module

public import MinimalityExtra.QuadrilateralTwoSides

@[expose] public section

/-!
# Lemma Q for generic solids

`LemmaQTwoDisjointFaces` is the special case of `TwoSidesOfAQuadrilateralShadowIsLocallyRupert` with a single vertex over each corner of the shadow.
-/

open scoped RealInnerProductSpace
open Finset Minimality

namespace MinimalityExtra

theorem q_det3_eq (a b c : ℝ³) : MinimalityExtra.det3 a b c = Minimality.det3 a b c := by
  rw [Minimality.det3_expand]; rfl

/-- The orientation as an affine function of the second point. -/
theorem exists_side (σ : ℝ) (p q u : ℝ³) : ∃ f : ℝ³ →ᵃ[ℝ] ℝ,
    (∀ v, f v = -(σ * Minimality.det3 (q - p) (v - p) u)) ∧ f.linear u = 0 := by
  have e : ∀ v, Minimality.det3 (q - p) (v - p) u = ⟪Minimality.cross u (q - p), v - p⟫ := fun v => by
    change _ = Minimality.det3 u (q - p) (v - p)
    simp only [Minimality.det3_expand]; ring
  refine ⟨(-σ) • ((innerₛₗ ℝ (Minimality.cross u (q - p))).toAffineMap -
    AffineMap.const ℝ ℝ³ ⟪Minimality.cross u (q - p), p⟫), fun v => ?_, ?_⟩
  · rw [e, inner_sub_right]; simp
  · have : ⟪Minimality.cross u (q - p), u⟫ = 0 := by
      change Minimality.det3 u (q - p) u = 0
      simp only [Minimality.det3_expand]; ring
    simp [this]

theorem lemmaQ_twoDisjointFaces : LemmaQTwoDisjointFaces := by
  classical
  intro V F₁ F₂ n₁ n₂ u h₁ h₂ σ a b c e hconv s₁ s₂ hdis _ _ hF₁ hF₂ _ _ u₁ u₂ ha hb hc he on₁ on₂ _ hq hin _ hs
  simp only [q_det3_eq] at hq hin
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hq
  obtain ⟨α, hα, αu⟩ := exists_side σ c a u
  obtain ⟨β, hβ, βu⟩ := exists_side σ b e u
  have face : ∀ (n : ℝ³) (r : ℝ), ⟪n, u⟫ = 0 → ∃ f : ℝ³ →ᵃ[ℝ] ℝ, (∀ v, f v = ⟪n, v⟫ - r) ∧ f.linear u = 0 := fun n r h =>
    ⟨(innerₛₗ ℝ n).toAffineMap - AffineMap.const ℝ ℝ³ r, fun v => by simp, by simp [h]⟩
  obtain ⟨φ, hφ, φu⟩ := face n₁ h₁ u₁
  obtain ⟨ψ, hψ, ψu⟩ := face n₂ h₂ u₂
  have φ0 : ∀ v ∈ V, φ v = 0 ↔ v ∈ F₁ := fun v hv => by rw [hφ, sub_eq_zero]; exact (hF₁ v hv).2
  have ψ0 : ∀ v ∈ V, ψ v = 0 ↔ v ∈ F₂ := fun v hv => by rw [hψ, sub_eq_zero]; exact (hF₂ v hv).2
  have deg : ∀ p q : ℝ³, Minimality.det3 (q - p) (p - p) u = 0 ∧ Minimality.det3 (q - p) (q - p) u = 0 := fun p q => by
    constructor <;> simp only [Minimality.det3_expand, PiLp.sub_apply] <;> ring
  have αa : α a = 0 := by rw [hα, (deg c a).2]; simp
  have αc : α c = 0 := by rw [hα, (deg c a).1]; simp
  have βb : β b = 0 := by rw [hβ, (deg b e).1]; simp
  have βe : β e = 0 := by rw [hβ, (deg b e).2]; simp
  have αb : α b < 0 := by rw [hα]; linarith
  have αe : α e < 0 := by rw [hα]; linarith
  have βa : β a < 0 := by rw [hβ]; linarith
  have βc : β c < 0 := by rw [hβ]; linarith
  have mid : ∀ (f : ℝ³ →ᵃ[ℝ] ℝ) (p q : ℝ³) (t s : ℝ), f.linear u = 0 →
      f (p + t • (q - p) + s • u) = (1 - t) * f p + t * f q := fun f p q t s hf => by
    have := EdgeShadow.linear_sub_eq f (p + t • (q - p) + s • u) p
    rw [show p + t • (q - p) + s • u - p = t • (q - p) + s • u by abel, map_add, map_smul, map_smul, hf,
      EdgeShadow.linear_sub_eq, smul_zero, smul_eq_mul] at this
    linarith
  have V₁ : ∀ v ∈ F₁, v = a ∨ v = b ∨ (α v < 0 ∧ β v < 0) := fun v hv => by
    by_cases h1 : v = a
    · exact .inl h1
    by_cases h2 : v = b
    · exact .inr (.inl h2)
    obtain ⟨t, s, t0, t1, rfl⟩ := on₁ v hv h1 h2
    rw [mid α _ _ _ _ αu, mid β _ _ _ _ βu, αa, βb]
    exact .inr (.inr ⟨by linarith [mul_neg_of_pos_of_neg t0 αb], by linarith [mul_neg_of_pos_of_neg (sub_pos.2 t1) βa]⟩)
  have V₂ : ∀ v ∈ F₂, v = c ∨ v = e ∨ (α v < 0 ∧ β v < 0) := fun v hv => by
    by_cases h1 : v = c
    · exact .inl h1
    by_cases h2 : v = e
    · exact .inr (.inl h2)
    obtain ⟨t, s, t0, t1, rfl⟩ := on₂ v hv h1 h2
    rw [mid α _ _ _ _ αu, mid β _ _ _ _ βu, αc, βe]
    exact .inr (.inr ⟨by linarith [mul_neg_of_pos_of_neg t0 αe], by linarith [mul_neg_of_pos_of_neg (sub_pos.2 t1) βc]⟩)
  have all : ∀ v ∈ V, (α v ≤ 0 ∧ β v ≤ 0) ∧ ¬ (α v = 0 ∧ β v = 0) ∧ (α v = 0 ∨ β v = 0 → v ∈ F₁ ∨ v ∈ F₂) := fun v hv => by
    by_cases h1 : v ∈ F₁
    · refine ⟨?_, ?_, fun _ => .inl h1⟩ <;> rcases V₁ v h1 with rfl | rfl | h
      exacts [⟨αa.le, βa.le⟩, ⟨αb.le, βb.le⟩, ⟨h.1.le, h.2.le⟩, fun h => βa.ne h.2, fun h => αb.ne h.1, fun k => h.1.ne k.1]
    by_cases h2 : v ∈ F₂
    · refine ⟨?_, ?_, fun _ => .inr h2⟩ <;> rcases V₂ v h2 with rfl | rfl | h
      exacts [⟨αc.le, βc.le⟩, ⟨αe.le, βe.le⟩, ⟨h.1.le, h.2.le⟩, fun h => βc.ne h.2, fun h => αe.ne h.1, fun k => h.1.ne k.1]
    obtain ⟨-, k2, -, k4⟩ := hin v hv h1 h2
    have l1 : α v < 0 := by rw [hα]; linarith
    have l2 : β v < 0 := by rw [hβ]; linarith
    exact ⟨⟨l1.le, l2.le⟩, fun h => l1.ne h.1, fun h => absurd h (by simp [l1.ne, l2.ne])⟩
  have hci : ConvexIndependent ℝ ((↑) : V → ℝ³) :=
    (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (V : Set ℝ³))).2 fun p hp => by
      simpa only [coe_erase] using hconv p hp
  have hd : ∀ v ∈ V, ¬ (φ v = 0 ∧ ψ v = 0) := fun v hv h =>
    disjoint_left.1 hdis ((φ0 v hv).1 h.1) ((ψ0 v hv).1 h.2)
  have hle : ∀ v ∈ V, φ v ≤ 0 ∧ ψ v ≤ 0 := fun v hv =>
    ⟨by rw [hφ]; linarith [(hF₁ v hv).1], by rw [hψ]; linarith [(hF₂ v hv).1]⟩
  have a0 := (φ0 a (s₁ ha)).2 ha
  have b0 := (φ0 b (s₁ hb)).2 hb
  have c0 := (ψ0 c (s₂ hc)).2 hc
  have e0 := (ψ0 e (s₂ he)).2 he
  have ends : ∀ x ∈ V, ∀ y ∈ V, φ x = 0 → ψ y = 0 → (α x = 0 ∧ α y = 0) ∨ (β x = 0 ∧ β y = 0) →
      (x = a ∧ y = c) ∨ (x = b ∧ y = e) := by
    intro x hx y hy h1 h2 h
    rcases V₁ x ((φ0 x hx).1 h1) with k | k | k <;> rcases V₂ y ((ψ0 y hy).1 h2) with k' | k' | k'
    · exact .inl ⟨k, k'⟩
    · subst k; subst k'; exact (h.elim (fun h => αe.ne h.2) fun h => βa.ne h.1).elim
    · exact (h.elim (fun h => k'.1.ne h.2) fun h => k'.2.ne h.2).elim
    · subst k; subst k'; exact (h.elim (fun h => αb.ne h.1) fun h => βc.ne h.2).elim
    · exact .inr ⟨k, k'⟩
    · exact (h.elim (fun h => k'.1.ne h.2) fun h => k'.2.ne h.2).elim
    all_goals exact (h.elim (fun h => k.1.ne h.1) fun h => k.2.ne h.1).elim
  have T := twoSidesOfAQuadrilateralShadowIsLocallyRupert
  have res : IsLocallyRupert V := by
    simp only [real_inner_comm _ u] at hs
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hs with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · refine T V φ ψ α β u hci φu ψu αu βu (fun v hv => ⟨(hle v hv).1, (hle v hv).2, (all v hv).1⟩)
        (fun v hv => ⟨hd v hv, (all v hv).2.1⟩)
        (fun v hv h => ((all v hv).2.2 h).imp (φ0 v hv).2 (ψ0 v hv).2)
        ⟨a, s₁ ha, a0, αa⟩ ⟨b, s₁ hb, b0, βb⟩ ⟨c, s₂ hc, c0, αc⟩ ⟨e, s₂ he, e0, βe⟩ fun x hx y hy h1 h2 h => ?_
      rcases ends x hx y hy h1 h2 h with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> linarith
    · refine T V ψ φ α β u hci ψu φu αu βu (fun v hv => ⟨(hle v hv).2, (hle v hv).1, (all v hv).1⟩)
        (fun v hv => ⟨fun h => hd v hv h.symm, (all v hv).2.1⟩)
        (fun v hv h => (((all v hv).2.2 h).imp (φ0 v hv).2 (ψ0 v hv).2).symm)
        ⟨c, s₂ hc, c0, αc⟩ ⟨e, s₂ he, e0, βe⟩ ⟨a, s₁ ha, a0, αa⟩ ⟨b, s₁ hb, b0, βb⟩ fun x hx y hy h1 h2 h => ?_
      rcases ends y hy x hx h2 h1 (h.imp And.symm And.symm) with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;> linarith
  exact res.isRupert

end MinimalityExtra
