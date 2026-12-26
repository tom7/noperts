module

public import MinimalityExtra
public import MinimalityExtra.LeverPentagon

/-!
# Two corners that become level on a path of views

Proofs of `TwoCornersBecomeLevelOnAPathOfViews` and `PentagonOrQuadrilateralOnAPathOfViews`. The heights are linear on the path. Just after the view where the two corners are level, the outline has one hill.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

theorem twoCornersBecomeLevelOnAPathOfViews : TwoCornersBecomeLevelOnAPathOfViews := by
  intro n x u₁ u₂ A B S hS h1 h2 H
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ³, w = fun t => (1 - t) • u₁ + t • u₂ := ⟨_, rfl⟩
  have hc : Continuous w := by rw [hw]; fun_prop
  have W : ∀ (v : ℝ³) (t : ℝ), ⟪v, w t⟫ = (1 - t) * ⟪v, u₁⟫ + t * ⟪v, u₂⟫ := fun v t => by rw [hw, inner_add_right, inner_smul_right, inner_smul_right]
  obtain ⟨D, hD⟩ : ∃ D, D = (⟪x A, u₁⟫ - ⟪x B, u₁⟫) + (⟪x B, u₂⟫ - ⟪x A, u₂⟫) := ⟨_, rfl⟩
  have D0 : 0 < D := by linarith
  -- the view where `A` and `B` are level
  obtain ⟨t₀, e0⟩ : ∃ t₀, t₀ * D = ⟪x A, u₁⟫ - ⟪x B, u₁⟫ := ⟨_, div_mul_cancel₀ _ D0.ne'⟩
  have t0 : 0 ≤ t₀ := nonneg_of_mul_nonneg_left (by linarith) D0
  have t1 : t₀ < 1 := lt_of_mul_lt_mul_right (by linarith) D0.le
  have level : ⟪x A, w t₀⟫ = ⟪x B, w t₀⟫ := by rw [W, W]; rw [hD] at e0; linarith
  have inj : Function.Injective w := fun s t hst => by
    have e1 := W (x A) s
    have e2 := W (x B) s
    rw [hst, W] at e1 e2
    have : (s - t) * D = 0 := by rw [hD]; linarith
    linarith [(mul_eq_zero.1 this).resolve_right D0.ne']
  have ev1 : ∀ᶠ t in 𝓝[>] t₀, t < 1 := (gt_mem_nhds t1).filter_mono nhdsWithin_le_nhds
  have ev2 : ∀ᶠ t in 𝓝[>] t₀, w t ∉ S := by
    have f : ((w ⁻¹' S) \ {t₀}).Finite := (hS.preimage inj.injOn).subset Set.sdiff_subset
    have f' : ((w ⁻¹' S) \ {t₀})ᶜ ∈ 𝓝 t₀ := f.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds f', self_mem_nhdsWithin] with t a b c
    exact a ⟨c, ne_of_gt b⟩
  have ev3 : ∀ᶠ t in 𝓝[>] t₀, ∀ v : Fin n, ⟪x v, u₁⟫ < ⟪x B, u₁⟫ ∧ ⟪x v, u₂⟫ < ⟪x B, u₂⟫ → ⟪x v, w t⟫ < ⟪x A, w t⟫ := by
    refine eventually_all.2 fun v => ?_
    by_cases hv : ⟪x v, u₁⟫ < ⟪x B, u₁⟫ ∧ ⟪x v, u₂⟫ < ⟪x B, u₂⟫
    · have : ⟪x v, w t₀⟫ < ⟪x A, w t₀⟫ := by
        rw [level, W, W]
        linarith [mul_pos (sub_pos.2 t1) (sub_pos.2 hv.1), mul_nonneg t0 (sub_pos.2 hv.2).le]
      have ev : ∀ᶠ t in 𝓝 t₀, ⟪x v, w t⟫ < ⟪x A, w t⟫ := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) this
      exact (ev.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hv
  obtain ⟨t, a1, a2, a3, a4⟩ := (ev1.and (ev2.and (ev3.and self_mem_nhdsWithin))).exists
  have a4 : t₀ < t := a4
  have tp : 0 < t := t0.trans_lt a4
  obtain ⟨k, c, p, hc, ho, hp⟩ := H (w t) ⟨1 - t, t, by linarith, tp, by ring, by rw [hw]⟩ a2
  refine LeverPentagon.locallyRupert_of_outline (Nat.le_add_left 2 k) hc ho p fun i i1 i2 => ?_
  obtain ⟨j, hj, h⟩ := hp i i1 i2
  have : ⟪x (c i), w t⟫ < ⟪x (c j), w t⟫ := by
    rcases h with ⟨hi, hj⟩ | ⟨b1, b2⟩ | ⟨hj, b⟩
    · rw [hi, hj, W, W]
      have := mul_pos (sub_pos.2 a4) D0
      rw [sub_mul, e0, hD] at this
      linarith
    · rw [W, W]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - t) (sub_nonneg.2 b1), mul_pos tp (sub_pos.2 b2)]
    · rw [hj]; exact a3 _ b
  rcases hj with rfl | rfl
  · exact .inl this
  · exact .inr this

theorem pentagonOrQuadrilateralOnAPathOfViews : PentagonOrQuadrilateralOnAPathOfViews := by
  intro n x u₁ u₂ c S hc hS ho h1 h2 h3 h4 h5 h6
  refine twoCornersBecomeLevelOnAPathOfViews n x u₁ u₂ (c 3) (c 4) S hS h1 h2 fun u hu hs => ?_
  rcases ho u hu hs with h | h
  · refine ⟨2, c, 0, hc, h, fun i i1 i2 => ?_⟩
    fin_cases i
    exacts [absurd rfl i1, absurd rfl i2, ⟨3, .inr rfl, .inr (.inr ⟨rfl, h5, h6⟩)⟩, ⟨4, .inr rfl, .inl ⟨rfl, rfl⟩⟩, ⟨0, .inr rfl, .inr (.inl ⟨h3, h4⟩)⟩]
  · refine ⟨1, ![c 0, c 2, c 3, c 4], 0, ?_, h, fun i i1 i2 => ?_⟩
    · have : (![c 0, c 2, c 3, c 4] : Fin 4 → Fin n) = c ∘ ![0, 2, 3, 4] := by ext i; fin_cases i <;> rfl
      rw [this]; exact hc.comp (by decide)
    · fin_cases i
      exacts [absurd rfl i1, absurd rfl i2, ⟨3, .inr rfl, .inl ⟨rfl, rfl⟩⟩, ⟨0, .inr rfl, .inr (.inl ⟨h3, h4⟩)⟩]

end MinimalityExtra
