module

public import MinimalityExtra
public import MinimalityExtra.LevelLine
public import MinimalityExtra.LinearDepth

/-!
# Two disjoint faces that contain all vertices

All vertices lie in two half-planes with a common boundary line. The first half-plane has the points `o + r • e + h • z`, the second one the
points `o + r • f + h • z`, with `r > 0`.

* `levelSlopesForTwoFacesIsLocallyRupert`: Views close to the direction `e + a z` in the first plane, along which the shadow of the
  first face covers the second one from end to end. The lower end of the first face and the side at its higher end give a level line (`core`).
* `unimodalOutlineForTwoFacesIsLocallyRupert`: Views close to `e + a z` that are unimodal (`unimodalOutline`).
* `twoDisjointFacesThatContainAllVerticesIsLocallyRupert`: At the slope where both faces have the same upper end, one of the two applies.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace CoveringPair

local macro "coords" : tactic => `(tactic| (
  simp only [det3, cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

theorem det_neg (p q u : ℝ³) : det3 p q (-u) = -det3 p q u := by coords
theorem det_swap (a b c u : ℝ³) : det3 (a - b) (c - b) u = -det3 (b - a) (c - b) u := by coords
theorem det_self (p u : ℝ³) : det3 p p u = 0 := by coords
theorem det_zero (a p u : ℝ³) : det3 p (a - a) u = 0 := by coords

variable {V F G : Finset ℝ³} {o e f z u ξ μ A B : ℝ³} {r h : ℝ³ → ℝ}

/-- `LevelLine.hasInwardMotion_of_levelLine` for both orientations `κ` of the triangle. -/
theorem level {κ σ : ℝ} {R S T : ℝ³} (hκ : κ = 1 ∨ κ = -1) (hR : R ∈ V) (hS : S ∈ V) (hT : T ∈ V) (h0 : 0 < κ * det3 (R - S) (T - S) u)
    (h1 : ∀ v ∈ V, 0 ≤ κ * det3 (R - S) (v - S) u ∧
      (det3 (R - S) (v - S) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v + t • u = S + c • (R - S)))
    (h2 : ∀ v ∈ V, κ * det3 (R - S) (v - T) u ≤ 0 ∧
      (det3 (R - S) (v - T) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ v - t • u = T + c • (R - S)))
    (h3 : ∀ v ∈ V, v = T ∨ (0 < κ * det3 (v - S) (T - S) u ∧ 0 < σ * ⟪u, v - T⟫) ∨
      (0 < κ * det3 (T - R) (v - R) u ∧ σ * ⟪u, v - T⟫ < 0)) : Minimality.HasInwardMotion V := by
  rcases hκ with rfl | rfl
  · simp only [one_mul] at h0 h1 h2 h3
    exact LevelLine.hasInwardMotion_of_levelLine hR hS hT h0 h1 h2 fun v hv => (h3 v hv).imp_right Or.inr
  · have e1 : ∀ v, det3 (S - R) (v - R) u = -1 * det3 (R - S) (v - S) u := fun v => by coords
    have e2 : ∀ v, det3 (S - R) (v - T) u = -1 * det3 (R - S) (v - T) u := fun v => by coords
    have e3 : ∀ v w x : ℝ³, det3 (v - x) (w - x) u = -1 * det3 (w - x) (v - x) u := fun v w x => by coords
    refine LevelLine.hasInwardMotion_of_levelLine (σ := -σ) hS hR hT (by rw [e1]; exact h0)
      (fun v hv => ⟨by rw [e1]; exact (h1 v hv).1, fun h => ?_⟩) (fun v hv => ⟨by rw [e2]; exact (h2 v hv).1, fun h => ?_⟩)
      fun v hv => (h3 v hv).imp_right fun h => Or.inr ?_
    · obtain ⟨t, c, ht, h'⟩ := (h1 v hv).2 (by rw [e1] at h; linarith)
      exact ⟨t, 1 - c, ht, by rw [h']; module⟩
    · obtain ⟨t, c, ht, h'⟩ := (h2 v hv).2 (by rw [e2] at h; linarith)
      exact ⟨t, -c, ht, by rw [h']; module⟩
    · rcases h with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨by rw [e3]; exact a, by linarith⟩
      · exact Or.inl ⟨by rw [e3]; exact a, by linarith⟩

/-- **The level line, at one view.** `ξ` and `μ` are coordinates on the screen. All points of `G` are on the left of all points of `F`. The highest point of `F` is `A`, the
lowest one is `B`, and `G` is between these heights. -/
theorem planar {κ K : ℝ} (hκ : κ = 1 ∨ κ = -1) (hK : 0 < K) (hξ : ⟪ξ, u⟫ = 0)
    (hdet : ∀ p q, κ * det3 p q u = K * (⟪μ, p⟫ * ⟪ξ, q⟫ - ⟪ξ, p⟫ * ⟪μ, q⟫))
    (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B) (hG : G.Nonempty) (hX : ∀ q ∈ G, ∀ p ∈ F, ⟪ξ, q⟫ < ⟪ξ, p⟫)
    (h1 : ∀ p ∈ F, p ≠ A → ∀ s ∈ G, (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, p⟫ - ⟪μ, s⟫) < (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, p⟫ - ⟪ξ, s⟫))
    (h2 : ∀ p ∈ F, p ≠ B → ∀ s ∈ G, (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, p⟫ - ⟪ξ, B⟫) < (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, p⟫ - ⟪μ, B⟫))
    (htop : ∀ q ∈ G, ⟪μ, q⟫ ≤ ⟪μ, A⟫) (hbot : ∀ q ∈ G, ⟪μ, B⟫ ≤ ⟪μ, q⟫)
    (hinj : ∀ q ∈ G, ∀ q' ∈ G, ⟪μ, q⟫ = ⟪μ, q'⟫ → q = q')
    (hF : ∀ p ∈ F, p ≠ B → (⟪u, B⟫ < ⟪u, p⟫ ∧ ∀ s ∈ G, (⟪ξ, p⟫ - ⟪ξ, s⟫) * (⟪μ, B⟫ - ⟪μ, s⟫) < (⟪μ, p⟫ - ⟪μ, s⟫) * (⟪ξ, B⟫ - ⟪ξ, s⟫)) ∨
      (⟪u, p⟫ < ⟪u, B⟫ ∧ (⟪ξ, B⟫ - ⟪ξ, A⟫) * (⟪μ, p⟫ - ⟪μ, A⟫) < (⟪μ, B⟫ - ⟪μ, A⟫) * (⟪ξ, p⟫ - ⟪ξ, A⟫)))
    (hGd : ∀ q ∈ G, ⟪u, q⟫ < ⟪u, B⟫ ∧ (⟪ξ, B⟫ - ⟪ξ, A⟫) * (⟪μ, q⟫ - ⟪μ, A⟫) < (⟪μ, B⟫ - ⟪μ, A⟫) * (⟪ξ, q⟫ - ⟪ξ, A⟫)) :
    Minimality.HasInwardMotion (F ∪ G) := by
  classical
  obtain ⟨s₀, hs₀, hmin⟩ := G.exists_min_image (fun q => (⟪μ, A⟫ - ⟪μ, q⟫) / (⟪ξ, A⟫ - ⟪ξ, q⟫)) hG
  obtain ⟨s, hs', hmax⟩ := (G.filter fun q => (⟪μ, A⟫ - ⟪μ, q⟫) / (⟪ξ, A⟫ - ⟪ξ, q⟫) = (⟪μ, A⟫ - ⟪μ, s₀⟫) / (⟪ξ, A⟫ - ⟪ξ, s₀⟫)).exists_max_image
    (fun q => (⟪u, q⟫ - ⟪u, A⟫) / (⟪ξ, A⟫ - ⟪ξ, q⟫)) ⟨s₀, by simp [hs₀]⟩
  obtain ⟨hs, hss⟩ := mem_filter.1 hs'
  have pos : ∀ q ∈ G, 0 < ⟪ξ, A⟫ - ⟪ξ, q⟫ := fun q hq => sub_pos.2 (hX q hq A hA)
  have slope : ∀ q ∈ G, (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, A⟫ - ⟪ξ, q⟫) ≤ (⟪μ, A⟫ - ⟪μ, q⟫) * (⟪ξ, A⟫ - ⟪ξ, s⟫) := fun q hq =>
    (div_le_div_iff₀ (pos s hs) (pos q hq)).1 (by rw [hss]; exact hmin q hq)
  have depth : ∀ q ∈ G, (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, A⟫ - ⟪ξ, q⟫) = (⟪μ, A⟫ - ⟪μ, q⟫) * (⟪ξ, A⟫ - ⟪ξ, s⟫) →
      (⟪u, q⟫ - ⟪u, A⟫) * (⟪ξ, A⟫ - ⟪ξ, s⟫) ≤ (⟪u, s⟫ - ⟪u, A⟫) * (⟪ξ, A⟫ - ⟪ξ, q⟫) := fun q hq h =>
    (div_le_div_iff₀ (pos q hq) (pos s hs)).1 (hmax q (mem_filter.2 ⟨hq, by
      rw [← hss]; exact ((div_eq_div_iff (pos s hs).ne' (pos q hq).ne').2 h).symm⟩))
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl <;> norm_num
  have d1 : ∀ v, κ * det3 (A - s) (v - s) u = K * ((⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, v⟫ - ⟪ξ, s⟫) - (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, v⟫ - ⟪μ, s⟫)) := fun v => by
    rw [hdet]; simp only [inner_sub_right]
  have d2 : ∀ v, κ * det3 (A - s) (v - B) u = K * ((⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, v⟫ - ⟪ξ, B⟫) - (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, v⟫ - ⟪μ, B⟫)) := fun v => by
    rw [hdet]; simp only [inner_sub_right]
  have d3 : ∀ v, κ * det3 (v - s) (B - s) u = K * ((⟪μ, v⟫ - ⟪μ, s⟫) * (⟪ξ, B⟫ - ⟪ξ, s⟫) - (⟪ξ, v⟫ - ⟪ξ, s⟫) * (⟪μ, B⟫ - ⟪μ, s⟫)) := fun v => by
    rw [hdet]; simp only [inner_sub_right]
  have d4 : ∀ v, κ * det3 (B - A) (v - A) u = K * ((⟪μ, B⟫ - ⟪μ, A⟫) * (⟪ξ, v⟫ - ⟪ξ, A⟫) - (⟪ξ, B⟫ - ⟪ξ, A⟫) * (⟪μ, v⟫ - ⟪μ, A⟫)) := fun v => by
    rw [hdet]; simp only [inner_sub_right]
  have b0 : 0 < κ * det3 (A - s) (B - s) u := by
    rw [d1]; exact mul_pos hK (sub_pos.2 (h1 B hB hAB.symm s hs))
  have bF : ∀ p ∈ F, p ≠ A → 0 < κ * det3 (A - s) (p - s) u := fun p hp hne => by
    rw [d1]; exact mul_pos hK (sub_pos.2 (h1 p hp hne s hs))
  have bG : ∀ q ∈ G, 0 ≤ κ * det3 (A - s) (q - s) u := fun q hq => by
    rw [d1]; exact mul_nonneg hK.le (by linarith [slope q hq])
  have tF : ∀ p ∈ F, p ≠ B → κ * det3 (A - s) (p - B) u < 0 := fun p hp hne => by
    rw [d2]; exact mul_neg_of_pos_of_neg hK (sub_neg.2 (h2 p hp hne s hs))
  have t1 : ∀ q ∈ G, (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, q⟫ - ⟪ξ, B⟫) ≤ 0 := fun q hq =>
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (htop s hs)) (sub_neg.2 (hX q hq B hB)).le
  have t2 : ∀ q ∈ G, 0 ≤ (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, q⟫ - ⟪μ, B⟫) := fun q hq =>
    mul_nonneg (pos s hs).le (sub_nonneg.2 (hbot q hq))
  have tG : ∀ q ∈ G, κ * det3 (A - s) (q - B) u ≤ 0 := fun q hq => by
    rw [d2]; exact mul_nonpos_of_nonneg_of_nonpos hK.le (by linarith [t1 q hq, t2 q hq])
  have tie : ∀ q ∈ G, det3 (A - s) (q - B) u = 0 → ⟪μ, s⟫ = ⟪μ, A⟫ ∧ ⟪μ, q⟫ = ⟪μ, B⟫ := fun q hq h => by
    have h' := d2 q
    rw [h, mul_zero] at h'
    have h3 := (mul_eq_zero.1 h'.symm).resolve_left hK.ne'
    have h4 : (⟪μ, A⟫ - ⟪μ, s⟫) * (⟪ξ, q⟫ - ⟪ξ, B⟫) = 0 := by linarith [t1 q hq, t2 q hq]
    have h5 : (⟪ξ, A⟫ - ⟪ξ, s⟫) * (⟪μ, q⟫ - ⟪μ, B⟫) = 0 := by linarith [t1 q hq, t2 q hq]
    have h6 := (mul_eq_zero.1 h4).resolve_right (sub_neg.2 (hX q hq B hB)).ne
    have h7 := (mul_eq_zero.1 h5).resolve_left (pos s hs).ne'
    exact ⟨by linarith, by linarith⟩
  have cl : ∀ v ∈ F ∪ G, v = B ∨ (0 < κ * det3 (v - s) (B - s) u ∧ 0 < ⟪u, v - B⟫) ∨ (0 < κ * det3 (B - A) (v - A) u ∧ ⟪u, v - B⟫ < 0) := by
    intro v hv
    by_cases hne : v = B
    · exact Or.inl hne
    right
    rw [d3, d4, inner_sub_right]
    rcases mem_union.1 hv with hv | hv
    · rcases hF v hv hne with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨mul_pos hK (sub_pos.2 (b s hs)), sub_pos.2 a⟩
      · exact Or.inr ⟨mul_pos hK (sub_pos.2 b), sub_neg.2 a⟩
    · obtain ⟨a, b⟩ := hGd v hv
      exact Or.inr ⟨mul_pos hK (sub_pos.2 b), sub_neg.2 a⟩
  have mA : A ∈ F ∪ G := mem_union_left _ hA
  have mB : B ∈ F ∪ G := mem_union_left _ hB
  have ms : s ∈ F ∪ G := mem_union_right _ hs
  have hdne : det3 (A - s) (B - s) u ≠ 0 := fun h => by rw [h, mul_zero] at b0; exact lt_irrefl _ b0
  have hz := LevelLine.cross_ne_zero hdne
  have hu : u ≠ 0 := by rintro rfl; simp at hξ; exact hdne (by simp [det3])
  have hU : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have trivA : ∀ w : ℝ³, ∃ t c : ℝ, 0 ≤ t ∧ A + t • w = s + c • (A - s) := fun w => ⟨0, 1, le_rfl, by module⟩
  have trivs : ∀ w : ℝ³, ∃ t c : ℝ, 0 ≤ t ∧ s + t • w = s + c • (A - s) := fun w => ⟨0, 0, le_rfl, by module⟩
  have trivB : ∀ w : ℝ³, ∃ t c : ℝ, 0 ≤ t ∧ B - t • w = B + c • (A - s) := fun w => ⟨0, 0, le_rfl, by module⟩
  by_cases good : ∀ q ∈ G, det3 (A - s) (q - B) u = 0 → ∃ t c : ℝ, 0 ≤ t ∧ q - t • u = B + c • (A - s)
  · refine level (σ := 1) hκ mA ms mB b0 (fun v hv => ?_) (fun v hv => ?_) (by simpa only [one_mul] using cl)
    · rcases mem_union.1 hv with hv | hv
      · by_cases hne : v = A
        · subst hne; exact ⟨by rw [det_self, mul_zero], fun _ => trivA u⟩
        · exact ⟨(bF v hv hne).le, fun h => absurd (bF v hv hne) (by rw [h, mul_zero]; exact lt_irrefl _)⟩
      · refine ⟨bG v hv, fun h => ?_⟩
        obtain ⟨t, c, htc⟩ := LevelLine.exists_comb hz h
        have q1 := congrArg (fun x => ⟪ξ, x⟫) htc
        have q2 := congrArg (fun x => ⟪u, x⟫) htc
        simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hξ, mul_zero, add_zero] at q1 q2
        have h' := d1 v
        rw [h, mul_zero] at h'
        have h3 := (mul_eq_zero.1 h'.symm).resolve_left hK.ne'
        have h4 := depth v hv (by linear_combination -h3)
        have h5 : t * ⟪u, u⟫ * (⟪ξ, A⟫ - ⟪ξ, s⟫) ≤ 0 := by
          have e : t * ⟪u, u⟫ * (⟪ξ, A⟫ - ⟪ξ, s⟫) =
              (⟪u, v⟫ - ⟪u, A⟫) * (⟪ξ, A⟫ - ⟪ξ, s⟫) - (⟪u, s⟫ - ⟪u, A⟫) * (⟪ξ, A⟫ - ⟪ξ, v⟫) := by
            linear_combination (-(⟪ξ, A⟫ - ⟪ξ, s⟫)) * q2 + (⟪u, A⟫ - ⟪u, s⟫) * q1
          rw [e]; linarith
        have h6 : t ≤ 0 := by
          by_contra! h7
          exact absurd h5 (not_le.2 (mul_pos (mul_pos h7 hU) (pos s hs)))
        refine ⟨-t, c, neg_nonneg.2 h6, ?_⟩
        rw [← sub_eq_zero] at htc ⊢
        rw [← htc]; module
    · rcases mem_union.1 hv with hv | hv
      · by_cases hne : v = B
        · subst hne; exact ⟨by rw [det_zero, mul_zero], fun _ => trivB u⟩
        · exact ⟨(tF v hv hne).le, fun h => absurd (tF v hv hne) (by rw [h, mul_zero]; exact lt_irrefl _)⟩
      · exact ⟨tG v hv, good v hv⟩
  · push Not at good
    obtain ⟨q, hq, hq0, hqt⟩ := good
    obtain ⟨mus, muq⟩ := tie q hq hq0
    obtain ⟨t, c, htc⟩ := LevelLine.exists_comb hz hq0
    have ht : t < 0 := by
      by_contra! h
      refine hqt t c h ?_
      rw [← sub_eq_zero] at htc ⊢
      rw [← htc]; module
    have nn : ∀ x y : ℝ³, -κ * det3 x y (-u) = κ * det3 x y u := fun x y => by rw [det_neg]; ring
    have hκ' : -κ = 1 ∨ -κ = -1 := by rcases hκ with rfl | rfl <;> simp
    refine level (u := -u) (κ := -κ) (σ := -1) hκ' mA ms mB (by rw [nn]; exact b0) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · rw [nn, det_neg, neg_eq_zero]
      rcases mem_union.1 hv with hv | hv
      · by_cases hne : v = A
        · subst hne; exact ⟨by rw [det_self, mul_zero], fun _ => trivA _⟩
        · exact ⟨(bF v hv hne).le, fun h => absurd (bF v hv hne) (by rw [h, mul_zero]; exact lt_irrefl _)⟩
      · refine ⟨bG v hv, fun h => ?_⟩
        have h' := d1 v
        rw [h, mul_zero] at h'
        have h3 := (mul_eq_zero.1 h'.symm).resolve_left hK.ne'
        rw [mus, sub_self, zero_mul, zero_sub, neg_eq_zero] at h3
        have h4 := (mul_eq_zero.1 h3).resolve_left (pos s hs).ne'
        obtain rfl := hinj v hv s hs (by linarith)
        exact trivs _
    · rw [nn, det_neg, neg_eq_zero]
      rcases mem_union.1 hv with hv | hv
      · by_cases hne : v = B
        · subst hne; exact ⟨by rw [det_zero, mul_zero], fun _ => trivB _⟩
        · exact ⟨(tF v hv hne).le, fun h => absurd (tF v hv hne) (by rw [h, mul_zero]; exact lt_irrefl _)⟩
      · refine ⟨tG v hv, fun h => ?_⟩
        obtain rfl := hinj v hv q hq (by rw [(tie v hv h).2, muq])
        refine ⟨-t, c, by linarith, ?_⟩
        rw [← sub_eq_zero] at htc ⊢
        rw [← htc]; module
    · rw [nn, nn, inner_neg_left]
      simpa only [neg_mul_neg, one_mul] using cl v hv

/-- The dual basis. -/
theorem exists_dual (hD : det3 e f z ≠ 0) : ∃ α β γ : ℝ³, (⟪α, e⟫ = 1 ∧ ⟪α, f⟫ = 0 ∧ ⟪α, z⟫ = 0) ∧ (⟪β, e⟫ = 0 ∧ ⟪β, f⟫ = 1 ∧ ⟪β, z⟫ = 0) ∧
    (⟪γ, e⟫ = 0 ∧ ⟪γ, f⟫ = 0 ∧ ⟪γ, z⟫ = 1) ∧ ∀ v : ℝ³, v = ⟪α, v⟫ • e + ⟪β, v⟫ • f + ⟪γ, v⟫ • z := by
  have i : ∀ a b c : ℝ³, ⟪cross a b, c⟫ = det3 a b c := fun a b c => by coords
  refine ⟨(det3 e f z)⁻¹ • cross f z, (det3 e f z)⁻¹ • cross z e, (det3 e f z)⁻¹ • cross e f, ?_, ?_, ?_, fun v => ?_⟩
  · simp only [real_inner_smul_left, i]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 f z e = det3 e f z by coords, inv_mul_cancel₀ hD]
    · rw [show det3 f z f = 0 by coords, mul_zero]
    · rw [show det3 f z z = 0 by coords, mul_zero]
  · simp only [real_inner_smul_left, i]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 z e e = 0 by coords, mul_zero]
    · rw [show det3 z e f = det3 e f z by coords, inv_mul_cancel₀ hD]
    · rw [show det3 z e z = 0 by coords, mul_zero]
  · simp only [real_inner_smul_left, i]
    refine ⟨?_, ?_, ?_⟩
    · rw [show det3 e f e = 0 by coords, mul_zero]
    · rw [show det3 e f f = 0 by coords, mul_zero]
    · rw [inv_mul_cancel₀ hD]
  · simp only [real_inner_smul_left, i]
    have h : det3 e f z • v = det3 f z v • e + det3 z e v • f + det3 e f v • z := by
      ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> coords
    rw [mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add, ← h, inv_smul_smul₀ hD]

theorem det_frame (e f z : ℝ³) (x y w x' y' w' l m : ℝ) :
    det3 (x • e + y • f + w • z) (x' • e + y' • f + w' • z) (e + l • f + m • z) =
      det3 e f z * (x * (y' * m - w' * l) - y * (x' * m - w') + w * (x' * l - y')) := by coords

/-- A strict inequality at `0` holds a little to the right of `0`. -/
theorem ev {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (h0 : p 0 < q 0) : ∀ᶠ l in 𝓝[>] (0 : ℝ), p l < q l :=
  (hp.continuousAt.eventually_lt hq.continuousAt h0).filter_mono nhdsWithin_le_nhds

theorem ev_all {S : Finset ℝ³} {C : ℝ³ → Prop} {p : ℝ → ℝ³ → Prop} (h0 : ∀ x ∈ S, C x → ∀ᶠ l in 𝓝[>] (0 : ℝ), p l x) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ x ∈ S, C x → p l x :=
  (eventually_all_finset S).2 fun x hx => by
    by_cases hC : C x
    · exact (h0 x hx hC).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h hC

/-- **The level line, close to a view in the plane of `F`.** `A` and `B` are the two ends of `F`, in one of the two orders (`ε`), and `B` is less deep. -/
theorem core {ε a c : ℝ} (hε : ε = 1 ∨ ε = -1) (hD : det3 e f z ≠ 0) (hG : G.Nonempty)
    (cF : ∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) (cG : ∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q)
    (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B)
    (top : ∀ p ∈ F, p ≠ A → ε * (h p - a * r p) < ε * (h A - a * r A)) (bot : ∀ p ∈ F, p ≠ B → ε * (h B - a * r B) < ε * (h p - a * r p))
    (topG : ∀ q ∈ G, ε * (h q - c * r q) ≤ ε * (h A - a * r A)) (botG : ∀ q ∈ G, ε * (h B - a * r B) ≤ ε * (h q - c * r q))
    (injG : ∀ q ∈ G, ∀ q' ∈ G, h q - c * r q = h q' - c * r q' → q = q')
    (hP : ∀ p ∈ F, p ≠ B → ⟪e + a • z, p⟫ ≠ ⟪e + a • z, B⟫) (hBA : ⟪e + a • z, B⟫ < ⟪e + a • z, A⟫)
    (sep : ∀ p ∈ F, ∀ q ∈ G, ⟪e + a • z, q⟫ < ⟪e + a • z, p⟫) : Minimality.HasInwardMotion (F ∪ G) := by
  classical
  obtain ⟨α, β, γ, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨g1, g2, g3⟩, span⟩ := exists_dual hD
  have εε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  set MF : ℝ³ → ℝ := fun p => ε * (h p - a * r p) with hMF
  set MG : ℝ³ → ℝ := fun q => ε * (h q - c * r q) with hMG
  have mBA : MF B < MF A := top B hB hAB.symm
  set w : ℝ → ℝ³ := fun l => e + l • f + (a + l * c) • z with hw
  have w0 : w 0 = e + a • z := by simp [hw]
  have cw : ∀ x : ℝ³, Continuous fun l => ⟪w l, x⟫ := fun x => by simp only [hw]; fun_prop
  -- the shallow points of `F` are below the chord `AB`
  have chord : ∀ p ∈ F, p ≠ B → ⟪e + a • z, p⟫ < ⟪e + a • z, B⟫ → (r B - r A) * (MF p - MF A) < (MF B - MF A) * (r p - r A) := by
    intro p hp hne hlt
    have hpA : p ≠ A := by rintro rfl; exact lt_asymm hlt hBA
    have hu : e + a • z ≠ 0 := by intro h0; rw [h0] at hBA; simp at hBA
    have hN : 0 < ⟪e + a • z, e + a • z⟫ := real_inner_self_pos.2 hu
    have P : ∀ p ∈ F, ⟪e + a • z, p⟫ = ⟪e + a • z, o⟫ + r p * ⟪e + a • z, e + a • z⟫ + (h p - a * r p) * ⟪e + a • z, z⟫ := fun p hp => by
      conv_lhs => rw [(cF p hp).1]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_add_right (e + a • z) e, real_inner_smul_right]
      ring
    have m1 : MF p < MF A := top p hp hpA
    have m2 : MF B < MF p := bot p hp hne
    have e1 : ⟪e + a • z, e + a • z⟫ * ((MF B - MF A) * (r p - r A) - (r B - r A) * (MF p - MF A)) =
        (MF A - MF B) * (⟪e + a • z, A⟫ - ⟪e + a • z, p⟫) - (⟪e + a • z, A⟫ - ⟪e + a • z, B⟫) * (MF A - MF p) := by
      rw [P p hp, P A hA, P B hB]; simp only [hMF]; ring
    have e2 : 0 < (MF A - MF B) * (⟪e + a • z, A⟫ - ⟪e + a • z, p⟫) - (⟪e + a • z, A⟫ - ⟪e + a • z, B⟫) * (MF A - MF p) := by
      linarith only [mul_pos (sub_pos.2 mBA) (sub_pos.2 hlt), mul_pos (sub_pos.2 hBA) (sub_pos.2 m2)]
    rw [← e1] at e2
    exact sub_pos.1 (pos_of_mul_pos_right e2 hN.le)
  have E1 := ev_all (S := F) (C := fun p => p ≠ A) (p := fun l p => ∀ s ∈ G, (l * r A + r s) * (MF p - MG s) < (MF A - MG s) * (l * r p + r s))
    fun p hp hne => (eventually_all_finset G).2 fun s hs => ev (by fun_prop) (by fun_prop) (by
      linarith only [mul_pos (cG s hs).2 (sub_pos.2 (top p hp hne))])
  have E2 := ev_all (S := F) (C := fun p => p ≠ B) (p := fun l p => ∀ s ∈ G, (MF A - MG s) * (l * r p - l * r B) < (l * r A + r s) * (MF p - MF B))
    fun p hp hne => (eventually_all_finset G).2 fun s hs => ev (by fun_prop) (by fun_prop) (by
      linarith only [mul_pos (cG s hs).2 (sub_pos.2 (bot p hp hne))])
  have E3 := ev_all (S := F) (C := fun p => p ≠ B) (p := fun l p => ∀ s ∈ G, (l * r p + r s) * (MF B - MG s) < (MF p - MG s) * (l * r B + r s))
    fun p hp hne => (eventually_all_finset G).2 fun s hs => ev (by fun_prop) (by fun_prop) (by
      linarith only [mul_pos (cG s hs).2 (sub_pos.2 (bot p hp hne))])
  have E4 := ev_all (S := G) (C := fun _ => True) (p := fun l q => (l * r B - l * r A) * (MG q - MF A) < (MF B - MF A) * (-r q - l * r A))
    fun q hq _ => ev (by fun_prop) (by fun_prop) (by
      linarith only [mul_pos (cG q hq).2 (sub_pos.2 mBA)])
  have E5 := ev_all (S := F) (C := fun p => ⟪e + a • z, B⟫ < ⟪e + a • z, p⟫) (p := fun l p => ⟪w l, B⟫ < ⟪w l, p⟫)
    fun p _ hlt => ev (cw B) (cw p) (by rw [w0]; exact hlt)
  have E6 := ev_all (S := F) (C := fun p => ⟪e + a • z, p⟫ < ⟪e + a • z, B⟫) (p := fun l p => ⟪w l, p⟫ < ⟪w l, B⟫)
    fun p _ hlt => ev (cw p) (cw B) (by rw [w0]; exact hlt)
  have E7 := ev_all (S := G) (C := fun _ => True) (p := fun l q => ⟪w l, q⟫ < ⟪w l, B⟫)
    fun q hq _ => ev (cw q) (cw B) (by rw [w0]; exact sep B hB q hq)
  obtain ⟨l, F1, F2, F3, F4, F5, F6, F7, hl⟩ :=
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and self_mem_nhdsWithin))))))).exists
  have hl : 0 < l := hl
  -- the coordinates on the screen
  set ξ : ℝ³ := l • α - β with hξ
  set μ : ℝ³ := ε • (γ - a • α - c • β) with hμ
  have xF : ∀ p ∈ F, ⟪ξ, p⟫ = ⟪ξ, o⟫ + l * r p := fun p hp => by
    conv_lhs => rw [(cF p hp).1]
    simp only [hξ, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, a1, a3, b1, b3]; ring
  have xG : ∀ q ∈ G, ⟪ξ, q⟫ = ⟪ξ, o⟫ - r q := fun q hq => by
    conv_lhs => rw [(cG q hq).1]
    simp only [hξ, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, a2, a3, b2, b3]; ring
  have mF : ∀ p ∈ F, ⟪μ, p⟫ = ⟪μ, o⟫ + MF p := fun p hp => by
    conv_lhs => rw [(cF p hp).1]
    simp only [hμ, hMF, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, a1, a3, b1, b3, g1, g3]; ring
  have mG : ∀ q ∈ G, ⟪μ, q⟫ = ⟪μ, o⟫ + MG q := fun q hq => by
    conv_lhs => rw [(cG q hq).1]
    simp only [hμ, hMG, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, a2, a3, b2, b3, g2, g3]; ring
  obtain ⟨κ, hκ, hK⟩ : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ 0 < κ * (ε * det3 e f z) := by
    have : ε * det3 e f z ≠ 0 := mul_ne_zero (by rintro rfl; norm_num at εε) hD
    rcases lt_or_gt_of_ne this with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  refine planar (u := w l) (ξ := ξ) (μ := μ) hκ hK ?_ (fun p q => ?_) hA hB hAB hG (fun q hq p hp => ?_) (fun p hp hne s hs => ?_)
    (fun p hp hne s hs => ?_) (fun q hq => ?_) (fun q hq => ?_) (fun q hq q' hq' h' => ?_) (fun p hp hne => ?_) (fun q hq => ⟨F7 q hq trivial, ?_⟩)
  · simp only [hξ, hw, inner_add_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right, a1, a2, a3, b1, b2, b3]; ring
  · have e1 : det3 p q (w l) = det3 e f z * (⟪α, p⟫ * (⟪β, q⟫ * (a + l * c) - ⟪γ, q⟫ * l) - ⟪β, p⟫ * (⟪α, q⟫ * (a + l * c) - ⟪γ, q⟫) +
        ⟪γ, p⟫ * (⟪α, q⟫ * l - ⟪β, q⟫)) := by
      conv_lhs => rw [span p, span q]
      exact det_frame _ _ _ _ _ _ _ _ _ _ _
    rw [e1]
    simp only [hξ, hμ, inner_sub_left, real_inner_smul_left]
    linear_combination (-(κ * det3 e f z * ((⟪γ, p⟫ - a * ⟪α, p⟫ - c * ⟪β, p⟫) * (l * ⟪α, q⟫ - ⟪β, q⟫) -
      (l * ⟪α, p⟫ - ⟪β, p⟫) * (⟪γ, q⟫ - a * ⟪α, q⟫ - c * ⟪β, q⟫)))) * εε
  · rw [xF p hp, xG q hq]
    have := mul_pos hl (cF p hp).2
    linarith [(cG q hq).2]
  · rw [xF p hp, xF A hA, xG s hs, mF p hp, mF A hA, mG s hs]
    linarith [F1 p hp hne s hs]
  · rw [xF p hp, xF A hA, xF B hB, xG s hs, mF p hp, mF A hA, mF B hB, mG s hs]
    linarith [F2 p hp hne s hs]
  · rw [mG q hq, mF A hA]; linarith [topG q hq]
  · rw [mG q hq, mF B hB]; linarith [botG q hq]
  · rw [mG q hq, mG q' hq'] at h'
    have h2 : ε * (h q - c * r q) = ε * (h q' - c * r q') := by simpa only [hMG, add_right_inj] using h'
    exact injG q hq q' hq' (mul_left_cancel₀ (by rintro rfl; norm_num at εε) h2)
  · rcases lt_or_gt_of_ne (hP p hp hne) with h' | h'
    · refine Or.inr ⟨F6 p hp h', ?_⟩
      rw [xF p hp, xF A hA, xF B hB, mF p hp, mF A hA, mF B hB]
      linarith [mul_lt_mul_of_pos_left (chord p hp hne h') hl]
    · refine Or.inl ⟨F5 p hp h', fun s hs => ?_⟩
      rw [xF p hp, xF B hB, xG s hs, mF p hp, mF B hB, mG s hs]
      linarith [F3 p hp hne s hs]
  · rw [xF A hA, xF B hB, xG q hq, mF A hA, mF B hB, mG q hq]
    linarith [F4 q hq trivial]

/-- The slopes `a`, `c` without coincidences inside of a face. -/
def NiceF (F : Finset ℝ³) (e z : ℝ³) (r h : ℝ³ → ℝ) (a : ℝ) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, p ≠ q → h p - a * r p ≠ h q - a * r q ∧ ⟪e + a • z, p⟫ ≠ ⟪e + a • z, q⟫

/-- **Ends that may be equal**, at slopes without coincidences inside of a face. -/
theorem weak {a c : ℝ} (hD : det3 e f z ≠ 0) (hG : G.Nonempty) (hF2 : ∃ p ∈ F, ∃ q ∈ F, p ≠ q)
    (cF : ∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) (cG : ∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q)
    (hin : ∀ q ∈ G, (∃ p ∈ F, h q - c * r q ≤ h p - a * r p) ∧ ∃ p ∈ F, h p - a * r p ≤ h q - c * r q)
    (sep : ∀ p ∈ F, ∀ q ∈ G, ⟪e + a • z, q⟫ < ⟪e + a • z, p⟫) (nF : NiceF F e z r h a)
    (nG : ∀ q ∈ G, ∀ q' ∈ G, h q - c * r q = h q' - c * r q' → q = q') : Minimality.HasInwardMotion (F ∪ G) := by
  obtain ⟨p₁, hp₁, p₂, hp₂, h12⟩ := hF2
  obtain ⟨A, hA, hmax⟩ := F.exists_max_image (fun p => h p - a * r p) ⟨p₁, hp₁⟩
  obtain ⟨B, hB, hmin⟩ := F.exists_min_image (fun p => h p - a * r p) ⟨p₁, hp₁⟩
  have hAB : A ≠ B := by
    rintro rfl
    exact (nF p₁ hp₁ p₂ hp₂ h12).1 (le_antisymm ((hmax p₁ hp₁).trans (hmin p₂ hp₂)) ((hmax p₂ hp₂).trans (hmin p₁ hp₁)))
  have sA : ∀ p ∈ F, p ≠ A → h p - a * r p < h A - a * r A := fun p hp hne => lt_of_le_of_ne (hmax p hp) (nF p hp A hA hne).1
  have sB : ∀ p ∈ F, p ≠ B → h B - a * r B < h p - a * r p := fun p hp hne => lt_of_le_of_ne (hmin p hp) (nF B hB p hp hne.symm).1
  have gA : ∀ q ∈ G, h q - c * r q ≤ h A - a * r A := fun q hq => by
    obtain ⟨p, hp, h'⟩ := (hin q hq).1; exact h'.trans (hmax p hp)
  have gB : ∀ q ∈ G, h B - a * r B ≤ h q - c * r q := fun q hq => by
    obtain ⟨p, hp, h'⟩ := (hin q hq).2; exact (hmin p hp).trans h'
  rcases lt_or_gt_of_ne (nF A hA B hB hAB).2 with hd | hd
  · exact core (ε := -1) (Or.inr rfl) hD hG cF cG hB hA hAB.symm (fun p hp hne => by linarith [sB p hp hne]) (fun p hp hne => by linarith [sA p hp hne])
      (fun q hq => by linarith [gB q hq]) (fun q hq => by linarith [gA q hq]) nG (fun p hp hne => (nF p hp A hA hne).2) hd sep
  · exact core (ε := 1) (Or.inl rfl) hD hG cF cG hA hB hAB (fun p hp hne => by linarith [sA p hp hne]) (fun p hp hne => by linarith [sB p hp hne])
      (fun q hq => by linarith [gA q hq]) (fun q hq => by linarith [gB q hq]) nG (fun p hp hne => (nF p hp B hB hne).2) hd sep

theorem affine_ne {s t : ℝ} (hst : s ≠ 0 ∨ t ≠ 0) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, s + y * t ≠ 0 := by
  by_cases h0 : s + x * t = 0
  · have ht : t ≠ 0 := by rintro rfl; rcases hst with h | h <;> simp_all
    filter_upwards [self_mem_nhdsWithin] with y hy h1
    exact hy (mul_right_cancel₀ ht (by linarith))
  · exact ((show Continuous fun y : ℝ => s + y * t by fun_prop).continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds

theorem injective_ev {S : Finset ℝ³} {g : ℝ³} (cS : ∀ p ∈ S, p = o + r p • g + h p • z ∧ 0 < r p) (x : ℝ) :
    ∀ᶠ y in 𝓝[≠] x, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → h p - y * r p ≠ h q - y * r q := by
  refine (eventually_all_finset S).2 fun p hp => (eventually_all_finset S).2 fun q hq => ?_
  by_cases hpq : p = q
  · exact Eventually.of_forall fun _ h' => absurd hpq h'
  refine (affine_ne (s := h p - h q) (t := r q - r p) ?_ x).mono fun y hy _ h' => hy (by linarith)
  by_contra! hc
  exact hpq (by rw [(cS p hp).1, (cS q hq).1, sub_eq_zero.1 hc.1, sub_eq_zero.1 hc.2])

theorem nice_ev (cF : ∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, NiceF F e z r h y := by
  have h2 : ∀ᶠ y in 𝓝[≠] x, ∀ p ∈ F, ∀ q ∈ F, p ≠ q → ⟪e + y • z, p⟫ ≠ ⟪e + y • z, q⟫ := by
    refine (eventually_all_finset F).2 fun p hp => (eventually_all_finset F).2 fun q hq => ?_
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ h' => absurd hpq h'
    refine (affine_ne (s := ⟪e, p - q⟫) (t := ⟪z, p - q⟫) ?_ x).mono fun y hy _ h' => hy ?_
    · by_contra! hc
      have h3 : p - q = (r p - r q) • e + (h p - h q) • z := by
        conv_lhs => rw [(cF p hp).1, (cF q hq).1]
        module
      have h4 : ⟪p - q, p - q⟫ = 0 := by
        refine (congrArg (fun x => ⟪x, p - q⟫) h3).trans ?_
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hc.1, hc.2]; ring
      exact hpq (sub_eq_zero.1 (inner_self_eq_zero.1 h4))
    · simp only [inner_add_left, real_inner_smul_left] at h'
      rw [inner_sub_right, inner_sub_right]; linarith
  filter_upwards [injective_ev cF x, h2] with y a b p hp q hq hne using ⟨a p hp q hq hne, b p hp q hq hne⟩

theorem _root_.MinimalityExtra.levelSlopesForTwoFacesIsLocallyRupert : LevelSlopesForTwoFacesIsLocallyRupert := by
  intro F G o e f z r h a c hD hG cF cG hin sep
  have near : ∀ {p q : ℝ → ℝ} (x : ℝ), Continuous p → Continuous q → p x < q x → ∀ᶠ y in 𝓝[≠] x, p y < q y := fun x hp hq h0 =>
    (hp.continuousAt.eventually_lt hq.continuousAt h0).filter_mono nhdsWithin_le_nhds
  -- first change `a`, then `c`
  obtain ⟨a', ⟨h1, h2⟩, h3⟩ := (((eventually_all_finset G).2 fun q hq => (show ∀ᶠ y in 𝓝[≠] a, (∃ p ∈ F, h q - c * r q < h p - y * r p) ∧
      ∃ p ∈ F, h p - y * r p < h q - c * r q from by
        obtain ⟨⟨p, hp, a1⟩, p', hp', a2⟩ := hin q hq
        exact ((near a (by fun_prop) (by fun_prop) a1).mono fun _ h' => ⟨p, hp, h'⟩).and
          ((near a (by fun_prop) (by fun_prop) a2).mono fun _ h' => ⟨p', hp', h'⟩))).and
      ((eventually_all_finset F).2 fun p hp => (eventually_all_finset G).2 fun q hq =>
        near (p := fun y => ⟪e + y • z, q⟫) (q := fun y => ⟪e + y • z, p⟫) a (by fun_prop) (by fun_prop) (sep p hp q hq))).and (nice_ev cF a) |>.exists
  obtain ⟨c', h4, h5⟩ := (((eventually_all_finset G).2 fun q hq => (show ∀ᶠ y in 𝓝[≠] c, (∃ p ∈ F, h q - y * r q < h p - a' * r p) ∧
      ∃ p ∈ F, h p - a' * r p < h q - y * r q from by
        obtain ⟨⟨p, hp, a1⟩, p', hp', a2⟩ := h1 q hq
        exact ((near c (by fun_prop) (by fun_prop) a1).mono fun _ h' => ⟨p, hp, h'⟩).and
          ((near c (by fun_prop) (by fun_prop) a2).mono fun _ h' => ⟨p', hp', h'⟩))).and (injective_ev cG c)).exists
  refine (weak (a := a') (c := c') hD hG ?_ cF cG (fun q hq => ?_) h2 h3 fun q hq q' hq' h' => ?_).isLocallyRupert
  · obtain ⟨q, hq⟩ := hG
    obtain ⟨⟨p, hp, x1⟩, p', hp', x2⟩ := h4 q hq
    exact ⟨p, hp, p', hp', by rintro rfl; exact lt_asymm x1 x2⟩
  · obtain ⟨⟨p, hp, x1⟩, p', hp', x2⟩ := h4 q hq
    exact ⟨⟨p, hp, x1.le⟩, p', hp', x2.le⟩
  · by_contra hne
    exact h5 q hq q' hq' hne h'

open Minimality.EdgeShadow in
/-- A linear function on the screen that is greater at a corner than at both neighbors has its only maximum there. -/
theorem peak_lt {V : Finset ℝ³} {w l x y t v : ℝ³} (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) w ≠ 0)
    (hxy : RimEdge V w x y) (hyz : RimEdge V w y t) (hxz : x ≠ t) (hl : ⟪l, w⟫ = 0) (h1 : ⟪l, x⟫ < ⟪l, y⟫) (h2 : ⟪l, t⟫ < ⟪l, y⟫)
    (hv : v ∈ V) (hvy : v ≠ y) : ⟪l, v⟫ < ⟪l, y⟫ := by
  by_cases hvx : v = x
  · rw [hvx]; exact h1
  obtain ⟨r, s, c, hr, hs, e⟩ := Minimality.TwoSides.cone hxy hyz hxz v hv
  have e' := congrArg (fun x => ⟪l, x⟫) e
  simp only [inner_add_right, real_inner_smul_right, inner_sub_right, hl, mul_zero, add_zero] at e'
  by_contra! hc
  have hr0 : r = 0 := by nlinarith only [h1, hr, e', hc, mul_nonneg hs (sub_nonneg.2 h2.le)]
  have hs0 : s = 0 := by nlinarith only [h2, hs, e', hc, mul_nonneg hr (sub_nonneg.2 h1.le)]
  rw [hr0, hs0, zero_smul, zero_smul, zero_add, zero_add] at e
  refine hgen y hxy.2.1 x hxy.1 v hv hxy.2.2.1.symm hvy.symm (Ne.symm hvx) ?_
  rw [e]; simp only [Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

open Minimality.EdgeShadow in
theorem unimodalOutline {i α β : ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) (hcard : 3 ≤ V.card) (hi : i ∈ V)
    (hc : ∀ v ∈ V, ⟪β, v - o⟫ = 0 ∧ 0 ≤ ⟪α, v - o⟫ ∨ ⟪α, v - o⟫ = 0 ∧ 0 ≤ ⟪β, v - o⟫) (hα : 0 < ⟪α, u⟫) (hβ : 0 < ⟪β, u⟫)
    (h : ∀ q ∈ V, ⟪α, q - o⟫ = 0 → ⟪α, u⟫ * ⟪u, q - o⟫ < ⟪α, u⟫ * ⟪u, i - o⟫ - ⟪u, u⟫ * ⟪α, i - o⟫) : Minimality.HasInwardMotion V := by
  classical
  have hline := cross_ne_zero_of_convexIndependent hV
  have ev : ∀ᶠ w in 𝓝 u, 0 < ⟪α, w⟫ ∧ 0 < ⟪β, w⟫ ∧
      ∀ q ∈ V, ⟪α, q - o⟫ = 0 → ⟪α, w⟫ * ⟪w, q - o⟫ < ⟪α, w⟫ * ⟪w, i - o⟫ - ⟪w, w⟫ * ⟪α, i - o⟫ := by
    have ca : ∀ δ : ℝ³, Continuous fun w : ℝ³ => ⟪δ, w⟫ := fun δ => by fun_prop
    refine ((ca α).continuousAt.eventually_const_lt hα).and (((ca β).continuousAt.eventually_const_lt hβ).and
      ((eventually_all_finset V).2 fun q hq => ?_))
    by_cases h0 : ⟪α, q - o⟫ = 0
    · exact Filter.mem_of_superset ((isOpen_lt (f := fun w : ℝ³ => ⟪α, w⟫ * ⟪w, q - o⟫)
        (g := fun w : ℝ³ => ⟪α, w⟫ * ⟪w, i - o⟫ - ⟪w, w⟫ * ⟪α, i - o⟫) (by fun_prop) (by fun_prop)).mem_nhds (h q hq h0)) fun w hw _ => hw
    · exact Eventually.of_forall fun _ h' => absurd h' h0
  obtain ⟨O, hO, hOo, huO⟩ := eventually_nhds_iff.1 ev
  obtain ⟨w, hwO, hgen⟩ := Minimality.TwoSides.exists_view (G := fun w => w ∈ O) hOo ⟨u, huO⟩
    (((V ×ˢ V ×ˢ V).image fun t => Minimality.cross (t.2.1 - t.1) (t.2.2 - t.1)) ∪ (V ×ˢ V).image fun t => t.2 - t.1)
  obtain ⟨aw, bw, hw⟩ := hO w hwO
  have hw0 : w ≠ 0 := by rintro rfl; simp at aw
  have hW : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw0
  have hgen3 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) w ≠ 0 :=
    fun x hx y hy z hz h1 h2 h3 => hgen _ (mem_union_left _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩))
      (hline x hx y hy z hz h1 h2 h3)
  have hdepth : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≤ ⟪y, w⟫ → ⟪x, w⟫ < ⟪y, w⟫ := fun x hx y hy hne hle => by
    refine lt_of_le_of_ne hle fun h' => hgen (y - x) (mem_union_right _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)) (sub_ne_zero.2 hne.symm) ?_
    rw [inner_sub_left, h', sub_self]
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.1 hcard
  obtain ⟨p, q, hpq⟩ := Minimality.TwoSides.exists_rimEdge hgen3 ha hb hc' hab hac hbc
  have third := Minimality.TwoSides.exists_third ha hb hc' hab hac hbc
  obtain ⟨t, ht, htp, htq⟩ := third p q
  -- the depth on one plane, as a function on the screen
  have L : ∀ δ : ℝ³, 0 < ⟪δ, w⟫ → ∃ l : ℝ³, ⟪l, w⟫ = 0 ∧ ∀ v, ⟪l, v - o⟫ = ⟪δ, w⟫ * ⟪w, v - o⟫ - ⟪w, w⟫ * ⟪δ, v - o⟫ := fun δ _ =>
    ⟨⟪δ, w⟫ • w - ⟪w, w⟫ • δ, by rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring, fun v => by
      rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]⟩
  obtain ⟨la, la0, la1⟩ := L α aw
  obtain ⟨lb, lb0, lb1⟩ := L β bw
  -- a peak in one plane is the only maximum of the function of this plane
  have peak : ∀ (δ l : ℝ³), 0 < ⟪δ, w⟫ → ⟪l, w⟫ = 0 → (∀ v, ⟪l, v - o⟫ = ⟪δ, w⟫ * ⟪w, v - o⟫ - ⟪w, w⟫ * ⟪δ, v - o⟫) → (∀ v ∈ V, 0 ≤ ⟪δ, v - o⟫) →
      ∀ x y t, RimEdge V w x y → RimEdge V w y t → x ≠ t → ⟪x, w⟫ < ⟪y, w⟫ → ⟪t, w⟫ < ⟪y, w⟫ → ⟪δ, y - o⟫ = 0 → ∀ v ∈ V, v ≠ y → ⟪l, v⟫ < ⟪l, y⟫ := by
    intro δ l hδ h0 h1 h2 x y t e1 e2 hne x1 x2 hy v hv hvy
    have low : ∀ x ∈ V, ⟪x, w⟫ < ⟪y, w⟫ → ⟪l, x⟫ < ⟪l, y⟫ := fun x hx hlt => by
      have a1 := h1 x
      have a2 := h1 y
      rw [hy, mul_zero, sub_zero] at a2
      rw [real_inner_comm, real_inner_comm w y] at hlt
      have a3 := mul_nonneg hW.le (h2 x hx)
      have a4 := mul_lt_mul_of_pos_left hlt hδ
      rw [inner_sub_right, inner_sub_right] at a1 a2
      linarith
    exact peak_lt hgen3 e1 e2 hne h0 (low x e1.1 x1) (low t e2.2.1 x2) hv hvy
  obtain ⟨top, htop, hmax⟩ := V.exists_max_image (fun v => ⟪lb, v⟫) ⟨a, ha⟩
  refine hasInwardMotion_of_localPeaks (p := p) (q := q) (r := t) (top := top) (σ := 1) (Or.inl rfl) hw0 hgen3
    (by rwa [one_smul]) ht htp htq ?_
  rw [one_smul]
  intro x y z hxy hyz hyt
  by_contra hcon
  push Not at hcon
  obtain ⟨hyx, hzy⟩ := hcon
  have hxz : x ≠ z := by
    rintro rfl
    obtain ⟨t, ht, t1, t2⟩ := third x y
    have a1 := hxy.2.2.2 t ht t1 t2
    have a2 := hyz.2.2.2 t ht t2 t1
    rw [Minimality.EdgeShadow.det3_reverse] at a1
    linarith
  have sx := hdepth x hxy.1 y hxy.2.1 hxy.2.2.1 hyx
  have sz := hdepth z hyz.2.1 y hxy.2.1 hyz.2.2.1.symm hzy
  rcases hc y hxy.2.1 with ⟨hy, -⟩ | ⟨hy, -⟩
  · exact absurd (hmax y hxy.2.1) (not_le.2 (peak β lb bw lb0 lb1 (fun v hv => by rcases hc v hv with a | a <;> linarith [a.1, a.2])
      x y z hxy hyz hxz sx sz hy top htop (Ne.symm hyt)))
  · have h1 := hw y hxy.2.1 hy
    have h2 : ⟪la, y⟫ < ⟪la, i⟫ := by
      have a1 := la1 y
      have a2 := la1 i
      rw [hy, mul_zero, sub_zero, inner_sub_right] at a1
      rw [inner_sub_right] at a2
      linarith
    have hiy : i ≠ y := by rintro rfl; exact lt_irrefl _ h2
    exact lt_asymm h2 (peak α la aw la0 la1 (fun v hv => by rcases hc v hv with a | a <;> linarith [a.1, a.2]) x y z hxy hyz hxz sx sz hy i hi hiy)

theorem _root_.MinimalityExtra.unimodalOutlineForTwoFacesIsLocallyRupert : UnimodalOutlineForTwoFacesIsLocallyRupert := by
  intro F G o e f z i r h a hV hcard hD cF cG hi hin
  obtain ⟨α, β, γ, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, -, -⟩ := exists_dual hD
  have vF : ∀ p ∈ F, ⟪α, p - o⟫ = r p ∧ ⟪β, p - o⟫ = 0 := fun p hp => by
    have e1 : p - o = r p • e + h p • z := by conv_lhs => rw [(cF p hp).1]
                                              module
    rw [e1]; simp only [inner_add_right, real_inner_smul_right, a1, a3, b1, b3]; constructor <;> ring
  have vG : ∀ q ∈ G, ⟪α, q - o⟫ = 0 ∧ ⟪β, q - o⟫ = r q := fun q hq => by
    have e1 : q - o = r q • f + h q • z := by conv_lhs => rw [(cG q hq).1]
                                              module
    rw [e1]; simp only [inner_add_right, real_inner_smul_right, a2, a3, b2, b3]; constructor <;> ring
  set w : ℝ → ℝ³ := fun l => e + l • f + a • z with hw
  have w0 : w 0 = e + a • z := by simp [hw]
  have wα : ∀ l, ⟪α, w l⟫ = 1 := fun l => by simp only [hw, inner_add_right, real_inner_smul_right, a1, a2, a3]; ring
  have wβ : ∀ l, ⟪β, w l⟫ = l := fun l => by simp only [hw, inner_add_right, real_inner_smul_right, b1, b2, b3]; ring
  have E : ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ q ∈ G, ⟪w l, q - o⟫ < ⟪w l, i - o⟫ - r i * ⟪w l, w l⟫ :=
    (eventually_all_finset G).2 fun q hq => ev (p := fun l => ⟪w l, q - o⟫) (q := fun l => ⟪w l, i - o⟫ - r i * ⟪w l, w l⟫)
      (by simp only [hw]; fun_prop) (by simp only [hw]; fun_prop) (by simp only [w0]; exact hin q hq)
  obtain ⟨l, hl, hl0⟩ := (E.and self_mem_nhdsWithin).exists
  refine (unimodalOutline (o := o) (u := w l) (α := α) (β := β) hV hcard (mem_union_left _ hi) (fun v hv => ?_) (by rw [wα]; exact one_pos)
    (by rw [wβ]; exact hl0) fun q hq h0 => ?_).isLocallyRupert
  · rcases mem_union.1 hv with hv | hv
    · exact Or.inl ⟨(vF v hv).2, by rw [(vF v hv).1]; exact (cF v hv).2.le⟩
    · exact Or.inr ⟨(vG v hv).1, by rw [(vG v hv).2]; exact (cG v hv).2.le⟩
  · rcases mem_union.1 hq with hq | hq
    · exact absurd h0 (by rw [(vF q hq).1]; exact (cF q hq).2.ne')
    · rw [wα, one_mul, one_mul, (vF i hi).1]; linarith [hl q hq]

/-- The least slope for which `h - a * r` is at most `x` on `S`. -/
noncomputable def slopeAt (S : Finset ℝ³) (hS : S.Nonempty) (r h : ℝ³ → ℝ) (x : ℝ) : ℝ := S.sup' hS fun p => (h p - x) / r p

section slopeAt
variable {S : Finset ℝ³} (hS : S.Nonempty)

theorem slopeAt_continuous : Continuous (slopeAt S hS r h) :=
  Continuous.finset_sup'_apply hS fun p _ => by fun_prop

theorem slopeAt_strictAnti (hr : ∀ p ∈ S, 0 < r p) : StrictAnti (slopeAt S hS r h) := fun x y hxy =>
  (sup'_lt_iff hS).2 fun p hp => lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith) (hr p hp)) (le_sup' (fun p => (h p - x) / r p) hp)

theorem le_slopeAt (hr : ∀ p ∈ S, 0 < r p) (x : ℝ) {p : ℝ³} (hp : p ∈ S) : h p - slopeAt S hS r h x * r p ≤ x := by
  have := (div_le_iff₀ (hr p hp)).1 (le_sup' (fun p => (h p - x) / r p) hp)
  change h p - x ≤ slopeAt S hS r h x * r p at this
  linarith

theorem exists_slopeAt (hr : ∀ p ∈ S, 0 < r p) (x : ℝ) : ∃ p ∈ S, h p - slopeAt S hS r h x * r p = x := by
  obtain ⟨p, hp, e⟩ := exists_mem_eq_sup' hS fun p => (h p - x) / r p
  refine ⟨p, hp, ?_⟩
  have e' : slopeAt S hS r h x = (h p - x) / r p := e
  rw [e', div_mul_cancel₀ _ (hr p hp).ne']; ring

theorem exists_slopeAt_pos (hr : ∀ p ∈ S, 0 < r p) : ∃ x₀, ∀ x ≤ x₀, 0 < slopeAt S hS r h x := by
  obtain ⟨p, hp⟩ := hS
  exact ⟨h p - 1, fun x hx => lt_of_lt_of_le (div_pos (by linarith) (hr p hp)) (le_sup' (fun p => (h p - x) / r p) hp)⟩

theorem exists_slopeAt_neg (hr : ∀ p ∈ S, 0 < r p) : ∃ x₀, ∀ x ≥ x₀, slopeAt S hS r h x < 0 := by
  obtain ⟨p, hp, hmax⟩ := S.exists_max_image h hS
  exact ⟨h p + 1, fun x hx => (sup'_lt_iff hS).2 fun q hq => div_neg_of_neg_of_pos (by linarith [hmax q hq]) (hr q hq)⟩

end slopeAt

theorem det_ne_zero (he : ⟪e, e⟫ = 1) (hf : ⟪f, f⟫ = 1) (hz : ⟪z, z⟫ = 1) (hez : ⟪e, z⟫ = 0) (hfz : ⟪f, z⟫ = 0) (h1 : ⟪e, f⟫ ≠ 1) (h2 : e ≠ -f) :
    det3 e f z ≠ 0 := by
  intro h0
  have e1 : det3 e f z * det3 e f z = ⟪e, e⟫ * (⟪f, f⟫ * ⟪z, z⟫ - ⟪f, z⟫ * ⟪f, z⟫) - ⟪e, f⟫ * (⟪e, f⟫ * ⟪z, z⟫ - ⟪f, z⟫ * ⟪e, z⟫) +
      ⟪e, z⟫ * (⟪e, f⟫ * ⟪f, z⟫ - ⟪f, f⟫ * ⟪e, z⟫) := by coords
  rw [h0, he, hf, hz, hez, hfz] at e1
  have e2 : (⟪e, f⟫ - 1) * (⟪e, f⟫ + 1) = 0 := by linarith
  have e3 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 h1)
  have e4 : ⟪e + f, e + f⟫ = 0 := by
    rw [inner_add_left, inner_add_right, inner_add_right, he, hf, real_inner_comm e f]; linarith
  exact h2 (eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 e4))

theorem det_exchange (e f z : ℝ³) : det3 f e z = -det3 e f z := by coords

theorem _root_.MinimalityExtra.twoDisjointFacesThatContainAllVerticesIsLocallyRupert : TwoDisjointFacesThatContainAllVerticesIsLocallyRupert := by
  intro F G o e f z r h s hV hcard hF hG he hf hz hez hfz hef cF cG hs hk hw
  have rF : ∀ p ∈ F, 0 < r p := fun p hp => (cF p hp).2
  have rG : ∀ p ∈ G, 0 < r p := fun p hp => (cG p hp).2
  have hze : ⟪z, e⟫ = 0 := by rw [real_inner_comm]; exact hez
  have hzf : ⟪z, f⟫ = 0 := by rw [real_inner_comm]; exact hfz
  have hfe : ⟪f, e⟫ = ⟪e, f⟫ := real_inner_comm _ _
  have hD : det3 e f z ≠ 0 := by
    refine det_ne_zero he hf hz hez hfz (fun h1 => ?_) hef
    obtain ⟨p, hp⟩ := hF
    obtain ⟨q, hq⟩ := hG
    obtain ⟨x1, x2⟩ := hw p hp q hq
    have := mul_nonneg hs (abs_nonneg (h p - h q))
    rw [h1] at x1 x2; linarith
  have hD' : det3 f e z ≠ 0 := by rw [det_exchange]; exact neg_ne_zero.2 hD
  have hV' : ConvexIndependent ℝ ((↑) : ↥(G ∪ F) → ℝ³) := by rw [union_comm]; exact hV
  -- depths in the two planes
  have inn : ∀ (g g' : ℝ³) (a : ℝ) (p : ℝ³), ⟪z, g'⟫ = 0 → ⟪g, z⟫ = 0 → p = o + r p • g' + h p • z → ⟪g + a • z, p - o⟫ = r p * ⟪g, g'⟫ + a * h p :=
    fun g g' a p h1 h2 h3 => by
      have e1 : p - o = r p • g' + h p • z := by conv_lhs => rw [h3]
                                                 module
      rw [e1]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, hz]; ring
  -- the slope with equal upper ends
  set sF := slopeAt F hF r h with hsF
  set sG := slopeAt G hG r h with hsG
  have cs : Continuous fun x => sF x + sG x := (slopeAt_continuous hF).add (slopeAt_continuous hG)
  obtain ⟨b, hb⟩ : ∃ b, sF b + sG b = 0 := by
    obtain ⟨x1, y1⟩ := exists_slopeAt_pos (h := h) hF rF
    obtain ⟨x2, y2⟩ := exists_slopeAt_pos (h := h) hG rG
    obtain ⟨x3, y3⟩ := exists_slopeAt_neg (h := h) hF rF
    obtain ⟨x4, y4⟩ := exists_slopeAt_neg (h := h) hG rG
    have h1 := y1 _ (min_le_left x1 x2)
    have h2 := y2 _ (min_le_right x1 x2)
    have h3 := y3 _ (le_max_left x3 x4)
    have h4 := y4 _ (le_max_right x3 x4)
    exact mem_range_of_exists_le_of_exists_ge cs ⟨max x3 x4, by linarith⟩ ⟨min x1 x2, by linarith⟩
  -- unimodal
  have unimodal : ∀ (F G : Finset ℝ³) (e f : ℝ³) (t : ℝ), ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³) → 3 ≤ (F ∪ G).card → det3 e f z ≠ 0 →
      ⟪e, e⟫ = 1 → ⟪e, z⟫ = 0 → ⟪z, e⟫ = 0 → ⟪z, f⟫ = 0 →
      (∀ p ∈ F, p = o + r p • e + h p • z ∧ 0 < r p) → (∀ q ∈ G, q = o + r q • f + h q • z ∧ 0 < r q) →
      (∃ p ∈ F, h p - t * r p = b) → (∀ q ∈ G, h q + t * r q ≤ b) → 0 ≤ t → ⟪e, f⟫ < t ^ 2 → IsLocallyRupert (F ∪ G) := by
    intro F G e f t hV hcard hD he hez hze hzf cF cG hi hq ht hkt
    obtain ⟨i, hi, hib⟩ := hi
    refine unimodalOutlineForTwoFacesIsLocallyRupert F G o e f z i r h t hV hcard hD cF cG hi fun q hq' => ?_
    rw [inn e f t q hzf hez (cG q hq').1, inn e e t i hze hez (cF i hi).1, he]
    have e1 : ⟪e + t • z, e + t • z⟫ = 1 + t ^ 2 := by
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, he, hez, hze, hz]; ring
    rw [e1]
    have e2 := mul_nonneg ht (sub_nonneg.2 (hq q hq'))
    have e3 := mul_pos (cG q hq').2 (sub_pos.2 hkt)
    have e4 : h i = b + t * r i := by linarith
    rw [e4]; linarith
  have tF := exists_slopeAt (h := h) hF rF b
  have tG := exists_slopeAt (h := h) hG rG b
  have uF := fun p hp => le_slopeAt (h := h) hF rF b (p := p) hp
  have uG := fun p hp => le_slopeAt (h := h) hG rG b (p := p) hp
  rw [← hsF] at tF uF
  rw [← hsG] at tG uG
  have hsGb : sG b = -sF b := by linarith
  rcases lt_or_ge ⟪e, f⟫ (sF b ^ 2) with hkt | hkt
  · rcases le_total 0 (sF b) with ht | ht
    · exact unimodal F G e f (sF b) hV hcard hD he hez hze hzf cF cG tF (fun q hq => by have := uG q hq; rw [hsGb] at this; linarith) ht hkt
    · rw [union_comm]
      exact unimodal G F f e (sG b) hV' (by rwa [union_comm]) hD' hf hfz hzf hze cG cF tG
        (fun q hq => by have := uF q hq; rw [hsGb]; linarith) (by linarith) (by rw [hfe, hsGb, neg_sq]; exact hkt)
  · -- both faces are deeper than the other one, seen along their own planes
    have hts : |sF b| ≤ s := abs_le_of_sq_le_sq (hkt.trans' le_rfl |>.trans hk) hs
    have sepF : ∀ p ∈ F, ∀ q ∈ G, ⟪e + sF b • z, q⟫ < ⟪e + sF b • z, p⟫ := fun p hp q hq => by
      have h1 := inn e f (sF b) q hzf hez (cG q hq).1
      have h2 := inn e e (sF b) p hze hez (cF p hp).1
      have h3 := (hw p hp q hq).1
      have h4 : -(sF b * (h p - h q)) ≤ s * |h p - h q| :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hts (abs_nonneg _))
      rw [inner_sub_right] at h1 h2
      rw [he] at h2; linarith
    have sepG : ∀ p ∈ G, ∀ q ∈ F, ⟪f + sG b • z, q⟫ < ⟪f + sG b • z, p⟫ := fun p hp q hq => by
      have h1 := inn f e (sG b) q hze hfz (cF q hq).1
      have h2 := inn f f (sG b) p hzf hfz (cG p hp).1
      have h3 := (hw q hq p hp).2
      have h4 : -(sF b * (h q - h p)) ≤ s * |h q - h p| :=
        (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hts (abs_nonneg _))
      rw [inner_sub_right] at h1 h2
      rw [hf] at h2; rw [hfe] at h1; rw [hsGb] at h1 h2 ⊢; linarith
    have push : ∀ {g : ℝ → ℝ} {C : ℝ → Prop}, Continuous g → StrictAnti g → (∀ᶠ y in 𝓝[≠] (g b), C y) → ∀ᶠ x in 𝓝[≠] b, C (g x) := fun hg ha hC =>
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hg.continuousAt.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with x hx using ha.injective.ne hx)).eventually hC
    have near : ∀ (g : ℝ → ℝ) (d p q : ℝ³), Continuous g → ⟪d + g b • z, q⟫ < ⟪d + g b • z, p⟫ → ∀ᶠ x in 𝓝[≠] b, ⟪d + g x • z, q⟫ < ⟪d + g x • z, p⟫ :=
      fun g d p q hg h0 => (ContinuousAt.eventually_lt (f := fun x => ⟪d + g x • z, q⟫) (g := fun x => ⟪d + g x • z, p⟫)
        (by fun_prop) (by fun_prop) h0).filter_mono nhdsWithin_le_nhds
    have kF := slopeAt_continuous (r := r) (h := h) hF
    have kG := slopeAt_continuous (r := r) (h := h) hG
    have aF := slopeAt_strictAnti (h := h) hF rF
    have aG := slopeAt_strictAnti (h := h) hG rG
    obtain ⟨x, ⟨n1, n2⟩, ⟨n3, n4⟩, n5, n6⟩ := (((push kF aF (nice_ev cF _)).and (push kG aG (nice_ev cG _))).and
      ((((eventually_all_finset F).2 fun p hp => (eventually_all_finset G).2 fun q hq => near sF e p q kF (sepF p hp q hq)).and
        ((eventually_all_finset G).2 fun p hp => (eventually_all_finset F).2 fun q hq => near sG f p q kG (sepG p hp q hq))).and
        ((push kF aF (injective_ev cF _)).and (push kG aG (injective_ev cG _))))).exists
    -- two points in the longer face
    have two : ∀ (F G : Finset ℝ³) (a c : ℝ), 3 ≤ (F ∪ G).card → F.Nonempty → (∀ q ∈ G, (∃ p ∈ F, h q - c * r q ≤ h p - a * r p) ∧ ∃ p ∈ F, h p - a * r p ≤ h q - c * r q) →
        (∀ p ∈ G, ∀ q ∈ G, p ≠ q → h p - c * r p ≠ h q - c * r q) → ∃ p ∈ F, ∃ q ∈ F, p ≠ q := by
      intro F G a c h3 hF hin hinj
      by_contra! hc
      have c1 : F.card ≤ 1 := card_le_one.2 hc
      have c2 : G.card ≤ 1 := card_le_one.2 fun p hp q hq => by
        by_contra hne
        obtain ⟨⟨p1, m1, y1⟩, p2, m2, y2⟩ := hin p hp
        obtain ⟨⟨p3, m3, y3⟩, p4, m4, y4⟩ := hin q hq
        rw [hc p2 m2 p1 m1] at y2
        rw [hc p3 m3 p1 m1] at y3
        rw [hc p4 m4 p1 m1] at y4
        exact hinj p hp q hq hne (by linarith)
      have := card_union_le F G
      omega
    obtain ⟨A, hA, hAx⟩ := exists_slopeAt (h := h) hF rF x
    obtain ⟨A', hA', hAx'⟩ := exists_slopeAt (h := h) hG rG x
    obtain ⟨B, hB, hBx⟩ := F.exists_min_image (fun p => h p - sF x * r p) hF
    obtain ⟨B', hB', hBx'⟩ := G.exists_min_image (fun p => h p - sG x * r p) hG
    rcases le_total (h B - sF x * r B) (h B' - sG x * r B') with hle | hle
    · have hin : ∀ q ∈ G, (∃ p ∈ F, h q - sG x * r q ≤ h p - sF x * r p) ∧ ∃ p ∈ F, h p - sF x * r p ≤ h q - sG x * r q := fun q hq =>
        ⟨⟨A, hA, (le_slopeAt hG rG x hq).trans hAx.ge⟩, B, hB, hle.trans (hBx' q hq)⟩
      exact (weak hD hG (two F G _ _ hcard hF hin n6) cF cG hin n3 n1
        fun q hq q' hq' h' => by_contra fun hne => n6 q hq q' hq' hne h').isLocallyRupert
    · have hin : ∀ q ∈ F, (∃ p ∈ G, h q - sF x * r q ≤ h p - sG x * r p) ∧ ∃ p ∈ G, h p - sG x * r p ≤ h q - sF x * r q := fun q hq =>
        ⟨⟨A', hA', (le_slopeAt hF rF x hq).trans hAx'.ge⟩, B', hB', hle.trans (hBx q hq)⟩
      rw [union_comm]
      exact (weak hD' hF (two G F _ _ (by rwa [union_comm]) hG hin n5) cG cF hin n4 n2
        fun q hq q' hq' h' => by_contra fun hne => n5 q hq q' hq' hne h').isLocallyRupert

theorem _root_.MinimalityExtra.twoDisjointFacesFarFromTheirLineIsLocallyRupert : TwoDisjointFacesFarFromTheirLineIsLocallyRupert := by
  intro F G o e f z r h ρ L W hV hcard hF hG he hf hz hez hfz hef cF cG hρ hb hk
  have b1 : ∀ v ∈ F ∪ G, 0 < r v := fun v hv => hρ.trans_le (hb v hv).1
  refine twoDisjointFacesThatContainAllVerticesIsLocallyRupert F G o e f z r h √⟪e, f⟫ hV hcard hF hG he hf hz hez hfz hef
    (fun p hp => ⟨cF p hp, b1 p (mem_union_left _ hp)⟩) (fun q hq => ⟨cG q hq, b1 q (mem_union_right _ hq)⟩) (Real.sqrt_nonneg _) ?_ fun p hp q hq => ?_
  · rcases le_total ⟪e, f⟫ 0 with h0 | h0
    · exact h0.trans (sq_nonneg _)
    · rw [Real.sq_sqrt h0]
  · have mp : p ∈ F ∪ G := mem_union_left _ hp
    have mq : q ∈ F ∪ G := mem_union_right _ hq
    rcases le_or_gt ⟪e, f⟫ 0 with h0 | h0
    · rw [Real.sqrt_eq_zero_of_nonpos h0, zero_mul, add_zero, add_zero]
      exact ⟨(mul_nonpos_of_nonpos_of_nonneg h0 (b1 q mq).le).trans_lt (b1 p mp), (mul_nonpos_of_nonpos_of_nonneg h0 (b1 p mp).le).trans_lt (b1 q mq)⟩
    · have hk' := hk.resolve_left (not_le.2 h0)
      have h1 := mul_le_mul_of_nonneg_left (hb p mp).2.1 h0.le
      have h2 := mul_le_mul_of_nonneg_left (hb q mq).2.1 h0.le
      have h3 : √⟪e, f⟫ * |h p - h q| ≤ √⟪e, f⟫ * W :=
        mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨(hb p mp).2.2 q mq, (hb q mq).2.2 p mp⟩) (Real.sqrt_nonneg _)
      exact ⟨by linarith [(hb p mp).1], by linarith [(hb q mq).1]⟩

theorem _root_.MinimalityExtra.twoDisjointFacesAtARightAngleIsLocallyRupert : TwoDisjointFacesAtARightAngleIsLocallyRupert := by
  intro V m n a b hV hcard hm hn hmn hF hG hv
  classical
  have hnm : ⟪n, m⟫ = 0 := by rw [real_inner_comm]; exact hmn
  have hM : 0 < ⟪m, m⟫ := real_inner_self_pos.2 hm
  have hN : 0 < ⟪n, n⟫ := real_inner_self_pos.2 hn
  -- unit vectors
  have unit : ∀ x : ℝ³, x ≠ 0 → ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫ = 1 := fun x hx => by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 hx]
  set c := cross m n with hc
  have cm : ⟪c, m⟫ = 0 := by rw [hc]; coords
  have cn : ⟪c, n⟫ = 0 := by rw [hc]; coords
  have cc : ⟪c, c⟫ = ⟪m, m⟫ * ⟪n, n⟫ - ⟪m, n⟫ * ⟪m, n⟫ := by rw [hc]; coords
  have c0 : c ≠ 0 := fun h0 => by
    rw [h0, inner_zero_left, hmn] at cc; linarith only [cc, mul_pos hM hN]
  have span : ∀ v : ℝ³, v = (⟪m, v⟫ / ⟪m, m⟫) • m + (⟪n, v⟫ / ⟪n, n⟫) • n + (⟪c, v⟫ / ⟪c, c⟫) • c := by
    intro v
    set x := v - ((⟪m, v⟫ / ⟪m, m⟫) • m + (⟪n, v⟫ / ⟪n, n⟫) • n + (⟪c, v⟫ / ⟪c, c⟫) • c) with hx
    have mc : ⟪m, c⟫ = 0 := by rw [real_inner_comm]; exact cm
    have nc : ⟪n, c⟫ = 0 := by rw [real_inner_comm]; exact cn
    have hC : ⟪c, c⟫ ≠ 0 := (real_inner_self_pos.2 c0).ne'
    have x1 : ⟪m, x⟫ = 0 := by
      rw [hx]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hmn, mc]; field_simp; ring
    have x2 : ⟪n, x⟫ = 0 := by
      rw [hx]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hnm, nc]; field_simp; ring
    have x3 : ⟪c, x⟫ = 0 := by
      rw [hx]; simp only [inner_sub_right, inner_add_right, real_inner_smul_right, cm, cn]; field_simp; ring
    have x4 : x = 0 := by
      have hz : cross m n ≠ 0 := c0
      obtain ⟨d, hd⟩ := LevelLine.eq_smul_cross (m := x) (u := m) (d := n) hz (by rw [real_inner_comm]; exact x1) (by rw [real_inner_comm]; exact x2)
      rw [← hc] at hd
      rw [hd, real_inner_smul_right] at x3
      rw [hd, (mul_eq_zero.1 x3).resolve_right hC, zero_smul]
    exact sub_eq_zero.1 x4
  set F := V.filter fun v => ⟪m, v⟫ = a with hFd
  set G := V.filter fun v => ⟪n, v⟫ = b with hGd
  have hFG : F ∪ G = V := by
    ext v
    simp only [hFd, hGd, mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      rcases hv v h with h' | h'
      · exact Or.inl ⟨h, h'.1⟩
      · exact Or.inr ⟨h, h'.2⟩
  have nm : 0 < ‖m‖ := norm_pos_iff.2 hm
  have nn : 0 < ‖n‖ := norm_pos_iff.2 hn
  have nc : 0 < ‖c‖ := norm_pos_iff.2 c0
  have MM : ⟪m, m⟫ = ‖m‖ ^ 2 := real_inner_self_eq_norm_sq m
  have NN : ⟪n, n⟫ = ‖n‖ ^ 2 := real_inner_self_eq_norm_sq n
  have CC : ⟪c, c⟫ = ‖c‖ ^ 2 := real_inner_self_eq_norm_sq c
  set o : ℝ³ := (a / ⟪m, m⟫) • m + (b / ⟪n, n⟫) • n with ho
  set e : ℝ³ := -(‖n‖⁻¹ • n) with he
  set f : ℝ³ := -(‖m‖⁻¹ • m) with hf
  set z : ℝ³ := ‖c‖⁻¹ • c with hz
  set r : ℝ³ → ℝ := fun v => if ⟪m, v⟫ = a then (b - ⟪n, v⟫) / ‖n‖ else (a - ⟪m, v⟫) / ‖m‖ with hr
  have ef : ⟪e, f⟫ = 0 := by
    rw [he, hf, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, hnm, mul_zero, mul_zero]
  have main := twoDisjointFacesThatContainAllVerticesIsLocallyRupert F G o e f z r (fun v => ⟪c, v⟫ / ‖c‖) 0 (by rw [hFG]; exact hV) (by rw [hFG]; exact hcard)
    (by obtain ⟨v, h1, h2⟩ := hF; exact ⟨v, mem_filter.2 ⟨h1, h2⟩⟩) (by obtain ⟨v, h1, h2⟩ := hG; exact ⟨v, mem_filter.2 ⟨h1, h2⟩⟩)
    (by rw [he, inner_neg_neg]; exact unit n hn) (by rw [hf, inner_neg_neg]; exact unit m hm) (unit c c0)
    (by rw [he, hz, inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm, cn]; simp)
    (by rw [hf, hz, inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm, cm]; simp)
    (fun h => by
      have h1 : ⟪e, f⟫ = -⟪f, f⟫ := by rw [h, inner_neg_left]
      rw [ef, hf, inner_neg_neg, unit m hm] at h1; norm_num at h1)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h3 : ⟪n, p⟫ < b := by
        rcases hv p h1 with h' | h'
        · exact h'.2
        · exact absurd h2 h'.1.ne
      have er : r p = (b - ⟪n, p⟫) / ‖n‖ := by simp only [hr, ite_eq_left h2]
      rw [er]
      refine ⟨?_, div_pos (by linarith) nn⟩
      conv_lhs => rw [span p]
      rw [h2, ho, he, hz, MM, NN, CC, smul_neg, smul_smul, smul_smul]
      have e1 : ⟪n, p⟫ / ‖n‖ ^ 2 = b / ‖n‖ ^ 2 - (b - ⟪n, p⟫) / ‖n‖ * ‖n‖⁻¹ := by field_simp; ring
      have e2 : ⟪c, p⟫ / ‖c‖ ^ 2 = ⟪c, p⟫ / ‖c‖ * ‖c‖⁻¹ := by field_simp
      rw [e1, e2]; module)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      have h3 : ⟪m, p⟫ < a := by
        rcases hv p h1 with h' | h'
        · exact absurd h2 h'.2.ne
        · exact h'.1
      have er : r p = (a - ⟪m, p⟫) / ‖m‖ := by simp only [hr, ite_eq_right h3.ne]
      rw [er]
      refine ⟨?_, div_pos (by linarith) nm⟩
      conv_lhs => rw [span p]
      rw [h2, ho, hf, hz, MM, NN, CC, smul_neg, smul_smul, smul_smul]
      have e1 : ⟪m, p⟫ / ‖m‖ ^ 2 = a / ‖m‖ ^ 2 - (a - ⟪m, p⟫) / ‖m‖ * ‖m‖⁻¹ := by field_simp; ring
      have e2 : ⟪c, p⟫ / ‖c‖ ^ 2 = ⟪c, p⟫ / ‖c‖ * ‖c‖⁻¹ := by field_simp
      rw [e1, e2]; module)
    le_rfl (by rw [ef]; norm_num) (fun p hp q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hq
      rw [ef, zero_mul, zero_mul, zero_mul, add_zero]
      constructor
      · simp only [hr, ite_eq_left h2]
        refine div_pos ?_ nn
        rcases hv p h1 with h' | h'
        · linarith [h'.2]
        · exact absurd h2 h'.1.ne
      · rcases hv q h3 with h' | h'
        · exact absurd h4 h'.2.ne
        · simp only [hr, ite_eq_right h'.1.ne]
          exact div_pos (by linarith [h'.1]) nm)
  rwa [hFG] at main

end CoveringPair

end MinimalityExtra
