module

public import MinimalityExtra
public import MinimalityExtra.Hinge

/-!
# Two vertices with all others between their walls

If all vertices off the line `pq` are strictly between the planes through `p` and `q` perpendicular to `pq`, then `p`
and `q` are the ends of the shadow in every view perpendicular to `pq`. So the turn about `pq` moves the outline inward if the
depth has the same sign as the height (`widestPairIsLocallyRupert`, from `hingeIsLocallyRupert`). For a straight
bipyramid there is such a view close to the direction perpendicular to `AB`, with one kind of exception
(`straightBipyramidIsLocallyRupert`).
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra

namespace WidestPair

/-- Prove a polynomial identity between inner products and cross products. -/
local macro "coords" : tactic => `(tactic| (
  simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring))

/-- The inner product in the orthogonal basis `d`, `u × d`, `u`. -/
theorem inner_basis {m u d : ℝ³} (x : ℝ³) (hmu : ⟪m, u⟫ = 0) (hud : ⟪u, d⟫ = 0) :
    ⟪u, u⟫ * ⟪d, d⟫ * ⟪m, x⟫ = ⟪u, u⟫ * (⟪d, x⟫ * ⟪m, d⟫) + ⟪m, cross u d⟫ * ⟪cross u d, x⟫ := by
  have e : (⟪u, u⟫ * ⟪d, d⟫ - ⟪u, d⟫ * ⟪u, d⟫) * ⟪m, x⟫ = ⟪m, cross u d⟫ * ⟪cross u d, x⟫ +
      (⟪u, x⟫ * ⟪d, d⟫ - ⟪d, x⟫ * ⟪u, d⟫) * ⟪m, u⟫ + (⟪d, x⟫ * ⟪u, u⟫ - ⟪u, x⟫ * ⟪u, d⟫) * ⟪m, d⟫ := by coords
  rw [hmu, hud] at e
  linear_combination e

/-- On the screen, the turn about `d` moves a point up or down, and the speed is the depth. -/
theorem inner_turn {m u d : ℝ³} (x : ℝ³) (hmu : ⟪m, u⟫ = 0) (hud : ⟪u, d⟫ = 0) :
    ⟪u, u⟫ * ⟪m, cross d x⟫ = -(⟪m, cross u d⟫ * ⟪u, x⟫) := by
  have e : ⟪u, u⟫ * ⟪m, cross d x⟫ = ⟪m, u⟫ * ⟪u, cross d x⟫ - ⟪m, cross u d⟫ * ⟪u, x⟫ +
      ⟪u, d⟫ * ⟪m, cross u x⟫ := by coords
  rw [hmu, hud] at e
  linear_combination e

theorem norm_cross {u d : ℝ³} (hud : ⟪u, d⟫ = 0) : ⟪cross u d, cross u d⟫ = ⟪u, u⟫ * ⟪d, d⟫ := by
  have e : ⟪cross u d, cross u d⟫ = ⟪u, u⟫ * ⟪d, d⟫ - ⟪u, d⟫ * ⟪u, d⟫ := by coords
  rw [e, hud]; ring

theorem self_pos {x : ℝ³} (h : x ≠ 0) : 0 < ⟪x, x⟫ := real_inner_self_pos.2 h

theorem eq_zero_of_basis {m u d : ℝ³} (hu : u ≠ 0) (hd : d ≠ 0) (hud : ⟪u, d⟫ = 0) (h1 : ⟪m, u⟫ = 0)
    (h2 : ⟪m, d⟫ = 0) (h3 : ⟪m, cross u d⟫ = 0) : m = 0 := by
  have e := inner_basis m h1 hud
  rw [h2, h3, mul_zero, mul_zero, zero_mul, add_zero] at e
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (mul_pos (self_pos hu) (self_pos hd)).ne')

/-- A support line at a point between the walls has the shadow of the segment from `0` to `d` on its inner side, so
its normal points up at a point above the segment and down at a point below. -/
theorem normal_sign {m u d x : ℝ³} (hu : u ≠ 0) (hm : m ≠ 0) (hmu : ⟪m, u⟫ = 0) (hud : ⟪u, d⟫ = 0)
    (h0 : 0 < ⟪d, x⟫) (h1 : ⟪d, x⟫ < ⟪d, d⟫) (hp : 0 ≤ ⟪m, x⟫) (hq : ⟪m, d⟫ ≤ ⟪m, x⟫)
    (hx : ⟪cross u d, x⟫ ≠ 0) : 0 < ⟪m, cross u d⟫ * ⟪cross u d, x⟫ := by
  have hU := self_pos hu
  have hD : 0 < ⟪d, d⟫ := h0.trans h1
  have hd : d ≠ 0 := by rintro rfl; simp at hD
  have e := inner_basis x hmu hud
  have e' : ⟪m, cross u d⟫ * ⟪cross u d, x⟫ = ⟪u, u⟫ * (⟪d, d⟫ * ⟪m, x⟫ - ⟪d, x⟫ * ⟪m, d⟫) := by
    linear_combination -e
  have key : 0 ≤ ⟪d, d⟫ * ⟪m, x⟫ - ⟪d, x⟫ * ⟪m, d⟫ ∧
      (⟪d, d⟫ * ⟪m, x⟫ - ⟪d, x⟫ * ⟪m, d⟫ = 0 → ⟪m, d⟫ = 0) := by
    have e2 : ⟪d, d⟫ * ⟪m, x⟫ - ⟪d, x⟫ * ⟪m, d⟫ =
        (⟪d, d⟫ - ⟪d, x⟫) * ⟪m, x⟫ + ⟪d, x⟫ * (⟪m, x⟫ - ⟪m, d⟫) := by ring
    have a1 := mul_nonneg (sub_pos.2 h1).le hp
    have a2 := mul_nonneg h0.le (sub_nonneg.2 hq)
    refine ⟨by rw [e2]; exact add_nonneg a1 a2, fun h => ?_⟩
    have b1 : (⟪d, d⟫ - ⟪d, x⟫) * ⟪m, x⟫ = 0 := by linarith
    have b2 : ⟪d, x⟫ * (⟪m, x⟫ - ⟪m, d⟫) = 0 := by linarith
    have c1 := (mul_eq_zero.1 b1).resolve_left (sub_pos.2 h1).ne'
    have c2 := (mul_eq_zero.1 b2).resolve_left h0.ne'
    linarith
  refine lt_of_le_of_ne (by rw [e']; exact mul_nonneg hU.le key.1) fun h => hm ?_
  have h3 : ⟪m, cross u d⟫ = 0 := (mul_eq_zero.1 h.symm).resolve_right hx
  rw [e'] at h
  exact eq_zero_of_basis hu hd hud hmu (key.2 ((mul_eq_zero.1 h.symm).resolve_left hU.ne')) h3

theorem cross_smul_left' (c : ℝ) (a b : ℝ³) : cross (c • a) b = c • cross a b := by
  ext i; fin_cases i <;> simp [cross] <;> ring

theorem isLocallyRupert_of_widestPair : WidestPairIsLocallyRupert := by
  intro V p q u σ hp hq hu hud hoff hslab hrim
  -- the sense of the turn
  have turn : ∀ m : ℝ³, m ≠ 0 → ⟪m, u⟫ = 0 → ∀ v ∈ V, (∀ w ∈ V, ⟪m, w⟫ ≤ ⟪m, v⟫) →
      cross (q - p) (v - p) = 0 ∨ ⟪m, cross (σ • (q - p)) (v - p)⟫ < 0 := by
    intro m hm hmu v hv hmax
    by_cases h0 : cross (q - p) (v - p) = 0
    · exact Or.inl h0
    refine Or.inr ?_
    have h1 := (hrim m hm hmu v hv hmax).resolve_left h0
    obtain ⟨h2, h3⟩ := hslab v hv h0
    have e3 : ⟪q - p, v - q⟫ = ⟪q - p, v - p⟫ - ⟪q - p, q - p⟫ := by rw [← inner_sub_right]; congr 1; abel
    have hx : ⟪cross u (q - p), v - p⟫ ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have h4 := normal_sign hu hm hmu hud h2 (by linarith)
      (by rw [inner_sub_right]; linarith [hmax p hp])
      (by rw [inner_sub_right, inner_sub_right]; linarith [hmax q hq]) hx
    have h5 := inner_turn (v - p) hmu hud
    rw [cross_smul_left', real_inner_smul_right]
    have h6 : 0 < σ * (⟪m, cross u (q - p)⟫ * ⟪u, v - p⟫) := by
      have h7 := mul_pos h1 h4
      have e : σ * (⟪cross u (q - p), v - p⟫ * ⟪u, v - p⟫) * (⟪m, cross u (q - p)⟫ * ⟪cross u (q - p), v - p⟫) =
        (⟪cross u (q - p), v - p⟫ * ⟪cross u (q - p), v - p⟫) * (σ * (⟪m, cross u (q - p)⟫ * ⟪u, v - p⟫)) := by ring
      rw [e] at h7
      exact (pos_iff_pos_of_mul_pos h7).1 (mul_self_pos.2 hx)
    have h8 : ⟪u, u⟫ * (σ * ⟪m, cross (q - p) (v - p)⟫) < 0 := by
      have : ⟪u, u⟫ * (σ * ⟪m, cross (q - p) (v - p)⟫) = -(σ * (⟪m, cross u (q - p)⟫ * ⟪u, v - p⟫)) := by
        linear_combination σ * h5
      linarith
    exact (pos_iff_neg_of_mul_neg h8).1 (self_pos hu)
  by_cases hσ : σ = 0
  · -- this does not occur: the highest or the lowest vertices are off the line
    exfalso
    obtain ⟨v₀, hv₀, h₀⟩ := hoff
    have hd : q - p ≠ 0 := by rintro h; rw [h] at h₀; exact h₀ (by ext i; fin_cases i <;> simp [cross])
    have hw : cross u (q - p) ≠ 0 := by
      intro h
      have := norm_cross hud
      rw [h, inner_zero_left] at this
      exact (mul_pos (self_pos hu) (self_pos hd)).ne this
    have hwu : ⟪cross u (q - p), u⟫ = 0 := by coords
    have on : ∀ v : ℝ³, cross (q - p) (v - p) = 0 → ⟪cross u (q - p), v - p⟫ = 0 := fun v h => by
      have e : ⟪cross u (q - p), v - p⟫ = ⟪u, cross (q - p) (v - p)⟫ := by coords
      rw [e, h, inner_zero_right]
    obtain ⟨τ, hτ, h1⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ 0 ≤ τ * ⟪cross u (q - p), v₀ - p⟫ := by
      rcases le_total 0 ⟪cross u (q - p), v₀ - p⟫ with h | h
      · exact ⟨1, one_ne_zero, by linarith⟩
      · exact ⟨-1, by norm_num, by linarith⟩
    have hmu : ⟪τ • cross u (q - p), u⟫ = 0 := by rw [real_inner_smul_left, hwu, mul_zero]
    have hoffmax : ∀ v ∈ V, (∀ w ∈ V, ⟪τ • cross u (q - p), w⟫ ≤ ⟪τ • cross u (q - p), v⟫) →
        cross (q - p) (v - p) = 0 := fun v hv hmax =>
      (hrim _ (smul_ne_zero hτ hw) hmu v hv hmax).resolve_right (by rw [hσ, zero_mul]; exact lt_irrefl 0)
    obtain ⟨v₁, hv₁, hmax⟩ := V.exists_max_image (fun v => ⟪τ • cross u (q - p), v⟫) ⟨p, hp⟩
    have h2 := on v₁ (hoffmax v₁ hv₁ hmax)
    refine h₀ (hoffmax v₀ hv₀ fun w hw' => (hmax w hw').trans ?_)
    rw [inner_sub_right] at h1 h2
    rw [real_inner_smul_left, real_inner_smul_left]
    linear_combination h1 + τ * h2
  · refine hingeIsLocallyRupert V u p (σ • (q - p)) hu ?_ fun m hm hmu v hv hmax => ?_
    · obtain ⟨v, hv, h⟩ := hoff
      exact ⟨v, hv, by rw [cross_smul_left']; exact smul_ne_zero hσ h⟩
    · rcases turn m hm hmu v hv hmax with h | h
      · exact Or.inl (by rw [cross_smul_left', h, smul_zero])
      · exact Or.inr h

/-- The signs for a small tilt `k` of the direction `b`: the order of the heights does not change, except for ties. -/
theorem small_tilt (W : Finset ℝ³) (X Y : ℝ³ → ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℝ, |k| ≤ η → (∀ v ∈ W, ∀ c ∈ W, X c < X v → D * X c + k * Y c < D * X v + k * Y v) ∧
      ∀ v ∈ W, (0 < X v → 0 < D * X v + k * Y v) ∧ (X v < 0 → D * X v + k * Y v < 0) := by
  have cont : ∀ v, Continuous fun k : ℝ => D * X v + k * Y v := fun v => by fun_prop
  have ev : ∀ᶠ k : ℝ in 𝓝 0, (∀ v ∈ W, ∀ c ∈ W, X c < X v → D * X c + k * Y c < D * X v + k * Y v) ∧
      ∀ v ∈ W, (0 < X v → 0 < D * X v + k * Y v) ∧ (X v < 0 → D * X v + k * Y v < 0) := by
    refine ((eventually_all_finset W).2 fun v _ => (eventually_all_finset W).2 fun c _ => ?_).and
      ((eventually_all_finset W).2 fun v _ => ?_)
    · by_cases h : X c < X v
      · have := (cont c).continuousAt.eventually_lt (cont v).continuousAt (x₀ := 0)
          (by simpa using mul_lt_mul_of_pos_left h hD)
        exact this.mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · refine Eventually.and ?_ ?_
      · by_cases h : 0 < X v
        · have := continuousAt_const.eventually_lt (cont v).continuousAt (x₀ := 0) (f := fun _ => (0 : ℝ))
            (by simpa using mul_pos hD h)
          exact this.mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h' => absurd h' h
      · by_cases h : X v < 0
        · have := (cont v).continuousAt.eventually_lt continuousAt_const (x₀ := 0) (g := fun _ => (0 : ℝ))
            (by simpa using mul_neg_of_pos_of_neg hD h)
          exact this.mono fun _ h _ => h
        · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ev
  exact ⟨ε / 2, by positivity, fun k hk => h (by rw [Real.dist_eq, sub_zero]; linarith)⟩

theorem isLocallyRupert_of_straightBipyramid : StraightBipyramidIsLocallyRupert := by
  classical
  intro V p q A B hp hq hpq hA hplane hB hBp hBq hBA hfar hside
  obtain ⟨a, a', ha, ha', haa, rfl⟩ := hA
  set A := a • p + a' • q with hAdef
  obtain ⟨d, hd⟩ : ∃ d, d = q - p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B - A := ⟨_, rfl⟩
  have hd0 : d ≠ 0 := by rw [hd]; exact sub_ne_zero.2 hpq.symm
  have hb0 : b ≠ 0 := by rw [hb]; exact sub_ne_zero.2 hBA
  have hD := self_pos hd0
  have hβ := self_pos hb0
  have hApd : A - p = a' • d := by
    rw [hAdef, hd, show a = 1 - a' by linarith]; module
  have hAqd : A - q = -(a • d) := by
    rw [hAdef, hd, show a' = 1 - a by linarith]; module
  rw [← hb] at hfar hside
  rw [← hd] at hplane
  have hdb : ⟪d, b⟫ = 0 := by rw [hb]; exact hplane B hB hBp hBq
  have hbd : ⟪b, d⟫ = 0 := by rw [real_inner_comm]; exact hdb
  obtain ⟨g, hg⟩ : ∃ g, g = cross d b := ⟨_, rfl⟩
  have hgd : ⟪g, d⟫ = 0 := by rw [hg]; coords
  have hgb : ⟪g, b⟫ = 0 := by rw [hg]; coords
  have hgg : 0 < ⟪g, g⟫ := by rw [hg, norm_cross hdb]; exact mul_pos hD hβ
  -- a point of the plane is given by its two coordinates
  have line : ∀ z : ℝ³, ⟪d, z⟫ = 0 → ⟪g, z⟫ = 0 → ⟪b, b⟫ • z = ⟪b, z⟫ • b := by
    intro z h1 h2
    have h3 : ⟪b, b⟫ • z - ⟪b, z⟫ • b = 0 := by
      refine eq_zero_of_basis hd0 hb0 hdb ?_ ?_ ?_
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hbd, real_inner_comm d z, h1]; ring
      · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm b z]; ring
      · rw [← hg, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm g z, h2,
          real_inner_comm g b, hgb]; ring
    exact sub_eq_zero.1 h3
  set W := V.filter fun v => ⟪d, v - A⟫ = 0 with hW
  have hBW : B ∈ W := mem_filter.2 ⟨hB, hplane B hB hBp hBq⟩
  have hXp : ⟪b, p - A⟫ = 0 := by
    rw [← neg_sub, hApd, inner_neg_right, real_inner_smul_right, hbd]; ring
  have hXq : ⟪b, q - A⟫ = 0 := by
    rw [← neg_sub, hAqd, neg_neg, real_inner_smul_right, hbd]; ring
  -- the lowest vertices are on one side of the line `A B`
  have hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v ∈ W, ⟪b, v - A⟫ ≤ 0 → (∀ c ∈ W, ⟪b, v - A⟫ ≤ ⟪b, c - A⟫) →
      0 ≤ s * ⟪g, v - A⟫ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc, hc0, hcl, hc1⟩ := hcon 1 (Or.inl rfl)
    obtain ⟨e, he, he0, hel, he1⟩ := hcon (-1) (Or.inr rfl)
    have hc2 : ⟪g, c - A⟫ < 0 := by linarith
    have he2 : 0 < ⟪g, e - A⟫ := by linarith
    have hYp : ⟪g, p - A⟫ = 0 := by
      rw [← neg_sub, hApd, inner_neg_right, real_inner_smul_right, hgd]; ring
    have hYq : ⟪g, q - A⟫ = 0 := by
      rw [← neg_sub, hAqd, neg_neg, real_inner_smul_right, hgd]; ring
    have hX : ⟪b, c - A⟫ = ⟪b, e - A⟫ := le_antisymm (hcl e he) (hel c hc)
    have hlow : ∀ w ∈ V, ⟪b, c⟫ ≤ ⟪b, w⟫ := by
      intro w hw
      have : ⟪b, c - A⟫ ≤ ⟪b, w - A⟫ := by
        by_cases h1 : w = p
        · rw [h1, hXp]; exact hc0
        by_cases h2 : w = q
        · rw [h2, hXq]; exact hc0
        exact hcl w (mem_filter.2 ⟨hw, hplane w hw h1 h2⟩)
      rw [inner_sub_right, inner_sub_right] at this
      linarith
    have hpos : 0 < ⟪g, e - A⟫ - ⟪g, c - A⟫ := by linarith
    obtain ⟨l, hl⟩ : ∃ l, l = (⟪g, e - A⟫ - ⟪g, c - A⟫)⁻¹ * ⟪g, e - A⟫ := ⟨_, rfl⟩
    obtain ⟨l', hl'⟩ : ∃ l', l' = (⟪g, e - A⟫ - ⟪g, c - A⟫)⁻¹ * -⟪g, c - A⟫ := ⟨_, rfl⟩
    have hll : l + l' = 1 := by rw [hl, hl', ← mul_add, ← sub_eq_add_neg, inv_mul_cancel₀ hpos.ne']
    have hz := line (l • (c - A) + l' • (e - A))
      (by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, (mem_filter.1 hc).2,
            (mem_filter.1 he).2]; ring)
      (by rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hl, hl']; ring)
    refine hside c (mem_filter.1 hc).1 e (mem_filter.1 he).1 ?_ ?_ ?_ ?_ ?_ hlow ?_
      (⟪b, b⟫⁻¹ * ⟪b, l • (c - A) + l' • (e - A)⟫)
      ⟨l, l', by rw [hl]; exact mul_pos (inv_pos.2 hpos) he2,
        by rw [hl']; exact mul_pos (inv_pos.2 hpos) (neg_pos.2 hc2), hll, ?_⟩
    · rintro rfl; exact hc2.ne hYp
    · rintro rfl; exact hc2.ne hYq
    · rintro rfl; exact he2.ne' hYp
    · rintro rfl; exact he2.ne' hYq
    · rintro rfl; exact lt_asymm hc2 he2
    · rw [show e - c = (e - A) - (c - A) by abel, inner_sub_right, hX, sub_self]
    · rw [mul_smul, ← hz, inv_smul_smul₀ hβ.ne', show l' = 1 - l by linarith only [hll]]; module
  obtain ⟨s, hs1, hs⟩ := hs
  obtain ⟨η, hη, hsmall⟩ := small_tilt W (fun v => ⟪b, v - A⟫) (fun v => ⟪g, v - A⟫) hD
  obtain ⟨k, hk⟩ : ∃ k, k = s * η := ⟨_, rfl⟩
  have hk0 : 0 < k * k := by rcases hs1 with h | h <;> rw [hk, h] <;> nlinarith only [hη]
  obtain ⟨hord, hsgn⟩ := hsmall k (by rcases hs1 with h | h <;> rw [hk, h] <;> simp [abs_of_pos hη])
  -- the view
  obtain ⟨u, hu⟩ : ∃ u, u = g - k • b := ⟨_, rfl⟩
  have hud : ⟪u, d⟫ = 0 := by rw [hu, inner_sub_left, real_inner_smul_left, hgd, hbd]; ring
  have hu0 : u ≠ 0 := by
    intro h
    have : ⟪g, u⟫ = ⟪g, g⟫ := by rw [hu, inner_sub_right, real_inner_smul_right, hgb]; ring
    rw [h, inner_zero_right] at this
    exact hgg.ne this
  have hheight : ∀ z : ℝ³, ⟪cross u d, z⟫ = ⟪d, d⟫ * ⟪b, z⟫ + k * ⟪g, z⟫ := by
    intro z
    have e : ⟪cross u d, z⟫ = ⟪d, d⟫ * ⟪b, z⟫ + k * ⟪g, z⟫ - ⟪d, b⟫ * ⟪d, z⟫ := by rw [hu, hg]; coords
    rw [e, hdb]; ring
  have hdepth : ∀ z : ℝ³, ⟪u, z⟫ = ⟪g, z⟫ - k * ⟪b, z⟫ := by
    intro z; rw [hu, inner_sub_left, real_inner_smul_left]
  have hvp : ∀ v : ℝ³, v - p = (v - A) + a' • d := fun v => by rw [← hApd]; abel
  have hwd : ⟪cross u d, d⟫ = 0 := by coords
  have hH : ∀ v : ℝ³, ⟪cross u d, v - p⟫ = ⟪d, d⟫ * ⟪b, v - A⟫ + k * ⟪g, v - A⟫ := fun v => by
    rw [hvp, inner_add_right, real_inner_smul_right, hwd, hheight]; ring
  have hU : ∀ v : ℝ³, ⟪u, v - p⟫ = ⟪g, v - A⟫ - k * ⟪b, v - A⟫ := fun v => by
    rw [hvp, inner_add_right, real_inner_smul_right, hud, hdepth]; ring
  have hoffW : ∀ v ∈ V, cross d (v - p) ≠ 0 → v ∈ W := by
    intro v hv h
    refine mem_filter.2 ⟨hv, hplane v hv ?_ ?_⟩
    · rintro rfl; exact h (by ext i; fin_cases i <;> simp [cross])
    · rintro rfl; rw [← hd] at h; exact h (by ext i; fin_cases i <;> simp [cross] <;> ring)
  have hUD := mul_pos (self_pos hu0) hD
  refine isLocallyRupert_of_widestPair V p q u (-k) hp hq hu0 (by rw [← hd]; exact hud) ?_ ?_ ?_ <;> rw [← hd]
  · refine ⟨B, hB, fun h => ?_⟩
    have e : cross d (B - p) = g := by
      rw [hvp, ← hb, hg]; ext i; fin_cases i <;> simp [cross] <;> ring
    rw [e] at h; rw [h, inner_zero_left] at hgg; exact hgg.false
  · intro v hv h
    have h1 := (mem_filter.1 (hoffW v hv h)).2
    refine ⟨?_, ?_⟩
    · rw [hvp, inner_add_right, h1, real_inner_smul_right, zero_add]; exact mul_pos ha' hD
    · rw [show v - q = (v - A) + (A - q) by abel, hAqd, inner_add_right, h1, inner_neg_right,
        real_inner_smul_right, zero_add]
      exact neg_neg_of_pos (mul_pos ha hD)
  · intro m hm hmu v hv hmax
    by_cases hoff : cross d (v - p) = 0
    · exact Or.inl hoff
    refine Or.inr ?_
    have hvW := hoffW v hv hoff
    have hv0 := (mem_filter.1 hvW).2
    rw [hH, hU]
    by_cases hvB : v = B
    · rw [hvB, ← hb, hgb]
      have := mul_pos hk0 (mul_pos hD (mul_pos hβ hβ))
      linarith
    -- the shadow of a point in the plane is on the vertical line through `A`
    have cmp : ∀ y : ℝ³, ⟪d, y - A⟫ = 0 → ⟪m, y⟫ ≤ ⟪m, v⟫ → ⟪m, cross u d⟫ * ⟪cross u d, y - A⟫ ≤
        ⟪m, cross u d⟫ * ⟪cross u d, v - A⟫ := by
      intro y h1 h2
      have e1 := inner_basis (y - A) hmu hud
      have e2 := inner_basis (v - A) hmu hud
      rw [h1] at e1; rw [hv0] at e2
      have : ⟪m, y - A⟫ ≤ ⟪m, v - A⟫ := by rw [inner_sub_right, inner_sub_right]; linarith
      have := mul_le_mul_of_nonneg_left this hUD.le
      linarith
    have hAv : ⟪m, A⟫ ≤ ⟪m, v⟫ := by
      rw [hAdef, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left (hmax p hp) ha.le
      have h2 := mul_le_mul_of_nonneg_left (hmax q hq) ha'.le
      have : a * ⟪m, v⟫ + a' * ⟪m, v⟫ = ⟪m, v⟫ := by rw [← add_mul, haa, one_mul]
      linarith
    have cB := cmp B (mem_filter.1 hBW).2 (hmax B hB)
    have hBv : ⟪cross u d, v - A⟫ < ⟪cross u d, B - A⟫ := by
      rw [hheight, hheight]
      exact hord B hBW v hvW (by simpa only [hb] using hfar v hv hvB)
    have hneg : ⟪m, cross u d⟫ < 0 := by
      refine lt_of_le_of_ne (not_lt.1 fun h => absurd (mul_lt_mul_of_pos_left hBv h) (not_lt.2 cB)) fun h => hm ?_
      refine eq_zero_of_basis hu0 hd0 hud hmu ?_ h
      have e2 := inner_basis (v - A) hmu hud
      rw [hv0, h, zero_mul, zero_mul, mul_zero, add_zero] at e2
      have e3 : ⟪m, v - A⟫ = 0 := (mul_eq_zero.1 e2).resolve_left hUD.ne'
      have h1 := hmax p hp
      have h2 := hmax q hq
      have h3 : ⟪m, A - p⟫ = a' * ⟪m, d⟫ := by rw [hApd, real_inner_smul_right]
      have h4 : ⟪m, A - q⟫ = -(a * ⟪m, d⟫) := by rw [hAqd, inner_neg_right, real_inner_smul_right]
      rw [inner_sub_right] at e3 h3 h4
      have h5 : 0 ≤ a' * ⟪m, d⟫ := by linarith
      have h6 : 0 ≤ a * -⟪m, d⟫ := by linarith
      exact le_antisymm (neg_nonneg.1 (nonneg_of_mul_nonneg_right h6 ha)) (nonneg_of_mul_nonneg_right h5 ha')
    have low : ∀ y : ℝ³, ⟪d, y - A⟫ = 0 → ⟪m, y⟫ ≤ ⟪m, v⟫ → ⟪cross u d, v - A⟫ ≤ ⟪cross u d, y - A⟫ :=
      fun y h1 h2 => not_lt.1 fun h => absurd (mul_lt_mul_of_neg_left h hneg) (not_lt.2 (cmp y h1 h2))
    have lowA : ⟪d, d⟫ * ⟪b, v - A⟫ + k * ⟪g, v - A⟫ ≤ 0 := by
      have := low A (by rw [sub_self, inner_zero_right]) hAv
      rwa [sub_self, inner_zero_right, hheight] at this
    have hX0 : ⟪b, v - A⟫ ≤ 0 := not_lt.1 fun h => absurd ((hsgn v hvW).1 h) (not_lt.2 lowA)
    have hXc : ∀ c ∈ W, ⟪b, v - A⟫ ≤ ⟪b, c - A⟫ := fun c hc => not_lt.1 fun h => by
      have h1 := low c (mem_filter.1 hc).2 (hmax c (mem_filter.1 hc).1)
      rw [hheight, hheight] at h1
      exact absurd (hord v hvW c hc h) (not_lt.2 h1)
    have hY : 0 ≤ k * ⟪g, v - A⟫ := by
      rw [hk, mul_right_comm]; exact mul_nonneg (hs v hvW hX0 hXc) hη.le
    rcases hX0.lt_or_eq with h | h
    · have h1 := (hsgn v hvW).2 h
      have h2 : 0 < k * (⟪g, v - A⟫ - k * ⟪b, v - A⟫) := by linarith only [hY, mul_neg_of_pos_of_neg hk0 h]
      have h3 := mul_pos (neg_pos.2 h1) h2
      linarith
    · exfalso
      rw [h, mul_zero, zero_add] at lowA
      have hk' : k ≠ 0 := fun h => by rw [h, mul_zero] at hk0; exact hk0.false
      have h1 : ⟪g, v - A⟫ = 0 := (mul_eq_zero.1 (le_antisymm lowA hY)).resolve_left hk'
      have h2 := line _ hv0 h1
      rw [h, zero_smul] at h2
      have h3 : v - A = 0 := (smul_eq_zero.1 h2).resolve_left hβ.ne'
      apply hoff
      rw [hvp, h3]; ext i; fin_cases i <;> simp [cross] <;> ring

end WidestPair

theorem widestPairIsLocallyRupert : WidestPairIsLocallyRupert := WidestPair.isLocallyRupert_of_widestPair

theorem straightBipyramidIsLocallyRupert : StraightBipyramidIsLocallyRupert :=
  WidestPair.isLocallyRupert_of_straightBipyramid
end MinimalityExtra
end
