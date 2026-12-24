module

public import MinimalityExtra.HalfTurnAlgebra
public import MinimalityExtra.HalfTurnEdge
public import MinimalityExtra.EdgeShadow
public import MinimalityExtra.ThirdTurn

/-!
# Pentagonal bipyramids with a half-turn: the case `1 ≤ y`

The solid is that of `EdgeData`. The main result is `EdgeData.isLocallyRupert`. It uses two views.

**The view along the edge `dm`.** Its shadow has the corners `d = m`, `d'`, `m'`, `t`. If it has two hills, then `d'` and `t` are at least as high
as `m'`, and `t` is at least as high as `m`. If `d'` and `m'` have the same height, a tilt makes
`d'` lower (`EdgeData.hasInwardMotion_of_tie_d`).

**The view along the normal of the plane `d m t'`** (`EdgeData.hasInwardMotion_of_plane`). Here `v` and `t` are above the plane, and `d'`
and `m'` are below. Tilt the view a little, so that `d` is lower than `m`, and `m` lower than `t'`. The rim contains the side `d m`. No vertex below the
plane comes directly before `v`, `t` or `t'`. So the rim goes from `d` up to `m`, perhaps to `t'`, to the vertices above the plane, and then to those below: one
hill (`exists_top`). Two of these claims need care. If `d'` comes directly before `t`, both have the same shadow before the tilt, and
the direction of the tilt is chosen such that this does not happen. If `m'` comes directly before `t`, both have the same shadow before
the tilt, and the same height in the view along `dm` (`same_shadow_m`). Then another tilt of the view along `dm`
has one hill (`EdgeData.hasInwardMotion_of_tie_t`).

There is no list of the possible rims, and special positions are not a separate case: The tilted view is generic (`exists_view`), and all
inequalities before the tilt are weak.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset Minimality Minimality.EdgeShadow

namespace MinimalityExtra.HalfTurn

/-! ## One good tilt -/

/-- `E` is the successor relation of a rim, and `f` is the height. The rim contains `d m`. Apart from `m`, only `v`, `t`, `t'`
can come directly before one of these three, and only `m` comes before `t'`. The vertices `d'`, `m'` are lower than `d`, and
`d < m < t' < v, t`. Then only one point of the rim is not lower than one of its neighbors. -/
theorem exists_top {α : Type*} {E : α → α → Prop} {f : α → ℝ} {v d d' m m' t t' : α}
    (mem : ∀ x y, E x y → (x = v ∨ x = d ∨ x = d' ∨ x = m ∨ x = m' ∨ x = t ∨ x = t') ∧
      (y = v ∨ y = d ∨ y = d' ∨ y = m ∨ y = m' ∨ y = t ∨ y = t'))
    (su : ∀ {x y z}, E x y → E x z → y = z)
    (no2 : ∀ {x y}, E x y → ¬ E y x) (next : ∀ {x y}, E x y → ∃ z, E y z) (prev : ∀ {x y}, E x y → ∃ z, E z x)
    (dm : E d m) (hvt : f v ≠ f t) (v1 : ¬ E d' v) (v2 : ¬ E m' v) (s1 : ¬ E d' t') (s2 : ¬ E m' t')
    (s3 : ¬ E v t') (s4 : ¬ E t t') (t1 : ¬ E d' t) (t2 : ¬ E m' t) (h1 : f d' < f d) (h2 : f m' < f d)
    (h3 : f d < f m) (h4 : f m < f t') (h5 : f t' < f v) (h6 : f t' < f t) :
    ∃ top, ∀ x y z, E x y → E y z → y ≠ top → f y < f x ∨ f y < f z := by
  have irr : ∀ {x}, ¬ E x x := fun h => no2 h h
  have ne : ∀ {x y}, f x ≠ f y → x ≠ y := fun h e => h (congrArg f e)
  have ps : ∀ {x}, E x t' → x = m := by
    intro x h
    rcases (mem _ _ h).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd h s3, absurd (su dm h) (ne (by linarith)), absurd h s1, rfl, absurd h s2, absurd h s4, absurd h irr]
  have pv : ∀ {x}, E x v → x = m ∨ x = t' ∨ x = t := by
    intro x h
    rcases (mem _ _ h).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [absurd h irr, absurd (su dm h) (ne (by linarith)), absurd h v1, .inl rfl, absurd h v2, .inr (.inr rfl),
      .inr (.inl rfl)]
  have pt : ∀ {x}, E x t → x = m ∨ x = t' ∨ x = v := by
    intro x h
    rcases (mem _ _ h).1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.inr (.inr rfl), absurd (su dm h) (ne (by linarith)), absurd h t1, .inl rfl, absurd h t2, absurd h irr,
      .inr (.inl rfl)]
  -- it is enough to look at `m`, `t'`, `v`, `t`
  suffices h : ∃ top, ∀ x y z, E x y → E y z → y ≠ top → (y = m ∨ y = t' ∨ y = v ∨ y = t) → f y < f x ∨ f y < f z by
    obtain ⟨top, h⟩ := h
    refine ⟨top, fun x y z hx hz hy => ?_⟩
    have low : ∀ q, (∀ w, w = d ∨ w = m ∨ w = t' ∨ w = v ∨ w = t → f q < f w) → (q = d' ∨ q = m') → y = q →
        f y < f x ∨ f y < f z := by
      rintro q hq hq' rfl
      by_contra hc
      rw [not_or] at hc
      have key : ∀ w, (w = v ∨ w = d ∨ w = d' ∨ w = m ∨ w = m' ∨ w = t ∨ w = t') → ¬ f y < f w → w = d' ∨ w = m' := by
        intro w hw hn
        rcases hw with hw | hw | hw | hw | hw | hw | hw
        exacts [absurd (hq w (by tauto)) hn, absurd (hq w (by tauto)) hn, .inl hw, absurd (hq w (by tauto)) hn, .inr hw,
          absurd (hq w (by tauto)) hn, absurd (hq w (by tauto)) hn]
      have kx := key x (mem _ _ hx).1 hc.1
      have kz := key z (mem _ _ hz).2 hc.2
      have xy : x ≠ y := by rintro rfl; exact irr hx
      have zy : z ≠ y := by rintro rfl; exact irr hz
      have xz : x ≠ z := by rintro rfl; exact no2 hx hz
      rcases hq' with e | e <;> rcases kx with a | a <;> rcases kz with b | b <;>
        first
          | exact xy (a.trans e.symm)
          | exact zy (b.trans e.symm)
          | exact xz (a.trans b.symm)
    rcases (mem _ _ hz).1 with e | e | e | e | e | e | e
    · exact h x y z hx hz hy (by tauto)
    · subst e; right; rw [← su dm hz]; exact h3
    · refine low d' ?_ (.inl rfl) e
      rintro w (rfl | rfl | rfl | rfl | rfl) <;> linarith
    · exact h x y z hx hz hy (by tauto)
    · refine low m' ?_ (.inr rfl) e
      rintro w (rfl | rfl | rfl | rfl | rfl) <;> linarith
    · exact h x y z hx hz hy (by tauto)
    · exact h x y z hx hz hy (by tauto)
  -- `a` comes directly after `m` or `t'`, and nothing but `a` comes before `b`
  have pair : ∀ {a b c}, E c a → f c < f a → f a ≠ f b → (∀ x, E x b → x = a) →
      ∃ top, (top = a ∨ top = b) ∧ ∀ x y z, E x y → E y z → y ≠ top → (y = a ∨ y = b) → f y < f x ∨ f y < f z := by
    intro a b c hc hca hab hb
    by_cases hE : E a b
    · rcases lt_or_gt_of_ne hab with h | h
      · refine ⟨b, .inr rfl, fun x y z hx hz hy => ?_⟩
        rintro (rfl | rfl)
        · right; rw [← su hE hz]; exact h
        · exact absurd rfl hy
      · refine ⟨a, .inl rfl, fun x y z hx hz hy => ?_⟩
        rintro (rfl | rfl)
        · exact absurd rfl hy
        · left; rw [hb _ hx]; exact h
    · refine ⟨a, .inl rfl, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl)
      · exact absurd rfl hy
      · exact absurd (hb _ hx ▸ hx) hE
  -- if `v` and `t` come neither after `m` nor after `t'`, they are not on the rim
  have off : ¬ E m v → ¬ E m t → ¬ E t' v → ¬ E t' t → (∀ x, ¬ E x v) ∧ ∀ x, ¬ E x t := by
    intro n1 n2 n3 n4
    have a : ∀ x, E x v → E t v := fun x h => by
      rcases pv h with rfl | rfl | rfl
      exacts [absurd h n1, absurd h n3, h]
    have b : ∀ x, E x t → E v t := fun x h => by
      rcases pt h with rfl | rfl | rfl
      exacts [absurd h n2, absurd h n4, h]
    refine ⟨fun x h => ?_, fun x h => ?_⟩
    · obtain ⟨w, hw⟩ := prev (a x h); exact no2 (a x h) (b w hw)
    · obtain ⟨w, hw⟩ := prev (b x h); exact no2 (b x h) (a w hw)
  have pre : ∀ {y}, E t' y → E m t' := fun h => by
    obtain ⟨w, hw⟩ := prev h; exact ps hw ▸ hw
  have vt : v ≠ t := ne hvt
  have t'v : t' ≠ v := ne h5.ne
  have t't : t' ≠ t := ne h6.ne
  obtain ⟨z₀, hz₀⟩ := next dm
  by_cases c1 : E m t'
  · by_cases c2 : E t' v
    · obtain ⟨top, _, h⟩ := pair c2 h5 hvt (b := t) (fun x h => by
        rcases pt h with rfl | rfl | rfl
        exacts [absurd (su c1 h) t't, absurd (su c2 h) vt, rfl])
      refine ⟨top, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | e)
      · right; rw [← su c1 hz]; exact h4
      · right; rw [← su c2 hz]; exact h5
      · exact h x y z hx hz hy e
    by_cases c3 : E t' t
    · obtain ⟨top, _, h⟩ := pair c3 h6 hvt.symm (b := v) (fun x h => by
        rcases pv h with rfl | rfl | rfl
        exacts [absurd (su c1 h) t'v, absurd (su c3 h) vt.symm, rfl])
      refine ⟨top, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | e)
      · right; rw [← su c1 hz]; exact h4
      · right; rw [← su c3 hz]; exact h6
      · exact h x y z hx hz hy e.symm
    · obtain ⟨o1, o2⟩ := off (fun h => t'v (su c1 h)) (fun h => t't (su c1 h)) c2 c3
      refine ⟨t', fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [.inr (by rw [← su c1 hz]; exact h4), absurd rfl hy, absurd hx (o1 x), absurd hx (o2 x)]
  · have n' : ∀ y, ¬ E t' y := fun y h => c1 (pre h)
    by_cases c2 : E m v
    · obtain ⟨top, _, h⟩ := pair c2 (h4.trans h5) hvt (b := t) (fun x h => by
        rcases pt h with rfl | rfl | rfl
        exacts [absurd (su c2 h) vt, absurd h (n' _), rfl])
      refine ⟨top, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | e)
      · right; rw [← su c2 hz]; exact h4.trans h5
      · exact absurd hz (n' _)
      · exact h x y z hx hz hy e
    by_cases c3 : E m t
    · obtain ⟨top, _, h⟩ := pair c3 (h4.trans h6) hvt.symm (b := v) (fun x h => by
        rcases pv h with rfl | rfl | rfl
        exacts [absurd (su c3 h) vt.symm, absurd h (n' _), rfl])
      refine ⟨top, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | e)
      · right; rw [← su c3 hz]; exact h4.trans h6
      · exact absurd hz (n' _)
      · exact h x y z hx hz hy e.symm
    · obtain ⟨o1, o2⟩ := off c2 c3 (n' _) (n' _)
      refine ⟨m, fun x y z hx hz hy => ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      exacts [absurd rfl hy, absurd hz (n' _), absurd hx (o1 x), absurd hx (o2 x)]

theorem det3_smul_view (a b w : ℝ³) (σ : ℝ) : Minimality.det3 a b (σ • w) = σ * Minimality.det3 a b w := by
  simp only [Minimality.det3_expand, PiLp.smul_apply, smul_eq_mul]; ring

/-- A view near `u`, tilted along `s`. It keeps the strict inequalities, and the sign of `s` decides the ties. No three points
are in line, and no two have the same height. -/
theorem exists_view {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (u s : ℝ³) : ∃ w : ℝ³,
      (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, (0 < σ * Minimality.det3 (b - a) (c - a) u ∨
        σ * Minimality.det3 (b - a) (c - a) u = 0 ∧ 0 < σ * Minimality.det3 (b - a) (c - a) s) → 0 < σ * Minimality.det3 (b - a) (c - a) w) ∧
      (∀ a ∈ V, ∀ b ∈ V, (0 < ⟪b - a, u⟫ ∨ ⟪b - a, u⟫ = 0 ∧ 0 < ⟪b - a, s⟫) → ⟪a, w⟫ < ⟪b, w⟫) ∧
      (∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → Minimality.det3 (b - a) (c - a) w ≠ 0) ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≠ b → ⟪a, w⟫ ≠ ⟪b, w⟫ := by
  classical
  have hin : ∀ (a b c w : ℝ³), ⟪σ • cross (b - a) (c - a), w⟫ = σ * Minimality.det3 (b - a) (c - a) w := fun a b c w => by
    rw [real_inner_smul_left]; rfl
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨w, h1, h2⟩ := exists_generic_view
    ((V ×ˢ V ×ˢ V).image (fun p => σ • cross (p.2.1 - p.1) (p.2.2 - p.1)) ∪ (V ×ˢ V).image (fun p => p.2 - p.1)) u s
  have M3 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, σ • cross (b - a) (c - a) ∈
      (V ×ˢ V ×ˢ V).image (fun p => σ • cross (p.2.1 - p.1) (p.2.2 - p.1)) ∪ (V ×ˢ V).image (fun p => p.2 - p.1) :=
    fun a ha b hb c hc => mem_union_left _ (mem_image.2 ⟨(a, b, c), by simp [ha, hb, hc], rfl⟩)
  have M2 : ∀ a ∈ V, ∀ b ∈ V, b - a ∈
      (V ×ˢ V ×ˢ V).image (fun p => σ • cross (p.2.1 - p.1) (p.2.2 - p.1)) ∪ (V ×ˢ V).image (fun p => p.2 - p.1) :=
    fun a ha b hb => mem_union_right _ (mem_image.2 ⟨(a, b), by simp [ha, hb], rfl⟩)
  refine ⟨w, fun a ha b hb c hc h => ?_, fun a ha b hb h => ?_, fun a ha b hb c hc n1 n2 n3 h => ?_,
    fun a ha b hb n h => ?_⟩
  · have := h1 _ (M3 a ha b hb c hc) (by rwa [hin, hin])
    rwa [hin] at this
  · have := h1 _ (M2 a ha b hb) h
    rw [inner_sub_left] at this; linarith
  · refine h2 _ (M3 a ha b hb c hc) (smul_ne_zero hσ0 (cross_ne_zero_of_convexIndependent hV a ha b hb c hc n1 n2 n3)) ?_
    rw [hin, h, mul_zero]
  · refine h2 _ (M2 a ha b hb) (sub_ne_zero.2 n.symm) ?_
    rw [inner_sub_left]; linarith

/-- If `ab` is a side of the rim after the tilt, no point is strictly on the right of `ab` before it. -/
theorem rimEdge_nonneg {V : Finset ℝ³} {σ : ℝ} {u s w : ℝ³}
    (hw : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, (0 < σ * Minimality.det3 (b - a) (c - a) u ∨
      σ * Minimality.det3 (b - a) (c - a) u = 0 ∧ 0 < σ * Minimality.det3 (b - a) (c - a) s) → 0 < σ * Minimality.det3 (b - a) (c - a) w)
    {a b : ℝ³} (h : RimEdge V (σ • w) a b) {c : ℝ³} (hc : c ∈ V) :
    0 ≤ σ * Minimality.det3 (b - a) (c - a) u ∧ (σ * Minimality.det3 (b - a) (c - a) u = 0 → 0 ≤ σ * Minimality.det3 (b - a) (c - a) s) := by
  have sw : ∀ z, σ * Minimality.det3 (c - a) (b - a) z = -(σ * Minimality.det3 (b - a) (c - a) z) := fun z => by
    rw [EdgeShadow.det3_swap]; ring
  have key : ¬ 0 < σ * Minimality.det3 (c - a) (b - a) w := by
    by_cases h1 : c = a
    · rw [h1, sub_self]; simp only [Minimality.det3_expand, PiLp.zero_apply]; ring_nf; exact lt_irrefl _
    by_cases h2 : c = b
    · rw [h2]; simp only [Minimality.det3_expand]; ring_nf; exact lt_irrefl _
    have := h.2.2.2 c hc h1 h2
    rw [det3_smul_view] at this
    rw [sw]; linarith
  constructor
  · by_contra hn
    exact key (hw a h.1 c hc b h.2.1 (.inl (by rw [sw]; linarith)))
  · intro h0
    by_contra hn
    exact key (hw a h.1 c hc b h.2.1 (.inr ⟨by rw [sw, h0, neg_zero], by rw [sw]; linarith⟩))

variable {e₁ e₂ n : ℝ³} {x y mu ta h K L g A B D P R p q : ℝ}

/-! ## The frame -/

/-- The point with the coordinates `X, Y, Z`. -/
noncomputable def pt (e₁ e₂ n : ℝ³) (X Y Z : ℝ) : ℝ³ := X • e₁ + Y • e₂ + Z • n

/-- The orientation of three points, seen along `(p, q, r)`. -/
def turn (X Y Z X' Y' Z' X'' Y'' Z'' p q r : ℝ) : ℝ :=
  p * ((Y' - Y) * (Z'' - Z) - (Z' - Z) * (Y'' - Y)) + q * ((Z' - Z) * (X'' - X) - (X' - X) * (Z'' - Z)) +
    r * ((X' - X) * (Y'' - Y) - (Y' - Y) * (X'' - X))

theorem det3_pt (X Y Z X' Y' Z' X'' Y'' Z'' p q r : ℝ) :
    Minimality.det3 (pt e₁ e₂ n X' Y' Z' - pt e₁ e₂ n X Y Z) (pt e₁ e₂ n X'' Y'' Z'' - pt e₁ e₂ n X Y Z)
      (pt e₁ e₂ n p q r) = Minimality.det3 e₁ e₂ n * turn X Y Z X' Y' Z' X'' Y'' Z'' p q r := by
  simp only [pt, turn, Minimality.det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem inner_pt (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1) (X Y Z X' Y' Z' p q r : ℝ) :
    ⟪pt e₁ e₂ n X' Y' Z' - pt e₁ e₂ n X Y Z, pt e₁ e₂ n p q r⟫
      = (X' - X) * (K * p - g * q) + (Y' - Y) * (L * q - g * p) + (Z' - Z) * r := by
  have h21 : ⟪e₂, e₁⟫ = -g := by rw [real_inner_comm, h12]
  have hn1 : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm, h1n]
  have hn2 : ⟪n, e₂⟫ = 0 := by rw [real_inner_comm, h2n]
  simp only [pt, inner_sub_left, inner_add_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, h11, h22, h12, h21, h1n, h2n, hn1, hn2, hn]
  ring

theorem solid_eq : solid e₁ e₂ n x y mu ta h = {pt e₁ e₂ n 0 0 h, pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (-y) 0,
    pt e₁ e₂ n 0 1 mu, pt e₁ e₂ n 0 (-1) mu, pt e₁ e₂ n 1 0 ta, pt e₁ e₂ n (-1) 0 ta} := by
  have a1 : pt e₁ e₂ n 0 0 h = h • n := by unfold pt; module
  have a2 : pt e₁ e₂ n x y 0 = x • e₁ + y • e₂ := by unfold pt; module
  have a3 : pt e₁ e₂ n (-x) (-y) 0 = -(x • e₁ + y • e₂) := by unfold pt; module
  have a4 : pt e₁ e₂ n 0 1 mu = e₂ + mu • n := by unfold pt; module
  have a5 : pt e₁ e₂ n 0 (-1) mu = -e₂ + mu • n := by unfold pt; module
  have a6 : pt e₁ e₂ n 1 0 ta = e₁ + ta • n := by unfold pt; module
  have a7 : pt e₁ e₂ n (-1) 0 ta = -e₁ + ta • n := by unfold pt; module
  rw [a1, a2, a3, a4, a5, a6, a7]; rfl

theorem mem_solid {z : ℝ³} : z ∈ solid e₁ e₂ n x y mu ta h ↔ z = pt e₁ e₂ n 0 0 h ∨ z = pt e₁ e₂ n x y 0 ∨
    z = pt e₁ e₂ n (-x) (-y) 0 ∨ z = pt e₁ e₂ n 0 1 mu ∨ z = pt e₁ e₂ n 0 (-1) mu ∨ z = pt e₁ e₂ n 1 0 ta ∨
    z = pt e₁ e₂ n (-1) 0 ta := by
  rw [solid_eq]; simp only [mem_insert, mem_singleton]

/-! ## The view `N` -/

/-- A small positive number. -/
theorem exists_small {a b : ℝ} (p q : ℝ) (ha : 0 < a) (hb : 0 < b) : ∃ s : ℝ, 0 < s ∧ 0 < a + s * p ∧ 0 < b + s * q := by
  have h1 : 0 < |p| + 1 := by positivity
  have h2 : 0 < |q| + 1 := by positivity
  refine ⟨min (a / (|p| + 1)) (b / (|q| + 1)), by positivity, ?_, ?_⟩
  · have h3 := (le_div_iff₀ h1).1 (min_le_left (a / (|p| + 1)) (b / (|q| + 1)))
    have h4 : 0 < min (a / (|p| + 1)) (b / (|q| + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le p) h4.le]
  · have h3 := (le_div_iff₀ h2).1 (min_le_right (a / (|p| + 1)) (b / (|q| + 1)))
    have h4 : 0 < min (a / (|p| + 1)) (b / (|q| + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le q) h4.le]

namespace EdgeData

variable (H : EdgeData e₁ e₂ n x y mu ta h)
include H

/-- `d m` is a side of the shadow in the view `N`. -/
theorem turn_dm (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu) (hD : D = A * y - B * x)
    (P0 : 0 < P) (R0 : 0 < R) (A0 : 0 < A) (B0 : 0 < B) (D0 : 0 < D) :
    0 < turn x y 0 0 1 mu 0 0 h A B 1 ∧ 0 < turn x y 0 0 1 mu (-x) (-y) 0 A B 1 ∧
      0 < turn x y 0 0 1 mu 0 (-1) mu A B 1 ∧ 0 < turn x y 0 0 1 mu 1 0 ta A B 1 ∧
      0 < turn x y 0 0 1 mu (-1) 0 ta A B 1 := by
  have x0 := H.x_pos; have mu0 := H.mu_pos
  have hy := sub_nonneg.2 H.y_ge
  have k0 := sub_pos.2 H.ta_lt
  have de0 := sub_pos.2 H.mu_lt
  have S0 := H.slope
  have pl := H.plane
  have j0 : 0 < h - mu := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : turn x y 0 0 1 mu 0 0 h A B 1 = x + (h - mu) * B * x + A * (h - (h - mu) * y) := by unfold turn; ring
    have h3 : 0 < h - (h - mu) * y := by linarith [mul_pos x0 k0, H.t2]
    rw [this]; positivity
  · have : turn x y 0 0 1 mu (-x) (-y) 0 A B 1 = 2 * x + 2 * mu * D := by unfold turn; rw [hD]; ring
    rw [this]; positivity
  · have : turn x y 0 0 1 mu 0 (-1) mu A B 1 = 2 * x + 2 * mu * A := by unfold turn; ring
    rw [this]; positivity
  · have : turn x y 0 0 1 mu 1 0 ta A B 1
        = (x + (y - 1)) + A * (ta - y * (ta - mu)) + mu * B + (ta - mu) * B * x := by unfold turn; ring
    rw [this]; positivity
  · have : turn x y 0 0 1 mu (-1) 0 ta A B 1 = (1 + x - y) * (1 + A * P + B * R) := by
      unfold turn; rw [hR]; linear_combination (B - A) * hP
    rw [this]; positivity

theorem v_ne_t : pt e₁ e₂ n 0 0 h ≠ pt e₁ e₂ n 1 0 ta := fun e => by
  have h1 := det3_pt (e₁ := e₁) (e₂ := e₂) (n := n) 0 (-1) 0 0 1 0 0 0 h 0 0 1
  rw [e, det3_pt] at h1
  have := mul_left_cancel₀ H.det h1
  unfold turn at this; norm_num at this

/-- **The view `N`, `1 ≤ y`.** Look along the normal of the plane `d m t'`, tilted a little along `d' - d`, and a little less
to the left. The view has one hill, unless `v` and `d` are both on the left of `m' t` before the tilt. -/
theorem hasInwardMotion_of_plane (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³))
    (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g)
    (hP : (1 + x - y) * P = ta - y * (ta - mu)) (hR : R = ta - P - mu)
    (hA : K * A - g * B = P) (hB : L * B - g * A = R) (hD : D = A * y - B * x)
    (P0 : 0 < P) (R0 : 0 < R) (A0 : 0 < A) (B0 : 0 < B) (D0 : 0 < D)
    (hno : 0 ≤ 1 + (h - ta) * A - (h - mu) * B → 0 ≤ 1 + y - x + mu * B - ta * A - (ta - mu) * D → False) :
    HasInwardMotion (solid e₁ e₂ n x y mu ta h) := by
  have x0 := H.x_pos; have hy := H.y_ge; have mu0 := H.mu_pos; have hmt := H.mu_lt; have hth := H.ta_lt
  have T1 := H.t1; have T2 := H.t2
  have S0 := H.slope
  have pl := H.plane
  have ta0 : 0 < ta := mu0.trans hmt
  have y0 : 0 < y := by linarith
  have c0 : 0 < ta - P := by linarith
  have k0 : 0 < h - ta := by linarith
  have j0 : 0 < h - mu := by linarith
  have de0 : 0 < ta - mu := by linarith
  obtain ⟨η, hη, t1, t2⟩ := exists_small (a := x * (x * K - y * g) + (y - 1) * (y * L - x * g))
    (b := (x * K - y * g) + (y * L - x * g)) ((y - 1) * L - x * g) (L - g)
    (add_pos_of_pos_of_nonneg (mul_pos x0 ha) (mul_nonneg (sub_nonneg.2 hy) hb)) (add_pos_of_pos_of_nonneg ha hb)
  obtain ⟨σ, hσ, σD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * Minimality.det3 e₁ e₂ n :=
    ⟨_, ThirdTurn.frameSign_or, ThirdTurn.frameSign_pos H.det⟩
  obtain ⟨w, w1, w2, w3, w4⟩ := exists_view hV hσ (pt e₁ e₂ n A B 1) (pt e₁ e₂ n (-x) (-y - η) 0)
  have hin := inner_pt h11 h22 h12 h1n h2n hn
  have mv : pt e₁ e₂ n 0 0 h ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have md : pt e₁ e₂ n x y 0 ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have md' : pt e₁ e₂ n (-x) (-y) 0 ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have mm : pt e₁ e₂ n 0 1 mu ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have mm' : pt e₁ e₂ n 0 (-1) mu ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have mt : pt e₁ e₂ n 1 0 ta ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  have mt' : pt e₁ e₂ n (-1) 0 ta ∈ solid e₁ e₂ n x y mu ta h := mem_solid.2 (by simp)
  -- the heights
  have rdm : (0 - x) * P + (1 - y) * R + (mu - 0) * 1 = 0 := by rw [hR]; linear_combination -hP
  have E1 : ⟪pt e₁ e₂ n (-x) (-y) 0, w⟫ < ⟪pt e₁ e₂ n x y 0, w⟫ :=
    w2 _ md' _ md (.inl (by rw [hin, hA, hB]; linarith [mul_pos x0 P0, mul_pos y0 R0]))
  have E2 : ⟪pt e₁ e₂ n 0 (-1) mu, w⟫ < ⟪pt e₁ e₂ n x y 0, w⟫ :=
    w2 _ mm' _ md (.inl (by rw [hin, hA, hB]; linarith))
  have E3 : ⟪pt e₁ e₂ n x y 0, w⟫ < ⟪pt e₁ e₂ n 0 1 mu, w⟫ :=
    w2 _ md _ mm (.inr ⟨by rw [hin, hA, hB]; exact rdm, by rw [hin]; linarith⟩)
  have E4 : ⟪pt e₁ e₂ n 0 1 mu, w⟫ < ⟪pt e₁ e₂ n (-1) 0 ta, w⟫ :=
    w2 _ mm _ mt' (.inr ⟨by rw [hin, hA, hB]; linarith, by rw [hin]; linarith⟩)
  have E5 : ⟪pt e₁ e₂ n (-1) 0 ta, w⟫ < ⟪pt e₁ e₂ n 0 0 h, w⟫ :=
    w2 _ mt' _ mv (.inl (by rw [hin, hA, hB]; linarith))
  have E6 : ⟪pt e₁ e₂ n (-1) 0 ta, w⟫ < ⟪pt e₁ e₂ n 1 0 ta, w⟫ :=
    w2 _ mt' _ mt (.inl (by rw [hin, hA, hB]; linarith))
  -- the sides of the rim
  have side : ∀ {X Y Z X' Y' Z' X'' Y'' Z'' : ℝ},
      RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) (pt e₁ e₂ n X Y Z) (pt e₁ e₂ n X' Y' Z') →
      pt e₁ e₂ n X'' Y'' Z'' ∈ solid e₁ e₂ n x y mu ta h → 0 ≤ turn X Y Z X' Y' Z' X'' Y'' Z'' A B 1 ∧
        (turn X Y Z X' Y' Z' X'' Y'' Z'' A B 1 = 0 → 0 ≤ turn X Y Z X' Y' Z' X'' Y'' Z'' (-x) (-y - η) 0) := by
    intro X Y Z X' Y' Z' X'' Y'' Z'' h1 h2
    obtain ⟨a, b⟩ := rimEdge_nonneg w1 h1 h2
    rw [det3_pt, ← mul_assoc] at a b
    rw [det3_pt, ← mul_assoc] at b
    exact ⟨nonneg_of_mul_nonneg_right a σD, fun h0 => nonneg_of_mul_nonneg_right (b (by rw [h0, mul_zero])) σD⟩
  have dm : RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) (pt e₁ e₂ n x y 0) (pt e₁ e₂ n 0 1 mu) := by
    refine ⟨md, mm, fun e => E3.ne (by rw [e]), fun z hz z1 z2 => ?_⟩
    have pos : ∀ {X Y Z : ℝ}, z = pt e₁ e₂ n X Y Z → 0 < turn x y 0 0 1 mu X Y Z A B 1 →
        0 < Minimality.det3 (pt e₁ e₂ n 0 1 mu - pt e₁ e₂ n x y 0) (z - pt e₁ e₂ n x y 0) (σ • w) := by
      intro X Y Z e hpos
      rw [det3_smul_view]
      refine w1 _ md _ mm _ hz (.inl ?_)
      rw [e, det3_pt, ← mul_assoc]
      exact mul_pos σD hpos
    obtain ⟨q1, q2, q3, q4, q5⟩ := H.turn_dm hP hR hD P0 R0 A0 B0 D0
    rcases mem_solid.1 hz with e | e | e | e | e | e | e
    exacts [pos e q1, absurd e z1, pos e q2, absurd e z2, pos e q3, pos e q4, pos e q5]
  have nx : ∀ {a b : ℝ³}, RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) a b →
      ∃ c, RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) b c := fun h1 => h1.exists_next fun a ha b hb c hc n1 n2 n3 => by
    rw [det3_smul_view]
    exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (w3 a ha b hb c hc n1 n2 n3)
  have pv : ∀ {a b : ℝ³}, RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) a b →
      ∃ c, RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) c a := fun h1 => by
    obtain ⟨c, hc⟩ := h1.neg.exists_next fun a ha b hb c hc n1 n2 n3 => by
      rw [← neg_smul, det3_smul_view]
      exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (w3 a ha b hb c hc n1 n2 n3)
    have := hc.neg
    rw [neg_neg] at this
    exact ⟨c, this⟩
  have t3 : ∀ {a b : ℝ³}, RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) a b →
      ¬ RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w) b a := by
    intro a b h1 h2
    obtain ⟨c, hc, c1, c2⟩ : ∃ c ∈ solid e₁ e₂ n x y mu ta h, c ≠ a ∧ c ≠ b := by
      by_contra hcon
      push Not at hcon
      have i1 := hcon _ md; have i2 := hcon _ mm; have i3 := hcon _ mt'
      have n1 : pt e₁ e₂ n x y 0 ≠ pt e₁ e₂ n 0 1 mu := fun e => E3.ne (by rw [e])
      have n2 : pt e₁ e₂ n 0 1 mu ≠ pt e₁ e₂ n (-1) 0 ta := fun e => E4.ne (by rw [e])
      have n3 : pt e₁ e₂ n x y 0 ≠ pt e₁ e₂ n (-1) 0 ta := fun e => (E3.trans E4).ne (by rw [e])
      by_cases j1 : pt e₁ e₂ n x y 0 = a
      · have k2 := i2 fun e => n1 (j1.trans e.symm)
        exact n2 (k2.trans (i3 fun e => n3 (j1.trans e.symm)).symm)
      · by_cases j2 : pt e₁ e₂ n 0 1 mu = a
        · exact n3 ((i1 j1).trans (i3 fun e => n2 (j2.trans e.symm)).symm)
        · exact n1 ((i1 j1).trans (i2 j2).symm)
    have a1 := h1.2.2.2 c hc c1 c2
    have a2 := h2.2.2.2 c hc c2 c1
    rw [det3_reverse] at a1
    linarith
  obtain ⟨top, htop⟩ := exists_top (E := RimEdge (solid e₁ e₂ n x y mu ta h) (σ • w)) (f := fun z => ⟪z, w⟫)
    (fun a b h1 => ⟨mem_solid.1 h1.1, mem_solid.1 h1.2.1⟩)
    (fun h1 h2 => h1.neg.pred_unique h2.neg)
    t3 nx pv dm
    (w4 _ mv _ mt H.v_ne_t)
    (fun h1 => by
      have := (side h1 md).1
      rw [show turn (-x) (-y) 0 0 0 h x y 0 A B 1 = -(2 * h * D) by unfold turn; rw [hD]; ring] at this
      linarith [mul_pos (ta0.trans hth) D0])
    (fun h1 => by
      have := (side h1 mm).1
      rw [show turn 0 (-1) mu 0 0 h 0 1 mu A B 1 = -(2 * (h - mu) * A) by unfold turn; ring] at this
      linarith [mul_pos j0 A0])
    (fun h1 => by
      have := (side h1 md).1
      rw [show turn (-x) (-y) 0 (-1) 0 ta x y 0 A B 1 = -(2 * (y + ta * D)) by unfold turn; rw [hD]; ring] at this
      linarith [mul_pos ta0 D0])
    (fun h1 => by
      have := (side h1 mm).1
      rw [show turn 0 (-1) mu (-1) 0 ta 0 1 mu A B 1 = -(2 * (1 + (ta - mu) * A)) by unfold turn; ring] at this
      linarith [mul_pos de0 A0])
    (fun h1 => by
      have := (side h1 mt).1
      rw [show turn 0 0 h (-1) 0 ta 1 0 ta A B 1 = -(2 * (h - ta) * B) by unfold turn; ring] at this
      linarith [mul_pos k0 B0])
    (fun h1 => by
      have := (side h1 mm).1
      rw [show turn 1 0 ta (-1) 0 ta 0 1 mu A B 1 = -(2 * (1 + (ta - mu) * B)) by unfold turn; ring] at this
      linarith [mul_pos de0 B0])
    (fun h1 => by
      have q1 := (side h1 mm').1
      have q2 := side h1 md
      have q3 := (side h1 mv).1
      rw [show turn (-x) (-y) 0 1 0 ta 0 (-1) mu A B 1 = ta * A - mu * B - (ta - mu) * D - (1 + x - y) by
        unfold turn; rw [hD]; ring] at q1
      have e2 : turn (-x) (-y) 0 1 0 ta x y 0 A B 1 = 2 * (y - ta * D) := by unfold turn; rw [hD]; ring
      rw [e2] at q2
      rw [show turn (-x) (-y) 0 1 0 ta 0 0 h A B 1 = y - h * B + (h - ta) * D by unfold turn; rw [hD]; ring] at q3
      obtain ⟨s1, s2⟩ := same_shadow y0 ta0 hth P0 c0 hP S0 hD q1 (by linarith [q2.1]) q3
      have := q2.2 (by rw [hD]; linear_combination (-2 * y) * s2 + 2 * x * s1)
      rw [show turn (-x) (-y) 0 1 0 ta x y 0 (-x) (-y - η) 0 = -(2 * ta * x * η) by unfold turn; ring] at this
      have : 0 < 2 * ta * x * η := by positivity
      linarith)
    (fun h1 => by
      have q1 := (side h1 mv).1
      have q2 := (side h1 md).1
      rw [show turn 0 (-1) mu 1 0 ta 0 0 h A B 1 = 1 + (h - ta) * A - (h - mu) * B by unfold turn; ring] at q1
      rw [show turn 0 (-1) mu 1 0 ta x y 0 A B 1 = 1 + y - x + mu * B - ta * A - (ta - mu) * D by
        unfold turn; rw [hD]; ring] at q2
      exact hno q1 q2)
    E1 E2 E3 E4 E5 E6
  exact hasInwardMotion_of_localPeaks hσ (by rintro rfl; simp at E1) w3 dm mt'
    (fun e => (E3.trans E4).ne (by rw [e])) (fun e => E4.ne (by rw [e])) htop

/-! ## The ties of the view along `dm` -/

/-- The orientation of the rim `d, d', m', t` in the view along `dm`. The point `m` decides nothing before the tilt. -/
theorem edge_rim {σ : ℝ} (σD : 0 < σ * Minimality.det3 e₁ e₂ n) {v₁ v₂ : ℝ³}
    (h1 : ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n x y 0) (pt e₁ e₂ n (-x) (-y) 0) (pt e₁ e₂ n 0 1 mu))
    (h2 : ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n 1 0 ta) (pt e₁ e₂ n x y 0) (pt e₁ e₂ n 0 1 mu))
    {z : ℝ³} (hz : z ∈ solid e₁ e₂ n x y mu ta h) :
    (z ≠ pt e₁ e₂ n x y 0 → z ≠ pt e₁ e₂ n (-x) (-y) 0 →
      ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n x y 0) (pt e₁ e₂ n (-x) (-y) 0) z) ∧
    (z ≠ pt e₁ e₂ n (-x) (-y) 0 → z ≠ pt e₁ e₂ n 0 (-1) mu →
      ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n (-x) (-y) 0) (pt e₁ e₂ n 0 (-1) mu) z) ∧
    (z ≠ pt e₁ e₂ n 0 (-1) mu → z ≠ pt e₁ e₂ n 1 0 ta →
      ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n 0 (-1) mu) (pt e₁ e₂ n 1 0 ta) z) ∧
    (z ≠ pt e₁ e₂ n 1 0 ta → z ≠ pt e₁ e₂ n x y 0 →
      ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n 1 0 ta) (pt e₁ e₂ n x y 0) z) := by
  have x0 := H.x_pos; have hy := H.y_ge; have mu0 := H.mu_pos; have hmt := H.mu_lt; have hth := H.ta_lt
  have T1 := H.t1; have T2 := H.t2
  have S0 := H.slope
  have pl := H.plane
  have ta0 : 0 < ta := mu0.trans hmt
  have y0 : 0 < y := by linarith
  have h0 : 0 < h := ta0.trans hth
  have de0 : 0 < ta - mu := by linarith
  have ym : 0 < y * mu := mul_pos y0 mu0
  have xm : 0 < x * mu := mul_pos x0 mu0
  have xd : 0 < x * (ta - mu) := mul_pos x0 de0
  have yd : 0 ≤ (y - 1) * (ta - mu) := mul_nonneg (by linarith) de0.le
  have yh : 0 ≤ (y - 1) * (h - mu) := mul_nonneg (by linarith) (by linarith)
  have xh : 0 < x * h := mul_pos x0 h0
  have sm : 0 < (1 + x - y) * mu := mul_pos S0 mu0
  have sl : ∀ {X Y Z X' Y' Z' X'' Y'' Z'' : ℝ}, 0 < turn X Y Z X' Y' Z' X'' Y'' Z'' (-x) (1 - y) mu →
      ThirdTurn.SL σ (pt e₁ e₂ n (-x) (1 - y) mu) v₁ v₂ (pt e₁ e₂ n X Y Z) (pt e₁ e₂ n X' Y' Z') (pt e₁ e₂ n X'' Y'' Z'') := by
    intro X Y Z X' Y' Z' X'' Y'' Z'' hp
    left; rw [det3_pt, ← mul_assoc]; exact mul_pos σD hp
  rcases mem_solid.1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith),
      fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith)⟩
  · exact ⟨fun c => absurd rfl c, fun _ _ => sl (by unfold turn; nlinarith),
      fun _ _ => sl (by unfold turn; nlinarith), fun _ c => absurd rfl c⟩
  · exact ⟨fun _ c => absurd rfl c, fun c => absurd rfl c,
      fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith)⟩
  · exact ⟨fun _ _ => h1, fun _ _ => sl (by unfold turn; nlinarith),
      fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => h2⟩
  · exact ⟨fun _ _ => sl (by unfold turn; nlinarith), fun _ c => absurd rfl c,
      fun c => absurd rfl c, fun _ _ => sl (by unfold turn; nlinarith)⟩
  · exact ⟨fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith),
      fun _ c => absurd rfl c, fun c => absurd rfl c⟩
  · exact ⟨fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith),
      fun _ _ => sl (by unfold turn; nlinarith), fun _ _ => sl (by unfold turn; nlinarith)⟩

end EdgeData

/-! ## The end of the proof -/

/-- The same side, named in the other direction. -/
theorem SL_swap {δ : ℝ} {u v w a b m : ℝ³} (h : ThirdTurn.SL δ u v w a b m) : ThirdTurn.SL (-δ) u v w b a m := by
  simpa only [ThirdTurn.SL, ThirdTurn.det3_swap a b m, neg_mul_neg, neg_mul, mul_neg, neg_neg, one_mul] using h

/-- If `v` and `d` are both on the left of `m' t` in `N`, and `t` is not lower than `m` and `m'` in the view along `dm`, then `t` and
`m'` have the same shadow in `N`, and the same height along `dm`. -/
theorem same_shadow_m (hmt : mu < ta) (hth : ta < h) (hmu : 0 < mu) (hy : 1 ≤ y) (hx : 0 < x) (hp : 0 < p) (hB0 : 0 < B)
    (hT2 : h * (x + y - 1) < x * ta + y * mu) (h1 : 0 ≤ 1 + (h - ta) * A - (h - mu) * B)
    (h2 : 0 ≤ 1 + y - x + mu * B - ta * A - (ta - mu) * (A * y - B * x)) (e : A * p + B * q = mu)
    (h3 : p + q ≤ mu * (ta - mu)) (h4 : p - q ≤ mu * (ta - mu)) :
    (ta - mu) * A = 1 ∧ (ta - mu) * B = 1 ∧ p + q = mu * (ta - mu) ∧ 0 ≤ q := by
  have hj : 0 < h - mu := by linarith
  have hk : 0 < h - ta := by linarith
  have de0 : 0 < ta - mu := by linarith
  have hw : 0 < mu + x * (ta - mu) := add_pos hmu (mul_pos hx de0)
  have hc : 0 < (h - mu) * (1 + y - x) + mu + x * (ta - mu) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy) hj.le, mul_nonneg (sub_nonneg.2 hy) hk.le, mul_pos hx hk]
  have a1 : (ta - mu) * A ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hc
    linarith [mul_nonneg h1 hw.le, mul_nonneg hj.le h2,
      show ((h - mu) * (1 + y - x) + mu + x * (ta - mu)) * ((ta - mu) * A)
        = (h - mu) * (1 + y - x) + mu + x * (ta - mu)
          - (1 + (h - ta) * A - (h - mu) * B) * (mu + x * (ta - mu))
          - (h - mu) * (1 + y - x + mu * B - ta * A - (ta - mu) * (A * y - B * x)) by ring]
  have b1 : (ta - mu) * B ≤ 1 := shift_snd_le hmt hth (by linarith) a1
  have e' : (ta - mu) * A * p + (ta - mu) * B * q = mu * (ta - mu) := by rw [← e]; ring
  have c1 : 0 ≤ (1 - (ta - mu) * A) * p := mul_nonneg (by linarith) hp.le
  have b0 : 0 < (ta - mu) * B := mul_pos de0 hB0
  have hq : 0 ≤ q := by
    by_contra hq
    linarith [mul_neg_of_pos_of_neg b0 (not_le.1 hq), not_le.1 hq]
  have c2 : 0 ≤ (1 - (ta - mu) * B) * q := mul_nonneg (by linarith) hq
  have a2 : (ta - mu) * A = 1 := by
    have : (1 - (ta - mu) * A) * p = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
  refine ⟨a2, le_antisymm b1 ?_, by linarith, hq⟩
  refine le_of_mul_le_mul_left ?_ hw
  linarith [mul_nonneg de0.le h2, show (ta - mu) * (1 + y - x + mu * B - ta * A - (ta - mu) * (A * y - B * x))
    = (ta - mu) * (1 + y - x) + (mu + x * (ta - mu)) * ((ta - mu) * B) - (ta + y * (ta - mu)) * ((ta - mu) * A) by ring,
    congrArg (fun z => (ta + y * (ta - mu)) * z) a2]

namespace EdgeData

variable (H : EdgeData e₁ e₂ n x y mu ta h)
include H

/-- **The first tie of the view along `dm`:** `d'` and `m'` have the same height, and `t` is not lower. The tilt makes `d` the
corner and `d'` lower than `m'`. -/
theorem hasInwardMotion_of_tie_d (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g)
    (c1 : x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g) = mu ^ 2)
    (c2 : (x * K - (y - 1) * g) + ((y - 1) * L - x * g) ≤ mu * (ta - mu)) :
    HasInwardMotion (solid e₁ e₂ n x y mu ta h) := by
  have x0 := H.x_pos; have mu0 := H.mu_pos
  have hy := sub_nonneg.2 H.y_ge
  have ta0 : 0 < ta := mu0.trans H.mu_lt
  have y0 : 0 < y := by linarith
  have ab : 0 < x * (x * K - y * g) + (y - 1) * (y * L - x * g) :=
    add_pos_of_pos_of_nonneg (mul_pos x0 ha) (mul_nonneg hy hb)
  have hin := inner_pt h11 h22 h12 h1n h2n hn
  obtain ⟨σ, hσ, σD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * Minimality.det3 e₁ e₂ n :=
    ⟨_, ThirdTurn.frameSign_or, ThirdTurn.frameSign_pos H.det⟩
  have rim := fun z hz => H.edge_rim (z := z) σD (v₁ := pt e₁ e₂ n (2 * x) (2 * y) 0) (v₂ := pt e₁ e₂ n (x - 1) y (-ta))
    (by
      simp only [ThirdTurn.SL, det3_pt, ← mul_assoc]
      refine ThirdTurn.lexPos3_mul σD (.inr ⟨by unfold turn; ring, .inr ⟨by unfold turn; ring, ?_⟩⟩)
      rw [show turn x y 0 (-x) (-y) 0 0 1 mu (x - 1) y (-ta) = 2 * (mu * y + x * ta) by unfold turn; ring]
      positivity)
    (by
      simp only [ThirdTurn.SL, det3_pt, ← mul_assoc]
      refine ThirdTurn.lexPos3_mul σD (.inr ⟨by unfold turn; ring, .inl ?_⟩)
      rw [show turn 1 0 ta x y 0 0 1 mu (2 * x) (2 * y) 0 = 2 * (mu * y + x * ta) by unfold turn; ring]
      positivity) hz
  have md := rim _ (mem_solid.2 (.inr (.inl rfl)))
  have md' := rim _ (mem_solid.2 (.inr (.inr (.inl rfl))))
  have mm' := rim _ (mem_solid.2 (.inr (.inr (.inr (.inr (.inl rfl))))))
  have mt := rim _ (mem_solid.2 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have up : ∀ {X Y Z X' Y' Z' p q r : ℝ}, 0 < ⟪pt e₁ e₂ n X' Y' Z' - pt e₁ e₂ n X Y Z, pt e₁ e₂ n p q r⟫ →
      pt e₁ e₂ n X Y Z ≠ pt e₁ e₂ n X' Y' Z' := fun h e => by rw [e, sub_self, inner_zero_left] at h; exact lt_irrefl _ h
  -- the heights
  have i1 : 0 < ⟪pt e₁ e₂ n 1 0 ta - pt e₁ e₂ n 0 (-1) mu, pt e₁ e₂ n (2 * x) (2 * y) 0⟫ := by rw [hin]; linarith
  have i2 : 0 < ⟪pt e₁ e₂ n 0 (-1) mu - pt e₁ e₂ n (-x) (-y) 0, pt e₁ e₂ n (2 * x) (2 * y) 0⟫ := by rw [hin]; linarith
  have i3 : 0 < ⟪pt e₁ e₂ n 1 0 ta - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i4 : 0 < ⟪pt e₁ e₂ n (-x) (-y) 0 - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i5 : 0 < ⟪pt e₁ e₂ n 0 (-1) mu - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i6 : 0 < ⟪pt e₁ e₂ n 1 0 ta - pt e₁ e₂ n (-x) (-y) 0, pt e₁ e₂ n (2 * x) (2 * y) 0⟫ := by
    rw [hin]; rw [hin] at i1 i2; linarith
  have n1 := up i1; have n2 := up i2; have n3 := up i3; have n4 := up i4; have n5 := up i5; have n6 := up i6
  refine ThirdTurn.hasInwardMotion_quad (δ := -σ) (a := pt e₁ e₂ n 1 0 ta) (b := pt e₁ e₂ n 0 (-1) mu)
    (c := pt e₁ e₂ n (-x) (-y) 0) (d := pt e₁ e₂ n x y 0) (u := pt e₁ e₂ n (-x) (1 - y) mu)
    (by rcases hσ with rfl | rfl <;> simp) (fun e => ?_)
    (mem_solid.2 (by simp)) (mem_solid.2 (by simp)) (mem_solid.2 (by simp)) (mem_solid.2 (by simp))
    ⟨SL_swap (md'.2.2.1 n2 n6), SL_swap (md.2.2.1 n5 n3)⟩
    ⟨SL_swap (md.2.1 n4 n5), SL_swap (mt.2.1 n6.symm n1.symm)⟩
    ⟨SL_swap (mt.1 n3.symm n6.symm), SL_swap (mm'.1 n5.symm n2.symm)⟩
    ⟨SL_swap (mm'.2.2.2 n1 n5.symm), SL_swap (md'.2.2.2 n6 n4.symm)⟩
    (fun z hz z1 z2 z3 z4 => ?_) ?_ (.inr ⟨by rw [hin]; linarith, .inl i2⟩) (.inl i3)
  · rw [e, inner_zero_right] at i3; exact lt_irrefl _ i3
  · obtain ⟨r1, r2, r3, r4⟩ := rim z hz
    exact ⟨SL_swap (r3 z2 z1), SL_swap (r2 z3 z2), SL_swap (r1 z4 z3), SL_swap (r4 z1 z4)⟩
  · have e : ⟪pt e₁ e₂ n 1 0 ta - pt e₁ e₂ n 0 (-1) mu, pt e₁ e₂ n (-x) (1 - y) mu⟫
        = mu * (ta - mu) - ((x * K - (y - 1) * g) + ((y - 1) * L - x * g)) := by rw [hin]; ring
    rcases c2.lt_or_eq with c | c
    · exact .inl (by rw [e]; linarith)
    · exact .inr ⟨by rw [e]; linarith, .inl i1⟩

/-- **The second tie of the view along `dm`:** `t` and `m'` have the same height, and `d'` is higher. The tilt makes `d` the
corner and `t` lower than `m'`. -/
theorem hasInwardMotion_of_tie_t (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g)
    (c1 : mu ^ 2 < x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g))
    (c2 : (x * K - (y - 1) * g) + ((y - 1) * L - x * g) = mu * (ta - mu)) (c3 : 0 ≤ (y - 1) * L - x * g)
    (c4 : 0 < (1 - x) * (K - g) - y * (L - g) + (ta - mu) * ta) :
    HasInwardMotion (solid e₁ e₂ n x y mu ta h) := by
  have x0 := H.x_pos; have mu0 := H.mu_pos
  have hy := sub_nonneg.2 H.y_ge
  have ta0 : 0 < ta := mu0.trans H.mu_lt
  have y0 : 0 < y := by linarith
  have mm0 := pow_pos mu0 2
  have ab : 0 < x * (x * K - y * g) + (y - 1) * (y * L - x * g) :=
    add_pos_of_pos_of_nonneg (mul_pos x0 ha) (mul_nonneg hy hb)
  have hin := inner_pt h11 h22 h12 h1n h2n hn
  obtain ⟨σ, hσ, σD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * Minimality.det3 e₁ e₂ n :=
    ⟨_, ThirdTurn.frameSign_or, ThirdTurn.frameSign_pos H.det⟩
  have rim := fun z hz => H.edge_rim (z := z) σD (v₁ := pt e₁ e₂ n (x - 1) y (-ta)) (v₂ := pt e₁ e₂ n (2 * x) (2 * y) 0)
    (by
      simp only [ThirdTurn.SL, det3_pt, ← mul_assoc]
      refine ThirdTurn.lexPos3_mul σD (.inr ⟨by unfold turn; ring, .inl ?_⟩)
      rw [show turn x y 0 (-x) (-y) 0 0 1 mu (x - 1) y (-ta) = 2 * (mu * y + x * ta) by unfold turn; ring]
      positivity)
    (by
      simp only [ThirdTurn.SL, det3_pt, ← mul_assoc]
      refine ThirdTurn.lexPos3_mul σD (.inr ⟨by unfold turn; ring, .inr ⟨by unfold turn; ring, ?_⟩⟩)
      rw [show turn 1 0 ta x y 0 0 1 mu (2 * x) (2 * y) 0 = 2 * (mu * y + x * ta) by unfold turn; ring]
      positivity) hz
  have md := rim _ (mem_solid.2 (.inr (.inl rfl)))
  have md' := rim _ (mem_solid.2 (.inr (.inr (.inl rfl))))
  have mm' := rim _ (mem_solid.2 (.inr (.inr (.inr (.inr (.inl rfl))))))
  have mt := rim _ (mem_solid.2 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have up : ∀ {X Y Z X' Y' Z' p q r : ℝ}, 0 < ⟪pt e₁ e₂ n X' Y' Z' - pt e₁ e₂ n X Y Z, pt e₁ e₂ n p q r⟫ →
      pt e₁ e₂ n X Y Z ≠ pt e₁ e₂ n X' Y' Z' := fun h e => by rw [e, sub_self, inner_zero_left] at h; exact lt_irrefl _ h
  -- the heights
  have i1 : 0 < ⟪pt e₁ e₂ n 0 (-1) mu - pt e₁ e₂ n 1 0 ta, pt e₁ e₂ n (x - 1) y (-ta)⟫ := by rw [hin]; linarith
  have i2 : 0 < ⟪pt e₁ e₂ n (-x) (-y) 0 - pt e₁ e₂ n 0 (-1) mu, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i3 : 0 < ⟪pt e₁ e₂ n 1 0 ta - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i4 : 0 < ⟪pt e₁ e₂ n (-x) (-y) 0 - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i5 : 0 < ⟪pt e₁ e₂ n 0 (-1) mu - pt e₁ e₂ n x y 0, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have i6 : 0 < ⟪pt e₁ e₂ n (-x) (-y) 0 - pt e₁ e₂ n 1 0 ta, pt e₁ e₂ n (-x) (1 - y) mu⟫ := by rw [hin]; linarith
  have n1 := up i1; have n2 := up i2; have n3 := up i3; have n4 := up i4; have n5 := up i5; have n6 := up i6
  refine ThirdTurn.hasInwardMotion_quad hσ (a := pt e₁ e₂ n (-x) (-y) 0) (b := pt e₁ e₂ n 0 (-1) mu)
    (c := pt e₁ e₂ n 1 0 ta) (d := pt e₁ e₂ n x y 0) (u := pt e₁ e₂ n (-x) (1 - y) mu) (fun e => ?_)
    (mem_solid.2 (by simp)) (mem_solid.2 (by simp)) (mem_solid.2 (by simp)) (mem_solid.2 (by simp))
    ⟨mt.2.1 n6 n1, md.2.1 n4 n5⟩
    ⟨md.2.2.1 n5 n3, md'.2.2.1 n2.symm n6.symm⟩
    ⟨md'.2.2.2 n6.symm n4.symm, mm'.2.2.2 n1.symm n5.symm⟩
    ⟨mm'.1 n5.symm n2, mt.1 n3.symm n6⟩
    (fun z hz z1 z2 z3 z4 => ?_) (.inl i2) (.inr ⟨by rw [hin]; linarith, .inl i1⟩) (.inl i4)
  · rw [e, inner_zero_right] at i3; exact lt_irrefl _ i3
  · obtain ⟨r1, r2, r3, r4⟩ := rim z hz
    exact ⟨r2 z1 z2, r3 z2 z3, r4 z3 z4, r1 z4 z1⟩

/-- What remains if the view along `dm` does not show that the solid is locally Rupert. -/
theorem edge_fails (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g) (hno : ¬ IsLocallyRupert (solid e₁ e₂ n x y mu ta h)) :
    (x * K - (y - 1) * g) + ((y - 1) * L - x * g) ≤ mu * (ta - mu) ∧
      (x * K - (y - 1) * g) - ((y - 1) * L - x * g) ≤ mu * (ta - mu) ∧
      mu ^ 2 < x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g) := by
  have h21 : ⟪e₂, e₁⟫ = -g := by rw [real_inner_comm, h12]
  have hn1 : ⟪n, e₁⟫ = 0 := by rw [real_inner_comm, h1n]
  have hn2 : ⟪n, e₂⟫ = 0 := by rw [real_inner_comm, h2n]
  have ab : 0 < x * (x * K - y * g) + (y - 1) * (y * L - x * g) :=
    add_pos_of_pos_of_nonneg (mul_pos H.x_pos ha) (mul_nonneg (sub_nonneg.2 H.y_ge) hb)
  have key := mt (H.isLocallyRupert_of_edge rfl (by
    simp only [inner_sub_right, inner_add_right, inner_add_left, inner_neg_left, real_inner_smul_left,
      real_inner_smul_right, h11, h22, h12, h21, h1n, h2n]
    linarith)) hno
  have tie := fun c1 c2 => hno (H.hasInwardMotion_of_tie_d h11 h22 h12 h1n h2n hn ha hb c1 c2).isLocallyRupert
  obtain ⟨T, hT⟩ : ∃ T, T = ⟪e₁ + ta • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ⟪-(x • e₁ + y • e₂), (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ⟪e₂ + mu • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = ⟪-e₂ + mu • n, (e₂ + mu • n) - (x • e₁ + y • e₂)⟫ := ⟨_, rfl⟩
  rw [← hT, ← hD, ← hM, ← hM'] at key
  simp only [inner_sub_right, inner_add_right, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_smul_right, h11, h22, h12, h21, h1n, h2n, hn1, hn2, hn] at hT hD hM hM'
  have f1 : T - M' = mu * (ta - mu) - (x * K - (y - 1) * g) - ((y - 1) * L - x * g) := by rw [hT, hM']; ring
  have f2 : T - M = mu * (ta - mu) - (x * K - (y - 1) * g) + ((y - 1) * L - x * g) := by rw [hT, hM]; ring
  have f3 : D - M' = x * (x * K - (y - 1) * g) + (y - 1) * ((y - 1) * L - x * g) - mu ^ 2 := by rw [hD, hM']; ring
  have k1 : M' ≤ T := not_lt.1 fun c => key (.inl c)
  have k2 : M' < D := lt_of_le_of_ne (not_lt.1 fun c => key (.inr (.inl c))) fun c => tie (by linarith) (by linarith)
  have k3 : M ≤ T := not_lt.1 fun c => key (.inr (.inr ⟨.inl c, .inr k2⟩))
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The half-turn, `1 ≤ y`.** Let `a = x K - y g > 0` and `b = y L - x g ≥ 0`, and suppose that the view along `d d'`, the
horizontal line of the plane `d d' m`, does not have one hill (this is `H2`). Then the view along the edge `dm` has one hill, or
the view along the normal of the plane `d m t'`. In special positions this is the view after a suitable small tilt. -/
theorem isLocallyRupert (hV : ConvexIndependent ℝ ((↑) : (solid e₁ e₂ n x y mu ta h) → ℝ³))
    (h11 : ⟪e₁, e₁⟫ = K) (h22 : ⟪e₂, e₂⟫ = L) (h12 : ⟪e₁, e₂⟫ = -g)
    (h1n : ⟪e₁, n⟫ = 0) (h2n : ⟪e₂, n⟫ = 0) (hn : ⟪n, n⟫ = 1) (hdet : 0 < K * L - g * g) (hg : 0 ≤ g)
    (ha : 0 < x * K - y * g) (hb : 0 ≤ y * L - x * g)
    (H2 : (x * (x * K - y * g) + y * (y * L - x * g)) * (ta - mu) + (x * K - y * g) * mu ≤ (y * L - x * g) * ta) :
    IsLocallyRupert (solid e₁ e₂ n x y mu ta h) := by
  by_contra hno
  obtain ⟨c1, c2, c3⟩ := H.edge_fails h11 h22 h12 h1n h2n hn ha hb hno
  have x0 := H.x_pos; have mu0 := H.mu_pos
  have S0 := H.slope
  have pl := H.plane
  have y0 : 0 < y := by linarith [H.y_ge]
  have de0 := sub_pos.2 H.mu_lt
  have low : mu < x * (ta - mu) := m_low x0 S0 H.y_ge mu0 (by
    rcases abs_cases ((y - 1) * L - x * g) with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c] <;> linarith) c3
  have K0 : 0 < K := pos_of_mul_pos_right (by linarith [mul_nonneg y0.le hg] : 0 < x * K) x0.le
  have L0 : 0 < L := pos_of_mul_pos_right (by linarith [mul_nonneg hg hg] : 0 < K * L) K0.le
  obtain ⟨P, hP⟩ : ∃ P, (1 + x - y) * P = ta - y * (ta - mu) := ⟨(ta - y * (ta - mu)) / (1 + x - y), by field_simp⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ta - P - mu := ⟨_, rfl⟩
  have P0 : 0 < P := pos_of_mul_pos_right (by rw [hP]; exact pl) S0.le
  have R0 : 0 < R := by
    refine pos_of_mul_pos_right (a := 1 + x - y) ?_ S0.le
    rw [show (1 + x - y) * R = x * (ta - mu) - mu by rw [hR]; linear_combination -hP]
    linarith
  obtain ⟨A, eA⟩ : ∃ A, (K * L - g * g) * A = P * L + R * g := ⟨(P * L + R * g) / (K * L - g * g), mul_div_cancel₀ _ hdet.ne'⟩
  obtain ⟨B, eB⟩ : ∃ B, (K * L - g * g) * B = P * g + R * K := ⟨(P * g + R * K) / (K * L - g * g), mul_div_cancel₀ _ hdet.ne'⟩
  have A0 : 0 < A := pos_of_mul_pos_right (by rw [eA]; positivity) hdet.le
  have B0 : 0 < B := pos_of_mul_pos_right (by rw [eB]; positivity) hdet.le
  have hA : K * A - g * B = P := mul_left_cancel₀ hdet.ne' (by linear_combination K * eA - g * eB)
  have hB : L * B - g * A = R := mul_left_cancel₀ hdet.ne' (by linear_combination L * eB - g * eA)
  refine hno (H.hasInwardMotion_of_plane hV h11 h22 h12 h1n h2n hn ha hb hP hR hA hB rfl P0 R0 A0 B0
    (shift_det_pos mu0 S0 hP hR hdet hA hB ha H2) fun q1 q2 => ?_).isLocallyRupert
  -- `t` and `m'` have the same shadow
  obtain ⟨s1, s2, s3, s4⟩ := same_shadow_m H.mu_lt H.ta_lt mu0 H.y_ge x0 (by linarith) B0 H.t2 q1 q2
    (shift_eq hP hR hA hB) c1 c2
  refine hno (H.hasInwardMotion_of_tie_t h11 h22 h12 h1n h2n hn ha hb c3 s3 s4 ?_).isLocallyRupert
  have g1 : K - g = (ta - mu) * P := by linear_combination -K * s1 + g * s2 + (ta - mu) * hA
  have g2 : L - g = (ta - mu) * R := by linear_combination -L * s2 + g * s1 + (ta - mu) * hB
  rw [g1, g2, show (1 - x) * ((ta - mu) * P) - y * ((ta - mu) * R) + (ta - mu) * ta = 2 * ((ta - mu) * P) by
    rw [hR]; linear_combination -(ta - mu) * hP]
  positivity

end EdgeData

end MinimalityExtra.HalfTurn
