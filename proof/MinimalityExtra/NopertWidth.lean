module

public import MinimalityExtra.PlateSolids
public import MinimalityExtra.CommonDepth

/-!
# A nopert is not thin

Let `d` be the diameter of a solid with `n` vertices that is not Rupert.  Then its width in every direction is at least
`d / (2 N²)`, where `N = n (n - 1) (n - 2) / 6` is the number of the triples of vertices (`le_width_of_not_isRupert`).
With seven vertices it is at least `d / 2000` (`seven_le_width_of_not_isRupert`).

The proof: Let `e` be the direction of the diameter.  Three vertices with the heights `a ≤ c ≤ b` along `e` give a chord across
`e`: from the vertex at the height `c` to the point at this height on the segment of the other two.  Let `h` be the length of
the longest one of these chords.

* The width of the solid in every direction across `e` is at most `2 h` (`across_le`).
* There are only `N` such chords.  So some direction `g` across `e` has the angle at least `π / (2 N)` to all planes perpendicular
  to one of them, up to a small error (`exists_direction`).  Tilt `g` toward `e` until the width is least.  Then it is attained at a chord
  of a triple.  So the width is at most `h cos (π / (2 N))` (`exists_tilt`).
* The diameter and the chord of length `h` are perpendicular.  If the width in some direction is `w`, then the solid has a shadow in a box
  `2 h × w`.  So `2 h / d + w / h ≥ 1` (`le_of_chords`).  The second item gives a lower bound for `h`, and then this gives the bound for `w`,
  unless `h` is almost `d / 2` or larger.
* In that case, a thin solid is a plate and not a needle, and it is Rupert (`isRupert_of_flat_shadow`).
-/

@[expose] public section

namespace MinimalityExtra.NopertWidth

open Minimality

open scoped RealInnerProductSpace
open Finset

/-! ## The chord of a triple -/

/-- For the heights `a ≤ c ≤ b` along `e`, this is `b - a` times the chord across `e` from the third point to the segment of the first two.
Up to the sign, it does not depend on the order of the points. -/
noncomputable def tri (e a b c : ℝ³) : ℝ³ := ⟪e, b - c⟫ • a + ⟪e, c - a⟫ • b + ⟪e, a - b⟫ • c

theorem inner_tri (e a b c v : ℝ³) :
    ⟪v, tri e a b c⟫ = (⟪e, b⟫ - ⟪e, c⟫) * ⟪v, a⟫ + (⟪e, c⟫ - ⟪e, a⟫) * ⟪v, b⟫ + (⟪e, a⟫ - ⟪e, b⟫) * ⟪v, c⟫ := by
  simp only [tri, inner_add_right, real_inner_smul_right, inner_sub_right]

theorem inner_self_tri (e a b c : ℝ³) : ⟪e, tri e a b c⟫ = 0 := by
  rw [inner_tri]; ring

theorem tri_eq_or {e a b c a' b' c' : ℝ³} (h1 : a' ≠ b') (h2 : a' ≠ c') (h3 : b' ≠ c')
    (h : ({a', b', c'} : Finset ℝ³) = {a, b, c}) : tri e a' b' c' = tri e a b c ∨ tri e a' b' c' = -tri e a b c := by
  have i1 : a' ∈ ({a, b, c} : Finset ℝ³) := h ▸ by simp
  have i2 : b' ∈ ({a, b, c} : Finset ℝ³) := h ▸ by simp
  have i3 : c' ∈ ({a, b, c} : Finset ℝ³) := h ▸ by simp
  simp only [mem_insert, mem_singleton] at i1 i2 i3
  clear h
  rcases i1 with i1 | i1 | i1 <;> rcases i2 with i2 | i2 | i2 <;> rcases i3 with i3 | i3 | i3 <;>
    first
    | exact absurd (i1.trans i2.symm) h1
    | exact absurd (i1.trans i3.symm) h2
    | exact absurd (i2.trans i3.symm) h3
    | (left; rw [i1, i2, i3]; done)
    | (left; rw [i1, i2, i3]; simp only [tri, inner_sub_right]; module)
    | (right; rw [i1, i2, i3]; simp only [tri, inner_sub_right]; module)

/-! ## The least width in the directions `g + t e` -/

/-- The least value of the maximum of finitely many affine functions `x.1 + t x.2`, some of them increasing and some decreasing: It is attained
by a function that is not decreasing, and by one that is not increasing. -/
theorem exists_balance (S : Finset (ℝ × ℝ)) (hp : ∃ x ∈ S, 0 < x.2) (hn : ∃ x ∈ S, x.2 < 0) :
    ∃ t M : ℝ, (∀ x ∈ S, x.1 + t * x.2 ≤ M) ∧ (∃ x ∈ S, x.1 + t * x.2 = M ∧ 0 ≤ x.2) ∧ ∃ x ∈ S, x.1 + t * x.2 = M ∧ x.2 ≤ 0 := by
  obtain ⟨p, hpS, hp⟩ := hp
  obtain ⟨n, hnS, hn⟩ := hn
  have hS : S.Nonempty := ⟨p, hpS⟩
  set F : ℝ → ℝ := fun t => S.sup' hS (fun x => x.1 + t * x.2) with hF
  have hFc : Continuous F := Continuous.finset_sup'_apply hS fun i _ => by fun_prop
  have hle : ∀ t, ∀ x ∈ S, x.1 + t * x.2 ≤ F t := fun t x hx => le_sup' (fun x : ℝ × ℝ => x.1 + t * x.2) hx
  obtain ⟨t, ht⟩ : ∃ t, ∀ s, F t ≤ F s := by
    refine hFc.exists_forall_le' 0 ?_
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · have : Filter.Tendsto (fun t : ℝ => n.1 + t * n.2) Filter.atBot Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atBot_mul_const_of_neg hn)
      filter_upwards [this.eventually_ge_atTop (F 0)] with s hs using hs.trans (hle s n hnS)
    · have : Filter.Tendsto (fun t : ℝ => p.1 + t * p.2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left _ _ (Filter.tendsto_id.atTop_mul_const hp)
      filter_upwards [this.eventually_ge_atTop (F 0)] with s hs using hs.trans (hle s p hpS)
  have key : ∀ l : Filter ℝ, l.NeBot → l ≤ nhds t → (∀ x ∈ S, x.1 + t * x.2 = F t → ∀ᶠ s in l, x.1 + s * x.2 < F t) → False := by
    intro l hl hlt h
    have h1 : ∀ᶠ s in l, ∀ x ∈ S, x.1 + s * x.2 < F t := by
      refine (Filter.eventually_all_finset S).2 fun x hx => ?_
      rcases eq_or_lt_of_le (hle t x hx) with h0 | h0
      · exact h x hx h0
      · have hc : Continuous fun s : ℝ => x.1 + s * x.2 := by fun_prop
        exact hlt ((hc.tendsto t).eventually_lt_const h0)
    obtain ⟨s, hs⟩ := h1.exists
    exact absurd (ht s) (not_le.2 ((sup'_lt_iff hS).2 hs))
  refine ⟨t, F t, hle t, ?_, ?_⟩
  · by_contra! hc
    refine key (nhdsWithin t (Set.Ioi t)) inferInstance nhdsWithin_le_nhds fun x hx h0 => ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← h0]
    have := mul_lt_mul_of_neg_right (Set.mem_Ioi.1 hs) (hc x hx h0)
    linarith
  · by_contra! hc
    refine key (nhdsWithin t (Set.Iio t)) inferInstance nhdsWithin_le_nhds fun x hx h0 => ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← h0]
    have := mul_lt_mul_of_pos_right (Set.mem_Iio.1 hs) (hc x hx h0)
    linarith

/-- The chords of the triples of `V` have width at most `M` in the direction `g`. -/
def TriLe (V : Finset ℝ³) (e g : ℝ³) (M : ℝ) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c → ⟪e, a⟫ ≤ ⟪e, c⟫ → ⟪e, c⟫ ≤ ⟪e, b⟫ → ⟪e, a⟫ < ⟪e, b⟫ →
    |⟪g, tri e a b c⟫| ≤ M * (⟪e, b⟫ - ⟪e, a⟫)

/-- The width of a segment `a b` and a point `c` at a height between the heights of `a` and `b`, if the segment is level for `f = g + t e`. -/
theorem abs_sub_le_of_level {V : Finset ℝ³} {e g : ℝ³} {M : ℝ} (hM : 0 ≤ M) (H : TriLe V e g M)
    {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hpq : ⟪e, p⟫ < ⟪e, q⟫) (t : ℝ) {a b c : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : ⟪g + t • e, a⟫ = ⟪g + t • e, b⟫) (h1 : ⟪e, a⟫ ≤ ⟪e, c⟫) (h2 : ⟪e, c⟫ ≤ ⟪e, b⟫) :
    |⟪g + t • e, a⟫ - ⟪g + t • e, c⟫| ≤ M := by
  by_contra! hcon
  have hf : ∀ x y z, ⟪g, tri e x y z⟫ = ⟪g + t • e, tri e x y z⟫ := by
    intro x y z; rw [inner_add_left, real_inner_smul_left, inner_self_tri]; ring
  have hac : a ≠ c := by rintro rfl; rw [sub_self, abs_zero] at hcon; linarith
  have hbc : b ≠ c := by rintro rfl; rw [hab, sub_self, abs_zero] at hcon; linarith
  have fin : ∀ L : ℝ, 0 < L → |L * (⟪g + t • e, a⟫ - ⟪g + t • e, c⟫)| ≤ M * L → False := by
    intro L hL h
    rw [abs_mul, abs_of_pos hL] at h
    nlinarith only [hcon, hL, h]
  rcases (h1.trans h2).lt_or_eq with h3 | h3
  · have := H a ha b hb c hc (by rintro rfl; exact lt_irrefl _ h3) hac hbc h1 h2 h3
    rw [hf, inner_tri, ← hab] at this
    refine fin _ (sub_pos.2 h3) (le_of_eq_of_le ?_ this)
    congr 1; ring
  · have h4 : ⟪e, a⟫ = ⟪e, c⟫ := le_antisymm h1 (h3 ▸ h2)
    rcases lt_or_ge ⟪e, p⟫ ⟪e, c⟫ with h5 | h5
    · have := H p hp a ha c hc (by rintro rfl; exact absurd h4 h5.ne) (by rintro rfl; exact lt_irrefl _ h5) hac h5.le h4.ge
        (h4 ▸ h5)
      rw [hf, inner_tri, h4] at this
      refine fin _ (sub_pos.2 h5) (le_of_eq_of_le ?_ this)
      congr 1; ring
    · have h6 := h5.trans_lt hpq
      have := H a ha q hq c hc (by rintro rfl; exact absurd h4 h6.ne') hac (by rintro rfl; exact lt_irrefl _ h6) h4.le h6.le
        (h4 ▸ h6)
      rw [hf, inner_tri, h4] at this
      refine fin _ (sub_pos.2 h6) (le_of_eq_of_le ?_ this)
      congr 1; ring

/-- **Tilt a direction.**  If the chords of the triples have width at most `M` in the direction `g`, then the solid has width at most `M` in
some direction `g + t e` (measured without dividing by the length). -/
theorem exists_tilt {V : Finset ℝ³} {e g : ℝ³} {M : ℝ} (hM : 0 ≤ M) (H : TriLe V e g M)
    {p q : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hpq : ⟪e, p⟫ < ⟪e, q⟫) :
    ∃ t : ℝ, ∀ y ∈ V, ∀ z ∈ V, ⟪g + t • e, y - z⟫ ≤ M := by
  classical
  obtain ⟨t, W, hW, ⟨x, hx, hx1, hx2⟩, x', hx', hx1', hx2'⟩ := exists_balance
    ((V ×ˢ V).image fun x => (⟪g, x.1 - x.2⟫, ⟪e, x.1 - x.2⟫))
    ⟨_, mem_image_of_mem _ (mk_mem_product hq hp), by simp only [inner_sub_right]; linarith⟩
    ⟨_, mem_image_of_mem _ (mk_mem_product hp hq), by simp only [inner_sub_right]; linarith⟩
  obtain ⟨⟨y, z⟩, hyz, rfl⟩ := mem_image.1 hx
  obtain ⟨⟨y', z'⟩, hyz', rfl⟩ := mem_image.1 hx'
  obtain ⟨hy, hz⟩ := mem_product.1 hyz
  obtain ⟨hy', hz'⟩ := mem_product.1 hyz'
  have hf : ∀ v, ⟪g + t • e, v⟫ = ⟪g, v⟫ + t * ⟪e, v⟫ := by
    intro v; rw [inner_add_left, real_inner_smul_left]
  have hW' : ∀ y ∈ V, ∀ z ∈ V, ⟪g + t • e, y⟫ - ⟪g + t • e, z⟫ ≤ W := by
    intro y hy z hz
    have := hW _ (mem_image_of_mem _ (mk_mem_product hy hz))
    rw [← inner_sub_right, hf]; exact this
  simp only at hy hz hy' hz' hx1 hx1' hx2 hx2'
  rw [← hf, inner_sub_right] at hx1 hx1'
  rw [inner_sub_right] at hx2 hx2'
  have e1 := hW' y hy z' hz'
  have e2 := hW' y' hy' z hz
  refine ⟨t, fun a ha b hb => ?_⟩
  rw [inner_sub_right]
  refine (hW' a ha b hb).trans ?_
  rcases le_or_gt ⟪e, z⟫ ⟪e, y'⟫ with h | h
  · have := abs_sub_le_of_level hM H hp hq hpq t hz hz' hy' (by linarith) h (by linarith)
    have := (abs_le.1 this).1
    linarith
  · have := abs_sub_le_of_level hM H hp hq hpq t hy' hy hz (by linarith) h.le (by linarith)
    have := (abs_le.1 this).2
    linarith

/-! ## A direction far from all chords -/

theorem exists_unit_orth (u v : ℝ³) : ∃ f : ℝ³, ⟪f, f⟫ = 1 ∧ ⟪f, u⟫ = 0 ∧ ⟪f, v⟫ = 0 := by
  classical
  set S := Submodule.span ℝ (({u, v} : Finset ℝ³) : Set ℝ³) with hS
  have h1 : Module.finrank ℝ S ≤ 2 := (finrank_span_finset_le_card _).trans card_le_two
  have h2 := S.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : Sᗮ ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h2; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hu : ⟪x, u⟫ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal S x).1 hx u (Submodule.subset_span (by simp))
  have hv : ⟪x, v⟫ = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal S x).1 hx v (Submodule.subset_span (by simp))
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · rw [real_inner_smul_left, hu, mul_zero]
  · rw [real_inner_smul_left, hv, mul_zero]

/-- There are at most `N` triples.  If `2 N β < π`, then some direction across `e` has at least the angle `β` to all planes perpendicular to
one of the chords. -/
theorem exists_direction (V : Finset ℝ³) (e : ℝ³) (he : ⟪e, e⟫ = 1) (β : ℝ) (hβ : 0 ≤ β) (hβ2 : β ≤ Real.pi / 2)
    (hN : 2 * (V.card.choose 3 : ℝ) * β < Real.pi) :
    ∃ g : ℝ³, ⟪g, g⟫ = 1 ∧ ⟪g, e⟫ = 0 ∧ ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
      |⟪g, tri e a b c⟫| ≤ ‖tri e a b c‖ * Real.cos β := by
  classical
  obtain ⟨d, hdd, hde, -⟩ := exists_unit_orth e e
  obtain ⟨f, g, hff, hgg, hfg, hfe, hge, -, -, -, -, hpar⟩ := exists_shadow_frame e d he 1 one_pos
    (by rw [← real_inner_self_eq_norm_sq, hdd, real_inner_comm, hde]; ring)
  have hA : ∀ u : ℝ³, ∃ α : ℝ, ⟪e, u⟫ = 0 → ⟪f, u⟫ = ‖u‖ * Real.cos α ∧ ⟪g, u⟫ = ‖u‖ * Real.sin α := by
    intro u
    set z : ℂ := ⟨⟪f, u⟫, ⟪g, u⟫⟩ with hz
    refine ⟨z.arg, fun hu => ?_⟩
    have hn : ‖z‖ = ‖u‖ := by
      have h1 : ‖z‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hz]
        have := hpar u
        rw [hu] at this
        simp only
        linarith only [this]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1
    constructor
    · rw [← hn, Complex.norm_mul_cos_arg]
    · rw [← hn, Complex.norm_mul_sin_arg]
  choose A hA using hA
  have hT : ∀ s : Finset ℝ³, ∃ w : ℝ³, ⟪e, w⟫ = 0 ∧ ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ({a, b, c} : Finset ℝ³) = s →
      tri e a b c = w ∨ tri e a b c = -w := by
    intro s
    by_cases h : ∃ a b c : ℝ³, ({a, b, c} : Finset ℝ³) = s
    · obtain ⟨a, b, c, rfl⟩ := h
      exact ⟨tri e a b c, inner_self_tri _ _ _ _, fun a' b' c' h1 h2 h3 h => tri_eq_or h1 h2 h3 h⟩
    · exact ⟨0, inner_zero_right _, fun a b c _ _ _ hs => (h ⟨a, b, c, hs⟩).elim⟩
  choose T hT0 hT using hT
  obtain ⟨φ, hφ⟩ := FlatSolids.exists_angle (V.powersetCard 3) (fun s => A (T s)) (fun _ => β) (fun _ _ => hβ)
    (by rw [sum_const, card_powersetCard, nsmul_eq_mul]; linarith only [hN])
  have hd : ∀ v, ⟪Real.cos φ • f + Real.sin φ • g, v⟫ = Real.cos φ * ⟪f, v⟫ + Real.sin φ * ⟪g, v⟫ := by
    intro v; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine ⟨Real.cos φ • f + Real.sin φ • g, ?_, ?_, fun a ha b hb c hc h1 h2 h3 => ?_⟩
  · rw [hd, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, hff, hgg, hfg, real_inner_comm f g, hfg]
    linear_combination Real.sin_sq_add_cos_sq φ
  · rw [hd, hfe, hge]; ring
  · have hs : ({a, b, c} : Finset ℝ³) ∈ V.powersetCard 3 := by
      rw [mem_powersetCard]
      refine ⟨?_, card_eq_three.2 ⟨a, b, c, h1, h2, h3, rfl⟩⟩
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h4 := hφ _ hs
    set w := T {a, b, c} with hw
    obtain ⟨i1, i2⟩ := hA w (hT0 _)
    have h5 : |⟪Real.cos φ • f + Real.sin φ • g, w⟫| ≤ ‖w‖ * Real.cos β := by
      have e1 : ⟪Real.cos φ • f + Real.sin φ • g, w⟫ = ‖w‖ * Real.cos (φ - A w) := by
        rw [hd, i1, i2, Real.cos_sub]; ring
      rw [e1, abs_mul, abs_of_nonneg (norm_nonneg w)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      have hc0 : 0 ≤ Real.cos β := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hβ2
      have hs0 : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ (by linarith [Real.pi_pos])
      refine abs_le_of_sq_le_sq ?_ hc0
      have h6 := pow_le_pow_left₀ hs0 h4.le 2
      rw [sq_abs] at h6
      linarith [Real.sin_sq_add_cos_sq β, Real.sin_sq_add_cos_sq (φ - A w)]
    rcases hT _ a b c h1 h2 h3 rfl with h | h
    · rw [h]; exact h5
    · rw [h, inner_neg_right, abs_neg, norm_neg]; exact h5

/-! ## The longest chord across the diameter -/

/-- `h` is the length of the longest chord of a triple. -/
theorem exists_chord (V : Finset ℝ³) (e p : ℝ³) (hp : p ∈ V) :
    ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ z ∈ convexHull ℝ (V : Set ℝ³), ⟪e, z - y⟫ = 0 ∧
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ⟪e, a⟫ ≤ ⟪e, c⟫ → ⟪e, c⟫ ≤ ⟪e, b⟫ → ⟪e, a⟫ < ⟪e, b⟫ →
        ‖tri e a b c‖ ≤ ‖z - y‖ * (⟪e, b⟫ - ⟪e, a⟫) := by
  classical
  have sub := subset_convexHull ℝ (V : Set ℝ³)
  set S := (V ×ˢ V ×ˢ V).filter fun x => ⟪e, x.1⟫ ≤ ⟪e, x.2.2⟫ ∧ ⟪e, x.2.2⟫ ≤ ⟪e, x.2.1⟫ ∧ ⟪e, x.1⟫ < ⟪e, x.2.1⟫ with hS
  have mem : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ⟪e, a⟫ ≤ ⟪e, c⟫ → ⟪e, c⟫ ≤ ⟪e, b⟫ → ⟪e, a⟫ < ⟪e, b⟫ → (a, b, c) ∈ S :=
    fun a ha b hb c hc h1 h2 h3 => mem_filter.2 ⟨mk_mem_product ha (mk_mem_product hb hc), h1, h2, h3⟩
  rcases S.eq_empty_or_nonempty with h0 | h0
  · refine ⟨p, sub hp, p, sub hp, by rw [sub_self, inner_zero_right], fun a ha b hb c hc h1 h2 h3 => ?_⟩
    have := mem a ha b hb c hc h1 h2 h3
    rw [h0] at this; exact absurd this (notMem_empty _)
  obtain ⟨⟨a, b, c⟩, hx, hmax⟩ := S.exists_max_image (fun x => ‖tri e x.1 x.2.1 x.2.2‖ / (⟪e, x.2.1⟫ - ⟪e, x.1⟫)) h0
  obtain ⟨hx1, h1, h2, h3⟩ := mem_filter.1 hx
  obtain ⟨ha, hx2⟩ := mem_product.1 hx1
  obtain ⟨hb, hc⟩ := mem_product.1 hx2
  simp only at ha hb hc h1 h2 h3 hmax
  set L := ⟪e, b⟫ - ⟪e, a⟫ with hL
  have hL0 : 0 < L := sub_pos.2 h3
  set z : ℝ³ := ((⟪e, b⟫ - ⟪e, c⟫) / L) • a + ((⟪e, c⟫ - ⟪e, a⟫) / L) • b with hz
  have hzc : z - c = L⁻¹ • tri e a b c := by
    have h1 : L • z = (⟪e, b⟫ - ⟪e, c⟫) • a + (⟪e, c⟫ - ⟪e, a⟫) • b := by
      rw [hz, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hL0.ne', mul_div_cancel₀ _ hL0.ne']
    have h2 : L • (z - c) = tri e a b c := by
      rw [smul_sub, h1, tri, hL]
      simp only [inner_sub_right]
      module
    rw [← h2, smul_smul, inv_mul_cancel₀ hL0.ne', one_smul]
  refine ⟨c, sub hc, z, ?_, ?_, fun a' ha' b' hb' c' hc' h1' h2' h3' => ?_⟩
  · exact (convex_convexHull ℝ _) (sub ha) (sub hb) (div_nonneg (by linarith only [h2]) hL0.le) (div_nonneg (by linarith) hL0.le)
      (by rw [← add_div, div_eq_one_iff_eq hL0.ne', hL]; ring)
  · rw [hzc, real_inner_smul_right, inner_self_tri, mul_zero]
  · have := hmax _ (mem a' ha' b' hb' c' hc' h1' h2' h3')
    simp only at this
    rw [hzc, norm_smul, norm_inv, Real.norm_of_nonneg hL0.le, ← div_eq_inv_mul]
    exact (div_le_iff₀ (sub_pos.2 h3')).1 this

/-- The width of the solid across the diameter is at most `2 h`. -/
theorem across_le {V : Finset ℝ³} {e p q : ℝ³} {d h : ℝ} (hd : 0 < d) (hp : p ∈ V) (hq : q ∈ V) (he : ⟪e, e⟫ = 1) (hpq : q - p = d • e)
    (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d)
    (H : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ⟪e, a⟫ ≤ ⟪e, c⟫ → ⟪e, c⟫ ≤ ⟪e, b⟫ → ⟪e, a⟫ < ⟪e, b⟫ → ‖tri e a b c‖ ≤ h * (⟪e, b⟫ - ⟪e, a⟫))
    (f : ℝ³) (hf : ⟪f, f⟫ = 1) (hfe : ⟪f, e⟫ = 0) : ∀ y ∈ V, ∀ z ∈ V, ⟪f, y - z⟫ ≤ 2 * h := by
  have e1 : ⟪e, q⟫ - ⟪e, p⟫ = d := by rw [← inner_sub_right, hpq, real_inner_smul_right, he, mul_one]
  have f1 : ⟪f, q⟫ - ⟪f, p⟫ = 0 := by rw [← inner_sub_right, hpq, real_inner_smul_right, hfe, mul_zero]
  have he1 : ‖e‖ = 1 := by rw [norm_eq_sqrt_real_inner, he, Real.sqrt_one]
  have hf1 : ‖f‖ = 1 := by rw [norm_eq_sqrt_real_inner, hf, Real.sqrt_one]
  have key : ∀ v ∈ V, |⟪f, v⟫ - ⟪f, p⟫| ≤ h := by
    intro v hv
    have a1 : ⟪e, v⟫ - ⟪e, p⟫ ≤ d := by
      rw [← inner_sub_right]
      have := real_inner_le_norm e (v - p)
      rw [he1, one_mul] at this
      exact this.trans (hdiam v hv p hp)
    have a2 : ⟪e, q⟫ - ⟪e, v⟫ ≤ d := by
      rw [← inner_sub_right]
      have := real_inner_le_norm e (q - v)
      rw [he1, one_mul] at this
      exact this.trans (hdiam q hq v hv)
    have a3 := H p hp q hq v hv (by linarith) (by linarith) (by linarith)
    have a4 := abs_real_inner_le_norm f (tri e p q v)
    rw [hf1, one_mul, inner_tri] at a4
    have a5 : (⟪e, q⟫ - ⟪e, v⟫) * ⟪f, p⟫ + (⟪e, v⟫ - ⟪e, p⟫) * ⟪f, q⟫ + (⟪e, p⟫ - ⟪e, q⟫) * ⟪f, v⟫
        = -(d * (⟪f, v⟫ - ⟪f, p⟫)) := by
      linear_combination (⟪e, v⟫ - ⟪e, p⟫) * f1 - (⟪f, v⟫ - ⟪f, p⟫) * e1
    rw [a5, abs_neg, abs_mul, abs_of_pos hd] at a4
    rw [e1] at a3
    exact le_of_mul_le_mul_left (by linarith only [a3, a4]) hd
  intro y hy z hz
  have b1 := (abs_le.1 (key y hy)).2
  have b2 := (abs_le.1 (key z hz)).1
  rw [inner_sub_right]; linarith

/-- The diameter and the chord of length `h` are perpendicular, and the solid has a shadow in a box `2 h × w`. -/
theorem le_of_chords {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hR : ¬ IsRupert V)
    {e p q y z : ℝ³} {d h : ℝ} (hp : p ∈ V) (hq : q ∈ V) (hpq : q - p = d • e) (hd : ‖q - p‖ = d)
    (hy : y ∈ convexHull ℝ (V : Set ℝ³)) (hz : z ∈ convexHull ℝ (V : Set ℝ³)) (hyz : ⟪e, z - y⟫ = 0) (hh : ‖z - y‖ = h)
    (hac : ∀ f : ℝ³, ⟪f, f⟫ = 1 → ⟪f, e⟫ = 0 → ∀ y ∈ V, ∀ z ∈ V, ⟪f, y - z⟫ ≤ 2 * h)
    (n : ℝ³) (hn : ⟪n, n⟫ = 1) (w : ℝ) (hw : ∀ y ∈ V, ∀ z ∈ V, ⟪n, y - z⟫ ≤ w) : d * h ≤ 2 * h ^ 2 + w * d := by
  by_contra! hcon
  obtain ⟨f, hff, hfe, hfn⟩ := exists_unit_orth e n
  obtain ⟨z₁, hz₁, hm₁⟩ := V.exists_min_image (fun z => ⟪f, z⟫) ⟨p, hp⟩
  obtain ⟨z₂, hz₂, hm₂⟩ := V.exists_min_image (fun z => ⟪n, z⟫) ⟨p, hp⟩
  refine hR (isRupert_of_perpendicular_chords V hsol p q y z (subset_convexHull ℝ _ (mem_coe.2 hp))
    (subset_convexHull ℝ _ (mem_coe.2 hq)) hy hz (by rw [hpq, real_inner_smul_left, hyz, mul_zero]) f n hff hn hfn
    ⟪f, z₁⟫ ⟪n, z₂⟫ (2 * h) w (fun v hv => ⟨hm₁ v hv, ?_, hm₂ v hv, ?_⟩) ?_)
  · have := hac f hff hfe v hv z₁ hz₁; rw [inner_sub_right] at this; linarith
  · have := hw v hv z₂ hz₂; rw [inner_sub_right] at this; linarith
  · rw [hh, hd]; linarith

theorem vectorSpan_eq_top {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) :
    vectorSpan ℝ (V : Set ℝ³) = ⊤ := by
  rw [← direction_affineSpan, interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hsol, AffineSubspace.direction_top]

/-- A solid has positive width. -/
theorem exists_pos {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (n : ℝ³) (hn : ⟪n, n⟫ = 1) :
    ∃ y ∈ V, ∃ z ∈ V, 0 < ⟪n, y - z⟫ := by
  by_contra! hcon
  have h1 : (⊤ : Submodule ℝ ℝ³) ≤ LinearMap.ker (innerSL ℝ n).toLinearMap := by
    rw [← vectorSpan_eq_top hsol, vectorSpan, Submodule.span_le]
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have h1 := hcon y hy z hz
    have h2 := hcon z hz y hy
    rw [← neg_sub y z, inner_neg_right] at h2
    exact le_antisymm h1 (show 0 ≤ ⟪n, y - z⟫ by linarith)
  have h2 : ⟪n, n⟫ = 0 := h1 (Submodule.mem_top (x := n))
  linarith

/-- **The two chords.**  A solid that is not Rupert has a chord of a length `h` across its diameter `d`, such that `h` is not too small, and
every width `w` satisfies `d h ≤ 2 h² + w d`. -/
theorem exists_long_chord {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (hR : ¬ IsRupert V)
    {e p q : ℝ³} {d : ℝ} (hd : 0 < d) (hp : p ∈ V) (hq : q ∈ V) (he : ⟪e, e⟫ = 1) (hpq : q - p = d • e)
    (hdiam : ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d) (β : ℝ) (hβ : 0 ≤ β) (hβ2 : β ≤ Real.pi / 2)
    (hN : 2 * (V.card.choose 3 : ℝ) * β < Real.pi) :
    ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ z ∈ convexHull ℝ (V : Set ℝ³), ⟪e, z - y⟫ = 0 ∧ 0 < ‖z - y‖ ∧
      d * (1 - Real.cos β) ≤ 2 * ‖z - y‖ ∧
      ∀ n : ℝ³, ⟪n, n⟫ = 1 → ∀ w : ℝ, (∀ a ∈ V, ∀ b ∈ V, ⟪n, a - b⟫ ≤ w) → d * ‖z - y‖ ≤ 2 * ‖z - y‖ ^ 2 + w * d := by
  obtain ⟨y, hy, z, hz, hyz, H⟩ := exists_chord V e p hp
  have hac := across_le hd hp hq he hpq hdiam H
  have hd' : ‖q - p‖ = d := by
    rw [hpq, norm_smul, norm_eq_sqrt_real_inner e, he, Real.sqrt_one, mul_one, Real.norm_of_nonneg hd.le]
  have hmain := le_of_chords hsol hR hp hq hpq hd' hy hz hyz rfl hac
  have hpos : 0 < ‖z - y‖ := by
    obtain ⟨f, hff, hfe, -⟩ := exists_unit_orth e e
    obtain ⟨a, ha, b, hb, h⟩ := exists_pos hsol f hff
    linarith only [h, hac f hff hfe a ha b hb]
  refine ⟨y, hy, z, hz, hyz, hpos, ?_, hmain⟩
  obtain ⟨g, hgg, hge, hg⟩ := exists_direction V e he β hβ hβ2 hN
  have hc0 : 0 ≤ Real.cos β := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith only [hβ, hβ2]) hβ2
  have e1 : ⟪e, q⟫ - ⟪e, p⟫ = d := by rw [← inner_sub_right, hpq, real_inner_smul_right, he, mul_one]
  have hM : 0 ≤ ‖z - y‖ * Real.cos β := by positivity
  obtain ⟨t, ht⟩ := exists_tilt (V := V) (e := e) (g := g) hM (by
    intro a ha b hb c hc h1 h2 h3 h4 h5 h6
    refine (hg a ha b hb c hc h1 h2 h3).trans ?_
    have := mul_le_mul_of_nonneg_right (H a ha b hb c hc h4 h5 h6) hc0
    linarith) hp hq (by linarith)
  have hn2 : ⟪g + t • e, g + t • e⟫ = 1 + t ^ 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hgg, hge, real_inner_comm g e, hge, he]; ring
  set r := Real.sqrt (1 + t ^ 2) with hr
  have hr2 : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith only [sq_nonneg t])
  have hr0 : 0 < r := by linarith
  have h7 := hmain (r⁻¹ • (g + t • e)) (by
    rw [real_inner_smul_left, real_inner_smul_right, hn2, ← hr2]; field_simp) (‖z - y‖ * Real.cos β) (by
    intro a ha b hb
    rw [real_inner_smul_left, ← div_eq_inv_mul, div_le_iff₀ hr0]
    exact (ht a ha b hb).trans (le_mul_of_one_le_right hM hr1))
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

/-! ## Long chords: the solid is a plate -/

/-- If the chord is long and the solid is thin, then it is not a needle. -/
theorem across_of_long {V : Finset ℝ³} {e p q y z n : ℝ³} {d : ℝ} (hd : 0 < d) (hp : p ∈ V) (hq : q ∈ V) (he : ⟪e, e⟫ = 1)
    (hpq : q - p = d • e) (hy : y ∈ convexHull ℝ (V : Set ℝ³)) (hz : z ∈ convexHull ℝ (V : Set ℝ³)) (hyz : ⟪e, z - y⟫ = 0)
    (hh : 0.45 * d ≤ ‖z - y‖) (hn : ⟪n, n⟫ = 1) (hw : ∀ a ∈ V, ∀ b ∈ V, ⟪n, a - b⟫ ≤ d / 32) (g : ℝ³) (hg : ⟪g, g⟫ = 1) (hgn : ⟪g, n⟫ = 0) :
    ∃ a ∈ V, ∃ b ∈ V, 0.3 * d ≤ ⟪g, a - b⟫ := by
  by_contra! hcon
  have hull : ∀ (m : ℝ³) (w : ℝ), (∀ a ∈ V, ∀ b ∈ V, ⟪m, a - b⟫ ≤ w) → ∀ x ∈ convexHull ℝ (V : Set ℝ³), ∀ x' ∈ convexHull ℝ (V : Set ℝ³),
      |⟪m, x - x'⟫| ≤ w := by
    intro m w h
    have h1 : ∀ x ∈ convexHull ℝ (V : Set ℝ³), ∀ x' ∈ convexHull ℝ (V : Set ℝ³), ⟪m, x - x'⟫ ≤ w := by
      intro x hx x' hx'
      have a1 : ∀ b ∈ V, ⟪m, x⟫ ≤ w + ⟪m, b⟫ := fun b hb => CommonDepth.le_of_mem_hull (fun a ha => by
        have := h a ha b hb; rw [inner_sub_right] at this; linarith only [this]) hx
      have a2 : ⟪-m, x'⟫ ≤ w - ⟪m, x⟫ := CommonDepth.le_of_mem_hull (fun b hb => by
        rw [inner_neg_left]; linarith only [a1 b hb]) hx'
      rw [inner_neg_left] at a2
      rw [inner_sub_right]; linarith
    intro x hx x' hx'
    refine abs_le.2 ⟨?_, h1 x hx x' hx'⟩
    have := h1 x' hx' x hx
    rw [← neg_sub x x', inner_neg_right] at this; linarith
  have sub := subset_convexHull ℝ (V : Set ℝ³)
  set h := ‖z - y‖ with hhd
  have h0 : 0 < h := by linarith
  have hg' : ∀ a ∈ V, ∀ b ∈ V, ⟪g, a - b⟫ ≤ 0.3 * d := fun a ha b hb => (hcon a ha b hb).le
  have g1 := hull g _ hg' q (sub hq) p (sub hp)
  have g2 := hull g _ hg' z hz y hy
  have n1 := hull n _ hw q (sub hq) p (sub hp)
  have n2 := hull n _ hw z hz y hy
  rw [hpq, real_inner_smul_right, abs_mul, abs_of_pos hd] at g1 n1
  have g1' : |⟪g, e⟫| ≤ 0.3 := le_of_mul_le_mul_left (by linarith only [g1]) hd
  have n1' : |⟪n, e⟫| ≤ 1 / 32 := le_of_mul_le_mul_left (by linarith only [n1]) hd
  -- Parseval in a frame along `e` and the chord
  obtain ⟨f, k, -, hkk, -, -, -, -, -, hf, -, hpar⟩ := exists_shadow_frame e (z - y) he h h0 (by rw [hyz]; ring)
  have hf' : ∀ v, ⟪f, v⟫ * h = ⟪v, z - y⟫ := by
    intro v; rw [hf, hyz, zero_mul, sub_zero, div_mul_cancel₀ _ h0.ne', real_inner_comm]
  have g2' : |⟪f, g⟫| ≤ 0.67 := by
    refine le_of_mul_le_mul_right ?_ h0
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, hf']; linarith only [hh, h0, g2]
  have n2' : |⟪f, n⟫| ≤ 0.07 := by
    refine le_of_mul_le_mul_right ?_ h0
    rw [← abs_of_pos h0, ← abs_mul, abs_of_pos h0, hf']; linarith only [hh, h0, n2]
  have p1 := hpar g
  have p2 := hpar n
  rw [← real_inner_self_eq_norm_sq, hg, real_inner_comm g e, real_inner_comm g k] at p1
  rw [← real_inner_self_eq_norm_sq, hn, real_inner_comm n e, real_inner_comm n k] at p2
  -- Bessel for `k`
  obtain ⟨f', k', -, -, -, -, -, -, -, hf'', -, hpar'⟩ := exists_shadow_frame n g hn 1 one_pos
    (by rw [← real_inner_self_eq_norm_sq, hg, real_inner_comm, hgn]; ring)
  have p3 := hpar' k
  rw [hf'', real_inner_comm g n, hgn, ← real_inner_self_eq_norm_sq, hkk] at p3
  have q1 := sq_le_sq' (abs_le.1 g1').1 (abs_le.1 g1').2
  have q2 := sq_le_sq' (abs_le.1 n1').1 (abs_le.1 n1').2
  have q3 := sq_le_sq' (abs_le.1 g2').1 (abs_le.1 g2').2
  have q4 := sq_le_sq' (abs_le.1 n2').1 (abs_le.1 n2').2
  have q5 := sq_nonneg ⟪k', k⟫
  norm_num at q1 q2 q3 q4 p3
  linarith only [p1, p2, q5, q1, q2, q3, q4, p3]

/-! ## The bounds -/

theorem cos_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 0.4) : x ^ 2 * (1 / 2 - x ^ 2 * (5 / 96)) ≤ 1 - Real.cos x := by
  have h := (abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_nonneg h0]; linarith))).2
  rw [abs_of_nonneg h0] at h
  linarith only [h]

/-- A solid has at least four vertices. -/
theorem four_le_card {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) : 4 ≤ V.card := by
  classical
  by_contra! hc
  rcases V.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp at hsol
  obtain ⟨m, hm⟩ : ∃ m, V.card = m + 1 := Nat.exists_eq_succ_of_ne_zero (card_pos.2 ⟨p, hp⟩).ne'
  have h3 := finrank_vectorSpan_image_finset_le ℝ (id : ℝ³ → ℝ³) V hm
  rw [image_id, vectorSpan_eq_top hsol, finrank_top, finrank_euclideanSpace_fin] at h3
  omega

/-- A pair of vertices at the largest distance. -/
theorem exists_diameter {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) :
    ∃ d : ℝ, 0 < d ∧ ∃ p ∈ V, ∃ q ∈ V, ∃ e : ℝ³, ⟪e, e⟫ = 1 ∧ q - p = d • e ∧ ‖q - p‖ = d ∧ ∀ y ∈ V, ∀ z ∈ V, ‖y - z‖ ≤ d := by
  obtain ⟨f, hff, -, -⟩ := exists_unit_orth 0 0
  obtain ⟨a, ha, b, hb, h⟩ := exists_pos hsol f hff
  obtain ⟨⟨q, p⟩, hx, hmax⟩ := (V ×ˢ V).exists_max_image (fun x => ‖x.1 - x.2‖) ⟨(a, b), mk_mem_product ha hb⟩
  obtain ⟨hq, hp⟩ := mem_product.1 hx
  simp only at hq hp hmax
  have hd : 0 < ‖q - p‖ := by
    refine lt_of_lt_of_le (norm_pos_iff.2 fun h0 => ?_) (hmax (a, b) (mk_mem_product ha hb))
    simp only at h0
    rw [h0, inner_zero_right] at h; exact lt_irrefl _ h
  refine ⟨‖q - p‖, hd, p, hp, q, hq, ‖q - p‖⁻¹ • (q - p), ?_, ?_, rfl, fun y hy z hz => hmax (y, z) (mk_mem_product hy hz)⟩
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  · rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

/-- **At most seven vertices.**  A solid that is not Rupert has width at least `1 / 2000` of its diameter. -/
theorem seven_le_width_of_not_isRupert {V : Finset ℝ³} (hV : V.card ≤ 7) (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hR : ¬ IsRupert V) {x y : ℝ³} (hx : x ∈ V) (hy : y ∈ V) {n : ℝ³} (hn : ‖n‖ = 1) :
    ∃ a ∈ V, ∃ b ∈ V, ‖x - y‖ / 2000 ≤ ⟪n, a - b⟫ := by
  obtain ⟨d, hd, p, hp, q, hq, e, he, hpq, hpqd, hdiam⟩ := exists_diameter hsol
  have hn' : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  by_contra! hcon
  have hw : ∀ a ∈ V, ∀ b ∈ V, ⟪n, a - b⟫ ≤ d / 2000 := fun a ha b hb => by
    linarith only [hcon a ha b hb, hdiam x hx y hy]
  have hpi := Real.pi_gt_d4
  have hK : (V.card.choose 3 : ℝ) ≤ 35 := by
    have : V.card.choose 3 ≤ Nat.choose 7 3 := Nat.choose_le_choose 3 hV
    exact_mod_cast this
  obtain ⟨u, hu, v, hv, huv, h0, h1, h2⟩ := exists_long_chord hsol hR hd hp hq he hpq hdiam 0.0448 (by norm_num) (by linarith) (by linarith)
  have h3 := h2 n hn' _ hw
  have h4 := cos_le 0.0448 (by norm_num) (by norm_num)
  set h := ‖v - u‖ with hh
  have h5 : 0.0005016 * d ≤ h := by
    have := mul_le_mul_of_nonneg_left h4 hd.le
    norm_num at this ⊢
    linarith only [h0, h1, this]
  rcases le_or_gt h (0.45 * d) with h6 | h6
  · have i1 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)
    have i2 := mul_le_mul_of_nonneg_left h5 hd.le
    have i3 := mul_pos hd hd
    linarith only [h3, i1, i2, i3]
  · exact hR (isRupert_of_flat_seven V hsol hV n hn' d p q hp hq hpqd hdiam (fun a ha b hb => by linarith only [hd, hw a ha b hb])
      fun g hg hgn => by
        obtain ⟨a, ha, b, hb,
          h⟩ := across_of_long hd hp hq he hpq hu hv huv h6.le hn' (fun a ha b hb => by linarith only [hd, hw a ha b hb]) g hg hgn
        exact ⟨a, ha, b, hb, by linarith only [hd, h]⟩)

/-- The inequality for `isRupert_of_flat_shadow`, with `X = 1 / N²` and `Y = 1 / n²`. -/
theorem plate_general {X Y s : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hY : Y ≤ 1 / 16) (h0 : 0.3 ≤ s) (h1 : s ≤ 1 - Y) :
    0.501 * X * (1 + Real.sqrt (1 - s ^ 2)) < s * (1 - s) := by
  rcases le_total s 0.9 with h | h
  · have h2 : Real.sqrt (1 - s ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith only [])
    have h3 := mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h)
    have h4 := mul_le_mul_of_nonneg_left h2 hX.le
    linarith only [hX, hXY, hY, h1, h3, h4]
  · have h2 : Real.sqrt (1 - s ^ 2) ≤ 0.44 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have h3 := mul_le_mul_of_nonneg_left h2 hX.le
    have h4 := mul_le_mul h (le_sub_comm.1 h1) (by linarith only [hX, hXY]) (by linarith)
    linarith only [hX, hXY, h3, h4]

theorem le_choose_three {k : ℕ} (hk : 4 ≤ k) : k ≤ k.choose 3 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1).choose 3 = k.choose 2 + k.choose 3 := Nat.choose_succ_succ k 2
    have h2 : 0 < k.choose 2 := Nat.choose_pos (by omega)
    omega

/-- **A nopert is not thin.**  A solid that is not Rupert has width at least `1 / (2 N²)` of its diameter, where `N` is the number of the
triples of vertices. -/
theorem le_width_of_not_isRupert {V : Finset ℝ³} (hsol : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty)
    (hR : ¬ IsRupert V) {x y : ℝ³} (hx : x ∈ V) (hy : y ∈ V) {n : ℝ³} (hn : ‖n‖ = 1) :
    ∃ a ∈ V, ∃ b ∈ V, ‖x - y‖ / (2 * (V.card.choose 3 : ℝ) ^ 2) ≤ ⟪n, a - b⟫ := by
  obtain ⟨d, hd, p, hp, q, hq, e, he, hpq, hpqd, hdiam⟩ := exists_diameter hsol
  have hn' : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h4 := four_le_card hsol
  have hk4 : (4 : ℝ) ≤ V.card := by exact_mod_cast h4
  have hkK : (V.card : ℝ) ≤ V.card.choose 3 := by exact_mod_cast le_choose_three h4
  set K : ℝ := (V.card.choose 3 : ℝ) with hK
  set k : ℝ := (V.card : ℝ) with hk
  have hk0 : 0 < k := by linarith only [hk4]
  have hK0 : 0 < K := by linarith
  set X := K⁻¹ ^ 2 with hX
  set Y := k⁻¹ ^ 2 with hY
  have ki : k⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ hk0 (by norm_num)]; linarith
  have Ki : K⁻¹ ≤ k⁻¹ := inv_anti₀ hk0 hkK
  have ki0 : 0 < k⁻¹ := inv_pos.2 hk0
  have Ki0 : 0 < K⁻¹ := inv_pos.2 hK0
  have X0 : 0 < X := by positivity
  have XY : X ≤ Y := pow_le_pow_left₀ Ki0.le Ki 2
  have Y1 : Y ≤ 1 / 16 := (pow_le_pow_left₀ ki0.le ki 2).trans (by norm_num)
  by_contra! hcon
  have hw : ∀ a ∈ V, ∀ b ∈ V, ⟪n, a - b⟫ ≤ X / 2 * d := fun a ha b hb => by
    have e1 : ‖x - y‖ / (2 * K ^ 2) = X / 2 * ‖x - y‖ := by rw [hX]; field_simp
    have h1 := hcon a ha b hb
    rw [e1] at h1
    exact h1.le.trans (mul_le_mul_of_nonneg_left (hdiam x hx y hy) (by positivity))
  have hpi := Real.pi_gt_d4
  obtain ⟨u, hu, v, hv, huv, h0, h1, h2⟩ := exists_long_chord hsol hR hd hp hq he hpq hdiam (1.55 * K⁻¹) (by positivity) (by linarith)
    (by rw [← hK, show 2 * K * (1.55 * K⁻¹) = 3.1 * (K * K⁻¹) by ring, mul_inv_cancel₀ hK0.ne']; linarith only [X0, XY, Y1, hpi])
  have h3 := h2 n hn' _ hw
  have h4 := cos_le (1.55 * K⁻¹) (by positivity) (by linarith only [ki, Ki, X0, XY, Y1])
  set h := ‖v - u‖ with hh
  have h5 : 0.59 * X * d ≤ h := by
    have i1 : 1.18 * X ≤ 1 - Real.cos (1.55 * K⁻¹) := by
      refine le_trans ?_ h4
      rw [mul_pow, ← hX]
      nlinarith only [X0, XY, Y1]
    have := mul_le_mul_of_nonneg_left i1 hd.le
    linarith only [h1, this]
  rcases le_or_gt h (0.45 * d) with h6 | h6
  · have i1 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h6)
    have i2 : 0 ≤ (0.1 - 1.18 * X) * (d * h) := mul_nonneg (by linarith only [X0, XY, Y1]) (by positivity)
    have i3 : 0 < X * (d * d) := by positivity
    linarith only [h3, i1, i2, i3]
  · refine hR (isRupert_of_flat_shadow V hsol n hn' d p q hp hq hpqd hdiam V.card card_image_le (X / 2) 0.999 (0.501 * X) 0.3 (1 - Y)
      (1.5 * k⁻¹) (by positivity) (by norm_num) (by nlinarith only [X0, XY, Y1]) (by linarith only [X0]) (by norm_num) (mul_nonneg
        (by norm_num) ki0.le)
      (by rw [← hk, show 2 * k * (1.5 * k⁻¹) = 3 * (k * k⁻¹) by ring, mul_inv_cancel₀ hk0.ne']; linarith only [X0, XY, Y1, hpi]) ?_
      (fun s s0 s1 => plate_general X0 XY Y1 s0 s1) hw
      fun g hg hgn => across_of_long hd hp hq he hpq hu hv huv h6.le hn' (fun a ha b hb => (hw a ha b hb).trans
        (by nlinarith only [hd, XY, Y1])) g hg hgn)
    have i1 := cos_le (1.5 * k⁻¹) (mul_nonneg (by norm_num) ki0.le) (by linarith only [ki, X0, XY, Y1])
    rw [mul_pow, ← hY] at i1
    nlinarith only [X0, XY, Y1, i1]

end MinimalityExtra.NopertWidth
