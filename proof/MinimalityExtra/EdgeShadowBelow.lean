module

public import MinimalityExtra.EdgeShadowLevel

@[expose] public section

/-!
# A level side with vertices below it

As in `EdgeShadowLevel.lean`, the shadow along `d` is a triangle `pab`, the vertices `a` and `b` have the same height, and `p` is higher. There, no vertex
is below the side `ab`. Here no vertex is above the side `ab`, but there may be vertices below it.

The motions are the same: The view is tilted such that both sides at `p` show the upper boundary of the solid. Then the side `ab` shows the lower boundary. High points
move in a direction `u` from `p` to `ab`, so points that are lower than `a` and `b` move in the opposite direction, and this is inward too. If
a vertex is below `a`, then `a` is on the rim only for some of the normals at this corner, which helps.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.EdgeShadow

/-- **Motions near a view**, as in `hasInwardMotion_of_tilt`, but for heights of both signs. -/
theorem hasInwardMotion_of_tilt_signed {V : Finset ℝ³} {a d u v t p₁ p₂ p₃ : ℝ³} {ρ : ℝ} (hd : d ≠ 0)
    (h1 : p₁ ∈ V) (h2 : p₂ ∈ V) (h3 : p₃ ∈ V) (hdet : det3 (p₂ - p₁) (p₃ - p₁) d ≠ 0)
    (h : ∀ x ∈ V, ∀ n : ℝ³, ‖n‖ = 1 → ⟪n, d⟫ = 0 →
      (∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫) ∨
      (∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s * ⟪n, v⟫ < 0) ∨
      ⟪x - a, d⟫ * ⟪n, u⟫ < 0 ∨
      (⟪x - a, d⟫ = 0 ∧ ⟪x - a, v⟫ * ⟪n, u⟫ + (ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫) < 0) ∨
      (u = v ∧ ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫ < 0 ∧
        ∃ y ∈ convexHull ℝ (V : Set ℝ³), ∃ s : ℝ, y - x = s • d ∧ s * ⟪x - a, d⟫ < 0)) :
    HasInwardMotion V := by
  classical
  -- the statement near one normal
  have loc : ∀ n ∈ Metric.sphere (0 : ℝ³) 1, ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ∀ x ∈ V, 0 < z.1 →
      ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) →
      ⟪x - a, d + z.1 • v⟫ * ⟪z.2, u⟫ + z.1 * (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫) < 0 := by
    intro n hn
    have hn1 : ‖n‖ = 1 := by simpa using hn
    rw [eventually_all_finset]
    intro x hx
    have pos : ∀ g : ℝ × ℝ³ → ℝ, Continuous g → g (0, n) < 0 → ∀ᶠ z in 𝓝 ((0 : ℝ), n), g z < 0 :=
      fun g hg h0 => hg.continuousAt.eventually (gt_mem_nhds h0)
    by_cases hnd : ⟪n, d⟫ = 0
    swap
    · have : ∀ᶠ z : ℝ × ℝ³ in 𝓝 ((0 : ℝ), n), ⟪z.2, d + z.1 • v⟫ ≠ 0 := by
        have hc : Continuous fun z : ℝ × ℝ³ => ⟪z.2, d + z.1 • v⟫ := by fun_prop
        exact hc.continuousAt.eventually_ne (by simpa using hnd)
      exact this.mono fun z hz _ h0 => absurd h0 hz
    -- how `n` and `d` are related at the tilted view
    have hnv : ∀ z : ℝ × ℝ³, ⟪z.2, d + z.1 • v⟫ = 0 → ⟪z.2, d⟫ = -(z.1 * ⟪z.2, v⟫) := by
      intro z hz
      rw [inner_add_right, real_inner_smul_right] at hz
      linarith
    have hull : ∀ (z : ℝ × ℝ³) (y : ℝ³) (s : ℝ), y ∈ convexHull ℝ (V : Set ℝ³) → y - x = s • d →
        ⟪z.2, d + z.1 • v⟫ = 0 → (∀ y ∈ V, ⟪z.2, y⟫ ≤ ⟪z.2, x⟫) → 0 ≤ z.1 * (s * ⟪z.2, v⟫) := by
      intro z y s hy hs h0 hmax
      have h1 := le_of_mem_convexHull hy hmax
      have h2 : ⟪z.2, y - x⟫ = s * ⟪z.2, d⟫ := by rw [hs, real_inner_smul_right]
      rw [inner_sub_right, hnv z h0] at h2
      linarith
    rcases h x hx n hn1 hnd with ⟨y, hy, hlt⟩ | ⟨y, hy, s, hs, hlt⟩ | hu | ⟨hz, hlt⟩ | ⟨rfl, hlt, y, hy, s, hs, hs0⟩
    · have := pos (fun z => ⟪z.2, x⟫ - ⟪z.2, y⟫) (by fun_prop) (by simpa using hlt)
      exact this.mono fun z hz _ _ hmax => absurd (hmax y hy) (by linarith)
    · have := pos (fun z => s * ⟪z.2, v⟫) (by fun_prop) hlt
      refine this.mono fun z hz h0 hw hmax => ?_
      have := hull z y s hy hs hw hmax
      nlinarith only [hz, h0, this]
    · refine (pos (fun z => ⟪x - a, d + z.1 • v⟫ * ⟪z.2, u⟫ +
        z.1 * (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫)) (by fun_prop) ?_).mono fun z hz _ _ _ => hz
      simp only [zero_smul, add_zero, zero_mul]
      exact hu
    · refine (pos (fun z => ⟪x - a, v⟫ * ⟪z.2, u⟫ +
        (ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫)) (by fun_prop) hlt).mono fun z hz' h0 _ _ => ?_
      rw [inner_add_right, hz, real_inner_smul_right]
      have := mul_neg_of_pos_of_neg h0 hz'
      linarith
    · have e1 := pos (fun z => s * ⟪x - a, d + z.1 • u⟫) (by fun_prop) (by simpa using hs0)
      have e2 := pos (fun z => ρ * ⟪z.2, cross d (x - a)⟫ + ⟪z.2, t⟫) (by fun_prop) hlt
      refine (e1.and e2).mono fun z hz' h0 hw hmax => ?_
      have h1 := nonneg_of_mul_nonneg_right (hull z y s hy hs hw hmax) h0
      have h3 := mul_neg_of_pos_of_neg h0 hz'.2
      have h2 : ⟪x - a, d + z.1 • u⟫ * ⟪z.2, u⟫ ≤ 0 := by
        by_contra hc
        push Not at hc
        have s0 : s ≠ 0 := by rintro rfl; rw [zero_mul] at hz'; exact lt_irrefl _ hz'.1
        have k1 := mul_pos (mul_self_pos.2 s0) hc
        have k2 := mul_nonpos_of_nonpos_of_nonneg hz'.1.le h1
        linarith [show s * s * (⟪x - a, d + z.1 • u⟫ * ⟪z.2, u⟫) = s * ⟪x - a, d + z.1 • u⟫ * (s * ⟪z.2, u⟫) by ring]
      linarith
  have ev := ((isCompact_sphere (0 : ℝ³) 1).eventually_forall_of_forall_eventually
    (P := fun ε n => ∀ x ∈ V, 0 < ε → ⟪n, d + ε • v⟫ = 0 → (∀ y ∈ V, ⟪n, y⟫ ≤ ⟪n, x⟫) →
      ⟪x - a, d + ε • v⟫ * ⟪n, u⟫ + ε * (ρ * ⟪n, cross d (x - a)⟫ + ⟪n, t⟫) < 0) loc)
  have ev1 : ∀ᶠ ε : ℝ in 𝓝 0, d + ε • v ≠ 0 := by
    have hc : Continuous fun ε : ℝ => d + ε • v := by fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hd)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝 0, det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) ≠ 0 := by
    have hc : Continuous fun ε : ℝ => det3 (p₂ - p₁) (p₃ - p₁) (d + ε • v) := by
      simp only [det3]; fun_prop
    exact hc.continuousAt.eventually_ne (by simpa using hdet)
  obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ := (((ev.and (ev1.and ev2)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set ω := cross (d + ε • v) u + (ε * ρ) • d with hω
  refine hasInwardMotion_of_normals (ω := ω) (τ := ε • t - cross ω a) hε2 h1 h2 h3 hε3 fun x hx n hn hw hmax => ?_
  have e : cross ω x + (ε • t - cross ω a) = cross ω (x - a) + ε • t := by
    ext i; fin_cases i <;> simp [cross] <;> ring
  rw [e, hω, inner_tiltVel _ _ _ _ _ _ _ _ hw]
  exact hε1 n (by simpa using hn) x hx hε hw hmax

/-- As in `hasInwardMotion_of_levelFrame`, but the vertices over the side `ab` are at most as high as `a` and `b`. -/
theorem hasInwardMotion_of_levelFrame_below {V : Finset ℝ³} {a d e f q p : ℝ³} {α β ζq ζp c c' κ η η' : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hed : ⟪e, d⟫ = 0) (hβ : β ≠ 0) (hf : f = β • cross d e)
    (ha : a ∈ V) (hb : a + e ∈ V) (hp : p ∈ V) (hq : q ∈ V)
    (hpa : p - a = α • e + f + ζp • d) (hqa : q - a = α • e + f + ζq • d) (hζq : 0 < ζq)
    (hdet : det3 (a - p) (a + e - p) d ≠ 0)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hV : ∀ x ∈ V, ∃ r s ζ : ℝ, x - a = (r + s * α) • e + s • f + ζ • d ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧
      (s = 0 → ζ ≤ 0))
    (hc : -α < c ∧ c < 1 - α) (hc' : -α < c' ∧ c' < 1 - α)
    (hA : ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → X ≤ 0 → α * X + Y ≤ 0 →
      ((∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - a = s • d) → c * X - Y ≤ 0) → -κ * X + η * Y < 0)
    (hB : ∀ X Y : ℝ, (X ≠ 0 ∨ Y ≠ 0) → 0 ≤ X → α * X + Y ≤ X →
      c * ⟪e, e⟫ * (c' * X - Y) + (-κ * X + η' * Y) < 0)
    (hcase : c' = c ∨ ∀ x ∈ V, ∀ r ζ : ℝ, x - a = r • e + ζ • d → ζ < 0 → r ≠ 0 ∧ r ≠ 1) :
    HasInwardMotion V := by
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hfd : ⟪f, d⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_left, mul_zero]
  have hfe : ⟪f, e⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_right, mul_zero]
  have hde : ⟪d, e⟫ = 0 := by rw [real_inner_comm]; exact hed
  have hE : 0 < ⟪e, e⟫ := real_inner_self_pos.2 he
  refine hasInwardMotion_of_tilt_signed (a := a) (d := d) (u := c' • e - f) (v := c • e - f) (t := (-κ) • e + η • f)
    (ρ := β * (η' - η)) hd hp ha hb hdet fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  obtain ⟨r, s, ζ, hxa, hr, hs, hrs, hζ⟩ := hV x hx
  set X := ⟪n, e⟫ with hX
  set Y := ⟪n, f⟫ with hY
  -- `n` is not normal to both `e` and `f`
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hdt : det3 e (cross d e) d ≠ 0 := by
      have : det3 e (cross d e) d = ⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ * ⟪e, d⟫ := by
        simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hed, mul_zero, sub_zero]
      exact (mul_pos hE hD).ne'
    obtain ⟨n1, n2, n3, h⟩ := exists_coords hdt n
    have h2 : ⟪n, cross d e⟫ = 0 := by
      have := hcon.2
      rw [hY, hf, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hβ
    have h3 : ⟪n, n⟫ = 0 := by
      nth_rw 2 [h]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h2, hnd, ← hX, hcon.1]
      ring
    rw [inner_self_eq_zero.1 h3, norm_zero] at hn
    exact zero_ne_one hn
  have iv : ⟪n, c • e - f⟫ = c * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  have iu : ⟪n, c' • e - f⟫ = c' * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  -- the values at the vertices
  have val : ∀ (y : ℝ³) (k l m : ℝ), y - a = k • e + l • f + m • d → ⟪n, y⟫ = ⟪n, a⟫ + (k * X + l * Y) := by
    intro y k l m h
    have h1 : ⟪n, y - a⟫ = k * X + l * Y := by
      rw [h, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hnd, mul_zero, add_zero]
    rw [inner_sub_right] at h1
    linarith
  have vx := val x _ _ _ hxa
  have m0 := hmax a ha
  have m1 := hmax _ hb
  have m2 := hmax p hp
  rw [val (a + e) 1 0 0 (by module)] at m1
  rw [val p α 1 ζp (by rw [hpa, one_smul])] at m2
  rw [vx] at m0 m1 m2
  have hxd : ⟪x - a, d⟫ = ζ * ⟪d, d⟫ := by
    rw [hxa, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      hed, hfd]
    ring
  -- the point of the solid over `x` in the triangle `a`, `b`, `q`
  have hH : a + r • e + s • (q - a) ∈ convexHull ℝ (V : Set ℝ³) := by
    have h1 := (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![1 - r - s, r, s])
      (z := ![a, a + e, q]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simpa))
    convert h1 using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  have hHx : a + r • e + s • (q - a) - x = (s * ζq - ζ) • d := by
    rw [show a + r • e + s • (q - a) - x = r • e + s • (q - a) - (x - a) by abel, hxa, hqa]; module
  rcases hs.lt_or_eq with hs0 | hs0
  · -- `x` is over the side `pa` or `pb`, or inside
    obtain ⟨k1, k2⟩ := max_corner (r := r) (s := s) (X := X) (W := α * X + Y) hr hs0 hrs (by linarith) (by linarith)
    rcases lt_or_ge ζ (s * ζq) with hlt | hge
    · left
      refine ⟨_, hH, _, hHx, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith) (neg_at_corner hXY k1 k2 hc)
    · right; left
      have := mul_pos hs0 hζq
      rw [hxd, iu]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) hD) (neg_at_corner hXY k1 k2 hc')
  · -- `x` is over the side `ab`
    subst hs0
    have hζ0 := hζ rfl
    simp only [zero_mul, add_zero, zero_smul] at hxa hrs hHx hH m0 m1 m2
    -- the motion of the plane at `x`
    have hsig : β * (η' - η) * ⟪n, cross d (x - a)⟫ + ⟪n, (-κ) • e + η • f⟫ =
        -κ * X + (η + r * (η' - η)) * Y := by
      have h1 : cross d (x - a) = r • cross d e := by
        rw [hxa]; ext i; fin_cases i <;> simp [cross] <;> ring
      have h2 : Y = β * ⟪n, cross d e⟫ := by rw [hY, hf, real_inner_smul_right]
      rw [h1, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, ← hX, ← hY, h2]
      ring
    rw [hsig, iv, iu, hxd]
    rcases hζ0.lt_or_eq with hneg | h0
    · have hzD := mul_neg_of_neg_of_pos hneg hD
      -- a normal at an inner point of the side
      have inner : r ≠ 0 → r ≠ 1 → X = 0 ∧ Y < 0 := by
        intro h0 h1
        have r0 := lt_of_le_of_ne hr (Ne.symm h0)
        have r1 := lt_of_le_of_ne hrs h1
        have a1 : 0 ≤ X := nonneg_of_mul_nonneg_right (show 0 ≤ r * X by linarith) r0
        have a2 : X ≤ 0 := by
          by_contra hcon
          push Not at hcon
          linarith [mul_pos (sub_pos.2 r1) hcon]
        have a3 : X = 0 := le_antisymm a2 a1
        have a4 : Y ≠ 0 := hXY.resolve_left (fun h => h a3)
        rw [a3] at m2
        exact ⟨a3, lt_of_le_of_ne (by linarith) a4⟩
      rcases lt_trichotomy (c * X - Y) 0 with hW | hW | hW
      · exact Or.inl ⟨_, hH, _, hHx, by rw [zero_sub]; exact mul_neg_of_pos_of_neg (neg_pos.2 hneg) hW⟩
      · rcases hcase with rfl | hno
        · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_, _, hH, _, hHx, by
            rw [zero_sub]; exact mul_neg_of_pos_of_neg (neg_pos.2 hneg) hzD⟩))
          by_cases r0 : r = 0
          · subst r0
            have := hA X Y hXY (by linarith) (by linarith) (fun _ => hW.le)
            linarith
          by_cases r1 : r = 1
          · subst r1
            have := hB X Y hXY (by linarith) (by linarith)
            rw [hW] at this
            linarith
          · obtain ⟨i1, i2⟩ := inner r0 r1
            rw [i1] at hW; linarith
        · obtain ⟨h0, h1⟩ := hno x hx r ζ hxa hneg
          obtain ⟨i1, i2⟩ := inner h0 h1
          rw [i1] at hW; linarith
      · refine Or.inr (Or.inl (mul_neg_of_neg_of_pos hzD ?_))
        rcases hcase with rfl | hno
        · exact hW
        · obtain ⟨h0, h1⟩ := hno x hx r ζ hxa hneg
          obtain ⟨i1, i2⟩ := inner h0 h1
          rw [i1]; linarith
    · -- `x` is `a` or `b`
      subst h0
      rw [zero_smul, add_zero] at hxa
      have hr01 : r = 0 ∨ r = 1 := by
        by_contra hcon
        push Not at hcon
        refine hline a ha x hx _ hb ?_ ?_ ?_ ?_
        · intro h
          rw [← h, sub_self] at hxa
          exact (smul_ne_zero hcon.1 he) hxa.symm
        · intro h; exact he (by simpa using h)
        · intro h
          have : (r - 1) • e = 0 := by rw [sub_smul, ← hxa, h]; module
          exact (smul_ne_zero (sub_ne_zero.2 hcon.2) he) this
        · rw [hxa, add_sub_cancel_left]; ext i; fin_cases i <;> simp [cross] <;> ring
      have hxv : ⟪x - a, c • e - f⟫ = r * (c * ⟪e, e⟫) := by
        rw [hxa, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm f e, hfe]; ring
      rcases hr01 with rfl | rfl
      · by_cases hup : ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - a = s • d
        · by_cases hW : c * X - Y ≤ 0
          · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
            have := hA X Y hXY (by linarith) (by linarith) (fun _ => hW)
            rw [hxv]; linarith
          · push Not at hW
            obtain ⟨y, hy, s, hs, hya⟩ := hup
            refine Or.inl ⟨y, subset_convexHull ℝ _ hy, s, ?_, mul_neg_of_neg_of_pos hs hW⟩
            rw [zero_smul, sub_eq_zero] at hxa
            rw [hxa, hya]
        · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
          have := hA X Y hXY (by linarith) (by linarith) (fun h => absurd h hup)
          rw [hxv]; linarith
      · refine Or.inr (Or.inr (Or.inl ⟨by ring, ?_⟩))
        have := hB X Y hXY (by linarith) (by linarith)
        rw [hxv]; linarith

/-- What we know about the solid: The shadow along `d` is the triangle `pab`, no vertex is above the
side `ab`, the corners `a` and `b` have the same height, and `p` is higher. -/
structure LevelCornerBelow (V : Finset ℝ³) (p a b d : ℝ³) : Prop where
  hp : p ∈ V
  ha : a ∈ V
  hb : b ∈ V
  hD : det3 (a - p) (b - p) d ≠ 0
  hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0
  hV : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • d ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → z ≤ 0)
  level : ⟪b - a, d⟫ = 0
  high : 0 < ⟪p - a, d⟫

theorem LevelCornerBelow.swap {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d) : LevelCornerBelow V p b a d where
  hp := h.hp
  ha := h.hb
  hb := h.ha
  hD := by rw [det3_swap]; exact neg_ne_zero.2 h.hD
  hline := h.hline
  hV v hv := by
    obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h.hV v hv
    exact ⟨y, x, z, by rw [h1]; module, h3, h2, by linarith, fun h => h5 (by linarith)⟩
  level := by have := h.level; rw [← neg_sub, inner_neg_left, this, neg_zero]
  high := by
    have h1 := h.level
    have h2 := h.high
    rw [inner_sub_left] at h1 h2 ⊢
    linarith

/-- The frame `e = b - a`, `f`, `d` of a level shadow. -/
theorem LevelCornerBelow.frame {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d) :
    ∃ α β ζ : ℝ, β ≠ 0 ∧ 0 < ζ ∧ p - a = α • (b - a) + β • cross d (b - a) + ζ • d ∧
      ⟪p - a, b - a⟫ = α * ⟪b - a, b - a⟫ ∧ 0 < ⟪b - a, b - a⟫ ∧ b - a ≠ 0 ∧ d ≠ 0 := by
  have hD := h.hD
  have hlev := h.level
  have hd : d ≠ 0 := by
    intro h0; apply hD; rw [h0]; simp [det3]
  have he : b - a ≠ 0 := by
    intro h0; apply hD
    rw [sub_eq_zero.1 h0, det3_expand]; ring
  have hDD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hE : 0 < ⟪b - a, b - a⟫ := real_inner_self_pos.2 he
  have hdt : det3 (b - a) (cross d (b - a)) d ≠ 0 := by
    have : det3 (b - a) (cross d (b - a)) d =
        ⟪b - a, b - a⟫ * ⟪d, d⟫ - ⟪b - a, d⟫ * ⟪b - a, d⟫ := by
      generalize b - a = e
      simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [this, hlev, mul_zero, sub_zero]
    exact (mul_pos hE hDD).ne'
  obtain ⟨α, β, ζ, hpa⟩ := exists_coords hdt (p - a)
  have hed : ⟪d, b - a⟫ = 0 := by rw [real_inner_comm]; exact hlev
  refine ⟨α, β, ζ, ?_, ?_, hpa, ?_, hE, he, hd⟩
  · rintro rfl
    apply hD
    have e1 : a - p = (-α) • (b - a) + (-ζ) • d := by rw [← neg_sub, hpa]; module
    have e2 : b - p = (1 - α) • (b - a) + (-ζ) • d := by
      rw [show b - p = (b - a) + (a - p) by abel, e1]; module
    rw [e1, e2]
    generalize b - a = e
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · have h1 := h.high
    rw [hpa] at h1
    simp only [inner_add_left, real_inner_smul_left, hlev, inner_cross_left] at h1
    by_contra hc
    push Not at hc
    nlinarith only [hDD, h1, hc]
  · rw [hpa]
    simp only [inner_add_left, real_inner_smul_left, hed, inner_cross_right]
    ring

theorem LevelCornerBelow.coords {V : Finset ℝ³} {p a b d f : ℝ³} {α ζ : ℝ} (h : LevelCornerBelow V p a b d)
    (hpa : p - a = α • (b - a) + f + ζ • d) : ∀ x ∈ V, ∃ r s ζ : ℝ,
      x - a = (r + s * α) • (b - a) + s • f + ζ • d ∧ 0 ≤ r ∧ 0 ≤ s ∧ r + s ≤ 1 ∧ (s = 0 → ζ ≤ 0) := by
  intro v hv
  obtain ⟨x, y, z, h1, h2, h3, h4, h5⟩ := h.hV v hv
  refine ⟨y, 1 - x - y, z + (1 - x - y) * ζ, ?_, h3, by linarith, by linarith, fun h => ?_⟩
  · rw [show v - a = (v - p) + (p - a) by abel, h1,
      show x • (a - p) + y • (b - p) + z • d + (p - a) = (1 - x - y) • (p - a) + y • (b - a) + z • d by
        module, hpa]
    module
  · rw [h, zero_mul, add_zero]; exact h5 (by linarith)

/-- The angle at `a` is obtuse. -/
theorem LevelCornerBelow.hasInwardMotion_of_side {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d)
    (ha : ⟪p - a, b - a⟫ < 0) : HasInwardMotion V := by
  obtain ⟨α, β, ζ, hβ, hζ, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha
  set E := ⟪b - a, b - a⟫ with hEdef
  have hα0 : α < 0 := by by_contra hc; push Not at hc; nlinarith only [ha, hE, hc]
  obtain ⟨c, m, hc0, hc1, hc2, hm, hmA⟩ : ∃ c m : ℝ, 0 < c ∧ -α < c ∧ c < 1 - α ∧ 0 < m ∧
      ∀ X Y : ℝ, α * X + Y ≤ 0 → Y ≤ m * X :=
    ⟨-α + 1 / 2, -α, by linarith, by linarith, by linarith, by linarith, fun X Y h => by linarith⟩
  set κ := 2 + (1 - α) + c * c * E with hκ
  have hκ0 : 0 < κ := by have := mul_pos (mul_pos hc0 hc0) hE; linarith
  refine hasInwardMotion_of_levelFrame_below (a := a) (d := d) (e := b - a) (q := p) (p := p) (α := α) (β := β)
    (ζq := ζ) (ζp := ζ) (c := c) (c' := c) (κ := κ) (η := 2 * κ / m) (η' := c * E + 1)
    hd he h.level hβ rfl h.ha (by rw [add_sub_cancel]; exact h.hb) h.hp h.hp hpa
    hpa hζ
    (by rw [add_sub_cancel]; exact h.hD) h.hline (h.coords hpa) ⟨hc1, hc2⟩ ⟨hc1, hc2⟩ ?_ ?_ (Or.inl rfl)
  · intro X Y hXY h1 h2 _
    have h4 := hmA X Y h2
    have h5 : 2 * κ / m * Y ≤ 2 * κ * X := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * κ / m by positivity)
      rwa [show 2 * κ / m * (m * X) = 2 * κ * X by field_simp] at this
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hκ0, h5, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      have := mul_neg_of_pos_of_neg (show 0 < 2 * κ / m by positivity) hY
      linarith
  · intro X Y hXY h1 h2
    have e1 : c * E * (c * X - Y) + (-κ * X + (c * E + 1) * Y) = Y - (2 + (1 - α)) * X := by rw [hκ]; ring
    rw [e1]
    rcases h1.lt_or_eq with h1 | h1
    · linarith only [h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith

/-- The angles at `a` and `b` are acute, and no vertex lies below `a` or `b`. -/
theorem LevelCornerBelow.hasInwardMotion_of_acute {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d)
    (ha : 0 < ⟪p - a, b - a⟫) (hb : ⟪p - a, b - a⟫ < ⟪b - a, b - a⟫)
    (na : ¬ ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - a = s • d)
    (nb : ¬ ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - b = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζ, hβ, hζ, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha hb
  set E := ⟪b - a, b - a⟫ with hEdef
  have hα1 : α < 1 := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hc]
  have hα0 : 0 < α := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hα1, hc]
  set θ := α * (1 - α) * E / 16 with hθ
  have hθ0 : 0 < θ := by have := mul_pos (mul_pos hα0 (sub_pos.2 hα1)) hE; linarith
  refine hasInwardMotion_of_levelFrame_below (a := a) (d := d) (e := b - a) (q := p) (p := p) (α := α) (β := β)
    (ζq := ζ) (ζp := ζ) (c := -α / 2) (c' := (1 - α) / 2) (κ := -θ) (η := θ) (η' := -α / 2 * E + θ)
    hd he h.level hβ rfl h.ha (by rw [add_sub_cancel]; exact h.hb) h.hp h.hp hpa
    hpa hζ
    (by rw [add_sub_cancel]; exact h.hD) h.hline (h.coords hpa) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ?_ ?_ (Or.inr ?_)
  · intro X Y hXY h1 h2 _
    have e1 : - -θ * X + θ * Y = θ * (X + Y) := by ring
    rw [e1]
    refine mul_neg_of_pos_of_neg hθ0 ?_
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hb, ha, h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith
  · intro X Y hXY h1 h2
    have e1 : -α / 2 * E * ((1 - α) / 2 * X - Y) + (- -θ * X + (-α / 2 * E + θ) * Y) = θ * (Y - 3 * X) := by
      rw [hθ]; ring
    rw [e1]
    refine mul_neg_of_pos_of_neg hθ0 ?_
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith only [hb, ha, h2, h1]
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith only [h2]) (hXY.resolve_left (by simp))
      linarith
  · intro x hx r ζ hxa hneg
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact na ⟨x, hx, ζ, hneg, by rw [hxa]; module⟩
    · rintro rfl
      exact nb ⟨x, hx, ζ, hneg, by rw [show x - b = (x - a) - (b - a) by abel, hxa]; module⟩

/-- The shadow has a right angle at `a`, and no vertex is below `b`. We tilt the view such that both sides at `p` show the upper boundary.
The motion moves high points in the direction from `p` to `a`, and it turns the shadow about `b`, so that `a` moves
toward `p`. This does not move `a` across the side `pa`, because this side is not straight in the tilted view: The vertices next to `a` are
farther inside. -/
theorem LevelCornerBelow.hasInwardMotion_of_right {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d)
    (ha : ⟪p - a, b - a⟫ = 0) (nb : ¬ ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - b = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζp, hβ, hζq, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha
  obtain rfl : α = 0 := (mul_eq_zero.1 ha).resolve_right hE.ne'
  have hV := h.coords hpa
  have hline := h.hline
  have hdet := h.hD
  have haV := h.ha
  have hbV := h.hb
  have hpV := h.hp
  have hqV := h.hp
  have hed := h.level
  have hqa : p - a = β • cross d (b - a) + ζp • d := by rw [hpa]; module
  have hba : b = a + (b - a) := by abel
  obtain ⟨ζq, hz⟩ : ∃ z, z = ζp := ⟨_, rfl⟩
  rw [← hz] at hζq hqa
  generalize b - a = e at *
  set f := β • cross d e with hf
  have hD : 0 < ⟪d, d⟫ := real_inner_self_pos.2 hd
  have hfd : ⟪f, d⟫ = 0 := by rw [hf, real_inner_smul_left, inner_cross_left, mul_zero]
  set G := β ^ 2 * ⟪d, d⟫ with hG
  have hG0 : 0 < G := by positivity
  set σ := ζq * ⟪d, d⟫ / (2 * (1 + G)) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσG : 2 * (σ * (1 + G)) = ζq * ⟪d, d⟫ := by rw [hσ]; field_simp
  have hk : 0 < σ * ζq := mul_pos hσ0 hζq
  -- the turn
  have turn : ∀ (x : ℝ³) (r s ζ : ℝ), x - a = r • e + s • f + ζ • d →
      (-(β * σ)) • cross d (x - b) = (σ * (1 - r)) • f + (σ * s * G) • e - (σ * s * β ^ 2 * ⟪e, d⟫) • d := by
    intro x r s ζ hx
    have h1 : x - b = (r - 1) • e + s • f + ζ • d := by
      rw [hba, show x - (a + e) = (x - a) - e by abel, hx]; module
    have h2 : cross d (cross d e) = ⟪e, d⟫ • d - ⟪d, d⟫ • e := by
      ext i; fin_cases i <;> 
        simp only [cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk] <;> ring
    have h3 : ∀ g : ℝ³, cross d ((r - 1) • e + s • β • g + ζ • d) = (r - 1) • cross d e + (s * β) • cross d g := by
      intro g
      ext i; fin_cases i <;> simp [cross] <;> ring
    rw [h1, hf, h3, h2, hG]
    module
  refine hasInwardMotion_of_turn (o := b) (d := d) (u := -f) (v := (1 / 2 : ℝ) • e - f)
    (t := (-(σ * ζq / 4)) • e + (σ * ζq / 8) • f) (ρ := -(β * σ)) hd hpV haV hbV hdet fun x hx n hn hnd => ?_
  by_cases hmax : ∃ y ∈ V, ⟪n, x⟫ < ⟪n, y⟫
  · exact Or.inl hmax
  push Not at hmax
  right
  obtain ⟨r, s, ζ, hxa, hr, hs, hrs, hζ⟩ := hV x hx
  rw [mul_zero, add_zero] at hxa
  set X := ⟪n, e⟫ with hX
  set Y := ⟪n, f⟫ with hY
  -- `n` is not normal to both `e` and `f`
  have hXY : X ≠ 0 ∨ Y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hdt : det3 e (cross d e) d ≠ 0 := by
      have : det3 e (cross d e) d = ⟪e, e⟫ * ⟪d, d⟫ - ⟪e, d⟫ * ⟪e, d⟫ := by
        simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      rw [this, hed, mul_zero, sub_zero]
      exact (mul_pos hE hD).ne'
    obtain ⟨n1, n2, n3, h⟩ := exists_coords hdt n
    have h2 : ⟪n, cross d e⟫ = 0 := by
      have := hcon.2
      rw [hY, hf, real_inner_smul_right] at this
      exact (mul_eq_zero.1 this).resolve_left hβ
    have h3 : ⟪n, n⟫ = 0 := by
      nth_rw 2 [h]
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        h2, hnd, ← hX, hcon.1]
      ring
    rw [inner_self_eq_zero.1 h3, norm_zero] at hn
    exact zero_ne_one hn
  have iv : ⟪n, (1 / 2 : ℝ) • e - f⟫ = 1 / 2 * X - Y := by rw [inner_sub_right, real_inner_smul_right]
  have iu : ⟪n, -f⟫ = -Y := by rw [inner_neg_right]
  have it : ⟪n, (-(σ * ζq / 4)) • e + (σ * ζq / 8) • f⟫ = -(σ * ζq / 4) * X + σ * ζq / 8 * Y := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  -- the values at the vertices
  have val : ∀ (y : ℝ³) (k l m : ℝ), y - a = k • e + l • f + m • d → ⟪n, y⟫ = ⟪n, a⟫ + (k * X + l * Y) := by
    intro y k l m h
    have h1 : ⟪n, y - a⟫ = k * X + l * Y := by
      rw [h, inner_add_right, inner_add_right, real_inner_smul_right n e k, real_inner_smul_right n f l,
        real_inner_smul_right n d m, hnd, mul_zero, add_zero]
    rw [inner_sub_right] at h1
    linarith only [h1]
  have vx := val x _ _ _ hxa
  have m0 := hmax a haV
  have m1 := hmax b hbV
  have m2 := hmax p hpV
  rw [val b 1 0 0 (by rw [hba]; module)] at m1
  rw [val p 0 1 ζp (by rw [hpa, one_smul])] at m2
  rw [vx] at m0 m1 m2
  have hxd : ⟪x - b, d⟫ = ζ * ⟪d, d⟫ := by
    rw [hba, show x - (a + e) = (x - a) - e by abel, hxa]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hed, hfd]
    ring
  -- the motion for `ε = 0`
  have hturn : -(β * σ) * ⟪n, cross d (x - b)⟫ = σ * ((1 - r) * Y + s * G * X) := by
    rw [← real_inner_smul_right, turn x r s ζ hxa, hed]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hnd, ← hX, ← hY]
    ring
  -- the point of the solid over `x` in the triangle `a`, `b`, `p`
  have hH : a + r • e + s • (p - a) ∈ convexHull ℝ (V : Set ℝ³) := by
    have h1 := (convex_convexHull ℝ (V : Set ℝ³)).sum_mem (t := Finset.univ) (w := ![1 - r - s, r, s])
      (z := ![a, b, p]) (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
      (by intro i _; fin_cases i <;> exact subset_convexHull ℝ _ (by simpa))
    convert h1 using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show r • b = r • a + r • e by rw [← smul_add, ← hba]]
    module
  have hHx : a + r • e + s • (p - a) - x = (s * ζq - ζ) • d := by
    rw [show a + r • e + s • (p - a) - x = r • e + s • (p - a) - (x - a) by abel, hxa, hqa]; module
  rcases hs.lt_or_eq with hs0 | hs0
  · -- `x` is over the side `pa` or `pb`, or inside
    obtain ⟨k1, k2⟩ := max_corner (r := r) (s := s) (X := X) (W := Y) hr hs0 hrs (by linarith only [m0]) (by linarith only [m1])
    rcases lt_or_ge ζ (s * ζq) with hlt | hge
    · left
      refine ⟨_, hH, _, hHx, ?_⟩
      rw [iv]
      exact mul_neg_of_pos_of_neg (by linarith only [hlt])
        (neg_at_corner (α := 0) hXY (by linarith only [k1]) (by linarith only [k2]) ⟨by norm_num, by norm_num⟩)
    · right; left
      rw [hxd, iu, hturn]
      rcases k1.lt_or_eq with hY0 | hY0
      · -- `x` is over the side `pb`
        have hrs1 : 1 - r = s := by
          by_contra hcon
          have h1 : 0 < 1 - r - s := lt_of_le_of_ne (by linarith only [hrs]) fun h0 => hcon (by linarith only [hrs, h0])
          have := mul_le_mul_of_nonneg_left k2 hr
          linarith only [m2, this, mul_pos h1 hY0]
        rw [hrs1]
        have h1 : s * ζq * ⟪d, d⟫ * Y ≤ ζ * ⟪d, d⟫ * Y := by gcongr
        have h2 : σ * (s * Y + s * G * X) ≤ σ * (s * Y + s * G * Y) := by gcongr
        have h3 : 0 < σ * (1 + G) * (s * Y) := by positivity
        have h4 : s * ζq * ⟪d, d⟫ * Y = 2 * (σ * (1 + G) * (s * Y)) := by linear_combination (-(s * Y)) * hσG
        linarith only [h1, h2, h3, h4]
      · -- `x` is over the side `pa`
        have hXn : X < 0 := lt_of_le_of_ne (by linarith only [k2, hY0]) (hXY.resolve_right (by rw [← hY0]; simp))
        rw [← hY0]
        have := mul_neg_of_pos_of_neg (show 0 < σ * (s * G) by positivity) hXn
        linarith only [this]
  · -- `x` is over the side `ab`
    subst hs0
    have hζ0 := hζ rfl
    simp only [zero_mul, add_zero, zero_smul] at hxa hrs hHx hH m0 m1 m2 hturn
    rcases hζ0.lt_or_eq with hneg | h0
    · rcases lt_or_ge (1 / 2 * X - Y) 0 with hW | hW
      · exact Or.inl ⟨_, hH, _, hHx, by rw [iv, zero_sub]; exact mul_neg_of_pos_of_neg (neg_pos.2 hneg) hW⟩
      · -- `x` is not over `b`
        have r1 : 0 < 1 - r := sub_pos.2 (lt_of_le_of_ne hrs fun h1 => nb ⟨x, hx, ζ, hneg, by
          rw [hba, show x - (a + e) = (x - a) - e by abel, hxa, h1]; module⟩)
        have a1 : X ≤ 0 := by
          by_contra hc
          linarith only [m1, mul_pos r1 (not_le.1 hc)]
        have hY0 : Y < 0 := by
          refine lt_of_le_of_ne (by linarith only [hW, a1]) fun h0 => ?_
          have : X = 0 := by linarith only [hW, a1, h0]
          rcases hXY with h | h
          · exact h this
          · exact h h0
        right; left
        rw [hxd, iu, hturn]
        have h1 := mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg hD) hY0
        have h2 := mul_neg_of_pos_of_neg (mul_pos hσ0 r1) hY0
        linarith only [h1, h2]
    · -- `x` is `a` or `b`
      subst h0
      rw [zero_smul, add_zero] at hxa
      have hr01 : r = 0 ∨ r = 1 := by
        by_contra hcon
        push Not at hcon
        refine hline a haV x hx b hbV ?_ ?_ ?_ ?_
        · intro h
          rw [← h, sub_self] at hxa
          exact (smul_ne_zero hcon.1 he) hxa.symm
        · intro h; rw [hba] at h; exact he (by simpa using h)
        · intro h
          have : (r - 1) • e = 0 := by
            rw [sub_smul, ← hxa, h]; nth_rw 1 [hba]; module
          exact (smul_ne_zero (sub_ne_zero.2 hcon.2) he) this
        · rw [hxa, show b - a = e by rw [hba]; abel]; ext i; fin_cases i <;> simp [cross] <;> ring
      rcases hr01 with rfl | rfl
      · -- `a` moves toward `p`
        rcases (show Y ≤ 0 by linarith only [m2]).lt_or_eq with hY0 | hY0
        · right; left
          rw [hxd, hturn]
          linarith only [mul_neg_of_pos_of_neg hσ0 hY0]
        · have hXn : X < 0 := lt_of_le_of_ne (by linarith only [m1]) (hXY.resolve_right (by rw [hY0]; simp))
          right; right
          refine ⟨by rw [hxd]; ring, p, hqV, σ, σ * ζq, hσ0.le, ?_, ?_⟩
          · rw [turn x 0 0 0 (by rw [hxa]; module)]
            rw [zero_smul, sub_eq_zero] at hxa
            rw [hxa, hqa]; module
          · rw [iu, iv, it, hY0]
            linarith only [mul_neg_of_pos_of_neg hk hXn]
      · -- `b` does not move for `ε = 0`
        have hxb : x - b = 0 := by rw [hba, show x - (a + e) = (x - a) - e by abel, hxa]; module
        right; right
        refine ⟨by rw [hxb, inner_zero_left], x, hx, 0, 0, le_rfl, ?_, ?_⟩
        · rw [turn x 1 0 0 (by rw [hxa]; module)]; module
        · rw [hxb, inner_zero_left, it]
          have h1 : 0 ≤ X := by linarith only [m0]
          have h2 : Y - 2 * X < 0 := by
            rcases h1.lt_or_eq with h1 | h1
            · linarith only [m2, h1]
            · have : Y ≠ 0 := hXY.resolve_left (by rw [← h1]; simp)
              have := lt_of_le_of_ne (show Y ≤ 0 by linarith only [m2, h1]) this
              linarith only [m0, this]
          linarith [mul_neg_of_pos_of_neg hk h2]

/-- The angle at `a` is acute, the angle at `b` is not obtuse, and a vertex lies below `a`. -/
theorem LevelCornerBelow.hasInwardMotion_of_under {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d)
    (ha : 0 < ⟪p - a, b - a⟫) (hb : ⟪p - a, b - a⟫ ≤ ⟪b - a, b - a⟫)
    (ua : ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - a = s • d) : HasInwardMotion V := by
  obtain ⟨α, β, ζ, hβ, hζ, hpa, hα, hE, he, hd⟩ := h.frame
  rw [hα] at ha hb
  set E := ⟪b - a, b - a⟫ with hEdef
  have hα1 : α ≤ 1 := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hc]
  have hα0 : 0 < α := by by_contra hc; push Not at hc; nlinarith only [hb, ha, hc]
  obtain ⟨c, hc⟩ : ∃ c, c = -α / 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c * c * E + 2 := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by have := mul_nonneg (mul_self_nonneg c) hE.le; linarith
  refine hasInwardMotion_of_levelFrame_below (a := a) (d := d) (e := b - a) (q := p) (p := p) (α := α) (β := β)
    (ζq := ζ) (ζp := ζ) (c := c) (c' := c) (κ := κ) (η := -(4 * κ / α)) (η' := c * E + 1)
    hd he h.level hβ rfl h.ha (by rw [add_sub_cancel]; exact h.hb) h.hp h.hp hpa
    hpa hζ
    (by rw [add_sub_cancel]; exact h.hD) h.hline (h.coords hpa) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ?_ ?_ (Or.inl rfl)
  · intro X Y hXY h1 h2 h3
    have h4 := h3 ua
    have hX : X < 0 := by
      refine lt_of_le_of_ne h1 fun h0 => ?_
      subst h0
      exact hXY.elim (fun h => h rfl) fun h => h (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (show c * X ≤ Y by linarith) (show 0 ≤ 4 * κ / α by positivity)
    have h6 : 4 * κ / α * (c * X) = -(2 * κ * X) := by rw [hc]; field_simp; ring
    have := mul_neg_of_pos_of_neg hκ0 hX
    linarith
  · intro X Y hXY h1 h2
    have e1 : c * E * (c * X - Y) + (-κ * X + (c * E + 1) * Y) = Y - 2 * X := by rw [hκ]; ring
    rw [e1]
    rcases h1.lt_or_eq with h1 | h1
    · nlinarith
    · subst h1
      have hY : Y < 0 := lt_of_le_of_ne (by linarith) (hXY.resolve_left (by simp))
      linarith

/-- **A level side with vertices below it.** The shadow along `d` is the triangle `pab`, no vertex is above the side `ab`, and `a` and `b` have the
same height, below `p`. Then `V` has an inward first-order motion. -/
theorem LevelCornerBelow.hasInwardMotion {V : Finset ℝ³} {p a b d : ℝ³} (h : LevelCornerBelow V p a b d) : HasInwardMotion V := by
  have hE : 0 < ⟪b - a, b - a⟫ := by obtain ⟨_, _, _, _, _, _, _, hE, _⟩ := h.frame; exact hE
  -- the same numbers from the other side
  have s1 : ⟪p - b, b - a⟫ = ⟪p - a, b - a⟫ - ⟪b - a, b - a⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  have s2 : ⟪p - b, a - b⟫ = ⟪b - a, b - a⟫ - ⟪p - a, b - a⟫ := by
    rw [← neg_sub b a, inner_neg_right, s1]; ring
  have s3 : ⟪a - b, a - b⟫ = ⟪b - a, b - a⟫ := by rw [← neg_sub b a, inner_neg_neg]
  rcases lt_or_ge ⟪p - a, b - a⟫ 0 with h0 | h0
  · exact h.hasInwardMotion_of_side h0
  rcases lt_or_ge ⟪b - a, b - a⟫ ⟪p - a, b - a⟫ with h1 | h1
  · exact h.swap.hasInwardMotion_of_side (by linarith)
  by_cases ua : ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - a = s • d
  · rcases h0.lt_or_eq with h0 | h0
    · exact h.hasInwardMotion_of_under h0 h1 ua
    by_cases ub : ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - b = s • d
    · exact h.swap.hasInwardMotion_of_under (by linarith) (by linarith) ub
    · exact h.hasInwardMotion_of_right h0.symm ub
  rcases h1.lt_or_eq with h1 | h1
  swap
  · exact h.swap.hasInwardMotion_of_right (by linarith) ua
  by_cases ub : ∃ y ∈ V, ∃ s : ℝ, s < 0 ∧ y - b = s • d
  · exact h.swap.hasInwardMotion_of_under (by linarith) (by linarith) ub
  rcases h0.lt_or_eq with h0 | h0
  · exact h.hasInwardMotion_of_acute h0 h1 ua ub
  · exact h.hasInwardMotion_of_right h0.symm ub

end Minimality.EdgeShadow
