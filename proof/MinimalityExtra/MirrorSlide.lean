module

public import MinimalityExtra.AcuteRegion

/-!
# Two views in the mirror plane, for a solid with an obtuse angle at the tip

The coordinates are those of `MirrorSection`: `T = (0, 0)`, `B = (p, q)`, `R = (u, w)`, `A = (y, z)`, `S = (0, L)`.

* `isLocallyRupert_of_slide`: a view such that the lowest side of the outline is a chord, and its highest point is in the mirror.
* `viewTP`, `viewPR`: the views along the lines `T B` and `R B` of the mirror plane, tilted a little.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.MirrorPlaneView
open MinimalityExtra.ChordWalls (dot)

/-! ## A view in the mirror plane -/

/-- **The outline goes from one chord to a point of the mirror.** The chord over `B` is lower than all other points, and the point `S` of the mirror is the highest one. The depths increase from
`B` to `S` (`σ = 1`), or decrease (`σ = -1`). The chord over `A` is inside the shadow, or its depth is between those of `B` and `S`. Then the solid is locally Rupert.

Why: The other two points of the mirror are inside. So on the way up along a half of the outline, we meet the chord over `B`, perhaps the chord over `A`, and then `S`. -/
theorem isLocallyRupert_of_slide {V : Finset ℝ³} {a b : ℝ} {A B S D D' w : ℝ × ℝ} {σ : ℝ}
    (hV : ∀ x, x ∈ V ↔ x = pt 0 D ∨ x = pt 0 S ∨ x = pt 0 D' ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A)
    (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (ha : 0 < a) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (BD : up w B < up w D) (BD' : up w B < up w D') (BA : up w B < up w A) (DS : up w D < up w S) (DS' : up w D' < up w S) (AS : up w A < up w S)
    (d : 0 < σ * (dot w S - dot w B))
    (H : (a < b ∧ a * (up w S - up w B) < b * (up w S - up w A)) ∨ (0 < σ * (dot w A - dot w B) ∧ 0 < σ * (dot w S - dot w A))) : IsLocallyRupert V := by
  have ip : ∀ (f : ℝ³) x P, ⟪f, pt x P⟫ = f 0 * x + f 1 * P.1 + f 2 * P.2 := fun f x P => by
    simp only [pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; ring
  have dw : ∀ x P, ⟪pt 0 w, pt x P⟫ = dot w P := fun x P => by rw [ip]; simp [pt, dot]
  have w0 : pt 0 w ≠ 0 := by
    intro e
    have k := fun P => dw 0 P
    simp only [e, inner_zero_left] at k
    rw [← k, ← k] at d; simp at d
  have ss : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have n1 : ‖pt (-σ) 0‖ = 1 := by
    have : ‖pt (-σ) 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ip]; simp [pt]; exact ss
    nlinarith only [this, norm_nonneg (pt (-σ) 0)]
  have n0 : pt (-σ) 0 ≠ 0 := by intro e; rw [e] at n1; simp at n1
  have nw : ⟪pt (-σ) 0, pt 0 w⟫ = 0 := by rw [ip]; simp [pt]
  have nx : ∀ x P, ⟪pt (-σ) 0, pt x P - 0⟫ = -σ * x := fun x P => by rw [sub_zero, ip]; simp [pt]
  have ww : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    have := real_inner_self_pos.2 w0
    rw [ip] at this; simp [pt] at this; linarith only [this]
  obtain ⟨h1, h2⟩ := climbs_of_mirror (V := V) (o := 0) n1 nw (by
    have r : ∀ x P, pt x P - (2 * ⟪pt x P - 0, pt (-σ) 0⟫) • pt (-σ) 0 = pt (-x) P := fun x P => by
      rw [real_inner_comm, nx]
      ext i
      fin_cases i
      · simp [pt]; linear_combination (-2 * x) * ss
      · simp [pt]
      · simp [pt]
    intro p hp
    rw [hV] at hp ⊢
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [r] <;> simp) fun f f0 fw fn p hp q hq hpq sp sq hf hd => by
      have eqf : ⟪f, q - p⟫ = 0 := by rw [inner_sub_right]; linarith [(hf p hp).2, (hf q hq).1]
      have u0 := up_of_ccw n0 w0 nw f0 fw fn eqf hd
      have cu : ∀ x P, ⟪Minimality.cross (pt 0 w) (pt (-σ) 0), pt x P⟫ = σ * up w P := fun x P => by
        rw [ip]; simp [Minimality.cross, pt, up]; ring
      -- the function `f` on the points
      obtain ⟨c, hc⟩ : ∃ c, ∀ x P, ⟪f, pt x P⟫ = f 0 * x + c * up w P := by
        rw [ip] at fw
        refine ⟨(-f 1 * w.2 + f 2 * w.1) / (w.1 ^ 2 + w.2 ^ 2), fun x P => ?_⟩
        rw [ip, div_mul_eq_mul_div, add_assoc, add_right_inj, eq_div_iff ww.ne']
        simp only [up]; linear_combination (w.1 * P.1 + w.2 * P.2) * fw
      have mV : ∀ x, x = pt 0 D ∨ x = pt 0 S ∨ x = pt 0 D' ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A → x ∈ V := fun x => (hV x).2
      have fz : f 0 = 0 → c = 0 → False := fun z1 z2 => by
        refine f0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
        have : f = pt (f 0) (f 1, f 2) := by ext i; fin_cases i <;> rfl
        nth_rewrite 2 [this]
        rw [hc, z1, z2]; ring
      -- a point with `x`-coordinate `s` that is on the boundary
      have mx : ∀ s P, (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt s P⟫) → |f 0| * b + c * up w B ≤ f 0 * s + c * up w P ∧ c * up w S ≤ f 0 * s + c * up w P := fun s P h => by
        have c1 := h _ (mV (pt 0 S) (by simp))
        have c2 := h _ (mV (pt b B) (by simp))
        have c3 := h _ (mV (pt (-b) B) (by simp))
        rw [hc, hc] at c1 c2 c3
        refine ⟨?_, by linarith⟩
        rcases abs_choice (f 0) with g | g <;> rw [g] <;> linarith
      have axis : ∀ P, up w B < up w P → up w P < up w S → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt 0 P⟫ := by
        intro P g1 g2 h
        obtain ⟨m1, m2⟩ := mx 0 P h
        have fb := mul_nonneg (abs_nonneg (f 0)) hb.le
        have c0 : c = 0 := by
          rcases lt_trichotomy c 0 with g | g | g
          · have := mul_pos_of_neg_of_neg g (sub_neg.2 g1); linarith
          · exact g
          · have := mul_pos g (sub_pos.2 g2); linarith
        rw [c0] at m1
        exact fz (abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hb) (abs_nonneg _))) c0
      have hidA : a < b → a * (up w S - up w B) < b * (up w S - up w A) → ∀ s, |s| = a → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt s A⟫ := by
        intro hab H s hs h
        obtain ⟨m1, m2⟩ := mx s A h
        have fs : f 0 * s ≤ |f 0| * a := by rw [← hs, ← abs_mul]; exact le_abs_self _
        obtain ⟨F, hF⟩ : ∃ F, F = |f 0| := ⟨_, rfl⟩
        have F0 : 0 ≤ F := by rw [hF]; exact abs_nonneg _
        rw [← hF] at fs m1
        have k1 : F * (b - a) ≤ c * (up w A - up w B) := by linarith
        have k3 : c * (up w S - up w A) ≤ F * a := by linarith
        have k1' := mul_le_mul_of_nonneg_left k1 ha.le
        have k3' := mul_le_mul_of_nonneg_left k3 (sub_pos.2 hab).le
        have c0 : c = 0 := by
          rcases lt_trichotomy c 0 with g | g | g
          · have := mul_pos (neg_pos.2 g) (sub_pos.2 BA)
            have := mul_nonneg F0 (sub_pos.2 hab).le
            linarith
          · exact g
          · have := mul_pos g (sub_pos.2 H); linarith only [k1', k3', this]
        rw [c0] at k1
        refine fz (abs_eq_zero.1 ?_) c0
        rw [← hF]
        exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (sub_pos.2 hab)) F0
      -- the vertices on this half of the outline
      have kinds : ∀ x ∈ V, 0 ≤ ⟪pt (-σ) 0, x - 0⟫ → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, x⟫) → x = pt (-σ * b) B ∨ x = pt 0 S ∨
          (x = pt (-σ * a) A ∧ 0 < σ * (dot w A - dot w B) ∧ 0 < σ * (dot w S - dot w A)) := by
        intro x hx sx mx
        have hA : ∀ s, |s| = a → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt s A⟫) → 0 < σ * (dot w A - dot w B) ∧ 0 < σ * (dot w S - dot w A) := fun s hs hm =>
          H.resolve_left fun H => hidA H.1 H.2 s hs hm
        rcases (hV x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd mx (axis D BD DS)
        · exact Or.inr (Or.inl rfl)
        · exact absurd mx (axis D' BD' DS')
        · rw [nx] at sx; rcases hσ with rfl | rfl
          · linarith
          · left; norm_num
        · rw [nx] at sx; rcases hσ with rfl | rfl
          · left; norm_num
          · linarith
        · have hA := hA a (abs_of_pos ha) mx
          rw [nx] at sx; rcases hσ with rfl | rfl
          · linarith
          · right; right; exact ⟨by norm_num, hA⟩
        · have hA := hA (-a) (by rw [abs_neg, abs_of_pos ha]) mx
          rw [nx] at sx; rcases hσ with rfl | rfl
          · right; right; exact ⟨by norm_num, hA⟩
          · linarith
      have mp := fun v hv => (hf v hv).1
      have mq := fun v hv => (hf v hv).2
      rcases kinds p hp sp mp with rfl | rfl | ⟨rfl, e1, e2⟩ <;> rcases kinds q hq sq mq with rfl | rfl | ⟨rfl, e3, e4⟩ <;>
        first
        | exact absurd rfl hpq
        | (rw [inner_sub_right, cu, cu] at u0
           rw [dw, dw]
           rcases hσ with rfl | rfl <;> linarith)
  exact isLocallyRupert_of_climbs hi n0 w0 nw h1 h2

/-! ## The region -/

variable {L a b p q y z u w : ℝ}

/-- The section, and the inequalities from the angle at the tip. -/
structure Obtuse (L a b p q y z u w : ℝ) : Prop where
  sec : Section L a b (p, q) (y, z) (u, w)
  hab : a < b
  HB : a * p < b * y
  q0 : q ≤ 0
  qz : q ≤ z
  Bs : p * (z - L) - q * y < 0

/-- The conditions can be satisfied. -/
example : Obtuse 5 1 2 2 (-1) 3 3 4 1 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  constructor <;> norm_num [orient, det2]

/-- The areas of the triangles, with `e = A - B`, `r = R - B`, `s = A - S`, `m = R - A`. -/
structure OAreas (L p q y z u w : ℝ) : Prop where
  p0 : 0 < p
  y0 : 0 < y
  u0 : 0 < u
  Be : 0 < p * (z - q) - q * (y - p)
  G : 0 < p * w - q * u
  P : 0 < y * (z - q) - (z - L) * (y - p)
  N : 0 < (u - y) * (z - q) - (w - z) * (y - p)
  Q : 0 < (u - y) * (z - L) - (w - z) * y
  K : 0 < (u - p) * (L - q) + (w - q) * p
  Bm : p * (w - z) - q * (u - y) < 0

theorem Obtuse.areas (h : Obtuse L a b p q y z u w) : OAreas L p q y z u w := by
  obtain ⟨⟨hL, ha, hb, h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩, hab, HB, q0, qz, Bs⟩ := h
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  have Be : 0 < p * (z - q) - q * (y - p) := by linarith
  have P : 0 < y * (z - q) - (z - L) * (y - p) := by linarith
  have N : 0 < (u - y) * (z - q) - (w - z) * (y - p) := by linarith
  have Q : 0 < (u - y) * (z - L) - (w - z) * y := by linarith
  refine ⟨pos_of_mul_pos_left h014 hL.le, pos_of_mul_pos_left h034 hL.le, pos_of_mul_pos_left h024 hL.le, Be, by linarith, P, N, Q, by linarith, ?_⟩
  have id : (p * (w - z) - q * (u - y)) * (y * (z - q) - (z - L) * (y - p)) = (p * (z - L) - q * y) * ((u - y) * (z - q) - (w - z) * (y - p)) -
      (p * (z - q) - q * (y - p)) * ((u - y) * (z - L) - (w - z) * y) := by ring
  have k1 := mul_pos (neg_pos.2 Bs) N
  have k2 := mul_pos Be Q
  by_contra hc
  have := mul_nonneg (not_lt.1 hc) P.le
  linarith

/-- The angle at `S` between `A` and the direction of `B`. -/
theorem Obtuse.sB (h : Obtuse L a b p q y z u w) : 0 < y * p + (z - L) * q := by
  have ar := h.areas
  have k1 := mul_nonneg_of_nonpos_of_nonpos h.q0 h.Bs.le
  have : 0 < (y * p + (z - L) * q) * p := by nlinarith [mul_pos (mul_pos ar.p0 ar.p0) ar.y0, mul_nonneg (mul_self_nonneg q) ar.y0.le]
  exact pos_of_mul_pos_left this ar.p0.le

/-- Evaluate the heights and the depths of the points of the mirror plane. -/
macro "evm" : tactic => `(tactic| simp only [up, dot, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub])

/-- **The view in the mirror plane along the line through the tip and the middle of the longer chord.** -/
theorem viewTP (h : Obtuse L a b p q y z u w) (hN : ¬ IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a)) :
    0 ≤ (y - p) * p + (z - q) * q ∧ b * (q * y - p * (z - L)) ≤ a * (p * L) := by
  have ar := h.areas
  have sB := h.sB
  obtain ⟨p0, y0, u0, Be, G, P, N, Q, K, Bm⟩ := ar
  obtain ⟨sec, hab, HB, q0, qz, Bs⟩ := h
  have hL := sec.hL
  have pL := mul_pos p0 hL
  have BB : 0 < p * p + q * q := by linarith only [mul_pos p0 p0, mul_self_nonneg q]
  have qL := mul_nonneg (neg_nonneg.2 q0) hL.le
  by_contra hc
  have H : (y - p) * p + (z - q) * q < 0 ∨ a * (p * L) < b * (q * y - p * (z - L)) := by
    by_contra hc'
    rw [not_or, not_lt, not_lt] at hc'
    exact hc hc'
  have H' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 < b * (p * L - (p * z - q * y)) - a * (p * L) + t * (b * (p * y + q * z - q * L) - a * (p * p + q * q - q * L))) ∨
      (0 < (p * p + q * q - (p * y + q * z)) + t * (-(p * z - q * y)) ∧ 0 < (p * y + q * z - q * L) + t * (p * z - q * y - p * L)) := by
    rcases H with g | g
    · have g1 := eventually_pos (p := p * p + q * q - (p * y + q * z)) (q := -(p * z - q * y)) (Or.inl (by linarith))
      have g2 := eventually_pos (p := p * y + q * z - q * L) (q := p * z - q * y - p * L) (Or.inl (by linarith))
      filter_upwards [g1, g2] with t h1 h2
      exact Or.inr ⟨h1, h2⟩
    · have g1 := eventually_pos (p := b * (p * L - (p * z - q * y)) - a * (p * L)) (q := b * (p * y + q * z - q * L) - a * (p * p + q * q - q * L)) (Or.inl (by linarith))
      filter_upwards [g1] with t h1
      exact Or.inl h1
  obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7⟩ := ex_pos <|
    (eventually_pos (p := p * w - q * u) (q := p * p + q * q - (p * u + q * w)) (Or.inl G)).and <|
    (eventually_pos (p := p * z - q * y) (q := p * p + q * q - (p * y + q * z)) (Or.inl (by linarith))).and <|
    (eventually_pos (p := p * L) (q := -(q * L)) (Or.inl pL)).and <|
    (eventually_pos (p := p * L - (p * w - q * u)) (q := p * u + q * w - q * L) (Or.inl (by linarith))).and <|
    (eventually_pos (p := p * L - (p * z - q * y)) (q := p * y + q * z - q * L) (Or.inl (by linarith))).and <|
    (eventually_pos (p := p * p + q * q - q * L) (q := -(p * L)) (Or.inl (by linarith))).and H'
  have tB := mul_pos t0 BB
  refine hN (isLocallyRupert_of_slide (B := (p, q)) (A := (y, z)) (S := (0, L)) (D := (0, 0)) (D' := (u, w)) (w := (p - t * q, q + t * p)) (σ := -1) (fun x => ?_)
    sec.interior sec.ha sec.hb (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  · evm; linarith
  · evm; linarith
  · evm; linarith
  · evm; linarith
  · evm; linarith
  · evm; linarith
  · evm; linarith
  · evm
    rcases k7 with g | ⟨g1, g2⟩
    · left; exact ⟨hab, by linarith⟩
    · right; constructor <;> linarith

/-- If the angle between `A - B` and `B` is at most 90 degrees, then `A` and `R` are further away from the line through `T` and `S` than `B`, and `R - B` points to the right of `A - S`. -/
theorem Obtuse.right (h : Obtuse L a b p q y z u w) (eB : 0 ≤ (y - p) * p + (z - q) * q) : 0 < u - p ∧ 0 < y * (w - q) - (z - L) * (u - p) := by
  obtain ⟨p0, y0, u0, Be, G, P, N, Q, K, Bm⟩ := h.areas
  obtain ⟨sec, hab, HB, q0, qz, Bs⟩ := h
  have e2 := sub_nonneg.2 qz
  have e1 : 0 ≤ y - p := by
    have : 0 ≤ (y - p) * p := by linarith [mul_nonneg e2 (neg_nonneg.2 q0)]
    exact nonneg_of_mul_nonneg_left this p0
  have r1 : 0 < u - p := by
    by_contra hc
    have hc := not_lt.1 hc
    have : 0 < p * (w - q) := by linarith [mul_nonneg (neg_nonneg.2 q0) (neg_nonneg.2 hc)]
    have r2 : 0 < w - q := pos_of_mul_pos_right this p0.le
    linarith [mul_nonneg r2.le e1, mul_nonneg (neg_nonneg.2 hc) e2]
  refine ⟨r1, ?_⟩
  have : 0 < p * (y * (w - q) - (z - L) * (u - p)) := by linarith [mul_pos (neg_pos.2 Bs) r1, mul_pos G y0]
  exact pos_of_mul_pos_right this p0.le

/-- **The view in the mirror plane along the line through `R` and the middle of the longer chord.** -/
theorem viewPR (h : Obtuse L a b p q y z u w) (eB : 0 ≤ (y - p) * p + (z - q) * q)
    (hN : ¬ IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a)) :
    0 ≤ (u - p) * (y - p) + (w - q) * (z - q) ∧ 0 ≤ (u - p) * y + (w - q) * (z - L) ∧
      b * (y * (w - q) - (z - L) * (u - p)) ≤ a * ((u - p) * (L - q) + (w - q) * p) := by
  obtain ⟨r1, D⟩ := h.right eB
  obtain ⟨p0, y0, u0, Be, G, P, N, Q, K, Bm⟩ := h.areas
  obtain ⟨sec, hab, HB, q0, qz, Bs⟩ := h
  have hL := sec.hL
  have rL := mul_pos r1 hL
  have rr : 0 < (u - p) * (u - p) + (w - q) * (w - q) := by linarith only [mul_pos r1 r1, mul_self_nonneg (w - q)]
  have id : (y * (z - q) - (z - L) * (y - p)) * ((u - p) * (u - p) + (w - q) * (w - q)) =
      (y * (w - q) - (z - L) * (u - p)) * ((u - p) * (y - p) + (w - q) * (z - q)) +
      ((u - y) * (z - q) - (w - z) * (y - p)) * ((u - p) * y + (w - q) * (z - L)) := by ring
  have pr := mul_pos P rr
  obtain ⟨re, hre⟩ : ∃ re, re = (u - p) * (y - p) + (w - q) * (z - q) := ⟨_, rfl⟩
  obtain ⟨rs, hrs⟩ : ∃ rs, rs = (u - p) * y + (w - q) * (z - L) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = y * (w - q) - (z - L) * (u - p) := ⟨_, rfl⟩
  obtain ⟨K', hK'⟩ : ∃ K', K' = (u - p) * (L - q) + (w - q) * p := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N', N' = (u - y) * (z - q) - (w - z) * (y - p) := ⟨_, rfl⟩
  rw [id, ← hre, ← hrs, ← hD', ← hN'] at pr
  rw [← hre, ← hrs, ← hD', ← hK']
  rw [← hD'] at D
  rw [← hK'] at K
  rw [← hN'] at N
  have go : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (0 < σ * (re - rs) ∨ σ * (re - rs) = 0 ∧ 0 < -(σ * K')) →
      (a * K' < b * D' ∨ (0 < σ * re ∨ σ * re = 0 ∧ 0 < -(σ * N')) ∧ (0 < -(σ * rs) ∨ -(σ * rs) = 0 ∧ 0 < -(σ * D'))) → False := by
    intro σ hσ hd H
    have H' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 < b * D' - a * K' + t * (b * -rs - a * (re - rs))) ∨
        (0 < σ * re + t * (-(σ * N')) ∧ 0 < -(σ * rs) + t * (-(σ * D'))) := by
      rcases H with g | ⟨g1, g2⟩
      · have g1 := eventually_pos (p := b * D' - a * K') (q := b * -rs - a * (re - rs)) (Or.inl (by linarith))
        filter_upwards [g1] with t h1
        exact Or.inl h1
      · filter_upwards [eventually_pos g1, eventually_pos g2] with t h1 h2
        exact Or.inr ⟨h1, h2⟩
    obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7⟩ := ex_pos <|
      (eventually_pos (p := p * w - q * u) (q := -((u - p) * p + (w - q) * q)) (Or.inl G)).and <|
      (eventually_pos (p := N') (q := re) (Or.inl N)).and <|
      (eventually_pos (p := (u - p) * L) (q := (w - q) * L) (Or.inl rL)).and <|
      (eventually_pos (p := K') (q := re - rs - ((u - p) * (u - p) + (w - q) * (w - q))) (Or.inl K)).and <|
      (eventually_pos (p := D') (q := -rs) (Or.inl D)).and <|
      (eventually_pos (p := σ * (re - rs)) (q := -(σ * K')) hd).and H'
    have tr := mul_pos t0 rr
    refine hN (isLocallyRupert_of_slide (B := (p, q)) (A := (y, z)) (S := (0, L)) (D := (0, 0)) (D' := (u, w)) (w := (u - p + t * (w - q), w - q - t * (u - p))) (σ := σ)
      (fun x => ?_) sec.interior sec.ha sec.hb hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
    all_goals simp only [hre, hrs, hD', hK', hN'] at k2 k4 k5 k6 k7
    · evm; linarith only [k1]
    · evm; linarith only [tr]
    · evm; linarith only [k2]
    · evm; linarith only [k3]
    · evm; linarith only [k4]
    · evm; linarith only [k5]
    · evm; linarith only [k6]
    · evm
      rcases k7 with g | ⟨g1, g2⟩
      · left; exact ⟨hab, by linarith only [g]⟩
      · right; constructor <;> linarith
  rcases lt_or_ge re 0 with c1 | c1
  · have : 0 < rs := by
      by_contra hc
      linarith only [pr, mul_pos D (neg_pos.2 c1), mul_nonneg N.le (neg_nonneg.2 (not_lt.1 hc))]
    exact (go (-1) (Or.inr rfl) (Or.inl (by linarith only [c1, this])) (Or.inr ⟨Or.inl (by linarith only [c1]),
      Or.inl (by linarith only [this])⟩)).elim
  rcases lt_or_ge rs 0 with c2 | c2
  · have : 0 < re := by
      by_contra hc
      linarith [mul_nonneg D.le (neg_nonneg.2 (not_lt.1 hc)), mul_pos N (neg_pos.2 c2)]
    exact (go 1 (Or.inl rfl) (Or.inl (by linarith)) (Or.inr ⟨Or.inl (by linarith), Or.inl (by linarith)⟩)).elim
  refine ⟨c1, c2, ?_⟩
  by_contra hc
  rw [not_le] at hc
  rcases lt_trichotomy re rs with g | g | g
  · exact go (-1) (Or.inr rfl) (Or.inl (by linarith)) (Or.inl hc)
  · exact go (-1) (Or.inr rfl) (Or.inr ⟨by rw [g]; ring, by linarith only [G, rL, hK']⟩) (Or.inl hc)
  · exact go 1 (Or.inl rfl) (Or.inl (by linarith only [g])) (Or.inl hc)

end MinimalityExtra.MirrorSection
