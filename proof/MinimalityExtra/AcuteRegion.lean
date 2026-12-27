module

public import MinimalityExtra.ChordEdgeView

/-!
# An acute angle at the tip: the views in the mirror plane

The coordinates are those of `MirrorSection`. The tip is `T = (0, 0)`, the section is `T`, `B = (p, q)`, `R = (u, w)`, `A = (y, z)`, `S = (0, L)`, and `q > 0` says that the angle at the tip between
`S` and an end of the chord over `B` is acute. `acute_of_not_locallyRupert`: if `a < b`, and the views in the mirror plane do not open the solid, then the inequalities `Acute` hold.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.MirrorPlaneView
open MinimalityExtra.ChordWalls (dot)

/-- **The outline consists of one chord and two points of the mirror.** `C` is the lowest point. The chord over `A` is inside the shadow (`H1`, `H2`), and so is `D`. The depths increase from `C`
to `B` to `Q` (`σ = 1`), or decrease (`σ = -1`). Then the solid is locally Rupert. (`Q` may be lower than `B`. Then it is inside, too.) -/
theorem isLocallyRupert_of_climb_axis {V : Finset ℝ³} {a b : ℝ} {A B C D Q w : ℝ × ℝ} {σ : ℝ}
    (hV : ∀ x, x ∈ V ↔ x = pt 0 C ∨ x = pt 0 D ∨ x = pt 0 Q ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A)
    (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (ha : 0 < a) (hab : a < b) (hσ : σ = 1 ∨ σ = -1)
    (CB : up w C < up w B) (CQ : up w C < up w Q) (CD : up w C < up w D) (DQ : up w D < up w Q ∨ up w D < up w B) (ne : up w B ≠ up w Q)
    (H1 : a * (up w B - up w C) < b * (up w A - up w C)) (H2 : a * (up w Q - up w B) < b * (up w Q - up w A))
    (d1 : 0 < σ * (dot w B - dot w C)) (d2 : 0 < σ * (dot w Q - dot w B)) : IsLocallyRupert V := by
  have hb := ha.trans hab
  have ip : ∀ (f : ℝ³) x P, ⟪f, pt x P⟫ = f 0 * x + f 1 * P.1 + f 2 * P.2 := fun f x P => by
    simp only [pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]; ring
  have dw : ∀ x P, ⟪pt 0 w, pt x P⟫ = dot w P := fun x P => by rw [ip]; simp [pt, dot]
  have w0 : pt 0 w ≠ 0 := by
    intro e
    have k := fun P => dw 0 P
    simp only [e, inner_zero_left] at k
    rw [← k, ← k] at d2; simp at d2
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
      have mV : ∀ x, x = pt 0 C ∨ x = pt 0 D ∨ x = pt 0 Q ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A → x ∈ V := fun x => (hV x).2
      have fz : f 0 = 0 → c = 0 → False := fun z1 z2 => by
        refine f0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
        have : f = pt (f 0) (f 1, f 2) := by ext i; fin_cases i <;> rfl
        nth_rewrite 2 [this]
        rw [hc, z1, z2]; ring
      -- a point with `x`-coordinate `s` that is on the boundary
      have mx : ∀ s P, (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt s P⟫) → |f 0| * b + c * up w B ≤ f 0 * s + c * up w P ∧ c * up w C ≤ f 0 * s + c * up w P ∧
          c * up w Q ≤ f 0 * s + c * up w P := fun s P h => by
        have c1 := h _ (mV (pt 0 C) (by simp))
        have c2 := h _ (mV (pt b B) (by simp))
        have c3 := h _ (mV (pt (-b) B) (by simp))
        have c4 := h _ (mV (pt 0 Q) (by simp))
        rw [hc, hc] at c1 c2 c3 c4
        refine ⟨?_, by linarith, by linarith⟩
        rcases abs_choice (f 0) with g | g <;> rw [g] <;> linarith
      have axis : ∀ P, up w C < up w P → (up w P < up w Q ∨ up w P < up w B) → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt 0 P⟫ := by
        intro P g1 g2 h
        obtain ⟨m1, m2, m3⟩ := mx 0 P h
        have fb := mul_nonneg (abs_nonneg (f 0)) hb.le
        have c0 : c = 0 := by
          rcases lt_trichotomy c 0 with g | g | g
          · have := mul_pos_of_neg_of_neg g (sub_neg.2 g1); linarith
          · exact g
          · rcases g2 with g2 | g2
            · have := mul_pos g (sub_pos.2 g2); linarith
            · have := mul_pos g (sub_pos.2 g2); linarith only [m1, fb, this]
        rw [c0] at m1
        exact fz (abs_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hb) (abs_nonneg _))) c0
      have hidA : ∀ s, |s| = a → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt s A⟫ := by
        intro s hs h
        obtain ⟨m1, m2, m3⟩ := mx s A h
        have fs : f 0 * s ≤ |f 0| * a := by rw [← hs, ← abs_mul]; exact le_abs_self _
        obtain ⟨F, hF⟩ : ∃ F, F = |f 0| := ⟨_, rfl⟩
        have F0 : 0 ≤ F := by rw [hF]; exact abs_nonneg _
        rw [← hF] at fs m1
        have k1 : F * (b - a) ≤ c * (up w A - up w B) := by linarith
        have k2 : c * (up w C - up w A) ≤ F * a := by linarith
        have k3 : c * (up w Q - up w A) ≤ F * a := by linarith
        have k1' := mul_le_mul_of_nonneg_left k1 ha.le
        have k2' := mul_le_mul_of_nonneg_left k2 (sub_pos.2 hab).le
        have k3' := mul_le_mul_of_nonneg_left k3 (sub_pos.2 hab).le
        have c0 : c = 0 := by
          rcases lt_trichotomy c 0 with g | g | g
          · have := mul_pos (neg_pos.2 g) (sub_pos.2 H1); linarith only [k1', k2', this]
          · exact g
          · have := mul_pos g (sub_pos.2 H2); linarith only [k1', k3', this]
        rw [c0] at k1
        refine fz (abs_eq_zero.1 ?_) c0
        rw [← hF]
        exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith) (sub_pos.2 hab)) F0
      -- the vertices on this half of the outline
      have kinds : ∀ x ∈ V, 0 ≤ ⟪pt (-σ) 0, x - 0⟫ → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, x⟫) → x = pt 0 C ∨ x = pt (-σ * b) B ∨ x = pt 0 Q := by
        intro x hx sx mx
        rcases (hV x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd mx (axis D CD DQ)
        · exact Or.inr (Or.inr rfl)
        · rw [nx] at sx; rcases hσ with rfl | rfl
          · linarith
          · right; left; norm_num
        · rw [nx] at sx; rcases hσ with rfl | rfl
          · right; left; norm_num
          · linarith
        · exact absurd mx (hidA a (abs_of_pos ha))
        · exact absurd mx (hidA (-a) (by rw [abs_neg, abs_of_pos ha]))
      have noQ : up w Q < up w B → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt 0 Q⟫ := fun g => axis Q CQ (Or.inr g)
      have mp := fun v hv => (hf v hv).1
      have mq := fun v hv => (hf v hv).2
      rcases kinds p hp sp mp with rfl | rfl | rfl <;> rcases kinds q hq sq mq with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hpq
        | (rw [inner_sub_right, cu, cu] at u0
           rw [dw, dw]
           rcases hσ with rfl | rfl
           · first
             | linarith
             | exact absurd mq (noQ (lt_of_le_of_ne (by linarith) ne.symm))
             | exact absurd mp (noQ (lt_of_le_of_ne (by linarith) ne.symm))
           · first
             | linarith
             | exact absurd mq (noQ (lt_of_le_of_ne (by linarith) ne.symm))
             | exact absurd mp (noQ (lt_of_le_of_ne (by linarith) ne.symm)))
  exact isLocallyRupert_of_climbs hi n0 w0 nw h1 h2

/-! ## The region -/

/-- The inequalities that are left if the angle at the tip is acute, `a < b`, and the views in the mirror plane do not open the solid. -/
structure Acute (L a b p q y z u w : ℝ) : Prop where
  hL : 0 < L
  ha : 0 < a
  hab : a < b
  p0 : 0 < p
  q0 : 0 < q
  py : p < y
  yu : y < u
  qw : q < w
  wz : w ≤ z
  HB : a * p < b * y
  HA : b * (u - y) ≤ a * (u - p)
  se : y * (y - p) + (z - L) * (z - q) ≤ 0
  pent : Pentagon (0, 0) (p, q) (u, w) (y, z) (0, L)

/-- The conditions can be satisfied. -/
example : Acute 5 1 2 1 1 2 4 (11 / 5) 3 := by
  constructor <;> norm_num
  constructor <;> norm_num [orient, det2]

variable {L a b p q y z u w : ℝ}

theorem ex_pos {P : ℝ → Prop} (hP : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), P t) : ∃ t, 0 < t ∧ P t :=
  ((Filter.eventually_mem_set.2 self_mem_nhdsWithin).and hP).exists

theorem Section.either (h : Section L a b (p, q) (y, z) (u, w)) : EitherPentagon (0, 0) (0, L) (y, z) (u, w) (p, q) := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h.pent
  refine Or.inr ?_
  constructor <;> rw [orient_refl] <;> simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at * <;> linarith

/-- The view along the axis `T S`, tilted: the outline is `T`, `B`, `A`. -/
theorem isLocallyRupert_TBA (h : Section L a b (p, q) (y, z) (u, w)) (q0 : 0 < q) (u0 : 0 < u) (y0 : 0 < y) (p0 : 0 < p) (py : p < y) (qz : q < z)
    (uy : u < y ∨ u = y ∧ w < z) : IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a) := by
  obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ex_pos <|
    (eventually_pos (p := y - p) (q := z - q) (Or.inl (by linarith))).and <|
    (eventually_pos (p := y) (q := z) (Or.inl y0)).and <|
    (eventually_pos (p := y) (q := z - L) (Or.inl y0)).and <|
    (eventually_pos (p := y - u) (q := z - w) (uy.imp (fun h => by linarith) fun h => ⟨by linarith, by linarith⟩)).and <|
    (eventually_pos (p := p) (q := q) (Or.inl p0)).and <|
    (eventually_pos (p := u) (q := w) (Or.inl u0)).and <|
    (eventually_pos (p := q) (q := -p) (Or.inl q0)).and
    (eventually_pos (p := z - q) (q := -(y - p)) (Or.inl (by linarith)))
  have tL := mul_pos t0 h.hL
  refine isLocallyRupert_of_climb (B := (p, q)) (A := (y, z)) (C := (0, 0)) (D := (0, L)) (D' := (u, w)) (w := (t, -1)) (σ := -1) (fun x => ?_) h.interior h.ha h.hb
    (Or.inr rfl) ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) (Or.inl ?_) ?_ ?_
  · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  all_goals simp only [up, dot]
  · linarith
  · linarith
  · linarith
  · linarith
  · intro hc; linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The view along the axis `T S`, tilted: the outline is `T`, `B`, `R`. -/
theorem isLocallyRupert_TBR (h : Section L a b (p, q) (y, z) (u, w)) (hab : a < b) (q0 : 0 < q) (u0 : 0 < u) (p0 : 0 < p) (qw : q < w)
    (HB : a * p < b * y) (HA : a * (u - p) < b * (u - y)) : IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a) := by
  have ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (u - p) + t * (w - q) ≠ 0 := by
    rcases lt_trichotomy (u - p) 0 with g | g | g
    · filter_upwards [eventually_pos (p := -(u - p)) (q := -(w - q)) (Or.inl (by linarith))] with t ht hc
      linarith
    · exact (eventually_pos (Or.inr ⟨g, by linarith⟩)).mono fun t ht => ht.ne'
    · exact (eventually_pos (Or.inl g)).mono fun t ht => ht.ne'
  obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ex_pos <| ne.and <|
    (eventually_pos (p := p) (q := q) (Or.inl p0)).and <|
    (eventually_pos (p := u) (q := w) (Or.inl u0)).and <|
    (eventually_pos (p := u) (q := w - L) (Or.inl u0)).and <|
    (eventually_pos (p := b * y - a * p) (q := b * z - a * q) (Or.inl (by linarith))).and <|
    (eventually_pos (p := b * (u - y) - a * (u - p)) (q := b * (w - z) - a * (w - q)) (Or.inl (by linarith))).and <|
    (eventually_pos (p := q) (q := -p) (Or.inl q0)).and
    (eventually_pos (p := w - q) (q := -(u - p)) (Or.inl (by linarith)))
  have tL := mul_pos t0 h.hL
  refine isLocallyRupert_of_climb_axis (B := (p, q)) (A := (y, z)) (C := (0, 0)) (D := (0, L)) (Q := (u, w)) (w := (t, -1)) (σ := -1) (fun x => ?_) h.interior h.ha hab
    (Or.inr rfl) ?_ ?_ ?_ (Or.inl ?_) ?_ ?_ ?_ ?_ ?_
  · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  all_goals simp only [up, dot]
  · linarith
  · linarith
  · linarith
  · linarith
  · intro hc; apply k1; linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The view along `S R`, tilted: the outline is `T`, `B`, `A`. -/
theorem isLocallyRupert_SR (h : Section L a b (p, q) (y, z) (u, w)) (q0 : 0 < q) (p0 : 0 < p) (py : p < y) (yu : y < u)
    (hs : 0 < (u + 0) * (y - p) + (w - L) * (z - q)) : IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a) := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h.pent
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  have hL := h.hL
  -- the depth of `B`
  have wB : 0 < u * p + (w - L) * q := by
    rcases le_or_gt L w with g | g
    · have := mul_nonneg (sub_nonneg.2 g) q0.le
      have := mul_pos (p0.trans (py.trans yu)) p0
      linarith
    · have e1 := sub_pos.2 py
      have a1 : (L - w) * (q * (y - p)) < (L - w) * (p * (z - q)) := mul_lt_mul_of_pos_left (by linarith) (by linarith)
      have a2 : p * ((L - w) * (z - q)) < p * (u * (y - p)) := mul_lt_mul_of_pos_left (by linarith) p0
      have : 0 < (u * p + (w - L) * q) * (y - p) := by linarith
      exact pos_of_mul_pos_left this e1.le
  have ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (u * q - (w - L) * p) + t * q ≠ 0 := by
    rcases lt_trichotomy (u * q - (w - L) * p) 0 with g | g | g
    · filter_upwards [eventually_pos (p := -(u * q - (w - L) * p)) (q := -q) (Or.inl (by linarith))] with t ht hc
      linarith
    · exact (eventually_pos (Or.inr ⟨g, q0⟩)).mono fun t ht => ht.ne'
    · exact (eventually_pos (Or.inl g)).mono fun t ht => ht.ne'
  have uL := mul_pos (p0.trans (py.trans yu)) hL
  obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := ex_pos <| ne.and <|
    (eventually_pos (p := u * (z - q) - (w - L) * (y - p)) (q := z - q) (Or.inl (by linarith))).and <|
    (eventually_pos (p := u * z - (w - L) * y) (q := z) (Or.inl (by linarith))).and <|
    (eventually_pos (p := u * z - (w - L) * y - u * L) (q := z - L) (Or.inl (by linarith))).and <|
    (eventually_pos (p := u * z - (w - L) * y - u * L) (q := z - w) (Or.inl (by linarith))).and <|
    (eventually_pos (p := u * L) (q := L) (Or.inl uL)).and <|
    (eventually_pos (p := u * L) (q := w) (Or.inl uL)).and <|
    (eventually_pos (p := u * p + (w - L) * q) (q := p) (Or.inl wB)).and
    (eventually_pos (p := u * (y - p) + (w - L) * (z - q)) (q := y - p) (Or.inl (by linarith)))
  refine isLocallyRupert_of_climb (B := (p, q)) (A := (y, z)) (C := (0, 0)) (D := (0, L)) (D' := (u, w)) (w := (u + t, w - L)) (σ := 1) (fun x => ?_) h.interior h.ha h.hb
    (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ (Or.inl ?_) (Or.inl ?_) ?_ ?_
  · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  all_goals simp only [up, dot]
  · linarith
  · linarith
  · linarith
  · linarith
  · intro hc; apply k1; linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- `R` is at most as far as `A` in the direction from the tip to `S`. -/
theorem height_le (h : Section L a b (p, q) (y, z) (u, w)) (q0 : 0 < q) (hN : ¬ IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a)) : w ≤ z := by
  have hP := h.either
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h.pent
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  have hL := h.hL
  have p0 : 0 < p := pos_of_mul_pos_left h014 hL.le
  have y0 : 0 < y := pos_of_mul_pos_left h034 hL.le
  have u0 : 0 < u := pos_of_mul_pos_left h024 hL.le
  have z0 : 0 < z := pos_of_mul_pos_right (by nlinarith only [q0, h013, y0] : 0 < p * z) p0.le
  by_contra hw
  push Not at hw
  have yu : y < u := by
    by_contra hc
    push Not at hc
    linarith only [h023, mul_le_mul_of_nonneg_right hc z0.le, mul_lt_mul_of_pos_left hw y0]
  have cone : ∀ (d1 d2 s1 s2 t1 t2 : ℝ), 0 ≤ s1 → 0 ≤ s2 → 0 ≤ t1 → 0 ≤ t2 → d1 = s1 * p + s2 * (p - u) → d2 = s1 * q + s2 * (q - w) →
      d1 = t1 * (0 - y) + t2 * (u - y) → d2 = t1 * (L - z) + t2 * (w - z) → L * d2 ≤ 0 := by
    intro d1 d2 s1 s2 t1 t2 a1 a2 a3 a4 e1 e2 e3 e4
    have := not_locallyRupert_cone (d := (d1, d2)) hP h.hb.ne' h.ha.ne' hN a1 a2 a3 a4 (by ext <;> simp [e1, e2]) (by ext <;> simp [e3, e4])
    simpa using this
  rcases le_or_gt 0 (p * (w - z) - q * (u - y)) with g | g
  · -- `B` is in both cones
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = (u - y) * (z - L) - (w - z) * y := ⟨_, rfl⟩
    have Q0 : 0 < Q := by linarith
    have s0 : 0 < p * (z - L) - q * y := by
      have : 0 < (u - y) * (p * (z - L) - q * y) := by nlinarith only [h234, p0, mul_nonneg y0.le g]
      exact pos_of_mul_pos_right this (sub_pos.2 yu).le
    have := cone p q 1 0 ((p * (w - z) - q * (u - y)) / Q) ((p * (z - L) - q * y) / Q) (by norm_num) le_rfl (div_nonneg g Q0.le) (div_nonneg s0.le Q0.le)
      (by ring) (by ring) (by field_simp; rw [hQ]; ring) (by field_simp; rw [hQ]; ring)
    nlinarith only [q0, hL, this]
  · -- `R - A` is in both cones
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = p * w - q * u := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by linarith
    have N0 : 0 < (u - y) * (w - q) - (w - z) * (u - p) := by linarith
    have := cone (u - y) (w - z) (((u - y) * (w - q) - (w - z) * (u - p)) / ρ) (-(p * (w - z) - q * (u - y)) / ρ) 0 1
      (div_nonneg N0.le ρ0.le) (div_nonneg (by linarith) ρ0.le) le_rfl (by norm_num)
      (by field_simp; rw [hρ]; ring) (by field_simp; rw [hρ]; ring) (by ring) (by ring)
    nlinarith only [hL, hw, this]

/-- **The views in the mirror plane.** -/
theorem acute_of_not_locallyRupert (h : Section L a b (p, q) (y, z) (u, w)) (hab : a < b) (HB : a * p < b * y) (q0 : 0 < q)
    (hN : ¬ IsLocallyRupert (mirrorSolid (0, 0) (0, L) (u, w) (p, q) (y, z) b a)) : Acute L a b p q y z u w := by
  have wz := height_le h q0 hN
  have qz := not_locallyRupert_mid h.either h.hb.ne' h.ha.ne' hN
  simp only [sub_zero, zero_mul, zero_add] at qz
  have hL := h.hL
  have ha := h.ha
  have hb := h.hb
  have qz : q ≤ z := by
    by_contra hc
    exact absurd (mul_pos hL (sub_pos.2 (not_le.1 hc))) (not_lt.2 qz)
  have hp := h.pent
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h.pent
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  have p0 : 0 < p := pos_of_mul_pos_left h014 hL.le
  have y0 : 0 < y := pos_of_mul_pos_left h034 hL.le
  have u0 : 0 < u := pos_of_mul_pos_left h024 hL.le
  have yu : y < u := by
    by_contra hc
    push Not at hc
    have py : p < y := by
      by_contra hc'
      push Not at hc'
      linarith only [h123, mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 wz), mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 qz)]
    have qz' : q < z := by
      by_contra hc'
      nlinarith [mul_pos q0 (sub_pos.2 py)]
    refine hN (isLocallyRupert_TBA h q0 u0 y0 p0 py qz' ?_)
    rcases hc.lt_or_eq with g | g
    · exact Or.inl g
    · refine Or.inr ⟨g, ?_⟩
      rw [g] at h023
      by_contra hc'
      nlinarith
  have qw : q < w := by
    rcases le_or_gt p u with g | g
    · have : 0 < p * (w - q) := by linarith only [h012, mul_nonneg q0.le (sub_nonneg.2 g)]
      linarith [pos_of_mul_pos_right this p0.le]
    · have : 0 < (w - q) * (p - y) := by linarith only [h123, mul_nonneg (sub_pos.2 g).le (sub_nonneg.2 qz)]
      linarith only [pos_of_mul_pos_left this (by linarith only [yu, g])]
  have HA : b * (u - y) ≤ a * (u - p) := by
    by_contra hc
    push Not at hc
    exact hN (isLocallyRupert_TBR h hab q0 u0 p0 qw HB hc)
  have up : 0 < u - p := pos_of_mul_pos_right ((mul_pos hb (sub_pos.2 yu)).trans_le HA) ha.le
  have py : p < y := by
    have : b * (u - y) < b * (u - p) := HA.trans_lt (mul_lt_mul_of_pos_right hab up)
    linarith [lt_of_mul_lt_mul_left this hb.le]
  refine ⟨hL, ha, hab, p0, q0, py, yu, qw, wz, HB, HA, ?_, hp⟩
  by_contra hs
  push Not at hs
  rcases lt_or_ge ((u - y) * (y - p) + (w - z) * (z - q)) 0 with g | g
  · exact hN (isLocallyRupert_of_angles h qz (by simpa [dot] using hs) (by simpa [dot] using g))
  · exact hN (isLocallyRupert_SR h q0 p0 py yu (by linarith))

end MinimalityExtra.MirrorSection
