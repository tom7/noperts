module

public import MinimalityExtra.EdgeViewPlane
public import MinimalityExtra.ChordWallsMirror
public import MinimalityExtra.MirrorPlaneView

/-!
# A solid of type 34 with a mirror, in coordinates

The mirror is `x = 0`. The points `T = (0, 0)`, `S = (0, L)`, `R` lie in it, and the two chords are `(±b, B)` and `(±a, A)`. The pentagon `T B R A S` is strictly
convex (`Section`).

* `isLocallyRupert_of_climb`: a view in the mirror plane such that the outline consists of the two chords and at most one of the three points of the mirror.
* `isLocallyRupert_of_angles`: If `⟪A - S, A - B⟫ > 0` and `⟪R - A, A - B⟫ < 0`, then the solid is locally Rupert, for all `a` and `b`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.MirrorPlaneView
open MinimalityExtra.ChordWalls (dot)

/-- The section by the mirror plane, and half the lengths `a`, `b` of the chords. -/
structure Section (L a b : ℝ) (B A R : ℝ × ℝ) : Prop where
  hL : 0 < L
  ha : 0 < a
  hb : 0 < b
  pent : Pentagon (0, 0) B R A (0, L)

variable {L a b : ℝ} {B A R : ℝ × ℝ}

/-! ## The solid is not flat -/

theorem interior_nonempty_of_det {V : Finset ℝ³} {p q r s : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hs : s ∈ V)
    (h : Minimality.det3 (q - p) (r - p) (s - p) ≠ 0) : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro y _
  obtain ⟨α, β, γ, e⟩ := Minimality.EdgeShadow.exists_coords h (y - p)
  have m : ∀ {x}, x ∈ V → x ∈ affineSpan ℝ (V : Set ℝ³) := fun hx => subset_affineSpan ℝ _ (Finset.mem_coe.2 hx)
  have t1 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem γ (m hs) (m hp) (m hp)
  have t2 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem β (m hr) (m hp) t1
  have t3 := (affineSpan ℝ (V : Set ℝ³)).smul_vsub_vadd_mem α (m hq) (m hp) t2
  convert t3 using 1
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [← sub_add_cancel y p, e]
  module

theorem Section.interior (h : Section L a b B A R) :
    (_root_.interior (convexHull ℝ (mirrorSolid (0, 0) (0, L) R B A b a : Set ℝ³))).Nonempty := by
  have m : ∀ x, x = pt 0 (0, 0) ∨ x = pt 0 (0, L) ∨ x = pt b B ∨ x = pt (-b) B → x ∈ mirrorSolid (0, 0) (0, L) R B A b a := fun x hx => by
    simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]; tauto
  refine interior_nonempty_of_det (m _ (Or.inl rfl)) (m _ (Or.inr (Or.inl rfl))) (m _ (Or.inr (Or.inr (Or.inl rfl)))) (m _ (Or.inr (Or.inr (Or.inr rfl)))) ?_
  have h014 := h.pent.h014
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero] at h014
  have k := mul_pos h.hb h014
  have e : Minimality.det3 (pt 0 (0, L) - pt 0 (0, 0)) (pt b B - pt 0 (0, 0)) (pt (-b) B - pt 0 (0, 0)) = 2 * (b * (B.1 * L - B.2 * 0)) := by
    simp [Minimality.det3_expand, pt]; ring
  rw [e]
  exact (by linarith : 0 < 2 * (b * (B.1 * L - B.2 * 0))).ne'

/-! ## A view in the mirror plane -/

/-- The height of `p` on the screen, for the view `w` in the mirror plane. -/
def up (w p : ℝ × ℝ) : ℝ := -w.2 * p.1 + w.1 * p.2

/-- **The outline consists of the chords and one point of the mirror.** The chord over `A` is higher than all other points. The points `D` and `D'` are higher than `C`,
or higher than the chord over `B`. The depths increase from `C` to `B` to `A` (`σ = 1`), or decrease (`σ = -1`). Then the solid is locally Rupert.

Why: The mirror plane contains `C`, `D`, `D'`. So these points are only on the outline if they are the lowest or the highest point. On the way up along a half of the outline, we meet `C` (if it
is lower than `B`), then `B`, then `A`. -/
theorem isLocallyRupert_of_climb {V : Finset ℝ³} {C D D' w : ℝ × ℝ} {σ : ℝ}
    (hV : ∀ x, x ∈ V ↔ x = pt 0 C ∨ x = pt 0 D ∨ x = pt 0 D' ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A)
    (hi : (interior (convexHull ℝ (V : Set ℝ³))).Nonempty) (ha : 0 < a) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1)
    (AB : up w B < up w A) (AC : up w C < up w A) (AD : up w D < up w A) (AD' : up w D' < up w A) (ne : up w B ≠ up w C)
    (lD : up w C < up w D ∨ up w B < up w D) (lD' : up w C < up w D' ∨ up w B < up w D')
    (d1 : 0 < σ * (dot w B - dot w C)) (d2 : 0 < σ * (dot w A - dot w B)) : IsLocallyRupert V := by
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
      have mV : ∀ x, x = pt 0 C ∨ x = pt 0 D ∨ x = pt 0 D' ∨ x = pt b B ∨ x = pt (-b) B ∨ x = pt a A ∨ x = pt (-a) A → x ∈ V := fun x => (hV x).2
      have hid : ∀ Q, (up w C < up w Q ∨ up w B < up w Q) → up w Q < up w A → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt 0 Q⟫ := by
        intro Q h1 h2 h
        have c1 := h _ (mV (pt 0 C) (by simp))
        have c2 := h _ (mV (pt b B) (by simp))
        have c3 := h _ (mV (pt (-b) B) (by simp))
        have c4 := h _ (mV (pt a A) (by simp))
        have c5 := h _ (mV (pt (-a) A) (by simp))
        rw [hc, hc] at c1 c2 c3 c4 c5
        have c0 : c = 0 := by
          rcases lt_trichotomy c 0 with g | g | g
          · rcases h1 with h1 | h1
            · have := mul_pos_of_neg_of_neg g (sub_neg.2 h1); linarith only [c1, this]
            · have := mul_pos_of_neg_of_neg g (sub_neg.2 h1); linarith
          · exact g
          · have := mul_pos g (sub_pos.2 h2); linarith
        subst c0
        have f00 : f 0 = 0 := (mul_eq_zero.1 (by linarith : f 0 * a = 0)).resolve_right ha.ne'
        refine f0 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
        have : f = pt (f 0) (f 1, f 2) := by ext i; fin_cases i <;> rfl
        nth_rewrite 2 [this]
        rw [hc, f00]; ring
      -- the vertices on this half of the outline
      have kinds : ∀ x ∈ V, 0 ≤ ⟪pt (-σ) 0, x - 0⟫ → (∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, x⟫) → x = pt 0 C ∨ x = pt (-σ * b) B ∨ x = pt (-σ * a) A := by
        intro x hx sx mx
        rcases (hV x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd mx (hid D lD AD)
        · exact absurd mx (hid D' lD' AD')
        all_goals rw [nx] at sx; rcases hσ with rfl | rfl
        · linarith
        · right; left; norm_num
        · right; left; norm_num
        · linarith
        · linarith
        · right; right; norm_num
        · right; right; norm_num
        · linarith
      have noC : up w B < up w C → ¬ ∀ v ∈ V, ⟪f, v⟫ ≤ ⟪f, pt 0 C⟫ := fun g => hid C (Or.inr g) AC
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
             | exact absurd mq (noC (lt_of_le_of_ne (by linarith) ne))
           · first
             | linarith
             | exact absurd mp (noC (lt_of_le_of_ne (by linarith) ne)))
  exact isLocallyRupert_of_climbs hi n0 w0 nw h1 h2

/-! ## Two inequalities that open the solid -/

theorem eventually_pos {p q : ℝ} (h : 0 < p ∨ p = 0 ∧ 0 < q) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < p + t * q := by
  rcases h with h | ⟨rfl, h⟩
  · have c : Filter.Tendsto (fun t : ℝ => p + t * q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p + 0 * q)) :=
      ((continuous_const.add (continuous_id.mul continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact c.eventually_const_lt (by linarith)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [zero_add]; exact mul_pos ht h

/-- **The angle at `A`.** Let `e = A - B`. If `⟪A - S, e⟫ > 0` and `⟪R - A, e⟫ < 0`, then the solid is locally Rupert.

Why: Look along the direction in the mirror plane that is perpendicular to `e`, and tilt the view a little. The chord over `A` is higher than all other points. If `R` is not the lowest point, then
only `T` and the chords are on the outline, and the depths increase from `T` to `B` to `A` for a tilt to one side. If `R` is the lowest point, then only `R` and the chords are on the outline, and the
depths decrease from `R` to `B` to `A` for a tilt to the other side. -/
theorem isLocallyRupert_of_angles (h : Section L a b B A R) (hz : B.2 ≤ A.2) (hs : 0 < dot (A - (0, L)) (A - B)) (hm : dot (R - A) (A - B) < 0) :
    IsLocallyRupert (mirrorSolid (0, 0) (0, L) R B A b a) := by
  have hi := h.interior
  obtain ⟨hL, ha, hb, hp⟩ := h
  have h012 := hp.h012
  have h013 := hp.h013
  have h014 := hp.h014
  have h034 := hp.h034
  have h123 := hp.h123
  simp only [orient, det2, dot, Prod.fst_sub, Prod.snd_sub, sub_zero, mul_zero] at h012 h013 h014 h034 h123 hs hm
  have yB : 0 < B.1 := pos_of_mul_pos_left h014 hL.le
  have yA : 0 < A.1 := pos_of_mul_pos_left h034 hL.le
  obtain ⟨e, he⟩ : ∃ e, e = A.1 - B.1 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = A.2 - B.2 := ⟨_, rfl⟩
  have f0 : 0 ≤ f := by linarith
  rw [← he, ← hf] at hs hm
  have hA1 : A.1 = B.1 + e := by linarith
  have hA2 : A.2 = B.2 + f := by linarith
  have Lf := mul_nonneg hL.le f0
  have e0 : f = 0 → 0 < e := fun g => by rw [g] at hs; exact pos_of_mul_pos_right (by linarith : 0 < A.1 * e) yA.le
  have E : 0 < e * e + f * f := by
    rcases f0.eq_or_lt with g | g
    · have := mul_pos (e0 g.symm) (e0 g.symm); nlinarith only [this]
    · have := mul_pos g g; linarith only [this, mul_self_nonneg e]
  have BA : 0 < B.1 * f - B.2 * e := by rw [hA1, hA2] at h013; linarith
  have hA : 0 < A.1 * e + A.2 * f := by linarith
  have ex : ∀ {P : ℝ → Prop}, (∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), P t) → ∃ t, 0 < t ∧ P t := fun hP =>
    ((Filter.eventually_mem_set.2 self_mem_nhdsWithin).and hP).exists
  by_cases hR : 0 < R.1 * e + R.2 * f ∨ B.1 * e + B.2 * f < R.1 * e + R.2 * f
  · -- the outline is `T`, `B`, `A`
    have ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (B.1 * e + B.2 * f) + t * (e * B.2 - f * B.1) ≠ 0 := by
      rcases lt_trichotomy (B.1 * e + B.2 * f) 0 with g | g | g
      · filter_upwards [eventually_pos (p := -(B.1 * e + B.2 * f)) (q := -(e * B.2 - f * B.1)) (Or.inl (by linarith))] with t ht hc
        linarith
      · filter_upwards [eventually_pos (p := -(B.1 * e + B.2 * f)) (q := -(e * B.2 - f * B.1)) (Or.inr ⟨by linarith, by linarith⟩)] with t ht hc
        linarith
      · filter_upwards [eventually_pos (p := B.1 * e + B.2 * f) (q := e * B.2 - f * B.1) (Or.inl g)] with t ht hc
        linarith
    have low : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < (R.1 * e + R.2 * f) + t * (e * R.2 - f * R.1) ∨
        0 < (R.1 * e + R.2 * f - (B.1 * e + B.2 * f)) + t * (e * R.2 - f * R.1 - (e * B.2 - f * B.1)) := by
      rcases hR with g | g
      · exact (eventually_pos (Or.inl g)).mono fun t ht => Or.inl ht
      · exact (eventually_pos (Or.inl (by linarith))).mono fun t ht => Or.inr ht
    obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7⟩ := ex <| ne.and <| low.and <|
      (eventually_pos (p := A.1 * e + A.2 * f) (q := e * A.2 - f * A.1) (Or.inl hA)).and <|
      (eventually_pos (p := A.1 * e + (A.2 - L) * f) (q := e * (A.2 - L) - f * A.1) (Or.inl hs)).and <|
      (eventually_pos (p := -((R.1 - A.1) * e + (R.2 - A.2) * f)) (q := -(e * (R.2 - A.2) - f * (R.1 - A.1))) (Or.inl (by linarith))).and <|
      (eventually_pos (p := L * f) (q := e * L) (by
        rcases f0.eq_or_lt with g | g
        · exact Or.inr ⟨by rw [← g]; ring, mul_pos (e0 g.symm) hL⟩
        · exact Or.inl (mul_pos hL g))).and
      (eventually_pos (p := B.1 * f - B.2 * e) (q := B.1 * e + B.2 * f) (Or.inl BA))
    have tE := mul_pos t0 E
    refine isLocallyRupert_of_climb (B := B) (A := A) (C := (0, 0)) (D := (0, L)) (D' := R) (w := (f + t * e, -e + t * f)) (σ := 1) (fun x => ?_) hi ha hb (Or.inl rfl)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
    · simp only [up, hA1, hA2]; linarith
    · simp only [up]; linarith
    · simp only [up]; linarith
    · simp only [up]; linarith
    · simp only [up]; intro hc; apply k1; linarith only [hc]
    · left; simp only [up]; linarith
    · simp only [up]; exact k2.imp (fun _ => by linarith) fun _ => by linarith
    · simp only [dot]; linarith
    · simp only [dot, hA1, hA2]; linarith
  · -- the outline is `R`, `B`, `A`
    rw [not_or, not_lt, not_lt] at hR
    obtain ⟨R0, RB⟩ := hR
    have N : 0 < (R.1 - B.1) * f - (R.2 - B.2) * e := by rw [hA1, hA2] at h123; linarith
    have B0 : B.1 * e + B.2 * f < 0 := by
      have id : (B.1 * f - B.2 * e) * ((R.1 - B.1) * e + (R.2 - B.2) * f) =
          ((R.1 - B.1) * f - (R.2 - B.2) * e) * (B.1 * e + B.2 * f) + (B.1 * R.2 - B.2 * R.1) * (e * e + f * f) := by ring
      have k1 := mul_nonneg BA.le (by linarith : 0 ≤ -((R.1 - B.1) * e + (R.2 - B.2) * f))
      have k2 := mul_pos (by linarith : 0 < B.1 * R.2 - B.2 * R.1) E
      have k3 : 0 < ((R.1 - B.1) * f - (R.2 - B.2) * e) * -(B.1 * e + B.2 * f) := by linarith
      linarith [pos_of_mul_pos_right k3 N.le]
    have R1 : R.1 * e + R.2 * f < 0 := by linarith
    have ne : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ((R.1 - B.1) * e + (R.2 - B.2) * f) + t * ((R.1 - B.1) * f - (R.2 - B.2) * e) ≠ 0 := by
      rcases (by linarith : (R.1 - B.1) * e + (R.2 - B.2) * f ≤ 0).lt_or_eq with g | g
      · filter_upwards [eventually_pos (p := -((R.1 - B.1) * e + (R.2 - B.2) * f)) (q := -((R.1 - B.1) * f - (R.2 - B.2) * e)) (Or.inl (by linarith))] with t ht hc
        linarith
      · exact (eventually_pos (Or.inr ⟨g, N⟩)).mono fun t ht => ht.ne'
    obtain ⟨t, t0, k1, k2, k3, k4, k5, k6, k7⟩ := ex <| ne.and <|
      (eventually_pos (p := A.1 * e + A.2 * f) (q := -(e * A.2 - f * A.1)) (Or.inl hA)).and <|
      (eventually_pos (p := A.1 * e + (A.2 - L) * f) (q := -(e * (A.2 - L) - f * A.1)) (Or.inl hs)).and <|
      (eventually_pos (p := -((R.1 - A.1) * e + (R.2 - A.2) * f)) (q := e * (R.2 - A.2) - f * (R.1 - A.1)) (Or.inl (by linarith))).and <|
      (eventually_pos (p := L * f - (R.1 * e + R.2 * f)) (q := -(e * L) + (e * R.2 - f * R.1)) (Or.inl (by linarith))).and <|
      (eventually_pos (p := -(R.1 * e + R.2 * f)) (q := e * R.2 - f * R.1) (Or.inl (by linarith))).and
      (eventually_pos (p := (R.1 - B.1) * f - (R.2 - B.2) * e) (q := -((R.1 - B.1) * e + (R.2 - B.2) * f)) (Or.inl N))
    have tE := mul_pos t0 E
    refine isLocallyRupert_of_climb (B := B) (A := A) (C := R) (D := (0, 0)) (D' := (0, L)) (w := (f - t * e, -e - t * f)) (σ := -1) (fun x => ?_) hi ha hb (Or.inr rfl)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [mirrorSolid, Finset.mem_insert, Finset.mem_singleton]; clear * - e0; tauto
    · simp only [up, hA1, hA2]; linarith
    · simp only [up]; linarith
    · simp only [up]; linarith
    · simp only [up]; linarith
    · simp only [up]; intro hc; apply k1; linarith
    · left; simp only [up]; linarith
    · left; simp only [up]; linarith
    · simp only [dot]; linarith
    · simp only [dot, hA1, hA2]; linarith

end MinimalityExtra.MirrorSection
