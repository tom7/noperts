module

public import MinimalityExtra
public import MinimalityExtra.QuadrilateralTwoSides
public import MinimalityExtra.MirrorPlaneView
public import MinimalityExtra.PairOfOutlines
public import MinimalityExtra.AnEdgeAndOneMoreView

/-!
# Views with one hill, near a given view

A solid is locally Rupert if in some view its outline has one hill: The heights rise from the lowest corner to the highest one on both sides. If all views near a given one have an outline without four corners with
alternating heights, then there is such a view (`locallyRupert_of_oneTop`). Here it is enough to know the order of at most five points around the outline. Some of them can be hidden.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.EdgeMeetsPlane

open Minimality.EdgeShadow (RimEdge)

/-! ### Four corners with alternating heights -/

/-- The orientation of the triangle `a b c` in the view `w`. -/
noncomputable def T (w a b c : ℝ³) : ℝ := Minimality.det3 (b - a) (c - a) w

theorem T_eq (w a b c : ℝ³) : T w a b c = ((b 1 - a 1) * (c 2 - a 2) - (b 2 - a 2) * (c 1 - a 1)) * w 0 + ((b 2 - a 2) * (c 0 - a 0) - (b 0 - a 0) * (c 2 - a 2)) * w 1 +
    ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) * w 2 := by
  rw [T, Minimality.det3_expand]; rfl

theorem T_cyc (w a b c : ℝ³) : T w a b c = T w b c a := by rw [T_eq, T_eq]; ring

theorem T_swap (w a b c : ℝ³) : T w a b c = -T w b a c := by rw [T_eq, T_eq]; ring

theorem T_add (u v a b c : ℝ³) (ε : ℝ) : T (u + ε • v) a b c = T u a b c + ε * T v a b c := by
  simp only [T_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `x` is not strictly inside a triangle with corners in the hull. -/
def Outer (V : Finset ℝ³) (w x : ℝ³) : Prop :=
  ∀ a ∈ convexHull ℝ (V : Set ℝ³), ∀ b ∈ convexHull ℝ (V : Set ℝ³), ∀ c ∈ convexHull ℝ (V : Set ℝ³), 0 < T w a b x → 0 < T w b c x → T w c a x ≤ 0

/-- In the view `w`, no four corners `a`, `c`, `b`, `d` in this order have alternating heights. -/
def OneTop (V : Finset ℝ³) (w : ℝ³) : Prop :=
  ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V, Outer V w a → Outer V w b → Outer V w c → Outer V w d → T w a b c < 0 → 0 < T w a b d →
    ⟪w, c⟫ < ⟪w, a⟫ → ⟪w, c⟫ < ⟪w, b⟫ → ⟪w, d⟫ < ⟪w, a⟫ → ⟪w, d⟫ < ⟪w, b⟫ → False

theorem T_affine {w a b : ℝ³} {s : Set ℝ³} (h : ∀ x ∈ s, 0 ≤ T w a b x) : ∀ x ∈ convexHull ℝ s, 0 ≤ T w a b x := by
  have : Convex ℝ {x | 0 ≤ T w a b x} := by
    intro x hx y hy α β α0 β0 e
    obtain rfl : α = 1 - β := by linarith
    have : T w a b ((1 - β) • x + β • y) = (1 - β) * T w a b x + β * T w a b y := by
      simp only [T_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    change 0 ≤ T w a b _
    rw [this]
    exact add_nonneg (mul_nonneg α0 hx) (mul_nonneg β0 hy)
  exact fun x hx => convexHull_min (t := {x | 0 ≤ T w a b x}) h this hx

/-- A line `p q` through `x` with all points on one side, and one of them not on the line. -/
theorem outer_of_line {V : Finset ℝ³} {w p q x r : ℝ³} (h : ∀ v ∈ V, 0 ≤ T w p q v) (hx : T w p q x = 0) (hr : 0 < T w p q r) : Outer V w x := by
  intro a ha b hb c hc h1 h2
  by_contra h3
  push Not at h3
  have ka := T_affine (s := (V : Set ℝ³)) h a ha
  have kb := T_affine (s := (V : Set ℝ³)) h b hb
  have kc := T_affine (s := (V : Set ℝ³)) h c hc
  have e : T w b c x * (T w p q a - T w p q x) + T w c a x * (T w p q b - T w p q x) + T w a b x * (T w p q c - T w p q x) = 0 := by
    simp only [T_eq]; ring
  have e2 : (T w a b x + T w b c x + T w c a x) * (T w p q r - T w p q x) =
      T w b c r * (T w p q a - T w p q x) + T w c a r * (T w p q b - T w p q x) + T w a b r * (T w p q c - T w p q x) := by
    simp only [T_eq]; ring
  rw [hx] at e e2
  have m1 := mul_nonneg h2.le ka
  have m2 := mul_nonneg h3.le kb
  have m3 := mul_nonneg h1.le kc
  have a0 : T w p q a = 0 := by
    have : T w b c x * T w p q a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h2.ne'
  have b0 : T w p q b = 0 := by
    have : T w c a x * T w p q b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h3.ne'
  have c0 : T w p q c = 0 := by
    have : T w a b x * T w p q c = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h1.ne'
  rw [a0, b0, c0] at e2
  have := mul_pos (show 0 < T w a b x + T w b c x + T w c a x by linarith) hr
  linarith

theorem three_of_not_collinear {V W : Finset ℝ³} (hV : ¬ Collinear ℝ (V : Set ℝ³)) (e : convexHull ℝ (W : Set ℝ³) = convexHull ℝ (V : Set ℝ³)) : 2 < W.card := by
  by_contra h
  push Not at h
  refine hV ?_
  have hs : affineSpan ℝ (W : Set ℝ³) = affineSpan ℝ (V : Set ℝ³) := by rw [← affineSpan_convexHull, e, affineSpan_convexHull]
  have hW : Collinear ℝ (W : Set ℝ³) := by
    have h : W.card = 0 ∨ W.card = 1 ∨ W.card = 2 := by omega
    rcases h with h | h | h
    · rw [Finset.card_eq_zero.1 h]; simpa using collinear_empty ℝ ℝ³
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h; simpa using collinear_singleton ℝ a
    · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h; simpa using collinear_pair ℝ a b
  rw [Collinear, ← direction_affineSpan] at hW ⊢
  rwa [← hs]

/-- **One hill at all views next to `u + ε v`.** It is enough to look at four corners with alternating heights. The outline itself is not needed, and `V` may contain points that are not vertices. -/
theorem locallyRupert_of_oneTop {V : Finset ℝ³} (hV : ¬ Collinear ℝ (V : Set ℝ³)) {u : ℝ³} (h : ∀ᶠ w in 𝓝 u, OneTop V w) : IsLocallyRupert V := by
  classical
  obtain ⟨W, hW, ci, hull⟩ := MirrorPlaneView.exists_vertices V
  have hc := Minimality.EdgeShadow.cross_ne_zero_of_convexIndependent ci
  obtain ⟨a, ha, b, hb, c, hcW, hab, hac, hbc⟩ : ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    obtain ⟨a, b, c, h1, h2, h3, h4⟩ := Finset.two_lt_card_iff.1 (three_of_not_collinear hV hull)
    exact ⟨a, h1, b, h2, c, h3, h4⟩
  obtain ⟨O, hO, Oo, uO⟩ := mem_nhds_iff.1 h
  let M : Finset ℝ³ := (W ×ˢ W).image (fun t => t.1 - t.2) ∪ (W ×ˢ (W ×ˢ W)).image fun t => Minimality.cross (t.2.1 - t.1) (t.2.2 - t.1)
  obtain ⟨w, wO, hw⟩ := Minimality.TwoSides.exists_view (G := fun w => w ∈ O) Oo ⟨u, uO⟩ M
  have H : OneTop V w := hO wO
  have gen : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, x ≠ y → x ≠ z → y ≠ z → Minimality.det3 (y - x) (z - x) w ≠ 0 := fun x hx y hy z hz h1 h2 h3 =>
    hw _ (mem_union_right _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩)) (hc x hx y hy z hz h1 h2 h3)
  have hts : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫ := fun x hx y hy h1 e =>
    hw _ (mem_union_left _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)) (sub_ne_zero.2 h1) (by rw [inner_sub_left, e, sub_self])
  obtain ⟨p, q, hpq⟩ := Minimality.TwoSides.exists_rimEdge gen ha hb hcW hab hac hbc
  obtain ⟨r, hr, r1, r2⟩ := Minimality.TwoSides.exists_third ha hb hcW hab hac hbc p q
  have w0 : w ≠ 0 := by
    rintro rfl
    have := hpq.2.2.2 r hr r1 r2
    simp [Minimality.det3_expand] at this
  -- both ends of an edge of the rim are corners
  have side : ∀ {x y}, RimEdge W w x y → ∀ v ∈ V, 0 ≤ T w x y v := fun {x y} e v hv =>
    T_affine (s := (W : Set ℝ³)) (fun v hv => e.nonneg v hv) v (hull ▸ subset_convexHull ℝ _ hv)
  have out : ∀ {x y}, RimEdge W w x y → Outer V w x ∧ Outer V w y := fun {x y} e => by
    obtain ⟨r, hr, r1, r2⟩ := Minimality.TwoSides.exists_third ha hb hcW hab hac hbc x y
    exact ⟨outer_of_line (side e) (by rw [T_eq]; ring) (e.2.2.2 r hr r1 r2), outer_of_line (side e) (by rw [T_eq]; ring) (e.2.2.2 r hr r1 r2)⟩
  refine (Minimality.hasInwardMotion_of_convexHull_eq hull ?_).isLocallyRupert
  by_contra hN
  have peak : ∀ top, ∃ x y z, RimEdge W w x y ∧ RimEdge W w y z ∧ y ≠ top ∧ ⟪w, x⟫ < ⟪w, y⟫ ∧ ⟪w, z⟫ < ⟪w, y⟫ := by
    intro top
    by_contra hcon
    push Not at hcon
    refine hN (Minimality.EdgeShadow.hasInwardMotion_of_localPeaks (top := top) (σ := 1) (.inl rfl) w0 gen (by rwa [one_smul]) hr r1 r2 fun x y z e1 e2 hy => ?_)
    rw [one_smul] at e1 e2
    by_contra k
    push Not at k
    have k1 := lt_of_le_of_ne k.1 (hts x e1.1 y e1.2.1 e1.2.2.1)
    have k2 := lt_of_le_of_ne k.2 (hts z e2.2.1 y e2.1 e2.2.2.1.symm)
    rw [real_inner_comm, real_inner_comm w] at k1 k2
    exact absurd k2 (not_lt.2 (hcon x y z e1 e2 hy k1))
  obtain ⟨x1, y1, z1, e1, f1, -, a1, b1⟩ := peak 0
  obtain ⟨x2, y2, z2, e2, f2, n, a2, b2⟩ := peak y1
  have zy : z1 ≠ y2 := by rintro rfl; rw [f1.pred_unique e2] at b1; exact lt_asymm a2 b1
  have zy' : z2 ≠ y1 := by rintro rfl; rw [f2.pred_unique e1] at b2; exact lt_asymm a1 b2
  have xy : x1 ≠ y2 := by rintro rfl; exact lt_asymm a1 ((e1.pred_unique e1 ▸ by
    have : z2 = y1 := by
      by_contra k
      have g1 := f2.2.2.2 y1 e1.2.1 e1.2.2.1.symm (Ne.symm k)
      have g2 := e1.2.2.2 z2 f2.2.1 f2.2.2.1.symm k
      have : T w x1 y1 z2 = -T w x1 z2 y1 := by rw [T_eq, T_eq]; ring
      change 0 < T w x1 z2 y1 at g1
      change 0 < T w x1 y1 z2 at g2
      linarith
    exact this ▸ b2))
  have xy' : x2 ≠ y1 := by rintro rfl; exact lt_asymm a2 (by
    have : z1 = y2 := by
      by_contra k
      have g1 := f1.2.2.2 y2 e2.2.1 e2.2.2.1.symm (Ne.symm k)
      have g2 := e2.2.2.2 z1 f1.2.1 f1.2.2.1.symm k
      have : T w x2 y2 z1 = -T w x2 z1 y2 := by rw [T_eq, T_eq]; ring
      change 0 < T w x2 z1 y2 at g1
      change 0 < T w x2 y2 z1 at g2
      linarith
    exact this ▸ b1)
  -- `z1` and `x2` are on one side of the line `y1 y2`, `x1` and `z2` on the other one
  have r1 : T w y1 y2 z1 < 0 := by
    have : 0 < T w y1 z1 y2 := f1.2.2.2 y2 e2.2.1 n zy.symm
    have k : T w y1 y2 z1 = -T w y1 z1 y2 := by rw [T_eq, T_eq]; ring
    linarith
  have r2 : T w y1 y2 x2 < 0 := by
    have : 0 < T w x2 y2 y1 := e2.2.2.2 y1 e1.2.1 xy'.symm n.symm
    have k : T w y1 y2 x2 = -T w x2 y2 y1 := by rw [T_eq, T_eq]; ring
    linarith
  have l1 : 0 < T w y1 y2 x1 := by
    have : 0 < T w x1 y1 y2 := e1.2.2.2 y2 e2.2.1 xy.symm n
    rwa [T_cyc] at this
  have l2 : 0 < T w y1 y2 z2 := by
    have : 0 < T w y2 z2 y1 := f2.2.2.2 y1 e1.2.1 n.symm zy'.symm
    rwa [T_cyc, T_cyc] at this
  obtain ⟨c, hc, oc, tc, c1, c2⟩ : ∃ c ∈ V, Outer V w c ∧ T w y1 y2 c < 0 ∧ ⟪w, c⟫ < ⟪w, y1⟫ ∧ ⟪w, c⟫ < ⟪w, y2⟫ := by
    rcases le_total ⟪w, z1⟫ ⟪w, x2⟫ with k | k
    · exact ⟨z1, hW f1.2.1, (out f1).2, r1, b1, k.trans_lt a2⟩
    · exact ⟨x2, hW e2.1, (out e2).1, r2, k.trans_lt b1, a2⟩
  obtain ⟨d, hd, od, td, d1, d2⟩ : ∃ d ∈ V, Outer V w d ∧ 0 < T w y1 y2 d ∧ ⟪w, d⟫ < ⟪w, y1⟫ ∧ ⟪w, d⟫ < ⟪w, y2⟫ := by
    rcases le_total ⟪w, x1⟫ ⟪w, z2⟫ with k | k
    · exact ⟨x1, hW e1.1, (out e1).1, l1, a1, k.trans_lt b2⟩
    · exact ⟨z2, hW f2.2.1, (out f2).2, l2, k.trans_lt a1, b2⟩
  exact H y1 (hW e1.2.1) y2 (hW e2.2.1) c hc d hd (out e1).2 (out e2).2 oc od tc td c1 c2 d1 d2

/-! ### Corners in a known order -/

/-- The heights of `a`, `b`, `c`, `d`, in this order around the outline, do not alternate. -/
def Flat (w a b c d : ℝ³) : Prop :=
  ¬ (⟪w, b⟫ < ⟪w, a⟫ ∧ ⟪w, b⟫ < ⟪w, c⟫ ∧ ⟪w, d⟫ < ⟪w, a⟫ ∧ ⟪w, d⟫ < ⟪w, c⟫) ∧ ¬ (⟪w, a⟫ < ⟪w, b⟫ ∧ ⟪w, a⟫ < ⟪w, d⟫ ∧ ⟪w, c⟫ < ⟪w, b⟫ ∧ ⟪w, c⟫ < ⟪w, d⟫)

theorem oneTop_of_order {V : Finset ℝ³} {w : ℝ³} {n : ℕ} (t : Fin n → ℝ³) (cov : ∀ x ∈ V, Outer V w x → ∃ i, x = t i)
    (hT : ∀ i j k, i < j → j < k → Outer V w (t i) → Outer V w (t j) → Outer V w (t k) → 0 ≤ T w (t i) (t j) (t k))
    (hF : ∀ i j k l, i < j → j < k → k < l → Outer V w (t i) → Outer V w (t j) → Outer V w (t k) → Outer V w (t l) → Flat w (t i) (t j) (t k) (t l)) : OneTop V w := by
  intro a ha b hb c hc d hd oa ob oc od t1 t2 h1 h2 h3 h4
  obtain ⟨a, rfl⟩ := cov a ha oa
  obtain ⟨b, rfl⟩ := cov b hb ob
  obtain ⟨c, rfl⟩ := cov c hc oc
  obtain ⟨d, rfl⟩ := cov d hd od
  have zz : ∀ x y, T w x y x = 0 ∧ T w x y y = 0 ∧ T w x x y = 0 := fun x y => ⟨by rw [T_eq]; ring, by rw [T_eq]; ring, by rw [T_eq]; ring⟩
  have ca : c ≠ a := by rintro rfl; exact absurd h1 (lt_irrefl _)
  have cb : c ≠ b := by rintro rfl; exact absurd h2 (lt_irrefl _)
  have da : d ≠ a := by rintro rfl; exact absurd h3 (lt_irrefl _)
  have db : d ≠ b := by rintro rfl; exact absurd h4 (lt_irrefl _)
  have P : ∀ x y z, T w x y z = T w y z x := T_cyc w
  have N : ∀ x y z, T w x y z = -T w y x z := T_swap w
  rcases lt_trichotomy a b with ab | rfl | ab
  · have c1 : a < c := by
      refine lt_of_le_of_ne (not_lt.1 fun k => ?_) ca.symm
      have := hT c a b k ab oc oa ob
      rw [P] at this; linarith
    have c2 : c < b := by
      refine lt_of_le_of_ne (not_lt.1 fun k => ?_) cb
      have := hT a b c ab k oa ob oc
      linarith
    rcases lt_or_gt_of_ne da with k | k
    · exact (hF d a c b k c1 c2 od oa oc ob).2 ⟨h3, h4, h1, h2⟩
    · rcases lt_or_gt_of_ne db with k' | k'
      · have := hT a d b k k' oa od ob
        rw [P, P, N] at this
        linarith
      · exact (hF a c b d c1 c2 k' oa oc ob od).1 ⟨h1, h2, h3, h4⟩
  · rw [(zz _ _).2.2] at t2; exact lt_irrefl _ t2
  · have d1 : b < d := by
      refine lt_of_le_of_ne (not_lt.1 fun k => ?_) db.symm
      have := hT d b a k ab od ob oa
      rw [P, N] at this; linarith
    have d2 : d < a := by
      refine lt_of_le_of_ne (not_lt.1 fun k => ?_) da
      have := hT b a d ab k ob oa od
      rw [N] at this; linarith
    rcases lt_or_gt_of_ne cb with k | k
    · exact (hF c b d a k d1 d2 oc ob od oa).2 ⟨h2, h1, h4, h3⟩
    · rcases lt_or_gt_of_ne ca with k' | k'
      · have := hT b c a k k' ob oc oa
        rw [P, P] at this
        linarith
      · exact (hF b d a c d1 d2 k' ob od oa oc).1 ⟨h4, h3, h2, h1⟩

/-- Five corners, some of which may be strictly inside. -/
theorem oneTop_of_five {V : Finset ℝ³} {w a b c d e : ℝ³} (cov : ∀ x ∈ V, Outer V w x → x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = e)
    (abc : Outer V w b → Outer V w c → 0 ≤ T w a b c) (abd : Outer V w b → Outer V w d → 0 ≤ T w a b d) (abe : Outer V w b → 0 ≤ T w a b e)
    (acd : Outer V w c → Outer V w d → 0 ≤ T w a c d) (ace : Outer V w c → 0 ≤ T w a c e) (ade : Outer V w d → 0 ≤ T w a d e)
    (bcd : Outer V w b → Outer V w c → Outer V w d → 0 ≤ T w b c d) (bce : Outer V w b → Outer V w c → 0 ≤ T w b c e)
    (bde : Outer V w b → Outer V w d → 0 ≤ T w b d e) (cde : Outer V w c → Outer V w d → 0 ≤ T w c d e)
    (f1 : Outer V w b → Outer V w c → Outer V w d → Flat w a b c d) (f2 : Outer V w b → Outer V w c → Flat w a b c e) (f3 : Outer V w b → Outer V w d → Flat w a b d e)
    (f4 : Outer V w c → Outer V w d → Flat w a c d e) (f5 : Outer V w b → Outer V w c → Outer V w d → Flat w b c d e) : OneTop V w := by
  refine oneTop_of_order ![a, b, c, d, e] (fun x hx ox => ?_) (fun i j k ij jk => ?_) fun i j k l ij jk kl => ?_
  · rcases cov x hx ox with h | h | h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  · have : ∀ i j k : Fin 5, i < j → j < k → (i, j, k) ∈ ([(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)] : List (Fin 5 × Fin 5 × Fin 5)) := by decide
    have := this i j k ij jk
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [fun _ h1 h2 => abc h1 h2, fun _ h1 h2 => abd h1 h2, fun _ h1 _ => abe h1, fun _ h1 h2 => acd h1 h2, fun _ h1 _ => ace h1, fun _ h1 _ => ade h1,
      bcd, fun h1 h2 _ => bce h1 h2, fun h1 h2 _ => bde h1 h2, fun h1 h2 _ => cde h1 h2]
  · have : ∀ i j k l : Fin 5, i < j → j < k → k < l → (i, j, k, l) ∈ ([(0,1,2,3),(0,1,2,4),(0,1,3,4),(0,2,3,4),(1,2,3,4)] : List (Fin 5 × Fin 5 × Fin 5 × Fin 5)) := by decide
    have := this i j k l ij jk kl
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    exacts [fun _ => f1, fun _ h1 h2 _ => f2 h1 h2, fun _ h1 h2 _ => f3 h1 h2, fun _ h1 h2 _ => f4 h1 h2, fun h1 h2 h3 _ => f5 h1 h2 h3]

/-! ### Two points next to a side `B P` -/

section Side
variable {V : Finset ℝ³} {w B P Q D E O : ℝ³} {θ : ℝ}

theorem T_left (hO : O = (1 - θ) • B + θ • P) (X : ℝ³) : T w B X O = θ * T w B X P ∧ T w O X P = (1 - θ) * T w B X P := by
  subst hO; constructor <;> simp only [T_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Both points are above `O Q`. The order is `B, Q, E, D, P`. -/
theorem upper (hO : O = (1 - θ) • B + θ • P) (θ0 : 0 < θ) (θ1 : θ < 1) (hB : B ∈ V) (hP : P ∈ V) (hQ : Q ∈ V) (hD : D ∈ V) (hE : E ∈ V)
    (cov : ∀ x ∈ V, Outer V w x → x = B ∨ x = Q ∨ x = E ∨ x = D ∨ x = P) (q : 0 < T w B Q P) (dp : 0 < T w B D P) (ep : 0 < T w B E P)
    (qd : 0 < T w B Q D) (qe : 0 < T w B Q E) (oqe : Outer V w D → Outer V w E → 0 < T w O Q E) (oed : Outer V w D → Outer V w E → 0 < T w O E D)
    (f1 : Outer V w E → Outer V w D → Flat w B Q E D) (f2 : Outer V w E → Flat w B Q E P) (f3 : Outer V w D → Flat w B Q D P)
    (f4 : Outer V w E → Outer V w D → Flat w B E D P) (f5 : Outer V w E → Outer V w D → Flat w Q E D P) : OneTop V w := by
  have c : ∀ {x}, x ∈ V → x ∈ convexHull ℝ (V : Set ℝ³) := fun h => subset_convexHull ℝ _ h
  have cO : O ∈ convexHull ℝ (V : Set ℝ³) := hO ▸ convex_convexHull ℝ _ (c hB) (c hP) (by linarith) θ0.le (by ring)
  have θ1' : 0 < 1 - θ := by linarith
  have P' : ∀ x y z, T w x y z = T w y z x := T_cyc w
  have N' : ∀ x y z, T w x y z = -T w x z y := fun x y z => by rw [T_eq, T_eq]; ring
  have bd : 0 < T w B D O := by rw [(T_left hO D).1]; exact mul_pos θ0 dp
  have be : 0 < T w B E O := by rw [(T_left hO E).1]; exact mul_pos θ0 ep
  have od : 0 < T w O D P := by rw [(T_left hO D).2]; exact mul_pos θ1' dp
  have oe : 0 < T w O E P := by rw [(T_left hO E).2]; exact mul_pos θ1' ep
  have hq : ∀ X, Outer V w X → 0 < T w B Q X → 0 < T w B X P → 0 ≤ T w Q X P := fun X oX h1 h2 => by
    have := oX P (c hP) B (c hB) Q (c hQ) (by rw [P']; exact h2) h1
    rw [N']; linarith
  refine oneTop_of_five cov (fun _ _ => qe.le) (fun _ _ => qd.le) (fun _ => q.le) (fun oE oD => ?_) (fun _ => ep.le) (fun _ => dp.le) (fun _ oE oD => ?_)
    (fun _ oE => hq E oE qe ep) (fun _ oD => hq D oD qd dp) (fun oE oD => ?_) (fun _ => f1) (fun _ => f2) (fun _ => f3) f4 fun _ => f5
  · -- otherwise `E` is in the triangle `B D O`
    have := oE D (c hD) O cO B (c hB) (by rw [P']; exact oed oD oE) (by rw [P']; exact be)
    rw [N']; linarith
  · -- otherwise `E` is in the triangle `O Q D`
    have := oE D (c hD) O cO Q (c hQ) (by rw [P']; exact oed oD oE) (oqe oD oE)
    rw [N']; linarith
  · -- otherwise `D` is in the triangle `O E P`
    have := oD P (c hP) O cO E (c hE) (by rw [P']; exact od) (oed oD oE)
    rw [N']; linarith

/-- `D` is above and `E` is below `O Q`. The order is `B, E, Q, D, P`. -/
theorem middle (hO : O = (1 - θ) • B + θ • P) (θ0 : 0 < θ) (θ1 : θ < 1) (hB : B ∈ V) (hP : P ∈ V) (hQ : Q ∈ V) (hD : D ∈ V) (hE : E ∈ V)
    (cov : ∀ x ∈ V, Outer V w x → x = B ∨ x = E ∨ x = Q ∨ x = D ∨ x = P) (q : 0 < T w B Q P) (dp : 0 < T w B D P) (ep : 0 < T w B E P)
    (qd : 0 < T w B Q D) (eq : 0 < T w E Q P) (oqd : Outer V w D → 0 < T w O Q D) (oeq : Outer V w E → 0 < T w O E Q) (oed : Outer V w D → Outer V w E → 0 < T w O E D)
    (f1 : Outer V w E → Outer V w D → Flat w B E Q D) (f2 : Outer V w E → Flat w B E Q P) (f3 : Outer V w E → Outer V w D → Flat w B E D P)
    (f4 : Outer V w D → Flat w B Q D P) (f5 : Outer V w E → Outer V w D → Flat w E Q D P) : OneTop V w := by
  have c : ∀ {x}, x ∈ V → x ∈ convexHull ℝ (V : Set ℝ³) := fun h => subset_convexHull ℝ _ h
  have cO : O ∈ convexHull ℝ (V : Set ℝ³) := hO ▸ convex_convexHull ℝ _ (c hB) (c hP) (by linarith) θ0.le (by ring)
  have θ1' : 0 < 1 - θ := by linarith
  have P' : ∀ x y z, T w x y z = T w y z x := T_cyc w
  have N' : ∀ x y z, T w x y z = -T w x z y := fun x y z => by rw [T_eq, T_eq]; ring
  have be : 0 < T w B E O := by rw [(T_left hO E).1]; exact mul_pos θ0 ep
  have od : 0 < T w O D P := by rw [(T_left hO D).2]; exact mul_pos θ1' dp
  refine oneTop_of_five cov (fun oE _ => ?_) (fun oE oD => ?_) (fun _ => ep.le) (fun _ _ => qd.le) (fun _ => q.le) (fun _ => dp.le) (fun oE oQ oD => ?_)
    (fun _ _ => eq.le) (fun oE oD => ?_) (fun _ oD => ?_) (fun oE _ => f1 oE) (fun oE _ => f2 oE) f3 (fun _ => f4) fun oE _ => f5 oE
  · -- otherwise `E` is in the triangle `B Q O`
    have := oE Q (c hQ) O cO B (c hB) (by rw [P']; exact oeq oE) (by rw [P']; exact be)
    rw [N']; linarith
  · have := oE D (c hD) O cO B (c hB) (by rw [P']; exact oed oD oE) (by rw [P']; exact be)
    rw [N']; linarith
  · -- otherwise `Q` is in the triangle `O E D`
    have := oQ D (c hD) O cO E (c hE) (by rw [P']; exact oqd oD) (oeq oE)
    rw [N']; linarith
  · have := oD P (c hP) O cO E (c hE) (by rw [P']; exact od) (oed oD oE)
    rw [N']; linarith
  · have := oD P (c hP) O cO Q (c hQ) (by rw [P']; exact od) (oqd oD)
    rw [N']; linarith

end Side

end MinimalityExtra.EdgeMeetsPlane
