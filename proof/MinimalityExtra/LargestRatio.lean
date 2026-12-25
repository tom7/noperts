module

public import MinimalityExtra
public import MinimalityExtra.ParallelFaces
public import MinimalityExtra.TouchingChords

/-!
# Two parallel faces at a largest ratio of the widths

Proof of `TwoParallelFacesAtALargestRatioIsLocallyRupert`. We use the ends `IsEnd` of `MinimalityExtra.ParallelFaces`: `pT`, `pB` are the deepest and the shallowest vertex over
the right end of `F`, `qT`, `qB` over its left end, and `rT`, `rB`, `sT`, `sB` are the same for `G`.

- `of_slope` treats parallel chords that are not perpendicular to the view. They can be on one line.
- `of_turn_tie` is `ParallelFaces.of_turn`, but two ends can have the same depth. After the turn, the one farther to the left is deeper.
- `of_level` treats four ends at one depth which stay on one line after the turn.
- In the main proof, all chords of `F` are perpendicular to the view, and the rest is a comparison of depths.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.LargestRatio

open ParallelFaces TouchingChords

/-- Not all vertices are on one plane perpendicular to the faces. -/
def NotFlat (F G : Finset ℝ³) (n : ℝ³) : Prop :=
  ∀ (m : ℝ³) (c : ℝ), ⟪m, n⟫ = 0 → (∀ x ∈ F ∪ G, ⟪m, x⟫ = c) → m = 0

theorem NotFlat.neg {F G : Finset ℝ³} {n : ℝ³} (h : NotFlat F G n) : NotFlat F G (-n) := fun m c hm =>
  h m c (by rwa [inner_neg_right, neg_eq_zero] at hm)

theorem NotFlat.symm {F G : Finset ℝ³} {n : ℝ³} (h : NotFlat F G n) : NotFlat G F n := fun m c hm hc =>
  h m c hm (by rwa [union_comm])

theorem NotFlat.exists_ne {F G : Finset ℝ³} {n m : ℝ³} (h : NotFlat F G n) (hmn : ⟪m, n⟫ = 0) (hm : m ≠ 0) (c : ℝ) : ∃ x ∈ F ∪ G, ⟪m, x⟫ ≠ c := by
  by_contra! hc
  exact hm (h m c hmn hc)

theorem mirror {H : Finset ℝ³} {n l m T B : ℝ³} (h : IsEnd H m (cross n l) T B) : IsEnd H m (cross (-n) l) B T := by
  have h := h.flip
  have e : -cross n l = cross (-n) l := by ext i; fin_cases i <;> simp [cross] <;> ring
  rwa [e] at h

theorem inner_cross_cross {n l : ℝ³} (hnl : ⟪n, l⟫ = 0) (x : ℝ³) : ⟪cross n (cross n l), x⟫ = -(⟪n, n⟫ * ⟪l, x⟫) := by
  have h : cross n (cross n l) = ⟪n, l⟫ • n - ⟪n, n⟫ • l := by
    rw [real_inner_eq n l, real_inner_eq n n]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  rw [h, hnl, zero_smul, zero_sub, inner_neg_left, real_inner_smul_left]

/-! ### Chords with a slope -/

/-- As `HasChords`, but the chords can touch the line between them. -/
def WeakChords (x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : ℝ) : Prop :=
  ∃ p q r s μ κ c : ℝ, (a₁ ≤ p ∧ p ≤ a₂) ∧ (b₁ ≤ q ∧ q ≤ b₂) ∧ (c₁ ≤ r ∧ r ≤ c₂) ∧ (e₁ ≤ s ∧ s ≤ e₂) ∧
    q < p ∧ s < p ∧ q < r ∧ s < r ∧ c ≤ μ * p + κ * x₁ ∧ c ≤ μ * q + κ * x₂ ∧ μ * r + κ * z₁ ≤ c ∧ μ * s + κ * z₂ ≤ c ∧ (μ ≠ 0 ∨ κ ≠ 0)

theorem weakChords_of_hasChords {x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ : ℝ} (h : HasChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂) :
    WeakChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ := by
  obtain ⟨p, q, r, s, μ, κ, c, hp, hq, hr, hs, h1, h2, h3, h4, k1, k2, k3, k4⟩ := h
  refine ⟨p, q, r, s, μ, κ, c, hp, hq, hr, hs, h1, h2, h3, h4, k1.le, k2.le, k3.le, k4.le, ?_⟩
  by_contra! h
  rw [h.1, h.2] at k1 k3
  linarith

/-- Two parallel chords. -/
theorem weakChords_of_parallel {x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ p q r s : ℝ} (hx : x₂ < x₁) (hz : z₂ < z₁)
    (hp : a₁ ≤ p ∧ p ≤ a₂) (hq : b₁ ≤ q ∧ q ≤ b₂) (hr : c₁ ≤ r ∧ r ≤ c₂) (hs : e₁ ≤ s ∧ s ≤ e₂)
    (h1 : q < p) (h2 : s < r) (hpar : (p - q) * (z₁ - z₂) = (r - s) * (x₁ - x₂)) :
    (c₂ < a₂ ∧ e₁ < b₁) ∨ (a₂ < c₂ ∧ b₁ < e₁) ∨ WeakChords x₁ x₂ z₁ z₂ a₁ a₂ b₁ b₂ c₁ c₂ e₁ e₂ := by
  rcases le_or_gt r q with h3 | h3
  · exact (chords_of_le hx hz hp hq hr hs h1 h2 h3).imp id fun h => Or.inr (weakChords_of_hasChords h)
  rcases le_or_gt p s with h4 | h4
  · exact Or.inr ((chords_of_le hz hx hr hs hp hq h2 h1 h4).imp id fun h => weakChords_of_hasChords h.symm)
  right; right
  rcases le_total ((x₁ - x₂) * q - (p - q) * x₂) ((x₁ - x₂) * s - (p - q) * z₂) with h5 | h5
  · refine ⟨p, q, r, s, -(x₁ - x₂), p - q, -((x₁ - x₂) * s - (p - q) * z₂), hp, hq, hr, hs,
      h1, h4, h3, h2, ?_, ?_, ?_, ?_, Or.inr (sub_pos.2 h1).ne'⟩ <;> linarith
  · refine ⟨p, q, r, s, x₁ - x₂, -(p - q), (x₁ - x₂) * s - (p - q) * z₂, hp, hq, hr, hs,
      h1, h4, h3, h2, ?_, ?_, ?_, ?_, Or.inl (sub_pos.2 hx).ne'⟩ <;> linarith

theorem of_weakChords {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ}
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hflat : NotFlat F G n)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (h : WeakChords ⟪l, pT⟫ ⟪l, qB⟫ ⟪l, rT⟫ ⟪l, sB⟫ ⟪cross n l, pB⟫ ⟪cross n l, pT⟫ ⟪cross n l, qB⟫ ⟪cross n l, qT⟫
      ⟪cross n l, rB⟫ ⟪cross n l, rT⟫ ⟪cross n l, sB⟫ ⟪cross n l, sT⟫) : IsLocallyRupert (F ∪ G) := by
  obtain ⟨yp, yq, yr, ys, μ, κ, c, ⟨p1, p2⟩, ⟨q1, q2⟩, ⟨r1, r2⟩, ⟨s1, s2⟩, k1, k2, k3, k4, m1, m2, m3, m4, m5⟩ := h
  obtain ⟨p, hp', lp, dp⟩ := hp.exists_depth p1 p2
  obtain ⟨q, hq', lq, dq⟩ := hq.exists_depth q1 q2
  obtain ⟨r, hr', lr, dr⟩ := hr.exists_depth r1 r2
  obtain ⟨s, hs', ls, ds⟩ := hs.exists_depth s1 s2
  have eq := hq.eq
  have es := hs.eq
  have bq := hq.le
  have bs := hs.le
  simp only [inner_neg_left, neg_inj, neg_le_neg_iff] at lq ls eq es bq bs
  rw [← eq] at lq bq
  rw [← es] at ls bs
  have im : ∀ x, ⟪μ • cross n l + κ • l, x⟫ = μ * ⟪cross n l, x⟫ + κ * ⟪l, x⟫ := fun x => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  obtain ⟨t, t1, t2⟩ := exists_between (show max yq ys < min yp yr from max_lt (lt_min k1 k3) (lt_min k2 k4))
  rw [max_lt_iff] at t1
  rw [lt_min_iff] at t2
  have hmn : ⟪μ • cross n l + κ • l, n⟫ = 0 := by
    rw [im, real_inner_comm, inner_left_cross, real_inner_comm, hnl]; ring
  have hm : μ • cross n l + κ • l ≠ 0 := by
    intro h0
    have e1 := im (cross n l)
    have e2 := im l
    rw [h0, inner_zero_left, inner_right_cross, mul_zero, add_zero] at e1
    rw [h0, inner_zero_left, real_inner_comm, inner_right_cross, mul_zero, zero_add] at e2
    have hl : l ≠ 0 := by rintro rfl; simp at h1
    have hd : cross n l ≠ 0 := by intro h; rw [h, inner_zero_left] at dp dq; linarith
    rcases m5 with h | h
    · exact mul_ne_zero h (real_inner_self_pos.2 hd).ne' e1.symm
    · exact mul_ne_zero h (real_inner_self_pos.2 hl).ne' e2.symm
  refine touchingChordsIsLocallyRupert F G n l (μ • cross n l + κ • l) p q r s a b c t hab hF hG hnl ?_ ?_
    (endToward_subset _ _ hp') (endToward_subset _ _ hq') (endToward_subset _ _ hr') (endToward_subset _ _ hs')
    ?_ ?_ ?_ ?_ ?_ ?_ hmn ?_ ?_ ?_ ?_ (hflat.exists_ne hmn hm c)
  · rw [lp, lq]; exact h1
  · rw [lr, ls]; exact h2
  · intro x hx; rw [lp, lq]; exact ⟨bq x hx, hp.le x hx⟩
  · intro x hx; rw [lr, ls]; exact ⟨bs x hx, hr.le x hx⟩
  · rw [dp]; exact t2.1
  · rw [dr]; exact t2.2
  · rw [dq]; exact t1.1
  · rw [ds]; exact t1.2
  · rw [im, dp, lp]; exact m1
  · rw [im, dq, lq]; exact m2
  · rw [im, dr, lr]; exact m3
  · rw [im, ds, ls]; exact m4

/-- The case where the steepest chord of `F` rises. -/
theorem of_rise {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hflat : NotFlat F G n)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (k1 : (⟪cross n l, pT⟫ - ⟪cross n l, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) ≤ (⟪cross n l, rT⟫ - ⟪cross n l, sB⟫) * (⟪l, pT⟫ - ⟪l, qB⟫))
    (k2 : (⟪cross n l, rB⟫ - ⟪cross n l, sT⟫) * (⟪l, pT⟫ - ⟪l, qB⟫) ≤ (⟪cross n l, pB⟫ - ⟪cross n l, qT⟫) * (⟪l, rT⟫ - ⟪l, sB⟫))
    (h : ⟪cross n l, qB⟫ < ⟪cross n l, pT⟫) : IsLocallyRupert (F ∪ G) := by
  have w1 := sub_pos.2 h1
  have w2 := sub_pos.2 h2
  have ip := hp.depth _ hp.memB hp.eq
  have iq := hq.depth _ hq.memB hq.eq
  have ir := hr.depth _ hr.memB hr.eq
  have is := hs.depth _ hs.memB hs.eq
  have k3 : (⟪cross n l, pB⟫ - ⟪cross n l, qT⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) ≤ (⟪cross n l, pT⟫ - ⟪cross n l, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) :=
    mul_le_mul_of_nonneg_right (by linarith [ip.2, iq.2]) w2.le
  obtain ⟨r, s, hr', hs', e⟩ := exists_sub ir.2 is.2 ((le_div_iff₀ w1).2 (k2.trans k3)) ((div_le_iff₀ w1).2 k1)
  have hpar : (⟪cross n l, pT⟫ - ⟪cross n l, qB⟫) * (⟪l, rT⟫ - ⟪l, sB⟫) = (r - s) * (⟪l, pT⟫ - ⟪l, qB⟫) := by
    rw [e, div_mul_cancel₀ _ w1.ne']
  have hsr : s < r := by
    have := mul_pos (sub_pos.2 h) w2
    rw [hpar] at this
    exact sub_pos.1 ((mul_pos_iff_of_pos_right w1).1 this)
  rcases weakChords_of_parallel h1 h2 ⟨ip.2, le_rfl⟩ ⟨le_rfl, iq.2⟩ hr' hs' h hsr hpar with h | h | h
  · exact of_turn hV hab hF hG hp hq hr hs h1 h2 h.1 h.2
  · rw [union_comm] at hV ⊢
    exact of_turn hV hab.symm hG hF hr hs hp hq h2 h1 h.1 h.2
  · exact of_weakChords hab hF hG hnl hflat hp hq hr hs h1 h2 h

/-! ### A small turn, with ties -/

/-- As `of_turn`, but the depths of two ends can be equal if the end of `F` is farther to the left. -/
theorem of_turn_tie {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (k1 : ⟪cross n l, rT⟫ < ⟪cross n l, pT⟫ ∨ ⟪cross n l, rT⟫ = ⟪cross n l, pT⟫ ∧ ⟪l, pT⟫ < ⟪l, rT⟫)
    (k2 : ⟪cross n l, sB⟫ < ⟪cross n l, qB⟫ ∨ ⟪cross n l, sB⟫ = ⟪cross n l, qB⟫ ∧ ⟪l, qB⟫ < ⟪l, sB⟫) : IsLocallyRupert (F ∪ G) := by
  have hN : 0 < ⟪n, n⟫ := by
    refine real_inner_self_pos.2 ?_
    rintro rfl
    have h1 := hF _ hp.memT
    have h2 := hG _ hr.memT
    simp only [inner_zero_left] at h1 h2
    exact hab (h1.symm.trans h2)
  set d := cross n l with hd
  have hq' := hq.flip
  have hs' := hs.flip
  -- one end
  have ev : ∀ v w : ℝ³, (⟪d, w⟫ < ⟪d, v⟫ ∨ ⟪d, w⟫ = ⟪d, v⟫ ∧ ⟪l, v⟫ < ⟪l, w⟫) →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ⟪d, w⟫ + ε * -(⟪n, n⟫ * ⟪l, w⟫) < ⟪d, v⟫ + ε * -(⟪n, n⟫ * ⟪l, v⟫) := by
    rintro v w (h | ⟨h, h'⟩)
    · exact eventually_lt h _ _
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have := mul_pos (show (0 : ℝ) < ε from hε) (mul_pos hN (sub_pos.2 h'))
      linarith
  obtain ⟨ε, ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, c1, c2, c3, c4⟩, hε⟩ :=
    (((hp.eventually_le.and (hq'.eventually_le.and (hr.eventually_le.and hs'.eventually_le))).and
      ((hp.eventually_eq.and (hq'.eventually_eq.and (hr.eventually_eq.and hs'.eventually_eq))).and
        ((ev pT rT k1).and ((ev qB sB k2).and ((eventually_lt h1 ⟪d, qB⟫ ⟪d, pT⟫).and (eventually_lt h2 ⟪d, sB⟫ ⟪d, rT⟫)))))).and
      self_mem_nhdsWithin).exists
  simp only [inner_neg_left] at a2 a4 b2 b4
  have il : ∀ x, ⟪l + ε • d, x⟫ = ⟪l, x⟫ + ε * ⟪d, x⟫ := fun x => by rw [inner_add_left, real_inner_smul_left]
  have id : ∀ x, ⟪cross n (l + ε • d), x⟫ = ⟪d, x⟫ + ε * -(⟪n, n⟫ * ⟪l, x⟫) := fun x => by
    rw [inner_cross_turn n l d x ε, ← hd, hd, inner_cross_cross hnl]
  have same : ∀ x T : ℝ³, ⟪l, x⟫ + ε * ⟪d, x⟫ = ⟪l, T⟫ + ε * ⟪d, T⟫ → ⟪d, x⟫ = ⟪d, T⟫ →
      ⟪d, x⟫ + ε * -(⟪n, n⟫ * ⟪l, x⟫) = ⟪d, T⟫ + ε * -(⟪n, n⟫ * ⟪l, T⟫) := by
    intro x T h h'
    rw [h'] at h
    rw [h', add_right_cancel h]
  refine of_deeper (l := l + ε • d) (d := cross n (l + ε • d)) hV hab hF hG (inner_left_cross _ _) (inner_right_cross _ _)
    hp.memT hq.memB hr.memT hs.memB ?_ ?_ ?_ ?_ ?_ ?_
  · rw [il, il]; exact c3
  · rw [il, il]; exact c4
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a2 x hx], a1 x hx⟩
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a4 x hx], a3 x hx⟩
  · intro x hx y hy u v
    rw [il, il] at u v; rw [id, id, same x pT u (b1 x hx u), same y rT v (b3 y hy v)]
    exact c1
  · intro x hx y hy u v
    rw [il, il] at u v
    rw [id, id, same x qB u (neg_injective (b2 x hx (by linarith))), same y sB v (neg_injective (b4 y hy (by linarith)))]
    exact c2

/-- The ends after the turn are at one depth `Y` before it. -/
theorem of_level {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b Y : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hflat : NotFlat F G n)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (yp : ⟪cross n l, pT⟫ = Y) (yq : ⟪cross n l, qB⟫ = Y) (yr : ⟪cross n l, rT⟫ = Y) (ys : ⟪cross n l, sB⟫ = Y) : IsLocallyRupert (F ∪ G) := by
  by_cases u1 : ⟪l, pT⟫ < ⟪l, rT⟫ ∧ ⟪l, qB⟫ < ⟪l, sB⟫
  · exact of_turn_tie hV hab hF hG hnl hp hq hr hs h1 h2 (Or.inr ⟨yr.trans yp.symm, u1.1⟩) (Or.inr ⟨ys.trans yq.symm, u1.2⟩)
  by_cases u2 : ⟪l, rT⟫ < ⟪l, pT⟫ ∧ ⟪l, sB⟫ < ⟪l, qB⟫
  · rw [union_comm] at hV ⊢
    exact of_turn_tie hV hab.symm hG hF hnl hr hs hp hq h2 h1 (Or.inr ⟨yp.trans yr.symm, u2.1⟩) (Or.inr ⟨yq.trans ys.symm, u2.2⟩)
  -- one of the intervals contains the other one
  have o1 : ⟪l, qB⟫ < ⟪l, rT⟫ := by
    by_contra! h
    exact u2 ⟨by linarith, by linarith⟩
  have o2 : ⟪l, sB⟫ < ⟪l, pT⟫ := by
    by_contra! h
    exact u1 ⟨by linarith, by linarith⟩
  obtain ⟨t, t1, t2⟩ := exists_between (show max ⟪l, qB⟫ ⟪l, sB⟫ < min ⟪l, pT⟫ ⟪l, rT⟫ from max_lt (lt_min h1 o1) (lt_min o2 h2))
  rw [max_lt_iff] at t1
  rw [lt_min_iff] at t2
  have hN : 0 < ⟪n, n⟫ := by
    refine real_inner_self_pos.2 ?_
    rintro rfl
    have h1 := hF _ hp.memT
    have h2 := hG _ hr.memT
    simp only [inner_zero_left] at h1 h2
    exact hab (h1.symm.trans h2)
  have hl : l ≠ 0 := by rintro rfl; simp at h1
  have hd0 : cross n l ≠ 0 := by
    rw [← real_inner_self_pos, inner_cross_self, hnl]
    have := mul_pos hN (real_inner_self_pos.2 hl)
    linarith
  have hdn : ⟪cross n l, n⟫ = 0 := by rw [real_inner_comm]; exact inner_left_cross n l
  have hoff := hflat.exists_ne hdn hd0 Y
  set d := cross n l with hd
  obtain ⟨ε, ⟨a1, a2, a3, a4⟩, hε⟩ := ((hp.eventually_le.and (hq.flip.eventually_le.and (hr.eventually_le.and hs.flip.eventually_le))).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε
  simp only [inner_neg_left] at a2 a4
  have il : ∀ x, ⟪l + ε • d, x⟫ = ⟪l, x⟫ + ε * ⟪d, x⟫ := fun x => by rw [inner_add_left, real_inner_smul_left]
  have id : ∀ x, ⟪cross (-n) (l + ε • d), x⟫ = -⟪d, x⟫ + ε * (⟪n, n⟫ * ⟪l, x⟫) := fun x => by
    rw [inner_cross_neg, inner_cross_turn n l d x ε, ← hd, hd, inner_cross_cross hnl]; ring
  have less : ∀ {u v : ℝ}, u < v → ε * (⟪n, n⟫ * u) < ε * (⟪n, n⟫ * v) := fun h => mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h hN) hε
  have hull : ∀ {H : Finset ℝ³} {x : ℝ³}, x ∈ H → x ∈ convexHull ℝ (H : Set ℝ³) := fun hx => subset_convexHull ℝ _ hx
  refine touchingChordsIsLocallyRupert F G (-n) (l + ε • d) d pT qB rT sB (-a) (-b) Y (-Y + ε * (⟪n, n⟫ * t)) (fun h => hab (neg_injective h))
    (fun x hx => by rw [inner_neg_left, hF x hx]) (fun x hx => by rw [inner_neg_left, hG x hx]) ?_ ?_ ?_
    (hull hp.memT) (hull hq.memB) (hull hr.memT) (hull hs.memB) ?_ ?_ ?_ ?_ ?_ ?_ ?_ yp.ge yq.ge yr.le ys.le hoff
  · rw [inner_neg_left, inner_add_right, real_inner_smul_right, hnl, hd, inner_left_cross]; ring
  · rw [il, il, yp, yq]; linarith
  · rw [il, il, yr, ys]; linarith
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a2 x hx], a1 x hx⟩
  · intro x hx; rw [il, il, il]; exact ⟨by linarith [a4 x hx], a3 x hx⟩
  · rw [id, yp]; linarith [less t2.1]
  · rw [id, yr]; linarith [less t2.2]
  · rw [id, yq]; linarith [less t1.1]
  · rw [id, ys]; linarith [less t1.2]
  · rw [inner_neg_right, hdn, neg_zero]

/-! ### All chords of the first face are perpendicular to the view -/

theorem end_depth {F : Finset ℝ³} {l d T B x : ℝ³} {Y : ℝ} (h : IsEnd F l d T B) (hT : ⟪d, T⟫ = Y) (hB : ⟪d, B⟫ = Y) (hx : x ∈ endToward F l) :
    ⟪d, x⟫ = Y :=
  inner_eq_of_mem_convexHull (A := {x | x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫}) (fun y hy => by
    have := h.depth y hy.1 (le_antisymm (h.le y hy.1) (hy.2 T h.memT))
    linarith [this.1, this.2]) hx

theorem end_side {F : Finset ℝ³} {l d T B x : ℝ³} (h : IsEnd F l d T B) (hx : x ∈ endToward F l) : ⟪l, x⟫ = ⟪l, T⟫ :=
  inner_eq_of_mem_convexHull (A := {x | x ∈ F ∧ ∀ v ∈ F, ⟪l, v⟫ ≤ ⟪l, x⟫}) (fun y hy => le_antisymm (h.le y hy.1) (hy.2 T h.memT)) hx

theorem mem_end {F : Finset ℝ³} {l d T B : ℝ³} (h : IsEnd F l d T B) : T ∈ endToward F l ∧ B ∈ endToward F l :=
  ⟨subset_convexHull ℝ _ ⟨h.memT, h.le⟩, subset_convexHull ℝ _ ⟨h.memB, fun x hx => by rw [h.eq]; exact h.le x hx⟩⟩

/-- All points over the ends of `F` have the depth `Y`. -/
theorem of_flat_chords {F G : Finset ℝ³} {n l pT pB qT qB rT rB sT sB : ℝ³} {a b Y : ℝ} (hV : ConvexIndependent ℝ ((↑) : ↥(F ∪ G) → ℝ³))
    (hab : a ≠ b) (hF : ∀ x ∈ F, ⟪n, x⟫ = a) (hG : ∀ x ∈ G, ⟪n, x⟫ = b) (hnl : ⟪n, l⟫ = 0) (hflat : NotFlat F G n)
    (hp : IsEnd F l (cross n l) pT pB) (hq : IsEnd F (-l) (cross n l) qT qB)
    (hr : IsEnd G l (cross n l) rT rB) (hs : IsEnd G (-l) (cross n l) sT sB)
    (h1 : ⟪l, qB⟫ < ⟪l, pT⟫) (h2 : ⟪l, sB⟫ < ⟪l, rT⟫)
    (y1 : ⟪cross n l, pT⟫ = Y) (y2 : ⟪cross n l, pB⟫ = Y) (y3 : ⟪cross n l, qT⟫ = Y) (y4 : ⟪cross n l, qB⟫ = Y)
    (k1 : ⟪cross n l, sB⟫ ≤ ⟪cross n l, rT⟫) (k2 : ⟪cross n l, rB⟫ ≤ ⟪cross n l, sT⟫) (hlev : ¬ IsLevelPosition F G n l) :
    IsLocallyRupert (F ∪ G) := by
  have ir := (hr.depth _ hr.memB hr.eq).2
  have is := (hs.depth _ hs.memB hs.eq).2
  have ep := hp.eq
  have er := hr.eq
  have eq := hq.eq
  have es := hs.eq
  simp only [inner_neg_left, neg_inj] at eq es
  have h1' : ⟪l, qT⟫ < ⟪l, pB⟫ := by rw [ep, ← eq]; exact h1
  have h2' : ⟪l, sT⟫ < ⟪l, rB⟫ := by rw [er, ← es]; exact h2
  have hF' : ∀ x ∈ F, ⟪-n, x⟫ = -a := fun x hx => by rw [inner_neg_left, hF x hx]
  have hG' : ∀ x ∈ G, ⟪-n, x⟫ = -b := fun x hx => by rw [inner_neg_left, hG x hx]
  have hab' : -a ≠ -b := fun h => hab (neg_injective h)
  have hnl' : ⟪-n, l⟫ = 0 := by rw [inner_neg_left, hnl, neg_zero]
  have hV' : ConvexIndependent ℝ ((↑) : ↥(G ∪ F) → ℝ³) := by rwa [union_comm] at hV
  -- the four cases where one face is deeper at both ends after a turn
  have F1 : (⟪cross n l, rT⟫ < Y ∨ ⟪cross n l, rT⟫ = Y ∧ ⟪l, pT⟫ < ⟪l, rT⟫) → (⟪cross n l, sB⟫ < Y ∨ ⟪cross n l, sB⟫ = Y ∧ ⟪l, qB⟫ < ⟪l, sB⟫) →
      IsLocallyRupert (F ∪ G) := fun u v =>
    of_turn_tie hV hab hF hG hnl hp hq hr hs h1 h2 (by rwa [y1]) (by rwa [y4])
  have G1 : (Y < ⟪cross n l, rT⟫ ∨ Y = ⟪cross n l, rT⟫ ∧ ⟪l, rT⟫ < ⟪l, pT⟫) → (Y < ⟪cross n l, sB⟫ ∨ Y = ⟪cross n l, sB⟫ ∧ ⟪l, sB⟫ < ⟪l, qB⟫) →
      IsLocallyRupert (F ∪ G) := fun u v => by
    rw [union_comm]
    exact of_turn_tie hV' hab.symm hG hF hnl hr hs hp hq h2 h1 (by rwa [y1]) (by rwa [y4])
  have F2 : (Y < ⟪cross n l, rB⟫ ∨ Y = ⟪cross n l, rB⟫ ∧ ⟪l, pT⟫ < ⟪l, rT⟫) → (Y < ⟪cross n l, sT⟫ ∨ Y = ⟪cross n l, sT⟫ ∧ ⟪l, qB⟫ < ⟪l, sB⟫) →
      IsLocallyRupert (F ∪ G) := fun u v =>
    of_turn_tie hV hab' hF' hG' hnl' (mirror hp) (mirror hq) (mirror hr) (mirror hs) h1' h2'
      (by rw [inner_cross_neg, inner_cross_neg, y2, neg_lt_neg_iff, neg_inj, ep, er]; exact u.imp id fun h => ⟨h.1.symm, h.2⟩)
      (by rw [inner_cross_neg, inner_cross_neg, y3, neg_lt_neg_iff, neg_inj, ← eq, ← es]; exact v.imp id fun h => ⟨h.1.symm, h.2⟩)
  have G2 : (⟪cross n l, rB⟫ < Y ∨ ⟪cross n l, rB⟫ = Y ∧ ⟪l, rT⟫ < ⟪l, pT⟫) → (⟪cross n l, sT⟫ < Y ∨ ⟪cross n l, sT⟫ = Y ∧ ⟪l, sB⟫ < ⟪l, qB⟫) →
      IsLocallyRupert (F ∪ G) := fun u v => by
    rw [union_comm]
    exact of_turn_tie hV' hab'.symm hG' hF' hnl' (mirror hr) (mirror hs) (mirror hp) (mirror hq) h2' h1'
      (by rw [inner_cross_neg, inner_cross_neg, y2, neg_lt_neg_iff, neg_inj, ep, er]; exact u.imp id fun h => ⟨h.1.symm, h.2⟩)
      (by rw [inner_cross_neg, inner_cross_neg, y3, neg_lt_neg_iff, neg_inj, ← eq, ← es]; exact v.imp id fun h => ⟨h.1.symm, h.2⟩)
  -- the depth `Y` is in the range of both ends of `G`
  rcases lt_or_ge ⟪cross n l, rT⟫ Y with u1 | u1
  · exact F1 (Or.inl u1) (Or.inl (by linarith))
  rcases lt_or_ge Y ⟪cross n l, rB⟫ with u2 | u2
  · exact F2 (Or.inl u2) (Or.inl (by linarith))
  rcases lt_or_ge Y ⟪cross n l, sB⟫ with u3 | u3
  · exact G1 (Or.inl (by linarith)) (Or.inl u3)
  rcases lt_or_ge ⟪cross n l, sT⟫ Y with u4 | u4
  · exact G2 (Or.inl (by linarith)) (Or.inl u4)
  -- `G` has a chord that rises, and one that falls
  rcases k1.eq_or_lt with v1 | v1
  · exact of_level hV hab hF hG hnl hflat hp hq hr hs h1 h2 y1 y4 (by linarith) (by linarith)
  rcases k2.eq_or_lt with v2 | v2
  · refine of_level (Y := -Y) hV hab' hF' hG' hnl' hflat.neg (mirror hp) (mirror hq) (mirror hr) (mirror hs) h1' h2' ?_ ?_ ?_ ?_ <;>
      rw [inner_cross_neg] <;> linarith
  -- the right end
  by_cases w1 : (⟪cross n l, rB⟫ < Y ∧ Y < ⟪cross n l, rT⟫) ∨ ⟪l, rT⟫ ≤ ⟪l, pT⟫
  swap
  · push Not at w1
    rcases u2.lt_or_eq with x | x
    · have e : ⟪cross n l, rT⟫ = Y := le_antisymm (w1.1 x) u1
      exact F1 (Or.inr ⟨e, w1.2⟩) (Or.inl (by linarith))
    · exact F2 (Or.inr ⟨x.symm, w1.2⟩) (Or.inl (by linarith))
  -- the left end
  by_cases w2 : (⟪cross n l, sB⟫ < Y ∧ Y < ⟪cross n l, sT⟫) ∨ ⟪l, qB⟫ ≤ ⟪l, sB⟫
  swap
  · push Not at w2
    rcases u3.lt_or_eq with x | x
    · have e : ⟪cross n l, sT⟫ = Y := le_antisymm (w2.1 x) u4
      exact G2 (Or.inl (by linarith)) (Or.inr ⟨e, w2.2⟩)
    · exact G1 (Or.inl (by linarith)) (Or.inr ⟨x.symm, w2.2⟩)
  obtain ⟨r, hr', lr, dr⟩ := hr.exists_depth u2 u1
  obtain ⟨s, hs', ls, ds⟩ := hs.exists_depth u3 u4
  simp only [inner_neg_left, neg_inj] at ls
  refine absurd ⟨Y, fun x hx => end_depth hp y1 y2 hx, fun x hx => end_depth hq y3 y4 hx, ⟨rT, (mem_end hr).1, sB, (mem_end hs).2, v1⟩,
    ⟨rB, (mem_end hr).2, sT, (mem_end hs).1, v2⟩, ⟨r, hr', dr, w1.imp (fun h => ⟨rB, (mem_end hr).2, rT, (mem_end hr).1, h.1, h.2⟩) fun h p hp' => ?_⟩,
    ⟨s, hs', ds, w2.imp (fun h => ⟨sB, (mem_end hs).2, sT, (mem_end hs).1, h.1, h.2⟩) fun h q hq' => ?_⟩⟩ hlev
  · rw [lr, end_side hp hp']; exact h
  · have := end_side hq hq'
    simp only [inner_neg_left, neg_inj] at this
    rw [ls, this, ← es, ← eq]; exact h

theorem _root_.MinimalityExtra.twoParallelFacesAtALargestRatioIsLocallyRupert : TwoParallelFacesAtALargestRatioIsLocallyRupert := by
  intro F G n l a b hV hab hF hG hnl wF wG hflat hloc hlev
  have hflat : NotFlat F G n := hflat
  obtain ⟨pT, pB, hp⟩ := exists_isEnd (nonempty_of_width wF) l (cross n l)
  obtain ⟨qT, qB, hq⟩ := exists_isEnd (nonempty_of_width wF) (-l) (cross n l)
  obtain ⟨rT, rB, hr⟩ := exists_isEnd (nonempty_of_width wG) l (cross n l)
  obtain ⟨sT, sB, hs⟩ := exists_isEnd (nonempty_of_width wG) (-l) (cross n l)
  rw [hp.width hq] at wF
  rw [hr.width hs] at wG
  have h1 := sub_pos.1 wF
  have h2 := sub_pos.1 wG
  have ep := hp.eq
  have er := hr.eq
  have eq := hq.eq
  have es := hs.eq
  simp only [inner_neg_left, neg_inj] at eq es
  have k1 := slope_le (inner_left_cross n l) hnl hp hq hr hs h2 hloc
  have k2 := slope_le (d := -cross n l) (by rw [inner_neg_right, inner_left_cross, neg_zero]) hnl hp.flip hq.flip hr.flip hs.flip
    (by rw [er, ← es]; exact h2) hloc
  simp only [inner_neg_left, ep, er, ← eq, ← es] at k2
  rcases lt_or_ge ⟪cross n l, qB⟫ ⟪cross n l, pT⟫ with h | h
  · exact of_rise hV hab hF hG hnl hflat hp hq hr hs h1 h2 k1 (by linarith) h
  rcases lt_or_ge ⟪cross n l, pB⟫ ⟪cross n l, qT⟫ with h' | h'
  · -- the mirror image: change the sign of the normal
    refine of_rise (n := -n) (l := l) (a := -a) (b := -b) hV (fun h => hab (neg_injective h)) (fun x hx => by rw [inner_neg_left, hF x hx])
      (fun x hx => by rw [inner_neg_left, hG x hx]) (by rw [inner_neg_left, hnl, neg_zero]) hflat.neg (mirror hp) (mirror hq) (mirror hr) (mirror hs) ?_ ?_ ?_ ?_ ?_
    · rw [ep, ← eq]; exact h1
    · rw [er, ← es]; exact h2
    · simp only [inner_cross_neg, ep, er, ← eq, ← es]; linarith
    · simp only [inner_cross_neg, ep, er, ← eq, ← es]; linarith
    · simp only [inner_cross_neg]; linarith
  -- both ends of `F` are at one depth
  have ip := (hp.depth _ hp.memB hp.eq).2
  have iq := (hq.depth _ hq.memB hq.eq).2
  have e1 : ⟪cross n l, pB⟫ = ⟪cross n l, pT⟫ := by linarith
  have e2 : ⟪cross n l, qB⟫ = ⟪cross n l, pT⟫ := by linarith
  have e3 : ⟪cross n l, qT⟫ = ⟪cross n l, pT⟫ := by linarith
  rw [e2, sub_self, zero_mul] at k1
  rw [e1, e3] at k2
  exact of_flat_chords hV hab hF hG hnl hflat hp hq hr hs h1 h2 rfl e1 e3 e2 (sub_nonneg.1 (nonneg_of_mul_nonneg_left k1 wF))
    (sub_nonneg.1 (nonneg_of_mul_nonneg_left (b := ⟪l, pT⟫ - ⟪l, qB⟫) (by linarith) wF)) hlev

/-- The new theorem contains the old one. -/
theorem withLargestRatio_of_atALargestRatio (h : TwoParallelFacesAtALargestRatioIsLocallyRupert) : TwoParallelFacesWithLargestRatioIsLocallyRupert := by
  intro F G n l a b hV hab hF hG hnl wF wG hloc hno
  obtain ⟨pT, pB, hp⟩ := exists_isEnd (nonempty_of_width wF) l (cross n l)
  obtain ⟨qT, qB, hq⟩ := exists_isEnd (nonempty_of_width wF) (-l) (cross n l)
  obtain ⟨rT, rB, hr⟩ := exists_isEnd (nonempty_of_width wG) l (cross n l)
  obtain ⟨sT, sB, hs⟩ := exists_isEnd (nonempty_of_width wG) (-l) (cross n l)
  refine h F G n l a b hV hab hF hG hnl wF wG (fun m c hm hc => ?_) hloc ?_
  · by_contra h0
    exact hno ⟨m, c, h0, hm, ⟨pT, (mem_end hp).1, hc _ (mem_union_left _ hp.memT)⟩, ⟨qT, (mem_end hq).1, hc _ (mem_union_left _ hq.memT)⟩,
      ⟨rT, (mem_end hr).1, hc _ (mem_union_right _ hr.memT)⟩, ⟨sT, (mem_end hs).1, hc _ (mem_union_right _ hs.memT)⟩⟩
  · rintro ⟨c, c1, c2, ⟨r', -, s', -, c3⟩, -, ⟨r, hr', c4, -⟩, s, hs', c5, -⟩
    refine hno ⟨cross n l, c, fun h0 => ?_, by rw [real_inner_comm]; exact inner_left_cross n l, ⟨pT, (mem_end hp).1, c1 _ (mem_end hp).1⟩,
      ⟨qT, (mem_end hq).1, c2 _ (mem_end hq).1⟩, ⟨r, hr', c4⟩, ⟨s, hs', c5⟩⟩
    rw [h0, inner_zero_left, inner_zero_left] at c3
    exact lt_irrefl _ c3

end MinimalityExtra.LargestRatio

end
