module

public import MinimalityExtra.EdgeShadow

/-!
# A view along a line through two vertices

`fan_of_edgeView`: Look along the line through two vertices `m` and `m'`, and tilt the view a little so that `m'` goes inside the shadow. Let `t` be a corner of the shadow.
If the solid has no inward motion, then three vertices `x`, `y`, `z` of the outline follow each other around `t`, and `y` and `t` are both at least as high
as `x` and `z`, or both at most as high. Everything is said at the view itself, with weak inequalities.

Why: The outline of a nearby view in general position has a second peak. Together with the highest corner and `t` it gives the three vertices (`fan_of_generic`).
-/

@[expose] public section

namespace Minimality.EdgeViewFan

open scoped RealInnerProductSpace
open Minimality Minimality.EdgeShadow

variable {V : Finset ℝ³} {w u v m m' t c d : ℝ³}

/-! ## A view in general position -/

/-- A vertex of the outline. -/
def OnRim (V : Finset ℝ³) (w x : ℝ³) : Prop := ∃ y, RimEdge V w x y

/-- A point inside a triangle is not on the outline. -/
theorem not_inside {x a b e : ℝ³} (ha : a ∈ V) (hb : b ∈ V) (he : e ∈ V) (h1 : 0 < det3 (b - a) (x - a) w)
    (h2 : 0 < det3 (e - b) (x - b) w) (h3 : 0 < det3 (a - e) (x - e) w) : ¬ OnRim V w x := by
  rintro ⟨y, hx, hy, hne, hl⟩
  have z : ∀ p q : ℝ³, det3 p 0 q = 0 ∧ det3 p p q = 0 := fun p q => by
    simp only [det3_expand, PiLp.zero_apply]; constructor <;> ring
  have nn : ∀ p ∈ V, 0 ≤ det3 (y - x) (p - x) w := fun p hp => by
    by_cases e1 : p = x
    · rw [e1, sub_self, (z _ _).1]
    · by_cases e2 : p = y
      · rw [e2, (z _ _).2]
      · exact (hl p hp e1 e2).le
  have key : det3 (e - b) (x - b) w * det3 (y - x) (a - x) w + det3 (a - e) (x - e) w * det3 (y - x) (b - x) w +
      det3 (b - a) (x - a) w * det3 (y - x) (e - x) w = 0 := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  have k1 := mul_nonneg h2.le (nn a ha)
  have k2 := mul_nonneg h3.le (nn b hb)
  have k3 := mul_nonneg h1.le (nn e he)
  have col : ∀ p ∈ V, det3 (y - x) (p - x) w = 0 → p = x ∨ p = y := fun p hp h => by
    by_contra hc
    push Not at hc
    exact (hl p hp hc.1 hc.2).ne' h
  have za := col a ha ((mul_eq_zero.1 (by linarith : det3 (e - b) (x - b) w * det3 (y - x) (a - x) w = 0)).resolve_left h2.ne')
  have zb := col b hb ((mul_eq_zero.1 (by linarith : det3 (a - e) (x - e) w * det3 (y - x) (b - x) w = 0)).resolve_left h3.ne')
  have ze := col e he ((mul_eq_zero.1 (by linarith : det3 (b - a) (x - a) w * det3 (y - x) (e - x) w = 0)).resolve_left h1.ne')
  have zz : ∀ p q r : ℝ³, det3 (p - q) (r - r) w = 0 ∧ det3 (p - p) (r - q) w = 0 ∧ det3 (p - q) (p - q) w = 0 := fun p q r => by
    simp only [det3_expand, PiLp.sub_apply]; refine ⟨?_, ?_, ?_⟩ <;> ring
  rcases za with rfl | rfl
  · rw [(zz _ _ _).1] at h1; exact lt_irrefl _ h1
  · rcases zb with rfl | rfl
    · rw [(zz _ _ _).1] at h2; exact lt_irrefl _ h2
    · simp [det3_expand] at h1

/-- A corner that is seen strictly on one side of a line through it is on the outline. -/
theorem onRim_of_side (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (ht : t ∈ V) (hne : (V.erase t).Nonempty) (hd : ∀ z ∈ V, z ≠ t → 0 < det3 d (z - t) w) : OnRim V w t := by
  classical
  obtain ⟨k, hk⟩ := hne
  have hD := hd k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  obtain ⟨a, ha, hmin⟩ := (V.erase t).exists_min_image (fun z => det3 (k - t) (z - t) w / det3 d (z - t) w) ⟨k, hk⟩
  have haV := Finset.mem_of_mem_erase ha
  have hat := Finset.ne_of_mem_erase ha
  refine ⟨a, ht, haV, hat.symm, fun b hb hbt hba => ?_⟩
  have h := hmin b (Finset.mem_erase.2 ⟨hbt, hb⟩)
  rw [div_le_div_iff₀ (hd a haV hat) (hd b hb hbt)] at h
  have e : det3 (a - t) (b - t) w * det3 d (k - t) w =
      det3 d (a - t) w * det3 (k - t) (b - t) w - det3 d (b - t) w * det3 (k - t) (a - t) w := by
    simp only [det3_expand]; ring
  have : 0 ≤ det3 (a - t) (b - t) w := by
    refine nonneg_of_mul_nonneg_left ?_ hD
    rw [e]; linarith
  exact this.lt_of_ne (hgen t ht a haV b hb hat.symm hbt.symm hba.symm).symm

/-- **Three vertices around a corner**, at a view in general position. -/
theorem fan_of_generic (hw : w ≠ 0)
    (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (hdep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫) (ht : OnRim V w t) (h3 : ∃ r ∈ V, r ≠ t ∧ ∀ y, RimEdge V w t y → r ≠ y)
    (hN : ¬ HasInwardMotion V) :
    ∃ x y z, OnRim V w x ∧ OnRim V w y ∧ OnRim V w z ∧ x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      0 < det3 (x - t) (y - t) w ∧ 0 < det3 (y - t) (z - t) w ∧ 0 < det3 (x - t) (z - t) w ∧ 0 < det3 (y - x) (z - x) w ∧
      ((⟪x, w⟫ < ⟪y, w⟫ ∧ ⟪x, w⟫ < ⟪t, w⟫ ∧ ⟪z, w⟫ < ⟪y, w⟫ ∧ ⟪z, w⟫ < ⟪t, w⟫) ∨
        (⟪y, w⟫ < ⟪x, w⟫ ∧ ⟪t, w⟫ < ⟪x, w⟫ ∧ ⟪y, w⟫ < ⟪z, w⟫ ∧ ⟪t, w⟫ < ⟪z, w⟫)) := by
  classical
  have sh : ∀ x y z : ℝ³, det3 (y - x) (z - x) w = det3 (z - y) (x - y) w := fun x y z => det3_shift x y z w
  have sw : ∀ x y z : ℝ³, det3 (y - x) (z - x) w = -det3 (z - x) (y - x) w := fun x y z => det3_swap _ _ _
  have mem : ∀ {x}, OnRim V w x → x ∈ V := fun ⟨_, h⟩ => h.1
  -- the highest vertex of the outline
  obtain ⟨p, hp, hmax⟩ := (V.filter (OnRim V w)).exists_max_image (fun x => ⟪x, w⟫) ⟨t, Finset.mem_filter.2 ⟨mem ht, ht⟩⟩
  have hpR := (Finset.mem_filter.1 hp).2
  have hpV := mem hpR
  have top : ∀ {x}, OnRim V w x → x ≠ p → ⟪x, w⟫ < ⟪p, w⟫ := fun {x} h hne =>
    (hmax x (Finset.mem_filter.2 ⟨mem h, h⟩)).lt_of_ne (hdep _ (mem h) _ hpV hne)
  -- a second peak
  obtain ⟨x, y, z, e1, e2, hyp, hx, hz⟩ : ∃ x y z, RimEdge V w x y ∧ RimEdge V w y z ∧ y ≠ p ∧ ⟪x, w⟫ < ⟪y, w⟫ ∧ ⟪z, w⟫ < ⟪y, w⟫ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq⟩ := ht
    obtain ⟨r, hr, hrt, hrq⟩ := h3
    refine hN (hasInwardMotion_of_localPeaks (top := p) (r := r) (Or.inl rfl) hw hgen (by rwa [one_smul]) hr hrt (hrq q hq)
      fun x y z h1 h2 h3 => ?_)
    rw [one_smul] at h1 h2
    by_contra hc
    push Not at hc
    have a := hcon x y z h1 h2 h3 (hc.1.lt_of_ne (hdep _ h1.1 _ h1.2.1 h1.2.2.1))
    exact absurd (hc.2.lt_of_ne (hdep _ h2.2.1 _ h2.1 h2.2.2.1.symm)) (not_lt.2 a)
  have Rx : OnRim V w x := ⟨y, e1⟩
  have Ry : OnRim V w y := ⟨z, e2⟩
  have Rz : OnRim V w z := e2.exists_next hgen
  have hyp' := top Ry hyp
  have xp : x ≠ p := fun h => by rw [h] at hx; exact lt_asymm hx hyp'
  have zp : z ≠ p := fun h => by rw [h] at hz; exact lt_asymm hz hyp'
  have xy := e1.2.2.1
  have yz := e2.2.2.1
  have xz : x ≠ z := by
    rintro rfl
    have a1 := e1.2.2.2 p hpV xp.symm hyp.symm
    have a2 := e2.2.2.2 p hpV hyp.symm xp.symm
    rw [det3_reverse] at a1; linarith
  -- three points of the outline with the corner on the same side of two sides
  have third : ∀ a b e f, OnRim V w f → a ∈ V → b ∈ V → e ∈ V → a ≠ e → a ≠ f → e ≠ f → f ∈ V → 0 < det3 (b - a) (f - a) w →
      0 < det3 (e - b) (f - b) w → 0 < det3 (a - f) (e - f) w := by
    intro a b e f hf ha hb he h1 h2 h3 hfV g1 g2
    rcases (hgen f hfV a ha e he h2.symm h3.symm h1).lt_or_gt with h | h
    · refine absurd hf (not_inside ha hb he g1 g2 ?_)
      rw [← sh f e a, sw]; linarith
    · exact h
  by_cases hyt : y = t
  · subst hyt
    refine ⟨z, p, x, Rz, hpR, Rx, yz.symm, hyp.symm, xy, zp, xp.symm, xz.symm, e2.2.2.2 p hpV hyp.symm zp.symm, ?_,
      e2.2.2.2 x e1.1 xy xz, ?_, Or.inl ⟨hz.trans hyp', hz, hx.trans hyp', hx⟩⟩
    · rw [← sh x y p]; exact e1.2.2.2 p hpV xp.symm hyp.symm
    · have a := third x y z p hpR e1.1 e1.2.1 e2.2.1 xz xp zp hpV (e1.2.2.2 p hpV xp.symm hyp.symm) (e2.2.2.2 p hpV hyp.symm zp.symm)
      rw [sh z p x]; exact a
  rcases (hdep t (mem ht) y e2.1 (Ne.symm hyt)).lt_or_gt with hty | hty
  · -- the corner is lower than the second peak
    have pt : p ≠ t := fun h => by rw [h] at hyp'; exact lt_asymm hty hyp'
    rcases (hgen t (mem ht) y e2.1 p hpV (Ne.symm hyt) pt.symm hyp).lt_or_gt with h | h
    · have h' : 0 < det3 (p - t) (y - t) w := by rw [det3_swap]; linarith
      have xt : x ≠ t := by
        rintro rfl
        have := e1.2.2.2 p hpV xp.symm hyp.symm
        linarith
      have a1 := e1.2.2.2 p hpV xp.symm hyp.symm
      have a2 := e1.2.2.2 t (mem ht) (Ne.symm xt) (Ne.symm hyt)
      have px : 0 < det3 (p - t) (x - t) w := by
        rcases (hgen t (mem ht) p hpV x e1.1 pt.symm xt.symm xp.symm).lt_or_gt with g | g
        · refine absurd hpR (not_inside (mem ht) e1.1 e1.2.1 ?_ a1 ?_)
          · rw [det3_swap]; linarith
          · rw [← sh p y t, ← sh t p y]; exact h'
        · exact g
      exact ⟨p, x, y, hpR, Rx, Ry, pt, xt, hyt, xp.symm, xy, hyp.symm, px, by rwa [← sh t x y] at a2 , h', by rwa [sh p x y],
        Or.inr ⟨hx.trans hyp', hty.trans hyp', hx, hty⟩⟩
    · have zt : z ≠ t := by
        rintro rfl
        have := e2.2.2.2 p hpV hyp.symm zp.symm
        rw [sh] at this; rw [det3_swap] at this; linarith
      have a1 := e2.2.2.2 p hpV hyp.symm zp.symm
      have a2 := e2.2.2.2 t (mem ht) (Ne.symm hyt) (Ne.symm zt)
      have zpp : 0 < det3 (z - t) (p - t) w := by
        rcases (hgen t (mem ht) z e2.2.1 p hpV zt.symm pt.symm zp).lt_or_gt with g | g
        · refine absurd hpR (not_inside (mem ht) e2.1 e2.2.1 h a1 ?_)
          rw [← sh p z t, ← sh t p z, det3_swap]; linarith
        · exact g
      exact ⟨y, z, p, Ry, Rz, hpR, hyt, zt, pt, yz, zp, hyp, by rwa [sh t y z], zpp, h, a1,
        Or.inr ⟨hz, hty, hz.trans hyp', hty.trans hyp'⟩⟩
  · have xt : x ≠ t := fun h => by rw [h] at hx; exact lt_asymm hx hty
    have zt : z ≠ t := fun h => by rw [h] at hz; exact lt_asymm hz hty
    have a1 := e1.2.2.2 t (mem ht) (Ne.symm xt) (Ne.symm hyt)
    have a2 := e2.2.2.2 t (mem ht) (Ne.symm hyt) (Ne.symm zt)
    exact ⟨x, y, z, Rx, Ry, Rz, xt, hyt, zt, xy, yz, xz, by rwa [sh t x y], by rwa [sh t y z],
      third x y z t ht e1.1 e1.2.1 e2.2.1 xz xt zt (mem ht) a1 a2, e1.2.2.2 z e2.2.1 xz.symm yz.symm,
      Or.inl ⟨hx, hx.trans hty, hz, hz.trans hty⟩⟩

/-! ## The limit view -/

/-- A point strictly inside the shadow at `u`: no line through it has all vertices on one side. -/
def Inner (V : Finset ℝ³) (u c : ℝ³) : Prop := ∀ y, (∀ z ∈ V, 0 ≤ det3 y (z - c) u) → cross y u = 0

/-- `x` is a vertex on the boundary of the shadow at `u`, and so is another vertex, not `m'`. All other points are on one side of them (weakly). -/
def Weak (V : Finset ℝ³) (u m' x : ℝ³) : Prop := ∃ y ∈ V, y ≠ x ∧ y ≠ m' ∧ ∀ z ∈ V, 0 ≤ det3 (y - x) (z - x) u

/-- `a` is at most as high as `b` at the view `u`; if they have the same height, this is so after a small tilt toward `v`. -/
def Le2 (u v a b : ℝ³) : Prop := ⟪a, u⟫ < ⟪b, u⟫ ∨ ⟪a, u⟫ = ⟪b, u⟫ ∧ ⟪a, v⟫ ≤ ⟪b, v⟫

theorem Le2.le {a b : ℝ³} (h : Le2 u v a b) : ⟪a, u⟫ ≤ ⟪b, u⟫ := h.elim le_of_lt fun h => h.1.le

theorem det3_eq (a b w : ℝ³) : det3 a b w = ⟪cross a b, w⟫ := rfl

theorem cross_symm' {a b : ℝ³} (h : cross a b = 0) (x : ℝ³) : det3 a x b = 0 := by
  have : det3 a x b = -⟪cross a b, x⟫ := by rw [← det3_eq]; simp only [det3_expand]; ring
  rw [this, h, inner_zero_left, neg_zero]

/-- **Three vertices around a corner, for a view along a line through two vertices.** The view `u` goes along the line `m m'`, and the tilt moves
`m'` toward the inner point `c`. The point `t` is a corner of the shadow (`d`; it may be `m`). -/
theorem fan_of_edgeView {s : ℝ}
    (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (h4 : 3 < V.card) (hm : m ∈ V) (hm' : m' ∈ V) (hmm : m ≠ m') (hs : m' - m = s • u)
    (hc : Inner V u c) (hcm : cross (m - c) u ≠ 0) (ht : t ∈ V) (htm : t ≠ m')
    (hd : ∀ z ∈ V, z ≠ t → 0 < det3 d (z - t) u ∨ t = m ∧ z = m') (hN : ¬ HasInwardMotion V) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      Weak V u m' x ∧ Weak V u m' y ∧ Weak V u m' z ∧
      0 ≤ det3 (x - t) (y - t) u ∧ 0 ≤ det3 (y - t) (z - t) u ∧ 0 ≤ det3 (x - t) (z - t) u ∧ 0 ≤ det3 (y - x) (z - x) u ∧
      ((Le2 u (-s • (c - m)) x y ∧ Le2 u (-s • (c - m)) x t ∧ Le2 u (-s • (c - m)) z y ∧ Le2 u (-s • (c - m)) z t) ∨
        (Le2 u (-s • (c - m)) y x ∧ Le2 u (-s • (c - m)) t x ∧ Le2 u (-s • (c - m)) y z ∧ Le2 u (-s • (c - m)) t z)) := by
  classical
  set v := -s • (c - m) with hv
  have s0 : s ≠ 0 := fun h => hmm (by rw [h, zero_smul, sub_eq_zero] at hs; exact hs.symm)
  have m'e : m' = m + s • u := by rw [← hs]; abel
  have u0 : u ≠ 0 := fun h => hcm (by rw [h]; ext i; fin_cases i <;> simp [cross])
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun q => cross (q.2.1 - q.1) (q.2.2 - q.1)) ∪ ((V ×ˢ V).image fun q => q.2 - q.1) ∪
    (V.image fun z => cross d (z - t))
  obtain ⟨w, hw, hw0⟩ := exists_generic_view M u v
  have M1 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, cross (y - x) (z - x) ∈ M := fun x hx y hy z hz => by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(x, y, z), ?_, rfl⟩)); simp [hx, hy, hz]
  have M2 : ∀ x ∈ V, ∀ y ∈ V, y - x ∈ M := fun x hx y hy => by
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(x, y), ?_, rfl⟩)); simp [hx, hy]
  have M3 : ∀ z ∈ V, cross d (z - t) ∈ M := fun z hz => Finset.mem_union_right _ (Finset.mem_image.2 ⟨z, hz, rfl⟩)
  have hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0 := fun x hx y hy z hz h1 h2 h3 =>
    hw0 _ (M1 x hx y hy z hz) (hcol x hx y hy z hz h1 h2 h3)
  have hdep : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫ := fun x hx y hy h1 h2 =>
    hw0 _ (M2 y hy x hx) (sub_ne_zero.2 h1) (by rw [inner_sub_left, h2, sub_self])
  -- signs at the limit view
  have lim : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, 0 ≤ det3 (y - x) (z - x) w →
      0 < det3 (y - x) (z - x) u ∨ det3 (y - x) (z - x) u = 0 ∧ 0 ≤ det3 (y - x) (z - x) v := fun x hx y hy z hz h => by
    by_contra hcon
    push Not at hcon
    have := hw _ (M1 x hx z hz y hy) (by
      rcases hcon.1.lt_or_eq with g | g
      · left; rw [← det3_eq, det3_swap]; linarith
      · right; rw [← det3_eq, det3_swap, ← det3_eq, det3_swap (z - x)]; exact ⟨by linarith, by linarith [hcon.2 g]⟩)
    rw [← det3_eq, det3_swap] at this; linarith
  have lim' : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, 0 ≤ det3 (y - x) (z - x) w → 0 ≤ det3 (y - x) (z - x) u := fun x hx y hy z hz h =>
    (lim x hx y hy z hz h).elim le_of_lt fun h => h.1.ge
  have limd : ∀ x ∈ V, ∀ y ∈ V, ⟪x, w⟫ < ⟪y, w⟫ → Le2 u v x y := fun x hx y hy h => by
    by_contra hcon
    simp only [Le2] at hcon
    push Not at hcon
    have := hw _ (M2 y hy x hx) (by
      simp only [inner_sub_left]
      rcases hcon.1.lt_or_eq with g | g
      · left; linarith
      · right; exact ⟨by linarith, by linarith [hcon.2 g.symm]⟩)
    rw [inner_sub_left] at this; linarith
  have edge : ∀ {x y}, RimEdge V w x y → ∀ z ∈ V, 0 ≤ det3 (y - x) (z - x) w := fun {x y} h z hz => by
    by_cases e1 : z = x
    · rw [e1, sub_self]; simp [det3_expand]
    · by_cases e2 : z = y
      · rw [e2]; simp only [det3_expand]; apply le_of_eq; ring
      · exact (h.2.2.2 z hz e1 e2).le
  -- the point `m'` is hidden
  have hid : ¬ OnRim V w m' := by
    rintro ⟨y, h⟩
    by_cases hym : y = m
    · subst hym
      have g : ∀ z ∈ V, 0 ≤ det3 (y - c) (z - c) u := fun z hz => by
        have e0 : det3 (y - m') (z - m') u = 0 := by
          rw [m'e]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h1 := lim m' hm' y hm z hz (edge h z hz)
        rw [e0] at h1
        have h2 := (h1.resolve_left (lt_irrefl _)).2
        have e1 : det3 (y - m') (z - m') v = s ^ 2 * det3 (y - c) (z - c) u := by
          rw [m'e, hv]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [e1] at h2
        exact nonneg_of_mul_nonneg_right h2 (by positivity)
      exact hcm (hc _ g)
    · have e0 : ∀ z, det3 (y - m') (z - m') u = det3 (y - m) (z - m) u := fun z => by
        rw [m'e]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have h1 := lim m' hm' y h.2.1 m hm (edge h m hm)
      have z0 : det3 (y - m') (m - m') u = 0 := by rw [e0, sub_self]; simp [det3_expand]
      rw [z0] at h1
      have h2 := (h1.resolve_left (lt_irrefl _)).2
      have e1 : det3 (y - m') (m - m') v = -(s ^ 2 * det3 (y - m) (c - m) u) := by
        rw [m'e, hv]; simp only [det3_expand, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e1] at h2
      have h3 : det3 (y - m) (c - m) u ≤ 0 := by
        by_contra hh; push Not at hh
        have : 0 < s ^ 2 * det3 (y - m) (c - m) u := by positivity
        linarith
      have cr := hc (y - m) fun z hz => by
        have h4 := lim' m' hm' y h.2.1 z hz (edge h z hz)
        rw [e0] at h4
        have : det3 (y - m) (z - c) u = det3 (y - m) (z - m) u - det3 (y - m) (c - m) u := by
          simp only [det3_expand, PiLp.sub_apply]; ring
        rw [this]; linarith
      refine hcol m hm y h.2.1 m' hm' (Ne.symm hym) hmm h.2.2.1.symm ?_
      rw [hs]
      have : cross (y - m) (s • u) = s • cross (y - m) u := by
        ext i; fin_cases i <;> simp [cross] <;> ring
      rw [this, cr, smul_zero]
  -- the corner
  have hrim : OnRim V w t := by
    refine onRim_of_side (d := d) hgen ht ⟨m', Finset.mem_erase.2 ⟨htm.symm, hm'⟩⟩ fun z hz hzt => hw _ (M3 z hz) ?_
    rw [← det3_eq, ← det3_eq]
    rcases hd z hz hzt with h | ⟨rfl, rfl⟩
    · exact Or.inl h
    · right
      have e0 : det3 d (z - t) u = 0 := by rw [hs]; simp only [det3_expand, PiLp.smul_apply, smul_eq_mul]; ring
      have e1 : det3 d (z - t) v = s ^ 2 * det3 d (c - t) u := by
        rw [hs, hv]; simp only [det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      refine ⟨e0, ?_⟩
      rw [e1]
      refine mul_pos (by positivity) ?_
      by_contra hcon
      push Not at hcon
      have cr := hc d fun y hy => by
        have : det3 d (y - c) u = det3 d (y - t) u - det3 d (c - t) u := by simp only [det3_expand, PiLp.sub_apply]; ring
        rw [this]
        by_cases hyt : y = t
        · rw [hyt, sub_self]; have : det3 d 0 u = 0 := by simp [det3_expand]
          linarith
        · rcases hd y hy hyt with h | ⟨-, h⟩
          · linarith
          · rw [h, e0]; linarith
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ V, y ∉ ({t, z} : Finset ℝ³) := by
        by_contra hcon
        push Not at hcon
        have := Finset.card_le_card (fun y hy => hcon y hy : V ⊆ {t, z})
        have := Finset.card_le_two (a := t) (b := z)
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
      rcases hd y hy hy'.1 with h | ⟨-, h⟩
      · rw [cross_symm' cr] at h; exact lt_irrefl _ h
      · exact hy'.2 h
  have w0 : w ≠ 0 := fun h => hdep m hm m' hm' hmm (by simp [h])
  have h3 : ∃ r ∈ V, r ≠ t ∧ ∀ y, RimEdge V w t y → r ≠ y :=
    ⟨m', hm', htm.symm, fun y hy h => hid (h ▸ hy.exists_next hgen)⟩
  obtain ⟨x, y, z, Rx, Ry, Rz, a1, a2, a3, a4, a5, a6, o1, o2, o3, o4, hh⟩ := fan_of_generic w0 hgen hdep hrim h3 hN
  have mem : ∀ {x}, OnRim V w x → x ∈ V := fun ⟨_, h⟩ => h.1
  have nm : ∀ {x}, OnRim V w x → x ≠ m' := fun h e => hid (e ▸ h)
  have wk : ∀ {x}, OnRim V w x → Weak V u m' x := fun {x} ⟨y, h⟩ =>
    ⟨y, h.2.1, h.2.2.1.symm, nm (h.exists_next hgen), fun z hz => lim' x h.1 y h.2.1 z hz (edge h z hz)⟩
  have Vx := mem Rx
  have Vy := mem Ry
  have Vz := mem Rz
  refine ⟨x, Vx, y, Vy, z, Vz, a1, a2, a3, nm Rx, nm Ry, nm Rz, a4, a5, a6, wk Rx, wk Ry, wk Rz, lim' _ ht _ Vx _ Vy o1.le,
    lim' _ ht _ Vy _ Vz o2.le, lim' _ ht _ Vx _ Vz o3.le, lim' _ Vx _ Vy _ Vz o4.le, hh.imp ?_ ?_⟩
  · rintro ⟨g1, g2, g3, g4⟩
    exact ⟨limd _ Vx _ Vy g1, limd _ Vx _ ht g2, limd _ Vz _ Vy g3, limd _ Vz _ ht g4⟩
  · rintro ⟨g1, g2, g3, g4⟩
    exact ⟨limd _ Vy _ Vx g1, limd _ ht _ Vx g2, limd _ Vy _ Vz g3, limd _ ht _ Vz g4⟩

end Minimality.EdgeViewFan
