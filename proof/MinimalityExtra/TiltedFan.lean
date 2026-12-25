module

public import MinimalityExtra.EdgeViewFan

/-!
# A view along the line through two vertices: the direction of the tilt

`fan_of_edgeView_tilt` is `EdgeViewFan.fan_of_edgeView`, and it also says what happens to three vertices on a line of the shadow: after the tilt, no vertex is on the wrong side.
-/

@[expose] public section

namespace Minimality.EdgeViewFan

open scoped RealInnerProductSpace
open Minimality Minimality.EdgeShadow
variable {V : Finset ℝ³} {w u v m m' t c d : ℝ³}

/-- As `Weak`; if a point is on the line through the two vertices at the view `u`, then it is not on the wrong side after a small tilt toward `v`. -/
def Weak2 (V : Finset ℝ³) (u v m' x : ℝ³) : Prop :=
  ∃ y ∈ V, y ≠ x ∧ y ≠ m' ∧ ∀ z ∈ V, 0 < det3 (y - x) (z - x) u ∨ det3 (y - x) (z - x) u = 0 ∧ 0 ≤ det3 (y - x) (z - x) v

theorem Weak2.weak {V : Finset ℝ³} {u v m' x : ℝ³} (h : Weak2 V u v m' x) : Weak V u m' x := by
  obtain ⟨y, h1, h2, h3, h4⟩ := h
  exact ⟨y, h1, h2, h3, fun z hz => (h4 z hz).elim le_of_lt fun h => h.1.ge⟩

/-- **Three vertices around a corner**, with the direction of the tilt. -/
theorem fan_of_edgeView_tilt {s : ℝ}
    (hcol : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (h4 : 3 < V.card) (hm : m ∈ V) (hm' : m' ∈ V) (hmm : m ≠ m') (hs : m' - m = s • u)
    (hc : Inner V u c) (hcm : cross (m - c) u ≠ 0) (ht : t ∈ V) (htm : t ≠ m')
    (hd : ∀ z ∈ V, z ≠ t → 0 < det3 d (z - t) u ∨ t = m ∧ z = m') (hN : ¬ HasInwardMotion V) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x ≠ t ∧ y ≠ t ∧ z ≠ t ∧ x ≠ m' ∧ y ≠ m' ∧ z ≠ m' ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      Weak2 V u (-s • (c - m)) m' x ∧ Weak2 V u (-s • (c - m)) m' y ∧ Weak2 V u (-s • (c - m)) m' z ∧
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
  have wk : ∀ {x}, OnRim V w x → Weak2 V u v m' x := fun {x} ⟨y, h⟩ =>
    ⟨y, h.2.1, h.2.2.1.symm, nm (h.exists_next hgen), fun z hz => lim x h.1 y h.2.1 z hz (edge h z hz)⟩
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
