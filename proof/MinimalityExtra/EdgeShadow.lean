module

public import MinimalityExtra
public import MinimalityExtra.LexView
public import Minimality.EdgeTieBridge
public import Minimality.BadViews
public import Minimality.OctaTools
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# A triangular shadow along an edge

Two facts.

**The rim lemma** (`hasInwardMotion_of_localPeaks`). Take a view `w` at which no three points of `V` have
collinear images and no two have the same depth. Then the rim is a strictly convex polygon. If at most one
vertex of the rim is higher than both of its neighbors, then `V` has an inward first-order motion. The
rim does not have to be listed: The condition is about the pairs `RimEdge V w x y`.

**The shadow along an edge** (`hasInwardMotion_of_edgeShadow`). Let the shadow along the edge `pq` be a triangle
`pab`, with no vertex below the side `ab`, and let `b` be higher than `a`. Tilt the view so that the
side `pa` shows the lower chain of its face, the side `pb` the upper chain, and `ab` nothing but the
points `a` and `b`. The lower chain is convex, so it has no peak between its ends. The upper chain is concave, so it
has one peak. And `a` is no peak, since its other neighbor `b` is higher.

The proof uses the coordinates `v - p = α (a - p) + β (b - p) + γ (q - p)`.
-/

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace Minimality.EdgeShadow

/-! ### The rim lemma -/

/-- `xy` is an edge of the rim at the view `w`: All other points of `V` are strictly to the left of it. -/
def RimEdge (V : Finset ℝ³) (w x y : ℝ³) : Prop :=
  x ∈ V ∧ y ∈ V ∧ x ≠ y ∧ ∀ z ∈ V, z ≠ x → z ≠ y → 0 < det3 (y - x) (z - x) w

theorem det3_swap (a b c : ℝ³) : det3 a b c = -det3 b a c := by
  simp only [det3_expand]; ring

/-- The orientation of three points does not change under a cyclic shift. -/
theorem det3_shift (x y z w : ℝ³) : det3 (y - x) (z - x) w = det3 (z - y) (x - y) w := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det3_reverse (x y z w : ℝ³) : det3 (y - x) (z - x) w = -det3 (x - y) (z - y) w := by
  simp only [det3_expand, PiLp.sub_apply]; ring

theorem det3_neg_view (a b w : ℝ³) : det3 a b (-w) = -det3 a b w := by
  simp only [det3_expand, PiLp.neg_apply]; ring

/-- The view from the other side reverses the rim. -/
theorem RimEdge.neg {V : Finset ℝ³} {w x y : ℝ³} (h : RimEdge V w x y) : RimEdge V (-w) y x := by
  obtain ⟨hx, hy, hne, h⟩ := h
  refine ⟨hy, hx, hne.symm, fun z hz h1 h2 => ?_⟩
  rw [det3_neg_view, det3_reverse, neg_neg]
  exact h z hz h2 h1

theorem RimEdge.pred_unique {V : Finset ℝ³} {w x y z : ℝ³} (h1 : RimEdge V w x z)
    (h2 : RimEdge V w y z) : x = y := by
  by_contra hne
  have a1 := h1.2.2.2 y h2.1 (Ne.symm hne) h2.2.2.1
  have a2 := h2.2.2.2 x h1.1 hne h1.2.2.1
  rw [det3_shift, det3_swap] at a1
  rw [det3_shift] at a2
  linarith

private theorem plucker (r c z t w : ℝ³) :
    det3 c t w * det3 r z w = det3 c z w * det3 r t w + det3 z t w * det3 r c w := by
  simp only [det3_expand]; ring

/-- The rim goes on after each of its edges. -/
theorem RimEdge.exists_next {V : Finset ℝ³} {w x y : ℝ³}
    (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (h : RimEdge V w x y) : ∃ z, RimEdge V w y z := by
  classical
  obtain ⟨hx, hy, hne, hl⟩ := h
  -- `g` is the distance from the line `xy`
  have g0 : ∀ v ∈ V, v ≠ y → v ≠ x → 0 < det3 (y - x) (v - y) w := by
    intro v hv v1 v2
    have := hl v hv v2 v1
    have e : det3 (y - x) (v - y) w = det3 (y - x) (v - x) w := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rwa [e]
  have gx : det3 (y - x) (x - y) w = 0 := by simp only [det3_expand, PiLp.sub_apply]; ring
  have key : ∀ T : Finset ℝ³, T.Nonempty → T ⊆ V.erase y →
      ∃ z ∈ T, ∀ t ∈ T, t ≠ z → 0 < det3 (z - y) (t - y) w := by
    intro T hT
    induction hT using Finset.Nonempty.cons_induction with
    | singleton a => exact fun _ => ⟨a, by simp, fun t ht hta => absurd (by simpa using ht) hta⟩
    | cons c T hc hT ih =>
      intro hsub
      have hsub' : T ⊆ V.erase y := fun t ht => hsub (by simp [ht])
      obtain ⟨z, hz, hzt⟩ := ih hsub'
      have mem : ∀ {t}, t ∈ V.erase y → t ∈ V ∧ t ≠ y := fun ht => ⟨mem_of_mem_erase ht, ne_of_mem_erase ht⟩
      have hcV := mem (hsub (mem_cons_self c T))
      have hzV := mem (hsub' hz)
      have hcz : c ≠ z := by rintro rfl; exact hc hz
      rcases lt_or_gt_of_ne (hgen y hy z hzV.1 c hcV.1 hzV.2.symm hcV.2.symm hcz.symm) with hd | hd
      · refine ⟨c, mem_cons_self c T, fun t ht htc => ?_⟩
        have hcz' : 0 < det3 (c - y) (z - y) w := by rw [det3_swap]; linarith
        rcases mem_cons.1 ht with rfl | ht
        · exact absurd rfl htc
        by_cases htz : t = z
        · rw [htz]; exact hcz'
        have h1 := hzt t ht htz
        have htV := mem (hsub' ht)
        have id := plucker (y - x) (c - y) (z - y) (t - y) w
        by_cases hzx : z = x
        · -- `z = x` is last
          have ht' := g0 t htV.1 htV.2 (hzx ▸ htz)
          have : det3 (z - y) (t - y) w = -det3 (y - x) (t - y) w := by
            rw [hzx]; simp only [det3_expand, PiLp.sub_apply]; ring
          linarith
        · have gz := g0 z hzV.1 hzV.2 hzx
          have gt : 0 ≤ det3 (y - x) (t - y) w := by
            by_cases e : t = x
            · rw [e, gx]
            · exact (g0 t htV.1 htV.2 e).le
          have gc : 0 ≤ det3 (y - x) (c - y) w := by
            by_cases e : c = x
            · rw [e, gx]
            · exact (g0 c hcV.1 hcV.2 e).le
          have gtc : 0 < det3 (y - x) (t - y) w ∨ 0 < det3 (y - x) (c - y) w := by
            by_cases e : t = x
            · right; exact g0 c hcV.1 hcV.2 (fun e' => htc (e.trans e'.symm))
            · left; exact g0 t htV.1 htV.2 e
          have : 0 < det3 (c - y) (t - y) w * det3 (y - x) (z - y) w := by
            rw [id]
            rcases gtc with e | e
            · exact add_pos_of_pos_of_nonneg (mul_pos hcz' e) (mul_nonneg h1.le gc)
            · exact add_pos_of_nonneg_of_pos (mul_nonneg hcz'.le gt) (mul_pos h1 e)
          exact pos_of_mul_pos_left this gz.le
      · refine ⟨z, mem_cons_of_mem hz, fun t ht htz => ?_⟩
        rcases mem_cons.1 ht with rfl | ht
        · exact hd
        · exact hzt t ht htz
  obtain ⟨z, hz, hzt⟩ := key (V.erase y) ⟨x, by simp [hx, hne]⟩ subset_rfl
  exact ⟨z, hy, mem_of_mem_erase hz, (ne_of_mem_erase hz).symm, fun t ht h1 h2 =>
    hzt t (mem_erase.2 ⟨h1, ht⟩) h2⟩

private theorem hasInwardMotion_of_localPeaks_pos {V : Finset ℝ³} {w p q r top : ℝ³} (hw : w ≠ 0)
    (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (hpq : RimEdge V w p q) (hr : r ∈ V) (hrp : r ≠ p) (hrq : r ≠ q)
    (hloc : ∀ x y z, RimEdge V w x y → RimEdge V w y z → y ≠ top → ⟪y, w⟫ < ⟪x, w⟫ ∨ ⟪y, w⟫ < ⟪z, w⟫) :
    HasInwardMotion V := by
  classical
  let S := {x : ℝ³ // x ∈ V ∧ ∃ y, RimEdge V w x y}
  have : Finite S := Finite.of_injective (fun s : S => (⟨s.1, s.2.1⟩ : V)) fun a b h => by
    apply Subtype.ext; simpa using h
  choose g hg using fun s : S => s.2.2
  let f : S → S := fun s => ⟨g s, (hg s).2.1, (hg s).exists_next hgen⟩
  have hf : ∀ s : S, RimEdge V w s.1 (f s).1 := hg
  have hinj : Function.Injective f := by
    intro s t h
    apply Subtype.ext
    have h1 := hf s
    rw [h] at h1
    exact h1.pred_unique (hf t)
  let s₀ : S := ⟨p, hpq.1, q, hpq⟩
  set k := Function.minimalPeriod f s₀ with hk
  have hk0 : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts s₀)
  have : NeZero k := ⟨hk0.ne'⟩
  have hper : f^[k] s₀ = s₀ := Function.iterate_minimalPeriod
  let x : ZMod k → S := fun i => f^[i.val] s₀
  have hsucc : ∀ i, x (i + 1) = f (x i) := by
    intro i
    change f^[(i + 1).val] s₀ = f (f^[i.val] s₀)
    rw [← Function.iterate_succ_apply' f, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
    exact Function.iterate_mod_minimalPeriod_eq
  have hxinj : Function.Injective x := by
    intro i j h
    apply ZMod.val_injective
    exact Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt i) (ZMod.val_lt j) h
  have hE : ∀ i, RimEdge V w (x i).1 (x (i + 1)).1 := fun i => by rw [hsucc]; exact hf _
  have hr' : ∀ s : S, RimEdge V w s.1 (f s).1 → RimEdge V w (f s).1 s.1 → False := by
    intro s h1 h2
    have third : ∃ t ∈ V, t ≠ s.1 ∧ t ≠ (f s).1 := by
      by_contra hcon
      push Not at hcon
      have c1 := hcon p hpq.1
      have c2 := hcon q hpq.2.1
      have c3 := hcon r hr
      have hne := hpq.2.2.1
      by_cases e1 : p = s.1 <;> by_cases e2 : q = s.1 <;> by_cases e3 : r = s.1 <;> simp_all
    obtain ⟨t, ht, t1, t2⟩ := third
    have a1 := h1.2.2.2 t ht t1 t2
    have a2 := h2.2.2.2 t ht t2 t1
    rw [det3_reverse] at a1
    linarith
  have hk3 : 3 ≤ k := by
    have h1 : k ≠ 1 := by
      intro h
      rw [h] at hper
      exact (hf s₀).2.2.1 (congrArg Subtype.val hper).symm
    have h2 : k ≠ 2 := by
      intro h
      rw [h] at hper
      have h3 := hf (f s₀)
      rw [show f (f s₀) = s₀ from hper] at h3
      exact hr' s₀ (hf s₀) h3
    omega
  have hidx : ∃ m : ZMod k, ∀ i, i ≠ m → (x i).1 ≠ top := by
    by_cases h : ∃ m, (x m).1 = top
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun i hi e => hi (hxinj (Subtype.ext (e.trans hm.symm)))⟩
    · push Not at h
      exact ⟨0, fun i _ => h i⟩
  obtain ⟨m, hm⟩ := hidx
  refine MinimalityExtra.LexView.hasInwardMotion_of_lexView V w 0 0 hw hk3 (fun i => (x i).1)
    (fun i => (x i).2.1) (fun i j h1 h2 => Or.inl ?_) (fun y hy hyx i => Or.inl ?_)
    ⟨m, fun i hi => ?_⟩
  · exact (hE i).2.2.2 _ (x j).2.1 (fun e => h1 (hxinj (Subtype.ext e)))
      (fun e => h2 (hxinj (Subtype.ext e)))
  · exact (hE i).2.2.2 y hy (hyx i) (hyx (i + 1))
  · have e1 := hE (i - 1)
    rw [sub_add_cancel] at e1
    rcases hloc _ _ _ e1 (hE i) (hm i hi) with h | h
    · left; left; rw [inner_sub_left]; linarith
    · right; left; rw [inner_sub_left]; linarith

/-- **The rim lemma.** Let `w` be a view at which no three points of `V` have collinear images. Let
`σ` be `1` or `-1` (the direction in which we go around the rim). If every point `y` of the rim, except
perhaps one point `top`, is lower than one of its two neighbors, then `V` has an inward first-order
motion. -/
theorem hasInwardMotion_of_localPeaks {V : Finset ℝ³} {w p q r top : ℝ³} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hw : w ≠ 0)
    (hgen : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → det3 (y - x) (z - x) w ≠ 0)
    (hpq : RimEdge V (σ • w) p q) (hr : r ∈ V) (hrp : r ≠ p) (hrq : r ≠ q)
    (hloc : ∀ x y z, RimEdge V (σ • w) x y → RimEdge V (σ • w) y z → y ≠ top →
      ⟪y, w⟫ < ⟪x, w⟫ ∨ ⟪y, w⟫ < ⟪z, w⟫) :
    HasInwardMotion V := by
  rcases hσ with rfl | rfl
  · rw [one_smul] at hpq hloc
    exact hasInwardMotion_of_localPeaks_pos hw hgen hpq hr hrp hrq hloc
  · rw [neg_one_smul] at hpq hloc
    have hpq' := hpq.neg
    rw [neg_neg] at hpq'
    exact hasInwardMotion_of_localPeaks_pos hw hgen hpq' hr hrq hrp
      fun x y z h1 h2 h3 => (hloc z y x h2.neg h1.neg h3).symm

/-! ### A generic view near a tilted one -/

/-- Finitely many vectors `c`, a direction `d` and a tilt `v`. Some view `w` has the sign of `d + ε v` (for
small `ε > 0`) on each `c` where this sign is positive, and is orthogonal to no `c ≠ 0`. -/
theorem exists_generic_view (M : Finset ℝ³) (d v : ℝ³) : ∃ w : ℝ³,
    (∀ c ∈ M, (0 < ⟪c, d⟫ ∨ ⟪c, d⟫ = 0 ∧ 0 < ⟪c, v⟫) → 0 < ⟪c, w⟫) ∧ ∀ c ∈ M, c ≠ 0 → ⟪c, w⟫ ≠ 0 := by
  classical
  let K := M.filter fun c => 0 < ⟪c, d⟫ ∨ ⟪c, d⟫ = 0 ∧ 0 < ⟪c, v⟫
  let O : Set ℝ³ := ⋂ c ∈ K, {w | 0 < ⟪c, w⟫}
  have hO : IsOpen O := isOpen_biInter_finset fun c _ => isOpen_lt continuous_const (by fun_prop)
  have hne : O.Nonempty := by
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ K, 0 < ⟪c, d + ε • v⟫ := by
      refine (eventually_all_finset K).2 fun c hc => ?_
      simp only [inner_add_right, real_inner_smul_right]
      exact eventually_pos_affine (mem_filter.1 hc).2
    obtain ⟨ε, hε⟩ := this.exists
    exact ⟨d + ε • v, by simpa [O] using hε⟩
  obtain ⟨w, hwO, hw⟩ := EdgeTieBridge.exists_mem_open_avoid_hyperplanes
    (MeasureTheory.volume : MeasureTheory.Measure ℝ³) hO hne (M.erase 0).finite_toSet
    (fun c hc => ne_of_mem_erase (mem_coe.1 hc))
  refine ⟨w, fun c hc h => ?_, fun c hc h => hw c (by simp [hc, h])⟩
  have := Set.mem_iInter₂.1 hwO c (mem_filter.2 ⟨hc, h⟩)
  exact this

/-! ### The shadow in coordinates

A point is given by `(α, β, γ)`. The shadow is the triangle `α, β ≥ 0`, `α + β ≤ 1`, and `γ` is the height. -/

/-- The orientation of the images of three points. -/
def br (x y z : ℝ × ℝ × ℝ) : ℝ := (y.1 - x.1) * (z.2.1 - x.2.1) - (y.2.1 - x.2.1) * (z.1 - x.1)

/-- The first-order change of the orientation under the tilt. -/
def sec (x y z : ℝ × ℝ × ℝ) : ℝ :=
  2 * ((y.2.1 - x.2.1) * (z.2.2 - x.2.2) - (y.2.2 - x.2.2) * (z.2.1 - x.2.1)) +
    ((y.1 - x.1) * (z.2.2 - x.2.2) - (y.2.2 - x.2.2) * (z.1 - x.1))

/-- `z` is not on the wrong side of `xy`, to first order in the tilt. -/
def Side (x y z : ℝ × ℝ × ℝ) : Prop := br x y z ≤ 0 ∧ (br x y z = 0 → sec x y z ≤ 0)

/-- The points allowed: over the triangle, and not below the side `ab`. -/
def Dom (x : ℝ × ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ x.1 + x.2.1 ≤ 1 ∧ (x.1 + x.2.1 = 1 → 0 ≤ x.2.2)

/-- Depth, with slope `hd > 0` along the view. -/
def dep (hA hB hd : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := x.1 * hA + x.2.1 * hB + x.2.2 * hd

section
variable {x y y' z : ℝ × ℝ × ℝ} {hA hB hd : ℝ}

/-- No peak on the lower chain. -/
theorem no_peak_lower (hd0 : 0 < hd) (Dx : Dom x) (Dy' : Dom y') (h0 : 0 < y.1) (h1 : y.1 < 1)
    (hy : y.2.1 = 0) (a1 : Side x y (1, 0, 0)) (b1 : Side x y (0, 1, 0)) (p1 : Side x y (0, 0, 0))
    (s : Side x y y') (b2 : Side y y' (0, 1, 0)) (p2 : Side y y' (0, 0, 0)) (a2 : Side y y' (1, 0, 0))
    (l1 : dep hA hB hd x < dep hA hB hd y) (l2 : dep hA hB hd y' < dep hA hB hd y) : False := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [Side, br, sec, Dom, dep] at *
  subst hy
  have hx2 : x2 = 0 := by nlinarith [a1.1, Dx.2.1]
  subst hx2
  have hz2 : z2 = 0 := by nlinarith [p2.1, Dy'.2.1]
  subst hz2
  have e1 : y1 ≤ x1 := by linarith [b1.1]
  have e2 : z1 ≤ y1 := by linarith [b2.1]
  have e1' : y1 < x1 := by
    refine lt_of_le_of_ne e1 fun e => ?_
    subst e
    have : 0 < y3 - x3 := by nlinarith
    have := p1.2 (by ring)
    nlinarith
  have e2' : z1 < y1 := by
    refine lt_of_le_of_ne e2 fun e => ?_
    subst e
    have : 0 < y3 - z3 := by nlinarith
    have := a2.2 (by ring)
    nlinarith
  have h := s.2 (by ring)
  have k1 : (y1 - x1) * (z3 - x3) - (y3 - x3) * (z1 - x1) ≤ 0 := by linarith
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 : 0 < (x1 - y1) * ((y1 * hA + 0 * hB + y3 * hd) - (z1 * hA + 0 * hB + z3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  have k4 : 0 < (y1 - z1) * ((y1 * hA + 0 * hB + y3 * hd) - (x1 * hA + 0 * hB + x3 * hd)) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- A step down on the upper chain, away from `p`: All points further out are lower. -/
theorem upper_right (hd0 : 0 < hd) (Dy' : Dom y') (hy : y.1 = 0) (h1 : y.2.1 < 1)
    (b2 : Side y y' (0, 1, 0)) (a2 : Side y y' (1, 0, 0)) (s : Side y y' z) (hz : z.1 = 0)
    (hyz : y.2.1 ≤ z.2.1) (l : dep hA hB hd y' < dep hA hB hd y) : dep hA hB hd z ≤ dep hA hB hd y := by
  obtain ⟨x1, x2, x3⟩ := z
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [Side, br, sec, Dom, dep] at *
  subst hy hz
  have hz1 : z1 = 0 := by nlinarith [b2.1, Dy'.1]
  subst hz1
  have e : y2 ≤ z2 := by linarith [a2.1]
  have e' : y2 < z2 := by
    refine lt_of_le_of_ne e fun e => ?_
    subst e
    have : 0 < y3 - z3 := by nlinarith
    have := b2.2 (by ring)
    nlinarith
  have h := s.2 (by ring)
  have k1 : (z2 - y2) * (x3 - y3) - (z3 - y3) * (x2 - y2) ≤ 0 := by linarith
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 : 0 ≤ (x2 - y2) * ((0 * hA + y2 * hB + y3 * hd) - (0 * hA + z2 * hB + z3 * hd)) :=
    mul_nonneg (by linarith) (by linarith)
  have k4 : (z2 - y2) * ((0 * hA + x2 * hB + x3 * hd) - (0 * hA + y2 * hB + y3 * hd)) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right k4 (by linarith : 0 < z2 - y2)
  linarith

/-- A step up on the upper chain, away from `p`: All points further in are lower. -/
theorem upper_left (hd0 : 0 < hd) (Dx : Dom x) (hy : y.1 = 0) (h0 : 0 < y.2.1)
    (p1 : Side x y (0, 0, 0)) (a1 : Side x y (1, 0, 0)) (s : Side x y z) (hz : z.1 = 0)
    (hzy : z.2.1 ≤ y.2.1) (l : dep hA hB hd x < dep hA hB hd y) : dep hA hB hd z ≤ dep hA hB hd y := by
  obtain ⟨z1, z2, z3⟩ := z
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨x1, x2, x3⟩ := x
  simp only [Side, br, sec, Dom, dep] at *
  subst hy hz
  have hx1 : x1 = 0 := by nlinarith [p1.1, Dx.1]
  subst hx1
  have e : x2 ≤ y2 := by linarith [a1.1]
  have e' : x2 < y2 := by
    refine lt_of_le_of_ne e fun e => ?_
    subst e
    have : 0 < y3 - x3 := by nlinarith
    have := p1.2 (by ring)
    nlinarith
  have h := s.2 (by ring)
  have k1 : (y2 - x2) * (z3 - x3) - (y3 - x3) * (z2 - x2) ≤ 0 := by linarith
  have k2 := mul_le_mul_of_nonneg_right k1 hd0.le
  have k3 : 0 ≤ (y2 - z2) * ((0 * hA + y2 * hB + y3 * hd) - (0 * hA + x2 * hB + x3 * hd)) :=
    mul_nonneg (by linarith) (by linarith)
  have k4 : (y2 - x2) * ((0 * hA + z2 * hB + z3 * hd) - (0 * hA + y2 * hB + y3 * hd)) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right k4 (by linarith : 0 < y2 - x2)
  linarith

/-- The neighbor of `a` is on the side `ab`, so it is not lower than `a`. -/
theorem no_peak_a (hAB : hA < hB) (Dx : Dom x) (b1 : Side x (1, 0, 0) (0, 1, 0)) :
    dep hA hB hd (1, 0, 0) ≤ dep hA hB hd x := by
  obtain ⟨x1, x2, x3⟩ := x
  simp only [Side, br, sec, Dom, dep] at *
  obtain ⟨d1, d2, d3, d4⟩ := Dx
  have e : x1 = 1 - x2 := by nlinarith [b1.1]
  subst e
  have h := b1.2 (by ring)
  have h3 : x3 = 0 := le_antisymm (by linarith) (d4 (by ring))
  subst h3
  nlinarith

/-- A point over the inside of the triangle, or above the inside of `ab`, or above `a`, is not on the rim. -/
theorem hidden (Dy : Dom y) (Dy' : Dom y') (hne : y ≠ y') (hy : 0 < y.1)
    (hy2 : 0 < y.2.1 ∨ y.1 = 1) (hab : y.1 + y.2.1 = 1 → 0 < y.2.2)
    (a : Side y y' (1, 0, 0)) (b : Side y y' (0, 1, 0)) (p : Side y y' (0, 0, 0)) : False := by
  obtain ⟨y1, y2, y3⟩ := y
  obtain ⟨z1, z2, z3⟩ := y'
  simp only [Side, br, sec, Dom] at *
  obtain ⟨d1, d2, d3, -⟩ := Dy
  obtain ⟨d1', d2', d3', -⟩ := Dy'
  -- a vertical edge is impossible
  have vert : z1 = y1 → z2 = y2 → False := by
    rintro rfl rfl
    have hp := p.2 (by ring)
    have hb := b.2 (by ring)
    have q1 : 0 < 2 * z2 + z1 := by linarith
    have q2 : 0 < 2 * (1 - z2) - z1 := by linarith
    have r1 : (z3 - y3) * (2 * z2 + z1) ≤ 0 := by linarith
    have r2 : 0 ≤ (z3 - y3) * (2 * (1 - z2) - z1) := by linarith
    have s1 := nonpos_of_mul_nonpos_left r1 q1
    have s2 := nonneg_of_mul_nonneg_left r2 q2
    exact hne (by rw [show z3 = y3 by linarith])
  rcases d3.lt_or_eq with hlt | heq
  · have hy2' : 0 < y2 := by
      rcases hy2 with h | h
      · exact h
      · linarith
    have ha := a.1
    have hb := b.1
    have hp := p.1
    -- the three values have a positive combination equal to 0
    have t1 : y1 * ((z1 - y1) * (0 - y2) - (z2 - y2) * (1 - y1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy.le ha
    have t2 : y2 * ((z1 - y1) * (1 - y2) - (z2 - y2) * (0 - y1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy2'.le hb
    have t3 : (1 - y1 - y2) * ((z1 - y1) * (0 - y2) - (z2 - y2) * (0 - y1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hp
    have u1 : y1 * ((z1 - y1) * (0 - y2) - (z2 - y2) * (1 - y1)) = 0 := by linarith
    have u2 : y2 * ((z1 - y1) * (1 - y2) - (z2 - y2) * (0 - y1)) = 0 := by linarith
    have u3 : (1 - y1 - y2) * ((z1 - y1) * (0 - y2) - (z2 - y2) * (0 - y1)) = 0 := by linarith
    have v1 := (mul_eq_zero.1 u1).resolve_left hy.ne'
    have v2 := (mul_eq_zero.1 u2).resolve_left hy2'.ne'
    have v3 := (mul_eq_zero.1 u3).resolve_left (by linarith)
    exact vert (by linarith) (by linarith)
  · have hy3 := hab heq
    obtain rfl : y1 = 1 - y2 := by linarith
    have ha := a.1
    have hb := b.1
    have hp := p.1
    have w0 : (z1 - (1 - y2)) + (z2 - y2) = 0 := by
      have h1 : 0 ≤ y2 * ((z1 - (1 - y2)) + (z2 - y2)) := by linarith
      have h2 : (1 - y2) * ((z1 - (1 - y2)) + (z2 - y2)) ≤ 0 := by linarith
      have h3 := nonpos_of_mul_nonpos_right h2 hy
      rcases hy2 with h | h
      · exact le_antisymm h3 (nonneg_of_mul_nonneg_right h1 h)
      · have : y2 = 0 := by linarith
        subst this
        have q := a.2
        have hz2 : z2 = 0 := le_antisymm (by linarith) d2'
        subst hz2
        have q' := q (by ring)
        nlinarith
    obtain rfl : z1 = 1 - z2 := by linarith
    have qa := a.2 (by ring)
    have qb := b.2 (by ring)
    have hs : z2 ≤ y2 := by linarith
    rcases hs.lt_or_eq with h | h
    · have m1 : 0 < (y2 - z2) * y3 := mul_pos (by linarith) hy3
      have m2 := mul_nonpos_of_nonneg_of_nonpos d1 qa
      have m3 := mul_nonpos_of_nonneg_of_nonpos d2 qb
      linarith
    · exact vert (by rw [h]) h

end

/-! ### The theorem -/

private theorem det3_coords (A B C n : ℝ³) (a1 b1 c1 a2 b2 c2 : ℝ) :
    det3 (a1 • A + b1 • B + c1 • C) (a2 • A + b2 • B + c2 • C) n =
      (a1 * b2 - b1 * a2) * det3 A B n + (b1 * c2 - c1 * b2) * det3 B C n +
        (a1 * c2 - c1 * a2) * det3 A C n := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_smul_self (v : ℝ³) (r : ℝ) : cross v (r • v) = 0 := by
  ext i; fin_cases i <;> simp [cross] <;> ring

/-- The shadow along `pq` is the triangle `pab`, no vertex is below the side `ab`, and `b` is higher than `a`.
The coordinates `c v` of the vertices `v` are given. -/
theorem hasInwardMotion_of_coords {V : Finset ℝ³} {p q a b : ℝ³} (hp : p ∈ V) (hq : q ∈ V) (ha : a ∈ V)
    (hb : b ∈ V) (hD : det3 (a - p) (b - p) (q - p) ≠ 0)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (c : ℝ³ → ℝ × ℝ × ℝ)
    (hc : ∀ v ∈ V, v - p = (c v).1 • (a - p) + (c v).2.1 • (b - p) + (c v).2.2 • (q - p))
    (hdom : ∀ v ∈ V, Dom (c v)) (hab : ⟪a, q - p⟫ < ⟪b, q - p⟫) : HasInwardMotion V := by
  classical
  set A := a - p with hA
  set B := b - p with hB
  set d := q - p with hd
  -- the orientation
  obtain ⟨σ, hσ, hσD⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * det3 A B d < 0 := by
    rcases lt_or_gt_of_ne hD with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  -- coordinates are unique
  have huniq : ∀ v ∈ V, ∀ x : ℝ × ℝ × ℝ, v - p = x.1 • A + x.2.1 • B + x.2.2 • d → c v = x := by
    intro v hv x hx
    have e := (hc v hv).symm.trans hx
    have e1 := congrArg (fun t => det3 t B d) e
    have e2 := congrArg (fun t => det3 A t d) e
    have e3 := congrArg (fun t => det3 A B t) e
    have f1 : ((c v).1 - x.1) * det3 A B d = 0 := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e1 ⊢
      linear_combination e1
    have f2 : ((c v).2.1 - x.2.1) * det3 A B d = 0 := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e2 ⊢
      linear_combination e2
    have f3 : ((c v).2.2 - x.2.2) * det3 A B d = 0 := by
      simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e3 ⊢
      linear_combination e3
    have g1 := (mul_eq_zero.1 f1).resolve_right hD
    have g2 := (mul_eq_zero.1 f2).resolve_right hD
    have g3 := (mul_eq_zero.1 f3).resolve_right hD
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  have cp : c p = (0, 0, 0) := huniq p hp _ (by simp)
  have cq : c q = (0, 0, 1) := huniq q hq _ (by simp [hd])
  have ca : c a = (1, 0, 0) := huniq a ha _ (by simp [hA])
  have cb : c b = (0, 1, 0) := huniq b hb _ (by simp [hB])
  have cinj : ∀ x ∈ V, ∀ y ∈ V, c x = c y → x = y := by
    intro x hx y hy h
    have := hc x hx
    rw [h, ← hc y hy] at this
    exact sub_left_injective this
  -- the view
  let M : Finset ℝ³ := ((V ×ˢ V ×ˢ V).image fun t => σ • cross (t.2.1 - t.1) (t.2.2 - t.1)) ∪
    (V ×ˢ V).image fun t => t.2 - t.1
  have hM3 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, σ • cross (y - x) (z - x) ∈ M := fun x hx y hy z hz =>
    mem_union_left _ (mem_image.2 ⟨(x, y, z), by simp [hx, hy, hz], rfl⟩)
  have hM2 : ∀ x ∈ V, ∀ y ∈ V, y - x ∈ M := fun x hx y hy =>
    mem_union_right _ (mem_image.2 ⟨(x, y), by simp [hx, hy], rfl⟩)
  obtain ⟨w, hpos, hgen⟩ := exists_generic_view M d ((2 : ℝ) • A - B)
  have hin : ∀ s t u : ℝ³, ⟪σ • cross s t, u⟫ = σ * det3 s t u := fun s t u => by
    rw [real_inner_smul_left]; rfl
  have hdw : ∀ s t : ℝ³, det3 s t (σ • w) = σ * det3 s t w := fun s t => by
    simp only [det3, real_inner_smul_right]
  -- determinants in coordinates
  have hdiff : ∀ x ∈ V, ∀ y ∈ V, y - x = ((c y).1 - (c x).1) • A + ((c y).2.1 - (c x).2.1) • B +
      ((c y).2.2 - (c x).2.2) • d := by
    intro x hx y hy
    have e1 := hc x hx
    have e2 := hc y hy
    calc y - x = (y - p) - (x - p) := by abel
      _ = _ := by rw [e1, e2]; module
  have hdet0 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      σ * det3 (y - x) (z - x) d = br (c x) (c y) (c z) * (σ * det3 A B d) := by
    intro x hx y hy z hz
    rw [hdiff x hx y hy, hdiff x hx z hz, det3_coords]
    simp only [br, det3_expand]; ring
  have hdet1 : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      σ * det3 (y - x) (z - x) ((2 : ℝ) • A - B) = sec (c x) (c y) (c z) * (σ * det3 A B d) := by
    intro x hx y hy z hz
    rw [hdiff x hx y hy, hdiff x hx z hz, det3_coords]
    simp only [sec, det3_expand, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hlex : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V,
      (br (c x) (c y) (c z) < 0 ∨ br (c x) (c y) (c z) = 0 ∧ sec (c x) (c y) (c z) < 0) →
      0 < det3 (y - x) (z - x) (σ • w) := by
    intro x hx y hy z hz h
    rw [hdw, ← hin]
    apply hpos _ (hM3 x hx y hy z hz)
    rw [hin, hin, hdet0 x hx y hy z hz, hdet1 x hx y hy z hz]
    rcases h with h | ⟨h, h'⟩
    · left; exact mul_pos_of_neg_of_neg h hσD
    · right; exact ⟨by rw [h, zero_mul], mul_pos_of_neg_of_neg h' hσD⟩
  have hside : ∀ x y, RimEdge V (σ • w) x y → ∀ z ∈ V, Side (c x) (c y) (c z) := by
    intro x y h z hz
    by_cases h1 : z = x
    · subst h1; simp only [Side, br, sec]; constructor <;> intros <;> linarith
    by_cases h2 : z = y
    · subst h2; simp only [Side, br, sec]; constructor <;> intros <;> linarith
    have h3 := h.2.2.2 z hz h1 h2
    have e1 : br (c x) (c z) (c y) = -br (c x) (c y) (c z) := by simp only [br]; ring
    have e2 : sec (c x) (c z) (c y) = -sec (c x) (c y) (c z) := by simp only [sec]; ring
    have h4 := hlex x h.1 z hz y h.2.1
    rw [det3_swap, e1, e2] at h4
    constructor
    · by_contra hcon
      have := h4 (Or.inl (by linarith))
      linarith
    · intro h0
      by_contra hcon
      have := h4 (Or.inr ⟨by linarith, by linarith⟩)
      linarith
  -- depths
  have hdep : ∀ x ∈ V, ⟪x, w⟫ = ⟪p, w⟫ + dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c x) := by
    intro x hx
    have : ⟪x - p, w⟫ = dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c x) := by
      rw [hc x hx]; simp only [dep, inner_add_left, real_inner_smul_left]
    rw [inner_sub_left] at this
    linarith
  have hdinj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ⟪x, w⟫ ≠ ⟪y, w⟫ := by
    intro x hx y hy hne h
    have := hgen _ (hM2 x hx y hy) (sub_ne_zero.2 hne.symm)
    rw [inner_sub_left] at this
    exact this (by linarith)
  have hpq : p ≠ q := by rintro rfl; exact hD (by simp [hd, det3])
  have hd0 : 0 < ⟪d, w⟫ := by
    apply hpos _ (hM2 p hp q hq)
    left
    exact real_inner_self_pos.2 (sub_ne_zero.2 hpq.symm)
  have hAB : ⟪A, w⟫ < ⟪B, w⟫ := by
    have := hpos _ (hM2 a ha b hb) (by left; rw [inner_sub_left]; linarith)
    rw [hA, hB, inner_sub_left, inner_sub_left]
    rw [inner_sub_left] at this
    linarith
  have hw0 : w ≠ 0 := by rintro rfl; simp at hd0
  -- the points that are not on the lines through `p, q` and `a, b`
  have hO : ∀ z ∈ V, z ≠ p → z ≠ q → 0 < 2 * (c z).2.1 + (c z).1 := by
    intro z hz h1 h2
    have D := hdom z hz
    rcases (show 0 ≤ 2 * (c z).2.1 + (c z).1 by linarith [D.1, D.2.1]).lt_or_eq with h | h
    · exact h
    · exfalso
      have e1 : (c z).1 = 0 := by linarith [D.1, D.2.1]
      have e2 : (c z).2.1 = 0 := by linarith [D.1, D.2.1]
      apply hline p hp q hq z hz hpq h1.symm h2.symm
      rw [hc z hz, e1, e2, zero_smul, zero_smul, zero_add, zero_add]
      exact cross_smul_self _ _
  have hE : ∀ y ∈ V, y ≠ a → 0 < (c y).1 → (c y).1 + (c y).2.1 = 1 → 0 < (c y).2.2 := by
    intro y hy h1 h2 h3
    refine lt_of_le_of_ne ((hdom y hy).2.2.2 h3) fun h => ?_
    have hyb : y ≠ b := by rintro rfl; rw [cb] at h2; simp at h2
    have hneab : a ≠ b := by rintro rfl; simp at hab
    apply hline a ha b hb y hy hneab h1.symm hyb.symm
    have e : y - a = (1 - (c y).1) • (b - a) := by
      rw [hdiff a ha y hy, hdiff a ha b hb, ca, cb, ← h, show (c y).2.1 = 1 - (c y).1 by linarith]
      module
    rw [e]
    exact cross_smul_self _ _
  -- the top of the upper chain
  obtain ⟨top, htop, hmax⟩ := exists_max_image (V.filter fun z => (c z).1 = 0) (fun z => ⟪z, w⟫)
    ⟨p, by simp [hp, cp]⟩
  have htopV := (mem_filter.1 htop).1
  have istop : ∀ y ∈ V, (∀ z ∈ V, (c z).1 = 0 → dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c z) ≤
      dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c y)) → (c y).1 = 0 → y = top := by
    intro y hy h h0
    by_contra hne
    have h1 : ⟪y, w⟫ ≤ ⟪top, w⟫ := hmax y (mem_filter.2 ⟨hy, h0⟩)
    have h2 := h top htopV (mem_filter.1 htop).2
    have h3 := hdep y hy
    have h4 := hdep top htopV
    exact hdinj y hy top htopV hne (by linarith)
  refine hasInwardMotion_of_localPeaks (p := p) (q := q) (r := a) (top := top) hσ hw0 ?_
    ⟨hp, hq, hpq, fun z hz h1 h2 => ?_⟩ ha ?_ ?_ ?_
  · intro x hx y hy z hz h1 h2 h3 h0
    apply hgen _ (hM3 x hx y hy z hz) (smul_ne_zero hσ0 (hline x hx y hy z hz h1 h2 h3))
    rw [hin, h0, mul_zero]
  · apply hlex p hp q hq z hz
    right
    rw [cp, cq]
    simp only [br, sec]
    exact ⟨by ring, by linarith [hO z hz h1 h2]⟩
  · rintro rfl; rw [cp] at ca; simp at ca
  · rintro rfl; rw [cq] at ca; simp at ca
  · intro x y z hxy hyz hyt
    by_contra hcon
    push Not at hcon
    have hx := hxy.1
    have hy := hxy.2.1
    have hz := hyz.2.1
    have l1 : dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c x) < dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c y) := by
      have := lt_of_le_of_ne hcon.1 (hdinj x hx y hy hxy.2.2.1)
      linarith [hdep x hx, hdep y hy]
    have l2 : dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c z) < dep ⟪A, w⟫ ⟪B, w⟫ ⟪d, w⟫ (c y) := by
      have := lt_of_le_of_ne hcon.2 (hdinj z hz y hy hyz.2.2.1.symm)
      linarith [hdep z hz, hdep y hy]
    have sa1 := ca ▸ hside x y hxy a ha
    have sb1 := cb ▸ hside x y hxy b hb
    have sp1 := cp ▸ hside x y hxy p hp
    have sa2 := ca ▸ hside y z hyz a ha
    have sb2 := cb ▸ hside y z hyz b hb
    have sp2 := cp ▸ hside y z hyz p hp
    have Dx := hdom x hx
    have Dy := hdom y hy
    have Dz := hdom z hz
    rcases Dy.1.lt_or_eq with h1 | h1
    · by_cases hya : y = a
      · subst hya
        rw [ca] at sb1 l1
        exact absurd (no_peak_a hAB Dx sb1) (not_le.2 l1)
      · rcases Dy.2.1.lt_or_eq with h2 | h2
        · exact hidden Dy Dz (fun e => hyz.2.2.1 (cinj y hy z hz e)) h1 (Or.inl h2) (hE y hy hya h1)
            sa2 sb2 sp2
        · rcases (show (c y).1 ≤ 1 by linarith [Dy.2.2.1]).lt_or_eq with h3 | h3
          · exact no_peak_lower hd0 Dx Dz h1 h3 h2.symm sa1 sb1 sp1 (hside x y hxy z hz) sb2 sp2 sa2 l1 l2
          · exact hidden Dy Dz (fun e => hyz.2.2.1 (cinj y hy z hz e)) h1 (Or.inr h3) (hE y hy hya h1)
              sa2 sb2 sp2
    · refine hyt (istop y hy (fun t ht ht0 => ?_) h1.symm)
      have Dt := hdom t ht
      rcases le_total (c y).2.1 (c t).2.1 with h | h
      · rcases (show (c y).2.1 ≤ 1 by linarith [Dy.2.2.1]).lt_or_eq with h3 | h3
        · exact upper_right hd0 Dz h1.symm h3 sb2 sa2 (hside y z hyz t ht) ht0 h l2
        · exact upper_left hd0 Dx h1.symm (by linarith) sp1 sa1 (hside x y hxy t ht) ht0
            (by linarith [Dt.1, Dt.2.2.1]) l1
      · rcases Dy.2.1.lt_or_eq with h3 | h3
        · exact upper_left hd0 Dx h1.symm h3 sp1 sa1 (hside x y hxy t ht) ht0 h l1
        · exact upper_right hd0 Dz h1.symm (by linarith) sb2 sa2 (hside y z hyz t ht) ht0
            (by linarith [Dt.2.1]) l2

/-! ### The statements of `MinimalityExtra.lean` -/

/-- No three vertices are on a line. -/
theorem cross_ne_zero_of_convexIndependent {V : Finset ℝ³} (hV : ConvexIndependent ℝ ((↑) : V → ℝ³)) :
    ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0 := by
  -- no vertex is on a segment between two others
  have key : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, y ≠ x → z ≠ x → x ∉ segment ℝ y z := by
    intro x hx y hy z hz h1 h2 h
    have h3 : x ∉ convexHull ℝ ((V : Set ℝ³) \ {x}) :=
      (convexIndependent_set_iff_notMem_convexHull_sdiff (s := (V : Set ℝ³))).1 hV x hx
    apply h3
    exact segment_subset_convexHull (by simp [hy, h1]) (by simp [hz, h2]) h
  intro x hx y hy z hz h1 h2 h3 h0
  have hyx : y - x ≠ 0 := sub_ne_zero.2 h1.symm
  obtain ⟨t, ht⟩ : ∃ t : ℝ, z - x = t • (y - x) := ⟨_, eq_smul_of_cross_eq_zero hyx h0⟩
  have hz' : z = x + t • (y - x) := by rw [← ht]; abel
  rcases lt_or_ge t 0 with h | h
  · refine key x hx y hy z hz h1.symm h2.symm ⟨-t / (1 - t), 1 / (1 - t), ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg (by linarith) (by linarith)
    · rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring
    · have : (1 - t) ≠ 0 := by linarith
      rw [hz']
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp; ring
  rcases le_or_gt t 1 with h' | h'
  · refine key z hz x hx y hy h2 h3 ⟨1 - t, t, by linarith, h, by ring, ?_⟩
    rw [hz']; module
  · refine key y hy x hx z hz h1 h3.symm ⟨1 - 1 / t, 1 / t, ?_, by positivity, by ring, ?_⟩
    · have : 1 / t ≤ 1 := by rw [div_le_one (by linarith)]; exact h'.le
      linarith
    · have : t ≠ 0 := by linarith
      rw [hz']
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp; ring

theorem det3_ne_zero_of_linearIndependent {A B C : ℝ³} (h : LinearIndependent ℝ ![A, B, C]) :
    det3 A B C ≠ 0 := by
  intro h0
  have h4 := h.map' (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap (LinearMap.ker_eq_bot.2
    (EuclideanSpace.equiv (Fin 3) ℝ).injective)
  have h5 : (Matrix.of ![(A : Fin 3 → ℝ), B, C]).det ≠ 0 := by
    have h6 : LinearIndependent ℝ (Matrix.of ![(A : Fin 3 → ℝ), B, C]).row := by
      convert h4 using 1
      ext i j; fin_cases i <;> rfl
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 h6)).ne_zero
  apply h5
  rw [Matrix.det_fin_three]
  rw [det3_expand] at h0
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination h0

/-- Coordinates in the frame `A`, `B`, `C`. -/
theorem exists_coords {A B C : ℝ³} (h : det3 A B C ≠ 0) (v : ℝ³) :
    ∃ x y z : ℝ, v = x • A + y • B + z • C := by
  refine ⟨det3 v B C / det3 A B C, det3 A v C / det3 A B C, det3 A B v / det3 A B C, ?_⟩
  have key : det3 A B C • v = det3 v B C • A + det3 A v C • B + det3 A B v • C := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det3_expand]
    fin_cases i <;> simp <;> ring
  have := congrArg (fun t => (det3 A B C)⁻¹ • t) key
  simp only [smul_smul, inv_mul_cancel₀ h, one_smul, smul_add] at this
  simpa only [div_eq_inv_mul] using this

/-- The shadow along `pq` is the triangle `pab`, no vertex is below the side `ab`, and `a` and `b` have different
heights. It is enough that no three points of `V` are on a line. -/
theorem hasInwardMotion_of_edgeShadow {V : Finset ℝ³} {p q a b : ℝ³} (hp : p ∈ V) (hq : q ∈ V)
    (ha : a ∈ V) (hb : b ∈ V) (hD : det3 (a - p) (b - p) (q - p) ≠ 0)
    (hline : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → cross (y - x) (z - x) ≠ 0)
    (hV : ∀ v ∈ V, ∃ x y z : ℝ, v - p = x • (a - p) + y • (b - p) + z • (q - p) ∧
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ (x + y = 1 → 0 ≤ z))
    (hab : ⟪a - b, q - p⟫ ≠ 0) : HasInwardMotion V := by
  classical
  have hV' : ∀ v : ℝ³, ∃ c : ℝ × ℝ × ℝ, v ∈ V →
      v - p = c.1 • (a - p) + c.2.1 • (b - p) + c.2.2 • (q - p) ∧ Dom c := by
    intro v
    by_cases hv : v ∈ V
    · obtain ⟨x, y, z, h, h'⟩ := hV v hv
      exact ⟨(x, y, z), fun _ => ⟨h, h'⟩⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using hV'
  rw [inner_sub_left] at hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact hasInwardMotion_of_coords hp hq ha hb hD hline c (fun v hv => (hc v hv).1)
      (fun v hv => (hc v hv).2) (by linarith)
  · refine hasInwardMotion_of_coords hp hq hb ha (by rw [det3_swap]; exact neg_ne_zero.2 hD) hline
      (fun v => ((c v).2.1, (c v).1, (c v).2.2)) (fun v hv => ?_) (fun v hv => ?_) (by linarith)
    · rw [(hc v hv).1]; module
    · obtain ⟨h1, h2, h3, h4⟩ := (hc v hv).2
      exact ⟨h2, h1, by simp only; linarith, fun e => h4 (by simp only at e; linarith)⟩

theorem _root_.MinimalityExtra.triangularEdgeShadowIsLocallyRupert :
    MinimalityExtra.TriangularEdgeShadowIsLocallyRupert := by
  intro V p q a b hp hq ha hb hci hai hV hab
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).1 hai
  have h3 : LinearIndependent ℝ ![a - p, b - p, q - p] := by
    have := hli.comp (fun i : Fin 3 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin 4 // x ≠ 0}))
      (fun i j hij => by simpa using hij)
    convert this using 1
    ext i : 1; fin_cases i <;> rfl
  refine (hasInwardMotion_of_edgeShadow hp hq ha hb (det3_ne_zero_of_linearIndependent h3)
    (cross_ne_zero_of_convexIndependent hci) (fun v hv => ?_) hab).isLocallyRupert
  obtain ⟨y, hy, t, hvt, ht⟩ := hV v hv
  rw [convexHull_insert (by simp), convexHull_pair] at hy
  simp only [convexJoin_singleton_left, Set.mem_iUnion₂] at hy
  obtain ⟨y', ⟨m, n, hm, hn, hmn, rfl⟩, ⟨r, s, hr, hs, hrs, rfl⟩⟩ := hy
  have hs' : s = 1 - r := by linarith
  have hn' : n = 1 - m := by linarith
  refine ⟨s * m, s * n, t, ?_, by positivity, by positivity, ?_, fun h => ht ?_⟩
  · rw [hvt, hs', hn']; module
  · nlinarith
  · have : s = 1 := by rw [← mul_add, hmn, mul_one] at h; exact h
    have hr0 : r = 0 := by linarith
    exact ⟨m, n, hm, hn, hmn, by rw [this, hr0]; simp⟩

theorem _root_.MinimalityExtra.twoFacesWithAllVerticesIsLocallyRupert :
    MinimalityExtra.TwoFacesWithAllVerticesIsLocallyRupert := by
  classical
  intro V φ ψ p q hci hp hq hpq φp φq ψp ψq hV htie
  -- values in terms of the linear parts
  have hφ : ∀ v, φ v = φ.linear (v - p) := fun v => by
    have := φ.linear_apply_vsub v p
    simp only [vsub_eq_sub] at this
    rw [this, φp, sub_zero]
  have hψ : ∀ v, ψ v = ψ.linear (v - p) := fun v => by
    have := ψ.linear_apply_vsub v p
    simp only [vsub_eq_sub] at this
    rw [this, ψp, sub_zero]
  -- the farthest vertices, and among them the lowest
  have far : ∀ χ : ℝ³ →ᵃ[ℝ] ℝ, ∃ a ∈ V, (∀ v ∈ V, χ a ≤ χ v) ∧
      ∀ v ∈ V, χ v = χ a → ⟪a, q - p⟫ ≤ ⟪v, q - p⟫ := by
    intro χ
    obtain ⟨a₀, h0, hmin⟩ := exists_min_image V χ ⟨p, hp⟩
    obtain ⟨a, h1, h2⟩ := exists_min_image (V.filter fun v => χ v = χ a₀) (fun v => ⟪v, q - p⟫)
      ⟨a₀, by simp [h0]⟩
    obtain ⟨h1, h3⟩ := mem_filter.1 h1
    exact ⟨a, h1, fun v hv => h3 ▸ hmin v hv, fun v hv h => h2 v (mem_filter.2 ⟨hv, h.trans h3⟩)⟩
  obtain ⟨a, ha, amin, alow⟩ := far ψ
  obtain ⟨b, hb, bmin, blow⟩ := far φ
  -- neither face contains all the vertices: otherwise `a = b` would be allowed in `htie`
  have hψa : ψ a < 0 := by
    refine lt_of_le_of_ne (hV a ha).2.1 fun h => ?_
    refine htie b hb b hb (fun v hv => ?_) bmin (by simp)
    have h1 : ∀ v ∈ V, ψ v = 0 := fun v hv => le_antisymm (hV v hv).2.1 (h ▸ amin v hv)
    rw [h1 b hb, h1 v hv]
  have hφb : φ b < 0 := by
    refine lt_of_le_of_ne (hV b hb).1 fun h => ?_
    refine htie a ha a ha amin (fun v hv => ?_) (by simp)
    have h1 : ∀ v ∈ V, φ v = 0 := fun v hv => le_antisymm (hV v hv).1 (h ▸ bmin v hv)
    rw [h1 a ha, h1 v hv]
  have hφa : φ a = 0 := (hV a ha).2.2.resolve_right hψa.ne
  have hψb : ψ b = 0 := (hV b hb).2.2.resolve_left hφb.ne
  have lφ : ∀ x y z : ℝ, φ.linear (x • (a - p) + y • (b - p) + z • (q - p)) = y * φ b := by
    intro x y z
    simp only [map_add, map_smul, ← hφ, hφa, φq, smul_eq_mul]; ring
  have lψ : ∀ x y z : ℝ, ψ.linear (x • (a - p) + y • (b - p) + z • (q - p)) = x * ψ a := by
    intro x y z
    simp only [map_add, map_smul, ← hψ, hψb, ψq, smul_eq_mul]; ring
  have hD : det3 (a - p) (b - p) (q - p) ≠ 0 := by
    apply det3_ne_zero_of_linearIndependent
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 := lφ (g 0) (g 1) (g 2)
    have e0 := lψ (g 0) (g 1) (g 2)
    rw [hg, map_zero] at e0 e1
    have g1 : g 1 = 0 := (mul_eq_zero.1 e1.symm).resolve_right hφb.ne
    have g0 : g 0 = 0 := (mul_eq_zero.1 e0.symm).resolve_right hψa.ne
    rw [g0, g1, zero_smul, zero_smul, zero_add, zero_add] at hg
    have g2 : g 2 = 0 := (smul_eq_zero.1 hg).resolve_right (sub_ne_zero.2 hpq.symm)
    intro i; fin_cases i <;> assumption
  have hdd : 0 < ⟪q - p, q - p⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hpq.symm)
  refine (hasInwardMotion_of_edgeShadow hp hq ha hb hD (cross_ne_zero_of_convexIndependent hci)
    (fun v hv => ?_) (htie a ha b hb amin bmin)).isLocallyRupert
  obtain ⟨x, y, z, h⟩ := exists_coords hD (v - p)
  have eφ : φ v = y * φ b := by rw [hφ, h, lφ]
  have eψ : ψ v = x * ψ a := by rw [hψ, h, lψ]
  have hx0 : 0 ≤ x := by by_contra hc; nlinarith [(hV v hv).2.1]
  have hy0 : 0 ≤ y := by by_contra hc; nlinarith [(hV v hv).1]
  have hx1 : x ≤ 1 := by by_contra hc; nlinarith [amin v hv]
  have hy1 : y ≤ 1 := by by_contra hc; nlinarith [bmin v hv]
  have hz : ∀ e : ℝ³, v - e = z • (q - p) → ⟪e, q - p⟫ ≤ ⟪v, q - p⟫ → 0 ≤ z := by
    intro e he hle
    have h1 : ⟪v - e, q - p⟫ = z * ⟪q - p, q - p⟫ := by rw [he, real_inner_smul_left]
    rw [inner_sub_left] at h1
    by_contra hc
    nlinarith
  refine ⟨x, y, z, h, hx0, hy0, ?_, fun hxy => ?_⟩
  · rcases (hV v hv).2.2 with h0 | h0
    · have : y = 0 := (mul_eq_zero.1 (eφ.symm.trans h0)).resolve_right hφb.ne
      linarith
    · have : x = 0 := (mul_eq_zero.1 (eψ.symm.trans h0)).resolve_right hψa.ne
      linarith
  · rcases (hV v hv).2.2 with h0 | h0
    · have y0 : y = 0 := (mul_eq_zero.1 (eφ.symm.trans h0)).resolve_right hφb.ne
      have x1 : x = 1 := by linarith
      refine hz a ?_ (alow v hv (by rw [eψ, x1, one_mul]))
      rw [x1, y0] at h
      calc v - a = (v - p) - (a - p) := by abel
        _ = _ := by rw [h]; module
    · have x0 : x = 0 := (mul_eq_zero.1 (eψ.symm.trans h0)).resolve_right hψa.ne
      have y1 : y = 1 := by linarith
      refine hz b ?_ (blow v hv (by rw [eφ, y1, one_mul]))
      rw [x0, y1] at h
      calc v - b = (v - p) - (b - p) := by abel
        _ = _ := by rw [h]; module

end Minimality.EdgeShadow

end
