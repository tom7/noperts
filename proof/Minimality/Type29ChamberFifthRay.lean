module

public import Minimality.Type29ChamberCapFive
public import Rupert.Equivalences.RupertEquivRupertSet

@[expose] public section

/-! The fixed-slope intervals of cap distances below the fifth-edge wall. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.H29K1 Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

/-- Moving the cap along a fixed ray from vertex 5 preserves the
normalized fifth-edge view. -/
theorem fifthEdge_eq_smul_of_slope (N : NF29 x) :
    x 5 - x 6 = N.s •
      ((x 1 - x 4) + ((1 - N.t) / N.s) • (x 5 - x 1)) := by
  have h : N.s * ((1 - N.t) / N.s) = 1 - N.t := by field_simp [N.hs.ne']
  rw [smul_add, smul_smul, h]
  nf29_vec N

/-- For a positive distance and a slope between the two horizontal
edge directions, the facet bounds are equivalent to the cap inequalities. -/
theorem fifthEdge_cap_on_ray_iff (N : NF29 x) {r s : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hs : 0 < s) :
    let t := 1 - r * s
    (0 < t ∧ 1 < s + t ∧
      0 < (1 - N.b0 - N.h0) * s + N.a0 * (t - 1) ∧
      0 < N.b2 * s + (N.del2 + N.b2) * t - N.b2 ∧
      0 < N.D02 + s * N.dG4 + t * N.dG) ↔
    (0 < 1 - N.b0 - N.h0 - r * N.a0 ∧
      s < N.del2 / (r * N.del2 - (1 - r) * N.b2) ∧
      (N.dG4 < r * N.dG → s < N.DG5 / (r * N.dG - N.dG4))) := by
  let t := 1 - r * s
  have hd : 0 < N.del2 := by dsimp [NF29.del2]; linarith [N.t345_2]
  have hD : 0 < r * N.del2 - (1 - r) * N.b2 :=
    sub_pos.mpr ((mul_neg_of_pos_of_neg (sub_pos.mpr hr') N.hb2).trans (mul_pos hr hd))
  have hDG5 : 0 < N.DG5 := N.hDG5
  have hst : 1 < s + t := by
    have hh := mul_pos (sub_pos.mpr hr') hs
    dsimp [t]
    nlinarith only [hh]
  have h035 : (1 - N.b0 - N.h0) * s + N.a0 * (t - 1) =
      s * (1 - N.b0 - N.h0 - r * N.a0) := by dsimp [t]; ring
  have h234 : N.b2 * s + (N.del2 + N.b2) * t - N.b2 =
      N.del2 - s * (r * N.del2 - (1-r) * N.b2) := by dsimp [t]; ring
  have h023 : N.D02 + s * N.dG4 + t * N.dG =
      N.DG5 - s * (r * N.dG - N.dG4) := by dsimp [t, NF29.DG5]; ring
  change (0 < t ∧ 1 < s + t ∧ _ ∧ _ ∧ _) ↔ _
  rw [h035, h234, h023, mul_pos_iff_of_pos_left hs]
  simp only [sub_pos]
  rw [← lt_div_iff₀ hD]
  constructor
  · rintro ⟨_, _, h₁, h₂, h₃⟩
    exact ⟨h₁, h₂, fun h => (lt_div_iff₀ (sub_pos.mpr h)).2 h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have ht : 0 < t := by
      have hp := (lt_div_iff₀ hD).1 h₂
      have hn := mul_neg_of_pos_of_neg (sub_pos.mpr hr') N.hb2
      have hh := mul_neg_of_pos_of_neg hs hn
      apply pos_of_mul_pos_left _ hd.le
      dsimp [t]
      nlinarith only [hp, hh]
    refine ⟨ht, hst, h₁, h₂, ?_⟩
    by_cases h : N.dG4 < r * N.dG
    · exact (lt_div_iff₀ (sub_pos.mpr h)).1 (h₃ h)
    · exact (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (le_of_not_gt h))).trans_lt hDG5


/-- For fixed slope and fixed vertices 0–5, the strict cap facet
conditions reduce to one slope inequality and two affine bounds on
the cap distance parameter. -/
theorem fifthEdge_cap_interval (N : NF29 x) (ht : N.t < 1) :
    let r := (1 - N.t) / N.s
    0 < r ∧ r < 1 ∧
    0 < 1 - N.b0 - N.h0 - r * N.a0 ∧
    N.s < N.del2 / (r * N.del2 - (1 - r) * N.b2) ∧
    (N.dG4 < r * N.dG → N.s < N.DG5 / (r * N.dG - N.dG4)) := by
  let r := (1 - N.t) / N.s
  have hr : 0 < r := div_pos (sub_pos.mpr ht) N.hs
  have hr' : r < 1 := (div_lt_one N.hs).2 (by linarith [N.hst])
  have ht' : 1 - r * N.s = N.t := by
    dsimp [r]
    field_simp [N.hs.ne']
    ring
  refine ⟨hr, hr', (fifthEdge_cap_on_ray_iff N hr hr' N.hs).1 ?_⟩
  simp only [ht']
  exact ⟨N.ht, N.hst, by linarith only [N.d035],
    by dsimp [NF29.del2]; nlinarith only [N.d234], N.d023⟩

/-- With vertex 6 placed at `x 5 - s • w`, obtuseness is the
intersection of two half-lines and one convex quadratic sublevel set. -/
theorem ob6_at_fifth_ray_iff (w : ℝ³) (s : ℝ) (hs : 0 < s)
    (hx : x 6 = x 5 - s • w) :
    let c := ⟪w, w⟫
    let A := ⟪x 3 - x 5, w⟫
    let B := ⟪x 4 - x 5, w⟫
    OB6 x ↔
      ⟪x 3 - x 5, x 4 - x 5⟫ + s * (A + B) + s ^ 2 * c ≤ 0 ∧
      A + s * c ≤ 0 ∧ B + s * c ≤ 0 := by
  have hv : ∀ i : Fin 7, x i - x 6 = (x i - x 5) + s • w := by
    intro i
    rw [hx]
    abel
  unfold OB6
  rw [hv 3, hv 4, hv 5, sub_self, zero_add]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm w (x 4 - x 5)]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨by linarith only [h₁], ?_, ?_⟩
    · apply nonpos_of_mul_nonpos_right _ hs
      nlinarith only [h₂]
    · apply nonpos_of_mul_nonpos_right _ hs
      nlinarith only [h₃]
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith only [h₁],
      by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs.le h₂],
      by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hs.le h₃]⟩

/-- The admissible obtuse cap distances on any ray form an interval. -/
theorem convex_ob6_fifth_ray (w : ℝ³) :
    Convex ℝ {s : ℝ | 0 < s ∧ OB6 (Function.update x 6 (x 5 - s • w))} := by
  let A := ⟪x 3 - x 5, w⟫
  let B := ⟪x 4 - x 5, w⟫
  let C := ⟪x 3 - x 5, x 4 - x 5⟫
  let c := ⟪w, w⟫
  have h (s : ℝ) (hs : 0 < s) : OB6 (Function.update x 6 (x 5 - s • w)) ↔
      C + s * (A + B) + s ^ 2 * c ≤ 0 ∧ A + s * c ≤ 0 ∧ B + s * c ≤ 0 := by
    simpa [A, B, C, c, Function.update_of_ne (by decide : (3 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6)] using
      ob6_at_fifth_ray_iff (x := Function.update x 6 (x 5 - s • w)) w s hs
        (by simp)
  intro s hs t ht a b ha hb hab
  obtain ⟨hs₀, hs⟩ := hs
  obtain ⟨ht₀, ht⟩ := ht
  have hp : 0 < a * s + b * t := by
    rcases ha.eq_or_lt with hz | hz
    · have hb' : 0 < b := by linarith
      simpa [← hz] using mul_pos hb' ht₀
    · exact add_pos_of_pos_of_nonneg (mul_pos hz hs₀) (mul_nonneg hb ht₀.le)
  obtain ⟨hs₁, hs₂, hs₃⟩ := (h s hs₀).1 hs
  obtain ⟨ht₁, ht₂, ht₃⟩ := (h t ht₀).1 ht
  refine ⟨hp, (h _ hp).2 ⟨?_, ?_, ?_⟩⟩
  · have hd : 0 ≤ a * b * (s - t)^2 * c :=
      mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)) (real_inner_self_nonneg)
    have he : a * s ^ 2 * c + b * t ^ 2 * c - (a*s+b*t)^2*c =
        a*b*(s-t)^2*c := by
      linear_combination -(a*s^2*c+b*t^2*c) * hab
    nlinarith only [hd, he, mul_nonpos_of_nonneg_of_nonpos ha hs₁,
      mul_nonpos_of_nonneg_of_nonpos hb ht₁, congrArg (fun z : ℝ => C * z) hab]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hs₂,
      mul_nonpos_of_nonneg_of_nonpos hb ht₂, congrArg (fun z : ℝ => A * z) hab]
  · nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hs₃,
      mul_nonpos_of_nonneg_of_nonpos hb ht₃, congrArg (fun z : ℝ => B * z) hab]

/-- The cap distance parameters satisfying the two variable facet
bounds and the three obtuse angle inequalities, for a fixed slope. -/
def fifthEdgeCapDistances (N : NF29 x) (r : ℝ) : Set ℝ :=
  {s | (0 < s ∧ OB6 (Function.update x 6
      (x 5 - s • ((x 1 - x 4) + r • (x 5 - x 1))))) ∧
    s < N.del2 / (r * N.del2 - (1 - r) * N.b2) ∧
    (N.dG4 < r * N.dG → s < N.DG5 / (r * N.dG - N.dG4))}

/-- The two variable cap constraints and obtuseness cut out a single
interval of distances along a fixed fifth-edge ray. -/
theorem convex_fifthEdge_cap_distances (N : NF29 x) (r : ℝ) :
    Convex ℝ (fifthEdgeCapDistances N r) := by
  by_cases hg : N.dG4 < r * N.dG
  · simp only [fifthEdgeCapDistances, hg, true_implies]
    exact (convex_ob6_fifth_ray _).inter ((convex_Iio _).inter (convex_Iio _))
  · simp only [fifthEdgeCapDistances, hg, false_implies, and_true]
    exact (convex_ob6_fifth_ray _).inter (convex_Iio _)

theorem mem_fifthEdgeCapDistances (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    N.s ∈ fifthEdgeCapDistances N ((1 - N.t) / N.s) := by
  obtain ⟨_, _, _, h234, h023⟩ := fifthEdge_cap_interval N ht
  have hx := congrArg (fun v : ℝ³ => x 5 - v) (fifthEdge_eq_smul_of_slope N)
  rw [sub_sub_cancel] at hx
  exact ⟨⟨N.hs, by simpa only [← hx, Function.update_eq_self] using hOB⟩, h234, h023⟩

/-- The lower endpoint is zero exactly when the fixed angle 354 is
nonacute. Otherwise the lower endpoint makes the angle 364 right. -/
theorem fifthEdge_near_endpoint (N : NF29 x) {r : ℝ}
    (hne : (fifthEdgeCapDistances N r).Nonempty) :
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let a := sInf (fifthEdgeCapDistances N r)
    let C := ⟪x 3 - x 5, x 4 - x 5⟫
    (a = 0 ∧ C ≤ 0) ∨
      (0 < a ∧ 0 < C ∧
        ⟪x 3 - (x 5 - a • w), x 4 - (x 5 - a • w)⟫ = 0) := by
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  let a := sInf D
  let C := ⟪x 3 - x 5, x 4 - x 5⟫
  let A := ⟪x 3 - x 5, w⟫
  let B := ⟪x 4 - x 5, w⟫
  let c := ⟪w, w⟫
  let q : ℝ → ℝ := fun s => C + s * (A+B) + s^2*c
  have hc : 0 ≤ c := real_inner_self_nonneg
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hD : BddBelow D := ⟨0, fun _ hs => hs.1.1.le⟩
  have ha : 0 ≤ a := le_csInf hne fun _ hs => hs.1.1.le
  have ⟨t, ht⟩ := hne
  have ht₀ : 0 < t := ht.1.1
  have hat : a ≤ t := csInf_le hD ht
  have hob (s : ℝ) (hs : 0 < s) :
      OB6 (Function.update x 6 (x 5 - s • w)) ↔
        q s ≤ 0 ∧ A + s*c ≤ 0 ∧ B + s*c ≤ 0 := by
    simpa [q, A, B, C, c, Function.update_of_ne (by decide : (3 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6)] using
      ob6_at_fifth_ray_iff (x := Function.update x 6 (x 5 - s • w)) w s hs (by simp)
  have haq : q a ≤ 0 := by
    have hclosed : IsClosed {s | q s ≤ 0} := isClosed_le hq continuous_const
    have hsub : D ⊆ {s | q s ≤ 0} := fun s hs => ((hob s hs.1.1).1 hs.1.2).1
    exact closure_minimal hsub hclosed (csInf_mem_closure hne hD)
  obtain ⟨htq, htA, htB⟩ := (hob t ht₀).1 ht.1.2
  have hmem {s : ℝ} (hs : 0 < s) (hst : s ≤ t) (hsq : q s ≤ 0) : s ∈ D := by
    have hsc := mul_le_mul_of_nonneg_right hst hc
    exact ⟨⟨hs, (hob s hs).2 ⟨hsq, by linarith, by linarith⟩⟩,
      hst.trans_lt ht.2.1, fun h => hst.trans_lt (ht.2.2 h)⟩
  by_cases hC : C ≤ 0
  · left
    refine ⟨le_antisymm ?_ ha, hC⟩
    by_contra! ha'
    let s := a/2
    have hs : 0 < s := half_pos ha'
    have hst : s ≤ t := by dsimp [s]; linarith
    have hq' : q s ≤ 0 := by
      have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) hC
      have h₂ := mul_nonpos_of_nonneg_of_nonpos hs.le htq
      have h₃ := mul_nonneg (mul_nonneg (mul_nonneg hs.le ht₀.le) (sub_nonneg.mpr hst)) hc
      apply nonpos_of_mul_nonpos_left _ ht₀
      dsimp [q] at *
      nlinarith only [h₁, h₂, h₃]
    have := csInf_le hD (hmem hs hst hq')
    dsimp [s] at this
    linarith
  · right
    have ha' : 0 < a := by
      rcases ha.eq_or_lt with hz | hp
      · have he : q a = C := by simp [← hz, q]
        exact (hC (he ▸ haq)).elim
      · exact hp
    have he : q a = 0 := by
      by_contra hn
      have hopen : IsOpen {s | q s < 0} := isOpen_lt hq continuous_const
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen a (lt_of_le_of_ne haq hn)
      let δ := min a ε / 2
      have hδ : 0 < δ := half_pos (lt_min ha' hε)
      have hδa : δ < a := (half_lt_self (lt_min ha' hε)).trans_le (min_le_left _ _)
      have hδε : δ < ε := (half_lt_self (lt_min ha' hε)).trans_le (min_le_right _ _)
      have hdist : a - δ ∈ Metric.ball a ε := by
        rw [Metric.mem_ball, Real.dist_eq, show a - δ - a = -δ by ring,
          abs_neg, abs_of_pos hδ]
        exact hδε
      have hsmall := csInf_le hD (hmem (sub_pos.mpr hδa)
        ((sub_le_self a hδ.le).trans hat) (hball hdist).le)
      linarith
    refine ⟨ha', lt_of_not_ge hC, ?_⟩
    have hvec (i : Fin 7) : x i - (x 5 - a • w) = (x i - x 5) + a • w := by abel
    rw [hvec 3, hvec 4]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (x 4 - x 5) w]
    dsimp [q, A, B, C, c] at he
    linear_combination he

/-- The far endpoint is on one of the two facet walls or one of
the three right-angle walls. Several walls can be active at once. -/
def FifthEdgeFarBoundary (N : NF29 x) (r : ℝ) : Prop :=
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let b := sSup (fifthEdgeCapDistances N r)
    let y := x 5 - b • w
    let L234 := N.del2 / (r * N.del2 - (1-r) * N.b2)
    let L023 := N.DG5 / (r * N.dG - N.dG4)
    let e := N.dG4 < r * N.dG
    0 < b ∧ OB6 (Function.update x 6 y) ∧ b ≤ L234 ∧ (e → b ≤ L023) ∧
      (b = L234 ∨ (e ∧ b = L023) ∨
        ⟪x 3 - y, x 4 - y⟫ = 0 ∨ ⟪x 3 - y, x 5 - y⟫ = 0 ∨
        ⟪x 4 - y, x 5 - y⟫ = 0)

/-- The far endpoint satisfies every weak bound and has an active wall. -/
theorem fifthEdge_far_endpoint (N : NF29 x) {r : ℝ}
    (hne : (fifthEdgeCapDistances N r).Nonempty) : FifthEdgeFarBoundary N r := by
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  let b := sSup D
  let y : ℝ → ℝ³ := fun s => x 5 - s • w
  let L234 := N.del2 / (r * N.del2 - (1-r) * N.b2)
  let L023 := N.DG5 / (r * N.dG - N.dG4)
  let e := N.dG4 < r * N.dG
  let p : Fin 3 → ℝ → ℝ :=
    ![fun s => ⟪x 3 - y s, x 4 - y s⟫, fun s => ⟪x 3 - y s, x 5 - y s⟫,
      fun s => ⟪x 4 - y s, x 5 - y s⟫]
  have hp (i : Fin 3) : Continuous (p i) := by
    fin_cases i <;> dsimp [p, y] <;> fun_prop
  have hOB (s : ℝ) : OB6 (Function.update x 6 (y s)) ↔ ∀ i, p i s ≤ 0 := by
    unfold OB6
    simp [p, Fin.forall_fin_succ]
  have hupper : BddAbove D := ⟨L234, fun _ hs => hs.2.1.le⟩
  have ⟨s, hs⟩ := hne
  have hb : 0 < b := hs.1.1.trans_le (le_csSup hupper hs)
  have h234 : b ≤ L234 := csSup_le hne fun _ hs => hs.2.1.le
  have h023 (h : e) : b ≤ L023 := csSup_le hne fun _ hs => (hs.2.2 h).le
  have hpb (i : Fin 3) : p i b ≤ 0 := by
    have hsub : D ⊆ {s | p i s ≤ 0} := fun s hs => (hOB s).1 hs.1.2 i
    exact closure_minimal hsub (isClosed_le (hp i) continuous_const) (csSup_mem_closure hne hupper)
  refine ⟨hb, (hOB b).2 hpb, h234, h023, ?_⟩
  change b = L234 ∨ (e ∧ b = L023) ∨ p 0 b = 0 ∨ p 1 b = 0 ∨ p 2 b = 0
  by_contra! hn
  let U : Set ℝ := {s | s < L234 ∧ (e → s < L023)} ∩ ⋂ i, {s | p i s < 0}
  have hU : IsOpen U := by
    apply IsOpen.inter _ (isOpen_iInter_of_finite fun i => isOpen_lt (hp i) continuous_const)
    by_cases he : e
    · simp only [he, true_implies]
      exact (isOpen_Iio (a := L234)).inter (isOpen_Iio (a := L023))
    · simp only [he, false_implies, and_true]
      exact isOpen_Iio (a := L234)
  have hUb : b ∈ U := by
    refine ⟨⟨lt_of_le_of_ne h234 hn.1, fun he => lt_of_le_of_ne (h023 he) (hn.2.1 he)⟩, ?_⟩
    apply Set.mem_iInter.mpr
    intro i
    apply lt_of_le_of_ne (hpb i)
    fin_cases i
    · exact hn.2.2.1
    · exact hn.2.2.2.1
    · exact hn.2.2.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU b hUb
  have hz : b + ε/2 ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, Real.dist_eq, show b + ε/2 - b = ε/2 by ring,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨⟨hz234, hz023⟩, hzp⟩ := hball hz
  have hzD : b + ε/2 ∈ D := by
    refine ⟨⟨by linarith, (hOB _).2 (fun i => ?_)⟩, hz234, hz023⟩
    have hi : p i (b + ε/2) < 0 := Set.mem_iInter.mp hzp i
    exact hi.le
  have := le_csSup hupper hzD
  linarith

/-- Normalizing the ray separates the facing signs from the cap
distance. The signed forms are the two linear functions of slope. -/
theorem fifthEdge_normalized_facing_forms (N : NF29 x) :
    let r := (1 - N.t) / N.s
    N.s * N.P5 - (1 - N.t) * N.P4 = N.s * (N.P5 - r * N.P4) ∧
    N.s * N.dG4 - (1 - N.t) * N.dG = N.s * (N.dG4 - r * N.dG) := by
  let r := (1 - N.t) / N.s
  have h : N.s * r = 1 - N.t := by dsimp [r]; field_simp [N.hs.ne']
  constructor
  · linear_combination N.P4 * h
  · linear_combination N.dG * h

/-- The hull as the cap moves along a ray from vertex 5. -/
def fifthRayHull (x : Fin 7 → ℝ³) (w : ℝ³) (s : ℝ) : Set ℝ³ :=
  convexHull ℝ (Set.range (Function.update x 6 (x 5 - s • w)))

theorem fifthRayHull_subset (w : ℝ³) {s T : ℝ} (hs : 0 ≤ s) (hst : s ≤ T) :
    fifthRayHull x w s ⊆ fifthRayHull x w T := by
  by_cases heq : s = T
  · subst T
    exact Set.Subset.rfl
  have hT : 0 < T := hs.trans_lt (lt_of_le_of_ne hst heq)
  let y := Function.update x 6 (x 5 - s • w)
  let z := Function.update x 6 (x 5 - T • w)
  change convexHull ℝ (Set.range y) ⊆ convexHull ℝ (Set.range z)
  apply convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 6
  · subst i
    have h5 : x 5 ∈ convexHull ℝ (Set.range z) :=
      subset_convexHull ℝ _ ⟨5, by simp [z]⟩
    have h6 : x 5 - T • w ∈ convexHull ℝ (Set.range z) :=
      subset_convexHull ℝ _ ⟨6, by simp [z]⟩
    have hcomb := (convex_convexHull ℝ (Set.range z)) h5 h6
      (sub_nonneg.mpr ((div_le_one hT).2 hst)) (div_nonneg hs hT.le)
      (sub_add_cancel 1 (s / T))
    have he : (1 - s/T) • x 5 + (s/T) • (x 5 - T • w) = x 5 - s • w := by
      rw [smul_sub, smul_smul, div_mul_cancel₀ _ hT.ne']
      module
    simpa only [he, y, Function.update_self] using hcomb
  · exact subset_convexHull ℝ _ ⟨i, by simp [y, z, Function.update_of_ne hi]⟩

/-- A fit from the upper endpoint to the lower endpoint certifies
every cap in the band, allowing vertex 6 in the outer shadow. -/
theorem rupert_fifth_ray_of_band (w : ℝ³) {a s b : ℝ}
    (ha : 0 ≤ a) (has : a ≤ s) (hsb : s ≤ b)
    (hfit : IsRupertPair (fifthRayHull x w b) (fifthRayHull x w a)) :
    IsRupert (Finset.univ.image (Function.update x 6 (x 5 - s • w))) := by
  classical
  let y := Function.update x 6 (x 5 - s • w)
  have hrange : (↑(Finset.univ.image y) : Set ℝ³) = Set.range y := by
    ext p
    simp
  apply (rupert_iff_rupert_set _).2
  rw [hrange]
  have hin := fifthRayHull_subset (x := x) w (ha.trans has) hsb
  have hout := fifthRayHull_subset (x := x) w ha has
  obtain ⟨R, hR, d, Q, hQ, h⟩ := hfit
  refine ⟨R, hR, d, Q, hQ, ?_⟩
  exact (closure_mono (Set.image_mono hin)).trans (h.trans (interior_mono (Set.image_mono hout)))

/-- The zero-distance hull is exactly the hull of the six fixed vertices. -/
theorem fifthRayHull_zero (w : ℝ³) :
    fifthRayHull x w 0 = convexHull ℝ (x '' {i | i ≠ 6}) := by
  have he : Set.range (Function.update x 6 (x 5 - (0 : ℝ) • w)) =
      x '' {i | i ≠ 6} := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 6
      · subst i
        exact ⟨5, by decide, by simp⟩
      · exact ⟨i, hi, by simp [Function.update_of_ne hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by simp [Function.update_of_ne hi]⟩
  rw [fifthRayHull, he]

/-- A fit for the farthest cap inside the shadow of the six fixed
vertices certifies every nearer cap on the same ray. -/
theorem rupert_fifth_ray_of_endpoint (w : ℝ³) {s T : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ T)
    (hfit : IsRupertPair (fifthRayHull x w T) (convexHull ℝ (x '' {i | i ≠ 6}))) :
    IsRupert (Finset.univ.image (Function.update x 6 (x 5 - s • w))) := by
  rw [← fifthRayHull_zero w] at hfit
  exact rupert_fifth_ray_of_band w le_rfl hs hst hfit

/-- The supremal cap's inner shadow fits in an outer shadow of the
fixed six vertices. -/
def FifthEdgeEndpointFit (N : NF29 x) : Prop :=
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let T := sSup (fifthEdgeCapDistances N r)
  IsRupertPair (convexHull ℝ (Set.range (Function.update x 6 (x 5 - T • w))))
    (convexHull ℝ (x '' {i | i ≠ 6}))

/-- One fit at the supremal admissible distance suffices for the
entire fixed-slope fiber, including when the supremum is on a facet wall. -/
theorem rupert_of_fifthEdge_cap_endpoint (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x)
    (hfit : FifthEdgeEndpointFit N) :
    IsRupert (Finset.univ.image x) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let T := sSup (fifthEdgeCapDistances N r)
  have hupper : BddAbove (fifthEdgeCapDistances N r) :=
    ⟨_, fun _ hs => hs.2.1.le⟩
  have hle : N.s ≤ T := le_csSup hupper (mem_fifthEdgeCapDistances N ht hOB)
  have hx := congrArg (fun v : ℝ³ => x 5 - v) (fifthEdge_eq_smul_of_slope N)
  rw [sub_sub_cancel] at hx
  have h := rupert_fifth_ray_of_endpoint w N.hs.le hle hfit
  simpa only [w, r, ← hx, Function.update_eq_self] using h

/-- The far endpoint fits in an outer shadow of the near endpoint
of the full admissible cap interval. -/
def FifthEdgeIntervalFit (N : NF29 x) : Prop :=
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  IsRupertPair (fifthRayHull x w (sSup D)) (fifthRayHull x w (sInf D))

theorem rupert_of_fifthEdge_interval (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x)
    (hfit : FifthEdgeIntervalFit N) : IsRupert (Finset.univ.image x) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  have hmem : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have hlower : BddBelow D := ⟨0, fun _ hs => hs.1.1.le⟩
  have hupper : BddAbove D := ⟨_, fun _ hs => hs.2.1.le⟩
  have hinf : 0 ≤ sInf D := le_csInf ⟨N.s, hmem⟩ fun _ hs => hs.1.1.le
  have hx := congrArg (fun v : ℝ³ => x 5 - v) (fifthEdge_eq_smul_of_slope N)
  rw [sub_sub_cancel] at hx
  have h := rupert_fifth_ray_of_band w hinf (csInf_le hlower hmem) (le_csSup hupper hmem) hfit
  simpa only [w, r, ← hx, Function.update_eq_self] using h

end Minimality.H29

end
