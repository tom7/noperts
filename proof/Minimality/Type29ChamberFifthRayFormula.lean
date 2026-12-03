module

public import Minimality.Type29ChamberFifthRay

@[expose] public section

/-! Explicit formulas for the endpoints of the Type 29 cap interval. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality.H29K1 Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

private theorem quadratic_sublevel_interval {c l C : ℝ} (hc : 0 < c)
    (hd : 0 ≤ l^2 - 4*c*C) (s : ℝ) :
    let d := Real.sqrt (l^2 - 4*c*C)
    let a := (-l - d) / (2*c)
    let b := (-l + d) / (2*c)
    C + s*l + s^2*c ≤ 0 ↔ a ≤ s ∧ s ≤ b := by
  let d := Real.sqrt (l^2 - 4*c*C)
  let a := (-l - d) / (2*c)
  let b := (-l + d) / (2*c)
  have hd' : d^2 = l^2 - 4*c*C := Real.sq_sqrt hd
  have hden : 0 < 2*c := mul_pos (by norm_num) hc
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (l^2 - 4*c*C)]) hden.le
  have he : C + s*l + s^2*c = c * ((s-a)*(s-b)) := by
    dsimp [a, b]
    field_simp [hc.ne']
    linear_combination hd'
  change C + s*l + s^2*c ≤ 0 ↔ a ≤ s ∧ s ≤ b
  have hnorm : c * ((s-a)*(s-b)) ≤ 0 ↔ (s-a)*(s-b) ≤ 0 :=
    ⟨fun hh => nonpos_of_mul_nonpos_right hh hc, mul_nonpos_of_nonneg_of_nonpos hc.le⟩
  rw [he, hnorm, mul_nonpos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨sub_nonneg.mp h₁, sub_nonpos.mp h₂⟩
    · exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact Or.inl ⟨sub_nonneg.mpr h₁, sub_nonpos.mpr h₂⟩

private theorem clipped_interval_endpoints {a b L : ℝ}
    (hne : {s : ℝ | (a ≤ s ∧ s ≤ b) ∧ 0 < s ∧ s < L}.Nonempty) :
    sInf {s : ℝ | (a ≤ s ∧ s ≤ b) ∧ 0 < s ∧ s < L} = max 0 a ∧
      sSup {s : ℝ | (a ≤ s ∧ s ≤ b) ∧ 0 < s ∧ s < L} = min b L := by
  have ⟨t, ht⟩ := hne
  have hlo : max 0 a ≤ t := max_le ht.2.1.le ht.1.1
  have hhi : t ≤ min b L := le_min ht.1.2 ht.2.2.le
  constructor
  · apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne
    · exact fun s hs => max_le hs.2.1.le hs.1.1
    · intro z hz
      refine ⟨(max 0 a + min t z) / 2, ?_, ?_⟩
      · change (_ ∧ _) ∧ _ ∧ _
        have h₁ := le_max_right (0 : ℝ) a
        have h₂ := le_max_left (0 : ℝ) a
        have h₃ := le_min hlo hz.le
        have h₄ := min_le_left t z
        have h₅ : 0 < min t z := lt_min ht.2.1 (h₂.trans_lt hz)
        exact ⟨⟨by linarith, by linarith [ht.1.2]⟩, by linarith, by linarith [ht.2.2]⟩
      · linarith [min_le_right t z]
  · apply csSup_eq_of_forall_le_of_forall_lt_exists_gt hne
    · exact fun s hs => le_min hs.1.2 hs.2.2.le
    · intro z hz
      refine ⟨(max t z + min b L) / 2, ?_, ?_⟩
      · change (_ ∧ _) ∧ _ ∧ _
        have h₁ := le_max_left t z
        have h₂ := max_le hhi hz.le
        have h₃ := min_le_left b L
        have h₄ := min_le_right b L
        have h₅ : max t z < L := max_lt ht.2.2 (hz.trans_le h₄)
        exact ⟨⟨by linarith [ht.1.1], by linarith⟩, by linarith [ht.2.1], by linarith⟩
      · linarith [le_max_right t z]

/-- The two cap distances computed from the angle roots and facet bounds. -/
noncomputable def fifthEdgeCapEndpoints (N : NF29 x) (r : ℝ) : ℝ × ℝ :=
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let c := ⟪w, w⟫
    let A := ⟪x 3 - x 5, w⟫
    let B := ⟪x 4 - x 5, w⟫
    let C := ⟪x 3 - x 5, x 4 - x 5⟫
    let d := Real.sqrt ((A+B)^2 - 4*c*C)
    let L234 := N.del2 / (r * N.del2 - (1-r)*N.b2)
    let L023 := N.DG5 / (r*N.dG - N.dG4)
    let L := if N.dG4 < r*N.dG then min L234 L023 else L234
    (max 0 ((-(A+B)-d)/(2*c)),
      min (min ((-(A+B)+d)/(2*c)) (min (-A/c) (-B/c))) L)

/-- Exact endpoints of the cap interval. The quadratic gives the
two root bounds, while the other angles and facets only clip the top. -/
theorem fifthEdge_cap_endpoint_formulas (N : NF29 x) {r : ℝ}
    (hw : (x 1 - x 4) + r • (x 5 - x 1) ≠ 0)
    (hne : (fifthEdgeCapDistances N r).Nonempty) :
    sInf (fifthEdgeCapDistances N r) = (fifthEdgeCapEndpoints N r).1 ∧
      sSup (fifthEdgeCapDistances N r) = (fifthEdgeCapEndpoints N r).2 := by
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let c := ⟪w, w⟫
  let A := ⟪x 3 - x 5, w⟫
  let B := ⟪x 4 - x 5, w⟫
  let C := ⟪x 3 - x 5, x 4 - x 5⟫
  let d := Real.sqrt ((A+B)^2 - 4*c*C)
  let L234 := N.del2 / (r * N.del2 - (1-r)*N.b2)
  let L023 := N.DG5 / (r*N.dG - N.dG4)
  let L := if N.dG4 < r*N.dG then min L234 L023 else L234
  let lo := (-(A+B)-d)/(2*c)
  let hi := min ((-(A+B)+d)/(2*c)) (min (-A/c) (-B/c))
  have hc : 0 < c := real_inner_self_pos.mpr hw
  have hob (s : ℝ) (hs : 0 < s) :
      OB6 (Function.update x 6 (x 5 - s • w)) ↔
        C + s*(A+B) + s^2*c ≤ 0 ∧ A + s*c ≤ 0 ∧ B + s*c ≤ 0 := by
    simpa [A, B, C, c, Function.update_of_ne (by decide : (3 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6)] using
      ob6_at_fifth_ray_iff (x := Function.update x 6 (x 5 - s • w)) w s hs (by simp)
  have ⟨t, ht⟩ := hne
  have hq := ((hob t ht.1.1).1 ht.1.2).1
  have hd : 0 ≤ (A+B)^2 - 4*c*C := by
    nlinarith only [sq_nonneg (2*c*t+(A+B)), mul_nonpos_of_nonneg_of_nonpos hc.le hq]
  have hu (s : ℝ) : (s < L234 ∧ (N.dG4 < r*N.dG → s < L023)) ↔ s < L := by
    by_cases he : N.dG4 < r*N.dG <;> simp [L, he, lt_min_iff]
  have hset : fifthEdgeCapDistances N r = {s | (lo ≤ s ∧ s ≤ hi) ∧ 0 < s ∧ s < L} := by
    ext s
    change ((0 < s ∧ _) ∧ _) ↔ (lo ≤ s ∧ s ≤ hi) ∧ 0 < s ∧ s < L
    by_cases hs : 0 < s
    · have hquad := quadratic_sublevel_interval hc hd s
      dsimp only at hquad
      rw [hob s hs, hu s, hquad]
      simp only [hs, true_and, lo, hi, le_min_iff]
      have hl (v : ℝ) : v+s*c ≤ 0 ↔ s ≤ -v/c := by
        rw [le_div_iff₀ hc]
        constructor <;> intro h <;> linarith
      rw [hl A, hl B]
      tauto
    · simp [hs]
  change sInf (fifthEdgeCapDistances N r) = max 0 lo ∧
    sSup (fifthEdgeCapDistances N r) = min hi L
  rw [hset] at hne ⊢
  exact clipped_interval_endpoints hne

/-- The ray from 5 reaches the 234 facet before the 023 facet:
the hypothetical 234 contact is strictly on the inside of 023. -/
theorem fifthEdge_234_before_023 (N : NF29 x) (ht : N.t < 1) :
    let r := (1 - N.t) / N.s
    N.dG4 < r*N.dG →
      N.del2 / (r*N.del2 - (1-r)*N.b2) < N.DG5 / (r*N.dG - N.dG4) := by
  let r := (1 - N.t) / N.s
  let k := r*N.del2 - (1-r)*N.b2
  let s := N.del2 / k
  let t := 1 - r*s
  obtain ⟨hr, hr', h035, _, _⟩ := fifthEdge_cap_interval N ht
  have hdel : 0 < N.del2 := by dsimp [NF29.del2]; linarith [N.t345_2]
  have hk : 0 < k := sub_pos.mpr
    ((mul_neg_of_pos_of_neg (sub_pos.mpr hr') N.hb2).trans (mul_pos hr hdel))
  have hs : 0 < s := div_pos hdel hk
  have hsk : s*k = N.del2 := div_mul_cancel₀ _ hk.ne'
  have hst : 0 < t := by
    have he : k*t = -(1-r)*N.b2 := by
      dsimp [t]
      dsimp [k] at hsk ⊢
      linear_combination -r*hsk
    have hpos : 0 < -(1-r)*N.b2 := by
      rw [neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (sub_pos.mpr hr') N.hb2)
    exact pos_of_mul_pos_right (he.symm ▸ hpos) hk.le
  have h234 : N.b2*s + (N.del2+N.b2)*t - N.b2 = 0 := by
    dsimp [t]
    dsimp [k] at hsk
    linear_combination -hsk
  let A := -N.b2*s + N.a2*t
  have hA : 0 < A := by
    have h₁ : 0 < (1-N.b0-N.h0)*s + N.a0*(t-1) := by
      have hp := mul_pos hs h035
      dsimp [t]
      nlinarith only [hp]
    have h₂ : (-N.b2)*((1-N.b0-N.h0)*s + N.a0*(t-1)) =
        N.del0*A + N.E35*t := by
      dsimp [A, NF29.del0, NF29.E35, NF29.del2] at h234 ⊢
      linear_combination -N.a0*h234
    have hp := mul_pos (neg_pos.mpr N.hb2) h₁
    have hn : N.E35*t < 0 := mul_neg_of_neg_of_pos N.hE35 hst
    have hd0 : 0 < N.del0 := by dsimp [NF29.del0]; linarith [N.t345_0]
    exact pos_of_mul_pos_left (by linarith only [h₂, hp, hn]) hd0.le
  have h023 : (-N.b2)*(N.D02 + s*N.dG4 + t*N.dG) = N.DG4*A := by
    dsimp [NF29.D02, NF29.dG4, NF29.dG, NF29.DG4, A, NF29.del2] at h234 ⊢
    linear_combination (N.a0*N.b2-N.a2*N.b0)*h234
  have hpos : 0 < N.D02+s*N.dG4+t*N.dG :=
    pos_of_mul_pos_right (h023.symm ▸ mul_pos N.hDG4 hA) (neg_nonneg.mpr N.hb2.le)
  change N.dG4 < r*N.dG → s < N.DG5 / (r*N.dG-N.dG4)
  intro e
  apply (lt_div_iff₀ (sub_pos.mpr e)).2
  dsimp [t, NF29.DG5] at hpos ⊢
  nlinarith only [hpos]

/-- On the region where the two angles involving vertex 5 are obtuse,
the 364 angle polynomial decreases strictly as the cap moves out. -/
theorem fifthEdge_angle364_strict_decrease {A B C c s t : ℝ}
    (hc : 0 < c) (hst : s < t) (hA : A+t*c ≤ 0) (hB : B+t*c ≤ 0) :
    C+t*(A+B)+t^2*c < C+s*(A+B)+s^2*c := by
  have hmul := mul_pos (sub_pos.mpr hst) hc
  have hneg : A+t*c+(B+s*c) < 0 := by linarith only [hmul, hA, hB]
  have hp := mul_neg_of_pos_of_neg (sub_pos.mpr hst) hneg
  nlinarith only [hp]

/-- The far distance is clipped only by facet 234 and the two angles
that involve vertex 5. The 364 angle controls the near distance. -/
theorem fifthEdge_far_distance (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    let r := (1 - N.t) / N.s
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let c := ⟪w,w⟫
    let A := ⟪x 3-x 5,w⟫
    let B := ⟪x 4-x 5,w⟫
    sSup (fifthEdgeCapDistances N r) =
      min (N.del2 / (r*N.del2 - (1-r)*N.b2)) (min (-A/c) (-B/c)) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let c := ⟪w,w⟫
  let A := ⟪x 3-x 5,w⟫
  let B := ⟪x 4-x 5,w⟫
  let C := ⟪x 3-x 5,x 4-x 5⟫
  let L := N.del2 / (r*N.del2 - (1-r)*N.b2)
  let U := min L (min (-A/c) (-B/c))
  let D := fifthEdgeCapDistances N r
  have hw : w ≠ 0 := by
    intro hz
    have he := fifthEdge_eq_smul_of_slope N
    change x 5-x 6 = N.s • w at he
    rw [hz, smul_zero] at he
    exact (by decide : (5 : Fin 7) ≠ 6) (N.inj (sub_eq_zero.mp he))
  have hc : 0 < c := real_inner_self_pos.mpr hw
  have hob (s : ℝ) (hs : 0 < s) :
      OB6 (Function.update x 6 (x 5 - s • w)) ↔
        C + s*(A+B) + s^2*c ≤ 0 ∧ A + s*c ≤ 0 ∧ B + s*c ≤ 0 := by
    simpa [A, B, C, c, Function.update_of_ne (by decide : (3 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6)] using
      ob6_at_fifth_ray_iff (x := Function.update x 6 (x 5 - s • w)) w s hs (by simp)
  have hlin (s v : ℝ) : s ≤ -v/c ↔ v+s*c ≤ 0 := by
    rw [le_div_iff₀ hc]
    constructor <;> intro hp <;> linarith
  have hm : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have hupper (s : ℝ) (hs : s ∈ D) : s ≤ U := by
    obtain ⟨_, ha, hb⟩ := (hob s hs.1.1).1 hs.1.2
    exact le_min hs.2.1.le (le_min ((hlin s A).2 ha) ((hlin s B).2 hb))
  change sSup D = U
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨N.s,hm⟩ hupper
  intro z hz
  let t := (max N.s z+U)/2
  have hmax : max N.s z ≤ U := max_le (hupper N.s hm) hz.le
  have hzs : z < t := by dsimp [t]; linarith [le_max_right N.s z]
  have hst : N.s ≤ t := by dsimp [t]; linarith [le_max_left N.s z]
  have htU : t ≤ U := by dsimp [t]; linarith
  have htpos : 0 < t := N.hs.trans_le hst
  have htL : t < L := by
    have hmaxL : max N.s z < L := max_lt hm.2.1 (hz.trans_le (min_le_left _ _))
    dsimp [t]
    linarith [show U ≤ L from min_le_left _ _]
  refine ⟨t, ⟨⟨htpos, (hob t htpos).2 ?_⟩, htL,
    fun e => htL.trans (fifthEdge_234_before_023 N ht e)⟩, hzs⟩
  have ha := (hlin t A).1 (htU.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb := (hlin t B).1 (htU.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨?_,ha,hb⟩
  have hq := ((hob N.s N.hs).1 hm.1.2).1
  rcases hst.eq_or_lt with h | h
  · exact h ▸ hq
  · exact (fifthEdge_angle364_strict_decrease hc h ha hb).le.trans hq

/-- The active far bound is facet 234 or one of the two right
angles that involve vertex 5. -/
def FifthEdgeFarWall (N : NF29 x) : Prop :=
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let b := sSup (fifthEdgeCapDistances N r)
  let y := x 5 - b • w
  b = N.del2 / (r*N.del2 - (1-r)*N.b2) ∨
    ⟪x 3 - y, x 5 - y⟫ = 0 ∨ ⟪x 4 - y, x 5 - y⟫ = 0

theorem fifthEdge_far_wall (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    FifthEdgeFarWall N := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let b := sSup (fifthEdgeCapDistances N r)
  let y := x 5 - b • w
  let c := ⟪w,w⟫
  let A := ⟪x 3-x 5,w⟫
  let B := ⟪x 4-x 5,w⟫
  let L := N.del2 / (r*N.del2 - (1-r)*N.b2)
  have hw : w ≠ 0 := by
    intro hz
    have he := fifthEdge_eq_smul_of_slope N
    change x 5-x 6 = N.s • w at he
    rw [hz, smul_zero] at he
    exact (by decide : (5 : Fin 7) ≠ 6) (N.inj (sub_eq_zero.mp he))
  have hc : 0 < c := real_inner_self_pos.mpr hw
  have hfar : b = min L (min (-A/c) (-B/c)) := fifthEdge_far_distance N ht hOB
  have he (i : Fin 7) : ⟪x i-y,x 5-y⟫ = b * (⟪x i-x 5,w⟫+b*c) := by
    have h5 : x 5-y = b • w := by dsimp [y]; abel
    have hi : x i-y = (x i-x 5)+b • w := by dsimp [y]; abel
    conv_lhs => rw [hi, h5]
    simp only [real_inner_smul_right, inner_add_left, real_inner_smul_left, c]
    ring
  change b = L ∨ ⟪x 3-y,x 5-y⟫ = 0 ∨ ⟪x 4-y,x 5-y⟫ = 0
  rcases min_choice L (min (-A/c) (-B/c)) with h | h
  · exact Or.inl (hfar.trans h)
  · rcases min_choice (-A/c) (-B/c) with h' | h'
    · have hA : b*c = -A := (eq_div_iff hc.ne').1 (hfar.trans (h.trans h'))
      exact Or.inr (Or.inl (by rw [he 3, hA]; change b*(A + -A) = 0; ring))
    · have hB : b*c = -B := (eq_div_iff hc.ne').1 (hfar.trans (h.trans h'))
      exact Or.inr (Or.inr (by rw [he 4, hB]; change b*(B + -B) = 0; ring))

/-- The far 364 angle can be right only when the admissible
distance interval has collapsed to a single point. -/
theorem fifthEdge_far_angle364_forces_singleton (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    let r := (1 - N.t) / N.s
    let w := (x 1 - x 4) + r • (x 5 - x 1)
    let D := fifthEdgeCapDistances N r
    let y := x 5 - sSup D • w
    ⟪x 3-y,x 4-y⟫ = 0 → sInf D = sSup D := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  let b := sSup D
  let y := x 5 - b • w
  let c := ⟪w,w⟫
  let A := ⟪x 3-x 5,w⟫
  let B := ⟪x 4-x 5,w⟫
  let C := ⟪x 3-x 5,x 4-x 5⟫
  have hw : w ≠ 0 := by
    intro hz
    have he := fifthEdge_eq_smul_of_slope N
    change x 5-x 6 = N.s • w at he
    rw [hz, smul_zero] at he
    exact (by decide : (5 : Fin 7) ≠ 6) (N.inj (sub_eq_zero.mp he))
  have hc : 0 < c := real_inner_self_pos.mpr hw
  have hob (s : ℝ) (hs : 0 < s) :
      OB6 (Function.update x 6 (x 5 - s • w)) ↔
        C + s*(A+B) + s^2*c ≤ 0 ∧ A + s*c ≤ 0 ∧ B + s*c ≤ 0 := by
    simpa [A, B, C, c, Function.update_of_ne (by decide : (3 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (4 : Fin 7) ≠ 6),
      Function.update_of_ne (by decide : (5 : Fin 7) ≠ 6)] using
      ob6_at_fifth_ray_iff (x := Function.update x 6 (x 5 - s • w)) w s hs (by simp)
  have hm : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have hub : BddAbove D := ⟨_, fun _ hs => hs.2.1.le⟩
  have ⟨hb,houb,_,_,_⟩ := fifthEdge_far_endpoint N ⟨N.s,hm⟩
  have ⟨_,hA,hB⟩ := (hob b hb).1 houb
  change ⟪x 3-y,x 4-y⟫ = 0 → sInf D = b
  intro he
  have heq : C+b*(A+B)+b^2*c = 0 := by
    have hi (i : Fin 7) : x i-y = (x i-x 5)+b • w := by dsimp [y]; abel
    rw [hi 3, hi 4] at he
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at he
    rw [real_inner_comm (x 4-x 5) w] at he
    dsimp [A,B,C,c]
    linear_combination he
  have hs_eq (s : ℝ) (hs : s ∈ D) : s = b := by
    refine eq_of_le_of_not_lt (le_csSup hub hs) (fun hlt => ?_)
    have hs_q := ((hob s hs.1.1).1 hs.1.2).1
    have hd := fifthEdge_angle364_strict_decrease (C := C) hc hlt hA hB
    linarith only [heq,hs_q,hd]
  have hD : D = {b} :=
    Set.Subset.antisymm (fun s hs => hs_eq s hs)
      (by rw [← hs_eq _ hm]; exact Set.singleton_subset_iff.mpr hm)
  rw [hD, csInf_singleton]

/-- The fiber is a singleton exactly when angle 364 and at least
one of 365 or 465 is right at the given cap. -/
theorem fifthEdge_singleton_iff (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    let D := fifthEdgeCapDistances N ((1 - N.t) / N.s)
    sInf D = sSup D ↔
      ⟪x 3-x 6,x 4-x 6⟫ = 0 ∧
        (⟪x 3-x 6,x 5-x 6⟫ = 0 ∨ ⟪x 4-x 6,x 5-x 6⟫ = 0) := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let D := fifthEdgeCapDistances N r
  let a := sInf D
  let b := sSup D
  let L := N.del2 / (r*N.del2 - (1-r)*N.b2)
  have hm : N.s ∈ D := mem_fifthEdgeCapDistances N ht hOB
  have ha : a ≤ N.s := csInf_le ⟨0, fun _ hs => hs.1.1.le⟩ hm
  have hb : N.s ≤ b := le_csSup ⟨L, fun _ hs => hs.2.1.le⟩ hm
  have hL : N.s < L := hm.2.1
  have hv : x 5-x 6 = N.s • w := fifthEdge_eq_smul_of_slope N
  have hx : x 5 - N.s • w = x 6 := by rw [← hv, sub_sub_cancel]
  change a = b ↔ _
  constructor
  · intro he
    have hs : N.s = b := le_antisymm hb (he ▸ ha)
    have hax : x 5 - a • w = x 6 := by rw [he, ← hs, hx]
    have hbx : x 5 - b • w = x 6 := by rw [← hs, hx]
    have h34 : ⟪x 3-x 6,x 4-x 6⟫ = 0 := by
      rcases fifthEdge_near_endpoint N ⟨N.s,hm⟩ with ⟨hz,_⟩ | ⟨_,_,hz⟩
      · have hp : 0 < a := by rw [he, ← hs]; exact N.hs
        exact ((ne_of_gt hp) hz).elim
      · change ⟪x 3-(x 5-a • w),x 4-(x 5-a • w)⟫ = 0 at hz
        rwa [hax] at hz
    refine ⟨h34,?_⟩
    have hwall := fifthEdge_far_wall N ht hOB
    change b = L ∨ ⟪x 3-(x 5-b • w),x 5-(x 5-b • w)⟫ = 0 ∨
      ⟪x 4-(x 5-b • w),x 5-(x 5-b • w)⟫ = 0 at hwall
    rcases hwall with h | h
    · exact ((ne_of_lt hL) (hs.trans h)).elim
    · simpa only [hbx] using h
  · rintro ⟨h34,hside⟩
    let c := ⟪w,w⟫
    let A := ⟪x 3-x 5,w⟫
    let B := ⟪x 4-x 5,w⟫
    have hc : 0 < c := by
      apply real_inner_self_pos.mpr
      intro hz
      rw [hz, smul_zero] at hv
      exact (by decide : (5 : Fin 7) ≠ 6) (N.inj (sub_eq_zero.mp hv))
    have hfar : b = min L (min (-A/c) (-B/c)) := fifthEdge_far_distance N ht hOB
    have hlin (i : Fin 7) (hi : ⟪x i-x 6,x 5-x 6⟫ = 0) :
        N.s = -⟪x i-x 5,w⟫/c := by
      have he : x i-x 6 = (x i-x 5)+N.s • w := by rw [← hv]; abel
      conv_lhs at hi => rw [he, hv]
      simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right] at hi
      have hzero : ⟪x i-x 5,w⟫ + N.s*c = 0 := by
        apply (mul_eq_zero.mp _).resolve_left N.hs.ne'
        dsimp only [c]
        nlinarith only [hi]
      exact (eq_div_iff hc.ne').2 (by linarith only [hzero])
    have hsb : b ≤ N.s := by
      rcases hside with h | h
      · rw [hfar,hlin 3 h]
        exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [hfar,hlin 4 h]
        exact (min_le_right _ _).trans (min_le_right _ _)
    have he : b = N.s := le_antisymm hsb hb
    apply fifthEdge_far_angle364_forces_singleton N ht hOB
    change ⟪x 3-(x 5-b • w),x 4-(x 5-b • w)⟫ = 0
    rw [he,hx]
    exact h34

/-- A single Gram equality detects the singleton fibers. -/
theorem fifthEdge_singleton_iff_gram (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    let D := fifthEdgeCapDistances N ((1 - N.t) / N.s)
    let u := x 3-x 6
    let v := x 4-x 6
    let w := x 5-x 6
    sInf D = sSup D ↔ ⟪u,w⟫ * ⟪v,w⟫ = ⟪w,w⟫ * ⟪u,v⟫ := by
  let u := x 3-x 6
  let v := x 4-x 6
  let w := x 5-x 6
  have hw : 0 < ⟪w,w⟫ := real_inner_self_pos.mpr
    (sub_ne_zero.mpr fun he => (by decide : (5 : Fin 7) ≠ 6) (N.inj he))
  have h₁ : 0 ≤ ⟪u,w⟫ * ⟪v,w⟫ := mul_nonneg_of_nonpos_of_nonpos hOB.2.1 hOB.2.2
  have h₂ : ⟪w,w⟫ * ⟪u,v⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw.le hOB.1
  have he := fifthEdge_singleton_iff N ht hOB
  dsimp only at he ⊢
  rw [he]
  change (⟪u,v⟫ = 0 ∧ (⟪u,w⟫ = 0 ∨ ⟪v,w⟫ = 0)) ↔ _
  constructor
  · rintro ⟨h, hu | hv⟩
    · rw [h, hu, mul_zero, zero_mul]
    · rw [h, hv, mul_zero, mul_zero]
  · intro h
    have hz : ⟪w,w⟫ * ⟪u,v⟫ = 0 := by linarith only [h,h₁,h₂]
    exact ⟨(mul_eq_zero.mp hz).resolve_left hw.ne', mul_eq_zero.mp (h.trans hz)⟩

/-- The interval certificate with its endpoints expressed directly in
the shape and metric parameters. -/
def FifthEdgeExplicitIntervalFit (N : NF29 x) : Prop :=
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  let bounds := fifthEdgeCapEndpoints N r
  IsRupertPair (fifthRayHull x w bounds.2) (fifthRayHull x w bounds.1)

theorem fifthEdge_explicitIntervalFit_iff (N : NF29 x) (ht : N.t < 1) (hOB : OB6 x) :
    FifthEdgeExplicitIntervalFit N ↔ FifthEdgeIntervalFit N := by
  let r := (1 - N.t) / N.s
  let w := (x 1 - x 4) + r • (x 5 - x 1)
  have hw : w ≠ 0 := by
    intro hz
    have he := fifthEdge_eq_smul_of_slope N
    change x 5 - x 6 = N.s • w at he
    rw [hz, smul_zero] at he
    exact (by decide : (5 : Fin 7) ≠ 6) (N.inj (sub_eq_zero.mp he))
  obtain ⟨ha, hb⟩ :=
    fifthEdge_cap_endpoint_formulas N hw ⟨N.s, mem_fifthEdgeCapDistances N ht hOB⟩
  unfold FifthEdgeExplicitIntervalFit FifthEdgeIntervalFit
  dsimp only
  rw [ha, hb]

end Minimality.H29

end
