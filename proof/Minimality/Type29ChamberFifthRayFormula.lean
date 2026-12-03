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
