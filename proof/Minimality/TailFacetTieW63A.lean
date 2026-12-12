module

public import Minimality.TailFacetTieE04
public import Minimality.TailFacetTieIds

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace Matrix
open Finset

namespace Minimality.TailFacetTieW63A

open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT Minimality.T24.RCell
  Minimality.LexCell Minimality.Split Minimality.T24.M4 Minimality.T24.A7 Minimality.T24.A10
  Minimality.T24.A8 Minimality.T24.Q24 Minimality.T24 Minimality.T24.A15 Minimality.T24.A20
  Minimality.FaceChord Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.T24.Mer Minimality.T24.ViewCell Minimality.Frame
  Minimality.TailFacetTieE04

variable {x : Fin 7 → ℝ³}

/-- Vector form of `rel_f`: linear relations among frame coordinates are relations among `x i - x 1`. -/
theorem rel_vec (F : S0xFac 9 s0x_S24 x) (c : Fin 7 → ℝ)
    (hc : ∑ i, c i • frameY x 1 0 2 6 i = 0) : ∑ i, c i • (x i - x 1) = 0 := by
  have hE := Minimality.T24.TailCerts.frameE_det_ne_of_fac F
  have hmul : ∀ v : Fin 7,
      WithLp.ofLp (x v - x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 v) := by
    intro v
    have hv := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE v)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hv
    rw [WithLp.ofLp_sub, hv]
    abel
  apply WithLp.ofLp_injective
  have : WithLp.ofLp (∑ i, c i • (x i - x 1)) =
      (frameE x 1 0 2 6) *ᵥ (∑ i, c i • frameY x 1 0 2 6 i) := by
    rw [WithLp.ofLp_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WithLp.ofLp_smul, hmul, Matrix.mulVec_smul]
  rw [this, hc, Matrix.mulVec_zero]; rfl

/-- On `r = 1`, `x3 - xv` (`v = 0, 2`) is a combination of the three W63 levels. -/
theorem comb_exists (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : frameY x 1 0 2 6 3 2 = 1)
    (hD : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 ≠ frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 4 0)
    (v : Fin 7) (hv : v = 0 ∨ v = 2) :
    ∃ α β γ : ℝ, x 3 - x v = α • (x 3 - x 6) + β • (x 4 - x 6) + γ • (x 1 - x 6) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = frameY x 1 0 2 6 := ⟨_, rfl⟩
  have H : Minimality.T24.ResidueRows.Facts Y s t :=
    hY ▸ Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  rw [← hY] at hr hD
  have hD' : Y 3 0 * Y 4 1 - Y 3 1 * Y 4 0 ≠ 0 := sub_ne_zero.2 hD
  have hrel : ∀ (α β γ : ℝ), (∑ i, (fun j : Fin 7 => (if j = 3 then 1 - α else 0) + (if j = v then -1 else 0)
      + (if j = 4 then -β else 0) + (if j = 1 then -γ else 0) + (if j = 6 then α + β + γ else 0)) i
        • frameY x 1 0 2 6 i) = 0 →
      x 3 - x v = α • (x 3 - x 6) + β • (x 4 - x 6) + γ • (x 1 - x 6) := by
    intro α β γ hc
    have h := rel_vec F _ hc
    simp only [Fin.sum_univ_seven] at h
    rcases hv with rfl | rfl <;>
    · simp at h
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at h
      rw [← h]
      simp only [smul_sub, sub_smul, add_smul, one_smul]
      abel
  refine ⟨((Y 3 0 - Y v 0) * Y 4 1 - (Y 3 1 - Y v 1) * Y 4 0) / (Y 3 0 * Y 4 1 - Y 3 1 * Y 4 0),
    (Y 3 0 * (Y 3 1 - Y v 1) - Y 3 1 * (Y 3 0 - Y v 0)) / (Y 3 0 * Y 4 1 - Y 3 1 * Y 4 0),
    (Y 3 0 * (Y 3 1 - Y v 1) - Y 3 1 * (Y 3 0 - Y v 0)) / (Y 3 0 * Y 4 1 - Y 3 1 * Y 4 0) * (Y 4 2 - 1)
      - (Y 3 2 - Y v 2), hrel _ _ _ ?_⟩
  rw [← hY]
  rcases hv with rfl | rfl <;>
  · ext l
    fin_cases l <;>
    · simp [Fin.sum_univ_seven, H.hY0, H.hY1, H.hY2, H.hY6, hr]
      field_simp
      ring

/-- The W63 view `(x3 - x6, x4 - x6, x1 - x6)`. -/
def levW : Fin 3 → Lev := ![.pair 3 6, .pair 4 6, .pair 1 6]

/-- Lex depths of distinct `3` and `v ∈ {0, 2, 4}` are strictly comparable in the W63 view. -/
theorem lexW_cmp (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : frameY x 1 0 2 6 3 2 = 1)
    (hD : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 ≠ frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 4 0)
    (fr : Fin 3 → ℝ³) (v : Fin 7) (hv : v = 0 ∨ v = 2 ∨ v = 4) :
    LexLt3 (lexZ F levW fr 3) (lexZ F levW fr v) ∨ LexLt3 (lexZ F levW fr v) (lexZ F levW fr 3) := by
  apply lexLt3_or_of_ne
  intro heq
  have T := type24OfFac F
  have h1 : ⟪x 3, x 3 - x 6⟫ = ⟪x v, x 3 - x 6⟫ := congrArg (fun p => p.1) heq
  have h2 : ⟪x 3, x 4 - x 6⟫ = ⟪x v, x 4 - x 6⟫ := congrArg (fun p => p.2.1) heq
  have h3 : ⟪x 3, x 1 - x 6⟫ = ⟪x v, x 1 - x 6⟫ := congrArg (fun p => p.2.2) heq
  have hd : ⟪x 3 - x v, x 3 - x v⟫ = 0 := by
    obtain ⟨α, β, γ, e⟩ : ∃ α β γ : ℝ, x 3 - x v = α • (x 3 - x 6) + β • (x 4 - x 6) + γ • (x 1 - x 6) := by
      rcases hv with hv | hv | hv
      · exact comb_exists F hs ht hq hr hD v (Or.inl hv)
      · exact comb_exists F hs ht hq hr hD v (Or.inr hv)
      · subst hv; exact ⟨1, -1, 0, by simp⟩
    have z1 : ⟪x 3 - x v, x 3 - x 6⟫ = 0 := by rw [inner_sub_left, h1]; ring
    have z2 : ⟪x 3 - x v, x 4 - x 6⟫ = 0 := by rw [inner_sub_left, h2]; ring
    have z3 : ⟪x 3 - x v, x 1 - x 6⟫ = 0 := by rw [inner_sub_left, h3]; ring
    nth_rewrite 2 [e]
    simp only [inner_add_right, real_inner_smul_right, z1, z2, z3]
    ring
  have := (inner_self_eq_zero (𝕜 := ℝ)).1 hd
  have hx := T.inj (sub_eq_zero.1 this)
  rcases hv with rfl | rfl | rfl <;> exact absurd hx (by decide)


/-- Level-0 facet 2: `⟪N2, x3 - x6⟫ > 0` on `r = 1`. -/
theorem f2_level0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hr : frameY x 1 0 2 6 3 2 = 1) :
    0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have H := Minimality.T24.ResidueRows.facts_of_fac F hs ht hq
  have a := Minimality.FacetCell236.affine_f F hs ht hq 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide), hr] at a
  have n1 := F.neg 2 1 (by decide)
  rw [F.inner_sub]
  have := H.p30; have := H.p31
  nlinarith [mul_pos H.p30 (neg_pos.2 n1), mul_pos H.p31 (neg_pos.2 n1)]

/-- **L687a `w63A_rim`.**  Stratum `A` (`x4 - x0 = be N8`, `be > 0`), `r = 1`, `c > 1`, `z0 < z2`:
the W63 view `(x3 - x6, x4 - x6, x1 - x6)` is a lex cell (rim 0-2-3-4). -/
theorem w63A_rim (F : S0xFac 9 s0x_S24 x) {s t be : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hq : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h0 : ⟪F.N 0, x 3 - x 6⟫ = 0)
    (hD : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 ≠ frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 4 0)
    (hc : F.f 0 (x 4) < F.f 0 (x 6)) (hbe : 0 < be) (hA : x 4 - x 0 = be • F.N 8)
    (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) : Gen.LexAny F := by
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  have n8 : ∀ a b : Fin 7, ⟪x 4 - x 0, x a - x b⟫ = be * (F.f 8 (x a) - F.f 8 (x b)) := by
    intro a b
    rw [hA, real_inner_smul_left, F.inner_sub]
  have z3 := F.zero 8 3 (by decide)
  have z4 := F.zero 8 4 (by decide)
  have z6 := F.zero 8 6 (by decide)
  have m1 := F.neg 8 1 (by decide)
  have e0 : ⟪x 4 - x 0, x 3 - x 6⟫ = 0 := by rw [n8, z3, z6]; ring
  have e1 : ⟪x 4 - x 0, x 4 - x 6⟫ = 0 := by rw [n8, z4, z6]; ring
  have e2 : ⟪x 4 - x 0, x 1 - x 6⟫ < 0 := by
    rw [n8, z6]; nlinarith [mul_pos hbe (neg_pos.2 m1)]
  have s2 := f2_level0 F hs ht hq hr
  have g1 := F.neg 7 4 (by decide)
  have g2 := F.zero 7 6 (by decide)
  have i7 : ⟪F.N 7, x 4 - x 6⟫ < 0 := by rw [F.inner_sub, g2]; linarith
  have i8 : ⟪F.N 8, x 4 - x 6⟫ = 0 := by rw [F.inner_sub, z4, z6]; ring
  have i0 : ⟪F.N 0, x 4 - x 6⟫ < 0 := by rw [F.inner_sub]; linarith
  have i81 : ⟪F.N 8, x 1 - x 6⟫ < 0 := by rw [F.inner_sub, z6]; linarith
  have r04 : ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ := by
    have := e0; rw [inner_sub_left] at this; linarith
  have r04' : ⟪x 0, x 4 - x 6⟫ = ⟪x 4, x 4 - x 6⟫ := by
    have := e1; rw [inner_sub_left] at this; linarith
  have r04'' : ⟪x 4, x 1 - x 6⟫ < ⟪x 0, x 1 - x 6⟫ := by
    have := e2; rw [inner_sub_left] at this; linarith
  have r42 : ⟪x 4, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by linarith
  have c3 := fun v hv => lexW_cmp F hs ht hq hr hD (fr := ![0, 0, 0]) v hv
  have c30 := c3 0 (Or.inl rfl)
  have c32 := c3 2 (Or.inr (Or.inl rfl))
  have c34 := c3 4 (Or.inr (Or.inr rfl))
  exact lexAny_of_cells F levW ![0, 0, 0]
    [[[(2, 0, .pos)]], [[(0, 0, .zero)]], [[(0, 1, .neg)]], [[(7, 1, .neg)]], [[(8, 1, .zero)]],
      [[(8, 2, .neg)]]]
    ⟨s2, h0, i0, i7, i8, i81⟩
    [[(0, 2, 0, .neg)], [(4, 2, 0, .neg)], [(0, 4, 0, .zero)], [(0, 4, 1, .zero)], [(0, 4, 2, .pos)]]
    ⟨h02, r42, r04, r04', r04''⟩ [] trivial
    [[(0, 3), (3, 0)], [(2, 3), (3, 2)], [(4, 3), (3, 4)]]
    ⟨c30.symm, c32.symm, c34.symm⟩ (by decide)


/-- `TailFacetTieW63Open''` with the `al = 0` disjunct strengthened by `c ≤ 1 ∨ z0 = z2`
(the `be = 0` alternative is discharged by injectivity). -/
def TailFacetTieW63Open''' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    Minimality.T24.Corner.CoreRestDomain x F s t → Minimality.TailSplit.Tail x →
    ⟪F.N 0, x 3 - x 6⟫ = 0 →
    ⟪x 0, x 3 - x 6⟫ = ⟪x 4, x 3 - x 6⟫ → ⟪x 1, x 3 - x 6⟫ ≤ ⟪x 0, x 3 - x 6⟫ →
    ⟪x 0, x 3 - x 6⟫ ≤ ⟪x 2, x 3 - x 6⟫ →
    (¬ ∃ d1 : ℝ³, ⟪F.N 0, d1⟫ < 0 ∧ 0 < ⟪F.N 8, d1⟫ ∧ ⟪x 4 - x 0, d1⟫ < 0 ∧
        (0 < ⟪F.N 7, d1⟫ ∨ ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫)) →
    (⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∨ F.f 0 (x 6) ≤ F.f 0 (x 4) ∨
      (∃ be : ℝ, 0 ≤ be ∧ x 4 - x 0 = be • F.N 8 ∧
        (F.f 0 (x 6) ≤ F.f 0 (x 4) ∨ ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫)) ∨
      ⟪F.N 7, x 4 - x 0⟫ = 0 ∨
      ⟪F.N 5, x 4 - x 0⟫ = 0 ∨ ⟪F.N 6, x 4 - x 0⟫ = 0 ∨
      (0 < ⟪F.N 6, x 4 - x 0⟫ ∧ F.f 8 (x 5) < F.f 8 (x 2))) →
      IsRupert (univ.image x)

theorem W63Open''_of (h : TailFacetTieW63Open''') : TailFacetTieW63Open'' := by
  intro x F s t hdom hT h0 h04 h10 h02 hns hX
  have hnl : ¬ Gen.LexAny F := hdom.2.1.1.2.2.2.1
  have ch := (Minimality.T24.chamber24_of_hole hdom).cham
  have hdom0 := hdom
  obtain ⟨_, _, _, _, hs, ht, hq, _⟩ := hdom
  have hr := Minimality.TailFacetTieIds.r_one F hs ht hq h0
  by_cases hY : ⟪x 0, x 3 - x 6⟫ = ⟪x 2, x 3 - x 6⟫ ∨ F.f 0 (x 6) ≤ F.f 0 (x 4)
  · refine h x F s t hdom0 hT h0 h04 h10 h02 hns ?_
    rcases hX with h1 | h1 | ⟨be, hbe, hA⟩ | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨be, hbe, hA, hY.symm⟩))
    · exact Or.inr (Or.inr (Or.inr h1))
  · rcases hX with h1 | h1 | ⟨be, hbe, hA⟩ | h1
    · exact absurd (Or.inl h1) hY
    · exact absurd (Or.inr h1) hY
    · exfalso
      push Not at hY
      have hbe0 : 0 < be := by
        rcases hbe.lt_or_eq with h2 | h2
        · exact h2
        · exfalso
          have T := type24OfFac F
          rw [← h2, zero_smul, sub_eq_zero] at hA
          exact absurd (T.inj hA) (by decide)
      have hD : frameY x 1 0 2 6 3 0 * frameY x 1 0 2 6 4 1 ≠ frameY x 1 0 2 6 3 1 * frameY x 1 0 2 6 4 0 := by
        have e3 := ch.e3
        have c3 := ch.c3'
        have hp := ch.pa3
        rw [hr] at e3
        intro hh
        have hqq : frameY x 1 0 2 6 3 1 = omega3 x * frameY x 1 0 2 6 3 0 := by linarith
        have hq2 := congrArg (fun z => z * frameY x 1 0 2 6 4 0) hqq
        nlinarith [mul_pos hp (sub_pos.2 c3)]
      exact hnl (w63A_rim F hs ht hq h0 hD hY.2 hbe0 hA (lt_of_le_of_ne h02 hY.1))
    · exact h x F s t hdom0 hT h0 h04 h10 h02 hns (Or.inr (Or.inr (Or.inr h1)))

end Minimality.TailFacetTieW63A
