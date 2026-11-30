module

public import Minimality.Type24OffOB1R25bbM

/-!
# Type 24 off-`OB1`: the affine hypothesis `hA` of `r25bbl_C1` (job R25BB-HA)

nopert229 notes/R25BBL-SPEC.md, section 15c.
* `r25bbl_sign_real`: facet 0 / 1 / 5 signs give `0 < α`, `ρβ - γ < 0`, `ρβ - γ + α < 0` (the branch `α < 0` contradicts
  facets 1, 5 and `F.f 5 (x 5) ≤ F.f 5 (x 0)`);
* `r25bbl_hA`, `r25bbl_C1'`: `r25bbl_C1` without `hA`.
-/

@[expose] public section


open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer

variable {x : Fin 7 → ℝ³}

/-- Pure-real sign core of hA (main branch and the excluded branch). -/
theorem r25bbl_sign_real {ρ α β γ P0 Q0 V0 P1 Q1 V1 T A5 B5 C5 : ℝ} (hρ : 0 < ρ)
    (h0a : α * P0 + β * Q0 + γ * V0 = 0) (h0b : Q0 + ρ * V0 = 0)
    (h0c : P0 < 0) (h0d : Q0 < 0) (h0e : P0 + V0 < 0)
    (h1a : α * P1 + β * Q1 + γ * V1 = 0) (h1b : P1 + V1 = 0)
    (h1c : Q1 + ρ * V1 < 0) (h1d : Q1 < 0)
    (h5a : T < 0) (e1 : A5 + C5 = -T) (e2 : B5 + ρ * C5 = -T)
    (e3 : α * A5 + β * B5 + γ * C5 = -T) (hB : B5 ≤ 0)
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    0 < α ∧ ρ * β - γ < 0 ∧ ρ * β - γ + α < 0 := by
  have I0 : ρ * α * P0 + (ρ * β - γ) * Q0 = 0 := by linear_combination ρ * h0a - γ * h0b
  have hR : ρ * P0 - Q0 < 0 := by nlinarith [mul_neg_of_pos_of_neg hρ h0e]
  have I1 : (α + (ρ * β - γ)) * Q1 - (α - γ) * (Q1 - ρ * P1) = 0 := by
    linear_combination ρ * (h1a - γ * h1b)
  have I5 : (α + (ρ * β - γ)) * B5 + T * ((α - γ) + ρ * (1 - α)) = 0 := by
    linear_combination ρ * e3 + (α - γ) * e2 - ρ * α * e1
  rcases lt_trichotomy α 0 with hα | hα | hα
  · exfalso
    have hD : 0 < ρ * β - γ := by
      nlinarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hρ hα) h0c]
    have hDa : 0 < ρ * β - γ + α := by
      nlinarith [mul_neg_of_pos_of_neg (neg_pos.mpr hα) hR]
    have hK1 : Q1 - ρ * P1 < 0 := by
      have : ρ * P1 = -(ρ * V1) := by linear_combination ρ * h1b
      linarith
    have hK : 0 < α - γ := by
      have hm := mul_neg_of_pos_of_neg hDa h1d
      nlinarith
    have hB5 : 0 < B5 := by
      have h1ap : 0 < ρ * (1 - α) := mul_pos hρ (by linarith)
      have hp : 0 < -T * ((α - γ) + ρ * (1 - α)) :=
        mul_pos (neg_pos.mpr h5a) (by linarith)
      nlinarith
    linarith
  · exfalso
    subst hα
    have hD0 : (ρ * β - γ) * Q0 = 0 := by linear_combination I0
    have hD : ρ * β - γ = 0 := by
      rcases mul_eq_zero.mp hD0 with h | h
      · exact h
      · linarith
    have hg : γ = ρ * β := by linarith
    have hbq : β * (Q1 + ρ * V1) = 0 := by linear_combination h1a - V1 * hg
    rcases mul_eq_zero.mp hbq with hb | hq
    · rcases hne with h | h | h
      · exact h rfl
      · exact h hb
      · exact h (by rw [hg, hb, mul_zero])
    · linarith
  · refine ⟨hα, ?_, ?_⟩
    · nlinarith [mul_pos (mul_pos hρ hα) (neg_pos.mpr h0c)]
    · nlinarith [mul_pos hα (neg_pos.mpr hR)]

/-- Coordinates of a linear form on the basis `g8 = x4 - x0`, `g6 = x5 - x0`, `w = x6 - x4`. -/
theorem r25bbl_coordsF (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (a b c : ℝ) :
    ⟪F.N t, a • (x 4 - x 0) + b • (x 5 - x 0) + c • (x 6 - x 4)⟫ =
      a * (F.f t (x 4) - F.f t (x 0)) + b * (F.f t (x 5) - F.f t (x 0)) +
        c * (F.f t (x 6) - F.f t (x 4)) := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, F.inner_sub t 4 0, F.inner_sub t 5 0, F.inner_sub t 6 4]

set_option maxHeartbeats 1600000 in
/-- **hA (geometric).**  The residual of `r25bbl_C1`, derived from the R25bb literals, `Q > 0`,
`x1 - x0 = α g8 + β g6 + γ w`, and `prem` (`f5(x5) ≤ f5(x0)`). -/
theorem r25bbl_hA (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫)
    (α β γ : ℝ) (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hprem : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    ∀ ρ s t : ℝ, x 2 - x 5 = ρ • (x 6 - x 4) → x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) →
      s * (-F.f 7 (x 4)) * (ρ * β - γ) +
        max α 0 * ((t - 1) * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4)))) < 0 := by
  intro ρ' s' t' e' hd'
  obtain ⟨ρ, s, t, c8, c2, hρ, e25, hs, ht, hdec, hm, E2, hc8, q8, hc2, q2⟩ :=
    r25bbl_base5 F h4 h5 hra hb he hr5 hQ
  have pos : ∀ a b : Fin 7, a ≠ b → 0 < ⟪x a - x b, x a - x b⟫ := fun a b h =>
    real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F h)
  have hw : x 6 - x 4 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hg6 : x 5 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hρeq : ρ' = ρ := by
    have h0 : (ρ' - ρ) • (x 6 - x 4) = 0 := by
      rw [sub_smul, ← e', ← e25, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · linarith
    · exact absurd h hw
  have hst : (s' - s) • (x 4 - x 0) + (t' - t) • (x 5 - x 0) = 0 := by
    linear_combination (norm := module) hdec - hd'
  have hi : (s' - s) * (F.f 2 (x 4) - F.f 2 (x 0)) + (t' - t) * (F.f 2 (x 5) - F.f 2 (x 0)) = 0 := by
    have h := congrArg (fun v => ⟪F.N 2, v⟫) hst
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, F.inner_sub] at h
    exact h
  have z20 := F.zero 2 0 (by decide)
  have z25 := F.zero 2 5 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have hss : s' = s := by
    rw [z20, z25] at hi
    have h' : (s' - s) * F.f 2 (x 4) = 0 := by linear_combination hi
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · linarith
  have htt : t' = t := by
    have h2 : (t' - t) • (x 5 - x 0) = 0 := by
      rw [hss, sub_self, zero_smul, zero_add] at hst
      exact hst
    rcases smul_eq_zero.mp h2 with h | h
    · linarith
    · exact absurd h hg6
  rw [hρeq, hss, htt]
  -- s > 1, t > 1
  have hW8 := pos 4 0 (by decide)
  have hW6 := pos 5 0 (by decide)
  have v34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    linear_combination (norm := module) hdec
  have hs1 : 1 < s := by
    have h := hra
    rw [v34, show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left, inner_add_right,
      real_inner_smul_right, real_inner_smul_right] at h
    nlinarith [mul_pos ht (neg_pos.mpr hm)]
  have ht1 : 1 < t := by nlinarith [mul_neg_of_pos_of_neg hs hm]
  -- the vertex decompositions
  have hx2 : x 2 - x 0 = (0:ℝ) • (x 4 - x 0) + (1:ℝ) • (x 5 - x 0) + ρ • (x 6 - x 4) := by
    rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, e25]; module
  have v3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) + (0:ℝ) • (x 6 - x 4) := by
    rw [hdec]; module
  have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra h
    push Not at h
    apply ViewGen.sub_ne_zero_of_ne F (show (1:Fin 7) ≠ 0 by decide)
    rw [hx1, h.1, h.2.1, h.2.2]; simp
  -- facet 0 (012)
  have k00 := F.zero 0 0 (by decide)
  have k01 := F.zero 0 1 (by decide)
  have k02 := F.zero 0 2 (by decide)
  have n04 := F.neg 0 4 (by decide)
  have n05 := F.neg 0 5 (by decide)
  have n06 := F.neg 0 6 (by decide)
  have h0a : α * F.f 0 (x 4) + β * F.f 0 (x 5) + γ * (F.f 0 (x 6) - F.f 0 (x 4)) = 0 := by
    have e := F.inner_sub 0 1 0
    rw [hx1, r25bbl_coordsF, k01, k00] at e
    linear_combination e
  have h0b : F.f 0 (x 5) + ρ * (F.f 0 (x 6) - F.f 0 (x 4)) = 0 := by
    have e := F.inner_sub 0 2 0
    rw [hx2, r25bbl_coordsF, k02, k00] at e
    linear_combination e
  -- facet 1 (016)
  have k10 := F.zero 1 0 (by decide)
  have k11 := F.zero 1 1 (by decide)
  have k16 := F.zero 1 6 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have n15 := F.neg 1 5 (by decide)
  have h1a : α * F.f 1 (x 4) + β * F.f 1 (x 5) + γ * (F.f 1 (x 6) - F.f 1 (x 4)) = 0 := by
    have e := F.inner_sub 1 1 0
    rw [hx1, r25bbl_coordsF, k11, k10] at e
    linear_combination e
  have h1b : F.f 1 (x 4) + (F.f 1 (x 6) - F.f 1 (x 4)) = 0 := by linear_combination k16
  have h1c : F.f 1 (x 5) + ρ * (F.f 1 (x 6) - F.f 1 (x 4)) < 0 := by
    have e := F.inner_sub 1 2 0
    rw [hx2, r25bbl_coordsF, k10] at e
    nlinarith
  -- facet 5 (126)
  have k51 := F.zero 5 1 (by decide)
  have k52 := F.zero 5 2 (by decide)
  have k56 := F.zero 5 6 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have e1 : (F.f 5 (x 4) - F.f 5 (x 0)) + (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    linear_combination k56
  have e2 : (F.f 5 (x 5) - F.f 5 (x 0)) + ρ * (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    have e := F.inner_sub 5 2 0
    rw [hx2, r25bbl_coordsF, k52] at e
    linear_combination e
  have e3 : α * (F.f 5 (x 4) - F.f 5 (x 0)) + β * (F.f 5 (x 5) - F.f 5 (x 0)) +
      γ * (F.f 5 (x 6) - F.f 5 (x 4)) = -F.f 5 (x 0) := by
    have e := F.inner_sub 5 1 0
    rw [hx1, r25bbl_coordsF, k51] at e
    linear_combination e
  have hB : F.f 5 (x 5) - F.f 5 (x 0) ≤ 0 := by linarith
  obtain ⟨hα, hD, hDa⟩ := r25bbl_sign_real hρ h0a h0b n04 n05 (by linarith [n06])
    h1a h1b h1c n15 n50 e1 e2 e3 hB hne
  -- facet 7 (236): u0 (s+t-1) = u4 (s+tρ)
  have k72 := F.zero 7 2 (by decide)
  have k73 := F.zero 7 3 (by decide)
  have k76 := F.zero 7 6 (by decide)
  have n74 := F.neg 7 4 (by decide)
  have hu : (-F.f 7 (x 0)) * (s + t - 1) = (-F.f 7 (x 4)) * (s + t * ρ) := by
    have e2' := F.inner_sub 7 2 0
    rw [hx2, r25bbl_coordsF, k72, k76] at e2'
    have e3' := F.inner_sub 7 3 0
    rw [v3, r25bbl_coordsF, k73] at e3'
    linear_combination e3' - t * e2'
  have u4pos : 0 < -F.f 7 (x 4) := by linarith
  have hsum : 0 < s + t - 1 := by linarith
  have hbr : s ^ 2 * (ρ * β - γ) + s * (t - 1) * ((ρ * β - γ) + α) - α * ρ * (s - 1) * (t - 1) < 0 := by
    have h1 : 0 < s * (t - 1) := mul_pos hs (by linarith)
    have h2 : 0 < α * ρ * (s - 1) * (t - 1) :=
      mul_pos (mul_pos (mul_pos hα hρ) (by linarith)) (by linarith)
    nlinarith [mul_neg_of_pos_of_neg h1 hDa, mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < s ^ 2) hD]
  rw [max_eq_left hα.le]
  have key : (s + t - 1) * (s * (-F.f 7 (x 4)) * (ρ * β - γ) +
      α * ((t - 1) * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4))))) =
      (-F.f 7 (x 4)) * (s ^ 2 * (ρ * β - γ) + s * (t - 1) * ((ρ * β - γ) + α) -
        α * ρ * (s - 1) * (t - 1)) := by
    linear_combination (α * (t - 1)) * hu
  have hneg : (s + t - 1) * (s * (-F.f 7 (x 4)) * (ρ * β - γ) +
      α * ((t - 1) * ((-F.f 7 (x 0)) - ρ * (-F.f 7 (x 4))))) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg u4pos hbr
  exact neg_of_mul_neg_right hneg hsum.le

/-- **C1 without hA**: the b3 facet-046 letter from the R25bb literals, `Q > 0`, `L20 ≥ 0`,
`x1 - x0 = α g8 + β g6 + γ w`, and `prem` (`f5(x5) ≤ f5(x0)`). -/
theorem r25bbl_C1' (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : 0 < ⟪x 3 - x 4, x 3 - x 5⟫) (hL : 0 ≤ r25bbl_L20 F) (α β γ : ℝ)
    (hx1 : x 1 - x 0 = α • (x 4 - x 0) + β • (x 5 - x 0) + γ • (x 6 - x 4))
    (hprem : F.f 5 (x 5) ≤ F.f 5 (x 0)) :
    0 < (F.f 4 (x 1) - F.f 4 (x 0)) * ⟪x 2 - x 0, x 2 - x 0⟫ -
      (F.f 4 (x 2) - F.f 4 (x 0)) * ⟪x 1 - x 0, x 2 - x 0⟫ :=
  r25bbl_C1 F h4 h5 hra hb he hr5 hQ hL α β γ hx1
    (r25bbl_hA F h4 h5 hra hb he hr5 hQ α β γ hx1 hprem)

end Minimality.T24.OSpec
