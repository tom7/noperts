module

public import Minimality.Type24OffOB1IJ64J
public import Minimality.Type24OffOB1Spine5

/-!
# Type 24 off-`OB1`: the piece T26R of `J64JL` is empty (job T26R)

nopert229 notes/HOLE24-CENSUS-1130.md, section 7b.  From the 64 right-angle tie (`h4`, `h5`), the right angle `0 4 3`
and the tie `2 ~ 6` along `x5 - x0` alone (any `F : S0xFac 9 s0x_S24 x`, no metric letter):
* `t26r_letters`: `J64T42Let F` (`5 < 3` and `1 < 6 ∨ 1 < 0` along `x4 - x2`, via the frame of `sp5_dec4`);
* `t26r_false`; `j64JL_two`: `J64JL` reduces to its first two disjuncts.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Pure real core of the T26R emptiness (coordinates `nu la mu` in the orthogonal frame `x0-x4, x3-x4, x6-x4`
with squared lengths `p q r`). `(1-nu5) nu2 p = la5 la2 q` is the `2 ~ 6` tie along `e5`; `E, g` are the coefficients
of facet `016`, `C, D` those of facet `025`. -/
theorem t26_core (p q r nu1 la1 mu1 nu2 la2 mu2 nu5 la5 E g C D : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hnu1 : 0 < nu1) (hnu2 : 0 < nu2) (hla1 : 0 < la1) (hla2 : 0 < la2)
    (hla5 : 0 < la5) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (tie : (1 - nu5) * nu2 * p = la5 * la2 * q)
    (hE : 0 < E) (hE1 : E = E * (nu1 + mu1) + la1 * g) (hE5 : nu5 * E + la5 * g - E < 0)
    (hC : 0 < C) (hD : 0 < D) (hC5 : C = nu5 * C + la5 * (C - D)) :
    0 < nu5 * nu2 * p - (1 - la5) * la2 * q ∧
    (0 < nu1 * nu2 * p + la1 * la2 * q - (1 - mu1) * mu2 * r ∨
      0 < -(1 - nu1) * nu2 * p + la1 * la2 * q + mu1 * mu2 * r) := by
  have hs : 0 < nu5 + la5 - 1 := by
    have : C * (nu5 + la5 - 1) = la5 * D := by linear_combination (-1 : ℝ) * hC5
    have h2 : 0 < C * (nu5 + la5 - 1) := by rw [this]; positivity
    exact pos_of_mul_pos_right h2 hC.le
  refine ⟨?_, ?_⟩
  · have e : la5 * (nu5 * nu2 * p - (1 - la5) * la2 * q) = nu2 * p * (nu5 + la5 - 1) := by
      linear_combination (1 - la5) * tie
    have h2 : 0 < la5 * (nu5 * nu2 * p - (1 - la5) * la2 * q) := by rw [e]; positivity
    exact pos_of_mul_pos_right h2 hla5.le
  · by_cases hm : 1 ≤ mu1
    · left
      have : 0 ≤ (mu1 - 1) * mu2 * r := by
        have := sub_nonneg.2 hm; positivity
      nlinarith [mul_pos (mul_pos hnu1 hnu2) hp, mul_pos (mul_pos hla1 hla2) hq]
    · by_contra hcon
      push Not at hcon
      obtain ⟨hX, hY⟩ := hcon
      have hT : 0 < la1 * la2 * q + nu2 * p * (nu1 + mu1 - 1) := by
        have e : E * la5 * (la1 * la2 * q + nu2 * p * (nu1 + mu1 - 1)) =
            la1 * nu2 * p * (E - nu5 * E - la5 * g) := by
          linear_combination (-(E * la1)) * tie + (-(la5 * nu2 * p)) * hE1
        have h2 : 0 < E * la5 * (la1 * la2 * q + nu2 * p * (nu1 + mu1 - 1)) := by
          rw [e]; have : 0 < E - nu5 * E - la5 * g := by linarith
          positivity
        exact pos_of_mul_pos_right h2 (by positivity)
      have hmu1' : mu1 < 1 := not_le.1 hm
      nlinarith [mul_nonneg hmu1.le (neg_nonneg.2 hX), mul_nonneg (sub_nonneg.2 hmu1'.le) (neg_nonneg.2 hY)]

/-- Inner product in an orthogonal frame. -/
theorem t26_ip (u0 u3 N : ℝ³) (h03 : ⟪u0, u3⟫ = 0) (h0N : ⟪u0, N⟫ = 0) (h3N : ⟪u3, N⟫ = 0)
    (a b c a' b' c' : ℝ) :
    ⟪a • u0 + b • N + c • u3, a' • u0 + b' • N + c' • u3⟫ =
      a * a' * ⟪u0, u0⟫ + b * b' * ⟪N, N⟫ + c * c' * ⟪u3, u3⟫ := by
  have h30 : ⟪u3, u0⟫ = 0 := by rw [real_inner_comm]; exact h03
  have hN0 : ⟪N, u0⟫ = 0 := by rw [real_inner_comm]; exact h0N
  have hN3 : ⟪N, u3⟫ = 0 := by rw [real_inner_comm]; exact h3N
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h03, h0N, h3N,
    h30, hN0, hN3]
  ring

set_option maxHeartbeats 1000000 in
/-- **T26R letters**: on the right-angle `64` tie (`64a, 64b, ra043`) with the `2 ~ 6` tie along `e5`, the letters of
the diagonal views hold: `J64T42Let F`.  Frame `u0 = x0-x4, u3 = x3-x4, N = x6-x4` (orthogonal), coordinates
`nu, la, mu` from the cone at vertex 4 (`sp5_dec4`). -/
theorem t26r_letters (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) : J64T42Let F := by
  obtain ⟨nu, hnu⟩ : ∃ nu : Fin 7 → ℝ, ∀ q, nu q = F.f 8 (x q) / F.f 8 (x 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨mu, hmu⟩ : ∃ mu : Fin 7 → ℝ, ∀ q, mu q = F.f 3 (x q) / F.f 3 (x 6) := ⟨_, fun _ => rfl⟩
  obtain ⟨la, hla⟩ : ∃ la : Fin 7 → ℝ, ∀ q, la q = F.f 4 (x q) / F.f 4 (x 3) := ⟨_, fun _ => rfl⟩
  have d : ∀ q, x q - x 4 = nu q • (x 0 - x 4) + mu q • (x 6 - x 4) + la q • (x 3 - x 4) := by
    intro q; rw [hnu, hmu, hla]; exact sp5_dec4 F q
  have pnu : ∀ j : Fin 7, j ∉ s0x_S24 8 → 0 < nu j := fun j hj => by
    rw [hnu]; exact div_pos_of_neg_of_neg (F.neg 8 j hj) (F.neg 8 0 (by decide))
  have pla : ∀ j : Fin 7, j ∉ s0x_S24 4 → 0 < la j := fun j hj => by
    rw [hla]; exact div_pos_of_neg_of_neg (F.neg 4 j hj) (F.neg 4 3 (by decide))
  have pmu : ∀ j : Fin 7, j ∉ s0x_S24 3 → 0 < mu j := fun j hj => by
    rw [hmu]; exact div_pos_of_neg_of_neg (F.neg 3 j hj) (F.neg 3 6 (by decide))
  have hmu5 : mu 5 = 0 := by rw [hmu, F.zero 3 5 (by decide), zero_div]
  have hla5 := pla 5 (by decide)
  have o0N : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by
    have := h4; rw [← neg_sub (x 0) (x 4), inner_neg_right] at this
    rw [real_inner_comm]; linarith
  have o3N : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by
    have e : x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) := by abel
    have h : ⟪x 6 - x 4, x 5 - x 4⟫ = 0 := by rw [e, inner_add_right, h5, real_inner_comm, o0N]; ring
    rw [d 5, hmu5] at h
    simp only [inner_add_right, real_inner_smul_right, zero_smul, add_zero] at h
    have h0 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact o0N
    rw [h0] at h
    have : la 5 * ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hla5.ne'
    · rw [real_inner_comm]; exact h1
  have o30 : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hra
  have oN0 : ⟪x 6 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact o0N
  have oN3 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 := by rw [real_inner_comm]; exact o3N
  have hp : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (Minimality.T24.ViewGen.sub_ne_zero_of_ne F (by decide))
  have hq : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (Minimality.T24.ViewGen.sub_ne_zero_of_ne F (by decide))
  have hr : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := real_inner_self_pos.2 (Minimality.T24.ViewGen.sub_ne_zero_of_ne F (by decide))
  have key : ∀ t j, F.f t (x j) - F.f t (x 4) = nu j * (F.f t (x 0) - F.f t (x 4)) +
      mu j * (F.f t (x 6) - F.f t (x 4)) + la j * (F.f t (x 3) - F.f t (x 4)) := by
    intro t j
    have := F.inner_sub t j 4
    rw [d j] at this
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at this
    exact this.symm
  have h30' : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := o30
  have tie : (1 - nu 5) * nu 2 * ⟪x 0 - x 4, x 0 - x 4⟫ = la 5 * la 2 * ⟪x 3 - x 4, x 3 - x 4⟫ := by
    have h : ⟪x 6 - x 2, x 5 - x 0⟫ = 0 := by rw [inner_sub_left, h62]; ring
    have ha : x 6 - x 2 = (-nu 2) • (x 0 - x 4) + (1 - mu 2) • (x 6 - x 4) + (-la 2) • (x 3 - x 4) := by
      linear_combination (norm := module) (-1 : ℝ) • d 2
    have hb : x 5 - x 0 = (nu 5 - 1) • (x 0 - x 4) + mu 5 • (x 6 - x 4) + la 5 • (x 3 - x 4) := by
      linear_combination (norm := module) d 5
    rw [ha, hb, t26_ip _ _ _ hra o0N o3N] at h
    rw [hmu5] at h
    linear_combination h
  have hE : 0 < -F.f 1 (x 4) := by linarith [F.neg 1 4 (by decide)]
  have hC : 0 < -F.f 2 (x 4) := by linarith [F.neg 2 4 (by decide)]
  have hD : 0 < -F.f 2 (x 3) := by linarith [F.neg 2 3 (by decide)]
  have hE1 : -F.f 1 (x 4) = -F.f 1 (x 4) * (nu 1 + mu 1) + la 1 * (F.f 1 (x 3) - F.f 1 (x 4)) := by
    have k := key 1 1
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at k
    linear_combination k
  have hE5 : nu 5 * -F.f 1 (x 4) + la 5 * (F.f 1 (x 3) - F.f 1 (x 4)) - -F.f 1 (x 4) < 0 := by
    have k := key 1 5
    rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide), hmu5] at k
    have := F.neg 1 5 (by decide)
    linarith
  have hC5 : -F.f 2 (x 4) = nu 5 * -F.f 2 (x 4) + la 5 * (-F.f 2 (x 4) - -F.f 2 (x 3)) := by
    have k := key 2 5
    rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), hmu5] at k
    linear_combination k
  obtain ⟨cA, cB⟩ := t26_core _ _ _ (nu 1) (la 1) (mu 1) (nu 2) (la 2) (mu 2) (nu 5) (la 5) _ _ _ _ hp hq hr
    (pnu 1 (by decide)) (pnu 2 (by decide)) (pla 1 (by decide)) (pla 2 (by decide)) hla5
    (pmu 1 (by decide)) (pmu 2 (by decide)) tie hE hE1 hE5 hC hD hC5
  have hv : x 4 - x 2 = (-nu 2) • (x 0 - x 4) + (-mu 2) • (x 6 - x 4) + (-la 2) • (x 3 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • d 2
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · have h35 : x 3 - x 5 = (-nu 5) • (x 0 - x 4) + (-mu 5) • (x 6 - x 4) + (1 - la 5) • (x 3 - x 4) := by
      linear_combination (norm := module) (-1 : ℝ) • d 5
    have e : ⟪x 3 - x 5, x 4 - x 2⟫ = nu 5 * nu 2 * ⟪x 0 - x 4, x 0 - x 4⟫ -
        (1 - la 5) * la 2 * ⟪x 3 - x 4, x 3 - x 4⟫ := by
      rw [h35, hv, t26_ip _ _ _ hra o0N o3N, hmu5]; ring
    rw [← sub_pos, ← inner_sub_left, e]; exact cA
  · rcases cB with hX | hY
    · refine Or.inl ?_
      have h61 : x 6 - x 1 = (-nu 1) • (x 0 - x 4) + (1 - mu 1) • (x 6 - x 4) + (-la 1) • (x 3 - x 4) := by
        linear_combination (norm := module) (-1 : ℝ) • d 1
      have e : ⟪x 6 - x 1, x 4 - x 2⟫ = nu 1 * nu 2 * ⟪x 0 - x 4, x 0 - x 4⟫ + la 1 * la 2 * ⟪x 3 - x 4, x 3 - x 4⟫ -
          (1 - mu 1) * mu 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
        rw [h61, hv, t26_ip _ _ _ hra o0N o3N]; ring
      rw [← sub_pos, ← inner_sub_left, e]; exact hX
    · refine Or.inr ?_
      have h01 : x 0 - x 1 = (1 - nu 1) • (x 0 - x 4) + (-mu 1) • (x 6 - x 4) + (-la 1) • (x 3 - x 4) := by
        linear_combination (norm := module) (-1 : ℝ) • d 1
      have e : ⟪x 0 - x 1, x 4 - x 2⟫ = -(1 - nu 1) * nu 2 * ⟪x 0 - x 4, x 0 - x 4⟫ +
          la 1 * la 2 * ⟪x 3 - x 4, x 3 - x 4⟫ + mu 1 * mu 2 * ⟪x 6 - x 4, x 6 - x 4⟫ := by
        rw [h01, hv, t26_ip _ _ _ hra o0N o3N]; ring
      rw [← sub_pos, ← inner_sub_left, e]; exact hY

/-- **`T26R` is empty**: the third disjunct of `J64JL` contradicts the ties (hypotheses: `64a, 64b`, the right angle
`0 4 3` and the `2 ~ 6` tie along `e5`; nothing else of the disjunct is used). -/
theorem t26r_false (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) (hn : ¬ J64T42Let F) : False :=
  hn (t26r_letters F h4 h5 hra h62)

/-- `J64JL` without its third disjunct (`T26R`). -/
theorem j64JL_two (F : S0xFac 9 s0x_S24 x) (hJ : J64JL F) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (ha4 : 1 ≤ oblX0 x 4) (ha5 : 1 ≤ oblX0 x 5)
    (hw1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hw2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) :
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧ 0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 0, x 2 - x 6⟫ = ⟪x 1, x 2 - x 6⟫ ∧
      ¬ (⟪F.N 2, x 4 - x 6⟫ < 0 ∧ ⟪F.N 6, x 4 - x 6⟫ < 0) ∧ ¬ J64EaLet F) ∨
    ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧
      ((⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
         (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨ ⟪F.N 7, x 5 - x 0⟫ = 0 ∨
           (⟪x 2, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
             ⟪x 3, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫))))) := by
  have hJ' : J64JL F := hJ
  have key := hJ' h4 h5 hra ha4 ha5 hw1 hw2
  rcases key with h | ⟨hoff, hA | hB | hC⟩
  · exact Or.inl h
  · exact Or.inr ⟨hoff, Or.inl hA⟩
  · exact Or.inr ⟨hoff, Or.inr hB⟩
  · exact (t26r_false F h4 h5 hra hC.2.2.1 hC.2.2.2.2).elim

end Minimality.T24.OSpec
