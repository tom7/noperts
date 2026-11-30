module

public import Minimality.Type24OffOB1R25bbL
public import Minimality.Type24SAT.K24.ParBox

/-!
# Type 24 off-`OB1`: the rectangle stratum `Q = 0` of the R25bb corner (job R25BB-Q0)

nopert229 notes/R25BB-CONSULT-REPLY.md.  On R25bb (literals `h4 h5 hra hb he hr5`) with
`Q = ⟪x 3 - x 4, x 3 - x 5⟫ = 0` the quadrilateral `0 4 3 5` is a rectangle and the configuration is the box corner of
stratum P, closed by `Minimality.T24.Par.isRupert_box_of_facets`.
* `r25bb_q0_par`: `Q = 0` forces `x 3 = x 4 + x 5 - x 0` and `⟪x 4 - x 0, x 5 - x 0⟫ = 0`;
* `r25bb_q0_hyps`, `r25bb_q0_box`: the six ParBox hypotheses, then `IsRupert`;
* `r25bb_q0_or`: dispatcher form (`Q > 0` and `Q < 0` closers supplied, `Q = 0` discharged).
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.T24.SAT

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- On R25bb with `Q = 0` the quadrilateral `0 4 3 5` is a rectangle: `x 3 = x 4 + x 5 - x 0`. -/
theorem r25bb_q0_par (F : S0xFac 9 s0x_S24 x)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ = 0) :
    x 3 = x 4 + x 5 - x 0 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ = 0 := by
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have ne := fun {a b : Fin 7} (h : a ≠ b) => ViewGen.sub_ne_zero_of_ne F h
  have hA : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 (ne (by decide))
  have hB : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (ne (by decide))
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module
  have o4 : ⟪x 3 - x 4, x 4 - x 0⟫ = 0 := by
    rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_right, real_inner_comm, hra, neg_zero]
  have o5 : ⟪x 3 - x 5, x 5 - x 0⟫ = 0 := by
    rw [show x 5 - x 0 = -(x 0 - x 5) by abel, inner_neg_right, real_inner_comm, hr5, neg_zero]
  set A := ⟪x 4 - x 0, x 4 - x 0⟫ with hAd
  set B := ⟪x 5 - x 0, x 5 - x 0⟫ with hBd
  set C := ⟪x 4 - x 0, x 5 - x 0⟫ with hCd
  have CC : ⟪x 5 - x 0, x 4 - x 0⟫ = C := real_inner_comm _ _
  rw [h34] at o4
  rw [h35] at o5
  rw [h34, h35] at hQ
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, CC,
    ← hAd, ← hBd, ← hCd] at o4 o5 hQ
  have e1 : (s - 1) * A + t * C = 0 := by linarith
  have e2 : s * C + (t - 1) * B = 0 := by linarith
  have hC0 : C = 0 := by
    have : (1 - s - t) * C = 0 := by linear_combination hQ - s * e1 - t * e2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  rw [hC0] at e1 e2
  have hs1 : s = 1 := by
    have : (s - 1) * A = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hA.ne'
  have ht1 : t = 1 := by
    have : (t - 1) * B = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hB.ne'
  subst hs1 ht1
  refine ⟨?_, hC0⟩
  have := hdec
  simp only [one_smul] at this
  rw [show x 3 = x 3 - x 0 + x 0 by abel, this]; abel

/-- The six box-corner hypotheses of `isRupert_box_of_facets` from R25bb and `Q = 0`. -/
theorem r25bb_q0_hyps (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ = 0) :
    x 3 = x 4 + x 5 - x 0 ∧ ⟪F.N 4, x 2 - x 3⟫ = 0 ∧ ⟪x 5 - x 0, x 2 - x 3⟫ = 0 ∧
      ⟪x 5 - x 0, x 6 - x 0⟫ = 0 ∧ ⟪x 2 - x 0, x 4 - x 0⟫ = 0 ∧
      ⟪x 6 - x 0, x 4 - x 0⟫ = ⟪x 4 - x 0, x 4 - x 0⟫ := by
  obtain ⟨hP, hR⟩ := r25bb_q0_par F hra hr5 hQ
  obtain ⟨r, hr⟩ := Minimality.T24.OSpec.offv_bb_par F h4 h5 hra hb he
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  have hb' : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
  have hRc : ⟪x 5 - x 0, x 4 - x 0⟫ = 0 := by rw [real_inner_comm]; exact hR
  have h23 : x 2 - x 3 = (x 2 - x 5) - (x 4 - x 0) := by rw [hP]; abel
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h23, inner_sub_right, e25, real_inner_smul_right, F.inner_sub, F.inner_sub]
    rw [F.zero 4 4 (by decide), F.zero 4 6 (by decide), F.zero 4 0 (by decide)]; ring
  · rw [h23, inner_sub_right, real_inner_comm, hb', hRc]; ring
  · rw [show x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) by abel, inner_add_right, real_inner_comm,
      h5, hRc]; ring
  · rw [show x 2 - x 0 = (x 2 - x 5) + (x 5 - x 0) by abel, inner_add_left, he, hRc]; ring
  · rw [show x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) by abel, inner_add_left, h4]
    rw [zero_add]

/-- **Q = 0 stratum of R25bb is Rupert** (box corner of stratum P). -/
theorem r25bb_q0_box (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hQ : ⟪x 3 - x 4, x 3 - x 5⟫ = 0) :
    IsRupert (univ.image x) := by
  obtain ⟨hP, hE, hw, hs, h2, h6⟩ := r25bb_q0_hyps F h4 h5 hra hb he hr5 hQ
  exact Minimality.T24.Par.isRupert_box_of_facets F hP hE hw hs h2 h6

/-- Dispatcher form: R25bb piece, split on the sign of `Q`; the `Q = 0` branch closes, the others are
handed to the given closers. -/
theorem r25bb_q0_or (F : S0xFac 9 s0x_S24 x)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0)
    (hpos : 0 < ⟪x 3 - x 4, x 3 - x 5⟫ → IsRupert (univ.image x))
    (hneg : ⟪x 3 - x 4, x 3 - x 5⟫ < 0 → IsRupert (univ.image x)) :
    IsRupert (univ.image x) := by
  rcases lt_trichotomy ⟪x 3 - x 4, x 3 - x 5⟫ 0 with h | h | h
  · exact hneg h
  · exact r25bb_q0_box F h4 h5 hra hb he hr5 h
  · exact hpos h

end Minimality.T24.OSpec

