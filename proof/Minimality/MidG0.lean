module

public import Minimality.MidTwoView
public import Minimality.Type24ViewGen

@[expose] public section

/-!
# s174: the `g = 0` middle piece below `z0` (scratch, not in the tree)

At `g = 0` (`⟪N4, u⟫ = 0`, `u = x3 - x2`), `z_i = ⟪x_i, u⟫`:
* `z0 < z5` or `z0 < z6`: view A (`isRupert_mid_g0_up`, s173).
* `z5 < z0`, `z6 ≤ z0`: view P = `(u, x2 - x0, 0)` on the pentagon rim `![0,5,2,6,4]`
  (`U = {D,G,H,I}`, `Dn = {A,B,C,E,F}`) when `z5 < z4`, else view A (`z3 < z5`).
* left: the seam `z5 = z0` (`z6 ≤ z0`); view A closes its part `⟪x5 - x0, x2 - x0⟫ < 0`.
-/

set_option autoImplicit false

namespace Minimality.MidG0

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView

/-- View P: `LexCell` on rim `cPent32 = ![0,5,2,6,4]` at `(x3 - x2, x2 - x0, 0)` (`E` down). -/
theorem isRupert_mid_viewP_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hR : RobUniLex (fun i => (⟪x (cPent32 i), x 3 - x 2⟫, ⟪x (cPent32 i), x 2 - x 0⟫,
      ⟪x (cPent32 i), (0 : ℝ³)⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 4, 5}
  have hcyc : S0xCycUD s0x_S24 cPent32 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_cPent32 hcyc (x 3 - x 2) (x 2 - x 0) 0 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]
        exact neg_pos.mpr (F.neg 6 0 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]
        exact neg_pos.mpr (F.neg 7 0 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact Or.inl (neg_pos.mpr hB)
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · refine Or.inr ⟨by rw [hE0, neg_zero], Or.inl ?_⟩
      rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero]
      exact neg_pos.mpr (F.neg 4 2 (by decide))
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 5 3 (by decide))

/-- Pentagon rim certificate: `z5 < z0`, `z5 < z4`, `z6 < z4`, and `z2 < z5 or z2 < z6`. -/
private theorem robUniLex_pent_g0 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h10 : LexLt3 (z 1) (z 0)) (h14 : LexLt3 (z 1) (z 4)) (h34 : LexLt3 (z 3) (z 4))
    (h2 : LexLt3 (z 2) (z 1) ∨ LexLt3 (z 2) (z 3)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(1, 0)], [(1, 4)], [(3, 4)], [(2, 1), (2, 3)]]
    ⟨h10, h14, h34, h2⟩ (by decide)

/-- At `g = 0`, `u = x3 - x2` lies in the plane of `E = 046`: `u = α (x4 - x0) + β (x6 - x0)`
with `α > 0` (facet `B` down) and `α + β > 0` (facet `I` up). -/
private theorem g0_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0) :
    ∃ α β : ℝ, 0 < α ∧ 0 < α + β ∧ x 3 - x 2 = α • (x 4 - x 0) + β • (x 6 - x 0) := by
  have hB4 : ⟪F.N 1, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]; exact F.neg 1 4 (by decide)
  have hB6 : ⟪F.N 1, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_zero]
  have hD4 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide), sub_zero]
  have hD6 : ⟪F.N 3, x 6 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), sub_zero]; exact F.neg 3 6 (by decide)
  have hE4 : ⟪F.N 4, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide), sub_zero]
  have hE6 : ⟪F.N 4, x 6 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 6 (by decide), sub_zero]
  set α : ℝ := ⟪F.N 1, x 3 - x 2⟫ / ⟪F.N 1, x 4 - x 0⟫ with hα
  set β : ℝ := ⟪F.N 3, x 3 - x 2⟫ / ⟪F.N 3, x 6 - x 0⟫ with hβ
  have hw : x 3 - x 2 - α • (x 4 - x 0) - β • (x 6 - x 0) = 0 := by
    have hNE : F.N 4 ≠ 0 := by
      intro h0
      have := F.neg 4 1 (by decide)
      have h := F.inner_sub 4 1 0
      rw [h0, inner_zero_left, F.zero 4 0 (by decide), sub_zero] at h
      linarith
    refine eq_zero_of_perp_frame hNE (n₁ := x 4 - x 0) (n₂ := x 6 - x 0)
      (b₁ := F.N 1) (b₂ := F.N 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [real_inner_comm]; exact hE4
    · rw [real_inner_comm]; exact hB4.ne
    · rw [real_inner_comm]; exact hE6
    · rw [real_inner_comm]; exact hB6
    · rw [real_inner_comm]; exact hD6.ne
    · rw [real_inner_comm, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hE0, hE4, hE6]; ring
    · rw [real_inner_comm, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hB6, hα, div_mul_cancel₀ _ hB4.ne]; ring
    · rw [real_inner_comm, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hD4, hβ, div_mul_cancel₀ _ hD6.ne]; ring
  have hu : x 3 - x 2 = α • (x 4 - x 0) + β • (x 6 - x 0) := by
    rw [← sub_eq_zero, ← hw]; abel
  refine ⟨α, β, div_pos_of_neg_of_neg hB hB4, ?_, hu⟩
  -- facet I = 346: ⟪N8, u⟫ = -f8(x2) > 0 and = (α + β) (-f8(x0))
  have hI : ⟪F.N 8, x 3 - x 2⟫ = (α + β) * (-F.f 8 (x 0)) := by
    rw [hu, inner_add_right, inner_smul_right, inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have hIp : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 8 2 (by decide))
  have h0 : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
  rw [hI] at hIp
  exact (pos_iff_pos_of_mul_pos hIp).mpr h0

/-- At `g = 0`: `z6 ≤ z0` forces `z6 < z4` (`⟪u, u⟫ = α (z4 - z0) + β (z6 - z0) > 0`). -/
theorem g0_z6_lt_z4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h6 : ⟪x 6, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫) :
    ⟪x 6, x 3 - x 2⟫ < ⟪x 4, x 3 - x 2⟫ := by
  obtain ⟨α, β, hα, hαβ, hu⟩ := g0_decomp F hB hE0
  have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
    absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
  have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
  have hq : ⟪x 3 - x 2, x 3 - x 2⟫ =
      α * (⟪x 4, x 3 - x 2⟫ - ⟪x 0, x 3 - x 2⟫) + β * (⟪x 6, x 3 - x 2⟫ - ⟪x 0, x 3 - x 2⟫) := by
    have e : ⟪x 3 - x 2, x 3 - x 2⟫ = ⟪α • (x 4 - x 0) + β • (x 6 - x 0), x 3 - x 2⟫ := by
      rw [← hu]
    rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
  by_contra hc
  push Not at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hα.le, mul_nonpos_of_nonneg_of_nonpos hαβ.le (sub_nonpos.mpr h6)]

/-- `z4 ≤ z5 < z0` forces `z3 < z5` (from `hx3` and facet `I`: `(s + t - 1) f8(x0) = t f8(x5)`). -/
private theorem g0_z3_lt_z5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (h45 : ⟪x 4, x 3 - x 2⟫ ≤ ⟪x 5, x 3 - x 2⟫) :
    ⟪x 3, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ := by
  have hI := congrArg (fun v => ⟪F.N 8, v⟫) hx3
  simp only [inner_add_right, inner_smul_right, F.inner_sub, F.zero 8 3 (by decide),
    F.zero 8 4 (by decide)] at hI
  have f0 := F.neg 8 0 (by decide)
  have f5 := F.neg 8 5 (by decide)
  have hst : 1 < s + t := by nlinarith
  have hz := congrArg (fun v => ⟪v, x 3 - x 2⟫) hx3
  simp only [inner_add_left, inner_smul_left, inner_sub_left, RCLike.conj_to_real] at hz
  nlinarith [mul_le_mul_of_nonneg_left h45 hs.le]

/-- **s174**: at `g = 0`, `z5 < z0` and `z6 ≤ z0` close (view P or view A). -/
private theorem isRupert_mid_g0_down {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (h6 : ⟪x 6, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫) :
    IsRupert (univ.image x) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨-, L2⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  have L2' : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨ ⟪x 2, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
    rcases L2 with h | h | h | h
    · exact absurd h (not_lt.mpr h5.le)
    · exact absurd h (not_lt.mpr h6)
    · exact Or.inl h
    · exact Or.inr h
  by_cases h45 : ⟪x 5, x 3 - x 2⟫ < ⟪x 4, x 3 - x 2⟫
  · have h64 := g0_z6_lt_z4 F hB hE0 h6
    refine isRupert_mid_viewP_g0 F hB hE0 (robUniLex_pent_g0 _ ?_ ?_ ?_ ?_)
    · exact Or.inl (by simpa [cPent32] using sub_pos.mpr h5)
    · exact Or.inl (by simpa [cPent32] using sub_pos.mpr h45)
    · exact Or.inl (by simpa [cPent32] using sub_pos.mpr h64)
    · rcases L2' with h | h
      · exact Or.inl (Or.inl (by simpa [cPent32] using sub_pos.mpr h))
      · exact Or.inr (Or.inl (by simpa [cPent32] using sub_pos.mpr h))
  · have h35 := g0_z3_lt_z5 F hs ht hx3 h5 (not_lt.mp h45)
    refine isRupert_mid_viewA_g0 F hB hE0 (LexCell.robUniLex_four_of_mixed ?_ ?_)
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h35)⟩
    · exact ⟨(0, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h5)⟩

/-- Seam part: `z5 = z0` and `⟪x5 - x0, x2 - x0⟫ < 0` close by view A (second key breaks the tie). -/
private theorem isRupert_mid_g0_seamA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (hw : ⟪x 5 - x 0, x 2 - x 0⟫ < 0) :
    IsRupert (univ.image x) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨L1, -⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  have hw' : ⟪x 0, x 0 - x 2⟫ < ⟪x 5, x 0 - x 2⟫ := by
    have e : ⟪x 5 - x 0, x 2 - x 0⟫ = ⟪x 0, x 0 - x 2⟫ - ⟪x 5, x 0 - x 2⟫ := by
      rw [← neg_sub (x 0) (x 2), inner_neg_right, inner_sub_left]; ring
    linarith
  refine isRupert_mid_viewA_g0 F hB hE0 (LexCell.robUniLex_four_of_mixed ?_ ?_)
  · refine ⟨(0, 1), by decide, Or.inr ⟨?_, Or.inl ?_⟩⟩
    · simp [cQuad23, h5]
    · simpa [cQuad23] using sub_pos.mpr hw'
  · rcases L1 with h | h | h | h
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(2, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact absurd h (by rw [h5]; exact lt_irrefl _)
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩

/-- View A'': `LexCell` on rim `![0,5,3,6]` at `(x3 - x2, x6 - x2, x5 - x2)` (`g = 0`; `H` edge-on
to second order, down at third; `E` up and `G` down at second order). -/
private theorem isRupert_mid_viewA2_g0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (hR : RobUniLex (fun i => (⟪x (cQuad23 i), x 3 - x 2⟫, ⟪x (cQuad23 i), x 6 - x 2⟫,
      ⟪x (cQuad23 i), x 5 - x 2⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
  have hcyc : S0xCycUD s0x_S24 cQuad23 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad23 hcyc (x 3 - x 2) (x 6 - x 2) (x 5 - x 2) ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 3 2 (by decide))
    · refine Or.inr ⟨hE0, Or.inl ?_⟩
      rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 4 2 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 8 2 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 0 3 (by decide))
    · exact Or.inl (neg_pos.mpr hB)
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 2 3 (by decide))
    · refine Or.inl ?_
      rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
      exact neg_pos.mpr (F.neg 5 3 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 6 6 (by decide))
    · refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 7 6 (by decide), F.zero 7 2 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]
        exact neg_pos.mpr (F.neg 7 5 (by decide))

/-- Seam part: `z5 = z0` and `⟪x5 - x0, x6 - x2⟫ > 0` close by view A''. -/
private theorem isRupert_mid_g0_seamA2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (hw : 0 < ⟪x 5 - x 0, x 6 - x 2⟫) :
    IsRupert (univ.image x) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨L1, -⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  have hw' : ⟪x 0, x 6 - x 2⟫ < ⟪x 5, x 6 - x 2⟫ := by
    rw [inner_sub_left] at hw; linarith
  refine isRupert_mid_viewA2_g0 F hB hE0 (LexCell.robUniLex_four_of_mixed ?_ ?_)
  · refine ⟨(0, 1), by decide, Or.inr ⟨?_, Or.inl ?_⟩⟩
    · simp [cQuad23, h5]
    · simpa [cQuad23] using sub_pos.mpr hw'
  · rcases L1 with h | h | h | h
    · exact ⟨(2, 1), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact ⟨(2, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩
    · exact absurd h (by rw [h5]; exact lt_irrefl _)
    · exact ⟨(0, 3), by decide, Or.inl (by simpa [cQuad23] using sub_pos.mpr h)⟩

/-- The `g = 0` residue after s174: the seam `z5 = z0` (`z6 ≤ z0`) with `⟪x5 - x0, x2 - x0⟫ ≥ 0`
and `⟪x5 - x0, x6 - x2⟫ ≤ 0`. -/
def MidG0Seam : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫ → 0 ≤ ⟪x 5 - x 0, x 2 - x 0⟫ →
  ⟪x 5 - x 0, x 6 - x 2⟫ ≤ 0 → IsRupert (univ.image x)

/-- Every middle shape at `g = 0` is Rupert, given the seam residue (no tie / `G0Side` split). -/
private theorem isRupert_mid_g0 (oS : MidG0Seam) {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : gdet x = 0) : IsRupert (univ.image x) := by
  have hM' := hM
  obtain ⟨hdom, hb⟩ := hM
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have hB := mid_hB F hb
  have hE0 := mid_hE0 F hg
  by_cases hup : ⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∨ ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫
  · exact isRupert_mid_g0_up F hs ht hx3 hB hE0 hup
  push Not at hup
  obtain ⟨h5, h6⟩ := hup
  rcases h5.lt_or_eq with h5 | h5
  · exact isRupert_mid_g0_down F hs ht hx3 hB hE0 h5 h6
  · by_cases hw : ⟪x 5 - x 0, x 2 - x 0⟫ < 0
    · exact isRupert_mid_g0_seamA F hs ht hx3 hB hE0 h5 hw
    · by_cases hw2 : 0 < ⟪x 5 - x 0, x 6 - x 2⟫
      · exact isRupert_mid_g0_seamA2 F hs ht hx3 hB hE0 h5 hw2
      · exact oS x F s t hM' hg h5 h6 (not_lt.mp hw) (not_lt.mp hw2)

private theorem midG0Open_of_seam (oS : MidG0Seam) : MidG0Open :=
  fun _ _ _ _ hM hg _ => isRupert_mid_g0 oS hM hg

/-- The middle piece with `MidG0Open` reduced to the seam `MidG0Seam`. -/
theorem middle_rupert_3 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (oS : MidG0Seam) (oO : MidT056ObtuseOpen) :
    IsRupert (univ.image x) :=
  middle_rupert_2 hM hg (midG0Open_of_seam oS) oO

end Minimality.MidG0
