import Minimality.MidG0

/-!
# s181: the `g = 0` seam `z5 = z0` (scratch, not in the tree)

At `u = x3 - x2` (`g = 0`) the facets `G = 235`, `H = 236`, `E = 046` are edge-on; the tilt picks
the sector.  Three rims at `u` with general tilts:
* `0526` (`G, H, E` up), `0536` (`E` up, `G, H` down), `05326` (`H, E` up, `G` down).
On the seam (`z5 = z0`) off `T056` (`z6 < z0`) they close unless (`MidG0SeamR`):
`⟪N_G, x6 - x0⟫ ≤ 0`, `⟪N_E, x5 - x2⟫ ≥ 0`, angle `0-5-2` non-acute, angle `5-0-6` non-acute,
`z3 ≥ z0`, `z4 ≥ z0`.
-/

set_option autoImplicit false

namespace Minimality.MidG0Seam

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0

/-- Rim `![0,5,3,2,6]`. -/
def c05326 : ZMod 5 → Fin 7 := ![0, 5, 3, 2, 6]

theorem inj_c05326 : Function.Injective c05326 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c05326]

section
variable {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)

theorem sUD : 0 < ⟪F.N 3, x 3 - x 2⟫ := by
  rw [F.inner_sub, F.zero 3 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 2 (by decide))
theorem sUI : 0 < ⟪F.N 8, x 3 - x 2⟫ := by
  rw [F.inner_sub, F.zero 8 3 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 8 2 (by decide))
theorem sUA : 0 < -⟪F.N 0, x 3 - x 2⟫ := by
  rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 0 2 (by decide), zero_sub]
  exact neg_pos.mpr (F.neg 0 3 (by decide))
theorem sUC : 0 < -⟪F.N 2, x 3 - x 2⟫ := by
  rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 2 2 (by decide), zero_sub]
  exact neg_pos.mpr (F.neg 2 3 (by decide))
theorem sUF : 0 < -⟪F.N 5, x 3 - x 2⟫ := by
  rw [← inner_neg_right, neg_sub, F.inner_sub, F.zero 5 2 (by decide), zero_sub]
  exact neg_pos.mpr (F.neg 5 3 (by decide))
theorem sUG : ⟪F.N 6, x 3 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 2 (by decide), sub_zero]
theorem sUH : ⟪F.N 7, x 3 - x 2⟫ = 0 := by
  rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 2 (by decide), sub_zero]
end

/-- Rim `![0,5,2,6]` at `(u, d1, d2)`: `U = {D,E,G,H,I}`, `Dn = {A,B,C,F}`. -/
theorem isRupert_rim0526 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (d1 d2 : ℝ³)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : LexPos3 ⟪F.N 4, x 3 - x 2⟫ ⟪F.N 4, d1⟫ ⟪F.N 4, d2⟫)
    (hG : LexPos3 ⟪F.N 6, x 3 - x 2⟫ ⟪F.N 6, d1⟫ ⟪F.N 6, d2⟫)
    (hH : LexPos3 ⟪F.N 7, x 3 - x 2⟫ ⟪F.N 7, d1⟫ ⟪F.N 7, d2⟫)
    (hR : RobUniLex (fun i => (⟪x (cQuad32 i), x 3 - x 2⟫, ⟪x (cQuad32 i), d1⟫,
      ⟪x (cQuad32 i), d2⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 6, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5}
  have hcyc : S0xCycUD s0x_S24 cQuad32 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad32 hcyc (x 3 - x 2) d1 d2 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (sUD F)
    · exact hE
    · exact hG
    · exact hH
    · exact Or.inl (sUI F)
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (sUA F)
    · exact Or.inl (neg_pos.mpr hB)
    · exact Or.inl (sUC F)
    · exact Or.inl (sUF F)

/-- Rim `![0,5,3,6]` at `(u, d1, d2)`: `U = {D,E,I}`, `Dn = {A,B,C,F,G,H}`. -/
theorem isRupert_rim0536 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (d1 d2 : ℝ³)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : LexPos3 ⟪F.N 4, x 3 - x 2⟫ ⟪F.N 4, d1⟫ ⟪F.N 4, d2⟫)
    (hG : LexPos3 (-⟪F.N 6, x 3 - x 2⟫) (-⟪F.N 6, d1⟫) (-⟪F.N 6, d2⟫))
    (hH : LexPos3 (-⟪F.N 7, x 3 - x 2⟫) (-⟪F.N 7, d1⟫) (-⟪F.N 7, d2⟫))
    (hR : RobUniLex (fun i => (⟪x (cQuad23 i), x 3 - x 2⟫, ⟪x (cQuad23 i), d1⟫,
      ⟪x (cQuad23 i), d2⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6, 7}
  have hcyc : S0xCycUD s0x_S24 cQuad23 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 4) F
    (EdgeViewLink.inj_of_fac24 F) inj_cQuad23 hcyc (x 3 - x 2) d1 d2 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (sUD F)
    · exact hE
    · exact Or.inl (sUI F)
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (sUA F)
    · exact Or.inl (neg_pos.mpr hB)
    · exact Or.inl (sUC F)
    · exact Or.inl (sUF F)
    · exact hG
    · exact hH

/-- Rim `![0,5,3,2,6]` at `(u, d1, d2)`: `U = {D,E,H,I}`, `Dn = {A,B,C,F,G}`. -/
theorem isRupert_rim05326 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (d1 d2 : ℝ³)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0)
    (hE : LexPos3 ⟪F.N 4, x 3 - x 2⟫ ⟪F.N 4, d1⟫ ⟪F.N 4, d2⟫)
    (hG : LexPos3 (-⟪F.N 6, x 3 - x 2⟫) (-⟪F.N 6, d1⟫) (-⟪F.N 6, d2⟫))
    (hH : LexPos3 ⟪F.N 7, x 3 - x 2⟫ ⟪F.N 7, d1⟫ ⟪F.N 7, d2⟫)
    (hR : RobUniLex (fun i => (⟪x (c05326 i), x 3 - x 2⟫, ⟪x (c05326 i), d1⟫,
      ⟪x (c05326 i), d2⟫))) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {3, 4, 7, 8}
  let Dn0 : Finset (Fin 9) := {0, 1, 2, 5, 6}
  have hcyc : S0xCycUD s0x_S24 c05326 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_c05326 hcyc (x 3 - x 2) d1 d2 ?_ ?_ hR
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (sUD F)
    · exact hE
    · exact hH
    · exact Or.inl (sUI F)
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (sUA F)
    · exact Or.inl (neg_pos.mpr hB)
    · exact Or.inl (sUC F)
    · exact Or.inl (sUF F)
    · exact hG

/-- CNF certificate for the pentagon `![0,5,3,2,6]`: `0 < 5`, `2 < 3`, `2 < 5`, `6 < 0`, `6 < 5`, `2 < 0`. -/
theorem robUniLex_05326 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h01 : LexLt3 (z 0) (z 1)) (h32 : LexLt3 (z 3) (z 2)) (h31 : LexLt3 (z 3) (z 1))
    (h40 : LexLt3 (z 4) (z 0)) (h41 : LexLt3 (z 4) (z 1)) (h30 : LexLt3 (z 3) (z 0)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(0, 1)], [(3, 2)], [(3, 1)], [(4, 0)], [(4, 1)], [(3, 0)]]
    ⟨h01, h32, h31, h40, h41, h30⟩ (by decide)

/-- CNF certificate for the pentagon `![0,5,2,6,4]` with `{0,5}` on top and `z6 < z4`. -/
theorem robUniLex_pent_top (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h21 : LexLt3 (z 2) (z 1)) (h40 : LexLt3 (z 4) (z 0)) (h34 : LexLt3 (z 3) (z 4))
    (h30 : LexLt3 (z 3) (z 0)) (h20 : LexLt3 (z 2) (z 0)) (h41 : LexLt3 (z 4) (z 1))
    (h31 : LexLt3 (z 3) (z 1)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(2, 1)], [(4, 0)], [(3, 4)], [(3, 0)], [(2, 0)], [(4, 1)], [(3, 1)]]
    ⟨h21, h40, h34, h30, h20, h41, h31⟩ (by decide)

/-- First-order strict comparison gives a lex comparison. -/
theorem lexLt_s181 {p q : ℝ × ℝ × ℝ} (h : p.1 < q.1) : LexLt3 p q := Or.inl (sub_pos.mpr h)

/-- Tie at first order, strict at second. -/
theorem lexEqLt_s181 {p q : ℝ × ℝ × ℝ} (h1 : p.1 = q.1) (h2 : p.2.1 < q.2.1) : LexLt3 p q :=
  Or.inr ⟨by rw [h1, sub_self], Or.inl (sub_pos.mpr h2)⟩

/-- The seam data shared by all leaves: piercing facts at `u`. -/
theorem seam_pierce {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫) (h6 : ⟪x 6, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫) :
    ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧ ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∧
    (⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨ ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨
      ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) := by
  obtain ⟨a0, a2, a3, m5, m6, ha0, ha2, ha3, hm5, hm6, hasum, hmsum, heq⟩ :=
    hpierce_of_facts F hs ht hx3
  have hdot := congrArg (fun v => ⟪v, x 3 - x 2⟫) heq
  simp only [inner_add_left, real_inner_smul_left] at hdot
  have h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have hne : x 3 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h =>
      absurd (EdgeViewLink.inj_of_fac24 F (a₁ := 3) (a₂ := 2) h) (by decide))
    have hpos : 0 < ⟪x 3 - x 2, x 3 - x 2⟫ := real_inner_self_pos.mpr hne
    rw [inner_sub_left] at hpos; linarith
  obtain ⟨L1, L2⟩ := mid_firstkey ha0 ha2 ha3 hm5 hm6 hasum hmsum hdot h23
  refine ⟨h23, ?_, ?_⟩
  · rcases L2 with h | h | h | h
    · exact absurd h (by rw [h5]; exact lt_irrefl _)
    · exact absurd h (not_lt.mpr h6)
    · exact h
    · linarith
  · rcases L1 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd h (by rw [h5]; exact lt_irrefl _)
    · exact Or.inr (Or.inr h)

/-- Leaf V3: `⟪N_G, x6 - x0⟫ > 0`: rim `0526` at `(u, x6 - x0, x6 - x2)`. -/
theorem seam_V3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h52 : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫) (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hγ : 0 < ⟪F.N 6, x 6 - x 0⟫) : IsRupert (univ.image x) := by
  refine isRupert_rim0526 F (x 6 - x 0) (x 6 - x 2) hB ?_ ?_ ?_ ?_
  · refine Or.inr ⟨hE0, Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 0 (by decide), sub_zero]
    · rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 2 (by decide))
  · exact Or.inr ⟨sUG F, Or.inl hγ⟩
  · refine Or.inr ⟨sUH F, Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 7 0 (by decide))
  · refine LexCell.robUniLex_four_of_mixed ⟨(2, 1), by decide, lexLt_s181 ?_⟩
      ⟨(0, 3), by decide, lexLt_s181 ?_⟩
    · simpa [cQuad32] using h52
    · simpa [cQuad32] using h60

/-- Leaf V3': `⟪N_E, x5 - x2⟫ < 0`: rim `0526` at `(u, x2 - x5, x2 - x0)`. -/
theorem seam_V3' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h52 : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫) (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hε : ⟪F.N 4, x 5 - x 2⟫ < 0) : IsRupert (univ.image x) := by
  refine isRupert_rim0526 F (x 2 - x 5) (x 2 - x 0) hB ?_ ?_ ?_ ?_
  · refine Or.inr ⟨hE0, Or.inl ?_⟩
    rw [← neg_sub, inner_neg_right]; exact neg_pos.mpr hε
  · refine Or.inr ⟨sUG F, Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub, F.zero 6 2 (by decide), F.zero 6 5 (by decide), sub_zero]
    · rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 0 (by decide))
  · refine Or.inr ⟨sUH F, Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 7 5 (by decide))
  · refine LexCell.robUniLex_four_of_mixed ⟨(2, 1), by decide, lexLt_s181 ?_⟩
      ⟨(0, 3), by decide, lexLt_s181 ?_⟩
    · simpa [cQuad32] using h52
    · simpa [cQuad32] using h60

/-- Leaf U4: `⟪N_E, x5 - x2⟫ ≥ 0` and angle `0-5-2` acute: rim `0536` at `(u, x5 - x2, x0 - x2)`. -/
theorem seam_U4 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (L1 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨ ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∨
      ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hε : 0 ≤ ⟪F.N 4, x 5 - x 2⟫) (hac : 0 < ⟪x 5 - x 0, x 5 - x 2⟫) :
    IsRupert (univ.image x) := by
  refine isRupert_rim0536 F (x 5 - x 2) (x 0 - x 2) hB ?_ ?_ ?_ ?_
  · refine Or.inr ⟨hE0, ?_⟩
    rcases hε.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h.symm, ?_⟩
      rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 2 (by decide))
  · refine Or.inr ⟨by rw [sUG F, neg_zero], Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub, F.zero 6 5 (by decide), F.zero 6 2 (by decide), sub_zero, neg_zero]
    · rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 6 0 (by decide))
  · refine Or.inr ⟨by rw [sUH F, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 2 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 7 5 (by decide))
  · have hac' : ⟪x 0, x 5 - x 2⟫ < ⟪x 5, x 5 - x 2⟫ := by rw [inner_sub_left] at hac; linarith
    refine LexCell.robUniLex_four_of_mixed ⟨(0, 1), by decide, lexEqLt_s181 ?_ ?_⟩ ?_
    · simp [cQuad23, h5]
    · simpa [cQuad23] using hac'
    · rcases L1 with h | h | h
      · exact ⟨(2, 1), by decide, lexLt_s181 (by simpa [cQuad23] using h)⟩
      · exact ⟨(2, 3), by decide, lexLt_s181 (by simpa [cQuad23] using h)⟩
      · exact ⟨(0, 3), by decide, lexLt_s181 (by simpa [cQuad23] using h)⟩

/-- Leaf Q1: `⟪N_G, x6 - x0⟫ ≤ 0` and angle `5-0-6` acute: rim `05326` at `(u, x6 - x0, x6 - x2)`. -/
theorem seam_Q1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h23 : ⟪x 2, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) (h52 : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫)
    (hγ : ⟪F.N 6, x 6 - x 0⟫ ≤ 0) (hac : 0 < ⟪x 5 - x 0, x 6 - x 0⟫) :
    IsRupert (univ.image x) := by
  refine isRupert_rim05326 F (x 6 - x 0) (x 6 - x 2) hB ?_ ?_ ?_ ?_
  · refine Or.inr ⟨hE0, Or.inr ⟨?_, ?_⟩⟩
    · rw [F.inner_sub, F.zero 4 6 (by decide), F.zero 4 0 (by decide), sub_zero]
    · rw [F.inner_sub, F.zero 4 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 2 (by decide))
  · refine Or.inr ⟨by rw [sUG F, neg_zero], ?_⟩
    rcases hγ.lt_or_eq with h | h
    · exact Or.inl (neg_pos.mpr h)
    · refine Or.inr ⟨by rw [h, neg_zero], ?_⟩
      rw [F.inner_sub, F.zero 6 2 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 6 6 (by decide))
  · refine Or.inr ⟨sUH F, Or.inl ?_⟩
    rw [F.inner_sub, F.zero 7 6 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 7 0 (by decide))
  · have hac' : ⟪x 0, x 6 - x 0⟫ < ⟪x 5, x 6 - x 0⟫ := by rw [inner_sub_left] at hac; linarith
    refine robUniLex_05326 _ (lexEqLt_s181 ?_ ?_) (lexLt_s181 ?_) (lexLt_s181 ?_)
      (lexLt_s181 ?_) (lexLt_s181 ?_) (lexLt_s181 ?_)
    · simp [c05326, h5]
    · simpa [c05326] using hac'
    · simpa [c05326] using h23
    · simpa [c05326] using h52
    · simpa [c05326] using h60
    · simpa [c05326, h5] using h60
    · simpa [c05326, ← h5] using h52

/-- Leaf A: `z3 < z0` on the seam: view A (`d1 = x0 - x2`), `{0,5}` on top. -/
theorem seam_A {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (h30 : ⟪x 3, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    IsRupert (univ.image x) := by
  refine isRupert_mid_viewA_g0 F hB hE0 (LexCell.robUniLex_four_of_mixed
    ⟨(2, 1), by decide, lexLt_s181 ?_⟩ ⟨(0, 3), by decide, lexLt_s181 ?_⟩)
  · simpa [cQuad23, h5] using h30
  · simpa [cQuad23] using h60

/-- Leaf P: `z4 < z0` on the seam: view P (`d1 = x2 - x0`), `{0,5}` on top. -/
theorem seam_P {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hB : ⟪F.N 1, x 3 - x 2⟫ < 0) (hE0 : ⟪F.N 4, x 3 - x 2⟫ = 0)
    (h5 : ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫)
    (h52 : ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫)
    (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) (h40 : ⟪x 4, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    IsRupert (univ.image x) := by
  have h64 := g0_z6_lt_z4 F hB hE0 h60.le
  refine isRupert_mid_viewP_g0 F hB hE0 (robUniLex_pent_top _ (lexLt_s181 ?_) (lexLt_s181 ?_)
    (lexLt_s181 ?_) (lexLt_s181 ?_) (lexLt_s181 ?_) (lexLt_s181 ?_) (lexLt_s181 ?_))
  · simpa [cPent32] using h52
  · simpa [cPent32] using h40
  · simpa [cPent32] using h64
  · simpa [cPent32] using h60
  · simpa [cPent32, h5] using h52
  · simpa [cPent32, h5] using h40
  · simpa [cPent32, h5] using h60

/-- **s181 residue (off `T056`)**: the seam where every `u`-tilt fails (EXACT census: the `u` family
fails on exactly these samples). -/
def MidG0SeamR : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  ⟪F.N 6, x 6 - x 0⟫ ≤ 0 → 0 ≤ ⟪F.N 4, x 5 - x 2⟫ →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  IsRupert (univ.image x)

/-- The `T056` part of the seam at `g = 0` (`z5 = z6 = z0`), with the s174 seam literals. -/
def MidG0SeamT056 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ → 0 ≤ ⟪x 5 - x 0, x 2 - x 0⟫ →
  ⟪x 5 - x 0, x 6 - x 2⟫ ≤ 0 → IsRupert (univ.image x)

/-- **s181**: `MidG0Seam` from the residue `MidG0SeamR` and the `T056` part. -/
theorem midG0Seam_of (oR : MidG0SeamR) (oT : MidG0SeamT056) : MidG0Seam := by
  intro x F s t hM hg h5 h6 hw1 hw2
  rcases h6.lt_or_eq with h60 | h60
  swap
  · exact oT x F s t hM hg h5 h60 hw1 hw2
  have hM' := hM
  obtain ⟨hdom, hb⟩ := hM
  obtain ⟨_, _, _, _, hs, ht, hx3, _⟩ := hdom
  have hB := mid_hB F hb
  have hE0 := mid_hE0 F hg
  obtain ⟨h23, h52, L1⟩ := seam_pierce F hs ht hx3 h5 h6
  by_cases hγ : 0 < ⟪F.N 6, x 6 - x 0⟫
  · exact seam_V3 F hB hE0 h52 h60 hγ
  push Not at hγ
  by_cases hε : ⟪F.N 4, x 5 - x 2⟫ < 0
  · exact seam_V3' F hB hE0 h52 h60 hε
  push Not at hε
  by_cases ha5 : 0 < ⟪x 5 - x 0, x 5 - x 2⟫
  · exact seam_U4 F hB hE0 h5 L1 hε ha5
  push Not at ha5
  by_cases ha0 : 0 < ⟪x 5 - x 0, x 6 - x 0⟫
  · exact seam_Q1 F hB hE0 h5 h23 h52 h60 hγ ha0
  push Not at ha0
  by_cases h30 : ⟪x 3, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫
  · exact seam_A F hB hE0 h5 h60 h30
  push Not at h30
  by_cases h40 : ⟪x 4, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫
  · exact seam_P F hB hE0 h5 h52 h60 h40
  push Not at h40
  exact oR x F s t hM' hg h5 h60 hγ hε ha5 ha0 h30 h40

/-- The middle piece open only at the off-T056 seam residue `MidG0SeamR`, the T056 part of the
`g = 0` seam `MidG0SeamT056`, and the obtuse triple tie at `g > 0`. -/
theorem middle_rupert_4 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (oR : MidG0SeamR) (oT : MidG0SeamT056) (oO : MidT056ObtuseOpen) :
    IsRupert (univ.image x) :=
  middle_rupert_3 hM hg (midG0Seam_of oR oT) oO

end Minimality.MidG0Seam
