module

public import Minimality.G12CellASplit
public import Minimality.Type24OffOB1GLc

@[expose] public section

/-!
# G12A1Tie: letter A1 without the tie exclusions `a1d 0, 2, 5 != 0`

Lex view `(m, -N8, x4 - x6)`, `m = footVec (x 4) (x 6) (x 3)`.  Each facet normal is lexicographically up or down
(`lexfree`).  The rim is picked from the lex signs of `N0, N5, N2` and closed by `rimAny`.  The tie `z4 = z6` is broken at
level 3 (`<x4 - x6, x4 - x6> > 0`).
-/

namespace Minimality.G12A1Tie

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.SweepIds Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1 Minimality.G10Core2
  Minimality.G10Core3 Minimality.G11bCells Minimality.G11bCells2 Minimality.G13Letter635 Minimality.G11bT3Letter
  Minimality.G12Letter Minimality.G12Dichotomy Minimality.MirrorSym Minimality.ChainTails13
  Minimality.G13Assembly2 Minimality.G13Corner7Proof Minimality.G12CellLetters Minimality.LongestEdge Minimality.TailR0Cells
open Minimality.T24.Kenobi Minimality.T24.Z0 Minimality.T24.ChamberAssembly
open Minimality.FootView126 Minimality.FootView025 Minimality.GlueChain
open Minimality.ChainTails Minimality.ChainTails2 Minimality.ChainTails3 Minimality.ChainTails4
open Minimality.ChainTails5 Minimality.ChainTails6 Minimality.ChainTails7 Minimality.ChainTails8
open Minimality.ChainTails10 Minimality.ChainTails12
open Minimality.MuReciprocal Minimality.ChainTails9
open Minimality.RimBridge24
open Minimality.G11bT3Small Minimality.G12CellCSplit
open Minimality.G12CellASplit Minimality.G12CellLetters Minimality.EdgeOrient24 Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

abbrev LP : ℝ → ℝ → ℝ → Prop := Minimality.Circle012Lex.LexPos3

def UPl (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LP ⟪F.N t, footVec (x 4) (x 6) (x 3)⟫ ⟪F.N t, -(F.N 8)⟫ ⟪F.N t, x 4 - x 6⟫

def DNl (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LP (-⟪F.N t, footVec (x 4) (x 6) (x 3)⟫) (-⟪F.N t, -(F.N 8)⟫) (-⟪F.N t, x 4 - x 6⟫)

/-- `i` is lexicographically higher than `j` at the view `(m, -N8, x4 - x6)`. -/
def LD (F : S0xFac 9 s0x_S24 x) (i j : Fin 7) : Prop :=
  LP ⟪x i - x j, footVec (x 4) (x 6) (x 3)⟫ ⟪x i - x j, -(F.N 8)⟫ ⟪x i - x j, x 4 - x 6⟫

theorem LD_of_lt (F : S0xFac 9 s0x_S24 x) {i j : Fin 7} (h : a1z x j < a1z x i) : LD F i j :=
  Or.inl (by unfold a1z at h; rw [inner_sub_left]; linarith)

theorem up_of_pos (F : S0xFac 9 s0x_S24 x) {t : Fin 9} (h : 0 < a1d F t) : UPl F t := Or.inl h

theorem dn_of_neg (F : S0xFac 9 s0x_S24 x) {t : Fin 9} (h : a1d F t < 0) : DNl F t := Or.inl (neg_pos.2 h)

theorem le_of_up (F : S0xFac 9 s0x_S24 x) {t : Fin 9} (h : UPl F t) : 0 ≤ a1d F t := by
  unfold UPl LP Minimality.Circle012Lex.LexPos3 at h
  unfold a1d
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

theorem le_of_dn (F : S0xFac 9 s0x_S24 x) {t : Fin 9} (h : DNl F t) : a1d F t ≤ 0 := by
  unfold DNl LP Minimality.Circle012Lex.LexPos3 at h
  unfold a1d
  rcases h with h | ⟨h, -⟩
  · linarith
  · linarith

theorem Nne (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : F.N t ≠ 0 := by
  obtain ⟨j, i, hj, hi⟩ := s24_off t
  intro h0
  have h2 : ⟪F.N t, x i - x j⟫ = 0 := by rw [h0, inner_zero_left]
  rw [F.inner_sub, F.zero t j hj] at h2
  have := F.neg t i hi
  linarith

theorem m_ne (F : S0xFac 9 s0x_S24 x) : footVec (x 4) (x 6) (x 3) ≠ 0 := by
  intro h0; have := a1d4_pos F; unfold a1d at this; rw [h0, inner_zero_right] at this; exact lt_irrefl _ this

theorem N8_ne (F : S0xFac 9 s0x_S24 x) : F.N 8 ≠ 0 := Nne F 8

theorem dn8 (F : S0xFac 9 s0x_S24 x) : DNl F 8 := by
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · have := a1d8_zero F; unfold a1d at this; rw [this]; simp
  · rw [inner_neg_right, neg_neg]; exact real_inner_self_pos.2 (N8_ne F)

theorem LD46 (F : S0xFac 9 s0x_S24 x) : LD F 4 6 := by
  have hinj := inj_of_fac24 F
  have hn : x 4 - x 6 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  refine Or.inr ⟨?_, Or.inr ⟨?_, real_inner_self_pos.2 hn⟩⟩
  · have := a1_z46 hinj; unfold a1z at this; rw [inner_sub_left]; linarith
  · rw [inner_neg_right, real_inner_comm, kfacet_perp F (p := 4) (q := 6) (by decide) (by decide)]; simp

/-- Each facet normal is lexicographically up or down. -/
theorem lexfree (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : UPl F t ∨ DNl F t := by
  have hinj := inj_of_fac24 F
  have hn : x 4 - x 6 ≠ 0 := sub_ne_zero.2 (hinj.ne (by decide))
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := by
    intro h0; have := a1d4_pos F; unfold a1d at this; rw [h0, inner_zero_right] at this; exact lt_irrefl _ this
  have o1 : ⟪F.N 8, footVec (x 4) (x 6) (x 3)⟫ = 0 := a1d8_zero F
  have o2 : ⟪F.N 8, x 4 - x 6⟫ = 0 := kfacet_perp F (p := 4) (q := 6) (by decide) (by decide)
  have o3 : ⟪footVec (x 4) (x 6) (x 3), x 4 - x 6⟫ = 0 := by
    have := footVec_tie (C := x 3) (hinj.ne (show (4 : Fin 7) ≠ 6 by decide))
    rw [real_inner_comm, inner_sub_left]; linarith
  by_cases ha : ⟪F.N t, footVec (x 4) (x 6) (x 3)⟫ = 0
  · by_cases hb : ⟪F.N t, -(F.N 8)⟫ = 0
    · by_cases hc : ⟪F.N t, x 4 - x 6⟫ = 0
      · exfalso
        obtain ⟨p, q, r, hpqr⟩ := glc_orth3 (F.N 8) (footVec (x 4) (x 6) (x 3)) (x 4 - x 6) (F.N t)
          (N8_ne F) hm hn o1 o2 o3
        have h8 : ⟪F.N t, F.N 8⟫ = 0 := by rw [inner_neg_right] at hb; linarith
        have : ⟪F.N t, F.N t⟫ = 0 := by
          have e : ⟪F.N t, F.N t⟫ = ⟪F.N t, p • F.N 8 + q • footVec (x 4) (x 6) (x 3) + r • (x 4 - x 6)⟫ := by
            rw [← hpqr]
          rw [e, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_smul_right, h8, ha, hc]; ring
        exact Nne F t (inner_self_eq_zero.1 this)
      · rcases lt_or_gt_of_ne hc with h | h
        · exact Or.inr (Or.inr ⟨by rw [ha]; simp, Or.inr ⟨by rw [hb]; simp, by linarith⟩⟩)
        · exact Or.inl (Or.inr ⟨ha, Or.inr ⟨hb, h⟩⟩)
    · rcases lt_or_gt_of_ne hb with h | h
      · exact Or.inr (Or.inr ⟨by rw [ha]; simp, Or.inl (by linarith)⟩)
      · exact Or.inl (Or.inr ⟨ha, Or.inl h⟩)
  · rcases lt_or_gt_of_ne ha with h | h
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (Or.inl h)

theorem d_rev (p q u v : ℝ³) : Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  simp only [Minimality.det3_expand, PiLp.sub_apply]; ring

theorem d_sw (e u v : ℝ³) : Minimality.det3 e v u = -Minimality.det3 e u v := by
  simp only [Minimality.det3_expand]; ring

macro "eT " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [d_sw]; linarith [$E])
  | (rw [d_rev]; linarith [$E])
  | (rw [d_rev, d_sw]; linarith [$E]))

/-- R1: rim `4-6-1-0` (`N0, N5` down). -/
theorem rim_R1 (F : S0xFac 9 s0x_S24 x) (h8 : DNl F 8) (h4 : UPl F 4) (h1 : UPl F 1) (h3 : DNl F 3)
    (h0 : DNl F 0) (h5 : DNl F 5) (z46 : a1z x 4 = a1z x 6) (D3 : a1z x 1 < a1z x 0)
    (D5 : a1z x 6 ≠ a1z x 0) : IsRupert (univ.image x) := by
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := m_ne F
  have L46 := LD46 F
  refine rimAny F (footVec (x 4) (x 6) (x 3)) (-(F.N 8)) (x 4 - x 6) hm (by decide : 3 ≤ 4)
    rimA1_1 injA1_1 ![8, 5, 0, 3] ![4, 1, 1, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      eT (edge46_48 F)
    · show orientSign x * Minimality.det3 (x 1 - x 6) (F.N 5) (F.N 1) < 0
      eT (edge16_15 F)
    · show orientSign x * Minimality.det3 (x 0 - x 1) (F.N 0) (F.N 1) < 0
      eT (edge01_01 F)
    · show orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0
      eT (edge04_34 F)
  · intro i; fin_cases i
    · exact h8
    · exact h5
    · exact h0
    · exact h3
  · intro i; fin_cases i
    · exact h4
    · exact h1
    · exact h1
    · exact h4
  · rcases lt_or_gt_of_ne D5 with h | h
    · refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (LD_of_lt (i := 0) (j := 4) F (by rw [z46]; exact h))
      · exact Or.inl L46
      · exact Or.inr (LD_of_lt F D3)
      · exact absurd rfl hi
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl L46
      · exact Or.inr (LD_of_lt F D3)
      · exact Or.inr (LD_of_lt (i := 4) (j := 0) F (by rw [z46]; exact h))

/-- R2: rim `4-6-2-0` (`N5, N0` up, `N2` down). -/
theorem rim_R2 (F : S0xFac 9 s0x_S24 x) (h8 : DNl F 8) (h4 : UPl F 4) (h3 : DNl F 3) (h7 : DNl F 7)
    (h5 : UPl F 5) (h2 : DNl F 2) (h0 : UPl F 0) (z46 : a1z x 4 = a1z x 6)
    (D1 : a1z x 2 < a1z x 6) (D20 : a1z x 2 < a1z x 0) (D5 : a1z x 6 ≠ a1z x 0) :
    IsRupert (univ.image x) := by
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := m_ne F
  have L46 := LD46 F
  refine rimAny F (footVec (x 4) (x 6) (x 3)) (-(F.N 8)) (x 4 - x 6) hm (by decide : 3 ≤ 4)
    rimA1_2 injA1_2 ![8, 7, 2, 3] ![4, 5, 0, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      eT (edge46_48 F)
    · show orientSign x * Minimality.det3 (x 2 - x 6) (F.N 7) (F.N 5) < 0
      eT (edge26_57 F)
    · show orientSign x * Minimality.det3 (x 0 - x 2) (F.N 2) (F.N 0) < 0
      eT (edge02_02 F)
    · show orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0
      eT (edge04_34 F)
  · intro i; fin_cases i
    · exact h8
    · exact h7
    · exact h2
    · exact h3
  · intro i; fin_cases i
    · exact h4
    · exact h5
    · exact h0
    · exact h4
  · rcases lt_or_gt_of_ne D5 with h | h
    · refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (LD_of_lt (i := 0) (j := 4) F (by rw [z46]; exact h))
      · exact Or.inl L46
      · exact Or.inr (LD_of_lt F D20)
      · exact absurd rfl hi
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D1)
      · exact Or.inr (LD_of_lt (i := 4) (j := 0) F (by rw [z46]; exact h))

/-- R3: rim `4-6-2-1-0` (`N0` down, `N5` up). -/
theorem rim_R3 (F : S0xFac 9 s0x_S24 x) (h8 : DNl F 8) (h4 : UPl F 4) (h1 : UPl F 1) (h3 : DNl F 3)
    (h7 : DNl F 7) (h5 : UPl F 5) (h0 : DNl F 0) (z46 : a1z x 4 = a1z x 6)
    (D1 : a1z x 2 < a1z x 6) (D2 : a1z x 2 < a1z x 1) (D3 : a1z x 1 < a1z x 0)
    (D5 : a1z x 6 ≠ a1z x 0) : IsRupert (univ.image x) := by
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := m_ne F
  have L46 := LD46 F
  refine rimAny F (footVec (x 4) (x 6) (x 3)) (-(F.N 8)) (x 4 - x 6) hm (by decide : 3 ≤ 5)
    rimA1_4 injA1_4 ![8, 7, 0, 0, 3] ![4, 5, 5, 1, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      eT (edge46_48 F)
    · show orientSign x * Minimality.det3 (x 2 - x 6) (F.N 7) (F.N 5) < 0
      eT (edge26_57 F)
    · show orientSign x * Minimality.det3 (x 1 - x 2) (F.N 0) (F.N 5) < 0
      eT (edge12_05 F)
    · show orientSign x * Minimality.det3 (x 0 - x 1) (F.N 0) (F.N 1) < 0
      eT (edge01_01 F)
    · show orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0
      eT (edge04_34 F)
  · intro i; fin_cases i
    · exact h8
    · exact h7
    · exact h0
    · exact h0
    · exact h3
  · intro i; fin_cases i
    · exact h4
    · exact h5
    · exact h5
    · exact h1
    · exact h4
  · have D20 : a1z x 0 > a1z x 2 := lt_trans D2 D3
    rcases lt_or_gt_of_ne D5 with h | h
    · refine ⟨4, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (LD_of_lt (i := 0) (j := 4) F (by rw [z46]; exact h))
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D1)
      · exact Or.inr (LD_of_lt F D3)
      · exact absurd rfl hi
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D1)
      · exact Or.inr (LD_of_lt F D3)
      · exact Or.inr (LD_of_lt (i := 4) (j := 0) F (by rw [z46]; exact h))

/-- R4: rim `4-6-1-2-0` (`N5` down, `N0` up, `N2` down); needs `z0 < z6 ∨ z1 < z6`. -/
theorem rim_R4 (F : S0xFac 9 s0x_S24 x) (h8 : DNl F 8) (h4 : UPl F 4) (h1 : UPl F 1) (h3 : DNl F 3)
    (h5 : DNl F 5) (h0 : UPl F 0) (h2 : DNl F 2) (z46 : a1z x 4 = a1z x 6)
    (D2 : a1z x 2 < a1z x 1) (D3 : a1z x 1 < a1z x 0) (D5 : a1z x 6 ≠ a1z x 0)
    (P3 : a1z x 0 < a1z x 6 ∨ a1z x 1 < a1z x 6) : IsRupert (univ.image x) := by
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := m_ne F
  have L46 := LD46 F
  refine rimAny F (footVec (x 4) (x 6) (x 3)) (-(F.N 8)) (x 4 - x 6) hm (by decide : 3 ≤ 5)
    rimA1_3 injA1_3 ![8, 5, 5, 2, 3] ![4, 1, 0, 0, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      eT (edge46_48 F)
    · show orientSign x * Minimality.det3 (x 1 - x 6) (F.N 5) (F.N 1) < 0
      eT (edge16_15 F)
    · show orientSign x * Minimality.det3 (x 2 - x 1) (F.N 5) (F.N 0) < 0
      eT (edge12_05 F)
    · show orientSign x * Minimality.det3 (x 0 - x 2) (F.N 2) (F.N 0) < 0
      eT (edge02_02 F)
    · show orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0
      eT (edge04_34 F)
  · intro i; fin_cases i
    · exact h8
    · exact h5
    · exact h5
    · exact h2
    · exact h3
  · intro i; fin_cases i
    · exact h4
    · exact h1
    · exact h0
    · exact h0
    · exact h4
  · have D61 : a1z x 1 < a1z x 6 := by
      rcases P3 with h | h
      · exact lt_trans D3 h
      · exact h
    rcases lt_or_gt_of_ne D5 with h | h
    · refine ⟨4, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (LD_of_lt (i := 0) (j := 4) F (by rw [z46]; exact h))
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D61)
      · exact Or.inl (LD_of_lt F D2)
      · exact absurd rfl hi
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D61)
      · exact Or.inl (LD_of_lt F D2)
      · exact Or.inr (LD_of_lt (i := 4) (j := 0) F (by rw [z46]; exact h))

/-- R5: rim `4-6-2-5-0` (`N5, N2` up). -/
theorem rim_R5 (F : S0xFac 9 s0x_S24 x) (h8 : DNl F 8) (h4 : UPl F 4) (h3 : DNl F 3) (h7 : DNl F 7)
    (h6 : DNl F 6) (h5 : UPl F 5) (h2 : UPl F 2) (z46 : a1z x 4 = a1z x 6)
    (D1 : a1z x 2 < a1z x 6) (z50 : a1z x 5 < a1z x 0) (D5 : a1z x 6 ≠ a1z x 0) :
    IsRupert (univ.image x) := by
  have hm : footVec (x 4) (x 6) (x 3) ≠ 0 := m_ne F
  have L46 := LD46 F
  refine rimAny F (footVec (x 4) (x 6) (x 3)) (-(F.N 8)) (x 4 - x 6) hm (by decide : 3 ≤ 5)
    rimA1_5 injA1_5 ![8, 7, 6, 3, 3] ![4, 5, 2, 2, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show orientSign x * Minimality.det3 (x 6 - x 4) (F.N 8) (F.N 4) < 0
      eT (edge46_48 F)
    · show orientSign x * Minimality.det3 (x 2 - x 6) (F.N 7) (F.N 5) < 0
      eT (edge26_57 F)
    · show orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0
      eT (edge25_26 F)
    · show orientSign x * Minimality.det3 (x 0 - x 5) (F.N 3) (F.N 2) < 0
      eT (edge05_23 F)
    · show orientSign x * Minimality.det3 (x 4 - x 0) (F.N 3) (F.N 4) < 0
      eT (edge04_34 F)
  · intro i; fin_cases i
    · exact h8
    · exact h7
    · exact h6
    · exact h3
    · exact h3
  · intro i; fin_cases i
    · exact h4
    · exact h5
    · exact h2
    · exact h2
    · exact h4
  · rcases lt_or_gt_of_ne D5 with h | h
    · refine ⟨4, fun i hi => ?_⟩
      fin_cases i
      · exact Or.inl (LD_of_lt (i := 0) (j := 4) F (by rw [z46]; exact h))
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D1)
      · exact Or.inr (LD_of_lt F z50)
      · exact absurd rfl hi
    · refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl L46
      · exact Or.inl (LD_of_lt F D1)
      · exact Or.inr (LD_of_lt F z50)
      · exact Or.inr (LD_of_lt (i := 4) (j := 0) F (by rw [z46]; exact h))

/-- Residual facts of letter A1, tie-tolerant: no `a1d 0, 2, 5 != 0`; conditional facts with weak premises. -/
def A1FactsW {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  (0 ≤ a1d F 0 → 0 ≤ a1d F 2 → 0 < a1d F 5) ∧
  a1z x 2 < a1z x 6 ∧ a1z x 2 < a1z x 1 ∧ a1z x 1 < a1z x 0 ∧ a1z x 6 ≠ a1z x 0 ∧
  (0 ≤ a1d F 0 → a1d F 2 ≤ 0 → a1d F 5 ≤ 0 → a1z x 0 < a1z x 6 ∨ a1z x 1 < a1z x 6) ∧
  (0 ≤ a1d F 0 → 0 ≤ a1d F 2 → 0 ≤ a1d F 5 → 0 < (1 - s) * (a1z x 4 - a1z x 0) → a1z x 5 < a1z x 0)

theorem a1FactsW_of_a1Facts {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s : ℝ} (h : A1Facts F s) :
    A1FactsW F s := by
  obtain ⟨n0, n2, n5, ex, D1, D2, D3, D4, D5, P3, P8⟩ := h
  have p0 : 0 ≤ a1d F 0 → 0 < a1d F 0 := fun h => lt_of_le_of_ne h n0.symm
  have p2 : 0 ≤ a1d F 2 → 0 < a1d F 2 := fun h => lt_of_le_of_ne h n2.symm
  have m2 : a1d F 2 ≤ 0 → a1d F 2 < 0 := fun h => lt_of_le_of_ne h n2
  have m5 : a1d F 5 ≤ 0 → a1d F 5 < 0 := fun h => lt_of_le_of_ne h n5
  have p5 : 0 ≤ a1d F 5 → 0 < a1d F 5 := fun h => lt_of_le_of_ne h n5.symm
  refine ⟨fun h0 h2 => ex (p0 h0) (p2 h2), D1, D2, D3, D5, fun h0 h2 h5 => P3 (p0 h0) (m2 h2) (m5 h5),
    fun h0 h2 h5 => (P8 (p0 h0) (p2 h2) (p5 h5)).2.2⟩

/-- **Letter A1 without the tie exclusions.** -/
theorem rupert_of_A1FactsW {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (h0 : 0 < footLam (x 4) (x 6) (x 3)) (h1 : footLam (x 4) (x 6) (x 3) < 1) (hf : A1FactsW F s) :
    IsRupert (univ.image x) := by
  obtain ⟨ex, D1, D2, D3, D5, P3, P8⟩ := hf
  have hFC : ¬ FacetCellF F := Minimality.G13CornerProof.noFC hCR
  have hinj := inj_of_fac24 F
  have d1 := a1d1_pos F hFC h0 h1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hnm : 0 < ⟪footVec (x 4) (x 6) (x 3), footVec (x 4) (x 6) (x 3)⟫ := real_inner_self_pos.2 (m_ne F)
  have z46 := a1_z46 hinj
  have h8 := dn8 F
  have h4 : UPl F 4 := up_of_pos F (a1d4_pos F)
  have h1' : UPl F 1 := up_of_pos F d1
  have h3 : DNl F 3 := Or.inl (neg_pos.2 (inner_foot_neg F h0 h1 (by decide) (by decide)))
  have h6 : DNl F 6 := Or.inl (neg_pos.2 (inner_foot_neg F h0 h1 (by decide) (by decide)))
  have h7 : DNl F 7 := Or.inl (neg_pos.2 (inner_foot_neg F h0 h1 (by decide) (by decide)))
  rcases lexfree F 0 with u0 | d0
  · rcases lexfree F 5 with u5 | d5
    · rcases lexfree F 2 with u2 | d2
      · have z50 : a1z x 5 < a1z x 0 := by
          by_cases hA : 0 < (1 - s) * (a1z x 4 - a1z x 0)
          · exact P8 (le_of_up F u0) (le_of_up F u2) (le_of_up F u5) hA
          · exact a1_z5_lt_z0 hinj ht hnm hx (not_lt.1 hA)
        exact rim_R5 F h8 h4 h3 h7 h6 u5 u2 z46 D1 z50 D5
      · exact rim_R2 F h8 h4 h3 h7 u5 d2 u0 z46 D1 (lt_trans D2 D3) D5
    · rcases lexfree F 2 with u2 | d2
      · exact absurd (ex (le_of_up F u0) (le_of_up F u2)) (not_lt.2 (le_of_dn F d5))
      · exact rim_R4 F h8 h4 h1' h3 d5 u0 d2 z46 D2 D3 D5 (P3 (le_of_up F u0) (le_of_dn F d2) (le_of_dn F d5))
  · rcases lexfree F 5 with u5 | d5
    · exact rim_R3 F h8 h4 h1' h3 h7 u5 d0 z46 D1 D2 D3 D5
    · exact rim_R1 F h8 h4 h1' h3 d0 d5 z46 D3 D5

end Minimality.G12A1Tie
