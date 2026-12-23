module

public import Minimality.MidG0Seam

@[expose] public section

/-!
# s186: the edge-06 view on `MidG0SeamR` (scratch, not in the tree)

View `b = x0 - x6` (edge `06 = B ∩ E`).  Facet signs are fixed by the combinatorics: `A, C, D` up
(`6` off them), `F, H, I` down (`0` off them), `B, E` edge-on, `G` up iff `γ = ⟪N_G, x6 - x0⟫ < 0`.
Depths `h_i = ⟪x_i, x0 - x6⟫`: `h6 < h1 < h0` (OB1), `h2 < h3` (`z6 < z0`).
* tilt `x0 - x2` (`B, E` up): rim `1 2 3 4 6`, closes when `h1 < h2` (and `γ < 0`);
* tilt `x2 - x0` (`B, E` down, `G` up also at `γ = 0`): rim `0 1 2 3 4`, closes when `h2 ≤ h1` and
  (`h3 < h4` or `h0 < h4`).
Left: `MidG0SeamR6` (`h2 ≤ h1`, `h4 ≤ h3`, `h4 ≤ h0`) and `MidG0SeamRG0` (`γ = 0`, `h1 < h2`).
-/

set_option autoImplicit false

namespace Minimality.MidG0SeamR

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam

/-- Rim `![1,2,3,4,6]`. -/
def c12346 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
/-- Rim `![0,1,2,3,4]`. -/
def c01234 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

private theorem inj_c12346 : Function.Injective c12346 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c12346]

private theorem inj_c01234 : Function.Injective c01234 := by
  intro i j h
  have hZ : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  rcases hZ i with rfl | rfl | rfl | rfl | rfl <;> rcases hZ j with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [c01234]

/-- CNF for `![1,2,3,4,6]`: `6 < 1 < 2 < 3` (vertex `4` free). -/
private theorem robUniLex_12346 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h40 : LexLt3 (z 4) (z 0)) (h01 : LexLt3 (z 0) (z 1)) (h12 : LexLt3 (z 1) (z 2)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(4, 0)], [(0, 1)], [(1, 2)]] ⟨h40, h01, h12⟩ (by decide)

/-- CNF for `![0,1,2,3,4]`: `1 < 0`, `2 < 3`, `3 < 4 ∨ 0 < 4`, `1, 2` comparable. -/
private theorem robUniLex_01234 (z : ZMod 5 → ℝ × ℝ × ℝ)
    (h10 : LexLt3 (z 1) (z 0)) (h23 : LexLt3 (z 2) (z 3))
    (h4 : LexLt3 (z 3) (z 4) ∨ LexLt3 (z 0) (z 4))
    (h12 : LexLt3 (z 2) (z 1) ∨ LexLt3 (z 1) (z 2)) : RobUniLex z :=
  T24.ViewGen.robUniLex_of_cnf z [[(1, 0)], [(2, 3)], [(3, 4), (0, 4)], [(2, 1), (1, 2)]]
    ⟨h10, h23, h4, h12⟩ (by decide)

section
variable {x : Fin 7 → ℝ³}

/-- OB1 at vertex 1 gives `h6 < h1` at `b = x0 - x6` (angle `1-6-0` acute). -/
theorem h61_of_ob1 (hx : Function.Injective x) (hO : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) :
    ⟪x 6, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫ := by
  have hne : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have hp := real_inner_self_pos.mpr hne
  have e : ⟪x 1, x 0 - x 6⟫ - ⟪x 6, x 0 - x 6⟫ = ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  linarith

/-- OB1 at vertex 1 gives `h1 < h0` at `b = x0 - x6` (angle `1-0-6` acute). -/
private theorem h10_of_ob1 (hx : Function.Injective x) (hO : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0) :
    ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫ := by
  have hne : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have hp := real_inner_self_pos.mpr hne
  have e : ⟪x 0, x 0 - x 6⟫ - ⟪x 1, x 0 - x 6⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  linarith

/-- OB1 at vertex 1 gives `⟪x1, x2 - x0⟫ < ⟪x2, x2 - x0⟫` (angle `1-2-0` acute). -/
private theorem t12_of_ob1 (hx : Function.Injective x) (hO : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0) :
    ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫ := by
  have hne : x 2 - x 1 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have hp := real_inner_self_pos.mpr hne
  have e : ⟪x 2, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  linarith

/-- `z6 < z0` is `h2 < h3` at `b = x0 - x6`. -/
theorem h23_of_z (h60 : ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫) :
    ⟪x 2, x 0 - x 6⟫ < ⟪x 3, x 0 - x 6⟫ := by
  have e : ⟪x 3, x 0 - x 6⟫ - ⟪x 2, x 0 - x 6⟫ = ⟪x 0, x 3 - x 2⟫ - ⟪x 6, x 3 - x 2⟫ := by
    simp only [inner_sub_right, real_inner_comm]; ring
  linarith

variable (F : S0xFac 9 s0x_S24 x)

/-- Leaf 6U: view `(x0 - x6, x0 - x2, 0)`, rim `12346` (`U = {A,B,C,D,E,G}`, `Dn = {F,H,I}`). -/
private theorem seam6_up (hγ : ⟪F.N 6, x 6 - x 0⟫ < 0)
    (h61 : ⟪x 6, x 0 - x 6⟫ < ⟪x 1, x 0 - x 6⟫) (h12 : ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫)
    (h23 : ⟪x 2, x 0 - x 6⟫ < ⟪x 3, x 0 - x 6⟫) : IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 6}
  let Dn0 : Finset (Fin 9) := {5, 7, 8}
  have hcyc : S0xCycUD s0x_S24 c12346 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_c12346 hcyc (x 0 - x 6) (x 0 - x 2) 0 ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 0 6 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 1 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 1 2 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 2 6 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 6 (by decide))
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 6 (by decide), sub_zero]
      · rw [F.inner_sub, F.zero 4 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 4 2 (by decide))
    · refine Or.inl ?_
      rw [← neg_sub, inner_neg_right]; exact neg_pos.mpr hγ
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 5 6 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 5 0 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 7 6 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 7 0 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 6 (by decide), sub_zero]; exact neg_pos.mpr (F.neg 8 0 (by decide))
  · refine robUniLex_12346 _ (lexLt_s181 ?_) (lexLt_s181 ?_) (lexLt_s181 ?_)
    · simpa [c12346] using h61
    · simpa [c12346] using h12
    · simpa [c12346] using h23

/-- Leaf 6D: view `(x0 - x6, x2 - x0, 0)`, rim `01234` (`U = {A,C,D,G}`, `Dn = {B,E,F,H,I}`). -/
private theorem seam6_down (hγ : ⟪F.N 6, x 6 - x 0⟫ ≤ 0)
    (h10 : ⟪x 1, x 0 - x 6⟫ < ⟪x 0, x 0 - x 6⟫) (h23 : ⟪x 2, x 0 - x 6⟫ < ⟪x 3, x 0 - x 6⟫)
    (h21 : ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫) (t12 : ⟪x 1, x 2 - x 0⟫ < ⟪x 2, x 2 - x 0⟫)
    (h4 : ⟪x 3, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫ ∨ ⟪x 0, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫) :
    IsRupert (univ.image x) := by
  let U0 : Finset (Fin 9) := {0, 2, 3, 6}
  let Dn0 : Finset (Fin 9) := {1, 4, 5, 7, 8}
  have hcyc : S0xCycUD s0x_S24 c01234 U0 Dn0 := by decide
  refine LexCell.isRupert_of_lexCell (by norm_num : 4 ≤ 5) F
    (EdgeViewLink.inj_of_fac24 F) inj_c01234 hcyc (x 0 - x 6) (x 2 - x 0) 0 ?_ ?_ ?_
  · intro t ht
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 0 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 0 6 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 2 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 2 6 (by decide))
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 3 0 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 3 6 (by decide))
    · rcases hγ.lt_or_eq with h | h
      · refine Or.inl ?_
        rw [← neg_sub, inner_neg_right]; exact neg_pos.mpr h
      · refine Or.inr ⟨?_, Or.inl ?_⟩
        · rw [← neg_sub, inner_neg_right, h, neg_zero]
        · rw [F.inner_sub, F.zero 6 2 (by decide), zero_sub]; exact neg_pos.mpr (F.neg 6 0 (by decide))
  · intro t ht
    simp only [Dn0, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 6 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero, neg_pos]; exact F.neg 1 2 (by decide)
    · refine Or.inr ⟨?_, Or.inl ?_⟩
      · rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 6 (by decide), sub_zero, neg_zero]
      · rw [F.inner_sub, F.zero 4 0 (by decide), sub_zero, neg_pos]; exact F.neg 4 2 (by decide)
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 5 6 (by decide), sub_zero, neg_pos]; exact F.neg 5 0 (by decide)
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 7 6 (by decide), sub_zero, neg_pos]; exact F.neg 7 0 (by decide)
    · refine Or.inl ?_
      rw [F.inner_sub, F.zero 8 6 (by decide), sub_zero, neg_pos]; exact F.neg 8 0 (by decide)
  · refine robUniLex_01234 _ (lexLt_s181 ?_) (lexLt_s181 ?_) ?_ ?_
    · simpa [c01234] using h10
    · simpa [c01234] using h23
    · rcases h4 with h | h
      · exact Or.inl (lexLt_s181 (by simpa [c01234] using h))
      · exact Or.inr (lexLt_s181 (by simpa [c01234] using h))
    · rcases h21.lt_or_eq with h | h
      · exact Or.inl (lexLt_s181 (by simpa [c01234] using h))
      · exact Or.inr (lexEqLt_s181 (by simpa [c01234] using h.symm) (by simpa [c01234] using t12))
end

/-- **s186 residue (edge-06 view fails)**: `MidG0SeamR` with `h2 ≤ h1`, `h4 ≤ h3`, `h4 ≤ h0` at
`b = x0 - x6` (`h_i = ⟪x_i, x0 - x6⟫`). -/
def MidG0SeamR6 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  ⟪F.N 6, x 6 - x 0⟫ ≤ 0 → 0 ≤ ⟪F.N 4, x 5 - x 2⟫ →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  ⟪x 2, x 0 - x 6⟫ ≤ ⟪x 1, x 0 - x 6⟫ → ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 3, x 0 - x 6⟫ →
  ⟪x 4, x 0 - x 6⟫ ≤ ⟪x 0, x 0 - x 6⟫ → IsRupert (univ.image x)

/-- **s186 special position `γ = 0`** (`G ∥ E`) with `h1 < h2`: tilt `x0 - x2` puts `G` down. -/
def MidG0SeamRG0 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
  MidShape x F s t → gdet x = 0 → ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ →
  ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ →
  ⟪F.N 6, x 6 - x 0⟫ = 0 → 0 ≤ ⟪F.N 4, x 5 - x 2⟫ →
  ⟪x 5 - x 0, x 5 - x 2⟫ ≤ 0 → ⟪x 5 - x 0, x 6 - x 0⟫ ≤ 0 →
  ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 3, x 3 - x 2⟫ → ⟪x 0, x 3 - x 2⟫ ≤ ⟪x 4, x 3 - x 2⟫ →
  ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫ → IsRupert (univ.image x)

/-- **s186**: `MidG0SeamR` from the edge-06 residue and the `γ = 0` slice. -/
private theorem midG0SeamR_of (oR6 : MidG0SeamR6) (oG0 : MidG0SeamRG0) : MidG0SeamR := by
  intro x F s t hM hg h5 h60 hγ hε ha5 ha0 h30 h40
  obtain ⟨⟨⟨hO02, hO06, _⟩, _⟩, _⟩ := id hM
  have hx := EdgeViewLink.inj_of_fac24 F
  have h61 := h61_of_ob1 hx hO06
  have h10 := h10_of_ob1 hx hO06
  have t12 := t12_of_ob1 hx hO02
  have h23 := h23_of_z h60
  by_cases h12 : ⟪x 1, x 0 - x 6⟫ < ⟪x 2, x 0 - x 6⟫
  · rcases hγ.lt_or_eq with hγ' | hγ0
    · exact seam6_up F hγ' h61 h12 h23
    · exact oG0 x F s t hM hg h5 h60 hγ0 hε ha5 ha0 h30 h40 h12
  push Not at h12
  by_cases h4 : ⟪x 3, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫ ∨ ⟪x 0, x 0 - x 6⟫ < ⟪x 4, x 0 - x 6⟫
  · exact seam6_down F hγ h10 h23 h12 t12 h4
  push Not at h4
  exact oR6 x F s t hM hg h5 h60 hγ hε ha5 ha0 h30 h40 h12 h4.1 h4.2

/-- The middle piece open only at `MidG0SeamR6`, `MidG0SeamRG0` and the T056 part of the
`g = 0` seam (the obtuse triple tie is `MidAssembly.midT056ObtuseOpen`). -/
theorem middle_rupert_5 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hM : MidShape x F s t) (hg : 0 ≤ gdet x)
    (oR6 : MidG0SeamR6) (oG0 : MidG0SeamRG0) (oT : MidG0SeamT056) :
    IsRupert (univ.image x) :=
  MidG0Seam.middle_rupert_4 hM hg (midG0SeamR_of oR6 oG0) oT MidAssembly.midT056ObtuseOpen

end Minimality.MidG0SeamR
