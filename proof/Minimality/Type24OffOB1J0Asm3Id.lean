module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1J0LetB
public import Minimality.Type24OffOB1J0LetC
public import Minimality.Type24OffOB1J0LetD
public import Minimality.Type24OffOB1J0LetE
public import Minimality.Type24OffOB1J0AsmId

/-!
# Type24OffOB1J0Asm3Id

J0 regime III identities: t beta > 1 in the pocket (ID-III-2), the D36 hn2 identity (ID-III-1), n_C6 < 0 (ID-III-4) (RISK-OFFOB1-1201 J0 REGIME III TREE). (workflow lean-tiered: haiku 3/3; sonnet r1 PROVED -> 3/3; Haiku proved j0asm3_tbe, j0asm3_n2, j0asm3_n6).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! J0 REGIME III TREE (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, section "J0 REGIME III TREE").
Chord-64 frame (`J64RA64w`): e_A = x0 - x4, e_B = x3 - x4, e_C = x6 - x4 orthogonal, x2 - x4 = (alpha, beta, gamma)
= (vmAl, vmBe, vmGa), m = s + t - 1, Delta_2 = alpha - m beta.  Regime III = (Delta_2 < 0, t <= 1).  The chord-52 piece
(J0a, A52) is the pi24 image of this statement.
GROUP 1 (identities, land first): j0asm3_tbe, j0asm3_n2, j0asm3_n6, j0asm_band (= j0asm_band of
Type24OffOB1J0AsmId, restated here so the stub imports nothing new; use the landed one when wiring).
GROUP 2 (regime): def J0AsmRestIII, j0asm_III. -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

-- END BASE

theorem j0asm3_tbe {s t : ℝ} (ht0 : 0 < t) (hst : 1 < s + t)
    (hD : vmAl x < (s + t - 1) * vmBe x) (hal : s + t - 1 ≤ vmAl x * t) : 1 < t * vmBe x := by
  have h1 := mul_lt_mul_of_pos_left hD ht0
  have hm := sub_pos.2 hst
  nlinarith [mul_pos hm ht0]

theorem j0asm3_n2 {s t : ℝ} (hs1 : s ≤ 1) (ht0 : 0 < t) (htb : 1 < t * vmBe x) (hga : 0 < vmGa x)
    (hal : s + t - 1 ≤ vmAl x * t) (hnt : s < 1 ∨ 1 < vmAl x) : a131nC2 x s < (1 - s) * vmGa x := by
  unfold a131nC2
  have hb : 0 < t * (vmBe x + vmGa x) - 1 := by nlinarith [mul_pos ht0 hga]
  rcases hnt with h | h
  · have := mul_pos (sub_pos.2 h) hb
    have key : t * ((1 - s) * vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) = (1 - s) * (t * (vmBe x + vmGa x) - 1) + (vmAl x * t - (s + t - 1)) := by ring
    have : 0 < t * ((1 - s) * vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) := by rw [key]; nlinarith
    have := (pos_iff_pos_of_mul_pos this).1 ht0
    linarith
  · rcases hs1.lt_or_eq with h' | h'
    · have := mul_pos (sub_pos.2 h') hb
      have key : t * ((1 - s) * vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) = (1 - s) * (t * (vmBe x + vmGa x) - 1) + (vmAl x * t - (s + t - 1)) := by ring
      have : 0 < t * ((1 - s) * vmGa x - (1 - vmAl x + (s - 1) * vmBe x)) := by rw [key]; nlinarith
      have := (pos_iff_pos_of_mul_pos this).1 ht0
      linarith
    · subst h'; nlinarith

theorem j0asm3_n6 {s t : ℝ} (hst : 1 < s + t) (ht1 : t ≤ 1)
    (hD : vmAl x < (s + t - 1) * vmBe x) (htb : 1 < t * vmBe x) : a131nC6 x s t < 0 := by
  unfold a131nC6
  have key : (s + t - 1) * (1 - vmBe x) + (1 - t) * vmAl x = (s + t - 1) * (1 - t * vmBe x) + (1 - t) * (vmAl x - (s + t - 1) * vmBe x) := by ring
  rw [key]
  nlinarith [mul_pos (sub_pos.2 hst) (sub_pos.2 htb), mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hD).le]


end Minimality.T24.OSpec
