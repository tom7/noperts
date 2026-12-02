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
public import Minimality.Type24OffOB1J0Asm3Id

/-!
# Type24OffOB1J0AsmIII

J0 regime III case tree: regime III (Delta_2 < 0, t <= 1) -> Gen.LexAny F or the residue J0AsmRestIII (RISK-OFFOB1-1201 J0 REGIME III TREE). (workflow lean-tiered: haiku 1/1; Haiku proved j0asm_III).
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

/-- Regime III residue after the tree: the pocket `s <= 1, m <= alpha t, (s < 1 or t = 1)` where neither D36 letter's
clauses hold, and at `s = 1` (then `t = 1`) `x >= x7` without both V_N7^A conic clauses, and at `s < 1` neither
W (`x > x0, x2, x7`) nor lac_core (`x < x7, x2` and `hf`). -/
def J0AsmRestIII (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  s ≤ 1 ∧ s + t - 1 ≤ vmAl x * t ∧ (s < 1 ∨ t = 1) ∧
  ¬ ((s < 1 ∨ 1 < vmAl x) ∧
      ((1 < oblX6 x 3 ∧ vmC x * vmGa x < vmBe x * vmB x) ∨
       (1 ≤ oblX6 x 3 ∧ (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))))) ∧
  (s = 1 → vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
    ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))) ∧
  (s < 1 → ¬ ((0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
      (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
      vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1))) ∧
  (s < 1 → ¬ (vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧ vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∧
      (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5)))

-- from h_j0asm_III_1.lean
theorem j0asm_III_s1 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hs1 : s = 1) (ht1 : t = 1)
    (hal : s + t - 1 ≤ vmAl x * t) (hbg : 1 < vmBe x + vmGa x) :
    Gen.LexAny F ∨ (vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1) ∧
      ¬ (vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))) := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hal0 : 0 < vmAl x := vm_alpha_pos F hc hR hd
  have ha1 : 1 ≤ vmAl x := by
    rw [hs1, ht1] at hal
    linarith
  have hn2 : a131nC2 x s ≤ 0 := by
    rw [j0asm_nC2_id s t, hs1, ht1]
    linarith
  by_cases hx7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x
  · exact Or.inl (a131_LAC F hRA hd hs ht0 hst h4 h5 hs1.ge hx7
      (j0asm_band F hRA hd hs ht0 hst) (fun h1 _ => by linarith))
  push_neg at hx7
  by_cases hfb : (vmC x / vmB x * (s + t - 1) * vmGa x <
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t ∧
       oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
          vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1))
  · exact Or.inl (a132_VN7A F hRA hd hs ht0 hst h4 h5 hs1.ge hbg hal0 hn2 hx7 hfb.1 hfb.2)
  · exact Or.inr ⟨hx7, hfb⟩


theorem j0asm_III (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hD : vmAl x < (s + t - 1) * vmBe x) (ht1 : t ≤ 1) :
    Gen.LexAny F ∨ J0AsmRestIII x s t
 := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hR : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  have hga : 0 < vmGa x := j0lc_ga_pos F hc hR hd
  have hbe : 0 < vmBe x := j0la_beta_pos F hc hR hd
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  by_cases hr : vmAl x * t < s + t - 1 ∨ 1 < s
  · exact Or.inl (a132_EAm F hRA hd hs ht0 hst h4 h5 ht1 hr)
  push_neg at hr
  obtain ⟨hal, hs1⟩ := hr
  by_cases hr2 : t < 1 ∧ 1 ≤ s
  · exact Or.inl (a131_EA F hRA hd hs ht0 hst h4 h5 (Or.inl ⟨hr2.1, Or.inl hr2.2⟩))
  have htb : 1 < t * vmBe x := j0asm3_tbe ht0 hst hD hal
  have hbe1 : 1 < vmBe x := by
    by_contra hb
    push_neg at hb
    linarith [mul_le_mul_of_nonneg_right ht1 hbe.le]
  have hbg : 1 < vmBe x + vmGa x := by linarith
  by_cases hL34 : (s < 1 ∨ 1 < vmAl x) ∧ ((1 < oblX6 x 3 ∧ vmC x * vmGa x < vmBe x * vmB x) ∨
      (1 ≤ oblX6 x 3 ∧ (vmBe x * vmB x < vmC x * vmGa x ∨ (vmC x * vmGa x = vmBe x * vmB x ∧ 1 < vmAl x))))
  · obtain ⟨hnt, h⟩ := hL34
    have hn2 : a131nC2 x s < (1 - s) * vmGa x := j0asm3_n2 hs1 ht0 htb hga hal hnt
    rcases h with h | h
    · exact Or.inl (a133_D36p F hRA hd hs ht0 hst hbg hn2 h.1 h.2)
    · exact Or.inl (a133_D36m F hRA hd hs ht0 hst hbg hn2 h.1 h.2)
  by_cases hs1lt : s < 1
  · by_cases hW : (0 < oblX6 x 4 ∧ (1 - oblX6 x 4) * vmA x < oblX6 x 4 * vmC x) ∧
        (a131nC2 x s < 0 → -a131nC2 x s * vmA x < vmGa x * vmC x) ∧
        vmAl x * vmA x < vmC x * (vmBe x + vmGa x - 1)
    · rcases ht1.lt_or_eq with htl | hte
      · have h6 : a131nC6 x s t ≤ 0 := (j0asm3_n6 hst ht1 hD htb).le
        have hm : s + t - 1 < t * (vmAl x + vmGa x) := by nlinarith [mul_pos ht0 hga]
        exact Or.inl (a131_W_tlt1 F hRA hd hs ht0 hst h4 h5 hs1lt htl hbg h6 hW.1 hW.2.1 hW.2.2 hm)
      · have hm : 0 ≤ a131nC6 x s t ∨ (s + t - 1) < vmAl x + vmGa x :=
          Or.inr (by rw [hte] at hal ⊢; linarith)
        exact Or.inl (a132_W_t1 F hRA hd hs ht0 hst h4 h5 hs1lt hte hbg hW.1 hW.2.1 hW.2.2 hm)
    by_cases hL7 : vmC x * (vmBe x + vmGa x - 1) < vmAl x * vmA x ∧
        vmGa x * vmC x + vmA x * a131nC2 x s < 0 ∧
        (0 < oblX6 x 4 * vmC x + (oblX6 x 4 - 1) * vmA x ∨ oblX2 x 4 ≤ s * oblX2 x 4 + t * oblX2 x 5)
    · obtain ⟨hx7, hS2, hf⟩ := hL7
      have hn6 := j0asm3_n6 hst ht1 hD htb
      have h6D : (t - 1) * vmGa x * vmC x + vmA x * a131nC6 x s t < 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 ht1) (mul_pos hga hC).le, mul_neg_of_pos_of_neg hA hn6]
      exact Or.inl (j0ld_lac_core F hRA hd ht0 hst h4 hx7 hS2 h6D hf)
    exact Or.inr ⟨hs1, hal, Or.inl hs1lt, hL34, fun h => absurd h (ne_of_lt hs1lt), fun _ => hW,
      fun _ => hL7⟩
  have hs1eq : s = 1 := le_antisymm hs1 (not_lt.1 hs1lt)
  have ht1eq : t = 1 := le_antisymm ht1 (not_lt.1 (fun h => hr2 ⟨h, hs1eq.ge⟩))
  rcases j0asm_III_s1 F hRA hd hs ht0 hst h4 h5 hs1eq ht1eq hal hbg with h | ⟨hx7', hnf⟩
  · exact Or.inl h
  · exact Or.inr ⟨hs1, hal, Or.inr ht1eq, hL34, fun _ => ⟨hx7', hnf⟩,
      fun h => absurd hs1eq (ne_of_lt h), fun h => absurd hs1eq (ne_of_lt h)⟩

end Minimality.T24.OSpec
