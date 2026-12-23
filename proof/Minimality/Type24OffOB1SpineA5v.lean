module

public import Minimality.Type24OffOB1SpineA5u
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type 24 off-`OB1`, A5 / S3: the adjacent S2 pairs of `J0b` / `J0d` (job S2ADJ-BD)

nopert229 notes/SPINEA5-SPEC.md, section S2ADJ.  The leftover `Q45S2AdjJ0 x (x3 - x4) (x4 - x0)` of `spa5b_resJ0bF`
(and its `pi24` mirror for `J0d`, `spa5d_resJ0dF'`) goes to `LexAny ∨ J64RA64w ∨ J64RA52`, the antecedents of `J64IL`
and its mirror, as `s2adj_J0` does for `J0a` / `J0c`.  Pairs `64`, `45`, `52` transfer from the `J0a` lemmas through
`perpB`; pair `26` needs the new pure lex lemma `adj26_pureB` (five-cycle lemmas `five_*_lin`), since `s > 1` on `J0b`.
* `adjJ0b_core` (only `¬ J0TiltOK`, `J64Right`, `1 < s`, `0 < t`), `s2adj_resJ0bF`, `s2adj_resJ0dF`, `s2adj_J0bd`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell Minimality.T24.Sym
open Minimality.T24.ViewGen

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

section Lin
variable {α : Type*} [LinearOrder α]

private theorem five_A_lin (z : ZMod 5 → α) (h1 : z 1 < z 0) (h3 : z 3 < z 0) (h41 : z 1 < z 4) (h43 : z 3 < z 4) (h : z 2 < z 1 ∨ z 2 < z 3) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl,
      show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl,
      show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl,
      show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl,
      show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl,
      show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl,
      show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl,
      show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl,
      show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl,
      show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl,
      show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; rcases h with h | h <;> order)

private theorem five_B_lin (z : ZMod 5 → α) (h01 : z 0 < z 1) (h41 : z 4 < z 1) (h43 : z 4 < z 3) (h12 : z 1 < z 2) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl,
      show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl,
      show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl,
      show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl,
      show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl,
      show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl,
      show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl,
      show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl,
      show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl,
      show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl,
      show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

private theorem five_C1_lin (z : ZMod 5 → α) (h10 : z 1 < z 0) (h04 : z 0 < z 4) (h43 : z 4 < z 3) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl,
      show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl,
      show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl,
      show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl,
      show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl,
      show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl,
      show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl,
      show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl,
      show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl,
      show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl,
      show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

private theorem five_C2_lin (z : ZMod 5 → α) (h34 : z 3 < z 4) (h40 : z 4 < z 0) (h01 : z 0 < z 1) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl,
      show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl,
      show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl,
      show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl,
      show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl,
      show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl,
      show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl,
      show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl,
      show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl,
      show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl,
      show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

end Lin

section Wrap
open Minimality.GenRev
private theorem robUniLex_five_A (z : ZMod 5 → ℝ × ℝ × ℝ) (h1 : LexLt3 (z 1) (z 0)) (h3 : LexLt3 (z 3) (z 0))
    (h41 : LexLt3 (z 1) (z 4)) (h43 : LexLt3 (z 3) (z 4)) (h : LexLt3 (z 2) (z 1) ∨ LexLt3 (z 2) (z 3)) :
    RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_A_lin _ (lexLt3_toLex' h1) (lexLt3_toLex' h3) (lexLt3_toLex' h41) (lexLt3_toLex' h43)
    (h.imp lexLt3_toLex' lexLt3_toLex')
private theorem robUniLex_five_B (z : ZMod 5 → ℝ × ℝ × ℝ) (h01 : LexLt3 (z 0) (z 1))
    (h41 : LexLt3 (z 4) (z 1)) (h43 : LexLt3 (z 4) (z 3)) (h12 : LexLt3 (z 1) (z 2)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_B_lin _ (lexLt3_toLex' h01) (lexLt3_toLex' h41) (lexLt3_toLex' h43)
    (lexLt3_toLex' h12)
theorem robUniLex_five_C1 (z : ZMod 5 → ℝ × ℝ × ℝ) (h10 : LexLt3 (z 1) (z 0)) (h04 : LexLt3 (z 0) (z 4))
    (h43 : LexLt3 (z 4) (z 3)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_C1_lin _ (lexLt3_toLex' h10) (lexLt3_toLex' h04) (lexLt3_toLex' h43)
private theorem robUniLex_five_C2 (z : ZMod 5 → ℝ × ℝ × ℝ) (h34 : LexLt3 (z 3) (z 4)) (h40 : LexLt3 (z 4) (z 0))
    (h01 : LexLt3 (z 0) (z 1)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_C2_lin _ (lexLt3_toLex' h34) (lexLt3_toLex' h40) (lexLt3_toLex' h01)
end Wrap

/-- Two-level lexicographic `<`. -/
def Lt2 (b d b' d' : ℝ) : Prop := b < b' ∨ (b = b' ∧ d < d')

private theorem lex3_of_lt2 {b d b' d' : ℝ} (h : Lt2 b d b' d') (k l : ℝ) : LexLt3 (b, d, k) (b', d', l) := by
  rcases h with h | ⟨h1, h2⟩
  · exact lex3_of_1 h
  · exact lex3_of_2 h1 h2

private theorem lt2_total {b d b' d' : ℝ} (hne : ¬ (b = b' ∧ d = d')) : Lt2 b d b' d' ∨ Lt2 b' d' b d := by
  rcases lt_trichotomy b b' with h | h | h
  · exact Or.inl (Or.inl h)
  · subst h
    rcases lt_trichotomy d d' with h2 | h2 | h2
    · exact Or.inl (Or.inr ⟨rfl, h2⟩)
    · exact absurd ⟨rfl, h2⟩ hne
    · exact Or.inr (Or.inr ⟨rfl, h2⟩)
  · exact Or.inr (Or.inl h)

/-- **The adjacent pair `26` for the J0b / J0d tilts** (pure lex facts): with `P = [2] = [6]` off the images of `4`, `5`,
level 1 giving `b 0 < b 4 ∨ b 0 < b 5` and `b 4 < b 3`, one of the popped rims `rimP0` / `rimP3` is `RobUniLex`
(no hypothesis on where `P` sits relative to `0`, `3`, no h-failure needed). -/
theorem adj26_pureB (b d h : Fin 7 → ℝ) (hb6 : b 2 = b 6) (hd6 : d 2 = d 6) (hh : h 2 ≠ h 6)
    (hP4 : ¬ (b 6 = b 4 ∧ d 6 = d 4)) (hP5 : ¬ (b 6 = b 5 ∧ d 6 = d 5))
    (hz : b 0 < b 4 ∨ b 0 < b 5) (h34 : b 4 < b 3) :
    RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) ∨
      RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i))) := by
  have c4 := lt2_total hP4
  have c5 := lt2_total hP5
  have e4 : ∀ (u v : ℝ), Lt2 (b 6) (d 6) u v → Lt2 (b 2) (d 2) u v := fun u v h => by rw [hb6, hd6]; exact h
  have e4' : ∀ (u v : ℝ), Lt2 u v (b 6) (d 6) → Lt2 u v (b 2) (d 2) := fun u v h => by rw [hb6, hd6]; exact h
  rcases c4 with p4 | p4 <;> rcases c5 with p5 | p5
  · -- P below 4 and 5
    right
    refine robUniLex_five_B _ ?_ ?_ ?_ ?_
    · exact lex3_of_lt2 p4 _ _
    · exact lex3_of_lt2 (e4 _ _ p4) _ _
    · exact lex3_of_lt2 (e4 _ _ p5) _ _
    · exact lex3_of_1 h34
  · -- 5 below P below 4
    rcases lt_or_gt_of_ne hh with h26 | h26
    · left
      refine robUniLex_five_C2 _ ?_ ?_ ?_
      · exact lex3_of_lt2 (e4' _ _ p5) _ _
      · exact lex3_of_3 hb6 hd6 h26
      · exact lex3_of_lt2 p4 _ _
    · right
      refine robUniLex_five_C2 _ ?_ ?_ ?_
      · exact lex3_of_lt2 (e4' _ _ p5) _ _
      · exact lex3_of_3 hb6 hd6 (show -h 2 < -h 6 by linarith)
      · exact lex3_of_lt2 p4 _ _
  · -- 4 below P below 5
    rcases lt_or_gt_of_ne hh with h26 | h26
    · right
      refine robUniLex_five_C1 _ ?_ ?_ ?_
      · exact lex3_of_lt2 p4 _ _
      · exact lex3_of_3 hb6.symm hd6.symm (show -h 6 < -h 2 by linarith)
      · exact lex3_of_lt2 (e4 _ _ p5) _ _
    · left
      refine robUniLex_five_C1 _ ?_ ?_ ?_
      · exact lex3_of_lt2 p4 _ _
      · exact lex3_of_3 hb6.symm hd6.symm (show h 6 < h 2 by linarith)
      · exact lex3_of_lt2 (e4 _ _ p5) _ _
  · -- P above 4 and 5
    left
    refine robUniLex_five_A _ ?_ ?_ ?_ ?_ ?_
    · exact lex3_of_lt2 p4 _ _
    · exact lex3_of_lt2 p5 _ _
    · exact lex3_of_lt2 (e4' _ _ p4) _ _
    · exact lex3_of_lt2 (e4' _ _ p5) _ _
    · exact hz.imp lex3_of_1 lex3_of_1

private theorem neg_inner_zero' {a b c : ℝ³} (h : ⟪a - b, c⟫ = 0) : ⟪b - a, c⟫ = 0 := by
  rw [← neg_sub, inner_neg_left, h, neg_zero]

theorem sub34_eq {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
  have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  rw [this, hdec]; module

/-- Perpendicular to `x3 - x4` and `x4 - x0` (with `t ≠ 0`) is perpendicular to `x5 - x0`. -/
theorem perpB {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : t ≠ 0) {r : ℝ³}
    (h1 : ⟪r, x 3 - x 4⟫ = 0) (h2 : ⟪r, x 4 - x 0⟫ = 0) : ⟪r, x 5 - x 0⟫ = 0 := by
  rw [sub34_eq hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2] at h1
  have : t * ⟪r, x 5 - x 0⟫ = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h ht
  · exact h

/-- **An adjacent `26` pair (off the `64` and `52` ties) is no obstruction to the J0b tilt.** -/
theorem adj26_tiltOK_b (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (h26b : ⟪x 2 - x 6, x 3 - x 4⟫ = 0) (h26d : ⟪x 2 - x 6, x 4 - x 0⟫ = 0)
    (hn64 : ¬ (⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0))
    (hn52 : ¬ (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0)) :
    J0TiltOK F (x 3 - x 4) (x 4 - x 0) := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨hN4, hN5, hN6⟩ := spa5r_N3facts F
  have hK := adjK F
  have h26e := perpB hdec ht.ne' h26b h26d
  have hw := perp_smul hK h26d h26e hN4 hN5
  have hkw0 : ⟪x 2 - x 6, F.N 3⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_smul] at hw
    exact hinj.ne (by decide : (2 : Fin 7) ≠ 6) (sub_eq_zero.1 hw)
  have hb6 : ⟪x 2, x 3 - x 4⟫ = ⟪x 6, x 3 - x 4⟫ := by rw [inner_sub_left] at h26b; linarith
  have hd6 : ⟪x 2, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ := by rw [inner_sub_left] at h26d; linarith
  have hh : ⟪x 2, F.N 3⟫ ≠ ⟪x 6, F.N 3⟫ := by
    intro h0; apply hkw0; rw [inner_sub_left]; linarith
  have hP4 : ¬ (⟪x 6, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ ∧ ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫) := by
    rintro ⟨a, b'⟩
    apply hn64
    constructor <;> rw [inner_sub_left] <;> linarith
  have hP5 : ¬ (⟪x 6, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ ∧ ⟪x 6, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫) := by
    rintro ⟨a, b'⟩
    apply hn52
    constructor <;> rw [inner_sub_left] <;> linarith
  have hBpos : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ :=
    real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide : (3 : Fin 7) ≠ 4)))
  have h34 : ⟪x 4, x 3 - x 4⟫ < ⟪x 3, x 3 - x 4⟫ := by
    have : ⟪x 3, x 3 - x 4⟫ - ⟪x 4, x 3 - x 4⟫ = ⟪x 3 - x 4, x 3 - x 4⟫ := by rw [← inner_sub_left]
    linarith
  have hz : ⟪x 0, x 3 - x 4⟫ < ⟪x 4, x 3 - x 4⟫ ∨ ⟪x 0, x 3 - x 4⟫ < ⟪x 5, x 3 - x 4⟫ := by
    by_contra hcon; push Not at hcon
    obtain ⟨c4, c5⟩ := hcon
    have hBB : ⟪x 3 - x 4, x 3 - x 4⟫ = (s - 1) * ⟪x 4 - x 0, x 3 - x 4⟫ + t * ⟪x 5 - x 0, x 3 - x 4⟫ := by
      calc ⟪x 3 - x 4, x 3 - x 4⟫ = ⟪(s - 1) • (x 4 - x 0) + t • (x 5 - x 0), x 3 - x 4⟫ := by
            rw [← sub34_eq hdec]
        _ = _ := by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have i4 : ⟪x 4 - x 0, x 3 - x 4⟫ = ⟪x 4, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫ := inner_sub_left _ _ _
    have i5 : ⟪x 5 - x 0, x 3 - x 4⟫ = ⟪x 5, x 3 - x 4⟫ - ⟪x 0, x 3 - x 4⟫ := inner_sub_left _ _ _
    rw [i4, i5] at hBB
    nlinarith [mul_nonneg (sub_nonneg.2 hs.le) (sub_nonneg.2 c4), mul_nonneg ht.le (sub_nonneg.2 c5)]
  exact (tilt_pure_iff F _ _ (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫)
    (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
    (adj26_pureB (fun i => ⟪x i, x 3 - x 4⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫)
      hb6 hd6 hh hP4 hP5 hz h34)

/-- Core of the J0b `S2adj` discharge (any shape `x`, any facet family `F`): pairs `64`, `52` go to the right-angle
antecedents (`J64Right`), `45` is absurd, `26` is absurd by the tilt. -/
theorem adjJ0b_core (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hNT : ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))
    (hJ : J64Right F) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 1 < s) (ht : 0 < t)
    (hA : (⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0) ∨
      (⟪x 4 - x 5, x 3 - x 4⟫ = 0 ∧ ⟪x 4 - x 5, x 4 - x 0⟫ = 0) ∨
      (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0) ∨
      (⟪x 2 - x 6, x 3 - x 4⟫ = 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ = 0)) :
    J64RA64w x ∨ J64RA52 x := by
  have k64 : (⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0) → J64RA64w x := fun ⟨h1, h2⟩ => by
    have h5 := perpB hdec ht.ne' h1 h2
    exact ⟨h2, h5, hJ.1 h2 h5⟩
  have k52 : (⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0) → J64RA52 x := fun ⟨h1, h2⟩ => by
    have h5 := neg_inner_zero' (perpB hdec ht.ne' h1 h2)
    have h4 := neg_inner_zero' h2
    exact ⟨h5, h4, hJ.2 h5 h4⟩
  rcases hA with h | h | h | h
  · exact Or.inl (k64 h)
  · have h5 := perpB hdec ht.ne' h.1 h.2
    exact (pair45_false F h.2 h5).elim
  · exact Or.inr (k52 h)
  · by_cases p64 : ⟪x 6 - x 4, x 3 - x 4⟫ = 0 ∧ ⟪x 6 - x 4, x 4 - x 0⟫ = 0
    · exact Or.inl (k64 p64)
    by_cases p52 : ⟪x 5 - x 2, x 3 - x 4⟫ = 0 ∧ ⟪x 5 - x 2, x 4 - x 0⟫ = 0
    · exact Or.inr (k52 p52)
    exact (hNT (adj26_tiltOK_b F hdec hs ht h.1 h.2 p64 p52)).elim

/-- **J0b residue after the tilt, `S2adj` leftover discharged**: `LexAny`, the right-angle `64` tie `J64RA64w`
(antecedent of `J64IL F`), or the right-angle `52` tie `J64RA52` (antecedent of `J64IL (sym24 F)`). -/
private theorem s2adj_resJ0bU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0bU F s)
    (hA : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  by_cases hL : Gen.LexAny F
  · exact Or.inl hL
  refine Or.inr ?_
  have hJ := j64_letters_empty F hL h4a h5a b1 b2 b3 b4
  obtain ⟨⟨⟨hk, hs1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  exact adjJ0b_core F hNT hJ hdec hs1 ht (adj_cases hA)

private theorem s2adj_resJ0bF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0bF F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  rcases spa5b_resJ0bF hF hdec ht h4a h5a hω b1 b4 with hA | hL
  · exact s2adj_resJ0bU hF.1.1 hA hdec ht h4a h5a b1 b2 b3 b4
  · exact Or.inl hL

/-- **J0d, the `pi24` mirror**: `LexAny`, `J64RA64w x` or `J64RA52 x`. -/
private theorem s2adj_resJ0dU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0dU F t)
    (hA : Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  by_cases hL : Gen.LexAny F
  · exact Or.inl hL
  refine Or.inr ?_
  have hJ := j64_letters_empty F hL h4a h5a b1 b2 b3 b4
  obtain ⟨⟨⟨hk, ht1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  have hNT' := tilt_mirror' F _ _ hNT
  have hdec' : (x ∘ pi24) 3 - (x ∘ pi24) 0 =
      t • ((x ∘ pi24) 4 - (x ∘ pi24) 0) + s • ((x ∘ pi24) 5 - (x ∘ pi24) 0) := by
    show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
    rw [hdec, add_comm]
  have hJ' : J64Right (sym24 F) (x := x ∘ pi24) := ⟨hJ.2, hJ.1⟩
  have hA' : (⟪(x ∘ pi24) 6 - (x ∘ pi24) 4, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ = 0 ∧
        ⟪(x ∘ pi24) 6 - (x ∘ pi24) 4, (x ∘ pi24) 4 - (x ∘ pi24) 0⟫ = 0) ∨
      (⟪(x ∘ pi24) 4 - (x ∘ pi24) 5, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ = 0 ∧
        ⟪(x ∘ pi24) 4 - (x ∘ pi24) 5, (x ∘ pi24) 4 - (x ∘ pi24) 0⟫ = 0) ∨
      (⟪(x ∘ pi24) 5 - (x ∘ pi24) 2, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ = 0 ∧
        ⟪(x ∘ pi24) 5 - (x ∘ pi24) 2, (x ∘ pi24) 4 - (x ∘ pi24) 0⟫ = 0) ∨
      (⟪(x ∘ pi24) 2 - (x ∘ pi24) 6, (x ∘ pi24) 3 - (x ∘ pi24) 4⟫ = 0 ∧
        ⟪(x ∘ pi24) 2 - (x ∘ pi24) 6, (x ∘ pi24) 4 - (x ∘ pi24) 0⟫ = 0) := by
    rcases adj_cases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨neg_inner_zero' h1, neg_inner_zero' h2⟩))
    · exact Or.inr (Or.inl ⟨neg_inner_zero' h1, neg_inner_zero' h2⟩)
    · exact Or.inl ⟨neg_inner_zero' h1, neg_inner_zero' h2⟩
    · exact Or.inr (Or.inr (Or.inr ⟨neg_inner_zero' h1, neg_inner_zero' h2⟩))
  rcases adjJ0b_core (x := x ∘ pi24) (sym24 F) hNT' hJ' hdec' ht1 hs hA' with h | h
  · exact Or.inr ((J64RA52_iff x).2 h)
  · exact Or.inl h

private theorem s2adj_resJ0dF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0dF F t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  rcases spa5d_resJ0dF' hF hdec hs h4a h5a hω (by linarith) b3 with hA | hL
  · exact s2adj_resJ0dU hF.1.1 hA hdec hs h4a h5a b1 b2 b3 b4
  · exact Or.inl hL

/-- Composite for `J0b` and `J0d`. -/
theorem s2adj_J0bd {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hr : ResJ0bF F s ∧ 0 < t ∨ ResJ0dF F t ∧ 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  rcases hr with ⟨hF, ht⟩ | ⟨hF, hs⟩
  · exact s2adj_resJ0bF hF hdec ht h4a h5a hω b1 b2 b3 b4
  · exact s2adj_resJ0dF hF hdec hs h4a h5a hω b1 b2 b3 b4

end Minimality.T24.OSpec
