module

public import Minimality.Type24OffOB1SpineA5p
public import Minimality.Type24OffOB1IJ64C
public import Minimality.Type24OffOB1IJ64I

/-!
# Type 24 off-`OB1`: the adjacent-S2 leftover of the A5 / S3 sliver (job S2ADJ)

nopert229 notes/SPINEA5-SPEC.md, section S2ADJ.
* `pair45_false`; `adj26_tiltOK` (pair 26 gives `J0TiltOK`; one-valley 5-cycle lemmas over a linear order);
* `adj64_shrink`; `s2adj_resJ0aF`, `s2adj_resJ0cF`, `s2adj_J0`: the J0a / J0c residue gives `LexAny ∨ J64RA64w ∨ J64RA52`;
* `J64RA64w x` is the antecedent of `J64IL F`, `J64RA52 x` that of `J64IL (sym24 F)` (`J64RA52_iff`), so nothing new is
  opened; `j64RA64_il`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Linear-order 5-cycle lemmas -/

section Lin
variable {α : Type*} [LinearOrder α]

/-- A 5-cycle: positions 0, 4 strictly below 1, 2, 3, and 2 not a valley. -/
theorem five_valleyA_lin (z : ZMod 5 → α) (h01 : z 0 < z 1) (h02 : z 0 < z 2) (h41 : z 4 < z 1) (h42 : z 4 < z 2) (h43 : z 4 < z 3) (h : z 1 < z 2 ∨ z 3 < z 2) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; rcases h with h | h <;> order)

theorem five_mono_lin (z : ZMod 5 → α) (h23 : z 2 < z 3) (h34 : z 3 < z 4) (h40 : z 4 < z 0) (h01 : z 0 < z 1) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

theorem five_B3_lin (z : ZMod 5 → α) (h34 : z 3 < z 4) (h40 : z 4 < z 0) (h01 : z 0 < z 1) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

theorem five_c0_lin (z : ZMod 5 → α) (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3) (h14 : z 1 < z 4) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; order)

theorem five_c3_lin (z : ZMod 5 → α) (h10 : z 1 < z 0) (h04 : z 0 < z 4) (h : z 2 < z 3 ∨ z 4 < z 3) :
    Minimality.GenRev.RobUniO z := by
  intro B b c d hb hbc hcd hd
  have hB : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by revert B; decide
  have hbcd : (b = 1 ∧ c = 2 ∧ d = 3) ∨ (b = 1 ∧ c = 2 ∧ d = 4) ∨
      (b = 1 ∧ c = 3 ∧ d = 4) ∨ (b = 2 ∧ c = 3 ∧ d = 4) := by omega
  rcases hB with rfl | rfl | rfl | rfl | rfl <;>
    rcases hbcd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [Nat.cast_one, Nat.cast_ofNat,
      show (0 : ZMod 5) + 1 = 1 from rfl, show (0 : ZMod 5) + 2 = 2 from rfl,
      show (0 : ZMod 5) + 3 = 3 from rfl, show (0 : ZMod 5) + 4 = 4 from rfl,
      show (1 : ZMod 5) + 1 = 2 from rfl, show (1 : ZMod 5) + 2 = 3 from rfl,
      show (1 : ZMod 5) + 3 = 4 from rfl, show (1 : ZMod 5) + 4 = 0 from rfl,
      show (2 : ZMod 5) + 1 = 3 from rfl, show (2 : ZMod 5) + 2 = 4 from rfl,
      show (2 : ZMod 5) + 3 = 0 from rfl, show (2 : ZMod 5) + 4 = 1 from rfl,
      show (3 : ZMod 5) + 1 = 4 from rfl, show (3 : ZMod 5) + 2 = 0 from rfl,
      show (3 : ZMod 5) + 3 = 1 from rfl, show (3 : ZMod 5) + 4 = 2 from rfl,
      show (4 : ZMod 5) + 1 = 0 from rfl, show (4 : ZMod 5) + 2 = 1 from rfl,
      show (4 : ZMod 5) + 3 = 2 from rfl, show (4 : ZMod 5) + 4 = 3 from rfl] <;>
    (rintro ⟨q1, q2, q3, q4⟩; rcases h with h | h <;> order)

end Lin

section Wrap
open Minimality.GenRev
theorem lexLt3_toLex' {p q : ℝ × ℝ × ℝ} (h : LexLt3 p q) :
    toLex (p.1, toLex (p.2.1, p.2.2)) < toLex (q.1, toLex (q.2.1, q.2.2)) := lexLt3_toLex_dw h

theorem lex3_of_1 {a b c a' b' c' : ℝ} (h : a < a') : LexLt3 (a, b, c) (a', b', c') := Or.inl (by linarith)
theorem lex3_of_2 {a b c a' b' c' : ℝ} (h1 : a = a') (h : b < b') : LexLt3 (a, b, c) (a', b', c') :=
  Or.inr ⟨by linarith, Or.inl (by linarith)⟩
theorem lex3_of_3 {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h : c < c') : LexLt3 (a, b, c) (a', b', c') :=
  Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩

theorem robUniLex_five_valleyA (z : ZMod 5 → ℝ × ℝ × ℝ) (h01 : LexLt3 (z 0) (z 1)) (h02 : LexLt3 (z 0) (z 2))
    (h41 : LexLt3 (z 4) (z 1)) (h42 : LexLt3 (z 4) (z 2)) (h43 : LexLt3 (z 4) (z 3))
    (h : LexLt3 (z 1) (z 2) ∨ LexLt3 (z 3) (z 2)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_valleyA_lin _ (lexLt3_toLex' h01) (lexLt3_toLex' h02) (lexLt3_toLex' h41) (lexLt3_toLex' h42)
    (lexLt3_toLex' h43) (h.imp lexLt3_toLex' lexLt3_toLex')
theorem robUniLex_five_mono (z : ZMod 5 → ℝ × ℝ × ℝ) (h23 : LexLt3 (z 2) (z 3)) (h34 : LexLt3 (z 3) (z 4))
    (h40 : LexLt3 (z 4) (z 0)) (h01 : LexLt3 (z 0) (z 1)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_mono_lin _ (lexLt3_toLex' h23) (lexLt3_toLex' h34) (lexLt3_toLex' h40) (lexLt3_toLex' h01)
theorem robUniLex_five_B3 (z : ZMod 5 → ℝ × ℝ × ℝ) (h34 : LexLt3 (z 3) (z 4)) (h40 : LexLt3 (z 4) (z 0))
    (h01 : LexLt3 (z 0) (z 1)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_B3_lin _ (lexLt3_toLex' h34) (lexLt3_toLex' h40) (lexLt3_toLex' h01)
theorem robUniLex_five_c0 (z : ZMod 5 → ℝ × ℝ × ℝ) (h01 : LexLt3 (z 0) (z 1))
    (h12 : LexLt3 (z 1) (z 2)) (h23 : LexLt3 (z 2) (z 3)) (h14 : LexLt3 (z 1) (z 4)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_c0_lin _ (lexLt3_toLex' h01) (lexLt3_toLex' h12) (lexLt3_toLex' h23) (lexLt3_toLex' h14)
theorem robUniLex_five_c3 (z : ZMod 5 → ℝ × ℝ × ℝ) (h10 : LexLt3 (z 1) (z 0)) (h04 : LexLt3 (z 0) (z 4))
    (h : LexLt3 (z 2) (z 3) ∨ LexLt3 (z 4) (z 3)) : RobUniLex z := by
  rw [robUniLex_iff_O]
  exact five_c3_lin _ (lexLt3_toLex' h10) (lexLt3_toLex' h04) (h.imp lexLt3_toLex' lexLt3_toLex')
end Wrap

/-! ### Geometry -/

theorem perp_smul {e4 e5 N r : ℝ³} (hK : det3 e4 e5 N ≠ 0) (hr4 : ⟪r, e4⟫ = 0) (hr5 : ⟪r, e5⟫ = 0)
    (hN4 : ⟪N, e4⟫ = 0) (hN5 : ⟪N, e5⟫ = 0) : r = (⟪r, N⟫ / ⟪N, N⟫) • N := by
  have hNN : ⟪N, N⟫ ≠ 0 := by
    intro h0
    have : N = 0 := inner_self_eq_zero.1 h0
    apply hK; rw [this]; simp [det3]
  set r' := r - (⟪r, N⟫ / ⟪N, N⟫) • N with hr'
  have a4 : ⟪r', e4⟫ = 0 := by
    rw [hr', inner_sub_left, real_inner_smul_left, hN4, hr4]; simp
  have a5 : ⟪r', e5⟫ = 0 := by
    rw [hr', inner_sub_left, real_inner_smul_left, hN5, hr5]; simp
  have aN : ⟪r', N⟫ = 0 := by
    rw [hr', inner_sub_left, real_inner_smul_left]; field_simp; ring
  have P := spa5r_par1 (N := r') (P := e4) (R := e5) (Y := N) (Z := r') a4 a5
  rw [aN, zero_mul] at P
  have : ⟪r', r'⟫ = 0 := by
    rcases mul_eq_zero.1 P with h | h
    · exact h
    · exact absurd h hK
  have h0 : r' = 0 := inner_self_eq_zero.1 this
  rw [hr'] at h0
  exact sub_eq_zero.1 h0

theorem adjK (F : S0xFac 9 s0x_S24 x) : det3 (x 4 - x 0) (x 5 - x 0) (F.N 3) ≠ 0 := by
  have hpos := spa5_Om_D_pos F
  have hD : det3 (x 4 - x 0) (x 5 - x 0) (x 6 - x 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨h4, h5, hN⟩ := spa5r_N3facts F
  have P := spa5r_par1 (N := F.N 3) (P := x 4 - x 0) (R := x 5 - x 0) (Y := x 6 - x 0) (Z := F.N 3) h4 h5
  intro hK0
  rw [hK0, mul_zero] at P
  have hNN : ⟪F.N 3, F.N 3⟫ ≠ 0 := by
    intro h0
    have : F.N 3 = 0 := inner_self_eq_zero.1 h0
    rw [this] at hN; simp at hN
  exact mul_ne_zero hNN hD P


/-! ### Pure lex facts (values `b, d, h` of the lex levels at the seven points) -/

section Pure
variable (b d h : Fin 7 → ℝ)

/-- **The adjacent pair `26`** (`2`, `6` tie at levels 1, 2): the popped rim `rimP0` or `rimP3` is `RobUniLex`. -/
theorem adj26_pure (hb6 : b 2 = b 6) (hd6 : d 2 = d 6) (hh : h 2 ≠ h 6) (hP4 : b 6 < b 4) (hq : b 0 < b 5)
    (hiii : b 4 < b 3 ∨ b 5 < b 3) (hP5 : ¬ (b 5 = b 6 ∧ d 5 = d 6)) :
    RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) ∨
      RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i))) := by
  by_cases hA : b 6 < b 5 ∨ (b 6 = b 5 ∧ d 6 < d 5)
  · -- case A: `P` below `5`
    right
    have hle : b 6 ≤ b 5 := by rcases hA with h1 | ⟨h1, -⟩ <;> linarith
    have hlt3 : b 6 < b 3 := by rcases hiii with h1 | h1 <;> linarith
    have h25 : LexLt3 (b 2, d 2, -h 2) (b 5, d 5, -h 5) := by
      rcases hA with h1 | ⟨h1, h2⟩
      · exact lex3_of_1 (by linarith)
      · exact lex3_of_2 (by linarith) (by linarith)
    refine robUniLex_five_valleyA _ ?_ ?_ ?_ ?_ ?_ ?_
    · exact lex3_of_1 (show b 6 < b 4 from hP4)
    · exact lex3_of_1 (show b 6 < b 3 from hlt3)
    · exact lex3_of_1 (show b 2 < b 4 by linarith)
    · exact lex3_of_1 (show b 2 < b 3 by linarith)
    · exact h25
    · rcases hiii with h1 | h1
      · exact Or.inl (lex3_of_1 (show b 4 < b 3 from h1))
      · exact Or.inr (lex3_of_1 (show b 5 < b 3 from h1))
  · -- case B: `5` below `P`
    have hB : b 5 < b 6 ∨ (b 5 = b 6 ∧ d 5 < d 6) := by
      rcases lt_trichotomy (b 6) (b 5) with h1 | h1 | h1
      · exact absurd (Or.inl h1) hA
      · rcases lt_trichotomy (d 6) (d 5) with h2 | h2 | h2
        · exact absurd (Or.inr ⟨h1, h2⟩) hA
        · exact absurd ⟨h1.symm, h2.symm⟩ hP5
        · exact Or.inr ⟨h1.symm, h2⟩
      · exact Or.inl h1
    have h52 : ∀ k l : ℝ, LexLt3 (b 5, d 5, k) (b 2, d 2, l) := by
      intro k l
      rcases hB with h1 | ⟨h1, h2⟩
      · exact lex3_of_1 (by linarith)
      · exact lex3_of_2 (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hh with h26 | h26
    · left
      refine robUniLex_five_mono _ ?_ ?_ ?_ ?_
      · exact lex3_of_1 (show b 0 < b 5 from hq)
      · exact h52 _ _
      · exact lex3_of_3 hb6 hd6 (show h 2 < h 6 from h26)
      · exact lex3_of_1 (show b 6 < b 4 from hP4)
    · right
      refine robUniLex_five_B3 _ ?_ ?_ ?_
      · exact h52 _ _
      · exact lex3_of_3 hb6 hd6 (show -h 2 < -h 6 by linarith)
      · exact lex3_of_1 (show b 6 < b 4 from hP4)

/-- **The adjacent pair `64`, `4` below `0`**: `rimP0` closes. -/
theorem adj64_c0 (e1 : b 6 = b 4) (e2 : d 6 = d 4) (hh : h 6 < h 4) (hP2 : b 6 < b 2) (hc : b 4 < b 0)
    (hq : b 0 < b 5) : RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) := by
  refine robUniLex_five_c0 _ ?_ ?_ ?_ ?_
  · exact lex3_of_3 e1 e2 (show h 6 < h 4 from hh)
  · exact lex3_of_1 (show b 4 < b 0 from hc)
  · exact lex3_of_1 (show b 0 < b 5 from hq)
  · exact lex3_of_1 (show b 4 < b 2 by linarith)

/-- **The adjacent pair `64`, `5` not a valley**: `rimP3` closes. -/
theorem adj64_c3 (e1 : b 6 = b 4) (e2 : d 6 = d 4) (hh : h 6 < h 4) (hP2 : b 6 < b 2)
    (hv : b 3 < b 5 ∨ b 2 < b 5) : RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i))) := by
  refine robUniLex_five_c3 _ ?_ ?_ ?_
  · exact lex3_of_3 e1.symm e2.symm (show -h 4 < -h 6 by linarith)
  · exact lex3_of_1 (show b 6 < b 2 from hP2)
  · rcases hv with h1 | h1
    · exact Or.inl (lex3_of_1 (show b 3 < b 5 from h1))
    · exact Or.inr (lex3_of_1 (show b 2 < b 5 from h1))

end Pure


theorem tilt_pure_iff (F : S0xFac 9 s0x_S24 x) (B D : ℝ³) (b d h : Fin 7 → ℝ) (hb : ∀ i, b i = ⟪x i, B⟫)
    (hd : ∀ i, d i = ⟪x i, D⟫) (hh : ∀ i, h i = ⟪x i, F.N 3⟫) :
    J0TiltOK F B D ↔ (RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) ∨
      RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i)))) := by
  unfold J0TiltOK
  simp only [hb, hd, hh, inner_neg_right]

/-- **An adjacent `26` pair is no obstruction to the J0a tilt** (`s ≤ 1`, `P = [2] = [6]` below `4` at level 1):
`J0TiltOK F (x 5 - x 0) (x 4 - x 0)`. -/
theorem adj26_tiltOK (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t) (hs1 : s ≤ 1)
    (hin : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (h26b : ⟪x 2 - x 6, x 5 - x 0⟫ = 0) (h26d : ⟪x 2 - x 6, x 4 - x 0⟫ = 0) :
    J0TiltOK F (x 5 - x 0) (x 4 - x 0) := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  obtain ⟨hN4, hN5, hN6⟩ := spa5r_N3facts F
  have hK := adjK F
  have hNNpos : 0 < ⟪F.N 3, F.N 3⟫ := by
    apply real_inner_self_pos.2
    intro h0; rw [h0] at hN6; simp at hN6
  have hw := perp_smul hK h26d h26b hN4 hN5
  have hkw0 : ⟪x 2 - x 6, F.N 3⟫ ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_smul] at hw
    exact hinj.ne (by decide : (2 : Fin 7) ≠ 6) (sub_eq_zero.1 hw)
  have hP5 : ¬ (⟪x 5, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ ∧ ⟪x 5, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫) := by
    rintro ⟨a, b'⟩
    have hy5 : ⟪x 5 - x 2, x 5 - x 0⟫ = 0 := by
      rw [inner_sub_left]; rw [inner_sub_left] at h26b; linarith
    have hy4 : ⟪x 5 - x 2, x 4 - x 0⟫ = 0 := by
      rw [inner_sub_left]; rw [inner_sub_left] at h26d; linarith
    have hy := perp_smul hK hy4 hy5 hN4 hN5
    have hy0 : ⟪x 5 - x 2, F.N 3⟫ ≠ 0 := by
      intro h0; rw [h0, zero_div, zero_smul] at hy
      exact hinj.ne (by decide : (5 : Fin 7) ≠ 2) (sub_eq_zero.1 hy)
    have o2 : ⟪F.N 2, x 5 - x 2⟫ = 0 := spa5r_ort F 2 5 2 (by decide) (by decide)
    rw [hy, inner_smul_right] at o2
    have hN23 : ⟪F.N 2, F.N 3⟫ = 0 := by
      rcases mul_eq_zero.1 o2 with h | h
      · exact absurd h (div_ne_zero hy0 hNNpos.ne')
      · exact h
    have o26 : ⟪F.N 2, x 2 - x 6⟫ = 0 := by rw [hw, inner_smul_right, hN23, mul_zero]
    rw [F.inner_sub, F.zero 2 2 (by decide)] at o26
    linarith [F.neg 2 6 (by decide)]
  have inn : ∀ i, ⟪x i, x 5 - x 0⟫ = ⟪x 0, x 5 - x 0⟫ + ⟪x i - x 0, x 5 - x 0⟫ := fun i => by
    rw [inner_sub_left]; ring
  have e3 : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hs0 : 0 < s := by
    have a4 : ⟪F.N 6, x 4 - x 0⟫ = F.f 6 (x 4) - F.f 6 (x 0) := F.inner_sub 6 4 0
    have a5 : ⟪F.N 6, x 5 - x 0⟫ = F.f 6 (x 5) - F.f 6 (x 0) := F.inner_sub 6 5 0
    have a3 : ⟪F.N 6, x 3 - x 0⟫ = F.f 6 (x 3) - F.f 6 (x 0) := F.inner_sub 6 3 0
    rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right, a4, a5,
      F.zero 6 5 (by decide)] at a3
    rw [F.zero 6 3 (by decide)] at a3
    have n4 := F.neg 6 4 (by decide)
    have n0 := F.neg 6 0 (by decide)
    by_contra hc; push Not at hc
    have p1 : 0 ≤ s * F.f 6 (x 4) := mul_nonneg_of_nonpos_of_nonpos hc n4.le
    have p2 : (s + t - 1) * F.f 6 (x 0) < 0 := mul_neg_of_pos_of_neg (by linarith) n0
    nlinarith
  have hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide)))
  have hiii : ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ ∨ ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
    by_contra hcon; push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have r3 := inn 3; have r4 := inn 4; have r5 := inn 5
    rw [e3] at r3
    rw [r3, r4] at h1; rw [r3, r5] at h2
    nlinarith [mul_nonneg hs0.le (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h2),
      mul_pos hq (show 0 < s + t - 1 by linarith)]
  have hb6 : ⟪x 2, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by rw [inner_sub_left] at h26b; linarith
  have hd6 : ⟪x 2, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ := by rw [inner_sub_left] at h26d; linarith
  have hh : ⟪x 2, F.N 3⟫ ≠ ⟪x 6, F.N 3⟫ := by
    intro h0; apply hkw0; rw [inner_sub_left]; linarith
  have hP4 : ⟪x 6, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
    rw [hb6] at hin
    rcases lt_max_iff.1 hin with h1 | h1
    · exact h1
    · exact absurd h1 (lt_irrefl _)
  have hq0 : ⟪x 0, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by rw [inn 5]; linarith
  exact (tilt_pure_iff F _ _ (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫)
    (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
    (adj26_pure (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫)
      hb6 hd6 hh hP4 hq0 hiii hP5)


/-- Pair `45` is impossible: `⟪x4 - x5, x4 - x0⟫ = ⟪x4 - x5, x5 - x0⟫ = 0` gives `|x4 - x5|² = 0`. -/
theorem pair45_false (F : S0xFac 9 s0x_S24 x) (h1 : ⟪x 4 - x 5, x 4 - x 0⟫ = 0)
    (h2 : ⟪x 4 - x 5, x 5 - x 0⟫ = 0) : False := by
  have e : ⟪x 4 - x 5, x 4 - x 5⟫ = 0 := by
    have : ⟪x 4 - x 5, x 4 - x 5⟫ = ⟪x 4 - x 5, x 4 - x 0⟫ - ⟪x 4 - x 5, x 5 - x 0⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [this, h1, h2]; ring
  have := inner_self_eq_zero.1 e
  exact (EdgeViewLink.inj_of_fac24 F).ne (by decide : (4 : Fin 7) ≠ 5) (sub_eq_zero.1 this)

theorem adj_cases {B D : ℝ³} (h : Q45S2AdjJ0 x B D) :
    (⟪x 6 - x 4, B⟫ = 0 ∧ ⟪x 6 - x 4, D⟫ = 0) ∨ (⟪x 4 - x 5, B⟫ = 0 ∧ ⟪x 4 - x 5, D⟫ = 0) ∨
    (⟪x 5 - x 2, B⟫ = 0 ∧ ⟪x 5 - x 2, D⟫ = 0) ∨ (⟪x 2 - x 6, B⟫ = 0 ∧ ⟪x 2 - x 6, D⟫ = 0) := by
  obtain ⟨i, h1, h2⟩ := h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

/-- The `64` tie with the right angle `0 4 3`. -/
def J64RA64w (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 ∧ ⟪x 6 - x 4, x 5 - x 0⟫ = 0 ∧ ⟪x 0 - x 4, x 3 - x 4⟫ = 0

/-- The `64` tie with the right angle and the shrink of the J0a tilt failure: `c ≥ 0` and the `5`-valley along `e5`. -/
def J64RA64 (x : Fin 7 → ℝ³) : Prop :=
  J64RA64w x ∧ 0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
    ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫

/-- The `52` tie with the right angle `0 5 3`. -/
def J64RA52 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 2 - x 5, x 5 - x 0⟫ = 0 ∧ ⟪x 2 - x 5, x 4 - x 0⟫ = 0 ∧ ⟪x 0 - x 5, x 3 - x 5⟫ = 0

theorem J64RA64.w {x : Fin 7 → ℝ³} (h : J64RA64 x) : J64RA64w x := h.1

/-- **The `64` shrink** on J0a: `64` tie, `hin`, and `¬J0TiltOK` give `c ≥ 0` and the `5`-valley. -/
theorem adj64_shrink (F : S0xFac 9 s0x_S24 x) (hNT : ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0))
    (hin : ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫)
    (h1 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h2 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) :
    0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ := by
  have hinj := EdgeViewLink.inj_of_fac24 F
  have inn : ∀ i, ⟪x i, x 5 - x 0⟫ = ⟪x 0, x 5 - x 0⟫ + ⟪x i - x 0, x 5 - x 0⟫ := fun i => by
    rw [inner_sub_left]; ring
  have hb : ⟪x 6, x 5 - x 0⟫ = ⟪x 4, x 5 - x 0⟫ := by rw [inner_sub_left] at h1; linarith
  have hd : ⟪x 6, x 4 - x 0⟫ = ⟪x 4, x 4 - x 0⟫ := by rw [inner_sub_left] at h2; linarith
  have hh : ⟪x 6, F.N 3⟫ < ⟪x 4, F.N 3⟫ := by
    have a := F.inner_sub 3 6 4
    rw [inner_sub_right, F.zero 3 4 (by decide)] at a
    have b := F.neg 3 6 (by decide)
    have c6 := real_inner_comm (F.N 3) (x 6)
    have c4 := real_inner_comm (F.N 3) (x 4)
    linarith
  have hP2 : ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ := by
    rw [← hb] at hin
    rcases lt_max_iff.1 hin with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hq : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.mpr (sub_ne_zero.2 (hinj.ne (by decide)))
  have hq0 : ⟪x 0, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by rw [inn 5]; linarith
  refine ⟨?_, ?_⟩
  · by_contra hc; push Not at hc
    apply hNT
    refine (tilt_pure_iff F _ _ (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫)
      (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2 (Or.inl ?_)
    refine adj64_c0 (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫) hb hd hh hP2 ?_ hq0
    show ⟪x 4, x 5 - x 0⟫ < ⟪x 0, x 5 - x 0⟫
    rw [inn 4]; linarith
  · by_contra hv
    have hv' : ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
      by_contra hv2; push Not at hv2; exact hv ⟨hv2.2, hv2.1⟩
    apply hNT
    exact (tilt_pure_iff F _ _ (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫)
      (fun i => ⟪x i, F.N 3⟫) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2
      (Or.inr (adj64_c3 (fun i => ⟪x i, x 5 - x 0⟫) (fun i => ⟪x i, x 4 - x 0⟫) (fun i => ⟪x i, F.N 3⟫)
        hb hd hh hP2 hv'))


private theorem neg_inner_zero {a b c : ℝ³} (h : ⟪a - b, c⟫ = 0) : ⟪b - a, c⟫ = 0 := by
  rw [← neg_sub, inner_neg_left, h, neg_zero]

/-- The mirror `52` tie is the `64` tie of `x ∘ π24`. -/
theorem J64RA52_iff (x : Fin 7 → ℝ³) : J64RA52 x ↔ J64RA64w (x ∘ Sym.pi24) := by
  simp only [J64RA52, J64RA64w, Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5,
    Sym.pi24_6]

/-- **The `64` / `52` / `26` adjacent pair of the J0a residue** (`Q45S2AdjJ0 x e5 e4` at a point of `ResJ0aU`):
`LexAny`, or the right-angle `64` tie with the shrink (`c ≥ 0`, `5`-valley along `e5`), or the right-angle `52` tie. -/
theorem s2adj_resJ0aU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0aU F s)
    (hA : Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64 x ∨ J64RA52 x := by
  by_cases hL : Gen.LexAny F
  · exact Or.inl hL
  refine Or.inr ?_
  have hJ := j64_letters_empty F hL h4a h5a b1 b2 b3 b4
  obtain ⟨⟨⟨hk, hs1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  rcases adj_cases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have ra := hJ.1 h2 h1
    obtain ⟨hc, hv1, hv2⟩ := adj64_shrink F hNT hin h1 h2
    exact ⟨⟨h2, h1, ra⟩, hc, hv1, hv2⟩
  · exact (pair45_false F h2 h1).elim
  · right
    have g1 := neg_inner_zero h1
    have g2 := neg_inner_zero h2
    exact ⟨g1, g2, hJ.2 g1 g2⟩
  · exact (hNT (adj26_tiltOK F hdec hst hs1 hin h1 h2)).elim

/-- The same for `ResJ0aF` (with `spa5w_resJ0aF` discharging the S3 sliver): the J0a residue is `LexAny`, the shrunk
`64` right angle or the `52` right angle. -/
theorem s2adj_resJ0aF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0aF F s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hst : 1 < s + t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64 x ∨ J64RA52 x := by
  rcases spa5w_resJ0aF hF hdec ht hst h4a h5a hω with hA | hL
  · exact s2adj_resJ0aU hF.1.1 hA hdec hst h4a h5a b1 b2 b3 b4
  · exact Or.inl hL

/-- **The J0c version** (mirror): `LexAny`, the right-angle `64` tie, or the shrunk `52` right angle
(`J64RA64 (x ∘ π24)`, the mirror of the J0a shrink). -/
theorem s2adj_resJ0cU {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hU : ResJ0cU F t)
    (hA : Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0))
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA64 (x ∘ Sym.pi24) := by
  by_cases hL : Gen.LexAny F
  · exact Or.inl hL
  refine Or.inr ?_
  have hJ := j64_letters_empty F hL h4a h5a b1 b2 b3 b4
  obtain ⟨⟨⟨hk, ht1, hin, hloc⟩, hleft⟩, hNT⟩ := hU
  have hin' : ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ <
      max ⟪(x ∘ Sym.pi24) 4, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫
        ⟪(x ∘ Sym.pi24) 2, (x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0⟫ := by
    simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
    rw [max_comm]; exact hin
  have hNT' := tilt_mirror F hNT
  rcases adj_cases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨h1, h2, hJ.1 h1 h2⟩
  · exact (pair45_false F h1 h2).elim
  · right
    have g1 := neg_inner_zero h1
    have g2 := neg_inner_zero h2
    have hs' := adj64_shrink (Sym.sym24 F) hNT' hin'
      (by simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6] using g1)
      (by simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6] using g2)
    obtain ⟨hc, hv1, hv2⟩ := hs'
    refine ⟨?_, hc, hv1, hv2⟩
    rw [← J64RA52_iff]
    exact ⟨g2, g1, hJ.2 g2 g1⟩
  · refine (hNT' ?_).elim
    have g1 := neg_inner_zero h1
    have hdec' : (x ∘ Sym.pi24) 3 - (x ∘ Sym.pi24) 0 =
        t • ((x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0) + s • ((x ∘ Sym.pi24) 5 - (x ∘ Sym.pi24) 0) := by
      show x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0)
      rw [hdec, add_comm]
    exact adj26_tiltOK (Sym.sym24 F) hdec' (by linarith) ht1 hin'
      (by simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6, Sym.pi24_2] using g1)
      (by simpa only [Function.comp_apply, Sym.pi24_0, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6, Sym.pi24_2] using neg_inner_zero h2)


/-- The same for `ResJ0cF` (with `spa5w_resJ0cF`). -/
theorem s2adj_resJ0cF {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hF : ResJ0cF F t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (hst : 1 < s + t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA64 (x ∘ Sym.pi24) := by
  rcases spa5w_resJ0cF hF hdec hs hst h4a h5a hω with hA | hL
  · exact s2adj_resJ0cU hF.1.1 hA hdec hst h4a h5a b1 b2 b3 b4
  · exact Or.inl hL

/-- **Composite**: a J0a or J0c residue point is `LexAny`, or lies on the right-angle `64` tie, or on the right-angle
`52` tie (the shrunk forms `J64RA64`, `J64RA64 (x ∘ π24)` imply these). -/
theorem s2adj_J0 {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hr : ResJ0aF F s ∧ 0 < t ∨ ResJ0cF F t ∧ 0 < s)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hst : 1 < s + t)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) (hω : 0 < omega3 x)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5) :
    Gen.LexAny F ∨ J64RA64w x ∨ J64RA52 x := by
  rcases hr with ⟨hF, ht⟩ | ⟨hF, hs⟩
  · rcases s2adj_resJ0aF hF hdec ht hst h4a h5a hω b1 b2 b3 b4 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h)
  · rcases s2adj_resJ0cF hF hdec hs hst h4a h5a hω b1 b2 b3 b4 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((J64RA52_iff x).2 h.1))

/-- **`J64RA64` lies in the existing residue `J64IL`** (a conjunct of `Q45ResWR48`): without a lex cell, the
`J64IL` conclusion at a `J64RA64` point loses its branches `(b2)`, `(b3)` (each needs `5` not a valley), leaving `(a)`
and `(b1)`.  The `64` tie triple `J64RA64w` is literally the antecedent of `J64IL F`; likewise `J64RA52 x` is the
antecedent of `J64IL (sym24 F)` (`J64RA52_iff`). -/
theorem j64RA64_il (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (h : J64RA64 x) (h4 : 1 ≤ oblX0 x 4)
    (h5 : 1 ≤ oblX0 x 5) (hw1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hw2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) :
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧ 0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 0, x 2 - x 6⟫ = ⟪x 1, x 2 - x 6⟫) ∨
      ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
        ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) := by
  have hI : J64IL F := j64IL_of F hL
  rcases hI h.1.1 h.1.2.1 h.1.2.2 h4 h5 hw1 hw2 with ha | ⟨hb, hv | ⟨hnv, -⟩ | ⟨hnv, -⟩⟩
  · exact Or.inl ha
  · exact Or.inr ⟨hb, hv⟩
  · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hnv
  · exact absurd ⟨h.2.2.1, h.2.2.2⟩ hnv

/-! ### Satisfiability of the pure lemmas -/

example : ∃ b d h : Fin 7 → ℝ, b 2 = b 6 ∧ d 2 = d 6 ∧ h 2 ≠ h 6 ∧ b 6 < b 4 ∧ b 0 < b 5 ∧
    (b 4 < b 3 ∨ b 5 < b 3) ∧ ¬ (b 5 = b 6 ∧ d 5 = d 6) :=
  ⟨![-1, 0, 0, 3, 1, 2, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : ∃ b d h : Fin 7 → ℝ, b 6 = b 4 ∧ d 6 = d 4 ∧ h 6 < h 4 ∧ b 6 < b 2 ∧ b 4 < b 0 ∧ b 0 < b 5 :=
  ⟨![0, 0, 3, 0, -1, 1, -1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

example : ∃ b d h : Fin 7 → ℝ, b 6 = b 4 ∧ d 6 = d 4 ∧ h 6 < h 4 ∧ b 6 < b 2 ∧ (b 3 < b 5 ∨ b 2 < b 5) :=
  ⟨![0, 0, 3, 0, 1, 5, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩

end Minimality.T24.OSpec
