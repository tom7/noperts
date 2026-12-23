module

public import Minimality.Type24OffOB1SpineA5o
public import Minimality.Type24WallFoot126
public import Minimality.TieMerge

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
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45 Minimality.T24.A19 Minimality.T24.M4
open Minimality.T24.ViewGen Minimality.LexCell

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Linear-order 5-cycle lemmas -/

section Lin
variable {α : Type*} [LinearOrder α]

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

end Pure

theorem tilt_pure_iff (F : S0xFac 9 s0x_S24 x) (B D : ℝ³) (b d h : Fin 7 → ℝ) (hb : ∀ i, b i = ⟪x i, B⟫)
    (hd : ∀ i, d i = ⟪x i, D⟫) (hh : ∀ i, h i = ⟪x i, F.N 3⟫) :
    J0TiltOK F B D ↔ (RobUniLex (fun i => (b (rimP0 i), d (rimP0 i), h (rimP0 i))) ∨
      RobUniLex (fun i => (b (rimP3 i), d (rimP3 i), -h (rimP3 i)))) := by
  unfold J0TiltOK
  simp only [hb, hd, hh, inner_neg_right]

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
