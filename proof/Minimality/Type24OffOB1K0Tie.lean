module

public import MathlibSubset
public import Minimality.Type24OffOB1K0Asm
public import Minimality.Type24OffOB1K0Chords

/-!
# Type24OffOB1K0Tie

ResK0K assembly leaf M6: lexAny_of_v4603_tie_t1. Tie (k0DK = 0) with 1 <= t: view 4:603 (k0V4L), rim 0 2 3 4 (k0Rim0234), lex letters hA/hB from k0p3_hA0_lem / k0p3_hB0_lem via k0p2_lexLt_of_w. c4 > 1 from DK = 0 by k0_R1'. Facets 2, 6 zero at level 0 (k0_S48_2 / k0_S48_6). Facet 2 down at level 1 (f2 x4 < 0). Facet 6 by the Radon identity s(f6 x4 - f6 x0) = (t-1) f6 x0: t = 1 gives level-2 down (m6_view_one), t > 1 gives level-1 down (m6_view_gt). (workflow k0-leaves-haiku-escalation, haiku:PROVED -> haiku:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- View 4:603 at the tie, facet 6 down at level 1 (`t > 1`). -/
private theorem m6_view_gt (F : S0xFac 9 s0x_S24 x)
    (hff : FacFacts F k0V4L ![0, 0, 0]
      [(0, 0, .pos), (2, 0, .zero), (2, 1, .neg), (6, 0, .zero), (6, 1, .neg)])
    (hA : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2))
    (hB : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3)) : Gen.LexAny F :=
  lexAny_of_view F k0V4L ![0, 0, 0] k0Rim0234 k0U2a k0Dn2a
    [(0, 0, .pos), (2, 0, .zero), (2, 1, .neg), (6, 0, .zero), (6, 1, .neg)] hff []
    trivial [] trivial [[(0, 2), (3, 2)], [(4, 0), (4, 3)]] ⟨hA, hB⟩ (by decide)

/-- View 4:603 at the tie, facet 6 zero at level 1 and down at level 2 (`t = 1`). -/
private theorem m6_view_one (F : S0xFac 9 s0x_S24 x)
    (hff : FacFacts F k0V4L ![0, 0, 0]
      [(0, 0, .pos), (2, 0, .zero), (2, 1, .neg), (6, 0, .zero), (6, 1, .zero), (6, 2, .neg)])
    (hA : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2))
    (hB : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3)) : Gen.LexAny F :=
  lexAny_of_view F k0V4L ![0, 0, 0] k0Rim0234 k0U2a k0Dn2a
    [(0, 0, .pos), (2, 0, .zero), (2, 1, .neg), (6, 0, .zero), (6, 1, .zero), (6, 2, .neg)] hff []
    trivial [] trivial [[(0, 2), (3, 2)], [(4, 0), (4, 3)]] ⟨hA, hB⟩ (by decide)

/-- M6 tie, `t >= 1` part (A120 Branch 4): view 4:603, rim `0 2 3 4`, facets 2, 6 zero at level 0. -/
theorem lexAny_of_v4603_tie_t1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hI : K0RegI F) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hD : k0DK x = 0) (ht1 : 1 ≤ t) : Gen.LexAny F := by
  obtain ⟨hK, hth6, hth2⟩ := hI
  have T := M4.type24OfFac F
  have h5 : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hc4 : 1 < oblX6 x 4 := by
    have hD' := k0_R1' F hkJ
    by_contra hh
    push Not at hh
    nlinarith [mul_nonneg h5.le (sub_nonneg.2 hh), mul_pos (T.X0_pos (v := 4) (by decide)) hc5]
  have f0 : 0 < ⟪F.N 0, x 6 - x 4⟫ := by
    rw [k0_v4_f0]
    exact mul_pos_of_neg_of_neg (by linarith) (F.neg 0 6 (by decide))
  have f2 : ⟪F.N 2, x 6 - x 4⟫ = 0 := by
    have h := k0_S48_2 F hkJ
    rw [hD, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left h5.ne'
  have f6z : ⟪F.N 6, x 6 - x 4⟫ = 0 := by
    have h := k0_S48_6 F hkJ
    rw [hD, zero_mul] at h
    exact (mul_eq_zero.1 h).resolve_left h5.ne'
  have f2n : ⟪F.N 2, x 4 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide), sub_zero]
    exact F.neg 2 4 (by decide)
  -- Radon identity on facet 6 (x3, x5 on facet 6)
  have hd : ⟪F.N 6, x 3 - x 0⟫ = ⟪F.N 6, s • (x 4 - x 0) + t • (x 5 - x 0)⟫ := by
    rw [hdec]
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at hd
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at hd
  have key : s * (F.f 6 (x 4) - F.f 6 (x 0)) = (t - 1) * F.f 6 (x 0) := by
    linear_combination (-1 : ℝ) * hd
  -- facet 2 / 6 letters on the rim 0234
  have hA0 := k0p3_hA0_lem F hK s t hs ht hst hdec hth6 hth2
  have hB0 := k0p3_hB0_lem F hK s t hs ht hst hdec hth6
  have hA : LexLt3 (lexZ F k0V4L ![0, 0, 0] 0) (lexZ F k0V4L ![0, 0, 0] 2) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 3) (lexZ F k0V4L ![0, 0, 0] 2) := by
    rcases hA0 with h | h
    · exact Or.inl (k0p2_lexLt_of_w F 0 2
        (by rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_left]; linarith))
    · exact Or.inr (k0p2_lexLt_of_w F 3 2
        (by rw [show x 2 - x 3 = -(x 3 - x 2) by abel, inner_neg_left]; linarith))
  have hB : LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 0) ∨
      LexLt3 (lexZ F k0V4L ![0, 0, 0] 4) (lexZ F k0V4L ![0, 0, 0] 3) := by
    rcases hB0 with h | h
    · exact Or.inl (k0p2_lexLt_of_w F 4 0 h)
    · exact Or.inr (k0p2_lexLt_of_w F 4 3 h)
  rcases ht1.eq_or_lt with h1 | h1
  · subst h1
    have hz : s * (F.f 6 (x 4) - F.f 6 (x 0)) = 0 := by linear_combination key
    have hz' : F.f 6 (x 4) - F.f 6 (x 0) = 0 := (mul_eq_zero.1 hz).resolve_left hs.ne'
    have f1z : ⟪F.N 6, x 4 - x 0⟫ = 0 := by
      rw [F.inner_sub]
      linarith
    have f2' : ⟪F.N 6, x 4 - x 3⟫ < 0 := by
      rw [F.inner_sub, F.zero 6 3 (by decide), sub_zero]
      exact F.neg 6 4 (by decide)
    exact m6_view_one F ⟨f0, f2, f2n, f6z, f1z, f2'⟩ hA hB
  · have f6n : ⟪F.N 6, x 4 - x 0⟫ < 0 := by
      rw [F.inner_sub]
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hs.le h, mul_neg_of_pos_of_neg (sub_pos.2 h1) (F.neg 6 0 (by decide))]
    exact m6_view_gt F ⟨f0, f2, f2n, f6z, f6n⟩ hA hB

end Minimality.T24.OSpec
