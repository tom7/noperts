module

public import Minimality.Type24OffOB1K0PR

/-!
# Type24OffOB1K0RI6

Lemma I6 for the edge view R of the right-angle residue: r_hac (B1 frame sign implies f8 x2 < f8 x1 -> f3 x2 < f3 x1, via the Pluecker identity a4 c3 - a3 c4 = vol3(x4 - x1, x2 - x1, x3 - x1)/det24 and the orthogonal frame at x4), and lexAny_of_R' = lexAny_of_R with the hypothesis hac replaced by B1.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

theorem i6_poly (a b c P Q : ℝ³) (a1 b1 c1 a2 b2 c2 : ℝ)
    (hP : P = a1 • a + b1 • b + c1 • c) (hQ : Q = a2 • a + b2 • b + c2 • c) :
    vol3 (-P) (Q - P) (b - P) = vol3 a b c * (a1 * c2 - a2 * c1) ∧
    vol3 (a - P) (-P) (c - P) = - (vol3 a b c * b1) := by
  subst hP hQ
  refine ⟨?_, ?_⟩
  · simp only [vol3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring
  · simp only [vol3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul]
    ring

theorem i6_plu (a b c X Y : ℝ³) :
    vol3 X b c * vol3 a b Y - vol3 Y b c * vol3 a b X = vol3 a b c * vol3 X b Y := by
  simp only [vol3]; ring

theorem i6_alg (a1 a2 c1 c2 : ℝ) (h1 : 0 < a1) (h2 : 0 < c1) (h3 : a1 < a2)
    (h4 : a2 * c1 < a1 * c2) : c1 < c2 := by
  by_contra hn; push Not at hn
  nlinarith [mul_le_mul_of_nonneg_left hn h1.le, mul_pos (sub_pos.2 h3) h2]

theorem i6_cross (F : S0xFac 9 s0x_S24 x)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) * vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hD := T.det_ne
  have b4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have e : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 =
      vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) / det24 x := by
    simp only [oblX0, oblX6]
    have := i6_plu (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) (x 4 - x 1) (x 3 - x 1)
    rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
    rw [show vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x from rfl] at this
    rw [show vol3 (x 4 - x 1) (x 2 - x 1) (x 6 - x 1) * vol3 (x 0 - x 1) (x 2 - x 1) (x 3 - x 1)
        - vol3 (x 3 - x 1) (x 2 - x 1) (x 6 - x 1) * vol3 (x 0 - x 1) (x 2 - x 1) (x 4 - x 1)
        = det24 x * vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) from this]
    field_simp
  rw [e] at hB1
  simp only [oblX2] at b4
  have h1 := mul_neg_of_neg_of_pos hB1 b4
  have h2 : vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) / det24 x *
      (vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) / det24 x) =
      vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) * vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) /
        (det24 x * det24 x) := by rw [div_mul_div_comm]
  rw [h2] at h1
  have hp : 0 < det24 x * det24 x := mul_self_pos.2 hD
  by_contra hn; push Not at hn
  exact absurd h1 (not_lt.2 (div_nonneg hn hp.le))

set_option maxHeartbeats 1600000 in
theorem r_hac (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) :
    F.f 8 (x 2) < F.f 8 (x 1) → F.f 3 (x 2) < F.f 3 (x 1) := by
  intro h8
  have hX := i6_cross F hB1
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have sp1 := vm_span F hc hRA hdec (x 1 - x 4)
  have sp2 := vm_span F hc hRA hdec (x 2 - x 4)
  have hpoly := i6_poly (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) (x 1 - x 4) (x 2 - x 4) _ _ _ _ _ _ sp1 sp2
  have v423 : vol3 (x 4 - x 1) (x 2 - x 1) (x 3 - x 1) =
      vol3 (-(x 1 - x 4)) ((x 2 - x 4) - (x 1 - x 4)) ((x 3 - x 4) - (x 1 - x 4)) := by
    congr 1 <;> abel
  have v046 : vol3 (x 0 - x 1) (x 4 - x 1) (x 6 - x 1) =
      vol3 ((x 0 - x 4) - (x 1 - x 4)) (-(x 1 - x 4)) ((x 6 - x 4) - (x 1 - x 4)) := by
    congr 1 <;> abel
  rw [v423, v046, hpoly.1, hpoly.2] at hX
  set a1 := ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x with ha1
  set a2 := ⟪x 2 - x 4, x 0 - x 4⟫ / vmA x with ha2
  set b1 := ⟪x 1 - x 4, x 3 - x 4⟫ / vmB x with hb1
  set c1 := ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x with hc1
  set c2 := ⟪x 2 - x 4, x 6 - x 4⟫ / vmC x with hc2
  have f8x0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  have f3x6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have f4x3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
  have e81 : F.f 8 (x 1) = a1 * F.f 8 (x 0) := by
    have := pr_A8 F hc hRA hdec (x 1 - x 4)
    rw [F.inner_sub, F.zero 8 4 (by decide)] at this; linarith
  have e82 : F.f 8 (x 2) = a2 * F.f 8 (x 0) := by
    have := pr_A8 F hc hRA hdec (x 2 - x 4)
    rw [F.inner_sub, F.zero 8 4 (by decide)] at this; linarith
  have e31 : F.f 3 (x 1) = c1 * F.f 3 (x 6) := by
    have := pr_C3 F hc hRA hdec (x 1 - x 4)
    rw [F.inner_sub, F.zero 3 4 (by decide)] at this; linarith
  have e32 : F.f 3 (x 2) = c2 * F.f 3 (x 6) := by
    have := pr_C3 F hc hRA hdec (x 2 - x 4)
    rw [F.inner_sub, F.zero 3 4 (by decide)] at this; linarith
  have e41 : F.f 4 (x 1) = b1 * F.f 4 (x 3) := by
    have := pr_B4 F hc hRA hdec (x 1 - x 4)
    rw [F.inner_sub, F.zero 4 4 (by decide)] at this; linarith
  have pa1 : 0 < a1 := pr_pos a1 _ _ (F.neg 8 1 (by decide)) f8x0 e81
  have pc1 : 0 < c1 := pr_pos c1 _ _ (F.neg 3 1 (by decide)) f3x6 e31
  have pb1 : 0 < b1 := pr_pos b1 _ _ (F.neg 4 1 (by decide)) f4x3 e41
  have hlt : a1 < a2 := by
    rw [e81, e82] at h8; nlinarith
  have hD2 : 0 < vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ^ 2 := by
    by_contra hn
    have : vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) = 0 := by nlinarith [sq_nonneg (vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4))]
    rw [this] at hX; simp at hX
  have key : 0 < vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ^ 2 * b1 * (a1 * c2 - a2 * c1) := by
    have hh : vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) ^ 2 * b1 * (a1 * c2 - a2 * c1) =
        -(vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * (a1 * c2 - a2 * c1) *
          -(vol3 (x 0 - x 4) (x 3 - x 4) (x 6 - x 4) * b1)) := by ring
    rw [hh]; linarith
  have h4 : a2 * c1 < a1 * c2 := by
    have := pos_of_mul_pos_right key (mul_pos hD2 pb1).le
    linarith
  have := i6_alg a1 a2 c1 c2 pa1 pc1 hlt h4
  rw [e31, e32]; nlinarith [mul_pos (sub_pos.2 this) (neg_pos.2 f3x6)]

theorem lexAny_of_R' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hG01 : 0 < ⟪x 0 - x 1, x 2 - x 1⟫) (hG12 : ⟪x 2 - x 1, x 6 - x 1⟫ < 0)
    (hw4 : 0 < omega4 x) (hDa0 : F.f 8 (x 1) ≠ F.f 8 (x 2))
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : Gen.LexAny F :=
  lexAny_of_R F hc hRA hdec hs ht hst hG01 hG12 hw4 hDa0 (r_hac F hc hRA hdec hB1)

end Minimality.T24.OSpec
