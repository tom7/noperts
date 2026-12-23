module

public import Minimality.Type24OffOB1SpineA1T
public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1B1TX2b
public import Minimality.Type24W63Radon

/-!
# Type 24 off-`OB1`: the A117 closer of the spine locus `BS1_S2` (job BS1S2-LEAN, Carbon A117 (2026-12-01))

nopert229 notes/RISK-OFFOB1-1201.md (A117 CHECK).  On `s = 1` (`x3 - x4 = t (x5 - x0)`, `t > 0`) with `kOm < 0`
and `h6hi`, the view `4:306:++- = (x3 - x4, x0 - x4, x4 - x6)` (levels `pair 3 4`, `pair 0 4`, `pair 4 6`) is a
lex cell with the constant 5-cycle rim `0 4 3 6 2` whenever `z2 < z6` (`z_v = <x v, x5 - x0>`):

* `bs1_depth`: `kOm < 0` and `h6hi` give `z0 < z6` and `z0 < max (z2, z4)` (`m2 + m4 > 1` from `kOm`, then the
  decomposition `b1tx2_e5dec` dotted with `e5`);
* `bs1_306`: `LexAny F` (facet signs `(-,-,+,+,-,-,+,+,-)`, rim clauses `z4 < z3`, `z0 < z6`,
  `z0 < max (z2, z4)`, `z2 < z6`).

Not assumed: `S2` (the whole of `ResBs1 \ Q45TieLocusBs1` closes), `CbarIn`, `OB1`, `a4, a5 ≥ 1`, `b2 .. b4`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.LexCell
  Minimality.T24.ViewGen Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- Pure core: the depth relation `<e5, e5> = β (m2 Z2 - Z6 + m4 Z4)` with `h6hi` and `m2 + m4 > 1`, `β > 0`
puts `z6` above `z0` and `max (z2, z4)` above `z0`. -/
private theorem bs1_depth_core {β m2 m4 E Z2 Z4 Z6 : ℝ} (hβ : 0 < β) (hm2 : 0 < m2) (hm4 : 0 < m4)
    (hm : 1 < m2 + m4) (hE : 0 < E) (h2 : Z2 ≤ Z6) (h4 : Z4 ≤ Z6)
    (hrel : E = β * (m2 * Z2 - Z6 + m4 * Z4)) : 0 < Z6 ∧ (0 < Z2 ∨ 0 < Z4) := by
  have hz6 : 0 < Z6 := by
    by_contra hc
    push Not at hc
    linarith only [mul_nonneg hβ.le (mul_nonneg hm2.le (sub_nonneg.2 h2)),
      mul_nonneg hβ.le (mul_nonneg hm4.le (sub_nonneg.2 h4)),
      mul_nonneg hβ.le (mul_nonneg (by linarith : (0:ℝ) ≤ m2 + m4 - 1) (neg_nonneg.2 hc)), hE,
      hrel, hβ, hm2, h2, hm4, h4, hm, hc]
  refine ⟨hz6, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨c2, c4⟩ := hc
  linarith only [mul_nonneg hβ.le (mul_nonneg hm2.le (neg_nonneg.2 c2)),
    mul_nonneg hβ.le (mul_nonneg hm4.le (neg_nonneg.2 c4)), mul_pos hβ hz6, hE, hrel, hβ, hm2, c2,
    hm4, c4, hz6]

private theorem bs1_rep (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = oblX0 x v • (x 0 - x 1) + oblX2 x v • (x 2 - x 1) + oblX6 x v • (x 6 - x 1) := by
  have T := type24OfFac F
  rw [T.rep v]; abel

/-- `det3 (x0 - x6) (x2 - x6) (x4 - x6) = S4 * det24`, `S4 = a4 + b4 + c4 - 1`. -/
private theorem bs1_det_r (F : S0xFac 9 s0x_S24 x) :
    det3 (x 0 - x 6) (x 2 - x 6) (x 4 - x 6) =
      (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * det24 x := by
  have er : x 0 - x 6 = (1:ℝ) • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by module
  have ep : x 2 - x 6 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (-1:ℝ) • (x 6 - x 1) := by module
  have eq' : x 4 - x 6 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    have := bs1_rep F 4
    calc x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
      _ = _ := by rw [this]; module
  rw [er, ep, eq', Minimality.T24.M4.det3_frame]
  ring

private theorem bs1_det24 (x : Fin 7 → ℝ³) : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = det24 x := by
  have := Minimality.T24.M4.det3_frame x 1 0 0 0 1 0 0 0 1
  simpa using this

/-- `m2 + m4 > 1` and the depth relation, from `kOm < 0`. -/
theorem bs1_depth (F : S0xFac 9 s0x_S24 x) (hk : kOm x < 0)
    (h2 : ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (h4 : ⟪x 4, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) :
    ⟪x 0, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ ∧
      (⟪x 0, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫ ∨ ⟪x 0, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫) := by
  obtain ⟨b6, hb6, h⟩ := b1tx2_e5dec F
  have n32 := F.neg 3 2 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have n24 := F.neg 2 4 (by decide)
  have n26 := F.neg 2 6 (by decide)
  have pm2 : 0 < F.f 3 (x 6) / F.f 3 (x 2) := div_pos_of_neg_of_neg n36 n32
  have pm4 : 0 < F.f 2 (x 6) / F.f 2 (x 4) := div_pos_of_neg_of_neg n26 n24
  set m2 := F.f 3 (x 6) / F.f 3 (x 2)
  set m4 := F.f 2 (x 6) / F.f 2 (x 4)
  have hx5 : x 5 - x 6 = (1 - (-b6 * m2) - b6 - (-b6 * m4)) • (x 0 - x 6) + (-b6 * m2) • (x 2 - x 6) +
      (-b6 * m4) • (x 4 - x 6) := by
    calc x 5 - x 6 = (x 5 - x 0) + (x 0 - x 6) := by abel
      _ = _ := by rw [h]; module
  have hkOm : kOm x = (1 - (-b6 * m2) - b6 - (-b6 * m4)) *
      ((oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * det24 x) * det24 x := by
    unfold kOm
    rw [← bs1_det_r F, hx5]
    rw [bs1_det24]
    simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hS4 : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
    have hb4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (v := 4) (by decide)
    have := eq4 F
    have h1 := Minimality.T24.A20.one_add_omega4_pos F
    linarith only [mul_pos hb4 h1, this, hb4, h1]
  have hc0 : 1 - (-b6 * m2) - b6 - (-b6 * m4) < 0 := by
    by_contra hc
    push Not at hc
    have : 0 ≤ (1 - (-b6 * m2) - b6 - (-b6 * m4)) * ((oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) * det24 x) * det24 x := by
      have := mul_nonneg hc hS4.le
      linarith only [sq_nonneg (det24 x), mul_nonneg this (sq_nonneg (det24 x)), hk, hkOm, this]
    linarith
  have hm : 1 < m2 + m4 := by nlinarith only [pm2, pm4, hc0, hb6]
  have hq : ⟪x 5 - x 0, x 5 - x 0⟫ = (-b6 * m2) * ⟪x 2 - x 0, x 5 - x 0⟫ + b6 * ⟪x 6 - x 0, x 5 - x 0⟫ +
      (-b6 * m4) * ⟪x 4 - x 0, x 5 - x 0⟫ := by
    have h' := congrArg (fun v => ⟪v, x 5 - x 0⟫) h
    simp only [inner_add_left, real_inner_smul_left] at h'
    exact h'
  have hE : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have key := bs1_depth_core (β := -b6) (m2 := m2) (m4 := m4) (E := ⟪x 5 - x 0, x 5 - x 0⟫)
    (Z2 := ⟪x 2 - x 0, x 5 - x 0⟫) (Z4 := ⟪x 4 - x 0, x 5 - x 0⟫) (Z6 := ⟪x 6 - x 0, x 5 - x 0⟫)
    (by linarith) pm2 pm4 hm hE (by simp only [inner_sub_left]; linarith) (by simp only [inner_sub_left]; linarith)
    (by rw [hq]; ring)
  simp only [inner_sub_left] at key
  rcases key with ⟨k6, k24⟩
  exact ⟨by linarith, k24.imp (fun h => by linarith) (fun h => by linarith)⟩

def bs1Rim5 : ZMod 5 → Fin 7 := ![0, 4, 3, 6, 2]
def bs1U5 : Finset (Fin 9) := {2, 3, 6, 7}
def bs1Dn5 : Finset (Fin 9) := {0, 1, 4, 5, 8}

private theorem bs1_x34 {t : ℝ} (hd : x 3 - x 0 = (1:ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = t • (x 5 - x 0) := by
  calc x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
    _ = _ := by rw [hd]; module

/-- `s = 1` and `B1` force `a5 > 1`. -/
theorem bs1_a5 (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hd : x 3 - x 0 = (1:ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hk : kOm x < 0)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : 1 < oblX0 x 5 := by
  have T := type24OfFac F
  have hD : det24 x ≠ 0 := by
    intro h0
    have : kOm x = 0 := by unfold kOm; rw [bs1_det24, h0, mul_zero]
    linarith
  have h3 : x 3 = x 0 + (1:ℝ) • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hd, add_assoc]
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX6_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0] at ha
  rw [Type24.oblX6_zero] at hc
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  rw [ha, hc] at b1
  by_contra hh
  push Not at hh
  linarith only [mul_pos (mul_pos ht ha4) hc5,
    mul_nonneg (mul_nonneg ht.le hc4.le) (sub_nonneg.2 hh), b1, ht, ha4, hc5, hc4, hh]

/-- **View `4:306:++- = (x3 - x4, x0 - x4, x4 - x6)`** on `s = 1`, `kOm < 0`, `h6hi`, `z2 < z6`: rim `0 4 3 6 2`. -/
theorem bs1_306 (F : S0xFac 9 s0x_S24 x) {t : ℝ} (ht : 0 < t)
    (hd : x 3 - x 0 = (1:ℝ) • (x 4 - x 0) + t • (x 5 - x 0)) (hk : kOm x < 0)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (h6 : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫)
    (hlt : ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) : Gen.LexAny F := by
  have T := type24OfFac F
  have h34 := bs1_x34 hd
  have ha5 := bs1_a5 F ht hd hk b1
  obtain ⟨d6, d24⟩ := bs1_depth F hk hlt.le (max_le_iff.1 h6).1
  have k0 : ∀ v, ⟪x v, x 3 - x 4⟫ = t * ⟪x v, x 5 - x 0⟫ := fun v => by rw [h34, real_inner_smul_right]
  have hl : ∀ v w, ⟪x v, x 3 - x 4⟫ < ⟪x w, x 3 - x 4⟫ →
      LexLt3 (lexZ F ![.pair 3 4, .pair 0 4, .pair 4 6] ![0, 0, 0] v)
        (lexZ F ![.pair 3 4, .pair 0 4, .pair 4 6] ![0, 0, 0] w) := fun v w h => lexLt3_of_lt (by simpa [lexZ, Lev.vec] using h)
  have e5pos : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have fx : ∀ k : Fin 9, ⟪F.N k, x 3 - x 4⟫ = t * (F.f k (x 5) - F.f k (x 0)) := fun k => by
    rw [h34, real_inner_smul_right, F.inner_sub]
  have f5 : F.f 5 (x 5) = oblX0 x 5 * F.f 5 (x 0) := by
    have e := fac_eval F 5 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
    linarith
  refine lexAny_of_view F ![.pair 3 4, .pair 0 4, .pair 4 6] ![0, 0, 0] bs1Rim5 bs1U5 bs1Dn5
    [(0, 0, .neg), (1, 0, .neg), (2, 0, .zero), (5, 0, .neg)] ⟨?_, ?_, ?_, ?_⟩ [] trivial [] trivial
    [[(4, 3)], [(0, 6)], [(0, 2), (0, 4)], [(2, 6)]] ⟨?_, ?_, ?_, ?_⟩ (by decide)
  · show ⟪F.N 0, x 3 - x 4⟫ < 0
    rw [fx, F.zero 0 0 (by decide), sub_zero]
    exact mul_neg_of_pos_of_neg ht (F.neg 0 5 (by decide))
  · show ⟪F.N 1, x 3 - x 4⟫ < 0
    rw [fx, F.zero 1 0 (by decide), sub_zero]
    exact mul_neg_of_pos_of_neg ht (F.neg 1 5 (by decide))
  · show ⟪F.N 2, x 3 - x 4⟫ = 0
    rw [fx, F.zero 2 5 (by decide), F.zero 2 0 (by decide), sub_self, mul_zero]
  · show ⟪F.N 5, x 3 - x 4⟫ < 0
    rw [fx, f5]
    have n0 := F.neg 5 0 (by decide)
    exact mul_neg_of_pos_of_neg ht (by nlinarith only [ha5, n0])
  · exact hl 4 3 (by rw [inner_sub_left] at e5pos; linarith)
  · exact hl 0 6 (by rw [k0, k0]; exact mul_lt_mul_of_pos_left (by linarith) ht)
  · rcases d24 with h | h
    · exact Or.inl (hl 0 2 (by rw [k0, k0]; exact mul_lt_mul_of_pos_left (by linarith) ht))
    · exact Or.inr (hl 0 4 (by rw [k0, k0]; exact mul_lt_mul_of_pos_left (by linarith) ht))
  · exact hl 2 6 (by rw [k0, k0]; exact mul_lt_mul_of_pos_left (by linarith) ht)

/-! ### Satisfiable instance of the pure lemma -/

example : (0:ℝ) < 1 ∧ ((0:ℝ) < 1 ∨ (0:ℝ) < 1) :=
  bs1_depth_core (β := 1) (m2 := 1) (m4 := 1) (E := 1) (Z2 := 1) (Z4 := 1) (Z6 := 1) one_pos one_pos one_pos
    (by norm_num) one_pos le_rfl le_rfl (by norm_num)

end Minimality.T24.OSpec
