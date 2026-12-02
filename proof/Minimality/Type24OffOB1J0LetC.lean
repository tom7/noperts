module

public import Minimality.Type24OffOB1Res
public import Minimality.Type24OffOB1J0LetA
public import Minimality.Type24OffOB1K0W
public import Minimality.Type24OffOB1K0VmAC
public import Minimality.Type24OffOB1SpineA5q

/-!
# Type24OffOB1J0LetC

J0 walls and new letters (Carbon A132, exact-checked in nopert229 notes/RISK-OFFOB1-1201.md A132 CHECK): the walls a5 = 1 (s >= 1), a4 = 1 (t >= 1) and the corner are empty on the J0 pieces (brackets B1, B2); letters V_N7^A, E_A^-; beta_2 + gamma_2 > 1 on t <= 1. D35^+ is not here: its statement omits B2 and the corner a4 = a5 = 1 is then not excluded. (workflow lean-batch, Sonnet round 1; verified and landed by hand.)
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

/-- `det24 x ≠ 0` from `oblX0 x v = 1`. -/
theorem a132_det_ne {v : Fin 7} (h : oblX0 x v = 1) : det24 x ≠ 0 := by
  intro hh; simp [oblX0, hh] at h

/-- WALL `a5 = 1` is empty on `s >= 1`: `a4 c3 - a3 c4 = t a4 c5 + (s - 1) c4 - t (a5 - 1) c4` contradicts `B1`.  (PROVED.) -/
theorem a132_wall_a5 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h5 : oblX0 x 5 = 1) (hs : 1 ≤ s) (ht : 0 < t) (h4 : 1 ≤ oblX0 x 4)
    (hc4 : 0 < oblX6 x 4) (hc5 : 0 < oblX6 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False := by
  have hD := a132_det_ne h5
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hdec]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have c0 : oblX6 x 0 = 0 := by simp only [oblX6, vol3]; ring_nf
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX6_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0, h5] at ha
  rw [c0] at hc
  have e1 : 0 < t * oblX0 x 4 * oblX6 x 5 := mul_pos (mul_pos ht (by linarith)) hc5
  have e2 : 0 ≤ (s - 1) * oblX6 x 4 := mul_nonneg (by linarith) hc4.le
  rw [ha, hc] at b1
  nlinarith

/-- WALL `a4 = 1` is empty on `t >= 1`: `a3 b5 - a5 b3 = (1 - t) b5 - s a5 b4 + s (a4 - 1) b5` contradicts `B2`.  (PROVED.) -/
theorem a132_wall_a4 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : oblX0 x 4 = 1) (hs : 0 < s) (ht : 1 ≤ t) (h5 : 1 ≤ oblX0 x 5)
    (hb4 : 0 < oblX2 x 4) (hb5 : 0 < oblX2 x 5)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  have hD := a132_det_ne h4
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hdec]; abel
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  have c0 : oblX2 x 0 = 0 := by simp only [oblX2, vol3]; ring_nf
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hc := Type24.oblX2_comb (x := x) (v := 3) (a := 4) (b := 5) h3
  rw [a0, h4] at ha
  rw [c0] at hc
  have e1 : 0 ≤ (t - 1) * oblX2 x 5 := mul_nonneg (by linarith) hb5.le
  have e2 : 0 < s * oblX0 x 5 * oblX2 x 4 := mul_pos (mul_pos hs (by linarith)) hb4
  rw [ha, hc] at b2
  nlinarith

/-- CORNER `a4 = a5 = 1` is empty when `s >= 1` or `t >= 1`.  (PROVED from the two walls.) -/
theorem a132_wall_corner {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : oblX0 x 4 = 1) (h5 : oblX0 x 5 = 1) (hs : 0 < s) (ht : 0 < t) (hr : 1 ≤ s ∨ 1 ≤ t)
    (hb4 : 0 < oblX2 x 4) (hb5 : 0 < oblX2 x 5) (hc4 : 0 < oblX6 x 4) (hc5 : 0 < oblX6 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) : False := by
  rcases hr with h | h
  · exact a132_wall_a5 hdec h5 h ht h4.ge hc4 hc5 b1
  · exact a132_wall_a4 hdec h4 hs h h5.ge hb4 hb5 b2

local macro "ipz " I:term : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I])

local macro "ipzat " I:term " at " h:ident : tactic => `(tactic| simp only [JIp.ip0A $I, JIp.ip0B $I, JIp.ip0C $I, JIp.ip2A $I,
  JIp.ip2B $I, JIp.ip2C $I, JIp.ip3A $I, JIp.ip3B $I, JIp.ip3C $I, JIp.ip4A $I, JIp.ip4B $I, JIp.ip4C $I,
  JIp.ip5A $I, JIp.ip5B $I, JIp.ip5C $I, JIp.ip6A $I, JIp.ip6B $I, JIp.ip6C $I] at $h:ident)

theorem j0lc_neg4 (y : ℝ³) : ⟪y, x 4 - x 3⟫ = -⟪y, x 3 - x 4⟫ := by
  rw [← neg_sub (x 3) (x 4), inner_neg_right]

theorem j0lc_a3 {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h4 : 1 ≤ oblX0 x 4) :
    oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by
    calc x 3 = x 0 + (x 3 - x 0) := by abel
      _ = _ := by rw [hd]; abel
  have ha := oblX0_comb' (v := 3) (a := 4) (b := 5) h3
  have hD : det24 x ≠ 0 := by
    intro h; norm_num [oblX0, h] at h4
  have a0 : oblX0 x 0 = 1 := by simp only [oblX0]; exact div_self hD
  rw [a0] at ha
  linarith

theorem j0lc_ga_pos (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < vmGa x := by
  have e : F.f 3 (x 2) - F.f 3 (x 4) = vmAl x * (F.f 3 (x 0) - F.f 3 (x 4)) +
      vmBe x * (F.f 3 (x 3) - F.f 3 (x 4)) + vmGa x * (F.f 3 (x 6) - F.f 3 (x 4)) := vm_expand F hc hRA hd 3 2
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at e
  have a := F.neg 3 2 (by decide)
  have b := F.neg 3 6 (by decide)
  by_contra h
  push Not at h
  nlinarith [mul_nonneg (neg_nonneg.2 h) (neg_nonneg.2 b.le)]

theorem j0lc_nB0 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) (h0 : F.f k (x 0) = 0) :
    F.f k (x 3) - F.f k (x 4) = (s - 1) * F.f k (x 4) + t * F.f k (x 5) := by
  have e := j0la_R5 F hd k
  rw [h0] at e
  linear_combination e

/-! ### a132_bg -/

theorem a132_bg (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hal : 0 < vmAl x) (ht1 : t ≤ 1) : 1 < vmBe x + vmGa x := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  have e := j0la_n7 F hc hRA' hd
  have r5 := j0la_R5 F hd 7
  rw [F.zero 7 3 (by decide)] at r5
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have f5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have hm : 0 < s + t - 1 := by linarith
  by_contra hn
  push Not at hn
  have h1 : 0 ≤ vmAl x * (F.f 7 (x 0) - F.f 7 (x 4)) := by
    rw [e]; exact mul_nonneg (neg_nonneg.2 f4.le) (by linarith)
  have h2 : 0 ≤ F.f 7 (x 0) - F.f 7 (x 4) := by
    by_contra h
    push Not at h
    nlinarith [mul_pos hal (neg_pos.2 h)]
  nlinarith [mul_nonneg hm.le h2, mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 f4.le), mul_pos ht0 (neg_pos.2 f5)]

/-! ### a132_EAm -/

def eamL : Fin 3 → Lev := ![Lev.pair 0 4, Lev.pair 4 3, Lev.pair 6 4]
def eamRim : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]

theorem eam_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫)
        (⟪x w - x 4, x 4 - x 3⟫ - ⟪x v - x 4, x 4 - x 3⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫) :=
  j0la_lexLt F eamL _ v w

theorem eam_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (hC : 0 < vmC x) (hal : 0 < vmAl x) (ht0 : 0 < t) (hm : 0 < s + t - 1)
    (hcl : vmAl x * t < s + t - 1 ∨ 1 < s) :
    LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 0) ∧
    LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 2) ∧
    (LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 5) ∨
    LexLt3 (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F eamL (![0, 0, 0] : Fin 3 → ℝ³) 5)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eam_lt]; simp only [j0lc_neg4]; ipz I
    right; refine ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩
  · rw [eam_lt]; simp only [j0lc_neg4]; ipz I; left; linarith
  · rw [eam_lt]; simp only [j0lc_neg4]; ipz I; left; nlinarith [mul_pos hal hA]
  · rcases hcl with h | h
    · right
      rw [eam_lt]; simp only [j0lc_neg4]; ipz I
      left
      have : vmAl x < (s + t - 1) / t := by rw [lt_div_iff₀ ht0]; linarith
      nlinarith
    · left
      rw [eam_lt]; simp only [j0lc_neg4]; ipz I
      left
      have : 1 < (s + t - 1) / t := by rw [lt_div_iff₀ ht0]; linarith
      nlinarith

theorem j0lc_f5lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht0 : 0 < t) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    LexPos3 ⟪F.N 5, x 0 - x 4⟫ ⟪F.N 5, x 4 - x 3⟫ ⟪F.N 5, x 6 - x 4⟫ := by
  have a3 := j0lc_a3 hd h4
  have g : 0 < -F.f 5 (x 0) := neg_pos.2 (F.neg 5 0 (by decide))
  have e0 : ⟪F.N 5, x 0 - x 4⟫ = (-F.f 5 (x 0)) * (oblX0 x 4 - 1) := by
    rw [F.inner_sub, j0la_f5v F 4]; ring
  have e1 : ⟪F.N 5, x 4 - x 3⟫ = (-F.f 5 (x 0)) * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) := by
    rw [F.inner_sub, j0la_f5v F 4, j0la_f5v F 3, a3]; ring
  rw [e0, e1]
  rcases eq_or_lt_of_le h4 with h | h
  · right
    refine ⟨by rw [← h]; ring, ?_⟩
    rcases eq_or_lt_of_le h5 with h' | h'
    · right
      refine ⟨by rw [← h, ← h']; ring, j0la_fC5 F⟩
    · left
      rw [← h]
      nlinarith [mul_pos g (mul_pos ht0 (sub_pos.2 h'))]
  · left
    exact mul_pos g (sub_pos.2 h)

theorem a132_EAm (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (ht1 : t ≤ 1) (hr : vmAl x * t < s + t - 1 ∨ 1 < s) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA' hd
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  have h7 := a132_bg F hRA hd hs ht0 hst hal ht1
  obtain ⟨l46, l60, l62, cl⟩ := eam_lex F I hA hB hC hal ht0 hm hr
  have f0 : 0 < ⟪F.N 0, x 0 - x 4⟫ := by
    rw [F.inner_sub, F.zero 0 0 (by decide)]; linarith [F.neg 0 4 (by decide)]
  have f1 : 0 < ⟪F.N 1, x 0 - x 4⟫ := by
    rw [F.inner_sub, F.zero 1 0 (by decide)]; linarith [F.neg 1 4 (by decide)]
  have f2 : 0 < ⟪F.N 2, x 0 - x 4⟫ := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 4 (by decide)]
  have f40 : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  have f41 : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith [F.neg 4 3 (by decide)]
  have f80 : ⟪F.N 8, x 0 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have f30 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  have f31 : ⟪F.N 3, x 4 - x 3⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
  have f32 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have f70 := ea_f7neg F hc hRA' hd hal h7
  have hf5 := j0lc_f5lex F hd ht0 h4 h5
  have f6a : ⟪F.N 6, x 0 - x 4⟫ ≤ 0 := by
    have e := j0la_n6 F hd
    have g4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
    rw [F.inner_sub]
    by_contra hn
    push Not at hn
    nlinarith [mul_pos hm hn, mul_nonneg (sub_nonneg.2 ht1) (neg_nonneg.2 g4.le)]
  have f6b : ⟪F.N 6, x 4 - x 3⟫ < 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide)]; linarith [F.neg 6 4 (by decide)]
  have hf6 : LexPos3 (-⟪F.N 6, x 0 - x 4⟫) (-⟪F.N 6, x 4 - x 3⟫) (-⟪F.N 6, x 6 - x 4⟫) := by
    rcases eq_or_lt_of_le f6a with h | h
    · right; exact ⟨by linarith, Or.inl (by linarith)⟩
    · left; linarith
  exact lexAny_of_view F eamL (![0, 0, 0] : Fin 3 → ℝ³) eamRim
    ({0, 1, 2, 4, 5} : Finset (Fin 9)) ({3, 6, 7, 8} : Finset (Fin 9))
    [(0, 0, SignType.pos), (1, 0, SignType.pos), (2, 0, SignType.pos), (4, 0, SignType.zero),
      (4, 1, SignType.pos), (8, 0, SignType.neg), (3, 0, SignType.zero), (3, 1, SignType.zero),
      (3, 2, SignType.neg), (7, 0, SignType.neg)]
    ⟨f0, f1, f2, f40, f41, f80, f30, f31, f32, f70⟩ [] trivial
    [(5, true), (6, false)] ⟨hf5, hf6⟩
    [[(4, 6)], [(6, 0)], [(6, 2)], [(0, 5), (2, 5)]] ⟨l46, l60, l62, cl⟩ (by decide)

/-! ### a132_D35p -/

def d35L : Fin 3 → Lev := ![Lev.pair 3 5, Lev.pair 6 4, Lev.pair 0 4]
def d35Rim : ZMod 4 → Fin 7 := ![2, 3, 4, 6]

theorem d35_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, x 3 - x 5⟫ - ⟪x v - x 4, x 3 - x 5⟫)
        (⟪x w - x 4, x 6 - x 4⟫ - ⟪x v - x 4, x 6 - x 4⟫)
        (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫) :=
  j0la_lexLt F d35L _ v w

theorem j0lc_t35 {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (y : ℝ³) :
    t * ⟪y, x 3 - x 5⟫ = (t - 1) * ⟪y, x 3 - x 4⟫ - (s + t - 1) * ⟪y, x 0 - x 4⟫ := by
  have v5 := v4063_vec1 (x := x) hd
  have h35 : x 3 - x 5 = (x 3 - x 4) - (x 5 - x 4) := by abel
  have e := congrArg (fun w => ⟪y, w⟫) v5
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [h35, inner_sub_right]
  linear_combination e

theorem d35_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (I : JIp x s t) (hA : 0 < vmA x) (hB : 0 < vmB x)
    (hC : 0 < vmC x) (ht1 : 1 < t)
    (hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x) :
    LexLt3 (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 3) ∧
    LexLt3 (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F d35L (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
  have ht0 : 0 < t := by linarith
  have T4 : ⟪x 4 - x 4, x 3 - x 5⟫ = 0 := by simp
  have T6 : ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by
    have := j0lc_t35 hd (x 6 - x 4)
    ipzat I at this
    have h0 : t * ⟪x 6 - x 4, x 3 - x 5⟫ = 0 := by rw [this]; ring
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h ht0.ne'
    · exact h
  have T3 : 0 < ⟪x 3 - x 4, x 3 - x 5⟫ := by
    have := j0lc_t35 hd (x 3 - x 4)
    ipzat I at this
    refine (mul_pos_iff_of_pos_left ht0).1 ?_
    rw [this]; nlinarith [mul_pos (sub_pos.2 ht1) hB]
  have T2 : 0 < ⟪x 2 - x 4, x 3 - x 5⟫ := by
    have := j0lc_t35 hd (x 2 - x 4)
    ipzat I at this
    refine (mul_pos_iff_of_pos_left ht0).1 ?_
    rw [this]; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [d35_lt]; ipz I
    rw [T4, T6]
    right; refine ⟨by ring, Or.inl (by linarith)⟩
  · rw [d35_lt]; ipz I
    rw [T4]
    left; linarith
  · rw [d35_lt]; ipz I
    rw [T6]
    left; linarith

theorem j0lc_f6c (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (hn6 : a131nC6 x s t < 0) : ⟪F.N 6, x 6 - x 4⟫ < 0 := by
  have hga := j0lc_ga_pos F hc hRA hd
  have e : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
      vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) := vm_expand F hc hRA hd 6 2
  have n6 := j0la_n6 F hd
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
  have g4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have key : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = (-F.f 6 (x 4)) * a131nC6 x s t := by
    unfold a131nC6
    linear_combination (-(s + t - 1)) * e + (-(vmAl x)) * n6
  rw [F.inner_sub]
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg (mul_pos hm hga).le hn, mul_neg_of_pos_of_neg (neg_pos.2 g4) hn6]

theorem a132_D35p_w (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (hcor : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (ht1 : 1 < t) (hn6 : a131nC6 x s t < 0) (hz : (s + t - 1) * vmAl x * vmA x < (t - 1) * vmBe x * vmB x) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  obtain ⟨l46, l43, l62⟩ := d35_lex F hd I hA hB hC ht1 hz
  have L : ∀ k : Fin 9, ⟪F.N k, x 3 - x 5⟫ =
      -(s + t - 1) * F.f k (x 0) + s * F.f k (x 4) + (t - 1) * F.f k (x 5) := by
    intro k
    rw [F.inner_sub]
    have e := j0la_R5 F hd k
    linear_combination e
  have f4n := fun k : Fin 9 => F.neg k 4
  have g0 : ⟪F.N 0, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 0 0 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 0 4 (by decide))), mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 0 5 (by decide)))]
  have g1 : ⟪F.N 1, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 1 0 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 1 4 (by decide))), mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 1 5 (by decide)))]
  have g2 : ⟪F.N 2, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 2 0 (by decide), F.zero 2 5 (by decide)]
    nlinarith [mul_pos hs (neg_pos.2 (F.neg 2 4 (by decide)))]
  have g4 : ⟪F.N 4, x 3 - x 5⟫ < 0 := by
    rw [L, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]
    nlinarith [mul_pos (sub_pos.2 ht1) (neg_pos.2 (F.neg 4 5 (by decide)))]
  have g5 : ⟪F.N 5, x 3 - x 5⟫ < 0 := by
    rw [L, j0la_f5v F 0, j0la_f5v F 4, j0la_f5v F 5]
    have g : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    have a0 : oblX0 x 0 = 1 := by
      have hD : det24 x ≠ 0 := by intro h; norm_num [oblX0, h] at h4
      simp only [oblX0]; exact div_self hD
    rw [a0]
    have hb : 0 < s * (oblX0 x 4 - 1) + (t - 1) * (oblX0 x 5 - 1) := by
      rcases hcor with h | h
      · nlinarith [mul_pos hs (sub_pos.2 h), mul_nonneg (sub_pos.2 ht1).le (sub_nonneg.2 h5)]
      · nlinarith [mul_nonneg hs.le (sub_nonneg.2 h4), mul_pos (sub_pos.2 ht1) (sub_pos.2 h)]
    nlinarith [mul_pos hb (neg_pos.2 g)]
  have g30 : ⟪F.N 3, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 5 (by decide)]; ring
  have g31 : ⟪F.N 3, x 6 - x 4⟫ < 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have g60 : ⟪F.N 6, x 3 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 6 3 (by decide), F.zero 6 5 (by decide)]; ring
  have g61 := j0lc_f6c F hc hRA' hd hm hn6
  have g70 : 0 < ⟪F.N 7, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 5 (by decide)]
  have g80 : 0 < ⟪F.N 8, x 3 - x 5⟫ := by
    rw [F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 5 (by decide)]
  exact lexAny_of_view F d35L (![0, 0, 0] : Fin 3 → ℝ³) d35Rim
    ({7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (3, 0, SignType.zero),
      (3, 1, SignType.neg), (4, 0, SignType.neg), (5, 0, SignType.neg), (6, 0, SignType.zero),
      (6, 1, SignType.neg), (7, 0, SignType.pos), (8, 0, SignType.pos)]
    ⟨g0, g1, g2, g30, g31, g4, g5, g60, g61, g70, g80⟩ [] trivial [] trivial
    [[(4, 6)], [(4, 3)], [(6, 2)]] ⟨l46, l43, l62⟩ (by decide)

/-! ### a132_VN7A -/

noncomputable def vnQ (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 7, x 0 - x 4⟫ / vmA x
noncomputable def vnq (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 7, x 3 - x 4⟫ / vmB x
noncomputable def vnr (F : S0xFac 9 s0x_S24 x) : ℝ := ⟪F.N 7, x 6 - x 4⟫ / vmC x

def vnL : Fin 3 → Lev := ![Lev.nrm 7 true, Lev.pair 0 4, Lev.pair 3 4]

theorem vn_pair (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) :
    ⟪F.N k, F.N 7⟫ = vnQ F * ⟪F.N k, x 0 - x 4⟫ + vnq F * ⟪F.N k, x 3 - x 4⟫ + vnr F * ⟪F.N k, x 6 - x 4⟫ := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (vm_span F hc hRA hd (F.N 7))
  simp only [inner_add_right, real_inner_smul_right] at e
  exact e

theorem vn_eB (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 3 - x 4⟫ = -F.f 7 (x 4) := by
  rw [F.inner_sub, F.zero 7 3 (by decide)]; ring

theorem vn_eC (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 6 - x 4⟫ = -F.f 7 (x 4) := by
  rw [F.inner_sub, F.zero 7 6 (by decide)]; ring

theorem vn_q_pos (F : S0xFac 9 s0x_S24 x) : 0 < vnq F := by
  obtain ⟨-, hB, -⟩ := vm_ABC_pos F
  unfold vnq; rw [vn_eB]
  exact div_pos (neg_pos.2 (F.neg 7 4 (by decide))) hB

theorem vn_r_pos (F : S0xFac 9 s0x_S24 x) : 0 < vnr F := by
  obtain ⟨-, -, hC⟩ := vm_ABC_pos F
  unfold vnr; rw [vn_eC]
  exact div_pos (neg_pos.2 (F.neg 7 4 (by decide))) hC

theorem vn_qy (F : S0xFac 9 s0x_S24 x) : vnq F = vmC x / vmB x * vnr F := by
  obtain ⟨-, hB, hC⟩ := vm_ABC_pos F
  unfold vnq vnr; rw [vn_eB, vn_eC]
  field_simp

theorem vn_Q_le (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 0 < vmAl x)
    (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1)) : vnQ F + vnr F ≤ 0 := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := j0la_n7 F hc hRA hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  unfold vnQ vnr
  rw [vn_eC, F.inner_sub 7 0 4]
  rw [div_add_div _ _ hA.ne' hC.ne']
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have h1 : vmAl x * ((F.f 7 (x 0) - F.f 7 (x 4)) * vmC x + vmA x * -F.f 7 (x 4)) ≤ 0 := by
    have : vmAl x * ((F.f 7 (x 0) - F.f 7 (x 4)) * vmC x + vmA x * -F.f 7 (x 4)) =
        (-F.f 7 (x 4)) * (vmAl x * vmA x - vmC x * (vmBe x + vmGa x - 1)) := by
      linear_combination vmC x * e
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.2 f4.le) (by linarith)
  by_contra h
  push Not at h
  nlinarith [mul_pos hal h]

theorem vn_QX (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hal : 0 < vmAl x) :
    vnQ F = -(vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x)) * vnr F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have e := j0la_n7 F hc hRA hd
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  unfold vnQ vnr
  rw [vn_eC, F.inner_sub]
  have hd0 : F.f 7 (x 0) - F.f 7 (x 4) = -((vmBe x + vmGa x - 1) * (-F.f 7 (x 4))) / vmAl x := by
    rw [eq_div_iff hal.ne']; linear_combination e
  rw [hd0]
  field_simp

theorem vn_f0 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 ≤ s) (ht0 : 0 < t) (hQ : vnQ F + vnr F ≤ 0) : ⟪F.N 0, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 0]
  have hq := vn_q_pos F
  have hr := vn_r_pos F
  have nB := j0lc_nB0 F hd 0 (F.zero 0 0 (by decide))
  have g4 : F.f 0 (x 4) < 0 := F.neg 0 4 (by decide)
  have g5 : F.f 0 (x 5) < 0 := F.neg 0 5 (by decide)
  have g6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  rw [F.inner_sub 0 0 4, F.inner_sub 0 3 4, F.inner_sub 0 6 4, F.zero 0 0 (by decide), nB]
  nlinarith [mul_nonneg (neg_nonneg.2 hQ) (neg_pos.2 g4).le, mul_pos hq (neg_pos.2 (show (s - 1) * F.f 0 (x 4) + t * F.f 0 (x 5) < 0 by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_pos.2 g4).le, mul_pos ht0 (neg_pos.2 g5)])), mul_pos hr (neg_pos.2 g6)]

theorem vn_f1 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 ≤ s) (ht0 : 0 < t) (hQ : vnQ F + vnr F ≤ 0) : ⟪F.N 1, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 1]
  have hq := vn_q_pos F
  have hr := vn_r_pos F
  have nB := j0lc_nB0 F hd 1 (F.zero 1 0 (by decide))
  have g4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  have g5 : F.f 1 (x 5) < 0 := F.neg 1 5 (by decide)
  rw [F.inner_sub 1 0 4, F.inner_sub 1 3 4, F.inner_sub 1 6 4, F.zero 1 0 (by decide), F.zero 1 6 (by decide), nB]
  nlinarith [mul_nonneg (neg_nonneg.2 hQ) (neg_pos.2 g4).le, mul_pos hq (neg_pos.2 (show (s - 1) * F.f 1 (x 4) + t * F.f 1 (x 5) < 0 by nlinarith [mul_nonneg (sub_nonneg.2 hs1) (neg_pos.2 g4).le, mul_pos ht0 (neg_pos.2 g5)]))]

theorem vn_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hs1 : 1 ≤ s) (hn2 : a131nC2 x s ≤ 0) (hQ : vnQ F + vnr F ≤ 0) : ⟪F.N 2, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 2]
  have hq := vn_q_pos F
  have hr := vn_r_pos F
  have hga := j0lc_ga_pos F hc hRA hd
  have nB := j0lc_nB0 F hd 2 (F.zero 2 0 (by decide))
  rw [F.zero 2 5 (by decide)] at nB
  have e : F.f 2 (x 2) - F.f 2 (x 4) = vmAl x * (F.f 2 (x 0) - F.f 2 (x 4)) +
      vmBe x * (F.f 2 (x 3) - F.f 2 (x 4)) + vmGa x * (F.f 2 (x 6) - F.f 2 (x 4)) := vm_expand F hc hRA hd 2 2
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide), nB] at e
  have g4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have nC : F.f 2 (x 6) - F.f 2 (x 4) ≤ 0 := by
    by_contra h
    push Not at h
    unfold a131nC2 at hn2
    nlinarith [mul_pos hga h, mul_nonneg (neg_pos.2 g4).le (neg_nonneg.2 hn2)]
  rw [F.inner_sub 2 0 4, F.inner_sub 2 3 4, F.inner_sub 2 6 4, F.zero 2 0 (by decide), nB]
  nlinarith [mul_nonneg (neg_nonneg.2 hQ) (neg_pos.2 g4).le, mul_pos hq (neg_pos.2 g4),
    mul_nonneg hq.le (mul_nonneg (sub_nonneg.2 hs1) (neg_pos.2 g4).le), mul_nonneg hr.le (neg_nonneg.2 nC),
    mul_pos hr (neg_pos.2 g4)]

theorem vn_f3 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 3, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 3]
  have hr := vn_r_pos F
  rw [F.inner_sub 3 0 4, F.inner_sub 3 3 4, F.inner_sub 3 6 4, F.zero 3 0 (by decide), F.zero 3 3 (by decide),
    F.zero 3 4 (by decide)]
  nlinarith [mul_pos hr (neg_pos.2 (F.neg 3 6 (by decide)))]

theorem vn_f4 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 4, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 4]
  have hq := vn_q_pos F
  rw [F.inner_sub 4 0 4, F.inner_sub 4 3 4, F.inner_sub 4 6 4, F.zero 4 0 (by decide), F.zero 4 4 (by decide),
    F.zero 4 6 (by decide)]
  nlinarith [mul_pos hq (neg_pos.2 (F.neg 4 3 (by decide)))]

theorem vn_f8 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hQ : vnQ F + vnr F ≤ 0) : 0 < ⟪F.N 8, F.N 7⟫ := by
  rw [vn_pair F hc hRA hd 8]
  have hr := vn_r_pos F
  rw [F.inner_sub 8 0 4, F.inner_sub 8 3 4, F.inner_sub 8 6 4, F.zero 8 4 (by decide), F.zero 8 3 (by decide),
    F.zero 8 6 (by decide)]
  have g0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  nlinarith [mul_pos (neg_pos.2 (show vnQ F < 0 by linarith)) (neg_pos.2 g0)]

theorem vn_f5 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h4 : 1 ≤ oblX0 x 4) (hal : 0 < vmAl x)
    (hf5 : oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
      vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1)) : ⟪F.N 5, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 5]
  have hr := vn_r_pos F
  have a3 := j0lc_a3 hd h4
  have g : 0 < -F.f 5 (x 0) := neg_pos.2 (F.neg 5 0 (by decide))
  rw [vn_qy F, vn_QX F hc hRA hd hal]
  rw [F.inner_sub 5 0 4, F.inner_sub 5 3 4, F.inner_sub 5 6 4, j0la_f5v F 4, j0la_f5v F 3, a3,
    F.zero 5 6 (by decide)]
  set X := vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) with hX
  set y := vmC x / vmB x with hy
  have key : 0 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
      X * (oblX0 x 4 - 1) - oblX0 x 4 := by linarith
  have := mul_pos (mul_pos g hr) key
  nlinarith [this]

theorem vn_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hm : 0 < s + t - 1) (hal : 0 < vmAl x)
    (hf6 : vmC x / vmB x * (s + t - 1) * vmGa x <
      vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t) :
    ⟪F.N 6, F.N 7⟫ < 0 := by
  rw [vn_pair F hc hRA hd 6]
  have hr := vn_r_pos F
  have hga := j0lc_ga_pos F hc hRA hd
  have e : F.f 6 (x 2) - F.f 6 (x 4) = vmAl x * (F.f 6 (x 0) - F.f 6 (x 4)) +
      vmBe x * (F.f 6 (x 3) - F.f 6 (x 4)) + vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) := vm_expand F hc hRA hd 6 2
  have n6 := j0la_n6 F hd
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e
  have g4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have key : (s + t - 1) * vmGa x * (F.f 6 (x 6) - F.f 6 (x 4)) = (-F.f 6 (x 4)) * a131nC6 x s t := by
    unfold a131nC6
    linear_combination (-(s + t - 1)) * e + (-(vmAl x)) * n6
  rw [vn_qy F, vn_QX F hc hRA hd hal]
  rw [F.inner_sub 6 0 4, F.inner_sub 6 3 4, F.inner_sub 6 6 4, F.zero 6 3 (by decide)]
  set X := vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) with hX
  set y := vmC x / vmB x with hy
  set nC := F.f 6 (x 6) - F.f 6 (x 4) with hnC
  set w := -F.f 6 (x 4) with hw
  have hw0 : 0 < w := neg_pos.2 g4
  have bracket : -X * (t - 1) * vmGa x + y * (s + t - 1) * vmGa x + a131nC6 x s t < 0 := by linarith
  have iden : (s + t - 1) * vmGa x *
      (-X * vnr F * (F.f 6 (x 0) - F.f 6 (x 4)) + y * vnr F * (0 - F.f 6 (x 4)) + vnr F * nC) =
      vnr F * w * (-X * (t - 1) * vmGa x + y * (s + t - 1) * vmGa x + a131nC6 x s t) := by
    linear_combination (-X * vnr F * vmGa x) * n6 + vnr F * key
  have hm' : 0 < (s + t - 1) * vmGa x := mul_pos hm hga
  have hneg : (s + t - 1) * vmGa x *
      (-X * vnr F * (F.f 6 (x 0) - F.f 6 (x 4)) + y * vnr F * (0 - F.f 6 (x 4)) + vnr F * nC) < 0 := by
    rw [iden]; exact mul_neg_of_pos_of_neg (mul_pos hr hw0) bracket
  by_contra hn
  push Not at hn
  nlinarith [mul_nonneg hm'.le hn]

theorem vn_lt (F : S0xFac 9 s0x_S24 x) (v w : Fin 7) :
    LexLt3 (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) v) (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) w) ↔
      LexPos3 (⟪x w - x 4, F.N 7⟫ - ⟪x v - x 4, F.N 7⟫)
        (⟪x w - x 4, x 0 - x 4⟫ - ⟪x v - x 4, x 0 - x 4⟫)
        (⟪x w - x 4, x 3 - x 4⟫ - ⟪x v - x 4, x 3 - x 4⟫) :=
  j0la_lexLt F vnL _ v w

theorem vn_z (F : S0xFac 9 s0x_S24 x) (w : Fin 7) : ⟪x w - x 4, F.N 7⟫ = F.f 7 (x w) - F.f 7 (x 4) := by
  rw [real_inner_comm, F.inner_sub]

theorem vn_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (I : JIp x s t) (hA : 0 < vmA x) (hal : 0 < vmAl x) :
    LexLt3 (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 6) ∧
    LexLt3 (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 4) (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 3) ∧
    LexLt3 (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F vnL (![0, 0, 0] : Fin 3 → ℝ³) 2) := by
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [vn_lt]; simp only [vn_z, F.zero 7 6 (by decide)]; ipz I
    left; linarith
  · rw [vn_lt]; simp only [vn_z, F.zero 7 3 (by decide)]; ipz I
    left; linarith
  · rw [vn_lt]; simp only [vn_z, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ipz I
    right; refine ⟨by ring, Or.inl ?_⟩
    nlinarith [mul_pos hal hA]

theorem a132_VN7A (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (hs1 : 1 ≤ s) (hbg : 1 < vmBe x + vmGa x) (hal : 0 < vmAl x) (hn2 : a131nC2 x s ≤ 0)
    (hx7 : vmAl x * vmA x ≤ vmC x * (vmBe x + vmGa x - 1))
    (hf6 : vmC x / vmB x * (s + t - 1) * vmGa x <
      vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (t - 1) * vmGa x - a131nC6 x s t)
    (hf5 : oblX0 x 4 < vmC x / vmB x * ((s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) +
      vmC x * (vmBe x + vmGa x - 1) / (vmAl x * vmA x) * (oblX0 x 4 - 1)) : Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have I := j0la_ip F hc hRA' hd ht0
  have hm : 0 < s + t - 1 := by linarith
  have hQ := vn_Q_le F hc hRA' hd hal hx7
  obtain ⟨l46, l43, l62⟩ := vn_lex F I hA hal
  have f0 := vn_f0 F hc hRA' hd hs1 ht0 hQ
  have f1 := vn_f1 F hc hRA' hd hs1 ht0 hQ
  have f2 := vn_f2 F hc hRA' hd hs1 hn2 hQ
  have f3 := vn_f3 F hc hRA' hd
  have f4 := vn_f4 F hc hRA' hd
  have f5 := vn_f5 F hc hRA' hd h4 hal hf5
  have f6 := vn_f6 F hc hRA' hd hm hal hf6
  have f7 : 0 < ⟪F.N 7, F.N 7⟫ := by
    refine real_inner_self_pos.2 ?_
    intro h
    have := vn_eB F
    rw [h, inner_zero_left] at this
    linarith [F.neg 7 4 (by decide)]
  have f8 := vn_f8 F hc hRA' hd hQ
  exact lexAny_of_view F vnL (![0, 0, 0] : Fin 3 → ℝ³) d35Rim
    ({7, 8} : Finset (Fin 9)) ({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (3, 0, SignType.neg),
      (4, 0, SignType.neg), (5, 0, SignType.neg), (6, 0, SignType.neg), (7, 0, SignType.pos),
      (8, 0, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ [] trivial [] trivial
    [[(4, 6)], [(4, 3)], [(6, 2)]] ⟨l46, l43, l62⟩ (by decide)

end Minimality.T24.OSpec
