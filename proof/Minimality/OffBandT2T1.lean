module

public import Minimality.OffBandT2Signs

@[expose] public section

/-!
# s636: closed-form 9-row certificate for the off-band tie T2 at `t = 1` (w634)
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Minimality.OffBandT2T1

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2C1 Minimality.OffBandT2Res4
  Minimality.T24.ResidueRows Minimality.OffBandT2Rows Minimality.OffBandT2Assemble
  Minimality.OffBandT2Signs

/-- Shape at `t = 1`: `x3 = x0 + s (x4 - x0) + (x5 - x0)`. -/
def shT1 (a b c d e f s : ℝ) : Sh := ⟨s * (a - 1) + d, s * b + e, s * c + f, a, b, c, d, e, f⟩

/-- Multipliers on `A0 D1 D4 M4 L2 L5 L8 P4 N5`. -/
def lamT1 (c e f s : ℝ) : Fin 9 → ℝ :=
  ![0, 0, s * e * f, 0, (s - 1) * f, s + e - 1, 0, s * (e * f + c * (s + e - 1)), 0]

def muT1 (e f s : ℝ) : ℝ := s * (s - 1) * f * (s + e - 1)

set_option hygiene false in
macro "mexp1" : tactic => `(tactic| (
  simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  simp only [mOf, Fin.sum_univ_succ, Fin.sum_univ_zero, t2S9, t2R9, lamT1, muT1, shT1, cfG,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val,
    Matrix.head_cons, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]))

private theorem mOf_t1 (a b c d e f s : ℝ) :
    mOf (t2S9 (shT1 a b c d e f s)) (t2R9 (shT1 a b c d e f s)) (lamT1 c e f s) =
      fun k => -muT1 e f s * cfG ![a - 1, b, c] ![a - 1, b, c] k := by
  funext k
  fin_cases k
  · mexp1; ring
  · mexp1; ring
  · mexp1; ring
  · mexp1; ring
  · mexp1; ring
  · mexp1; ring

private theorem gam_t1 (a b c d e f s : ℝ) :
    gam (shT1 a b c d e f s) = -s * c * Xf a b c d e f := by
  simp only [gam, shT1, Xf]; ring

private theorem certOK9_t1 (a b c d e f s : ℝ) (hs : 1 < s) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hX : 0 ≤ Xf a b c d e f) : CertOK9 (shT1 a b c d e f s) (lamT1 c e f s) := by
  have hs1 : 0 < s - 1 := by linarith
  have hse : 0 < s + e - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hmu : 0 < muT1 e f s := by unfold muT1; positivity
  have hg : gam (shT1 a b c d e f s) ≤ 0 := by
    rw [gam_t1]
    have : 0 ≤ s * c * Xf a b c d e f := by positivity
    linarith
  refine ⟨?_, fun _ => ?_, fun h => absurd h (not_lt.2 hg), ?_⟩
  · intro i
    have p1 : 0 < s * e * f := by positivity
    have p2 : 0 < (s - 1) * f := mul_pos hs1 hf
    have p3 : 0 < s * (e * f + c * (s + e - 1)) := mul_pos hs0 (add_pos (mul_pos he hf) (mul_pos hc hse))
    fin_cases i <;> simp [lamT1] <;> first | exact p1.le | exact p2.le | exact p3.le | linarith
  · simp [lamT1]
  · rw [mOf_t1]
    have hb2 : 0 < b ^ 2 := by positivity
    have hc2 : 0 < c ^ 2 := by positivity
    have ha2 : 0 ≤ (a - 1) ^ 2 := sq_nonneg _
    have h0 : -muT1 e f s * (a - 1) ^ 2 ≤ 0 := by nlinarith only [hmu]
    have h1 : -muT1 e f s * b ^ 2 < 0 := by nlinarith only [hmu, hb2]
    have h2 : -muT1 e f s * c ^ 2 < 0 := by nlinarith only [hmu, hc2]
    simp only [ObDualOK, PairOK, cfG, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨by linarith only [h0, h1, h2], by linarith only [h0, h1, h2], by linarith only [h0, h1, h2], Or.inr (Or.inl (by linarith only [h0, h1, h2])),
      Or.inr (le_of_eq (by ring)), Or.inr (le_of_eq (by ring)), Or.inr (le_of_eq (by ring))⟩

/-- Frame form at `t = 1`. -/
theorem cert9_of_t_eq_one {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (ht : t = 1)
    (hs1 : 1 < s) (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0) :
    ∃ lam, CertOK9 (shY Y) lam := by
  obtain ⟨e30, e31, e32⟩ := OffBandT2Rows.x3coordsS H
  subst ht
  have eg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det =
      Y 4 1 * (Y 3 0 + Y 3 2) - (Y 4 0 + Y 4 2 - 1) * (Y 3 1 - 1) := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6]
    simp; ring
  have hX : 0 ≤ Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) := by
    rw [eg, e30, e31, e32] at hg
    simp only [Xf]; linarith only [hg]
  have hsh : shY Y = shT1 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s := by
    simp only [shY, shT1, Sh.mk.injEq, e30, e31, e32, and_true]
    exact ⟨by ring, by ring, by ring⟩
  rw [hsh]
  exact ⟨_, certOK9_t1 _ _ _ _ _ _ s hs1 H.p41 H.p42 H.p51 H.p52 hX⟩

example : ∃ lam, CertOK9 (shT1 1 1 1 (1/4) 2 (1/2) 2) lam :=
  ⟨_, certOK9_t1 _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [Xf])⟩

end Minimality.OffBandT2T1
