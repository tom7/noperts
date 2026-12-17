module

public import Mathlib

@[expose] public section

namespace Minimality.Mu126O3

/-- Step 1: under the negated goal, `o3 h01 < G00` or `o3 h02 < G00`. -/
theorem mu_step1 {G00 G11 G22 h01 h02 h12 o3 : ℝ}
    (hG00 : 0 < G00) (hG11 : 0 < G11) (hG22 : 0 < G22)
    (h01n : 0 ≤ h01) (h02n : 0 ≤ h02) (h12n : 0 ≤ h12) (ho3 : 0 < o3)
    (hdet : 0 < G00 * (G11 * G22 - h12 ^ 2) - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2))
    (hneg : o3 * (G11 * G22 - h12 ^ 2) < (G22 + h12) * h01 + (G11 + h12) * h02) :
    o3 * h01 < G00 ∨ o3 * h02 < G00 := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  have e1 : G00 * G22 * h01 ≤ (o3 * h01) * G22 * h01 := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 c1) hG22.le) h01n
    nlinarith
  have e2 : G00 * h12 * h01 ≤ (o3 * h02) * h12 * h01 := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 c2) h12n) h01n
    nlinarith
  have e3 : G00 * G11 * h02 ≤ (o3 * h02) * G11 * h02 := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 c2) hG11.le) h02n
    nlinarith
  have e4 : G00 * h12 * h02 ≤ (o3 * h01) * h12 * h02 := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.2 c1) h12n) h02n
    nlinarith
  have hA : G00 * ((G22 + h12) * h01 + (G11 + h12) * h02)
      ≤ o3 * (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2) := by nlinarith
  have hB : o3 * (G00 * (G11 * G22 - h12 ^ 2)) < G00 * ((G22 + h12) * h01 + (G11 + h12) * h02) := by
    have := mul_lt_mul_of_pos_left hneg hG00
    nlinarith
  have : o3 * (G00 * (G11 * G22 - h12 ^ 2)) < o3 * (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2) :=
    lt_of_lt_of_le hB hA
  have := lt_of_mul_lt_mul_left this ho3.le
  linarith

/-- The polynomial identity of Step 2. -/
theorem step2_identity (o3 G00 G22 h01 h02 h12 : ℝ) :
    o3 * (((G22 + h12) * h01 + h12 * (h02 + o3 * h12)) * (G00 * G22 - h02 ^ 2)
        - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G00 * h12 ^ 2) * (o3 * G22 - h02))
      = -(G22 * h01 + h12 * h02) *
        ((o3 * h01 - G00) * (o3 * G22 + (o3 - 1) * h02 - G00)
          + (G00 - o3 * h02) * (o3 * h01 - G00 - h02 - o3 * h12)) := by
  ring

/-- Step 2, one side (uses hole4, `o3 h02 < G00`, the minor `G00 G22 - h02^2`, and det). -/
theorem step2_side {G00 G11 G22 h01 h02 h12 o3 : ℝ}
    (hG00 : 0 < G00) (hG22 : 0 < G22)
    (h01n : 0 ≤ h01) (h02n : 0 ≤ h02) (h12n : 0 ≤ h12) (ho3 : 0 < o3)
    (hB : 0 < G00 * G22 - h02 ^ 2)
    (hdet : 0 < G00 * (G11 * G22 - h12 ^ 2) - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2))
    (hneg : o3 * (G11 * G22 - h12 ^ 2) < (G22 + h12) * h01 + (G11 + h12) * h02)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hlt : o3 * h02 < G00) :
    o3 * h01 - G00 - h02 - o3 * h12 ≤ 0 := by
  by_contra hp
  push Not at hp
  have hg : 0 < o3 * h01 - G00 := by nlinarith [mul_nonneg ho3.le h12n]
  have hA : 0 < o3 * G22 - h02 := by nlinarith
  have hh01 : 0 < h01 := by
    by_contra h; push Not at h
    have : h01 = 0 := le_antisymm h h01n
    subst this; nlinarith
  have hpos : 0 < G22 * h01 + h12 * h02 := by nlinarith [mul_nonneg h12n h02n, mul_pos hG22 hh01]
  have x1 : (o3 * G22 - h02) * G11 < (G22 + h12) * h01 + h12 * (h02 + o3 * h12) := by nlinarith
  have x2 : G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G00 * h12 ^ 2 < (G00 * G22 - h02 ^ 2) * G11 := by
    nlinarith
  have d1 := mul_lt_mul_of_pos_right x1 hB
  have d2 := mul_lt_mul_of_pos_right x2 hA
  have hD : 0 < ((G22 + h12) * h01 + h12 * (h02 + o3 * h12)) * (G00 * G22 - h02 ^ 2)
        - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G00 * h12 ^ 2) * (o3 * G22 - h02) := by
    nlinarith
  have hl := mul_pos ho3 hD
  rw [step2_identity] at hl
  have t1 := mul_nonneg hg.le hole4
  have t1' : 0 ≤ (o3 * h01 - G00) * (o3 * G22 + (o3 - 1) * h02 - G00) := by nlinarith
  have t2 := mul_pos (sub_pos.2 hlt) hp
  have : 0 < (G22 * h01 + h12 * h02) *
        ((o3 * h01 - G00) * (o3 * G22 + (o3 - 1) * h02 - G00)
          + (G00 - o3 * h02) * (o3 * h01 - G00 - h02 - o3 * h12)) :=
    mul_pos hpos (by linarith)
  linarith

/-- Jacobi identity giving the other minor from `G00 G22 - h02^2 > 0` and `det > 0`. -/
theorem minor01 {G00 G11 G22 h01 h02 h12 : ℝ}
    (hG00 : 0 < G00) (hB : 0 < G00 * G22 - h02 ^ 2)
    (hdet : 0 < G00 * (G11 * G22 - h12 ^ 2) - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2)) :
    0 < G00 * G11 - h01 ^ 2 := by
  have id : (G00 * G22 - h02 ^ 2) * (G00 * G11 - h01 ^ 2) - (G00 * h12 + h01 * h02) ^ 2
      = G00 * (G00 * (G11 * G22 - h12 ^ 2) - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2)) := by
    ring
  have h1 : 0 < (G00 * G22 - h02 ^ 2) * (G00 * G11 - h01 ^ 2) := by
    have := mul_pos hG00 hdet
    nlinarith [sq_nonneg (G00 * h12 + h01 * h02)]
  exact pos_of_mul_pos_right h1 hB.le |> fun h => by
    by_contra hn; push Not at hn; nlinarith [mul_nonneg hB.le (neg_nonneg.2 hn)]

/-- Identities of Step 3. -/
theorem hole1_identity (G00 G11 h01 h02 h12 o3 a b o4 c : ℝ) (hc : c = b * o4 + (1 - a)) :
    (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12
      = b * (o3 * G11 - h01 - o4 * (h02 + o3 * h12))
        + (1 - a) * (o3 * h01 - G00 - h02 - o3 * h12) := by
  subst hc; ring

theorem hole5_identity (G00 G22 h01 h02 h12 o3 d f o5 e : ℝ) (he : e = f * o5 + (1 - d)) :
    (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12
      = f * (o3 * G22 - h02 - o5 * (h01 + o3 * h12))
        + (1 - d) * (o3 * h02 - G00 - h01 - o3 * h12) := by
  subst he; ring

theorem mu126_le_o3 {G00 G11 G22 h01 h02 h12 o3 o4 o5 a b c d e f : ℝ}
    (h01n : 0 ≤ h01) (h02n : 0 ≤ h02) (h12n : 0 ≤ h12)
    (hG00 : 0 < G00) (hG11 : 0 < G11) (hG22 : 0 < G22)
    (hB : 0 < G00 * G22 - h02 ^ 2)
    (hdet : 0 < G00 * (G11 * G22 - h12 ^ 2) - (G22 * h01 ^ 2 + 2 * h12 * h01 * h02 + G11 * h02 ^ 2))
    (ho3 : 0 < o3) (ho4 : 0 < o4) (ho5 : 0 < o5) (ho45 : 1 < o4 * o5)
    (hb : 0 < b) (hf : 0 < f) (ha : a ≤ 1) (hd : d ≤ 1)
    (hc : c = b * o4 + (1 - a)) (he : e = f * o5 + (1 - d))
    (hole0 : 0 ≤ -G00 + o3 * G11 + (o3 - 1) * h01)
    (hole1 : 0 ≤ (a - 1) * G00 + b * o3 * G11 + ((1 - a) * o3 - b) * h01 - c * h02 - c * o3 * h12)
    (hole4 : 0 ≤ -G00 + o3 * G22 + (o3 - 1) * h02)
    (hole5 : 0 ≤ (d - 1) * G00 + f * o3 * G22 - e * h01 - ((d - 1) * o3 + f) * h02 - e * o3 * h12) :
    (G22 + h12) * h01 + (G11 + h12) * h02 ≤ o3 * (G11 * G22 - h12 ^ 2) := by
  by_contra hneg
  push Not at hneg
  have s1 := mu_step1 hG00 hG11 hG22 h01n h02n h12n ho3 hdet hneg
  have hB' := minor01 hG00 hB hdet
  have s2a : o3 * h01 - G00 - h02 - o3 * h12 ≤ 0 := by
    rcases s1 with h | h
    · -- o3 h01 < G00 : trivially nonpositive
      nlinarith [mul_nonneg ho3.le h12n]
    · exact step2_side hG00 hG22 h01n h02n h12n ho3 hB hdet hneg hole4 h
  have s2b : o3 * h02 - G00 - h01 - o3 * h12 ≤ 0 := by
    rcases s1 with h | h
    · refine step2_side (G11 := G22) (G22 := G11) (h01 := h02) (h02 := h01) hG00 hG11 h02n h01n h12n ho3
        (by linarith) (by nlinarith) (by nlinarith) hole0 h
    · nlinarith [mul_nonneg ho3.le h12n]
  rw [hole1_identity _ _ _ _ _ _ _ _ _ _ hc] at hole1
  rw [hole5_identity _ _ _ _ _ _ _ _ _ _ he] at hole5
  have k1 : o4 * (h02 + o3 * h12) ≤ o3 * G11 - h01 := by
    have : 0 ≤ (1 - a) * (-(o3 * h01 - G00 - h02 - o3 * h12)) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ b * (o3 * G11 - h01 - o4 * (h02 + o3 * h12)) := by nlinarith
    have := nonneg_of_mul_nonneg_right this hb
    linarith
  have k2 : o5 * (h01 + o3 * h12) ≤ o3 * G22 - h02 := by
    have : 0 ≤ (1 - d) * (-(o3 * h02 - G00 - h01 - o3 * h12)) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ f * (o3 * G22 - h02 - o5 * (h01 + o3 * h12)) := by nlinarith
    have := nonneg_of_mul_nonneg_right this hf
    linarith
  have oh := mul_nonneg ho3.le h12n
  have p1 : 0 ≤ h02 + o3 * h12 := by linarith
  have p2 : 0 ≤ h01 + o3 * h12 := by linarith
  have hc0 : 0 ≤ o5 * (h01 + o3 * h12) := mul_nonneg ho5.le p2
  have hb0 : 0 ≤ o3 * G11 - h01 := le_trans (mul_nonneg ho4.le p1) k1
  have m := mul_le_mul k1 k2 hc0 hb0
  have m2 : (h02 + o3 * h12) * (h01 + o3 * h12) ≤ o4 * (h02 + o3 * h12) * (o5 * (h01 + o3 * h12)) := by
    have := mul_le_mul_of_nonneg_right ho45.le (mul_nonneg p1 p2)
    calc _ = 1 * ((h02 + o3 * h12) * (h01 + o3 * h12)) := by ring
      _ ≤ _ := by simpa [mul_assoc, mul_left_comm, mul_comm] using this
  have key : o3 * ((G22 + h12) * h01 + (G11 + h12) * h02) ≤ o3 * (o3 * (G11 * G22 - h12 ^ 2)) := by
    linarith [m, m2]
  have := le_of_mul_le_mul_left key ho3
  linarith

end Minimality.Mu126O3
