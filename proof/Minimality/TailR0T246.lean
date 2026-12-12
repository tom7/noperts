module

public import Minimality.ResidueRT246
public import Minimality.TailR0Rows

@[expose] public section

namespace Minimality.TailR0T246

theorem wv_cone {G00 G01 G02 G12 G22 m0 m1 m2 s0 s2 p q r : ℝ}
    (e0 : G00*m0 + G01*m1 + G02*m2 = s0) (e2 : G02*m0 + G12*m1 + G22*m2 = s2)
    (hk : G02 ≤ 0) (hl : G12 ≤ 0) (hp : 0 < p) (hr : r ≤ 1) (hQ : 0 ≤ q+r-1)
    (hm0 : 0 < m0) (hm1 : 0 ≤ m1) (hm2 : 0 < m2)
    (hcell : p*(m1+m2) ≤ (q+r-1)*m0)
    (hW : 0 ≤ G00*p + G01*q + G02*(r-1))
    (hV : 0 ≤ G00*p + G02*(q+r-1) - (G02*p + G22*(q+r-1))) :
    (q+r-1)*(q*m0 - p*m1)*s2 ≤ p*q*m2*s0 := by
  set Q := q+r-1 with hQdef
  set cc := Q*m0 - p*(m1+m2) with hcc
  set X1 := p*m2 + (1-r)*m0 with hX1
  have hcc0 : 0 ≤ cc := by rw [hcc]; linarith
  have hX1p : 0 < X1 := by rw [hX1]; nlinarith
  have hX : 0 ≤ X1 + cc := by linarith
  have hK : -(X1*p*m1*m0 + cc*(m0+m2)*(X1+p*m1+cc)) ≤ 0 := by
    have : 0 ≤ X1*p*m1*m0 + cc*(m0+m2)*(X1+p*m1+cc) := by positivity
    linarith
  have hL : -((X1+cc)*Q*m0*m1) ≤ 0 := by
    have : 0 ≤ (X1+cc)*Q*m0*m1 := by positivity
    linarith
  have id : p*m0*m1*m2*(G00*p + G01*q + G02*(r-1))
      + (X1+cc)*m0*m2*(G00*p + G02*(q+r-1) - (G02*p + G22*(q+r-1)))
      = (-G02)*(-(X1*p*m1*m0 + cc*(m0+m2)*(X1+p*m1+cc)))
        + (-G12)*(-((X1+cc)*Q*m0*m1))
        + m0*(p*q*m2*s0 - Q*(X1+cc)*s2) := by
    rw [← e0, ← e2]; simp only [hcc, hX1, hQdef]; ring
  have hQ' : 0 ≤ Q := hQ
  have h1 : 0 ≤ p*m0*m1*m2*(G00*p + G01*q + G02*(r-1)) :=
    mul_nonneg (by positivity) hW
  have h2 : 0 ≤ (X1+cc)*m0*m2*(G00*p + G02*(q+r-1) - (G02*p + G22*(q+r-1))) :=
    mul_nonneg (by positivity) hV
  have h3 : (-G02)*(-(X1*p*m1*m0 + cc*(m0+m2)*(X1+p*m1+cc))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hK
  have h4 : (-G12)*(-((X1+cc)*Q*m0*m1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hL
  have h5 : 0 ≤ m0*(p*q*m2*s0 - Q*(X1+cc)*s2) := by linarith
  have h6 : 0 ≤ p*q*m2*s0 - Q*(X1+cc)*s2 := nonneg_of_mul_nonneg_right h5 hm0
  have hxc : X1 + cc = q*m0 - p*m1 := by rw [hcc, hX1, hQdef]; ring
  rw [hxc] at h6
  nlinarith [h6]

theorem wv_t246_false {G00 G01 G02 G12 G22 m0 m1 m2 s a b c p q r : ℝ}
    (e0 : G00*m0 + G01*m1 + G02*m2 = -(s*(b+c-1)))
    (e2 : G02*m0 + G12*m1 + G22*m2 = s*a)
    (hk : G02 ≤ 0) (hl : G12 ≤ 0) (hp : 0 < p) (hr : r < 1) (hQ : 0 ≤ q+r-1)
    (hm0 : 0 < m0) (hm1 : 0 ≤ m1) (hm2 : 0 < m2)
    (hcell : p*(m1+m2) ≤ (q+r-1)*m0)
    (hW : 0 ≤ G00*p + G01*q + G02*(r-1))
    (hV : 0 ≤ G00*p + G02*(q+r-1) - (G02*p + G22*(q+r-1)))
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) (hac : 1 ≤ a + c) : False := by
  have h := wv_cone e0 e2 hk hl hp hr.le hQ hm0 hm1 hm2 hcell hW hV
  have hcc : 0 ≤ (q+r-1)*m0 - p*(m1+m2) := by linarith
  have hT : 0 < p*q*(a+b+c-1)*m2 + a*p*(1-r)*m1 + a*q*((q+r-1)*m0 - p*(m1+m2)) := by
    have h1 : 0 < p*q*(a+b+c-1)*m2 := by
      have : 0 < a+b+c-1 := by linarith
      positivity
    have h2 : 0 ≤ a*p*(1-r)*m1 := by
      have : 0 < 1 - r := by linarith
      positivity
    have h3 : 0 ≤ a*q*((q+r-1)*m0 - p*(m1+m2)) := mul_nonneg (by positivity) hcc
    linarith
  have : s*(p*q*(a+b+c-1)*m2 + a*p*(1-r)*m1 + a*q*((q+r-1)*m0 - p*(m1+m2))) ≤ 0 := by
    nlinarith [h]
  nlinarith [mul_pos hs hT]

/-- Satisfying instance of the hypotheses of `wv_cone` (G = 0 pattern with G00 = 1). -/
example : ∃ (G00 G01 G02 G12 G22 m0 m1 m2 s0 s2 p q r : ℝ),
    G00*m0 + G01*m1 + G02*m2 = s0 ∧ G02*m0 + G12*m1 + G22*m2 = s2 ∧ G02 ≤ 0 ∧ G12 ≤ 0 ∧
    0 < p ∧ r ≤ 1 ∧ 0 ≤ q+r-1 ∧ 0 < m0 ∧ 0 ≤ m1 ∧ 0 < m2 ∧
    p*(m1+m2) ≤ (q+r-1)*m0 ∧ 0 ≤ G00*p + G01*q + G02*(r-1) ∧
    0 ≤ G00*p + G02*(q+r-1) - (G02*p + G22*(q+r-1)) ∧
    (q+r-1)*(q*m0 - p*m1)*s2 ≤ p*q*m2*s0 :=
  ⟨1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end Minimality.TailR0T246
