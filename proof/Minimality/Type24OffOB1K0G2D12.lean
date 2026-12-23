module

public import MathlibSubset
public import Minimality.Type24OffOB1K0G2Psi
public import Minimality.Type24OffOB1K0PR
public import Minimality.Type24ViewCell

/-!
# Type24OffOB1K0G2D12

K0 regime G2 CLOSED: k0asm_G2 (G2 disjunct of K0AsmRest -> LexAny).  Tree: G26 < 0 or D < 0 -> lexAny_of_P_D1; else the view D12 = (x1 - x2, x0 - x1, x3 - x0) (a13_D12 via lexAny_of_cells: rim 0 1 6 3 5, facts f3, f8, z3 < z5, z6 < z1, z1 < z0).  Replaces the false k0g2_h53 / a131_D20 leaf.  g < 1 is NOT true in G2 (witness /mnt/nopert-data/scratch/k0g2g/witness_g_gt_1.txt); E3 > 0 split g < 1 / g >= 1.  TODO lint: k0asm_G2 keeps _hs _h5 _hcell for its old signature.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell

namespace Minimality.T24.K0G2R

/-- S3 > 0 from Dd > 0 (E1), L, 0 < p < a, t b >= 1.  No parameter case split: m (a+b+g-1) q < b s p, then linear in p. -/
private theorem k0g2g_S3 (p q r b g s t m : ℝ) (hm : m = s + t - 1) (hb : 0 < b) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t) (hp : 0 < p)
    (htb : 1 ≤ t * b) (hmb : 1 ≤ m * b) (hpm : p < m * b)
    (E1 : q * (m * b + g - 1) + b * (1 - p - r) < 0)
    (L : (t - 1) * p + m * q + m * r - m < 0) :
    0 < m * b * (t - 1) * (b - q) - (1 - b) * (m * b - p) := by
  have hm0 : 0 < m := by rw [hm]; linarith
  have ha : 0 < m * b := mul_pos hm0 hb
  have hDn : 0 < m * b + b + g - 1 := by linarith only [hb, hg, hmb]
  have hT1 : 0 < b * s * p - m * (m * b + b + g - 1) * q := by
    have : b * s * p - m * (m * b + b + g - 1) * q = -(m * (q * (m * b + g - 1) + b * (1 - p - r))) - b * ((t - 1) * p + m * q + m * r - m) := by
      subst hm; ring
    rw [this]; linarith only [mul_neg_of_pos_of_neg hm0 E1, mul_neg_of_pos_of_neg hb L, hm0, E1, hb, L]
  have hρ : 0 < m * b * b * (t - 1) * m * (t * b + g - 1) := by
    have : 0 < t * b + g - 1 := by linarith only [hg, htb]
    have : 0 < t - 1 := by linarith
    positivity
  have hc0 : 0 ≤ m * b * (b * t - 1) * m * (m * b + b + g - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le (by linarith)) hm0.le) hDn.le
  have h1 : 0 < m * (m * b + b + g - 1) * ((m * b) * (t - 1) * (b - q) - (1 - b) * (m * b - p))
      - (p * ((1 - b) * m * (m * b + b + g - 1) - m * b * (t - 1) * b * s) + m * b * (b * t - 1) * m * (m * b + b + g - 1)) := by
    have e : m * (m * b + b + g - 1) * ((m * b) * (t - 1) * (b - q) - (1 - b) * (m * b - p))
      - (p * ((1 - b) * m * (m * b + b + g - 1) - m * b * (t - 1) * b * s) + m * b * (b * t - 1) * m * (m * b + b + g - 1))
      = m * b * (t - 1) * (b * s * p - m * (m * b + b + g - 1) * q) := by subst hm; ring
    rw [e]; exact mul_pos (mul_pos ha (by linarith)) hT1
  have h2 : m * b * (p * ((1 - b) * m * (m * b + b + g - 1) - m * b * (t - 1) * b * s) + m * b * (b * t - 1) * m * (m * b + b + g - 1))
      = p * (m * b * b * (t - 1) * m * (t * b + g - 1)) + (m * b - p) * (m * b * (b * t - 1) * m * (m * b + b + g - 1)) := by
    subst hm; ring
  have h3 : 0 < m * (m * b + b + g - 1) * ((m * b) * (t - 1) * (b - q) - (1 - b) * (m * b - p)) := by
    by_contra hn; push Not at hn
    have hR : 0 < p * ((1 - b) * m * (m * b + b + g - 1) - m * b * (t - 1) * b * s) + m * b * (b * t - 1) * m * (m * b + b + g - 1) := by
      by_contra hn2; push Not at hn2
      have := mul_nonneg ha.le (neg_nonneg.2 hn2)
      nlinarith only [mul_pos hp (mul_pos hρ ha), mul_nonneg (sub_nonneg.2 hpm.le) hc0, h2, this,
        hpm, hc0, hp, hρ]
    linarith
  have hmm : 0 < m * (m * b + b + g - 1) := mul_pos hm0 hDn
  exact pos_of_mul_pos_right h3 hmm.le

/-- U3: z3 < z5, i.e. m A (a - p) < (t - 1) B (b - q), from D >= 0 and hM (a4 > 1 is derived), no g < 1. -/
private theorem k0g2g_U3 (A B C p q r b g s t m a4 : ℝ) (hm : m = s + t - 1)
    (hA : 0 < A) (hB : 0 < B) (hb : 0 < b) (hg : 0 < g) (hs1 : 1 < s) (ht1 : 1 < t)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hr1 : r < 1) (hrg : r < g) (hqb : q < b)
    (htb : 1 ≤ t * b) (hmb : 1 ≤ m * b) (hpm : p < m * b)
    (E1 : q * (m * b + g - 1) + b * (1 - p - r) < 0)
    (L : (t - 1) * p + m * q + m * r - m < 0) (C15 : 0 < p + r - 1 - (s - 1) * q)
    (ha4 : a4 * (b * (p + r - 1) - q * (m * b + g - 1)) = b * p - m * b * q) (h4 : 1 ≤ a4)
    (hM : 1 < a4 → C * g * (1 - 1 / a4) ≤ A * (m * b))
    (hD : A * (m * b) * p ≤ B * (1 - b) * q + C * g * (1 - r)) :
    m * A * (m * b - p) < (t - 1) * B * (b - q) := by
  have hm0 : 0 < m := by rw [hm]; linarith
  have hDd : 0 < b * (p + r - 1) - q * (m * b + g - 1) := by linarith
  have hN5 : 0 < b * p - m * b * q := by rw [← ha4]; exact mul_pos (by linarith) hDd
  have hS3 := k0g2g_S3 p q r b g s t m hm hb hg hs1 ht1 hp htb hmb hpm E1 L
  have hK1 : 0 < m * b * (1 - r) - p * (1 - g) := by
    by_cases hg1 : g < 1
    · linarith only [mul_pos (sub_pos.2 hg1) (sub_pos.2 hpm), mul_pos (mul_pos hm0 hb) (sub_pos.2 hrg), hg1, hpm, hm0, hb, hrg]
    · push Not at hg1
      linarith only [mul_pos (mul_pos hm0 hb) (sub_pos.2 hr1), mul_nonneg hp.le (sub_nonneg.2 hg1),
        hm0, hb, hr1, hp, hg1]
  have hpr : 0 < p + r - 1 := by nlinarith only [C15, hs1, hq]
  have hU : 0 < b * (1 - r) - q * (1 - g) := by
    have key : (b * (1 - r) - q * (1 - g)) * (p + r - 1) =
        (1 - r) * (b * (p + r - 1) - q * (m * b + g - 1)) + q * (m * b * (1 - r) - p * (1 - g)) := by ring
    have : 0 < (b * (1 - r) - q * (1 - g)) * (p + r - 1) := by
      rw [key]; exact add_pos (mul_pos (sub_pos.2 hr1) hDd) (mul_pos hq hK1)
    exact pos_of_mul_pos_left this hpr.le
  have ha41 : 1 < a4 := by
    by_contra hn; push Not at hn
    have : a4 = 1 := le_antisymm hn h4
    subst this
    linarith only [hU, ha4]
  have hM1 := hM ha41
  have ha40 : 0 < a4 := by linarith
  have hCg : C * g * (b * (1 - r) - q * (1 - g)) ≤ A * (m * b) * (b * p - m * b * q) := by
    have e1 : 1 - 1 / a4 = (a4 - 1) / a4 := by field_simp
    rw [e1, ← mul_div_assoc, div_le_iff₀ ha40] at hM1
    have := mul_le_mul_of_nonneg_right hM1 hDd.le
    have e2 : (a4 - 1) * (b * (p + r - 1) - q * (m * b + g - 1)) = b * (1 - r) - q * (1 - g) := by
      linear_combination ha4
    calc C * g * (b * (1 - r) - q * (1 - g)) = C * g * ((a4 - 1) * (b * (p + r - 1) - q * (m * b + g - 1))) := by rw [e2]
      _ = C * g * (a4 - 1) * (b * (p + r - 1) - q * (m * b + g - 1)) := by ring
      _ ≤ A * (m * b) * a4 * (b * (p + r - 1) - q * (m * b + g - 1)) := this
      _ = A * (m * b) * (b * p - m * b * q) := by rw [mul_assoc, ha4]
  have hL : A * (m * b) * (m * b * (1 - r) - p * (1 - g)) ≤ B * (1 - b) * (b * (1 - r) - q * (1 - g)) := by
    have h1 := mul_le_mul_of_nonneg_right hD hU.le
    have h2 := mul_le_mul_of_nonneg_right hCg (sub_pos.2 hr1).le
    have key : q * (A * (m * b) * (m * b * (1 - r) - p * (1 - g))) ≤ q * (B * (1 - b) * (b * (1 - r) - q * (1 - g))) := by
      linarith only [h1, h2]
    exact le_of_mul_le_mul_left key hq
  have hb1 : 0 < 1 - b := by
    by_contra hn; push Not at hn
    have : B * (1 - b) * (b * (1 - r) - q * (1 - g)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hB.le hn) hU.le
    have : 0 < A * (m * b) * (m * b * (1 - r) - p * (1 - g)) := mul_pos (mul_pos hA (mul_pos hm0 hb)) hK1
    linarith
  have hE3 : 0 < b * (t - 1) * (b - q) * (m * b * (1 - r) - p * (1 - g)) - (m * b - p) * (1 - b) * (b * (1 - r) - q * (1 - g)) := by
    by_cases hg1 : g < 1
    · have e : b * (t - 1) * (b - q) * (m * b * (1 - r) - p * (1 - g)) - (m * b - p) * (1 - b) * (b * (1 - r) - q * (1 - g)) =
          (b * t - 1) * (1 - g) * (m * b - p) * (b - q) + b * (g - r) * (m * b * (t - 1) * (b - q) - (1 - b) * (m * b - p)) := by ring
      rw [e]
      have h1 : 0 ≤ (b * t - 1) * (1 - g) * (m * b - p) * (b - q) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [htb, hg1, hpm, hqb]) (by linarith only [htb, hg1, hpm, hqb])) (by linarith only [htb, hg1, hpm, hqb])) (by linarith only [htb, hg1, hpm, hqb])
      have h2 : 0 < b * (g - r) * (m * b * (t - 1) * (b - q) - (1 - b) * (m * b - p)) :=
        mul_pos (mul_pos hb (sub_pos.2 hrg)) hS3
      linarith
    · push Not at hg1
      have e : b * (t - 1) * (b - q) * (m * b * (1 - r) - p * (1 - g)) - (m * b - p) * (1 - b) * (b * (1 - r) - q * (1 - g)) =
          (b * (1 - r) - q * (1 - g)) * (m * b * (t - 1) * (b - q) - (1 - b) * (m * b - p)) + (t - 1) * (b - q) * (g - 1) * (b * p - m * b * q) := by ring
      rw [e]
      have h2 : 0 < (b * (1 - r) - q * (1 - g)) * (m * b * (t - 1) * (b - q) - (1 - b) * (m * b - p)) := mul_pos hU hS3
      have h3 : 0 ≤ (t - 1) * (b - q) * (g - 1) * (b * p - m * b * q) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hN5.le
      linarith
  have hfin : (1 - b) * (b * (1 - r) - q * (1 - g)) * ((t - 1) * B * (b - q) - m * A * (m * b - p)) ≥
      A * m * (b * (t - 1) * (b - q) * (m * b * (1 - r) - p * (1 - g)) - (m * b - p) * (1 - b) * (b * (1 - r) - q * (1 - g))) := by
    have := mul_le_mul_of_nonneg_left hL (mul_nonneg (sub_pos.2 hqb).le (sub_pos.2 ht1).le)
    linarith
  have hpos : 0 < (1 - b) * (b * (1 - r) - q * (1 - g)) := mul_pos hb1 hU
  have h5 : 0 < (1 - b) * (b * (1 - r) - q * (1 - g)) * ((t - 1) * B * (b - q) - m * A * (m * b - p)) := by
    have := mul_pos (mul_pos hA hm0) hE3
    linarith
  have := pos_of_mul_pos_right h5 hpos.le
  linarith

/-- G01 < 0 STRICT (the landed `k0g2r_g2_G01` proof with the strict facts B q (b - q) > 0 kept). -/
private theorem k0g2g_G01s (A B C p q r b g M : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hq : 0 < q) (hr : 0 < r)
    (hM : 0 < M) (hqb : q < b) (hrg : r < g) (hpM : p < M) (hW : A * M ≤ (b + g - 1) * C)
    (hψ : (1 - p) * (M - p) * (b + g - 1) - M * r * (g - r) ≤ 0) :
    A * (1 - p) * (M - p) + B * (-q) * (b - q) + C * (-r) * (g - r) < 0 := by
  have hBt : 0 < B * q * (b - q) := mul_pos (mul_pos hB hq) (sub_pos.2 hqb)
  have hCt : 0 < C * r * (g - r) := mul_pos (mul_pos hC hr) (sub_pos.2 hrg)
  by_cases hp1 : 1 ≤ p
  · have : A * (1 - p) * (M - p) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)) (by linarith)
    linarith only [hBt, hCt, this]
  · push Not at hp1
    have h1 : 0 < (1 - p) * (M - p) := mul_pos (by linarith) (by linarith)
    have h2 : A * M * ((1 - p) * (M - p)) ≤ (b + g - 1) * C * ((1 - p) * (M - p)) :=
      mul_le_mul_of_nonneg_right hW h1.le
    have h3 : M * (A * (1 - p) * (M - p) + B * (-q) * (b - q) + C * (-r) * (g - r)) < 0 := by
      linarith only [mul_le_mul_of_nonneg_left hψ hC.le, mul_pos hM hBt, h2, hψ, hC, hM, hBt]
    by_contra hn; push Not at hn
    linarith only [mul_nonneg hM.le hn, h3, hM, hn]

end Minimality.T24.K0G2R


namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

private theorem k0g2_psi (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    ∀ p r : ℝ, p = ⟪x 1 - x 4, x 0 - x 4⟫ / vmA x → r = ⟪x 1 - x 4, x 6 - x 4⟫ / vmC x →
      (1 - p) * (vmAl x - p) * (vmBe x + vmGa x - 1) - vmAl x * r * (vmGa x - r) ≤ 0 :=
  k0g2d_psi F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM

private theorem k0g2_G01 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 :=
  k0g2_G01_of_psi F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1 hW (k0g2_psi F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM)

/-- G01 < 0 strict: the proof of `k0g2_G01_of_psi` with the strict form of `k0g2r_g2_G01`. -/
private theorem k0g2_G01s (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    ⟪x 0 - x 1, x 2 - x 1⟫ < 0 := by
  obtain ⟨p, q, r, ⟨hpd, -, hrd⟩, hspan, -, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, -, -⟩ :=
    k0g2_lin F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hDK h4 hs1
  have hg := vm_gamma_pos F hc hRA hdec
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  have hal0 : 0 < vmAl x := by linarith
  have hx2' := hx2
  rw [hal] at hx2'
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨-, v2, v0, -⟩ := k0g2_vecs p q r (vmBe x) (vmGa x) hspan hx2'
  rw [v2, v0, k0g2_inner hc hRA hdec]
  have hψ' := k0g2_psi F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM p r hpd hrd
  have hW' : vmA x * vmAl x ≤ (vmBe x + vmGa x - 1) * vmC x := by
    have := hW; unfold wKap7 at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hal0] at this
    linarith
  have := Minimality.T24.K0G2R.k0g2g_G01s (vmA x) (vmB x) (vmC x) p q r (vmBe x) (vmGa x) (vmAl x) hA hB hC hq hr hal0 hqb hrg hpm hW' hψ'
  rw [hal] at this
  linarith

/-- G26 = 0 does not occur in the branch: `k0g2_h16` gives G06 < G26, so G26 = 0 would make G01, G06, G26 all <= 0 (OB1). -/
private theorem k0g2_G26pos (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    0 ≤ ⟪x 2 - x 1, x 6 - x 1⟫ → 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
  intro hG
  rcases hG.lt_or_eq with h | h
  · exact h
  exfalso
  have h16 := k0g2_h16 F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1 hG
  have g01 := k0g2_G01 F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM
  have e : ⟪x 6, x 2 - x 0⟫ - ⟪x 1, x 2 - x 0⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
  exact hO ⟨g01, by linarith, h.symm.le⟩

/-- Facets 3 and 8 of the view D12 (linear: r < g and p < al). -/
private theorem k0g2_fac (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s) :
    F.f 3 (x 2) < F.f 3 (x 1) ∧ F.f 8 (x 2) < F.f 8 (x 1) := by
  obtain ⟨p, q, r, -, -, hf, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, -, -⟩ :=
    k0g2_lin F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  have a3 := hf 3
  have b3 := w_e2 F hc hRA hdec 3
  rw [F.zero 3 0 (by decide), F.zero 3 3 (by decide), F.zero 3 4 (by decide)] at a3 b3
  have a8 := hf 8
  have b8 := w_e2 F hc hRA hdec 8
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at a8 b8
  have n6 := F.neg 3 6 (by decide)
  have n0 := F.neg 8 0 (by decide)
  constructor
  · linarith only [mul_pos (sub_pos.2 hrg) (neg_pos.2 n6), a3, b3, hrg, n6]
  · linarith only [mul_pos (sub_pos.2 hpm) (neg_pos.2 n0), a8, b8, hpm, n0]

/-- z3 < z5 of the view D12 (U3 of the RISK note), from D >= 0 and hM; no g < 1, no hW / hU / hs / hcell needed. -/
private theorem k0g2_U3 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4)
    (ht1 : 1 < t) (hs1 : 1 < s)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    ⟪x 2, x 1 - x 6⟫ ≤ ⟪x 3, x 1 - x 6⟫ → ⟪x 3, x 1 - x 2⟫ < ⟪x 5, x 1 - x 2⟫ := by
  intro hD
  obtain ⟨p, q, r, ⟨hpd, -, hrd⟩, hspan, -, hp, hq, hr, hr1, hrg, hqb, hpm, hY, hZ, C15, -, E1, P3, L⟩ :=
    k0g2d_lin2 F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  obtain ⟨hal1, hbe, hal, htb⟩ := k0g2_al2 F hkJ hc hRA hdec ht0 hDK h4 hs1
  have hg := vm_gamma_pos F hc hRA hdec
  have hx2 : x 2 - x 4 = vmAl x • (x 0 - x 4) + vmBe x • (x 3 - x 4) + vmGa x • (x 6 - x 4) :=
    vm_span F hc hRA hdec (x 2 - x 4)
  rw [hal] at hx2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have ha4 := k0g2d_a4 ht0 hdec p q r (vmBe x) (vmGa x) hspan hx2 hB3 E1
  have hmb : 1 ≤ (s + t - 1) * vmBe x := by rw [← hal]; exact hal1
  have hpm' : p < (s + t - 1) * vmBe x := by rw [← hal]; exact hpm
  have hM' : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * ((s + t - 1) * vmBe x) := by
    intro h; have := hM h; rw [hal] at this; exact this
  -- the metric forms
  have hw : x 1 - x 2 = (p - (s + t - 1) * vmBe x) • (x 0 - x 4) + (q - vmBe x) • (x 3 - x 4) + (r - vmGa x) • (x 6 - x 4) := by
    linear_combination (norm := module) hspan - hx2
  have hy : x 3 - x 2 = (-((s + t - 1) * vmBe x)) • (x 0 - x 4) + (1 - vmBe x) • (x 3 - x 4) + (-vmGa x) • (x 6 - x 4) := by
    linear_combination (norm := module) (-1 : ℝ) • hx2
  have hz : x 1 - x 6 = p • (x 0 - x 4) + q • (x 3 - x 4) + (r - 1) • (x 6 - x 4) := by
    linear_combination (norm := module) hspan
  have h5 := w_t5 hdec
  have hD' : vmA x * ((s + t - 1) * vmBe x) * p ≤ vmB x * (1 - vmBe x) * q + vmC x * vmGa x * (1 - r) := by
    have e : ⟪x 3 - x 2, x 1 - x 6⟫ = vmB x * (1 - vmBe x) * q + vmC x * vmGa x * (1 - r) - vmA x * ((s + t - 1) * vmBe x) * p := by
      rw [hy, hz, k0g2_inner hc hRA hdec]; ring
    have e' : ⟪x 3, x 1 - x 6⟫ - ⟪x 2, x 1 - x 6⟫ = ⟪x 3 - x 2, x 1 - x 6⟫ := by rw [inner_sub_left]
    linarith
  have hU := Minimality.T24.K0G2R.k0g2g_U3 (vmA x) (vmB x) (vmC x) p q r (vmBe x) (vmGa x) s t (s + t - 1) (oblX0 x 4) rfl hA hB hbe hg hs1 ht1
    hp hq hr hr1 hrg hqb htb hmb hpm' E1 L C15 ha4 h4 hM' hD'
  have e : t * (⟪x 5, x 1 - x 2⟫ - ⟪x 3, x 1 - x 2⟫) = ⟪(s + t - 1) • (x 0 - x 4) + (1 - t) • (x 3 - x 4), x 1 - x 2⟫ := by
    rw [← inner_sub_left, ← real_inner_smul_left]
    congr 1
    linear_combination (norm := module) h5
  have e2 : ⟪(s + t - 1) • (x 0 - x 4) + (1 - t) • (x 3 - x 4), x 1 - x 2⟫ =
      (s + t - 1) * (p - (s + t - 1) * vmBe x) * vmA x + (1 - t) * (q - vmBe x) * vmB x := by
    have := k0g2_inner hc hRA hdec (s + t - 1) (1 - t) 0 (p - (s + t - 1) * vmBe x) (q - vmBe x) (r - vmGa x)
    have e0 : (s + t - 1) • (x 0 - x 4) + (1 - t) • (x 3 - x 4) = (s + t - 1) • (x 0 - x 4) + (1 - t) • (x 3 - x 4) + (0 : ℝ) • (x 6 - x 4) := by module
    rw [hw, e0, this]; ring
  have : 0 < t * (⟪x 5, x 1 - x 2⟫ - ⟪x 3, x 1 - x 2⟫) := by
    rw [e, e2]; linarith only [hU]
  have := pos_of_mul_pos_right this ht0.le
  linarith


def d12L : Fin 3 → Lev := ![.pair 1 2, .pair 0 1, .pair 3 0]

/-- The view D12 = (x 1 - x 2, x 0 - x 1, x 3 - x 0): facets up {1, 3, 4, 8}, down {0, 2, 5, 6, 7}, rim 0 1 6 3 5 (computed by
`lexAny_of_cells`).  `cellsMin`: facet 4 and the rim fact z5 < z6 are not needed. -/
private theorem a13_D12 (F : S0xFac 9 s0x_S24 x)
    (f3 : F.f 3 (x 2) < F.f 3 (x 1)) (f8 : F.f 8 (x 2) < F.f 8 (x 1))
    (z35 : ⟪x 3, x 1 - x 2⟫ < ⟪x 5, x 1 - x 2⟫)
    (z61 : ⟪x 6, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫) (z10 : ⟪x 1, x 1 - x 2⟫ < ⟪x 0, x 1 - x 2⟫) :
    Gen.LexAny F := by
  have e : ∀ k : Fin 9, ⟪F.N k, x 1 - x 2⟫ = F.f k (x 1) - F.f k (x 2) := fun k => F.inner_sub k _ _
  refine lexAny_of_cells F d12L 0 [[[(3, 0, .pos)]], [[(8, 0, .pos)]]]
    ⟨?_, ?_⟩ [[(3, 5, 0, .neg)], [(6, 1, 0, .neg)], [(1, 0, 0, .neg)]] ⟨z35, z61, z10⟩ [] trivial [] trivial (by decide)
  · show 0 < ⟪F.N _, x 1 - x 2⟫; rw [e]; linarith
  · show 0 < ⟪F.N _, x 1 - x 2⟫; rw [e]; linarith

theorem k0asm_G2 (F : S0xFac 9 s0x_S24 x) (hO : ¬ H24K.SAT.OB1 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (_hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0)
    (hB1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (hB2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (hB3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (h4 : 1 ≤ oblX0 x 4) (_h5 : 1 ≤ oblX0 x 5)
    (_hcell : ¬ K0Cell64 F t) (ht1 : 1 < t) (hs1 : 1 < s)
    (hW : vmA x ≤ wKap7 x * vmC x) (hU : (s + t - 1) * wKap6 x t * vmA x ≤ (t - 1) * vmC x)
    (hM : 1 < oblX0 x 4 → vmC x * vmGa x * (1 - 1 / oblX0 x 4) ≤ vmA x * vmAl x) :
    Gen.LexAny F := by
  obtain ⟨h2, h3, h6⟩ := k0g2_h236 F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
  have g01 := k0g2_G01 F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM
  by_cases hb : ⟪x 2 - x 1, x 6 - x 1⟫ < 0 ∨ ⟪x 3, x 1 - x 6⟫ < ⟪x 2, x 1 - x 6⟫
  · have hnO : 0 < ⟪x 0 - x 1, x 2 - x 1⟫ ∨ 0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
      by_contra hn
      push Not at hn
      exact hO ⟨hn.1, hn.2.1, hn.2.2⟩
    have hD1a : 0 < ⟪x 0 - x 1, x 6 - x 1⟫ ∨ 0 < ⟪x 2 - x 1, x 6 - x 1⟫ := by
      rcases hnO with h | h | h
      · exact absurd h (not_lt.2 g01)
      · exact Or.inl h
      · exact Or.inr h
    exact lexAny_of_P_D1 F hc hRA hdec h2 h3 h6 hD1a hb
  · push Not at hb
    obtain ⟨hG, hD⟩ := hb
    have hGp := k0g2_G26pos F hO hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM hG
    have g01s := k0g2_G01s F hkJ hc hRA hdec ht0 hst hDK hB1 hB2 hB3 h4 ht1 hs1 hW hU hM
    obtain ⟨f3, f8⟩ := k0g2_fac F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1
    have z35 := k0g2_U3 F hkJ hc hRA hdec ht0 hDK hB1 hB2 hB3 h4 ht1 hs1 hM hD
    have z61 : ⟪x 6, x 1 - x 2⟫ < ⟪x 1, x 1 - x 2⟫ := by
      have e : ⟪x 1, x 1 - x 2⟫ - ⟪x 6, x 1 - x 2⟫ = ⟪x 2 - x 1, x 6 - x 1⟫ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_comm]; ring
      linarith
    have z10 : ⟪x 1, x 1 - x 2⟫ < ⟪x 0, x 1 - x 2⟫ := by
      have e : ⟪x 0, x 1 - x 2⟫ - ⟪x 1, x 1 - x 2⟫ = -⟪x 0 - x 1, x 2 - x 1⟫ := by
        simp only [inner_sub_left, inner_sub_right]; ring
      linarith
    exact a13_D12 F f3 f8 z35 z61 z10

end Minimality.T24.OSpec
