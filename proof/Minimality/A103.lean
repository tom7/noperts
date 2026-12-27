module

public import Minimality.A99b
public import Minimality.A99

@[expose] public section

set_option autoImplicit false

/-!
# A103a: oblique Gram entries vanish on the guard leaf with `p < 1`
`vpos_103`, `i_zero_103`.
-/

namespace Minimality.A103

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ### 1a: `V > 0` -/

theorem vpos_103 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) : F.f 3 (x 1) < F.f 3 (x 6) := by
  have hp := A95.hp3 F
  have hq := yf31_pos F
  have hd := yf50_pos F
  have he := yf51_pos F
  have hf := yf52_pos F
  have hdp := c.dp
  have hfr := f_lt_r c
  have hpq := (Minimality.A11.pq_pr_gt c.hCR c.hq c.hr).1
  have hq1 := c.hq
  have f31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f61 : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have z30 := F.zero 3 0 (by decide)
  have z33 := F.zero 3 3 (by decide)
  have z35 := F.zero 3 5 (by decide)
  have z62 := F.zero 6 2 (by decide)
  have z63 := F.zero 6 3 (by decide)
  have z65 := F.zero 6 5 (by decide)
  have j6 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
  have ex : ∀ (t : Fin 9) (v : Fin 7), F.f t (x v) - F.f t (x 1) =
      Yf x v 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x v 1 * (F.f t (x 2) - F.f t (x 1)) +
        Yf x v 2 * (F.f t (x 6) - F.f t (x 1)) := by
    intro t v
    rw [← nW99, ← a88_xi_eq F v, F.inner_sub]
  have E3 := ex 3 3
  have E5 := ex 3 5
  have G3 := ex 6 3
  have G5 := ex 6 5
  rw [z33, z30] at E3
  rw [z35, z30] at E5
  rw [z63, z62] at G3
  rw [z65, z62] at G5
  -- names
  obtain ⟨p, hpd⟩ : ∃ p, p = Yf x 3 0 := ⟨_, rfl⟩
  obtain ⟨q, hqd⟩ : ∃ q, q = Yf x 3 1 := ⟨_, rfl⟩
  obtain ⟨r, hrd⟩ : ∃ r, r = Yf x 3 2 := ⟨_, rfl⟩
  obtain ⟨d, hdd⟩ : ∃ d, d = Yf x 5 0 := ⟨_, rfl⟩
  obtain ⟨e, hed⟩ : ∃ e, e = Yf x 5 1 := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f, f = Yf x 5 2 := ⟨_, rfl⟩
  rw [← hpd, ← hqd, ← hrd] at E3 G3
  rw [← hdd, ← hed, ← hfd] at E5 G5
  rw [← hpd] at hp hp1 hdp hpq
  rw [← hqd] at hq hpq hq1
  rw [← hdd] at hd hdp
  rw [← hed] at he
  rw [← hfd] at hf hfr
  rw [← hrd] at hfr
  -- abbreviations
  obtain ⟨a, ha⟩ : ∃ a, a = -F.f 3 (x 1) := ⟨_, rfl⟩
  obtain ⟨b3, hb3⟩ : ∃ b3, b3 = F.f 3 (x 2) - F.f 3 (x 1) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c3, c3 = F.f 3 (x 6) - F.f 3 (x 1) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = -F.f 6 (x 1) := ⟨_, rfl⟩
  obtain ⟨al, hal⟩ : ∃ al, al = F.f 6 (x 0) - F.f 6 (x 1) := ⟨_, rfl⟩
  obtain ⟨ga, hga⟩ : ∃ ga, ga = F.f 6 (x 6) - F.f 6 (x 1) := ⟨_, rfl⟩
  rw [← hga] at j6
  have ha0 : 0 < a := by linarith
  have hm0 : 0 < m := by linarith
  have hb3a : b3 < a := by linarith
  have E3' : a = p * a + q * b3 + r * c3 := by
    rw [ha, hb3, hc3]; linarith only [E3]
  have E5' : a = d * a + e * b3 + f * c3 := by
    rw [ha, hb3, hc3]; linarith only [E5]
  have G3' : m = p * al + q * m + r * ga := by
    rw [hm, hal, hga]; linarith only [G3]
  have G5' : m = d * al + e * m + f * ga := by
    rw [hm, hal, hga]; linarith only [G5]
  have hr0 : 0 < r := by linarith
  have key : m * (p * (q - e)) = m * ((d - p) * (1 - q)) - ga * (d * r - p * f) := by
    linear_combination (-d) * G3' + p * G5'
  have hdrpf : 0 ≤ d * r - p * f := by nlinarith only [mul_pos hp hf, mul_pos (sub_pos.2 hdp) hr0, hfr, hp, hdp, hf]
  have h1 : p * (q - e) ≤ (d - p) * (1 - q) := by
    refine le_of_mul_le_mul_left ?_ hm0
    linarith only [key, mul_nonneg j6 hdrpf]
  have h2 : (d - p) * (1 - q) < (d - p) * p :=
    mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 hdp)
  have h3 : q - e < d - p := by
    by_contra h; push Not at h
    linarith only [h1, h2, mul_le_mul_of_nonneg_left h hp.le]
  by_contra hneg
  push Not at hneg
  have hc : c3 ≤ 0 := by linarith
  have hb : 0 < b3 := by
    by_contra h; push Not at h
    linarith only [E3', mul_nonpos_of_nonneg_of_nonpos hq.le h, mul_nonpos_of_nonneg_of_nonpos hr0.le hc,
      mul_pos (sub_pos.2 hp1) ha0]
  have hrel : (d - p) * a = (q - e) * b3 + (r - f) * c3 := by linear_combination E3' - E5'
  have hrf : (r - f) * c3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
  have hdpa : 0 < (d - p) * a := mul_pos (sub_pos.2 hdp) ha0
  rcases le_or_gt 0 (q - e) with h | h
  · linarith only [hrel, hrf, mul_le_mul_of_nonneg_left hb3a.le h, mul_lt_mul_of_pos_right h3 ha0]
  · linarith only [hrel, hrf, hdpa, mul_neg_of_neg_of_pos h hb]

/-! ### 1c: eliminate `i > 0` -/

/-- coordinate vector `w0 A + w1 B + w2 C` -/
noncomputable def V3_103 (x : Fin 7 → ℝ³) (w0 w1 w2 : ℝ) : ℝ³ :=
  w0 • (x 0 - x 1) + w1 • (x 2 - x 1) + w2 • (x 6 - x 1)

private theorem lexlt_of_103 {u v b d1 d2 : ℝ³} (h : LexPos3 ⟪v - u, b⟫ ⟪v - u, d1⟫ ⟪v - u, d2⟫) :
    LexLt3 (⟪u, b⟫, ⟪u, d1⟫, ⟪u, d2⟫) (⟪v, b⟫, ⟪v, d1⟫, ⟪v, d2⟫) := by
  simpa only [LexLt3, inner_sub_left] using h

private theorem lex6_103 {γ α m : ℝ} (hγ : 0 ≤ γ) (hm : 0 < m) :
    LexPos3 (-γ) α m ∨ LexPos3 (-(-γ)) (-α) (-m) := by
  rcases hγ.lt_or_eq with h | h
  · right; left; linarith
  · subst h
    rcases lt_trichotomy α 0 with ha | ha | ha
    · right; right; refine ⟨by simp, Or.inl (by linarith)⟩
    · left; right; exact ⟨by simp, Or.inr ⟨ha, hm⟩⟩
    · left; right; exact ⟨by simp, Or.inl ha⟩

def rim4_103 : ZMod 4 → Fin 7 := ![0, 1, 2, 5]
def rim5_103 : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 5]
theorem rim4_103_inj : Function.Injective rim4_103 := by decide
private theorem rim5_103_inj : Function.Injective rim5_103 := by decide
theorem rim4_103_cyc : S0xCycUD s0x_S24 rim4_103 {0, 2} {1, 3, 4, 5, 6, 7, 8} := by decide +kernel
private theorem rim5_103_cyc : S0xCycUD s0x_S24 rim5_103 {0, 2, 6} {1, 3, 4, 5, 7, 8} := by decide +kernel

noncomputable def Bv (x : Fin 7 → ℝ³) : ℝ³ := V3_103 x 0 0 (-1)
noncomputable def D1v (x : Fin 7 → ℝ³) : ℝ³ := V3_103 x 1 0 0
noncomputable def D2v (x : Fin 7 → ℝ³) : ℝ³ := V3_103 x 0 1 0

private theorem fb_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, Bv x⟫ = -(F.f t (x 6) - F.f t (x 1)) := by
  unfold Bv V3_103; rw [nW99]; ring
private theorem fd1_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, D1v x⟫ = F.f t (x 0) - F.f t (x 1) := by
  unfold D1v V3_103; rw [nW99]; ring
private theorem fd2_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, D2v x⟫ = F.f t (x 2) - F.f t (x 1) := by
  unfold D2v V3_103; rw [nW99]; ring

theorem ipV_103 (x : Fin 7 → ℝ³) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪V3_103 x a0 a1 a2, V3_103 x b0 b1 b2⟫ =
    a0 * b0 * Gm x 0 0 + (a0 * b1 + a1 * b0) * Gm x 0 1 + (a0 * b2 + a2 * b0) * Gm x 0 2 +
      a1 * b1 * Gm x 1 1 + (a1 * b2 + a2 * b1) * Gm x 1 2 + a2 * b2 * Gm x 2 2 := ipc x a0 a1 a2 b0 b1 b2

theorem lp0_103 {a b c : ℝ} (h : 0 < a) : LexPos3 a b c := Or.inl h
theorem lp1_103 {a b c : ℝ} (ha : a = 0) (hb : 0 < b) : LexPos3 a b c := Or.inr ⟨ha, Or.inl hb⟩
private theorem lp2_103 {a b c : ℝ} (ha : a = 0) (hb : b = 0) (hc : 0 < c) : LexPos3 a b c :=
  Or.inr ⟨ha, Or.inr ⟨hb, hc⟩⟩

theorem i_zero_103 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hk : Gm x 1 2 = 0) : Gm x 0 1 = 0 := by
  by_contra hi
  have hV := vpos_103 c hp1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have kj := c.kj
  have g02' : Gm x 0 2 = 0 := by linarith
  have g01n : Gm x 0 1 < 0 := lt_of_le_of_ne g01 hi
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have hL : ¬ Gen.LexAny F := c.hCR.2.1.1.2.2.2.1
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have j6 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
  have z00 := F.zero 0 0 (by decide)
  have z01 := F.zero 0 1 (by decide)
  have z02 := F.zero 0 2 (by decide)
  have n06 := F.neg 0 6 (by decide)
  have z10 := F.zero 1 0 (by decide)
  have z11 := F.zero 1 1 (by decide)
  have z16 := F.zero 1 6 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have z51 := F.zero 5 1 (by decide)
  have z56 := F.zero 5 6 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have z46 := F.zero 4 6 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have z76 := F.zero 7 6 (by decide)
  have n71 := F.neg 7 1 (by decide)
  have z86 := F.zero 8 6 (by decide)
  have n81 := F.neg 8 1 (by decide)
  have z62 := F.zero 6 2 (by decide)
  have n61 := F.neg 6 1 (by decide)
  have U0 : LexPos3 ⟪F.N 0, Bv x⟫ ⟪F.N 0, D1v x⟫ ⟪F.N 0, D2v x⟫ :=
    lp0_103 (by rw [fb_103]; linarith)
  have U2 : LexPos3 ⟪F.N 2, Bv x⟫ ⟪F.N 2, D1v x⟫ ⟪F.N 2, D2v x⟫ :=
    lp0_103 (by rw [fb_103]; linarith)
  have D1 : LexPos3 (-⟪F.N 1, Bv x⟫) (-⟪F.N 1, D1v x⟫) (-⟪F.N 1, D2v x⟫) :=
    lp2_103 (by rw [fb_103]; linarith only [z11, z16, z10, n12]) (by rw [fd1_103]; linarith only [z11, z16, z10, n12]) (by rw [fd2_103]; linarith only [z11, z16, z10, n12])
  have D3 : LexPos3 (-⟪F.N 3, Bv x⟫) (-⟪F.N 3, D1v x⟫) (-⟪F.N 3, D2v x⟫) :=
    lp0_103 (by rw [fb_103]; linarith)
  have D4 : LexPos3 (-⟪F.N 4, Bv x⟫) (-⟪F.N 4, D1v x⟫) (-⟪F.N 4, D2v x⟫) :=
    lp0_103 (by rw [fb_103]; linarith)
  have D5 : LexPos3 (-⟪F.N 5, Bv x⟫) (-⟪F.N 5, D1v x⟫) (-⟪F.N 5, D2v x⟫) :=
    lp1_103 (by rw [fb_103]; linarith) (by rw [fd1_103]; linarith)
  have D7 : LexPos3 (-⟪F.N 7, Bv x⟫) (-⟪F.N 7, D1v x⟫) (-⟪F.N 7, D2v x⟫) :=
    lp0_103 (by rw [fb_103]; linarith)
  have D8 : LexPos3 (-⟪F.N 8, Bv x⟫) (-⟪F.N 8, D1v x⟫) (-⟪F.N 8, D2v x⟫) :=
    lp0_103 (by rw [fb_103]; linarith)
  have h6 : LexPos3 ⟪F.N 6, Bv x⟫ ⟪F.N 6, D1v x⟫ ⟪F.N 6, D2v x⟫ ∨
      LexPos3 (-⟪F.N 6, Bv x⟫) (-⟪F.N 6, D1v x⟫) (-⟪F.N 6, D2v x⟫) := by
    rw [fb_103, fd1_103, fd2_103]
    exact lex6_103 (γ := F.f 6 (x 6) - F.f 6 (x 1)) (α := F.f 6 (x 0) - F.f 6 (x 1))
      (m := F.f 6 (x 2) - F.f 6 (x 1)) j6 (by linarith)
  -- depth comparisons
  have e01 : x 0 - x 1 = V3_103 x 1 0 0 := by unfold V3_103; module
  have e12 : x 1 - x 2 = V3_103 x 0 (-1) 0 := by unfold V3_103; module
  have e23 : x 2 - x 3 = V3_103 x (-Yf x 3 0) (1 - Yf x 3 1) (-Yf x 3 2) := by
    unfold V3_103
    rw [show x 2 - x 3 = (x 2 - x 1) - (x 3 - x 1) by abel, a88_xi_eq F 3]; module
  have d10 : LexPos3 ⟪x 0 - x 1, Bv x⟫ ⟪x 0 - x 1, D1v x⟫ ⟪x 0 - x 1, D2v x⟫ := by
    rw [e01]; unfold Bv D1v D2v; simp only [ipV_103]
    exact lp1_103 (by linarith only [g02, hk, kj, g00]) (by linarith only [g02, hk, kj, g00])
  have d21 : LexPos3 ⟪x 1 - x 2, Bv x⟫ ⟪x 1 - x 2, D1v x⟫ ⟪x 1 - x 2, D2v x⟫ := by
    rw [e12]; unfold Bv D1v D2v; simp only [ipV_103]
    exact lp1_103 (by linarith only [hk, g01n]) (by linarith only [hk, g01n])
  have d32 : LexPos3 ⟪x 2 - x 3, Bv x⟫ ⟪x 2 - x 3, D1v x⟫ ⟪x 2 - x 3, D2v x⟫ := by
    rw [e23]; unfold Bv D1v D2v; simp only [ipV_103]
    rw [g02', hk]
    exact lp0_103 (by linarith only [mul_pos hr0 g22, hr0, g22])
  rcases h6 with hup | hdn
  · apply hL
    refine ⟨5, inferInstance, rim5_103, {0, 2, 6}, {1, 3, 4, 5, 7, 8}, Bv x, D1v x, D2v x,
      by norm_num, rim5_103_inj, rim5_103_cyc, ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact robUniLex_of_cnf _ [[(3, 2)], [(2, 1)], [(1, 0)]]
        ⟨lexlt_of_103 (u := x 3) (v := x 2) d32, lexlt_of_103 (u := x 2) (v := x 1) d21,
          lexlt_of_103 (u := x 1) (v := x 0) d10⟩ (by decide)
  · apply hL
    refine ⟨4, inferInstance, rim4_103, {0, 2}, {1, 3, 4, 5, 6, 7, 8}, Bv x, D1v x, D2v x,
      by norm_num, rim4_103_inj, rim4_103_cyc, ?_, ?_, ?_⟩
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · exact robUniLex_of_cnf _ [[(2, 1)], [(1, 0)]]
        ⟨lexlt_of_103 (u := x 2) (v := x 1) d21, lexlt_of_103 (u := x 1) (v := x 0) d10⟩ (by decide)

end Minimality.A103

namespace Minimality.A103c

open Minimality.A103

/-- Both caps give `(p+m+h)(1-p) < m r + h q` (`K = m + h`). -/
theorem s1_103 {p q r m h a b c d e f s t : ℝ} (hp0 : 0 < p) (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) (ht : 0 < t)
    (hb : 0 < b) (hf : 0 < f)
    (hab : 1 ≤ a + b) (hdf : 1 ≤ d + f)
    (h5a : (p + h) * b ≤ m * (a + c - 1)) (h5b : (p + m) * f ≤ h * (d + e - 1))
    (e1 : 1 - p = s * (1 - a) + t * (1 - d)) (e2 : q = s * b + t * e) (e3 : r = s * c + t * f) :
    (p + m + h) * (1 - p) < m * r + h * q := by
  have hn1 : (p + m + h) * (1 - a) ≤ m * c := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith : 1 - a ≤ b) (by linarith : 0 ≤ p + h),
      hab, hp0, hh, h5a]
  have hn2 : (p + m + h) * (1 - d) ≤ h * e := by
    linarith only [mul_le_mul_of_nonneg_left (by linarith : 1 - d ≤ f) (by linarith : 0 ≤ p + m),
      hdf, hp0, hm, h5b]
  have key : (p + m + h) * (1 - p) ≤ s * (m * c) + t * (h * e) := by
    rw [e1]
    linarith only [mul_le_mul_of_nonneg_left hn1 hs.le, mul_le_mul_of_nonneg_left hn2 ht.le, hn1, hs, hn2, ht]
  have hsc : s * c < r := by rw [e3]; linarith only [mul_pos ht hf, ht, hf]
  have hte : t * e < q := by rw [e2]; linarith only [mul_pos hs hb, hs, hb]
  linarith only [mul_lt_mul_of_pos_left hsc hm, mul_lt_mul_of_pos_left hte hh, key,
    hsc, hm, hte, hh]


/-- Cleared form: `q(1-U) > (1+F)(K-δ)`, `K = q+r-1`. -/
theorem ineq5_103 {p q r F β V U δ : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q ≤ 1) (hr : r < 1)
    (hV : 0 < V) (hF0 : 0 < F) (hF : β ≤ F) (hβ : β < 1) (hFq : q * F < 1)
    (hU : U = β - F * V) (hinc : p + q * U + r * V = 1)
    (hδ : δ * (1 + F - β) = (p + (q + r - 1)) * F) (hn : 1 < p + (q + r - 1))
    (hδq : δ ≤ q) :
    (1 + F) * (q + r - 1 - δ) < q * (1 - U) := by
  have hD : 0 < 1 + F - β := by linarith
  have hh0 : 0 < 1 - r := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (1 + F - β) := by rw [hδ]; exact mul_pos (by linarith) hF0
    exact pos_of_mul_pos_left this hD.le
  -- T = h0 + pF - qU + βδ
  have hT : q * (1 - U) - (1 + F) * (q + r - 1 - δ) =
      (1 - r) + p * F - q * U + β * δ := by
    linear_combination hδ
  suffices h : 0 < (1 - r) + p * F - q * U + β * δ by linarith
  rcases le_or_gt β 0 with hb | hb
  · have e1 : (1 - r) + p * F - q * U + β * δ =
        (1 - r) + p * F + q * F * V + (-β) * (q - δ) := by rw [hU]; ring
    rw [e1]
    linarith only [mul_pos hp hF0, mul_pos hq hF0, mul_nonneg (mul_pos hq hF0).le hV.le,
      mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 hδq), hr, hp, hF0, hq, hV, hb, hδq]
  · -- β > 0
    have hUle : U ≤ β := by rw [hU]; linarith only [mul_pos hF0 hV, hF0, hV]
    have hid : p + q * V - q = p * (1 - q) + q * (1 - r) * V - q ^ 2 * U := by
      have hp' : p = 1 - q * U - r * V := by linarith
      subst hp'; ring
    have h1 : p * F - q * U = F * (p + q * V - q) + q * (F - β) := by rw [hU]; ring
    have h2 : p + q * V - q ≥ - q ^ 2 * U := by
      rw [hid]; linarith only [mul_nonneg hp.le (sub_nonneg.2 hq1), mul_pos (mul_pos hq hh0) hV, hp, hq1, hq, hh0, hV]
    have h3 : F * (p + q * V - q) ≥ - F * q ^ 2 * β := by
      have a1 := mul_le_mul_of_nonneg_left h2 hF0.le
      have a2 := mul_le_mul_of_nonneg_left hUle (mul_nonneg hF0.le (sq_nonneg q))
      linarith only [a1, a2]
    have hq2 : q ^ 2 ≤ 1 := by nlinarith only [hq1, hq]
    have h4 : β * δ * (1 + F - β) ≥ β * F := by
      have : δ * (1 + F - β) ≥ F := by rw [hδ]; linarith only [mul_pos hF0 (sub_pos.2 hn), hF0, hn]
      linarith only [mul_le_mul_of_nonneg_left this hb.le, this, hb]
    have hqFb : q * F * β < 1 + F - β := by
      linarith only [mul_lt_mul_of_pos_right hFq hb, hF, hβ, hFq, hb]
    have hF2 : 0 ≤ F - β := sub_nonneg.2 hF
    have hA : (1 - r) + p * F - q * U ≥ (1 - r) + q * (F - β) - F * q ^ 2 * β := by
      linarith [h1, h3]
    have c1 : 0 < (1 - r) * (1 + F - β) := mul_pos hh0 hD
    have c2 : 0 ≤ q * (F - β) * (1 + F - β - q * F * β) :=
      mul_nonneg (mul_nonneg hq.le hF2) (by linarith)
    have c3 : 0 ≤ β * F * (1 - q ^ 2) := mul_nonneg (mul_nonneg hb.le hF0.le) (by linarith)
    have c4 := mul_le_mul_of_nonneg_right hA hD.le
    have key : 0 < ((1 - r) + p * F - q * U + β * δ) * (1 + F - β) := by
      have e3 : ((1 - r) + q * (F - β) - F * q ^ 2 * β) * (1 + F - β) + β * F =
          (1 - r) * (1 + F - β) + q * (F - β) * (1 + F - β - q * F * β) + β * F * (1 - q ^ 2) := by
        ring
      linarith only [e3, c1, c2, c3, c4, h4]
    exact pos_of_mul_pos_left key hD.le



/-- (1)+(2)+(3): `q < e`, diagonal metric. -/
theorem e_gt_103 {g y p q r d e f s t a b c h δ : ℝ} (hg : 0 < g) (hy : 0 < y)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr1 : r < 1) (hf0 : 0 < f)
    (hde : 1 < d + e) (hdf : 1 ≤ d + f) (hB5 : 1 ≤ e + f)
    (hs : 0 < s) (ht : 0 < t) (hb : 0 < b) (hab : 1 ≤ a + b)
    (hh : 0 < h) (hK : q + r - 1 = (1 + y) * h)
    (h5a : (p + h) * b ≤ y * h * (a + c - 1)) (h5b : (p + y * h) * f ≤ h * (d + e - 1))
    (e1 : 1 - p = s * (1 - a) + t * (1 - d)) (e2 : q = s * b + t * e) (e3 : r = s * c + t * f)
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hpgδ : p * g ≤ q + r - 1 - δ)
    (h6a : q ^ 2 ≤ r * (1 - r) * y + p * (1 - p) * g)
    (h6b : r * f * y ≤ e * (1 - q) + (1 - d) * p * g) : q < e ∧ 1 < p + (q + r - 1) := by
  have hm : 0 < y * h := mul_pos hy hh
  have hs1 := s1_103 hp0 hm hh hs ht hb hf0 hab hdf h5a h5b e1 e2 e3
  have hKp : 0 < q + r - 1 := by rw [hK]; positivity
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hpg : p * g ≤ q + r - 1 := by linarith
  have hr0 : 0 < 1 - r := by linarith
  have hpb : 0 < p * (p + (q + r - 1) - 1) := by
    have : p * (p + (q + r - 1) - 1) - y * h * (1 - r) - h * (1 - q) =
        -((p + y * h + h) * (1 - p) - (y * h * r + h * q)) := by
      have hq' : q = 1 + (1 + y) * h - r := by linarith
      rw [hq']; ring
    linarith only [mul_nonneg hm.le hr0.le, mul_nonneg hh.le (sub_nonneg.2 hq1), hs1, this, hm,
      hr0, hh, hq1]
  have hpb' : 0 < p + (q + r - 1) - 1 := pos_of_mul_pos_right hpb hp0.le
  refine ⟨?_, by linarith⟩
  have hZ : q < r * y - (q + r - 1) := by
    have g1 := mul_le_mul_of_nonneg_right hpg (by linarith : 0 ≤ 1 - p)
    have key : (1 - r) * q < (1 - r) * (r * y - (q + r - 1)) := by
      linarith only [mul_pos (by linarith only [hh, hK, hm] : 0 < q + r - 1) hpb', h6a, g1, hh, hK, hm, hpb']
    exact lt_of_mul_lt_mul_left key hr0.le
  have hfl : f * q < e * (1 - q) := by
    have h1 : f * (r * y - (q + r - 1)) ≤ e * (1 - q) := by
      have : (1 - d) * (p * g) ≤ f * (p * g) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [mul_le_mul_of_nonneg_left hpg hf0.le]
    linarith [mul_lt_mul_of_pos_left hZ hf0]
  by_contra hn
  push Not at hn
  linarith only [mul_nonneg (by linarith only [hq1] : 0 ≤ 1 - q) (by linarith only [hn] : 0 ≤ q - e),
    mul_nonneg (by linarith only [hB5, hn] : 0 ≤ f - (1 - q)) hq0.le, mul_nonneg hq0.le (sub_nonneg.2 hn),
    hq1, hn, hfl, hB5, hq0]



/-- (4)-(6): `f y < d g V` once `q < e`, diagonal metric. -/
theorem depth_103 {g y p q r d e f U V δ : ℝ} (hg : 0 < g)
    (hp0 : 0 < p) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr1 : r < 1) (hr0 : 0 < r) (hf0 : 0 < f)
    (hfr : f < r) (hde : 1 < d + e) (he0 : 0 < e) (hdf : 1 ≤ d + f) (hB5 : 1 ≤ e + f)
    (hqe : q < e) (hedg : e ≤ d * g) (hV : 0 < V) (hU1 : U < 1)
    (hUe : U * e + V * f = 1 - d) (hinc : U * q + V * r = 1 - p)
    (hn : 1 < p + (q + r - 1))
    (hδ : δ * (d + e + f - 1) = (p + (q + r - 1)) * f) (hpgδ : p * g ≤ q + r - 1 - δ)
    (h6b : r * f * y ≤ e * (1 - q) + (1 - d) * p * g) : f * y < d * g * V := by
  have hd2 : 0 < d + e + f - 1 := by linarith
  have hδ0 : 0 < δ := by
    have : 0 < δ * (d + e + f - 1) := by rw [hδ]; exact mul_pos (by linarith) hf0
    exact pos_of_mul_pos_left this hd2.le
  have hpg0 : 0 < p * g := mul_pos hp0 hg
  have hδq : δ ≤ q := by linarith
  set F := f / e with hFdef
  set β := (1 - d) / e with hβdef
  have hfF : f = F * e := by rw [hFdef]; field_simp
  have hdβ : 1 - d = β * e := by rw [hβdef]; field_simp
  have hF0 : 0 < F := div_pos hf0 he0
  have hF : β ≤ F := by
    rw [hβdef, hFdef]; exact div_le_div_of_nonneg_right (by linarith) he0.le
  have hβ1 : β < 1 := by
    rw [hβdef, div_lt_one he0]; linarith
  have hFq : q * F < 1 := by
    have : q * f < e := by nlinarith only [hqe, hq0, hr1, hfr]
    rw [hFdef, ← mul_div_assoc, div_lt_one he0]; exact this
  have hr0' : 0 < r := hr0
  set U' := β - F * V with hU'
  have hUU : U = U' := by
    have : (U - U') * e = 0 := by
      rw [hU']; linear_combination hUe + hdβ - V * hfF
    have := (mul_eq_zero.1 this).resolve_right he0.ne'
    linarith only [this]
  have hδ' : δ * (1 + F - β) = (p + (q + r - 1)) * F := by
    have : (δ * (1 + F - β) - (p + (q + r - 1)) * F) * e = 0 := by
      have e1 : δ * (1 + F - β) * e = δ * (d + e + f - 1) := by
        linear_combination (-δ) * hfF + δ * hdβ
      have e2 : (p + (q + r - 1)) * F * e = (p + (q + r - 1)) * f := by
        linear_combination (-(p + (q + r - 1))) * hfF
      linear_combination e1 - e2 + hδ
    have := (mul_eq_zero.1 this).resolve_right he0.ne'
    linarith only [this]
  have hinc' : p + q * U' + r * V = 1 := by rw [← hUU]; linarith
  have h5 := ineq5_103 hp0 hq0 hq1 hr1 hV hF0 hF hβ1 hFq hU' hinc' hδ' hn hδq
  rw [← hUU] at h5
  have hW : 0 ≤ q * (1 - U) := mul_nonneg hq0.le (by linarith)
  have hec : e * (1 + F) = e + f := by rw [hfF]; ring
  have h7 : q + r - 1 - δ < e * (q * (1 - U)) := by
    have : (1 + F) * (q + r - 1 - δ) < (1 + F) * (e * (q * (1 - U))) := by
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [hB5, hfF] : (1:ℝ) ≤ e * (1 + F)) hW, hB5,
        hfF, h5, hW]
    exact lt_of_mul_lt_mul_left this (by linarith)
  have h8 : r * (d * g * V - f * y) > 0 := by
    have rV : r * V = 1 - p - q * U := by linarith only [hinc]
    have a1 : 0 ≤ 1 - q * U := by linarith only [hq1, hW]
    have a2 := mul_le_mul_of_nonneg_right hedg a1
    have b1 : r * (d * g * V) = d * g * (1 - p - q * U) := by rw [← rV]; ring
    have b2 : r * (d * g * V - f * y) = r * (d * g * V) - r * f * y := by ring
    linarith [a2, h6b, b1, b2, hpgδ, h7]
  have := pos_of_mul_pos_right h8 hr0.le
  linarith




/-! ### geometric part: facet lemmas, then assembly -/

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66 Minimality.A99
open Minimality.A103

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem ex_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (v : Fin 7) :
    F.f t (x v) - F.f t (x 1) =
      Yf x v 0 * (F.f t (x 0) - F.f t (x 1)) + Yf x v 1 * (F.f t (x 2) - F.f t (x 1)) +
        Yf x v 2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [← nW99, ← a88_xi_eq F v, F.inner_sub]

theorem fv_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (w0 w1 w2 : ℝ) :
    ⟪F.N t, V3_103 x w0 w1 w2⟫ = w0 * (F.f t (x 0) - F.f t (x 1)) +
      w1 * (F.f t (x 2) - F.f t (x 1)) + w2 * (F.f t (x 6) - F.f t (x 1)) := by
  unfold V3_103; exact nW99 F t w0 w1 w2

/-- the primary view `V A - C` with `V` the `C`-coefficient of the normalised covector of facet `0345` -/
noncomputable def Vq103 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  (F.f 3 (x 6) - F.f 3 (x 1)) / (-F.f 3 (x 1))

/-- the `B`-coefficient `U` of the same covector -/
noncomputable def Uq103 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  (F.f 3 (x 2) - F.f 3 (x 1)) / (-F.f 3 (x 1))

theorem Vq103_pos (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) : 0 < Vq103 F := by
  have := vpos_103 c hp1
  have h3 := F.neg 3 1 (by decide)
  exact div_pos (by linarith) (by linarith)

theorem Vq103_lt_one (F : S0xFac 9 s0x_S24 x) : Vq103 F < 1 := by
  have h3 := F.neg 3 1 (by decide)
  have h36 := F.neg 3 6 (by decide)
  have z30 := F.zero 3 0 (by decide)
  unfold Vq103; rw [div_lt_one (by linarith)]; linarith

theorem Uq103_lt_one (F : S0xFac 9 s0x_S24 x) : Uq103 F < 1 := by
  have h3 := F.neg 3 1 (by decide)
  have h36 := F.neg 3 2 (by decide)
  have z30 := F.zero 3 0 (by decide)
  unfold Uq103; rw [div_lt_one (by linarith)]; linarith

/-- incidence of `x3`, `x5` with facet `0345`: `p + qU + rV = 1`, `d + eU + fV = 1`. -/
theorem inc_103 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v = 3 ∨ v = 5) :
    Yf x v 0 + Yf x v 1 * Uq103 F + Yf x v 2 * Vq103 F = 1 := by
  have h3 := F.neg 3 1 (by decide)
  have z30 := F.zero 3 0 (by decide)
  have zv : F.f 3 (x v) = 0 := by rcases hv with rfl | rfl <;> exact F.zero 3 _ (by decide)
  have E := ex_103 F 3 v
  rw [zv, z30] at E
  have ha : 0 < -F.f 3 (x 1) := by linarith
  have e1 : (F.f 3 (x 2) - F.f 3 (x 1)) / (-F.f 3 (x 1)) * (-F.f 3 (x 1)) =
      F.f 3 (x 2) - F.f 3 (x 1) := div_mul_cancel₀ _ ha.ne'
  have e2 : (F.f 3 (x 6) - F.f 3 (x 1)) / (-F.f 3 (x 1)) * (-F.f 3 (x 1)) =
      F.f 3 (x 6) - F.f 3 (x 1) := div_mul_cancel₀ _ ha.ne'
  unfold Uq103 Vq103
  apply mul_right_cancel₀ ha.ne'
  linear_combination (-1) * E + Yf x v 1 * e1 + Yf x v 2 * e2

private theorem lpc_103 {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h : LexPos3 a b c) :
    LexPos3 a' b' c' := by subst h1 h2 h3; exact h

private theorem lpU_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (V d f : ℝ)
    (h : LexPos3 (V * (F.f t (x 0) - F.f t (x 1)) - (F.f t (x 6) - F.f t (x 1)))
      (-d * (F.f t (x 0) - F.f t (x 1)) - f * (F.f t (x 6) - F.f t (x 1)))
      (F.f t (x 2) - F.f t (x 1))) :
    LexPos3 ⟪F.N t, V3_103 x V 0 (-1)⟫ ⟪F.N t, V3_103 x (-d) 0 (-f)⟫ ⟪F.N t, V3_103 x 0 1 0⟫ :=
  lpc_103 (by rw [fv_103]; ring) (by rw [fv_103]; ring) (by rw [fv_103]; ring) h

private theorem lpD_103 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (V d f : ℝ)
    (h : LexPos3 (-(V * (F.f t (x 0) - F.f t (x 1)) - (F.f t (x 6) - F.f t (x 1))))
      (-(-d * (F.f t (x 0) - F.f t (x 1)) - f * (F.f t (x 6) - F.f t (x 1))))
      (-(F.f t (x 2) - F.f t (x 1)))) :
    LexPos3 (-⟪F.N t, V3_103 x V 0 (-1)⟫) (-⟪F.N t, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N t, V3_103 x 0 1 0⟫) :=
  lpc_103 (by rw [fv_103]; ring) (by rw [fv_103]; ring) (by rw [fv_103]; ring) h

theorem fU0_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) :
    LexPos3 ⟪F.N 0, V3_103 x V 0 (-1)⟫ ⟪F.N 0, V3_103 x (-d) 0 (-f)⟫ ⟪F.N 0, V3_103 x 0 1 0⟫ := by
  have z00 := F.zero 0 0 (by decide)
  have z01 := F.zero 0 1 (by decide)
  have n06 := F.neg 0 6 (by decide)
  refine lpU_103 F 0 V d f (lp0_103 ?_)
  rw [z00, z01]; linarith

theorem fU2_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV : 0 < V)
    (n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0) :
    LexPos3 ⟪F.N 2, V3_103 x V 0 (-1)⟫ ⟪F.N 2, V3_103 x (-d) 0 (-f)⟫ ⟪F.N 2, V3_103 x 0 1 0⟫ := by
  have z20 := F.zero 2 0 (by decide)
  have n21 := F.neg 2 1 (by decide)
  refine lpU_103 F 2 V d f (lp0_103 ?_)
  rw [z20]; linarith only [mul_pos hV (neg_pos.2 n21), n2C, hV, n21]

theorem fD1_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) :
    LexPos3 (-⟪F.N 1, V3_103 x V 0 (-1)⟫) (-⟪F.N 1, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 1, V3_103 x 0 1 0⟫) := by
  have z10 := F.zero 1 0 (by decide)
  have z11 := F.zero 1 1 (by decide)
  have z16 := F.zero 1 6 (by decide)
  have n12 := F.neg 1 2 (by decide)
  refine lpD_103 F 1 V d f (lp2_103 ?_ ?_ ?_)
  · rw [z10, z11, z16]; ring
  · rw [z10, z11, z16]; ring
  · rw [z11]; linarith

theorem fD3_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV : 0 < V) (hd : 0 < d) (hf : 0 < f)
    (V3a : V * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1)) :
    LexPos3 (-⟪F.N 3, V3_103 x V 0 (-1)⟫) (-⟪F.N 3, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 3, V3_103 x 0 1 0⟫) := by
  have z30 := F.zero 3 0 (by decide)
  have n31 := F.neg 3 1 (by decide)
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 n31
  refine lpD_103 F 3 V d f (lp1_103 ?_ ?_)
  · rw [z30]; linarith
  · rw [z30]; nlinarith only [hf, V3a, mul_pos hd A3, mul_pos hf (mul_pos hV A3)]

theorem fD4_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV1 : V < 1) :
    LexPos3 (-⟪F.N 4, V3_103 x V 0 (-1)⟫) (-⟪F.N 4, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 4, V3_103 x 0 1 0⟫) := by
  have z40 := F.zero 4 0 (by decide)
  have z46 := F.zero 4 6 (by decide)
  have n41 := F.neg 4 1 (by decide)
  refine lpD_103 F 4 V d f (lp0_103 ?_)
  rw [z40, z46]; linarith only [mul_pos (sub_pos.2 hV1) (neg_pos.2 n41)]

theorem fD5_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV : 0 < V) :
    LexPos3 (-⟪F.N 5, V3_103 x V 0 (-1)⟫) (-⟪F.N 5, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 5, V3_103 x 0 1 0⟫) := by
  have z51 := F.zero 5 1 (by decide)
  have z56 := F.zero 5 6 (by decide)
  have n50 := F.neg 5 0 (by decide)
  refine lpD_103 F 5 V d f (lp0_103 ?_)
  rw [z51, z56]; linarith only [mul_pos hV (neg_pos.2 n50)]

theorem a7_103 (F : S0xFac 9 s0x_S24 x) (hp : 0 < Yf x 3 0) (hK : 1 < Yf x 3 1 + Yf x 3 2) :
    F.f 7 (x 0) - F.f 7 (x 1) < 0 := by
  have z72 := F.zero 7 2 (by decide)
  have z73 := F.zero 7 3 (by decide)
  have z76 := F.zero 7 6 (by decide)
  have n71 := F.neg 7 1 (by decide)
  have E := ex_103 F 7 3
  rw [z73, z72, z76] at E
  by_contra hh; push Not at hh
  have h1 := mul_nonneg hp.le hh
  have h2 := mul_pos (neg_pos.2 n71) (sub_pos.2 hK)
  linarith only [E, h1, h2]

theorem fD7_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV : 0 < V) (hp : 0 < Yf x 3 0)
    (hK : 1 < Yf x 3 1 + Yf x 3 2) :
    LexPos3 (-⟪F.N 7, V3_103 x V 0 (-1)⟫) (-⟪F.N 7, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 7, V3_103 x 0 1 0⟫) := by
  have z76 := F.zero 7 6 (by decide)
  have n71 := F.neg 7 1 (by decide)
  have a7 := a7_103 F hp hK
  refine lpD_103 F 7 V d f (lp0_103 ?_)
  rw [z76]; linarith only [n71, mul_pos hV (neg_pos.2 a7)]

theorem fD8_103 (F : S0xFac 9 s0x_S24 x) (V d f : ℝ) (hV : 0 < V) (hV1 : V < 1) :
    LexPos3 (-⟪F.N 8, V3_103 x V 0 (-1)⟫) (-⟪F.N 8, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 8, V3_103 x 0 1 0⟫) := by
  have z86 := F.zero 8 6 (by decide)
  have n81 := F.neg 8 1 (by decide)
  have n80 := F.neg 8 0 (by decide)
  refine lpD_103 F 8 V d f (lp0_103 ?_)
  rw [z86]
  linarith only [mul_pos hV (by linarith : 0 < (-F.f 8 (x 1)) - (F.f 8 (x 0) - F.f 8 (x 1))),
    mul_pos (sub_pos.2 hV1) (neg_pos.2 n81), n80, hV, hV1, n81]

/-- facet 6 identity: `(V α - γ)(dr - pf) = -β(1-U)(e-q)` -/
theorem d6_pure_103 {p q r d e f α γ β V U : ℝ} (hd : 0 < d) (hf : 0 < f) (hβ0 : 0 < β)
    (hfr : f < r) (hdp : p < d) (hU1 : U < 1) (hqe : q < e)
    (G1 : p * α + r * γ = (1 - q) * β) (G2 : d * α + f * γ = (1 - e) * β)
    (inc3 : p + q * U + r * V = 1) (inc5 : d + e * U + f * V = 1) : V * α - γ < 0 := by
  have hαe : α * (d * r - p * f) = r * ((1 - e) * β) - f * ((1 - q) * β) := by
    linear_combination r * G2 - f * G1
  have hγe : γ * (d * r - p * f) = d * ((1 - q) * β) - p * ((1 - e) * β) := by
    linear_combination d * G1 - p * G2
  have key : (V * α - γ) * (d * r - p * f) = -β * (1 - U) * (e - q) := by
    linear_combination V * hαe - hγe + β * (1 - e) * inc3 - β * (1 - q) * inc5
  have hD' : 0 < d * r - p * f := by
    linarith only [mul_pos hd (sub_pos.2 hfr), mul_pos hf (sub_pos.2 hdp), hd, hfr, hf, hdp]
  by_contra hh; push Not at hh
  linarith only [key, mul_nonneg hh hD'.le, mul_pos (mul_pos hβ0 (sub_pos.2 hU1)) (sub_pos.2 hqe),
    hh, hD', hβ0, hU1, hqe]

theorem fD6_103 (F : S0xFac 9 s0x_S24 x) (V U d e f : ℝ) (hd : 0 < d) (hf : 0 < f)
    (hfr : f < Yf x 3 2) (hdp : Yf x 3 0 < d) (hU1 : U < 1) (hqe : Yf x 3 1 < e)
    (inc3 : Yf x 3 0 + Yf x 3 1 * U + Yf x 3 2 * V = 1)
    (inc5 : d + e * U + f * V = 1)
    (hE3 : F.f 6 (x 3) - F.f 6 (x 1) = Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) +
      Yf x 3 1 * (F.f 6 (x 2) - F.f 6 (x 1)) + Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)))
    (hE5 : F.f 6 (x 5) - F.f 6 (x 1) = d * (F.f 6 (x 0) - F.f 6 (x 1)) +
      e * (F.f 6 (x 2) - F.f 6 (x 1)) + f * (F.f 6 (x 6) - F.f 6 (x 1))) :
    LexPos3 (-⟪F.N 6, V3_103 x V 0 (-1)⟫) (-⟪F.N 6, V3_103 x (-d) 0 (-f)⟫)
      (-⟪F.N 6, V3_103 x 0 1 0⟫) := by
  have z62 := F.zero 6 2 (by decide)
  have z63 := F.zero 6 3 (by decide)
  have z65 := F.zero 6 5 (by decide)
  have n61 := F.neg 6 1 (by decide)
  rw [z63, z62] at hE3
  rw [z65, z62] at hE5
  have hβ0 : 0 < -F.f 6 (x 1) := neg_pos.2 n61
  have G1 : Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) + Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (1 - Yf x 3 1) * (-F.f 6 (x 1)) := by linarith [hE3]
  have G2 : d * (F.f 6 (x 0) - F.f 6 (x 1)) + f * (F.f 6 (x 6) - F.f 6 (x 1)) =
      (1 - e) * (-F.f 6 (x 1)) := by linarith [hE5]
  have hneg := d6_pure_103 hd hf hβ0 hfr hdp hU1 hqe G1 G2 inc3 inc5
  refine lpD_103 F 6 V d f (lp0_103 ?_)
  linarith

private theorem dd10_103 (u : ℝ³) (hu : u = V3_103 x 1 0 0) (V : ℝ) (hV : 0 < V) (g00 : 0 < Gm x 0 0)
    (g02 : Gm x 0 2 = 0) (d f : ℝ) :
    LexPos3 ⟪u, V3_103 x V 0 (-1)⟫ ⟪u, V3_103 x (-d) 0 (-f)⟫ ⟪u, V3_103 x 0 1 0⟫ := by
  subst hu
  refine lp0_103 ?_
  rw [ipV_103, g02]; linarith only [mul_pos hV g00, hV, g00]

private theorem dd21_103 (u : ℝ³) (hu : u = V3_103 x 0 1 0) (V d f : ℝ) (g11 : 0 < Gm x 1 1)
    (g02 : Gm x 0 2 = 0) (g12 : Gm x 1 2 = 0) (g01 : Gm x 0 1 = 0) :
    LexPos3 ⟪u, V3_103 x V 0 (-1)⟫ ⟪u, V3_103 x (-d) 0 (-f)⟫ ⟪u, V3_103 x 0 1 0⟫ := by
  subst hu
  refine lp2_103 ?_ ?_ ?_
  · rw [ipV_103, g02, g12, g01]; ring
  · rw [ipV_103, g02, g12, g01]; ring
  · rw [ipV_103]; linarith only [g11]

private theorem dd52_103 (u : ℝ³) (V d e f : ℝ) (hu : u = V3_103 x d (e - 1) f) (g02 : Gm x 0 2 = 0)
    (g12 : Gm x 1 2 = 0) (g01 : Gm x 0 1 = 0) (hz : f * Gm x 2 2 < d * Gm x 0 0 * V) :
    LexPos3 ⟪u, V3_103 x V 0 (-1)⟫ ⟪u, V3_103 x (-d) 0 (-f)⟫ ⟪u, V3_103 x 0 1 0⟫ := by
  subst hu
  refine lp0_103 ?_
  rw [ipV_103, g02, g12, g01]; linarith only [hz]

theorem lexany_diag_103 (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hk : Gm x 1 2 = 0)
    (hi : Gm x 0 1 = 0) (hqe : Yf x 3 1 < Yf x 5 1) (hK : 1 < Yf x 3 1 + Yf x 3 2)
    (hz : Yf x 5 2 * Gm x 2 2 < Yf x 5 0 * Gm x 0 0 * Vq103 F) : Gen.LexAny F := by
  have hV := Vq103_pos c hp1
  have hV1 := Vq103_lt_one F
  have hU1 := Uq103_lt_one F
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have kj := c.kj
  have g02' : Gm x 0 2 = 0 := by linarith
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have V3a : Vq103 F * (-F.f 3 (x 1)) = F.f 3 (x 6) - F.f 3 (x 1) := by
    unfold Vq103; exact div_mul_cancel₀ _ A3.ne'
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have U0 := fU0_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2)
  have U2 := fU2_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV n2C
  have D1 := fD1_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2)
  have D3 := fD3_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV (yf50_pos F) (yf52_pos F) V3a
  have D4 := fD4_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV1
  have D5 := fD5_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV
  have D7 := fD7_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV (A95.hp3 F) hK
  have D8 := fD8_103 F (Vq103 F) (Yf x 5 0) (Yf x 5 2) hV hV1
  have D6 := fD6_103 F (Vq103 F) (Uq103 F) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) (yf50_pos F) (yf52_pos F)
    (f_lt_r c) c.dp hU1 hqe inc3 inc5 (ex_103 F 6 3) (ex_103 F 6 5)
  have e01 : x 0 - x 1 = V3_103 x 1 0 0 := by unfold V3_103; module
  have e12 : x 2 - x 1 = V3_103 x 0 1 0 := by unfold V3_103; module
  have e25 : x 5 - x 2 = V3_103 x (Yf x 5 0) (Yf x 5 1 - 1) (Yf x 5 2) := by
    unfold V3_103
    rw [show x 5 - x 2 = (x 5 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 5]; module
  have d10 := dd10_103 (x := x) _ e01 (Vq103 F) hV g00 g02' (Yf x 5 0) (Yf x 5 2)
  have d21 := dd21_103 (x := x) _ e12 (Vq103 F) (Yf x 5 0) (Yf x 5 2) g11 g02' hk hi
  have d52 := dd52_103 (x := x) _ (Vq103 F) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) e25 g02' hk hi hz
  refine ⟨4, inferInstance, rim4_103, {0, 2}, {1, 3, 4, 5, 6, 7, 8}, V3_103 x (Vq103 F) 0 (-1),
    V3_103 x (-(Yf x 5 0)) 0 (-(Yf x 5 2)), V3_103 x 0 1 0, by norm_num, rim4_103_inj,
    rim4_103_cyc, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · exact robUniLex_of_cnf _ [[(1, 0)], [(1, 2)], [(2, 3)]]
      ⟨lexlt_of_103 (u := x 1) (v := x 0) d10, lexlt_of_103 (u := x 1) (v := x 2) d21,
        lexlt_of_103 (u := x 2) (v := x 5) d52⟩ (by decide)

/-! ### bridge: Ctx to the scalar inputs -/

theorem quad_103 (c : Ctx F s t) :
    1 - Yf x 3 0 = s * (1 - Yf x 4 0) + t * (1 - Yf x 5 0) ∧
    Yf x 3 1 = s * Yf x 4 1 + t * Yf x 5 1 ∧ Yf x 3 2 = s * Yf x 4 2 + t * Yf x 5 2 := by
  have H := Minimality.T24.ResidueRows.facts_of_fac F c.hCR.2.2.2.2.1 c.hCR.2.2.2.2.2.1 c.hCR.2.2.2.2.2.2.1
  have h0 := congrFun H.hx3 0
  have h1 := congrFun H.hx3 1
  have h2 := congrFun H.hx3 2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0] at h0 h1 h2
  simp at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · show 1 - frameY x 1 0 2 6 3 0 = _; linarith
  · show frameY x 1 0 2 6 3 1 = _; linarith
  · show frameY x 1 0 2 6 3 2 = _; linarith

theorem foot4_pure {A p m h b a c β : ℝ} (hA : 0 < A) (E : b * β = -A * (a + c - 1))
    (hs : p * A + m * β + h * A ≤ 0) (hb : 0 < b) : (p + h) * b ≤ m * (a + c - 1) := by
  have h1 : A * ((p + h) * b - m * (a + c - 1)) = b * (p * A + m * β + h * A) := by
    linear_combination (-m) * E
  have h2 : A * ((p + h) * b - m * (a + c - 1)) ≤ 0 := by
    rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hb.le hs
  have := (nonpos_of_mul_nonpos_right h2 hA)
  linarith

theorem foot2_pure {A p m h f d e γ : ℝ} (hA : 0 < A) (E : f * γ = -A * (d + e - 1))
    (hs : p * A + m * A + h * γ ≤ 0) (hf : 0 < f) : (p + m) * f ≤ h * (d + e - 1) := by
  have h1 : A * ((p + m) * f - h * (d + e - 1)) = f * (p * A + m * A + h * γ) := by
    linear_combination (-h) * E
  have h2 : A * ((p + m) * f - h * (d + e - 1)) ≤ 0 := by
    rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hf.le hs
  have := (nonpos_of_mul_nonpos_right h2 hA)
  linarith

/-- the foot `W = (p, m, h)` of `x3` on the line `BC`: positivity, perpendicularity, and the two weak
foot-facet signs (`n4`, `n2`) in coordinates. -/
theorem foot_103 (c : Ctx F s t) (hk : Gm x 1 2 = 0) (hi : Gm x 0 1 = 0) (hj : Gm x 0 2 = 0) :
    ∃ m h : ℝ, 0 < m ∧ 0 < h ∧ m * Gm x 1 1 = h * Gm x 2 2 ∧
      m + h = Yf x 3 1 + Yf x 3 2 - 1 ∧
      (Yf x 3 0 + h) * Yf x 4 1 ≤ m * (Yf x 4 0 + Yf x 4 2 - 1) ∧
      (Yf x 3 0 + m) * Yf x 5 2 ≤ h * (Yf x 5 0 + Yf x 5 1 - 1) := by
  obtain ⟨hm, hh, -, -⟩ := Minimality.A84.lam_range F c.hCR c.hq c.hr
  obtain ⟨-, -, w2, -, w4, -, -, -, -⟩ := Minimality.A84.W_signs F c.hCR c.hq c.hr c.hR
  rw [Minimality.A84.Wv_eq, WallEdges.Wv_rep F, Minimality.A84.N_frame] at w2 w4
  have y3 := TailK1aClose.yf_obl F 3
  refine ⟨WallEdges.mm x, WallEdges.hh x, hm, hh, ?_, ?_, ?_, ?_⟩
  · have hWE := WallEdges.hWE F
    rw [WallEdges.Wv_rep F] at hWE
    have e6 : x 6 - x 2 = V3_103 x 0 (-1) 1 := by unfold V3_103; module
    rw [e6] at hWE
    have : ⟪V3_103 x (oblX0 x 3) (WallEdges.mm x) (WallEdges.hh x), V3_103 x 0 (-1) 1⟫ = 0 := hWE
    rw [ipV_103, hk, hi, hj] at this
    linarith
  · unfold WallEdges.mm WallEdges.hh; rw [← y3.2.1, ← y3.2.2]; ring
  · have z40 := F.zero 4 0 (by decide)
    have z44 := F.zero 4 4 (by decide)
    have z46 := F.zero 4 6 (by decide)
    have n41 := F.neg 4 1 (by decide)
    have E := ex_103 F 4 4
    rw [z44, z40, z46] at E
    have y4 := TailK1aClose.yf_obl F 3
    have hp3 : oblX0 x 3 = Yf x 3 0 := y3.1.symm
    rw [z40, z46] at w4
    have := foot4_pure (A := -F.f 4 (x 1)) (p := Yf x 3 0) (m := WallEdges.mm x) (h := WallEdges.hh x)
      (b := Yf x 4 1) (a := Yf x 4 0) (c := Yf x 4 2) (β := F.f 4 (x 2) - F.f 4 (x 1))
      (by linarith) (by linarith [E]) (by rw [hp3] at w4; linarith [w4])
      (by have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
          rw [(TailK1aClose.yf_obl F 4).2.1]; exact this)
    exact this
  · have z20 := F.zero 2 0 (by decide)
    have z22 := F.zero 2 2 (by decide)
    have z25 := F.zero 2 5 (by decide)
    have n21 := F.neg 2 1 (by decide)
    have E := ex_103 F 2 5
    rw [z25, z20, z22] at E
    have hp3 : oblX0 x 3 = Yf x 3 0 := y3.1.symm
    rw [z20, z22] at w2
    have := foot2_pure (A := -F.f 2 (x 1)) (p := Yf x 3 0) (m := WallEdges.mm x) (h := WallEdges.hh x)
      (f := Yf x 5 2) (d := Yf x 5 0) (e := Yf x 5 1) (γ := F.f 2 (x 6) - F.f 2 (x 1))
      (by linarith) (by linarith [E]) (by rw [hp3] at w2; linarith [w2]) (yf52_pos F)
    exact this

/-- the A20 relation: `δ = r - lam` satisfies `δ (d + e + f - 1) = (p + K) f` -/
theorem lam_103 (F : S0xFac 9 s0x_S24 x) :
    (Yf x 3 2 - A20.a20Lam F) * (Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1) =
      (Yf x 3 0 + (Yf x 3 1 + Yf x 3 2 - 1)) * Yf x 5 2 := by
  have z20 := F.zero 2 0 (by decide)
  have z22 := F.zero 2 2 (by decide)
  have z25 := F.zero 2 5 (by decide)
  have n21 := F.neg 2 1 (by decide)
  have E5 := ex_103 F 2 5
  have E3 := ex_103 F 2 3
  rw [z25, z20, z22] at E5
  rw [z20, z22] at E3
  have hm := A20.lam_mul F
  have hz : F.f 2 (x 1) ≠ 0 := n21.ne
  apply mul_left_cancel₀ hz
  linear_combination (-Yf x 5 2) * hm + (-Yf x 5 2) * E3 + (Yf x 3 2 - A20.a20Lam F) * E5


theorem guard_raw_103 (c : Ctx F s t) (hk : Gm x 1 2 = 0) (hi : Gm x 0 1 = 0) (hj : Gm x 0 2 = 0) :
    (Yf x 3 0 - 1) * Yf x 3 0 * Gm x 0 0 + Yf x 3 1 * Yf x 3 1 * Gm x 1 1 +
      Yf x 3 2 * (Yf x 3 2 - 1) * Gm x 2 2 ≤ 0 := by
  have hG := c.hG
  rw [Minimality.A88.guard_iff F c.hCR c.hq c.hr] at hG
  push Not at hG
  have e30 : x 3 - x 0 = V3_103 x (Yf x 3 0 - 1) (Yf x 3 1) (Yf x 3 2) := by
    unfold V3_103; rw [show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, a88_xi_eq F 3]; module
  have e36 : x 3 - x 6 = V3_103 x (Yf x 3 0) (Yf x 3 1) (Yf x 3 2 - 1) := by
    unfold V3_103; rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, a88_xi_eq F 3]; module
  rw [e30, e36, ipV_103, hk, hi, hj] at hG
  linarith [hG]

theorem p5_raw_103 (c : Ctx F s t) (hk : Gm x 1 2 = 0) (hi : Gm x 0 1 = 0) (hj : Gm x 0 2 = 0) :
    (Yf x 5 0 - 1) * Yf x 3 0 * Gm x 0 0 + Yf x 5 1 * (Yf x 3 1 - 1) * Gm x 1 1 +
      Yf x 5 2 * Yf x 3 2 * Gm x 2 2 ≤ 0 := by
  have hP := c.hP5
  have e50 : x 5 - x 0 = V3_103 x (Yf x 5 0 - 1) (Yf x 5 1) (Yf x 5 2) := by
    unfold V3_103; rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, a88_xi_eq F 5]; module
  have e32 : x 3 - x 2 = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1) (Yf x 3 2) := by
    unfold V3_103; rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, a88_xi_eq F 3]; module
  unfold P5 at hP
  rw [e50, e32, ipV_103, hk, hi, hj] at hP
  linarith [hP]

theorem a20_raw_103 (c : Ctx F s t) (hk : Gm x 1 2 = 0) (hi : Gm x 0 1 = 0) (hj : Gm x 0 2 = 0) :
    Yf x 3 0 * Gm x 0 0 ≤ (Yf x 3 1 - 1 + A20.a20Lam F) * Gm x 1 1 := by
  have hA := c.e3
  push Not at hA
  have eV : A20.a20View F = V3_103 x (Yf x 3 0) (Yf x 3 1 - 1 + A20.a20Lam F)
      (Yf x 3 2 - A20.a20Lam F) := by
    unfold A20.a20View V3_103
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, a88_xi_eq F 3]; module
  have e02 : x 0 - x 2 = V3_103 x 1 (-1) 0 := by unfold V3_103; module
  have hA' : ⟪x 0 - x 2, A20.a20View F⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  rw [e02, eV, ipV_103, hk, hi, hj] at hA'
  linarith [hA']

/-- Ctx + `p < 1` + diagonal metric + `B5 <= 0` is impossible. -/
theorem diag_closed (c : Ctx F s t) (hp1 : Yf x 3 0 < 1) (hk : Gm x 1 2 = 0) (hi : Gm x 0 1 = 0)
    (hB5 : B5x x ≤ 0) : False := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have kj := c.kj
  have hj : Gm x 0 2 = 0 := by linarith
  obtain ⟨m, h, hm0, hh0, hmX, hmh, h5a, h5b⟩ := foot_103 c hk hi hj
  obtain ⟨e1, e2, e3⟩ := quad_103 c
  have hs : 0 < s := c.hCR.2.2.2.2.1
  have ht : 0 < t := c.hCR.2.2.2.2.2.1
  have hdf := A601.df_ge_one c.hCR c.hq
  have hab : 1 ≤ Yf x 4 0 + Yf x 4 1 := by
    have h4 := (A8.pkg2 c.hCR c.hr).2.1
    have hM22 : M22_012 x ≠ 0 := by
      rw [M22_012_eq, hi]; linarith only [mul_pos g00 g11, g00, g11]
    rw [h012_eq F hM22, mu012_eq, hj, hk] at h4
    simpa using h4
  have hB : 1 ≤ Yf x 5 1 + Yf x 5 2 := by
    unfold B5x at hB5
    rw [hk, hi, hj] at hB5
    have : 0 < Gm x 1 1 * Gm x 2 2 := mul_pos g11 g22
    nlinarith only [hB5, this]
  -- normalised metric
  obtain ⟨g, hgd⟩ : ∃ g, g = Gm x 0 0 / Gm x 1 1 := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = Gm x 2 2 / Gm x 1 1 := ⟨_, rfl⟩
  have gX : g * Gm x 1 1 = Gm x 0 0 := by rw [hgd]; exact div_mul_cancel₀ _ g11.ne'
  have yX : y * Gm x 1 1 = Gm x 2 2 := by rw [hyd]; exact div_mul_cancel₀ _ g11.ne'
  have hg0 : 0 < g := by rw [hgd]; positivity
  have hy0 : 0 < y := by rw [hyd]; positivity
  have hmy : m = y * h := by
    apply mul_right_cancel₀ g11.ne'
    rw [hmX, ← yX]; ring
  have hKy : Yf x 3 1 + Yf x 3 2 - 1 = (1 + y) * h := by rw [← hmh, hmy]; ring
  have hhp : 0 < (1 + y) * h := by positivity
  have hK1 : 1 < Yf x 3 1 + Yf x 3 2 := by linarith
  -- guard failure, P5, A20 (raw)
  have hG := guard_raw_103 c hk hi hj
  have hP := p5_raw_103 c hk hi hj
  have hA' := a20_raw_103 c hk hi hj
  have h6a : Yf x 3 1 ^ 2 ≤ Yf x 3 2 * (1 - Yf x 3 2) * y + Yf x 3 0 * (1 - Yf x 3 0) * g := by
    apply le_of_mul_le_mul_right _ g11
    have : (Yf x 3 2 * (1 - Yf x 3 2) * y + Yf x 3 0 * (1 - Yf x 3 0) * g) * Gm x 1 1 =
        Yf x 3 2 * (1 - Yf x 3 2) * Gm x 2 2 + Yf x 3 0 * (1 - Yf x 3 0) * Gm x 0 0 := by
      rw [← yX, ← gX]; ring
    rw [this]; linarith only [hG]
  have h6b : Yf x 3 2 * Yf x 5 2 * y ≤ Yf x 5 1 * (1 - Yf x 3 1) + (1 - Yf x 5 0) * Yf x 3 0 * g := by
    apply le_of_mul_le_mul_right _ g11
    have : (Yf x 5 1 * (1 - Yf x 3 1) + (1 - Yf x 5 0) * Yf x 3 0 * g) * Gm x 1 1 =
        Yf x 5 1 * (1 - Yf x 3 1) * Gm x 1 1 + (1 - Yf x 5 0) * Yf x 3 0 * Gm x 0 0 := by
      rw [← gX]; ring
    have h2 : Yf x 3 2 * Yf x 5 2 * y * Gm x 1 1 = Yf x 3 2 * Yf x 5 2 * Gm x 2 2 := by
      rw [← yX]; ring
    rw [this, h2]; linarith only [hP]
  have hpg : Yf x 3 0 * g ≤ (Yf x 3 1 + Yf x 3 2 - 1) - (Yf x 3 2 - A20.a20Lam F) := by
    apply le_of_mul_le_mul_right _ g11
    have : Yf x 3 0 * g * Gm x 1 1 = Yf x 3 0 * Gm x 0 0 := by rw [← gX]; ring
    rw [this]; linarith only [hA']
  have hlam := lam_103 F
  have hd2 : 0 < Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1 := by linarith [c.hde, (yf52_pos F)]
  -- main scalar chain
  have hEG := e_gt_103 (g := g) (y := y) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2)
    (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (s := s) (t := t) (a := Yf x 4 0)
    (b := Yf x 4 1) (c := Yf x 4 2) (h := h) (δ := Yf x 3 2 - A20.a20Lam F) hg0 hy0 (A95.hp3 F) hp1
    (yf31_pos F) c.hq c.hr1 (yf52_pos F) c.hde hdf hB hs ht
    (by have := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
        rw [(TailK1aClose.yf_obl F 4).2.1]; exact this)
    hab hh0 hKy (by rw [← hmy]; exact h5a) (by rw [← hmy]; exact h5b) e1 e2 e3 hlam hpg h6a h6b
  obtain ⟨hqe, hn⟩ := hEG
  have hV := Vq103_pos c hp1
  have hU1 := Uq103_lt_one F
  have inc3 := inc_103 F 3 (Or.inl rfl)
  have inc5 := inc_103 F 5 (Or.inr rfl)
  have hr0 : 0 < Yf x 3 2 := lt_trans (yf52_pos F) (f_lt_r c)
  have hedg : Yf x 5 1 ≤ Yf x 5 0 * g := by
    have h4 := eq4_of_kj c (by rw [hk, hj])
    rw [hi] at h4
    apply le_of_mul_le_mul_right _ g11
    have : Yf x 5 0 * g * Gm x 1 1 = Yf x 5 0 * Gm x 0 0 := by rw [← gX]; ring
    rw [this]; linarith only [h4]
  have hdep := depth_103 (g := g) (y := y) (p := Yf x 3 0) (q := Yf x 3 1) (r := Yf x 3 2)
    (d := Yf x 5 0) (e := Yf x 5 1) (f := Yf x 5 2) (U := Uq103 F) (V := Vq103 F)
    (δ := Yf x 3 2 - A20.a20Lam F) hg0 (A95.hp3 F) (yf31_pos F) c.hq c.hr1 hr0 (yf52_pos F) (f_lt_r c) c.hde (yf51_pos F) hdf hB
    hqe hedg hV hU1 (by linarith only [inc5, inc3]) (by linarith only [inc5, inc3]) hn hlam hpg h6b
  have hz : Yf x 5 2 * Gm x 2 2 < Yf x 5 0 * Gm x 0 0 * Vq103 F := by
    have := mul_lt_mul_of_pos_right hdep g11
    have e1' : Yf x 5 2 * y * Gm x 1 1 = Yf x 5 2 * Gm x 2 2 := by rw [← yX]; ring
    have e2' : Yf x 5 0 * g * Vq103 F * Gm x 1 1 = Yf x 5 0 * Gm x 0 0 * Vq103 F := by
      rw [← gX]; ring
    linarith only [this, e1', e2']
  exact c.hCR.2.1.1.2.2.2.1 (lexany_diag_103 c hp1 hk hi hqe hK1 hz)

/-- the residue: the `Guard1bR5` hypotheses together with a non-diagonal `k = -Gm12 > 0`... i.e. `Gm x 1 2 ≠ 0` -/
def GuardRes6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
    Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P5 x ≤ 0 →
    ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ →
    ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫ →
    P4 x ≤ 0 → J8 F < 0 → ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0 →
    ¬ EdgeOrbitMirror.OrientA x s → ¬ EdgeOrbitMirror.OrientB x t →
    0 ≤ J8 (Sym.sym24 F) → t < 1 → Yf x 3 2 < 1 → ¬ Guard x →
    B5x x ≤ 0 → tau x ≤ 0 → Yf x 3 0 < 1 → ¬ Gm x 1 2 = 0 → False

theorem guard1bR5_of (h : GuardRes6) : Minimality.A99b.Guard1bR5 := by
  intro x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1
  by_cases hk : Gm x 1 2 = 0
  · have c : Ctx F s t := ⟨hCR, hq, hr, hR, hP5, e3, e4, hP4, hJ, huv, oA, oB, hJ', ht1, hr1, hG⟩
    exact diag_closed c hp1 hk (Minimality.A103.i_zero_103 c hp1 hk) hB
  · exact h x F s t hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG hB hτ hp1 hk

end Minimality.A103c
