module

public import Minimality.A97
public import Minimality.A91

@[expose] public section

set_option autoImplicit false

/-!
# A99a: `p e < d q` and `d > p` on the Guard1bR4 leaf (Astra A93 sec. 1c)
-/

namespace Minimality.A99

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.TailK2Close
  Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner
  Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.Sym
open Minimality.B17 Minimality.Res236K
open Minimality.A59 Minimality.A46 Minimality.A88 Minimality.A65 Minimality.A95 Minimality.T24.ViewGen
open Minimality.A97 Minimality.A66

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

structure Ctx (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  hCR : CoreRestDomain x F s t
  hq : Yf x 3 1 ≤ 1
  hr : Yf x 3 2 ≤ 1
  hR : U36g.Residue236 F
  hP5 : P5 x ≤ 0
  e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫
  e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫
  hP4 : P4 x ≤ 0
  hJ : J8 F < 0
  huv : ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0
  oA : ¬ EdgeOrbitMirror.OrientA x s
  oB : ¬ EdgeOrbitMirror.OrientB x t
  hJ' : 0 ≤ J8 (Sym.sym24 F)
  ht1 : t < 1
  hr1 : Yf x 3 2 < 1
  hG : ¬ Guard x

/-! ### generic helpers -/

theorem small_list (l : List (ℝ × ℝ)) (h : ∀ ab ∈ l, 0 < ab.1) :
    ∃ z : ℝ, 0 < z ∧ ∀ z' : ℝ, 0 < z' → z' ≤ z → ∀ ab ∈ l, 0 < ab.1 + ab.2 * z' := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ _ _ ab hab => absurd hab (by simp)⟩
  | cons hd tl ih =>
    obtain ⟨z, hz, hall⟩ := ih (fun ab hab => h ab (List.mem_cons_of_mem _ hab))
    have ha : 0 < hd.1 := h hd (List.mem_cons_self ..)
    refine ⟨min z (hd.1 / (|hd.2| + 1)), lt_min hz (div_pos ha (by positivity)), ?_⟩
    intro z' hz' hle ab hab
    rcases List.mem_cons.1 hab with rfl | hab
    · have h1 : z' ≤ ab.1 / (|ab.2| + 1) := hle.trans (min_le_right _ _)
      have h2 : z' * (|ab.2| + 1) ≤ ab.1 := (le_div_iff₀ (by positivity)).1 h1
      have h3 : -|ab.2| ≤ ab.2 := neg_abs_le _
      linarith only [mul_nonneg hz'.le (abs_nonneg ab.2), mul_le_mul_of_nonneg_left h3 hz'.le, hz',
        h2, h3]
    · exact hall z' hz' (hle.trans (min_le_left _ _)) ab hab

theorem nW99 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (w0 w1 w2 : ℝ) :
    ⟪F.N t, w0 • (x 0 - x 1) + w1 • (x 2 - x 1) + w2 • (x 6 - x 1)⟫ =
      w0 * (F.f t (x 0) - F.f t (x 1)) + w1 * (F.f t (x 2) - F.f t (x 1)) +
        w2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, F.inner_sub, F.inner_sub, F.inner_sub]

theorem ipc (x : Fin 7 → ℝ³) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪a0 • (x 0 - x 1) + a1 • (x 2 - x 1) + a2 • (x 6 - x 1),
      b0 • (x 0 - x 1) + b1 • (x 2 - x 1) + b2 • (x 6 - x 1)⟫ =
    a0 * b0 * Gm x 0 0 + (a0 * b1 + a1 * b0) * Gm x 0 1 + (a0 * b2 + a2 * b0) * Gm x 0 2 +
      a1 * b1 * Gm x 1 1 + (a1 * b2 + a2 * b1) * Gm x 1 2 + a2 * b2 * Gm x 2 2 := by
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  rw [g00, g01, g02, g11, g12, g22, a88_ip3]; ring

theorem Gm22_pos (F : S0xFac 9 s0x_S24 x) : 0 < Gm x 2 2 := by
  have h : x 6 - x 1 ≠ 0 := sub_ne_zero.mpr ((H24.SAT.inj_of_fac F).ne (by decide))
  simpa [Gm, frameGram] using real_inner_self_pos.mpr h

theorem x5_eq (F : S0xFac 9 s0x_S24 x) :
    x 5 - x 6 = Yf x 5 0 • (x 0 - x 1) + Yf x 5 1 • (x 2 - x 1) + (Yf x 5 2 - 1) • (x 6 - x 1) := by
  rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, a88_xi_eq F 5]; module

theorem x3_eq (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 5 = (Yf x 3 0 - Yf x 5 0) • (x 0 - x 1) + (Yf x 3 1 - Yf x 5 1) • (x 2 - x 1) +
      (Yf x 3 2 - Yf x 5 2) • (x 6 - x 1) := by
  rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, a88_xi_eq F 3, a88_xi_eq F 5]; module

theorem x6x3_eq (F : S0xFac 9 s0x_S24 x) :
    x 6 - x 3 = (-Yf x 3 0) • (x 0 - x 1) + (-Yf x 3 1) • (x 2 - x 1) + (1 - Yf x 3 2) • (x 6 - x 1) := by
  rw [show x 6 - x 3 = (x 6 - x 1) - (x 3 - x 1) by abel, a88_xi_eq F 3]; module

/-! ### facts from the context -/

theorem Ctx.kj (c : Ctx F s t) : Gm x 1 2 ≤ Gm x 0 2 :=
  kj_of_guard F c.hCR c.hq c.hr c.e3 c.hJ

theorem yf51_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 1 := by
  have y := TailK1aClose.yf_obl F 5
  rw [y.2.1]; exact (M4.type24OfFac F).X2_pos (v := 5) (by decide)

theorem yf50_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 0 := by
  have y := TailK1aClose.yf_obl F 5
  rw [y.1]; exact (M4.type24OfFac F).X0_pos (v := 5) (by decide)

theorem yf52_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have y := TailK1aClose.yf_obl F 5
  rw [y.2.2]; exact (M4.type24OfFac F).X6_pos (v := 5) (by decide)

theorem yf31_pos (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 1 := by
  have y := TailK1aClose.yf_obl F 3
  rw [y.2.1]; exact (M4.type24OfFac F).X2_pos (v := 3) (by decide)

theorem Ctx.hde (c : Ctx F s t) : 1 < Yf x 5 0 + Yf x 5 1 := by
  have hO : OB1 x := c.hCR.1
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F hO
  have hf := yf52_pos F
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 F hO
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  have h5 := (A8.pkg2 c.hCR c.hr).2.2.2
  rw [h012_eq F hM22] at h5
  have hmu : 0 ≤ mu012 x := by
    rw [mu012_eq]
    have : 0 < Gm x 0 0 * Gm x 1 1 - Gm x 0 1 ^ 2 := hM
    have gs := (A46b.gram_strict F c.hCR c.hq c.hr)
    apply div_nonneg _ this.le
    linarith only [mul_nonneg (by linarith : 0 ≤ Gm x 1 1 - Gm x 0 1) (neg_nonneg.2 g02),
      mul_nonneg (by linarith : 0 ≤ Gm x 0 0 - Gm x 0 1) (neg_nonneg.2 g12), g11, g01, g02,
      g00, g12]
  linarith only [mul_nonneg hf.le hmu, h5, hf, hmu]

/-- `S . u > 0` with `S = x2 - x0`, `u = x3 - x6` -/
private theorem Ctx.su (c : Ctx F s t) : 0 < ⟪x 3 - x 6, x 2 - x 0⟫ := by
  have hu := h02_of F c.hCR c.hq c.hr c.e3
  have e : ⟪x 3 - x 6, x 2 - x 0⟫ = ⟪x 2, x 3 - x 6⟫ - ⟪x 0, x 3 - x 6⟫ := by
    rw [← inner_sub_left, real_inner_comm]
  linarith

private theorem Ctx.su_gm (c : Ctx F s t) :
    0 < Yf x 3 1 * Gm x 1 1 - Yf x 3 0 * Gm x 0 0 + (Yf x 3 0 - Yf x 3 1) * Gm x 0 1 +
      (1 - Yf x 3 2) * Gm x 0 2 + (Yf x 3 2 - 1) * Gm x 1 2 := by
  have h := c.su
  have e1 : x 3 - x 6 = Yf x 3 0 • (x 0 - x 1) + Yf x 3 1 • (x 2 - x 1) + (Yf x 3 2 - 1) • (x 6 - x 1) :=
    u_eq F
  have e2 : x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  rw [e1, e2, ipc] at h
  linarith

/-! ### pure algebra -/

theorem alg_kj {p q d e g i X : ℝ} (hp : 0 < p) (he : 0 < e) (hXi : 0 < X + i) (hgi : 0 < g + i)
    (hSu : p * (g + i) < q * (X + i)) (h4 : e * (X + i) ≤ d * (g + i)) : p * e < d * q := by
  have hd : 0 < d := by
    by_contra h; push Not at h
    linarith only [mul_pos he hXi, mul_nonneg (neg_nonneg.2 h) hgi.le, h4, he, hXi, h, hgi]
  by_contra h; push Not at h
  linarith only [mul_le_mul_of_nonneg_right h hXi.le, mul_pos hd (sub_pos.2 hSu),
    mul_le_mul_of_nonneg_left h4 hp.le, h, hXi, hd, hSu, h4, hp]

theorem alg_kgj {p q d e T U : ℝ} (hp : 0 < p) (hd : 0 < d) (hT : 0 ≤ T)
    (h5 : p * U ≤ q * T) (h6 : e * T < d * U) : p * e < d * q := by
  have hTp : 0 < T := by
    rcases hT.lt_or_eq with h | h
    · exact h
    · subst h
      nlinarith only [mul_pos hd hp, hp, h6, hd, h5]
  by_contra h; push Not at h
  nlinarith [mul_le_mul_of_nonneg_right h hTp.le, mul_le_mul_of_nonneg_left h5 hd.le,
    mul_lt_mul_of_pos_left h6 hp]

private theorem alg_dgtp {p q d e r f a6 γ : ℝ} (ha : 0 < a6) (hγ0 : 0 ≤ γ) (hγ1 : γ < a6)
    (hid : a6 * (d - d * q - p + p * e) = γ * (d * r - p * f))
    (hs : d * (1 - q - r) < p * (1 - e - f)) (hpe : p * e < d * q) : p < d := by
  have hQ : 0 < d * r - p * f := by
    by_contra h; push Not at h
    nlinarith only [mul_nonneg hγ0 (neg_nonneg.2 h), mul_pos ha (sub_pos.2 hpe),
      mul_nonneg (sub_nonneg.2 hγ1.le) (neg_nonneg.2 h), hid, hγ1, h, ha, hs]
  nlinarith [mul_nonneg hγ0 hQ.le, mul_pos ha (sub_pos.2 hpe)]

private theorem alg_flr {p q r d e f m u v : ℝ} (hp : 0 < p) (hq : 0 < q) (hf : 0 < f) (hr1 : r < 1)
    (hm : 0 < m) (hu : 0 < u) (hmf : m * f = d + e - 1) (hP : u * q + v * r = p + q + r - 1)
    (hD : u * e + v * f = d + e + f - 1) (hv : 0 < v) (hΛ : 0 < 1 - p - q + m * r)
    (hA : p * (e + f - 1) < d * (q + r - 1)) : f < r := by
  have hre : u * (r * e - q * f) = f * (1 - p - q + m * r) := by
    linear_combination r * hD - f * hP - r * hmf
  have h1 : 0 < r * e - q * f := by
    by_contra h; push Not at h
    linarith only [mul_nonneg hu.le (neg_nonneg.2 h), mul_pos hf hΛ, hre, hu, h, hf, hΛ]
  have hB : 0 < v * (r * e - q * f) := mul_pos hv h1
  have hp' : p = u * q + v * r - q - r + 1 := by linarith
  have hd' : d = u * e + v * f - e - f + 1 := by linarith
  have hΔ : (1 - d) * (p + q + r - 1) + p * (d + e + f - 1) - (d + e - 1) * (1 - r) -
      f * (p + q) = v * (r * e - q * f) := by
    rw [hp', hd']; ring
  have hC : f * (p + q) + (d + e - 1) * (1 - r) < p + q + r - 1 := by
    linarith only [hB, hA, hΔ]
  rw [← hmf] at hC
  by_contra h; push Not at h
  have h2 : 0 < p + q + m * (1 - r) := by linarith only [sub_pos.2 hr1, mul_pos hm (sub_pos.2 hr1), hp, hq, hm, hr1]
  linarith only [mul_le_mul_of_nonneg_right h h2.le, mul_pos hΛ (sub_pos.2 hr1), hC, h, h2, hΛ,
    hr1]

/-! ### the three geometric inputs -/

/-- facet 7 strict support at 5 -/
private theorem facet7_support (F : S0xFac 9 s0x_S24 x) :
    Yf x 3 0 * (Yf x 5 1 + Yf x 5 2 - 1) < Yf x 5 0 * (Yf x 3 1 + Yf x 3 2 - 1) := by
  have hp := A95.hp3 F
  have a7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have e73 : F.f 7 (x 3) - F.f 7 (x 1) = Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) +
      Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) + Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
  have e75 : F.f 7 (x 5) - F.f 7 (x 1) = Yf x 5 0 * (F.f 7 (x 0) - F.f 7 (x 1)) +
      Yf x 5 1 * (F.f 7 (x 2) - F.f 7 (x 1)) + Yf x 5 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 5, F.inner_sub]
  rw [F.zero 7 3 (by decide)] at e73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73 e75
  have f75 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have key : -F.f 7 (x 1) * (Yf x 5 0 * (1 - Yf x 3 1 - Yf x 3 2) -
      Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) = Yf x 3 0 * F.f 7 (x 5) := by
    linear_combination Yf x 5 0 * e73 - Yf x 3 0 * e75
  have h : -F.f 7 (x 1) * (Yf x 5 0 * (1 - Yf x 3 1 - Yf x 3 2) -
      Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hp f75
  rcases mul_neg_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
  · linarith
  · linarith

/-- `f < r` (Astra A93 1c, first paragraph). -/
theorem f_lt_r (c : Ctx F s t) : Yf x 5 2 < Yf x 3 2 := by
  have hp := A95.hp3 F
  have hq0 := yf31_pos F
  have hf := yf52_pos F
  have A2 : 0 < -F.f 2 (x 1) := neg_pos.2 (F.neg 2 1 (by decide))
  have A3 : 0 < -F.f 3 (x 1) := neg_pos.2 (F.neg 3 1 (by decide))
  have n2C := n2_C_neg F c.hde (yf52_pos F)
  rw [F.inner_sub] at n2C
  have e25 : F.f 2 (x 5) - F.f 2 (x 1) = Yf x 5 0 * (F.f 2 (x 0) - F.f 2 (x 1)) +
      Yf x 5 1 * (F.f 2 (x 2) - F.f 2 (x 1)) + Yf x 5 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 5, F.inner_sub]
  have e23 : F.f 2 (x 3) - F.f 2 (x 1) = Yf x 3 0 * (F.f 2 (x 0) - F.f 2 (x 1)) +
      Yf x 3 1 * (F.f 2 (x 2) - F.f 2 (x 1)) + Yf x 3 2 * (F.f 2 (x 6) - F.f 2 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
  have e35 : F.f 3 (x 5) - F.f 3 (x 1) = Yf x 5 0 * (F.f 3 (x 0) - F.f 3 (x 1)) +
      Yf x 5 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + Yf x 5 2 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 5, F.inner_sub]
  have e33 : F.f 3 (x 3) - F.f 3 (x 1) = Yf x 3 0 * (F.f 3 (x 0) - F.f 3 (x 1)) +
      Yf x 3 1 * (F.f 3 (x 2) - F.f 3 (x 1)) + Yf x 3 2 * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
  have f23 : F.f 2 (x 3) < 0 := F.neg 2 3 (by decide)
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f36 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e25
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e23
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e35
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m * (-F.f 2 (x 1)) = -(F.f 2 (x 6) - F.f 2 (x 1)) :=
    ⟨-(F.f 2 (x 6) - F.f 2 (x 1)) / (-F.f 2 (x 1)), div_mul_cancel₀ _ A2.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u * (-F.f 3 (x 1)) = -F.f 3 (x 2) :=
    ⟨-F.f 3 (x 2) / (-F.f 3 (x 1)), div_mul_cancel₀ _ A3.ne'⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v * (-F.f 3 (x 1)) = -F.f 3 (x 6) :=
    ⟨-F.f 3 (x 6) / (-F.f 3 (x 1)), div_mul_cancel₀ _ A3.ne'⟩
  have hm0 : 0 < m := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) A2.le, n2C, hm, h, A2]
  have hu0 : 0 < u := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) A3.le, f32, hu, h, A3]
  have hv0 : 0 < v := by
    by_contra h; push Not at h
    linarith only [mul_nonneg (neg_nonneg.2 h) A3.le, f36, hv, h, A3]
  have hmf : m * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
    refine mul_right_cancel₀ A2.ne' ?_
    linear_combination Yf x 5 2 * hm + e25
  have hP : u * Yf x 3 1 + v * Yf x 3 2 = Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 := by
    refine mul_right_cancel₀ A3.ne' ?_
    linear_combination Yf x 3 1 * hu + Yf x 3 2 * hv + e33
  have hD : u * Yf x 5 1 + v * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 + Yf x 5 2 - 1 := by
    refine mul_right_cancel₀ A3.ne' ?_
    linear_combination Yf x 5 1 * hu + Yf x 5 2 * hv + e35
  have hΛ : 0 < 1 - Yf x 3 0 - Yf x 3 1 + m * Yf x 3 2 := by
    have : 0 < (1 - Yf x 3 0 - Yf x 3 1 + m * Yf x 3 2) * (-F.f 2 (x 1)) := by
      have e : (1 - Yf x 3 0 - Yf x 3 1 + m * Yf x 3 2) * (-F.f 2 (x 1)) = -F.f 2 (x 3) := by
        first
          | linear_combination Yf x 3 2 * hm - e23
          | linear_combination Yf x 3 2 * hm + e23
      rw [e]; linarith
    exact pos_of_mul_pos_left this A2.le
  have hA := facet7_support F
  exact alg_flr hp hq0 hf c.hr1 hm0 hu0 hmf hP hD hv0 hΛ (by linarith)

set_option maxHeartbeats 2000000 in
/-- k = j: inequality (4) -/
theorem eq4_of_kj (c : Ctx F s t) (hkj : Gm x 1 2 = Gm x 0 2) :
    Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) ≤ Yf x 5 0 * (Gm x 0 0 - Gm x 0 1) := by
  by_contra h4
  push Not at h4
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have hfr := f_lt_r c
  have hp := A95.hp3 F
  have hr1 := c.hr1
  have Δne := det3_e026_ne F
  have n8 := n8_posb F (yf31_pos F) c.hr c.hJ hp
  have n2C := n2_C_neg F c.hde (yf52_pos F)
  have f2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f4 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f6 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have f4' : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have f8' : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have n8' := n8; rw [F.inner_sub] at n8'
  have n2' := n2C; rw [F.inner_sub] at n2'
  have hSu := c.su_gm
  obtain ⟨z, hz, hall⟩ := small_list
    [(-F.f 3 (x 2), -(F.f 3 (x 6) - F.f 3 (x 1))),
     (-F.f 4 (x 2), F.f 4 (x 1)),
     (-F.f 6 (x 0), F.f 6 (x 6) - F.f 6 (x 1)),
     (F.f 8 (x 0) - F.f 8 (x 2), F.f 8 (x 1)),
     (Yf x 3 2 - Yf x 5 2, Yf x 3 0 - Yf x 5 0),
     (1 - Yf x 3 2, -Yf x 3 0),
     (Gm x 1 1 - Gm x 0 1, Gm x 1 2 - Gm x 2 2),
     (Yf x 5 1 * (Gm x 1 1 - Gm x 0 1) - Yf x 5 0 * (Gm x 0 0 - Gm x 0 1),
        Yf x 5 0 * Gm x 0 2 + Yf x 5 1 * Gm x 1 2 + (Yf x 5 2 - 1) * Gm x 2 2),
     (Yf x 3 1 * (Gm x 1 1 - Gm x 0 1) - Yf x 3 0 * (Gm x 0 0 - Gm x 0 1),
        Yf x 3 0 * Gm x 0 2 + Yf x 3 1 * Gm x 1 2 + (Yf x 3 2 - 1) * Gm x 2 2)]
    (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [hkj] at hSu; linarith)
  have hall' := hall z hz le_rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall'
  obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8, h9⟩ := hall'
  rw [hkj] at h7 h8 h9
  have hΔ := mul_self_pos.2 Δne
  have eB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  have key := A79.split12536 F c.hCR (xs := 1) (y := 1) (f := z) one_pos one_pos hz
    (W := (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + z • (x 6 - x 1)) rfl
    (by rw [nW99, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
        linarith only [mul_pos hz (neg_pos.2 n2')])
    (by rw [nW99, F.zero 3 0 (by decide)]; linarith only [h1])
    (by rw [nW99, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; linarith only [h2])
    (by rw [nW99, F.zero 6 2 (by decide)]; linarith only [h3])
    (by rw [nW99, F.zero 8 6 (by decide)]; linarith only [h4'])
    (by rw [det3_cc (x3_eq F) eB rfl]; linarith only [mul_pos h5 hΔ])
    (by rw [det3_cc (x6x3_eq F) eB rfl]; linarith only [mul_pos h6 hΔ])
    (by
      rw [show x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) by
        module, ipc, hkj]
      linarith only [h7])
    (by rw [x5_eq F, ipc, hkj]; linarith only [h8])
    (by rw [u_eq F, ipc, hkj]; linarith only [h9])
    (by
      have e := ipc x 0 0 1 (-1) 1 z
      have e0 : (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) = x 6 - x 1 := by
        module
      rw [e0] at e
      rw [e, hkj]
      linarith only [mul_pos hz g22])
  exact A48b.noSplit_of_dom F c.hCR key

/-! ### ineq5 helpers (suffix 5) -/

/-- the open convex region of views `T(q) = -A + q.1 B + q.2 C` (A91 `Omega`, without the upper bound on `q.2`). -/
noncomputable def Omega5 (F : S0xFac 9 s0x_S24 x) : Set (ℝ × ℝ) :=
  A91.Hneg (fun q => -q.1) ∩ A91.Hneg (fun q => -q.2) ∩
  A91.Hneg (fun q => ⟪F.N 2, A91.Tp x q⟫) ∩
  A91.Hneg (fun q => ⟪F.N 3, A91.Tp x q⟫) ∩ A91.Hneg (fun q => ⟪F.N 4, A91.Tp x q⟫) ∩
  A91.Hneg (fun q => ⟪F.N 8, A91.Tp x q⟫) ∩
  A91.Hneg (fun q => ⟪x 6 - x 1, A91.Tp x q⟫) ∩ A91.Hneg (fun q => -⟪x 2 - x 1, A91.Tp x q⟫)

private theorem Omega5_open (F : S0xFac 9 s0x_S24 x) : IsOpen (Omega5 F) :=
  A91.Hneg_open A91.aff_neg_fst |>.inter (A91.Hneg_open A91.aff_neg_snd)
    |>.inter (A91.Hneg_open (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_open (A91.inner_Tp_aff _ x))
    |>.inter (A91.Hneg_open (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_open (A91.inner_Tp_aff _ x))
    |>.inter (A91.Hneg_open (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_open (A91.aff_neg_inner _ x))

private theorem Omega5_convex (F : S0xFac 9 s0x_S24 x) : Convex ℝ (Omega5 F) :=
  A91.Hneg_convex A91.aff_neg_fst |>.inter (A91.Hneg_convex A91.aff_neg_snd)
    |>.inter (A91.Hneg_convex (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_convex (A91.inner_Tp_aff _ x))
    |>.inter (A91.Hneg_convex (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_convex (A91.inner_Tp_aff _ x))
    |>.inter (A91.Hneg_convex (A91.inner_Tp_aff _ x)) |>.inter (A91.Hneg_convex (A91.aff_neg_inner _ x))

private theorem mem5 (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) (hX : 0 < q.1) (hY : 0 < q.2)
    (n2 : ⟪F.N 2, A91.Tp x q⟫ < 0) (n3 : ⟪F.N 3, A91.Tp x q⟫ < 0) (n4 : ⟪F.N 4, A91.Tp x q⟫ < 0)
    (n8 : ⟪F.N 8, A91.Tp x q⟫ < 0) (z6 : ⟪x 6 - x 1, A91.Tp x q⟫ < 0)
    (z2 : 0 < ⟪x 2 - x 1, A91.Tp x q⟫) : q ∈ Omega5 F :=
  ⟨⟨⟨⟨⟨⟨⟨(show -q.1 < 0 by linarith), (show -q.2 < 0 by linarith)⟩, n2⟩, n3⟩, n4⟩, n8⟩, z6⟩,
    (show -⟪x 2 - x 1, A91.Tp x q⟫ < 0 by linarith)⟩

private theorem tpv5 (q : ℝ × ℝ) :
    A91.Tp x q = (-1 : ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by
  unfold A91.Tp; module

private theorem facv5 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (q : ℝ × ℝ) :
    ⟪F.N t, A91.Tp x q⟫ = -(F.f t (x 0) - F.f t (x 1)) + q.1 * (F.f t (x 2) - F.f t (x 1)) +
      q.2 * (F.f t (x 6) - F.f t (x 1)) := by
  rw [tpv5, nW99]; ring

private theorem ipT5 (a0 a1 a2 : ℝ) (q : ℝ × ℝ) :
    ⟪a0 • (x 0 - x 1) + a1 • (x 2 - x 1) + a2 • (x 6 - x 1), A91.Tp x q⟫ =
      a0 * (-1) * Gm x 0 0 + (a0 * q.1 + a1 * (-1)) * Gm x 0 1 + (a0 * q.2 + a2 * (-1)) * Gm x 0 2 +
      a1 * q.1 * Gm x 1 1 + (a1 * q.2 + a2 * q.1) * Gm x 1 2 + a2 * q.2 * Gm x 2 2 := by
  rw [tpv5, ipc]

private theorem z6g5 (q : ℝ × ℝ) :
    ⟪x 6 - x 1, A91.Tp x q⟫ = -Gm x 0 2 + q.1 * Gm x 1 2 + q.2 * Gm x 2 2 := by
  have h := ipT5 (x := x) 0 0 1 q
  have e0 : (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) = x 6 - x 1 := by
    module
  rw [e0] at h; rw [h]; ring

private theorem z2g5 (q : ℝ × ℝ) :
    ⟪x 2 - x 1, A91.Tp x q⟫ = -Gm x 0 1 + q.1 * Gm x 1 1 + q.2 * Gm x 1 2 := by
  have h := ipT5 (x := x) 0 1 0 q
  have e0 : (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) = x 2 - x 1 := by
    module
  rw [e0] at h; rw [h]; ring

private theorem uTg5 (F : S0xFac 9 s0x_S24 x) (q : ℝ × ℝ) :
    ⟪x 3 - x 6, A91.Tp x q⟫ =
      -(Yf x 3 0 * Gm x 0 0 + Yf x 3 1 * Gm x 0 1 + (Yf x 3 2 - 1) * Gm x 0 2) +
      q.1 * (Yf x 3 0 * Gm x 0 1 + Yf x 3 1 * Gm x 1 1 + (Yf x 3 2 - 1) * Gm x 1 2) +
      q.2 * (Yf x 3 0 * Gm x 0 2 + Yf x 3 1 * Gm x 1 2 + (Yf x 3 2 - 1) * Gm x 2 2) := by
  rw [u_eq F, ipT5]; ring

/-- `N8 . A > 0` and `N8 . B < 0` -/
private theorem n8AB5 (F : S0xFac 9 s0x_S24 x) (hq : 0 < Yf x 3 1) (hr : Yf x 3 2 ≤ 1)
    (hJ : J8 F < 0) (hp : 0 < Yf x 3 0) :
    0 < F.f 8 (x 0) - F.f 8 (x 1) ∧ F.f 8 (x 2) - F.f 8 (x 1) < 0 := by
  have c8 : 0 < -F.f 8 (x 1) := neg_pos.2 (F.neg 8 1 (by decide))
  have h3 := F.inner_sub 8 3 1
  have h6 := F.inner_sub 8 6 1
  rw [F.zero 8 3 (by decide), zero_sub] at h3
  rw [F.zero 8 6 (by decide), zero_sub] at h6
  have hB : ⟪F.N 8, x 2 - x 1⟫ = J8 F * (-F.f 8 (x 1)) := by
    unfold J8; rw [div_mul_cancel₀ _ c8.ne']
  have hxi := a88_xi_eq F 3
  have e3 : ⟪F.N 8, x 3 - x 1⟫ = Yf x 3 0 * ⟪F.N 8, x 0 - x 1⟫ + Yf x 3 1 * ⟪F.N 8, x 2 - x 1⟫ +
      Yf x 3 2 * ⟪F.N 8, x 6 - x 1⟫ := by
    rw [hxi]; simp only [inner_add_right, real_inner_smul_right]
  rw [hB] at e3
  have hA : 0 < ⟪F.N 8, x 0 - x 1⟫ := by
    by_contra hneg; push Not at hneg
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hp.le hneg,
      mul_pos hq (mul_pos (neg_pos.2 hJ) c8), mul_nonneg (sub_nonneg.2 hr) c8.le, h3, h6, e3, hp,
      hneg, hq, hJ, c8, hr]
  have h0 := F.inner_sub 8 0 1
  have h2 := F.inner_sub 8 2 1
  refine ⟨by linarith only [hA, h0, hB, h2, hJ, c8], by linarith only [mul_pos (neg_pos.2 hJ) c8, hA, h0, hB, h2, hJ, c8]⟩

/-- closer (a): `n6 > 0`, `u . T < 0` on `Omega5` gives rim `12536` -/
theorem closer5_pos (c : Ctx F s t) (q : ℝ × ℝ) (hq : q ∈ Omega5 F) (h6 : 0 < ⟪F.N 6, A91.Tp x q⟫)
    (hB : ⟪x 3 - x 6, A91.Tp x q⟫ < 0) : Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, n2⟩, n3⟩, n4⟩, n8⟩, z6⟩, z2⟩ := hq
  simp only [A91.Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z6 z2
  have hW : A91.Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by
    simp [A91.Tp]
  obtain ⟨n0, n1, n5, n7⟩ := A70.auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.hCR)) hW
  refine ⟨5, inferInstance, A79.rimN12536, {5, 6, 7}, {0, 1, 2, 3, 4, 8}, A91.Tp x q, 0, 0, by norm_num,
    A79.rimN12536_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact Or.inl (by assumption)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith only [n0, n1, n2, n3, n4, n8])
  · have := A91.robUniLex_five (fun i => ⟪x (A79.rimN12536 i), A91.Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [A79.rimN12536, inner_sub_left] at hB ⊢
      show ⟪x 3, A91.Tp x q⟫ < ⟪x 6, A91.Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z6
      show ⟪x 6, A91.Tp x q⟫ < ⟪x 1, A91.Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, A91.Tp x q⟫ < ⟪x 2, A91.Tp x q⟫
      linarith

/-- closer (b): `n6 < 0`, `u . T > 0` on `Omega5` gives rim `1236` -/
theorem closer5_neg (c : Ctx F s t) (q : ℝ × ℝ) (hq : q ∈ Omega5 F) (h6 : ⟪F.N 6, A91.Tp x q⟫ < 0)
    (hB : 0 < ⟪x 3 - x 6, A91.Tp x q⟫) : Gen.LexAny F := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hX, hY⟩, n2⟩, n3⟩, n4⟩, n8⟩, z6⟩, z2⟩ := hq
  simp only [A91.Hneg, Set.mem_ofPred_eq] at hX hY n2 n3 n4 n8 z6 z2
  have hW : A91.Tp x q = -(1:ℝ) • (x 0 - x 1) + q.1 • (x 2 - x 1) + q.2 • (x 6 - x 1) := by
    simp [A91.Tp]
  obtain ⟨n0, n1, n5, n7⟩ := A70.auto_facets F one_pos (by linarith) (by linarith)
    (A581.n7_tilt F (B17Bridge.w_pos c.hCR)) hW
  refine ⟨4, inferInstance, A91.rim1236, {5, 7}, {0, 1, 2, 3, 4, 6, 8}, A91.Tp x q, 0, 0, by norm_num,
    A91.rim1236_inj, by decide, ?_, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact Or.inl (by assumption)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl (by linarith only [n0, n1, n2, n3, n4, h6, n8])
  · have := A91.robUniLex_four (fun i => ⟪x (A91.rim1236 i), A91.Tp x q⟫) ?_ ?_ ?_
    · simpa using this
    · simp only [inner_sub_left] at z6
      show ⟪x 6, A91.Tp x q⟫ < ⟪x 1, A91.Tp x q⟫
      linarith
    · simp only [inner_sub_left] at z2
      show ⟪x 1, A91.Tp x q⟫ < ⟪x 2, A91.Tp x q⟫
      linarith
    · simp only [inner_sub_left] at hB
      show ⟪x 6, A91.Tp x q⟫ < ⟪x 3, A91.Tp x q⟫
      linarith

private theorem sign5 (c : Ctx F s t) : ∀ q ∈ Omega5 F,
    0 ≤ ⟪F.N 6, A91.Tp x q⟫ * ⟪x 3 - x 6, A91.Tp x q⟫ := by
  have hL : ¬ Gen.LexAny F := c.hCR.2.1.1.2.2.2.1
  intro q hq
  by_contra h
  push Not at h
  rcases lt_trichotomy ⟪F.N 6, A91.Tp x q⟫ 0 with h1 | h1 | h1
  · exact hL (closer5_neg c q hq h1 (by nlinarith [mul_pos_of_neg_of_neg h1 h1]))
  · rw [h1] at h; simp at h
  · exact hL (closer5_pos c q hq h1 (by by_contra h2; push Not at h2; nlinarith))

/-- no coincidence: `u . T` is not a nonzero multiple of `n6` (A91 `no_coincide`) -/
private theorem no_coincide5 (c : Ctx F s t) :
    ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, ⟪x 3 - x 6, A91.Tp x q⟫ ≠ k * ⟪F.N 6, A91.Tp x q⟫ := by
  have hg : ¬ (0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ Guard x) := fun h => h.elim (fun h => by linarith [c.huv]) c.hG
  intro k hk
  by_contra hall
  push Not at hall
  have lin : ∀ q : ℝ × ℝ, ⟪x 3 - x 6, A91.Tp x q⟫ = k * ⟪F.N 6, A91.Tp x q⟫ := hall
  have tp : ∀ (v : ℝ³) (q : ℝ × ℝ), ⟪v, A91.Tp x q⟫ =
      -⟪v, x 0 - x 1⟫ + q.1 * ⟪v, x 2 - x 1⟫ + q.2 * ⟪v, x 6 - x 1⟫ := by
    intro v q
    simp only [A91.Tp, inner_add_right, real_inner_smul_right, inner_neg_right]
  have l0 := lin (0, 0)
  have l1 := lin (1, 0)
  have l2 := lin (0, 1)
  rw [tp, tp] at l0 l1 l2
  simp only [zero_mul, add_zero, one_mul] at l0 l1 l2
  have hA : ⟪x 3 - x 6, x 0 - x 1⟫ = k * ⟪F.N 6, x 0 - x 1⟫ := by linarith
  have hB : ⟪x 3 - x 6, x 2 - x 1⟫ = k * ⟪F.N 6, x 2 - x 1⟫ := by linarith
  have hC : ⟪x 3 - x 6, x 6 - x 1⟫ = k * ⟪F.N 6, x 6 - x 1⟫ := by linarith
  have hv : ∀ v : Fin 7, ⟪x 3 - x 6, x v - x 1⟫ = k * (F.f 6 (x v) - F.f 6 (x 1)) := by
    intro v
    rw [← F.inner_sub, Cell2LC.hrep x F v]
    simp only [inner_add_right, real_inner_smul_right, hA, hB, hC]; ring
  have f3 := F.zero 6 3 (by decide)
  have f0 := F.neg 6 0 (by decide)
  have f1 := F.neg 6 1 (by decide)
  have f6 := F.neg 6 6 (by decide)
  have h3 := hv 3
  have h0 := hv 0
  have h6 := hv 6
  have hww : ⟪x 3 - x 6, x 3 - x 6⟫ = ⟪x 3 - x 6, x 3 - x 1⟫ - ⟪x 3 - x 6, x 6 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have hk0 : 0 < k := by
    rcases lt_or_gt_of_ne hk with h | h
    · exfalso
      nlinarith only [real_inner_self_nonneg (x := x 3 - x 6), mul_pos_of_neg_of_neg h f6, h3, h6,
        hww, h, f6, f3]
    · exact h
  apply hg
  right
  have c3 : ⟪x 3, x 3 - x 6⟫ = ⟪x 3 - x 6, x 3⟫ := real_inner_comm _ _
  have c0 : ⟪x 0, x 3 - x 6⟫ = ⟪x 3 - x 6, x 0⟫ := real_inner_comm _ _
  have c1 : ⟪x 1, x 3 - x 6⟫ = ⟪x 3 - x 6, x 1⟫ := real_inner_comm _ _
  have d3 : ⟪x 3 - x 6, x 3 - x 1⟫ = ⟪x 3 - x 6, x 3⟫ - ⟪x 3 - x 6, x 1⟫ := inner_sub_right _ _ _
  have d0 : ⟪x 3 - x 6, x 0 - x 1⟫ = ⟪x 3 - x 6, x 0⟫ - ⟪x 3 - x 6, x 1⟫ := inner_sub_right _ _ _
  refine ⟨?_, ?_⟩
  · rw [c3, c0]; nlinarith only [mul_pos hk0 (neg_pos.2 f0), h3, h0, d3, d0, hk0, f0, f3]
  · rw [c3, c1]; nlinarith only [mul_pos hk0 (neg_pos.2 f1), h3, d3, hk0, f1, f3]

set_option maxHeartbeats 4000000 in
private theorem P0_5 (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2) :
    ∃ p0 ∈ Omega5 F, 0 < ⟪F.N 6, A91.Tp x p0⟫ ∧ 0 < ⟪x 3 - x 6, A91.Tp x p0⟫ := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  obtain ⟨e00, e01, e02, e11, e12, e22⟩ := gm_inner x
  have hp := A95.hp3 F
  have hq0 := yf31_pos F
  have g12n : Gm x 1 2 < 0 := by linarith
  have cs : Gm x 1 2 * Gm x 1 2 ≤ Gm x 1 1 * Gm x 2 2 := by
    rw [e11, e12, e22]; exact real_inner_mul_inner_self_le (x 2 - x 1) (x 6 - x 1)
  have f21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have f42 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f81 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have z20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have z30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have z46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  have z86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have z62 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have n8p := n8_posb F (yf31_pos F) c.hr c.hJ hp
  rw [F.inner_sub] at n8p
  obtain ⟨A8, B8⟩ := n8AB5 F hq0 c.hr c.hJ hp
  have hSu := c.su_gm
  obtain ⟨z0, hz0, hall0⟩ := small_list
    [(Gm x 0 2 - Gm x 1 2, -Gm x 2 2),
     (-Gm x 0 1 + Gm x 1 1, Gm x 1 2),
     (-F.f 3 (x 2), -(F.f 3 (x 6) - F.f 3 (x 1))),
     (-F.f 4 (x 2), F.f 4 (x 1)),
     (F.f 8 (x 0) - F.f 8 (x 2), F.f 8 (x 1)),
     (-F.f 6 (x 0), F.f 6 (x 6) - F.f 6 (x 1)),
     (Yf x 3 1 * Gm x 1 1 - Yf x 3 0 * Gm x 0 0 + (Yf x 3 0 - Yf x 3 1) * Gm x 0 1 +
        (1 - Yf x 3 2) * Gm x 0 2 + (Yf x 3 2 - 1) * Gm x 1 2, (Yf x 3 0 * Gm x 0 2 + Yf x 3 1 * Gm x 1 2 + (Yf x 3 2 - 1) * Gm x 2 2))]
    (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith
      · linarith)
  have hall0' := hall0 z0 hz0 le_rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hall0'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hall0'
  have p0mem : ((1 : ℝ), z0) ∈ Omega5 F := by
    refine mem5 F _ (by norm_num) hz0 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [facv5, z20, z22]; dsimp only; linarith only [mul_pos hz0 (neg_pos.2 n2C)]
    · rw [facv5, z30]; dsimp only; linarith only [h3]
    · rw [facv5, z40, z46]; dsimp only; linarith only [h4]
    · rw [facv5, z86]; dsimp only; linarith only [h5]
    · rw [z6g5]; dsimp only; linarith only [h1]
    · rw [z2g5]; dsimp only; linarith only [h2]
  have p0f : 0 < ⟪F.N 6, A91.Tp x ((1 : ℝ), z0)⟫ := by
    rw [facv5, z62]; dsimp only; linarith only [h6]
  have p0g : 0 < ⟪x 3 - x 6, A91.Tp x ((1 : ℝ), z0)⟫ := by
    rw [uTg5 F]; dsimp only; linarith only [h7]
  exact ⟨_, p0mem, p0f, p0g⟩

set_option maxHeartbeats 4000000 in
theorem nearP5 (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2) (ℓ : ℝ × ℝ → ℝ) (hℓ : A91.IsAff ℓ)
    (hneg : ℓ (Gm x 0 2 / Gm x 1 2, 0) < 0) : ∃ q ∈ Omega5 F, ℓ q < 0 := by
  obtain ⟨α, β, γ, hl⟩ := hℓ
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  obtain ⟨e00, e01, e02, e11, e12, e22⟩ := gm_inner x
  have hp := A95.hp3 F
  have hq0 := yf31_pos F
  have g12n : Gm x 1 2 < 0 := by linarith
  have cs : Gm x 1 2 * Gm x 1 2 ≤ Gm x 1 1 * Gm x 2 2 := by
    rw [e11, e12, e22]; exact real_inner_mul_inner_self_le (x 2 - x 1) (x 6 - x 1)
  have f21 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f31 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f32 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f41 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have f42 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f81 : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have f60 : F.f 6 (x 0) < 0 := F.neg 6 0 (by decide)
  have z20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have z22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  have z30 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have z46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  have z86 : F.f 8 (x 6) = 0 := F.zero 8 6 (by decide)
  have z62 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have n2C : F.f 2 (x 6) - F.f 2 (x 1) < 0 := by
    have := n2_C_neg F c.hde (yf52_pos F); rwa [F.inner_sub] at this
  have n8p := n8_posb F (yf31_pos F) c.hr c.hJ hp
  rw [F.inner_sub] at n8p
  obtain ⟨A8, B8⟩ := n8AB5 F hq0 c.hr c.hJ hp
  have hSu := c.su_gm
  set a : ℝ := Gm x 0 2 / Gm x 1 2 with ha
  have ha0 : 0 ≤ a := div_nonneg_of_nonpos (by linarith) g12n.le
  have ha1 : a < 1 := by rw [ha, div_lt_one_of_neg g12n]; exact hk
  have hag : a * Gm x 1 2 = Gm x 0 2 := by rw [ha]; exact div_mul_cancel₀ _ g12n.ne
  set μ : ℝ := -Gm x 1 2 / (2 * Gm x 2 2) with hμ
  have hμ0 : 0 < μ := by rw [hμ]; apply div_pos <;> linarith
  have hμg : μ * Gm x 2 2 = -Gm x 1 2 / 2 := by rw [hμ]; field_simp
  have hμg2 : (Gm x 1 1 + μ * Gm x 1 2) * (2 * Gm x 2 2) = 2 * Gm x 1 1 * Gm x 2 2 - Gm x 1 2 ^ 2 := by
    rw [hμ]; field_simp; ring
  have hcoef : 0 < Gm x 1 1 + μ * Gm x 1 2 := by
    by_contra h; push Not at h
    linarith only [cs, hμg2, mul_pos g11 g22, mul_nonneg (neg_nonneg.2 h) (by linarith : (0:ℝ) ≤ 2 * Gm x 2 2)]
  rw [hl] at hneg
  obtain ⟨e, he, halle⟩ := small_list
    [(-((1 - a) * F.f 3 (x 1) + a * F.f 3 (x 2)),
        -(-F.f 3 (x 1) + F.f 3 (x 2) + μ * (F.f 3 (x 6) - F.f 3 (x 1)))),
     (-((1 - a) * F.f 4 (x 1) + a * F.f 4 (x 2)), -(-F.f 4 (x 1) + F.f 4 (x 2) - μ * F.f 4 (x 1))),
     (F.f 8 (x 0) - F.f 8 (x 1) - a * (F.f 8 (x 2) - F.f 8 (x 1)),
        -((F.f 8 (x 2) - F.f 8 (x 1)) - μ * F.f 8 (x 1))),
     (-(α + β * a), -(β + γ * μ)),
     (1 - a, -1)]
    (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · linarith only [mul_pos (sub_pos.2 ha1) (neg_pos.2 f31), mul_nonneg ha0 (neg_nonneg.2 f32.le)]
      · linarith only [mul_pos (sub_pos.2 ha1) (neg_pos.2 f41), mul_nonneg ha0 (neg_nonneg.2 f42.le)]
      · linarith only [A8, mul_nonneg ha0 (neg_nonneg.2 B8.le)]
      · linarith only [hneg]
      · exact sub_pos.2 ha1)
  have hq' := halle e he le_rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq'
  obtain ⟨k3, k4, k8, kg, ke⟩ := hq'
  have hμe : μ * e * Gm x 2 2 = -Gm x 1 2 * e / 2 := by linear_combination e * hμg
  have qmem : (a + e, μ * e) ∈ Omega5 F := by
    refine mem5 F _ (by dsimp only; exact add_pos_of_nonneg_of_pos ha0 he) (by dsimp only; positivity) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [facv5, z20, z22]; dsimp only
      linarith only [mul_pos (by linarith only [ke] : 0 < 1 - (a + e)) (neg_pos.2 f21), mul_pos (mul_pos hμ0 he) (neg_pos.2 n2C)]
    · rw [facv5, z30]; dsimp only; linarith only [k3]
    · rw [facv5, z40, z46]; dsimp only; linarith only [k4]
    · rw [facv5, z86]; dsimp only; linarith only [k8]
    · rw [z6g5]; dsimp only; linarith only [hμe, hag, mul_pos he (neg_pos.2 g12n)]
    · rw [z2g5]; dsimp only
      linarith only [g01, mul_nonneg ha0 g11.le, mul_pos he hcoef]
  exact ⟨(a + e, μ * e), qmem, by rw [hl]; dsimp only; linarith only [kg]⟩

set_option maxHeartbeats 4000000 in
/-- k > j: inequality (5), `p (g k + i j) <= q (i k + j X)` (A93 1c, open-sector LexAny + closure). -/
theorem ineq5 (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2) :
    Yf x 3 0 * (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) ≤
      Yf x 3 1 * (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have g12n : Gm x 1 2 < 0 := by linarith
  obtain ⟨p0, p0mem, p0f, p0g⟩ := P0_5 c hk
  have hnn := A91.g_nonneg (Omega5_open F) (Omega5_convex F) (A91.inner_Tp_aff (F.N 6) x)
    (A91.inner_Tp_aff (x 3 - x 6) x) (sign5 c) p0mem p0f p0g (no_coincide5 c)
  have hag : (Gm x 0 2 / Gm x 1 2) * Gm x 1 2 = Gm x 0 2 := div_mul_cancel₀ _ g12n.ne
  have hP : ⟪x 3 - x 6, A91.Tp x (Gm x 0 2 / Gm x 1 2, 0)⟫ < 0 := by
    rw [uTg5 F]; dsimp only
    have key : (-(Yf x 3 0 * Gm x 0 0 + Yf x 3 1 * Gm x 0 1 + (Yf x 3 2 - 1) * Gm x 0 2) +
        (Gm x 0 2 / Gm x 1 2) * (Yf x 3 0 * Gm x 0 1 + Yf x 3 1 * Gm x 1 1 + (Yf x 3 2 - 1) * Gm x 1 2) +
        0 * (Yf x 3 0 * Gm x 0 2 + Yf x 3 1 * Gm x 1 2 + (Yf x 3 2 - 1) * Gm x 2 2)) * Gm x 1 2 =
        Yf x 3 0 * (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) -
        Yf x 3 1 * (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1) := by
      linear_combination (Yf x 3 0 * Gm x 0 1 + Yf x 3 1 * Gm x 1 1 + (Yf x 3 2 - 1) * Gm x 1 2) * hag
    by_contra h; push Not at h
    have := mul_nonneg h (neg_nonneg.2 g12n.le)
    linarith only [hneg, key, this]
  obtain ⟨q, hq, hlt⟩ := nearP5 c hk _ (A91.inner_Tp_aff (x 3 - x 6) x) hP
  have := hnn q hq
  linarith

/-- the fact `ineq6` needs: `k * n6(T0) >= 0` at `T0 = -A + (j/k) B` (same closure, roles of `n6`, `u.T` swapped) -/
theorem n6T0_6 (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2) :
    0 ≤ Gm x 1 2 * (F.f 6 (x 0) - F.f 6 (x 1)) + Gm x 0 2 * F.f 6 (x 1) := by
  by_contra hneg
  push Not at hneg
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g12n : Gm x 1 2 < 0 := by linarith
  obtain ⟨p0, p0mem, p0f, p0g⟩ := P0_5 c hk
  have hno : ∀ k : ℝ, k ≠ 0 → ∃ q : ℝ × ℝ, ⟪F.N 6, A91.Tp x q⟫ ≠ k * ⟪x 3 - x 6, A91.Tp x q⟫ := by
    intro k hk0
    obtain ⟨q, hq⟩ := no_coincide5 c k⁻¹ (inv_ne_zero hk0)
    refine ⟨q, fun h => hq ?_⟩
    rw [h]; field_simp
  have hnn := A91.g_nonneg (Omega5_open F) (Omega5_convex F) (A91.inner_Tp_aff (x 3 - x 6) x)
    (A91.inner_Tp_aff (F.N 6) x) (fun q hq => by have := sign5 c q hq; linarith [mul_comm ⟪F.N 6, A91.Tp x q⟫ ⟪x 3 - x 6, A91.Tp x q⟫])
    p0mem p0g p0f hno
  have hag : (Gm x 0 2 / Gm x 1 2) * Gm x 1 2 = Gm x 0 2 := div_mul_cancel₀ _ g12n.ne
  have z62 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have hP : ⟪F.N 6, A91.Tp x (Gm x 0 2 / Gm x 1 2, 0)⟫ < 0 := by
    rw [facv5, z62]; dsimp only
    have key : (-(F.f 6 (x 0) - F.f 6 (x 1)) + (Gm x 0 2 / Gm x 1 2) * (0 - F.f 6 (x 1)) + 0 * (F.f 6 (x 6) - F.f 6 (x 1))) * Gm x 1 2 =
        -(Gm x 1 2 * (F.f 6 (x 0) - F.f 6 (x 1)) + Gm x 0 2 * F.f 6 (x 1)) := by
      linear_combination (-(F.f 6 (x 1))) * hag
    by_contra h; push Not at h
    have := mul_nonneg h (neg_nonneg.2 g12n.le)
    linarith only [hneg, key, this]
  obtain ⟨q, hq, hlt⟩ := nearP5 c hk _ (A91.inner_Tp_aff (F.N 6) x) hP
  have := hnn q hq
  linarith

private theorem small_one6 (a b c : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b) ∨ (a = 0 ∧ b = 0 ∧ 0 < c)) :
    ∃ z0 : ℝ, 0 < z0 ∧ ∀ z : ℝ, 0 < z → z ≤ z0 → 0 < a + b * z + c * z ^ 2 := by
  rcases h with ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩
  · refine ⟨min 1 (a / (|b| + |c| + 1)), lt_min one_pos (div_pos ha (by positivity)), ?_⟩
    intro z hz hle
    have h1 : z ≤ 1 := hle.trans (min_le_left _ _)
    have h2 : z ≤ a / (|b| + |c| + 1) := hle.trans (min_le_right _ _)
    have h3 : z * (|b| + |c| + 1) ≤ a := (le_div_iff₀ (by positivity)).1 h2
    linarith only [mul_le_mul_of_nonneg_left (neg_abs_le b) hz.le,
      mul_le_mul_of_nonneg_left (neg_abs_le c) (sq_nonneg z),
      mul_nonneg (mul_nonneg hz.le (sub_nonneg.2 h1)) (abs_nonneg c), hz, h3, h1]
  · refine ⟨b / (|c| + 1), div_pos hb (by positivity), ?_⟩
    intro z hz hle
    have h3 : z * (|c| + 1) ≤ b := (le_div_iff₀ (by positivity)).1 hle
    have h4 : 0 < b + c * z := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le c) hz.le]
    nlinarith [mul_pos hz h4]
  · exact ⟨1, one_pos, fun z hz _ => by nlinarith [mul_pos hc (pow_pos hz 2)]⟩

private theorem small_many6 (l : List (ℝ × ℝ × ℝ))
    (h : ∀ t ∈ l, 0 < t.1 ∨ (t.1 = 0 ∧ 0 < t.2.1) ∨ (t.1 = 0 ∧ t.2.1 = 0 ∧ 0 < t.2.2)) :
    ∃ z0 : ℝ, 0 < z0 ∧ ∀ z : ℝ, 0 < z → z ≤ z0 → ∀ t ∈ l, 0 < t.1 + t.2.1 * z + t.2.2 * z ^ 2 := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ _ _ t ht => absurd ht (by simp)⟩
  | cons hd tl ih =>
    obtain ⟨z0, hz0, hall⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨z1, hz1, hone⟩ := small_one6 _ _ _ (h hd (List.mem_cons_self ..))
    refine ⟨min z0 z1, lt_min hz0 hz1, ?_⟩
    intro z hz hle t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hone z hz (hle.trans (min_le_right _ _))
    · exact hall z hz (hle.trans (min_le_left _ _)) t ht

private theorem gram_det6 (a b c : ℝ³) : det3 a b c ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ * ⟪c, c⟫ +
    2 * ⟪a, b⟫ * ⟪b, c⟫ * ⟪c, a⟫ - ⟪a, a⟫ * ⟪b, c⟫ ^ 2 - ⟪b, b⟫ * ⟪c, a⟫ ^ 2 -
    ⟪c, c⟫ * ⟪a, b⟫ ^ 2 := by
  simp only [det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- Gram determinant of the frame `A, B, C` is positive. -/
private theorem gram_pos6 (F : S0xFac 9 s0x_S24 x) :
    0 < Gm x 0 0 * Gm x 1 1 * Gm x 2 2 + 2 * Gm x 0 1 * Gm x 1 2 * Gm x 0 2 -
      Gm x 0 0 * Gm x 1 2 ^ 2 - Gm x 1 1 * Gm x 0 2 ^ 2 - Gm x 2 2 * Gm x 0 1 ^ 2 := by
  obtain ⟨g00, g01, g02, g11, g12, g22⟩ := gm_inner x
  have h := gram_det6 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)
  rw [real_inner_comm (x 0 - x 1) (x 6 - x 1)] at h
  rw [← g00, ← g01, ← g02, ← g11, ← g12, ← g22] at h
  have hne := det3_e026_ne F
  have : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  rw [h] at this
  linarith

private theorem alg6 {g X Y i j k p q d e : ℝ} (g00 : 0 < g) (g11 : 0 < X) (g22 : 0 < Y) (hi0 : 0 ≤ i)
    (hj0 : 0 ≤ j) (hk0 : 0 < k)
    (hdet : 0 < g * X * Y + 2 * (-i) * (-k) * (-j) - g * (-k) ^ 2 - X * (-j) ^ 2 - Y * (-i) ^ 2)
    (hp : 0 < p) (hd : 0 < d) (h5 : p * (g * k + i * j) ≤ q * (i * k + j * X))
    (h6 : d * (g * k + i * j) ≤ e * (i * k + j * X)) :
    0 < X * Y - k ^ 2 ∧ 0 < g * k + i * j ∧ 0 < i * k + j * X ∧
    0 < q * (X * Y - k ^ 2) - p * (i * Y + j * k) ∧
    0 < e * (X * Y - k ^ 2) - d * (i * Y + j * k) := by
  have hD : 0 < X * Y - k ^ 2 := by
    by_contra h; push Not at h
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos g00.le h,
      mul_nonneg (mul_nonneg hi0 hj0) hk0.le, mul_nonneg g11.le (sq_nonneg j),
      mul_nonneg g22.le (sq_nonneg i), hdet, g00, h, hi0, hj0, hk0, g11, g22]
  have hU : 0 < g * k + i * j := by linarith only [mul_pos g00 hk0, mul_nonneg hi0 hj0, g00, hk0, hi0, hj0]
  have hT0 : 0 ≤ i * k + j * X := by linarith only [mul_nonneg hi0 hk0.le, mul_nonneg hj0 g11.le, hi0, hk0, hj0, g11]
  have hT : 0 < i * k + j * X := by
    by_contra h; push Not at h
    have h0 : i * k + j * X = 0 := le_antisymm h hT0
    rw [h0] at h5
    linarith only [mul_pos hp hU, h5, hp, hU]
  have hiden : (g * k + i * j) * (X * Y - k ^ 2) - (i * Y + j * k) * (i * k + j * X) =
      k * (g * X * Y + 2 * (-i) * (-k) * (-j) - g * (-k) ^ 2 - X * (-j) ^ 2 - Y * (-i) ^ 2) := by
    ring
  have hkdet := mul_pos hk0 hdet
  refine ⟨hD, hU, hT, ?_, ?_⟩
  · by_contra h; push Not at h
    linarith only [mul_le_mul_of_nonneg_left h5 hD.le, mul_pos hp hkdet,
      mul_nonpos_of_nonneg_of_nonpos hT.le h, h5, hD, hp, hkdet, hT, h]
  · by_contra h; push Not at h
    linarith only [mul_le_mul_of_nonneg_left h6 hD.le, mul_pos hd hkdet,
      mul_nonpos_of_nonneg_of_nonpos hT.le h, h6, hD, hd, hkdet, hT, h]

set_option maxHeartbeats 4000000 in
/-- k > j: strict inequality (6) given (5) and `n6 (T0) >= 0` (zero-depth line split, A93 1c). -/
private theorem ineq6' (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2)
    (h5 : Yf x 3 0 * (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) ≤
      Yf x 3 1 * (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1))
    (hn6 : 0 ≤ Gm x 1 2 * (F.f 6 (x 0) - F.f 6 (x 1)) + Gm x 0 2 * F.f 6 (x 1)) :
    Yf x 5 1 * (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1) <
      Yf x 5 0 * (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) := by
  by_contra h6
  push Not at h6
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  have g22 := Gm22_pos (x := x) F
  have hdet := gram_pos6 F
  have hfr := f_lt_r c
  have hp := A95.hp3 F
  have hq0 := yf31_pos F
  have hd := yf50_pos F
  have he := yf51_pos F
  have hf := yf52_pos F
  have hr1 := c.hr1
  have Δne := det3_e026_ne F
  have hΔ := mul_self_pos.2 Δne
  have n8 := n8_posb F (yf31_pos F) c.hr c.hJ hp
  have n2C := n2_C_neg F c.hde (yf52_pos F)
  have f2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have f4 : F.f 4 (x 2) < 0 := F.neg 4 2 (by decide)
  have f2' : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have f3' : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have f4' : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
  have f6' : F.f 6 (x 1) < 0 := F.neg 6 1 (by decide)
  have f8' : F.f 8 (x 1) < 0 := F.neg 8 1 (by decide)
  have n8' := n8; rw [F.inner_sub] at n8'
  have n2' := n2C; rw [F.inner_sub] at n2'
  have j8 : F.f 8 (x 2) < F.f 8 (x 1) := by
    have := (j8_neg_iff F).1 c.hJ
    rw [F.inner_sub] at this; linarith
  have j6 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
  -- I8 > 0
  have I8 : 0 < F.f 8 (x 0) - F.f 8 (x 1) := by
    have e3 : F.f 8 (x 3) - F.f 8 (x 1) = Yf x 3 0 * (F.f 8 (x 0) - F.f 8 (x 1)) +
        Yf x 3 1 * (F.f 8 (x 2) - F.f 8 (x 1)) + Yf x 3 2 * (F.f 8 (x 6) - F.f 8 (x 1)) := by
      rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
    rw [F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e3
    by_contra h; push Not at h
    linarith only [mul_nonneg hp.le (neg_nonneg.2 h), mul_pos hq0 (sub_pos.2 j8),
      mul_pos (sub_pos.2 hr1) (neg_pos.2 f8'), e3, hp, h, hq0, j8, hr1, f8']
  obtain ⟨i, hi⟩ : ∃ i, Gm x 0 1 = -i := ⟨-Gm x 0 1, by ring⟩
  obtain ⟨j, hj⟩ : ∃ j, Gm x 0 2 = -j := ⟨-Gm x 0 2, by ring⟩
  obtain ⟨k, hk2⟩ : ∃ k, Gm x 1 2 = -k := ⟨-Gm x 1 2, by ring⟩
  obtain ⟨g, hg⟩ : ∃ g, Gm x 0 0 = g := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, Gm x 1 1 = X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Gm x 2 2 = Y := ⟨_, rfl⟩
  simp only [hi, hj, hk2, hg, hX, hY] at hdet h5 h6 hn6
  rw [hi] at g01
  rw [hj] at g02 hk
  rw [hk2] at g12 hk
  rw [hg] at g00
  rw [hX] at g11
  rw [hY] at g22
  have hi0 : 0 ≤ i := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hkj : j < k := by linarith
  have hk0 : 0 < k := by linarith
  have hkq : 0 < k - j := by linarith
  have h5' : Yf x 3 0 * (g * k + i * j) ≤ Yf x 3 1 * (i * k + j * X) := by linarith
  have h6' : Yf x 5 0 * (g * k + i * j) ≤ Yf x 5 1 * (i * k + j * X) := by linarith
  -- algebra
  obtain ⟨hD, hU, hT, hder3, hder5⟩ := alg6 g00 g11 g22 hi0 hj0 hk0 hdet hp hd h5' h6'
  -- choose z
  obtain ⟨z0, hz0, hall⟩ := small_many6
    [ -- n2
      ((j - k) * F.f 2 (x 1), Y * F.f 2 (x 1) + k * (F.f 2 (x 1) - F.f 2 (x 6)),
        F.f 2 (x 1) - F.f 2 (x 6)),
      -- n3
      (-k * F.f 3 (x 1) + j * (F.f 3 (x 1) - F.f 3 (x 2)),
        Y * (F.f 3 (x 1) - F.f 3 (x 2)) + k * (F.f 3 (x 1) - F.f 3 (x 6)),
        F.f 3 (x 1) - F.f 3 (x 6)),
      -- n4
      (-k * F.f 4 (x 1) + j * (F.f 4 (x 1) - F.f 4 (x 2)),
        Y * (F.f 4 (x 1) - F.f 4 (x 2)) + k * F.f 4 (x 1), F.f 4 (x 1)),
      -- n6
      (-k * (F.f 6 (x 0) - F.f 6 (x 1)) + j * (-F.f 6 (x 1)),
        Y * (-F.f 6 (x 1)) + k * (F.f 6 (x 6) - F.f 6 (x 1)), F.f 6 (x 6) - F.f 6 (x 1)),
      -- n8
      (-k * (F.f 8 (x 1) - F.f 8 (x 0)) + j * (F.f 8 (x 1) - F.f 8 (x 2)),
        Y * (F.f 8 (x 1) - F.f 8 (x 2)) + k * F.f 8 (x 1), F.f 8 (x 1)),
      -- g53
      (k * (Yf x 3 2 - Yf x 5 2), (Yf x 3 0 - Yf x 5 0) * k, Yf x 3 0 - Yf x 5 0),
      -- g36
      (k * (1 - Yf x 3 2), -Yf x 3 0 * k, -Yf x 3 0),
      -- z2
      (i * k + j * X, X * Y - k ^ 2, -k - Y),
      -- z5
      (Yf x 5 1 * (i * k + j * X) - Yf x 5 0 * (g * k + i * j),
        Yf x 5 1 * (X * Y - k ^ 2) - Yf x 5 0 * (i * Y + j * k),
        -Yf x 5 0 * j - Yf x 5 1 * k + (Yf x 5 2 - 1) * Y),
      -- z3
      (Yf x 3 1 * (i * k + j * X) - Yf x 3 0 * (g * k + i * j),
        Yf x 3 1 * (X * Y - k ^ 2) - Yf x 3 0 * (i * Y + j * k),
        -Yf x 3 0 * j - Yf x 3 1 * k + (Yf x 3 2 - 1) * Y),
      -- z1
      (0, 0, Y)]
    (by
      intro ab hab
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
      · left; linarith [mul_pos hkq (neg_pos.2 f2')]
      · left; linarith [mul_pos hkq (neg_pos.2 f3'), mul_nonneg hj0 (neg_pos.2 f2).le]
      · left; linarith [mul_pos hkq (neg_pos.2 f4'), mul_nonneg hj0 (neg_pos.2 f4).le]
      · rcases hn6.lt_or_eq with h | h
        · left; linarith
        · right; left
          exact ⟨by linarith, by linarith [mul_pos g22 (neg_pos.2 f6'), mul_nonneg hk0.le j6]⟩
      · left; linarith [mul_pos hk0 I8, mul_nonneg hj0 (sub_pos.2 j8).le]
      · left; linarith [mul_pos hk0 (sub_pos.2 hfr)]
      · left; linarith [mul_pos hk0 (sub_pos.2 hr1)]
      · left; exact hT
      · rcases (sub_nonneg.2 h6').lt_or_eq with h | h
        · left; exact h
        · right; left; exact ⟨h.symm, hder5⟩
      · rcases (sub_nonneg.2 h5').lt_or_eq with h | h
        · left; exact h
        · right; left; exact ⟨h.symm, hder3⟩
      · right; right; exact ⟨rfl, rfl, g22⟩)
  have hz := hall (min z0 1) (lt_min hz0 one_pos) (min_le_left _ _)
  set z := min z0 1 with hzdef
  have hzpos : 0 < z := lt_min hz0 one_pos
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hz
  obtain ⟨hn2, hn3, hn4, hn6', hn8, hg53, hg36, hz2, hz5, hz3, hz1⟩ := hz
  have hy : 0 < j + Y * z := by linarith [mul_pos g22 hzpos]
  have hf' : 0 < k * z + z ^ 2 := by linarith only [mul_pos hk0 hzpos, sq_nonneg z, hk0, hzpos]
  have eB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    module
  have key := A79.split12536 F c.hCR (xs := k) (y := j + Y * z) (f := k * z + z ^ 2) hk0 hy hf'
    (W := (-k) • (x 0 - x 1) + (j + Y * z) • (x 2 - x 1) + (k * z + z ^ 2) • (x 6 - x 1)) rfl
    (by rw [nW99, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]; linarith)
    (by rw [nW99, F.zero 3 0 (by decide)]; linarith)
    (by rw [nW99, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]; linarith)
    (by rw [nW99, F.zero 6 2 (by decide)]; linarith)
    (by rw [nW99, F.zero 8 6 (by decide)]; linarith)
    (by rw [det3_cc (x3_eq F) eB rfl]; linarith [mul_pos hg53 hΔ])
    (by rw [det3_cc (x6x3_eq F) eB rfl]; linarith [mul_pos hg36 hΔ])
    (by
      rw [show x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) by
        module, ipc, hi, hj, hk2, hg, hX, hY]
      linarith)
    (by rw [x5_eq F, ipc, hi, hj, hk2, hg, hX, hY]; linarith)
    (by rw [u_eq F, ipc, hi, hj, hk2, hg, hX, hY]; linarith)
    (by
      have e := ipc x 0 0 1 (-k) (j + Y * z) (k * z + z ^ 2)
      have e0 : (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) = x 6 - x 1 := by
        module
      rw [e0] at e
      rw [e, hi, hj, hk2, hg, hX, hY]
      linarith)
  exact A48b.noSplit_of_dom F c.hCR key

/-- k > j: strict inequality (6), `e (i k + j X) < d (g k + i j)` (zero-depth line split). -/
private theorem ineq6 (c : Ctx F s t) (hk : Gm x 1 2 < Gm x 0 2) :
    Yf x 5 1 * (Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1) <
      Yf x 5 0 * (Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) :=
  ineq6' c hk (ineq5 c hk) (n6T0_6 c hk)

theorem Ctx.pe (c : Ctx F s t) : Yf x 3 0 * Yf x 5 1 < Yf x 5 0 * Yf x 3 1 := by
  obtain ⟨g11, g00, g01, g02, g12⟩ := a46_gram F c.hCR.1
  rcases c.kj.lt_or_eq with hlt | heq
  · refine alg_kgj (T := Gm x 0 1 * Gm x 1 2 - Gm x 0 2 * Gm x 1 1)
      (U := Gm x 0 1 * Gm x 0 2 - Gm x 0 0 * Gm x 1 2) (A95.hp3 F) (yf50_pos F) ?_ (ineq5 c hlt) (ineq6 c hlt)
    linarith only [mul_nonneg (neg_nonneg.2 g01) (neg_nonneg.2 g12),
      mul_nonneg (neg_nonneg.2 g02) g11.le, g01, g12, g02, g11]
  · have hSu := c.su_gm
    rw [heq] at hSu
    have h4 := eq4_of_kj c heq
    refine alg_kj (g := Gm x 0 0) (i := -Gm x 0 1) (X := Gm x 1 1) (A95.hp3 F) (yf51_pos F) (by linarith)
      (by linarith only [g00, g01, hSu, h4]) (by linarith only [g00, g01, hSu, h4]) (by linarith only [g00, g01, hSu, h4])

theorem Ctx.dp (c : Ctx F s t) : Yf x 3 0 < Yf x 5 0 := by
  have hpe := c.pe
  have hp := A95.hp3 F
  have a6 : 0 < -F.f 6 (x 1) := neg_pos.2 (F.neg 6 1 (by decide))
  have a7 : 0 < -F.f 7 (x 1) := neg_pos.2 (F.neg 7 1 (by decide))
  have e63 : F.f 6 (x 3) - F.f 6 (x 1) = Yf x 3 0 * (F.f 6 (x 0) - F.f 6 (x 1)) +
      Yf x 3 1 * (F.f 6 (x 2) - F.f 6 (x 1)) + Yf x 3 2 * (F.f 6 (x 6) - F.f 6 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
  have e65 : F.f 6 (x 5) - F.f 6 (x 1) = Yf x 5 0 * (F.f 6 (x 0) - F.f 6 (x 1)) +
      Yf x 5 1 * (F.f 6 (x 2) - F.f 6 (x 1)) + Yf x 5 2 * (F.f 6 (x 6) - F.f 6 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 5, F.inner_sub]
  have e73 : F.f 7 (x 3) - F.f 7 (x 1) = Yf x 3 0 * (F.f 7 (x 0) - F.f 7 (x 1)) +
      Yf x 3 1 * (F.f 7 (x 2) - F.f 7 (x 1)) + Yf x 3 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 3, F.inner_sub]
  have e75 : F.f 7 (x 5) - F.f 7 (x 1) = Yf x 5 0 * (F.f 7 (x 0) - F.f 7 (x 1)) +
      Yf x 5 1 * (F.f 7 (x 2) - F.f 7 (x 1)) + Yf x 5 2 * (F.f 7 (x 6) - F.f 7 (x 1)) := by
    rw [← nW99, ← a88_xi_eq F 5, F.inner_sub]
  rw [F.zero 6 3 (by decide)] at e63
  rw [F.zero 6 5 (by decide)] at e65
  rw [F.zero 6 2 (by decide)] at e63 e65
  rw [F.zero 7 3 (by decide)] at e73
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e73 e75
  have f75 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have g0 : 0 ≤ F.f 6 (x 6) - F.f 6 (x 1) := by
    have := j6_of_j8mirror F c.hJ'; rwa [F.inner_sub] at this
  have g1 : F.f 6 (x 6) - F.f 6 (x 1) < -F.f 6 (x 1) := by
    linarith [F.neg 6 6 (by decide)]
  refine alg_dgtp (q := Yf x 3 1) (r := Yf x 3 2) (e := Yf x 5 1) (f := Yf x 5 2)
    (a6 := -F.f 6 (x 1)) (γ := F.f 6 (x 6) - F.f 6 (x 1)) a6 g0 g1 ?_ ?_ hpe
  · linear_combination Yf x 5 0 * e63 - Yf x 3 0 * e65
  · have key : -F.f 7 (x 1) * (Yf x 5 0 * (1 - Yf x 3 1 - Yf x 3 2) -
        Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) = Yf x 3 0 * F.f 7 (x 5) := by
      linear_combination Yf x 5 0 * e73 - Yf x 3 0 * e75
    have : -F.f 7 (x 1) * (Yf x 5 0 * (1 - Yf x 3 1 - Yf x 3 2) -
        Yf x 3 0 * (1 - Yf x 5 1 - Yf x 5 2)) < 0 := by
      rw [key]; exact mul_neg_of_pos_of_neg hp f75
    have := (mul_neg_iff.1 this)
    rcases this with ⟨-, h⟩ | ⟨h, -⟩
    · linarith
    · linarith

/-! ### the A98-form statements -/

theorem d_gt_p (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫)
    (e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫)
    (hP4 : P4 x ≤ 0) (hJ : J8 F < 0) (huv : ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0)
    (oA : ¬ EdgeOrbitMirror.OrientA x s) (oB : ¬ EdgeOrbitMirror.OrientB x t)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (ht1 : t < 1) (hr1 : Yf x 3 2 < 1) (hG : ¬ Guard x) :
    Yf x 3 0 < Yf x 5 0 :=
  Ctx.dp ⟨hCR, hq, hr, hR, hP5, e3, e4, hP4, hJ, huv, oA, oB, hJ', ht1, hr1, hG⟩

/-- the shape `A99b.DGtP` asks for -/
theorem d_gt_p_leaf (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP5 : P5 x ≤ 0)
    (e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫)
    (e4 : ¬ ⟪x 6, A20Mirror.a20ViewMirror F⟫ < ⟪x 0, A20Mirror.a20ViewMirror F⟫)
    (hP4 : P4 x ≤ 0) (hJ : J8 F < 0) (huv : ⟪x 3 - x 2, x 3 - x 6⟫ ≤ 0)
    (oA : ¬ EdgeOrbitMirror.OrientA x s) (oB : ¬ EdgeOrbitMirror.OrientB x t)
    (hJ' : 0 ≤ J8 (Sym.sym24 F)) (ht1 : t < 1) (hr1 : Yf x 3 2 < 1) (hG : ¬ Guard x)
    (_hB : B5x x ≤ 0) (_hτ : tau x ≤ 0) (_hp1 : 1 ≤ Yf x 3 0) : Yf x 3 0 < Yf x 5 0 :=
  d_gt_p F hCR hq hr hR hP5 e3 e4 hP4 hJ huv oA oB hJ' ht1 hr1 hG

end Minimality.A99

