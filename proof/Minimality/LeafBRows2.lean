module

public import Minimality.LeafBFoot
public import Minimality.LeafBP0
public import Minimality.LeafBP4c
public import Minimality.LeafBB2

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.Rows

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66 Minimality.LeafB.B2

variable {x : Fin 7 → ℝ³}

/-- Astra's `n = p (1 + w) = p + K`. -/
noncomputable abbrev nF (x : Fin 7 → ℝ³) : ℝ := oblX0 x 3 * (1 + omega3 x)

/-- Astra's `l = n f / C5`, `C5 = e + f - (1 - d)`. -/
noncomputable def lF (x : Fin 7 → ℝ³) : ℝ :=
  nF x * oblX6 x 5 / (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5))

theorem n_eq (F : S0xFac 9 s0x_S24 x) : nF x = oblX0 x 3 + (oblX2 x 3 + oblX6 x 3 - 1) := by
  have := omega3_mul_X0 F; unfold nF; linear_combination this

/-- strict support of facet 7: `p (b + c - 1) < a K` at a vertex `v` off facet 7. -/
theorem supp7 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v ∉ s0x_S24 7) :
    oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) < oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1) := by
  have hκ0 := F.neg 7 1 (by decide)
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith
  have n2 : ⟪F.N 7, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have n6 : ⟪F.N 7, x 6 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have n3 : ⟪F.N 7, x 3 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have nv : ⟪F.N 7, x v - x 1⟫ < κ := by rw [F.inner_sub]; have := F.neg 7 v hv; linarith
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  set c0 := ⟪F.N 7, x 0 - x 1⟫ with hc0
  have E3 := congrArg (fun u : ℝ³ => ⟪F.N 7, u⟫) (coord_eq F 3)
  have Ev := congrArg (fun u : ℝ³ => ⟪F.N 7, u⟫) (coord_eq F v)
  simp only [inner_add_right, real_inner_smul_right] at E3 Ev
  rw [n3, n2, n6, ← hc0] at E3
  rw [n2, n6, ← hc0] at Ev
  have key : κ * (oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) - oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1)) < 0 := by
    have : κ * (oblX0 x 3 * (oblX2 x v + oblX6 x v - 1) - oblX0 x v * (oblX2 x 3 + oblX6 x 3 - 1)) =
        oblX0 x 3 * (⟪F.N 7, x v - x 1⟫ - κ) := by
      rw [Ev]; linear_combination (oblX0 x v) * E3
    rw [this]; exact mul_neg_of_pos_of_neg hp (by linarith)
  have := (mul_neg_iff.1 key).resolve_right (fun h' => absurd h'.1 (not_lt.2 hκp.le))
  linarith [this.2]

/-- `α ≤ b` (`a + b ≥ 1`), from the 012 cap at `x4` and `μ ≥ 0`. -/
theorem alpha_le_b {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t) (hr : Yf x 3 2 ≤ 1) :
    1 - oblX0 x 4 ≤ oblX2 x 4 := by
  obtain ⟨hM, hmu, -, -⟩ := A100g.cap5 hCR hr
  obtain ⟨-, h4, -, -⟩ := A8.pkg2 hCR hr
  have hM22 : M22_012 x ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq F hM22] at h4
  have Tt := M4.type24OfFac F
  have hc : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have y := TailK1aClose.yf_obl F 4
  rw [y.1, y.2.1, y.2.2] at h4
  nlinarith [mul_nonneg hc.le hmu]

section PW
variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

theorem posFacts (F : S0xFac 9 s0x_S24 x) :
    0 < oblX0 x 3 ∧ 0 < oblX0 x 4 ∧ 0 < oblX2 x 4 ∧ 0 < oblX6 x 4 ∧ 0 < oblX6 x 5 ∧ 0 < oblX0 x 5 := by
  have Tt := M4.type24OfFac F
  exact ⟨Tt.X0_pos (v := 3) (by decide), Tt.X0_pos (v := 4) (by decide), Tt.X2_pos (v := 4) (by decide),
    Tt.X6_pos (v := 4) (by decide), Tt.X6_pos (v := 5) (by decide), Tt.X0_pos (v := 5) (by decide)⟩

/-- `p b < m a`. -/
theorem row_pb (h : PW x F s t) : oblX0 x 3 * oblX2 x 4 < mF x * oblX0 x 4 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hnb : nF x * oblX2 x 4 < mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := foot_nb F h
  have hs7 := supp7 F 4 (by decide)
  have hn := n_eq (x := x) F
  have hnp : 0 < nF x := by rw [hn]; linarith [m_add_h (x := x), show 0 < oblX0 x 3 + (mF x + hF x) by linarith]
  have hC4 : oblX0 x 3 * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) < oblX0 x 4 * nF x := by
    rw [hn]; linarith
  have hC4p : 0 < oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4) := by
    by_contra hneg; push Not at hneg
    have : mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hneg
    have : 0 < nF x * oblX2 x 4 := mul_pos hnp hb
    linarith
  have key : 0 < nF x * (mF x * oblX0 x 4 - oblX0 x 3 * oblX2 x 4) := by
    nlinarith [mul_pos hm (sub_pos.2 hC4), mul_pos hp (sub_pos.2 hnb)]
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hnp.le (sub_nonneg.2 hc)]

/-- `p f < h d`. -/
theorem row_pf (h : PW x F s t) : oblX0 x 3 * oblX6 x 5 < hF x * oblX0 x 5 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hnf : nF x * oblX6 x 5 < hF x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5)) := foot_nf F h
  have hs7 := supp7 F 5 (by decide)
  have hn := n_eq (x := x) F
  have hnp : 0 < nF x := by rw [hn]; linarith [m_add_h (x := x), show 0 < oblX0 x 3 + (mF x + hF x) by linarith]
  have hC5 : oblX0 x 3 * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5)) < oblX0 x 5 * nF x := by
    rw [hn]; linarith
  have key : 0 < nF x * (hF x * oblX0 x 5 - oblX0 x 3 * oblX6 x 5) := by
    nlinarith [mul_pos hh (sub_pos.2 hC5), mul_pos hp (sub_pos.2 hnf)]
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hnp.le (sub_nonneg.2 hc)]

theorem shape3 (h : PW x F s t) :
    oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) ∧ oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5 := by
  obtain ⟨q1, -, q3⟩ := A61.quad_obl F h.cr.2.2.2.2.1 h.cr.2.2.2.2.2.1 h.cr.2.2.2.2.2.2.1
  exact ⟨by linarith, q3⟩

/-- `β r < δ f` (`δ f - β r = s W`). -/
theorem row_br (h : PW x F s t) :
    (1 - oblX0 x 5) * oblX6 x 3 < (1 - oblX0 x 3) * oblX6 x 5 := by
  obtain ⟨hp3, hr3⟩ := shape3 h
  have hs : 0 < s := h.cr.2.2.2.2.1
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have e : (1 - oblX0 x 3) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 3 =
      s * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := by
    rw [hp3, hr3]; ring
  nlinarith [mul_pos hs hW]

/-- `δ n < m r`. -/
theorem row_dn (h : PW x F s t) : (1 - oblX0 x 3) * nF x < mF x * oblX6 x 3 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  obtain ⟨hp3, hr3⟩ := shape3 h
  have hs : 0 < s := h.cr.2.2.2.2.1
  have ht : 0 < t := h.cr.2.2.2.2.2.1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hab := alpha_le_b h.cr h.r1
  have hnb : nF x * oblX2 x 4 < mF x * (oblX2 x 4 + oblX6 x 4 - (1 - oblX0 x 4)) := foot_nb F h
  have hmh := m_add_h (x := x)
  have hn := n_eq (x := x) F
  have hpa := pa_lt h
  have hα : 0 < 1 - oblX0 x 4 := by linarith [h.p1]
  have hδ : 0 < 1 - oblX0 x 3 := by linarith [h.p1]
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  -- `m c > n α`
  have h1 : mF x * oblX6 x 4 > nF x * (1 - oblX0 x 4) := by
    have hnm : 0 < nF x - mF x := by rw [hn]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hab hnm.le]
  -- `α r - δ c = t W`
  have h2 : (1 - oblX0 x 3) * oblX6 x 4 < (1 - oblX0 x 4) * oblX6 x 3 := by
    have e : (1 - oblX0 x 4) * oblX6 x 3 - (1 - oblX0 x 3) * oblX6 x 4 =
        t * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := by
      rw [hp3, hr3]; ring
    nlinarith [mul_pos ht hW]
  have h3 : (1 - oblX0 x 4) * ((1 - oblX0 x 3) * nF x - mF x * oblX6 x 3) < 0 := by
    nlinarith [mul_lt_mul_of_pos_left h1 hδ, mul_lt_mul_of_pos_left h2 hm]
  have := (mul_neg_iff.1 h3).resolve_right (fun h' => absurd h'.1 (not_lt.2 hα.le))
  linarith [this.2]

/-- `h < p (n - 1)`. -/
theorem row_pn (h : PW x F s t) : hF x < oblX0 x 3 * (nF x - 1) := by
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hdn := row_dn h
  have hmh := m_add_h (x := x)
  have hn := n_eq (x := x) F
  nlinarith [mul_le_mul_of_nonneg_left hr' hm.le]

/-- `h < p²`. -/
theorem row_hp (h : PW x F s t) : hF x < oblX0 x 3 ^ 2 := by
  have hp := (posFacts F).1
  have hpn := row_pn h
  have hn := n_eq (x := x) F
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact h.q1
  nlinarith [mul_le_mul_of_nonneg_left (show oblX2 x 3 + oblX6 x 3 - 1 ≤ 1 by linarith) hp.le]

/-- `r < c`. -/
theorem row_rc (h : PW x F s t) : oblX6 x 3 < oblX6 x 4 := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  have hpa := pa_lt h
  have hr1 := r_lt_one_PW h
  have hZ := A61.zstar_ge F h.j8 hpa
  have hcross := A61.zstar_cross (x := x) hpa
  have zs0 : 0 < A61.zstar x := lt_of_lt_of_le (div_pos (sub_pos.2 hr1) hp) hZ
  rw [← sub_pos, ← hcross]; exact mul_pos (sub_pos.2 hpa) zs0

/-- `l < h`. -/
theorem row_l (h : PW x F s t) : lF x < hF x := by
  obtain ⟨hp, ha, hb, hc, hf, hd⟩ := posFacts F
  obtain ⟨hm, hh, -, -⟩ := A84.lam_range F h.cr h.q1 h.r1
  have hnf : nF x * oblX6 x 5 < hF x * (oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5)) := foot_nf F h
  have hn := n_eq (x := x) F
  have hnp : 0 < nF x := by rw [hn]; linarith [m_add_h (x := x), show 0 < oblX0 x 3 + (mF x + hF x) by linarith]
  have hC5 : 0 < oblX2 x 5 + oblX6 x 5 - (1 - oblX0 x 5) := by
    by_contra hneg; push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hh.le hneg, mul_pos hnp hf]
  unfold lF
  rw [div_lt_iff₀ hC5]; linarith



/-- Pure core of `J0 > 0`: the first half of `B2.B2_pure` (the crossing row `Q0 ≤ Z J0` with `Q0 > 0`). -/
theorem J0_pure {g X Y i j k p q r a b c d e f s t w Z μ : ℝ} {E D F D' F' LA LB LC : ℝ}
    (hE : E = e * X + (1 - d) * i - f * k) (hD : D = f * Y + (1 - d) * j - e * k)
    (hF : F = (1 - d) * g + e * i + f * j)
    (hD' : D' = b * X + (1 - a) * i - c * k)
    (hF' : F' = (1 - a) * g + b * i + c * j)
    (hLA : LA = -(1 - p) * g - q * i - r * j) (hLB : LB = q * X + (1 - p) * i - r * k)
    (hg : 0 < g) (hX : 0 < X) (hY : 0 < Y) (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (hXY : k ^ 2 < X * Y) (hgX : i ^ 2 < g * X) (hgY : j ^ 2 < g * Y)
    (hdet : Y * i ^ 2 + 2 * k * i * j + X * j ^ 2 < g * (X * Y - k ^ 2))
    (ha0 : 0 < a) (hap : a < p) (hp1 : p < 1) (hpd : p < d) (hb : 0 < b) (hc0 : 0 < c) (he : 0 < e)
    (hf : 0 < f) (hrc : r ≤ c) (hs : 0 < s) (ht : 0 < t)
    (hqp : p = 1 + s * (a - 1) + t * (d - 1)) (hqq : q = s * b + t * e) (hqr : r = s * c + t * f)
    (hZ : Z * (p - a) = c - r) (hμ : μ * (X * Y - k ^ 2) = (Y + k) * i + (X + k) * j) (hwμ : μ < w)
    (cap5 : 1 + d * μ ≤ e + f) (cap4 : 1 + a * μ ≤ b + c)
    (c1b : c * ((X + i) * j + (g + i) * k) ≤ (b - (1 - a)) * (g * X - i ^ 2))
    (c1f : e * ((Y + j) * i + (g + j) * k) ≤ (f - (1 - d)) * (g * Y - j ^ 2))
    (h4a : (1 + w) * f * (X + i - j + k) + (e + f - (1 - d)) * (g + i) ≤
      (e + f - (1 - d)) * w * (X + i))
    (h4b : (1 + w) * b * (Y + j - i + k) + (b + c - (1 - a)) * (g + j) ≤
      (b + c - (1 - a)) * w * (Y + j))
    (hJ : 0 < X + i - j + k) (hJ2 : 0 < Y + j - i + k) (hQβw : 0 < e + f + (1 - d) * w)
    (hν : 0 < E - D)
    (hdep : LA + w * LB ≤ Z * (LC - LB)) : 0 < LC - LB := by
  have hp0 : 0 < p := by linarith
  have hH0 : 0 < X * Y - k ^ 2 := by linarith
  have hd0 : 0 < d := by linarith
  obtain ⟨u, hu0⟩ : ∃ u, u * (X * Y - k ^ 2) = Y * i + k * j :=
    ⟨(Y * i + k * j) / (X * Y - k ^ 2), div_mul_cancel₀ _ hH0.ne'⟩
  obtain ⟨v, hv0⟩ : ∃ v, v * (X * Y - k ^ 2) = X * j + k * i :=
    ⟨(X * j + k * i) / (X * Y - k ^ 2), div_mul_cancel₀ _ hH0.ne'⟩
  have hu : u * X - v * k = i := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination X * hu0 - k * hv0
  have hv : v * Y - u * k = j := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination Y * hv0 - k * hu0
  have hu_nn : 0 ≤ u := by
    by_contra hneg; push Not at hneg
    have h1 := mul_neg_of_neg_of_pos hneg hH0
    rw [hu0] at h1; linarith [mul_nonneg hY.le hi, mul_nonneg hk hj]
  have hv_nn : 0 ≤ v := by
    by_contra hneg; push Not at hneg
    have h1 := mul_neg_of_neg_of_pos hneg hH0
    rw [hv0] at h1; linarith [mul_nonneg hX.le hj, mul_nonneg hk hi]
  have hμuv : μ = u + v := by
    apply mul_right_cancel₀ hH0.ne'; linear_combination hμ - hu0 - hv0
  have hμ0 : 0 ≤ μ := by rw [hμuv]; linarith
  have hg0 : 0 < g - u * i - v * j := by
    have : (g - u * i - v * j) * (X * Y - k ^ 2) = g * (X * Y - k ^ 2) -
        (Y * i ^ 2 + 2 * k * i * j + X * j ^ 2) := by linear_combination (-i) * hu0 - j * hv0
    by_contra hneg; push Not at hneg
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg hH0.le]
  have hw0 : 0 < w := by linarith
  have hC5 : 0 < e + f - (1 - d) := by linarith [mul_nonneg hd0.le hμ0]
  have hC4 : 0 < b + c - (1 - a) := by linarith [mul_nonneg ha0.le hμ0]
  -- caps (1)
  obtain ⟨hDk, hFD⟩ := cap_pair (g := g) (Y := Y) (i := i) (j := j) (k := k) (e := e) (f := f)
    (β := 1 - d) hg hY hgY hi hj hk he c1f
  obtain ⟨hDk', hFD'⟩ := cap_pair (g := g) (Y := X) (i := j) (j := i) (k := k) (e := c) (f := b)
    (β := 1 - a) hg hX hgX hj hi hk hc0 c1b
  have hD'pos : 0 < D' := by
    rw [hD']; linarith [mul_pos (sub_pos.2 (show a < 1 by linarith)) (show 0 < X + i by linarith)]
  have hga : g + i < w * (X + i) := by
    have h1 : 0 < (1 + w) * f * (X + i - j + k) := mul_pos (mul_pos (by linarith) hf) hJ
    by_contra hge; push Not at hge
    linarith [mul_le_mul_of_nonneg_left hge hC5.le]
  have hgb : g + j < w * (Y + j) := by
    have h1 : 0 < (1 + w) * b * (Y + j - i + k) := mul_pos (mul_pos (by linarith) hb) hJ2
    by_contra hge; push Not at hge
    linarith [mul_le_mul_of_nonneg_left hge hC4.le]
  have hS2 : 0 < g + X + 2 * i := by linarith
  have hEF : (e + f + (1 - d) * w) * (g + X + 2 * i) ≤ (1 + w) * (E + F) := by
    rw [hE, hF]; linarith [EF_id (g := g) (X := X) (i := i) (j := j) (k := k) (d := d) (e := e) (f := f) (w := w)]
  have hEFpos : 0 < E + F := by
    have := mul_pos hQβw hS2
    by_contra hneg; push Not at hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1 + w by linarith) hneg]
  obtain ⟨hEpos, hFw⟩ := E_pos_F (E := E) (D := D) (F := F) (w := w) (Yj := Y + j) (gj := g + j)
    (by linarith) (by linarith) hw0 hgb (by linarith) hEFpos
    (by rw [hD, hF]; linarith [hFD])
  have hF'w : F' < w * D' := F'_lt (F' := F') (D' := D') (w := w) (Xi := X + i) (gi := g + i)
    (by linarith) hga hD'pos (by rw [hD', hF']; linarith [hFD'])
  -- Q0 > 0, J0 > 0, Z > 0
  have hQ0 : LA + w * LB = s * (w * D' - F') + t * (w * E - F) := by
    rw [hLA, hLB, hD', hF', hE, hF]; exact Q0_id hqp hqq hqr
  have hQ0pos : 0 < LA + w * LB := by
    rw [hQ0]; linarith [mul_pos hs (sub_pos.2 hF'w), mul_pos ht (sub_pos.2 hFw)]
  have hZ0 : 0 ≤ Z := by
    by_contra hneg; push Not at hneg
    linarith [mul_neg_of_neg_of_pos hneg (sub_pos.2 hap)]
  have hZJ : 0 < Z * (LC - LB) := lt_of_lt_of_le hQ0pos hdep
  have hJ0 : 0 < LC - LB := by
    by_contra hneg; push Not at hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos hZ0 hneg]
  exact hJ0

/-- **`J0 > 0`**: `(C - B) . (x3 - x0) > 0` (Astra's `J0 = s ρ - t ν`, the failed crossing row `Q0 ≤ Z J0` with `Q0 > 0`; normalised `J0 = r - h - J`, see `J0_eq`). -/
theorem J0_pos {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) : 0 < ⟪x 6 - x 2, x 3 - x 0⟫ := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hp0, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hjJ, hiJ, -⟩ :=
    A81.ingredients F hCR hq hr
  obtain ⟨-, -, hY, -, -, -, hXY'⟩ := A590.gram_facts F hCR.1
  obtain ⟨-, -, hgX', -⟩ := FootView012b.v012_pos_of_ob1 F hCR.1
  have hgY' := b2gY_pos hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hqp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have pa := P4c.pa_of h
  have hZ0 := A61.zstar_cross (x := x) pa
  have hcap5 := A84.cap126_5 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hcap4 := A84.cap126_4 F hCR hq hr h.res h.s1 h.t1 h.tau hCR.2.1.1.2.2.2.1
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hQ1 := q_lt F
  have hwμ : A84.muCap x < omega3 x := by nlinarith [hcap5, hQ1]
  have hH : 0 < Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2 := by rw [neg_sq]; exact hXY'
  have hμ : A84.muCap x * (Gm x 1 1 * Gm x 2 2 - (-Gm x 1 2) ^ 2) =
      (Gm x 2 2 + -Gm x 1 2) * (-Gm x 0 1) + (Gm x 1 1 + -Gm x 1 2) * (-Gm x 0 2) := by
    unfold A84.muCap; exact div_mul_cancel₀ _ hH.ne'
  have c1b := JE.cap4v hCR hr
  have c1f := cap5v hCR hq
  obtain ⟨-, hA20⟩ := a20row hCR hq hr h.res
  have hA20m := a20row_m hCR hq hr h.res
  have hG := JE.n7_coef F (HB.hB_of_core hCR hq hr).2
  have hν := A46b.nu_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).2
  have hρ := A46b.rho_pos F hCR hq hr h.res (HB.hB_of_core hCR hq hr).1
  have hdepth := b2_depth F (A635.p3_pos F) (P4c.notDepth13 h)
  obtain ⟨hE0, hD0, hF0, hE1, hD1, hF1, hLA, hLB, hLC⟩ := b2_frameEq F
  have hnuE := b2_nuE x
  have hKey := J0_pure (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1)
    (j := -Gm x 0 2) (k := -Gm x 1 2) (p := oblX0 x 3) (q := oblX2 x 3) (r := oblX6 x 3)
    (a := oblX0 x 4) (b := oblX2 x 4) (c := oblX6 x 4) (d := oblX0 x 5) (e := oblX2 x 5)
    (f := oblX6 x 5) (s := s) (t := t) (w := omega3 x) (Z := A61.zstar x) (μ := A84.muCap x)
    (E := ⟪x 2 - x 1, x 5 - x 0⟫) (D := ⟪x 6 - x 1, x 5 - x 0⟫)
    (F := -⟪x 0 - x 1, x 5 - x 0⟫) (D' := ⟪x 2 - x 1, x 4 - x 0⟫)
    (F' := -⟪x 0 - x 1, x 4 - x 0⟫) (LA := ⟪x 0 - x 1, x 3 - x 0⟫) (LB := ⟪x 2 - x 1, x 3 - x 0⟫)
    (LC := ⟪x 6 - x 1, x 3 - x 0⟫)
    hE0 hD0 hF0 hD1 hF1 hLA hLB
    g00 g11 hY i0 j0 k0 (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith) (by rw [neg_sq]; linarith)
    (b2hdet_of F) (Tt.X0_pos (v := 4) (by decide)) pa h.p1 (P4c.dp_of h)
    (Tt.X2_pos (v := 4) (by decide)) (Tt.X6_pos (v := 4) (by decide)) (Tt.X2_pos (v := 5) (by decide))
    (Tt.X6_pos (v := 5) (by decide)) (A61.r_le_c F h.j8 pa hr') hs ht hqp hq2 hq3
    (by rw [mul_comm]; exact hZ0) hμ hwμ hcap5 hcap4 (by linarith [c1b]) (by linarith [c1f])
    (by linarith [hA20]) (by linarith [hA20m]) (by linarith) (by linarith) hG
    (by rw [← hnuE]; exact hν) hdepth
  have e : ⟪x 6 - x 2, x 3 - x 0⟫ = ⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [e]; exact hKey

/-- normalised form: with `S = X + Y + 2k = |B - C|^2` and `J = (X + k + i - j) / S`, `J0 = r - h - J > 0`
(`(C - B) . (x3 - x0) = S (r - h - J)`; uses the foot tie `foot_h`). -/
theorem J0_norm (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 2, x 3 - x 0⟫ =
      (Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2)) * (oblX6 x 3 - hF x) -
        (Gm x 1 1 + -Gm x 1 2 + -Gm x 0 1 - -Gm x 0 2) := by
  obtain ⟨-, -, -, -, -, -, -, hLB, hLC⟩ := b2_frameEq F
  have hn := n_eq (x := x) F
  have hf := foot_h F
  have e : ⟪x 6 - x 2, x 3 - x 0⟫ = ⟪x 6 - x 1, x 3 - x 0⟫ - ⟪x 2 - x 1, x 3 - x 0⟫ := by
    rw [← inner_sub_left]; congr 1; abel
  rw [e, hLB, hLC]
  have hn' : oblX0 x 3 * (1 + omega3 x) = oblX0 x 3 + (oblX2 x 3 + oblX6 x 3 - 1) := hn
  rw [hn'] at hf
  linear_combination hf

theorem J0_pos_norm {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) :
    0 < oblX6 x 3 - hF x - (Gm x 1 1 + -Gm x 1 2 + -Gm x 0 1 - -Gm x 0 2) /
      (Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2)) := by
  have hS : 0 < Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2) := by
    obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
    have hx := H24.SAT.inj_of_fac F
    have hS0 : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ :=
      real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
    have e1 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by
      module
    rw [e1, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22] at hS0; linarith
  have := J0_pos h
  rw [J0_norm F] at this
  have hlt : (Gm x 1 1 + -Gm x 1 2 + -Gm x 0 1 - -Gm x 0 2) /
      (Gm x 1 1 + Gm x 2 2 + 2 * (-Gm x 1 2)) < oblX6 x 3 - hF x := by
    rw [div_lt_iff₀ hS]; linarith
  linarith

end PW

end Minimality.LeafB.Rows
