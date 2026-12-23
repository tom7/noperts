module

public import Minimality.LeafB
public import Minimality.LeafBP4b
public import Minimality.A84
public import Minimality.A85
public import Minimality.A61

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB.P4c

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.Corner
  Minimality.T24.HC Minimality.Res236K

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- `a < p` on the positive-W context (A127 2a via `A85.pureW`). -/
theorem pa_of (h : PW x F s t) : oblX0 x 4 < oblX0 x 3 := by
  have hCR := h.cr
  have Tt := M4.type24OfFac F
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have c0 : 0 < oblX6 x 4 := Tt.X6_pos (v := 4) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have hK8' := A61.k8_nonpos F h.j8
  unfold A59.K8 at hK8'
  have hdf := A601.df_ge_one hCR h.q1
  have hpr := (A11.pq_pr_gt hCR h.q1 h.r1).2
  obtain ⟨y40, -, y42⟩ := TailK1aClose.yf_obl F 3
  have hdf' : 1 ≤ oblX0 x 5 + oblX6 x 5 := by
    obtain ⟨z0, -, z2⟩ := TailK1aClose.yf_obl F 5; rw [z0, z2] at hdf; exact hdf
  have hpr' : 1 < oblX0 x 3 + oblX6 x 3 := by rw [← y40, ← y42]; exact hpr
  exact (A85.pureW hs ht h.s1 hp hq3 p0 c0 f0 hdf' hpr' hr' hK8' h.W h.p1).2

theorem pd_le (h : PW x F s t) : oblX0 x 3 ≤ oblX0 x 5 := by
  have := pa_of h
  rcases le_max_iff.1 h.pm with h1 | h1
  · linarith
  · exact h1

theorem pure_fr {s t a d c f p r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    (p - a) * (r - f) - (d - p) * (c - r) = (s + t - 1) * ((1 - a) * f - (1 - d) * c) := by
  subst hp hr; ring

/-- `f < r` (A127 2a: `(p-a)(r-f) = (d-p)(c-r) + (s+t-1) W`). -/
theorem fr_of (h : PW x F s t) : oblX6 x 5 < oblX6 x 3 := by
  have hCR := h.cr
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  have hst := T24.TailHinge.s_add_t_gt_one F hx3
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have key := pure_fr hp hq3
  have pa := pa_of h
  have pd := pd_le h
  have rc := A61.r_le_c F h.j8 pa hr'
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  by_contra hle; push Not at hle
  linarith only [mul_nonneg (sub_pos.2 pa).le (sub_nonneg.2 hle),
    mul_nonneg (sub_nonneg.2 pd) (sub_nonneg.2 rc), mul_pos (sub_pos.2 hst) hW, key, pa, hle, pd,
    rc, hst, hW]

/-! ### facet frames -/

theorem fac_frame (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (v : Fin 7) :
    F.f k (x v) - F.f k (x 1) = oblX0 x v * (F.f k (x 0) - F.f k (x 1)) +
      oblX2 x v * (F.f k (x 2) - F.f k (x 1)) + oblX6 x v * (F.f k (x 6) - F.f k (x 1)) := by
  rw [← F.inner_sub, hrep' F v]
  exact A84.N_frame F k _ _ _

/-- facet 2 `{0,2,5}`: `Δ + W > 0` where `Δ = c e - b f` (A127 2a, "strict 025 support at 4"). -/
theorem DW_pos (F : S0xFac 9 s0x_S24 x) :
    0 < (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) +
      ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := by
  have Tt := M4.type24OfFac F
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hκ : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  have h4 := F.neg 2 4 (by decide)
  have e4 := fac_frame F 2 4
  have e5 := fac_frame F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e5
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e4
  have key : (-F.f 2 (x 1)) * (oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) - oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5))
      = -(oblX6 x 5 * F.f 2 (x 4)) := by
    linear_combination oblX6 x 5 * e4 - oblX6 x 4 * e5
  have hpos : 0 < oblX6 x 5 * (1 - oblX0 x 4 - oblX2 x 4) - oblX6 x 4 * (1 - oblX0 x 5 - oblX2 x 5) := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg (neg_nonneg.2 hκ.le) (neg_nonneg.2 hc), mul_pos f0 (neg_pos.2 h4),
      key, hκ, hc, f0, h4]
  linarith only [hpos]

/-- facet 3 `{0,3,4,5}` in the frame: `p nA + q nB + r nC = nA` etc. -/
theorem n3_frame_eqs (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v ∈ s0x_S24 3) :
    oblX0 x v * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x v * ⟪F.N 3, x 2 - x 1⟫ + oblX6 x v * ⟪F.N 3, x 6 - x 1⟫ =
      ⟪F.N 3, x 0 - x 1⟫ := by
  have h := fac_frame F 3 v
  have hnA : ⟪F.N 3, x 0 - x 1⟫ = -F.f 3 (x 1) := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; ring
  rw [F.zero 3 v hv, hnA, F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)] at *
  linarith

/-- signs of `nB, nC` and the `d - p` identity on the positive-W context -/
theorem nB_neg (h : PW x F s t) : ⟪F.N 3, x 2 - x 1⟫ < 0 := by
  have Tt := M4.type24OfFac F
  have DW := DW_pos F
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hAB : 0 < ⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub, F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]
  have E4 := n3_frame_eqs F 4 (by decide)
  have E5 := n3_frame_eqs F 5 (by decide)
  have key : ⟪F.N 3, x 2 - x 1⟫ * (oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5) =
      -(⟪F.N 3, x 0 - x 1⟫ * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4)) := by
    linear_combination oblX6 x 4 * E5 - oblX6 x 5 * E4
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  have hΔ : 0 < oblX6 x 4 * oblX2 x 5 - oblX2 x 4 * oblX6 x 5 := by
    by_contra hc; push Not at hc
    linarith only [mul_nonneg hAB.le (neg_nonneg.2 hc), mul_pos hκ DW, key, hAB, hc, hκ, DW]
  by_contra hc; push Not at hc
  linarith only [mul_nonneg hc hΔ.le, mul_pos hκ hW, key, hc, hΔ, hκ, hW]

theorem nC_pos (h : PW x F s t) : 0 < ⟪F.N 3, x 6 - x 1⟫ := by
  have Tt := M4.type24OfFac F
  have r0 : 0 < oblX6 x 3 := Tt.X6_pos (v := 3) (by decide)
  have q0 : 0 < oblX2 x 3 := Tt.X2_pos (v := 3) (by decide)
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have E3 := n3_frame_eqs F 3 (by decide)
  have hB := nB_neg h
  by_contra hc; push Not at hc
  linarith only [mul_nonneg r0.le (neg_nonneg.2 hc), mul_pos hκ (sub_pos.2 h.p1),
    mul_pos q0 (neg_pos.2 hB), E3, r0, hc, hκ, q0, hB]

private theorem dp_id (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 3, x 0 - x 1⟫ * (oblX0 x 5 - oblX0 x 3) =
      (oblX6 x 3 - oblX6 x 5) * ⟪F.N 3, x 6 - x 1⟫ - (oblX2 x 5 - oblX2 x 3) * ⟪F.N 3, x 2 - x 1⟫ := by
  have E3 := n3_frame_eqs F 3 (by decide)
  have E5 := n3_frame_eqs F 5 (by decide)
  linear_combination E5 - E3

/-- mirror `K8 <= 0`: `p (1 - e) <= d (1 - q)` from `j6` -/
theorem j8m_of_j6 (F : S0xFac 9 s0x_S24 x) (h : 0 ≤ ⟪F.N 6, x 6 - x 1⟫) : 0 ≤ A59.J8 (Sym.sym24 F) := by
  have hneg := F.neg 6 1 (by decide)
  have hd : 0 < -F.f 6 (x 1) := neg_pos.2 hneg
  unfold A59.J8
  simp only [Sym.sym24_N, Sym.sym24_f]
  have e1 : (x ∘ Sym.pi24) 2 - (x ∘ Sym.pi24) 1 = x 6 - x 1 := by simp [Sym.pi24]
  have e2 : (x ∘ Sym.pi24) 1 = x 1 := by simp [Sym.pi24]
  have e3 : Sym.sig24 8 = 6 := by decide
  rw [e1, e2, e3]
  exact div_nonneg h hd.le

private theorem K8m (h : PW x F s t) : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 := by
  have hK := A61.k8_nonpos (Sym.sym24 F) (j8m_of_j6 F h.j6)
  unfold A59.K8 at hK
  rw [(A61.obl_m F 4 5 rfl).1, (A61.obl_m F 3 3 rfl).1, (A61.obl_m F 4 5 rfl).2.2,
    (A61.obl_m F 3 3 rfl).2.2] at hK
  exact hK

/-- `p < d` (A127 2a). -/
theorem dp_of (h : PW x F s t) : oblX0 x 3 < oblX0 x 5 := by
  have Tt := M4.type24OfFac F
  have p0 : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hκ : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]
  have hB := nB_neg h
  have hC := nC_pos h
  have hfr := fr_of h
  have hid := dp_id F
  have pd := pd_le h
  have K := K8m h
  rcases le_or_gt (oblX2 x 3) (oblX2 x 5) with hqe | hqe
  · by_contra hc; push Not at hc
    have : oblX0 x 5 - oblX0 x 3 ≤ 0 := by linarith
    linarith only [mul_pos (sub_pos.2 hfr) hC, mul_nonneg (sub_nonneg.2 hqe) (neg_nonneg.2 hB.le),
      mul_nonneg hκ.le (neg_nonneg.2 this), hid, hfr, hC, hqe, hB, hκ, this]
  · rcases pd.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at K
      linarith only [mul_pos p0 (sub_pos.2 hqe), K, p0, hqe]

/-! ### the crossing input for `B2 > 0` and the assembly -/

private theorem pure_h40 {s t a d c f p r : ℝ} (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    (p - a) * c - (1 - a) * (c - r) = t * ((1 - a) * f - (1 - d) * c) := by
  subst hp hr; ring

/-- the shape guard `0 < c - (1 - a) z*` (A127: `(p-a) c - α (c-r) = t W > 0`) -/
theorem h40c_pw (h : PW x F s t) : 0 < oblX6 x 4 - (1 - oblX0 x 4) * A61.zstar x := by
  have hCR := h.cr
  have hs : 0 < s := hCR.2.2.2.2.1
  have ht : 0 < t := hCR.2.2.2.2.2.1
  have hx3 := hCR.2.2.2.2.2.2.1
  obtain ⟨hq1, hq2, hq3⟩ := A61.quad_obl F hs ht hx3
  have hp : oblX0 x 3 = 1 + s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by linarith
  have pa := pa_of h
  have key := pure_h40 hp hq3
  have hc := A61.zstar_cross (x := x) pa
  have hW : 0 < (1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4 := h.W
  by_contra hle; push Not at hle
  have e : (oblX0 x 3 - oblX0 x 4) * (oblX6 x 4 - (1 - oblX0 x 4) * A61.zstar x) =
      t * ((1 - oblX0 x 4) * oblX6 x 5 - (1 - oblX0 x 5) * oblX6 x 4) := by
    linear_combination key - (1 - oblX0 x 4) * hc
  linarith only [mul_nonneg (sub_pos.2 pa).le (neg_nonneg.2 hle), mul_pos ht hW, e, pa, hle, ht,
    hW]

/-- the crossing view `T(z*)` (A61 (13)) does not have `x3` strictly deepest: `¬ Depth13`.  This is the
source of Astra's (10) `Q0 <= Z J0` (`A61.closeA` + `noSplit_of_dom` + `¬LexAny`). -/
theorem notDepth13 (h : PW x F s t) : ¬ A61.Depth13 x := by
  have hCR := h.cr
  have hO := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR h.q1 h.r1
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact h.r1
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho h.res.1 h.res.2.1 e)
  have hMD : ⟪x 4 - x 0, x 2 - x 6⟫ < 0 := by
    have := A46b.rho_pos F hCR h.q1 h.r1 h.res (HB.hB_of_core hCR h.q1 h.r1).1; linarith
  intro hD
  rcases A61.closeA F hCR h.q1 h.r1 e3 hMD h.p4 h.j8 (pa_of h) (nB_neg h) (h40c_pw h) hD with h' | h'
  · exact A48b.noSplit_of_dom F hCR h'
  · exact hLx h'

/-- the remaining input of Part 4 (A127 2a `E > LB`, A131 sec. 3) -/
def B2Pos : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t → 0 < B2 x

/-- Part 4 from `B2Pos`: `f < r`, `p < d` proved here, `H5, H6 <= 0` by `P4b.part4b`. -/
theorem part4_of_B2 (hB : B2Pos) : Part4_EndRows := by
  intro x F s t h
  have hB2 := hB x F s t h
  obtain ⟨h5, h6⟩ := P4b.part4b F h.cr h.t1 (fr_of h) (dp_of h) hB2
  exact ⟨hB2, h5, h6⟩

end Minimality.LeafB.P4c
