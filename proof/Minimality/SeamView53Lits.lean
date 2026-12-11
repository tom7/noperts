module

public import Minimality.SeamView53Two
public import Minimality.SeamRouteFrame

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute2
  Minimality.SeamRoute3 Minimality.MidAssembly Minimality.MidG0SeamS Minimality.T24.ResidueRows
  Minimality.TailFlipFacet Minimality.T24.M4 Minimality.Frame

namespace Minimality.Seam337

/-! ### Vector identities (no frame) -/

/-- `d2 = c2` by alternation. -/
theorem d2_of {x : Fin 7 → ℝ³}
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) :
    0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5) := by
  have e : det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5) = det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) := by
    simp only [det3_expand, PiLp.sub_apply]; ring
  rw [e]; exact c2

/-- Pluecker: `d0 = T346 - c2`. -/
theorem d0_split (x : Fin 7 → ℝ³) :
    det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) =
      det3 (x 4 - x 3) (x 6 - x 3) (x 3 - x 5) - det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5) := by
  simp only [det3_expand, PiLp.sub_apply]; ring

/-! ### Frame form -/

theorem T346_frame {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 (x 4 - x 3) (x 6 - x 3) (x 3 - x 5) = Delta x * (-((s + t - 1) * A6 a b c d e f)) := by
  have D := Minimality.SeamRoute2.det3_frame (cvf a b c d e f s t) (cvf_dec h4 h5 hx3) 4 3 6 3 3 5
  rw [D]; congr 1; simp [cvf]; unfold A6; ring

theorem d1_frame {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) =
      Delta x * ((a + c - 1) * s + (t - 1) * (a * f + (1 - c) * (d - 1))) := by
  have D := Minimality.SeamRoute2.det3_frame (cvf a b c d e f s t) (cvf_dec h4 h5 hx3) 6 4 1 2 3 5
  rw [D]; congr 1; simp [cvf]; ring

/-- identity (II) of A269 (needs `g = W - t A6`). -/
theorem d1_II {a b c d e f s t d4 : ℝ}
    (hd4 : d4 = (s - 1) * (a + b + c - 1) + t * (a * (e + f) - (d - 1) * (b + c - 1))) :
    t * (a + b + c - 1) * ((a + c - 1) * s + (t - 1) * (a * f + (1 - c) * (d - 1))) =
      (a + c - 1) * s * (a + b + c - 1) + (t - 1) * (a + c - 1) * d4
        + (t - 1) * (c - 1) * (a + b + c - 1)
        + a * (t - 1) * ((a + b + c - 1) - t * A6 a b c d e f) := by
  subst hd4; unfold A6; ring

/-- `d1 > 0` from `g = 0` (A269). -/
theorem d1_pos_real {a b c d e f s t : ℝ} (hid : t * A6 a b c d e f = a + b + c - 1)
    (hs : 0 < s) (ht : 1 ≤ t) (hd : 1 ≤ d) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hA4 : 0 < a + c - 1) (hW : 0 < a + b + c - 1)
    (hd4 : 0 ≤ (s - 1) * (a + b + c - 1) + t * (a * (e + f) - (d - 1) * (b + c - 1))) :
    0 < (a + c - 1) * s + (t - 1) * (a * f + (1 - c) * (d - 1)) := by
  rcases le_or_gt c 1 with hc | hc
  · have h1 : 0 ≤ (t - 1) * (a * f + (1 - c) * (d - 1)) :=
      mul_nonneg (sub_nonneg.2 ht)
        (add_nonneg (mul_nonneg ha hf) (mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hd)))
    nlinarith [mul_pos hA4 hs]
  · have II := d1_II (d4 := (s - 1) * (a + b + c - 1) + t * (a * (e + f) - (d - 1) * (b + c - 1)))
      (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (s := s) (t := t) rfl
    have hg : (a + b + c - 1) - t * A6 a b c d e f = 0 := by linarith
    rw [hg, mul_zero, add_zero] at II
    have t0 : 0 < t := by linarith
    have h2 : 0 ≤ (t - 1) * (a + c - 1) * ((s - 1) * (a + b + c - 1)
        + t * (a * (e + f) - (d - 1) * (b + c - 1))) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht) hA4.le) hd4
    have h3 : 0 ≤ (t - 1) * (c - 1) * (a + b + c - 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht) (sub_pos.2 hc).le) hW.le
    have h4 : 0 < (a + c - 1) * s * (a + b + c - 1) := mul_pos (mul_pos hA4 hs) hW
    have h5 : 0 < t * (a + b + c - 1) * ((a + c - 1) * s + (t - 1) * (a * f + (1 - c) * (d - 1))) := by
      rw [II]; linarith
    exact pos_of_mul_pos_right h5 (mul_pos t0 hW).le

/-! ### The three literals -/

theorem d0_of {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hD : 0 < Delta x)
    (hA6 : 0 < A6 a b c d e f) (hst : 0 < s + t - 1)
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) :
    det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0 := by
  rw [d0_split, T346_frame h4 h5 hx3]
  have := mul_pos hD (mul_pos hst hA6)
  nlinarith

theorem d1_of {x : Fin 7 → ℝ³} {a b c d e f s t : ℝ}
    (h4 : x 4 - x 1 = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
    (h5 : x 5 - x 1 = d • (x 0 - x 1) + e • (x 2 - x 1) + f • (x 6 - x 1))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hD : 0 < Delta x)
    (hid : t * A6 a b c d e f = a + b + c - 1)
    (hs : 0 < s) (ht : 1 ≤ t) (hd : 1 ≤ d) (ha : 0 ≤ a) (hf : 0 ≤ f)
    (hA4 : 0 < a + c - 1) (hW : 0 < a + b + c - 1)
    (hd4 : 0 ≤ (s - 1) * (a + b + c - 1) + t * (a * (e + f) - (d - 1) * (b + c - 1))) :
    0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) := by
  rw [d1_frame h4 h5 hx3]
  exact mul_pos hD (d1_pos_real hid hs ht hd ha hf hA4 hW hd4)

/-- Real algebra: `a + c - 1 > 0` from `A6 > 0`. -/
theorem A4_pos {a b c d e f : ℝ} (hA6 : 0 < A6 a b c d e f) (hb : 0 < b) (he : 0 < e)
    (hd : 1 ≤ d) (hf : 0 < f) : 0 < a + c - 1 := by
  unfold A6 at hA6
  have h1 : 0 < b * (d + f - 1) := mul_pos hb (by linarith)
  have h2 : 0 < (a + c - 1) * e := by linarith
  exact pos_of_mul_pos_left h2 he.le

/-- The frame facts of the seam route yield all three literals. -/
theorem d_lits_of_frame {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 ≤ t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hg : gdet x = 0)
    (hd : 1 ≤ frameY x 1 0 2 6 5 0) (hD : 0 < Delta x)
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5)) :
    det3 (x 6 - x 4) (x 2 - x 4) (x 3 - x 5) < 0 ∧
    0 < det3 (x 6 - x 4) (x 1 - x 2) (x 3 - x 5) ∧
    0 < det3 (x 6 - x 4) (x 3 - x 2) (x 3 - x 5) := by
  have ht : 0 < t := by linarith
  have hE := frameE_det_ne F
  have h4 := frame_decomp209 hE 4
  have h5 := frame_decomp209 hE 5
  have H := facts_of_fac F hs ht hx3
  have D := fd_of F hx3
  obtain ⟨c1', c2', c3'⟩ := coords3 F hs ht hx3
  have hgq := gdet_eq F hs ht hx3
  have hid := t_id c1' c2' c3' (by rw [← hgq]; exact hg)
  obtain ⟨hA6, -⟩ := facts_poly H
  have hA4 := A4_pos hA6 D.hb D.he hd D.hf
  have hW : 0 < frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2 - 1 := by
    linarith [D.abc]
  have hd4 : 0 ≤ (s - 1) * (frameY x 1 0 2 6 4 0 + frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2 - 1)
      + t * (frameY x 1 0 2 6 4 0 * (frameY x 1 0 2 6 5 1 + frameY x 1 0 2 6 5 2)
        - (frameY x 1 0 2 6 5 0 - 1) * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2 - 1)) := by
    have h := H.d4
    have h' : 0 < dD (frameY x 1 0 2 6) 4 := h
    rw [dD_formula H] at h'
    rw [c1', c2', c3'] at h'
    nlinarith [h']
  exact ⟨d0_of h4 h5 hx3 hD hA6 H.hst c2,
    d1_of h4 h5 hx3 hD hid hs ht1 hd H.p40.le D.hf.le hA4 hW hd4, d2_of c2⟩

/-- `isRupert_seam53b` without the three literals `d0 d1 d2` of the second ParPair: they are derived
from the frame facts of the seam route (`0 < s`, `1 < t`, `gdet = 0`, `1 < d`, `0 < Delta`) and `c2`. -/
theorem isRupert_seam53c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hs : 0 < s) (ht1 : 1 ≤ t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hg : gdet x = 0) (hd : 1 ≤ frameY x 1 0 2 6 5 0) (hD : 0 < Delta x)
    (fA : ⟪F.N 0, x 3 - x 5⟫ < 0) (fB : ⟪F.N 1, x 3 - x 5⟫ < 0)
    (fE : ⟪F.N 4, x 3 - x 5⟫ < 0) (fF : 0 < ⟪F.N 5, x 3 - x 5⟫)
    (c0 : det3 (x 3 - x 2) (x 6 - x 2) (x 3 - x 5) < 0)
    (c1 : 0 < det3 (x 3 - x 2) (x 1 - x 6) (x 3 - x 5))
    (c2 : 0 < det3 (x 3 - x 2) (x 4 - x 6) (x 3 - x 5))
    (f16 : 0 < ⟪x 6 - x 1, x 3 - x 5⟫) (f23 : 0 < ⟪x 3 - x 2, x 3 - x 5⟫)
    (f24 : 0 < ⟪x 4 - x 2, x 3 - x 5⟫)
    (f63 : 0 < ⟪x 3 - x 6, x 3 - x 5⟫) (f64 : 0 < ⟪x 4 - x 6, x 3 - x 5⟫) :
    IsRupert (Finset.univ.image x) := by
  obtain ⟨d0, d1, d2⟩ := d_lits_of_frame F hs ht1 hx3 hg hd hD c2
  exact Minimality.Seam330.isRupert_seam53b F fA fB fE fF c0 c1 c2 d0 d1 d2 f16 f23 f24 f63 f64

/-! ### Satisfiability on the seam `g = 0` (shape `s208seamR6P104_015426` of the w312 sample) -/

noncomputable def xg : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0], !₂[126651099047895271/127145893750000000, 16736227666329849/14784406250000000, 2093280767582809467/635729468750000000], !₂[33421/50000, 17057/250000, 637017/250000], !₂[1151013/1000000, 108317/250000, 4471/25000], !₂[0, 0, 1]]
noncomputable def Ng : Fin 9 → ℝ³ :=
  ![!₂[0, 0, -1], !₂[0, -1, 0], !₂[178840, 178840, -584281], !₂[338183324910564, -137557236836019, 47691067125639], !₂[17057, -554122, 17057], !₂[-1, 0, 0], !₂[1201338936883887273243724, 2296141963369164321711871, -455488741754643858564451], !₂[-2177209088484992974, 633255495239476355, 633255495239476355], !₂[-1014633385094511493, 6066128838559178, 437827903830113507]]
noncomputable def cg : Fin 9 → ℝ := ![0, 0, 178840, 338183324910564, 17057, 0, 2296141963369164321711871, 633255495239476355, 437827903830113507]


noncomputable def Fg : S0xFac 9 s0x_S24 xg where
  f t y := ⟪Ng t, y⟫ - cg t
  N := Ng
  hN t y z := by rw [inner_sub_right]; ring
  zero t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ng, xg, cg])
  neg t i hi := by
    fin_cases t <;> fin_cases i <;> first | (exfalso; revert hi; decide) |
      (norm_num [Minimality.EdgeTieBridge.SeamInst.inner3, Ng, xg, cg])

theorem frameE_xg : frameE xg 1 0 2 6 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frameE, xg]

theorem hx3_xg : xg 3 - xg 0 = (140157 / 125000 : ℝ) • (xg 4 - xg 0) + (49560000 / 20343343 : ℝ) • (xg 5 - xg 0) := by
  ext i; fin_cases i <;> simp [xg] <;> norm_num

theorem hg_xg : gdet xg = 0 := by
  simp only [gdet, frameY, frameE_xg, inv_one, Matrix.one_mulVec, Matrix.det_fin_three]
  simp [xg]
  norm_num

theorem hd_xg : 1 ≤ frameY xg 1 0 2 6 5 0 := by
  simp only [frameY, frameE_xg, inv_one, Matrix.one_mulVec]
  simp [xg]
  norm_num

theorem hD_xg : 0 < Delta xg := by
  simp only [Delta, xg, det3_expand, PiLp.sub_apply]
  norm_num

theorem hyp_g : Minimality.Seam330.Hyp330 xg Fg.N := by
  simp only [Minimality.Seam330.Hyp330, Fg, Ng, xg, Minimality.EdgeTieBridge.SeamInst.inner3,
    det3_expand, PiLp.sub_apply]
  norm_num

/-- Every hypothesis of `isRupert_seam53c` holds at `xg` (with `d0 d1 d2` also true there). -/
theorem rupert_g : IsRupert (Finset.univ.image xg) := by
  obtain ⟨⟨a, b, e, f⟩, ⟨c0, c1, c2⟩, -, ⟨f16, f23, f24, f63, f64⟩⟩ := hyp_g
  exact isRupert_seam53c Fg (by norm_num) (by norm_num) hx3_xg hg_xg hd_xg hD_xg
    a b e f c0 c1 c2 f16 f23 f24 f63 f64

end Minimality.Seam337

