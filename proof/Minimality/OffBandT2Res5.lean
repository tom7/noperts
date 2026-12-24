module

public import Minimality.OffBandT2T1
public import Minimality.OffBandT2PaLift
public import Minimality.OffBandT2C625
public import Minimality.TailQ45Loci

@[expose] public section

/-!
# The off-band tie T2 closed off the edge `X = 0` (and off the Q45-Half branch)

* `atomsW_core` / `atomsW_Y`: on T2 with `t < 1`, the shape is `shp a b c d (e-1) f w` with `w = t / X`, and every
  atom of `OffBandT2C625.Atoms` except `Z0 < 0` holds (`AtomsW`).
* `certC625_Y`: `t < 1`, `p ≤ a` give a 9-row certificate (`p < a`: `certOK9_C625`; `p = a`: `certOK9_pa_lift`
  applied to `lam627`).
* `t2_cert_Y`: `p ≤ a`, `0 < X` give a 9-row certificate (cases `t < 1`, `t = 1`, `t > 1`).
* `residual4_of_residual5`: `OffBandT2Residual4` from `OffBandT2Residual5` (extra hypothesis
  `tauB = 0 ∨ (Q45HalfPred F ∧ Q45Special' F ∧ a < p)`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace Minimality.OffBandT2Res5

open Minimality Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2G0
  Minimality.OffBandT2C1 Minimality.OffBandT2C625 Minimality.OffBandT2PaLift Minimality.OffBandT2T1
  Minimality.OffBandT2Signs Minimality.T24.ResidueRows Minimality.OffBandT2Rows
  Minimality.OffBandT2Assemble

/-! ## (1) `Atoms` without `Z0 < 0` -/

/-- The atoms of `OffBandT2C625.Atoms` except `hZ0`. -/
structure AtomsW (a b c d E f w : ℝ) : Prop where
  hw : 0 < w
  hb : 0 < b
  hc : 0 < c
  hf : 0 < f
  he : 0 < E + 1
  hP : 0 < Pp a b c d E f
  hX : 0 < Xx a b c d E f
  hgp : 0 < gg a b c d E f
  hhg : 0 < OffBandT2C625.hg a b c d E f w
  homt : 0 < omt a b c d E f w
  hbep : 0 < bep a b c d E f w
  hF1 : 0 < F1 b c E f
  hgcy : 0 < gcy a b c d E f w
  hr : 0 < rr a b c d E f w
  hq : 0 < qq a b c d E f w
  hp : 0 < pp a b c d E f w
  hW : 0 < WW a b c d E f w
  hac : 0 ≤ ac1 a c
  habc : 0 < abc1 a b c
  hEch : 0 < Ech d E f
  hgam : gam (shp a b c d E f w) ≤ 0

theorem AtomsW.atoms {a b c d E f w : ℝ} (W : AtomsW a b c d E f w) (hZ0 : Z0 a b c d E f < 0) :
    Atoms a b c d E f w :=
  ⟨W.hw, W.hb, W.hc, W.hf, W.he, W.hP, W.hX, W.hgp, W.hhg, W.homt, W.hbep, W.hF1, W.hgcy, W.hr,
    W.hq, W.hp, W.hW, W.hac, W.habc, W.hEch, hZ0, W.hgam⟩

private theorem Z1_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < Z1 a b c d E f := by
  have := H.hP; have := H.hX; have := H.hb; have := H.he
  simp only [Z1]; positivity

private theorem Z2_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < Z2 a b c d E f := by
  have := H.hP; have := H.hX; have := H.hc; have := H.hf
  simp only [Z2]; positivity

private theorem K_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < Kk a b c d E f := by
  have := H.hP; have := H.hX; have := H.he
  simp only [Kk]; positivity

private theorem Br_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < Br a b c d E f := by
  have := H.hP; have := H.hgp; have := Z1_posW H; have := H.hEch
  simp only [Br]; positivity

private theorem lL5_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < lL5 a b c d E f w :=
  posL5 _ _ _ _ _ _ _ _ _ _ _ (K_posW H) (Z2_posW H) H.hhg H.homt H.hw H.hX H.hF1
    H.hEch H.hf H.hbep H.habc

private theorem lam627_nonnegW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) (i : Fin 9) :
    0 ≤ lam627 a b c d E f w i := by
  have hD := posD4 _ _ _ _ _ _ _ _ _ _ _ _ H.hX H.hbep H.hw H.hf (Br_posW H) H.hc H.hP H.hhg
    H.hEch H.hq (K_posW H) H.habc
  have hL2 := posL2 _ _ _ _ _ _ H.hP H.hX H.hbep H.hr H.hac H.hb
  have hL5 := lL5_posW H
  have hP4 := posP4 _ _ _ _ _ _ _ _ H.hX H.hbep H.hr H.hP H.hhg H.he H.hW H.hp
  have hM4 : 0 < lM4 a b c d E f w := by
    have := H.hP; have := H.hbep; have := K_posW H; have := H.hgp
    simp only [lM4]; positivity
  have h1 : 0 < lD4 a b c d E f w := hD
  have h2 : 0 < lL2 a b c d E f w := hL2
  have h4 : 0 < lP4 a b c d E f w := hP4
  have hw := H.hw
  fin_cases i <;> simp [lam627] <;> positivity

private theorem kap_posW {a b c d E f w : ℝ} (H : AtomsW a b c d E f w) : 0 < kap a b c d E f w := by
  have := H.hP; have := H.hgcy; have := H.hr; have := K_posW H; have := H.hhg
  simp only [kap]; positivity

/-! ## (2) The `p = a` stratum of C625 (`t < 1`): lift of `lam627` -/

private theorem certOK9_pa_C625 {a b c d E f w : ℝ} (W : AtomsW a b c d E f w)
    (hZ0 : Z0 a b c d E f = 0) : ∃ lam, CertOK9 (shp a b c d E f w) lam := by
  have hZ1 := mul_pos W.hw (Z1_posW W)
  have hZ2 := mul_pos W.hw (Z2_posW W)
  have epa := OffBandT2C625.hpa a b c d E f w
  have eqb := OffBandT2C625.hqb a b c d E f w
  have erc := OffBandT2C625.hrc a b c d E f w
  have hpa' : (shp a b c d E f w).p = (shp a b c d E f w).a := by
    show pp a b c d E f w = a
    rw [hZ0, mul_zero] at epa; linarith
  have hqb' : 0 ≤ (shp a b c d E f w).q - (shp a b c d E f w).b := by
    show 0 ≤ qq a b c d E f w - b
    rw [eqb]; exact hZ1.le
  have hrc' : 0 ≤ (shp a b c d E f w).r - (shp a b c d E f w).c := by
    show 0 ≤ rr a b c d E f w - c
    rw [erc]; exact hZ2.le
  have hZ : (shp a b c d E f w).q ≠ (shp a b c d E f w).b ∨
      (shp a b c d E f w).r ≠ (shp a b c d E f w).c := by
    left
    show qq a b c d E f w ≠ b
    intro h; rw [h, sub_self] at eqb; linarith
  have eb : bepG (shp a b c d E f w) = bep a b c d E f w := by
    simp only [bepG, shp, OffBandT2C625.bep]; ring
  have h5 : lam627 a b c d E f w 5 = lL5 a b c d E f w := rfl
  have h6 : lam627 a b c d E f w 6 = 0 := rfl
  exact certOK9_pa_lift (shp a b c d E f w) hpa' hqb' hrc' hZ W.hf W.hb
    (fun _ => by rw [eb]; exact W.hbep) (lam627 a b c d E f w) (lam627_nonnegW W)
    (fun _ => h6) (fun h => absurd h (not_lt.2 W.hgam)) (kap a b c d E f w) (kap_posW W)
    ⟨fun _ => by rw [h5]; exact lL5_posW W, fun h => absurd h (not_lt.2 W.hgam)⟩
    (mOf627 a b c d E f w)

/-! ## (3) The atoms from the T2 facts (pure core) -/

private theorem atomsW_core {a b c d e f s t p q r w : ℝ}
    (hp3 : p = 1 + s * (a - 1) + t * (d - 1)) (hq3 : q = s * b + t * e) (hr3 : r = s * c + t * f)
    (htie : tieF a b c d e f s t = 0) (hX : 0 < Xf a b c d e f) (hwX : w * Xf a b c d e f = t)
    (hs1 : 1 < s) (ht : 0 < t) (ht1 : t < 1)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (hf : 0 < f)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hW : 0 < q + r - 1) (hA4 : 1 < a + c)
    (hf1 : 0 < d * r - f * p) (ha2 : 0 < a2f a b c d e f) (hhgN : 0 < hgNf a b c d e f s t) :
    p = pp a b c d (e - 1) f w ∧ q = qq a b c d (e - 1) f w ∧ r = rr a b c d (e - 1) f w ∧
      AtomsW a b c d (e - 1) f w := by
  have hw : 0 < w := by
    have h : 0 < w * Xf a b c d e f := by rw [hwX]; exact ht
    exact (pos_iff_pos_of_mul_pos h).2 hX
  have hsP : w * Pf a b c d e f = s - 1 := by
    have h1 : Xf a b c d e f * (w * Pf a b c d e f - (s - 1)) = 0 := by
      unfold tieF at htie; linear_combination (Pf a b c d e f) * hwX - htie
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hX.ne'
    · linarith
  have eX : Xx a b c d (e - 1) f = Xf a b c d e f := rfl
  have eP : Pp a b c d (e - 1) f = Pf a b c d e f := by simp only [Pp, Pf]; ring
  have hPf : 0 < Pf a b c d e f := P_pos_of_tie hs1 ht htie hX
  have ep : p = pp a b c d (e - 1) f w := by
    simp only [pp, Z0, eP, eX]; rw [hp3]
    linear_combination (-(a - 1)) * hsP + (-(d - 1)) * hwX
  have eq : q = qq a b c d (e - 1) f w := by
    simp only [qq, Z1, eP, eX]; rw [hq3]
    linear_combination (-b) * hsP + (-e) * hwX
  have er : r = rr a b c d (e - 1) f w := by
    simp only [rr, Z2, eP, eX]; rw [hr3]
    linear_combination (-c) * hsP + (-f) * hwX
  have egg : gg a b c d (e - 1) f = a2f a b c d e f := by simp only [gg, Pp, a2f]; ring
  have ehg : Xf a b c d e f * OffBandT2C625.hg a b c d (e - 1) f w = hgNf a b c d e f s t := by
    have ht' := htie
    unfold tieF at ht'
    simp only [OffBandT2C625.hg, egg]
    simp only [hgNf, Echf, a2f, Pf] at ht' ⊢
    linear_combination (c * (d + e - 1) - f * (a + b - 1)) * hwX + ht'
  have egam : gam (shp a b c d (e - 1) f w) =
      -(1 - t) * f * (a + b + c - 1) - c * s * Xf a b c d e f := by
    simp only [gam, shp, ← ep, ← eq, ← er]
    rw [hp3, hq3, hr3]; simp only [Xf]; ring
  have hgam : gam (shp a b c d (e - 1) f w) ≤ 0 := by
    rw [egam]
    linarith only [mul_pos (mul_pos (sub_pos.2 ht1) hf) (by linarith : (0 : ℝ) < a + b + c - 1),
      mul_pos (mul_pos hc (by linarith : (0 : ℝ) < s)) hX, hb, hA4, ht1, hf, hc, hs1, ht, hX]
  have egb : gam (shp a b c d (e - 1) f w) =
      b * (d * r - f * p) - (a + c - 1) * bep a b c d (e - 1) f w := by
    simp only [gam, shp, OffBandT2C625.bep, ← ep, ← eq, ← er]; ring
  have hbep : 0 < bep a b c d (e - 1) f w := by
    by_contra h
    push Not at h
    have h1 := mul_pos hb hf1
    have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ a + c - 1) (neg_nonneg.2 h)
    linarith only [hgam, egb, h1, h2]
  have egcy : gcy a b c d (e - 1) f w = (1 - t) * a2f a b c d e f := by
    simp only [gcy, gam627, Y627, OffBandT2C625.f1, OffBandT2C625.bep, ← ep, ← eq, ← er]
    rw [hp3, hq3, hr3]; simp only [a2f]; ring
  have eE : Ech d (e - 1) f = a2f a b c d e f + Pf a b c d e f := by
    simp only [Ech, a2f, Pf]; ring
  refine ⟨ep, eq, er, ?_⟩
  exact
    { hw := hw
      hb := hb
      hc := hc
      hf := hf
      he := by linarith
      hP := by rw [eP]; exact hPf
      hX := hX
      hgp := by rw [egg]; exact ha2
      hhg := by
        have h : 0 < Xf a b c d e f * OffBandT2C625.hg a b c d (e - 1) f w := by
          rw [ehg]; exact hhgN
        exact (pos_iff_pos_of_mul_pos h).1 hX
      homt := by simp only [omt, eX]; rw [hwX]; linarith
      hbep := hbep
      hF1 := f1_pos_T2 (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) hb hc hA4.le ha2 hX.le
      hgcy := by rw [egcy]; exact mul_pos (sub_pos.2 ht1) ha2
      hr := by rw [← er]; exact hr
      hq := by rw [← eq]; exact hq
      hp := by rw [← ep]; exact hp
      hW := by simp only [WW, ← eq, ← er]; exact hW
      hac := by simp only [ac1]; linarith
      habc := by simp only [abc1]; linarith
      hEch := by rw [eE]; linarith
      hgam := hgam }

/-! ## Non-vacuity (pure core, exact rationals; not full hole points)
`p < a` (`d = 4/5`, `t = 9/10`, `s = 3/2`, `w = 2/3`) and `p = a` (`d = 1`, `t = 1/2`, `s = 13/10`, `w = 2/5`). -/

example : ∃ lam, CertOK9 (shp 1 (1/2) 1 (4/5) (3 - 1) (1/2) (2/3)) lam := by
  obtain ⟨-, -, -, W⟩ := atomsW_core (a := 1) (b := 1/2) (c := 1) (d := 4/5) (e := 3) (f := 1/2)
    (s := 3/2) (t := 9/10) (p := 41/50) (q := 69/20) (r := 39/20) (w := 2/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [tieF, Xf, Pf]) (by norm_num [Xf])
    (by norm_num [Xf]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [a2f]) (by norm_num [hgNf, Echf, Xf])
  exact ⟨_, certOK9_C625 (W.atoms (by norm_num [Z0, Pp, Xx]))⟩

example : ∃ lam, CertOK9 (shp 1 (1/2) 1 1 (3 - 1) (1/2) (2/5)) lam := by
  obtain ⟨-, -, -, W⟩ := atomsW_core (a := 1) (b := 1/2) (c := 1) (d := 1) (e := 3) (f := 1/2)
    (s := 13/10) (t := 1/2) (p := 1) (q := 43/20) (r := 31/20) (w := 2/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [tieF, Xf, Pf]) (by norm_num [Xf])
    (by norm_num [Xf]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [a2f]) (by norm_num [hgNf, Echf, Xf])
  exact certOK9_pa_C625 W (by norm_num [Z0, Pp, Xx])

/-! ## (4) Frame form -/

section Y

variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

private theorem atomsW_Y (H : Facts Y s t) (hs1 : 1 < s) (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (ht1 : t < 1) :
    ∃ w, shY Y = shp (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) w ∧
      AtomsW (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) w := by
  obtain ⟨e30, e31, e32⟩ := x3coordsS H
  have hx := t2f_of_facts H hs1 hq1 hA4 hg
  have hX := x_pos_of_t_le_one_Y H ht1.le hA4 hg
  have htie : tieF (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t = 0 := by
    rw [← sig_coord Y s t]; exact hσ
  refine ⟨t / Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2), ?_⟩
  obtain ⟨ep, eq, er, W⟩ := atomsW_core e30 e31 e32 htie hX (div_mul_cancel₀ t hX.ne') hs1 H.ht
    ht1 H.p41 H.p42 H.p51 H.p52 H.p30 H.p31 H.p32 hx.hW hA4 hx.hf1 (a2_coord H) (hgN_pos_Y H hσ)
  refine ⟨?_, W⟩
  simp only [shY, shp, ← ep, ← eq, ← er, sub_add_cancel]

/-- **C625, frame form**, `t < 1`, `p ≤ a` (both `p < a` and `p = a`). -/
theorem certC625_Y (H : Facts Y s t) (hs1 : 1 < s) (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (ht1 : t < 1) (hpa : Y 3 0 ≤ Y 4 0) :
    ∃ lam, CertOK9 (shY Y) lam := by
  obtain ⟨w, hsh, W⟩ := atomsW_Y H hs1 hq1 hA4 hg hσ ht1
  have ep : Y 3 0 = pp (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) w := congrArg Sh.p hsh
  have epa := OffBandT2C625.hpa (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) w
  rw [hsh]
  rcases hpa.lt_or_eq with h | h
  · have hZ0 : Z0 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg W.hw.le hc]
    exact ⟨_, certOK9_C625 (W.atoms hZ0)⟩
  · have hZ0 : Z0 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) = 0 := by
      have h0 : w * Z0 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1 - 1) (Y 5 2) = 0 := by
        rw [← epa, ← ep, h, sub_self]
      rcases mul_eq_zero.1 h0 with h' | h'
      · exact absurd h' W.hw.ne'
      · exact h'
    exact certOK9_pa_C625 W hZ0

/-- `tau > 0` from `X > 0` on the tie (J2). -/
private theorem tau_pos_of_X (H : Facts Y s t) (hσ : OffBandT2Wire.sigB Y s t = 0)
    (hX : 0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)) :
    0 < OffBandT2Wire.tauB Y s t := by
  rw [tau_coord]; rw [sig_coord] at hσ
  have h := J2 (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t
  rw [hσ, mul_zero, add_zero] at h
  have : 0 < t * tauF (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2) s t := by
    rw [h]; exact mul_pos H.hst hX
  exact (pos_iff_pos_of_mul_pos this).1 H.ht

/-- `Lc1 > 0` on `t > 1` (I3 when `gam ≤ 0`; `c X > 0` when `gam > 0`). -/
private theorem lc1_pos_of_t_gt (H : Facts Y s t) (ht1 : 1 < t)
    (hX : 0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)) : 0 < Lc1 (shY Y) := by
  by_cases hgm : gam (shY Y) ≤ 0
  · refine lc1_pos_of_le _ hgm (lt_of_not_ge fun h => ?_)
    exact absurd ((t_le_one_iff_lsel5_Y H).2 h) (not_le.2 ht1)
  · exact lc1_pos_of_gt _ (not_le.1 hgm) H.p42 hX

/-- **T2 closed off `X = 0`**: `p ≤ a` and `0 < X` give a 9-row certificate. -/
theorem t2_cert_Y (H : Facts Y s t) (hs1 : 1 < s) (hq1 : 1 < Y 3 1) (hA4 : 1 < Y 4 0 + Y 4 2)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hσ : OffBandT2Wire.sigB Y s t = 0) (hpa : Y 3 0 ≤ Y 4 0)
    (hX : 0 < Xf (Y 4 0) (Y 4 1) (Y 4 2) (Y 5 0) (Y 5 1) (Y 5 2)) :
    ∃ lam, CertOK9 (shY Y) lam := by
  rcases lt_trichotomy t 1 with ht1 | ht1 | ht1
  · exact certC625_Y H hs1 hq1 hA4 hg hσ ht1 hpa
  · exact cert9_of_t_eq_one H ht1 hs1 hg
  · have hL := lc1_pos_of_t_gt H ht1 hX
    have hτ := (tau_pos_of_X H hσ hX).le
    rcases hpa.lt_or_eq with h | h
    · exact ⟨_, certOK9_C1_Y H hs1 hq1 hA4 hg hσ hτ h hL⟩
    · exact certOK9_C1_pa_Y H hs1 hq1 hA4 hg hσ hτ h hL

/-- The decomposition `x3 - x0 = s (x4 - x0) + t (x5 - x0)` is unique (`a1 ≠ 0`). -/
private theorem x3_decomp_unique {s' t' : ℝ} (H : Facts Y s t) (H' : Facts Y s' t') : s' = s ∧ t' = t := by
  obtain ⟨-, e31, e32⟩ := x3coordsS H
  obtain ⟨-, f31, f32⟩ := x3coordsS H'
  have ha1 := H.a1
  have ea1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det =
      Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1]
    simp; ring
  rw [ea1] at ha1
  have h1 : (s - s') * Y 4 1 + (t - t') * Y 5 1 = 0 := by linear_combination f31 - e31
  have h2 : (s - s') * Y 4 2 + (t - t') * Y 5 2 = 0 := by linear_combination f32 - e32
  have h3 : (s - s') * (Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2) = 0 := by
    linear_combination (-Y 5 2) * h1 + Y 5 1 * h2
  rcases mul_eq_zero.1 h3 with h | h
  · have hs : s' = s := by linarith
    rw [← hs, sub_self, zero_mul, zero_add] at h1
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact ⟨hs, by linarith⟩
    · exact absurd h' H.p51.ne'
  · exact absurd h ha1.ne'

end Y

/-! ## (5) Residual5 and the wiring -/

open scoped RealInnerProductSpace
open Finset Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire

/-- `¬ Q45HalfPred F` gives `¬ Q45HalfHyp F s t` at the (unique) decomposition `(s, t)`. -/
theorem notHyp_of_notPred {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hn : ¬ T24.Q45HalfPred F) : ¬ T24.Q45.Q45HalfHyp F s t := by
  intro hh
  apply hn
  intro s' t' hs' ht' _ hx3'
  obtain ⟨e1, e2⟩ := x3_decomp_unique (facts_of_fac F hs ht hx3) (facts_of_fac F hs' ht' hx3')
  subst e1 e2
  exact hh

/-- On T2 with `tau > 0`, `Q45HalfHyp F s t` forces `a < p` (the converse direction of
`pa_le_of_notQ45hyp`). -/
private theorem ap_lt_of_Q45hyp {x : Fin 7 → ℝ³} {s t : ℝ} (F : S0xFac 9 s0x_S24 x)
    (hE : (frameE x 1 0 2 6).det ≠ 0) (H : Facts (frameY x 1 0 2 6) s t) (hs1 : 1 < s)
    (hσ : OffBandT2Wire.sigB (frameY x 1 0 2 6) s t = 0)
    (hτ : 0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t) (hQ : T24.Q45.Q45HalfHyp F s t) :
    frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 := by
  obtain ⟨-, -, hk⟩ := kJY_neg H hσ hτ
  have h := (hQ.1 (kJ_Omega_neg hE H hk)).2 hs1
  rw [← F.hN 5 (x 3) (x 4), f5_frame F hE 3, f5_frame F hE 4] at h
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (neg_nonneg.2 h0.le)]

/-- `OffBandT2Residual4` restricted to the edge `tauB = 0` (equivalently `X = 0`, by J2) and the
Q45-Half branch (where `Hole24` carries `Q45Special'`, and `tau > 0` forces `a < p`). -/
def OffBandT2Residual5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      (OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0)) → ¬ IsLocallyRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual4_of_residual5 (h : OffBandT2Residual5) : OffBandT2Residual4 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hNR
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hσB := sigB_of_sigma F H hσ
  have hτ := tau_of_T2 hdom hst hσ
  by_cases hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl hτ0) hNR
  have hτp : 0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t := lt_of_le_of_ne hτ (Ne.symm hτ0)
  by_cases hQ : T24.Q45HalfPred F
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
      (Or.inr ⟨hQ, TailQ45Loci.q45Special_of_core hdom hQ,
        ap_lt_of_Q45hyp F (frameE_det_ne_of_fac F) H hs1 hσB hτp
          (hQ s t C.hs C.ht (by linarith [H.hst]) C.hx3)⟩) hNR
  have hpa := pa_le_of_notQ45hyp F (frameE_det_ne_of_fac F) H hs1 hσB hτp
    (notHyp_of_notPred F C.hs C.ht C.hx3 hQ)
  have hX := x_pos_of_tau_Y H hσB hτp
  exact Or.inr (Or.inr (t2_cert_Y H hs1 C.hq1 C.hA4 C.hg hσB hpa hX))

end Minimality.OffBandT2Res5
