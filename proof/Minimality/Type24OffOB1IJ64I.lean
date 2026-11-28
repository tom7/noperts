module

public import Minimality.Type24OffOB1IJ64H

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the whole residue of the right-angle `64` tie in one statement (job J64SC)

nopert229 notes/RESMAP-OFFOB1.md section J64SC.

`J64IL` collects what the J64 lineage (`J64RL` … `J64HL`, files IJ64D–IJ64H) leaves of the right-angle `64` tie
inside the region (`a4, a5 ≥ 1` and the two `OW` conditions `a4 c3 < a3 c4`, `a5 b3 < a3 b5`).  New here:
* **the double wall with `c ≤ 0` is empty** (`j64i_dwc`): on the wall `a3 = 1` (`j64i_a3`), `c3 = s c4 + t c5`
  (`oblX6_comb`) and the right angle gives `s ≥ 1` for `c ≤ 0`, so `c3 > c4` against `a4 c3 < a3 c4`;
* **`6` below `1` along `e5` excludes the `5`-valley on the wall** (`j64i_hlc`, plane algebra `j64i_alg` in the
  cube-corner frame): with `b5 > b3` (`OW`) the products of the two strict letters contradict `5 ≤ 3` along `e5`;
  so the third `J64HL` disjunct is empty;
* **`J64HAm3`**: the second `J64HL` disjunct (`1` below `0` along `d`, `6 ~ 2` along `e5`) is a lex cell of the
  view `(d, x 6 - x 4, x 5 - x 0)` (the tie `0 ~ 5` along `d` and `x 6 - x 4` is broken at level 3 by `|e5|² > 0`).
What is left (`J64IL`): on the wall the tie `0 ~ 1` along `d`; off the wall the `5`-valley (whose residue is the
`J64GL` ties), `c ≤ 0` off the valley, or `c > 0` off the valley with the tie `2 ~ 6` along `e5`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64I
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- On the double wall `a3 = 1` (`0345 ∥ 126`). -/
theorem j64i_a3 (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1) : oblX0 x 3 = 1 := by
  obtain ⟨hi, hj⟩ := j64h_n5ij F ha4 ha5
  have e : ⟪F.N 5, x 3 - x 0⟫ = 0 := by
    rw [show x 3 - x 0 = (x 3 - x 4) - (x 0 - x 4) by abel, inner_sub_right, hi, hj, sub_zero]
  rw [F.inner_sub 5 3 0, j64e5_ev5 F 3] at e
  have P := F.neg 5 0 (by decide)
  have : (oblX0 x 3 - 1) * F.f 5 (x 0) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- `oblX0` of an affine combination (as `Type24.oblX6_comb`). -/
theorem j64i_x0comb {v a b : Fin 7} {s t : ℝ} (h : x v = x 0 + s • (x a - x 0) + t • (x b - x 0)) :
    oblX0 x v = (1 - s - t) * oblX0 x 0 + s * oblX0 x a + t * oblX0 x b := by
  simp only [oblX0, h]
  have e : vol3 (x 0 + s • (x a - x 0) + t • (x b - x 0) - x 1) (x 2 - x 1) (x 6 - x 1) =
      (1 - s - t) * vol3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) +
        s * vol3 (x a - x 1) (x 2 - x 1) (x 6 - x 1) +
        t * vol3 (x b - x 1) (x 2 - x 1) (x 6 - x 1) := by
    simp only [vol3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

/-- **`a5 = 1` with `c ≤ 0` is empty** (the double wall with `c ≤ 0` among it): with the right angle `0 4 3`,
`a4 ≥ 1`, `a5 = 1` and `⟪e4, e5⟫ ≤ 0`, `a4 c3 - a3 c4 = (s - 1) c4 + t a4 c5 > 0` (`s ≥ 1` from the right angle). -/
theorem j64i_a51 (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : oblX0 x 5 = 1) (hc : ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0)
    (hw : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0) : False := by
  obtain ⟨s, t, _hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hR := j64e5_ra hdec
  rw [hra] at hR
  have hE0 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hs1 : 1 ≤ s := by
    by_contra h; push Not at h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) hE0, mul_nonpos_of_nonneg_of_nonpos ht0.le hc]
  have h3 : x 3 = x 0 + s • (x 4 - x 0) + t • (x 5 - x 0) := by rw [add_assoc, ← hdec]; abel
  have c3 := Type24.oblX6_comb h3
  rw [Type24.oblX6_zero, mul_zero, zero_add] at c3
  have T := M4.type24OfFac F
  have a3 := j64i_x0comb h3
  rw [T.oblX0_zero', ha5] at a3
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  rw [a3, c3] at hw
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hc4.le, mul_pos (mul_pos ht0 (by linarith : (0 : ℝ) < oblX0 x 4)) hc5]

/-- The plane algebra of `j64i_hlc` (orthogonal frame `i, j`, `|i|² = A`, `|j|² = B`; coordinates `⟪·, i⟫`,
`⟪·, j⟫`: `(a1, b1)` of `u = x 1 - x 6`, `(aw, bw)` of `w = x 5 - x 3`, `(ae, be)` of `e5`, `(n, m)` of `N016`):
`N016 ⊥ u` and `⟪N016, w⟫ < 0` give `aw b1 < a1 bw`; with `⟪u, e5⟫ > 0` the combination
`A be (a1 bw - aw b1) + aw (B ae a1 + A be b1) = a1 (B ae aw + A be bw)` is positive, against `⟪w, e5⟫ ≤ 0`. -/
theorem j64i_alg {A B a1 b1 aw bw ae be n m : ℝ} (hA : 0 < A) (hB : 0 < B) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hn : 0 < n) (haw : 0 < aw) (hbe : 0 < be) (H0 : B * a1 * n + A * b1 * m = 0)
    (H3 : B * aw * n + A * bw * m < 0) (H1 : 0 < B * ae * a1 + A * be * b1)
    (Hv : B * ae * aw + A * be * bw ≤ 0) : False := by
  have k1 : B * n * (aw * b1 - a1 * bw) < 0 := by
    have : b1 * (B * aw * n + A * bw * m) < 0 := mul_neg_of_pos_of_neg hb1 H3
    have e : B * n * (aw * b1 - a1 * bw) = b1 * (B * aw * n + A * bw * m) - bw * (B * a1 * n + A * b1 * m) := by
      ring
    rw [e, H0, mul_zero, sub_zero]; exact this
  have k2 : 0 < a1 * bw - aw * b1 := by
    have hBn := mul_pos hB hn
    by_contra h; push Not at h
    nlinarith [mul_nonneg hBn.le (by linarith : (0 : ℝ) ≤ aw * b1 - a1 * bw)]
  have k3 : 0 < A * be * (a1 * bw - aw * b1) + aw * (B * ae * a1 + A * be * b1) :=
    add_pos (mul_pos (mul_pos hA hbe) k2) (mul_pos haw H1)
  have e : A * be * (a1 * bw - aw * b1) + aw * (B * ae * a1 + A * be * b1) = a1 * (B * ae * aw + A * be * bw) := by
    ring
  rw [e] at k3
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha1.le Hv]

/-- **On the double wall `6` below `1` along `e5` excludes the `5`-valley** (given `b5 > b3`): with the right angle
`0 4 3`, `⟪x 6, e5⟫ < ⟪x 1, e5⟫` and `0 < a3 b5 - a5 b3`, the vertex `5` is strictly above `3` along `e5`. -/
theorem j64i_hlc (F : S0xFac 9 s0x_S24 x) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (h61 : ⟪x 6, x 5 - x 0⟫ < ⟪x 1, x 5 - x 0⟫)
    (hv3 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) (hw : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3) :
    False := by
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  obtain ⟨hi, hj⟩ := j64h_n5ij F ha4 ha5
  have nu : ⟪F.N 5, x 1 - x 6⟫ = 0 := j64h_n5b F (a := 1) (b := 6) (by decide) (by decide)
  have ne : ⟪F.N 5, x 5 - x 0⟫ = 0 := j64f_n5e F ha5
  have n54 : ⟪F.N 5, x 5 - x 4⟫ = 0 := by
    rw [show x 5 - x 4 = (x 5 - x 0) + (x 0 - x 4) by abel, inner_add_right, ne, hi, add_zero]
  have nw : ⟪F.N 5, x 5 - x 3⟫ = 0 := by
    rw [show x 5 - x 3 = (x 5 - x 4) - (x 3 - x 4) by abel, inner_sub_right, n54, hj, sub_zero]
  -- coordinates of u = x 1 - x 6
  have pu := j64h_pos F ha4 ha5 hra nu
  have ha1 := pu.1 (j64g_dn F (t := 8) (a := 1) (b := 6) (by decide) (by decide))
  have hb1 := pu.2 (j64g_dn F (t := 4) (a := 1) (b := 6) (by decide) (by decide))
  -- coordinates of x 5 - x 4
  have p5 := j64h_pos F ha4 ha5 hra n54
  have hp := p5.1 (j64g_dn F (t := 8) (a := 5) (b := 4) (by decide) (by decide))
  have hq := p5.2 (j64g_dn F (t := 4) (a := 5) (b := 4) (by decide) (by decide))
  have haw : 0 < ⟪x 5 - x 3, x 0 - x 4⟫ := by
    rw [show x 5 - x 3 = (x 5 - x 4) - (x 3 - x 4) by abel, inner_sub_left, real_inner_comm (x 0 - x 4) (x 3 - x 4), hra,
      sub_zero]; exact hp
  have hbe : 0 < ⟪x 5 - x 0, x 3 - x 4⟫ := by
    rw [show x 5 - x 0 = (x 5 - x 4) - (x 0 - x 4) by abel, inner_sub_left, hra, sub_zero]; exact hq
  -- N016 (index 1): `⟪N1, u⟫ = 0`, `⟪N1, i⟫ > 0`, `⟪N1, w⟫ < 0` from `b5 > b3`
  have N0 : ⟪F.N 1, x 1 - x 6⟫ = 0 := j64g_z F (t := 1) (a := 1) (b := 6) (by decide) (by decide)
  have Nn : 0 < ⟪F.N 1, x 0 - x 4⟫ := j64g_up F (t := 1) (a := 0) (b := 4) (by decide) (by decide)
  have ev1 : ∀ v : Fin 7, F.f 1 (x v) = oblX2 x v * F.f 1 (x 2) := by
    intro v
    have e := M4.fac_eval F 1 v
    rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [e]; ring
  have hb : oblX2 x 3 < oblX2 x 5 := by rw [j64i_a3 F ha4 ha5, ha5] at hw; linarith
  have N3 : ⟪F.N 1, x 5 - x 3⟫ < 0 := by
    rw [F.inner_sub 1 5 3, ev1 5, ev1 3]
    nlinarith [F.neg 1 2 (by decide)]
  -- the four decompositions
  have D0 := j64h_dec F ha4 ha5 hra nu (F.N 1)
  have D3 := j64h_dec F ha4 ha5 hra nw (F.N 1)
  have D1 := j64h_dec F ha4 ha5 hra ne (x 1 - x 6)
  have Dv := j64h_dec F ha4 ha5 hra ne (x 5 - x 3)
  have h1 : 0 < ⟪x 1 - x 6, x 5 - x 0⟫ := by rw [inner_sub_left]; linarith
  have hv : ⟪x 5 - x 3, x 5 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have hAB := mul_pos hA hB
  rw [N0, mul_zero] at D0
  refine j64i_alg (A := ⟪x 0 - x 4, x 0 - x 4⟫) (B := ⟪x 3 - x 4, x 3 - x 4⟫) (m := ⟪F.N 1, x 3 - x 4⟫)
    (ae := ⟪x 5 - x 0, x 0 - x 4⟫) (bw := ⟪x 5 - x 3, x 3 - x 4⟫) hA hB ha1 hb1 Nn haw hbe ?_ ?_ ?_ ?_
  · linarith
  · linarith [mul_neg_of_pos_of_neg hAB N3]
  · linarith [mul_pos hAB h1]
  · linarith [mul_nonpos_of_nonneg_of_nonpos hAB.le hv]

set_option maxHeartbeats 2000000 in
/-- **`J64HAm3`**: on the double wall of the right-angle `64` tie, `1` below `0` along `d = x 2 - x 6` and the tie
`6 ~ 2` along `e5` (= `0 ~ 5` along `d`), the view `(d, x 6 - x 4, x 5 - x 0)` is a lex cell (up
`012 025 126 235 236`; rim `0 1 6 3 5` with `6 < 1 < 0`, `6 < 3` and `0 < 5` at level 3). -/
theorem lexAny_of_j64HAm3 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (ha4 : oblX0 x 4 = 1) (ha5 : oblX0 x 5 = 1)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (h10 : ⟪x 1, x 2 - x 6⟫ < ⟪x 0, x 2 - x 6⟫)
    (h62 : ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨_, d43⟩ := j64h_4d F ha4 ha5 hra
  have e46 := j64h_46d F h4 h5 ha4 ha5 hra
  have p := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide))
  have ha1 := p.1 (j64g_dn F (t := 8) (a := 1) (b := 6) (by decide) (by decide))
  have hb1 := p.2 (j64g_dn F (t := 4) (a := 1) (b := 6) (by decide) (by decide))
  have p2 := j64h_pos F ha4 ha5 hra (j64h_n5b F (a := 2) (b := 6) (by decide) (by decide))
  have ha2 := p2.1 (j64g_dn F (t := 8) (a := 2) (b := 6) (by decide) (by decide))
  have hb2 := p2.2 (j64g_dn F (t := 4) (a := 2) (b := 6) (by decide) (by decide))
  have hA : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have hB : 0 < ⟪x 3 - x 4, x 3 - x 4⟫ := real_inner_self_pos.2 (sub_ne_zero_of_ne F (by decide))
  have D := j64h_dec F ha4 ha5 hra (j64h_n5b F (a := 1) (b := 6) (by decide) (by decide)) (x 2 - x 6)
  have h61 : ⟪x 6, x 2 - x 6⟫ < ⟪x 1, x 2 - x 6⟫ := by
    have : 0 < ⟪x 0 - x 4, x 0 - x 4⟫ * ⟪x 3 - x 4, x 3 - x 4⟫ * ⟪x 2 - x 6, x 1 - x 6⟫ := by
      rw [D]
      have := mul_pos (mul_pos hB ha1) ha2
      have := mul_pos (mul_pos hA hb1) hb2
      linarith
    have h := pos_of_mul_pos_right this (mul_pos hA hB).le
    rw [inner_sub_right, real_inner_comm (x 1) (x 2 - x 6), real_inner_comm (x 6) (x 2 - x 6)] at h
    linarith
  have t0 : ⟪x 0, x 2 - x 6⟫ = ⟪x 5, x 2 - x 6⟫ := by
    have : ⟪x 2 - x 6, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_comm, inner_sub_left] at this; linarith
  have t1 : ⟪x 0, x 6 - x 4⟫ = ⟪x 5, x 6 - x 4⟫ := by
    have e : ⟪x 5 - x 0, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact h5
    rw [inner_sub_left] at e; linarith
  exact lexAny_of_view F ![.pair 2 6, .pair 6 4, .pair 5 0] 0 rimHAm UHAm DnHAm
    [(3, 0, .zero)] (j64h_n3d F ha4 ha5 hra)
    [[(6, 1, 0, .neg)], [(1, 0, 0, .neg)], [(6, 3, 0, .neg)], [(0, 5, 0, .zero)], [(0, 5, 1, .zero)]]
    ⟨h61, h10, (by linarith : ⟪x 6, x 2 - x 6⟫ < ⟪x 3, x 2 - x 6⟫), t0, t1⟩
    [] trivial [] trivial (by decide)

def rimSMa : ZMod 4 → Fin 7 := ![0, 2, 3, 5]
def USMa : Finset (Fin 9) := {2, 6}
def DnSMa : Finset (Fin 9) := {0, 1, 3, 4, 5, 7, 8}
def rimSMb : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def USMb : Finset (Fin 9) := {3, 6}
def DnSMb : Finset (Fin 9) := {0, 1, 2, 4, 5, 7, 8}

/-- The `e5` facet signs for `c < 0` off `a5 = 1` with `236` down along `e5`: `126`, `236`, `346` down
(`346` by `t ⟪N8, e5⟫ = (s - 1) f346(x 0)` and `s > 1`). -/
theorem j64i_smf (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (ha5 : 1 < oblX0 x 5) (h7 : ⟪F.N 7, x 5 - x 0⟫ < 0) :
    ⟪F.N 5, x 5 - x 0⟫ < 0 ∧ ⟪F.N 7, x 5 - x 0⟫ < 0 ∧ ⟪F.N 8, x 5 - x 0⟫ < 0 := by
  obtain ⟨s, t, _hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).2 hc
  obtain ⟨_, k8⟩ := j64e5_quad F hdec
  refine ⟨?_, h7, ?_⟩
  · rw [F.inner_sub 5 5 0, j64e5_ev5 F 5]; nlinarith [F.neg 5 0 (by decide)]
  · have : t * ⟪F.N 8, x 5 - x 0⟫ < 0 := by
      rw [k8]; nlinarith [F.neg 8 0 (by decide)]
    by_contra h; push Not at h; nlinarith [mul_nonneg ht0.le h]

set_option maxHeartbeats 2000000 in
/-- **`J64SMa`**: on the right-angle `64` tie with `c < 0`, `a5 > 1`, `236` down along `e5` and `2` below `0` or
below `3`, or `5` below `3` along `e5`, the view `(e5, x 2 - x 4, -N3)` is a lex cell (up `025 235`, rim
`0 2 3 5`: the `4`-cycle has `0 < 5`, and not both `2, 5` above both `0, 3`). -/
theorem lexAny_of_j64SMa (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (ha5 : 1 < oblX0 x 5) (h7 : ⟪F.N 7, x 5 - x 0⟫ < 0)
    (hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 0, x 5 - x 0⟫ ∨ ⟪x 2, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ ∨
      ⟪x 5, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨f5, f7, f8⟩ := j64i_smf F hra hc ha5 h7
  exact lexAny_of_view F ![.pair 5 0, .pair 2 4, .nrm 3 false] 0 rimSMa USMa DnSMa
    [(5, 0, .neg), (7, 0, .neg), (8, 0, .neg)] ⟨f5, f7, f8⟩
    [[(2, 0, 0, .neg), (2, 3, 0, .neg), (5, 3, 0, .neg)]] hlet
    [] trivial [] trivial (by decide)

set_option maxHeartbeats 2000000 in
/-- **`J64SMb`**: on the right-angle `64` tie with `c < 0`, `a5 > 1`, `236` down along `e5` and `3` below `2`
along `e5`, the view `(e5, x 4 - x 2, -N3)` is a lex cell (up `0345 235`, rim `0 4 3 2 5` with `4 < 0` (`c < 0`),
`4 < 3`, `3 < 2`, `0 < 5`). -/
theorem lexAny_of_j64SMb (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (ha5 : 1 < oblX0 x 5) (h7 : ⟪F.N 7, x 5 - x 0⟫ < 0)
    (h32 : ⟪x 3, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨f5, f7, f8⟩ := j64i_smf F hra hc ha5 h7
  have r40 : ⟪x 4, x 5 - x 0⟫ < ⟪x 0, x 5 - x 0⟫ := by
    have := hc; rw [inner_sub_left] at this; linarith
  exact lexAny_of_view F ![.pair 5 0, .pair 4 2, .nrm 3 false] 0 rimSMb USMb DnSMb
    [(5, 0, .neg), (7, 0, .neg), (8, 0, .neg)] ⟨f5, f7, f8⟩
    [[(4, 0, 0, .neg)], [(4, 3, 0, .neg)], [(3, 2, 0, .neg)]] ⟨r40, j64e5_43 F hra, h32⟩
    [] trivial [] trivial (by decide)

end IJ64I

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64IRes
open Minimality.LexCell

/-- **The whole residue of the right-angle `64` tie** (after IJ64D–IJ64H and this file), in the region: on the tie
with the right angle `0 4 3`, `a4, a5 ≥ 1`, `a4 c3 < a3 c4` and `a5 b3 < a3 b5`: on the double wall `c > 0` and the
tie `0 ~ 1` along `d = x 2 - x 6`; or off the double wall the `5`-valley (`5` at or below `2` and `3` along `e5`;
its residue is `J64GL`), or `c ≤ 0` off the valley, or `c > 0` off the valley with the tie `6 ~ 2` along `e5`.
A condition on `x` alone; `_F` only fixes the labelling. -/
def J64IL {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 ∧ 0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 0, x 2 - x 6⟫ = ⟪x 1, x 2 - x 6⟫) ∨
    ((1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧
      ((⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
         (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨ ⟪F.N 7, x 5 - x 0⟫ = 0 ∨
           (⟪x 2, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
             ⟪x 3, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫))) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫)))

/-- **Without a lex cell the right-angle `64` tie satisfies `J64IL`** (`j64E5L_of`, `j64E5DL_of`, `j64HL_of`,
`j64i_dwc`, `j64i_hlc`, `lexAny_of_j64HAm3`). -/
theorem j64IL_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64IL F := by
  intro h4 h5 hra ha4 ha5 hw1 hw2
  have E := j64E5L_of F hL ha5 h4 h5 hra
  by_cases hdw : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1
  · obtain ⟨e4, e5⟩ := hdw
    left
    have hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
      by_contra hc; push Not at hc; exact j64i_a51 F hra ha4 e5 hc hw1
    have h26 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ := E.1.resolve_left (not_le.mpr hc)
    rcases j64HL_of F hL h4 h5 hra hc e4 e5 h26 with h | ⟨h10, h62⟩ | ⟨_, h61⟩
    · exact ⟨e4, e5, hc, h⟩
    · exact absurd (lexAny_of_j64HAm3 F h4 h5 e4 e5 hra h10 h62) hL
    · exfalso
      rcases j64E5DL_of F hL h4 h5 hra with h | h | h | h | hv
      · linarith
      · exact h e4
      · exact h e5
      · linarith
      · exact j64i_hlc F e4 e5 hra h61 hv.2 hw2
  · right
    have hoff : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5 := by
      rcases not_and_or.mp hdw with h | h
      · exact Or.inl (lt_of_le_of_ne ha4 (Ne.symm h))
      · exact Or.inr (lt_of_le_of_ne ha5 (Ne.symm h))
    refine ⟨hoff, ?_⟩
    by_cases hv : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫
    · exact Or.inl hv
    rcases le_or_gt ⟪x 4 - x 0, x 5 - x 0⟫ 0 with hc | hc
    · refine Or.inr (Or.inl ⟨hv, hc, ?_⟩)
      rcases hc.lt_or_eq with hc' | hc'
      swap; · exact Or.inl hc'
      have ha5' : 1 < oblX0 x 5 := lt_of_le_of_ne ha5 (fun h => j64i_a51 F hra ha4 h.symm hc hw1)
      have h7 : ⟪F.N 7, x 5 - x 0⟫ ≤ 0 := by
        rcases E.2.2 with h | h | h | h
        · linarith
        · exact h
        · linarith [h.2]
        · exact absurd ⟨h.1, h.2.1⟩ hv
      rcases h7.lt_or_eq with h7' | h7'
      swap; · exact Or.inr (Or.inl h7')
      refine Or.inr (Or.inr ?_)
      rcases lt_trichotomy ⟪x 2, x 5 - x 0⟫ ⟪x 3, x 5 - x 0⟫ with h | h | h
      · exact absurd (lexAny_of_j64SMa F hra hc' ha5' h7' (Or.inr (Or.inl h))) hL
      · refine ⟨h, ?_, ?_⟩
        · by_contra h0; push Not at h0
          exact hL (lexAny_of_j64SMa F hra hc' ha5' h7' (Or.inl h0))
        · by_contra h0; push Not at h0
          exact hL (lexAny_of_j64SMa F hra hc' ha5' h7' (Or.inr (Or.inr h0)))
      · exact absurd (lexAny_of_j64SMb F hra hc' ha5' h7' h) hL
    refine Or.inr (Or.inr ⟨hv, hc, ?_⟩)
    have h62 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ := E.1.resolve_left (not_le.mpr hc)
    rcases E.2.1 with h | h | h | h
    · linarith
    · rcases hoff with h' | h' <;> linarith [h.1, h.2]
    · linarith
    · exact absurd h hv

/-- The residue on both sides: `J64IL F` (the `64` tie) and `J64IL (π24 F)` (the `52` tie). -/
def J64RightI {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64IL F ∧ J64IL (Sym.sym24 F)

/-- **Without a lex cell, `J64RightI F`** (`j64IL_of` for `F` and `π24 F`). -/
theorem j64RightI_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) : J64RightI F :=
  ⟨j64IL_of F hL, j64IL_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))⟩

/-- `Q45ResWR46` with the right-angle residue stated in one piece (`J64RightI`). -/
def Q45ResWR48 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR46 F ∧ J64RightI F

/-- **On the hole, `Q45ResWR46 ⊆ Q45ResWR48`** (`j64RightI_of`). -/
theorem q45ResWR48_of_R46 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR46 F) (hF : HoleFull x F) : Q45ResWR48 F :=
  ⟨hr, j64RightI_of F hF.1.2.2.2.1⟩

/-- [OPEN] **The special piece with the right-angle residue in one piece, Rupert form**: `OpenSpecialR46` with
`Q45ResWR48` in place of `Q45ResWR46` (equivalent to it: `openSpecialR48_iff_R46`). -/
def OpenSpecialR48 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR48 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR48 ↔ OpenSpecialR46` (`q45ResWR48_of_R46`; the other direction is
`Q45ResWR48 ⊆ Q45ResWR46`). -/
theorem openSpecialR48_iff_R46 : OpenSpecialR48 ↔ OpenSpecialR46 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR48_of_R46 hr hF) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR48 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R48 (h : OpenSpecialR48) : OpenSpecialQU :=
  openSpecialQU_of_R46 (openSpecialR48_iff_R46.1 h)

/-- [PROVED] Generic + special (right-angle residue in one piece) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R48 (h1 : OpenOB1) (h2 : OpenSpecialR48) : Open24Rupert :=
  open24Rupert_of_split_R46 h1 (openSpecialR48_iff_R46.1 h2)

end IJ64IRes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR48` (J64SC). -/
theorem open24Rupert_of_cellCoverEmpty28_R48 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR48) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R46 hN (OSpec.openSpecialR48_iff_R46.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR48`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R48 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR48) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R46 hN (OSpec.openSpecialR48_iff_R46.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR48`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R48 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR48) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R46 hN (OSpec.openSpecialR48_iff_R46.1 hS)

end Minimality.T24.Cell
