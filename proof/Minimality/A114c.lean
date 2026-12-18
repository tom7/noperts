module

public import Minimality.A101
public import Minimality.A114alg
public import Minimality.A113b

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114c

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Part 1: pure-real scalar chain (A114 sec. 3b, (23)) -/

theorem l_pos_114c {p m lam : ℝ} (hp : 0 < p) (hml : m < lam) : 0 < (lam - m) / p :=
  div_pos (by linarith) hp

/-- `l < 1` from `p + q > 1`, i.e. `lam < p + m` (since `q = m + 1 - lam`) -/
theorem l_lt_one_114c {p m lam : ℝ} (hp : 0 < p) (hpm : lam < p + m) : (lam - m) / p < 1 := by
  rw [div_lt_one hp]; linarith

theorem pL_lt_one_114c {p m lam κ : ℝ} (hp : 0 < p) (hκm : κ < m) (hml : m < lam) :
    p * ((lam - m) / (p * (lam - κ))) < 1 := by
  have h1 : 0 < lam - κ := by linarith
  rw [show p * ((lam - m) / (p * (lam - κ))) = (lam - m) / (lam - κ) by field_simp, div_lt_one h1]
  linarith

/-- `p L >= lam / v0`, from `m v0 <= lam (v0 - lam)` (i.e. `m/lam <= eta/u = 1 - lam/v0`) -/
theorem pL_ge_114c {p m lam κ v0 : ℝ} (hp : 0 < p) (hκ0 : 0 ≤ κ) (hml : m < lam) (hlam : 0 < lam) (hκl : κ < lam)
    (hv0 : 0 < v0) (hm : m * v0 ≤ lam * (v0 - lam)) :
    lam / v0 ≤ p * ((lam - m) / (p * (lam - κ))) := by
  have h1 : 0 < lam - κ := by linarith
  rw [show p * ((lam - m) / (p * (lam - κ))) = (lam - m) / (lam - κ) by field_simp,
    div_le_div_iff₀ hv0 h1]
  nlinarith [mul_nonneg hκ0 (show 0 ≤ lam - m by linarith), mul_nonneg hκ0 hv0.le]

/-- `L < 1 / v`: `v (lam - m) - p (lam - κ) = (m - κ)(U - 1)` -/
theorem L_lt_inv_v_114c {p m lam κ U q v : ℝ} (hp : 0 < p) (hv : 0 < v) (hpU : p = 1 - U * q)
    (hq : q = m + 1 - lam) (hvv : v = p + U * (m - κ)) (hU1 : U < 1) (hκm : κ < m) (hκl : κ < lam) :
    (lam - m) / (p * (lam - κ)) < 1 / v := by
  rw [div_lt_div_iff₀ (mul_pos hp (by linarith)) hv]
  have e : p * (lam - κ) - (lam - m) * v = (m - κ) * (1 - U) := by
    subst hq; rw [hvv, hpU]; ring
  nlinarith [mul_pos (sub_pos.2 hκm) (sub_pos.2 hU1)]

/-- (20): `p = v0 - U m` from `U = 1 - v0/u`, `v0 (u - eta) = lam u`, `p = 1 - U q` -/
theorem p_eq_v0_114c {p m lam u v0 U : ℝ} (hu : u ≠ 0) (hv0 : v0 * (u - (1 - lam)) = lam * u)
    (hU : U = 1 - v0 / u) (hp : p = 1 - U * (m + 1 - lam)) : p = v0 - U * m := by
  subst hU
  have : v0 = lam + (1 - lam) * (v0 / u) := by
    field_simp; linear_combination hv0
  rw [hp]; linear_combination (-1) * this

/-! (24): depths of `Tw = C - A + L (W + κ E)`; Gram variables as in `A114alg`; `Zq := p+m+h`. -/
section T24
variable {g i j X Y k p m h L κ Q : ℝ}

/-- `z6 - z2 = σ + κ L` -/
theorem tw_z6z2 (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0) :
    (-(-1 + p * L) * j - L * (m - κ) * k + (1 + L * (h + κ)) * Y)
      - (-(-1 + p * L) * i + L * (m - κ) * X - (1 + L * (h + κ)) * k)
      = (1 - (i - j + k + X)) + κ * L := by
  linear_combination (1 + L * κ) * hE + L * hWE

/-- `W . Tw = L Q` -/
theorem tw_W (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0)
    (hQ : Q = p * (p * g - m * i - h * j) + m * (-p * i + m * X - h * k) + h * (-p * j - m * k + h * Y)) :
    (-1 + p * L) * (p * g - m * i - h * j) + L * (m - κ) * (-p * i + m * X - h * k)
      + (1 + L * (h + κ)) * (-p * j - m * k + h * Y) = L * Q := by
  linear_combination (-1) * hWI + (1 + L * κ) * hWE + (-L) * hQ

/-- `I . Tw = -R0 + L κ θ` -/
theorem tw_I (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0) :
    ((-1 + p * L) * (g + i) + L * (m - κ) * (-(i + X)) + (1 + L * (h + κ)) * (k - j))
      = -(g + i + j - k) + L * κ * (i - j + k + X) := by
  linear_combination L * hWI

/-- `Z z2 = -D + L (Q - κ A0)` -/
theorem tw_z2 (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0)
    (hQ : Q = p * (p * g - m * i - h * j) + m * (-p * i + m * X - h * k) + h * (-p * j - m * k + h * Y)) :
    (p + m + h) * (-(-1 + p * L) * i + L * (m - κ) * X - (1 + L * (h + κ)) * k)
      = -(h * (1 - (i - j + k + X)) - p * (g + i + j - k))
        + L * (Q - κ * (p * (i - j + k + X) + h)) := by
  have e1 := A114b.dict_ki hE hWE hWI
  have e2 := A114b.dict_Xk hE hWE
  linear_combination (-1) * e1 - L * p * hWI - L * h * hWE - L * κ * e2 - L * hQ

/-- `z3 - z2 = L Q + lam (σ + κ L)` with `q = m + 1 - lam`, `r = h + lam` -/
theorem tw_z3z2 {lam : ℝ} (hE : X + Y + 2 * k = 1) (hWE : p * (i - j) - m * (X + k) + h * (Y + k) = 0)
    (hWI : p * (g + i) - m * (i + X) + h * (k - j) = 0)
    (hQ : Q = p * (p * g - m * i - h * j) + m * (-p * i + m * X - h * k) + h * (-p * j - m * k + h * Y)) :
    (p * ((-1 + p * L) * g - L * (m - κ) * i - (1 + L * (h + κ)) * j)
        + (m - lam) * (-(-1 + p * L) * i + L * (m - κ) * X - (1 + L * (h + κ)) * k)
        + (h + lam) * (-(-1 + p * L) * j - L * (m - κ) * k + (1 + L * (h + κ)) * Y))
      = L * Q + lam * ((1 - (i - j + k + X)) + κ * L) := by
  have a := tw_W (L := L) (κ := κ) hWE hWI hQ
  have b := tw_z6z2 (L := L) (κ := κ) hE hWE
  linear_combination a + lam * b

/-- `(z4 - z2)/F4 = G4` from the three dot products -/
theorem tw_G4 {R D4 θ R0 σ Wt It Et : ℝ} (hW : Wt = L * Q) (hI : It = -R0 + L * κ * θ)
    (hE : Et = σ + κ * L) :
    Wt + D4 * It + R * Et = R * σ - D4 * R0 + L * (Q + κ * (R + D4 * θ)) := by
  rw [hW, hI, hE]; ring

end T24

/-! ## Part 2: geometric plumbing for `V3 = 0` -/

/-- `kap3 = <N3, x0 - x1>`, `Bn = <N3, x2 - x1>`: the two `n3` relations for `x3, x5` (`V3 = 0`). -/
theorem n3_rels_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0) :
    ⟪F.N 3, x 0 - x 1⟫ = oblX0 x 3 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 3 * ⟪F.N 3, x 2 - x 1⟫ ∧
    ⟪F.N 3, x 0 - x 1⟫ = oblX0 x 5 * ⟪F.N 3, x 0 - x 1⟫ + oblX2 x 5 * ⟪F.N 3, x 2 - x 1⟫ := by
  have e3 := congrArg (fun v => ⟪F.N 3, v⟫) (coord_eq F 3)
  have e5 := congrArg (fun v => ⟪F.N 3, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at e3 e5
  rw [hV] at e3 e5
  have h3 : ⟪F.N 3, x 3 - x 1⟫ = ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub 3 3 1, F.inner_sub 3 0 1, F.zero 3 3 (by decide), F.zero 3 0 (by decide)]
  have h5 : ⟪F.N 3, x 5 - x 1⟫ = ⟪F.N 3, x 0 - x 1⟫ := by
    rw [F.inner_sub 3 5 1, F.inner_sub 3 0 1, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
  constructor <;> linarith

theorem kap3_pos_114c (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 1 (by decide)]

theorem Bn_lt_kap3_114c (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, x 2 - x 1⟫ < ⟪F.N 3, x 0 - x 1⟫ := by
  rw [F.inner_sub 3 2 1, F.inner_sub 3 0 1, F.zero 3 0 (by decide)]; linarith [F.neg 3 2 (by decide)]

theorem Bn_pos_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ < 0) : 0 < ⟪F.N 3, x 2 - x 1⟫ := by
  have : ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 6 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
    rw [F.inner_sub 3 6 2, F.inner_sub 3 6 1, F.inner_sub 3 2 1]; ring
  linarith

/-- `(d5 - p) kap3 = (q - e) Bn` -/
theorem d5p_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0) :
    (oblX0 x 5 - oblX0 x 3) * ⟪F.N 3, x 0 - x 1⟫
      = (oblX2 x 3 - oblX2 x 5) * ⟪F.N 3, x 2 - x 1⟫ := by
  obtain ⟨r3, r5⟩ := n3_rels_114c F hV
  linear_combination r3 - r5

/-- `p + q > 1` -/
theorem pq_gt_one_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0) : 1 < oblX0 x 3 + oblX2 x 3 := by
  obtain ⟨r3, -⟩ := n3_rels_114c F hV
  have hk := kap3_pos_114c F
  have hB := Bn_lt_kap3_114c F
  have hq : 0 < oblX2 x 3 := (Minimality.T24.M4.type24OfFac F).X2_pos (v := 3) (by decide)
  nlinarith [mul_pos hq (sub_pos.2 hB)]

/-- (21): `(d5 r - p f) J6 = c6 (d5 (1-q) - p (1-e))` with `J6 = <N6, x6 - x1>`, `c6 = <N6, x2 - x1>` -/
theorem n6C_rel_114c (F : S0xFac 9 s0x_S24 x) :
    (oblX0 x 5 * oblX6 x 3 - oblX0 x 3 * oblX6 x 5) * ⟪F.N 6, x 6 - x 1⟫
      = ⟪F.N 6, x 2 - x 1⟫ * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5)) := by
  have e3 := congrArg (fun v => ⟪F.N 6, v⟫) (coord_eq F 3)
  have e5 := congrArg (fun v => ⟪F.N 6, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at e3 e5
  have c2 : ⟪F.N 6, x 2 - x 1⟫ = -F.f 6 (x 1) := by
    rw [F.inner_sub 6 2 1, F.zero 6 2 (by decide)]; ring
  rw [F.inner_sub 6 3 1, F.zero 6 3 (by decide)] at e3
  rw [F.inner_sub 6 5 1, F.zero 6 5 (by decide)] at e5
  rw [c2] at e3 e5 ⊢
  linear_combination (-oblX0 x 5) * e3 + oblX0 x 3 * e5

/-- `kap3 (d5 (1-q) - p (1-e)) = (e - q)(kap3 - Bn)` -/
theorem num21_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0) :
    ⟪F.N 3, x 0 - x 1⟫ * (oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5))
      = (oblX2 x 5 - oblX2 x 3) * (⟪F.N 3, x 0 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫) := by
  obtain ⟨r3, r5⟩ := n3_rels_114c F hV
  linear_combination (1 - oblX2 x 5) * r3 - (1 - oblX2 x 3) * r5

/-- `f < r` (A92 3a, general `p`) -/
theorem hfr_114c (c : WCtx x F s t) : oblX6 x 5 < oblX6 x 3 := by
  have W := A54.wd_of A54.psiPos c.N
  have hhp := W.H.hhp
  have hF5 := WallEdges.F5_pos F hhp
  have hL5 := WallEdges.L5_pos F hhp W.H.hwall
  have hu : WallEdges.F5 x * A57.enU x = 1 - WallEdges.L5 x := by unfold A57.enU; field_simp
  have b := reg2_of_c c
  have hu1 : 1 ≤ A57.enU x := b.hu1
  have hf5 : oblX6 x 5 = WallEdges.F5 x * WallEdges.hh x := by
    unfold WallEdges.F5; field_simp
  have a := scA_of_c c
  have hl : 0 < WallEdges.lam x := by
    have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hr : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have hF1 : WallEdges.F5 x < 1 := by nlinarith [mul_nonneg hF5.le (sub_nonneg.2 hu1)]
  rw [hf5, hr]
  nlinarith [mul_pos hhp (sub_pos.2 hF1)]

/-- strict case `e < q`: `J6 = <N6, x6 - x1> < 0` -/
theorem J6_neg_114c (c : WCtx x F s t) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0)
    (hVU : ⟪F.N 3, x 6 - x 2⟫ < 0) (hlt : oblX2 x 5 < oblX2 x 3) : ⟪F.N 6, x 6 - x 1⟫ < 0 := by
  have T := Minimality.T24.M4.type24OfFac F
  have hp0 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hr0 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hk := kap3_pos_114c F
  have hB := Bn_lt_kap3_114c F
  have hfr := hfr_114c c
  have hd := d5p_114c F hV
  have hBp := Bn_pos_114c F hV hVU
  have hdp : oblX0 x 3 ≤ oblX0 x 5 := by
    by_contra hc; push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) hk, mul_pos (sub_pos.2 hlt) hBp]
  have hden : 0 < oblX0 x 5 * oblX6 x 3 - oblX0 x 3 * oblX6 x 5 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdp) hr0.le, mul_pos hp0 (sub_pos.2 hfr)]
  have hnum : oblX0 x 5 * (1 - oblX2 x 3) - oblX0 x 3 * (1 - oblX2 x 5) < 0 := by
    have e := num21_114c F hV
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hk.le hc, mul_pos (sub_pos.2 hlt) (sub_pos.2 hB)]
  have hc6 := n6B_pos_101l F
  have rel := n6C_rel_114c F
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hden.le hn, mul_pos hc6 (neg_pos.2 hnum)]

/-- parallel case `e = q`: `d5 = p` -/
theorem d5_eq_p_114c (F : S0xFac 9 s0x_S24 x) (hV : ⟪F.N 3, x 6 - x 1⟫ = 0)
    (he : oblX2 x 5 = oblX2 x 3) : oblX0 x 5 = oblX0 x 3 := by
  have hk := kap3_pos_114c F
  have hd := d5p_114c F hV
  rw [he, sub_self, zero_mul] at hd
  have := (mul_eq_zero.1 hd).resolve_right hk.ne'
  linarith

/-! ## Part 3: the T5 views at `V = 0`, `e = q` (generalizing `facs_101l ... ep3b_101l` to arbitrary `p`) -/

/-- sign table of the 9 facets at `(T5, E, A)` (rim 01635, positive facets {1,3,4,8}) -/
theorem facs_114c (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hn4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0) :
    ∀ t : Fin 9, LexPos3 (if pat16_101l t then ⟪F.N t, x 3 - x 2⟫ else -⟪F.N t, x 3 - x 2⟫)
      (if pat16_101l t then ⟪F.N t, x 6 - x 2⟫ else -⟪F.N t, x 6 - x 2⟫)
      (if pat16_101l t then ⟪F.N t, x 0 - x 1⟫ else -⟪F.N t, x 0 - x 1⟫) := by
  have n1b : ⟪F.N 1, x 3 - x 2⟫ = (oblX2 x 3 - 1) * F.f 1 (x 2) := by
    have e := congrArg (fun v => ⟪F.N 1, v⟫) (coord_eq F 3)
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1, F.zero 1 1 (by decide),
      F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
    rw [F.inner_sub 1 3 2]
    linear_combination e
  have hU : ∀ k ∈ ({1, 3, 4, 8} : Finset (Fin 9)),
      LexPos3 ⟪F.N k, x 3 - x 2⟫ ⟪F.N k, x 6 - x 2⟫ ⟪F.N k, x 0 - x 1⟫ := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · have g := F.neg 1 2 (by decide)
      rcases hq.lt_or_eq with h | h
      · exact Or.inl (by rw [n1b]; nlinarith [mul_pos (sub_pos.2 h) (neg_pos.2 g)])
      · refine Or.inr ⟨by rw [n1b, h]; ring, Or.inl ?_⟩
        rw [F.inner_sub 1 6 2, F.zero 1 6 (by decide)]; linarith
    · exact Or.inl (by rw [F.inner_sub 3 3 2, F.zero 3 3 (by decide)]; linarith [F.neg 3 2 (by decide)])
    · exact Or.inl hn4
    · exact Or.inl (by rw [F.inner_sub 8 3 2, F.zero 8 3 (by decide)]; linarith [F.neg 8 2 (by decide)])
  have hD : ∀ k ∈ ({0, 2, 5, 6, 7} : Finset (Fin 9)),
      LexPos3 (-⟪F.N k, x 3 - x 2⟫) (-⟪F.N k, x 6 - x 2⟫) (-⟪F.N k, x 0 - x 1⟫) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by rw [F.inner_sub 0 3 2, F.zero 0 2 (by decide)]; linarith [F.neg 0 3 (by decide)])
    · exact Or.inl (by rw [F.inner_sub 2 3 2, F.zero 2 2 (by decide)]; linarith [F.neg 2 3 (by decide)])
    · exact Or.inl (by rw [F.inner_sub 5 3 2, F.zero 5 2 (by decide)]; linarith [F.neg 5 3 (by decide)])
    · refine Or.inr ⟨by rw [F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring, Or.inl ?_⟩
      rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
    · refine Or.inr ⟨by rw [F.inner_sub 7 3 2, F.zero 7 3 (by decide), F.zero 7 2 (by decide)]; ring,
        Or.inr ⟨by rw [F.inner_sub 7 6 2, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]; ring, ?_⟩⟩
      linarith
  intro t
  fin_cases t
  · simpa [pat16_101l] using hD 0 (by decide)
  · simpa [pat16_101l] using hU 1 (by decide)
  · simpa [pat16_101l] using hD 2 (by decide)
  · simpa [pat16_101l] using hU 3 (by decide)
  · simpa [pat16_101l] using hU 4 (by decide)
  · simpa [pat16_101l] using hD 5 (by decide)
  · simpa [pat16_101l] using hD 6 (by decide)
  · simpa [pat16_101l] using hD 7 (by decide)
  · simpa [pat16_101l] using hU 8 (by decide)

theorem coords_114c (F : S0xFac 9 s0x_S24 x) (hd5 : oblX0 x 5 = oblX0 x 3)
    (he : oblX2 x 5 = oblX2 x 3) :
    x 3 - x 2 = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) ∧
    x 6 - x 2 = (0 : ℝ) • (x 0 - x 1) + (-1 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) ∧
    x 0 - x 1 = (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) ∧
    x 1 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) ∧
    x 3 - x 6 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + (oblX6 x 3 - 1) • (x 6 - x 1) ∧
    x 0 - x 5 = (1 - oblX0 x 3) • (x 0 - x 1) + (-oblX2 x 3) • (x 2 - x 1) + (-oblX6 x 5) • (x 6 - x 1) ∧
    x 6 - x 1 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) ∧
    x 5 - x 3 = (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) ∧
    x 5 - x 3 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (oblX6 x 5 - oblX6 x 3) • (x 6 - x 1) := by
  have c3 := coord_eq F 3
  have c5 := coord_eq F 5
  rw [hd5, he] at c5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, c3]; module
  · module
  · module
  · module
  · rw [show x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) by abel, c3]; module
  · rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel, c5]; module
  · module
  · rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c5, c3]; module
  · rw [show x 5 - x 3 = (x 5 - x 1) - (x 3 - x 1) by abel, c5, c3]; module

/-- `e = q`, `Q <= lam eta`: base `16`, corner `3`, omitted edge `35` (A114 3a) -/
theorem ep3a_114c (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hn4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hd5 : oblX0 x 5 = oblX0 x 3) (he : oblX2 x 5 = oblX2 x 3) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (z0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) (z1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫)
    (z5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) (z6 : ⟪x 3, x 3 - x 2⟫ ≤ ⟪x 6, x 3 - x 2⟫)
    (e6 : ⟪x 3, x 6 - x 2⟫ < ⟪x 6, x 6 - x 2⟫) : Gen.EdgePlaneAny x := by
  have hfac := facs_114c F hq hn4 hA7
  obtain ⟨cb, cd1, cd2, cE01, cE63, cE50, cC, c53s, c53c⟩ := coords_114c F hd5 he
  have T := Minimality.T24.M4.type24OfFac F
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hp0 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have key : ∀ (E W : ℝ³) (a1 b1 c1 a3 b3 c3 : ℝ),
      E = a1 • (x 0 - x 1) + b1 • (x 2 - x 1) + c1 • (x 6 - x 1) →
      W = a3 • (x 0 - x 1) + b3 • (x 2 - x 1) + c3 • (x 6 - x 1) →
      det3 E (x 6 - x 1) W = (b1 * a3 - a1 * b3) * dd := by
    intro E W a1 b1 c1 a3 b3 c3 hE hW
    rw [det3_cc hE cC hW, hD0]; ring
  have L01 : LexPos3 (1 - oblX2 x 3) 1 0 := by
    rcases hq.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl one_pos⟩
  have det01 : LexPos3 (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 3 - x 2))
      (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 6 - x 2))
      (dd * -1 * det3 (x 1 - x 0) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE01 cb, key _ _ _ _ _ _ _ _ cE01 cd1, key _ _ _ _ _ _ _ _ cE01 cd2]
    exact lex_mul_101l hdd0 L01 (by ring) (by ring) (by ring)
  have det63 : LexPos3 (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 3 - x 2))
      (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 6 - x 2))
      (dd * 1 * det3 (x 3 - x 6) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE63 cb, key _ _ _ _ _ _ _ _ cE63 cd1, key _ _ _ _ _ _ _ _ cE63 cd2]
    exact lex_mul_101l hdd0 (show LexPos3 (oblX0 x 3) (oblX0 x 3) (oblX2 x 3) from Or.inl hp0)
      (by ring) (by ring) (by ring)
  have det50 : LexPos3 (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 3 - x 2))
      (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 6 - x 2))
      (dd * -1 * det3 (x 0 - x 5) (x 6 - x 1) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE50 cb, key _ _ _ _ _ _ _ _ cE50 cd1, key _ _ _ _ _ _ _ _ cE50 cd2]
    exact lex_mul_101l hdd0
      (show LexPos3 (oblX0 x 3 + oblX2 x 3 - 1) (oblX0 x 3 - 1) (oblX2 x 3) from Or.inl (by linarith))
      (by ring) (by ring) (by ring)
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 3, x 3 - x 2⟫) (-1 * ⟪x 0 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 0 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 3, x 3 - x 2⟫) (-1 * ⟪x 1 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 1 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (-1 * ⟪x 5 - x 3, x 3 - x 2⟫) (-1 * ⟪x 5 - x 3, x 6 - x 2⟫)
      (-1 * ⟪x 5 - x 3, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep6 : LexPos3 (1 * ⟪x 6 - x 3, x 3 - x 2⟫) (1 * ⟪x 6 - x 3, x 6 - x 2⟫)
      (1 * ⟪x 6 - x 3, x 0 - x 1⟫) := by
    rcases z6.lt_or_eq with h | h
    · exact Or.inl (by rw [inner_sub_left]; linarith)
    · exact Or.inr ⟨by rw [inner_sub_left]; linarith, Or.inl (by rw [inner_sub_left]; linarith)⟩
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rim16_101l rim16_inj_101l pat16_101l rim16_ok_101l (x 3 - x 2) (x 6 - x 2) (x 0 - x 1) hfac
    1 3 (by decide) (by decide) dd 3 (Or.inr rfl) (oblX6 x 5 - oblX6 x 3) c53s ?_
  intro i hi hii j hj hjc
  rcases rows16a_101l i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep0 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep1 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ dd 1 dep6 det63
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep5 det50
  · exact Minimality.A50.row_mk3 _ _ _ _ dd (-1) dep0 det50

/-- `e = q`, `Q > lam eta`: base `35`, corner `6`, omitted edge `16` (A114 3a) -/
theorem ep3b_114c (F : S0xFac 9 s0x_S24 x) (hq : oblX2 x 3 ≤ 1) (hn4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hd5 : oblX0 x 5 = oblX0 x 3) (he : oblX2 x 5 = oblX2 x 3) (hpq : 1 < oblX0 x 3 + oblX2 x 3)
    (hfr : oblX6 x 5 < oblX6 x 3) (hA7 : ⟪F.N 7, x 0 - x 1⟫ < 0)
    (z0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (z1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫)
    (z5 : ⟪x 5, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (z3 : ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) :
    Gen.EdgePlaneAny x := by
  have hfac := facs_114c F hq hn4 hA7
  obtain ⟨cb, cd1, cd2, cE01, cE63, cE50, cC, c53s, c53c⟩ := coords_114c F hd5 he
  have T := Minimality.T24.M4.type24OfFac F
  have hq0 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hp0 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  generalize hD0 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) = dd at hdd0
  have hk : 0 < (oblX6 x 3 - oblX6 x 5) * (dd * dd) := mul_pos (sub_pos.2 hfr) hdd0
  have key : ∀ (E W : ℝ³) (a1 b1 c1 a3 b3 c3 : ℝ),
      E = a1 • (x 0 - x 1) + b1 • (x 2 - x 1) + c1 • (x 6 - x 1) →
      W = a3 • (x 0 - x 1) + b3 • (x 2 - x 1) + c3 • (x 6 - x 1) →
      det3 E (x 5 - x 3) W = (oblX6 x 5 - oblX6 x 3) * ((b1 * a3 - a1 * b3) * dd) := by
    intro E W a1 b1 c1 a3 b3 c3 hE hW
    rw [det3_cc hE c53c hW, hD0]; ring
  have L01 : LexPos3 (1 - oblX2 x 3) 1 0 := by
    rcases hq.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, Or.inl one_pos⟩
  have det01 : LexPos3 (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 3 - x 2))
      (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 6 - x 2))
      (-dd * -1 * det3 (x 1 - x 0) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE01 cb, key _ _ _ _ _ _ _ _ cE01 cd1, key _ _ _ _ _ _ _ _ cE01 cd2]
    exact lex_mul_101l hk L01 (by ring) (by ring) (by ring)
  have det63 : LexPos3 (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 3 - x 2))
      (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 6 - x 2))
      (-dd * 1 * det3 (x 3 - x 6) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE63 cb, key _ _ _ _ _ _ _ _ cE63 cd1, key _ _ _ _ _ _ _ _ cE63 cd2]
    exact lex_mul_101l hk (show LexPos3 (oblX0 x 3) (oblX0 x 3) (oblX2 x 3) from Or.inl hp0)
      (by ring) (by ring) (by ring)
  have det50 : LexPos3 (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 3 - x 2))
      (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 6 - x 2))
      (-dd * -1 * det3 (x 0 - x 5) (x 5 - x 3) (x 0 - x 1)) := by
    rw [key _ _ _ _ _ _ _ _ cE50 cb, key _ _ _ _ _ _ _ _ cE50 cd1, key _ _ _ _ _ _ _ _ cE50 cd2]
    exact lex_mul_101l hk
      (show LexPos3 (oblX0 x 3 + oblX2 x 3 - 1) (oblX0 x 3 - 1) (oblX2 x 3) from Or.inl (by linarith))
      (by ring) (by ring) (by ring)
  have dep0 : LexPos3 (-1 * ⟪x 0 - x 6, x 3 - x 2⟫) (-1 * ⟪x 0 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 0 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep1 : LexPos3 (-1 * ⟪x 1 - x 6, x 3 - x 2⟫) (-1 * ⟪x 1 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 1 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep5 : LexPos3 (-1 * ⟪x 5 - x 6, x 3 - x 2⟫) (-1 * ⟪x 5 - x 6, x 6 - x 2⟫)
      (-1 * ⟪x 5 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have dep3 : LexPos3 (1 * ⟪x 3 - x 6, x 3 - x 2⟫) (1 * ⟪x 3 - x 6, x 6 - x 2⟫)
      (1 * ⟪x 3 - x 6, x 0 - x 1⟫) := Or.inl (by rw [inner_sub_left]; linarith)
  have hne : oblX6 x 5 - oblX6 x 3 ≠ 0 := (sub_neg.2 hfr).ne
  have hpar : x 6 - x 1 = (oblX6 x 5 - oblX6 x 3)⁻¹ • (x 5 - x 3) := by
    rw [c53s, smul_smul, inv_mul_cancel₀ hne, one_smul]
  refine Minimality.Split.EV.epAny_of_lex3Ex F (Minimality.H24.SAT.inj_of_fac F) (by decide) (by norm_num)
    rim16_101l rim16_inj_101l pat16_101l rim16_ok_101l (x 3 - x 2) (x 6 - x 2) (x 0 - x 1) hfac
    3 2 (by decide) (by decide) (-dd) 1 (Or.inl (by decide)) (oblX6 x 5 - oblX6 x 3)⁻¹ hpar ?_
  intro i hi hii j hj hjc
  rcases rows16b_101l i j hi hii hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep0 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep1 det01
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) 1 dep3 det63
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep5 det50
  · exact Minimality.A50.row_mk3 _ _ _ _ (-dd) (-1) dep0 det50

/-- A114 3a: at `V = 0`, `e <= q` the reflected guard `Q <= lam (theta - lam)` holds
(contradiction with the generic exclusions otherwise): strict case via `caseBigJ_101l`
(`J6 < 0`), parallel case `e = q` via `ep3a_114c`/`ep3b_114c`. -/
theorem refl_guard_114c (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3) :
    (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) := by
  by_contra hQ; push Not at hQ
  have hV' : ⟪F.N 3, x 6 - x 1⟫ = 0 := hV
  have hVU := c.hVU
  have cw := c.c
  rcases he.lt_or_eq with hlt | heq
  · exact caseBigJ_101l cw (J8sym_neg_101l F (J6_neg_114c cw hV' hVU hlt)) hQ
  · have hd5 := d5_eq_p_114c F hV' heq
    have hpq := pq_gt_one_114c F hV'
    have W := A54.wd_of A54.psiPos cw.N
    have hn4 := WallEdges.nU4 F W.H.hC W.H.hq
    obtain ⟨zg0, zg1, zg02, zg01⟩ := guards_101l cw hQ
    obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := cw.N
    have hq1 : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
    have hA7 := A581.n7_tilt F (B17Bridge.w_pos hCR)
    have hfr := hfr_114c cw
    have hP5 : P5 x ≤ 0 := hE.2.2.2.2.1
    have z5 : ⟪x 5, x 3 - x 2⟫ ≤ ⟪x 0, x 3 - x 2⟫ := by
      have := hP5; unfold P5 at this; rw [inner_sub_left] at this; linarith
    have hDD := DD_pos F
    obtain ⟨hz63, hz63E⟩ := z63_101l F
    have a := scA_of_c cw
    have hl1 : WallEdges.lam x < 1 := a.hl1
    have hFr := hCR.2.2.2.1
    by_cases hQa : (sdOf x).Q ≤ (sdOf x).lam * (1 - (sdOf x).lam)
    · have hQ' : QQ x / DD x ≤ WallEdges.lam x * (1 - WallEdges.lam x) := hQa
      rw [div_le_iff₀ hDD] at hQ'
      refine hFr (Gen.freeAny_of_edgePlaneAny (ep3a_114c F hq1 hn4 hd5 heq hpq hA7 zg0 (by linarith)
        (by linarith) ?_ ?_))
      · rw [inner_sub_left] at hz63; linarith
      · rw [inner_sub_left] at hz63E; nlinarith [mul_pos (sub_pos.2 hl1) hDD]
    · have hQ' : WallEdges.lam x * (1 - WallEdges.lam x) < QQ x / DD x := not_le.1 hQa
      rw [lt_div_iff₀ hDD] at hQ'
      exact hFr (Gen.freeAny_of_edgePlaneAny (ep3b_114c F hq1 hn4 hd5 heq hpq hfr hA7 zg02
        (by linarith) (by linarith) (by rw [inner_sub_left] at hz63; linarith)))

/-- `Q > 0`, hence `lam < theta` after the guard (22) -/
theorem lam_lt_theta_114c (c : WCtx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) : (sdOf x).lam < (sdOf x).θ := by
  have a := scA_of_c c
  have hP : 0 < (sdOf x).P := by
    rw [a.eP]; nlinarith [mul_pos a.hθ0 (sub_pos.2 a.hθ1), a.hR0]
  have hQ0 : 0 < (sdOf x).Q := by rw [a.eQ]; exact mul_pos (mul_pos a.hp a.hd0) hP
  have hl : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  by_contra hc; push Not at hc
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hl.le (sub_nonpos.2 hc)]

/-- `D4 <= d` in the `WCtx` frame (copied via `A113b.D4_le_d0_113b`, needs `s < 1`) -/
theorem D4_le_d_114c (c : W3 x F s t) : (sdOf x).D4 ≤ (sdOf x).d0 :=
  A113b.D4_le_d0_113b c.c c.hs

end Minimality.A114c
