module

public import Minimality.TailK1bCert
public import Minimality.TailK1Facts

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bClosed

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts
  Minimality.TailK1bCert Minimality.TailK1Facts

/-! ### Pure part: frame data with `x3 = x0 + s (x4 - x0) + t (x5 - x0)` built in -/

def mkP (s t a b c d e f : ℝ) : Pt :=
  ⟨1 + s * (a - 1) + t * (d - 1), s * b + t * e, s * c + t * f, a, b, c, d, e, f⟩

def gd (P : Pt) : ℝ := -(P.a - 1) * (P.q - 1) + P.b * (P.r + P.p) - P.c * (P.q - 1)
def d0P (P : Pt) : ℝ := P.p + P.W
def d4P (P : Pt) : ℝ := P.a * P.W - P.p * (P.b + P.c - 1)
def d5P (P : Pt) : ℝ := P.d * P.W - P.p * (P.e + P.f - 1)
def lamP (P : Pt) : ℝ := d0P P - d4P P
def a2P (P : Pt) : ℝ := P.n1 - P.n0
def a6P (P : Pt) : ℝ := P.n2 - P.n0
def LamDP (P : Pt) : ℝ := P.q * a2P P + (1 - P.q) * a6P P
def CcP (P : Pt) : ℝ := P.p * (P.c - 1) + P.a * (1 - P.r)

macro "idt" : tactic => `(tactic| (simp only [mkP, gd, d0P, d4P, d5P, lamP, a2P, a6P, LamDP, CcP,
  Pt.W, Pt.sg4, Pt.D, Pt.Dl, Pt.Gam, Pt.mk4, Pt.n0, Pt.n1, Pt.n2, Pt.rho42, Pt.v0, Pt.v1, Pt.v2,
  Pt.mv2, Pt.CB, Pt.CA] <;> ring))

set_option maxHeartbeats 4000000 in
theorem CB_id' (P : Pt) :
    P.CB = P.f * P.W * P.D * P.rho42 * P.v0 + P.b * P.p * P.mv2 * lamP P * P.Gam := by
  obtain ⟨p, q, r, a, b, c, d, e, f⟩ := P
  simp only [lamP, d0P, d4P, Pt.W, Pt.sg4, Pt.D, Pt.Dl, Pt.Gam, Pt.mk4, Pt.n0, Pt.n1, Pt.n2,
    Pt.rho42, Pt.v0, Pt.v1, Pt.v2, Pt.mv2, Pt.CB, Pt.CA]
  ring

section ids
variable {s t a b c d e f : ℝ}
local notation "Q" => mkP s t a b c d e f

theorem rho42_id : (Q).rho42 = -gd Q + (Q).r * (Q).sg4 := by idt
theorem Gam_id : t * (Q).Gam = s * (Q).rho42 + (1 - (Q).r) * d0P Q := by idt
theorem mv2_id : t * (Q).mv2 = t * a2P Q * (1 - (Q).r) + (Q).r * (Q).sg4 + (Q).r * (-gd Q) := by idt
theorem n2_id : -(t * (Q).n2) = ((Q).q - (Q).b) * (1 - (Q).a) + (Q).b * ((Q).p - (Q).a) := by idt
theorem d0q_id : d0P Q * ((Q).q - (Q).b) = (Q).q * d4P Q + t * LamDP Q := by idt
theorem lamq_id : ((Q).q - (Q).b) * lamP Q = (Q).b * d4P Q + t * LamDP Q := by idt
theorem v1_id : (Q).v1 = (Q).p * (-(Q).n0) + (Q).W * (-(Q).n2) := by idt
theorem c_id : (Q).p * ((Q).c - (Q).r) = CcP Q + ((Q).p - (Q).a) * (1 - (Q).r) := by idt
theorem h2_id : d0P Q * (((Q).c - 1) * (Q).p + d4P Q) = (Q).p * (Q).rho42 + (Q).W * d4P Q := by idt
theorem d5_id : d5P Q = d0P Q * (1 - (Q).f) - (Q).Gam := by idt
theorem h3_id : ((Q).c - 1) * d5P Q + d4P Q * (1 - (Q).f) = (1 - (Q).c) * (Q).Gam + (1 - (Q).f) * (Q).rho42 := by
  idt
theorem h4_id : (Q).c * (d0P Q - d5P Q) - (Q).f * (d0P Q - d4P Q) = (Q).f * (Q).rho42 + (Q).c * (Q).Gam := by
  idt
theorem v0_id : t * (Q).v0 = ((Q).p - (Q).a) * lamP Q + (1 - (Q).a) * d4P Q := by idt
theorem hQq_id : (a + b + c - 1) - t * ((a - 1) * (e + f) - (d - 1) * (b + c)) = lamP Q := by idt
theorem Dl_id : (Q).Dl = (Q).Gam + (Q).W * (Q).f := by idt

structure K1bFree (s t a b c d e f : ℝ) : Prop where
  hs : 0 < s
  ht : 0 < t
  hp : 0 < (mkP s t a b c d e f).p
  hb : 0 < (mkP s t a b c d e f).b
  hc : 0 < (mkP s t a b c d e f).c
  hf : 0 < (mkP s t a b c d e f).f
  hr0 : 0 < (mkP s t a b c d e f).r
  hq1 : 1 < (mkP s t a b c d e f).q
  hr1 : (mkP s t a b c d e f).r < 1
  hsg : 0 < (mkP s t a b c d e f).sg4
  hd4 : 0 < d4P (mkP s t a b c d e f)
  hd5 : 0 < d5P (mkP s t a b c d e f)
  hg : gd (mkP s t a b c d e f) < 0
  ha1 : 0 < -(mkP s t a b c d e f).n0
  ha2 : 0 < a2P (mkP s t a b c d e f)
  hLamD : 0 ≤ LamDP (mkP s t a b c d e f)
  hC : 0 < CcP (mkP s t a b c d e f)
  hpa : (mkP s t a b c d e f).a < (mkP s t a b c d e f).p
  hale : (mkP s t a b c d e f).a ≤ 1

variable (H : K1bFree s t a b c d e f)
include H

theorem k_W : 0 < (Q).W := by
  have := H.hq1; have := H.hr0; unfold Pt.W; linarith
theorem k_d0 : 0 < d0P Q := by
  have := k_W H; have := H.hp; unfold d0P; linarith
theorem k_rho : 0 < (Q).rho42 := by
  rw [rho42_id]; nlinarith [mul_pos H.hr0 H.hsg, H.hg]
theorem k_Gam : 0 < (Q).Gam := by
  have h : 0 < t * (Q).Gam := by
    rw [Gam_id]; nlinarith [mul_pos H.hs (k_rho H), mul_pos (sub_pos.2 H.hr1) (k_d0 H)]
  exact pos_of_mul_pos_right h H.ht.le
theorem k_qb : (Q).b < (Q).q ∧ 0 < lamP Q := by
  have h1 : 0 < d0P Q * ((Q).q - (Q).b) := by
    rw [d0q_id]; nlinarith [mul_pos (lt_trans zero_lt_one H.hq1) H.hd4, mul_nonneg H.ht.le H.hLamD]
  have h2 : 0 < (Q).q - (Q).b := pos_of_mul_pos_right h1 (k_d0 H).le
  have h3 : 0 < ((Q).q - (Q).b) * lamP Q := by
    rw [lamq_id]; nlinarith [mul_pos H.hb H.hd4, mul_nonneg H.ht.le H.hLamD]
  exact ⟨by linarith, pos_of_mul_pos_right h3 h2.le⟩
theorem k_mv2 : 0 < (Q).mv2 := by
  have h : 0 < t * (Q).mv2 := by
    rw [mv2_id]
    nlinarith [mul_pos (mul_pos H.ht H.ha2) (sub_pos.2 H.hr1), mul_pos H.hr0 H.hsg,
      mul_pos H.hr0 (neg_pos.2 H.hg)]
  exact pos_of_mul_pos_right h H.ht.le
theorem k_n2 : (Q).n2 < 0 := by
  have h : 0 < -(t * (Q).n2) := by
    rw [n2_id]
    nlinarith [mul_nonneg (sub_nonneg.2 (k_qb H).1.le) (sub_nonneg.2 H.hale),
      mul_pos H.hb (sub_pos.2 H.hpa)]
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg H.ht.le hn]
theorem k_v1 : 0 < (Q).v1 := by
  rw [v1_id]; nlinarith [mul_pos H.hp H.ha1, mul_pos (k_W H) (neg_pos.2 (k_n2 H))]
theorem k_cr : (Q).r < (Q).c := by
  have h : 0 < (Q).p * ((Q).c - (Q).r) := by
    rw [c_id]; nlinarith [mul_pos (sub_pos.2 H.hpa) (sub_pos.2 H.hr1), H.hC]
  have := pos_of_mul_pos_right h H.hp.le
  linarith
theorem k_hN : 0 ≤ ((Q).q - 1) * ((Q).c - (Q).r) - (Q).r * ((Q).b - (Q).q) := by
  have := k_cr H; have := (k_qb H).1
  nlinarith [mul_pos (sub_pos.2 H.hq1) (sub_pos.2 (k_cr H)), mul_pos H.hr0 (sub_pos.2 this)]
theorem k_h2 : 0 < ((Q).c - 1) * (Q).p + d4P Q := by
  have h : 0 < d0P Q * (((Q).c - 1) * (Q).p + d4P Q) := by
    rw [h2_id]; nlinarith [mul_pos H.hp (k_rho H), mul_pos (k_W H) H.hd4]
  exact pos_of_mul_pos_right h (k_d0 H).le
theorem k_f1 : (Q).f < 1 := by
  have h : 0 < d0P Q * (1 - (Q).f) := by
    have := d5_id (s := s) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    have := H.hd5; have := k_Gam H; nlinarith
  have := pos_of_mul_pos_right h (k_d0 H).le
  linarith
theorem k_h3 : 0 < ((Q).c - 1) * d5P Q + d4P Q * (1 - (Q).f) := by
  rcases le_or_gt (Q).c 1 with hc | hc
  · rw [h3_id]; nlinarith [mul_nonneg (sub_nonneg.2 hc) (k_Gam H).le,
      mul_pos (sub_pos.2 (k_f1 H)) (k_rho H)]
  · nlinarith [mul_pos (sub_pos.2 hc) H.hd5, mul_pos H.hd4 (sub_pos.2 (k_f1 H))]
theorem k_h4 : 0 < (Q).c * (d0P Q - d5P Q) - (Q).f * (d0P Q - d4P Q) := by
  rw [h4_id]; nlinarith [mul_pos H.hf (k_rho H), mul_pos H.hc (k_Gam H)]
theorem k_v0 : 0 < (Q).v0 := by
  have h : 0 < t * (Q).v0 := by
    rw [v0_id]
    nlinarith [mul_pos (sub_pos.2 H.hpa) (k_qb H).2, mul_nonneg (sub_nonneg.2 H.hale) H.hd4.le]
  exact pos_of_mul_pos_right h H.ht.le
theorem k_D : 0 < (Q).D := by
  unfold Pt.D; nlinarith [mul_nonneg (k_W H).le (sub_nonneg.2 H.hale), mul_pos H.hp H.hb]
theorem k_Dl : 0 < (Q).Dl := by
  rw [Dl_id]; nlinarith [mul_pos (k_W H) H.hf, k_Gam H]
theorem k_CB : 0 ≤ (Q).CB := by
  rw [CB_id']
  have := k_W H; have := k_D H; have := k_rho H; have := k_v0 H; have := k_mv2 H
  have := (k_qb H).2; have := k_Gam H
  have h1 : 0 < (Q).f * (Q).W * (Q).D * (Q).rho42 * (Q).v0 :=
    mul_pos (mul_pos (mul_pos (mul_pos H.hf (k_W H)) (k_D H)) (k_rho H)) (k_v0 H)
  have h2 : 0 < (Q).b * (Q).p * (Q).mv2 * lamP Q * (Q).Gam :=
    mul_pos (mul_pos (mul_pos (mul_pos H.hb H.hp) (k_mv2 H)) (k_qb H).2) (k_Gam H)
  linarith
end ids

/-! ### The six-term contradiction with `a <= 1` -/

theorem tailK1b_false' (P : Pt) (g00 g11 g22 g01 g02 g12 : ℝ)
    (hA : 0 ≤ bil g00 g11 g22 g01 g02 g12 (P.a - 1) P.b P.c P.p P.W 0)
    (hQ : 0 ≤ bil g00 g11 g22 g01 g02 g12 (1 - P.d) (-P.e) (-P.f) P.rho40 P.rho41 P.rho42)
    (hC : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 0 P.v0 P.v1 P.v2)
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0) (h22 : 0 < g22)
    (hsq : 0 ≤ bil g00 g11 g22 g01 g02 g12 P.p P.W 0 P.p P.W 0)
    (hp : 0 < P.p) (hW : 0 < P.W) (hb : 0 < P.b) (hc : 0 < P.c) (he : 0 < P.e)
    (hf : 0 < P.f) (hrho : 0 < P.rho42) (hmv : 0 < P.mv2) (ha1 : P.a ≤ 1)
    (hDl : 0 < P.Dl) (hn2 : P.n2 < 0) (hGam : 0 < P.Gam) (hCB : 0 ≤ P.CB) : False := by
  have hD : 0 < P.D := by
    unfold Pt.D; nlinarith [mul_nonneg hW.le (sub_nonneg.2 ha1), mul_pos hp hb]
  have hmk : P.mk4 < 0 := by
    unfold Pt.mk4
    nlinarith [mul_nonneg hW.le (sub_nonneg.2 ha1), mul_pos hp (add_pos hb hc)]
  have hWs : P.W * P.sg4 = P.rho42 + P.b * (P.W + P.p) := by
    unfold Pt.sg4 Pt.rho42; ring
  have hsg : 0 < P.sg4 := by
    have : 0 < P.W * P.sg4 := by rw [hWs]; nlinarith [mul_pos hb (add_pos hW hp)]
    exact pos_of_mul_pos_right this hW.le
  have hcA : P.c * P.CA = P.CB + P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f) := by
    unfold Pt.CB; ring
  have hpos : 0 < P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f) := by
    have := mul_pos he hrho
    have := mul_pos (mul_pos hW hsg) hf
    exact mul_pos (mul_pos (mul_pos hD hp) hmv) (by linarith)
  have hCA : 0 < P.CA := pos_of_mul_pos_right (by rw [hcA]; linarith) hc.le
  have hCQ : 0 < P.CQ := by unfold Pt.CQ; positivity
  have hCC : 0 < P.CC := by unfold Pt.CC; positivity
  have hC2 : 0 < P.C2 := by unfold Pt.C2; positivity
  have hCM : 0 < P.CM := by
    unfold Pt.CM
    have h1 : 0 < P.n2 * P.mk4 := mul_pos_of_neg_of_neg hn2 hmk
    have := mul_pos (mul_pos (mul_pos hp h1) hb) hGam
    nlinarith [this]
  have hid := tailK1b_identity P g00 g11 g22 g01 g02 g12
  have t1 := mul_nonneg hCA.le hA
  have t2 := mul_nonneg hCQ.le hQ
  have t3 := mul_nonneg hCC.le hC
  have t4 := mul_pos hC2 (by linarith : 0 < g22 - g12)
  have h5 : 0 ≤ -(P.p * g02 + P.W * g12) := by
    nlinarith [mul_nonneg hp.le (neg_nonneg.2 h02), mul_nonneg hW.le (neg_nonneg.2 h12)]
  have t5 := mul_nonneg hCB h5
  have t6 := mul_nonneg hCM.le hsq
  linarith

/-- Wired closer with the K1b literals still as hypotheses (`ha1` weakened to `a <= 1`). -/
theorem tailK1b_core {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t)
    (ha1 : Yf x 4 0 ≤ 1) (hn2 : (ptOf x).n2 < 0) (hDl : 0 < (ptOf x).Dl)
    (hGam : 0 < (ptOf x).Gam) (hCB : 0 ≤ (ptOf x).CB)
    (hr : Yf x 3 2 < 1)
    (h1 : 0 < (Yf x 4 0 + Yf x 4 2 - 1) * (Yf x 3 1 + Yf x 3 2 - 1) - Yf x 4 1 * Yf x 3 0)
    (h2 : 0 < (Yf x 4 2 - 1) * Yf x 3 0 + dD (Yf x) 4)
    (h3 : 0 < (Yf x 4 2 - 1) * dD (Yf x) 5 + dD (Yf x) 4 * (1 - Yf x 5 2))
    (h4 : 0 < Yf x 4 2 * (dD (Yf x) 0 - dD (Yf x) 5) - Yf x 5 2 * (dD (Yf x) 0 - dD (Yf x) 4))
    (hQq : 0 < (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) -
      t * ((Yf x 4 0 - 1) * (Yf x 5 1 + Yf x 5 2) - (Yf x 5 0 - 1) * (Yf x 4 1 + Yf x 4 2)))
    (hLam1 : 0 < Lam244 (Yf x)) (hLam2 : 0 < Lam2_244 (Yf x))
    (ha : aD (Yf x) 6 ≤ aD (Yf x) 2)
    (hN : 0 ≤ (Yf x 3 1 - 1) * (Yf x 4 2 - Yf x 3 2) - Yf x 3 2 * (Yf x 4 1 - Yf x 3 1)) :
    IsRupert (Finset.univ.image x) := by
  have hE := frameE_det_ne_of_fac F
  have H : Facts (Yf x) s t := C.facts
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  by_contra hnot
  obtain ⟨E, hEp, hG, hnotE⟩ : ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧
      Eᵀ * E = (frameE x 1 0 2 6)ᵀ * frameE x 1 0 2 6 ∧
      ¬ IsRupert ((Finset.univ.image (Yf x)).image (emb E)) := by
    by_contra hcon
    push Not at hcon
    exact hnot (isRupert_of_frame x 1 0 2 6 hE hcon)
  have r3a := Minimality.TailRowsC.row3a_of_not_rupert H hLam2 hW hr h1 h2 h3 h4 E hEp hnotE
  have r3q := Minimality.TailLamPos.r3_of_not_rupert_of_Q H hW C.hg hQq E hEp hnotE
  have rC := c01234n_A_of_not_rupert H hLam1 hLam2 ha hN E hEp hnotE
  rw [hG, ← Gm_eq] at r3a r3q rC
  rw [mulDot _ (Gm_symm x)] at r3a r3q rC
  have hA' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      ((ptOf x).a - 1) (ptOf x).b (ptOf x).c (ptOf x).p (ptOf x).W 0 := by
    refine le_of_le_of_eq r3a ?_
    simp only [Minimality.TailRowsC.rho3a, ptOf, Pt.W, Pi.sub_apply, H.hY0, H.hY1, H.hY2, H.hY6]
    simp
  have hQ' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      (1 - (ptOf x).d) (-(ptOf x).e) (-(ptOf x).f) (ptOf x).rho40 (ptOf x).rho41
      (ptOf x).rho42 := by
    refine le_of_le_of_eq r3q ?_
    simp only [ptOf, Pt.rho40, Pt.rho41, Pt.rho42, Pt.sg4, Pt.W, Pi.sub_apply, H.hY0, H.hY1,
      H.hY2, H.hY6]
    simp
  have hC' : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      1 0 0 (ptOf x).v0 (ptOf x).v1 (ptOf x).v2 := by
    refine le_of_le_of_eq rC ?_
    rw [rho244_eq H 0, rho244_eq H 1, rho244_eq H 2]
    simp only [Pi.sub_apply, H.hY0, H.hY1]
    simp
  have hOB02 : (Gm x) 0 2 ≤ 0 := by simpa [Gm] using C.hGo 0 2 (by decide)
  have hOB12 : (Gm x) 1 2 ≤ 0 := by simpa [Gm] using C.hGo 1 2 (by decide)
  have h22 : 0 < Gm x 2 2 := by
    have := Gm_pd hE ![0, 0, 1] (fun h => by have := congrFun h 2; simp at this)
    rw [mulDot _ (Gm_symm x)] at this
    simpa [bil] using this
  have hsq : 0 ≤ bil (Gm x 0 0) (Gm x 1 1) (Gm x 2 2) (Gm x 0 1) (Gm x 0 2) (Gm x 1 2)
      (ptOf x).p (ptOf x).W 0 (ptOf x).p (ptOf x).W 0 := by
    have := Gm_pd hE ![Yf x 3 0, Yf x 3 1 + Yf x 3 2 - 1, 0]
      (fun h => by have := congrFun h 0; simp at this; linarith [H.p30])
    rw [mulDot _ (Gm_symm x)] at this
    simpa [ptOf, Pt.W] using this.le
  have hrho : 0 < (ptOf x).rho42 := by
    simp only [ptOf, Pt.rho42, Pt.W]; linarith
  exact tailK1b_false' (ptOf x) _ _ _ _ _ _ hA' hQ' hC' hOB02 hOB12 h22 hsq H.p30 hW H.p41 H.p42
    H.p51 H.p52 hrho (by rw [← Lam2_eq H]; exact hLam2) ha1 hDl hn2 hGam hCB

/-! ### Wiring: all named literals derived -/

theorem ptOf_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    ptOf x = mkP s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) := by
  obtain ⟨h0, h1, h2⟩ := hx3_coords (facts_hxx H)
  unfold ptOf mkP
  rw [h0, h1, h2]

theorem dD_eqs {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    dD (Yf x) 0 = d0P (ptOf x) ∧ dD (Yf x) 4 = d4P (ptOf x) ∧ dD (Yf x) 5 = d5P (ptOf x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [dD, d0P, d4P, d5P, ptOf, Pt.W, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
      H.hY0, H.hY2, H.hY6]
    simp; ring

theorem aD_eqs {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    aD (Yf x) 1 = -(ptOf x).n0 ∧ aD (Yf x) 2 = a2P (ptOf x) ∧ aD (Yf x) 6 = a6P (ptOf x) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [aD, a2P, a6P, ptOf, Pt.n0, Pt.n1, Pt.n2, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
      H.hY0, H.hY1, H.hY2, H.hY6]
    simp; ring

theorem gd_eq {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (C : TailCtx x F s t) :
    gd (ptOf x) < 0 := by
  have H : Facts (Yf x) s t := C.facts
  have h := C.hg
  unfold gdet at h
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2, H.hY6] at h
  simp at h
  unfold gd ptOf
  simp only
  nlinarith [h]

/-- **K1b closer, all literals derived.**  Only `a <= 1` (`hale`) is left as a named literal;
the K1b cell `A < 0` is not used. -/
theorem tailK1b_closed {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hpa : Yf x 4 0 < Yf x 3 0)
    (hL : 0 ≤ LamD (Yf x)) (hale : Yf x 4 0 ≤ 1) :
    IsRupert (Finset.univ.image x) := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hCc : 0 < CcP (ptOf x) := by
    have := hcl.hD; rw [Dcls_eq H] at this
    unfold CcP ptOf; simp only; nlinarith [this]
  have hsg : 0 < (ptOf x).sg4 := by
    have := facts_b2x H
    have e : b2f (Yf x 4) = -(ptOf x).sg4 := by
      simp only [b2f, dt, e0, e2, e6, ptOf, Pt.sg4, Pt.W, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      simp; ring
    linarith
  have hd4 : 0 < d4P (ptOf x) := by rw [← e4']; exact H.d4
  have hd5 : 0 < d5P (ptOf x) := by rw [← e5']; exact H.d5
  have ha1 : 0 < -(ptOf x).n0 := by rw [← a1']; exact H.a1
  have ha2 : 0 < a2P (ptOf x) := by rw [← a2']; exact H.a2
  have hLamD : 0 ≤ LamDP (ptOf x) := by
    have : LamD (Yf x) = LamDP (ptOf x) := by
      unfold LamD LamDP; rw [a2', a6']; rfl
    rw [← this]; exact hL
  have F' : K1bFree s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact gd_eq C,
      by rw [← hP]; exact ha1, by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD,
      by rw [← hP]; exact hCc, by rw [← hP]; exact hpa, by rw [← hP]; exact hale⟩
  have kn2 := k_n2 F'
  have kDl := k_Dl F'
  have kGam := k_Gam F'
  have kCB := k_CB F'
  have krho := k_rho F'
  have kv1 := k_v1 F'
  have kmv2 := k_mv2 F'
  have kv0 := k_v0 F'
  have kN := k_hN F'
  have kh2 := k_h2 F'
  have kh3 := k_h3 F'
  have kh4 := k_h4 F'
  have klam := (k_qb F').2
  rw [← hP] at kn2 kDl kGam kCB krho kv1 kmv2 kv0 kN kh2 kh3 kh4
  refine tailK1b_core C hale kn2 kDl kGam kCB hr1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold Pt.rho42 Pt.W ptOf at krho; simp only at krho; linarith
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id]; exact klam
  · rw [Lam1_eq H]; exact kv1
  · rw [Lam2_eq H]; exact kmv2
  · rw [a6', a2']
    have hv := kv0
    unfold Pt.v0 at hv
    have := pos_of_mul_pos_right hv H.p30.le
    unfold a2P a6P; linarith
  · exact kN


/-! ### Satisfiability: the frame hypotheses at the exact K1b witness R1_2 (REPORT452 sec 4) -/

theorem witness_free : K1bFree (77727 / 200000) (710167 / 500000) (150763 / 200000)
    (11929 / 1000000) (125073 / 125000) (454569 / 500000) (717171 / 1000000) (4491 / 62500) := by
  constructor <;>
  norm_num [mkP, gd, d0P, d4P, d5P, a2P, a6P, LamDP, CcP, Pt.W, Pt.sg4, Pt.n0, Pt.n1, Pt.n2]

theorem witness_x3 : (mkP (77727 / 200000) (710167 / 500000) (150763 / 200000)
    (11929 / 1000000) (125073 / 125000) (454569 / 500000) (717171 / 1000000) (4491 / 62500)).p
      = 775269504617 / 1000000000000 ∧
    (mkP (77727 / 200000) (710167 / 500000) (150763 / 200000)
    (11929 / 1000000) (125073 / 125000) (454569 / 500000) (717171 / 1000000) (4491 / 62500)).q
      = 1023258382029 / 1000000000000 ∧
    (mkP (77727 / 200000) (710167 / 500000) (150763 / 200000)
    (11929 / 1000000) (125073 / 125000) (454569 / 500000) (717171 / 1000000) (4491 / 62500)).r
      = 61365185343 / 125000000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [mkP]

end Minimality.TailK1bClosed
