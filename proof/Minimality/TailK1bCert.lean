module

public import Minimality.TailK2Facts
public import Minimality.TailK2Wire
public import Minimality.RowC01234N
public import Minimality.TailLamPos
public import Minimality.TailRowsC

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bCert

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts

/-! K1b certificate (REPORT445 sec 5).  Frame `x1 = 0, x0 = e0, x2 = e1, x6 = e2`,
`x3 = (p,q,r)`, `x4 = (a,b,c)`, `x5 = (d,e,f)`, `W = q + r - 1`. -/

structure Pt where
  p : ℝ
  q : ℝ
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ

namespace Pt
variable (P : Pt)

def W : ℝ := P.q + P.r - 1
def sg4 : ℝ := P.a + P.b + P.c - 1
def D : ℝ := P.W * (1 - P.a) + P.p * P.b
def Dl : ℝ := P.W * (1 - P.d) + P.p * P.e
def Gam : ℝ := P.p * P.e - P.W * (P.d + P.f - 1)
def mk4 : ℝ := -(P.W * (1 - P.a) + P.p * (P.b + P.c))
def n0 : ℝ := P.b * P.f - P.c * P.e
def n1 : ℝ := P.c * (P.d - 1) - (P.a - 1) * P.f
def n2 : ℝ := P.b * (1 - P.d) - P.e * (1 - P.a)
/-- `rho4 = n046 x n236`. -/
def rho40 : ℝ := P.p * P.sg4
def rho41 : ℝ := P.b * (P.p + P.W)
def rho42 : ℝ := P.W * (P.a + P.c - 1) - P.p * P.b
/-- `v = m x n`, `m = (W, -p, -p)`, `n = (x4 - x0) x (x5 - x0)`. -/
def v0 : ℝ := P.p * (P.n1 - P.n2)
def v1 : ℝ := -(P.p * P.n0 + P.W * P.n2)
def v2 : ℝ := P.W * P.n1 + P.p * P.n0
def mv2 : ℝ := -P.v2
def CQ : ℝ := P.p * P.D * P.W * P.mv2
def CC : ℝ := P.p * P.D * P.Dl * P.rho42
def C2 : ℝ := P.p * P.D * P.f * P.W * P.rho42 * P.mv2
def CM : ℝ := P.p * P.n2 * P.mk4 * P.b * P.Gam
def CA : ℝ :=
  P.W * P.Dl * (P.p * P.sg4 * P.mv2 + P.v0 * P.rho42) - P.e * P.p ^ 2 * P.rho42 * P.mv2
def CB : ℝ := P.c * P.CA - P.D * P.p * P.mv2 * (P.e * P.rho42 + P.W * P.sg4 * P.f)

end Pt

def bg (g00 g11 g22 g01 g02 g12 : ℝ) (u v : Fin 3 → ℝ) : ℝ :=
  bil g00 g11 g22 g01 g02 g12 (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

theorem tailK1b_identity (P : Pt) (g00 g11 g22 g01 g02 g12 : ℝ) :
    P.CA * bil g00 g11 g22 g01 g02 g12 (P.a - 1) P.b P.c P.p P.W 0 +
    P.CQ * bil g00 g11 g22 g01 g02 g12 (1 - P.d) (-P.e) (-P.f) P.rho40 P.rho41 P.rho42 +
    P.CC * bil g00 g11 g22 g01 g02 g12 1 0 0 P.v0 P.v1 P.v2 +
    P.C2 * (g22 - g12) + P.CB * (-(P.p * g02 + P.W * g12)) +
    P.CM * bil g00 g11 g22 g01 g02 g12 P.p P.W 0 P.p P.W 0 = 0 := by
  -- The certificate only uses the sum W, so normalize with W as a single variable.
  simp only [Pt.CA, Pt.CQ, Pt.CC, Pt.C2, Pt.CB, Pt.CM, Pt.sg4, Pt.D, Pt.Dl, Pt.Gam, Pt.mk4,
    Pt.n0, Pt.n1, Pt.n2, Pt.rho40, Pt.rho41, Pt.rho42, Pt.v0, Pt.v1, Pt.v2, Pt.mv2, bil]
  generalize P.W = W
  ring

/-- Frame level contradiction: the six-term certificate. -/
theorem tailK1b_false (P : Pt) (g00 g11 g22 g01 g02 g12 : ℝ)
    (hA : 0 ≤ bil g00 g11 g22 g01 g02 g12 (P.a - 1) P.b P.c P.p P.W 0)
    (hQ : 0 ≤ bil g00 g11 g22 g01 g02 g12 (1 - P.d) (-P.e) (-P.f) P.rho40 P.rho41 P.rho42)
    (hC : 0 ≤ bil g00 g11 g22 g01 g02 g12 1 0 0 P.v0 P.v1 P.v2)
    (h02 : g02 ≤ 0) (h12 : g12 ≤ 0) (h22 : 0 < g22)
    (hsq : 0 ≤ bil g00 g11 g22 g01 g02 g12 P.p P.W 0 P.p P.W 0)
    (hp : 0 < P.p) (hW : 0 < P.W) (hb : 0 < P.b) (hc : 0 < P.c) (he : 0 < P.e)
    (hf : 0 < P.f) (hrho : 0 < P.rho42) (hmv : 0 < P.mv2) (ha1 : P.a < 1)
    (hDl : 0 < P.Dl) (hn2 : P.n2 < 0) (hGam : 0 < P.Gam) (hCB : 0 ≤ P.CB) : False := by
  have hD : 0 < P.D := by
    unfold Pt.D; nlinarith [mul_pos hW (sub_pos.2 ha1), mul_pos hp hb]
  have hmk : P.mk4 < 0 := by
    unfold Pt.mk4; nlinarith [mul_pos hW (sub_pos.2 ha1), mul_pos hp (add_pos hb hc)]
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

/-- The frame data of `x`. -/
noncomputable def ptOf (x : Fin 7 → ℝ³) : Pt :=
  ⟨Yf x 3 0, Yf x 3 1, Yf x 3 2, Yf x 4 0, Yf x 4 1, Yf x 4 2, Yf x 5 0, Yf x 5 1, Yf x 5 2⟩

theorem Lam2_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Lam2_244 (Yf x) = (ptOf x).mv2 := by
  simp only [Lam2_244, aD, dD, ptOf, Pt.mv2, Pt.v2, Pt.n0, Pt.n1, Pt.W, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

theorem Lam1_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) :
    Lam244 (Yf x) = (ptOf x).v1 := by
  simp only [Lam244, aD, dD, ptOf, Pt.v1, Pt.n0, Pt.n2, Pt.W, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply,
    H.hY0, H.hY1, H.hY2, H.hY6]
  simp; ring

theorem rho244_eq {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t) (i : Fin 3) :
    rho244 (Yf x) i = ![(ptOf x).v0, (ptOf x).v1, (ptOf x).v2] i := by
  fin_cases i <;>
  · simp only [rho244, cr244, ptOf, Pt.v0, Pt.v1, Pt.v2, Pt.n0, Pt.n1, Pt.n2, Pt.W,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY2,
      H.hY6, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    ring

/-- **K1b closer wired to the tail context.**  `_hA`, `_hpa` (K1b cell `A < 0`, `p > a`) are not
used (the identity is a pure ring identity); the remaining hypotheses are the named signs
(`ha1`, `hn2`, `hDl`, `hGam`, `hCB`) and the validity literals of the three rows. -/
theorem tailK1b_rupert {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (_hA : Acell x < 0) (_hpa : Yf x 4 0 < Yf x 3 0)
    (ha1 : Yf x 4 0 < 1) (hn2 : (ptOf x).n2 < 0) (hDl : 0 < (ptOf x).Dl)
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
  exact tailK1b_false (ptOf x) _ _ _ _ _ _ hA' hQ' hC' hOB02 hOB12 h22 hsq H.p30 hW H.p41 H.p42
    H.p51 H.p52 hrho (by rw [← Lam2_eq H]; exact hLam2) ha1 hDl hn2 hGam hCB

end Minimality.TailK1bCert
