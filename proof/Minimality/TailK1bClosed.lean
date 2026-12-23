module

public import MathlibSubset
public import Minimality.TailK1Facts
public import Minimality.TailK1bCert
public import Minimality.TailSplit

@[expose] public section

set_option linter.unusedSimpArgs false

namespace Minimality.TailK1bClosed

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailFlipFacet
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

end ids

/-! ### The six-term contradiction with `a <= 1` -/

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

/-! ### Satisfiability: the frame hypotheses at the exact K1b witness R1_2 (REPORT452 sec 4) -/

end Minimality.TailK1bClosed
