module

public import Minimality.TailK1cTies
public import Minimality.TailK1bClosed
public import Minimality.TailK1aClose

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Minimality.TailK1cFinal

open scoped RealInnerProductSpace Topology Matrix
open Finset Matrix Minimality Minimality.TailK1Facts Minimality.H21 Minimality.RimCell Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.Frame Minimality.CoverOB1 Minimality.T24.ResidueRows
  Minimality.TailK2Facts Minimality.TailK2Close Minimality.TailK2Close2 Minimality.TailSplit
  Minimality.TailWire Minimality.T24.TailCerts Minimality.TailFlipFacet Minimality.TailRowsC
  Minimality.MidAssembly Minimality.TailK2Wire
  Minimality.RowC01234N Minimality.TailK1bCert Minimality.TailK1bClosed
  Minimality.TailK1cClose Minimality.TailK1cClose2 Minimality.TailK1cTies Minimality.T24.M4 Minimality.TailK1aClose

/-! ### Pure part: the K1c row literals, without `p > a`, `a <= 1`, `Cc > 0` -/

section ids
variable {s t a b c d e f : ℝ}
local notation "Q" => mkP s t a b c d e f

structure K1cFree (s t a b c d e f : ℝ) : Prop where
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
  ha2 : 0 < a2P (mkP s t a b c d e f)
  hLamD : 0 ≤ LamDP (mkP s t a b c d e f)

variable (H : K1cFree s t a b c d e f)
include H

theorem c_W : 0 < (Q).W := by
  have := H.hq1; have := H.hr0; unfold Pt.W; linarith
theorem c_d0 : 0 < d0P Q := by
  have := c_W H; have := H.hp; unfold d0P; linarith
theorem c_rho : 0 < (Q).rho42 := by
  rw [rho42_id]; nlinarith [mul_pos H.hr0 H.hsg, H.hg]
theorem c_Gam : 0 < (Q).Gam := by
  have h : 0 < t * (Q).Gam := by
    rw [Gam_id]; nlinarith [mul_pos H.hs (c_rho H), mul_pos (sub_pos.2 H.hr1) (c_d0 H)]
  exact pos_of_mul_pos_right h H.ht.le
theorem c_lam : 0 < lamP Q := by
  have h1 : 0 < d0P Q * ((Q).q - (Q).b) := by
    rw [d0q_id]; nlinarith [mul_pos (lt_trans zero_lt_one H.hq1) H.hd4, mul_nonneg H.ht.le H.hLamD]
  have h2 : 0 < (Q).q - (Q).b := pos_of_mul_pos_right h1 (c_d0 H).le
  have h3 : 0 < ((Q).q - (Q).b) * lamP Q := by
    rw [lamq_id]; nlinarith [mul_pos H.hb H.hd4, mul_nonneg H.ht.le H.hLamD]
  exact pos_of_mul_pos_right h3 h2.le
theorem c_mv2 : 0 < (Q).mv2 := by
  have h : 0 < t * (Q).mv2 := by
    rw [mv2_id]
    nlinarith [mul_pos (mul_pos H.ht H.ha2) (sub_pos.2 H.hr1), mul_pos H.hr0 H.hsg,
      mul_pos H.hr0 (neg_pos.2 H.hg)]
  exact pos_of_mul_pos_right h H.ht.le
theorem c_h2 : 0 < ((Q).c - 1) * (Q).p + d4P Q := by
  have h : 0 < d0P Q * (((Q).c - 1) * (Q).p + d4P Q) := by
    rw [h2_id]; nlinarith [mul_pos H.hp (c_rho H), mul_pos (c_W H) H.hd4]
  exact pos_of_mul_pos_right h (c_d0 H).le
theorem c_f1 : (Q).f < 1 := by
  have h : 0 < d0P Q * (1 - (Q).f) := by
    have := d5_id (s := s) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    have := H.hd5; have := c_Gam H; nlinarith
  have := pos_of_mul_pos_right h (c_d0 H).le
  linarith
theorem c_h3 : 0 < ((Q).c - 1) * d5P Q + d4P Q * (1 - (Q).f) := by
  rcases le_or_gt (Q).c 1 with hc | hc
  · rw [h3_id]; nlinarith [mul_nonneg (sub_nonneg.2 hc) (c_Gam H).le,
      mul_pos (sub_pos.2 (c_f1 H)) (c_rho H)]
  · nlinarith [mul_pos (sub_pos.2 hc) H.hd5, mul_pos H.hd4 (sub_pos.2 (c_f1 H))]
theorem c_h4 : 0 < (Q).c * (d0P Q - d5P Q) - (Q).f * (d0P Q - d4P Q) := by
  rw [h4_id]; nlinarith [mul_pos H.hf (c_rho H), mul_pos H.hc (c_Gam H)]
end ids

/-! ### Wiring: the row literals of `K1cLits'` -/

structure K1cRows (Y : Fin 7 → Fin 3 → ℝ) (s t : ℝ) : Prop where
  hLam2 : 0 < Lam2_244 Y
  h1 : 0 < (Y 4 0 + Y 4 2 - 1) * (Y 3 1 + Y 3 2 - 1) - Y 4 1 * Y 3 0
  h2 : 0 < (Y 4 2 - 1) * Y 3 0 + dD Y 4
  h3 : 0 < (Y 4 2 - 1) * dD Y 5 + dD Y 4 * (1 - Y 5 2)
  h4 : 0 < Y 4 2 * (dD Y 0 - dD Y 5) - Y 5 2 * (dD Y 0 - dD Y 4)
  hQq : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
    t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))

theorem k1c_rows {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hL : 0 ≤ LamD (Yf x)) :
    K1cRows (Yf x) s t := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hsg : 0 < (ptOf x).sg4 := by
    have := facts_b2x H
    have e : b2f (Yf x 4) = -(ptOf x).sg4 := by
      simp only [b2f, dt, e0, e2, e6, ptOf, Pt.sg4, Pt.W, Pi.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      simp; ring
    linarith
  have hd4 : 0 < d4P (ptOf x) := by rw [← e4']; exact H.d4
  have hd5 : 0 < d5P (ptOf x) := by rw [← e5']; exact H.d5
  have ha2 : 0 < a2P (ptOf x) := by rw [← a2']; exact H.a2
  have hLamD : 0 ≤ LamDP (ptOf x) := by
    have : LamD (Yf x) = LamDP (ptOf x) := by
      unfold LamD LamDP; rw [a2', a6']; rfl
    rw [← this]; exact hL
  have F' : K1cFree s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact gd_eq C,
      by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD⟩
  have krho := c_rho F'
  have kmv2 := c_mv2 F'
  have kh2 := c_h2 F'
  have kh3 := c_h3 F'
  have kh4 := c_h4 F'
  have klam := c_lam F'
  rw [← hP] at krho kmv2 kh2 kh3 kh4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Lam2_eq H]; exact kmv2
  · unfold Pt.rho42 Pt.W ptOf at krho; simp only at krho; linarith
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id]; exact klam

/-! ### `hf2`: facet 2 = `{0,2,5}` faces `x3 - x6` -/

theorem hf2_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) : 0 < ⟪F.N 2, x 3 - x 6⟫ := by
  have H : Facts (Yf x) s t := C.facts
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
  have e3 := fac_eval F 2 3
  have e6 : F.f 2 (x 6) = F.f 2 (x 6) := rfl
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e3
  obtain ⟨a3, b3, c3⟩ := yf_obl F 3
  have n1 := F.neg 2 1 (by decide)
  have n6 := F.neg 2 6 (by decide)
  rw [F.inner_sub, e3, ← a3, ← b3, ← c3]
  nlinarith [mul_pos (neg_pos.2 n1) (add_pos H.p30 hW), mul_pos (neg_pos.2 n6) (sub_pos.2 hr1)]

/-! ### The final K1c closer -/

theorem k1cLits_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F) (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0)
    (hpa : Yf x 3 0 < Yf x 4 0) (hD0 : 0 < D0f (Yf x 3) (Yf x 4) (Yf x 5) s t)
    (hL : 0 ≤ LamD (Yf x)) : K1cLits' (Yf x) s t :=
  let R := k1c_rows C hcl hL
  ⟨hA, hpa, hD0, hL, R.hLam2, R.h1, R.h2, R.h3, R.h4, R.hQq⟩

theorem isRupert_tailK1c_final {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hC : ClassC x F)
    (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0)
    (hpa : Yf x 3 0 < Yf x 4 0) (hD0 : 0 < D0f (Yf x 3) (Yf x 4) (Yf x 5) s t)
    (hL : 0 ≤ LamD (Yf x)) (hQ : ¬ Q45HalfPred F) :
    IsRupert (Finset.univ.image x) :=
  isRupert_tailK1c'' C hC (k1cLits_of C hC hA hpa hD0 hL) hQ (hf2_of C hC)

end Minimality.TailK1cFinal
