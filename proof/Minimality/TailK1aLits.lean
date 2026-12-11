module

public import Minimality.TailK1aClose
public import Minimality.TailK1bClosed

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Minimality.TailK1aLits

open scoped RealInnerProductSpace Topology Matrix
open Finset Minimality Minimality.RimCell Minimality.T24.ResidueRows Minimality.TailK2Facts
  Minimality.TailK2Close Minimality.TailSplit Minimality.TailK2Wire Minimality.TailFlipFacet
  Minimality.RowC01234N Minimality.Frame Minimality.H21 Minimality.EdgeTilt Minimality.T24.SAT
  Minimality.T24 Minimality.CoverOB1 Minimality.TailWire Minimality.MidAssembly Minimality.T24.TailCerts
  Minimality.TailK1bCert Minimality.TailK1Facts Minimality.TailK1bClosed Minimality.TailK1aClose

/-! ### Pure identities (frame vectors with `x3 = x0 + s (x4-x0) + t (x5-x0)`) -/

section pure
variable {P3 P4 P5 : Fin 3 → ℝ} {s t : ℝ}

/-- `g = -(a-1)(q-1) + b (r+p) - c (q-1)`. -/
def gP (P3 P4 : Fin 3 → ℝ) : ℝ :=
  -(P4 0 - 1) * (P3 1 - 1) + P4 1 * (P3 2 + P3 0) - P4 2 * (P3 1 - 1)
def sgP (P4 : Fin 3 → ℝ) : ℝ := P4 0 + P4 1 + P4 2 - 1
noncomputable def HP (P3 P4 : Fin 3 → ℝ) : ℝ := Pqf P3 P4 * (P3 0 + Wf P3) - (P3 1 - P4 1) * d4f P3 P4

theorem id_A1 (hx : Hx3 P3 P4 P5 s t) :
    t * A1f P3 P4 P5 = t * a2f P4 P5 * (1 - P3 2) + P3 2 * sgP P4 - P3 2 * gP P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  simp only [a2f]; fe2; simp only [sgP, gP, hp, hq, hr]; ring

theorem id_kW (hx : Hx3 P3 P4 P5 s t) : kWf P3 P4 = P3 2 * sgP P4 - gP P3 P4 := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe2; simp only [sgP, gP, hp, hq, hr]; ring

theorem id_Y (hx : Hx3 P3 P4 P5 s t) :
    t * (a6f P4 P5 - a1f P4 P5) = P4 1 * (1 - P3 0) - P3 1 * (1 - P4 0) := by
  obtain ⟨hp, hq, hr⟩ := hx3_coords hx
  fe2; simp only [hp, hq, hr]; ring

theorem id_H : HP P3 P4 = (P3 1 - P4 1) * P3 0 * sgP P4 + P4 1 * (P4 0 - P3 0) * (P3 0 + Wf P3) := by
  simp only [HP, sgP, Pqf, d4f, Wf]; ring

theorem id_D0 : D0f P3 P4 P5 s t = -(t * d4f P3 P4 * A1f P3 P4 P5) + (1 - s) * lamf P3 P4 * kWf P3 P4 := by
  fe2; ring

theorem id_LE (hx : Hx3 P3 P4 P5 s t) :
    LEf P3 P4 P5 s t = A1f P3 P4 P5 * HP P3 P4
      + (a1f P4 P5 - a6f P4 P5) * (1 - s) * lamf P3 P4 * kWf P3 P4 := by
  have hY := id_Y hx
  have hD := id_D0 (P3 := P3) (P4 := P4) (P5 := P5) (s := s) (t := t)
  unfold LEf HP
  rw [hD]
  simp only [lamf, Pqf, Wf] at hY ⊢
  linear_combination (A1f P3 P4 P5 * d4f P3 P4) * hY

end pure


/-! ### K1a-trimmed copies of the K1b `k_*` lemmas (no use of `a < p` / `a <= 1` / `C > 0`) -/

structure K1aFree (s t a b c d e f : ℝ) : Prop where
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

section ka
variable {s t a b c d e f : ℝ}
local notation "Q" => mkP s t a b c d e f
variable (H : K1aFree s t a b c d e f)
include H

theorem ka_W : 0 < (Q).W := by
  have := H.hq1; have := H.hr0; unfold Pt.W; linarith
theorem ka_d0 : 0 < d0P Q := by
  have := ka_W H; have := H.hp; unfold d0P; linarith
theorem ka_rho : 0 < (Q).rho42 := by
  rw [rho42_id]; nlinarith [mul_pos H.hr0 H.hsg, H.hg]
theorem ka_Gam : 0 < (Q).Gam := by
  have h : 0 < t * (Q).Gam := by
    rw [Gam_id]; nlinarith [mul_pos H.hs (ka_rho H), mul_pos (sub_pos.2 H.hr1) (ka_d0 H)]
  exact pos_of_mul_pos_right h H.ht.le
theorem ka_qb : (Q).b < (Q).q ∧ 0 < lamP Q := by
  have h1 : 0 < d0P Q * ((Q).q - (Q).b) := by
    rw [d0q_id]; nlinarith [mul_pos (lt_trans zero_lt_one H.hq1) H.hd4, mul_nonneg H.ht.le H.hLamD]
  have h2 : 0 < (Q).q - (Q).b := pos_of_mul_pos_right h1 (ka_d0 H).le
  have h3 : 0 < ((Q).q - (Q).b) * lamP Q := by
    rw [lamq_id]; nlinarith [mul_pos H.hb H.hd4, mul_nonneg H.ht.le H.hLamD]
  exact ⟨by linarith, pos_of_mul_pos_right h3 h2.le⟩
theorem ka_mv2 : 0 < (Q).mv2 := by
  have h : 0 < t * (Q).mv2 := by
    rw [mv2_id]
    nlinarith [mul_pos (mul_pos H.ht H.ha2) (sub_pos.2 H.hr1), mul_pos H.hr0 H.hsg,
      mul_pos H.hr0 (neg_pos.2 H.hg)]
  exact pos_of_mul_pos_right h H.ht.le
theorem ka_h2 : 0 < ((Q).c - 1) * (Q).p + d4P Q := by
  have h : 0 < d0P Q * (((Q).c - 1) * (Q).p + d4P Q) := by
    rw [h2_id]; nlinarith [mul_pos H.hp (ka_rho H), mul_pos (ka_W H) H.hd4]
  exact pos_of_mul_pos_right h (ka_d0 H).le
theorem ka_f1 : (Q).f < 1 := by
  have h : 0 < d0P Q * (1 - (Q).f) := by
    have := d5_id (s := s) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)
    have := H.hd5; have := ka_Gam H; nlinarith
  have := pos_of_mul_pos_right h (ka_d0 H).le
  linarith
theorem ka_h3 : 0 < ((Q).c - 1) * d5P Q + d4P Q * (1 - (Q).f) := by
  rcases le_or_gt (Q).c 1 with hc | hc
  · rw [h3_id]; nlinarith [mul_nonneg (sub_nonneg.2 hc) (ka_Gam H).le,
      mul_pos (sub_pos.2 (ka_f1 H)) (ka_rho H)]
  · nlinarith [mul_pos (sub_pos.2 hc) H.hd5, mul_pos H.hd4 (sub_pos.2 (ka_f1 H))]
theorem ka_h4 : 0 < (Q).c * (d0P Q - d5P Q) - (Q).f * (d0P Q - d4P Q) := by
  rw [h4_id]; nlinarith [mul_pos H.hf (ka_rho H), mul_pos H.hc (ka_Gam H)]
end ka

/-! ### Wiring -/

theorem a2f_eq' {x : Fin 7 → ℝ³} : a2f (Yf x 4) (Yf x 5) = a2P (ptOf x) := by
  simp only [a2f, a2P, ptOf, Pt.n0, Pt.n1]; fe2; ring

theorem a6f_eq' {x : Fin 7 → ℝ³} : a6f (Yf x 4) (Yf x 5) = a6P (ptOf x) := by
  simp only [a6f, a6P, ptOf, Pt.n0, Pt.n2]; fe2; ring

theorem K1a_rc {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0) (hpa : Yf x 3 0 < Yf x 4 0) :
    Yf x 3 2 < Yf x 4 2 := by
  have h : 0 < Yf x 4 0 * (Yf x 4 2 - Yf x 3 2) := by
    nlinarith [mul_pos H.p42 (sub_pos.2 hpa)]
  have := pos_of_mul_pos_right h H.p40.le
  linarith

theorem K1a_s1 {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (Yf x) s t)
    (hrc : Yf x 3 2 < Yf x 4 2) : s < 1 := by
  obtain ⟨_, _, hr⟩ := hx3_coords (facts_hxx H)
  by_contra hs
  push Not at hs
  nlinarith [mul_nonneg (sub_nonneg.2 hs) H.p42.le, mul_pos H.ht H.p52]

/-- **K1a literals derived.**  Hypotheses: the K1a cell (`A < 0`, `p < a`, `D0 < 0`, `LamD >= 0`)
and the two tie exclusions `hY` (`a6 != a1`), `hX`. -/
theorem K1aLits_of {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (C : TailCtx x F s t) (hcl : ClassC x F)
    (hA : Yf x 3 2 * Yf x 4 0 - Yf x 3 0 * Yf x 4 2 < 0) (hpa : Yf x 3 0 < Yf x 4 0)
    (hD0 : D0f (Yf x 3) (Yf x 4) (Yf x 5) s t < 0)
    (hLamD : 0 ≤ Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5))
    (hY : Yf x 4 1 * (1 - Yf x 3 0) - Yf x 3 1 * (1 - Yf x 4 0) ≠ 0)
    (hX : (Yf x 4 2 - 1) * (Yf x 4 1 - Yf x 3 1) - Yf x 4 1 * (Yf x 4 2 - Yf x 3 2) ≠ 0) :
    K1aLits (Yf x) s t := by
  have H : Facts (Yf x) s t := C.facts
  have hP := ptOf_eq H
  obtain ⟨e0', e4', e5'⟩ := dD_eqs H
  obtain ⟨a1', a2', a6'⟩ := aD_eqs H
  have hrc := K1a_rc H hA hpa
  have hs1 := K1a_s1 H hrc
  have hr1 : Yf x 3 2 < 1 := r_lt_one_of_classC hcl
  have hW : 0 < Yf x 3 1 + Yf x 3 2 - 1 := by linarith [H.p32, C.hq1]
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
  have hLamD' : 0 ≤ LamDP (ptOf x) := by
    have e : Yf x 3 1 * a2f (Yf x 4) (Yf x 5) + (1 - Yf x 3 1) * a6f (Yf x 4) (Yf x 5)
        = LamDP (ptOf x) := by
      rw [a2f_eq', a6f_eq']; rfl
    rw [← e]; exact hLamD
  have hg : gd (ptOf x) < 0 := gd_eq C
  have F' : K1aFree s t (Yf x 4 0) (Yf x 4 1) (Yf x 4 2) (Yf x 5 0) (Yf x 5 1) (Yf x 5 2) :=
    ⟨H.hs, H.ht, by rw [← hP]; exact H.p30, by rw [← hP]; exact H.p41,
      by rw [← hP]; exact H.p42, by rw [← hP]; exact H.p52, by rw [← hP]; exact H.p32,
      by rw [← hP]; exact C.hq1, by rw [← hP]; exact hr1, by rw [← hP]; exact hsg,
      by rw [← hP]; exact hd4, by rw [← hP]; exact hd5, by rw [← hP]; exact hg,
      by rw [← hP]; exact ha2, by rw [← hP]; exact hLamD'⟩
  have kmv2 := ka_mv2 F'
  have kh2 := ka_h2 F'
  have kh3 := ka_h3 F'
  have kh4 := ka_h4 F'
  have kqb := ka_qb F'
  rw [← hP] at kmv2 kh2 kh3 kh4
  have hbq : Yf x 4 1 < Yf x 3 1 := (tailK1_lam_pos H hLamD).1
  have hlam : 0 < lamf (Yf x 3) (Yf x 4) := (tailK1_lam_pos H hLamD).2
  have hx := facts_hxx H
  have hgP : gP (Yf x 3) (Yf x 4) < 0 := hg
  have hsgP : 0 < sgP (Yf x 4) := hsg
  -- A1 = V > 0
  have hA1 : 0 < A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
    have h := id_A1 hx
    have ha2' : 0 < a2f (Yf x 4) (Yf x 5) := by rw [a2f_eq']; exact ha2
    have : 0 < t * A1f (Yf x 3) (Yf x 4) (Yf x 5) := by
      rw [h]
      nlinarith [mul_pos (mul_pos H.ht ha2') (sub_pos.2 hr1), mul_pos H.p32 hsgP,
        mul_pos H.p32 (neg_pos.2 hgP)]
    exact pos_of_mul_pos_right this H.ht.le
  have hkW : 0 < kWf (Yf x 3) (Yf x 4) := by
    rw [id_kW hx]; nlinarith [mul_pos H.p32 hsgP]
  have hPq : 0 < Pqf (Yf x 3) (Yf x 4) := by
    unfold Pqf; nlinarith [mul_pos H.p40 (sub_pos.2 hbq), mul_pos H.p41 (sub_pos.2 hpa)]
  have hH : 0 < HP (Yf x 3) (Yf x 4) := by
    rw [id_H]
    have h1 : 0 < (Yf x 3 1 - Yf x 4 1) * Yf x 3 0 * sgP (Yf x 4) :=
      mul_pos (mul_pos (sub_pos.2 hbq) H.p30) hsgP
    have h2 : 0 < Yf x 4 1 * (Yf x 4 0 - Yf x 3 0) * (Yf x 3 0 + Wf (Yf x 3)) :=
      mul_pos (mul_pos H.p41 (sub_pos.2 hpa)) (by unfold Wf; linarith [H.p30])
    linarith
  have hLE : 0 < LEf (Yf x 3) (Yf x 4) (Yf x 5) s t := by
    rcases le_total (a1f (Yf x 4) (Yf x 5)) (a6f (Yf x 4) (Yf x 5)) with h | h
    · unfold LEf
      have h1 : 0 ≤ (a6f (Yf x 4) (Yf x 5) - a1f (Yf x 4) (Yf x 5)) * (-D0f (Yf x 3) (Yf x 4) (Yf x 5) s t) :=
        mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 hD0.le)
      have h2 : 0 < lamf (Yf x 3) (Yf x 4) * Pqf (Yf x 3) (Yf x 4) * A1f (Yf x 3) (Yf x 4) (Yf x 5) :=
        mul_pos (mul_pos hlam hPq) hA1
      linarith
    · rcases h.lt_or_eq with h | h
      · rw [id_LE hx]
        have h1 := mul_pos hA1 hH
        have h2 : 0 < (a1f (Yf x 4) (Yf x 5) - a6f (Yf x 4) (Yf x 5)) * (1 - s)
            * lamf (Yf x 3) (Yf x 4) * kWf (Yf x 3) (Yf x 4) :=
          mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hlam) hkW
        linarith
      · rw [id_LE hx, h]
        simp only [sub_self, zero_mul, add_zero]
        exact mul_pos hA1 hH
  refine ⟨hs1, hpa, hrc, hD0, hA1, hkW, hLE, hY, hX, hLamD, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Lam2_eq H]; exact kmv2
  · rw [e4']; exact kh2
  · rw [e5', e4']; exact kh3
  · rw [e0', e5', e4']; exact kh4
  · rw [hQq_id (s := s) (t := t)]; exact kqb.2

end Minimality.TailK1aLits
