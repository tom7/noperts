module

public import Minimality.Type29.PRows
public import Minimality.Type29.OrdStrict
public import Minimality.Type29.WallGN

/-!
Type 29, piece P1 (q = 0), using `PRows.corner_false0`, `PRows.caseA_neg0`;
case A of `exchange2` is impossible at q = 0; strict order at q = 0.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Exchange Minimality.H29.PRows

namespace Minimality.H29.P1A205

section geom
variable {x : Fin 7 → ℝ³} {a b h c e k s t : ℝ}

/-- Copy of `OrdStrict.tie_depth_id`. -/
private lemma tie_depth_id0 (N : NF29 x) (L : Lt N a b h c e k s t)
    (htie : s * (k * b + h * e - k + h) = (1 - t) * (k * a - h * c)) :
    (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ =
      s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ + s * h * ⟪x 0 - x 2, x 3 - x 4⟫ := by
  set K : ℝ := k * a - h * c with hK_def
  set P : ℝ³ := x 3 - x 4
  set kap : ℝ := k * b + h * e - k + h with hkap_def
  have hW_vec : Y N K (-kap) 0 = (k - h) • (x 0 - x 5) + h • (x 0 - x 2) := by
    have hx0 : x 0 - x 1 = (-a) • (x 4 - x 1) + b • (x 5 - x 1) + h • (x 3 - x 1) := by
      rw [show -a = N.a0 by linarith [L.ha], L.hb, L.hh]; nf29_vec N
    have hx2 : x 2 - x 1 = (-c) • (x 4 - x 1) + (-e) • (x 5 - x 1) + k • (x 3 - x 1) := by
      rw [show -c = N.a2 by linarith [L.hc], show -e = N.b2 by linarith [L.he], L.hk]; nf29_vec N
    rw [show x 0 - x 5 = (x 0 - x 1) - (x 5 - x 1) by abel,
        show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, hx0, hx2]
    simp only [Y, hK_def, hkap_def]; module
  have hsW : s • Y N K (-kap) 0 = K • (x 5 - x 6) := by
    have hx6 : x 6 - x 1 = s • (x 4 - x 1) + t • (x 5 - x 1) := by rw [L.hs, L.ht]; nf29_vec N
    rw [show x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) by abel, hx6]
    simp only [Y, zero_smul, add_zero]
    have h1 : s * kap = (1 - t) * K := htie
    calc s • -(K • (x 4 - x 1) + (-kap) • (x 5 - x 1))
        = (-(s * K)) • (x 4 - x 1) + (s * kap) • (x 5 - x 1) := by module
      _ = (-(K * s)) • (x 4 - x 1) + (K * (1 - t)) • (x 5 - x 1) := by rw [h1]; ring_nf
      _ = K • ((x 5 - x 1) - (s • (x 4 - x 1) + t • (x 5 - x 1))) := by module
  have hdot : ⟪s • Y N K (-kap) 0, P⟫ = ⟪K • (x 5 - x 6), P⟫ := congr_arg (⟪·, P⟫) hsW
  rw [hW_vec, inner_smul_left, inner_smul_left, inner_add_left,
      inner_smul_left, inner_smul_left] at hdot
  simp only [conj_trivial] at hdot
  linarith only [hdot]

private lemma kappa_gap_id0 (a b h c e k : ℝ) :
    (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) =
      (1 + c - k + e) * ((k * a - h * c) - h) + k * ((1 - b) * (1 + c - k) - (a - h) * e) := by
  ring

/-- Case A of `exchange2` is impossible at `q = 0`. -/
theorem caseA0_false (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c)
    (hC : 0 ≤ ⟪x 5 - x 6, x 3 - x 4⟫) (h05 : ⟪x 0 - x 5, x 3 - x 4⟫ ≤ 0)
    (h02 : ⟪x 0 - x 2, x 3 - x 4⟫ ≤ 0) : False := by
  have ha := H.ha
  have hc := H.hc
  have hk1' : 0 < 1 - k := sub_pos.2 hk1
  have h1 : h ≤ 1 := by
    have : 0 < c * (1 - h) := by rw [← hq0]; exact mul_pos ha hk1'
    have := (mul_pos_iff_of_pos_left hc).1 this
    linarith
  have hg : 0 < 1 + c - k := by linarith
  have hJ : a * (k - 1) < h * c := by
    have : 0 < c * (1 - h) := by rw [← hq0]; exact mul_pos ha hk1'
    nlinarith
  by_cases hm : (1 - b) * (1 + c - k) = (a - h) * e
  · exact OrdStrict.m1_eq_zero_caseA_false N hN hOB ha2 hb0 L H hJ hha hm hF4 hC h05
  · have hZh : (1 - b) * (1 + c - k) < (a - h) * e → h < k * a - h * c := by
      intro hm1_lt
      have hid := kappa_gap_id0 a b h c e k
      have hlhs : 0 < (1 + c - k) * ((k * a - h * c) - (k * b + h * e - k + h)) :=
        mul_pos hg (sub_pos.2 hF4)
      have hterm : k * ((1 - b) * (1 + c - k) - (a - h) * e) < 0 :=
        mul_neg_of_pos_of_neg H.hk (sub_neg.2 hm1_lt)
      have hge : 0 < (1 + c - k + e) * ((k * a - h * c) - h) := by linarith only [hid, hlhs, hterm]
      linarith only [pos_of_mul_pos_right hge (add_pos hg H.he).le]
    exact caseA_neg0 N hN hOB ha2 hb0 L H hJ hha hhk.le hs1.le (by linarith) h1 hm hZh hF4 hC h05 h02

/-- Case (B) rows at `q = 0` (case (A) excluded). -/
theorem caseB0_rows (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c) (hHM : k * b + h * e < a * e + b * c) :
    ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 2 - x 0, x 3 - x 4⟫ ≤ 0 ∧ ⟪x 5 - x 0, x 3 - x 4⟫ ≤ 0 := by
  have h1 : N.h0 < -N.a0 := by linarith [L.ha, L.hh]
  have h2 : N.h2 * N.b0 - N.h0 * N.b2 < N.a0 * N.b2 - N.a2 * N.b0 := by
    have : N.h2 * N.b0 - N.h0 * N.b2 - (N.a0 * N.b2 - N.a2 * N.b0) =
        (k * b + h * e) - (a * e + b * c) := by
      rw [L.ha, L.hb, L.hh, L.hc, L.he, L.hk]; ring
    linarith
  rcases exchange2 N hN hOB h1 h2 with ⟨hC, h05, h02⟩ | hB
  · exact (caseA0_false N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 hC h05 h02).elim
  · exact hB

/-- Strict order at `q = 0`. -/
theorem ordS0 (N : NF29 x) (hN : IsNopert (univ.image x)) (hOB : OB6 x)
    (ha2 : N.a2 < 0) (hb0 : 0 < N.b0)
    (L : Lt N a b h c e k s t) (H : Cvx a b h c e k s t)
    (hs1 : 1 < s) (hq0 : a * (1 - k) = c * (1 - h)) (hk1 : k < 1) (hhk : h < k) (hha : h < a)
    (hF4 : k * b + h * e - k + h < k * a - h * c) /- (ht1 : t < 1) -/
    (hHM : k * b + h * e < a * e + b * c)
    (h7 : 0 ≤ (s - 1) * (k * b + h * e - k + h) + t * (k * a - h * c)) :
    (1 - t) * (k * a - h * c) < s * (k * b + h * e - k + h) := by
  by_contra hcon
  have hle : s * (k * b + h * e - k + h) ≤ (1 - t) * (k * a - h * c) := not_lt.1 hcon
  obtain ⟨hC, h20, h50⟩ := caseB0_rows N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 hHM
  rcases hle.lt_or_eq with hlt | htie
  · exact caseB_K N hOB L H hhk.le hlt h7 hC h20 h50
  · have hid := tie_depth_id0 N L htie
    have hK := H.x0F4
    have h05 : 0 ≤ ⟪x 0 - x 5, x 3 - x 4⟫ := by
      rw [show x 0 - x 5 = -(x 5 - x 0) by abel, inner_neg_left]; linarith only [h50]
    have h02 : 0 ≤ ⟪x 0 - x 2, x 3 - x 4⟫ := by
      rw [show x 0 - x 2 = -(x 2 - x 0) by abel, inner_neg_left]; linarith only [h20]
    have h_lhs : (k * a - h * c) * ⟪x 5 - x 6, x 3 - x 4⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hK.le hC
    have h_t1 : 0 ≤ s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ :=
      mul_nonneg (mul_nonneg H.hs.le (sub_nonneg.2 hhk.le)) h05
    have h_t2 : 0 ≤ s * h * ⟪x 0 - x 2, x 3 - x 4⟫ :=
      mul_nonneg (mul_nonneg H.hs.le H.hh.le) h02
    have zC : ⟪x 5 - x 6, x 3 - x 4⟫ = 0 :=
      (mul_eq_zero.mp (le_antisymm h_lhs (by linarith only [hid, h_t1, h_t2]))).resolve_left hK.ne'
    have z05 : ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by
      have : s * (k - h) * ⟪x 0 - x 5, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
      exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs (sub_pos.2 hhk)).ne'
    have z02 : ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by
      have : s * h * ⟪x 0 - x 2, x 3 - x 4⟫ = 0 := by rw [zC, mul_zero] at hid; linarith only [hid, h_t1, h_t2]
      exact (mul_eq_zero.mp this).resolve_left (mul_pos H.hs H.hh).ne'
    exact caseA0_false N hN hOB ha2 hb0 L H hs1 hq0 hk1 hhk hha hF4 zC.ge z05.le z02.le

end geom
end Minimality.H29.P1A205
