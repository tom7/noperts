module

public import Minimality.A101
public import Minimality.A113b
public import Minimality.A113c
public import Minimality.A113e
public import Minimality.A113f
public import Minimality.A114c
public import Minimality.A114d

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114h

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A113e
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## Part 0: the 2c LexAny with `nB3 > 0` as input (generalizes `A113e.lex0164_113e`, whose `hp` only gave `nB3 > 0`) -/

theorem lex0164_gen (c : WCtx x F s t) (hn : 0 < nB3 F) (h8 : 0 < ⟪F.N 8, bv F⟫)
    (h46 : ⟪x 4, bv F⟫ < ⟪x 6, bv F⟫) : Gen.LexAny F := by
  have hU : ∀ t ∈ ({0, 2, 3, 5, 6, 7, 8} : Finset (Fin 9)), FU F (bv F) (dv x) (0 : ℝ³) t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [sg0 F, sg2 F, sg3 F, sg5 F hn, sg6 F hn, sg7 F hn, Or.inl h8]
  have hD : ∀ t ∈ ({1, 4} : Finset (Fin 9)), FD F (bv F) (dv x) (0 : ℝ³) t := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    exacts [sg1 F, sg4 F (omega4_pos_c c) hn]
  by_cases hz : 0 < ⟪x 6 - x 1, bv F⟫
  · refine gen_closer F A49.c0164 (by norm_num) A49.c0164_inj _ _ A49.c0164_cyc (bv F) (dv x) 0 hU hD
      [(0, 1), (1, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact ll_of_lt (l01 c hn)
    · exact ll_of_lt (by have := A113e.dep (F := F) 6 1; show ⟪x 1, bv F⟫ < ⟪x 6, bv F⟫; linarith)
  · push Not at hz
    refine gen_closer F A49.c0164 (by norm_num) A49.c0164_inj _ _ A49.c0164_cyc (bv F) (dv x) 0 hU hD
      [(0, 1), (2, 1), (3, 2)] ?_ (by decide)
    intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt (l01 c hn)
    · exact l61 c hz
    · exact ll_of_lt h46

/-! ## Part 1: pure-real facts -/

/-- `m v0 <= lam (v0 - lam)` from `m u θ <= Q <= lam (θ - lam)` and `lam u = v0 (u - η)` (so `m <= lam η / u`) -/
private theorem mv0_114h {m u v0 lam θ Q : ℝ} (hu : 1 < u) (hv0 : 0 < v0) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hQmu : m * u * θ ≤ Q) (hQ : Q ≤ lam * (θ - lam))
    (e1 : lam * u = v0 * (u - (1 - lam))) : m * v0 ≤ lam * (v0 - lam) := by
  have h1 : m * u ≤ lam * (1 - lam) := by
    have h2 : m * u * θ ≤ lam * (θ - lam) := le_trans hQmu hQ
    have h3 : lam * (θ - lam) ≤ lam * (1 - lam) * θ := by linarith only [mul_nonneg (sq_nonneg lam) (sub_pos.2 hθ1).le, hθ1]
    exact le_of_mul_le_mul_right (le_trans h2 h3) hθ0
  -- v0 - lam = v0 (1 - lam) / u
  have h4 : u * (v0 - lam) = v0 * (1 - lam) := by linear_combination (-1) * e1
  have h5 : u * (m * v0) ≤ u * (lam * (v0 - lam)) := by
    have : u * (lam * (v0 - lam)) = lam * (1 - lam) * v0 := by linear_combination lam * h4
    rw [this]; nlinarith [mul_le_mul_of_nonneg_right h1 hv0.le]
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- `p u = v0 u - m (u - v0)` from `nB3/G3 = 1 - v0/u`, `p = 1 - (nB3/G3)(m+η)` -/
private theorem ep_114h {p m lam u v0 U : ℝ} (hu : 0 < u) (hv0 : v0 * (u - (1 - lam)) = lam * u)
    (hU : U = 1 - v0 / u) (hp : p = 1 - U * (m + 1 - lam)) : p * u = v0 * u - m * (u - v0) := by
  have := A114c.p_eq_v0_114c hu.ne' hv0 hU hp
  rw [this, hU]; field_simp

/-! ## Part 2: wiring -/

theorem sc4_of_w3 (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3) :
    A114d.Sc4 (sdOf x).p (sdOf x).m (sdOf x).h (sdOf x).κ (sdOf x).u (sdOf x).v0 (sdOf x).R (sdOf x).lam
      (sdOf x).θ (sdOf x).d0 (sdOf x).Q (sdOf x).D4 (sdOf x).R0 (L0T (sdOf x)) := by
  have cw := c.c
  have hV' : ⟪F.N 3, x 6 - x 1⟫ = 0 := hV
  have a := scA_of_c cw
  have b := reg2_of_c cw
  have hQ := A114c.refl_guard_114c c hV he
  have hQmu0 := Q_mu_g a (sc10_k3_c cw)
  have hQmu : (sdOf x).m * (sdOf x).u * (sdOf x).θ ≤ (sdOf x).Q := by linarith
  have hml := m_lt_lam_g a b hQ hQmu0
  have hu0 : 0 < (sdOf x).u := by linarith [b.hu1]
  have hl0 : 0 < (sdOf x).lam := by linarith [a.hm, a.hmL]
  have hκl : (sdOf x).κ < (sdOf x).lam := by linarith [a.hκm]
  -- strictness of u > 1, v0 < 1 from V < U
  obtain ⟨hu, hv0e⟩ := A113f.uv_ae cw
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have hed : ⟪F.N 3, x 6 - x 2⟫ < 0 := c.hVU
  have hlw : 0 < lam x := hl0
  have hu1 : 1 < (sdOf x).u := by
    rw [hu, lt_div_iff₀ ha]; linarith only [mul_neg_of_pos_of_neg hlw hed, hlw, hed]
  have hv01 : (sdOf x).v0 < 1 := by
    have hl1w : 0 < 1 - lam x := sub_pos.2 a.hl1
    rw [hv0e, div_lt_one (by linarith only [hed, ha, hl1w])]; linarith only [mul_neg_of_pos_of_neg hl1w hed, ha, hed, hl1w]
  have hRv : (sdOf x).v0 ≤ (sdOf x).R := by
    have : 0 ≤ (sdOf x).κ / (sdOf x).u := div_nonneg a.hκ0 hu0.le
    rw [b.e2]; nlinarith only [b.hv0, this]
  have e1 : (sdOf x).lam * (sdOf x).u = (sdOf x).v0 * ((sdOf x).u - (1 - (sdOf x).lam)) := by
    have h := b.e1
    rw [div_add_div _ _ hu0.ne' b.hv0.ne', div_eq_one_iff_eq (mul_ne_zero hu0.ne' b.hv0.ne')] at h
    linarith
  have e2 : (sdOf x).R * (sdOf x).u = (sdOf x).v0 * ((sdOf x).u + (sdOf x).κ) := by
    rw [b.e2]; field_simp
  have hQη : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((sdOf x).R * (1 - (sdOf x).θ) + (sdOf x).κ * (sdOf x).θ) := by
    have h2 : (sdOf x).Q ≤ (1 - (sdOf x).lam) * (sdOf x).B0 := (sc_q2_c cw).2
    have : (sdOf x).R * (1 - (sdOf x).θ) + (sdOf x).κ * (sdOf x).θ = (sdOf x).B0 := by
      rw [a.eB0, a.eR]; ring
    rw [this]; exact h2
  have eQ : (sdOf x).Q = (sdOf x).p * (sdOf x).d0 * ((sdOf x).R0 + (sdOf x).θ * (1 - (sdOf x).θ)) := by
    rw [a.eQ, a.eP]
  have k4 := (sc10_k4k12_c cw).1
  have hc13 := sc_c13_g cw
  -- ep: p u = v0 u - m (u - v0)
  have hep : (sdOf x).p * (sdOf x).u = (sdOf x).v0 * (sdOf x).u - (sdOf x).m * ((sdOf x).u - (sdOf x).v0) := by
    obtain ⟨r3, -⟩ := A114c.n3_rels_114c F hV'
    obtain ⟨y1, -⟩ := A113f.y_facts cw
    have hG := G3_pos F
    have hBn : ⟪F.N 3, x 6 - x 2⟫ = - nB3 F := by
      have : ⟪F.N 3, x 6 - x 2⟫ = ⟪F.N 3, x 6 - x 1⟫ - ⟪F.N 3, x 2 - x 1⟫ := by
        rw [F.inner_sub 3 6 2, F.inner_sub 3 6 1, F.inner_sub 3 2 1]; ring
      rw [this, hV']; show _ = -(⟪F.N 3, x 2 - x 1⟫); ring
    have hU : nB3 F / G3 F = 1 - (sdOf x).v0 / (sdOf x).u := by
      have hN : 0 < ⟪F.N 3, x 0 - x 2⟫ - (lam x) * ⟪F.N 3, x 6 - x 2⟫ := by
        linarith only [mul_neg_of_pos_of_neg hlw hed, ha, hlw, hed]
      have hae : ⟪F.N 3, x 0 - x 2⟫ - ⟪F.N 3, x 6 - x 2⟫ = G3 F := by rw [hBn]; linarith
      rw [hu, hv0e, hae]
      have hGa : G3 F = ⟪F.N 3, x 0 - x 2⟫ + nB3 F := by linarith
      field_simp
      rw [hGa]; ring
    have hq : oblX2 x 3 = (sdOf x).m + 1 - (sdOf x).lam := by
      show _ = WallEdges.mm x + 1 - WallEdges.lam x
      unfold WallEdges.mm; ring
    have hp' : (sdOf x).p = 1 - (nB3 F / G3 F) * ((sdOf x).m + 1 - (sdOf x).lam) := by
      rw [← hq]
      have r3' : G3 F = oblX0 x 3 * G3 F + oblX2 x 3 * nB3 F := r3
      show oblX0 x 3 = _
      field_simp
      linarith
    exact ep_114h hu0 (by linarith) hU hp'
  have hpq := A114c.pq_gt_one_114c F hV'
  have hlp : (sdOf x).lam < (sdOf x).p + (sdOf x).m := by
    have hq : oblX2 x 3 = (sdOf x).m + 1 - (sdOf x).lam := by
      show _ = WallEdges.mm x + 1 - WallEdges.lam x
      unfold WallEdges.mm; ring
    have : oblX0 x 3 = (sdOf x).p := rfl
    linarith
  have hmv0 := mv0_114h hu1 b.hv0 a.hθ0 a.hθ1 hQmu hQ e1
  have hpLge := A114c.pL_ge_114c a.hp a.hκ0 hml hl0 hκl b.hv0 hmv0
  have hpL1 := A114c.pL_lt_one_114c a.hp a.hκm hml
  have hL0 : 0 < L0T (sdOf x) := div_pos (by linarith) (mul_pos a.hp (by linarith))
  have hQhR : (sdOf x).h * (sdOf x).R * (1 - (sdOf x).θ) ≤ (sdOf x).Q := by
    have h1 := mul_le_mul_of_nonneg_right k4 (sub_nonneg.2 a.hθ1.le)
    rw [eQ]
    have := a.hR0; have := a.hθ0; have := a.hθ1
    have hpd := mul_pos a.hp a.hd0
    linarith only [mul_nonneg hpd.le (mul_nonneg a.hR0 a.hθ0.le), h1, hpd]
  refine
    { hp := a.hp, hl0 := hl0, hl1 := a.hl1, hθ0 := a.hθ0, hθ1 := a.hθ1, hh := a.hh, hhη := a.hhη,
      hκ0 := a.hκ0, hκm := a.hκm, hmL := a.hmL, hd := a.hd0, hD4 := A113f.D4_pos cw, hD4d := A114c.D4_le_d_114c c,
      hR0 := a.hR0, hu := hu1, hv0 := b.hv0, hv01 := hv01, hRv := hRv, e1 := e1, e2 := e2, ep := hep,
      hRp := sc10_k1_g cw, hup := sc10_k2_101k cw, hQv := hQ, hQη := hQη, eQ := eQ,
      hsd := hc13.1, htd := sc_θd_c cw, hpd := hc13.2, k4 := k4, hQhR := hQhR, hQmu := hQmu,
      hpL1 := hpL1, hpL := ?_, hL0 := hL0 }
  have := mul_le_mul_of_nonneg_left hpLge b.hv0.le
  rw [mul_div_cancel₀ _ b.hv0.ne'] at this
  exact this

/-! ## Part 3: sec. 3c, the positive endpoint -/

/-- A114 sec. 3c: at `V = 0`, `e <= q`, if `z2(Tw) > 0` at the endpoint then `G4 > 0`. -/
theorem pos_end_114h (c : W3 x F s t) (hV : A101.V3 x F = 0) (he : oblX2 x 5 ≤ oblX2 x 3)
    (hz : 0 < z2end (sdOf x)) : 0 < G4 (sdOf x) := by
  by_contra hGn
  push Not at hGn
  have S := sc4_of_w3 c hV he
  have cw := c.c
  have hV' : ⟪F.N 3, x 6 - x 1⟫ = 0 := hV
  have hG : (sdOf x).R * (1 - (sdOf x).θ) - (sdOf x).D4 * (sdOf x).R0 +
      L0T (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) ≤ 0 := hGn
  have hz' : (sdOf x).h * (1 - (sdOf x).θ) - (sdOf x).p * (sdOf x).R0 <
      L0T (sdOf x) * ((sdOf x).Q - (sdOf x).κ * ((sdOf x).p * (sdOf x).θ + (sdOf x).h)) := by
    unfold z2end at hz; linarith
  have hdlt : (sdOf x).d0 < 1 - (sdOf x).lam + (sdOf x).κ :=
    A114d.D4_lt_cond4 S hz' hG (A113c.h6_113c cw)
  have ha : 0 < ⟪F.N 3, x 0 - x 2⟫ := en_a3 F
  have he' : ⟪F.N 3, x 6 - x 2⟫ ≤ 0 := cw.hV
  have hK8 := A114d.YK4 S (K := (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) / ⟪F.N 3, x 0 - x 2⟫)
    (by rw [mul_comm]; exact (A113f.K_ae cw).symm) hz' hG
  have hKq : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).Q + (sdOf x).h * ((sdOf x).D4 * (1 - (sdOf x).θ) - (sdOf x).κ)) <
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
    have h2 := mul_lt_mul_of_pos_left hK8 ha
    have : ⟪F.N 3, x 0 - x 2⟫ * ((⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) /
        ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)) =
        (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by field_simp
    linarith
  have hK2 : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * ((sdOf x).h - (1 - (sdOf x).lam))) +
      (⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫) *
        ((sdOf x).D4 - (sdOf x).κ - (1 - (sdOf x).lam)) < 0 := by
    have hD4d : (sdOf x).D4 ≤ (sdOf x).d0 := S.hD4d
    have t1 : ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).D4 * ((sdOf x).h - (1 - (sdOf x).lam))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha.le (mul_nonpos_of_nonneg_of_nonpos S.hD4.le (by linarith [S.hhη]))
    have hA : 0 < ⟪F.N 3, x 0 - x 2⟫ - (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ := by
      have := S.hl0; have := S.hh
      have h3 : (lam x + hh x) * ⟪F.N 3, x 6 - x 2⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by show 0 ≤ (sdOf x).lam + (sdOf x).h; linarith) he'
      linarith
    have t2 := mul_neg_of_pos_of_neg hA (show (sdOf x).D4 - (sdOf x).κ - (1 - (sdOf x).lam) < 0 by linarith)
    linarith
  have h46 := A113f.h46_geom cw hKq
  have h8 := A113f.h8_geom cw hK2
  have hn : 0 < nB3 F := A114c.Bn_pos_114c F hV' c.hVU
  exact (cw.N.1.2.1.1.2.2.2.1) (lex0164_gen cw hn h8 h46)

end Minimality.A114h
