module

public import Minimality.Type24NC
public import Minimality.RDispatch24
public import Minimality.NoCell24

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# `¬ T024 x` from `CbarIn x` and `¬ FacetCellF F` (`NoT024.lean`, HT184)

Formalizes `not_T024_of_cbar : S0xFac 9 s0x_S24 x → CbarIn x → ¬ FacetCellF F → ¬ T024 x`
via the three pieces of `REPORT376.md`:
1. `CbarIn x` kills any cell at rim `(0, 2, 6)` (and reversed orientation is unconditionally
   impossible for `c > 0`).
2. Every one of the 14 non-facet 3-rims other than `{0, 2, 6}` contains one of the four
   non-edges `{0, 3}`, `{4, 5}`, `{2, 4}`, `{5, 6}`, each killed by a positive linear
   dependency of the rim rows.
3. Any cell at one of the 5 facet rims `F, E, H, D, I` gives `FacetCellF F` at that facet
   with `u = ±q`.
4. Satisfiability (`S369` point with `CbarIn`) and negative control (`ex1.lines`: `¬ CbarIn`
   and explicit `(0, 2, 6)` cell `T024`).
-/

namespace Minimality.NoT024

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.Z0
  Minimality.T24.ResidueRows Minimality.T24.TailCerts Minimality.Frame
  Minimality.RimCell Minimality.NoCell24 Minimality.T24.NC

/-! ### Frame conversion for `T024` cells -/

lemma det_frame_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hr : Rel3 x s t) (a b v : Fin 7) (w : Fin 3 → ℝ) :
    (Matrix.of ![co (x b) - co (x a), co (x v) - co (x a),
      (frameE x 1 0 2 6) *ᵥ w]).det =
      (frameE x 1 0 2 6).det *
        NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) b) (Pt (cfgY (frameY x 1 0 2 6) s t) a))
          (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) v) (Pt (cfgY (frameY x 1 0 2 6) s t) a))
          ⟨w 0, w 1, w 2⟩ := by
  have hE := frameE_det_ne_of_fac F
  have hmul : ∀ u : Fin 7, co (x u) - co (x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u) := by
    intro u
    have hu := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE u)
    simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hu
    change (x u).ofLp - (x 1).ofLp = _
    rw [hu]
    abel
  have hsub : ∀ u₁ u₂ : Fin 7,
      co (x u₁) - co (x u₂) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u₁ - frameY x 1 0 2 6 u₂) := by
    intro u₁ u₂
    rw [show co (x u₁) - co (x u₂) = (co (x u₁) - co (x 1)) - (co (x u₂) - co (x 1)) by abel]
    rw [hmul u₁, hmul u₂, Matrix.mulVec_sub]
  have hM : Matrix.of ![co (x b) - co (x a), co (x v) - co (x a), (frameE x 1 0 2 6) *ᵥ w] =
      Matrix.of ![frameY x 1 0 2 6 b - frameY x 1 0 2 6 a,
        frameY x 1 0 2 6 v - frameY x 1 0 2 6 a, w] * (frameE x 1 0 2 6)ᵀ := by
    ext i j
    fin_cases i <;> simp [hsub, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [hM, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  congr 1
  have hPt : ∀ u : Fin 7,
      Pt (cfgY (frameY x 1 0 2 6) s t) u =
        ⟨frameY x 1 0 2 6 u 0, frameY x 1 0 2 6 u 1, frameY x 1 0 2 6 u 2⟩ := by
    intro u
    have hc : cfgOf x s t = cfgY (frameY x 1 0 2 6) s t := by
      simp [cfgOf, cfgY, frameY_eq_obl hE]
    rw [← hc, Pt_eq (frameVals_of_fac F) hr u, frameY_eq_obl hE]
    simp
  rw [hPt a, hPt b, hPt v, Matrix.det_fin_three]
  simp only [NoCell24.V3.det, NoCell24.V3.sub, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.sub_apply]
  ring

lemma gapV_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t)
    {k : Fin 9} {i v : Fin 7} (hi : i ∈ s0x_S24 k) (hv : v ∉ s0x_S24 k)
    {N : NoCell24.V3} {κ : ℝ} (hκ : 0 < κ) (hm : mvec F k = NoCell24.V3.smul κ N) :
    0 < -NoCell24.V3.dot N (NoCell24.V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) := by
  have hd : NoCell24.V3.dot (mvec F k) (NoCell24.V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) < 0 := by
    rw [mvec_dot F hf hr, F.zero k i hi, sub_zero]
    exact F.neg k v hv
  rw [hm] at hd
  have hsm : NoCell24.V3.dot (NoCell24.V3.smul κ N) (NoCell24.V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) =
      κ * NoCell24.V3.dot N (NoCell24.V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) := by
    simp only [NoCell24.V3.dot, NoCell24.V3.smul]; ring
  rw [hsm] at hd
  have hneg : NoCell24.V3.dot N (NoCell24.V3.sub (Pt (cfgOf x s t) v) (Pt (cfgOf x s t) i)) < 0 := by
    nlinarith
  linarith

/-! ### Piece (1): `CbarIn x` → no cell at rim `(0, 2, 6)` -/

lemma no_026_rev {C : Cfg} {w : NoCell24.V3}
    (hw0 : 0 < w.c0) (hw1 : 0 < w.c1) (hw2 : 0 < w.c2)
    (h1 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 0)) (NoCell24.V3.sub (Pt C 3) (Pt C 0)) w < 0)
    (h2 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w < 0)
    (h3 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 0) (Pt C 6)) (NoCell24.V3.sub (Pt C 3) (Pt C 6)) w < 0) : False := by
  have hid : NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 0)) (NoCell24.V3.sub (Pt C 3) (Pt C 0)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C 0) (Pt C 6)) (NoCell24.V3.sub (Pt C 3) (Pt C 6)) w =
      w.c0 + w.c1 + w.c2 := by
    simp only [Pt_0, Pt_2, Pt_3, Pt_6, NoCell24.V3.det, NoCell24.V3.sub, Cfg.p, Cfg.q, Cfg.r]
    ring
  linarith

lemma no_026_fwd {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hC : CbarIn x) {w : NoCell24.V3} (hw0 : 0 < w.c0)
    (h02 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 2) (Pt (cfgY (frameY x 1 0 2 6) s t) 0))
      (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 5) (Pt (cfgY (frameY x 1 0 2 6) s t) 0)) w)
    (h26 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 6) (Pt (cfgY (frameY x 1 0 2 6) s t) 2))
      (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 3) (Pt (cfgY (frameY x 1 0 2 6) s t) 2)) w)
    (h60 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 0) (Pt (cfgY (frameY x 1 0 2 6) s t) 6))
      (NoCell24.V3.sub (Pt (cfgY (frameY x 1 0 2 6) s t) 4) (Pt (cfgY (frameY x 1 0 2 6) s t) 6)) w) :
    False := by
  have H := facts_of_fac F hs ht hx3
  have P := pos_of_facts H
  have hc := coords_of_facts H
  set C := cfgY (frameY x 1 0 2 6) s t
  have hp_eq : C.p = frameY x 1 0 2 6 3 0 := by simp [C, cfgY, Cfg.p, hc.1]
  have hq_eq : C.q = frameY x 1 0 2 6 3 1 := by simp [C, cfgY, Cfg.q, hc.2.1]
  have hr_eq : C.r = frameY x 1 0 2 6 3 2 := by simp [C, cfgY, Cfg.r, hc.2.2]
  have hw3 : omega3 x = (C.q + C.r - 1) / C.p := by
    rw [omega3, hp_eq, hq_eq, hr_eq]
    have hE := frameE_det_ne_of_fac F
    simp [frameY_eq_obl hE]
  have hw4 : omega4 x = (C.a + C.c - 1) / C.b := by
    have hE := frameE_det_ne_of_fac F
    simp [omega4, C, cfgY, frameY_eq_obl hE]
  have hw5 : omega5 x = (C.d + C.e - 1) / C.f := by
    have hE := frameE_det_ne_of_fac F
    simp [omega5, C, cfgY, frameY_eq_obl hE]
  have e02 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w =
      C.f * (w.c0 + w.c1 - omega5 x * w.c2) := by
    rw [hw5]
    have hf : C.f ≠ 0 := P.hf.ne'
    simp only [Pt_0, Pt_2, Pt_5, NoCell24.V3.det, NoCell24.V3.sub]
    field_simp [hf]; ring
  have e26 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w =
      C.p * (-omega3 x * w.c0 + w.c1 + w.c2) := by
    rw [hw3]
    have hp : C.p ≠ 0 := P.hp0.ne'
    simp only [Pt_2, Pt_3, Pt_6, NoCell24.V3.det, NoCell24.V3.sub]
    field_simp [hp]; ring
  have e60 : NoCell24.V3.det (NoCell24.V3.sub (Pt C 0) (Pt C 6)) (NoCell24.V3.sub (Pt C 4) (Pt C 6)) w =
      C.b * (w.c0 - omega4 x * w.c1 + w.c2) := by
    rw [hw4]
    have hb : C.b ≠ 0 := P.hb.ne'
    simp only [Pt_0, Pt_4, Pt_6, NoCell24.V3.det, NoCell24.V3.sub]
    field_simp [hb]; ring
  rw [e02] at h02
  rw [e26] at h26
  rw [e60] at h60
  have r5 : 0 < w.c0 + w.c1 - omega5 x * w.c2 := (mul_pos_iff_of_pos_left P.hf).1 h02
  have r3 : 0 < -omega3 x * w.c0 + w.c1 + w.c2 := (mul_pos_iff_of_pos_left P.hp0).1 h26
  have r4 : 0 < w.c0 - omega4 x * w.c1 + w.c2 := (mul_pos_iff_of_pos_left P.hb).1 h60
  obtain ⟨hω3, hω4, hω5, hΔ⟩ := hC
  have h45 : 1 < omega4 x * omega5 x := omega_prod_gt_one hω4 hω5 hω3 (by
    have : Delta24 x = omega4 x * omega5 x * omega3 x - omega4 x - omega5 x - omega3 x - 2 := by
      unfold Delta24; ring
    linarith)
  have l1 : 0 < 1 + omega4 x := by linarith
  have l2 : 0 < omega4 x * omega5 x - 1 := by linarith
  have l3 : 0 < 1 + omega5 x := by linarith
  have hcomb : (1 + omega4 x) * (w.c0 + w.c1 - omega5 x * w.c2) +
      (omega4 x * omega5 x - 1) * (-omega3 x * w.c0 + w.c1 + w.c2) +
      (1 + omega5 x) * (w.c0 - omega4 x * w.c1 + w.c2) =
      -Delta24 x * w.c0 := by
    unfold Delta24; ring
  have hpos : 0 < -Delta24 x * w.c0 := by
    rw [← hcomb]
    exact add_pos (add_pos (mul_pos l1 r5) (mul_pos l2 r3)) (mul_pos l3 r4)
  have hnonpos : -Delta24 x * w.c0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hΔ) hw0.le
  linarith

/-! ### Piece (2): the four non-edge identities -/

lemma no_edge_03 {C : Cfg} (hs : 0 < C.s) (ht : 0 < C.t) {σ : ℝ} {w : NoCell24.V3}
    (h4 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 4) (Pt C 0)) w)
    (h5 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w) : False := by
  have hid : C.s * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 4) (Pt C 0)) w +
      C.t * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w = 0 := by
    simp only [Pt_0, Pt_3, Pt_4, Pt_5, NoCell24.V3.det, NoCell24.V3.sub, Cfg.p, Cfg.q, Cfg.r]
    ring
  have hsum : 0 < σ * (C.s * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 4) (Pt C 0)) w +
      C.t * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w) := by
    have : σ * (C.s * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 4) (Pt C 0)) w +
        C.t * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w) =
        C.s * (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 4) (Pt C 0)) w) +
        C.t * (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w) := by ring
    rw [this]
    exact add_pos (mul_pos hs h4) (mul_pos ht h5)
  rw [hid, mul_zero] at hsum
  exact lt_irrefl 0 hsum

lemma no_edge_45 {C : Cfg} (hst : 1 < C.s + C.t) {w : NoCell24.V3} {σ : ℝ}
    (h0 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 0) (Pt C 4)) w)
    (h3 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w) : False := by
  have hid : (C.s + C.t - 1) * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 0) (Pt C 4)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w = 0 := by
    simp only [Pt_0, Pt_3, Pt_4, Pt_5, NoCell24.V3.det, NoCell24.V3.sub, Cfg.p, Cfg.q, Cfg.r]
    ring
  have hsum : 0 < σ * ((C.s + C.t - 1) *
      NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 0) (Pt C 4)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w) := by
    have : σ * ((C.s + C.t - 1) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 0) (Pt C 4)) w +
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w) =
        (C.s + C.t - 1) * (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 0) (Pt C 4)) w) +
        σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w := by ring
    rw [this]
    exact add_pos (mul_pos (by linarith) h0) h3
  rw [hid, mul_zero] at hsum
  exact lt_irrefl 0 hsum

lemma no_edge_24 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) {σ : ℝ} {w : NoCell24.V3}
    (h0 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 2)) w)
    (h3 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 2)) w)
    (h6 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 2)) w) : False := by
  obtain ⟨_, _, _, ⟨kG, hkG, mG⟩, ⟨kE, hkE, mE⟩, _, _, _, ⟨kI, hkI, mI⟩⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  have hgI2 : 0 < -NoCell24.V3.dot (NfI C) (NoCell24.V3.sub (Pt C 2) (Pt C 3)) :=
    gapV_pos F hf hr (k := 8) (i := 3) (v := 2) (by decide) (by decide) hkI mI
  have hgE2 : 0 < -NoCell24.V3.dot (NfE C) (NoCell24.V3.sub (Pt C 2) (Pt C 0)) :=
    gapV_pos F hf hr (k := 4) (i := 0) (v := 2) (by decide) (by decide) hkE mE
  have hgG2 : 0 < -NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 2) (Pt C 0)) :=
    gapV_pos F hf hr (k := 3) (i := 0) (v := 2) (by decide) (by decide) hkG mG
  have hid : (-NoCell24.V3.dot (NfI C) (NoCell24.V3.sub (Pt C 2) (Pt C 3))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 0) (Pt C 2)) w +
      (-NoCell24.V3.dot (NfE C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w +
      C.t * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 6) (Pt C 2)) w = 0 := by
    simp only [NfI, NfE, NfG, Nf, Pt_0, Pt_2, Pt_3, Pt_4, Pt_5, Pt_6, NoCell24.V3.det, NoCell24.V3.dot, NoCell24.V3.cross,
      NoCell24.V3.sub, NoCell24.V3.smul, Cfg.p, Cfg.q, Cfg.r]
    ring
  have hsum : 0 < σ * ((-NoCell24.V3.dot (NfI C) (NoCell24.V3.sub (Pt C 2) (Pt C 3))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 0) (Pt C 2)) w +
      (-NoCell24.V3.dot (NfE C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w +
      C.t * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 6) (Pt C 2)) w) := by
    have : σ * ((-NoCell24.V3.dot (NfI C) (NoCell24.V3.sub (Pt C 2) (Pt C 3))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 0) (Pt C 2)) w +
        (-NoCell24.V3.dot (NfE C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w +
        C.t * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 6) (Pt C 2)) w) =
        (-NoCell24.V3.dot (NfI C) (NoCell24.V3.sub (Pt C 2) (Pt C 3))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 0) (Pt C 2)) w) +
        (-NoCell24.V3.dot (NfE C) (NoCell24.V3.sub (Pt C 2) (Pt C 0))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w) +
        (C.t * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 2) (Pt C 0)))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 2)) (NoCell24.V3.sub (Pt C 6) (Pt C 2)) w) := by ring
    rw [this]
    exact add_pos (add_pos (mul_pos hgI2 h0) (mul_pos hgE2 h3)) (mul_pos (mul_pos P.ht hgG2) h6)
  rw [hid, mul_zero] at hsum
  exact lt_irrefl 0 hsum

lemma no_edge_56 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) {σ : ℝ} {w : NoCell24.V3}
    (h0 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 5)) w)
    (h2 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 5)) w)
    (h3 : 0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 5)) w) : False := by
  obtain ⟨_, _, ⟨kF, hkF, mF⟩, ⟨kG, hkG, mG⟩, _, _, _, ⟨kD, hkD, mD⟩, _⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  have hgD5 : 0 < -NoCell24.V3.dot (NfD C) (NoCell24.V3.sub (Pt C 5) (Pt C 2)) :=
    gapV_pos F hf hr (k := 7) (i := 2) (v := 5) (by decide) (by decide) hkD mD
  have hgG6 : 0 < -NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 6) (Pt C 0)) :=
    gapV_pos F hf hr (k := 3) (i := 0) (v := 6) (by decide) (by decide) hkG mG
  have hgF6 : 0 < -NoCell24.V3.dot (NfF C) (NoCell24.V3.sub (Pt C 6) (Pt C 0)) :=
    gapV_pos F hf hr (k := 2) (i := 0) (v := 6) (by decide) (by decide) hkF mF
  have hid : (-NoCell24.V3.dot (NfD C) (NoCell24.V3.sub (Pt C 5) (Pt C 2))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 0) (Pt C 5)) w +
      C.s * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 2) (Pt C 5)) w +
      (-NoCell24.V3.dot (NfF C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 3) (Pt C 5)) w = 0 := by
    simp only [NfD, NfG, NfF, Nf, Pt_0, Pt_2, Pt_3, Pt_4, Pt_5, Pt_6, NoCell24.V3.det, NoCell24.V3.dot, NoCell24.V3.cross,
      NoCell24.V3.sub, NoCell24.V3.smul, Cfg.p, Cfg.q, Cfg.r]
    ring
  have hsum : 0 < σ * ((-NoCell24.V3.dot (NfD C) (NoCell24.V3.sub (Pt C 5) (Pt C 2))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 0) (Pt C 5)) w +
      C.s * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 2) (Pt C 5)) w +
      (-NoCell24.V3.dot (NfF C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 3) (Pt C 5)) w) := by
    have : σ * ((-NoCell24.V3.dot (NfD C) (NoCell24.V3.sub (Pt C 5) (Pt C 2))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 0) (Pt C 5)) w +
        C.s * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 2) (Pt C 5)) w +
        (-NoCell24.V3.dot (NfF C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
          NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 3) (Pt C 5)) w) =
        (-NoCell24.V3.dot (NfD C) (NoCell24.V3.sub (Pt C 5) (Pt C 2))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 0) (Pt C 5)) w) +
        (C.s * (-NoCell24.V3.dot (NfG C) (NoCell24.V3.sub (Pt C 6) (Pt C 0)))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 2) (Pt C 5)) w) +
        (-NoCell24.V3.dot (NfF C) (NoCell24.V3.sub (Pt C 6) (Pt C 0))) *
          (σ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 5)) (NoCell24.V3.sub (Pt C 3) (Pt C 5)) w) := by ring
    rw [this]
    exact add_pos (add_pos (mul_pos hgD5 h0) (mul_pos (mul_pos P.hs hgG6) h2)) (mul_pos hgF6 h3)
  rw [hid, mul_zero] at hsum
  exact lt_irrefl 0 hsum

/-! ### Piece (3): facet-rim cells → `FacetCellF F` -/

lemma det_sum3_eq {C : Cfg} (a b c v : Fin 7) (w : NoCell24.V3) :
    NoCell24.V3.det (NoCell24.V3.sub (Pt C b) (Pt C a)) (NoCell24.V3.sub (Pt C v) (Pt C a)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C c) (Pt C b)) (NoCell24.V3.sub (Pt C v) (Pt C b)) w +
      NoCell24.V3.det (NoCell24.V3.sub (Pt C a) (Pt C c)) (NoCell24.V3.sub (Pt C v) (Pt C c)) w =
      NoCell24.V3.det (NoCell24.V3.sub (Pt C b) (Pt C a)) (NoCell24.V3.sub (Pt C c) (Pt C a)) w := by
  simp only [NoCell24.V3.det, NoCell24.V3.sub]; ring

lemma dot_smul_eq (κ : ℝ) (N w : NoCell24.V3) :
    NoCell24.V3.dot (NoCell24.V3.smul κ N) w = κ * NoCell24.V3.dot N w := by
  simp only [NoCell24.V3.dot, NoCell24.V3.smul]; ring

lemma facetCell_of_rim_F {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) {w : NoCell24.V3} (hw2 : 0 < w.c2)
    (h02_6 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 0))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 0)) w)
    (h25_3 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 2)) w)
    (h25_6 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 2)) w)
    (h50_4 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 5)) w)
    (h50_6 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 5)) w) : FacetCellF F := by
  obtain ⟨⟨kA, hkA, mA⟩, _, ⟨kF, hkF, mF⟩, ⟨kG, hkG, mG⟩, _, _, ⟨kH, hkH, mH⟩, _, _⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  have hF : 0 < NoCell24.V3.dot (NfF C) w := by
    have hs := det_sum3_eq (C := C) 0 2 5 6 w
    have eF : NoCell24.V3.dot (NfF C) w =
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w := by
      simp only [NfF, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hA : NoCell24.V3.dot (NfA C) w < 0 := by
    have eA : NoCell24.V3.dot (NfA C) w = -w.c2 := by
      simp only [NfA, Nf, Pt_0, Pt_1, Pt_2, NoCell24.V3.dot, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hH : NoCell24.V3.dot (NfH C) w < 0 := by
    have eH : NoCell24.V3.dot (NfH C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w := by
      simp only [NfH, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hG : NoCell24.V3.dot (NfG C) w < 0 := by
    have eG : NoCell24.V3.dot (NfG C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 0) (Pt C 5)) (NoCell24.V3.sub (Pt C 4) (Pt C 5)) w := by
      simp only [NfG, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  refine facetCell_of_w F 2 w ?_ (fun m hm => ?_)
  · rw [mF, dot_smul_eq]; exact mul_pos hkF hF
  · have hm' : m = 0 ∨ m = 6 ∨ m = 3 := by simpa [nb] using hm
    rcases hm' with rfl | rfl | rfl
    · rw [mA, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkA hA
    · rw [mH, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkH hH
    · rw [mG, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkG hG

lemma facetCell_of_rim_E {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) {w : NoCell24.V3} (hw1 : 0 < w.c1)
    (h04_5 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 0))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 0)) w)
    (h04_2 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 0))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 0)) w)
    (h46_3 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 4))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 4)) w)
    (h46_2 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 4))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 4)) w)
    (h60_2 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 6))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 6)) w) : FacetCellF F := by
  obtain ⟨_, ⟨kB, hkB, mB⟩, _, ⟨kG, hkG, mG⟩, ⟨kE, hkE, mE⟩, _, _, _, ⟨kI, hkI, mI⟩⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  have hE : 0 < NoCell24.V3.dot (NfE C) w := by
    have hs := det_sum3_eq (C := C) 0 4 6 2 w
    have eE : NoCell24.V3.dot (NfE C) w =
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 0)) (NoCell24.V3.sub (Pt C 6) (Pt C 0)) w := by
      simp only [NfE, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hB : NoCell24.V3.dot (NfB C) w < 0 := by
    have eB : NoCell24.V3.dot (NfB C) w = -w.c1 := by
      simp only [NfB, Nf, Pt_0, Pt_1, Pt_6, NoCell24.V3.dot, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hG : NoCell24.V3.dot (NfG C) w < 0 := by
    have eG : NoCell24.V3.dot (NfG C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 0)) (NoCell24.V3.sub (Pt C 5) (Pt C 0)) w := by
      simp only [NfG, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hI : NoCell24.V3.dot (NfI C) w < 0 := by
    have eI : NoCell24.V3.dot (NfI C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 4)) (NoCell24.V3.sub (Pt C 3) (Pt C 4)) w := by
      simp only [NfI, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  refine facetCell_of_w F 4 w ?_ (fun m hm => ?_)
  · rw [mE, dot_smul_eq]; exact mul_pos hkE hE
  · have hm' : m = 3 ∨ m = 8 ∨ m = 1 := by simpa [nb] using hm
    rcases hm' with rfl | rfl | rfl
    · rw [mG, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkG hG
    · rw [mI, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkI hI
    · rw [mB, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkB hB

lemma facetCell_of_rim_H {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hst : 1 < (cfgOf x s t).s + (cfgOf x s t).t) (hr : Rel3 x s t) (P : Pos (cfgOf x s t))
    {τ : ℝ} {w : NoCell24.V3}
    (h23_6 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 2)) w)
    (h35_4 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 3)) w)
    (h35_6 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 3)) w)
    (h52_0 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 5)) w)
    (h52_6 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 5))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 5)) w) : FacetCellF F := by
  obtain ⟨_, _, ⟨kF, hkF, mF⟩, ⟨kG, hkG, mG⟩, _, _, ⟨kH, hkH, mH⟩, ⟨kD, hkD, mD⟩, _⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  let u := NoCell24.V3.smul τ w
  have hH : 0 < NoCell24.V3.dot (NfH C) u := by
    have hs := det_sum3_eq (C := C) 2 3 5 6 w
    have eH : NoCell24.V3.dot (NfH C) u =
        τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 2)) (NoCell24.V3.sub (Pt C 5) (Pt C 2)) w := by
      simp only [u, NfH, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    rw [eH, ← hs]
    nlinarith
  have hD : NoCell24.V3.dot (NfD C) u < 0 := by
    have eD : NoCell24.V3.dot (NfD C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 2)) (NoCell24.V3.sub (Pt C 6) (Pt C 2)) w) := by
      simp only [u, NfD, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hG : NoCell24.V3.dot (NfG C) u < 0 := by
    have eG : (C.s + C.t - 1) * NoCell24.V3.dot (NfG C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 5) (Pt C 3)) (NoCell24.V3.sub (Pt C 4) (Pt C 3)) w) := by
      simp only [u, NfG, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul,
        Pt_0, Pt_3, Pt_4, Pt_5, Cfg.p, Cfg.q, Cfg.r]
      ring
    nlinarith
  have hF : NoCell24.V3.dot (NfF C) u < 0 := by
    have eF : NoCell24.V3.dot (NfF C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 5)) (NoCell24.V3.sub (Pt C 0) (Pt C 5)) w) := by
      simp only [u, NfF, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  refine facetCell_of_w F 6 u ?_ (fun m hm => ?_)
  · rw [mH, dot_smul_eq]; exact mul_pos hkH hH
  · have hm' : m = 7 ∨ m = 3 ∨ m = 2 := by simpa [nb] using hm
    rcases hm' with rfl | rfl | rfl
    · rw [mD, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkD hD
    · rw [mG, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkG hG
    · rw [mF, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkF hF

lemma facetCell_of_rim_D {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hr : Rel3 x s t) (P : Pos (cfgOf x s t)) {w : NoCell24.V3} (hw0 : 0 < w.c0)
    (h26_4 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 2)) w)
    (h63_4 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 6))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 6)) w)
    (h32_4 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 3)) w)
    (h32_5 : 0 < NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 3)) w) : FacetCellF F := by
  obtain ⟨_, _, _, _, _, ⟨kC, hkC, mC⟩, ⟨kH, hkH, mH⟩, ⟨kD, hkD, mD⟩, ⟨kI, hkI, mI⟩⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  have hD : 0 < NoCell24.V3.dot (NfD C) w := by
    have hs := det_sum3_eq (C := C) 2 6 3 4 w
    have eD : NoCell24.V3.dot (NfD C) w =
        NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 2)) (NoCell24.V3.sub (Pt C 3) (Pt C 2)) w := by
      simp only [NfD, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hC : NoCell24.V3.dot (NfC C) w < 0 := by
    have eC : NoCell24.V3.dot (NfC C) w = -w.c0 := by
      simp only [NfC, Nf, Pt_1, Pt_2, Pt_6, NoCell24.V3.dot, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hH : NoCell24.V3.dot (NfH C) w < 0 := by
    have eH : NoCell24.V3.dot (NfH C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 2) (Pt C 3)) (NoCell24.V3.sub (Pt C 5) (Pt C 3)) w := by
      simp only [NfH, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hI : NoCell24.V3.dot (NfI C) w < 0 := by
    have eI : NoCell24.V3.dot (NfI C) w =
        -NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 6)) (NoCell24.V3.sub (Pt C 4) (Pt C 6)) w := by
      simp only [NfI, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  refine facetCell_of_w F 7 w ?_ (fun m hm => ?_)
  · rw [mD, dot_smul_eq]; exact mul_pos hkD hD
  · have hm' : m = 6 ∨ m = 8 ∨ m = 5 := by simpa [nb] using hm
    rcases hm' with rfl | rfl | rfl
    · rw [mH, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkH hH
    · rw [mI, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkI hI
    · rw [mC, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkC hC

lemma facetCell_of_rim_I {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf : FrameVals x)
    {s t : ℝ} (hst : 1 < (cfgOf x s t).s + (cfgOf x s t).t) (hr : Rel3 x s t) (P : Pos (cfgOf x s t))
    {τ : ℝ} {w : NoCell24.V3}
    (h36_0 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 3)) w)
    (h36_2 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 3))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 3)) w)
    (h64_0 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 4) (Pt (cfgOf x s t) 6))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 6)) w)
    (h43_0 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 4))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 4)) w)
    (h43_5 : 0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 3) (Pt (cfgOf x s t) 4))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 5) (Pt (cfgOf x s t) 4)) w) : FacetCellF F := by
  obtain ⟨_, _, _, ⟨kG, hkG, mG⟩, ⟨kE, hkE, mE⟩, _, _, ⟨kD, hkD, mD⟩, ⟨kI, hkI, mI⟩⟩ :=
    normals F hf hr P
  set C := cfgOf x s t
  let u := NoCell24.V3.smul τ w
  have hI : 0 < NoCell24.V3.dot (NfI C) u := by
    have hs := det_sum3_eq (C := C) 3 6 4 0 w
    have eI : NoCell24.V3.dot (NfI C) u =
        τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 3)) (NoCell24.V3.sub (Pt C 4) (Pt C 3)) w := by
      simp only [u, NfI, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    rw [eI, ← hs]
    nlinarith
  have hG : NoCell24.V3.dot (NfG C) u < 0 := by
    have eG : (C.s + C.t - 1) * NoCell24.V3.dot (NfG C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 3) (Pt C 4)) (NoCell24.V3.sub (Pt C 5) (Pt C 4)) w) := by
      simp only [u, NfG, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul,
        Pt_0, Pt_3, Pt_4, Pt_5, Cfg.p, Cfg.q, Cfg.r]
      ring
    nlinarith
  have hE : NoCell24.V3.dot (NfE C) u < 0 := by
    have eE : NoCell24.V3.dot (NfE C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 4) (Pt C 6)) (NoCell24.V3.sub (Pt C 0) (Pt C 6)) w) := by
      simp only [u, NfE, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  have hD : NoCell24.V3.dot (NfD C) u < 0 := by
    have eD : NoCell24.V3.dot (NfD C) u =
        -(τ * NoCell24.V3.det (NoCell24.V3.sub (Pt C 6) (Pt C 3)) (NoCell24.V3.sub (Pt C 2) (Pt C 3)) w) := by
      simp only [u, NfD, Nf, NoCell24.V3.dot, NoCell24.V3.det, NoCell24.V3.cross, NoCell24.V3.sub, NoCell24.V3.smul]; ring
    linarith
  refine facetCell_of_w F 8 u ?_ (fun m hm => ?_)
  · rw [mI, dot_smul_eq]; exact mul_pos hkI hI
  · have hm' : m = 3 ∨ m = 4 ∨ m = 7 := by simpa [nb] using hm
    rcases hm' with rfl | rfl | rfl
    · rw [mG, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkG hG
    · rw [mE, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkE hE
    · rw [mD, dot_smul_eq]; exact mul_neg_of_pos_of_neg hkD hD

/-! ### Finite classification of 3-rims -/

lemma rim_classify (a b c : Fin 7) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hc1 : c ≠ 1) :
    ((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (b = 0 ∧ c = 3) ∨ (b = 3 ∧ c = 0) ∨
      (c = 0 ∧ a = 3) ∨ (c = 3 ∧ a = 0)) ∨
    ((a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (b = 4 ∧ c = 5) ∨ (b = 5 ∧ c = 4) ∨
      (c = 4 ∧ a = 5) ∨ (c = 5 ∧ a = 4)) ∨
    ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) ∨ (b = 2 ∧ c = 4) ∨ (b = 4 ∧ c = 2) ∨
      (c = 2 ∧ a = 4) ∨ (c = 4 ∧ a = 2)) ∨
    ((a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 5) ∨ (b = 5 ∧ c = 6) ∨ (b = 6 ∧ c = 5) ∨
      (c = 5 ∧ a = 6) ∨ (c = 6 ∧ a = 5)) ∨
    ((a, b, c) = (0, 2, 6) ∨ (a, b, c) = (2, 6, 0) ∨ (a, b, c) = (6, 0, 2) ∨
     (a, b, c) = (0, 6, 2) ∨ (a, b, c) = (6, 2, 0) ∨ (a, b, c) = (2, 0, 6)) ∨
    ((a, b, c) = (0, 2, 5) ∨ (a, b, c) = (2, 5, 0) ∨ (a, b, c) = (5, 0, 2) ∨
     (a, b, c) = (0, 5, 2) ∨ (a, b, c) = (5, 2, 0) ∨ (a, b, c) = (2, 0, 5)) ∨
    ((a, b, c) = (0, 4, 6) ∨ (a, b, c) = (4, 6, 0) ∨ (a, b, c) = (6, 0, 4) ∨
     (a, b, c) = (0, 6, 4) ∨ (a, b, c) = (6, 4, 0) ∨ (a, b, c) = (4, 0, 6)) ∨
    ((a, b, c) = (2, 3, 5) ∨ (a, b, c) = (3, 5, 2) ∨ (a, b, c) = (5, 2, 3) ∨
     (a, b, c) = (2, 5, 3) ∨ (a, b, c) = (5, 3, 2) ∨ (a, b, c) = (3, 2, 5)) ∨
    ((a, b, c) = (2, 6, 3) ∨ (a, b, c) = (6, 3, 2) ∨ (a, b, c) = (3, 2, 6) ∨
     (a, b, c) = (2, 3, 6) ∨ (a, b, c) = (3, 6, 2) ∨ (a, b, c) = (6, 2, 3)) ∨
    ((a, b, c) = (3, 6, 4) ∨ (a, b, c) = (6, 4, 3) ∨ (a, b, c) = (4, 3, 6) ∨
     (a, b, c) = (3, 4, 6) ∨ (a, b, c) = (4, 6, 3) ∨ (a, b, c) = (6, 3, 4)) := by
  rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩; rcases c with ⟨c, hc⟩
  simp only [Fin.ext_iff, Prod.mk.injEq] at *
  norm_num at *
  interval_cases a <;> (try exact absurd rfl ha1) <;>
    interval_cases b <;> (try exact absurd rfl hb1) <;> (try exact absurd rfl hab) <;>
    interval_cases c <;> (try exact absurd rfl hc1) <;> (try exact absurd rfl hac) <;> (try exact absurd rfl hbc) <;>
    simp

/-! ### Main theorem `not_T024_of_cbar` -/

/-- On `S0xFac`, `CbarIn x` and `¬ FacetCellF F` imply `¬ T024 x`. -/
theorem not_T024_of_cbar {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hC : CbarIn x) (hno : ¬ FacetCellF F) : ¬ T024 x := by
  rintro ⟨r, c, hr_inj, hr1, hc, hcell⟩
  obtain ⟨s, t, hs, ht, hst, hx3⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have H := facts_of_fac F hs ht hx3
  have hf := frameVals_of_fac F
  have hE := frameE_det_ne_of_fac F
  have hcoords := coords_of_facts H
  simp only [frameY_eq_obl hE] at hcoords
  simp at hcoords
  have hrel : Rel3 x s t := ⟨hcoords.1, hcoords.2.1, hcoords.2.2⟩
  have P := pos_of_facts H
  have hC_eq : cfgOf x s t = cfgY (frameY x 1 0 2 6) s t := by
    simp [cfgOf, cfgY, frameY_eq_obl hE]
  have P' : Pos (cfgOf x s t) := by rw [hC_eq]; exact P
  let w : NoCell24.V3 := ⟨c 0, c 1, c 2⟩
  have hw0 : 0 < w.c0 := hc 0
  have hw1 : 0 < w.c1 := hc 1
  have hw2 : 0 < w.c2 := hc 2
  have hu : (∑ a : Fin 3, c a • (co (x (nbr a)) - co (x 1))) =
      (frameE x 1 0 2 6) *ᵥ ![c 0, c 1, c 2] := by
    have hmul : ∀ u : Fin 7, co (x u) - co (x 1) = (frameE x 1 0 2 6) *ᵥ (frameY x 1 0 2 6 u) := by
      intro u
      have hu' := congrArg WithLp.ofLp (frame_eq (x := x) 1 0 2 6 hE u)
      simp only [WithLp.ofLp_add, Minimality.RimCell.emb] at hu'
      change (x u).ofLp - (x 1).ofLp = _
      rw [hu']; abel
    have hd24 : det24 x ≠ 0 := by
      intro h; apply hE
      simp only [frameE, det24, vol3, Matrix.det_fin_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue] at h ⊢
      linarith
    have h0 : frameY x 1 0 2 6 0 = ![1, 0, 0] := by
      simp [frameY_eq_obl hE, oblX0, oblX2, oblX6, vol3]
      exact ⟨div_self hd24, Or.inl (by ring), Or.inl (by ring)⟩
    have h2 : frameY x 1 0 2 6 2 = ![0, 1, 0] := by
      simp [frameY_eq_obl hE, oblX0, oblX2, oblX6, vol3]
      exact ⟨Or.inl (by ring), div_self hd24, Or.inl (by ring)⟩
    have h6 : frameY x 1 0 2 6 6 = ![0, 0, 1] := by
      simp [frameY_eq_obl hE, oblX0, oblX2, oblX6, vol3]
      exact ⟨Or.inl (by ring), Or.inl (by ring), div_self hd24⟩
    rw [Fin.sum_univ_three]
    simp only [nbr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmul,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    congr 1
    rw [h0, h2, h6]
    ext i; fin_cases i <;> simp
  let σ : ℝ := if 0 < (frameE x 1 0 2 6).det then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hdet_pos : ∀ (i : ZMod 3) (k : Fin 7), k ≠ 1 → k ≠ r i → k ≠ r (i + 1) →
      0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) (r (i + 1))) (Pt (cfgOf x s t) (r i)))
        (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) (r i))) w := by
    intro i k hk1 hki hki1
    have hmem : co (x k) ∈ Opts x := co_mem_Opts hk1
    have hne1 : co (x k) ≠ co (x (r i)) := fun h => hki (x_injective F h)
    have hne2 : co (x k) ≠ co (x (r (i + 1))) := fun h => hki1 (x_injective F h)
    have hpos := hcell i (co (x k)) hmem hne1 hne2
    rw [hu, det_frame_eq F hrel, ← hC_eq] at hpos
    dsimp [σ]
    split_ifs with hEp
    · rw [one_mul]; exact (mul_pos_iff_of_pos_left hEp).1 hpos
    · have hEn : (frameE x 1 0 2 6).det < 0 := lt_of_le_of_ne (not_lt.1 hEp) hE
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos
      change 0 < (frameE x 1 0 2 6).det * NoCell24.V3.det
        (NoCell24.V3.sub (Pt (cfgOf x s t) (r (i + 1))) (Pt (cfgOf x s t) (r i)))
        (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) (r i))) w at hpos
      by_contra hneg
      push Not at hneg
      nlinarith
  have hedge : ∀ (a b k : Fin 7),
      ((r 0 = a ∧ r 1 = b) ∨ (r 1 = a ∧ r 2 = b) ∨ (r 2 = a ∧ r 0 = b)) →
      k ≠ 1 → k ≠ a → k ≠ b →
      0 < σ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) b) (Pt (cfgOf x s t) a))
        (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) a)) w := by
    intro a b k hab hk1 hka hkb
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hdet_pos 0 k hk1 hka hkb
    · exact hdet_pos 1 k hk1 hka hkb
    · exact hdet_pos 2 k hk1 hka hkb
  have hneg_det : ∀ (a b v : NoCell24.V3), NoCell24.V3.det (NoCell24.V3.sub a b) (NoCell24.V3.sub v b) w =
      -NoCell24.V3.det (NoCell24.V3.sub b a) (NoCell24.V3.sub v a) w := by
    intro a b v; simp only [NoCell24.V3.det, NoCell24.V3.sub]; ring
  have hcl := rim_classify (r 0) (r 1) (r 2)
    (fun h => absurd (hr_inj h) (by decide))
    (fun h => absurd (hr_inj h) (by decide))
    (fun h => absurd (hr_inj h) (by decide))
    (hr1 0) (hr1 1) (hr1 2)
  have hrev_edge : ∀ (a b k : Fin 7),
      ((r 0 = a ∧ r 1 = b) ∨ (r 1 = a ∧ r 2 = b) ∨ (r 2 = a ∧ r 0 = b)) →
      k ≠ 1 → k ≠ a → k ≠ b →
      0 < (-σ) * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) a) (Pt (cfgOf x s t) b))
        (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) b)) w := by
    intro a b k hab hk1 hka hkb
    have := hedge a b k hab hk1 hka hkb
    rw [hneg_det] at this
    linarith
  have hedge_sym : ∀ (a b : Fin 7),
      ((r 0 = a ∧ r 1 = b) ∨ (r 0 = b ∧ r 1 = a) ∨ (r 1 = a ∧ r 2 = b) ∨ (r 1 = b ∧ r 2 = a) ∨
       (r 2 = a ∧ r 0 = b) ∨ (r 2 = b ∧ r 0 = a)) →
      ∃ τ : ℝ, ∀ k : Fin 7, k ≠ 1 → k ≠ a → k ≠ b →
        0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) b) (Pt (cfgOf x s t) a))
          (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) a)) w := by
    intro a b hab
    rcases hab with h | h | h | h | h | h
    · exact ⟨σ, fun k hk1 hka hkb => hedge a b k (Or.inl h) hk1 hka hkb⟩
    · exact ⟨-σ, fun k hk1 hka hkb => hrev_edge b a k (Or.inl h) hk1 hkb hka⟩
    · exact ⟨σ, fun k hk1 hka hkb => hedge a b k (Or.inr (Or.inl h)) hk1 hka hkb⟩
    · exact ⟨-σ, fun k hk1 hka hkb => hrev_edge b a k (Or.inr (Or.inl h)) hk1 hkb hka⟩
    · exact ⟨σ, fun k hk1 hka hkb => hedge a b k (Or.inr (Or.inr h)) hk1 hka hkb⟩
    · exact ⟨-σ, fun k hk1 hka hkb => hrev_edge b a k (Or.inr (Or.inr h)) hk1 hkb hka⟩
  have hrim6 : ∀ (a b c : Fin 7),
      ((r 0, r 1, r 2) = (a, b, c) ∨ (r 0, r 1, r 2) = (b, c, a) ∨ (r 0, r 1, r 2) = (c, a, b) ∨
       (r 0, r 1, r 2) = (a, c, b) ∨ (r 0, r 1, r 2) = (c, b, a) ∨ (r 0, r 1, r 2) = (b, a, c)) →
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧
        (∀ k : Fin 7, k ≠ 1 → k ≠ a → k ≠ b → k ≠ c →
          0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) b) (Pt (cfgOf x s t) a))
            (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) a)) w ∧
          0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) c) (Pt (cfgOf x s t) b))
            (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) b)) w ∧
          0 < τ * NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) a) (Pt (cfgOf x s t) c))
            (NoCell24.V3.sub (Pt (cfgOf x s t) k) (Pt (cfgOf x s t) c)) w) := by
    intro a b c h
    rcases h with h | h | h | h | h | h <;>
      (simp only [Prod.mk.injEq] at h; obtain ⟨h0, h1, h2⟩ := h)
    · exact ⟨σ, hσ, fun k hk1 hka hkb hkc =>
        ⟨hedge a b k (Or.inl ⟨h0, h1⟩) hk1 hka hkb,
         hedge b c k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hkb hkc,
         hedge c a k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hkc hka⟩⟩
    · exact ⟨σ, hσ, fun k hk1 hka hkb hkc =>
        ⟨hedge a b k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hka hkb,
         hedge b c k (Or.inl ⟨h0, h1⟩) hk1 hkb hkc,
         hedge c a k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hkc hka⟩⟩
    · exact ⟨σ, hσ, fun k hk1 hka hkb hkc =>
        ⟨hedge a b k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hka hkb,
         hedge b c k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hkb hkc,
         hedge c a k (Or.inl ⟨h0, h1⟩) hk1 hkc hka⟩⟩
    · exact ⟨-σ, hσ.elim (fun hs => Or.inr (by linarith)) (fun hs => Or.inl (by linarith)),
        fun k hk1 hka hkb hkc =>
        ⟨hrev_edge b a k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hkb hka,
         hrev_edge c b k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hkc hkb,
         hrev_edge a c k (Or.inl ⟨h0, h1⟩) hk1 hka hkc⟩⟩
    · exact ⟨-σ, hσ.elim (fun hs => Or.inr (by linarith)) (fun hs => Or.inl (by linarith)),
        fun k hk1 hka hkb hkc =>
        ⟨hrev_edge b a k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hkb hka,
         hrev_edge c b k (Or.inl ⟨h0, h1⟩) hk1 hkc hkb,
         hrev_edge a c k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hka hkc⟩⟩
    · exact ⟨-σ, hσ.elim (fun hs => Or.inr (by linarith)) (fun hs => Or.inl (by linarith)),
        fun k hk1 hka hkb hkc =>
        ⟨hrev_edge b a k (Or.inl ⟨h0, h1⟩) hk1 hkb hka,
         hrev_edge c b k (Or.inr (Or.inr ⟨h2, h0⟩)) hk1 hkc hkb,
         hrev_edge a c k (Or.inr (Or.inl ⟨h1, h2⟩)) hk1 hka hkc⟩⟩
  have h02_6_pos : NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 0))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 0)) w = w.c0 + w.c1 + w.c2 := by
    simp only [Pt_0, Pt_2, Pt_6, NoCell24.V3.det, NoCell24.V3.sub]; ring
  have h60_2_pos : NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 6))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 2) (Pt (cfgOf x s t) 6)) w = w.c0 + w.c1 + w.c2 := by
    simp only [Pt_0, Pt_2, Pt_6, NoCell24.V3.det, NoCell24.V3.sub]; ring
  have h26_0_pos : NoCell24.V3.det (NoCell24.V3.sub (Pt (cfgOf x s t) 6) (Pt (cfgOf x s t) 2))
      (NoCell24.V3.sub (Pt (cfgOf x s t) 0) (Pt (cfgOf x s t) 2)) w = w.c0 + w.c1 + w.c2 := by
    simp only [Pt_0, Pt_2, Pt_6, NoCell24.V3.det, NoCell24.V3.sub]; ring
  rcases hcl with h03 | h45 | h24 | h56 | h026 | hF | hE | hH | hD | hI
  · obtain ⟨τ, hτ⟩ := hedge_sym 0 3 h03
    exact no_edge_03 P'.hs P'.ht (hτ 4 (by decide) (by decide) (by decide))
      (hτ 5 (by decide) (by decide) (by decide))
  · have hst' : 1 < (cfgOf x s t).s + (cfgOf x s t).t := by simp [cfgOf]; exact hst
    obtain ⟨τ, hτ⟩ := hedge_sym 4 5 h45
    exact no_edge_45 hst' (hτ 0 (by decide) (by decide) (by decide))
      (hτ 3 (by decide) (by decide) (by decide))
  · obtain ⟨τ, hτ⟩ := hedge_sym 2 4 h24
    exact no_edge_24 F hf hrel P' (hτ 0 (by decide) (by decide) (by decide))
      (hτ 3 (by decide) (by decide) (by decide)) (hτ 6 (by decide) (by decide) (by decide))
  · obtain ⟨τ, hτ⟩ := hedge_sym 5 6 h56
    exact no_edge_56 F hf hrel P' (hτ 0 (by decide) (by decide) (by decide))
      (hτ 2 (by decide) (by decide) (by decide)) (hτ 3 (by decide) (by decide) (by decide))
  · obtain ⟨τ, hτ1, hτ⟩ := hrim6 0 2 6 h026
    rcases hτ1 with rfl | rfl
    · have h5 := (hτ 5 (by decide) (by decide) (by decide) (by decide)).1
      have h3 := (hτ 3 (by decide) (by decide) (by decide) (by decide)).2.1
      have h4 := (hτ 4 (by decide) (by decide) (by decide) (by decide)).2.2
      rw [hC_eq] at h5 h3 h4
      rw [one_mul] at h5 h3 h4
      exact no_026_fwd F hs ht hx3 hC hw0 h5 h3 h4
    · have h3 := hτ 3 (by decide) (by decide) (by decide) (by decide)
      exact no_026_rev hw0 hw1 hw2 (by linarith [h3.1]) (by linarith [h3.2.1]) (by linarith [h3.2.2])
  · obtain ⟨τ, hτ1, hτ⟩ := hrim6 0 2 5 hF
    rcases hτ1 with rfl | rfl
    · have h6 := hτ 6 (by decide) (by decide) (by decide) (by decide)
      have h3 := hτ 3 (by decide) (by decide) (by decide) (by decide)
      have h4 := hτ 4 (by decide) (by decide) (by decide) (by decide)
      simp only [one_mul] at h6 h3 h4
      exact hno (facetCell_of_rim_F F hf hrel P' hw2 h6.1 h3.2.1 h6.2.1 h4.2.2 h6.2.2)
    · have h6 := (hτ 6 (by decide) (by decide) (by decide) (by decide)).1
      rw [h02_6_pos] at h6
      linarith
  · obtain ⟨τ, hτ1, hτ⟩ := hrim6 0 4 6 hE
    rcases hτ1 with rfl | rfl
    · have h2 := hτ 2 (by decide) (by decide) (by decide) (by decide)
      have h5 := hτ 5 (by decide) (by decide) (by decide) (by decide)
      have h3 := hτ 3 (by decide) (by decide) (by decide) (by decide)
      simp only [one_mul] at h2 h5 h3
      exact hno (facetCell_of_rim_E F hf hrel P' hw1 h5.1 h2.1 h3.2.1 h2.2.1 h2.2.2)
    · have h2 := (hτ 2 (by decide) (by decide) (by decide) (by decide)).2.2
      rw [h60_2_pos] at h2
      linarith
  · obtain ⟨τ, _, hτ⟩ := hrim6 2 3 5 hH
    have h6 := hτ 6 (by decide) (by decide) (by decide) (by decide)
    have h4 := hτ 4 (by decide) (by decide) (by decide) (by decide)
    have h0 := hτ 0 (by decide) (by decide) (by decide) (by decide)
    exact hno (facetCell_of_rim_H F hf hst hrel P' h6.1 h4.2.1 h6.2.1 h0.2.2 h6.2.2)
  · obtain ⟨τ, hτ1, hτ⟩ := hrim6 2 6 3 hD
    rcases hτ1 with rfl | rfl
    · have h4 := hτ 4 (by decide) (by decide) (by decide) (by decide)
      have h5 := hτ 5 (by decide) (by decide) (by decide) (by decide)
      simp only [one_mul] at h4 h5
      exact hno (facetCell_of_rim_D F hf hrel P' hw0 h4.1 h4.2.1 h4.2.2 h5.2.2)
    · have h0 := (hτ 0 (by decide) (by decide) (by decide) (by decide)).1
      rw [h26_0_pos] at h0
      linarith
  · obtain ⟨τ, _, hτ⟩ := hrim6 3 6 4 hI
    have h0 := hτ 0 (by decide) (by decide) (by decide) (by decide)
    have h2 := hτ 2 (by decide) (by decide) (by decide) (by decide)
    have h5 := hτ 5 (by decide) (by decide) (by decide) (by decide)
    exact hno (facetCell_of_rim_I F hf hst hrel P' h0.1 h2.1 h0.2.1 h0.2.2 h5.2.2)

/-! ### Satisfiability (`S369`) and negative control (`ex1.lines`) -/

/-- Satisfiability: `S369` point satisfies `CbarIn` (as well as `Pos` and `NoCellIneqs9` in `NoCell24`). -/
example :
    let C : Cfg := ⟨9/4, 1, 9/4, 7/4, 2, 3/2, 7/4, 3/2⟩
    let w3 := (C.q + C.r - 1) / C.p
    let w4 := (C.a + C.c - 1) / C.b
    let w5 := (C.d + C.e - 1) / C.f
    0 < w3 ∧ 0 < w4 ∧ 0 < w5 ∧ 0 ≤ w3 * w4 * w5 - w3 - w4 - w5 - 2 := by
  dsimp only [Cfg.p, Cfg.q, Cfg.r]
  norm_num

/-- Negative control (`ex1.lines`): `¬ CbarIn ex1X` and `T024 ex1X` (via rim `(0, 2, 6)` at `c = (1, 5/2, 9/4)`). -/
noncomputable def ex1X : Fin 7 → ℝ³ :=
  ![!₂[1, 0, 0], !₂[0, 0, 0], !₂[0, 1, 0],
    !₂[908405874093/500000000000, 305026681879/62500000000, 4465526471283/1000000000000],
    !₂[364661/500000, 1595029/1000000, 1145461/500000],
    !₂[581797/500000, 84783/125000, 108631/200000],
    !₂[0, 0, 1]]

lemma ex1_det24 : det24 ex1X = 1 := by
  simp only [det24, vol3, ex1X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    WithLp.ofLp_sub, Pi.sub_apply, Fin.isValue]
  norm_num

theorem ex1_not_cbarIn : ¬ CbarIn ex1X := by
  intro ⟨_, _, _, hΔ⟩
  have hd : det24 ex1X = 1 := ex1_det24
  have hw3 : omega3 ex1X = (305026681879/62500000000 + 4465526471283/1000000000000 - 1) /
      (908405874093/500000000000) := by
    rw [omega3, oblX0, oblX2, oblX6, hd]; simp [vol3, ex1X]
  have hw4 : omega4 ex1X = (364661/500000 + 1145461/500000 - 1) / (1595029/1000000) := by
    rw [omega4, oblX0, oblX2, oblX6, hd]; simp [vol3, ex1X]
  have hw5 : omega5 ex1X = (581797/500000 + 84783/125000 - 1) / (108631/200000) := by
    rw [omega5, oblX0, oblX2, oblX6, hd]; simp [vol3, ex1X]
  rw [Delta24, hw3, hw4, hw5] at hΔ
  norm_num at hΔ

theorem ex1_T024 : T024 ex1X := by
  refine ⟨![0, 2, 6], ![1, 5/2, 9/4], ?_, ?_, ?_, ?_⟩
  · intro a b h
    rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;> simp at h ⊢ <;> rfl
  · intro i
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp
  · intro a; fin_cases a <;> norm_num
  · intro i v hv hvi hvi1
    have hv' : v = co (ex1X 0) ∨ v = co (ex1X 2) ∨ v = co (ex1X 3) ∨
        v = co (ex1X 4) ∨ v = co (ex1X 5) ∨ v = co (ex1X 6) := by
      simp only [Opts, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      fin_cases j
      · exact Or.inl rfl
      · exact absurd rfl hj
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rcases i with ⟨i, hi⟩
    interval_cases i
    · have h1 : (⟨0, hi⟩ + 1 : ZMod 3) = ⟨1, by decide⟩ := rfl
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hvi
        | exact absurd rfl hvi1
        | (simp only [h1, Fin.sum_univ_three, nbr, co, ex1X, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.isValue];
           norm_num)
    · have h1 : (⟨1, hi⟩ + 1 : ZMod 3) = ⟨2, by decide⟩ := rfl
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hvi
        | exact absurd rfl hvi1
        | (simp only [h1, Fin.sum_univ_three, nbr, co, ex1X, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.isValue];
           norm_num)
    · have h1 : (⟨2, hi⟩ + 1 : ZMod 3) = ⟨0, by decide⟩ := rfl
      rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd rfl hvi
        | exact absurd rfl hvi1
        | (simp only [h1, Fin.sum_univ_three, nbr, co, ex1X, Matrix.det_fin_three, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Fin.isValue];
           norm_num)

end Minimality.NoT024
