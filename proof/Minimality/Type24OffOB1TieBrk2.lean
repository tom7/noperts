module

public import Minimality.Type24OffOB1TieBrk

/-!
# Type 24 off-`OB1`: proofs of `tieb_far`, the `TiebLetters` and the `z21` stratum (job TIEBRK2)

nopert229 notes/TIEBRK2-SPEC.md.  On the `R25z` locus (`u0 = x 0 - x 3`, `d = x 4 - x 5`, `N3` pairwise orthogonal)
the oblique frame at `1` gives `tieb_far`; the affine decomposition `tieb_aff` gives the `z2 < z1` letter.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Sym
open Minimality.RimFromSigns Minimality.T24.Q45

namespace Minimality.T24.OSpec

open Minimality.T24.Mer Minimality.T24.Stmt Minimality.T24.Reg Minimality.T24.A19

variable {x : Fin 7 → ℝ³}

/-- The three-term identity of `tieb_far`: `0 = φ (1 - a_v) + b_v (p2 - φ) + c_v (p6 - φ)` at `v ∈ {4, 5}`. -/
theorem tieb_far_id (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (hv : v ∈ s0x_S24 3) :
    0 = F.f 3 (x 1) * (1 - oblX0 x v) + oblX2 x v * (F.f 3 (x 2) - F.f 3 (x 1)) +
      oblX6 x v * (F.f 3 (x 6) - F.f 3 (x 1)) := by
  have e := Minimality.T24.M4.fac_eval F 3 v
  rw [F.zero 3 v hv, F.zero 3 0 (by decide)] at e
  linarith

/-- **`tieb_far`**, from the two off-wall facts `a4 ≥ 1` (`Y > 0`) and `a5 ≥ 1` (`Y < 0`). -/
theorem tieb_far_proof (F : S0xFac 9 s0x_S24 x) (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) : tieb_far F := by
  have T := Minimality.T24.M4.type24OfFac F
  have hphi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hY : ∀ a b : Fin 7, ⟪F.N 3, x a - x b⟫ = F.f 3 (x a) - F.f 3 (x b) := fun a b => F.inner_sub 3 a b
  have e4 := tieb_far_id F 4 (by decide)
  have e5 := tieb_far_id F 5 (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  constructor
  · intro hYp
    rw [hY] at hYp
    by_contra hge
    push Not at hge
    have h6 : F.f 3 (x 1) < F.f 3 (x 6) := by linarith
    nlinarith [mul_nonneg hb4.le (sub_nonneg.2 hge), mul_pos hc4 (sub_pos.2 h6),
      mul_nonneg_of_nonpos_of_nonpos hphi.le (sub_nonpos.2 hA4)]
  · intro hYn
    rw [hY] at hYn
    by_contra hge
    push Not at hge
    have h2 : F.f 3 (x 1) < F.f 3 (x 2) := by linarith
    nlinarith [mul_nonneg hc5.le (sub_nonneg.2 hge), mul_pos hb5 (sub_pos.2 h2),
      mul_nonneg_of_nonpos_of_nonpos hphi.le (sub_nonpos.2 hA5)]

/-! ## Affine coordinates `(X, Z, f3)` on `R25z` -/

/-- `u0 = x 0 - x 3`, `d = x 4 - x 5`, `N3` are pairwise orthogonal on `R25z`. -/
theorem tieb_orth (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ⟪x 0 - x 3, x 4 - x 5⟫ = 0 ∧ ⟪F.N 3, x 0 - x 3⟫ = 0 ∧ ⟪F.N 3, x 4 - x 5⟫ = 0 := by
  have e03 := offz_03 F h4 h5 h25 h26
  refine ⟨?_, ?_, r25z_N3_d F⟩
  · rw [inner_sub_left]; linarith
  · have := r25z_N3_e F
    rw [show x 0 - x 3 = -(x 3 - x 0) by abel, inner_neg_right, this, neg_zero]

/-- **`tieb_aff`**: every facet functional is affine in `(X, Z, f3)`, `X v = ⟪x v, u0⟫`, `Z v = ⟪x v, d⟫`; the `Z`
coefficient has the sign of `⟪N t, d⟫`. -/
theorem tieb_aff (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (t : Fin 9) :
    ∃ al be ga : ℝ, (∀ v w : Fin 7, F.f t (x v) - F.f t (x w) =
        al * (⟪x v, x 0 - x 3⟫ - ⟪x w, x 0 - x 3⟫) + be * (⟪x v, x 4 - x 5⟫ - ⟪x w, x 4 - x 5⟫) +
          ga * (F.f 3 (x v) - F.f 3 (x w))) ∧ be * ⟪x 4 - x 5, x 4 - x 5⟫ = ⟪F.N t, x 4 - x 5⟫ := by
  obtain ⟨hud, hNu, hNd⟩ := tieb_orth F h4 h5 h25 h26
  obtain ⟨hU, hQ, -⟩ := r25zcx_data F h4 h5 h25 h26
  set u := x 0 - x 3 with hu
  set d := x 4 - x 5 with hd
  set L := cross u d with hL
  have g := fun y => r25z_gram u d y
  rw [hud] at g
  have g3 := g (F.N 3)
  have gt := g (F.N t)
  rw [hNu, hNd] at g3
  have hUQ : ⟪u, u⟫ * ⟪d, d⟫ - (0 : ℝ) ^ 2 ≠ 0 := by
    have := mul_pos hU hQ; simpa using this.ne'
  have hκ : ⟪F.N 3, L⟫ ≠ 0 := by
    intro h0
    rw [h0] at g3
    simp only [zero_mul, mul_zero, sub_zero, zero_smul, add_zero] at g3
    exact ViewGen.N_ne_zero F 3 ((smul_eq_zero.mp g3).resolve_left hUQ)
  set U := ⟪u, u⟫
  set Q := ⟪d, d⟫
  set κ := ⟪F.N 3, L⟫
  refine ⟨⟪F.N t, u⟫ / U, ⟪F.N t, d⟫ / Q, ⟪F.N t, L⟫ / κ, ?_, ?_⟩
  · have hdec : F.N t = (⟪F.N t, u⟫ / U) • u + (⟪F.N t, d⟫ / Q) • d + (⟪F.N t, L⟫ / κ) • F.N 3 := by
      have hUQ' : U * Q ≠ 0 := by simpa using hUQ
      refine (smul_right_inj hUQ).mp ?_
      simp only [smul_add, smul_smul]
      have h3' : (U * Q - 0 ^ 2) • F.N 3 = κ • L := by
        rw [g3]; simp [hL]
      have e1 : (U * Q - 0 ^ 2) * (⟪F.N t, u⟫ / U) = ⟪F.N t, u⟫ * Q := by
        field_simp [hU.ne', hQ.ne']; ring
      have e2 : (U * Q - 0 ^ 2) * (⟪F.N t, d⟫ / Q) = ⟪F.N t, d⟫ * U := by
        field_simp [hU.ne', hQ.ne']; ring
      have e3 : ((U * Q - 0 ^ 2) * (⟪F.N t, L⟫ / κ)) • F.N 3 = ⟪F.N t, L⟫ • L := by
        rw [mul_comm, mul_smul, h3', smul_smul]; congr 1; field_simp
      rw [e1, e2, e3, gt]
      simp [hL]
    intro v w
    have := congrArg (fun y => ⟪y, x v - x w⟫) hdec
    simp only [inner_add_left, real_inner_smul_left] at this
    rw [← F.inner_sub t v w, this, F.inner_sub 3 v w]
    simp only [inner_sub_right]
    rw [real_inner_comm u (x v), real_inner_comm u (x w), real_inner_comm d (x v), real_inner_comm d (x w)]
  · field_simp

/-- The `X`-coordinates (`⟪·, u0⟫`) on `R25z`: `X4 = X2 = X6 = X5 =: Xm`, `X3 < Xm < X0`. -/
theorem tieb_X (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ⟪x 4, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ ∧ ⟪x 5, x 0 - x 3⟫ < ⟪x 0, x 0 - x 3⟫ ∧
      ⟪x 3, x 0 - x 3⟫ < ⟪x 5, x 0 - x 3⟫ := by
  have e45 := offz_45u F h4 h5 h25 h26
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨hU, -, -⟩ := r25zcx_data F h4 h5 h25 h26
  have e1 : ⟪x 3 - x 0, x 0 - x 3⟫ = s * ⟪x 4 - x 0, x 0 - x 3⟫ + t * ⟪x 5 - x 0, x 0 - x 3⟫ := by
    rw [hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have e2 : ⟪x 3 - x 0, x 0 - x 3⟫ = -⟪x 0 - x 3, x 0 - x 3⟫ := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_left]
  simp only [inner_sub_left] at e1 e2 hU ⊢
  refine ⟨e45, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- `z2 ≤ z5` along `d` (from `hv2`). -/
theorem tieb_z25 (F : S0xFac 9 s0x_S24 x) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) :
    ⟪x 2, x 4 - x 5⟫ ≤ ⟪x 5, x 4 - x 5⟫ := by
  obtain ⟨s, t, hs, ht, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hu : ⟪x 5 - x 2, x 0 - x 3⟫ = 0 := by rw [inner_sub_left]; linarith
  have hu' : ⟪x 5 - x 2, x 3 - x 0⟫ = 0 := by
    rw [show x 3 - x 0 = -(x 0 - x 3) by abel, inner_neg_right, hu, neg_zero]
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hu'
  have hb : ⟪x 5 - x 2, x 5 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  have e : ⟪x 5 - x 2, x 4 - x 5⟫ = ⟪x 5 - x 2, x 4 - x 0⟫ - ⟪x 5 - x 2, x 5 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have key : 0 ≤ s * ⟪x 5 - x 2, x 4 - x 5⟫ := by rw [e]; nlinarith
  have h0 : 0 ≤ ⟪x 5 - x 2, x 4 - x 5⟫ := by
    by_contra hn; push Not at hn; nlinarith
  rw [inner_sub_left] at h0; linarith

/-- Sign bookkeeping of `tieb_z21` for one of the facets `025`, `235`. -/
theorem tieb_alg_z21 {al be ga p phi p2 z1 z2 z5 : ℝ} (hbe : be < 0) (hp2 : p2 < 0) (hpp : p2 ≤ phi)
    (hz : z2 ≤ z5) (hal : 0 ≤ al * p) (E2 : be * (z2 - z5) + ga * p2 = 0)
    (E3 : al * p + be * (z1 - z5) + ga * phi < 0) : z2 < z1 := by
  have hga : 0 ≤ ga := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hbe.le (sub_nonpos.2 hz), mul_pos_of_neg_of_neg h hp2]
  have h1 : ga * p2 ≤ ga * phi := mul_le_mul_of_nonneg_left hpp hga
  by_contra h; push Not at h
  nlinarith [mul_nonneg_of_nonpos_of_nonpos hbe.le (sub_nonpos.2 h)]

/-- **`z2 < z1`** along `d` for `Y ≥ 0` (given `f3 x2 ≤ f3 x1`, `tieb_far` weak form). -/
theorem tieb_z21 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hp : F.f 3 (x 2) ≤ F.f 3 (x 1)) : ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ := by
  obtain ⟨hXe, hX0, hX3⟩ := tieb_X F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have hz25 := tieb_z25 F h25 hv2
  obtain ⟨hU, hQ, -⟩ := r25zcx_data F h4 h5 h25 h26
  have hp2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have z05 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have z55 : F.f 3 (x 5) = 0 := F.zero 3 5 (by decide)
  have z35 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  obtain ⟨al, be, ga, hf, hbe⟩ := tieb_aff F h4 h5 h25 h26 2
  obtain ⟨al', be', ga', hf', hbe'⟩ := tieb_aff F h4 h5 h25 h26 6
  have hb : be < 0 := by
    have := r25z_d_neg F 2 (by decide) (by decide)
    by_contra h; push Not at h; nlinarith
  have hb' : be' < 0 := by
    have := r25z_d_neg F 6 (by decide) (by decide)
    by_contra h; push Not at h; nlinarith
  have a05 := hf 0 5
  have a25 := hf 2 5
  have a15 := hf 1 5
  have b35 := hf' 3 5
  have b25 := hf' 2 5
  have b15 := hf' 1 5
  rw [F.zero 2 0 (by decide), F.zero 2 5 (by decide), z05, z55] at a05
  rw [F.zero 2 2 (by decide), F.zero 2 5 (by decide), z55] at a25
  rw [F.zero 2 5 (by decide), z55] at a15
  rw [F.zero 6 3 (by decide), F.zero 6 5 (by decide), z35, z55] at b35
  rw [F.zero 6 2 (by decide), F.zero 6 5 (by decide), z55] at b25
  rw [F.zero 6 5 (by decide), z55] at b15
  rw [h25] at a25 b25
  have n1 := F.neg 2 1 (by decide)
  have n1' := F.neg 6 1 (by decide)
  have eZ0 : ⟪x 0, x 4 - x 5⟫ = ⟪x 3, x 4 - x 5⟫ := e03
  have hz : ⟪x 2, x 4 - x 5⟫ ≤ ⟪x 5, x 4 - x 5⟫ := hz25
  have hphi : F.f 3 (x 2) ≤ F.f 3 (x 1) := hp
  rcases le_total 0 (⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) with hpos | hneg
  · -- facet 025: `al > 0`
    have hal : 0 < al := by
      have : al * (⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) = -be * (⟪x 0, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫) := by
        linarith
      have h1 : 0 < -be * (⟪x 0, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫) :=
        mul_pos (by linarith) (by linarith [g543.1])
      by_contra h; push Not at h
      linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.2 hX0.le)]
    exact tieb_alg_z21 (al := al) (be := be) (ga := ga) (p := ⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫)
      hb hp2 hp hz (mul_nonneg hal.le hpos) (by linarith) (by linarith)
  · -- facet 235: `al' < 0`
    have hal : al' < 0 := by
      have : al' * (⟪x 3, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) = -be' * (⟪x 3, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫) := by
        linarith
      have h1 : 0 < -be' * (⟪x 3, x 4 - x 5⟫ - ⟪x 5, x 4 - x 5⟫) :=
        mul_pos (by linarith) (by linarith [g543.1])
      by_contra h; push Not at h
      linarith [mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.2 hX3.le)]
    exact tieb_alg_z21 (al := al') (be := be') (ga := ga') (p := ⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫)
      hb' hp2 hp hz (mul_nonneg_of_nonpos_of_nonpos hal.le hneg) (by linarith) (by linarith)

/-- Weak form: for `Y ≥ 0` and `a4 ≥ 1`, `f3 x2 ≤ f3 x1`. -/
theorem tieb_far_weak (F : S0xFac 9 s0x_S24 x) (hA4 : 1 ≤ oblX0 x 4)
    (hY : F.f 3 (x 2) ≤ F.f 3 (x 6)) : F.f 3 (x 2) ≤ F.f 3 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hphi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have e4 := tieb_far_id F 4 (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  by_contra hge
  push Not at hge
  nlinarith [mul_pos hb4 (sub_pos.2 hge), mul_pos hc4 (sub_pos.2 (hge.trans_le hY)),
    mul_nonneg_of_nonpos_of_nonpos hphi.le (sub_nonpos.2 hA4)]

/-- Strict form at `Y = 0` (`f3 x2 = f3 x6`): `a4 > 1` gives `f3 x2 < f3 x1`. -/
theorem tieb_far_strict0 (F : S0xFac 9 s0x_S24 x) (hA4 : 1 < oblX0 x 4)
    (hY : F.f 3 (x 2) ≤ F.f 3 (x 6)) : F.f 3 (x 2) < F.f 3 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have hphi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have e4 := tieb_far_id F 4 (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  by_contra hge
  push Not at hge
  nlinarith [mul_nonneg hb4.le (sub_nonneg.2 hge), mul_nonneg hc4.le (sub_nonneg.2 (hge.trans hY)),
    mul_pos_of_neg_of_neg hphi (sub_neg.2 hA4)]

/-- The stratum `Y > 0 ∧ z2 = z1` is empty (`tieb_far` and `tieb_z21`). -/
theorem tieb_no_z21 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) :
    ¬ (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫) := by
  rintro ⟨hY, h⟩
  have := tieb_z21 F h4 h5 h25 h26 hv2 ((tieb_far_proof F hA4 hA5).1 hY).le
  exact this.ne h

/-- **The `f7` letter** (`CbarIn`): `f7 x0 < f7 x1`. -/
theorem tieb_f7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) : F.f 7 (x 0) < F.f 7 (x 1) := by
  have T := Minimality.T24.M4.type24OfFac F
  have e := Minimality.T24.M4.fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (by decide)
  have hb := cbar_b3c3 F hC
  have h1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  by_contra h; push Not at h
  nlinarith [mul_nonneg ha3.le (sub_nonneg.2 h), mul_pos_of_neg_of_neg h1 (sub_neg.2 hb)]

/-- **`X1 < X0` at `z1 = z0`** (facet `016`): the letter `X1 ≠ X0`. -/
theorem tieb_X10 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hz : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫) :
    ⟪x 1, x 0 - x 3⟫ < ⟪x 0, x 0 - x 3⟫ := by
  obtain ⟨hXe, hX0, hX3⟩ := tieb_X F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  obtain ⟨al, be, ga, hf, -⟩ := tieb_aff F h4 h5 h25 h26 1
  have a30 := hf 3 0
  have a10 := hf 1 0
  have a60 := hf 6 0
  have a40 := hf 4 0
  have p0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have p3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have p4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have phi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have p6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have n3 : F.f 1 (x 3) < 0 := F.neg 1 3 (by decide)
  have n4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  rw [F.zero 1 0 (by decide), p0] at a30 a10 a60 a40
  rw [F.zero 1 1 (by decide)] at a10
  rw [F.zero 1 6 (by decide)] at a60
  rw [p3] at a30
  rw [p4] at a40
  rw [hz] at a10
  rw [← e46] at a60
  have hX6 : ⟪x 6, x 0 - x 3⟫ = ⟪x 4, x 0 - x 3⟫ := by rw [← h26, h25, hXe]
  rw [hX6] at a60
  rw [e03] at a30
  have hal : 0 < al := by
    by_contra h; push Not at h
    linarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hX3.le.trans hX0.le))]
  have hga : ga < 0 := by
    by_contra h; push Not at h
    linarith [mul_nonpos_of_nonneg_of_nonpos h p6.le]
  by_contra h; push Not at h
  nlinarith [mul_nonneg hal.le (sub_nonneg.2 h), mul_pos_of_neg_of_neg hga phi]

/-- **`X5 < X1` at `z1 = z0`** on the dispatch strata `Y ≥ 0 ∧ N0.d < 0` and `Y < 0 ∧ N1.d > 0`. -/
theorem tieb_X15 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) (hz : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hd : (0 ≤ ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪F.N 0, x 4 - x 5⟫ < 0) ∨
      (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫)) :
    ⟪x 5, x 0 - x 3⟫ < ⟪x 1, x 0 - x 3⟫ := by
  obtain ⟨hXe, hX0, hX3⟩ := tieb_X F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have e46 := offz_46 h4 h5
  have g543 := offz_543 F h4 h5 h25 h26
  have hz25 := tieb_z25 F h25 hv2
  obtain ⟨-, hQ, -⟩ := r25zcx_data F h4 h5 h25 h26
  have p0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have p3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have p4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have phi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hY : ⟪F.N 3, x 6 - x 2⟫ = F.f 3 (x 6) - F.f 3 (x 2) := F.inner_sub 3 6 2
  have hX6 : ⟪x 6, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ := by rw [← h26, h25]
  rcases hd with ⟨hY0, hN0⟩ | ⟨hYn, hN1⟩
  · -- facet `012`
    rw [hY] at hY0
    have hp := tieb_far_weak F hA4 (by linarith)
    have p2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
    obtain ⟨al, be, ga, hf, hbe⟩ := tieb_aff F h4 h5 h25 h26 0
    have hb : be < 0 := by
      by_contra h; push Not at h; nlinarith
    have a30 := hf 3 0
    have a10 := hf 1 0
    have a20 := hf 2 0
    rw [F.zero 0 0 (by decide), p0] at a30 a10 a20
    rw [F.zero 0 1 (by decide)] at a10
    rw [F.zero 0 2 (by decide)] at a20
    rw [p3, e03] at a30
    rw [hz] at a10
    rw [h25] at a20
    have n3 := F.neg 0 3 (by decide)
    have hal : 0 < al := by
      by_contra h; push Not at h
      linarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hX3.le.trans hX0.le))]
    have hzz : ⟪x 2, x 4 - x 5⟫ < ⟪x 0, x 4 - x 5⟫ := by linarith [g543.1, g543.2]
    have hkey : ga * F.f 3 (x 1) < al * (⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) := by
      rcases le_total 0 ga with hg | hg
      · linarith [mul_nonneg hg (neg_nonneg.2 phi.le), mul_pos hal (sub_pos.2 hX0)]
      · have h1 : ga * F.f 3 (x 1) ≤ ga * F.f 3 (x 2) := mul_le_mul_of_nonpos_left hp hg
        linarith [mul_pos_of_neg_of_neg hb (sub_neg.2 hzz)]
    have h2 : 0 < al * (⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) := by linarith
    have h3 := (mul_pos_iff_of_pos_left hal).mp h2
    linarith
  · -- facet `016`
    rw [hY] at hYn
    obtain ⟨al, be, ga, hf, hbe⟩ := tieb_aff F h4 h5 h25 h26 1
    have hb : 0 < be := by
      by_contra h; push Not at h; nlinarith
    have hfar := (tieb_far_proof F hA4 hA5).2 (by rw [hY]; exact hYn)
    have p6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
    have a30 := hf 3 0
    have a10 := hf 1 0
    have a60 := hf 6 0
    have a40 := hf 4 0
    rw [F.zero 1 0 (by decide), p0] at a30 a10 a60 a40
    rw [F.zero 1 1 (by decide)] at a10
    rw [F.zero 1 6 (by decide)] at a60
    rw [p3] at a30
    rw [p4, hXe] at a40
    rw [hz] at a10
    rw [← e46] at a60
    rw [hX6] at a60
    rw [e03] at a30
    have n3 := F.neg 1 3 (by decide)
    have n4 := F.neg 1 4 (by decide)
    have hal : 0 < al := by
      by_contra h; push Not at h
      linarith [mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.2 (hX3.le.trans hX0.le))]
    have hga : ga < 0 := by
      by_contra h; push Not at h
      linarith [mul_nonpos_of_nonneg_of_nonpos h p6.le]
    have hzz : ⟪x 4, x 4 - x 5⟫ > ⟪x 0, x 4 - x 5⟫ := by linarith [g543.1, g543.2]
    have h1 : ga * F.f 3 (x 1) < ga * F.f 3 (x 6) := mul_lt_mul_of_neg_left hfar hga
    have h2 : 0 < al * (⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫) := by
      linarith [mul_pos hb (sub_pos.2 hzz)]
    have h3 := (mul_pos_iff_of_pos_left hal).mp h2
    linarith

/-- Every vector decomposes along the orthogonal frame `(u0, d, N3)` on `R25z`. -/
theorem tieb_decomp (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (y : ℝ³) :
    ∃ al be ga : ℝ, y = al • (x 0 - x 3) + be • (x 4 - x 5) + ga • F.N 3 ∧
      al * ⟪x 0 - x 3, x 0 - x 3⟫ = ⟪y, x 0 - x 3⟫ ∧ ga * ⟪F.N 3, F.N 3⟫ = ⟪y, F.N 3⟫ := by
  obtain ⟨hud, hNu, hNd⟩ := tieb_orth F h4 h5 h25 h26
  obtain ⟨hU, hQ, -⟩ := r25zcx_data F h4 h5 h25 h26
  set u := x 0 - x 3 with hu
  set d := x 4 - x 5 with hd
  set L := cross u d with hL
  have g := fun y => r25z_gram u d y
  rw [hud] at g
  have g3 := g (F.N 3)
  have gt := g y
  rw [hNu, hNd] at g3
  have hUQ : ⟪u, u⟫ * ⟪d, d⟫ - (0 : ℝ) ^ 2 ≠ 0 := by
    have := mul_pos hU hQ; simpa using this.ne'
  have hκ : ⟪F.N 3, L⟫ ≠ 0 := by
    intro h0
    rw [h0] at g3
    simp only [zero_mul, mul_zero, sub_zero, zero_smul, add_zero] at g3
    exact ViewGen.N_ne_zero F 3 ((smul_eq_zero.mp g3).resolve_left hUQ)
  set U := ⟪u, u⟫
  set Q := ⟪d, d⟫
  set κ := ⟪F.N 3, L⟫
  have hdec : y = (⟪y, u⟫ / U) • u + (⟪y, d⟫ / Q) • d + (⟪y, L⟫ / κ) • F.N 3 := by
    refine (smul_right_inj hUQ).mp ?_
    simp only [smul_add, smul_smul]
    have h3' : (U * Q - 0 ^ 2) • F.N 3 = κ • L := by
      rw [g3]; simp [hL]
    have e1 : (U * Q - 0 ^ 2) * (⟪y, u⟫ / U) = ⟪y, u⟫ * Q := by
      field_simp [hU.ne', hQ.ne']; ring
    have e2 : (U * Q - 0 ^ 2) * (⟪y, d⟫ / Q) = ⟪y, d⟫ * U := by
      field_simp [hU.ne', hQ.ne']; ring
    have e3 : ((U * Q - 0 ^ 2) * (⟪y, L⟫ / κ)) • F.N 3 = ⟪y, L⟫ • L := by
      rw [mul_comm, mul_smul, h3', smul_smul]; congr 1; field_simp
    rw [e1, e2, e3, gt]
    simp [hL]
  refine ⟨⟪y, u⟫ / U, ⟪y, d⟫ / Q, ⟪y, L⟫ / κ, hdec, ?_, ?_⟩
  · field_simp
  · have := congrArg (fun w => ⟪w, F.N 3⟫) hdec
    simp only [inner_add_left, real_inner_smul_left] at this
    rw [real_inner_comm (F.N 3) u, real_inner_comm (F.N 3) d, hNu, hNd] at this
    linarith

theorem tieb_lagrange (v w a b : ℝ³) :
    ⟪cross v w, cross a b⟫ = ⟪v, a⟫ * ⟪w, b⟫ - ⟪v, b⟫ * ⟪w, a⟫ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, cross_apply_zero,
    cross_apply_one, cross_apply_two]
  ring

/-- **The determinant against `d` in the frame**: `det3 v w d = c (X_v P_w - P_v X_w)` with `c ≠ 0`
(`X = ⟪·, u0⟫`, `P = ⟪N3, ·⟫`). -/
theorem tieb_det_frame (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v w : ℝ³, Minimality.det3 v w (x 4 - x 5) =
      c * (⟪v, x 0 - x 3⟫ * ⟪F.N 3, w⟫ - ⟪F.N 3, v⟫ * ⟪w, x 0 - x 3⟫) := by
  obtain ⟨hud, hNu, hNd⟩ := tieb_orth F h4 h5 h25 h26
  obtain ⟨hU, hQ, -⟩ := r25zcx_data F h4 h5 h25 h26
  have hM : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (ViewGen.N_ne_zero F 3)
  have hNu' : ⟪x 0 - x 3, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hNu
  have hdu : ⟪x 4 - x 5, x 0 - x 3⟫ = 0 := by rw [real_inner_comm]; exact hud
  have hdN : ⟪x 4 - x 5, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hNd
  set u := x 0 - x 3
  set d := x 4 - x 5
  have g := r25z_gram u (F.N 3) d
  rw [hdu, hdN, hNu'] at g
  have hUM : ⟪u, u⟫ * ⟪F.N 3, F.N 3⟫ - (0 : ℝ) ^ 2 ≠ 0 := by
    have := mul_pos hU hM; simpa using this.ne'
  have hc : ⟪d, cross u (F.N 3)⟫ ≠ 0 := by
    intro h0
    rw [h0] at g
    simp only [zero_mul, mul_zero, sub_zero, zero_smul, add_zero] at g
    exact ViewGen.sub_ne_zero_of_ne F (a := 4) (b := 5) (by decide)
      ((smul_eq_zero.mp g).resolve_left hUM)
  refine ⟨⟪d, cross u (F.N 3)⟫ / (⟪u, u⟫ * ⟪F.N 3, F.N 3⟫), div_ne_zero hc (by simpa using hUM), ?_⟩
  intro v w
  have hd : d = (⟪d, cross u (F.N 3)⟫ / (⟪u, u⟫ * ⟪F.N 3, F.N 3⟫)) • cross u (F.N 3) := by
    have hUM' : ⟪u, u⟫ * ⟪F.N 3, F.N 3⟫ ≠ 0 := by simpa using hUM
    refine (smul_right_inj hUM).mp ?_
    rw [g, smul_smul]
    simp only [zero_mul, mul_zero, sub_zero, zero_smul, add_zero, zero_add]
    congr 1
    rw [show ⟪u, u⟫ * ⟪F.N 3, F.N 3⟫ - (0 : ℝ) ^ 2 = ⟪u, u⟫ * ⟪F.N 3, F.N 3⟫ by ring]
    field_simp
  unfold Minimality.det3
  conv_lhs => rw [hd]
  rw [real_inner_smul_right, tieb_lagrange, real_inner_comm (F.N 3) w, real_inner_comm (F.N 3) v]

/-- **`⟪x1 - x3, x2 - x3⟫ > 0`** at the depth tie `z1 = z0`, from `X1 > X3` (frame metric). -/
theorem tieb_ip13 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hz : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hX13 : ⟪x 3, x 0 - x 3⟫ < ⟪x 1, x 0 - x 3⟫) : 0 < ⟪x 1 - x 3, x 2 - x 3⟫ := by
  obtain ⟨hXe, hX0, hX3⟩ := tieb_X F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  obtain ⟨hU, -, -⟩ := r25zcx_data F h4 h5 h25 h26
  have hM : 0 < ⟪F.N 3, F.N 3⟫ := real_inner_self_pos.mpr (ViewGen.N_ne_zero F 3)
  obtain ⟨al, be, ga, hdec, hal, hga⟩ := tieb_decomp F h4 h5 h25 h26 (x 2 - x 3)
  have p2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have phi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have p3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have hN2 : ⟪x 2 - x 3, F.N 3⟫ = F.f 3 (x 2) := by
    rw [real_inner_comm, F.inner_sub, p3, sub_zero]
  have hN1 : ⟪x 1 - x 3, F.N 3⟫ = F.f 3 (x 1) := by
    rw [real_inner_comm, F.inner_sub, p3, sub_zero]
  have hga' : ga < 0 := by
    rw [hN2] at hga
    by_contra h; push Not at h
    nlinarith [mul_nonneg h hM.le]
  have hX2 : ⟪x 2 - x 3, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := by
    rw [inner_sub_left, h25]
  have hal' : 0 < al := by
    rw [hX2] at hal
    by_contra h; push Not at h
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 hU.le)]
  have hd1 : ⟪x 1 - x 3, x 4 - x 5⟫ = 0 := by rw [inner_sub_left, hz, e03]; ring
  have hX1 : ⟪x 1 - x 3, x 0 - x 3⟫ = ⟪x 1, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := inner_sub_left _ _ _
  rw [hdec, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, hN1, hd1, hX1]
  nlinarith [mul_pos hal' (sub_pos.2 hX13), mul_pos_of_neg_of_neg hga' phi]

/-- **`X3 < X1` at `z1 = z0`** (the letter `X1 ≠ X3`). -/
theorem tieb_X13 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) (hz : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hd : (0 ≤ ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪F.N 0, x 4 - x 5⟫ < 0) ∨
      (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫)) :
    ⟪x 3, x 0 - x 3⟫ < ⟪x 1, x 0 - x 3⟫ :=
  (tieb_X F h4 h5 h25 h26).2.2.trans (tieb_X15 F h4 h5 h25 h26 hv2 hA4 hA5 hz hd)

/-- At `Y = 0`, `a4 = a5` (`N5.d = 0`). -/
theorem tieb_a45 (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) :
    oblX0 x 4 = oblX0 x 5 := by
  obtain ⟨lam, -, -, hN5d, -⟩ := tieb_Y0_par F h4 h5 h25 h26 hY
  have e4 := Minimality.T24.M4.fac_eval F 5 4
  have e5 := Minimality.T24.M4.fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e4 e5
  have hd : F.f 5 (x 4) = F.f 5 (x 5) := by
    have := F.inner_sub 5 4 5
    linarith
  have hn : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have : (oblX0 x 4 - oblX0 x 5) * F.f 5 (x 0) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hn.ne

theorem tieb_prod {c Xv Pv Xw Pw Xc Pc : ℝ} (hc : c ≠ 0) (hv : 0 < Xv * Pc - Pv * Xc)
    (hw : Xv * Pw - Pv * Xw < 0) : (c * (Xv * Pw - Pv * Xw)) * (c * (Xv * Pc - Pv * Xc)) < 0 := by
  have : (c * (Xv * Pw - Pv * Xw)) * (c * (Xv * Pc - Pv * Xc)) =
      c ^ 2 * ((Xv * Pw - Pv * Xw) * (Xv * Pc - Pv * Xc)) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hw hv)

theorem tieb_det_ev {A B C d e : ℝ³} (h : Minimality.det3 A B d * Minimality.det3 A C d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Minimality.det3 A B (d + t • ((1 : ℝ) • e)) *
      Minimality.det3 A C (d + t • ((1 : ℝ) • e)) < 0 := by
  filter_upwards [Minimality.eventually_mul_affine_neg (B := Minimality.det3 A B e)
    (D := Minimality.det3 A C e) h] with t ht
  rw [one_smul, Minimality.det3_add_smul, Minimality.det3_add_smul]; exact ht

/-- **`TiebY0zSep`** at `Y = 0`, `z1 = z0`, `g > 0` (the depth-separated pair `a = 3`, `c = 2` of the rim
`0 4 3 2 1`; needs `a4 > 1` at `Y = 0`, i.e. `¬ (a4 = 1 ∧ a5 = 1)`). -/
theorem tieb_Y0z_sep (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hY : ⟪F.N 3, x 6 - x 2⟫ = 0) (hz : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫)
    (hg : 0 < ⟪x 1 - x 0, x 2 - x 3⟫) : TiebY0zSep F := by
  refine ⟨hz, hg, ?_⟩
  have ha4 : 1 < oblX0 x 4 := by
    have := tieb_a45 F h4 h5 h25 h26 hY
    rcases hw with h | h
    · exact h
    · rw [this]; exact h
  have hY' : F.f 3 (x 6) - F.f 3 (x 2) = 0 := by rw [← F.inner_sub]; exact hY
  have hp := tieb_far_strict0 F ha4 (by linarith)
  have hN0 := tieb_cx_N0 F h4 h5 h25 h26 hY.le
  have hX15 := tieb_X15 F h4 h5 h25 h26 hv2 hA4 hA5 hz (Or.inl ⟨hY.ge, hN0⟩)
  obtain ⟨hXe, hX0, hX3⟩ := tieb_X F h4 h5 h25 h26
  have e03 := offz_03 F h4 h5 h25 h26
  have g543 := offz_543 F h4 h5 h25 h26
  have g23 := offz_23 F h4 h5 h25 h26 hv2
  have hz25 := tieb_z25 F h25 hv2
  obtain ⟨c, hc, hdet⟩ := tieb_det_frame F h4 h5 h25 h26
  have p0 : F.f 3 (x 0) = 0 := F.zero 3 0 (by decide)
  have p3 : F.f 3 (x 3) = 0 := F.zero 3 3 (by decide)
  have p4 : F.f 3 (x 4) = 0 := F.zero 3 4 (by decide)
  have p2 : F.f 3 (x 2) < 0 := F.neg 3 2 (by decide)
  have phi : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have iN : ∀ a b : Fin 7, ⟪F.N 3, x a - x b⟫ = F.f 3 (x a) - F.f 3 (x b) := fun a b => F.inner_sub 3 a b
  have iX : ∀ a b : Fin 7, ⟪x a - x b, x 0 - x 3⟫ = ⟪x a, x 0 - x 3⟫ - ⟪x b, x 0 - x 3⟫ :=
    fun a b => inner_sub_left _ _ _
  have hp1 : 0 < ⟪x 1, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ := sub_pos.2 hX15
  have hΔ : 0 < F.f 3 (x 1) - F.f 3 (x 2) := sub_pos.2 hp
  have hm : 0 < ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := sub_pos.2 hX3
  have hs : 0 < ⟪x 0, x 0 - x 3⟫ - ⟪x 5, x 0 - x 3⟫ := sub_pos.2 hX0
  have hcc : 0 < ⟪x 1 - x 2, x 0 - x 3⟫ * ⟪F.N 3, x 3 - x 2⟫ -
      ⟪F.N 3, x 1 - x 2⟫ * ⟪x 3 - x 2, x 0 - x 3⟫ := by
    rw [iX, iX, iN, iN, h25, p3]
    linarith [mul_pos hp1 (neg_pos.2 p2), mul_pos hΔ hm]
  have tq : ∀ w : ℝ³, ⟪x 1 - x 2, x 0 - x 3⟫ * ⟪F.N 3, w⟫ - ⟪F.N 3, x 1 - x 2⟫ * ⟪w, x 0 - x 3⟫ < 0 →
      Minimality.det3 (x 1 - x 2) w (x 4 - x 5) * Minimality.det3 (x 1 - x 2) (x 3 - x 2) (x 4 - x 5) < 0 := by
    intro w hw'
    rw [hdet, hdet]
    exact tieb_prod hc hcc hw'
  have t0 := tq (x 0 - x 3) (by
    rw [iX, iX, iN, iN, h25, p0, p3]; linarith [mul_pos hΔ hs, mul_pos hΔ hm])
  have t4 := tq (x 4 - x 3) (by
    rw [iX, iX, iN, iN, h25, hXe, p4, p3]; linarith [mul_pos hΔ hm])
  have t2 := tq (x 2 - x 3) (by
    rw [iX, iX, iN, iN, h25, p3]; linarith [mul_pos hΔ hm, mul_pos hp1 (neg_pos.2 p2)])
  have t1 := tq (x 1 - x 3) (by
    rw [iX, iX, iN, iN, h25, p3]; linarith [mul_pos hΔ hm, mul_pos hp1 (neg_pos.2 p2), mul_pos hp1 hΔ])
  -- germs of the depth chain along `d + t e`, `e = x 2 - x 3`
  have hxe : ⟪x 0 - x 3, x 2 - x 3⟫ = ⟪x 5, x 0 - x 3⟫ - ⟪x 3, x 0 - x 3⟫ := by
    rw [inner_sub_right, ← real_inner_comm (x 0 - x 3) (x 2), ← real_inner_comm (x 0 - x 3) (x 3), h25]
  have hxe1 : ⟪x 1 - x 3, x 2 - x 3⟫ = ⟪x 1 - x 0, x 2 - x 3⟫ + ⟪x 0 - x 3, x 2 - x 3⟫ := by
    rw [← inner_add_left]; congr 1; abel
  have G32 := tieb_germPos (σ := (1 : ℝ)) (u0 := x 4 - x 5) (e := x 2 - x 3) (v := x 3 - x 2)
    (Or.inl (by rw [inner_sub_left]; linarith [g23]))
  have G43 := tieb_germPos (σ := (1 : ℝ)) (u0 := x 4 - x 5) (e := x 2 - x 3) (v := x 4 - x 3)
    (Or.inl (by rw [inner_sub_left]; linarith [g543.2]))
  have G03 := tieb_germPos (σ := (1 : ℝ)) (u0 := x 4 - x 5) (e := x 2 - x 3) (v := x 0 - x 3)
    (Or.inr ⟨by rw [inner_sub_left, e03]; ring, by rw [one_mul, hxe]; linarith⟩)
  have G13 := tieb_germPos (σ := (1 : ℝ)) (u0 := x 4 - x 5) (e := x 2 - x 3) (v := x 1 - x 3)
    (Or.inr ⟨by rw [inner_sub_left, hz, e03]; ring, by rw [one_mul, hxe1, hxe]; linarith⟩)
  filter_upwards [tieb_det_ev (e := x 2 - x 3) t0, tieb_det_ev (e := x 2 - x 3) t4,
    tieb_det_ev (e := x 2 - x 3) t2, tieb_det_ev (e := x 2 - x 3) t1, G32, G43, G03, G13] with
    t d0 d4 d2 d1 g32 g43 g03 g13
  rw [inner_sub_left] at g32 g43 g03 g13
  refine Or.inr ⟨3, 2, ?_, Or.inr ⟨?_, ?_⟩⟩
  · intro j hj
    rcases tieb_zmod5 j with rfl | rfl | rfl | rfl | rfl
    · exact d0
    · exact d4
    · exact absurd rfl hj
    · exact d2
    · exact d1
  · intro s hs hs1
    have hv : ((3 : ZMod 5) - 2).val = 1 := by decide
    rw [hv] at hs1
    obtain rfl : s = 1 := by omega
    have e : (2 : ZMod 5) + ((1 : ℕ) : ZMod 5) = 3 := by decide
    rw [e]
    show ⟪x 2, _⟫ < ⟪x 3, _⟫
    linarith
  · intro s hs hs5
    have hv : ((3 : ZMod 5) - 2).val = 1 := by decide
    rw [hv] at hs
    interval_cases s
    · have e : (2 : ZMod 5) + ((2 : ℕ) : ZMod 5) = 4 := by decide
      rw [e]
      show ⟪x 3, _⟫ < ⟪x 1, _⟫
      linarith
    · have e : (2 : ZMod 5) + ((3 : ℕ) : ZMod 5) = 0 := by decide
      rw [e]
      show ⟪x 3, _⟫ < ⟪x 0, _⟫
      linarith
    · have e : (2 : ZMod 5) + ((4 : ℕ) : ZMod 5) = 1 := by decide
      rw [e]
      show ⟪x 3, _⟫ < ⟪x 4, _⟫
      linarith

/-! ## The letters, the dispatcher and the final cut -/

/-- **`TiebLetters'`**: `TiebLetters` with the two repairs of the spec (C3): the double tie at `Y = 0` is split on
`g ≠ 0` (the case `g = 0` is not covered), and `X1 ≠ X3` is asked only on the dispatch strata. -/
def TiebLetters' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪F.N 3, x 6 - x 2⟫ = 0 → F.f 7 (x 0) < F.f 7 (x 1) ∧ ⟪x 2, x 4 - x 5⟫ < ⟪x 1, x 4 - x 5⟫ ∧
    (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ → ⟪x 1 - x 0, x 2 - x 3⟫ ≠ 0 →
      (⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∧ ⟪x 1 - x 3, x 2 - x 3⟫ ≠ 0) ∨ TiebY0zSep F)) ∧
  (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ →
    ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 0, x 0 - x 3⟫ ∧
      (((0 ≤ ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪F.N 0, x 4 - x 5⟫ < 0) ∨
        (⟪F.N 3, x 6 - x 2⟫ < 0 ∧ 0 < ⟪F.N 1, x 4 - x 5⟫)) →
        ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 3, x 0 - x 3⟫))

/-- **`TiebLetters'` holds** on the `R25z` locus, from `CbarIn`, `a4, a5 ≥ 1` and `1 < a4 ∨ 1 < a5`. -/
theorem tieb_letters (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) :
    TiebLetters' F := by
  refine ⟨fun hY => ⟨tieb_f7 F hC, ?_, fun hz hg => ?_⟩, fun hz => ⟨?_, fun hd => ?_⟩⟩
  · have hY' : F.f 3 (x 6) - F.f 3 (x 2) = 0 := by rw [← F.inner_sub]; exact hY
    exact tieb_z21 F h4 h5 h25 h26 hv2 (tieb_far_weak F hA4 (by linarith))
  · rcases lt_or_gt_of_ne hg with hlt | hgt
    · exact Or.inl ⟨hlt, (tieb_ip13 F h4 h5 h25 h26 hz
        (tieb_X13 F h4 h5 h25 h26 hv2 hA4 hA5 hz
          (Or.inl ⟨hY.ge, tieb_cx_N0 F h4 h5 h25 h26 hY.le⟩))).ne'⟩
    · exact Or.inr (tieb_Y0z_sep F h4 h5 h25 h26 hv2 hA4 hA5 hw hY hz hgt)
  · exact (tieb_X10 F h4 h5 h25 h26 hz).ne
  · exact (tieb_X13 F h4 h5 h25 h26 hv2 hA4 hA5 hz hd).ne'

/-- **The dispatcher with `TiebLetters'`**: `R25z` in the `5`-valley, `R25zThin2`, `tieb_far`, `TiebLetters'`,
`g ≠ 0` at the `Y = 0` double tie, and no `Y > 0 ∧ z2 = z1` give a face chord. -/
theorem tieb_anyFaceChord' (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫) (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫)
    (hthin : R25zThin2 F) (hfar : tieb_far F) (hL : TiebLetters' F)
    (hg0 : ⟪F.N 3, x 6 - x 2⟫ = 0 → ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ → ⟪x 1 - x 0, x 2 - x 3⟫ ≠ 0)
    (hno : ¬ (0 < ⟪F.N 3, x 6 - x 2⟫ ∧ ⟪x 2, x 4 - x 5⟫ = ⟪x 1, x 4 - x 5⟫)) :
    ∃ T, FaceChordView F T := by
  by_cases hY : ⟪F.N 3, x 6 - x 2⟫ = 0
  · obtain ⟨hw, h21, hrest⟩ := hL.1 hY
    have hz : ⟪x 1, x 4 - x 5⟫ ≠ ⟪x 0, x 4 - x 5⟫ ∨
        (⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ ∧ ⟪x 1 - x 0, x 2 - x 3⟫ < 0 ∧
          ⟪x 1 - x 3, x 2 - x 3⟫ ≠ 0) ∨ TiebY0zSep F := by
      by_cases hz0 : ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫
      · rcases hrest hz0 (hg0 hY hz0) with ⟨hg, hip⟩ | hsep
        · exact Or.inr (Or.inl ⟨hz0, hg, hip⟩)
        · exact Or.inr (Or.inr hsep)
      · exact Or.inl hz0
    exact ⟨7, tieb_fcv_Y0 F h4 h5 h25 h26 hv2 hY hw h21 hz⟩
  have rl : ∀ t : Fin 9, 2 ∈ s0x_S24 t → 6 ∈ s0x_S24 t → 4 ∉ s0x_S24 t →
      0 < ⟪F.N 3, x 6 - x 2⟫ * ⟪F.N t, x 4 - x 5⟫ := fun t a b c =>
    r25z_rimLetter F h4 h5 h25 h26 hv2 t a b c hY
  rcases hthin with h | h | h | h | ⟨hYp, h⟩ | ⟨hYn, h⟩
  · exact absurd h hY
  · rcases lt_or_gt_of_ne hY with hYn | hYp
    · exact absurd (r25zcx_N0 F h4 h5 h25 h26 hYn) (by rw [h]; exact lt_irrefl 0)
    · exact ⟨3, tieb_fcv_K32w F h4 h5 h25 h26 hv2 h.ge
        ((mul_pos_iff_of_pos_left hYp).mp (rl 7 (by decide) (by decide) (by decide)))⟩
  · rcases lt_or_gt_of_ne hY with hYn | hYp
    · exact ⟨3, tieb_fcv_K36w F h4 h5 h25 h26 h.le (by nlinarith [rl 7 (by decide) (by decide) (by decide)])⟩
    · exact absurd (r25zcx_N1 F h4 h5 h25 h26 hYp) (by rw [h]; exact lt_irrefl 0)
  · obtain ⟨hX10, hX13⟩ := hL.2 h
    rcases lt_or_gt_of_ne hY with hYn | hYp
    · by_cases hN1 : 0 < ⟪F.N 1, x 4 - x 5⟫
      · exact ⟨3, tieb_fcv_X6z F h4 h5 h25 h26 hv2 hN1 hYn h hX10 (hX13 (Or.inr ⟨hYn, hN1⟩))
          (hfar.2 hYn)⟩
      · exact ⟨3, tieb_fcv_K36w F h4 h5 h25 h26 (not_lt.mp hN1)
          (by nlinarith [rl 7 (by decide) (by decide) (by decide)])⟩
    · by_cases hN0 : ⟪F.N 0, x 4 - x 5⟫ < 0
      · exact ⟨3, tieb_fcv_X2z F h4 h5 h25 h26 hv2 hN0 hYp h hX10 (hX13 (Or.inl ⟨hYp.le, hN0⟩))
          (hfar.1 hYp)⟩
      · exact ⟨3, tieb_fcv_K32w F h4 h5 h25 h26 hv2 (not_lt.mp hN0)
          ((mul_pos_iff_of_pos_left hYp).mp (rl 7 (by decide) (by decide) (by decide)))⟩
  · rcases h with h | h
    · exact absurd ⟨hYp, h⟩ hno
    · exact absurd h (hfar.1 hYp).ne
  · exact absurd h (hfar.2 hYn).ne

/-- **`R25z` closes on the hole** (contradiction cut): `HoleFull`, the `R25z` premises with `hv2`, the off-wall
facts `1 ≤ a4`, `1 ≤ a5` with `1 < a4 ∨ 1 < a5` (the premises of `J64GL`), and `g ≠ 0` at the `Y = 0` double
tie (`g = ⟪x1 - x0, x2 - x3⟫`; the case `g = 0` is not covered) are contradictory. -/
theorem tieb_r25z_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hv2 : ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) (h25 : ⟪x 2, x 0 - x 3⟫ = ⟪x 5, x 0 - x 3⟫)
    (h26 : ⟪x 2, x 0 - x 3⟫ = ⟪x 6, x 0 - x 3⟫)
    (hA4 : 1 ≤ oblX0 x 4) (hA5 : 1 ≤ oblX0 x 5) (hw : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hg0 : ⟪F.N 3, x 6 - x 2⟫ = 0 → ⟪x 1, x 4 - x 5⟫ = ⟪x 0, x 4 - x 5⟫ → ⟪x 1 - x 0, x 2 - x 3⟫ ≠ 0) :
    False :=
  hF.1.2.2.1 (tieb_anyFaceChord' F h4 h5 h25 h26 hv2 (r25z_thin2_of_hole hF h4 h5 hv2 h25 h26)
    (tieb_far_proof F hA4 hA5) (tieb_letters F hF.1.1 h4 h5 h25 h26 hv2 hA4 hA5 hw) hg0
    (tieb_no_z21 F h4 h5 h25 h26 hv2 hA4 hA5))

/-- The same for `sym24 F` (premises on `y = x ∘ π24`). -/
theorem tieb_r25z_hole_sym {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F)
    (y : Fin 7 → ℝ³) (hy : y = x ∘ Sym.pi24)
    (h4 : ⟪y 6 - y 4, y 4 - y 0⟫ = 0) (h5 : ⟪y 6 - y 4, y 5 - y 0⟫ = 0)
    (hv2 : ⟪y 5, y 5 - y 0⟫ ≤ ⟪y 2, y 5 - y 0⟫) (h25 : ⟪y 2, y 0 - y 3⟫ = ⟪y 5, y 0 - y 3⟫)
    (h26 : ⟪y 2, y 0 - y 3⟫ = ⟪y 6, y 0 - y 3⟫)
    (hA4 : 1 ≤ oblX0 y 4) (hA5 : 1 ≤ oblX0 y 5) (hw : 1 < oblX0 y 4 ∨ 1 < oblX0 y 5)
    (hg0 : ⟪(Sym.sym24 F).N 3, y 6 - y 2⟫ = 0 → ⟪y 1, y 4 - y 5⟫ = ⟪y 0, y 4 - y 5⟫ →
      ⟪y 1 - y 0, y 2 - y 3⟫ ≠ 0) : False := by
  subst hy
  obtain ⟨T, hT⟩ := tieb_anyFaceChord' (Sym.sym24 F) h4 h5 h25 h26 hv2
    (r25z_thin2_of_hole_sym hF h4 h5 hv2 h25 h26) (tieb_far_proof (Sym.sym24 F) hA4 hA5)
    (tieb_letters (Sym.sym24 F) ((Sym.cbarIn_comp_pi24 x).mpr hF.1.1) h4 h5 h25 h26 hv2 hA4 hA5 hw) hg0
    (tieb_no_z21 (Sym.sym24 F) h4 h5 h25 h26 hv2 hA4 hA5)
  exact hF.1.2.2.1 ⟨_, faceChordView_sym F hT⟩

end Minimality.T24.OSpec
