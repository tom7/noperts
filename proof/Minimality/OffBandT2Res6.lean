module

public import Minimality.OffBandT2Res5
public import Minimality.Type24OffOB1SpineA5t
public import Minimality.Type24LexRc
public import Minimality.TailQ45Loci
public import Minimality.Type24OffOB1Res

@[expose] public section

/-!
# The Q45-Half branch of `OffBandT2Residual5` reduced to two codim-2 pieces

On T2 with `tauB > 0`: `kOm < 0` and `1 < s`, so only the `K+, 1 < s` arm of the Q45 dispatcher is live
(`ha34 := ⟪N5, x3 - x4⟫ < 0` from `Q45HalfPred`).  Its exits:
* `h6hi ∧ HlexB2`: `q45_B2_cell`;  `h6hi ∧ ¬ HlexB2`: `ResB2T` (kept);
* `¬ h6hi` off the J0 loci: `q45_Kplus_s_gt_one` (face chord);
* `¬ h6hi` on the J0 loci (`ResJ0b`): `j0b_close` -- J0TiltOK, S2 off adjacent pairs, S4J0, `J0PairOff`, `¬ J0MidLex`
  are lex cells / J0 chords; the S3 crossing part is `spa5b_cell_c1` with `c1 < 1` from `c1_lt_Y` (`a < p` and the
  S3 identity `(d-1)(b+c) = (a-1)(e+f)` force `(a-1)e - b(d-1) > 0`); what is left is
  `Q45S2AdjJ0 ∧ ¬ J0TiltOK` (kept).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandT2Res6

open scoped RealInnerProductSpace
open Finset Minimality Minimality.T24 Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit
  Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet
  Minimality.OffBandWlog Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner
  Minimality.Frame Minimality.H21 Minimality.T24.Stmt Minimality.TailWire
  Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.T24.SAT Minimality.LexCell Minimality.MidAssembly Minimality.TailMirror
  Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2G0 Minimality.OffBandT2C1 Minimality.OffBandT2C625
  Minimality.OffBandT2PaLift Minimality.OffBandT2T1 Minimality.OffBandT2Rows Minimality.OffBandT2Assemble
open Minimality.T24.OSpec Minimality.T24.Q45

/-! ## (1) Pure reals: S3 and `a < p` force `c1 < 1` -/

/-- On S3 (`(d-1)(b+c) = (a-1)(e+f)`) with `a < p`, `p = 1 + s(a-1) + t(d-1)`, `s > 1`, `t > 0`:
`a, d > 1` and `(a-1)e - b(d-1) = (a-1)(ce-bf)/(b+c) > 0`. -/
theorem s3_c1_lt {a b c d e f s t p : ℝ} (hbc : 0 < b + c) (hef : 0 < e + f) (hA : 0 < c * e - b * f)
    (hs : 1 < s) (ht : 0 < t) (hp : p = 1 + s * (a - 1) + t * (d - 1)) (hap : a < p)
    (hS3 : (d - 1) * (b + c) = (a - 1) * (e + f)) :
    1 < a ∧ 1 < d ∧ 0 < (a - 1) * e - b * (d - 1) := by
  have h0 : 0 < (s - 1) * (a - 1) + t * (d - 1) := by rw [hp] at hap; linarith
  have ha : 1 < a := by
    by_contra hc
    push Not at hc
    have h1 : (d - 1) * (b + c) ≤ 0 := by rw [hS3]; nlinarith only [hef, hc]
    have h2 : d - 1 ≤ 0 := by
      by_contra h2; push Not at h2; nlinarith only [h1, hbc, h2]
    linarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ 1 - a),
      mul_nonneg ht.le (by linarith : (0 : ℝ) ≤ 1 - d), hs, hc, hp, hap, ht, h2]
  have hd : 1 < d := by
    by_contra hc
    push Not at hc
    linarith only [mul_pos (by linarith : (0 : ℝ) < a - 1) hef,
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - d) hbc.le, ha, hS3, hef, hc, hbc]
  refine ⟨ha, hd, ?_⟩
  have key : (b + c) * ((a - 1) * e - b * (d - 1)) = (a - 1) * (c * e - b * f) := by
    linear_combination (-b) * hS3
  have hpos : 0 < (b + c) * ((a - 1) * e - b * (d - 1)) := by
    rw [key]; exact mul_pos (by linarith) hA
  exact (pos_iff_pos_of_mul_pos hpos).1 hbc

example : 1 < (2 : ℝ) ∧ 1 < (2 : ℝ) ∧ 0 < ((2 : ℝ) - 1) * 2 - 1 * (2 - 1) :=
  s3_c1_lt (a := 2) (b := 1) (c := 2) (d := 2) (e := 2) (f := 1) (s := 2) (t := 1) (p := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-! ## (2) Frame form of `c1 < 1` -/

/-- `c1 < 1` in frame coordinates: S3 (as `Y2 - Y6 ∈ span(Y4 - Y0, Y5 - Y0)`), `a < p`, `s > 1`. -/
private theorem c1_lt_Y {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t) (hpa : Y 4 0 < Y 3 0) (hs1 : 1 < s)
    {α β a' b' c1 : ℝ} (hd : Y 2 - Y 6 = α • (Y 4 - Y 0) + β • (Y 5 - Y 0))
    (hx1 : Y 1 - Y 0 = a' • (Y 4 - Y 0) + b' • (Y 5 - Y 0) + c1 • (Y 6 - Y 0)) : c1 < 1 := by
  have d0 := congrFun hd 0
  have d1 := congrFun hd 1
  have d2 := congrFun hd 2
  have x0 := congrFun hx1 0
  have x1 := congrFun hx1 1
  have x2 := congrFun hx1 2
  have p0 := congrFun H.hx3 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, H.hY0, H.hY1, H.hY2, H.hY6,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d2 x0 x1 x2 p0
  have ha1 := H.a1
  have ea1 : (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 1 - Y 0]).det =
      Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.sub_apply, H.hY0, H.hY1]
    simp; ring
  rw [ea1] at ha1
  have hbc : 0 < Y 4 1 + Y 4 2 := by linarith [H.p41, H.p42]
  have hef : 0 < Y 5 1 + Y 5 2 := by linarith [H.p51, H.p52]
  have hS3 : (Y 5 0 - 1) * (Y 4 1 + Y 4 2) = (Y 4 0 - 1) * (Y 5 1 + Y 5 2) := by
    linear_combination (Y 4 1 * (Y 5 1 + Y 5 2) - Y 5 1 * (Y 4 1 + Y 4 2)) * d0
      + (-Y 4 1 * (Y 5 0 - 1) + Y 5 1 * (Y 4 0 - 1)) * (d1 + d2)
      + ((Y 5 0 - 1) * (Y 4 1 + Y 4 2) - (Y 4 0 - 1) * (Y 5 1 + Y 5 2)) * d1
  obtain ⟨-, -, hK⟩ := s3_c1_lt (p := Y 3 0) (s := s) (t := t) hbc hef (by linarith) hs1 H.ht
    (by linarith) hpa hS3
  set K := (Y 4 0 - 1) * Y 5 1 - Y 4 1 * (Y 5 0 - 1) with hKdef
  set A := Y 4 2 * Y 5 1 - Y 4 1 * Y 5 2 with hAdef
  have E1 : a' * A + c1 * Y 5 1 = 0 := by linear_combination Y 5 2 * x1 - Y 5 1 * x2
  have E2 : a' * K - c1 * Y 5 1 + Y 5 1 = 0 := by linear_combination -(Y 5 1) * x0 + (Y 5 0 - 1) * x1
  have E3 : Y 5 1 * (c1 * (K + A) - A) = 0 := by linear_combination K * E1 - A * E2
  have E4 : c1 * (K + A) = A := by
    rcases mul_eq_zero.1 E3 with h | h
    · exact absurd h H.p51.ne'
    · linarith
  by_contra hc
  push Not at hc
  linarith only [mul_le_mul_of_nonneg_right hc (by linarith : (0 : ℝ) ≤ K + A), hK, ha1, E4,
    hc]

/-- The frame coordinates are linear in the vertex differences. -/
private theorem frameY_sub (x : Fin 7 → ℝ³) (i j : Fin 7) :
    frameY x 1 0 2 6 i - frameY x 1 0 2 6 j =
      Matrix.mulVec (frameE x 1 0 2 6)⁻¹ (WithLp.ofLp (x i - x j)) := by
  simp only [frameY, ← Matrix.mulVec_sub, ← WithLp.ofLp_sub]
  congr 2
  abel

/-- `c1 < 1` from the frame letters, in the form used by `spa5b_cell_c1`. -/
private theorem c1_lt_frame {x : Fin 7 → ℝ³} {s t : ℝ} (H : Facts (frameY x 1 0 2 6) s t)
    (hpa : frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0) (hs1 : 1 < s) :
    ∀ α β a b c1 : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0) → c1 < 1 := by
  intro α β a b c1 hd hx1
  refine c1_lt_Y H hpa hs1 (α := α) (β := β) (a' := a) (b' := b) ?_ ?_
  · rw [frameY_sub, frameY_sub, frameY_sub, hd]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]
  · rw [frameY_sub, frameY_sub, frameY_sub, frameY_sub, hx1]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul]

/-! ## (3) The J0b S3 cell with `c1 < 1` as a hypothesis -/

variable {x : Fin 7 → ℝ³}

/-- `spa5b_cell_v` with `hc1` (any frame of `x 1` has `c1 < 1`) in place of `a4, a5 ≥ 1`, `ω3 > 0`, `b1`, `b4`
(those were used only inside `jb_c1_lt`). -/
theorem spa5b_cell_c1 {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hk : kOm x < 0) (hs1 : 1 < s)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (hS2 : ¬ Q45S2LocusJ0_e34 x) (hnP : ¬ J0PairOff F)
    (hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0)) (hv : ∀ h : ℝ, x 6 - x 4 ≠ h • F.N 3)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t)
    (hc1 : ∀ α β a b c1 : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0) → c1 < 1) : Gen.LexAny F := by
  obtain ⟨⟨α, β, hd⟩, ⟨a, b, c1, hx1⟩, hX⟩ := spa5b_letters_v hk hnP hS3
  obtain ⟨lam, mu, _h, hl0, hl1, hm, hm1, hX'⟩ := hX hd
  have hc := hc1 α β a b c1 hd hx1
  by_cases hG : ⟪x 2 - x 6, x 3 - x 4⟫ < 0
  · exact spa5b_S3r hk hs1 hmid hd hdec ht hx1 hc hm hm1 hX' hG
  · exact spa5b_S3f hk hs1 hmid hS2 hv hd hdec ht hx1 hc hl0 hl1 hm hm1 hX' hG

/-! ## (4) The J0b arm with `ha34` as a hypothesis -/

private theorem s2a_of_not_adj' {B D : ℝ³} (h : ¬ Q45S2AdjJ0 x B D) : ∀ i : ZMod 4,
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ ≠ 0 := by
  intro i
  by_contra hc
  simp only [not_or, not_not] at hc
  exact h ⟨i, hc.1, hc.2⟩

private theorem s2a_of_full' {B D : ℝ³} (h : ∀ i j : ZMod 4, i ≠ j →
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0) : ∀ i : ZMod 4,
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ ≠ 0 :=
  fun i => h i (i + 1) (zmod4_ne_succ i)

/-- **The J0b piece**, all three stages of `q45_res{E,T,U}_local` with `ha34` supplied (no `a4, a5 ≥ 1`) and the S3
cell closed by `c1 < 1`: an inward motion, or an adjacent S2 pair with the lex tilt failing. -/
theorem j0b_close (F : S0xFac 9 s0x_S24 x) (ha34 : ⟪F.N 5, x 3 - x 4⟫ < 0)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hJ : ResJ0b F s)
    (hc1 : ∀ α β a b c1 : ℝ, x 2 - x 6 = α • (x 4 - x 0) + β • (x 5 - x 0) →
      x 1 - x 0 = a • (x 4 - x 0) + b • (x 5 - x 0) + c1 • (x 6 - x 0) → c1 < 1) :
    HasInwardMotion (univ.image x) ∨
      (Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧ ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)) := by
  obtain ⟨hk, hs, h6, hL⟩ := hJ
  by_cases hT : J0TiltOK F (x 3 - x 4) (x 4 - x 0)
  · obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_gt_one_j0ww F ha34 s t hs0 ht hst hdecomp hk hs h6
      (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
    exact Or.inl (T24.EM.hasInwardMotion_of_lexAny F (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT))
  by_cases hadj : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)
  · exact Or.inr ⟨hadj, hT⟩
  refine Or.inl ?_
  by_cases hs2 : Q45S2LocusJ0_e34 x
  · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kplus_s_gt_one_j0w F ha34 s t hs0 ht hst hdecomp hk hs h6
      (s2a_of_not_adj' hadj)
    exact T24.EM.hasInwardMotion_of_lexAny F (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj' hadj) hs2)
  obtain ⟨u, ρ, hc, hx⟩ := q45_Kplus_s_gt_one_j0 F ha34 s t hs0 ht hst hdecomp hk hs h6 (not_not.mp hs2)
  by_cases hS4 : Q45S4LocusJ0 F
  · exact T24.EM.hasInwardMotion_of_lexAny F (lexAny_of_j0Chord_s4 F hc hx hS4)
  by_cases hoff : J0PairOff F
  · exact hasInwardMotion_of_j0Chord F hc hoff
  have hS3 : F.f 3 (x 2) = F.f 3 (x 6) := by
    rcases hL with h | h | h
    · exact h
    · exact absurd h hS4
    · exact absurd h hs2
  by_cases hmid : J0MidLex x (x 3 - x 4) (x 4 - x 0)
  · exact T24.EM.hasInwardMotion_of_lexAny F
      (spa5b_cell_c1 hk hs hS3 hs2 hoff hmid (spa5b_hv_of_S4 hS3 hS4) hdecomp ht hc1)
  · obtain ⟨u', ρ', h3, hx', hu, hlex, -⟩ := q45_Kplus_s_gt_one_j0w F ha34 s t hs0 ht hst hdecomp hk hs h6
      (s2a_of_full' (not_not.mp hs2))
    exact T24.EM.hasInwardMotion_of_lexAny F (lexAny_of_j0_lexNoMid F h3 hx' hu hlex hmid)

/-! ## (5) Residual6 and the wiring -/

/-- `OffBandT2Residual5` with the Q45-Half disjunct cut down to the two codim-2 pieces of the `K+, 1 < s` arm:
the tie `ResB2T` and the adjacent S2 pair of `ResJ0b` with the J0 lex tilt failing (the Q45 facts are kept). -/
def OffBandT2Residual6 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ((⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) ∨
        (⟪x 5, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫) ∨
        (⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧
          ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫)) →
      (OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 ∨
        (T24.Q45HalfPred F ∧ T24.Q45.Q45Special' F ∧
          frameY x 1 0 2 6 4 0 < frameY x 1 0 2 6 3 0 ∧
          0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t ∧ kOm x < 0 ∧ 1 < s ∧
          (ResB2T x s ∨
            (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧
              ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))))) → ¬ HasInwardMotion (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual5_of_residual6 (h : OffBandT2Residual6) : OffBandT2Residual5 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat hQ5 hNR
  rcases hQ5 with hτ0 | ⟨hQ, hSp, hap⟩
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl hτ0) hNR
  by_cases hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0
  · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat (Or.inl hτ0) hNR
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hs1 := s_gt_one_T2 hdom hT hg' hσ
  have hσB := sigB_of_sigma F H hσ
  have hτp : 0 < OffBandT2Wire.tauB (frameY x 1 0 2 6) s t :=
    lt_of_le_of_ne (tau_of_T2 hdom hst hσ) (Ne.symm hτ0)
  have hE := frameE_det_ne_of_fac F
  obtain ⟨-, -, hkY⟩ := kJY_neg H hσB hτp
  have hk : kOm x < 0 := kJ_Omega_neg hE H hkY
  have hst' : 1 < s + t := by linarith [H.hst]
  have ha34 : ⟪F.N 5, x 3 - x 4⟫ < 0 := ((hQ s t C.hs C.ht hst' C.hx3).1 hk).2 hs1
  have hc1 := c1_lt_frame H hap hs1
  suffices hR : HasInwardMotion (univ.image x) ∨ (ResB2T x s ∨
      (ResJ0b F s ∧ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) ∧ ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0))) by
    rcases hR with hR | hR
    · exact absurd hR hNR
    · exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hpat
        (Or.inr ⟨hQ, hSp, hap, hτp, hk, hs1, hR⟩) hNR
  by_cases h6hi : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
  · by_cases hlex : HlexB2 x
    · exact Or.inl (q45_B2_cell F ha34 s t C.ht C.hx3 hs1 hlex)
    · exact Or.inr (Or.inl ⟨hk, hs1, h6hi, hlex, tieB2_of_not_hlex h6hi hlex⟩)
  have h6lo : min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ :=
    not_le.mp h6hi
  by_cases hLo : LociJ0 F (Q45S2LocusJ0_e34 x)
  · rcases j0b_close F ha34 s t C.hs C.ht hst' C.hx3 ⟨hk, hs1, h6lo, hLo⟩ hc1 with hR | hR
    · exact Or.inl hR
    · exact Or.inr (Or.inr ⟨⟨hk, hs1, h6lo, hLo⟩, hR⟩)
  simp only [LociJ0, not_or] at hLo
  obtain ⟨hs3, hs4, hs2⟩ := hLo
  exact Or.inl (Minimality.FaceChord.hasInwardMotion_of_faceChordView F
    (q45_Kplus_s_gt_one F ha34 s t C.hs C.ht hst' C.hx3 hk hs1 h6lo (not_not.mp hs2) hs3 (not_not.mp hs4)))

end Minimality.OffBandT2Res6
