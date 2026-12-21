module

public import Minimality.Type29WallPVE
public import Minimality.Type29WallHKClose

/-!
# Type 29: the lex-view wall `WallXLexN` (Astra A190 §2, case (14))

On the main side with `b ≤ a t`, `p₀ = b(1-k) + e(1-h) < 0`, `1 < b + h` and `c ≤ a`, the lex view
`(X, -Y, -Z)` on the rim `0512` (`U = {2,…,8}`, `Dn = {0,1}`) is a `LexAny29` view.
-/

@[expose] public section

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.H21 Minimality.H29S Minimality.H29K1 Minimality.H29TM
open Minimality.H29 Minimality.H29.SlabT Minimality.H29.QuadView Minimality.H29.StageG Minimality.H29.StageGL5
open Minimality.H29.SlidePerp Minimality.H29.RimCerts Minimality.H29.Extent Minimality.ArcView
open Minimality.H29.Edge34 Minimality.H29.Planes Minimality.H29.RimH Minimality.EdgeTie
open Minimality.H29.Transport Minimality.SVC Minimality.SVCC Minimality.LexCell

namespace Minimality.H29.WallXLex

variable {x : Fin 7 → ℝ³}

def WallXLexN (N : NF29 x) : Prop :=
  1 < N.s →
  -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 →
  -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
  N.t * -N.a2 ≠ N.s * -N.b2 →
  (1 - N.b0) * (1 + -N.a2 - N.h2) ≠ (-N.a0 - N.h0) * -N.b2 →
  N.b0 ≤ -N.a0 * N.t →
  N.b0 * (1 - N.h2) + -N.b2 * (1 - N.h0) < 0 →
  1 < N.b0 + N.h0 →
  -N.a2 ≤ -N.a0 →
  False

/-- Strict lexicographic key inequality from a weak first level and a strict second level on ties. -/
theorem lexKey_lt_of {q q2 q3 u v : ℝ³} (h1 : ⟪u, q⟫ ≤ ⟪v, q⟫)
    (h2 : ⟪u, q⟫ = ⟪v, q⟫ → ⟪u, q2⟫ < ⟪v, q2⟫) :
    lexKey u q q2 q3 < lexKey v q q2 q3 := by
  rw [lexKey, lexKey, Prod.Lex.lt_iff]
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    rw [Prod.Lex.lt_iff]
    exact Or.inl (h2 h)

/-- **Rim `0512`**: outward signs `U = {2,…,8}`, `Dn = {0,1}`; depth `5 < 1` (lex) and `0 < 2` at `q`. -/
theorem rim0512 (N : NF29 x) {q q2 q3 : ℝ³}
    (f0 : ⟪(s0x_fac29 N.facets).N 0, q⟫ < 0)
    (f1 : ⟪(s0x_fac29 N.facets).N 1, q⟫ < 0)
    (f2 : 0 < ⟪(s0x_fac29 N.facets).N 2, q⟫)
    (f3 : 0 < ⟪(s0x_fac29 N.facets).N 3, q⟫)
    (f4 : ⟪(s0x_fac29 N.facets).N 4, q⟫ = 0) (f4' : 0 < ⟪(s0x_fac29 N.facets).N 4, q2⟫)
    (f5 : ⟪(s0x_fac29 N.facets).N 5, q⟫ = 0) (f5' : ⟪(s0x_fac29 N.facets).N 5, q2⟫ = 0)
    (f5'' : 0 < ⟪(s0x_fac29 N.facets).N 5, q3⟫)
    (f6 : 0 < ⟪(s0x_fac29 N.facets).N 6, q⟫)
    (f7 : 0 < ⟪(s0x_fac29 N.facets).N 7, q⟫)
    (f8 : 0 < ⟪(s0x_fac29 N.facets).N 8, q⟫)
    (z51 : lexKey (x 5) q q2 q3 < lexKey (x 1) q q2 q3)
    (z02 : ⟪x 0, q⟫ < ⟪x 2, q⟫) :
    LexAny29 (s0x_fac29 N.facets) := by
  by_contra hn
  set F := s0x_fac29 N.facets with hF
  obtain ⟨i, j, l, r, hij, hjl, hlr, hr4, hc⟩ := exists_sep F hn (k := 4) (by norm_num)
    (c := (![0, 5, 1, 2] : ZMod 4 → Fin 7))
    (by have h : Function.Injective (![0, 5, 1, 2] : Fin 4 → Fin 7) := by decide
        exact h) (U := {2, 3, 4, 5, 6, 7, 8}) (Dn := {0, 1})
    (by unfold S0xCycUD; decide) q q2 q3
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl f2
        | exact Or.inl f3
        | exact Or.inr ⟨f4, Or.inl f4'⟩
        | exact Or.inr ⟨f5, Or.inr ⟨f5', f5''⟩⟩
        | exact Or.inl f6
        | exact Or.inl f7
        | exact Or.inl f8)
    (by
      intro m hm
      fin_cases m <;> first
        | exact absurd hm (by decide)
        | exact Or.inl (neg_pos.2 f0)
        | exact Or.inl (neg_pos.2 f1))
  have hcase : i = 0 ∧ j = 1 ∧ l = 2 ∧ r = 3 := by omega
  rcases hcase with ⟨rfl, rfl, rfl, rfl⟩
  rcases hc with hc | hc <;>
  · obtain ⟨m1, m2, m3, m4⟩ := key_of_not_clause hc
    have b1 := key_base m1; have b2 := key_base m2; have b3 := key_base m3; have b4 := key_base m4
    simp at b1 b2 b3 b4 m1 m2 m3 m4
    first
    | exact absurd z51 (not_lt.2 m1)
    | exact absurd z51 (not_lt.2 m2)
    | exact absurd z51 (not_lt.2 m3)
    | exact absurd z51 (not_lt.2 m4)
    | linarith

/-- Scalar part: `w = Z.Y - X.Y > 0` from `Y.T ≤ 0`, `U.Y ≥ 0` and the letters. -/
theorem w_pos {a h c e k s t nu v YY : ℝ}
    (ha : h < a) (hh : 0 < h) (hs : 1 < s) (hk : k ≤ c)
    (hsa : h * s < a) (hJ : 0 < t * (1 + c - k) - (s - 1) * e) (hYY : 0 < YY)
    (hYT : 0 ≤ a * (1 + c - k) * nu - h * (1 + c - k) * v + (a - h) * e * YY)
    (hUY : 0 ≤ v - s * nu - t * YY) : 0 < v - nu := by
  by_contra hw
  push Not at hw
  have hg : 0 < 1 + c - k := by linarith
  have hnu : (s - 1) * nu ≤ -(t * YY) := by nlinarith
  have p1 := mul_nonneg (mul_nonneg hg.le hh.le) hUY
  have p2 : 0 ≤ (1 + c - k) * (a - h * s) * (s - 1) := by
    have : 0 < a - h * s := by linarith
    positivity
  have p3 := mul_le_mul_of_nonneg_left hnu (mul_nonneg hg.le (by linarith : (0:ℝ) ≤ a - h * s))
  have p4 := mul_nonneg (by linarith : (0:ℝ) ≤ s - 1) (add_nonneg hYT p1)
  have p5 := mul_pos (mul_pos (by linarith : (0:ℝ) < a - h) hJ) hYY
  nlinarith

/-- Scalar part: `O.X < A.X`. -/
theorem ox_lt {a b h c e k i j nu : ℝ} (hca : c ≤ a) (hb : 0 < b) (he : 0 < e) (hhk : h < k)
    (hi : 0 ≤ i) (hj : 0 < j) (hnu : nu ≤ 0) :
    (-a * i + b * nu + h * j) < (-c * i - e * nu + k * j) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hca) hi, mul_nonneg (add_pos hb he).le (neg_nonneg.2 hnu),
    mul_pos (sub_pos.2 hhk) hj]

theorem wallXLex_of (N : NF29 x) (hN : IsNopert (univ.image x)) (hD : StageGDomain N)
    (ht : N.t < 1)
    (hMH : ChamberMH.WallMHN N) (hA : ChamberHA.WallHAN N)
    (hOS : 1 ≤ N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → -N.a0 * (N.h2 - 1) < N.h0 * -N.a2 →
      (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) < N.s * (N.h0 * (1 + -N.b2) - N.h2 * (1 - N.b0)))
    (hCK : 1 < N.s → -N.a0 * (1 - N.h2) - -N.a2 * (1 - N.h0) < 0 → N.h2 ≤ -N.a2)
    (hGN : WallA185.WallGNN N) (hCR : CoreRows.CoreRowsN N) :
    WallXLexN N := by
  intro hs hq hJ htcse hm1ne hbt hp0 hbh hca
  have H : Cvx (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t := cvx_of N hD.ha2 hD.hb0
  have LtN : Lt N (-N.a0) N.b0 N.h0 (-N.a2) (-N.b2) N.h2 N.s N.t :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h1 : N.h0 ≤ 1 := Minimality.SlabH0.h0_le_one N hN hD
  have hhk : N.h0 < N.h2 := Edge34.hk_of H h1 hq
  have hha : N.h0 < -N.a0 := hA.ha (by linarith) hhk
  have hHM : N.h2 * N.b0 + N.h0 * -N.b2 < -N.a0 * -N.b2 + N.b0 * -N.a2 := by
    have := hMH hs.le (by linarith) hhk; linarith [mul_comm N.b0 N.h2]
  have hordS : (1 - N.t) * (N.h2 * -N.a0 - N.h0 * -N.a2) <
      N.s * (N.h2 * N.b0 + N.h0 * -N.b2 - N.h2 + N.h0) := by
    have := hOS hs.le hq hJ; linarith
  have hCP := WallGN.CP_nonpos N hN hD.hOB LtN H hs ht hhk hha hHM hordS
  have hck : N.h2 ≤ -N.a2 := hCK hs hq
  have hsa : N.h0 * N.s < -N.a0 := (hGN hs hq hJ).2
  have hh0 : 0 < N.h0 := H.hh
  have hYY : 0 < ⟪x 5 - x 1, x 5 - x 1⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (N.inj.ne (by decide)))
  have hC := hCR hs hq hJ htcse hm1ne
  dsimp only at hC
  obtain ⟨hYT, hUY, -, -, -, -, -, -, -, -, -, hv, -, -⟩ := hC
  have eO : x 0 - x 1 = N.a0 • (x 4 - x 1) + N.b0 • (x 5 - x 1) + N.h0 • (x 3 - x 1) := by
    rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eA : x 2 - x 1 = N.a2 • (x 4 - x 1) + N.b2 • (x 5 - x 1) + N.h2 • (x 3 - x 1) := by
    rw [N.x2, N.x1, N.x3, N.x4, N.x5]; simp only [nfP]; module
  have eC : x 5 - x 6 = (-N.s) • (x 4 - x 1) + (1 - N.t) • (x 5 - x 1) := by
    rw [N.x1, N.x4, N.x5, N.x6]; simp only [nfP]; module
  have eP : x 3 - x 4 = (x 3 - x 1) + (-1 : ℝ) • (x 4 - x 1) := by module
  have eU : x 3 - x 6 = (x 3 - x 1) + (-N.s) • (x 4 - x 1) + (-N.t) • (x 5 - x 1) := by
    rw [N.x1, N.x3, N.x4, N.x5, N.x6]; simp only [nfP]; module
  -- the three view vectors, as `Y N` vectors, before `set` hides them
  have eq1 : x 4 - x 1 = Y N (-1) 0 0 := by simp only [Y]; module
  have eq2 : -(x 5 - x 1) = Y N 0 1 0 := by simp only [Y]; module
  have eq3 : -(x 3 - x 1) = Y N 0 0 1 := by simp only [Y]; module
  have F1 := fun i => inner_N_Y LtN (-1) 0 0 i
  have F2 := fun i => inner_N_Y LtN 0 1 0 i
  have F3 := fun i => inner_N_Y LtN 0 0 1 i
  rw [← eq1] at F1; rw [← eq2] at F2; rw [← eq3] at F3
  set X := x 4 - x 1 with hX
  set Y := x 5 - x 1 with hY
  set Z := x 3 - x 1 with hZ
  have hAX : ⟪x 2 - x 1, X⟫ = N.a2 * ⟪X, X⟫ + N.b2 * ⟪X, Y⟫ + N.h2 * ⟪X, Z⟫ := by
    rw [eA]; simp only [inner_add_left, real_inner_smul_left, real_inner_comm X Y]
    rw [real_inner_comm X Z]
  have hOX : ⟪x 0 - x 1, X⟫ = N.a0 * ⟪X, X⟫ + N.b0 * ⟪X, Y⟫ + N.h0 * ⟪X, Z⟫ := by
    rw [eO]; simp only [inner_add_left, real_inner_smul_left, real_inner_comm X Y]
    rw [real_inner_comm X Z]
  have hCPe : ⟪x 5 - x 6, x 3 - x 4⟫ = (1 - N.t) * (⟪Z, Y⟫ - ⟪X, Y⟫) - N.s * (⟪X, Z⟫ - ⟪X, X⟫) := by
    rw [eC, eP]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm X Y, real_inner_comm Z Y]
    ring
  have hUYe : ⟪x 3 - x 6, Y⟫ = ⟪Z, Y⟫ - N.s * ⟪X, Y⟫ - N.t * ⟪Y, Y⟫ := by
    rw [eU]; simp only [inner_add_left, real_inner_smul_left]; ring
  have hYTe : ⟪Y, TT x (-N.a0) N.h0 (-N.a2) (-N.b2) N.h2⟫ =
      N.h0 * (1 + -N.a2 - N.h2) * ⟪Z, Y⟫ - -N.a0 * (1 + -N.a2 - N.h2) * ⟪X, Y⟫
        - -N.b2 * (-N.a0 - N.h0) * ⟪Y, Y⟫ := by
    unfold TT
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_comm Z Y, real_inner_comm X Y]
  rw [hUYe] at hUY
  rw [hYTe] at hYT
  rw [hCPe] at hCP
  have hnu : ⟪X, Y⟫ ≤ 0 := by
    have hvZ : -N.a0 * ⟪Z, Y⟫ ≤ N.b0 * ⟪Y, Y⟫ := hv
    have ha0 : (0:ℝ) < -N.a0 := by linarith
    have q := mul_nonneg ha0.le hUY
    have h2 : (N.b0 - -N.a0 * N.t) * ⟪Y, Y⟫ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hYY.le
    have h3 : -N.a0 * N.s * ⟪X, Y⟫ ≤ 0 := by linarith
    by_contra hc
    push Not at hc
    have := mul_pos (mul_pos ha0 (by linarith : (0:ℝ) < N.s)) hc
    linarith
  have hw : 0 < ⟪Z, Y⟫ - ⟪X, Y⟫ :=
    w_pos (a := -N.a0) (c := -N.a2) (e := -N.b2) (k := N.h2) (s := N.s) (t := N.t)
      hha hh0 hs hck hsa H.x2F7 hYY (by linarith) hUY
  have hXX : 0 ≤ ⟪X, X⟫ := real_inner_self_nonneg
  have hXZ : 0 < ⟪X, Z⟫ := by
    have : 0 < N.s * (⟪X, Z⟫ - ⟪X, X⟫) := by nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - N.t) hw]
    have := pos_of_mul_pos_right this (by linarith : (0:ℝ) ≤ N.s) |> fun h => h
    linarith
  have hOA := ox_lt (a := -N.a0) (b := N.b0) (h := N.h0) (c := -N.a2) (e := -N.b2) (k := N.h2)
    (i := ⟪X, X⟫) (j := ⟪X, Z⟫) (nu := ⟪X, Y⟫) hca H.hb H.he hhk hXX hXZ hnu
  refine hN.2 (Minimality.Gen.lexAny_isRupert _ N.inj
    (rim0512 N (q := X) (q2 := -Y) (q3 := -Z) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · rw [F1 0, ffp_0]; refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_
    nlinarith [mul_pos H.hk H.hb, mul_pos H.hh H.he]
  · rw [F1 1, ffp_1]; refine mul_neg_of_pos_of_neg (stageG_D2pos N) ?_; linarith [H.hh]
  · rw [F1 2, ffp_2]; refine mul_pos (stageG_D2pos N) ?_; linarith
  · rw [F1 3, ffp_3]; refine mul_pos (stageG_D2pos N) ?_; linarith
  · rw [F1 4, ffp_4]; simp
  · rw [F2 4, ffp_4]; exact mul_pos (stageG_D2pos N) (by simpa using H.hk)
  · rw [F1 5, ffp_5]; simp
  · rw [F2 5, ffp_5]; simp
  · rw [F3 5, ffp_5]; exact mul_pos (stageG_D2pos N) (by simp)
  · rw [F1 6, ffp_6]; exact mul_pos (stageG_D2pos N) (by simpa using H.he)
  · rw [F1 7, ffp_7]; exact mul_pos (stageG_D2pos N) (by simpa using H.ht)
  · rw [F1 8, ffp_8]; exact mul_pos (stageG_D2pos N) (by simp; linarith)
  · have d5 : ⟪Y, X⟫ = ⟪x 5, X⟫ - ⟪x 1, X⟫ := inner_sub_left _ _ _
    have d5' : ⟪Y, -Y⟫ = ⟪x 5, -Y⟫ - ⟪x 1, -Y⟫ := inner_sub_left _ _ _
    have d5'' : ⟪Y, -Y⟫ = -⟪Y, Y⟫ := inner_neg_right _ _
    refine lexKey_lt_of ?_ (fun _ => ?_)
    · rw [real_inner_comm] at d5; linarith
    · linarith
  · have d0 : ⟪x 0 - x 1, X⟫ = ⟪x 0, X⟫ - ⟪x 1, X⟫ := inner_sub_left _ _ _
    have d2 : ⟪x 2 - x 1, X⟫ = ⟪x 2, X⟫ - ⟪x 1, X⟫ := inner_sub_left _ _ _
    linarith

end Minimality.H29.WallXLex
