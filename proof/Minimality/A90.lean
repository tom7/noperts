module

public import Minimality.A89
public import Minimality.A88

@[expose] public section

set_option autoImplicit false

/-!
# A90: wall, `V > U`, `1 <= t` (Astra A88 sec. 1-2)  -- SKELETON

`A83` is a scratch copy of A83 whose `Ctx` has no `ht : t < 1` (scD_n6/n8/scD_of/raw_gaps take it as argument).
New leaf `ResRefl5` : only `V <= U` remains.
-/

namespace Minimality.A90

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.WallEdges (lam dlt F4 F5 L4 L5 K4)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
/-! ## lexIneq04625 helpers: facet rows and depth identities at the pencil `T(y) = W - y I` -/

theorem fW (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, WallEdges.Wv x⟫ =
      (F.f k (x 3) - F.f k (x 2)) - WallEdges.lam x * (F.f k (x 6) - F.f k (x 2)) := by
  unfold WallEdges.Wv
  rw [inner_sub_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

theorem fT (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (y : ℝ) :
    ⟪F.N k, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
      (F.f k (x 3) - F.f k (x 2)) - WallEdges.lam x * (F.f k (x 6) - F.f k (x 2)) -
        y * (F.f k (x 0) - F.f k (x 2)) := by
  rw [inner_sub_right, real_inner_smul_right, fW, F.inner_sub]

theorem fCoord (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    F.f k (x 3) - F.f k (x 1) = oblX0 x 3 * (F.f k (x 0) - F.f k (x 1)) +
      oblX2 x 3 * (F.f k (x 2) - F.f k (x 1)) + oblX6 x 3 * (F.f k (x 6) - F.f k (x 1)) := by
  have h := congrArg (fun w => ⟪F.N k, w⟫) (Minimality.Cell2LC.hrep x F 3)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
  exact h

private theorem pEta {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S) : 1 - S.lam < S.p := by
  have := k.k1; have := a.eR; have := a.hκ0; have := a.hmL; have := b.hv01; have := b.hv0v
  linarith

private theorem facetSigns (c : Ctx x F s t) {y : ℝ} (hy0 : 0 < y) (hyη : y ≤ 1 - WallEdges.lam x)
    (hyp : y < oblX0 x 3) :
    ⟪F.N 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧ ⟪F.N 1, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧
    ⟪F.N 2, WallEdges.Wv x - y • (x 0 - x 2)⟫ = 0 ∧ 0 < ⟪F.N 3, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧
    ⟪F.N 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧ ⟪F.N 5, WallEdges.Wv x - y • (x 0 - x 2)⟫ < 0 ∧
    0 < ⟪F.N 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧ 0 < ⟪F.N 7, WallEdges.Wv x - y • (x 0 - x 2)⟫ ∧
    0 < ⟪F.N 8, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
  have a := scA_of c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hK4 : 0 ≤ WallEdges.K4 x := by
    have h := a.hκ0
    change 0 ≤ WallEdges.K4 x / WallEdges.F4 x at h
    by_contra hn; push Not at hn
    have := div_neg_of_neg_of_pos hn hF4; linarith
  have hlam : 0 < WallEdges.lam x := by
    have h1 := a.hm; have h2 := a.hmL
    change 0 < WallEdges.mm x at h1
    change WallEdges.mm x ≤ WallEdges.lam x at h2
    linarith
  have hl1 : WallEdges.lam x < 1 := a.hl1
  have hhh : 0 < WallEdges.hh x := a.hh
  have hhd : WallEdges.hh x = oblX6 x 3 - WallEdges.lam x := rfl
  have iv4 : ∀ k : Fin 9, F.f k (x 4) - F.f k (x 2) =
      WallEdges.F4 x * ⟪F.N k, WallEdges.Wv x⟫ + WallEdges.L4 x * (F.f k (x 0) - F.f k (x 2)) +
        (WallEdges.K4 x - WallEdges.L4 x + 1) * (F.f k (x 6) - F.f k (x 2)) := by
    intro k
    have h := congrArg (fun w => ⟪F.N k, w⟫) (vec4 c)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    exact h
  have iv5 : ∀ k : Fin 9, F.f k (x 5) - F.f k (x 2) =
      WallEdges.F5 x * ⟪F.N k, WallEdges.Wv x⟫ + WallEdges.L5 x * (F.f k (x 0) - F.f k (x 2)) := by
    intro k
    have h := congrArg (fun w => ⟪F.N k, w⟫) (vec5 c)
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at h
    linarith
  have hη : 0 ≤ 1 - WallEdges.lam x - y := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 := fCoord F 0
    have z0 := F.zero 0 0 (by decide); have z1 := F.zero 0 1 (by decide); have z2 := F.zero 0 2 (by decide)
    have g6 := F.neg 0 6 (by decide)
    rw [z0, z1, z2] at h3
    rw [fT, z0, z2]
    have e : F.f 0 (x 3) = oblX6 x 3 * F.f 0 (x 6) := by linear_combination h3
    rw [e]
    nlinarith only [mul_pos hhh (neg_pos.2 g6), hy0, hhh, g6, hyη, hlam, hhd]
  · have h4 := iv4 1
    have z0 := F.zero 1 0 (by decide); have z6 := F.zero 1 6 (by decide); have z4 := F.neg 1 4 (by decide)
    have g2 := F.neg 1 2 (by decide)
    have hW := fW (x := x) F 1
    rw [z0, z6] at h4
    rw [z6] at hW
    have key : WallEdges.F4 x * (⟪F.N 1, WallEdges.Wv x⟫ + y * F.f 1 (x 2)) =
        F.f 1 (x 4) + WallEdges.K4 x * F.f 1 (x 2) + WallEdges.F4 x * y * F.f 1 (x 2) := by
      linear_combination (-1 : ℝ) * h4
    have hneg : WallEdges.F4 x * (⟪F.N 1, WallEdges.Wv x⟫ + y * F.f 1 (x 2)) < 0 := by
      rw [key]
      linarith only [mul_nonneg hK4 (neg_nonneg.2 g2.le), mul_pos (mul_pos hF4 hy0) (neg_pos.2 g2),
        z4, hK4, g2, hF4, hy0]
    have := neg_of_mul_neg_right hneg hF4.le
    rw [fT, z0, z6]
    rw [hW] at this
    linarith
  · have h5 := iv5 2
    have z0 := F.zero 2 0 (by decide); have z2 := F.zero 2 2 (by decide); have z5 := F.zero 2 5 (by decide)
    rw [z0, z2, z5] at h5
    have : ⟪F.N 2, WallEdges.Wv x⟫ = 0 := by
      have h6 : WallEdges.F5 x * ⟪F.N 2, WallEdges.Wv x⟫ = 0 := by linarith
      rcases mul_eq_zero.1 h6 with h | h
      · exact absurd h hF5.ne'
      · exact h
    rw [inner_sub_right, real_inner_smul_right, F.inner_sub, this, z0, z2]; ring
  · have z0 := F.zero 3 0 (by decide); have z3 := F.zero 3 3 (by decide)
    have g2 := F.neg 3 2 (by decide); have g6 := F.neg 3 6 (by decide)
    rw [fT, z0, z3]
    linarith only [mul_nonneg hη (neg_nonneg.2 g2.le), mul_pos hlam (neg_pos.2 g6), hη, g2, hlam,
      g6]
  · have h4 := iv4 4
    have z0 := F.zero 4 0 (by decide); have z6 := F.zero 4 6 (by decide); have z4 := F.zero 4 4 (by decide)
    have g2 := F.neg 4 2 (by decide)
    have hW := fW (x := x) F 4
    rw [z0, z6, z4] at h4
    rw [z6] at hW
    have key : WallEdges.F4 x * (⟪F.N 4, WallEdges.Wv x⟫ + y * F.f 4 (x 2)) =
        WallEdges.K4 x * F.f 4 (x 2) + WallEdges.F4 x * y * F.f 4 (x 2) := by
      linear_combination (-1 : ℝ) * h4
    have hneg : WallEdges.F4 x * (⟪F.N 4, WallEdges.Wv x⟫ + y * F.f 4 (x 2)) < 0 := by
      rw [key]
      linarith only [mul_nonneg hK4 (neg_nonneg.2 g2.le), mul_pos (mul_pos hF4 hy0) (neg_pos.2 g2),
        hK4, g2, hF4, hy0]
    have := neg_of_mul_neg_right hneg hF4.le
    rw [fT, z0, z6]
    rw [hW] at this
    linarith
  · have h3 := fCoord F 5
    have z1 := F.zero 5 1 (by decide); have z2 := F.zero 5 2 (by decide); have z6 := F.zero 5 6 (by decide)
    have g0 := F.neg 5 0 (by decide)
    rw [z1, z2, z6] at h3
    rw [fT, z2, z6]
    have e : F.f 5 (x 3) = oblX0 x 3 * F.f 5 (x 0) := by linear_combination h3
    rw [e]
    linarith only [mul_pos (sub_pos.2 hyp) (neg_pos.2 g0), hyp, g0]
  · have z2 := F.zero 6 2 (by decide); have z3 := F.zero 6 3 (by decide)
    have g0 := F.neg 6 0 (by decide); have g6 := F.neg 6 6 (by decide)
    rw [fT, z2, z3]
    linarith only [mul_pos hlam (neg_pos.2 g6), mul_pos hy0 (neg_pos.2 g0), hlam, g6, hy0, g0]
  · have z2 := F.zero 7 2 (by decide); have z3 := F.zero 7 3 (by decide); have z6 := F.zero 7 6 (by decide)
    have g0 := F.neg 7 0 (by decide)
    rw [fT, z2, z3, z6]
    linarith only [mul_pos hy0 (neg_pos.2 g0), hy0, g0]
  · have z3 := F.zero 8 3 (by decide); have z6 := F.zero 8 6 (by decide)
    have g0 := F.neg 8 0 (by decide); have g2 := F.neg 8 2 (by decide)
    rw [fT, z3, z6]
    linarith only [mul_nonneg hη (neg_nonneg.2 g2.le), mul_pos hy0 (neg_pos.2 g0), hη, g2, hy0, g0]

theorem gI' (F : S0xFac 9 s0x_S24 x) {u v : ℝ³} (a b c a' b' c' : ℝ)
    (hu : u = a • WallEdges.Wv x + b • (x 0 - x 2) + c • (x 6 - x 2))
    (hv : v = a' • WallEdges.Wv x + b' • (x 0 - x 2) + c' • (x 6 - x 2)) :
    ⟪u, v⟫ = a * a' * QQ x + (a * b' + b * a') * (-WallEdges.dlt x) + (b * b') * (PP x + th x * WallEdges.chi x) +
      (b * c' + c * b') * WallEdges.chi x + c * c' * DD x := by
  rw [hu, hv]; exact gI F a b c a' b' c'

theorem x46 (c : Ctx x F s t) : x 4 - x 6 = WallEdges.F4 x • WallEdges.Wv x + WallEdges.L4 x • (x 0 - x 2) +
    (WallEdges.K4 x - WallEdges.L4 x) • (x 6 - x 2) := by
  have := vec4 c
  rw [show x 4 - x 6 = (x 4 - x 2) - (x 6 - x 2) by abel, this]; module

private theorem depthIds (c : Ctx x F s t) (y : ℝ) :
    ⟪x 2 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ = y * WallEdges.chi x ∧
    ⟪x 6 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ = y * (⟪x 0 - x 2, x 0 - x 2⟫ - WallEdges.chi x) ∧
    ⟪x 5 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
      WallEdges.F5 x * QQ x + y * (1 - WallEdges.L5 x) * ⟪x 0 - x 2, x 0 - x 2⟫ ∧
    ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
      WallEdges.F4 x * QQ x - y * (WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ +
        (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x) ∧
    ⟪x 4 - x 6, x 0 - x 2⟫ = WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ +
        (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x := by
  have hT : WallEdges.Wv x - y • (x 0 - x 2) = (1:ℝ) • WallEdges.Wv x + (-y) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by
    module
  have hI : x 0 - x 2 = (0:ℝ) • WallEdges.Wv x + (1:ℝ) • (x 0 - x 2) + (0:ℝ) • (x 6 - x 2) := by module
  have d0 := dlt_zero c
  have ai := en_AA F
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gI' F 0 0 (-1) 1 (-y) 0 (by module) hT, d0]; ring
  · rw [gI' F 0 (-1) 1 1 (-y) 0 (by module) hT, d0, ai]; ring
  · rw [gI' F (WallEdges.F5 x) (WallEdges.L5 x - 1) 0 1 (-y) 0
      (by rw [show x 5 - x 0 = (x 5 - x 2) - (x 0 - x 2) by abel, vec5 c]; module) hT, d0, ai]; ring
  · rw [gI' F (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x - WallEdges.L4 x) 1 (-y) 0 (x46 c) hT, d0, ai]
    ring
  · rw [gI' F (WallEdges.F4 x) (WallEdges.L4 x) (WallEdges.K4 x - WallEdges.L4 x) 0 1 0 (x46 c) hI, d0, ai]
    ring

private theorem X_id (c : Ctx x F s t) :
    WallEdges.L4 x * ⟪x 0 - x 2, x 0 - x 2⟫ + (WallEdges.K4 x - WallEdges.L4 x) * WallEdges.chi x =
      WallEdges.F4 x * DD x * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  simp only [sdOf, A54.D4, enKa, th]
  field_simp
  ring

/-- the core: `X > 0` and `Q <= η X` give a lex silhouette (`y = Q / X`). -/
private theorem core04625 (c : Ctx x F s t) (hR0 : 0 < (sdOf x).R0)
    (hX : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)
    (hQ : (sdOf x).Q ≤ (1 - (sdOf x).lam) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)) :
    False := by
  have hL : ¬ Gen.LexAny F := c.N.1.2.1.1.2.2.2.1
  have a := scA_of c
  have b := sc6_of c
  have k := sc10_of c
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hDD := DD_pos F
  set X := (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ with hXdef
  have hP : 0 < (sdOf x).P := by
    rw [a.eP]; exact add_pos_of_nonneg_of_pos a.hR0 (mul_pos a.hθ0 (sub_pos.2 a.hθ1))
  have hQpos : 0 < (sdOf x).Q := by rw [a.eQ]; exact mul_pos (mul_pos a.hp a.hd0) hP
  set y := (sdOf x).Q / X with hy
  have hy0 : 0 < y := div_pos hQpos hX
  have hyX : y * X = (sdOf x).Q := div_mul_cancel₀ _ hX.ne'
  have hyη : y ≤ 1 - WallEdges.lam x := by
    rw [hy, div_le_iff₀ hX]; exact hQ
  have hηp := pEta a b k
  have hyp : y < oblX0 x 3 := lt_of_le_of_lt hyη hηp
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := facetSigns c hy0 hyη hyp
  obtain ⟨d26, d60, d50, d46, d46I⟩ := depthIds c y
  have hχ : 0 < WallEdges.chi x := by
    have := A54.th_pos W
    have h : th x = WallEdges.chi x / DD x := rfl
    rw [h] at this
    exact (div_pos_iff_of_pos_right hDD).1 this
  have hHq : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ := by
    have := a.hH
    change 0 < ⟪x 0 - x 2, x 0 - x 2⟫ / DD x at this
    exact (div_pos_iff_of_pos_right hDD).1 this
  have hR0' : 0 < ⟪x 0 - x 2, x 0 - x 2⟫ - WallEdges.chi x := by
    have h := hR0
    change 0 < ⟪x 0 - x 2, x 0 - x 2⟫ / DD x - th x at h
    have h2 : th x = WallEdges.chi x / DD x := rfl
    rw [h2, ← sub_div] at h
    exact (div_pos_iff_of_pos_right hDD).1 h
  have hXid := X_id c
  have hXpos : 0 < ⟪x 4 - x 6, x 0 - x 2⟫ := by
    rw [d46I, hXid]; exact mul_pos (mul_pos hF4 hDD) hX
  have hu0 := sc_u0 a b
  have hL5 : 0 < 1 - WallEdges.L5 x := by
    have h : (sdOf x).u = (1 - WallEdges.L5 x) / WallEdges.F5 x := rfl
    have := hu0; rw [h] at this
    exact (div_pos_iff_of_pos_right hF5).1 this
  have hQQ : 0 ≤ QQ x := real_inner_self_nonneg
  have e46 : ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ = 0 := by
    rw [d46, hXid]
    have hq : (sdOf x).Q = QQ x / DD x := rfl
    have : y * (WallEdges.F4 x * DD x * X) = WallEdges.F4 x * DD x * (y * X) := by ring
    rw [this, hyX, hq]; field_simp; ring
  have z04 : ⟪x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have h1 : ⟪x 4 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ =
        ⟪x 4 - x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ + ⟪x 6 - x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
      rw [← inner_add_left]; congr 1; abel
    rw [e46, d60] at h1
    rw [inner_sub_left] at h1
    have := mul_pos hy0 hR0'
    linarith only [h1, this]
  have z46 : ⟪x 4, WallEdges.Wv x - y • (x 0 - x 2)⟫ ≤ ⟪x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have := e46; rw [inner_sub_left] at this; linarith
  have z62 : ⟪x 6, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 2, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    have := d26; rw [inner_sub_left] at this
    have := mul_pos hy0 hχ
    linarith
  have z05 : ⟪x 0, WallEdges.Wv x - y • (x 0 - x 2)⟫ < ⟪x 5, WallEdges.Wv x - y • (x 0 - x 2)⟫ := by
    rw [inner_sub_left] at d50
    linarith only [d50, mul_pos (mul_pos hy0 hL5) hHq, mul_nonneg hF5.le hQQ]
  have hd46 : ⟪x 4, x 2 - x 0⟫ < ⟪x 6, x 2 - x 0⟫ := by
    have h : ⟪x 4 - x 6, x 2 - x 0⟫ = -⟪x 4 - x 6, x 0 - x 2⟫ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [inner_sub_left] at h
    linarith
  have hn2e : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have hn2d : ⟪F.N 2, x 2 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
  apply hL
  refine gen_closer F rimP (by norm_num) rimP_inj {3, 6, 7, 8} {0, 1, 2, 4, 5} rimP_cyc
    (WallEdges.Wv x - y • (x 0 - x 2)) (x 2 - x 0) (x 6 - x 2) ?_ ?_ prsLow4 ?_ prs_ok.1
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact lp_pos s3
    · exact lp_pos s6
    · exact lp_pos s7
    · exact lp_pos s8
  · intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact lp_neg s0
    · exact lp_neg s1
    · exact lp_tie2 (by rw [s2]; simp) (by rw [hn2d]; simp) (by linarith)
    · exact lp_neg s4
    · exact lp_neg s5
  · intro p hp
    simp only [prsLow4, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ll_of_lt z04
    · exact ll_of_le_tie z46 hd46
    · exact ll_of_lt z62
    · exact ll_of_lt z05

/-- (4) `min(p,u,η) (D4 R0 + κθ) <= Q` if `R0 > 0`, strict if `p,u > η` and `D4 R0 + κθ > 0`.
Pencil `T(y) = W - y I`, `y = Q / X` (so `z4 = z6`), lex view `(T, x2 - x0, x6 - x2)`, rim 0-5-2-6-4,
`B17.gen_closer`; see `core04625`. -/
theorem lexIneq04625 (c : Ctx x F s t) (hR0 : 0 < (sdOf x).R0) :
    min (sdOf x).p (min (sdOf x).u (1 - (sdOf x).lam)) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ)
      ≤ (sdOf x).Q ∧
    ((1 - (sdOf x).lam < (sdOf x).p → 1 - (sdOf x).lam < (sdOf x).u →
      0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ →
      (1 - (sdOf x).lam) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) < (sdOf x).Q)) := by
  have a := scA_of c
  have b := sc6_of c
  have k := sc10_of c
  have hup := pEta a b k
  have core : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ →
      (1 - (sdOf x).lam) * ((sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ) < (sdOf x).Q := by
    intro hX
    by_contra hn; push Not at hn
    exact core04625 c hR0 hX hn
  constructor
  · rw [min_eq_right b.hηu.le, min_eq_right hup.le]
    by_cases hX : 0 < (sdOf x).D4 * (sdOf x).R0 + (sdOf x).κ * (sdOf x).θ
    · exact (core hX).le
    · push Not at hX
      have h1 := sc_Q_nn a
      have h2 : 0 < 1 - (sdOf x).lam := by have := a.hl1; linarith
      nlinarith only [h1, hX, h2]
  · intro _ _ hX; exact core hX

/-! ## sec. 1c: scalar consequences (pure algebra) -/

private theorem p_gt_eta {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S) : 1 - S.lam < S.p := by
  have := k.k1; have := a.eR; have := a.hκ0; have := a.hmL; have := b.hv01; have := b.hv0v
  linarith

/-- (11) `D4 R0 < R σ` -/
private theorem eq11_alg {S : SD} (a : ScA S) (b : Sc6 S) (g : Sc8 S)
    (hs : 0 < S.D4 * S.R0 + S.κ * S.θ → (1 - S.lam) * (S.D4 * S.R0 + S.κ * S.θ) < S.Q) :
    S.D4 * S.R0 < S.R * (1 - S.θ) := by
  have hη : 0 < 1 - S.lam := by have := a.hl1; linarith
  have hσ : 0 < 1 - S.θ := by have := a.hθ1; linarith
  have hR : 0 < S.R := by have := a.eR; have := a.hκ0; have := b.hv01; have := b.hv0v; linarith
  by_cases hp : 0 < S.D4 * S.R0 + S.κ * S.θ
  · have h1 := hs hp
    have h2 := g.q2
    have h3 : (1 - S.lam) * (S.D4 * S.R0 + S.κ * S.θ) < (1 - S.lam) * S.B0 := lt_of_lt_of_le h1 h2
    have h4 := lt_of_mul_lt_mul_left h3 hη.le
    have e : S.B0 = S.R * (1 - S.θ) + S.κ * S.θ := by rw [a.eB0, a.eR]; ring
    linarith
  · have := mul_nonneg a.hκ0 a.hθ0.le
    have := mul_pos hR hσ
    linarith

private theorem eq11 (c : Ctx x F s t) : (sdOf x).D4 * (sdOf x).R0 < (sdOf x).R * (1 - (sdOf x).θ) := by
  have a := scA_of c
  have b := sc6_of c
  have g := sc8_of c
  rcases a.hR0.eq_or_lt with h0 | h0
  · have hR : 0 < (sdOf x).R := by
      have := a.eR; have := a.hκ0; have := b.hv01; have := b.hv0v; linarith
    rw [← h0, mul_zero]; exact mul_pos hR (by linarith [a.hθ1])
  · refine eq11_alg a b g (fun hp => ?_)
    exact (lexIneq04625 c h0).2 (p_gt_eta a b (sc10_of c)) b.hηu hp

/-- (14) `m < λ` from `Q <= λ(θ-λ)` and `Q >= m u θ` -/
private theorem m_lt_lam {S : SD} (a : ScA S) (b : Sc6 S)
    (hQ : S.Q ≤ S.lam * (S.θ - S.lam)) (hQmu : S.θ * (S.m * S.u) ≤ S.Q) : S.m < S.lam := by
  have hu : 0 < S.u := by have := b.hηu; have := a.hl1; linarith
  have hl : 0 < S.lam := by
    have := a.hmL; have := a.hm; linarith
  by_contra hge; push Not at hge
  have h1 : S.lam * (S.θ * S.u) ≤ S.m * (S.θ * S.u) := mul_le_mul_of_nonneg_right hge (mul_pos a.hθ0 hu).le
  have h2 : S.lam * (S.θ * S.u) ≤ S.lam * (S.θ - S.lam) := by linarith only [hQ, hQmu, h1]
  have h3 : S.θ * S.u ≤ S.θ - S.lam := le_of_mul_le_mul_left h2 hl
  have h4 : S.lam ≤ S.θ * (1 - S.u) := by linarith only [h3]
  have := b.hηu; have := a.hθ1; have := a.hθ0
  nlinarith [mul_pos a.hθ0 (show 0 < 1 - S.u by linarith [b.hu1])]


/-! ## helpers for caseBig / D4_le_d0 -/

theorem ipB (W E a : ℝ³) (l k : ℝ) (hWE : ⟪W, E⟫ = 0) (haW : ⟪a, W⟫ = 0) :
    ⟪(W + l • E) - a, W + k • E⟫ = ⟪W, W⟫ + l * k * ⟪E, E⟫ - k * ⟪a, E⟫ := by
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  simp only [inner_add_left, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hWE, hEW, haW]
  ring

theorem ipC (W E a : ℝ³) (k : ℝ) (hWE : ⟪W, E⟫ = 0) (haW : ⟪a, W⟫ = 0) :
    ⟪E - a, W + k • E⟫ = k * ⟪E, E⟫ - k * ⟪a, E⟫ := by
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  simp only [inner_sub_left, inner_add_right, real_inner_smul_right,
    hEW, haW]
  ring

theorem ipA (W E a d : ℝ³) (q r k : ℝ) (hWE : ⟪W, E⟫ = 0) (haW : ⟪a, W⟫ = 0) :
    ⟪q • a + r • (a - E) + d, W + k • E⟫ =
      q * (k * ⟪a, E⟫) + r * (k * ⟪a, E⟫ - k * ⟪E, E⟫) + ⟪d, W + k • E⟫ := by
  have hEW : ⟪E, W⟫ = 0 := by rw [real_inner_comm]; exact hWE
  simp only [inner_add_left, inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hEW, haW]
  ring

private theorem z_facts (c : Ctx x F s t) (k : ℝ) :
    ⟪x 3 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = QQ x + WallEdges.lam x * k * DD x - k * WallEdges.chi x ∧
    (pp x + WallEdges.mm x + WallEdges.hh x) * ⟪x 0 - x 1, WallEdges.Wv x + k • (x 6 - x 2)⟫ =
      QQ x + k * (WallEdges.mm x * WallEdges.chi x - WallEdges.hh x * (DD x - WallEdges.chi x)) ∧
    ⟪x 6 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = k * (DD x - WallEdges.chi x) := by
  have hWE := WallEdges.hWE F
  have haW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by
    have := dlt_zero c; unfold WallEdges.dlt at this; linarith
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  have hT : x 3 - x 0 = (WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)) - (x 0 - x 2) := by
    unfold WallEdges.Wv; module
  have h60 : x 6 - x 0 = (x 6 - x 2) - (x 0 - x 2) := by abel
  have p1 := ipB (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) (WallEdges.lam x) k hWE haW
  have p3 := ipC (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) k hWE haW
  have hQQ : ⟪WallEdges.Wv x, WallEdges.Wv x⟫ = QQ x := rfl
  have hDD : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  rw [hchi, hQQ, hDD] at p1
  rw [hchi, hDD] at p3
  have hxi := Minimality.A88.a88_xi_eq F 3
  have hZ : (Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1) • (x 0 - x 1) =
      Yf x 3 1 • (x 0 - x 2) + Yf x 3 2 • ((x 0 - x 2) - (x 6 - x 2)) + (x 3 - x 0) := by
    rw [show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, show x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) by abel,
      show x 3 - x 0 = (x 3 - x 1) - (x 0 - x 1) by abel, hxi]
    module
  have p2 := ipA (WallEdges.Wv x) (x 6 - x 2) (x 0 - x 2) (x 3 - x 0) (Yf x 3 1) (Yf x 3 2) k hWE haW
  rw [hchi, hDD] at p2
  obtain ⟨y30, y31, y32⟩ := TailK1aClose.yf_obl F 3
  have hZ' : Yf x 3 0 + Yf x 3 1 + Yf x 3 2 - 1 = pp x + WallEdges.mm x + WallEdges.hh x := by
    rw [y30, y31, y32]; unfold pp WallEdges.mm WallEdges.hh; ring
  have hq1 : Yf x 3 1 = WallEdges.mm x + 1 - WallEdges.lam x := by rw [y31]; unfold WallEdges.mm; ring
  have hr1 : Yf x 3 2 = WallEdges.hh x + WallEdges.lam x := by rw [y32]; unfold WallEdges.hh; ring
  have part1 : ⟪x 3 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = QQ x + WallEdges.lam x * k * DD x - k * WallEdges.chi x := by
    rw [hT]; linarith only [p1]
  refine ⟨part1, ?_, ?_⟩
  · rw [← hZ', ← real_inner_smul_left, hZ, p2, part1, hq1, hr1]; ring
  · rw [h60]; linarith [p3]

private theorem Qh_alg {S : SD} (a : ScA S) (k : Sc10 S) : S.h * S.R * (1 - S.θ) ≤ S.Q := by
  have hσ : 0 ≤ 1 - S.θ := by linarith [a.hθ1]
  have hpd : 0 < S.p * S.d0 := mul_pos a.hp a.hd0
  have h1 := mul_le_mul_of_nonneg_left k.k4 hσ
  have h2 : (1 - S.θ) * (S.R0 + S.θ) ≤ S.P := by
    rw [a.eP]; linarith only [mul_nonneg a.hR0 a.hθ0.le]
  have h3 : S.p * S.d0 * ((1 - S.θ) * (S.R0 + S.θ)) ≤ S.p * S.d0 * S.P := mul_le_mul_of_nonneg_left h2 hpd.le
  rw [a.eQ]; linarith only [h1, h3]

theorem R_gt_lam {S : SD} (a : ScA S) (b : Sc6 S) : S.lam < S.R := by
  have := a.eR; have := a.hκ0; have := b.hv0v; have := b.hv01; have := a.hl1; linarith

private theorem posQ_alg {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S) :
    0 < S.Q + S.lam * (S.m * S.θ - S.h * (1 - S.θ)) := by
  have hσ : 0 < 1 - S.θ := by linarith [a.hθ1]
  have hl : 0 < S.lam := by linarith [a.hm, a.hmL]
  have h1 := Qh_alg a k
  have h2 := mul_pos (mul_pos a.hh hσ) (sub_pos.2 (R_gt_lam a b))
  have h3 := mul_pos (mul_pos hl a.hm) a.hθ0
  linarith only [h1, h2, h3]

theorem hT5 : x 3 - x 2 = WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2) := by
  unfold WallEdges.Wv; module

/-- unreflected hypothesis form of `A59.j8_split` (the `h02` row supplied directly). -/
theorem j8_split' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫) (hP4 : P4 x ≤ 0) (hJ : A59.J8 F < 0)
    (hg : 0 < ⟪x 3 - x 2, x 3 - x 6⟫ ∨ A59.Guard x) : Gen.SplitAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hJ' := (A59.j8_neg_iff F).1 hJ
  by_cases huv : 0 < ⟪x 3 - x 2, x 3 - x 6⟫
  · exact A59.j8a F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) hJ' h02 hP4 huv
  · push Not at huv
    rcases hg with hg | ⟨h30, h31⟩
    · exact absurd hg (not_lt.2 huv)
    exact A59.j8b F hC.1 hC.2.2.1 hr' (A59.k8_pos F hJ') (A59.h40_of F hCR hq hr) hP4 h30 h31 huv
      (A59.hvD_of F hCR hq hr)

theorem j8_mirror' (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1)
    (h02 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫) (hP5 : P5 x ≤ 0) (hJ : A59.J8 (Sym.sym24 F) < 0)
    (hg : 0 < ⟪x 3 - x 6, x 3 - x 2⟫ ∨ A59.Guard (x ∘ Sym.pi24)) : Gen.SplitAny (Sym.sym24 F) := by
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  exact j8_split' (Sym.sym24 F) hCR' (by rw [y31]; exact hr) (by rw [y32]; exact hq) h02 hP5 hJ hg


private theorem z_x20 (c : Ctx x F s t) (k : ℝ) :
    ⟪x 2 - x 0, WallEdges.Wv x + k • (x 6 - x 2)⟫ = -k * WallEdges.chi x := by
  have haW : ⟪x 0 - x 2, WallEdges.Wv x⟫ = 0 := by
    have := dlt_zero c; unfold WallEdges.dlt at this; linarith
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  rw [show x 2 - x 0 = -(x 0 - x 2) by abel, inner_neg_left, inner_add_right, real_inner_smul_right, haW, hchi]
  ring

theorem hT4 : x 3 - x 6 = WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2) := by
  unfold WallEdges.Wv; module

theorem Qmu_alg {S : SD} (a : ScA S) (k : Sc10 S) : S.m * S.u * S.θ ≤ S.Q := by
  have hpd : 0 < S.p * S.d0 := mul_pos a.hp a.hd0
  have h1 := mul_le_mul_of_nonneg_left k.k3 a.hθ0.le
  have h2 : S.θ * (S.R0 + (1 - S.θ)) ≤ S.P := by
    rw [a.eP]; linarith only [mul_nonneg a.hR0 (show 0 ≤ 1 - S.θ by linarith [a.hθ1])]
  have h3 : S.p * S.d0 * (S.θ * (S.R0 + (1 - S.θ))) ≤ S.p * S.d0 * S.P := mul_le_mul_of_nonneg_left h2 hpd.le
  rw [a.eQ]; nlinarith [h1, h3]

private theorem guard_alg {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S)
    (hQ : S.Q ≤ S.lam * (S.θ - S.lam)) :
    0 < S.Q + (1 - S.lam) * (S.θ - S.lam) ∧
    0 < S.Q + (S.lam - 1) * (S.m * S.θ - S.h * (1 - S.θ)) := by
  have hl : 0 < S.lam := by linarith [a.hm, a.hmL]
  have hη : 0 < 1 - S.lam := by linarith [a.hl1]
  have hσ : 0 < 1 - S.θ := by linarith [a.hθ1]
  have hmu := Qmu_alg a k
  have hu : 0 < S.u := by linarith [b.hηu]
  have hQpos : 0 < S.Q := lt_of_lt_of_le (mul_pos (mul_pos a.hm hu) a.hθ0) hmu
  have hθl : 0 < S.θ - S.lam := by
    by_contra h; push Not at h
    linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le h, hQ, hQpos, hl, h]
  constructor
  · linarith only [mul_pos hη hθl, hQpos, hη, hθl]
  · linarith only [mul_pos (mul_pos a.hm a.hθ0) (sub_pos.2 b.hηu), mul_pos (mul_pos hη a.hh) hσ, hmu, hη, hσ]

private theorem M_E_pos (c : Ctx x F s t) : 0 < ⟪x 4 - x 0, x 6 - x 2⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hF40 := hF4.ne'
  have h2 : WallEdges.F4 x * enKa x = WallEdges.K4 x := by unfold enKa; field_simp
  have h3 : WallEdges.F4 x * enV4 x = 1 - WallEdges.L4 x := by unfold enV4; field_simp
  have hB0 : 0 < (sdOf x).B0 := sc_B0_pos (scA_of c) (sc6_of c)
  have hB0' : 0 < enV4 x * (1 - th x) + enKa x := hB0
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  have hWE := WallEdges.hWE F
  have hchi : ⟪x 0 - x 2, x 6 - x 2⟫ = WallEdges.chi x := by unfold WallEdges.chi; exact real_inner_comm _ _
  have hDD' : ⟪x 6 - x 2, x 6 - x 2⟫ = DD x := rfl
  have e : ⟪x 4 - x 0, x 6 - x 2⟫ =
      (WallEdges.L4 x - 1) * WallEdges.chi x + (WallEdges.K4 x - WallEdges.L4 x + 1) * DD x := by
    rw [vecM c, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_left, hWE, hchi, hDD']
    ring
  rw [e, hchsd]
  have : (WallEdges.L4 x - 1) * (th x * DD x) + (WallEdges.K4 x - WallEdges.L4 x + 1) * DD x =
      DD x * (WallEdges.F4 x * (enV4 x * (1 - th x) + enKa x)) := by
    linear_combination (-(DD x * (1 - th x))) * h3 + (-(DD x)) * h2
  rw [this]
  exact mul_pos hDD (mul_pos hF4 hB0')

theorem n8_pos (c : Ctx x F s t) (hs : s < 1) : 0 < C4 x (ys F) := by
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hy0 : 0 < ys F := lt_of_lt_of_le hp0 c.R.1
  obtain ⟨α, β, hα, hβ, hT⟩ := scD_vec c
  have hM8 : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
    rw [F.inner_sub 8 4 0, F.zero 8 4 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have ht0 : 0 < t := hCR.2.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have hN8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have e := congrArg (fun w => ⟪F.N 8, w⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at e
    rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at e
    have hn := F.neg 8 0 (by decide)
    by_contra hc; push Not at hc
    linarith only [mul_nonneg ht0.le (neg_nonneg.2 hc), mul_pos (sub_pos.2 hs) (neg_pos.2 hn), e,
      ht0, hc, hs, hn]
  have hE8 : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have h1 : 0 < ⟪F.N 8, Tv x (ys F)⟫ := by
    rw [hT, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos hα hM8) (mul_pos hβ hN8)
  have h2 := en_Tθ W
  rw [← h2, real_inner_smul_right, en_n8 W] at h1
  have hr := en_r0θ W
  have e : C4 x (ys F) = ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x) := by
    unfold C4 e4 enKa; linear_combination (-(1 - lam x)) * hr
  rw [e]
  by_contra hc; push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos hE8.le hc
  have e2 : ys F * (⟪F.N 8, x 6 - x 2⟫ * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) =
      ⟪F.N 8, x 6 - x 2⟫ * (ys F * (enR0 F (th x) * (1 - lam x) - 1 + th x + ((1 - lam x) + enKa x) / D4 x)) := by ring
  linarith only [h1, this]


/-! ## sec. 2a: reductions -/

/-- `Q > λ(θ-λ)`: reflected `A59.j8a/j8b` (mirror `B <-> C`, `4 <-> 5`, `G13Assembly2.coreRest_mirror`),
`j8_neg_iff, k8_pos, h40_of, hvD_of`, `R236comp.hrow_K1`; inputs `z3-z0 = Q + λ(λ-θ)`,
`z3-z1 = (z3-z0) + [Q + λ(mθ-hσ)]/Z`, `Q >= hRσ`, `(C-A).T5 = λσ`. -/
theorem caseBig (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q) : Gen.SplitAny F := by
  exfalso
  have a := scA_of c
  have b := sc6_of c
  have k := sc10_of c
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  have hP5 : P5 x ≤ 0 := hE.2.2.2.2.1
  have hJ : A59.J8 (Sym.sym24 F) < 0 := by
    by_contra hh; push Not at hh
    have := A59.t_lt_one' F hCR hq hr hh; linarith
  have hDD := DD_pos F
  have hDD0 : DD x ≠ 0 := hDD.ne'
  have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
  obtain ⟨zA, zB, zC⟩ := z_facts c (WallEdges.lam x)
  have hl : 0 < WallEdges.lam x := by have := a.hm; have := a.hmL; show 0 < (sdOf x).lam; linarith
  have hσ : 0 < 1 - th x := by have := a.hθ1; show 0 < 1 - (sdOf x).θ; linarith
  -- z3 - z0 > 0
  have h30 : 0 < ⟪x 3 - x 0, x 3 - x 2⟫ := by
    rw [hT5, zA, hchsd]
    have hQ' : WallEdges.lam x * (th x - WallEdges.lam x) < QQ x / DD x := hQ
    rw [lt_div_iff₀ hDD] at hQ'
    linarith only [hQ']
  -- z0 - z1 > 0 in the sense (Z) z > 0
  have hpos : 0 < QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) :=
    posQ_alg a b k
  have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
    have := a.hp; have := a.hm; have := a.hh
    show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
  have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
    have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
        ⟪x 0 - x 1, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by
      rw [zB, hchsd]
      have e : QQ x + WallEdges.lam x * (WallEdges.mm x * (th x * DD x) - WallEdges.hh x * (DD x - th x * DD x)) =
          DD x * (QQ x / DD x + WallEdges.lam x * (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
        field_simp
      rw [e]; exact mul_pos hDD hpos
    exact (mul_pos_iff_of_pos_left hZpos).1 this
  have hG0 : ⟪x 0, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by rw [inner_sub_left] at h30; linarith
  have hG1 : ⟪x 1, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ := by
    have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
    have : 0 < ⟪x 3 - x 1, x 3 - x 2⟫ := by
      have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + WallEdges.lam x • (x 6 - x 2)⟫ := by rw [← hT5]; exact h30
      rw [e, inner_add_left, hT5]; linarith [h30', hz]
    rw [inner_sub_left] at this; linarith
  have h02 : ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ := by
    have : 0 < ⟪x 6 - x 0, x 3 - x 2⟫ := by
      rw [hT5, zC, hchsd]
      have : 0 < DD x * (1 - th x) := mul_pos hDD hσ
      linarith only [mul_pos hl this, hl, this]
    rw [inner_sub_left] at this; linarith
  have hS := j8_mirror' F hCR hq hr h02 hP5 hJ (Or.inr ⟨hG0, hG1⟩)
  exact A48b.noSplit_of_dom (Sym.sym24 F) hCR' hS


/-- (13) `D4 <= d0` when `Q <= λ(θ-λ)` (`s < 1` via `A59.s_lt_one`; `C4(y*) > 0` positive combination of `M/F4`, `N/F5`;
`Cover11.avoid` at `G4(p) = Q - D4 p P`). -/
theorem D4_le_d0 (c : Ctx x F s t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) : (sdOf x).D4 ≤ (sdOf x).d0 := by
  have a := scA_of c
  have b := sc6_of c
  have k := sc10_of c
  obtain ⟨hCR, hq, hr, -, -, -, -, -, hE⟩ := c.N
  have hs : s < 1 := by
    by_contra hs; push Not at hs
    have hJ : A59.J8 F < 0 := by
      by_contra hh; push Not at hh
      have := A59.s_lt_one F hCR hq hr hh; linarith
    have hP4 : P4 x ≤ 0 := by
      rcases hE.2.2.2.2.2 with h | ⟨h, -⟩
      · exact h
      · exact absurd h (not_lt.2 (M_E_pos c).le)
    have hDD := DD_pos F
    have hDD0 : DD x ≠ 0 := hDD.ne'
    have hchsd : WallEdges.chi x = th x * DD x := by unfold th; field_simp
    have hQsd : QQ x = QQ x / DD x * DD x := by field_simp
    obtain ⟨zA, zB, -⟩ := z_facts c (WallEdges.lam x - 1)
    have hZpos : 0 < pp x + WallEdges.mm x + WallEdges.hh x := by
      have := a.hp; have := a.hm; have := a.hh
      show 0 < (sdOf x).p + (sdOf x).m + (sdOf x).h; linarith
    obtain ⟨g1, g2⟩ := guard_alg a b k hQ
    have g1' : 0 < QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x) := g1
    have g2' : 0 < QQ x / DD x + (WallEdges.lam x - 1) *
        (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x)) := g2
    have h30 : 0 < ⟪x 3 - x 0, x 3 - x 6⟫ := by
      rw [hT4, zA, hchsd]
      have e : QQ x + WallEdges.lam x * (WallEdges.lam x - 1) * DD x - (WallEdges.lam x - 1) * (th x * DD x) =
          DD x * (QQ x / DD x + (1 - WallEdges.lam x) * (th x - WallEdges.lam x)) := by
        field_simp; ring
      rw [e]; exact mul_pos hDD g1'
    have hz : 0 < ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
      have : 0 < (pp x + WallEdges.mm x + WallEdges.hh x) *
          ⟪x 0 - x 1, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
        rw [zB, hchsd]
        have e : QQ x + (WallEdges.lam x - 1) * (WallEdges.mm x * (th x * DD x) -
            WallEdges.hh x * (DD x - th x * DD x)) = DD x * (QQ x / DD x + (WallEdges.lam x - 1) *
              (WallEdges.mm x * th x - WallEdges.hh x * (1 - th x))) := by
          field_simp
        rw [e]; exact mul_pos hDD g2'
      exact (mul_pos_iff_of_pos_left hZpos).1 this
    have hG0 : ⟪x 0, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by rw [inner_sub_left] at h30; linarith
    have hG1 : ⟪x 1, x 3 - x 6⟫ < ⟪x 3, x 3 - x 6⟫ := by
      have e : x 3 - x 1 = (x 3 - x 0) + (x 0 - x 1) := by abel
      have h30' : 0 < ⟪x 3 - x 0, WallEdges.Wv x + (WallEdges.lam x - 1) • (x 6 - x 2)⟫ := by
        rw [← hT4]; exact h30
      have : 0 < ⟪x 3 - x 1, x 3 - x 6⟫ := by
        rw [e, inner_add_left, hT4]; linarith [h30', hz]
      rw [inner_sub_left] at this; linarith
    have hθpos : 0 < th x := a.hθ0
    have h02 : ⟪x 0, x 3 - x 6⟫ < ⟪x 2, x 3 - x 6⟫ := by
      have hl1 : 0 < 1 - WallEdges.lam x := by have := a.hl1; show 0 < 1 - (sdOf x).lam; linarith
      have : 0 < ⟪x 2 - x 0, x 3 - x 6⟫ := by
        rw [hT4, z_x20 c, hchsd]
        linarith only [mul_pos hl1 (mul_pos hθpos hDD), hl1, hθpos, hDD]
      rw [inner_sub_left] at this; linarith
    exact A48b.noSplit_of_dom F hCR (j8_split' F hCR hq hr h02 hP4 hJ (Or.inr ⟨hG0, hG1⟩))
  have W := A54.wd_of A54.psiPos c.N
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hdl := dlt_zero c
  have hP := PP_pos' c
  have hys : pp x ≤ ys F := c.R.1
  have hd0 : enD0 x = QQ x / (pp x * PP x) := by unfold enD0; rw [hdl]; simp
  have g4 := good_side (c := 1 - lam x) (e := e4 x) (Q' := QQ x - D4 x * dlt x) (S := D4 x * PP x - dlt x)
    (q4_pos W) (by linarith [W.H.lam1]) hp0 hys (by have := n8_pos c hs; unfold C4 at this; linarith)
    (fun y hy hyp => (c.C.avoid y hy hyp (lt_of_lt_of_le hyp hys)).2)
  rw [hdl] at g4
  show D4 x ≤ enD0 x
  rw [hd0, le_div_iff₀ (mul_pos hp0 hP)]; nlinarith [g4]


/-! ## sec. 2b: the determinant endpoint -/

/-- `L0 = (λ-m)/(p(λ-κ))` -/
noncomputable def L0' (S : SD) : ℝ := (S.lam - S.m) / (S.p * (S.lam - S.κ))

/-- the view `T(L) = C - A + L (W + κ E)` (Astra's frame; `W = Wv x`, `E = x6 - x2`; NORMALISATION of `L`
vs `sdOf` (`|E|^2 = DD x`) to be checked when filling) -/
noncomputable def Tw (x : Fin 7 → ℝ³) (L : ℝ) : ℝ³ :=
  (x 6 - x 0) + L • (WallEdges.Wv x + (sdOf x).κ • (x 6 - x 2))

/-- `L0 < 1/v` (pure algebra from (9); `hl : λ - m < p` is `A11.pq_pr_gt`) -/
private theorem L0'_lt {S : SD} (a : ScA S) (b : Sc6 S) (k : Sc10 S)
    (hl : S.lam - S.m < S.p) : L0' S < 1 / S.v := by
  have hv : 0 < S.v := by have := b.hv01; have := b.hv0v; linarith
  have hd : 0 < S.lam - S.κ := by have := a.hκm; have := a.hmL; linarith
  have hden : 0 < S.p * (S.lam - S.κ) := mul_pos a.hp hd
  unfold L0'
  rw [div_lt_div_iff₀ hden hv]
  have e1 := k.k1; have e2 := a.eR
  have h1 : (S.v - S.p) * (S.lam - S.m) ≤ (S.m - S.κ) * (S.lam - S.m) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith [a.hmL])
  have h2 : 0 < (S.m - S.κ) * (S.p - (S.lam - S.m)) := mul_pos (by linarith [a.hκm]) (by linarith)
  linarith only [h1, h2]


/-- `λ - m < p` from `A11.pq_pr_gt` -/
theorem lam_sub_m_lt_p (c : Ctx x F s t) : (sdOf x).lam - (sdOf x).m < (sdOf x).p := by
  have h := (A11.pq_pr_gt c.N.1 c.N.2.1 c.N.2.2.1).1
  have e1 : (sdOf x).lam - (sdOf x).m = 1 - oblX2 x 3 := by
    show WallEdges.lam x - WallEdges.mm x = _
    unfold WallEdges.mm; ring
  have hob := T24.TailCerts.frameY_eq_obl (T24.TailCerts.frameE_det_ne_of_fac F) 3
  have e2 : (sdOf x).p = Yf x 3 0 := by simp [sdOf, pp, Yf, hob]
  have e3 : oblX2 x 3 = Yf x 3 1 := by simp [Yf, hob]
  rw [e1, e2, e3]; linarith

private theorem L0'_lt_of (c : Ctx x F s t) : L0' (sdOf x) < 1 / (sdOf x).v :=
  L0'_lt (scA_of c) (sc6_of c) (sc10_of c) (lam_sub_m_lt_p c)
/-! ## a90z: endpoint helpers -/

theorem Tw_eq (x : Fin 7 → ℝ³) (L : ℝ) : Tw x L = L • WallEdges.Wv x + (-1:ℝ) • (x 0 - x 2) +
    (1 + L * (sdOf x).κ) • (x 6 - x 2) := by
  unfold Tw; module

theorem nTw (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (L : ℝ) : ⟪F.N k, Tw x L⟫ =
    L * ⟪F.N k, WallEdges.Wv x⟫ - ⟪F.N k, x 0 - x 2⟫ + (1 + L * (sdOf x).κ) * ⟪F.N k, x 6 - x 2⟫ := by
  rw [Tw_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right]; ring

theorem Tw_frame (F : S0xFac 9 s0x_S24 x) (L : ℝ) :
    Tw x L = -(1 - (sdOf x).p * L) • (x 0 - x 1) + (((sdOf x).m - (sdOf x).κ) * L) • (x 2 - x 1) +
      (1 + ((sdOf x).h + (sdOf x).κ) * L) • (x 6 - x 1) := by
  unfold Tw
  rw [WallEdges.Wv_rep F]
  simp only [sdOf, pp]
  module

theorem n2Tw (c : Ctx x F s t) {L : ℝ} (hL : 0 ≤ L) : ⟪F.N 2, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have hk : (0:ℝ) ≤ (sdOf x).κ := a.hκ0
  have e : ⟪F.N 2, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 2 6 2, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
  have h1 : (0:ℝ) < 1 + L * (sdOf x).κ := by nlinarith [mul_nonneg hL hk]
  rw [nTw, WallEdges.nW2 F W.H.h2, WallEdges.n2_a2 F]
  nlinarith [mul_neg_of_pos_of_neg h1 e]

theorem n8Tw (c : Ctx x F s t) {L : ℝ} (hL : 0 ≤ L) : 0 < ⟪F.N 8, Tw x L⟫ := by
  have a := scA_of c
  have hk : (0:ℝ) ≤ (sdOf x).κ := a.hκ0
  have hl1 : WallEdges.lam x < 1 := a.hl1
  have hE : 0 < ⟪F.N 8, x 6 - x 2⟫ := by
    rw [F.inner_sub 8 6 2, F.zero 8 6 (by decide)]; linarith [F.neg 8 2 (by decide)]
  have hW : ⟪F.N 8, WallEdges.Wv x⟫ = (1 - WallEdges.lam x) * ⟪F.N 8, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 8, F.inner_sub 8 3 2, F.inner_sub 8 6 2, F.zero 8 3 (by decide),
      F.zero 8 6 (by decide)]; ring
  have h0 : 0 < ⟪F.N 8, x 6 - x 0⟫ := by
    rw [F.inner_sub 8 6 0, F.zero 8 6 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have e62 : ⟪F.N 8, x 0 - x 2⟫ = ⟪F.N 8, x 6 - x 2⟫ - ⟪F.N 8, x 6 - x 0⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [nTw, hW, e62]
  linarith only [mul_nonneg hL (mul_nonneg (sub_pos.2 hl1).le hE.le),
    mul_nonneg (mul_nonneg hL hk) hE.le, h0, hL, hl1, hE, hk]

theorem n4Tw (c : Ctx x F s t) (L : ℝ) : ⟪F.N 4, Tw x L⟫ = 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have h := congrArg (fun v => ⟪F.N 4, v⟫) (WallEdges.id4 F W.H.hO W.H.hR)
  simp only [inner_add_right, real_inner_smul_right] at h
  rw [F.inner_sub 4 4 6, F.inner_sub 4 0 6, F.zero 4 4 (by decide), F.zero 4 6 (by decide),
    F.zero 4 0 (by decide)] at h
  have hI : ⟪F.N 4, x 0 - x 2⟫ = ⟪F.N 4, x 6 - x 2⟫ := by
    rw [F.inner_sub 4 0 2, F.inner_sub 4 6 2, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  have hk : (sdOf x).κ * WallEdges.F4 x = WallEdges.K4 x := by
    show enKa x * WallEdges.F4 x = _; unfold enKa; field_simp
  rw [nTw, hI]
  have : WallEdges.F4 x * (L * ⟪F.N 4, WallEdges.Wv x⟫ + L * (sdOf x).κ * ⟪F.N 4, x 6 - x 2⟫) = 0 := by
    rw [← hk] at h
    linear_combination L * (-h)
  have h2 := (mul_eq_zero.1 this).resolve_left hF4.ne'
  linarith

theorem n3Tw_alg (a e w u v κ L R : ℝ) (hR : R = v + κ) (hw : u * a = w) (hE : R * (a - e) = w + κ * a) :
    R * (L * w - a + (1 + L * κ) * e) = a * (u + κ) * (L * v - 1) := by
  subst hR; subst hw
  linear_combination (-(1 + L * κ)) * hE

theorem n3Tw (c : Ctx x F s t) {L : ℝ} (hL : L * (sdOf x).v < 1) : ⟪F.N 3, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have b := sc6_of c
  have ha := en_a3 F
  have hua := en_ua W
  have hRa := en_Ra W
  have hR : (sdOf x).R = (sdOf x).v + (sdOf x).κ := a.eR
  have hRpos : 0 < (sdOf x).R := by
    rw [hR]; have := b.hv01; have := b.hv0v; have := a.hκ0; linarith
  have hu : 0 < (sdOf x).u := sc_u0 a b
  have key := n3Tw_alg ⟪F.N 3, x 0 - x 2⟫ ⟪F.N 3, x 6 - x 2⟫ ⟪F.N 3, WallEdges.Wv x⟫ (sdOf x).u (sdOf x).v
    (sdOf x).κ L (sdOf x).R hR hua hRa
  rw [nTw]
  by_contra hn; push Not at hn
  have h1 := mul_nonneg hRpos.le hn
  have h2 : 0 < ⟪F.N 3, x 0 - x 2⟫ * ((sdOf x).u + (sdOf x).κ) * (1 - L * (sdOf x).v) :=
    mul_pos (mul_pos ha (by have := a.hκ0; linarith)) (by linarith)
  linarith only [key, h1, h2]

private theorem M6_nonpos (c : Ctx x F s t) (h1t : 1 ≤ t) : ⟪F.N 6, x 4 - x 0⟫ ≤ 0 := by
  have hCR := c.N.1
  have hs0 : 0 < s := hCR.2.2.2.2.1
  have hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := hCR.2.2.2.2.2.2.1
  have e := congrArg (fun w => ⟪F.N 6, w⟫) hx3
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 6 3 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at e
  have hn := F.neg 6 0 (by decide)
  by_contra hc; push Not at hc
  linarith only [mul_pos hs0 hc, mul_nonneg (sub_nonneg.2 h1t) (neg_nonneg.2 hn.le), e, hs0, hc,
    h1t, hn]

theorem n6_alg (ε W6 i v κ lam L R : ℝ) (hε : ε < 0) (hW : W6 = -lam * ε) (hM : W6 - v * i + R * ε ≤ 0)
    (hR : R = v + κ) (hv : 0 < v) (hLv : L * v < 1) (hμ : κ < lam) :
    L * W6 - i + (1 + L * κ) * ε < 0 := by
  subst hR; subst hW
  have h1 : v * (L * (-lam * ε) - i + (1 + L * κ) * ε) ≤ ε * ((lam - κ) * (1 - L * v)) := by nlinarith [hM]
  have h2 : ε * ((lam - κ) * (1 - L * v)) < 0 :=
    mul_neg_of_neg_of_pos hε (mul_pos (sub_pos.2 hμ) (by linarith))
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg hv.le hn]

theorem n6Tw (c : Ctx x F s t) (h1t : 1 ≤ t) {L : ℝ} (hL : L * (sdOf x).v < 1) :
    ⟪F.N 6, Tw x L⟫ < 0 := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have b := sc6_of c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hε : ⟪F.N 6, x 6 - x 2⟫ < 0 := by
    rw [F.inner_sub 6 6 2, F.zero 6 2 (by decide)]; linarith [F.neg 6 6 (by decide)]
  have hW6 : ⟪F.N 6, WallEdges.Wv x⟫ = -WallEdges.lam x * ⟪F.N 6, x 6 - x 2⟫ := by
    rw [WallEdges.nW_eq F 6, F.inner_sub 6 3 2, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]; ring
  have hM := M6_nonpos c h1t
  have hvM := congrArg (fun w => ⟪F.N 6, w⟫) (vecM c)
  simp only [inner_add_right, real_inner_smul_right] at hvM
  have h3 : WallEdges.F4 x * (sdOf x).v = 1 - WallEdges.L4 x := by
    show _ * enV4 x = _; unfold enV4; field_simp
  have h1 : WallEdges.F4 x * (sdOf x).R = WallEdges.K4 x - WallEdges.L4 x + 1 := by
    show _ * enRR x = _; unfold enRR enV4 enKa; field_simp; ring
  have hMq : WallEdges.F4 x * (⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
      (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫) ≤ 0 := by
    have : WallEdges.F4 x * (⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
        (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫) = ⟪F.N 6, x 4 - x 0⟫ := by
      rw [hvM]
      linear_combination (-⟪F.N 6, x 0 - x 2⟫) * h3 + ⟪F.N 6, x 6 - x 2⟫ * h1
    rw [this]; exact hM
  have hMq' : ⟪F.N 6, WallEdges.Wv x⟫ - (sdOf x).v * ⟪F.N 6, x 0 - x 2⟫ +
      (sdOf x).R * ⟪F.N 6, x 6 - x 2⟫ ≤ 0 := by
    by_contra hc; push Not at hc; linarith only [mul_pos hF4 hc, hMq, hF4, hc]
  have hv : 0 < (sdOf x).v := by have := b.hv01; have := b.hv0v; linarith
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  rw [nTw]
  exact n6_alg _ _ _ _ _ _ _ _ hε hW6 hMq' a.eR hv hL hμ

theorem hcDD (F : S0xFac 9 s0x_S24 x) : WallEdges.chi x = th x * DD x := by
  have hD := (DD_pos F).ne'
  unfold th; field_simp

theorem d6Tw (c : Ctx x F s t) (L : ℝ) :
    ⟪x 6 - x 2, Tw x L⟫ = DD x * (1 + L * (sdOf x).κ - (sdOf x).θ) := by
  have hv : x 6 - x 2 = (0:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (1:ℝ) • (x 6 - x 2) := by module
  rw [hv, Tw_eq, gI F, dlt_zero c, hcDD F]
  simp only [sdOf]; ring

theorem d3Tw (c : Ctx x F s t) (L : ℝ) :
    ⟪x 3 - x 2, Tw x L⟫ = DD x * (L * (sdOf x).Q + (sdOf x).lam * (1 + L * (sdOf x).κ - (sdOf x).θ)) := by
  have hv : x 3 - x 2 = (1:ℝ) • WallEdges.Wv x + (0:ℝ) • (x 0 - x 2) + (WallEdges.lam x) • (x 6 - x 2) := by
    unfold WallEdges.Wv; module
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  rw [hv, Tw_eq, gI F, dlt_zero c, hcDD F, hQ]
  simp only [sdOf]; ring

private theorem d4Tw (c : Ctx x F s t) (L : ℝ) :
    ⟪x 4 - x 2, Tw x L⟫ = DD x * WallEdges.F4 x * ((sdOf x).R * (1 - (sdOf x).θ) - (sdOf x).D4 * (sdOf x).R0 +
      L * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ))) := by
  have W := A54.wd_of A54.psiPos c.N
  have hF4 := (WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC).ne'
  have hD := (DD_pos F).ne'
  have hQ : QQ x = (sdOf x).Q * DD x := by simp only [sdOf]; field_simp
  have hH : PP x + th x * WallEdges.chi x = (sdOf x).H * DD x := by
    rw [← en_AA F]; simp only [sdOf]; field_simp
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    have hp := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
    have hvD : (sdOf x).v + (sdOf x).D4 ≠ 0 := by
      rw [F4_eq c] at hp; exact (one_div_pos.1 hp).ne'
    rw [F4_eq c]; field_simp
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have hRv : (sdOf x).R = (sdOf x).v + (sdOf x).κ := rfl
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := rfl
  rw [vec4 c, Tw_eq, gI F, dlt_zero c, hH, hQ, hcDD F, hL4, hK4, hRv, hR0]
  have hθ : th x = (sdOf x).θ := rfl
  rw [hθ]
  linear_combination (-(1 - (sdOf x).θ + L * (sdOf x).κ) * DD x) * hFv

private theorem Q_mu_alg {S : SD} (a : ScA S) (k : Sc10 S) : S.θ * (S.m * S.u) ≤ S.Q := by
  have hp := a.hp; have hd0 := a.hd0; have hθ := a.hθ0; have hR0 := a.hR0
  have k3 := k.k3
  rw [a.eQ, a.eP]
  nlinarith [mul_le_mul_of_nonneg_left k3 hθ.le,
    mul_nonneg (mul_pos hp hd0).le (mul_nonneg hR0 (sub_nonneg.2 a.hθ1.le))]

theorem lm_pos (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < (sdOf x).lam - (sdOf x).m :=
  sub_pos.2 (m_lt_lam (scA_of c) (sc6_of c) hQ (Q_mu_alg (scA_of c) (sc10_of c)))

theorem L0_pos (c : Ctx x F s t) (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    0 < L0' (sdOf x) := by
  have a := scA_of c
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  exact div_pos (lm_pos c hQ) (mul_pos a.hp (sub_pos.2 hμ))

private theorem Lv_lt (c : Ctx x F s t) : L0' (sdOf x) * (sdOf x).v < 1 := by
  have b := sc6_of c
  have hv : 0 < (sdOf x).v := by have := b.hv01; have := b.hv0v; linarith
  exact (lt_div_iff₀ hv).1 (L0'_lt_of c)

/-- strict signs at `Tw L0`: n2 < 0, n3,n4,n6 < 0 (n4 = 0), n8 > 0 and depth gaps (15) `z6>z2`, `z3>z2`, `z4>z2`
(uses `eq11` for the last). -/
theorem endpoint_signs (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam)) :
    ⟪F.N 3, Tw x (L0' (sdOf x))⟫ < 0 ∧ ⟪F.N 4, Tw x (L0' (sdOf x))⟫ = 0 ∧ ⟪F.N 6, Tw x (L0' (sdOf x))⟫ < 0 ∧
    ⟪x 6 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪x 3 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧
    ⟪x 4 - x 2, Tw x (L0' (sdOf x))⟫ > 0 ∧ ⟪F.N 2, Tw x (L0' (sdOf x))⟫ < 0 ∧ 0 < ⟪F.N 8, Tw x (L0' (sdOf x))⟫ := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  have hD := DD_pos F
  have hLp := L0_pos c hQ
  have hLv := Lv_lt c
  have hQn := sc_Q_nn a
  have hl0 : 0 < (sdOf x).lam := lt_of_lt_of_le a.hm a.hmL
  have hσ : 0 < 1 - (sdOf x).θ := by have := a.hθ1; linarith
  have hRpos : 0 < (sdOf x).R := by
    have b := sc6_of c
    rw [a.eR]; have := b.hv01; have := b.hv0v; have := a.hκ0; linarith
  have hD4 : 0 < (sdOf x).D4 :=
    div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hk := a.hκ0
  have hg : 0 < 1 + L0' (sdOf x) * (sdOf x).κ - (sdOf x).θ := by linarith only [mul_nonneg hLp.le hk, hσ, hLp, hk]
  refine ⟨n3Tw c hLv, n4Tw c _, n6Tw c h1t hLv, ?_, ?_, ?_, n2Tw c hLp.le, n8Tw c hLp.le⟩
  · rw [d6Tw c]; exact mul_pos hD hg
  · rw [d3Tw c]
    exact mul_pos hD (by linarith only [mul_nonneg hLp.le hQn, mul_pos hl0 hg, hLp, hQn, hl0, hg])
  · rw [d4Tw c]
    have h11 := eq11 c
    have hR0 := a.hR0
    refine mul_pos (mul_pos hD hF4) ?_
    have : 0 ≤ L0' (sdOf x) * ((sdOf x).Q + (sdOf x).κ * ((sdOf x).R + (sdOf x).D4 * (sdOf x).θ)) :=
      mul_nonneg hLp.le (add_nonneg hQn (mul_nonneg hk (by linarith only [mul_pos hD4 a.hθ0, hRpos, hD4])))
    linarith only [h11, this]

/-! ## sec. 2d: the split (z2 > 0 at the endpoint) -/

set_option maxHeartbeats 1600000 in
/-- the split on rim `1-2-3-4-6`, base `61`, corner `2`, pattern `{5,7,8}` up, view `R = -xs A + y B + f C` with a
tie in `n4` (tilt `x1 - x0`) and in the `23` rise (same tilt). -/
theorem split12346 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n4 : ⟪F.N 4, R⟫ = 0) (n6 : ⟪F.N 6, R⟫ < 0)
    (n8 : 0 < ⟪F.N 8, R⟫)
    (z2 : 0 < ⟪x 2 - x 1, R⟫) (z3 : 0 < ⟪x 3 - x 2, R⟫) (z4 : 0 < ⟪x 4 - x 2, R⟫)
    (z6 : 0 < ⟪x 6 - x 2, R⟫)
    (r23 : Yf x 3 0 * y + (Yf x 3 1 - 1) * xs ≤ 0) (hq : Yf x 3 1 < 1)
    (r34 : (Yf x 4 0 - Yf x 3 0) * y + (Yf x 4 1 - Yf x 3 1) * xs < 0) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  obtain ⟨ha, hb, -⟩ := O38Pencil.yf_pos' F 4 (by decide)
  have hΔ : Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := Minimality.T24.FacetCap.frameJ_ne F
  set Δ := Minimality.det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hΔdef
  have hΔ2 : 0 < Δ * Δ := mul_self_pos.2 hΔ
  have hRc : R = capView x (-xs) y f := by rw [hR]; rfl
  have hd1 : x 1 - x 0 = capView x (-1) 0 0 := by unfold capView; module
  have e12 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have e23 : x 3 - x 2 = Yf x 3 0 • (x 0 - x 1) + (Yf x 3 1 - 1) • (x 2 - x 1) + Yf x 3 2 • (x 6 - x 1) := by
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, B17Bridge.hxY F 3]; module
  have e34 : x 4 - x 3 = (Yf x 4 0 - Yf x 3 0) • (x 0 - x 1) + (Yf x 4 1 - Yf x 3 1) • (x 2 - x 1) +
      (Yf x 4 2 - Yf x 3 2) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, B17Bridge.hxY F 4, B17Bridge.hxY F 3]; module
  have e46 : x 6 - x 4 = (-Yf x 4 0) • (x 0 - x 1) + (-Yf x 4 1) • (x 2 - x 1) + (1 - Yf x 4 2) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, B17Bridge.hxY F 4]; module
  have d12R : Minimality.det3 (x 2 - x 1) (x 1 - x 6) R = (0 * y - 1 * (-xs)) * Δ := by
    rw [hRc, e12]; exact A50.hgt _ _ _ _ _ _
  have d23R : Minimality.det3 (x 3 - x 2) (x 1 - x 6) R = (Yf x 3 0 * y - (Yf x 3 1 - 1) * (-xs)) * Δ := by
    rw [hRc, e23]; exact A50.hgt _ _ _ _ _ _
  have d23d : Minimality.det3 (x 3 - x 2) (x 1 - x 6) (x 1 - x 0) = (Yf x 3 0 * 0 - (Yf x 3 1 - 1) * (-1)) * Δ := by
    rw [hd1, e23]; exact A50.hgt _ _ _ _ _ _
  have d34R : Minimality.det3 (x 4 - x 3) (x 1 - x 6) R =
      ((Yf x 4 0 - Yf x 3 0) * y - (Yf x 4 1 - Yf x 3 1) * (-xs)) * Δ := by
    rw [hRc, e34]; exact A50.hgt _ _ _ _ _ _
  have d46R : Minimality.det3 (x 6 - x 4) (x 1 - x 6) R = ((-Yf x 4 0) * y - (-Yf x 4 1) * (-xs)) * Δ := by
    rw [hRc, e46]; exact A50.hgt _ _ _ _ _ _
  have n4d : ⟪F.N 4, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub 4 1 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have hfac : ∀ t : Fin 9, LexPos3 (if A50.pat12346 t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
      (if A50.pat12346 t then ⟪F.N t, x 1 - x 0⟫ else -⟪F.N t, x 1 - x 0⟫)
      (if A50.pat12346 t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
    intro t
    fin_cases t
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inr ⟨by simp [A50.pat12346, n4], Or.inl (by simp [A50.pat12346]; linarith)⟩
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
    · exact Or.inl (by simp [A50.pat12346]; linarith)
  have hbase : x (A49.c12346 (4 + 1)) - x (A49.c12346 4) = x 1 - x 6 := rfl
  set σ : ℝ := -Δ with hσ
  refine Gen.splitAny_of_lex3 F (by norm_num) A49.c12346 A49.c12346_inj A50.pat12346 A50.cyc12346_ok
    R (x 1 - x 0) (0 : ℝ³) hfac 4 1 (by decide) (by decide) σ ?_
  intro i hi j hj hjc
  rcases A50.rows12346 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · refine A50.row_mk3 _ _ _ _ σ (-1) (dep := x 1 - x 2) (E := x 2 - x 1)
      (Or.inl (by
        have : ⟪x 1 - x 2, R⟫ = -⟪x 2 - x 1, R⟫ := by
          rw [show x 1 - x 2 = -(x 2 - x 1) by abel, inner_neg_left]
        rw [this]; linarith)) (Or.inl ?_)
    rw [hbase, d12R, hσ]; linarith only [mul_pos hx hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 3 - x 2) (Or.inl (by linarith)) ?_
    refine A50.lex_nn2 _ _ _ ?_ ?_
    · rw [hbase, d23R, hσ]; linarith only [mul_nonneg (neg_nonneg.2 r23) hΔ2.le]
    · rw [hbase, d23d, hσ]; linarith only [mul_pos (sub_pos.2 hq) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 3 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith only [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 4 - x 3) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d34R, hσ]; linarith only [mul_pos (neg_pos.2 r34) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 4 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; linarith only [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]
  · refine A50.row_mk3 _ _ _ _ σ 1 (dep := x 6 - x 2) (E := x 6 - x 4) (Or.inl (by linarith)) (Or.inl ?_)
    rw [hbase, d46R, hσ]; linarith only [mul_pos (add_pos (mul_pos ha hy) (mul_pos hb hx)) hΔ2]

/-- the third rise: `F4 (m-κ)(1 + D4 L) < 1 - p L` -/
theorem r34_alg (p m κ lam v D4 L F4 : ℝ) (hp : 0 < p) (hmκ : κ < m) (hμ : κ < lam) (hD4 : 0 < D4)
    (hF4 : F4 * (v + D4) = 1) (hLdef : p * L * (lam - κ) = lam - m) (hR : lam < v + κ)
    (hl : lam - m < p) (hvD : 0 < v + D4) : F4 * (m - κ) * (1 + D4 * L) < 1 - p * L := by
  have hF4p : 0 < F4 := by
    by_contra h; push Not at h; linarith only [mul_nonneg (neg_nonneg.2 h) hvD.le, hF4, h, hvD]
  have key : p * (lam - κ) * ((v + D4) * (1 - p * L) - (m - κ) * (1 + D4 * L)) =
      (m - κ) * (p * (v + κ - lam) + D4 * (p - (lam - m))) := by
    linear_combination (-(v + D4) * p - (m - κ) * D4) * hLdef
  have hpos : 0 < (m - κ) * (p * (v + κ - lam) + D4 * (p - (lam - m))) :=
    mul_pos (sub_pos.2 hmκ) (add_pos (mul_pos hp (by linarith)) (mul_pos hD4 (by linarith)))
  have hX : 0 < (v + D4) * (1 - p * L) - (m - κ) * (1 + D4 * L) := by
    have hμp : 0 < p * (lam - κ) := mul_pos hp (sub_pos.2 hμ)
    by_contra h; push Not at h
    linarith only [mul_nonneg hμp.le (neg_nonneg.2 h), key, hpos, hμp, h]
  nlinarith only [mul_pos hF4p hX, hmκ, hF4, hμ, hF4p, hX, hLdef]

private theorem split_z2pos (c : Ctx x F s t) (h1t : 1 ≤ t)
    (hQ : (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam))
    (hz : 0 < ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫) : Gen.SplitAny F := by
  have W := A54.wd_of A54.psiPos c.N
  have a := scA_of c
  have b := sc6_of c
  have hF4 := WallEdges.F4_pos F W.H.hO W.H.hR W.H.hC
  obtain ⟨hn3, hn4, hn6, hd6, hd3, hd4, hn2, hn8⟩ := endpoint_signs c h1t hQ
  have hLp := L0_pos c hQ
  have hlm := lm_pos c hQ
  have hμ : (sdOf x).κ < (sdOf x).lam := lt_of_lt_of_le a.hκm a.hmL
  have hLc : (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) = (sdOf x).lam - (sdOf x).m := by
    have : (sdOf x).lam - (sdOf x).κ ≠ 0 := (sub_pos.2 hμ).ne'
    have := a.hp.ne'
    unfold L0'; field_simp
  have hxs : 0 < 1 - (sdOf x).p * L0' (sdOf x) := by
    by_contra h; push Not at h
    have h1 : (sdOf x).lam - (sdOf x).κ ≤ (sdOf x).p * L0' (sdOf x) * ((sdOf x).lam - (sdOf x).κ) := by
      nlinarith only [sub_pos.2 hμ, hμ, h]
    linarith only [a.hκm, hLc, h1]
  have hy : 0 < ((sdOf x).m - (sdOf x).κ) * L0' (sdOf x) := mul_pos (sub_pos.2 a.hκm) hLp
  have hf : 0 < 1 + ((sdOf x).h + (sdOf x).κ) * L0' (sdOf x) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (add_nonneg a.hh.le a.hκ0) hLp.le)
  obtain ⟨y30, y31, -⟩ := Minimality.TailK1aClose.yf_obl F 3
  obtain ⟨y40, y41, -⟩ := Minimality.TailK1aClose.yf_obl F 4
  have hq3 : Yf x 3 1 = 1 - ((sdOf x).lam - (sdOf x).m) := by
    rw [y31]; show oblX2 x 3 = 1 - (WallEdges.lam x - WallEdges.mm x); unfold WallEdges.mm; ring
  have hp3 : Yf x 3 0 = (sdOf x).p := by rw [y30]; rfl
  have hL4 : WallEdges.L4 x = (sdOf x).D4 * WallEdges.F4 x := by
    show _ = A54.D4 x * _; unfold A54.D4; field_simp
  have hK4 : WallEdges.K4 x = (sdOf x).κ * WallEdges.F4 x := by
    show _ = enKa x * _; unfold enKa; field_simp
  have ha4 : Yf x 4 0 = WallEdges.F4 x * ((sdOf x).p + (sdOf x).D4) := by
    rw [y40]
    have : oblX0 x 4 = WallEdges.F4 x * oblX0 x 3 + WallEdges.L4 x := by unfold WallEdges.L4; ring
    rw [this, hL4]; show _ = _ * (oblX0 x 3 + _); ring
  have hb4 : Yf x 4 1 = WallEdges.F4 x * ((sdOf x).m - (sdOf x).κ) := by
    rw [y41]
    have : oblX2 x 4 = WallEdges.F4 x * WallEdges.mm x - WallEdges.K4 x := by unfold WallEdges.K4; ring
    rw [this, hK4]; show _ = _ * (WallEdges.mm x - _); ring
  have hFv : WallEdges.F4 x * ((sdOf x).v + (sdOf x).D4) = 1 := by
    have hp := hF4
    have hvD : (sdOf x).v + (sdOf x).D4 ≠ 0 := by
      rw [F4_eq c] at hp; exact (one_div_pos.1 hp).ne'
    rw [F4_eq c]; field_simp
  have hvD : 0 < (sdOf x).v + (sdOf x).D4 := by
    have hp := hF4
    rw [F4_eq c] at hp; exact one_div_pos.1 hp
  have hD4 : 0 < (sdOf x).D4 := div_pos (WallEdges.L4_pos F W.H.hO W.H.hR) hF4
  have hRl : (sdOf x).lam < (sdOf x).v + (sdOf x).κ := by
    have := b.hv01; have := b.hv0v; have := a.hκ0; have := a.hl1; linarith
  have key := r34_alg (sdOf x).p (sdOf x).m (sdOf x).κ (sdOf x).lam (sdOf x).v (sdOf x).D4
    (L0' (sdOf x)) (WallEdges.F4 x) a.hp a.hκm hμ hD4 hFv hLc hRl (lam_sub_m_lt_p c) hvD
  refine split12346 F c.N.1 hxs hy hf (Tw_frame F _) hn2 hn3 hn4 hn6 hn8 hz hd3 hd4 hd6 ?_ ?_ ?_
  · rw [hp3, hq3]; apply le_of_eq; linear_combination hLc
  · rw [hq3]; linarith
  · rw [ha4, hb4, hp3, hq3]
    linarith only [hLc, key]


/-- `z2(T(L0)) <= 0`: `k > i`, triangle of views `-A + yB + xC`, (16) from `A46b.rimC_cyc/rimD_cyc`, limit point
`y = 0, x = i/k`, (17)-(20), the line `x = (i+Xy)/k`, end at `y = l`; then split as in 2d (or rim 1236 cyclically unimodal). -/
def Z2Nonpos : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), Ctx x F s t → 1 ≤ t →
    (sdOf x).Q ≤ (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) →
    ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ ≤ 0 → Gen.SplitAny F

/-- **wall, `V > U`, `1 <= t`**. -/
theorem wall_t_ge (hZ : Z2Nonpos) (c : Ctx x F s t) (h1t : 1 ≤ t) : Gen.SplitAny F := by
  by_cases hQ : (sdOf x).lam * ((sdOf x).θ - (sdOf x).lam) < (sdOf x).Q
  · exact caseBig c h1t hQ
  · push Not at hQ
    rcases lt_or_ge 0 ⟪x 2 - x 1, Tw x (L0' (sdOf x))⟫ with hz | hz
    · exact split_z2pos c h1t hQ hz
    · exact hZ x F s t c h1t hQ hz

/-! ## the new leaf -/

def ResRefl5 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), N2Hyp x F s t →
  Cover11 (B5 x) (B4 x) (pp x) (ys F) →
  Residue12 (QQ x) (WallEdges.dlt x) (PP x) (pp x) (ys F) (D5 x) (WallEdges.lam x) (e5 x) (D4 x) (1 - WallEdges.lam x) (e4 x) →
  ¬ StrictTan x F → ⟪x 0, Tie236.Vv x⟫ = ⟪x 2, Tie236.Vv x⟫ →
  WallEdges.chi x ≤ ⟪x 0 - x 2, x 0 - x 2⟫ →
  ⟪F.N 3, x 6 - x 2⟫ ≤ 0 → False

theorem resRefl4_of (h : ResRefl5) (hZ : Z2Nonpos) : A89.ResRefl4 := by
  intro x F s t hN hC h12 hS hd hχ hor
  by_cases hV : 0 < ⟪F.N 3, x 6 - x 2⟫
  · rcases hor with h' | h'
    · linarith
    · exact A48b.noSplit_of_dom F hN.1 (wall_t_ge hZ ⟨hN, hC, h12, hd, hχ, hV⟩ h')
  · exact h x F s t hN hC h12 hS hd hχ (not_lt.1 hV)

end Minimality.A90
