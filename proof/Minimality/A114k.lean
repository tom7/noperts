module

public import Minimality.A101
public import Minimality.A114i
public import Minimality.A114g
public import Minimality.A114f
public import Minimality.A113c
public import Minimality.A114e

@[expose] public section

set_option autoImplicit false

namespace Minimality.A114k

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72
open Minimality.A54 Minimality.A57 Minimality.A47
open Minimality.A83
open Minimality.A101
open Minimality.A114g Minimality.A114i
open Minimality.A113c
open Minimality.WallEdges (chi dlt lam F4 F5 L4 L5 K4 mm hh)

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- the reflected cap in the normalised Gram variables (multiplied out) -/
private theorem cap_gf_114k (c : Ctx2b101b x F s t) :
    let g := q83A x / DD x; let i := -q83AB x / DD x; let j := -q83AC x / DD x
    let k := -q83BC x / DD x; let Y := q83C x / DD x
    (sdOf x).u * ((g * Y - j ^ 2) + ((Y + j) * i + (g + j) * k))
      ≤ (pp x + hh x) * (g * Y - j ^ 2) - mm x * ((Y + j) * i + (g + j) * k) := by
  intro g i j k Y
  have hRup := G10DUWire.notRupert_of_coreRest c.N.1
  have cap := A57.en_refCap c.N hRup
  obtain ⟨-, hM3, -, hAC, hBC, hA, -, hC⟩ := gm_pos83_2_101b c
  have hD := DD_pos F
  have hμM : enMu' x * (q83A x * q83C x - q83AC x ^ 2) =
      (q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x) := by
    unfold enMu'; exact div_mul_cancel₀ _ hM3.ne'
  have hDn : g * Y - j ^ 2 = (q83A x * q83C x - q83AC x ^ 2) / DD x ^ 2 := by
    simp only [g, Y, j]; field_simp
  have hN : (Y + j) * i + (g + j) * k = ((q83C x - q83AC x) * (-q83AB x) + (q83A x - q83AC x) * (-q83BC x)) / DD x ^ 2 := by
    simp only [g, Y, j, i, k]; field_simp; ring
  have hμ : enMu' x * (g * Y - j ^ 2) = (Y + j) * i + (g + j) * k := by
    rw [hDn, hN, ← hμM]; ring
  have hDp : 0 < g * Y - j ^ 2 := by rw [hDn]; positivity
  have e : (sdOf x).u * (1 + enMu' x) ≤ pp x + hh x - mm x * enMu' x := cap
  have := mul_le_mul_of_nonneg_right e hDp.le
  have e2 : (sdOf x).u = enU x := rfl
  have h2 : (sdOf x).u * (enMu' x * (g * Y - j ^ 2)) = (sdOf x).u * ((Y + j) * i + (g + j) * k) := by rw [hμ]
  have h3 : mm x * (enMu' x * (g * Y - j ^ 2)) = mm x * ((Y + j) * i + (g + j) * k) := by rw [hμ]
  linarith


/-- (12), branch `D < 0` (A114 2b): `T = pA + (h + m ξ) C`, with `ξ (Y+j) = i - k`. Rows
`z0 > 0`, `z0 <= z6`, `z6 < z3`, `z0 <= z5`, plus (11) and the defining relation of `ξ`. -/
theorem rowsN_114k (c : W3 x F s t) (hD : hh x * (1 - th x) - pp x * (sdOf x).R0 < 0) :
    ∃ ξ : ℝ, 0 ≤ ξ ∧ ξ < 1 ∧ (sdOf x).d0 * (1 - th x) ≤ mm x * (1 - ξ) ∧
    ξ * (q83C x / DD x + -q83AC x / DD x) = -q83AB x / DD x - -q83BC x / DD x ∧
    0 < ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ ∧
    ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ ≤
      ⟪x 6 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ ∧
    ⟪x 6 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ <
      ⟪x 3 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ ∧
    ⟪x 0 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ ≤
      ⟪x 5 - x 1, pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1)⟫ := by
  have c2 := ctx2b_of_w3_101b c
  have G := gf_of_ctx c2
  obtain ⟨hθ, hH⟩ := dict_theta c2
  have a := scA_of_2_101b c2
  have b := reg2_of_101b c2
  have W := A54.wd_of A54.psiPos c2.N
  have hF5 := WallEdges.F5_pos F W.H.hhp
  have hDD : 0 < DD x := DD_pos F
  obtain ⟨a5, b5, c5⟩ := A114e.obl5_114e c2
  obtain ⟨c1, c3⟩ := sc_c13_g c.c
  have cap := cap_gf_114k c2
  have o3b : oblX2 x 3 = WallEdges.mm x + (1 - WallEdges.lam x) := by unfold WallEdges.mm; ring
  have o3c : oblX6 x 3 = WallEdges.hh x + WallEdges.lam x := by unfold WallEdges.hh; ring
  have hD' : hh x * (1 - (sdOf x).θ) - pp x * (sdOf x).R0 < 0 := by simpa [sdOf] using hD
  have hR0 : (sdOf x).R0 = (sdOf x).H - (sdOf x).θ := a.eR0
  set g := q83A x / DD x with hg
  set i := -q83AB x / DD x with hi
  set j := -q83AC x / DD x with hj
  set k := -q83BC x / DD x with hk
  set X := q83B x / DD x with hX
  set Y := q83C x / DD x with hY
  have hYj : 0 < Y + j := by linarith [G.hY, G.hj]
  set ξ := (i - k) / (Y + j) with hξd
  have hξ : ξ * (Y + j) = i - k := by rw [hξd]; field_simp
  obtain ⟨ξ0, ξ1, ξ2⟩ := xi11 G (d := (sdOf x).d0) hθ hH hR0 a.hθ1 (by simpa [sdOf] using c1)
    (by simpa [sdOf] using c3) hD' hξ
  have hc := xi_c G hξ
  refine ⟨ξ, ξ0, ξ1, by simpa [sdOf] using ξ2, hξ, ?_⟩
  have hz0 := dneg_z0 G hc
  have z3 := dneg_z3 G hc (lam := lam x) (u := (sdOf x).u)
    (show 1 - (sdOf x).lam < (sdOf x).u by linarith [b.hu1, a.hm, a.hmL]) cap
  have z5 := dneg_z5 G hc (u := (sdOf x).u) cap
  have e0 := zdictA (x := x) (pp x) 0 (hh x + mm x * ξ)
  have e6 := zdictC (x := x) (pp x) 0 (hh x + mm x * ξ)
  have e3 := zdict F 3 (pp x) 0 (hh x + mm x * ξ)
  have e5 := zdict F 5 (pp x) 0 (hh x + mm x * ξ)
  have o3 : oblX0 x 3 = pp x := rfl
  have eB : pp x * q83AB x + 0 * q83B x + (hh x + mm x * ξ) * q83BC x =
      DD x * (-pp x * i - (hh x + mm x * ξ) * k) := by simp only [i, k]; field_simp; ring
  have eA : pp x * q83A x + 0 * q83AB x + (hh x + mm x * ξ) * q83AC x =
      DD x * (pp x * g - (hh x + mm x * ξ) * j) := by simp only [g, j]; field_simp; ring
  have eC : pp x * q83AC x + 0 * q83BC x + (hh x + mm x * ξ) * q83C x =
      DD x * (-pp x * j + (hh x + mm x * ξ) * Y) := by simp only [j, Y]; field_simp; ring
  rw [e0, e6, e3, e5, eA, eC]
  rw [eB, o3, o3b, o3c, a5, b5, c5]
  set z0' := pp x * g - (hh x + mm x * ξ) * j
  set z2' := -pp x * i - (hh x + mm x * ξ) * k
  set z6' := -pp x * j + (hh x + mm x * ξ) * Y
  have pz0 : 0 < z0' := hz0.2
  have h6' : z0' ≤ z6' := by have := hz0.1; simp only [z0', z6']; linarith only [hc]
  have h3' : z6' < pp x * z0' + (mm x + (1 - lam x)) * z2' + (hh x + lam x) * z6' := z3
  have h5 : 0 ≤ (pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2') := by
    simp only [z0', z2', z6']; linear_combination z5 + 0 * hξ
  have hu5 : enU x = (sdOf x).u := rfl
  have hF5' := mul_nonneg hF5.le h5
  rw [hu5]
  refine ⟨mul_pos hDD pz0, mul_le_mul_of_nonneg_left h6' hDD.le, by have := mul_lt_mul_of_pos_left h3' hDD; linarith only [this], ?_⟩
  have : DD x * ((1 - F5 x * ((sdOf x).u - pp x)) * z0' + F5 x * ((sdOf x).u + mm x) * z2' + F5 x * hh x * z6') -
      DD x * z0' = DD x * (F5 x * ((pp x * z0' + mm x * z2' + hh x * z6') - (sdOf x).u * (z0' - z2'))) := by ring
  have := mul_nonneg hDD.le hF5'
  linarith only [this]


/-- (13) `n6(T) >= 0` (A114 2b), assuming the rows (12) in lexicographic form at `T = pA + (h + mξ)C`
(levels `T, C, -B`), the facet-8 sign `n8(T) > 0` and `V3 > 0`.  Contradiction via `LexAny` (rim `cT5`). -/
theorem n6_nonneg_114k (c : W3 x F s t) (ξ : ℝ) (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1)
    (hV : 0 < Minimality.A101.V3 x F)
    (T : ℝ³) (hT : T = pp x • (x 0 - x 1) + (0:ℝ) • (x 2 - x 1) + (hh x + mm x * ξ) • (x 6 - x 1))
    (z0 : 0 < ⟪x 0 - x 1, T⟫) (z06 : ⟪x 0 - x 1, T⟫ ≤ ⟪x 6 - x 1, T⟫)
    (z63 : ⟪x 6 - x 1, T⟫ < ⟪x 3 - x 1, T⟫)
    (l05 : LL x T (x 6 - x 1) (x 1 - x 2) 0 5)
    (h8 : 0 < ⟪F.N 8, T⟫) : 0 ≤ ⟪F.N 6, T⟫ := by
  by_contra hn6
  push Not at hn6
  have W := A54.wd_of A54.psiPos c.c.N
  have H := W.H
  have hp0 : 0 < pp x := (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)
  have hm0 := WallEdges.mm_pos F H.hO H.hR
  have hh0 := H.hhp
  have inT : ∀ N : ℝ³, ⟪N, T⟫ = pp x * ⟪N, x 0 - x 1⟫ + (hh x + mm x * ξ) * ⟪N, x 6 - x 1⟫ := by
    intro N; rw [hT]; simp only [inner_add_right, real_inner_smul_right]; ring
  have inW : ∀ N : ℝ³, ⟪N, WallEdges.Wv x⟫ = pp x * ⟪N, x 0 - x 1⟫ + mm x * ⟪N, x 2 - x 1⟫ + hh x * ⟪N, x 6 - x 1⟫ := by
    intro N; rw [WallEdges.Wv_rep F]; simp only [inner_add_right, real_inner_smul_right]; rfl
  have inT' : ∀ N : ℝ³, ⟪N, T⟫ = pp x * ⟪N, x 0 - x 1⟫ + (hh x + mm x * ξ) * ⟪N, x 6 - x 1⟫ := inT
  -- facet 0
  have n0 : ⟪F.N 0, T⟫ < 0 := by
    have hC : ⟪F.N 0, x 6 - x 1⟫ < 0 := by
      rw [F.inner_sub 0 6 1, F.zero 0 1 (by decide)]; linarith [F.neg 0 6 (by decide)]
    have hA : ⟪F.N 0, x 0 - x 1⟫ = 0 := by
      rw [F.inner_sub 0 0 1, F.zero 0 1 (by decide), F.zero 0 0 (by decide)]; ring
    rw [inT, hA]; linarith only [mul_pos (show 0 < hh x + mm x * ξ by positivity) (neg_pos.2 hC), hh0, hm0, hξ0, hC]
  -- facet 5
  have n5 : ⟪F.N 5, T⟫ < 0 := by
    have hC : ⟪F.N 5, x 6 - x 1⟫ = 0 := by
      rw [F.inner_sub 5 6 1, F.zero 5 1 (by decide), F.zero 5 6 (by decide)]; ring
    rw [inT, hC]; linarith only [mul_pos hp0 (neg_pos.2 (nA5_113c F)), hp0]
  -- facet 4
  have n4 : 0 < ⟪F.N 4, T⟫ := by
    have hC : 0 < ⟪F.N 4, x 6 - x 1⟫ := by
      rw [F.inner_sub 4 6 1, F.zero 4 6 (by decide)]; linarith [F.neg 4 1 (by decide)]
    have hA : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
      rw [F.inner_sub 4 0 1, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
    rw [inT]; positivity
  -- facet 3
  have n3 : 0 < ⟪F.N 3, T⟫ := by
    have hV' : 0 < ⟪F.N 3, x 6 - x 1⟫ := hV
    rw [inT]; have := nA3_113c F; positivity
  -- facet 1
  have n1a : ⟪F.N 1, T⟫ = 0 := by
    have hC : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
      rw [F.inner_sub 1 6 1, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
    have hA : ⟪F.N 1, x 0 - x 1⟫ = 0 := by
      rw [F.inner_sub 1 0 1, F.zero 1 1 (by decide), F.zero 1 0 (by decide)]; ring
    rw [inT, hA, hC]; ring
  have n1b : ⟪F.N 1, x 6 - x 1⟫ = 0 := by
    rw [F.inner_sub 1 6 1, F.zero 1 1 (by decide), F.zero 1 6 (by decide)]; ring
  have n1c : 0 < ⟪F.N 1, x 1 - x 2⟫ := by
    rw [F.inner_sub 1 1 2, F.zero 1 1 (by decide)]; linarith [F.neg 1 2 (by decide)]
  -- facet 7
  have n7 : ⟪F.N 7, T⟫ < 0 := by
    have hB : 0 < ⟪F.N 7, x 2 - x 1⟫ := by
      rw [F.inner_sub 7 2 1, F.zero 7 2 (by decide)]; linarith [F.neg 7 1 (by decide)]
    have hCB : ⟪F.N 7, x 6 - x 1⟫ = ⟪F.N 7, x 2 - x 1⟫ := by
      rw [F.inner_sub 7 6 1, F.inner_sub 7 2 1, F.zero 7 6 (by decide), F.zero 7 2 (by decide)]
    have e := inW (F.N 7); rw [WallEdges.nW7 F, hCB] at e
    rw [inT, hCB]
    have : pp x * ⟪F.N 7, x 0 - x 1⟫ = -((mm x + hh x) * ⟪F.N 7, x 2 - x 1⟫) := by linarith
    linarith only [mul_pos hm0 (sub_pos.2 hξ1) |>.trans_le (le_refl _),
      mul_pos (mul_pos hm0 (sub_pos.2 hξ1)) hB, e, hm0, hξ1, hB]
  -- facet 2
  have n2 : ⟪F.N 2, T⟫ < 0 := by
    have hB : 0 < ⟪F.N 2, x 2 - x 1⟫ := by
      rw [F.inner_sub 2 2 1, F.zero 2 2 (by decide)]; linarith [F.neg 2 1 (by decide)]
    have hA : 0 < ⟪F.N 2, x 0 - x 1⟫ := by
      rw [F.inner_sub 2 0 1, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
    have e := inW (F.N 2); rw [WallEdges.nW2 F H.h2] at e
    have hC : ⟪F.N 2, x 6 - x 1⟫ < 0 := by
      by_contra hc; push Not at hc
      linarith only [mul_pos hp0 hA, mul_pos hm0 hB, mul_nonneg hh0.le hc, e, hp0, hA, hm0, hB,
        hh0, hc]
    rw [inT]
    linarith only [mul_pos hm0 hB, mul_nonneg (mul_nonneg hm0.le hξ0) (neg_pos.2 hC).le, e, hm0,
      hB, hξ0, hC]
  -- levels
  have fac5 : ∀ t : Fin 9, LexPos3 (if patT5 t then ⟪F.N t, T⟫ else -⟪F.N t, T⟫)
      (if patT5 t then ⟪F.N t, x 6 - x 1⟫ else -⟪F.N t, x 6 - x 1⟫)
      (if patT5 t then ⟪F.N t, x 1 - x 2⟫ else -⟪F.N t, x 1 - x 2⟫) := by
    intro t; fin_cases t
    · exact Or.inl (by simpa [patT5] using n0)
    · exact Or.inr ⟨by simpa [patT5] using n1a, Or.inr ⟨by simpa [patT5] using n1b, by simpa [patT5] using n1c⟩⟩
    · exact Or.inl (by simpa [patT5] using n2)
    · exact Or.inl (by simpa [patT5] using n3)
    · exact Or.inl (by simpa [patT5] using n4)
    · exact Or.inl (by simpa [patT5] using n5)
    · exact Or.inl (by simpa [patT5] using hn6)
    · exact Or.inl (by simpa [patT5] using n7)
    · exact Or.inl (by simpa [patT5] using h8)
  have l12 : LL x T (x 6 - x 1) (x 1 - x 2) 1 6 := by
    refine ll_of_lt ?_; simp only [inner_sub_left] at z0 z06; linarith
  have l23 : LL x T (x 6 - x 1) (x 1 - x 2) 6 3 := by
    refine ll_of_lt ?_; simp only [inner_sub_left] at z0 z06 z63; linarith
  have l10 : LL x T (x 6 - x 1) (x 1 - x 2) 1 0 := by
    refine ll_of_lt ?_; simp only [inner_sub_left] at z0; linarith
  have hL : ¬ Gen.LexAny F := c.c.N.1.2.1.1.2.2.2.1
  apply hL
  refine gen_closer F WallEdges.cT5 (by norm_num) WallEdges.cT5_inj _ _ WallEdges.hcycT5 T (x 6 - x 1) (x 1 - x 2)
    ?_ ?_ [(1, 2), (2, 3), (1, 0), (0, 4)] ?_ (by decide)
  · intro t ht
    exact up_of (pat := patT5) (a := fun t => ⟪F.N t, T⟫) (b := fun t => ⟪F.N t, x 6 - x 1⟫)
      (c := fun t => ⟪F.N t, x 1 - x 2⟫) fac5 (by revert t; decide)
  · intro t ht
    exact dn_of (pat := patT5) (a := fun t => ⟪F.N t, T⟫) (b := fun t => ⟪F.N t, x 6 - x 1⟫)
      (c := fun t => ⟪F.N t, x 1 - x 2⟫) fac5 (by revert t; decide)
  · intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact l12
    · exact l23
    · exact l10
    · exact l05

end Minimality.A114k
