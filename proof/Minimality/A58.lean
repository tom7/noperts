module

public import Minimality.R236comp
public import Minimality.A49s1

@[expose] public section

set_option autoImplicit false

/-!
# A58: Astra A58 sec. 1 -- `P4 > 0 -> LexAny`, `P5 > 0 -> LexAny` on the bare Res236W context

The K1 closer `Res236K.k1_lexAny` needs the guard `N3 . T4 >= 0`.  When `N3 . T4 < 0` the view
`R = H u + F D` (`u = x3 - x6`, `D = x2 - x6`, `F = n3(u) = -f3(x6)`, `H = f3(x6) - f3(x2)`), i.e. the
direction of the line `ker n3 ∩ ker n7` oriented towards vertex 2, closes on the same rim `0-1-2-3-4`
with lex view `(R, u, A)` and strict depth rows `1 < 2`, `0 < 4`, `4 < 3`.  The row `4 < 3` uses
`Z = h4 N - h5 M` (also in `ker n3 ∩ ker n7`, so `Z ∥ R`, `A49s1.par_uv`) and
`h4 (x3 - x4) = n7(x3 - x4) M + t Z`.
-/

namespace Minimality.A58

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K

variable {x : Fin 7 → ℝ³}

/-- The K1-type view `m (x3 - x6) + P (x2 - x6)`. -/
noncomputable def Vk (x : Fin 7 → ℝ³) (m P : ℝ) : ℝ³ := m • (x 3 - x 6) + P • (x 2 - x 6)

/-- **K1 closer at a general view** `V = m u + P D` (`m >= 0 < P`, `n3(V) >= 0`), with the two depth rows
`0 < 4`, `4 < 3` strict at the first level (rim `0-1-2-3-4`, lex view `(V, x3 - x6, x0 - x1)`). -/
theorem k1v_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫))
    (m P : ℝ) (hm : 0 ≤ m) (hP : 0 < P) (h3 : 0 ≤ ⟪F.N 3, Vk x m P⟫)
    (h04 : ⟪x 0, Vk x m P⟫ < ⟪x 4, Vk x m P⟫) (h43 : ⟪x 4, Vk x m P⟫ < ⟪x 3, Vk x m P⟫) :
    Gen.LexAny F := by
  obtain ⟨n0, n2, n6, n1, n4, n8, n5, n7⟩ := k1_signs F hr hω5 m P hm hP
  change 0 < ⟪F.N 0, Vk x m P⟫ at n0
  change 0 < ⟪F.N 2, Vk x m P⟫ at n2
  change 0 < ⟪F.N 6, Vk x m P⟫ at n6
  change ⟪F.N 1, Vk x m P⟫ < 0 at n1
  change ⟪F.N 4, Vk x m P⟫ < 0 at n4
  change ⟪F.N 8, Vk x m P⟫ < 0 at n8
  change ⟪F.N 5, Vk x m P⟫ = _ at n5
  change ⟪F.N 7, Vk x m P⟫ = 0 at n7
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have f5 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have n5y : ⟪F.N 5, x 3 - x 6⟫ = oblX0 x 3 * F.f 5 (x 0) := by
    have h := B17.b17_frep F 5 3
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
    rw [F.inner_sub, F.zero 5 6 (by decide)]; linarith
  have n3y : 0 < ⟪F.N 3, x 3 - x 6⟫ := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have n7y : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring
  have n7A := n7_A F hω3
  have dB := k1_depthB F hO hr hrow m P hm hP
  change 0 < ⟪x 2 - x 1, Vk x m P⟫ at dB
  refine gen_closer F k1Rim (by norm_num) k1Rim_inj _ _ k1Rim_cyc (Vk x m P) (x 3 - x 6) (x 0 - x 1) ?_ ?_
    [(1, 2), (4, 3), (0, 4)] ?_ (by decide)
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl n0
    · exact Or.inl n2
    · rcases h3.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.symm, Or.inl n3y⟩
    · exact Or.inl n6
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n4)
    · have h5 : ⟪F.N 5, Vk x m P⟫ ≤ 0 := by
        rw [n5]; nlinarith [mul_nonneg hm (mul_nonneg hp.le (neg_nonneg.2 f5.le))]
      rcases h5.lt_or_eq with h | h
      · exact Or.inl (neg_pos.2 h)
      · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (by rw [n5y]; nlinarith)⟩
    · exact lp_tie2 (by rw [n7, neg_zero]) (by rw [n7y, neg_zero]) (neg_pos.2 n7A)
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine ll_of_lt ?_
      show ⟪x 1, Vk x m P⟫ < ⟪x 2, Vk x m P⟫
      rw [inner_sub_left] at dB; linarith
    · exact ll_of_lt h43
    · exact ll_of_lt h04

/-- **Astra A58 (3)**: the strict depth row `4 < 3` at any `V` with `n3(V) = n7(V) = 0`, `M . V > 0` and
`V . D > 0`, given `h4 = n7(M) > 0`, `h5 = n7(N) >= 0`, `M . D <= 0 < N . D` (`M = x4 - x0`, `N = x5 - x0`,
`D = x2 - x6`), `t > 0`. -/
theorem depth43 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht : 0 < t)
    (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (V : ℝ³)
    (hV3 : ⟪F.N 3, V⟫ = 0) (hV7 : ⟪F.N 7, V⟫ = 0) (hMV : 0 < ⟪x 4 - x 0, V⟫)
    (hVD : 0 < ⟪V, x 2 - x 6⟫) (hμ : ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0) (hν : 0 < ⟪x 5 - x 0, x 2 - x 6⟫)
    (h4 : 0 < ⟪F.N 7, x 4 - x 0⟫) (h5 : 0 ≤ ⟪F.N 7, x 5 - x 0⟫) : ⟪x 4, V⟫ < ⟪x 3, V⟫ := by
  set h4v := ⟪F.N 7, x 4 - x 0⟫ with eh4
  set h5v := ⟪F.N 7, x 5 - x 0⟫ with eh5
  set Z : ℝ³ := h4v • (x 5 - x 0) - h5v • (x 4 - x 0) with hZ
  have hN7 : F.N 7 ≠ 0 := by
    intro h; rw [eh4, h, inner_zero_left] at h4; exact lt_irrefl _ h4
  have n7u : ⟪F.N 7, x 3 - x 6⟫ = 0 := by
    rw [F.inner_sub, F.zero 7 3 (by decide), F.zero 7 6 (by decide)]; ring
  have n3u : ⟪F.N 3, x 3 - x 6⟫ ≠ 0 := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; linarith [F.neg 3 6 (by decide)]
  have hc : cross (F.N 7) (F.N 3) ≠ 0 := A49s1.cross_ne hN7 n7u n3u
  have m3 : ⟪F.N 3, x 4 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have n3 : ⟪F.N 3, x 5 - x 0⟫ = 0 := by
    rw [F.inner_sub, F.zero 3 5 (by decide), F.zero 3 0 (by decide)]; ring
  have hZ3 : ⟪Z, F.N 3⟫ = 0 := by
    rw [real_inner_comm, hZ, inner_sub_right, real_inner_smul_right, real_inner_smul_right, m3, n3]; ring
  have hZ7 : ⟪Z, F.N 7⟫ = 0 := by
    rw [real_inner_comm, hZ, inner_sub_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hV3' : ⟪V, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact hV3
  have hV7' : ⟪V, F.N 7⟫ = 0 := by rw [real_inner_comm]; exact hV7
  have par := A49s1.par_uv hc hV7' hV3' hZ7 hZ3 (x 2 - x 6) V
  have hZD : 0 < ⟪x 2 - x 6, Z⟫ := by
    rw [real_inner_comm, hZ, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_pos h4 hν, mul_nonneg h5 (neg_nonneg.2 hμ)]
  have hVne : V ≠ 0 := by intro h; rw [h, inner_zero_left] at hVD; exact lt_irrefl _ hVD
  have hVV : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hVne
  have hDV : 0 < ⟪x 2 - x 6, V⟫ := by rw [real_inner_comm]; exact hVD
  have hVZ : 0 < ⟪V, Z⟫ := by
    have : 0 < ⟪x 2 - x 6, V⟫ * ⟪V, Z⟫ := by rw [par]; exact mul_pos hZD hVV
    exact pos_of_mul_pos_right this hDV.le
  -- `h4 (x3 - x4) = n7(x3 - x4) M + t Z`
  have e34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hs]; module
  have n7d : 0 < ⟪F.N 7, x 3 - x 4⟫ := by
    rw [F.inner_sub, F.zero 7 3 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have n7e : ⟪F.N 7, x 3 - x 4⟫ = (s - 1) * h4v + t * h5v := by
    rw [e34, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have d34 : ⟪x 3 - x 4, V⟫ = (s - 1) * ⟪x 4 - x 0, V⟫ + t * ⟪x 5 - x 0, V⟫ := by
    rw [e34, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have dZ : ⟪V, Z⟫ = h4v * ⟪x 5 - x 0, V⟫ - h5v * ⟪x 4 - x 0, V⟫ := by
    rw [hZ, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm V (x 5 - x 0),
      real_inner_comm V (x 4 - x 0)]
  have key : h4v * ⟪x 3 - x 4, V⟫ = ⟪F.N 7, x 3 - x 4⟫ * ⟪x 4 - x 0, V⟫ + t * ⟪V, Z⟫ := by
    rw [d34, dZ, n7e]; ring
  have : 0 < h4v * ⟪x 3 - x 4, V⟫ := by rw [key]; nlinarith [mul_pos n7d hMV, mul_pos ht hVZ]
  have := pos_of_mul_pos_right this h4.le
  rw [inner_sub_left] at this; linarith

/-- **K1 closer without the facet-3 guard** (Astra A58 sec. 1): `P4 > 0`, `N3 . T4 < 0` give `LexAny`
at the view `R = H u + F D` (`F = -f3(x6)`, `H = f3(x6) - f3(x2)`). -/
theorem k1x_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫))
    {s t : ℝ} (ht : 0 < t) (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hμ : 0 ≤ mu4 x) (hν : 0 < mu5 x) (hP : 0 < P4 x) (h3 : ⟪F.N 3, T4 x⟫ < 0)
    (hD : 0 ≤ ⟪x 3 - x 6, x 2 - x 6⟫) (h4 : 0 < ⟪F.N 7, x 4 - x 0⟫) (h5 : 0 ≤ ⟪F.N 7, x 5 - x 0⟫) :
    Gen.LexAny F := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have ha : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have n3u : ⟪F.N 3, x 3 - x 6⟫ = -F.f 3 (x 6) := by
    rw [F.inner_sub, F.zero 3 3 (by decide)]; ring
  have n3D : ⟪F.N 3, x 2 - x 6⟫ = F.f 3 (x 2) - F.f 3 (x 6) := F.inner_sub _ _ _
  have h3' : mu4 x * (-F.f 3 (x 6)) + P4 x * (F.f 3 (x 2) - F.f 3 (x 6)) < 0 := by
    have e : ⟪F.N 3, T4 x⟫ = mu4 x * (-F.f 3 (x 6)) + P4 x * (F.f 3 (x 2) - F.f 3 (x 6)) := by
      simp only [T4, inner_add_right, real_inner_smul_right]; rw [n3u, n3D]
    rw [← e]; exact h3
  set m := F.f 3 (x 6) - F.f 3 (x 2) with hm_def
  set a := -F.f 3 (x 6) with ha_def
  have hm : 0 < m := by
    by_contra hcon; push Not at hcon
    nlinarith [mul_nonneg hμ ha.le, mul_nonpos_of_nonneg_of_nonpos hP.le hcon]
  have hV3 : ⟪F.N 3, Vk x m a⟫ = 0 := by
    simp only [Vk, inner_add_right, real_inner_smul_right]; rw [n3u, n3D]; ring
  have hV7 : ⟪F.N 7, Vk x m a⟫ = 0 := (k1_signs F hr hω5 m a hm.le ha).2.2.2.2.2.2.2
  have hMV : 0 < ⟪x 4 - x 0, Vk x m a⟫ := by
    have e : ⟪x 4 - x 0, Vk x m a⟫ = m * P4 x - a * mu4 x := by
      simp only [Vk, inner_add_right, real_inner_smul_right, P4, mu4]; ring
    rw [e]; nlinarith
  have hDD : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hVD : 0 < ⟪Vk x m a, x 2 - x 6⟫ := by
    simp only [Vk, inner_add_left, real_inner_smul_left]
    nlinarith [mul_nonneg hm.le hD, mul_pos ha hDD]
  have hμ' : ⟪x 4 - x 0, x 2 - x 6⟫ ≤ 0 := by unfold mu4 at hμ; linarith
  have hν' : 0 < ⟪x 5 - x 0, x 2 - x 6⟫ := by
    unfold mu5 at hν
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, neg_neg] at hν; exact hν
  have h43 := depth43 F ht hs (Vk x m a) hV3 hV7 hMV hVD hμ' hν' h4 h5
  have h04 : ⟪x 0, Vk x m a⟫ < ⟪x 4, Vk x m a⟫ := by rw [inner_sub_left] at hMV; linarith
  exact k1v_lexAny F hO hω3 hω5 hr hrow m a hm.le ha hV3.ge h04 h43

/-- **K2 closer without the facet-3 guard** (mirror of `k1x_lexAny` under `pi24`). -/
theorem k2x_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω4 : 0 < omega4 x)
    (hq : oblX2 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 6 - x 1⟫))
    {s t : ℝ} (ht : 0 < t) (hs : x 3 - x 0 = s • (x 5 - x 0) + t • (x 4 - x 0))
    (hμ : 0 ≤ mu5 x) (hν : 0 < mu4 x) (hP : 0 < P5 x) (h3 : ⟪F.N 3, T5 x⟫ < 0)
    (hD : 0 ≤ ⟪x 3 - x 2, x 6 - x 2⟫) (h4 : 0 < ⟪F.N 7, x 5 - x 0⟫) (h5 : 0 ≤ ⟪F.N 7, x 4 - x 0⟫) :
    Gen.LexAny F := by
  have hω5 : 0 < omega5 (x ∘ Sym.pi24) := by
    have := Sym.omega4_comp_pi24 (x ∘ Sym.pi24)
    rw [Function.comp_assoc] at this
    have e : (Sym.pi24 ∘ Sym.pi24 : Fin 7 → Fin 7) = id := funext fun i => Sym.pi24_pi24 i
    rw [e, Function.comp_id] at this
    rw [← this]; exact hω4
  exact Sym.lexAny_sym F (k1x_lexAny (Sym.sym24 F) (A20Mirror.ob1_comp_pi24 hO)
    (by rw [Sym.omega3_comp_pi24]; exact hω3) hω5 (by rw [A20Mirror.oblX6_pi24_3]; exact hq)
    (by rw [Sym.omega3_comp_pi24]; exact hrow) ht hs hμ hν hP h3 hD h4 h5)

/-! ## The bare Res236W context -/

open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635

theorem hD4 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) :
    0 ≤ ⟪x 3 - x 6, x 2 - x 6⟫ ∧ 0 ≤ ⟪x 3 - x 2, x 6 - x 2⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  obtain ⟨c1, c2⟩ := U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hd : 0 < ⟪x 2 - x 6, x 2 - x 6⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hlam : footLam (x 2) (x 6) (x 3) * ⟪x 2 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    unfold footLam; field_simp
  have e1 : ⟪x 3 - x 6, x 2 - x 6⟫ = ⟪x 2 - x 6, x 2 - x 6⟫ - ⟪x 2 - x 3, x 2 - x 6⟫ := by
    rw [show x 3 - x 6 = (x 2 - x 6) - (x 2 - x 3) by abel, inner_sub_left]
  have e2 : ⟪x 3 - x 2, x 6 - x 2⟫ = ⟪x 2 - x 3, x 2 - x 6⟫ := by
    rw [show x 3 - x 2 = -(x 2 - x 3) by abel, show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_left,
      inner_neg_right, neg_neg]
  constructor
  · rw [e1, ← hlam]; nlinarith
  · rw [e2, ← hlam]; nlinarith

/-- **A58 (4), K1 side**: on the bare Res236W context, `P4 > 0` gives `LexAny`. -/
theorem p4_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP : 0 < P4 x) : Gen.LexAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  have rho := A46b.rho_pos F hCR hq hr hR hB4
  have nu := A46b.nu_pos F hCR hq hr hR hB5
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hμ : 0 ≤ mu4 x := by unfold mu4; exact rho.le
  by_cases h3 : 0 ≤ ⟪F.N 3, T4 x⟫
  · exact k1_lexAny F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) hCR.2.2.2.2.2.1
      hCR.2.2.2.2.2.2.1 hμ hP h3 (R236comp.delta4_pos F hCR hq hr hR)
  · push Not at h3
    have hν : 0 < mu5 x := by
      unfold mu5
      rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, neg_neg]; exact nu
    exact k1x_lexAny F hCR.1 hC.1 hC.2.2.1 hr' (R236comp.hrow_K1 F hCR hq hr) hCR.2.2.2.2.2.1
      hCR.2.2.2.2.2.2.1 hμ hν hP h3 (hD4 F hCR hq hr).1 hB4 hB5.le

/-- **A58 (4), K2 side**: on the bare Res236W context, `P5 > 0` gives `LexAny`. -/
theorem p5_lexAny (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) (hP : 0 < P5 x) : Gen.LexAny F := by
  have hC := ChainTails3.cbarIn_of_coreRestDomain hCR
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  have rho := A46b.rho_pos F hCR hq hr hR hB4
  have nu := A46b.nu_pos F hCR hq hr hR hB5
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hs' : x 3 - x 0 = t • (x 5 - x 0) + s • (x 4 - x 0) := by
    rw [hCR.2.2.2.2.2.2.1]; abel
  have hμ : 0 ≤ mu5 x := by
    unfold mu5
    rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, neg_neg]; exact nu.le
  by_cases h3 : 0 ≤ ⟪F.N 3, T5 x⟫
  · exact k2_lexAny F hCR.1 hC.1 hC.2.1 hq' (R236comp.hrow_K2 F hCR hq hr) hCR.2.2.2.2.1 hs' hμ hP h3
      (by rw [R236comp.delta5_eq]; exact R236comp.delta4_pos F hCR hq hr hR)
  · push Not at h3
    have hν : 0 < mu4 x := by unfold mu4; exact rho
    exact k2x_lexAny F hCR.1 hC.1 hC.2.1 hq' (R236comp.hrow_K2 F hCR hq hr) hCR.2.2.2.2.1 hs' hμ hν hP h3
      (hD4 F hCR hq hr).2 hB5 hB4.le

/-- **A58 (5)**: on the bare Res236W context both edge products are nonpositive. -/
theorem p4p5_nonpos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) : P4 x ≤ 0 ∧ P5 x ≤ 0 := by
  have hL : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h; exact hL (p4_lexAny F hCR hq hr hR h)
  · by_contra h; push Not at h; exact hL (p5_lexAny F hCR hq hr hR h)

/-- **A58, the facet-3 signs**: on the bare Res236W context `N3 . T4 > 0` and `N3 . T5 > 0`
(`T4 = (mu + P4) u - P4 v`, `mu + P4 = R4 + lam mu > 0`, `P4 <= 0`; mirror). -/
theorem n3T_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    0 < ⟪F.N 3, T4 x⟫ ∧ 0 < ⟪F.N 3, T5 x⟫ := by
  obtain ⟨hP4, hP5⟩ := p4p5_nonpos F hCR hq hr hR
  obtain ⟨hB4, hB5⟩ := HB.hB_of_core hCR hq hr
  have rho := A46b.rho_pos F hCR hq hr hR hB4
  have nu := A46b.nu_pos F hCR hq hr hR hB5
  obtain ⟨hR4, hR5⟩ := R236comp.rs_pos F hCR hR
  obtain ⟨c1, c2⟩ := U36g.lam_bounds F hCR.1 (Wire60.holeRows_of_qr hCR hq hr)
  have hq' : oblX2 x 3 ≤ 1 := by rw [← Wire60.yq F]; exact hq
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have hl0 : 0 < footLam (x 2) (x 6) (x 3) := by linarith
  have hl1 : footLam (x 2) (x 6) (x 3) < 1 := by linarith
  have hy : x 3 - x 6 = -footVec (x 2) (x 6) (x 3) + (1 - footLam (x 2) (x 6) (x 3)) • (x 2 - x 6) := by
    rw [footVec_eq]; module
  have hv : x 3 - x 2 = -footVec (x 2) (x 6) (x 3) - footLam (x 2) (x 6) (x 3) • (x 2 - x 6) := by
    rw [footVec_eq]; module
  have eM : ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ =
      ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ - ⟪x 4, footVec (x 2) (x 6) (x 3)⟫ := by
    rw [inner_neg_right, inner_sub_left]; ring
  have eN : ⟪x 5 - x 0, -footVec (x 2) (x 6) (x 3)⟫ =
      ⟪x 0, footVec (x 2) (x 6) (x 3)⟫ - ⟪x 5, footVec (x 2) (x 6) (x 3)⟫ := by
    rw [inner_neg_right, inner_sub_left]; ring
  have eP4 : P4 x = ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ -
      (1 - footLam (x 2) (x 6) (x 3)) * mu4 x := by
    simp only [P4, mu4]; rw [hy, inner_add_right, real_inner_smul_right]; ring
  have eP5 : P5 x = ⟪x 5 - x 0, -footVec (x 2) (x 6) (x 3)⟫ -
      footLam (x 2) (x 6) (x 3) * ⟪x 5 - x 0, x 2 - x 6⟫ := by
    unfold P5; rw [hv, inner_sub_right, real_inner_smul_right]
  have emu5 : mu5 x = ⟪x 5 - x 0, x 2 - x 6⟫ := by
    unfold mu5; rw [show x 6 - x 2 = -(x 2 - x 6) by abel, inner_neg_right, neg_neg]
  have ha : 0 < -F.f 3 (x 6) := neg_pos.2 (F.neg 3 6 (by decide))
  have hb : 0 < -F.f 3 (x 2) := neg_pos.2 (F.neg 3 2 (by decide))
  have e4 : ⟪F.N 3, T4 x⟫ = mu4 x * (-F.f 3 (x 6)) + P4 x * (F.f 3 (x 2) - F.f 3 (x 6)) := by
    simp only [T4, inner_add_right, real_inner_smul_right]
    rw [F.inner_sub, F.inner_sub, F.zero 3 3 (by decide)]; ring
  have e5 : ⟪F.N 3, T5 x⟫ = mu5 x * (-F.f 3 (x 2)) + P5 x * (F.f 3 (x 6) - F.f 3 (x 2)) := by
    simp only [T5, inner_add_right, real_inner_smul_right]
    rw [F.inner_sub, F.inner_sub, F.zero 3 3 (by decide)]; ring
  have hmu4 : 0 < mu4 x := by unfold mu4; exact rho
  have s4 : 0 < mu4 x + P4 x := by
    rw [eP4, eM]; nlinarith [mul_pos hl0 hmu4]
  have s5 : 0 < mu5 x + P5 x := by
    rw [eP5, eN, emu5]; nlinarith [mul_pos (sub_pos.2 hl1) nu]
  constructor
  · rw [e4]; nlinarith [mul_pos s4 ha, mul_nonneg (neg_nonneg.2 hP4) hb.le]
  · rw [e5]; nlinarith [mul_pos s5 hb, mul_nonneg (neg_nonneg.2 hP5) ha.le]

/-- **Res236W reduced to the simultaneous nonpositive edge products** (any box `B`). -/
theorem res236W_of_P (B : Wire60.BoxP)
    (h : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), CoreRestDomain x F s t →
      Yf x 3 1 ≤ 1 → Yf x 3 2 ≤ 1 → U36g.Residue236 F → P4 x ≤ 0 → P5 x ≤ 0 → False) :
    Wire60.Res236W B := by
  intro x F s t hCR _ hq hr hR _ _
  obtain ⟨h4, h5⟩ := p4p5_nonpos F hCR hq hr hR
  exact h x F s t hCR hq hr hR h4 h5

end Minimality.A58
