module

public import Minimality.LeafB

@[expose] public section

set_option autoImplicit false

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
  Minimality.C2E36 Minimality.A66

variable {x : Fin 7 → ℝ³}

theorem inner_c3 (A B C : ℝ³) (a1 b1 c1 a2 b2 c2 : ℝ) :
    ⟪a1 • A + b1 • B + c1 • C, a2 • A + b2 • B + c2 • C⟫ =
      a1 * a2 * ⟪A, A⟫ + (a1 * b2 + b1 * a2) * ⟪A, B⟫ + (a1 * c2 + c1 * a2) * ⟪A, C⟫ +
      b1 * b2 * ⟪B, B⟫ + (b1 * c2 + c1 * b2) * ⟪B, C⟫ + c1 * c2 * ⟪C, C⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]
  ring

/-! ### pure scalar steps -/

theorem z5N_pure {g X Y i j k w d e f : ℝ}
    (hd : 0 < d) (he : 0 < e) (hj : 0 ≤ j) (hg : 0 < g)
    (hYj : 0 < Y + j) (hrow : g + j ≤ w * (Y + j))
    (hcap : ((1 - d) * g + e * i + f * j) * (Y + j) ≤ (g + j) * (f * Y + (1 - d) * j - e * k))
    (hν : 0 < (e * X + (1 - d) * i - f * k) - (f * Y + (1 - d) * j - e * k))
    (hN2 : 0 < (1 - d) * ((1 - d) * g + e * i + f * j) + e * (e * X + (1 - d) * i - f * k) +
      f * (f * Y + (1 - d) * j - e * k))
    (hQ : d * w ≤ e + f) :
    0 < -d * ((1 - d) * g + e * i + f * j) + e * (e * X + (1 - d) * i - f * k) +
      f * (f * Y + (1 - d) * j - e * k) := by
  by_cases hF : (1 - d) * g + e * i + f * j ≤ 0
  · nlinarith
  · push Not at hF
    have hgj : 0 < g + j := by linarith
    have hD : 0 < f * Y + (1 - d) * j - e * k := by
      have h1 : 0 < (g + j) * (f * Y + (1 - d) * j - e * k) :=
        lt_of_lt_of_le (mul_pos hF hYj) hcap
      exact (pos_iff_pos_of_mul_pos h1).1 hgj
    have h1 : d * ((1 - d) * g + e * i + f * j) * (Y + j) ≤
        d * ((g + j) * (f * Y + (1 - d) * j - e * k)) := by nlinarith
    have h2 : (g + j) * (f * Y + (1 - d) * j - e * k) ≤
        w * (Y + j) * (f * Y + (1 - d) * j - e * k) := mul_le_mul_of_nonneg_right hrow hD.le
    have h3 : d * w * (f * Y + (1 - d) * j - e * k) ≤ (e + f) * (f * Y + (1 - d) * j - e * k) :=
      mul_le_mul_of_nonneg_right hQ hD.le
    have h4 : d * ((1 - d) * g + e * i + f * j) * (Y + j) ≤
        (e + f) * (f * Y + (1 - d) * j - e * k) * (Y + j) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 hd.le, mul_le_mul_of_nonneg_right h3 hYj.le]
    have h5 := le_of_mul_le_mul_right h4 hYj
    nlinarith [mul_pos he hν]

theorem V5_pure {g X i j k w d e f : ℝ}
    (hd : 0 < d) (hf : 0 < f) (hXi : 0 < X + i) (hJ : 0 < X + i - j + k)
    (hC5 : 0 < e + f + d - 1)
    (hA20 : (e + f + d - 1) * (g + i) ≤ (e + f + d - 1) * w * (X + i) - (1 + w) * f * (X + i - j + k))
    (hQ1 : e + f < 1 + d * w) (hQ : d * w ≤ e + f) :
    0 < (e + f) * (X + i) - f * (X + i - j + k) - d * (g + i) := by
  have key : 0 < (e + f + d - 1) * ((e + f) * (X + i) - f * (X + i - j + k) - d * (g + i)) := by
    nlinarith [mul_le_mul_of_nonneg_left hA20 hd.le,
      mul_nonneg (mul_nonneg hC5.le (sub_nonneg.2 hQ)) hXi.le,
      mul_pos (mul_pos hf hJ) (sub_pos.2 hQ1)]
  exact (pos_iff_pos_of_mul_pos key).1 hC5

/-! ### ingredients -/

theorem gm_mirror (x : Fin 7 → ℝ³) :
    Gm (x ∘ Sym.pi24) 0 0 = Gm x 0 0 ∧ Gm (x ∘ Sym.pi24) 0 1 = Gm x 0 2 ∧
    Gm (x ∘ Sym.pi24) 0 2 = Gm x 0 1 ∧ Gm (x ∘ Sym.pi24) 1 1 = Gm x 2 2 ∧
    Gm (x ∘ Sym.pi24) 1 2 = Gm x 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [Gm, frameGram, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6, real_inner_comm]

/-- the vertex-5 cap `(f-β)(gY-j²) ≥ e[(Y+j)i+(g+j)k]` (mirror of `A8.pkg2` cap at vertex 4). -/
theorem cap5v {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) :
    oblX2 x 5 * ((Gm x 2 2 - Gm x 0 2) * (-Gm x 0 1) + (Gm x 0 0 - Gm x 0 2) * (-Gm x 1 2)) ≤
      (oblX6 x 5 - (1 - oblX0 x 5)) * (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) := by
  have hR := G10DUWire.notRupert_of_coreRest hCR
  have hCR' := G13Assembly2.coreRest_mirror hCR hR
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have hr' : Yf (x ∘ Sym.pi24) 3 2 ≤ 1 := by rw [y32]; exact hq
  have P := (A8.pkg2 hCR' hr').2.1
  obtain ⟨-, -, hM, -⟩ := FootView012b.v012_pos_of_ob1 (Sym.sym24 F) hCR'.1
  have hM22 : M22_012 (x ∘ Sym.pi24) ≠ 0 := by rw [M22_012_eq]; exact hM.ne'
  rw [h012_eq (Sym.sym24 F) hM22] at P
  obtain ⟨a0, a1, a2⟩ := G13Q.yf_pi24_swapQ F 4 5 (by simp [Sym.pi24_4])
  obtain ⟨b0, b1, b2⟩ := TailK1aClose.yf_obl F 5
  obtain ⟨m00, m01, m02, m11, m12⟩ := gm_mirror x
  rw [mu012_eq, m00, m01, m02, m11, m12, a0, a1, a2, b0, b1, b2] at P
  have hT : 0 < Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := by
    have h' := hM
    simp only [m00, m01, m11] at h'
    nlinarith [h']
  have P2 : oblX2 x 5 * (((Gm x 2 2 - Gm x 0 2) * (-Gm x 0 1) + (Gm x 0 0 - Gm x 0 2) * (-Gm x 1 2)) /
      (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2)) ≤ oblX6 x 5 - (1 - oblX0 x 5) := by
    have : (Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2) = Gm x 0 0 * Gm x 2 2 - Gm x 0 2 ^ 2 := rfl
    linarith
  rw [← mul_div_assoc, div_le_iff₀ hT] at P2
  exact P2

/-- strict 236 support at vertex 5: `Q < 1 + d w`. -/
theorem q_lt (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 5 + oblX6 x 5 < 1 + oblX0 x 5 * omega3 x := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hpw := omega3_mul_X0 F
  have hk : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h5 : F.f 7 (x 5) < 0 := F.neg 7 5 (by decide)
  have c5 : ⟪F.N 7, x 5 - x 1⟫ = F.f 7 (x 5) - F.f 7 (x 1) := F.inner_sub _ _ _
  have c3 : ⟪F.N 7, x 3 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 3 (by decide)]; ring
  have c2 : ⟪F.N 7, x 2 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 2 (by decide)]; ring
  have c6 : ⟪F.N 7, x 6 - x 1⟫ = - F.f 7 (x 1) := by rw [F.inner_sub, F.zero 7 6 (by decide)]; ring
  have e3 := coord_eq F 3
  have e5 := coord_eq F 5
  have c0 := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e3
  have c5' := congrArg (fun v : ℝ³ => ⟪F.N 7, v⟫) e5
  simp only [inner_add_right, real_inner_smul_right] at c0 c5'
  rw [c3, c2, c6] at c0
  rw [c5, c2, c6] at c5'
  set a0 := ⟪F.N 7, x 0 - x 1⟫
  set κ := - F.f 7 (x 1) with hκ
  have hκp : 0 < κ := by rw [hκ]; linarith
  -- p a0 + (q + r) κ = κ ; a0 = -w κ
  have ha0 : a0 = - omega3 x * κ := by
    have : oblX0 x 3 * (a0 + omega3 x * κ) = 0 := by
      nlinarith [hpw]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hp.ne'
    · linarith
  have : (F.f 7 (x 5) - F.f 7 (x 1)) = oblX0 x 5 * a0 + oblX2 x 5 * κ + oblX6 x 5 * κ := by linarith
  have : F.f 7 (x 5) = κ * (-(oblX0 x 5) * omega3 x + oblX2 x 5 + oblX6 x 5 - 1) := by
    rw [ha0] at this; rw [hκ] at this ⊢; linarith
  have h5' : κ * (-(oblX0 x 5) * omega3 x + oblX2 x 5 + oblX6 x 5 - 1) < 0 := by rw [← this]; exact h5
  have : -(oblX0 x 5) * omega3 x + oblX2 x 5 + oblX6 x 5 - 1 < 0 := by
    by_contra h; push Not at h; nlinarith [mul_nonneg hκp.le h]
  linarith

/-- first A20 row with the slack `λ5`, cleared of denominators:
`C5 (g+i) ≤ C5 w (X+i) - (1+w) f J`. -/
theorem a20row {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hCR : CoreRestDomain x F s t)
    (hq : Yf x 3 1 ≤ 1) (hr : Yf x 3 2 ≤ 1) (hR : U36g.Residue236 F) :
    0 < oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1 ∧
    (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * (Gm x 0 0 + -Gm x 0 1) ≤
      (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * omega3 x * (Gm x 1 1 + -Gm x 0 1) -
        (1 + omega3 x) * oblX6 x 5 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) := by
  have hO : OB1 x := hCR.1
  have hHR := Wire60.holeRows_of_qr hCR hq hr
  have hLx : ¬ Gen.LexAny F := hCR.2.1.1.2.2.2.1
  have ho : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have hr' : oblX6 x 3 ≤ 1 := by rw [← Wire60.yr F]; exact hr
  have e3 : ¬ ⟪x 2, A20.a20View F⟫ < ⟪x 0, A20.a20View F⟫ :=
    fun e => hLx (A20.a20_lexAny F hO hHR hr' ho hR.1 hR.2.1 e)
  push Not at e3
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := p3_pos F
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hpw := omega3_mul_X0 F
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  -- the view in coordinates
  set lam := A20.a20Lam F with hlam
  have hV : A20.a20View F = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1 + lam) • (x 2 - x 1) +
      (oblX6 x 3 - lam) • (x 6 - x 1) := by
    unfold A20.a20View
    rw [show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel,
      show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, coord_eq F 3]
    module
  have hh : 0 ≤ ⟪(-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1),
      A20.a20View F⟫ := by
    have : (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) = x 2 - x 0 := by
      module
    rw [this, inner_sub_left]; linarith
  rw [hV, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22] at hh
  -- facet 2 relations
  set κ := - F.f 2 (x 1) with hκ
  have hκp : 0 < κ := by have := F.neg 2 1 (by decide); rw [hκ]; linarith
  have n0 : ⟪F.N 2, x 0 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 0 (by decide)]; ring
  have n2 : ⟪F.N 2, x 2 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 2 (by decide)]; ring
  have n5 : ⟪F.N 2, x 5 - x 1⟫ = κ := by rw [F.inner_sub, F.zero 2 5 (by decide)]; ring
  set c6 := ⟪F.N 2, x 6 - x 1⟫ with hc6
  have E2 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) (coord_eq F 5)
  simp only [inner_add_right, real_inner_smul_right] at E2
  rw [n5, n0, n2, ← hc6] at E2
  have E1 := congrArg (fun v : ℝ³ => ⟪F.N 2, v⟫) hV
  simp only [inner_add_right, real_inner_smul_right] at E1
  rw [A20.n2_view F, n0, n2, ← hc6] at E1
  have key : κ * ((oblX6 x 3 - lam) * (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) -
      oblX0 x 3 * (1 + omega3 x) * oblX6 x 5) = 0 := by
    linear_combination (-(oblX6 x 5)) * (-E1) + (oblX6 x 3 - lam) * (-E2) +
      (κ * oblX6 x 5) * (-hpw)
  have hμ : (oblX6 x 3 - lam) * (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) =
      oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 := by
    rcases mul_eq_zero.1 key with h | h
    · exact absurd h hκp.ne'
    · linarith
  have hC5 : 0 < oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1 := by
    have h6 : F.f 2 (x 6) < 0 := F.neg 2 6 (by decide)
    have c6e : c6 = F.f 2 (x 6) - F.f 2 (x 1) := by rw [hc6, F.inner_sub]
    have : oblX6 x 5 * (κ - c6) = κ * (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) := by linear_combination E2
    have hpos : 0 < κ - c6 := by rw [c6e, hκ]; linarith
    have h2 : 0 < κ * (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) := by rw [← this]; exact mul_pos hf hpos
    exact (pos_iff_pos_of_mul_pos h2).1 hκp
  refine ⟨hC5, ?_⟩
  have h3 := mul_nonneg hC5.le hh
  have mulJ : (oblX6 x 3 - lam) * (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) *
      (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) =
      oblX0 x 3 * (1 + omega3 x) * oblX6 x 5 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) := by
    rw [hμ]
  have mulX : (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * (Gm x 1 1 + -Gm x 0 1) *
      (omega3 x * oblX0 x 3) = (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * (Gm x 1 1 + -Gm x 0 1) *
      (oblX2 x 3 + oblX6 x 3 - 1) := by rw [hpw]
  have h4 : 0 ≤ oblX0 x 3 * ((oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * omega3 x * (Gm x 1 1 + -Gm x 0 1) -
        (1 + omega3 x) * oblX6 x 5 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) -
        (oblX2 x 5 + oblX6 x 5 + oblX0 x 5 - 1) * (Gm x 0 0 + -Gm x 0 1)) := by
    linarith [h3, mulJ, mulX]
  have := (mul_nonneg_iff_of_pos_left hp).1 h4
  linarith

/-! ### Part 7, conditional on `Residue236` and `η > 0` -/

theorem part7_core {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : PW x F s t) (hR : U36g.Residue236 F)
    (hη : 0 < A81.etaS x) (hQ : oblX0 x 5 * omega3 x ≤ oblX2 x 5 + oblX6 x 5) : 0 < zR x 5 := by
  have hCR := h.cr
  have hq := h.q1
  have hr := h.r1
  obtain ⟨hp, hr0, g11, g00, i0, j0, k0, e3', hwi, hrow1, hj, hi', -⟩ := A81.ingredients F hCR hq hr
  have hw : 0 < omega3 x := (ChainTails3.cbarIn_of_coreRestDomain hCR).1
  have HR := Wire60.holeRows_of_qr hCR hq hr
  have hY : 0 < Gm x 2 2 := (A590.gram_facts F hCR.1).2.2.1
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have he : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hrow : Gm x 0 0 + -Gm x 0 2 ≤ omega3 x * (Gm x 2 2 + -Gm x 0 2) := by
    have := HR.2.2.1; linarith
  have hcap := cap5v hCR hq
  obtain ⟨hC5, hA20⟩ := a20row hCR hq hr hR
  have hQ1 := q_lt F
  obtain ⟨c00, c01, c02, c11, c12, c22⟩ := A81.gm_in x
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hn5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]; module
  have hs : x 2 - x 0 = (-1 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by
    rw [show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel]; module
  have hbc : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel]; module
  have hv5 := coord_eq F 5
  have z1 : ⟪x 5 - x 1, x 5 - x 0⟫ = -oblX0 x 5 * ((1 - oblX0 x 5) * Gm x 0 0 + oblX2 x 5 * (-Gm x 0 1) + oblX6 x 5 * (-Gm x 0 2)) +
      oblX2 x 5 * (oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) - oblX6 x 5 * (-Gm x 1 2)) +
      oblX6 x 5 * (oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2)) := by
    rw [hv5, hn5, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have z2 : ⟪x 5 - x 1, x 2 - x 0⟫ = (oblX2 x 5 + oblX6 x 5) * (Gm x 1 1 + -Gm x 0 1) -
      oblX6 x 5 * (Gm x 1 1 + -Gm x 0 1 - -Gm x 0 2 + -Gm x 1 2) - oblX0 x 5 * (Gm x 0 0 + -Gm x 0 1) := by
    rw [hv5, hs, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have z3 : ⟪x 5 - x 0, x 5 - x 0⟫ = (1 - oblX0 x 5) * ((1 - oblX0 x 5) * Gm x 0 0 + oblX2 x 5 * (-Gm x 0 1) + oblX6 x 5 * (-Gm x 0 2)) +
      oblX2 x 5 * (oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) - oblX6 x 5 * (-Gm x 1 2)) +
      oblX6 x 5 * (oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2)) := by
    rw [hn5, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have z4 : ⟪x 5 - x 0, x 2 - x 6⟫ = (oblX2 x 5 * Gm x 1 1 + (1 - oblX0 x 5) * (-Gm x 0 1) - oblX6 x 5 * (-Gm x 1 2)) -
      (oblX6 x 5 * Gm x 2 2 + (1 - oblX0 x 5) * (-Gm x 0 2) - oblX2 x 5 * (-Gm x 1 2)) := by
    rw [hn5, hbc, inner_c3, ← c00, ← c01, ← c02, ← c11, ← c12, ← c22]; ring
  have hN2 : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
    real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hν := A46b.nu_pos F hCR hq hr hR (HB.hB_of_core hCR hq hr).2
  rw [z3] at hN2
  rw [z4] at hν
  have hYj : 0 < Gm x 2 2 + -Gm x 0 2 := by linarith
  have P1 := z5N_pure (g := Gm x 0 0) (X := Gm x 1 1) (Y := Gm x 2 2) (i := -Gm x 0 1) (j := -Gm x 0 2)
    (k := -Gm x 1 2) (w := omega3 x) (d := oblX0 x 5) (e := oblX2 x 5) (f := oblX6 x 5)
    hd he (by linarith) g00 (by linarith) (by linarith)
    (by linarith [hcap]) hν hN2 hQ
  have P2 := V5_pure (g := Gm x 0 0) (X := Gm x 1 1) (i := -Gm x 0 1) (j := -Gm x 0 2) (k := -Gm x 1 2)
    (w := omega3 x) (d := oblX0 x 5) (e := oblX2 x 5) (f := oblX6 x 5) hd hf (by linarith) (by linarith)
    hC5 (by linarith [hA20]) hQ1 hQ
  unfold zR A81.Rst
  rw [inner_add_right, real_inner_smul_right, z1, z2]
  linarith [mul_pos hη P2]

/-- **Part 7, conditional form.**  Needs `Residue236 F` (dropped from `PW`) for `A20` and `A46b.nu_pos`, and
`Part0_Eta`. -/
theorem part7_proof (hRes : ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), PW x F s t →
    U36g.Residue236 F) (h0 : Part0_Eta) : Part7_Z5PosQ := by
  intro x F s t h hQ
  exact part7_core h (hRes x F s t h) (h0 x F s t h) hQ

end Minimality.LeafB
