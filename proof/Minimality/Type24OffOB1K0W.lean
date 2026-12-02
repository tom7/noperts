module

public import Minimality.Type24OffOB1K0VmAC

/-!
# Type24OffOB1K0W

Right-angle chord-64 residue of ResK0K: the view W = lex(-(e_A/A + e_C/C), x0 - x4, x4 - x3) (Carbon A124 Q1, derived and exact-checked in nopert229 notes/RISK-OFFOB1-1201.md W CORNER DERIVATION: string ---++-+++, rim 0,6,2,5) closes R_W: Delta_K < 0, Delta24 >= 0 (from CbarIn), a4 >= 1, C/A > 1/kappa_7, and t <= 1 or C/A < (m/(t-1)) kappa_6.  lexAny_of_W, lexAny_of_W_cbar (CbarIn form), lexAny_of_W_t1 (t <= 1).  Satisfiable: 2234 of 7081 sampled Delta_K < 0 points satisfy all hypotheses.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-! ### Definitions -/

/-- `beta_2` = coordinate of `x2 - x4` along `e_B = x3 - x4`. -/
noncomputable def vmBe (x : Fin 7 → ℝ³) : ℝ := ⟪x 2 - x 4, x 3 - x 4⟫ / vmB x
/-- `kappa_6 = (t beta_2 - 1) / gamma_2` (`= -Delta_K / c6`, independent of `s, t`). -/
noncomputable def wKap6 (x : Fin 7 → ℝ³) (t : ℝ) : ℝ := (t * vmBe x - 1) / vmGa x
/-- `kappa_7 = (beta_2 + gamma_2 - 1) / alpha_2 = -n_{A,7} / n_{C,7}` (facet 7 = 236 in the frame `e_A, e_B, e_C`). -/
noncomputable def wKap7 (x : Fin 7 → ℝ³) : ℝ := (vmBe x + vmGa x - 1) / vmAl x
/-- The level-1 vector `-(e_A / A + e_C / C)` of `W`. -/
noncomputable def wV1 (x : Fin 7 → ℝ³) : ℝ³ := (-(1 / vmA x)) • (x 0 - x 4) + (-(1 / vmC x)) • (x 6 - x 4)
/-- The levels of `W`: `lex(wV1, +e_A, -e_B)`. -/
def wL : Fin 3 → Lev := ![.free, .pair 0 4, .pair 4 3]
noncomputable def wFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![wV1 x, 0, 0]
/-- The 4-cycle `0, 6, 2, 5`. -/
def wRim : ZMod 4 → Fin 7 := ![0, 6, 2, 5]

/-- `a3 b4 c5 * Delta24` as a polynomial in the oblique coordinates. -/
def wP (a3 b3 c3 a4 b4 c4 a5 b5 c5 : ℝ) : ℝ :=
  (b3 + c3 - 1) * (a4 + c4 - 1) * (a5 + b5 - 1) - (b3 + c3 - 1) * b4 * c5 - a3 * (a4 + c4 - 1) * c5
    - a3 * b4 * (a5 + b5 - 1) - 2 * a3 * b4 * c5

/-! ### Pure real lemmas -/

theorem w_bridge {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t : ℝ}
    (ha3 : a3 = 1 + s * (a4 - 1) + t * (a5 - 1)) (hb3 : b3 = s * b4 + t * b5) (hc3 : c3 = s * c4 + t * c5)
    (hK : a5 * (b4 + c4 - 1) - a4 * (b5 + c5 - 1) = 0) (ha5 : 0 < a5)
    (hS4 : 0 < a4 + b4 + c4 - 1) (hP : 0 ≤ wP a3 b3 c3 a4 b4 c4 a5 b5 c5) :
    0 ≤ (a5 * c4 - a4 * c5) * (s + t - 1) * a4 + (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5) := by
  have hc4 : c4 = (a4 * (b5 + c5 - 1) - a5 * (b4 - 1)) / a5 := by field_simp; linarith
  have key : a4 ^ 2 * wP a3 b3 c3 a4 b4 c4 a5 b5 c5 =
      (a4 + b4 + c4 - 1) ^ 2 * ((a5 * c4 - a4 * c5) * (s + t - 1) * a4 +
        (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5)) := by
    subst ha3 hb3 hc3
    subst hc4
    unfold wP
    field_simp
    ring
  have h2 : 0 ≤ (a4 + b4 + c4 - 1) ^ 2 * ((a5 * c4 - a4 * c5) * (s + t - 1) * a4 +
        (a4 * (b5 - 1) - a5 * b4) * ((1 - t) * a4 + t * a5)) := by
    rw [← key]; exact mul_nonneg (sq_nonneg _) hP
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h2

theorem w_k6real {A C α β γ m t a4 a5 c2 c6 DK : ℝ} (hA : 0 < A) (hC : 0 < C) (ht : 0 < t)
    (hα0 : 0 < α) (hγ : 0 < γ) (hα : c2 * α * t = a4 * m) (hβ : c2 * β * t = a4)
    (hγ' : c2 * γ = c6) (hc2 : 0 < c2) (hc2d : c2 = a4 + DK) (hc6 : c6 = c2 + a5 - a4) (hDK : DK < 0)
    (hX : 0 ≤ c6 * m * a4 + DK * ((1 - t) * a4 + t * a5)) (hreg : A * α < C * (β + γ - 1)) :
    α = m * β ∧ 1 < t * β ∧ 0 < β + γ - 1 ∧ A * (t * β - 1) < C * γ := by
  have hct : 0 < c2 * t := mul_pos hc2 ht
  have h1 : α = m * β := by
    apply mul_left_cancel₀ hct.ne'
    linear_combination hα - m * hβ
  have h2 : 1 < t * β := by
    have : c2 * (t * β - 1) = -DK := by linear_combination hβ - hc2d
    by_contra hn
    nlinarith [mul_nonneg hc2.le (sub_nonneg.2 (not_lt.1 hn))]
  have h3 : 0 < β + γ - 1 := by
    have : 0 < A * α := mul_pos hA hα0
    by_contra hn
    nlinarith [mul_nonneg hC.le (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨h1, h2, h3, ?_⟩
  have hβ' : β = a4 / (t * c2) := by field_simp; linarith
  have hγ'' : γ = c6 / c2 := by field_simp; linarith
  have hα' : α = m * a4 / (t * c2) := by field_simp; linarith
  have G : t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) =
      c6 * m * a4 + DK * ((1 - t) * a4 + t * a5) := by
    rw [hβ', hγ'', hα']
    have hc6' : c6 = a5 + DK := by linarith
    have hc2' : c2 = a4 + DK := hc2d
    field_simp
    rw [hc6']
    rw [hc2'] at *
    ring
  have G1 : (t * β - 1) * (β + γ - 1) ≤ γ * α := by
    have : 0 ≤ t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) := by rw [G]; exact hX
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    linarith
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 hn'), mul_le_mul_of_nonneg_left G1 hA.le,
    mul_lt_mul_of_pos_left hreg hγ]

theorem wr_f6 {A C m t α β γ P nA nC : ℝ} (hA : 0 < A) (hC : 0 < C) (hm : 0 < m) (hγ : 0 < γ)
    (hP : 0 < P) (hβ : 1 < t * β) (hα : α = m * β)
    (hf : t ≤ 1 ∨ (t - 1) * C * γ < m * (t * β - 1) * A) (e5 : t * P = P + m * nA)
    (e2 : P = α * nA + β * P + γ * nC) : 0 < -(C * nA) - A * nC := by
  have h1 : m * nA = (t - 1) * P := by linarith
  have h2 : γ * nC = P * (1 - t * β) := by linear_combination (-1) * e2 - β * h1 - nA * hα
  have hkey : m * γ * (-(C * nA) - A * nC) = P * (m * (t * β - 1) * A - (t - 1) * C * γ) := by
    linear_combination (-C * γ) * h1 + (-A * m) * h2
  have hpos : 0 < m * (t * β - 1) * A - (t - 1) * C * γ := by
    rcases hf with h | h
    · nlinarith [mul_pos (mul_pos hm (sub_pos.2 hβ)) hA, mul_nonneg (sub_nonneg.2 h) (mul_pos hC hγ).le]
    · linarith
  have : 0 < m * γ * (-(C * nA) - A * nC) := by rw [hkey]; exact mul_pos hP hpos
  exact (mul_pos_iff_of_pos_left (mul_pos hm hγ)).1 this

theorem wr_f2 {A C m t α β γ P nB nC : ℝ} (hγ : 0 < γ)
    (hP : 0 < P) (hα : α = m * β) (hk : A * (t * β - 1) < C * γ) (e5 : t * P = nB + m * P)
    (e2 : P = α * P + β * nB + γ * nC) : -(C * P) - A * nC < 0 := by
  have h2 : γ * nC = P * (1 - t * β) := by linear_combination (-1) * e2 + β * e5 - P * hα
  have hkey : γ * (-(C * P) - A * nC) = P * (A * (t * β - 1) - C * γ) := by
    linear_combination (-A) * h2
  have : γ * (-(C * P) - A * nC) < 0 := by
    rw [hkey]; exact mul_neg_of_pos_of_neg hP (by linarith)
  by_contra hn
  nlinarith [mul_nonneg hγ.le (not_lt.1 hn)]

theorem wr_f7 {A C α β γ P nA : ℝ} (hα0 : 0 < α) (hP : 0 < P)
    (hreg : A * α < C * (β + γ - 1)) (e2 : P = α * nA + β * P + γ * P) : 0 < -(C * nA) - A * P := by
  have hkey : α * (-(C * nA) - A * P) = P * (C * (β + γ - 1) - A * α) := by
    linear_combination C * e2
  have : 0 < α * (-(C * nA) - A * P) := by rw [hkey]; exact mul_pos hP (by linarith)
  exact (mul_pos_iff_of_pos_left hα0).1 this

theorem wr_c4 {A C a4 a5 c4 c5 DK c6 : ℝ} (hA : 0 < A) (hC : 0 < C) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hc5 : 0 < c5) (hd : c6 = a5 * c4 - a4 * c5) (hr : c6 = a5 + DK) (hk : A * (-DK) < C * c6) :
    A < c4 * (A + C) := by
  by_contra hn
  have hn' := not_lt.1 hn
  have h1 : 0 < (a5 * c4 - c6) * (A + C) := mul_pos (by nlinarith [mul_pos ha4 hc5]) (add_pos hA hC)
  have h2 := mul_le_mul_of_nonneg_left hn' ha5.le
  nlinarith

theorem w_mS4 {a3 b3 c3 a4 b4 c4 a5 b5 c5 s t f0 f1 f4 : ℝ}
    (ha3 : a3 = 1 + s * (a4 - 1) + t * (a5 - 1)) (hb3 : b3 = s * b4 + t * b5) (hc3 : c3 = s * c4 + t * c5)
    (hK : a5 * (b4 + c4 - 1) - a4 * (b5 + c5 - 1) = 0)
    (e4 : f4 = f1 * (1 - a4 - b4 - c4) + a4 * f0) (e3 : 0 = f1 * (1 - a3 - b3 - c3) + a3 * f0) :
    a3 * f4 = f1 * ((s + t - 1) * (a4 + b4 + c4 - 1)) := by
  subst ha3 hb3 hc3
  linear_combination (1 + s * (a4 - 1) + t * (a5 - 1)) * e4 - a4 * e3 - t * f1 * hK

/-! ### Geometry: coordinates -/

theorem w_v1 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    k0c6 x • (x 6 - x 4) + oblX0 x 4 • (x 5 - x 4) = k0c2 x • (x 2 - x 4) := by
  have h1 := k0_K1 F hkJ
  have hk := k0_Kaff_zero F hkJ
  have hw : k0c6 x + oblX0 x 4 = k0c2 x + oblX0 x 5 := by
    have := k0_R2 x; linarith
  have : k0c6 x • (x 6 - x 4) + oblX0 x 4 • (x 5 - x 4) - k0c2 x • (x 2 - x 4) =
      (k0c6 x • x 6 + oblX0 x 4 • x 5 - (k0c2 x • x 2 + oblX0 x 5 • x 4)) +
        (k0c2 x + oblX0 x 5 - k0c6 x - oblX0 x 4) • x 4 := by module
  rw [sub_eq_zero.2 h1, show k0c2 x + oblX0 x 5 - k0c6 x - oblX0 x 4 = 0 by linarith, zero_smul,
    add_zero] at this
  exact sub_eq_zero.1 this

theorem w_t5 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t • (x 5 - x 4) = (x 3 - x 4) + (s + t - 1) • (x 0 - x 4) := by
  rw [v4063_vec1 hdec]; module

theorem w_e5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (k : Fin 9) :
    t * (F.f k (x 5) - F.f k (x 4)) = (F.f k (x 3) - F.f k (x 4)) + (s + t - 1) * (F.f k (x 0) - F.f k (x 4)) := by
  have e := congrArg (fun w => ⟪F.N k, w⟫) (w_t5 hdec)
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
  exact e

theorem w_e2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (k : Fin 9) :
    F.f k (x 2) - F.f k (x 4) = vmAl x * (F.f k (x 0) - F.f k (x 4)) + vmBe x * (F.f k (x 3) - F.f k (x 4)) +
      vmGa x * (F.f k (x 6) - F.f k (x 4)) := vm_expand F hc hRA hdec k 2

theorem w_rel (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) :
    k0c2 x * vmAl x * t = oblX0 x 4 * (s + t - 1) ∧ k0c2 x * vmBe x * t = oblX0 x 4 ∧
      k0c2 x * vmGa x = k0c6 x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have v1 := w_v1 F hkJ
  have t5 := w_t5 hdec
  have iA := congrArg (fun w => ⟪w, x 0 - x 4⟫) v1
  have iB := congrArg (fun w => ⟪w, x 3 - x 4⟫) v1
  have iC := congrArg (fun w => ⟪w, x 6 - x 4⟫) v1
  have tA := congrArg (fun w => ⟪w, x 0 - x 4⟫) t5
  have tB := congrArg (fun w => ⟪w, x 3 - x 4⟫) t5
  have tC := congrArg (fun w => ⟪w, x 6 - x 4⟫) t5
  simp only [inner_add_left, real_inner_smul_left] at iA iB iC tA tB tC
  rw [hCA] at iA
  rw [hCB] at iB
  rw [hBA] at tA
  rw [hRA] at tB
  rw [hBC, hAC] at tC
  have hu : ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by
    have : t * ⟪x 5 - x 4, x 6 - x 4⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht.ne'
  rw [hu] at iC
  have hA' : vmA x = ⟪x 0 - x 4, x 0 - x 4⟫ := rfl
  have hB' : vmB x = ⟪x 3 - x 4, x 3 - x 4⟫ := rfl
  have hC' : vmC x = ⟪x 6 - x 4, x 6 - x 4⟫ := rfl
  have eα : k0c2 x * ⟪x 2 - x 4, x 0 - x 4⟫ * t = oblX0 x 4 * (s + t - 1) * vmA x := by
    rw [hA']; linear_combination (-t) * iA + oblX0 x 4 * tA
  have eβ : k0c2 x * ⟪x 2 - x 4, x 3 - x 4⟫ * t = oblX0 x 4 * vmB x := by
    rw [hB']; linear_combination (-t) * iB + oblX0 x 4 * tB
  have eγ : k0c2 x * ⟪x 2 - x 4, x 6 - x 4⟫ = k0c6 x * vmC x := by
    rw [hC']; linear_combination (-1) * iC
  have rα : vmAl x * vmA x = ⟪x 2 - x 4, x 0 - x 4⟫ := by unfold vmAl; field_simp
  have rβ : vmBe x * vmB x = ⟪x 2 - x 4, x 3 - x 4⟫ := by unfold vmBe; field_simp
  have rγ : vmGa x * vmC x = ⟪x 2 - x 4, x 6 - x 4⟫ := by unfold vmGa; field_simp
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hA.ne'
    linear_combination (k0c2 x * t) * rα + eα
  · apply mul_right_cancel₀ hB.ne'
    linear_combination (k0c2 x * t) * rβ + eβ
  · apply mul_right_cancel₀ hC.ne'
    linear_combination (k0c2 x) * rγ + eγ

theorem w_pos_c2 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hm : 0 < s + t - 1) :
    0 < k0c2 x := by
  obtain ⟨h1, -, -⟩ := w_rel F hkJ hc hRA hdec ht
  have hal := vm_alpha_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_pos hal ht).le, mul_pos ha4 hm]

theorem w_S4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1) :
    0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by
  have T := type24OfFac F
  have hk := k0_Kaff_zero F hkJ
  unfold k0Kaff at hk
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  have a3pos : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have e4 := fac_eval F 7 4
  have e3 := fac_eval F 7 3
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e4 e3
  rw [F.zero 7 3 (by decide)] at e3
  have f1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have key := w_mS4 (a3 := oblX0 x 3) (b3 := oblX2 x 3) (c3 := oblX6 x 3) (a4 := oblX0 x 4)
    (b4 := oblX2 x 4) (c4 := oblX6 x 4) (a5 := oblX0 x 5) (b5 := oblX2 x 5) (c5 := oblX6 x 5)
    (s := s) (t := t) (f0 := F.f 7 (x 0)) (f1 := F.f 7 (x 1)) (f4 := F.f 7 (x 4)) (by linarith) hb hc hk
    (by linear_combination e4) (by linear_combination e3)
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_nonneg hm.le (neg_nonneg.2 hn'), mul_pos a3pos (neg_pos.2 f4),
    mul_nonneg (neg_nonneg.2 f1.le) (mul_nonneg hm.le (neg_nonneg.2 hn'))]

theorem w_delta (F : S0xFac 9 s0x_S24 x) :
    oblX0 x 3 * oblX2 x 4 * oblX6 x 5 * Delta24 x =
      wP (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5)
        (oblX6 x 5) := by
  have T := type24OfFac F
  have h3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have h4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have h5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  unfold Delta24 omega3 omega4 omega5 wP
  field_simp

/-- The bridge from `Delta24 >= 0`: `X >= 0`, `X = c6 m a4 + Delta_K ((1-t) a4 + t a5)`. -/
theorem w_X (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hΔ : 0 ≤ Delta24 x) :
    0 ≤ k0c6 x * (s + t - 1) * oblX0 x 4 + k0DK x * ((1 - t) * oblX0 x 4 + t * oblX0 x 5) := by
  have T := type24OfFac F
  have hk := k0_Kaff_zero F hkJ
  unfold k0Kaff at hk
  obtain ⟨ha, hb, hc⟩ := e26L_coords F hdec
  have a3pos : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have b4pos : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have c5pos : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have a4pos : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have a5pos : 0 < oblX0 x 5 := T.X0_pos (v := 5) (by decide)
  have hS4 := w_S4 F hkJ hdec hm
  have hP : 0 ≤ wP (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5)
      (oblX2 x 5) (oblX6 x 5) := by
    rw [← w_delta F]; positivity
  have := w_bridge (a3 := oblX0 x 3) (b3 := oblX2 x 3) (c3 := oblX6 x 3) (a4 := oblX0 x 4)
    (b4 := oblX2 x 4) (c4 := oblX6 x 4) (a5 := oblX0 x 5) (b5 := oblX2 x 5) (c5 := oblX6 x 5)
    (s := s) (t := t) (by linarith) hb hc hk a5pos hS4 hP
  unfold k0c6 k0DK
  exact this

/-- Core facts of the view `W`. -/
theorem w_core (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hm : 0 < s + t - 1)
    (hDK : k0DK x < 0) (hΔ : 0 ≤ Delta24 x)
    (hreg : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1)) :
    vmAl x = (s + t - 1) * vmBe x ∧ 1 < t * vmBe x ∧ 0 < vmBe x + vmGa x - 1 ∧
      vmA x * (t * vmBe x - 1) < vmC x * vmGa x ∧ vmA x * (-k0DK x) < vmC x * k0c6 x := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht hm
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht
  have hX := w_X F hkJ hdec hm hΔ
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hc6 : k0c6 x = k0c2 x + oblX0 x 5 - oblX0 x 4 := by
    have := k0_R2 x; have hk := k0_Kaff_zero F hkJ; linarith
  obtain ⟨q1, q2, q3, q4⟩ := w_k6real hA hC ht hal hga r1 r2 r3 hc2 hc2d hc6 hDK hX hreg
  refine ⟨q1, q2, q3, q4, ?_⟩
  have := mul_lt_mul_of_pos_left q4 hc2
  have e1 : k0c2 x * (t * vmBe x - 1) = -k0DK x := by linear_combination r2 - hc2d
  nlinarith [this]

theorem w_c4 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hk : vmA x * (-k0DK x) < vmC x * k0c6 x) : vmA x < oblX6 x 4 * (vmA x + vmC x) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have T := type24OfFac F
  have hr : k0c6 x = oblX0 x 5 + k0DK x := by
    have := k0_R2 x; have hk := k0_Kaff_zero F hkJ; unfold k0c2 k0DK at *; linarith
  exact wr_c4 hA hC (vm_a4_pos F) (vm_a5_pos F) (T.X6_pos (v := 5) (by decide)) rfl hr hk

/-! ### Facet signs of `W` -/

theorem w_pair (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, wV1 x⟫ * (vmA x * vmC x) =
      -(vmC x * (F.f k (x 0) - F.f k (x 4))) - vmA x * (F.f k (x 6) - F.f k (x 4)) := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  unfold wV1
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]
  field_simp
  ring

theorem w_neg_of (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : -(vmC x * (F.f k (x 0) - F.f k (x 4))) - vmA x * (F.f k (x 6) - F.f k (x 4)) < 0) :
    ⟪F.N k, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := w_pair F k
  by_contra hn
  nlinarith [mul_nonneg (not_lt.1 hn) (mul_pos hA hC).le]

theorem w_pos_of (F : S0xFac 9 s0x_S24 x) (k : Fin 9)
    (h : 0 < -(vmC x * (F.f k (x 0) - F.f k (x 4))) - vmA x * (F.f k (x 6) - F.f k (x 4))) :
    0 < ⟪F.N k, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := w_pair F k
  by_contra hn
  nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) (mul_pos hA hC).le]

theorem w_f1 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 1 (x 4) < 0 := F.neg 1 4 (by decide)
  apply w_neg_of F
  rw [F.zero 1 0 (by decide), F.zero 1 6 (by decide)]
  nlinarith [mul_pos hA (neg_pos.2 f4), mul_pos hC (neg_pos.2 f4)]

theorem w_f3 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 3, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  apply w_pos_of F
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide)]
  nlinarith [mul_pos hA (neg_pos.2 f6)]

theorem w_f8 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f0 : F.f 8 (x 0) < 0 := F.neg 8 0 (by decide)
  apply w_pos_of F
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)]
  nlinarith [mul_pos hC (neg_pos.2 f0)]

theorem w_f4 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 4, wV1 x⟫ = 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := w_pair F 4
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at e
  have hAC : vmA x * vmC x ≠ 0 := (mul_pos hA hC).ne'
  have : ⟪F.N 4, wV1 x⟫ * (vmA x * vmC x) = 0 := by rw [e]; ring
  exact (mul_eq_zero.1 this).resolve_right hAC

theorem w_f5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) : ⟪F.N 5, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have e := fac_eval F 5 4
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  have c4 : F.f 5 (x 4) = oblX0 x 4 * F.f 5 (x 0) := by rw [e]; ring
  have f0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  apply w_neg_of F
  rw [F.zero 5 6 (by decide), c4]
  have hp : 0 < vmC x * (oblX0 x 4 - 1) + vmA x * oblX0 x 4 := by
    nlinarith [mul_nonneg hC.le (sub_nonneg.2 h4), mul_pos hA (vm_a4_pos F)]
  have : -(vmC x * (F.f 5 (x 0) - oblX0 x 4 * F.f 5 (x 0))) - vmA x * (0 - oblX0 x 4 * F.f 5 (x 0)) =
      F.f 5 (x 0) * (vmC x * (oblX0 x 4 - 1) + vmA x * oblX0 x 4) := by ring
  rw [this]; exact mul_neg_of_neg_of_pos f0 hp

theorem w_f0 (F : S0xFac 9 s0x_S24 x) (hc4 : vmA x < oblX6 x 4 * (vmA x + vmC x)) :
    ⟪F.N 0, wV1 x⟫ < 0 := by
  have e := fac_eval F 0 4
  rw [F.zero 0 1 (by decide), F.zero 0 0 (by decide), F.zero 0 2 (by decide)] at e
  have c4 : F.f 0 (x 4) = oblX6 x 4 * F.f 0 (x 6) := by rw [e]; ring
  have f6 : F.f 0 (x 6) < 0 := F.neg 0 6 (by decide)
  apply w_neg_of F
  rw [F.zero 0 0 (by decide), c4]
  have : -(vmC x * (0 - oblX6 x 4 * F.f 0 (x 6))) - vmA x * (F.f 0 (x 6) - oblX6 x 4 * F.f 0 (x 6)) =
      F.f 0 (x 6) * (oblX6 x 4 * (vmA x + vmC x) - vmA x) := by ring
  rw [this]; exact mul_neg_of_neg_of_pos f6 (by linarith)

theorem w_f2 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hga : 0 < vmGa x) (hal : vmAl x = (s + t - 1) * vmBe x)
    (hk : vmA x * (t * vmBe x - 1) < vmC x * vmGa x) : ⟪F.N 2, wV1 x⟫ < 0 := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  have e5 := w_e5 F hdec 2
  have e2 := w_e2 F hc hRA hdec 2
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide)] at e5
  rw [F.zero 2 2 (by decide), F.zero 2 0 (by decide)] at e2
  apply w_neg_of F
  rw [F.zero 2 0 (by decide)]
  have := wr_f2 (A := vmA x) (C := vmC x) (m := s + t - 1) (t := t) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (P := -F.f 2 (x 4)) (nB := F.f 2 (x 3) - F.f 2 (x 4)) (nC := F.f 2 (x 6) - F.f 2 (x 4))
    hga (neg_pos.2 f4) hal hk (by linear_combination e5) (by linear_combination e2)
  linarith

theorem w_f6 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hga : 0 < vmGa x) (hal : vmAl x = (s + t - 1) * vmBe x) (hbe : 1 < t * vmBe x)
    (hf : t ≤ 1 ∨ (t - 1) * vmC x * vmGa x < (s + t - 1) * (t * vmBe x - 1) * vmA x) :
    0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hdec 6
  have e2 := w_e2 F hc hRA hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_pos_of F
  have := wr_f6 (A := vmA x) (C := vmC x) (m := s + t - 1) (t := t) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (P := -F.f 6 (x 4)) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    hA hC hm hga (neg_pos.2 f4) hbe hal hf (by linear_combination e5) (by linear_combination e2)
  exact this

theorem w_f7 (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hal : 0 < vmAl x)
    (hreg : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1)) : 0 < ⟪F.N 7, wV1 x⟫ := by
  have f4 : F.f 7 (x 4) < 0 := F.neg 7 4 (by decide)
  have e2 := w_e2 F hc hRA hdec 7
  rw [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at e2
  apply w_pos_of F
  rw [F.zero 7 6 (by decide)]
  have := wr_f7 (A := vmA x) (C := vmC x) (α := vmAl x) (β := vmBe x) (γ := vmGa x)
    (P := -F.f 7 (x 4)) (nA := F.f 7 (x 0) - F.f 7 (x 4)) hal (neg_pos.2 f4) hreg
    (by linear_combination e2)
  linarith

/-! ### Rim -/

theorem w_vals (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, wV1 x⟫ = -1 ∧ ⟪x 6 - x 4, wV1 x⟫ = -1 ∧ ⟪x 3 - x 4, wV1 x⟫ = 0 ∧
      ⟪x 2 - x 4, wV1 x⟫ = -(vmAl x + vmGa x) ∧
      t * ⟪x 5 - x 4, wV1 x⟫ = -(s + t - 1) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hBA : ⟪x 3 - x 4, x 0 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hRA
  have hBC : ⟪x 3 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCB
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have hC' : ⟪x 6 - x 4, x 6 - x 4⟫ = vmC x := rfl
  have vA : ⟪x 0 - x 4, wV1 x⟫ = -1 := by
    unfold wV1; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hAC, hA']
    field_simp
    ring
  have vC : ⟪x 6 - x 4, wV1 x⟫ = -1 := by
    unfold wV1; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hCA, hC']
    field_simp
    ring
  have vB : ⟪x 3 - x 4, wV1 x⟫ = 0 := by
    unfold wV1; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hBA, hBC]; ring
  have v2 : ⟪x 2 - x 4, wV1 x⟫ = -(vmAl x + vmGa x) := by
    unfold wV1; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 : ⟪x 2 - x 4, x 0 - x 4⟫ = vmAl x * vmA x := by unfold vmAl; field_simp
    have h2 : ⟪x 2 - x 4, x 6 - x 4⟫ = vmGa x * vmC x := by unfold vmGa; field_simp
    rw [h1, h2]; field_simp
    ring
  have v5 : t * ⟪x 5 - x 4, wV1 x⟫ = -(s + t - 1) := by
    have e := congrArg (fun w => ⟪w, wV1 x⟫) (w_t5 hdec)
    simp only [inner_add_left, real_inner_smul_left] at e
    rw [vA, vB] at e; linarith
  exact ⟨vA, vC, vB, v2, v5⟩

theorem w_lex (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) (hm : 0 < s + t - 1) (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hbe : 1 < t * vmBe x) :
    LexLt3 (lexZ F wL (wFr x) 6) (lexZ F wL (wFr x) 0) ∧
    LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have l1 : ⟪x 0, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = vmA x := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hA']
    rw [hCA]; ring
  have l0 : ⟪x 0, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have m0 : ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ > 0 := by
    rw [← inner_sub_left, show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, inner_sub_left, v2]
    have h1 : 0 < t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) := by
      have : t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) =
          -(s + t - 1) + t * vmAl x + t * vmGa x := by linear_combination v5
      rw [this, hal]
      nlinarith [mul_pos hm (sub_pos.2 hbe), mul_pos ht hga]
    exact (mul_pos_iff_of_pos_left ht).1 h1
  constructor
  · show LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 4 - x 3⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨l0, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    exact m0

theorem w_k6real_g {A C α β γ m t a4 a5 c2 c6 DK : ℝ} (hA : 0 < A) (hC : 0 < C) (ht : 0 < t)
    (hα0 : 0 < α) (hγ : 0 < γ) (hα : c2 * α * t = a4 * m) (hβ : c2 * β * t = a4)
    (hγ' : c2 * γ = c6) (hc2 : 0 < c2) (hc2d : c2 = a4 + DK) (hc6 : c6 = c2 + a5 - a4) (hDK : DK ≤ 0)
    (hX : 0 ≤ c6 * m * a4 + DK * ((1 - t) * a4 + t * a5)) (hreg : A * α < C * (β + γ - 1)) :
    α = m * β ∧ 1 ≤ t * β ∧ 0 < β + γ - 1 ∧ A * (t * β - 1) < C * γ := by
  have hct : 0 < c2 * t := mul_pos hc2 ht
  have h1 : α = m * β := by
    apply mul_left_cancel₀ hct.ne'
    linear_combination hα - m * hβ
  have h2 : 1 ≤ t * β := by
    have : c2 * (t * β - 1) = -DK := by linear_combination hβ - hc2d
    by_contra hn
    nlinarith [mul_pos hc2 (sub_pos.2 (not_le.1 hn))]
  have h3 : 0 < β + γ - 1 := by
    have : 0 < A * α := mul_pos hA hα0
    by_contra hn
    nlinarith [mul_nonneg hC.le (neg_nonneg.2 (not_lt.1 hn))]
  refine ⟨h1, h2, h3, ?_⟩
  have hβ' : β = a4 / (t * c2) := by field_simp; linarith
  have hγ'' : γ = c6 / c2 := by field_simp; linarith
  have hα' : α = m * a4 / (t * c2) := by field_simp; linarith
  have G : t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) =
      c6 * m * a4 + DK * ((1 - t) * a4 + t * a5) := by
    rw [hβ', hγ'', hα']
    have hc6' : c6 = a5 + DK := by linarith
    have hc2' : c2 = a4 + DK := hc2d
    field_simp
    rw [hc6']
    rw [hc2'] at *
    ring
  have G1 : (t * β - 1) * (β + γ - 1) ≤ γ * α := by
    have : 0 ≤ t * c2 ^ 2 * (γ * α - (t * β - 1) * (β + γ - 1)) := by rw [G]; exact hX
    have := (mul_nonneg_iff_of_pos_left (by positivity)).1 this
    linarith
  by_contra hn
  have hn' := not_lt.1 hn
  nlinarith [mul_nonneg h3.le (sub_nonneg.2 hn'), mul_le_mul_of_nonneg_left G1 hA.le,
    mul_lt_mul_of_pos_left hreg hγ]


theorem wr_f6_g {A C m t α β γ P nA nC : ℝ} (hA : 0 < A) (hC : 0 < C) (hm : 0 < m) (hγ : 0 < γ)
    (hP : 0 < P) (hβ : 1 ≤ t * β) (hα : α = m * β)
    (hf : (t ≤ 1 ∧ (t < 1 ∨ 1 < t * β)) ∨ (t - 1) * C * γ < m * (t * β - 1) * A) (e5 : t * P = P + m * nA)
    (e2 : P = α * nA + β * P + γ * nC) : 0 < -(C * nA) - A * nC := by
  have h1 : m * nA = (t - 1) * P := by linarith
  have h2 : γ * nC = P * (1 - t * β) := by linear_combination (-1) * e2 - β * h1 - nA * hα
  have hkey : m * γ * (-(C * nA) - A * nC) = P * (m * (t * β - 1) * A - (t - 1) * C * γ) := by
    linear_combination (-C * γ) * h1 + (-A * m) * h2
  have hpos : 0 < m * (t * β - 1) * A - (t - 1) * C * γ := by
    rcases hf with h | h
    · obtain ⟨h, h'⟩ := h
      rcases h' with h' | h'
      · nlinarith [mul_nonneg (mul_nonneg hm.le (sub_nonneg.2 hβ)) hA.le, mul_pos (sub_pos.2 h') (mul_pos hC hγ)]
      · nlinarith [mul_pos (mul_pos hm (sub_pos.2 h')) hA, mul_nonneg (sub_nonneg.2 h) (mul_pos hC hγ).le]
    · linarith
  have : 0 < m * γ * (-(C * nA) - A * nC) := by rw [hkey]; exact mul_pos hP hpos
  exact (mul_pos_iff_of_pos_left (mul_pos hm hγ)).1 this


theorem w_core_g (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht : 0 < t) (hm : 0 < s + t - 1)
    (hDK : k0DK x ≤ 0) (hΔ : 0 ≤ Delta24 x)
    (hreg : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1)) :
    vmAl x = (s + t - 1) * vmBe x ∧ 1 ≤ t * vmBe x ∧ 0 < vmBe x + vmGa x - 1 ∧
      vmA x * (t * vmBe x - 1) < vmC x * vmGa x ∧ vmA x * (-k0DK x) < vmC x * k0c6 x ∧
      (k0DK x < 0 → 1 < t * vmBe x) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have ha4 := vm_a4_pos F
  have hc2 := w_pos_c2 F hkJ hc hRA hdec ht hm
  obtain ⟨r1, r2, r3⟩ := w_rel F hkJ hc hRA hdec ht
  have hX := w_X F hkJ hdec hm hΔ
  have hc2d : k0c2 x = oblX0 x 4 + k0DK x := by unfold k0c2 k0DK; ring
  have hc6 : k0c6 x = k0c2 x + oblX0 x 5 - oblX0 x 4 := by
    have := k0_R2 x; have hk := k0_Kaff_zero F hkJ; linarith
  obtain ⟨q1, q2, q3, q4⟩ := w_k6real_g hA hC ht hal hga r1 r2 r3 hc2 hc2d hc6 hDK hX hreg
  have e1 : k0c2 x * (t * vmBe x - 1) = -k0DK x := by linear_combination r2 - hc2d
  refine ⟨q1, q2, q3, q4, ?_, fun hd => ?_⟩
  swap
  · by_contra hn
    nlinarith [mul_nonneg hc2.le (sub_nonneg.2 (not_lt.1 hn))]
  have := mul_lt_mul_of_pos_left q4 hc2
  nlinarith [this]


theorem w_f6_g (F : S0xFac 9 s0x_S24 x) (hc : K0Ch64 x) (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hm : 0 < s + t - 1)
    (hga : 0 < vmGa x) (hal : vmAl x = (s + t - 1) * vmBe x) (hbe : 1 ≤ t * vmBe x)
    (hf : (t ≤ 1 ∧ (t < 1 ∨ 1 < t * vmBe x)) ∨ (t - 1) * vmC x * vmGa x < (s + t - 1) * (t * vmBe x - 1) * vmA x) :
    0 < ⟪F.N 6, wV1 x⟫ := by
  obtain ⟨hA, -, hC⟩ := vm_ABC_pos F
  have f4 : F.f 6 (x 4) < 0 := F.neg 6 4 (by decide)
  have e5 := w_e5 F hdec 6
  have e2 := w_e2 F hc hRA hdec 6
  rw [F.zero 6 5 (by decide), F.zero 6 3 (by decide)] at e5
  rw [F.zero 6 2 (by decide), F.zero 6 3 (by decide)] at e2
  apply w_pos_of F
  have := wr_f6_g (A := vmA x) (C := vmC x) (m := s + t - 1) (t := t) (α := vmAl x) (β := vmBe x)
    (γ := vmGa x) (P := -F.f 6 (x 4)) (nA := F.f 6 (x 0) - F.f 6 (x 4)) (nC := F.f 6 (x 6) - F.f 6 (x 4))
    hA hC hm hga (neg_pos.2 f4) hbe hal hf (by linear_combination e5) (by linear_combination e2)
  exact this


theorem w_lex_g (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (ht : 0 < t) (hm : 0 < s + t - 1) (hal : vmAl x = (s + t - 1) * vmBe x) (hga : 0 < vmGa x)
    (hbe : 1 ≤ t * vmBe x) :
    LexLt3 (lexZ F wL (wFr x) 6) (lexZ F wL (wFr x) 0) ∧
    LexLt3 (lexZ F wL (wFr x) 2) (lexZ F wL (wFr x) 5) := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨hCA, hCB⟩ := vm_orth hc hdec
  obtain ⟨vA, vC, vB, v2, v5⟩ := w_vals F hc hRA hdec
  have hAC : ⟪x 0 - x 4, x 6 - x 4⟫ = 0 := by rw [real_inner_comm]; exact hCA
  have hA' : ⟪x 0 - x 4, x 0 - x 4⟫ = vmA x := rfl
  have l1 : ⟪x 0, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫ = vmA x := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, hA']
    rw [hCA]; ring
  have l0 : ⟪x 0, wV1 x⟫ - ⟪x 6, wV1 x⟫ = 0 := by
    rw [← inner_sub_left, show x 0 - x 6 = (x 0 - x 4) - (x 6 - x 4) by abel, inner_sub_left, vA, vC]; ring
  have m0 : ⟪x 5, wV1 x⟫ - ⟪x 2, wV1 x⟫ > 0 := by
    rw [← inner_sub_left, show x 5 - x 2 = (x 5 - x 4) - (x 2 - x 4) by abel, inner_sub_left, v2]
    have h1 : 0 < t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) := by
      have : t * (⟪x 5 - x 4, wV1 x⟫ - -(vmAl x + vmGa x)) =
          -(s + t - 1) + t * vmAl x + t * vmGa x := by linear_combination v5
      rw [this, hal]
      nlinarith [mul_nonneg hm.le (sub_nonneg.2 hbe), mul_pos ht hga]
    exact (mul_pos_iff_of_pos_left ht).1 h1
  constructor
  · show LexLt3 (⟪x 6, wV1 x⟫, ⟪x 6, x 0 - x 4⟫, ⟪x 6, x 4 - x 3⟫) (⟪x 0, wV1 x⟫, ⟪x 0, x 0 - x 4⟫, ⟪x 0, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    right
    exact ⟨l0, Or.inl (by linarith)⟩
  · show LexLt3 (⟪x 2, wV1 x⟫, ⟪x 2, x 0 - x 4⟫, ⟪x 2, x 4 - x 3⟫) (⟪x 5, wV1 x⟫, ⟪x 5, x 0 - x 4⟫, ⟪x 5, x 4 - x 3⟫)
    unfold LexLt3 LexPos3
    dsimp only
    left
    exact m0


/-! ### Main theorem -/

/-- **W corner closer** (type 24, right-angle chord-64 residue): the view `W = lex(-(e_A/A + e_C/C), +e_A, -e_B)`
closes. -/
theorem lexAny_of_W_g (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x ≤ 0) (hΔ : 0 ≤ Delta24 x) (h4 : 1 ≤ oblX0 x 4)
    (hreg : vmA x < wKap7 x * vmC x)
    (ht : (t ≤ 1 ∧ (t < 1 ∨ k0DK x < 0)) ∨ (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x) : Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hm : 0 < s + t - 1 := by linarith
  have hal := vm_alpha_pos F hc hRA hdec
  have hga := vm_gamma_pos F hc hRA hdec
  have hreg' : vmA x * vmAl x < vmC x * (vmBe x + vmGa x - 1) := by
    have h := mul_lt_mul_of_pos_right hreg hal
    have e : wKap7 x * vmC x * vmAl x = (vmBe x + vmGa x - 1) * vmC x := by
      unfold wKap7; field_simp
    rw [e] at h; linarith
  obtain ⟨hrel, hbe, hbg, hk6, hDKC, himp⟩ := w_core_g F hkJ hc hRA hdec ht0 hm hDK hΔ hreg'
  have ht' : (t ≤ 1 ∧ (t < 1 ∨ 1 < t * vmBe x)) ∨ (t - 1) * vmC x * vmGa x < (s + t - 1) * (t * vmBe x - 1) * vmA x := by
    rcases ht with ⟨h, h'⟩ | h
    · exact Or.inl ⟨h, h'.imp id himp⟩
    · right
      have h' := mul_lt_mul_of_pos_right h hga
      have e : (s + t - 1) * wKap6 x t * vmA x * vmGa x = (s + t - 1) * (t * vmBe x - 1) * vmA x := by
        unfold wKap6; field_simp
      rw [e] at h'; linarith
  have hc4 := w_c4 F hkJ hDKC
  obtain ⟨l60, l25⟩ := w_lex_g F hc hRA hdec ht0 hm hrel hga hbe
  have f4 := w_f4 F
  have f4b : 0 < ⟪F.N 4, x 4 - x 3⟫ := by
    have f3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [F.inner_sub, F.zero 4 4 (by decide)]; linarith
  have f4a : ⟪F.N 4, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  refine lexAny_of_view F wL (wFr x) wRim ({3, 4, 6, 7, 8} : Finset (Fin 9)) ({0, 1, 2, 5} : Finset (Fin 9))
    [(1, 0, .neg), (3, 0, .pos), (4, 0, .zero), (8, 0, .pos), (5, 0, .neg), (6, 0, .pos), (7, 0, .pos),
      (2, 0, .neg), (0, 0, .neg)]
    ⟨w_f1 F, w_f3 F, f4, w_f8 F, w_f5 F h4, w_f6_g F hc hRA hdec hm hga hrel hbe ht',
      w_f7 F hc hRA hdec hal hreg', w_f2 F hc hRA hdec hga hrel hk6, w_f0 F hc4⟩
    [] trivial [(4, true)] ?_ [[(6, 0)], [(2, 5)]] ⟨l60, l25⟩ (by decide)
  show LexPos3 ⟪F.N 4, wV1 x⟫ ⟪F.N 4, x 0 - x 4⟫ ⟪F.N 4, x 4 - x 3⟫
  exact Or.inr ⟨f4, Or.inr ⟨f4a, f4b⟩⟩

theorem lexAny_of_W (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hΔ : 0 ≤ Delta24 x) (h4 : 1 ≤ oblX0 x 4)
    (hreg : vmA x < wKap7 x * vmC x)
    (ht : t ≤ 1 ∨ (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x) : Gen.LexAny F :=
  lexAny_of_W_g F hkJ hc hRA hdec ht0 hst hDK.le hΔ h4 hreg (by
    rcases ht with h | h
    · exact Or.inl ⟨h, Or.inr hDK⟩
    · exact Or.inr h)

/-- `lexAny_of_W` with `CbarIn` (only `Delta24 >= 0` is used). -/
theorem lexAny_of_W_cbar (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (hDK : k0DK x < 0) (hCbar : Minimality.T24.CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (hreg : vmA x < wKap7 x * vmC x)
    (ht : t ≤ 1 ∨ (t - 1) * vmC x < (s + t - 1) * wKap6 x t * vmA x) : Gen.LexAny F :=
  lexAny_of_W F hkJ hc hRA hdec ht0 hst hDK hCbar.2.2.2 h4 hreg ht

/-- The `t <= 1` case: no `kappa_6` hypothesis. -/
theorem lexAny_of_W_t1 (F : S0xFac 9 s0x_S24 x)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hc : K0Ch64 x)
    (hRA : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t) (hst : 1 < s + t)
    (ht1 : t ≤ 1) (hDK : k0DK x < 0) (hCbar : Minimality.T24.CbarIn x) (h4 : 1 ≤ oblX0 x 4)
    (hreg : vmA x < wKap7 x * vmC x) : Gen.LexAny F :=
  lexAny_of_W_cbar F hkJ hc hRA hdec ht0 hst hDK hCbar h4 hreg (Or.inl ht1)

end Minimality.T24.OSpec
