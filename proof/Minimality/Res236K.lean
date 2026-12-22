module

public import Minimality.A20Orbit
public import Minimality.B17S5
public import Minimality.Type24VVFree
public import Minimality.Type08Lemmas
public import Minimality.Type24HoleAtlas
public import Minimality.Type24HiddenCone
public import Minimality.MonoCorner
public import Minimality.Q4Lex
public import Minimality.Sym24Transport
public import Minimality.Type24RayQuad

@[expose] public section

set_option autoImplicit false

/-!
# res236k: closers K1, K2, K3 for the leaf `Wire60.Res236W` (Astra A27 secs. 1-3)
-/

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC Minimality.T24.Kenobi
open Minimality.LexCell Minimality.B17 Minimality.H24K.SAT

namespace Minimality.Res236K

variable {x : Fin 7 → ℝ³}

/-! ## Frame helpers -/

theorem exists_view {a b c : ℝ³} (hD : det3 a b c ≠ 0) (α β γ : ℝ) :
    ∃ v : ℝ³, ⟪a, v⟫ = α ∧ ⟪b, v⟫ = β ∧ ⟪c, v⟫ = γ := by
  let φ : ℝ³ →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v => ![⟪a, v⟫, ⟪b, v⟫, ⟪c, v⟫]
      map_add' := by intro v w; ext i; fin_cases i <;> simp [inner_add_right]
      map_smul' := by intro r v; ext i; fin_cases i <;> simp [real_inner_smul_right] }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    have h2 := congrFun hv 2
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    exact eq_zero_of_inner3 hD h0 h1 h2
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj
  obtain ⟨v, hv⟩ := hsurj ![α, β, γ]
  refine ⟨v, ?_, ?_, ?_⟩
  · have := congrFun hv 0; simpa [φ] using this
  · have := congrFun hv 1; simpa [φ] using this
  · have := congrFun hv 2; simpa [φ] using this

theorem exists_cap (F : S0xFac 9 s0x_S24 x) (Z : ℝ³) : ∃ α β γ : ℝ, Z = capView x α β γ := by
  have hli := li_of_det3 _ _ _ (det3_e026_ne F)
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ³ := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ![x 0 - x 1, x 2 - x 1, x 6 - x 1] := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨b.repr Z 0, b.repr Z 1, b.repr Z 2, ?_⟩
  conv_lhs => rw [← b.sum_repr Z]
  simp only [Fin.sum_univ_three, hb, capView]
  simp

theorem hrep' (F : S0xFac 9 s0x_S24 x) (v : Fin 7) :
    x v - x 1 = capView x (oblX0 x v) (oblX2 x v) (oblX6 x v) := Cell2LC.hrep x F v

theorem x3x6_cap (F : S0xFac 9 s0x_S24 x) :
    x 3 - x 6 = capView x (oblX0 x 3) (oblX2 x 3) (oblX6 x 3 - 1) := by
  have h := Cell2LC.hrep x F 3
  simp only [capView]
  calc x 3 - x 6 = (x 3 - x 1) - (x 6 - x 1) := by abel
    _ = _ := by rw [h]; module

/-! ### facet values on the frame (copies of the private lemmas of `Type24Piece2`) -/

theorem inner_cap0 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 0, capView x ca cb cc⟫ = cc * F.f 0 (x 6) := by
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide), sub_self,
    mul_zero, zero_add, sub_zero]

theorem inner_cap1 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 1, capView x ca cb cc⟫ = cb * F.f 1 (x 2) := by
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide), sub_self,
    mul_zero, zero_add, add_zero, sub_zero]

theorem inner_cap5 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 5, capView x ca cb cc⟫ = ca * F.f 5 (x 0) := by
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide), sub_self,
    mul_zero, add_zero, sub_zero]

theorem inner_cap7 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 7, capView x ca cb cc⟫ = (-F.f 7 (x 1)) * (-omega3 x * ca + cb + cc) := by
  have T := M4.type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ev := M4.fac_eval F 7 3
  rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
  have e3 := M4.eq3 F
  have hprod : oblX0 x 3 * ((F.f 7 (x 0) - F.f 7 (x 1)) - omega3 x * F.f 7 (x 1)) = 0 := by
    linear_combination -ev + F.f 7 (x 1) * e3
  have hd0 : F.f 7 (x 0) - F.f 7 (x 1) = omega3 x * F.f 7 (x 1) := by
    have := (mul_eq_zero.mp hprod).resolve_left ha3.ne'
    linarith
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 7 2 (by decide), F.zero 7 6 (by decide), hd0]
  ring

theorem inner_cap4 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 4, capView x ca cb cc⟫ = (-F.f 4 (x 1)) * (ca - omega4 x * cb + cc) := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have ev := M4.fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have e4 := M4.eq4 F
  have hprod : oblX2 x 4 * ((F.f 4 (x 2) - F.f 4 (x 1)) - omega4 x * F.f 4 (x 1)) = 0 := by
    linear_combination -ev + F.f 4 (x 1) * e4
  have hd2 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
    have := (mul_eq_zero.mp hprod).resolve_left hb4.ne'
    linarith
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide), hd2]
  ring

theorem inner_cap2 (F : S0xFac 9 s0x_S24 x) (ca cb cc : ℝ) :
    ⟪F.N 2, capView x ca cb cc⟫ = (-F.f 2 (x 1)) * (ca + cb - omega5 x * cc) := by
  have T := M4.type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have ev := M4.fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at ev
  have e5 := M4.eq5 F
  have hprod : oblX6 x 5 * ((F.f 2 (x 6) - F.f 2 (x 1)) - omega5 x * F.f 2 (x 1)) = 0 := by
    linear_combination -ev + F.f 2 (x 1) * e5
  have hd6 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
    have := (mul_eq_zero.mp hprod).resolve_left hc5.ne'
    linarith
  simp only [capView, inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 2 0 (by decide), F.zero 2 2 (by decide), hd6]
  ring

/-! ## K3 -/

def k3Rim : ZMod 5 → Fin 7 := ![0, 4, 6, 2, 5]
theorem k3Rim_inj : Function.Injective k3Rim := by decide
theorem k3Rim_cyc : S0xCycUD s0x_S24 k3Rim {3, 6, 7, 8} {0, 1, 2, 4, 5} := by decide +kernel

/-- Astra's reduction: `n2, n4, n5 < 0 < n7` at a view force `n0, n1 < 0`. -/
theorem k3_n01 (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) (hω4 : 0 < omega4 x) (hω5 : 0 < omega5 x)
    (Z : ℝ³) (n2 : ⟪F.N 2, Z⟫ < 0) (n4 : ⟪F.N 4, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0)
    (n7 : 0 < ⟪F.N 7, Z⟫) : ⟪F.N 0, Z⟫ < 0 ∧ ⟪F.N 1, Z⟫ < 0 := by
  obtain ⟨α, β, γ, rfl⟩ := exists_cap F Z
  rw [inner_cap2] at n2
  rw [inner_cap4] at n4
  rw [inner_cap5] at n5
  rw [inner_cap7] at n7
  rw [inner_cap0, inner_cap1]
  have e2 : 0 < -F.f 2 (x 1) := by linarith [F.neg 2 1 (by decide)]
  have e4 : 0 < -F.f 4 (x 1) := by linarith [F.neg 4 1 (by decide)]
  have e7 : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  have s2 := neg_of_mul_neg_right n2 e2.le
  have s4 := neg_of_mul_neg_right n4 e4.le
  have s7 := pos_of_mul_pos_right n7 e7.le
  have hα : 0 < α := by
    have := F.neg 5 0 (by decide)
    by_contra h; push Not at h; nlinarith
  have hγ : 0 < γ := by
    by_contra h; push Not at h
    have hβ : 0 < β := by nlinarith [mul_pos hω3 hα]
    nlinarith [mul_nonneg hω5.le (neg_nonneg.2 h)]
  have hβ : 0 < β := by
    by_contra h; push Not at h
    have hγ' : 0 < γ := by nlinarith [mul_pos hω3 hα]
    nlinarith [mul_nonneg hω4.le (neg_nonneg.2 h)]
  constructor
  · exact mul_neg_of_pos_of_neg hγ (F.neg 0 6 (by decide))
  · exact mul_neg_of_pos_of_neg hβ (F.neg 1 2 (by decide))

/-- **K3 closer.**  A view `Z` with `z2 = z5 = z6 > z0` and facet signs `n2, n4, n5 < 0 < n3, n6, n7, n8`
(`n0, n1 < 0` follow), and a tilt `T` with `z5 < z2 < z6`, give `Gen.LexAny F` (rim `0-4-6-2-5`). -/
theorem k3_lexAny (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) (hω4 : 0 < omega4 x) (hω5 : 0 < omega5 x)
    (Z T : ℝ³) (hZ26 : ⟪x 6, Z⟫ = ⟪x 2, Z⟫) (hZ25 : ⟪x 5, Z⟫ = ⟪x 2, Z⟫) (hZ05 : ⟪x 0, Z⟫ < ⟪x 5, Z⟫)
    (hT62 : ⟪x 2, T⟫ < ⟪x 6, T⟫) (hT25 : ⟪x 5, T⟫ < ⟪x 2, T⟫)
    (n2 : ⟪F.N 2, Z⟫ < 0) (n4 : ⟪F.N 4, Z⟫ < 0) (n5 : ⟪F.N 5, Z⟫ < 0)
    (n3 : 0 < ⟪F.N 3, Z⟫) (n6 : 0 < ⟪F.N 6, Z⟫) (n7 : 0 < ⟪F.N 7, Z⟫) (n8 : 0 < ⟪F.N 8, Z⟫) :
    Gen.LexAny F := by
  obtain ⟨n0, n1⟩ := k3_n01 F hω3 hω4 hω5 Z n2 n4 n5 n7
  refine gen_closer F k3Rim (by norm_num) k3Rim_inj _ _ k3Rim_cyc Z T 0 ?_ ?_ [(0, 4), (4, 3), (3, 2)] ?_ (by decide)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl n3
    · exact Or.inl n6
    · exact Or.inl n7
    · exact Or.inl n8
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (neg_pos.2 n0)
    · exact Or.inl (neg_pos.2 n1)
    · exact Or.inl (neg_pos.2 n2)
    · exact Or.inl (neg_pos.2 n4)
    · exact Or.inl (neg_pos.2 n5)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ll_of_lt hZ05
    · exact ll_of_eq_lt hZ25 hT25
    · exact ll_of_eq_lt hZ26.symm hT62

/-- The K3 views: `Z` with depths `(H5, 1, 1)` on `A, B, C` and `T` with `(-(f+1)/d, 0, 1)`. -/
theorem k3_views (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x) :
    ∃ Z T : ℝ³, ⟪x 6, Z⟫ = ⟪x 2, Z⟫ ∧ ⟪x 5, Z⟫ = ⟪x 2, Z⟫ ∧ ⟪x 0, Z⟫ < ⟪x 5, Z⟫ ∧
      ⟪x 2, T⟫ < ⟪x 6, T⟫ ∧ ⟪x 5, T⟫ < ⟪x 2, T⟫ := by
  have Tt := M4.type24OfFac F
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hf : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hω : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by
    unfold omega5; field_simp
  obtain ⟨Z, hZa, hZb, hZc⟩ := exists_view (det3_e026_ne F) ((1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) 1 1
  obtain ⟨T, hTa, hTb, hTc⟩ := exists_view (det3_e026_ne F) (-(oblX6 x 5 + 1) / oblX0 x 5) 0 1
  have r5 := hrep' F 5
  have i5 : ∀ v : ℝ³, ⟪x 5 - x 1, v⟫ = oblX0 x 5 * ⟪x 0 - x 1, v⟫ + oblX2 x 5 * ⟪x 2 - x 1, v⟫ +
      oblX6 x 5 * ⟪x 6 - x 1, v⟫ := fun v => by
    rw [r5]; simp only [capView, inner_add_left, real_inner_smul_left]
  have e5Z := i5 Z
  have e5T := i5 T
  rw [hZa, hZb, hZc] at e5Z
  rw [hTa, hTb, hTc] at e5T
  have s : ∀ (j : Fin 7) (v : ℝ³), ⟪x j, v⟫ = ⟪x j - x 1, v⟫ + ⟪x 1, v⟫ := fun j v => by
    rw [inner_sub_left]; ring
  refine ⟨Z, T, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s 6 Z, s 2 Z, hZc, hZb]
  · rw [s 5 Z, s 2 Z, hZb, e5Z]; field_simp; ring
  · rw [s 5 Z, s 0 Z, hZa, e5Z]
    have : (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 < 1 := by
      rw [div_lt_one hd]; nlinarith [mul_pos hω5 hf]
    field_simp at e5Z ⊢
    nlinarith [mul_pos hω5 hf]
  · rw [s 6 T, s 2 T, hTc, hTb]; linarith
  · rw [s 5 T, s 2 T, hTb, e5T]; field_simp; nlinarith

/-! ## K1 -/

/-- `mu = -M . D`, `M = x4 - x0`, `D = x2 - x6`. -/
noncomputable def mu4 (x : Fin 7 → ℝ³) : ℝ := -⟪x 4 - x 0, x 2 - x 6⟫
/-- `P4 = M . (x3 - x6)`. -/
noncomputable def P4 (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 3 - x 6⟫
/-- The K1 view `T4 = mu (x3 - x6) + P4 D` (`= mu W + R D` of Astra's (2)). -/
noncomputable def T4 (x : Fin 7 → ℝ³) : ℝ³ := mu4 x • (x 3 - x 6) + P4 x • (x 2 - x 6)
/-- `Delta = N . T4`, `N = x5 - x0`. -/
noncomputable def Delta4 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, T4 x⟫

theorem inner_Tv (F : S0xFac 9 s0x_S24 x) (m P : ℝ) (t : Fin 9) :
    ⟪F.N t, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ =
      m * (F.f t (x 3) - F.f t (x 6)) + P * (F.f t (x 2) - F.f t (x 6)) := by
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub]

theorem M_T4 (x : Fin 7 → ℝ³) : ⟪x 4 - x 0, T4 x⟫ = 0 := by
  simp only [T4, inner_add_right, real_inner_smul_right, mu4, P4]; ring

/-- The facet signs (8) at `m (x3 - x6) + P D`, `m >= 0 < P` (no `Residue236` input). -/
theorem k1_signs (F : S0xFac 9 s0x_S24 x) (hr : oblX6 x 3 ≤ 1) (hω5 : 0 < omega5 x) (m P : ℝ) (hm : 0 ≤ m)
    (hP : 0 < P) :
    0 < ⟪F.N 0, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ ∧ 0 < ⟪F.N 2, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ ∧
    0 < ⟪F.N 6, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ ∧ ⟪F.N 1, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ < 0 ∧
    ⟪F.N 4, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ < 0 ∧ ⟪F.N 8, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ < 0 ∧
    ⟪F.N 5, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ = m * (oblX0 x 3 * F.f 5 (x 0)) ∧
    ⟪F.N 7, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ = 0 := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hq : 0 < oblX2 x 3 := Tt.X2_pos (v := 3) (by decide)
  have fr := fun t => B17.b17_frep F t 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_Tv]
    have h := fr 0
    rw [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h
    have h6 := F.neg 0 6 (by decide)
    rw [F.zero 0 2 (by decide)]
    nlinarith [mul_nonneg hm (mul_nonneg (sub_nonneg.2 hr) (neg_nonneg.2 h6.le)), mul_pos hP (neg_pos.2 h6)]
  · have hy : ⟪F.N 2, x 3 - x 6⟫ = (-F.f 2 (x 1)) * (oblX0 x 3 + oblX2 x 3 - omega5 x * (oblX6 x 3 - 1)) := by
      rw [x3x6_cap F, inner_cap2]
    have hy' : 0 ≤ ⟪F.N 2, x 3 - x 6⟫ := by
      rw [hy]
      have : 0 ≤ oblX0 x 3 + oblX2 x 3 - omega5 x * (oblX6 x 3 - 1) := by
        nlinarith [mul_nonneg hω5.le (sub_nonneg.2 hr)]
      exact mul_nonneg (by linarith [F.neg 2 1 (by decide)]) this
    have hD : 0 < ⟪F.N 2, x 2 - x 6⟫ := by
      rw [F.inner_sub, F.zero 2 2 (by decide)]; linarith [F.neg 2 6 (by decide)]
    simp only [inner_add_right, real_inner_smul_right]
    nlinarith [mul_nonneg hm hy', mul_pos hP hD]
  · rw [inner_Tv, F.zero 6 3 (by decide), F.zero 6 2 (by decide)]
    nlinarith [mul_nonneg hm (neg_nonneg.2 (F.neg 6 6 (by decide)).le), mul_pos hP (neg_pos.2 (F.neg 6 6 (by decide)))]
  · rw [inner_Tv]
    have h := fr 1
    rw [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h
    have h2 := F.neg 1 2 (by decide)
    rw [F.zero 1 6 (by decide)]
    nlinarith [mul_nonneg hm (mul_nonneg hq.le (neg_nonneg.2 h2.le)), mul_pos hP (neg_pos.2 h2)]
  · rw [inner_Tv, F.zero 4 6 (by decide)]
    nlinarith [mul_nonneg hm (neg_nonneg.2 (F.neg 4 3 (by decide)).le), mul_pos hP (neg_pos.2 (F.neg 4 2 (by decide)))]
  · rw [inner_Tv, F.zero 8 3 (by decide), F.zero 8 6 (by decide)]
    nlinarith [mul_pos hP (neg_pos.2 (F.neg 8 2 (by decide)))]
  · rw [inner_Tv]
    have h := fr 5
    rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h
    rw [F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
    linear_combination m * h
  · rw [inner_Tv, F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)]; ring

theorem n7_A (F : S0xFac 9 s0x_S24 x) (hω3 : 0 < omega3 x) : ⟪F.N 7, x 0 - x 1⟫ < 0 := by
  have : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
  rw [this, inner_cap7]
  nlinarith [F.neg 7 1 (by decide)]

theorem uu_expand (A B : ℝ³) :
    ⟪⟪B, B⟫ • A - ⟪A, B⟫ • B, ⟪B, B⟫ • A - ⟪A, B⟫ • B⟫ = ⟪B, B⟫ * (⟪A, A⟫ * ⟪B, B⟫ - ⟪A, B⟫ ^ 2) := by
  have c := real_inner_comm A B
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [c]; ring

/-- Strict Gram inequality for the frame vectors `A, B`. -/
theorem gram_AB (F : S0xFac 9 s0x_S24 x) : ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2 <
    ⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  have hli := li_of_det3 _ _ _ (det3_e026_ne F)
  set u : ℝ³ := ⟪x 2 - x 1, x 2 - x 1⟫ • (x 0 - x 1) - ⟪x 0 - x 1, x 2 - x 1⟫ • (x 2 - x 1) with hu
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : ⟪x 2 - x 1, x 2 - x 1⟫ • (x 0 - x 1) + (-⟪x 0 - x 1, x 2 - x 1⟫) • (x 2 - x 1) +
        (0 : ℝ) • (x 6 - x 1) = 0 := by
      calc _ = u := by rw [hu]; module
        _ = 0 := h0
    have := Fintype.linearIndependent_iff.1 hli ![⟪x 2 - x 1, x 2 - x 1⟫, -⟪x 0 - x 1, x 2 - x 1⟫, 0]
      (by simpa [Fin.sum_univ_three] using h1) 0
    simp only [Matrix.cons_val_zero] at this
    exact hX.ne' this
  have hpos : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu0
  have hexp : ⟪u, u⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ * (⟪x 0 - x 1, x 0 - x 1⟫ * ⟪x 2 - x 1, x 2 - x 1⟫ -
      ⟪x 0 - x 1, x 2 - x 1⟫ ^ 2) := uu_expand _ _
  rw [hexp] at hpos
  have := pos_of_mul_pos_right hpos hX.le
  linarith

theorem k1_depthB (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫)) (m P : ℝ) (hm : 0 ≤ m) (hP : 0 < P) :
    0 < ⟪x 2 - x 1, m • (x 3 - x 6) + P • (x 2 - x 6)⟫ := by
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hx := Minimality.H24.SAT.inj_of_fac F
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hx.ne (by decide)))
  obtain ⟨o01, -, o12⟩ := hO
  have gab := gram_AB F
  have e3 := M4.eq3 F
  have hy : ⟪x 2 - x 1, x 3 - x 6⟫ =
      oblX0 x 3 * ⟪x 2 - x 1, x 0 - x 1⟫ + oblX2 x 3 * ⟪x 2 - x 1, x 2 - x 1⟫ +
        (oblX6 x 3 - 1) * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [x3x6_cap F, VVFree.inner_capView_split]
  have hD : ⟪x 2 - x 1, x 2 - x 6⟫ = ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ := by
    rw [show x 2 - x 6 = (x 2 - x 1) - (x 6 - x 1) by abel, inner_sub_right]
  have c := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  rw [c] at hy
  have hq : oblX2 x 3 = omega3 x * oblX0 x 3 + 1 - oblX6 x 3 := by linarith
  set a := ⟪x 0 - x 1, x 2 - x 1⟫ with ha
  set g := ⟪x 0 - x 1, x 0 - x 1⟫ with hg
  set X := ⟪x 2 - x 1, x 2 - x 1⟫ with hXd
  set bc := ⟪x 2 - x 1, x 6 - x 1⟫ with hbc
  have hwX : -a < omega3 x * X := by
    by_contra hcon
    push Not at hcon
    have hi : 0 ≤ -a := neg_nonneg.2 o01
    have h1 : g ≤ omega3 x * (-a) := by nlinarith
    have h2 : g * X ≤ omega3 x * (-a) * X := mul_le_mul_of_nonneg_right h1 hX.le
    have h3 : omega3 x * X * (-a) ≤ (-a) * (-a) := mul_le_mul_of_nonneg_right hcon hi
    nlinarith
  have hy' : 0 < ⟪x 2 - x 1, x 3 - x 6⟫ := by
    rw [hy, hq]
    nlinarith [mul_pos hp (show 0 < omega3 x * X + a by linarith),
      mul_nonneg (sub_nonneg.2 hr) (show 0 ≤ X - bc by linarith)]
  have hDp : 0 < ⟪x 2 - x 1, x 2 - x 6⟫ := by rw [hD]; linarith
  simp only [inner_add_right, real_inner_smul_right]
  nlinarith [mul_nonneg hm hy'.le, mul_pos hP hDp]

theorem k1_depth34 (x : Fin 7 → ℝ³) {s t : ℝ} (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3, T4 x⟫ - ⟪x 4, T4 x⟫ = t * Delta4 x := by
  have h := congrArg (fun y => ⟪y, T4 x⟫) hs
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left, M_T4 x] at h
  have e := M_T4 x
  rw [inner_sub_left] at e
  unfold Delta4
  rw [inner_sub_left] at *
  linarith

def k1Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
theorem k1Rim_inj : Function.Injective k1Rim := by decide
theorem k1Rim_cyc : S0xCycUD s0x_S24 k1Rim {0, 2, 3, 6} {1, 4, 5, 7, 8} := by decide +kernel

/-- **K1 closer** (Astra (6)): `mu >= 0`, `P4 > 0`, `n3(T4) >= 0`, `Delta > 0` give `Gen.LexAny F`
(rim `0-1-2-3-4`, lex view `(T4, x3 - x6, x0 - x1)`). -/
theorem k1_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω5 : 0 < omega5 x)
    (hr : oblX6 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 2 - x 1, x 2 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 2 - x 1⟫))
    {s t : ℝ} (ht : 0 < t) (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hμ : 0 ≤ mu4 x) (hP : 0 < P4 x) (h3 : 0 ≤ ⟪F.N 3, T4 x⟫) (hΔ : 0 < Delta4 x) : Gen.LexAny F := by
  obtain ⟨n0, n2, n6, n1, n4, n8, n5, n7⟩ := k1_signs F hr hω5 (mu4 x) (P4 x) hμ hP
  change 0 < ⟪F.N 0, T4 x⟫ at n0
  change 0 < ⟪F.N 2, T4 x⟫ at n2
  change 0 < ⟪F.N 6, T4 x⟫ at n6
  change ⟪F.N 1, T4 x⟫ < 0 at n1
  change ⟪F.N 4, T4 x⟫ < 0 at n4
  change ⟪F.N 8, T4 x⟫ < 0 at n8
  change ⟪F.N 5, T4 x⟫ = _ at n5
  change ⟪F.N 7, T4 x⟫ = 0 at n7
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
  have dB := k1_depthB F hO hr hrow (mu4 x) (P4 x) hμ hP
  change 0 < ⟪x 2 - x 1, T4 x⟫ at dB
  have d34 := k1_depth34 x hs (s := s) (t := t)
  have hM : 0 < ⟪x 4 - x 0, x 3 - x 6⟫ := hP
  refine gen_closer F k1Rim (by norm_num) k1Rim_inj _ _ k1Rim_cyc (T4 x) (x 3 - x 6) (x 0 - x 1) ?_ ?_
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
    · have h5 : ⟪F.N 5, T4 x⟫ ≤ 0 := by rw [n5]; nlinarith [mul_nonneg hμ (mul_nonneg hp.le (neg_nonneg.2 f5.le))]
      rcases h5.lt_or_eq with h | h
      · exact Or.inl (neg_pos.2 h)
      · exact Or.inr ⟨by rw [h, neg_zero], Or.inl (by rw [n5y]; nlinarith)⟩
    · exact lp_tie2 (by rw [n7, neg_zero]) (by rw [n7y, neg_zero]) (neg_pos.2 n7A)
    · exact Or.inl (neg_pos.2 n8)
  · intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine ll_of_lt ?_
      show ⟪x 1, T4 x⟫ < ⟪x 2, T4 x⟫
      rw [inner_sub_left] at dB; linarith
    · refine ll_of_lt ?_
      show ⟪x 4, T4 x⟫ < ⟪x 3, T4 x⟫
      nlinarith [mul_pos ht hΔ]
    · refine ll_of_eq_lt ?_ ?_
      · show ⟪x 0, T4 x⟫ = ⟪x 4, T4 x⟫
        have := M_T4 x; rw [inner_sub_left] at this; linarith
      · show ⟪x 0, x 3 - x 6⟫ < ⟪x 4, x 3 - x 6⟫
        rw [inner_sub_left] at hM; linarith


/-! ## K2 (mirror of K1 under `pi24`) -/

open Minimality.T24.Sym in
/-- `nu = N . D`, `D = x2 - x6` (Astra's `nu`), as `- N . (x6 - x2)`. -/
noncomputable def mu5 (x : Fin 7 → ℝ³) : ℝ := -⟪x 5 - x 0, x 6 - x 2⟫
/-- `P5 = N . (x3 - x2)`. -/
noncomputable def P5 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, x 3 - x 2⟫
/-- The K2 view `T5 = nu (x3 - x2) + P5 (x6 - x2)` (Astra: `nu W - S D`). -/
noncomputable def T5 (x : Fin 7 → ℝ³) : ℝ³ := mu5 x • (x 3 - x 2) + P5 x • (x 6 - x 2)
/-- `Delta = M . T5`, `M = x4 - x0`. -/
noncomputable def Delta5 (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, T5 x⟫

theorem mu4_pi24 (x : Fin 7 → ℝ³) : mu4 (x ∘ Sym.pi24) = mu5 x := rfl
theorem P4_pi24 (x : Fin 7 → ℝ³) : P4 (x ∘ Sym.pi24) = P5 x := rfl
theorem T4_pi24 (x : Fin 7 → ℝ³) : T4 (x ∘ Sym.pi24) = T5 x := rfl
theorem Delta4_pi24 (x : Fin 7 → ℝ³) : Delta4 (x ∘ Sym.pi24) = Delta5 x := rfl

/-- **K2 closer** (Astra (7)): `nu >= 0`, `P5 > 0`, `n3(T5) >= 0`, `Delta > 0` give `Gen.LexAny F`
(mirror of `k1_lexAny`; rim `0-1-6-3-5`). -/
theorem k2_lexAny (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hω3 : 0 < omega3 x) (hω4 : 0 < omega4 x)
    (hq : oblX2 x 3 ≤ 1)
    (hrow : 0 ≤ -⟪x 0 - x 1, x 0 - x 1⟫ + omega3 x * ⟪x 6 - x 1, x 6 - x 1⟫ +
      (omega3 x - 1) * (-⟪x 0 - x 1, x 6 - x 1⟫))
    {s t : ℝ} (ht : 0 < t) (hs : x 3 - x 0 = s • (x 5 - x 0) + t • (x 4 - x 0))
    (hμ : 0 ≤ mu5 x) (hP : 0 < P5 x) (h3 : 0 ≤ ⟪F.N 3, T5 x⟫) (hΔ : 0 < Delta5 x) : Gen.LexAny F := by
  have hω5 : 0 < omega5 (x ∘ Sym.pi24) := by
    have := Sym.omega4_comp_pi24 (x ∘ Sym.pi24)
    rw [Function.comp_assoc] at this
    have e : (Sym.pi24 ∘ Sym.pi24 : Fin 7 → Fin 7) = id := funext fun i => Sym.pi24_pi24 i
    rw [e, Function.comp_id] at this
    rw [← this]; exact hω4
  exact Sym.lexAny_sym F (k1_lexAny (Sym.sym24 F) (A20Mirror.ob1_comp_pi24 hO)
    (by rw [Sym.omega3_comp_pi24]; exact hω3) hω5 (by rw [A20Mirror.oblX6_pi24_3]; exact hq)
    (by rw [Sym.omega3_comp_pi24]; exact hrow) ht hs hμ hP h3 hΔ)


/-! ## n7(Z) forced (identity (10)) -/

/-- Pure core of the `Alt236` disjunct-B contradiction ("both apex depths below `min (P, H)`"). -/
theorem alt_core (ω p P H s t q r : ℝ) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t)
    (hq : q + r = ω * p + 1) (hpos : 0 < P + ω * H)
    (α4 β4 γ4 α5 β5 γ5 : ℝ) (a5 : 0 < α5) (b5 : 1 < α5 + β5 + γ5) (c5 : β5 + γ5 - 1 < ω * α5)
    (h4P : α4 * P + (β4 + γ4) * H < P) (h5P : α5 * P + (β5 + γ5) * H < P)
    (h5H : α5 * P + (β5 + γ5) * H < H)
    (hrel : p * P + (q + r) * H - P =
      s * (α4 * P + (β4 + γ4) * H - P) + t * (α5 * P + (β5 + γ5) * H - P)) : False := by
  rcases le_or_gt H P with hHP | hHP
  · rcases lt_trichotomy H 0 with hH | hH | hH
    · nlinarith [mul_pos (show 0 < ω * α5 - (β5 + γ5 - 1) by linarith) (neg_pos.2 hH), mul_pos a5 hpos]
    · subst hH
      nlinarith [mul_pos a5 (show 0 < P by simpa using hpos)]
    · nlinarith [mul_nonneg a5.le (sub_nonneg.2 hHP), mul_pos (show 0 < α5 + β5 + γ5 - 1 by linarith) hH]
  · have e : p * P + (q + r) * H - P = p * (P + ω * H) + (H - P) := by rw [hq]; ring
    nlinarith [mul_pos hp hpos, mul_pos hs (show 0 < P - (α4 * P + (β4 + γ4) * H) by linarith),
      mul_pos ht (show 0 < P - (α5 * P + (β5 + γ5) * H) by linarith)]

/-- Facet-7 strict support at an apex `y ∉ 236`. -/
theorem apex_c (F : S0xFac 9 s0x_S24 x) {y : Fin 7} (hy : y ∉ s0x_S24 7) :
    oblX2 x y + oblX6 x y - 1 < omega3 x * oblX0 x y := by
  have h := F.inner_sub 7 y 1
  rw [hrep' F y, inner_cap7] at h
  have hn := F.neg 7 y hy
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  by_contra hc
  push Not at hc
  nlinarith [mul_nonneg hκ.le (show 0 ≤ oblX2 x y + oblX6 x y - 1 - omega3 x * oblX0 x y by linarith)]

theorem n7_ABC (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, x 0 - x 1⟫ = (-F.f 7 (x 1)) * (-omega3 x) ∧ ⟪F.N 7, x 2 - x 1⟫ = -F.f 7 (x 1) ∧
      ⟪F.N 7, x 6 - x 1⟫ = -F.f 7 (x 1) := by
  have a : x 0 - x 1 = capView x 1 0 0 := by simp [capView]
  have b : x 2 - x 1 = capView x 0 1 0 := by simp [capView]
  have c : x 6 - x 1 = capView x 0 0 1 := by simp [capView]
  rw [a, b, c, inner_cap7, inner_cap7, inner_cap7]
  refine ⟨by ring, by ring, by ring⟩

theorem inner_cap_V (V : ℝ³) (ca cb cc : ℝ) :
    ⟪V, capView x ca cb cc⟫ = ca * ⟪V, x 0 - x 1⟫ + cb * ⟪V, x 2 - x 1⟫ + cc * ⟪V, x 6 - x 1⟫ :=
  VVFree.inner_capView_split V ca cb cc

/-- `V236 . V236 = p (P + w H)`, `P = -A.V`, `H = -B.V`; and `C.V = B.V`. -/
theorem foot_facts (F : S0xFac 9 s0x_S24 x) :
    ⟪x 6 - x 1, footVec (x 2) (x 6) (x 3)⟫ = ⟪x 2 - x 1, footVec (x 2) (x 6) (x 3)⟫ ∧
    ⟪footVec (x 2) (x 6) (x 3), footVec (x 2) (x 6) (x 3)⟫ =
      oblX0 x 3 * (-⟪footVec (x 2) (x 6) (x 3), x 0 - x 1⟫ +
        omega3 x * (-⟪footVec (x 2) (x 6) (x 3), x 2 - x 1⟫)) := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 3) (hx.ne (show (2 : Fin 7) ≠ 6 by decide))
  set V := footVec (x 2) (x 6) (x 3) with hV
  have hC : ⟪x 6 - x 1, V⟫ = ⟪x 2 - x 1, V⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith
  refine ⟨hC, ?_⟩
  have hC' : ⟪V, x 6 - x 1⟫ = ⟪V, x 2 - x 1⟫ := by
    rw [← real_inner_comm V (x 6 - x 1), ← real_inner_comm V (x 2 - x 1)]; exact hC
  have hVe := footVec_eq (x 2) (x 6) (x 3)
  rw [← hV] at hVe
  have hperp : ⟪V, x 2 - x 6⟫ = 0 := by
    rw [inner_sub_right, real_inner_comm (x 2) V, real_inner_comm (x 6) V]; linarith
  have h1 : ⟪V, V⟫ = ⟪V, x 2 - x 3⟫ - footLam (x 2) (x 6) (x 3) * ⟪V, x 2 - x 6⟫ := by
    have : ⟪V, V⟫ = ⟪V, (x 2 - x 3) - footLam (x 2) (x 6) (x 3) • (x 2 - x 6)⟫ := by rw [← hVe]
    rw [this, inner_sub_right, real_inner_smul_right]
  have h2 : ⟪V, x 2 - x 3⟫ = ⟪V, x 2 - x 1⟫ - ⟪V, x 3 - x 1⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  have h3 : ⟪V, x 3 - x 1⟫ = oblX0 x 3 * ⟪V, x 0 - x 1⟫ + oblX2 x 3 * ⟪V, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪V, x 6 - x 1⟫ := by rw [hrep' F 3, inner_cap_V]
  have hw := C2E36.omega3_mul_X0 F
  rw [h1, hperp, h2, h3, hC']
  linear_combination (⟪V, x 2 - x 1⟫) * hw

/-- `Alt236` forces `(x5 - x2) . W > 0` (`W = -V236`), i.e. `x5 - x2` has negative `V236`-depth. -/
theorem x5x2_neg (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x)
    {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t) (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : U36g.Alt236 x) : ⟪x 5 - x 2, footVec (x 2) (x 6) (x 3)⟫ < 0 := by
  have hx := Minimality.H24.SAT.inj_of_fac F
  have tie := footVec_tie (C := x 3) (hx.ne (show (2 : Fin 7) ≠ 6 by decide))
  obtain ⟨hC, hVV⟩ := foot_facts F
  set V := footVec (x 2) (x 6) (x 3) with hV
  rcases hA with hA | hA
  · have h1 : ⟪x 5, V⟫ < ⟪x 6, V⟫ :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hA (min_le_left _ _))
    rw [inner_sub_left]; linarith
  · exfalso
    have h6 : ⟪x 6, V⟫ < min ⟪x 4, V⟫ ⟪x 5, V⟫ := lt_of_le_of_lt (le_max_left _ _) hA
    have h0 : ⟪x 0, V⟫ < min ⟪x 4, V⟫ ⟪x 5, V⟫ := lt_of_le_of_lt (le_max_right _ _) hA
    rw [lt_min_iff] at h6 h0
    have Tt := M4.type24OfFac F
    have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
    have a5 : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
    have f5 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
    have f4 : 0 < oblX2 x 4 := Tt.X2_pos (v := 4) (by decide)
    have e5 : oblX0 x 5 + oblX2 x 5 - 1 = omega5 x * oblX6 x 5 := by unfold omega5; field_simp
    have e4 : oblX0 x 4 + oblX6 x 4 - 1 = omega4 x * oblX2 x 4 := by unfold omega4; field_simp
    have c5 := apex_c F (y := 5) (by decide)
    have hVne : V ≠ 0 := by
      intro h0; rw [h0] at h6; simp at h6
    have hVV' : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hVne
    have hC' : ⟪V, x 6 - x 1⟫ = ⟪V, x 2 - x 1⟫ := by
      rw [← real_inner_comm V (x 6 - x 1), ← real_inner_comm V (x 2 - x 1)]; exact hC
    have cV : ∀ y : Fin 7, ⟪V, x y - x 1⟫ = oblX0 x y * ⟪V, x 0 - x 1⟫ +
        (oblX2 x y + oblX6 x y) * ⟪V, x 2 - x 1⟫ := fun y => by
      rw [hrep' F y, inner_cap_V, hC']; ring
    have sV : ∀ y : Fin 7, ⟪x y, V⟫ = ⟪x y - x 1, V⟫ + ⟪x 1, V⟫ := fun y => by rw [inner_sub_left]; ring
    have dV : ∀ y : Fin 7, ⟪x y - x 1, V⟫ = ⟪V, x y - x 1⟫ := fun y => real_inner_comm _ _
    have z6 : ⟪x 6, V⟫ = ⟪x 2 - x 1, V⟫ + ⟪x 1, V⟫ := by rw [← sV 2]; exact tie.symm
    have z0 := sV 0
    have z4 := sV 4
    have z5 := sV 5
    have hpos : 0 < -⟪V, x 0 - x 1⟫ + omega3 x * (-⟪V, x 2 - x 1⟫) := by
      rw [hVV] at hVV'
      exact pos_of_mul_pos_right hVV' hp.le
    rw [dV] at z0 z4 z5 z6
    have hrel : oblX0 x 3 * (-⟪V, x 0 - x 1⟫) + (oblX2 x 3 + oblX6 x 3) * (-⟪V, x 2 - x 1⟫) -
        (-⟪V, x 0 - x 1⟫) =
        s * (oblX0 x 4 * (-⟪V, x 0 - x 1⟫) + (oblX2 x 4 + oblX6 x 4) * (-⟪V, x 2 - x 1⟫) - (-⟪V, x 0 - x 1⟫)) +
        t * (oblX0 x 5 * (-⟪V, x 0 - x 1⟫) + (oblX2 x 5 + oblX6 x 5) * (-⟪V, x 2 - x 1⟫) -
          (-⟪V, x 0 - x 1⟫)) := by
      have h := congrArg (fun y => ⟪V, y⟫) hs
      simp only [inner_add_right, real_inner_smul_right] at h
      have e : ∀ a b : Fin 7, ⟪V, x a - x b⟫ = ⟪V, x a - x 1⟫ - ⟪V, x b - x 1⟫ := fun a b => by
        rw [← inner_sub_right]; congr 1; abel
      rw [e 3 0, e 4 0, e 5 0, cV 3, cV 4, cV 5] at h
      linear_combination (-1 : ℝ) * h
    refine alt_core (omega3 x) (oblX0 x 3) (-⟪V, x 0 - x 1⟫) (-⟪V, x 2 - x 1⟫) s t
      (oblX2 x 3) (oblX6 x 3) hp hs0 ht (by linarith [C2E36.omega3_mul_X0 F]) hpos
      (oblX0 x 4) (oblX2 x 4) (oblX6 x 4) (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) a5
      (by nlinarith [mul_pos hω5 f5]) c5 ?_ ?_ ?_ hrel
    · linarith [cV 4, z0, z4, h0.1]
    · linarith [cV 5, z0, z5, h0.2]
    · linarith [cV 5, z6, z5, h6.2]

/-- **`n7(Z) > 0` is forced** on `Alt236` (Astra's identity (10)): the view `Z` with depths `(H5, 1, 1)` on `A, B, C`
is `alpha W + beta N7`, `alpha, beta > 0`. -/
theorem k3_Z_decomp (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x)
    {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t) (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : U36g.Alt236 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ Z = α • (-footVec (x 2) (x 6) (x 3)) + β • F.N 7 := by
  have hneg := x5x2_neg F hω5 hs0 ht hs hA
  obtain ⟨hC, hVV⟩ := foot_facts F
  have hx := Minimality.H24.SAT.inj_of_fac F
  have Tt := M4.type24OfFac F
  have hp : 0 < oblX0 x 3 := Tt.X0_pos (v := 3) (by decide)
  have hd : 0 < oblX0 x 5 := Tt.X0_pos (v := 5) (by decide)
  have hwd := B17.wd_pos F
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  have hκ : 0 < -F.f 7 (x 1) := by linarith [F.neg 7 1 (by decide)]
  obtain ⟨nA, nB, nC⟩ := n7_ABC F
  set V := footVec (x 2) (x 6) (x 3) with hV
  set κ := -F.f 7 (x 1) with hκd
  set ω := omega3 x with hω
  have hC' : ⟪V, x 6 - x 1⟫ = ⟪V, x 2 - x 1⟫ := by
    rw [← real_inner_comm V (x 6 - x 1), ← real_inner_comm V (x 2 - x 1)]; exact hC
  set P := -⟪V, x 0 - x 1⟫ with hPd
  set H := -⟪V, x 2 - x 1⟫ with hHd
  have hVne : V ≠ 0 := by intro h0; rw [h0] at hneg; simp at hneg
  have hVV' : 0 < ⟪V, V⟫ := real_inner_self_pos.2 hVne
  have hpos : 0 < P + ω * H := by
    rw [hVV] at hVV'; exact pos_of_mul_pos_right hVV' hp.le
  have e5 : ⟪V, x 5 - x 1⟫ = oblX0 x 5 * ⟪V, x 0 - x 1⟫ + (oblX2 x 5 + oblX6 x 5) * ⟪V, x 2 - x 1⟫ := by
    rw [hrep' F 5, inner_cap_V, hC']; ring
  have hneg' : 0 < oblX0 x 5 * P + (oblX2 x 5 + oblX6 x 5 - 1) * H := by
    have : ⟪x 5 - x 2, V⟫ = ⟪V, x 5 - x 1⟫ - ⟪V, x 2 - x 1⟫ := by
      rw [real_inner_comm V, ← inner_sub_right]; congr 1; abel
    rw [this, e5] at hneg
    simp only [hPd, hHd]; nlinarith
  set H5 := (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5 with hH5
  have hdH5 : oblX0 x 5 * H5 = 1 - oblX2 x 5 - oblX6 x 5 := by rw [hH5]; field_simp
  have hPH : 0 < P - H5 * H := by
    have e : oblX0 x 5 * (P - H5 * H) = oblX0 x 5 * P + (oblX2 x 5 + oblX6 x 5 - 1) * H := by
      linear_combination (-H) * hdH5
    have : 0 < oblX0 x 5 * (P - H5 * H) := by rw [e]; exact hneg'
    exact pos_of_mul_pos_right this hd.le
  have hωH5 : 0 < ω + H5 := by
    have e : oblX0 x 5 * (ω + H5) = ω * oblX0 x 5 - oblX2 x 5 - oblX6 x 5 + 1 := by
      linear_combination hdH5
    have : 0 < oblX0 x 5 * (ω + H5) := by rw [e]; exact hwd
    exact pos_of_mul_pos_right this hd.le
  set D := P + ω * H with hDd
  set α := (ω + H5) / D with hαd
  set β := (P - H5 * H) / (D * κ) with hβd
  have hα : α * D = ω + H5 := by rw [hαd]; field_simp
  have hβ : β * (D * κ) = P - H5 * H := by rw [hβd]; field_simp
  have eA : H5 - α * P + β * κ * ω = 0 := by
    have : (H5 - α * P + β * κ * ω) * D = 0 := by linear_combination (-P) * hα + ω * hβ
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have eB : 1 - α * H - β * κ = 0 := by
    have : (1 - α * H - β * κ) * D = 0 := by linear_combination (-H) * hα - hβ
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hv : Z + α • V - β • F.N 7 = 0 := by
    refine eq_zero_of_inner3 (det3_e026_ne F) ?_ ?_ ?_
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
      rw [hZ0, ← real_inner_comm (x 0 - x 1) V, ← real_inner_comm (x 0 - x 1) (F.N 7), nA]
      linear_combination eA
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
      rw [hZ2, ← real_inner_comm (x 2 - x 1) V, ← real_inner_comm (x 2 - x 1) (F.N 7), nB]
      linear_combination eB
    · simp only [inner_add_right, inner_sub_right, real_inner_smul_right]
      rw [hZ6, ← real_inner_comm (x 6 - x 1) V, ← real_inner_comm (x 6 - x 1) (F.N 7), nC, hC']
      linear_combination eB
  have hZ : Z = -(α • V) + β • F.N 7 := by linear_combination (norm := module) hv
  exact ⟨α, β, div_pos hωH5 hpos, div_pos hPH (mul_pos hpos hκ), by rw [smul_neg]; exact hZ⟩

/-- **`n7(Z) > 0` is forced** on `Alt236` (Astra's identity (10)). -/
theorem k3_n7_forced (F : S0xFac 9 s0x_S24 x) (hω5 : 0 < omega5 x)
    {s t : ℝ} (hs0 : 0 < s) (ht : 0 < t) (hs : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hA : U36g.Alt236 x) (Z : ℝ³)
    (hZ0 : ⟪x 0 - x 1, Z⟫ = (1 - oblX2 x 5 - oblX6 x 5) / oblX0 x 5) (hZ2 : ⟪x 2 - x 1, Z⟫ = 1)
    (hZ6 : ⟪x 6 - x 1, Z⟫ = 1) : 0 < ⟪F.N 7, Z⟫ := by
  obtain ⟨α, β, hα, hβ, hZ⟩ := k3_Z_decomp F hω5 hs0 ht hs hA Z hZ0 hZ2 hZ6
  have hperp7 : ⟪F.N 7, footVec (x 2) (x 6) (x 3)⟫ = 0 :=
    footVec_perp (kfacet_perp F (by decide) (by decide)) (kfacet_perp F (by decide) (by decide))
  have hN7 : F.N 7 ≠ 0 := by
    intro h0
    have := (n7_ABC F).2.1
    rw [h0] at this; simp at this; linarith [F.neg 7 1 (by decide)]
  have hNN : 0 < ⟪F.N 7, F.N 7⟫ := real_inner_self_pos.2 hN7
  rw [hZ, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right, hperp7]
  nlinarith [mul_pos hβ hNN]


/-! ## (2b) `Delta <= 0` forces `N3 . N7 >= 0` -/

noncomputable def crs (a b : ℝ³) : ℝ³ :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem lagrange (M N W D : ℝ³) :
    ⟪crs M N, crs W D⟫ = ⟪M, W⟫ * ⟪N, D⟫ - ⟪M, D⟫ * ⟪N, W⟫ := by
  simp [crs, PiLp.inner_apply, Fin.sum_univ_three]; ring

theorem crs_crs_zero (M N n : ℝ³) (hM : ⟪n, M⟫ = 0) (hN : ⟪n, N⟫ = 0) : crs (crs M N) n = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hM hN
  ext i
  fin_cases i
  · simp [crs]; linear_combination (N 0) * hM - (M 0) * hN
  · simp [crs]; linear_combination (N 1) * hM - (M 1) * hN
  · simp [crs]; linear_combination (N 2) * hM - (M 2) * hN

theorem crs_par (K N u : ℝ³) (h : crs K N = 0) : ⟪N, N⟫ * ⟪K, u⟫ = ⟪K, N⟫ * ⟪N, u⟫ := by
  have h0 := congrArg (fun v : ℝ³ => v 0) h
  have h1 := congrArg (fun v : ℝ³ => v 1) h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp [crs] at h0 h1 h2
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  linear_combination (u 0 * N 1 - u 1 * N 0) * h2 + (-(u 0) * N 2 + u 2 * N 0) * h1 +
    (u 1 * N 2 - u 2 * N 1) * h0

theorem inner_crs_cap (a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℝ) :
    ⟪crs (capView x a1 b1 c1) (capView x a2 b2 c2), capView x a3 b3 c3⟫ =
      det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) *
        (a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)) := by
  simp [capView, crs, det3_expand, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Pure sign core: `ce - bf > 0` from the facet-2 and facet-3 incidences of `M = x4 - x0`, `N = x5 - x0`. -/
theorem ce_bf_pos (a' b c d' e f n u0 u1 u2 κ : ℝ) (hκ : 0 < κ) (hu0 : 0 < u0) (hu1 : u1 < u0)
    (hf : 0 < f) (h1 : a' * u0 + b * u1 + c * u2 = 0) (h2 : d' * u0 + e * u1 + f * u2 = 0)
    (h3 : κ * (a' + b - c * n) < 0) (h4 : κ * (d' + e - f * n) = 0) : b * f < c * e := by
  have h3' : a' + b - c * n < 0 := neg_of_mul_neg_right h3 hκ.le
  have h4' : d' + e - f * n = 0 := (mul_eq_zero.1 h4).resolve_left hκ.ne'
  have i3 : b * (u0 - u1) - c * (n * u0 + u2) < 0 := by nlinarith [mul_neg_of_pos_of_neg hu0 h3']
  have i4 : e * (u0 - u1) - f * (n * u0 + u2) = 0 := by linear_combination u0 * h4' - h2
  have key : (u0 - u1) * (c * e - b * f) = f * (c * (n * u0 + u2) - b * (u0 - u1)) := by
    linear_combination c * i4
  have : 0 < (u0 - u1) * (c * e - b * f) := by rw [key]; exact mul_pos hf (by linarith)
  have := pos_of_mul_pos_right this (by linarith : 0 ≤ u0 - u1)
  linarith

theorem delta4_eq (x : Fin 7 → ℝ³) :
    Delta4 x = ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ * ⟪x 5 - x 0, x 2 - x 6⟫ -
      ⟪x 4 - x 0, x 2 - x 6⟫ * ⟪x 5 - x 0, -footVec (x 2) (x 6) (x 3)⟫ := by
  have hy : x 3 - x 6 = -footVec (x 2) (x 6) (x 3) + (1 - footLam (x 2) (x 6) (x 3)) • (x 2 - x 6) := by
    rw [footVec_eq]; module
  have hT : T4 x = mu4 x • (-footVec (x 2) (x 6) (x 3)) +
      ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ • (x 2 - x 6) := by
    have hP : P4 x = ⟪x 4 - x 0, -footVec (x 2) (x 6) (x 3)⟫ - (1 - footLam (x 2) (x 6) (x 3)) * mu4 x := by
      simp only [P4, mu4]; rw [hy, inner_add_right, real_inner_smul_right]; ring
    rw [T4, hP, hy]; module
  rw [Delta4, hT]
  simp only [inner_add_right, real_inner_smul_right, mu4]; ring

end Minimality.Res236K
