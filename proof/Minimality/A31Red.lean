module

public import Minimality.ResS37
public import Minimality.B17Bridge

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.T24.ViewGen
open Minimality.B17W Minimality.FootView025 Minimality.FootView012 Minimality.FootView012b Minimality.TailK2Close
  Minimality.TailK1aClose
open Minimality.H24K.SAT (OB1)
open Minimality.T24.Corner Minimality.B17P012 Minimality.B17 Minimality.B17S8 Minimality.B17S9
open Minimality.ChainAssembly Minimality.B17Asm Minimality.B17Red Minimality.T24.HC Minimality.T24.Sym
open Minimality.C2E9 Minimality.C2CrownA Minimality.C2E36 Minimality.CoverOB1 Minimality.B17Bridge
open Minimality.ResS37

namespace Minimality.A31Red

variable {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-! ## (2) the s = 1 facet-8 piece of D1Exc is impossible -/

theorem d1_s1_n8E_nonneg (hF : B17Facts x F s t) (hs : s = 1) :
    0 ≤ ⟪F.N 8, x 2 - x 0⟫ := by
  obtain ⟨-, -, h3⟩ := n8_F5_sign F (facts_hx3 hF) (facts_ht hF)
  exact n8E_nonneg hF (h3 hs).ge

theorem d1exc_third_false (hF : B17Facts x F s t) :
    ¬ (s = 1 ∧ ⟪F.N 8, x 2 - x 0⟫ < 0) :=
  fun h => absurd (d1_s1_n8E_nonneg hF h.1) (not_le.2 h.2)

/-- `D1Exc` without the third disjunct. -/
theorem d1exc_two (hF : B17Facts x F s t) (h : D1Exc x F s) :
    (1 < s ∧ ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) ∨
    (s ≤ 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h (d1exc_third_false hF)

/-! ## the sign of the second-order tie at (N, -A):  z6 - z2 at -A is `j - i`, NOT `i - j` -/

theorem z62_negA (x : Fin 7 → ℝ³) :
    ⟪x 6 - x 2, x 1 - x 0⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 6 - x 1⟫ := by
  have e1 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  have e2 : x 1 - x 0 = -(x 0 - x 1) := by abel
  rw [e1, e2, inner_neg_right, inner_sub_left, real_inner_comm (x 0 - x 1) (x 6 - x 1),
    real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  ring

/-! ## (3) P9: three orthogonal directions -/

theorem p9_orth3 {D M R Z : ℝ³} (hD : D ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0)
    (hDM : ⟪D, M⟫ = 0) (hDR : ⟪D, R⟫ = 0) (hMR : ⟪M, R⟫ = 0) (zD : ⟪D, Z⟫ = 0) (zM : ⟪M, Z⟫ = 0) :
    Z = (⟪R, Z⟫ / ⟪R, R⟫) • R := by
  have hRR : ⟪R, R⟫ ≠ 0 := fun h => hR (inner_self_eq_zero.1 h)
  set Z' : ℝ³ := Z - (⟪R, Z⟫ / ⟪R, R⟫) • R with hZ'
  have zR : ⟪R, Z'⟫ = 0 := by
    rw [hZ', inner_sub_right, real_inner_smul_right]; field_simp; ring
  have li : LinearIndependent ℝ ![D, M, R] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simpa
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have top : Submodule.span ℝ (Set.range ![D, M, R]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by simp)
  have hle : Submodule.span ℝ (Set.range ![D, M, R]) ≤ (ℝ ∙ Z')ᗮ := by
    rw [Submodule.span_le]
    rintro y ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hD' : ⟪D, Z'⟫ = 0 := by
      rw [hZ', inner_sub_right, real_inner_smul_right, hDR, zD]; ring
    have hM' : ⟪M, Z'⟫ = 0 := by
      rw [hZ', inner_sub_right, real_inner_smul_right, hMR, zM]; ring
    rw [real_inner_comm]
    fin_cases i
    · exact hD'
    · exact hM'
    · exact zR
  have hmem : Z' ∈ (ℝ ∙ Z')ᗮ := by
    apply hle; rw [top]; trivial
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  have h0 : Z' = 0 := inner_self_eq_zero.1 hmem
  rw [hZ'] at h0
  exact sub_eq_zero.1 h0

theorem p9_x34 (hF : B17Facts x F s t) :
    x 3 - x 4 = t • ((x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)) := by
  have ht := (facts_ht hF).ne'
  have h := facts_hx3 hF
  have e : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  have k : t • (((1 - s) / t) • (x 4 - x 0)) = (1 - s) • (x 4 - x 0) := by
    rw [smul_smul, mul_div_cancel₀ _ ht]
  rw [e, h, smul_sub t (x 5 - x 0), k]; module

theorem p9_v (hF : B17Facts x F s t) :
    x 3 - x 6 = (x 4 - x 6) + (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
  have h := facts_hx3 hF
  have e : x 3 - x 6 = (x 3 - x 0) - (x 6 - x 0) := by abel
  rw [e, h]; module

theorem p9_MN (hF : B17Facts x F s t) (h9 : P9 x) :
    ⟪x 4 - x 0, x 5 - x 0⟫ = (1 - s) / t * ⟪x 4 - x 0, x 4 - x 0⟫ := by
  have ht := (facts_ht hF).ne'
  obtain ⟨hDM, -, hMv⟩ := h9
  rw [p9_v hF, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (x 4 - x 6) (x 4 - x 0), hDM] at hMv
  field_simp
  linarith

theorem p9_u_lt (hF : B17Facts x F s t) : (1 - s) / t < 1 := by
  have ht := facts_ht hF
  have hst : 1 < s + t := by
    have := hst_of_fac F (facts_hx3 hF) (facts_hs hF) ht
    exact this
  rw [div_lt_one ht]; linarith

theorem p9_u_nonneg (hF : B17Facts x F s t) (hs : s ≤ 1) :
    0 ≤ (1 - s) / t :=
  div_nonneg (by linarith) (facts_ht hF).le

theorem p9_R_orth (hF : B17Facts x F s t) (h9 : P9 x) :
    ⟪x 4 - x 0, (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)⟫ = 0 ∧
    ⟪x 4 - x 6, (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0)⟫ = 0 := by
  obtain ⟨hDM, hDN, -⟩ := id h9
  constructor
  · rw [inner_sub_right, real_inner_smul_right, ← p9_MN hF h9]; ring
  · rw [inner_sub_right, real_inner_smul_right, hDN, hDM]; ring

theorem p9_ne (hF : B17Facts x F s t) :
    x 4 - x 6 ≠ 0 ∧ x 4 - x 0 ≠ 0 ∧ (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0) ≠ 0 := by
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have ht := (facts_ht hF).ne'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (hinj (sub_eq_zero.1 h)) (by decide)
  · exact absurd (hinj (sub_eq_zero.1 h)) (by decide)
  · have h34 := p9_x34 hF
    rw [h, smul_zero] at h34
    exact absurd (hinj (sub_eq_zero.1 h34)) (by decide)

/-- **(18)**: the orthogonal frame `D, M, R` are positive/negative multiples of the physical normals of
facets 3, 8, 4, as exact identities. -/
theorem p9_18 (hF : B17Facts x F s t) (h9 : P9 x) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ ∀ T : ℝ³,
      ⟪x 4 - x 6, T⟫ = α * ⟪F.N 3, T⟫ ∧ ⟪x 4 - x 0, T⟫ = β * ⟪F.N 8, T⟫ ∧
      ⟪(x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0), T⟫ = -γ * ⟪F.N 4, T⟫ := by
  obtain ⟨hDne, hMne, hRne⟩ := p9_ne hF
  obtain ⟨hMR, hDR⟩ := p9_R_orth hF h9
  have hDM := h9.1
  set D := x 4 - x 6 with hD
  set M := x 4 - x 0 with hM
  set R := (x 5 - x 0) - ((1 - s) / t) • (x 4 - x 0) with hR
  have ht := (facts_ht hF).ne'
  have h34 : x 3 - x 4 = t • R := p9_x34 hF
  -- facet inner products
  have i3M : ⟪F.N 3, M⟫ = 0 := by
    rw [hM, F.inner_sub, F.zero 3 4 (by decide), F.zero 3 0 (by decide)]; ring
  have i3R : ⟪F.N 3, R⟫ = 0 := by
    have : ⟪F.N 3, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 3 3 (by decide), F.zero 3 4 (by decide)]; ring
    rw [h34, real_inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · exact h
  have i8D : ⟪F.N 8, D⟫ = 0 := by
    rw [hD, F.inner_sub, F.zero 8 4 (by decide), F.zero 8 6 (by decide)]; ring
  have i8R : ⟪F.N 8, R⟫ = 0 := by
    have : ⟪F.N 8, x 3 - x 4⟫ = 0 := by
      rw [F.inner_sub, F.zero 8 3 (by decide), F.zero 8 4 (by decide)]; ring
    rw [h34, real_inner_smul_right] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ht
    · exact h
  have i4D : ⟪F.N 4, D⟫ = 0 := by
    rw [hD, F.inner_sub, F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  have i4M : ⟪F.N 4, M⟫ = 0 := by
    rw [hM, F.inner_sub, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have hMR' : ⟪M, R⟫ = 0 := hMR
  have hDR' : ⟪D, R⟫ = 0 := hDR
  have hMD : ⟪M, D⟫ = 0 := by rw [real_inner_comm]; exact hDM
  have hRD : ⟪R, D⟫ = 0 := by rw [real_inner_comm]; exact hDR'
  have hRM : ⟪R, M⟫ = 0 := by rw [real_inner_comm]; exact hMR'
  have n3M : ⟪M, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact i3M
  have n3R : ⟪R, F.N 3⟫ = 0 := by rw [real_inner_comm]; exact i3R
  have n8D : ⟪D, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact i8D
  have n8R : ⟪R, F.N 8⟫ = 0 := by rw [real_inner_comm]; exact i8R
  have n4D : ⟪D, F.N 4⟫ = 0 := by rw [real_inner_comm]; exact i4D
  have n4M : ⟪M, F.N 4⟫ = 0 := by rw [real_inner_comm]; exact i4M
  have p3 : F.N 3 = (⟪D, F.N 3⟫ / ⟪D, D⟫) • D := p9_orth3 hMne hRne hDne hMR' hMD hRD n3M n3R
  have p8 : F.N 8 = (⟪M, F.N 8⟫ / ⟪M, M⟫) • M := p9_orth3 hDne hRne hMne hDR' hDM hRM n8D n8R
  have p4 : F.N 4 = (⟪R, F.N 4⟫ / ⟪R, R⟫) • R := p9_orth3 hDne hMne hRne hDM hDR' hMR' n4D n4M
  have DD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 hDne
  have MM : 0 < ⟪M, M⟫ := real_inner_self_pos.2 hMne
  have RR : 0 < ⟪R, R⟫ := real_inner_self_pos.2 hRne
  have s3 : 0 < ⟪D, F.N 3⟫ := by
    rw [real_inner_comm, hD, F.inner_sub, F.zero 3 4 (by decide)]
    have := F.neg 3 6 (by decide); linarith
  have s8 : 0 < ⟪M, F.N 8⟫ := by
    rw [real_inner_comm, hM, F.inner_sub, F.zero 8 4 (by decide)]
    have := F.neg 8 0 (by decide); linarith
  have s4 : ⟪R, F.N 4⟫ < 0 := by
    rw [real_inner_comm, hR, inner_sub_right, real_inner_smul_right, i4M]
    have := f5_n4 F
    linarith
  have key : ∀ (Z R' : ℝ³) (c : ℝ), Z = c • R' → c ≠ 0 → ∀ T : ℝ³, ⟪R', T⟫ = c⁻¹ * ⟪Z, T⟫ := by
    intro Z R' c h hc T
    rw [h, real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  have c3 : 0 < ⟪D, F.N 3⟫ / ⟪D, D⟫ := div_pos s3 DD
  have c8 : 0 < ⟪M, F.N 8⟫ / ⟪M, M⟫ := div_pos s8 MM
  have c4 : ⟪R, F.N 4⟫ / ⟪R, R⟫ < 0 := div_neg_of_neg_of_pos s4 RR
  refine ⟨(⟪D, F.N 3⟫ / ⟪D, D⟫)⁻¹, (⟪M, F.N 8⟫ / ⟪M, M⟫)⁻¹, -(⟪R, F.N 4⟫ / ⟪R, R⟫)⁻¹,
    inv_pos.2 c3, inv_pos.2 c8, ?_, fun T => ⟨key _ _ _ p3 c3.ne' T, key _ _ _ p8 c8.ne' T, ?_⟩⟩
  · exact neg_pos.2 (inv_lt_zero.2 c4)
  · rw [key _ _ _ p4 c4.ne T]; ring

/-- **(3a) the `s = 1` part of P9 is impossible** (mirror cap contradicts the sign of `n4`). -/
theorem p9_s1_false (hF : B17Facts x F s t) (h9 : P9 x) (hs : s = 1) :
    False := by
  obtain ⟨α, β, γ, hα, hβ, hγ, H⟩ := p9_18 hF h9
  have hw := w_pos (facts_dom hF)
  have hcap := (mirror_rows (facts_dom hF) (facts_hq hF)).2
  have T := (H ((x 0 - x 1) + omega3 x • (x 6 - x 1))).2.2
  rw [hs, sub_self, zero_div, zero_smul, sub_zero] at T
  have e : ⟪F.N 4, (x 0 - x 1) + omega3 x • (x 6 - x 1)⟫ = (1 + omega3 x) * (-F.f 4 (x 1)) := by
    rw [inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub, F.zero 4 0 (by decide),
      F.zero 4 6 (by decide)]
    ring
  have hf := F.neg 4 1 (by decide)
  rw [e] at T
  have : 0 < (1 + omega3 x) * (-F.f 4 (x 1)) := mul_pos (by linarith) (by linarith)
  nlinarith

/-! ## (4) wrappers in the shape of the root leaves (residues as explicit hypotheses) -/

/-- root leaf `d <= 1`: `ResOpen38` plus the two-disjunct `D1Exc` residue. -/
theorem leaf_d1
    (hE : B17Facts x F s t → Yf x 5 0 ≤ 1 →
      ((1 < s ∧ ⟪x 3 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫) ∨
       (s ≤ 1 ∧ ⟪x 4 - x 0, x 5 - x 0⟫ ≤ ⟪x 6 - x 0, x 5 - x 0⟫)) → False) :
    B17Facts x F s t → Yf x 5 0 ≤ 1 → D1Exc x F s → False :=
  fun hF hd h => hE hF hd (d1exc_two hF h)

/-- root leaf `d > 1, s = 1`: P9 is gone. -/
theorem leaf_s1
    (hP : B17Facts x F s t → 1 < Yf x 5 0 → s = 1 → P11 x ∨ P8 x → False) :
    B17Facts x F s t → 1 < Yf x 5 0 → s = 1 → P11 x ∨ P8 x ∨ P9 x → False := by
  intro hF hd hs h
  rcases h with h | h | h
  · exact hP hF hd hs (Or.inl h)
  · exact hP hF hd hs (Or.inr h)
  · exact p9_s1_false hF h hs

/-- root leaf `d > 1, s < 1`: `P8` and `P9`; `Small` is the P9 residue. -/
theorem leaf_lt (Small : Prop) (h38 : ResOpen38 x F s t)
    (hP8 : B17Facts x F s t → 1 < Yf x 5 0 → s < 1 → P8 x → False)
    (h25 : B17Facts x F s t → 1 < Yf x 5 0 → s ≤ 1 → P9 x → Open38 x ∨ Small)
    (hS : Small → False) :
    B17Facts x F s t → 1 < Yf x 5 0 → s < 1 → P8 x ∨ P9 x → False := by
  intro hF hd hs h
  rcases h with h | h
  · exact hP8 hF hd hs h
  · rcases h25 hF hd hs.le h with o | o
    · exact h38 hF o
    · exact hS o

end Minimality.A31Red
