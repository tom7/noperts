module

public import Minimality.Type24OB1UM3
public import Minimality.Type24OB1VE3
public import Minimality.Type24ROff
public import Minimality.Type24A2Lam
public import Minimality.RimFromSigns

/-!
# Type 24 on `OB1`: a tie-tolerant `0536.t4_40_46` closer of V/E pairs (nopert229 notes/OB1-ASSEMBLY.md, OB1VE4)

`OB1VE3Fac` / `OB1VE3Rim` (Type24OB1VE3) ask for strict letters at `T = x₄ - x₀` that FAIL on codim-1 strata of exact
V/E pairs (Carbon A107, refereed exactly: `h₀ = h₄` on `q107_ve_h0_eq_h4`, `z₃(T) = z₆(T)` on `q107_ve_z3_eq_z6`).
The wall still closes there by the germ at `E₀ = T` toward `E₁ = x₄ - x₆` (direction `x₀ - x₆`).  Here:

- `ve4_rForm4_germ`: a lexicographic `rForm4_of_non_crown` (forms read as `(⟪·, E₀⟫, ⟪·, E₁⟫)`, germ at `E₀`), proved
  by choosing a point `(1 - l) E₀ + l E₁` with `l → 0⁺`;
- the letters from `h₀ ≤ h₄` alone (A107 Thm 1.1): `a₄ > 1`, `τ > 1`, `f₆(x₄) < f₆(x₀)` (Lemma M decomposition
  `x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)`), and the germ of the five wall forms at `T`;
- the crown-2 identity `⟪x₃ - x₅, T⟫ + (τ - 1) ⟪x₀ - x₅, T⟫ = σ ⟪T, T⟫` (A107 Thm 2.1), so crown 2 is impossible;
- the slope `⟪x₃ - x₂, x₀ - x₂⟫ > 0` on every E side with `OB1`, `b₃ ≤ 1`, `FaceE0High` (A107 Thm 2.3 (1));
- `ve4_not_wallE_0536t4`: `h₀ ≤ h₄`, `z₃ ≤ z₆` at `T`, slope, and the tie letters `VE4TieLet` give
  `¬ WallE_cell0536_t4_40_46`;
- the open Props `OB1VE4Fac` (`h₀ ≤ h₄`), `OB1VE4Rim` (`z₃ ≤ z₆` at `T`), `OB1VE4Tie` (tie letters), the reduction
  `ve4_0536_of_parts`, and `ve4_frontier_openOB1` (`umw_frontier_openOB1` with them in place of `OB1VE0536`).

The apex claim of A107 Thm 2.3 (2) (`(a, m, σ) = (2, 1, +1)` at `z₅ < z₃ = z₆ < z₀`) is not used: no apex system of
the 4-rim has all depth forms positive when the rim is crowned (dForm sign pattern), so that stratum is excluded in
`VE4TieLet` instead.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
open Filter Topology

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## Lexicographic germ of a 4-rim -/

/-- A form is lexicographically positive at `E₀` toward `E₁` (the per-form condition of `GermAtE0`). -/
def VE4Lex (u E0 E1 : ℝ³) : Prop :=
  0 < ⟪u, E0⟫ ∨ (⟪u, E0⟫ = 0 ∧ 0 < ⟪u, E1⟫)

theorem ve4_eventually_pos {a b : ℝ} (h : 0 < a ∨ (a = 0 ∧ 0 < b)) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < (1 - l) * a + l * b := by
  rcases h with ha | ⟨rfl, hb⟩
  · have hc : Continuous (fun l : ℝ => (1 - l) * a + l * b) := by fun_prop
    have ht : Tendsto (fun l : ℝ => (1 - l) * a + l * b) (𝓝 0) (𝓝 a) := by
      have := hc.tendsto 0
      simpa using this
    exact (ht.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds ha)
  · filter_upwards [self_mem_nhdsWithin] with l hl
    have hl' : 0 < l := hl
    nlinarith

theorem ve4_eventually_lex {u E0 E1 : ℝ³} (h : VE4Lex u E0 E1) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), 0 < ⟪u, (1 - l) • E0 + l • E1⟫ := by
  filter_upwards [ve4_eventually_pos h] with l hl
  rwa [inner_add_right, real_inner_smul_right, real_inner_smul_right]

/-- **Lexicographic `rForm4_of_non_crown`:** if every rim edge is lexicographically non-flat at `E₀` toward `E₁` and
each opposite-edge crown is broken by a lexicographically positive difference, some `rForm` system has the germ at
`E₀`. -/
theorem ve4_rForm4_germ (X : ZMod 4 → ℝ³) (E0 E1 : ℝ³)
    (hadj : ∀ j : ZMod 4, VE4Lex (X (j + 1) - X j) E0 E1 ∨ VE4Lex (X j - X (j + 1)) E0 E1)
    (hnc02 : ∃ a b : ZMod 4, (a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 2) ∧ VE4Lex (X a - X b) E0 E1)
    (hnc13 : ∃ a b : ZMod 4, (a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3) ∧ VE4Lex (X a - X b) E0 E1) :
    ∃ (i0 : ZMod 4) (L : ℕ), GermAtE0 (rForm X i0 L) E0 E1 := by
  have hP : ∀ j : ZMod 4, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (VE4Lex (X (j + 1) - X j) E0 E1 ∧ 0 < ⟪X (j + 1) - X j, (1 - l) • E0 + l • E1⟫) ∨
      (VE4Lex (X j - X (j + 1)) E0 E1 ∧ 0 < ⟪X j - X (j + 1), (1 - l) • E0 + l • E1⟫) := by
    intro j
    rcases hadj j with h | h
    · filter_upwards [ve4_eventually_lex h] with l hl
      exact Or.inl ⟨h, hl⟩
    · filter_upwards [ve4_eventually_lex h] with l hl
      exact Or.inr ⟨h, hl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hnc02
  obtain ⟨c, d, hc, hd, hcd⟩ := hnc13
  obtain ⟨l, hl1, hl2, hl3⟩ :=
    ((Filter.eventually_all.2 hP).and ((ve4_eventually_lex hab).and (ve4_eventually_lex hcd))).exists
  set w := (1 - l) • E0 + l • E1 with hw
  have hne : ∀ j : ZMod 4, ⟪X j, w⟫ ≠ ⟪X (j + 1), w⟫ := by
    intro j
    rcases hl1 j with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [inner_sub_left] at h <;> intro e <;> linarith
  have e1 : (0 : ZMod 4) + 1 = 1 := by decide
  have e2 : (1 : ZMod 4) + 1 = 2 := by decide
  have e3 : (2 : ZMod 4) + 1 = 3 := by decide
  have e4 : (3 : ZMod 4) + 1 = 0 := by decide
  have h01 := hne 0
  have h12 := hne 1
  have h23 := hne 2
  have h30 := hne 3
  rw [e1] at h01
  rw [e2] at h12
  rw [e3] at h23
  rw [e4] at h30
  have nc02 : ¬ (max ⟪X 1, w⟫ ⟪X 3, w⟫ ≤ min ⟪X 0, w⟫ ⟪X 2, w⟫) := by
    intro h
    rw [inner_sub_left] at hl2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      linarith [le_max_left ⟪X 1, w⟫ ⟪X 3, w⟫, le_max_right ⟪X 1, w⟫ ⟪X 3, w⟫,
        min_le_left ⟪X 0, w⟫ ⟪X 2, w⟫, min_le_right ⟪X 0, w⟫ ⟪X 2, w⟫]
  have nc13 : ¬ (max ⟪X 0, w⟫ ⟪X 2, w⟫ ≤ min ⟪X 1, w⟫ ⟪X 3, w⟫) := by
    intro h
    rw [inner_sub_left] at hl3
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
      linarith [le_max_left ⟪X 0, w⟫ ⟪X 2, w⟫, le_max_right ⟪X 0, w⟫ ⟪X 2, w⟫,
        min_le_left ⟪X 1, w⟫ ⟪X 3, w⟫, min_le_right ⟪X 1, w⟫ ⟪X 3, w⟫]
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown X w h01 h12 h23 h30 nc02 nc13
  refine ⟨i0, L, fun j => ?_⟩
  have hj := hr j
  have hneg : ⟪X j - X (j + 1), w⟫ = -⟪X (j + 1) - X j, w⟫ := by rw [← neg_sub, inner_neg_left]
  by_cases hcnd : (j - i0).val < L
  · simp only [rForm, hcnd, ite_true] at hj ⊢
    rcases hl1 j with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exfalso; linarith
  · simp only [rForm, hcnd, ite_false] at hj ⊢
    rcases hl1 j with ⟨-, h⟩ | ⟨h, -⟩
    · exfalso; linarith
    · exact h

/-! ## Letters at `T = x₄ - x₀` from `h₀ ≤ h₄` -/

/-- `h₀ ≤ h₄` forces `a₄ > 1` (`ω₃ (a₄ - 1) = h₄ - h₀ + b₄ + c₄`). -/
theorem ve4_a4_of_h (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hh : h236 x 0 ≤ h236 x 4) :
    1 < oblX0 x 4 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (v := 4) (by decide)
  have e0 : oblX0 x 0 = 1 ∧ oblX2 x 0 = 0 ∧ oblX6 x 0 = 0 := ⟨T.oblX0_zero', Type24.oblX2_zero, Type24.oblX6_zero⟩
  unfold h236 at hh
  rw [e0.1, e0.2.1, e0.2.2] at hh
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg h3.le (sub_nonneg.mpr hc)]

/-- `h₀ ≤ h₄` in facet values: `f₇(x₄) ≤ f₇(x₀)`. -/
theorem ve4_f7_of_h (F : S0xFac 9 s0x_S24 x) (hh : h236 x 0 ≤ h236 x 4) : F.f 7 (x 4) ≤ F.f 7 (x 0) := by
  rw [fac7_eq_h236 F 0, fac7_eq_h236 F 4]
  nlinarith [F.neg 7 1 (by decide)]

/-- **`τ > 1` from `h₀ ≤ h₄`** (A107 Thm 1.1 (2)): on `x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)`, facet `7` gives
`-f₇(x₀) = σ (f₇(x₄) - f₇(x₀)) + τ (f₇(x₅) - f₇(x₀))`. -/
theorem ve4_tau_of_h (F : S0xFac 9 s0x_S24 x) (hh : h236 x 0 ≤ h236 x 4) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 1 < t := by
  have h74 := ve4_f7_of_h F hh
  have d7 : ⟪F.N 7, x 3 - x 0⟫ = s * ⟪F.N 7, x 4 - x 0⟫ + t * ⟪F.N 7, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [← F.hN 7 (x 3) (x 0), ← F.hN 7 (x 4) (x 0), ← F.hN 7 (x 5) (x 0), F.zero 7 3 (by decide)] at d7
  have f70 := F.neg 7 0 (by decide)
  have f75 := F.neg 7 5 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 h74), mul_pos ht (neg_pos.2 f75),
    mul_nonneg (sub_nonneg.2 hc) (neg_pos.2 f70).le]

/-- **`f₆(x₄) < f₆(x₀)` from `τ > 1`** (A107 Thm 1.1 (3)): `σ (f₆(x₀) - f₆(x₄)) = (τ - 1)(-f₆(x₀))`. -/
theorem ve4_f6_of_tau (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : F.f 6 (x 4) < F.f 6 (x 0) := by
  have d6 : ⟪F.N 6, x 3 - x 0⟫ = s * ⟪F.N 6, x 4 - x 0⟫ + t * ⟪F.N 6, x 5 - x 0⟫ := by
    rw [hd, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [← F.hN 6 (x 3) (x 0), ← F.hN 6 (x 4) (x 0), ← F.hN 6 (x 5) (x 0), F.zero 6 3 (by decide),
    F.zero 6 5 (by decide)] at d6
  have f60 := F.neg 6 0 (by decide)
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hc), mul_pos (sub_pos.2 ht) (neg_pos.2 f60)]

/-- **The five wall forms of `0536.t4_40_46` have the germ at `T` toward `x₄ - x₆`** from `h₀ ≤ h₄` (`ω₃ > 0`):
`-N₀, -N₂, -N₅, -N₆` are positive at `T`; `⟪-N₇, T⟫ = (h₀ - h₄) f₇(x₁) ≥ 0` and `⟪-N₇, x₄ - x₆⟫ = -f₇(x₄) > 0`. -/
theorem ve4_fac_germ (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hh : h236 x 0 ≤ h236 x 4) :
    GermAtE0 (wall_cell0536_t4_40_46 F).fac (x 4 - x 0) (x 4 - x 6) := by
  obtain ⟨s, t, hs, ht, -, hd⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have ha4 := ve4_a4_of_h F h3 hh
  have h6 := ve4_f6_of_tau F hs (ve4_tau_of_h F hh hs ht hd) hd
  have h74 := ve4_f7_of_h F hh
  have hf : ∀ i, (wall_cell0536_t4_40_46 F).fac i = -F.N (![0, 2, 5, 6, 7] i) := by
    intro i; fin_cases i <;> rfl
  intro i; rw [hf i, inner_neg_left, inner_neg_left, neg_pos, neg_pos, neg_eq_zero]; fin_cases i
  · left; show ⟪F.N 0, x 4 - x 0⟫ < 0
    rw [← F.hN 0 (x 4) (x 0), F.zero 0 0 (by decide)]
    linarith [F.neg 0 4 (by decide)]
  · left; show ⟪F.N 2, x 4 - x 0⟫ < 0
    rw [← F.hN 2 (x 4) (x 0), F.zero 2 0 (by decide)]
    linarith [F.neg 2 4 (by decide)]
  · left; show ⟪F.N 5, x 4 - x 0⟫ < 0
    rw [ve3_N5_T F]
    nlinarith [F.neg 5 0 (by decide)]
  · left; show ⟪F.N 6, x 4 - x 0⟫ < 0
    rw [← F.hN 6 (x 4) (x 0)]
    linarith
  · show ⟪F.N 7, x 4 - x 0⟫ < 0 ∨ (⟪F.N 7, x 4 - x 0⟫ = 0 ∧ ⟪F.N 7, x 4 - x 6⟫ < 0)
    rw [← F.hN 7 (x 4) (x 0), ← F.hN 7 (x 4) (x 6), F.zero 7 6 (by decide)]
    rcases h74.lt_or_eq with hl | he
    · left; linarith
    · right; exact ⟨by linarith, by linarith [F.neg 7 4 (by decide)]⟩

/-- **Crown-2 identity** (A107 Thm 2.1): `⟪x₃ - x₅, T⟫ + (τ - 1) ⟪x₀ - x₅, T⟫ = σ ⟪T, T⟫`. -/
theorem ve4_crown2_identity {s t : ℝ} (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 5, x 4 - x 0⟫ + (t - 1) * ⟪x 0 - x 5, x 4 - x 0⟫ = s * ⟪x 4 - x 0, x 4 - x 0⟫ := by
  have hv : (x 3 - x 5) + (t - 1) • (x 0 - x 5) = s • (x 4 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hd]; module
  have := congrArg (fun v => ⟪v, x 4 - x 0⟫) hv
  simpa only [inner_add_left, real_inner_smul_left] using this

/-- With `τ ≥ 1`, crown 2 at `T` is broken strictly: `z₅ < z₃` or `z₅ < z₀`. -/
theorem ve4_not_crown2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s) (ht : 1 ≤ t)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    0 < ⟪x 3 - x 5, x 4 - x 0⟫ ∨ 0 < ⟪x 0 - x 5, x 4 - x 0⟫ := by
  have hT : x 4 - x 0 ≠ 0 := by
    intro h0
    have := F.hN 2 (x 4) (x 0)
    rw [h0, inner_zero_right, F.zero 2 0 (by decide)] at this
    linarith [F.neg 2 4 (by decide)]
  have hTT : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.2 hT
  have e := ve4_crown2_identity hd
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg (sub_nonneg.2 ht) (neg_nonneg.2 hc.2), mul_pos hs hTT]

/-! ## The slope along `x₀ - x₆` (from the E side) -/

/-- **Slope on an E side** (A107 Thm 2.3 (1)): `OB1`, `b₃ ≤ 1` and `FaceE0High` give `⟪x₃ - x₂, x₀ - x₂⟫ > 0`
(`z₀ ≥ 0` at `E₀`, `z₂ ≤ 0` at `E₀`; at equality `b₃ = 1` and the second FaceE0High conjunct fails). -/
theorem ve4_slope_E (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hb3 : oblX2 x 3 ≤ 1)
    (hH : FaceE0High x) : 0 < ⟪x 3 - x 2, x 0 - x 2⟫ := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have hc3 : 0 < oblX6 x 3 := T.X6_pos (v := 3) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  set E := x 3 - x 2 with hE
  have r3 := Minimality.T24.A20.hrep_w02 F 3
  have r5 := Minimality.T24.A20.hrep_w02 F 5
  have hEq : E = oblX0 x 3 • (x 0 - x 1) + (oblX2 x 3 - 1) • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hE, show x 3 - x 2 = (x 3 - x 1) - (x 2 - x 1) by abel, r3]; module
  set z0 := ⟪x 0 - x 1, E⟫
  set z2 := ⟪x 2 - x 1, E⟫
  set z6 := ⟪x 6 - x 1, E⟫
  have hz0 : 0 ≤ z0 := by
    have h1 := hH.1
    rw [show x 1 - x 0 = -(x 0 - x 1) by abel, inner_neg_left] at h1
    linarith
  have hz2 : z2 = oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ + (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 2 - x 1⟫ +
      oblX6 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ := by
    simp only [z2, hEq, inner_add_right, real_inner_smul_right]
    rw [real_inner_comm (x 0 - x 1) (x 2 - x 1)]
  have hgb : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by
    refine real_inner_self_pos.2 fun h0 => ?_
    have := F.hN 2 (x 2) (x 1)
    rw [h0, inner_zero_right, F.zero 2 2 (by decide)] at this
    linarith [F.neg 2 1 (by decide)]
  have hEE : 0 < ⟪E, E⟫ := by
    refine real_inner_self_pos.2 fun h0 => ?_
    have := F.hN 3 (x 3) (x 2)
    rw [← hE, h0, inner_zero_right, F.zero 3 3 (by decide)] at this
    linarith [F.neg 3 2 (by decide)]
  have t1 : oblX0 x 3 * ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha3.le hO.1
  have t2 : (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 2 - x 1⟫ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hgb.le
  have t3 : oblX6 x 3 * ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc3.le hO.2.2
  have hgoal : ⟪E, x 0 - x 2⟫ = z0 - z2 := by
    rw [real_inner_comm, show x 0 - x 2 = (x 0 - x 1) - (x 2 - x 1) by abel, inner_sub_left]
  rw [hgoal]
  by_contra hc; push Not at hc
  have z0e : z0 = 0 := by linarith
  have z2e : z2 = 0 := by linarith
  have hb1 : oblX2 x 3 = 1 := by
    have : (oblX2 x 3 - 1) * ⟪x 2 - x 1, x 2 - x 1⟫ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hEE' : ⟪E, E⟫ = oblX0 x 3 * z0 + (oblX2 x 3 - 1) * z2 + oblX6 x 3 * z6 := by
    nth_rewrite 1 [hEq]
    simp only [inner_add_left, real_inner_smul_left, z0, z2, z6]
  rw [z0e, z2e, hb1] at hEE'
  have hz6 : 0 < z6 := by nlinarith
  have h5E : ⟪x 5 - x 1, E⟫ = oblX0 x 5 * z0 + oblX2 x 5 * z2 + oblX6 x 5 * z6 := by
    rw [r5]; simp only [inner_add_left, real_inner_smul_left, z0, z2, z6]
  rcases hH.2.1 with h | h
  · rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel, inner_sub_left, h5E] at h
    rw [z0e, z2e] at h
    nlinarith
  · rw [show x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) by abel, inner_sub_left] at h
    linarith

/-! ## The tie-tolerant closer -/

/-- The tie letters at `T = x₄ - x₀`: at `z₃ = z₆` crown 1 is broken by `z₀ < z₆`, `z₀ < z₅` or `z₆ < z₅` (the
stratum `z₅, z₆ ≤ z₀` with `z₃ = z₆` is a crown after the push); no double tie `z₃ = z₅` with zero slope
`⟪x₃ - x₅, x₀ - x₆⟫`, nor `z₅ = z₀` with zero slope `⟪x₅ - x₀, x₀ - x₆⟫`. -/
def VE4TieLet (x : Fin 7 → ℝ³) : Prop :=
  (⟪x 3, x 4 - x 0⟫ = ⟪x 6, x 4 - x 0⟫ →
      ⟪x 0, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫ ∨ ⟪x 0, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫ ∨
        ⟪x 6, x 4 - x 0⟫ < ⟪x 5, x 4 - x 0⟫) ∧
    ¬ (⟪x 3, x 4 - x 0⟫ = ⟪x 5, x 4 - x 0⟫ ∧ ⟪x 3 - x 5, x 0 - x 6⟫ = 0) ∧
    ¬ (⟪x 5, x 4 - x 0⟫ = ⟪x 0, x 4 - x 0⟫ ∧ ⟪x 5 - x 0, x 0 - x 6⟫ = 0)

theorem ve4_lex_T {u : ℝ³} (h : 0 < ⟪u, x 4 - x 0⟫ ∨ (⟪u, x 4 - x 0⟫ = 0 ∧ 0 < ⟪u, x 0 - x 6⟫)) :
    VE4Lex u (x 4 - x 0) (x 4 - x 6) := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · refine Or.inr ⟨h0, ?_⟩
    rw [show x 4 - x 6 = (x 4 - x 0) + (x 0 - x 6) by abel, inner_add_right, h0, zero_add]
    exact h1

theorem ve4_lex_pair (p q : ℝ³) (h : ⟪p - q, x 4 - x 0⟫ ≠ 0 ∨ ⟪p - q, x 0 - x 6⟫ ≠ 0) :
    VE4Lex (p - q) (x 4 - x 0) (x 4 - x 6) ∨ VE4Lex (q - p) (x 4 - x 0) (x 4 - x 6) := by
  have hn : ∀ w, ⟪q - p, w⟫ = -⟪p - q, w⟫ := fun w => by rw [← neg_sub, inner_neg_left]
  rcases lt_trichotomy ⟪p - q, x 4 - x 0⟫ 0 with a | a | a
  · right; exact ve4_lex_T (Or.inl (by rw [hn]; linarith))
  · rcases lt_trichotomy ⟪p - q, x 0 - x 6⟫ 0 with b | b | b
    · right; exact ve4_lex_T (Or.inr ⟨by rw [hn, a, neg_zero], by rw [hn]; linarith⟩)
    · exfalso; rcases h with h | h
      · exact h a
      · exact h b
    · left; exact ve4_lex_T (Or.inr ⟨a, b⟩)
  · left; exact ve4_lex_T (Or.inl a)

/-- **The tie-tolerant `0536.t4_40_46` closer:** `h₀ ≤ h₄`, the slope `⟪x₃ - x₆, x₀ - x₆⟫ > 0`, `z₃ ≤ z₆` at
`T = x₄ - x₀` and the tie letters give `¬ WallE_cell0536_t4_40_46` (germ at `E₀ = T` toward `x₄ - x₆`). -/
theorem ve4_not_wallE_0536t4 (F : S0xFac 9 s0x_S24 x) (h3 : 0 < omega3 x) (hh : h236 x 0 ≤ h236 x 4)
    (hsl : 0 < ⟪x 3 - x 6, x 0 - x 6⟫) (h36 : ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫) (hT : VE4TieLet x) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  obtain ⟨s, t, hs, ht, -, hd⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have htau := ve4_tau_of_h F hh hs ht hd
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have i := fun p q : ℝ³ => (inner_sub_left p q (x 4 - x 0) : ⟪p - q, x 4 - x 0⟫ = _)
  have j := fun p q : ℝ³ => (inner_sub_left p q (x 0 - x 6) : ⟪p - q, x 0 - x 6⟫ = _)
  -- adjacent rim edges of `(0, 6, 3, 5)`
  have hx06 : ⟪x 6 - x 0, x 0 - x 6⟫ ≠ 0 := by
    have hne : x 0 - x 6 ≠ 0 := by
      intro h0
      have := F.hN 0 (x 0) (x 6)
      rw [h0, inner_zero_right, F.zero 0 0 (by decide)] at this
      linarith [F.neg 0 6 (by decide)]
    have := real_inner_self_pos.2 hne
    rw [show x 6 - x 0 = -(x 0 - x 6) by abel, inner_neg_left]
    linarith
  have a0 := ve4_lex_pair (x := x) (x 6) (x 0) (Or.inr hx06)
  have a1 := ve4_lex_pair (x := x) (x 3) (x 6) (Or.inr hsl.ne')
  have a2 := ve4_lex_pair (x := x) (x 5) (x 3) (by
    by_contra hc; push Not at hc
    refine hT2 ⟨?_, ?_⟩
    · linarith [i (x 5) (x 3)]
    · linarith [j (x 5) (x 3), j (x 3) (x 5)])
  have a3 := ve4_lex_pair (x := x) (x 0) (x 5) (by
    by_contra hc; push Not at hc
    refine hT3 ⟨?_, ?_⟩
    · linarith [i (x 0) (x 5)]
    · linarith [j (x 0) (x 5), j (x 5) (x 0)])
  -- crown 1 `max(z₆, z₅) ≤ min(z₀, z₃)` (rim positions 1, 3 over 0, 2), crown 2 (positions 0, 2 over 1, 3)
  obtain ⟨i0, L, hr⟩ := ve4_rForm4_germ (fun k : ZMod 4 => x (cell0536.r k)) (x 4 - x 0) (x 4 - x 6)
    (fun k => by fin_cases k; exacts [a0, a1, a2, a3]) (by
      rcases h36.lt_or_eq with hl | he
      · have h : VE4Lex (x 6 - x 3) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl (by linarith [i (x 6) (x 3)]))
        exact ⟨1, 2, Or.inl rfl, Or.inr rfl, h⟩
      · rcases hT1 he with h | h | h
        · have h' : VE4Lex (x 6 - x 0) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl (by linarith [i (x 6) (x 0)]))
          exact ⟨1, 0, Or.inl rfl, Or.inl rfl, h'⟩
        · have h' : VE4Lex (x 5 - x 0) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl (by linarith [i (x 5) (x 0)]))
          exact ⟨3, 0, Or.inr rfl, Or.inl rfl, h'⟩
        · have h' : VE4Lex (x 5 - x 3) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl (by linarith [i (x 5) (x 3)]))
          exact ⟨3, 2, Or.inr rfl, Or.inr rfl, h'⟩) (by
      rcases ve4_not_crown2 F hs htau.le hd with h | h
      · have h' : VE4Lex (x 3 - x 5) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl h)
        exact ⟨2, 3, Or.inr rfl, Or.inr rfl, h'⟩
      · have h' : VE4Lex (x 0 - x 5) (x 4 - x 0) (x 4 - x 6) := ve4_lex_T (Or.inl h)
        exact ⟨0, 3, Or.inl rfl, Or.inr rfl, h'⟩)
  exact not_wallE_of_germ_E0 F cell0536 (wall_cell0536_t4_40_46 F) _ (ve4_fac_germ F h3 hh) (Or.inl ⟨i0, L, hr⟩)

/-- The closer on the V side of a V/E pair: the slope comes from the twin's E residue. -/
theorem ve4_not_wallE_of_pair (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x)
    (hE : OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F)) (hh : h236 x 0 ≤ h236 x 4)
    (h36 : ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫) (hT : VE4TieLet x) : ¬ WallE_cell0536_t4_40_46 x F :=
  ve4_not_wallE_0536t4 F hC.1 hh
    (ve4_slope_E (Sym.sym24 F) ((Minimality.T24.A19.ob1_comp_pi24 x).2 hO) hE.1 hE.2.1) h36 hT

/-! ## The open Props and the frontier -/

/-- **[OPEN] `OB1VE4Fac`:** on a V/E pair the V side has `h₀ ≤ h₄` (tie-tolerant `OB1VE3Fac`; `f₆(x₄) < f₆(x₀)` is
derived, `ve4_f6_of_tau`).  [SAMPLED, notes OB1VE4: 6471 V sides; equality on `q107_ve_h0_eq_h4`.] -/
def OB1VE4Fac : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → h236 x 0 ≤ h236 x 4) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → h236 (x ∘ Sym.pi24) 0 ≤ h236 (x ∘ Sym.pi24) 4)

/-- **[OPEN] `OB1VE4Rim`:** on a V/E pair the V side has `z₃ ≤ z₆` at `T = x₄ - x₀`.  By `ve3_T36_twin` this is the
twin's FaceE0High conjunct `z'₅ ≤ z'₀ ∨ z'₆ ≤ z'₀` (at `E₀'`) holding in its first branch; only the second branch is
open.  [SAMPLED, notes OB1VE4; equality on `q107_ve_z3_eq_z6`.] -/
def OB1VE4Rim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → ⟪x 3, x 4 - x 0⟫ ≤ ⟪x 6, x 4 - x 0⟫) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      ⟪(x ∘ Sym.pi24) 3, (x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0⟫ ≤
        ⟪(x ∘ Sym.pi24) 6, (x ∘ Sym.pi24) 4 - (x ∘ Sym.pi24) 0⟫)

/-- **[OPEN] `OB1VE4Tie`:** on a V/E pair the V side has the tie letters `VE4TieLet` (codim-1 / codim-2 strata).
[SAMPLED, notes OB1VE4.] -/
def OB1VE4Tie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → VE4TieLet x) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → VE4TieLet (x ∘ Sym.pi24))

theorem ve4_0536_of_parts (hF : OB1VE4Fac) (hR : OB1VE4Rim) (hT : OB1VE4Tie) : OB1VE0536 := by
  intro x F hC hO hA hA'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨f1, f2⟩ := hF x F hC hO hA hA'
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  obtain ⟨t1, t2⟩ := hT x F hC hO hA hA'
  refine ⟨fun h => ve4_not_wallE_of_pair F hC hO h.2 (f1 h) (r1 h) (t1 h), fun h => ?_⟩
  exact ve4_not_wallE_0536t4 (Sym.sym24 F) hC'.1 (f2 h)
    (ve4_slope_E F hO h.1.1 h.1.2.1) (r2 h) (t2 h)

/-- **The OB1 frontier with the tie-tolerant V/E Props:** `umw_frontier_openOB1` with `OB1VE4Fac`, `OB1VE4Rim`,
`OB1VE4Tie` in place of `OB1VE0536`. -/
theorem ve4_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UM4Lo) (hH : OB1UM4Hi)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hVF : OB1VE4Fac) (hVR : OB1VE4Rim)
    (hVT : OB1VE4Tie) : OpenOB1 :=
  umw_frontier_openOB1 hT hW hL hH hE hS hR (ve4_0536_of_parts hVF hVR hVT)

end Minimality.T24.Cell
