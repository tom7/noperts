module

public import Minimality.Type24OffOB1B1TX2w

/-!
# Type 24 off-`OB1`: the B1T X2 leftovers by a second view on facet 126 (job B1TX2-FC5)

nopert229 notes/B1TX2-SPEC.md, sections 8.4 and 9.
* `b1tx2fc5_faceChordView`: views D (rim 2 1 0 5 3) / C (rim 6 1 0 5 3) on facet 126 at `u0 ∓ mu (x1 - x6)`, gated by
  `b1tx2Z1D`, under `B1TX2FC5Let`;
* `B1TX2Let''`, `b1tx2_faceChordView''`: the facet-236 view with weakened tie letters (`A ≠ 0 ∨ B ≠ 0` germs), the
  z6 = z3 tie removed (`b1tx2_ev_ne63`) and the e4 tie closed (`b1tx2fc5_S6`);
* `b1tx2_left_dispatch`, `resB1T_dispatch2`: `B1TX2Left` goes to one of the two views or to the codimension-2
  `B1TX2Leftover`.
-/

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Filter Topology Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT
  Minimality.T24.Q45 Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-! ### B1TX2-FC5: the facet-126 views C (lam = mu) and D (lam = -mu) -/

/-- The view `u_lam = (x6 - x2) + lam (x1 - x6)` in the plane of facet `126`. -/
noncomputable def b1tx2fc5U (x : Fin 7 → ℝ³) (lam : ℝ) : ℝ³ := (x 6 - x 2) + lam • (x 1 - x 6)

theorem b1tx2fc5_inner (x : Fin 7 → ℝ³) (lam : ℝ) (w : ℝ³) :
    ⟪w, b1tx2fc5U x lam⟫ = ⟪w, x 6 - x 2⟫ + lam * ⟪w, x 1 - x 6⟫ := by
  unfold b1tx2fc5U; rw [inner_add_right, real_inner_smul_right]

theorem b1tx2fc5_inner' (x : Fin 7 → ℝ³) (σ μ : ℝ) (w : ℝ³) :
    ⟪w, b1tx2fc5U x (σ * μ)⟫ = ⟪w, x 6 - x 2⟫ + μ * (σ * ⟪w, x 1 - x 6⟫) := by
  rw [b1tx2fc5_inner]; ring

/-- `N5` is perpendicular to `x6 - x2` and `x1 - x6` (facet `126`). -/
theorem b1tx2fc5_N5 (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, x 6 - x 2⟫ = 0 ∧ ⟪F.N 5, x 1 - x 6⟫ = 0 := by
  have a := F.zero 5 6 (by decide)
  have b := F.zero 5 2 (by decide)
  have c := F.zero 5 1 (by decide)
  simp only [F.inner_sub]
  constructor <;> linarith

/-- `f7(x1) < 0`: `N7` is strictly negative on `x1 - x6`. -/
theorem b1tx2fc5_N7 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 7, x 1 - x 6⟫ < 0 := by
  have a := F.neg 7 1 (by decide)
  have b := F.zero 7 6 (by decide)
  simp only [F.inner_sub]
  linarith

/-- Coefficients of `x1 - x0` in the basis `e2, e6, e4`: `a > 0`, `d < 0`, `w0 = 1 - a - b - d > 0`. -/
theorem b1tx2fc5_coef (F : S0xFac 9 s0x_S24 x) :
    ∃ a b d : ℝ, x 1 - x 0 = a • (x 2 - x 0) + b • (x 6 - x 0) + d • (x 4 - x 0) ∧
      0 < a ∧ d < 0 ∧ 0 < 1 - a - b - d := by
  obtain ⟨a, b, d, h1⟩ := b1tx2_span F (x 1 - x 0)
  have n42 := F.neg 4 2 (by decide)
  have n41 := F.neg 4 1 (by decide)
  have n12 := F.neg 1 2 (by decide)
  have n14 := F.neg 1 4 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have n54 := F.neg 5 4 (by decide)
  have e4 := congrArg (fun v => ⟪F.N 4, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 4 0 (by decide), F.zero 4 6 (by decide), F.zero 4 4 (by decide), sub_zero, mul_zero,
    add_zero] at e4
  have e1 := congrArg (fun v => ⟪F.N 1, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 1 0 (by decide), F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero, mul_zero,
    add_zero] at e1
  have e5 := congrArg (fun v => ⟪F.N 5, v⟫) h1
  simp only [inner_add_right, real_inner_smul_right, F.inner_sub,
    F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have ha : 0 < a := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hc n42.le]
  have hd' : d < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos_of_neg_of_neg n12 (neg_neg_of_pos ha) , mul_nonneg hc (neg_nonneg.mpr n14.le)]
  have hw0 : 0 < 1 - a - b - d := by
    have h5 : -(F.f 5 (x 0)) * (1 - a - b - d) = d * F.f 5 (x 4) := by linarith
    have : 0 < d * F.f 5 (x 4) := mul_pos_of_neg_of_neg hd' n54
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (neg_nonneg.mpr n50.le) (neg_nonneg.mpr hc)]
  exact ⟨a, b, d, h1, ha, hd', hw0⟩

/-- `h1 < c`: `<x1 - x0, e5> < <x4 - x0, e5>` (`c - h1 = w0 c`). -/
theorem b1tx2fc5_h1c (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪x 1 - x 0, x 5 - x 0⟫ < ⟪x 4 - x 0, x 5 - x 0⟫ := by
  obtain ⟨a, b, d, h1, ha, hd, hw0⟩ := b1tx2fc5_coef F
  have hc := sp4_c_pos F hnH
  have hx6 := (sp4_x6x4 hnH hT).1
  have hT1 := hT.1
  have i2 : ⟪x 2 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left]; linarith [hT.2]
  have i6 : ⟪x 6 - x 0, x 5 - x 0⟫ = ⟪x 4 - x 0, x 5 - x 0⟫ := by
    simp only [inner_sub_left] at hx6 ⊢; linarith
  have h' := congrArg (fun v => ⟪v, x 5 - x 0⟫) h1
  simp only [inner_add_left, real_inner_smul_left] at h'
  rw [i2, i6] at h'
  rw [h']
  nlinarith [mul_pos hw0 hc]

theorem b1tx2fc5_z50 (hT : Q45TieLocusB1 x) (lam : ℝ) :
    ⟪x 5 - x 0, b1tx2fc5U x lam⟫ =
      lam * (⟪x 1 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫) := by
  rw [b1tx2fc5_inner, b1tx2_e5 hT]
  have h1 : ⟪x 5 - x 0, x 1 - x 6⟫ = ⟪x 1 - x 0, x 5 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ := by
    rw [real_inner_comm, inner_sub_left, inner_sub_left, inner_sub_left]
    linarith [hT.1, hT.2]
  rw [h1]; ring

theorem b1tx2fc5_midD (μ : ℝ) (h : 0 < μ) :
    x 6 = x 2 + (μ / (1 + μ)) • (x 1 - x 2) + (1 / (1 + μ)) • b1tx2fc5U x ((-1) * μ) := by
  have h1 : (1 + μ) ≠ 0 := by linarith
  unfold b1tx2fc5U
  match_scalars <;> field_simp <;> ring

theorem b1tx2fc5_midC (μ : ℝ) :
    x 2 = x 6 + μ • (x 1 - x 6) + (-1 : ℝ) • b1tx2fc5U x (1 * μ) := by
  unfold b1tx2fc5U; module

/-- Strict unimodality of rim `6 1 0 5 3` (view C): `5` is the unique minimum. -/
theorem b1tx2fc5_su5C (z : ZMod 5 → ℝ) (h32 : z 3 < z 2) (h34 : z 3 < z 4) (h21 : z 2 < z 1)
    (h01 : z 0 ≠ z 1) (h40 : z 4 ≠ z 0) (hZ : z 1 < z 0 ∨ z 4 < z 0) : StrictUnimodal z := by
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e00 : (0 : ZMod 5) - 1 = 4 := by decide
  have e10 : (1 : ZMod 5) - 1 = 0 := by decide
  have e20 : (2 : ZMod 5) - 1 = 1 := by decide
  have e30 : (3 : ZMod 5) - 1 = 2 := by decide
  have e40 : (4 : ZMod 5) - 1 = 3 := by decide
  have f00 : (0 : ZMod 5) + 1 = 1 := by decide
  have f10 : (1 : ZMod 5) + 1 = 2 := by decide
  have f20 : (2 : ZMod 5) + 1 = 3 := by decide
  have f30 : (3 : ZMod 5) + 1 = 4 := by decide
  have f40 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · intro i
    rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · rw [f00]; exact h01
    · rw [f10]; exact h21.ne'
    · rw [f20]; exact h32.ne'
    · rw [f30]; exact h34.ne
    · rw [f40]; exact h40
  · have key : ∀ p : ZMod 5, (z (p - 1) < z p ∧ z (p + 1) < z p) →
        (∀ i, i ≠ p → ¬ (z (i - 1) < z i ∧ z (i + 1) < z i)) →
        (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
      intro p hp hoth
      have : (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => by_contra fun hne => hoth i hne h, fun h => h ▸ hp⟩
      rw [this]; rfl
    have cl : ∀ i : ZMod 5, ¬ (z (i - 1) < z i ∧ z (i + 1) < z i) ↔
        ¬ (z (i - 1) < z i ∧ z (i + 1) < z i) := fun _ => Iff.rfl
    by_cases hA : z 1 < z 0
    · rcases (lt_or_gt_of_ne h40).symm with h4 | h4
      · refine key 4 (by rw [e40, f40]; exact ⟨h34, h4⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · simp only [e00, f00]; rintro ⟨ha, hb⟩; linarith
        · simp only [e10, f10]; rintro ⟨ha, hb⟩; linarith
        · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
        · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
        · exact absurd rfl hi
      · refine key 0 (by rw [e00, f00]; exact ⟨h4, hA⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi
        · simp only [e10, f10]; rintro ⟨ha, hb⟩; linarith
        · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
        · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
        · simp only [e40, f40]; rintro ⟨ha, hb⟩; linarith
    · have h1' : z 0 < z 1 := lt_of_le_of_ne (not_lt.mp hA) h01
      have h4 : z 4 < z 0 := by rcases hZ with h | h <;> [exact absurd h hA; exact h]
      refine key 1 (by rw [e10, f10]; exact ⟨h1', h21⟩) ?_
      intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · simp only [e00, f00]; rintro ⟨ha, hb⟩; linarith
      · exact absurd rfl hi
      · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
      · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
      · simp only [e40, f40]; rintro ⟨ha, hb⟩; linarith

/-- Strict unimodality of rim `2 1 0 5 3` (view D), gate `Z1D`. -/
theorem b1tx2fc5_su5D (z : ZMod 5 → ℝ) (h23 : z 2 < z 3) (h34 : z 3 < z 4)
    (h01 : z 0 ≠ z 1) (h12 : z 1 ≠ z 2) (h40 : z 4 ≠ z 0)
    (hZ : z 1 < z 2 ∨ z 1 < z 0 ∨ z 4 < z 0) : StrictUnimodal z := by
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e00 : (0 : ZMod 5) - 1 = 4 := by decide
  have e10 : (1 : ZMod 5) - 1 = 0 := by decide
  have e20 : (2 : ZMod 5) - 1 = 1 := by decide
  have e30 : (3 : ZMod 5) - 1 = 2 := by decide
  have e40 : (4 : ZMod 5) - 1 = 3 := by decide
  have f00 : (0 : ZMod 5) + 1 = 1 := by decide
  have f10 : (1 : ZMod 5) + 1 = 2 := by decide
  have f20 : (2 : ZMod 5) + 1 = 3 := by decide
  have f30 : (3 : ZMod 5) + 1 = 4 := by decide
  have f40 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · intro i
    rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · rw [f00]; exact h01
    · rw [f10]; exact h12
    · rw [f20]; exact h23.ne
    · rw [f30]; exact h34.ne
    · rw [f40]; exact h40
  · have key : ∀ p : ZMod 5, (z (p - 1) < z p ∧ z (p + 1) < z p) →
        (∀ i, i ≠ p → ¬ (z (i - 1) < z i ∧ z (i + 1) < z i)) →
        (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i).card = 1 := by
      intro p hp hoth
      have : (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {p} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => by_contra fun hne => hoth i hne h, fun h => h ▸ hp⟩
      rw [this]; rfl
    by_cases hp : z 0 < z 4
    · refine key 4 (by rw [e40, f40]; exact ⟨h34, hp⟩) ?_
      intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · simp only [e00, f00]; rintro ⟨ha, hb⟩; linarith
      · simp only [e10, f10]; rintro ⟨ha, hb⟩
        rcases hZ with h | h | h <;> linarith
      · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
      · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
      · exact absurd rfl hi
    · have h4 : z 4 < z 0 := lt_of_le_of_ne (not_lt.mp hp) h40
      by_cases h1 : z 1 < z 0
      · refine key 0 (by rw [e00, f00]; exact ⟨h4, h1⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hi
        · simp only [e10, f10]; rintro ⟨ha, hb⟩; linarith
        · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
        · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
        · simp only [e40, f40]; rintro ⟨ha, hb⟩; linarith
      · have h1' : z 0 < z 1 := lt_of_le_of_ne (not_lt.mp h1) h01
        refine key 1 (by rw [e10, f10]; exact ⟨h1', by linarith⟩) ?_
        intro i hi
        rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · simp only [e00, f00]; rintro ⟨ha, hb⟩; linarith
        · exact absurd rfl hi
        · simp only [e20, f20]; rintro ⟨ha, hb⟩; linarith
        · simp only [e30, f30]; rintro ⟨ha, hb⟩; linarith
        · simp only [e40, f40]; rintro ⟨ha, hb⟩; linarith


theorem b1tx2fc5_ne {A p q : ℝ} (h : A ≠ 0) (p1 : A < 0 → p < q) (p2 : 0 < A → q < p) : p ≠ q := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (p1 h).ne
  · exact (p2 h).ne'

theorem b1tx2fc5_ev_pair (x : Fin 7 → ℝ³) (σ : ℝ) (a b : Fin 7) (h : ⟪x a - x b, x 6 - x 2⟫ ≠ 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      (⟪x a - x b, x 6 - x 2⟫ < 0 → ⟪x a, b1tx2fc5U x (σ * μ)⟫ < ⟪x b, b1tx2fc5U x (σ * μ)⟫) ∧
      (0 < ⟪x a - x b, x 6 - x 2⟫ → ⟪x b, b1tx2fc5U x (σ * μ)⟫ < ⟪x a, b1tx2fc5U x (σ * μ)⟫) := by
  have e : ∀ μ : ℝ, ⟪x a, b1tx2fc5U x (σ * μ)⟫ - ⟪x b, b1tx2fc5U x (σ * μ)⟫ =
      ⟪x a - x b, x 6 - x 2⟫ + μ * (σ * ⟪x a - x b, x 1 - x 6⟫) := fun μ => by
    rw [← inner_sub_left, b1tx2fc5_inner']
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [b1tx2_ev_neg (B := σ * ⟪x a - x b, x 1 - x 6⟫) h] with μ hμ
    exact ⟨fun _ => by linarith [e μ], fun h' => absurd h' (by linarith)⟩
  · filter_upwards [b1tx2_ev_pos (B := σ * ⟪x a - x b, x 1 - x 6⟫) h] with μ hμ
    exact ⟨fun h' => absurd h' (by linarith), fun _ => by linarith [e μ]⟩

/-- Facet signs of `u_(sigma mu)` (all but `N7`), and `z3 > z5`. -/
theorem b1tx2fc5_ev (F : S0xFac 9 s0x_S24 x) (σ : ℝ) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6))
    (hS3 : 0 < σ * (F.f 3 (x 1) - F.f 3 (x 6)) ∨ F.f 3 (x 2) < F.f 3 (x 6))
    (hA35 : 0 < ⟪x 3 - x 5, x 6 - x 2⟫) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Set.Ioo (0 : ℝ) 1 ∧
      ⟪F.N 0, b1tx2fc5U x (σ * μ)⟫ < 0 ∧ 0 < ⟪F.N 1, b1tx2fc5U x (σ * μ)⟫ ∧
      ⟪F.N 2, b1tx2fc5U x (σ * μ)⟫ < 0 ∧ 0 < ⟪F.N 3, b1tx2fc5U x (σ * μ)⟫ ∧
      0 < ⟪F.N 4, b1tx2fc5U x (σ * μ)⟫ ∧ ⟪F.N 5, b1tx2fc5U x (σ * μ)⟫ = 0 ∧
      ⟪F.N 6, b1tx2fc5U x (σ * μ)⟫ < 0 ∧ 0 < ⟪F.N 8, b1tx2fc5U x (σ * μ)⟫ ∧
      0 < ⟪x 3 - x 5, b1tx2fc5U x (σ * μ)⟫ := by
  obtain ⟨fN0, fN1, fN2, fN3, _, fN4, _, _, fN6, _, _, fN8⟩ := b1tx2_facets' F hX2
  obtain ⟨n5a, n5b⟩ := b1tx2fc5_N5 F
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have e3 : ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      0 < ⟪F.N 3, x 6 - x 2⟫ + μ * (σ * ⟪F.N 3, x 1 - x 6⟫) := by
    rcases hS3 with h | h
    · exact b1tx2_ev_pos_w fN3 (by rw [F.inner_sub]; exact h)
    · exact b1tx2_ev_pos (B := σ * ⟪F.N 3, x 1 - x 6⟫) (by rw [F.inner_sub]; linarith)
  filter_upwards [hev, b1tx2_ev_neg (B := σ * ⟪F.N 0, x 1 - x 6⟫) fN0,
    b1tx2_ev_pos (B := σ * ⟪F.N 1, x 1 - x 6⟫) fN1, b1tx2_ev_neg (B := σ * ⟪F.N 2, x 1 - x 6⟫) fN2,
    e3, b1tx2_ev_pos (B := σ * ⟪F.N 4, x 1 - x 6⟫) fN4,
    b1tx2_ev_neg (B := σ * ⟪F.N 6, x 1 - x 6⟫) fN6, b1tx2_ev_pos (B := σ * ⟪F.N 8, x 1 - x 6⟫) fN8,
    b1tx2_ev_pos (B := σ * ⟪x 3 - x 5, x 1 - x 6⟫) hA35] with μ hμ q0 q1 q2 q3 q4 q6 q8 q35
  refine ⟨hμ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [b1tx2fc5_inner']; exact q0
  · rw [b1tx2fc5_inner']; exact q1
  · rw [b1tx2fc5_inner']; exact q2
  · rw [b1tx2fc5_inner']; exact q3
  · rw [b1tx2fc5_inner']; exact q4
  · rw [b1tx2fc5_inner', n5a, n5b]; ring
  · rw [b1tx2fc5_inner']; exact q6
  · rw [b1tx2fc5_inner']; exact q8
  · rw [b1tx2fc5_inner']; exact q35

theorem b1tx2fc5_hA35 (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (lx2 : ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0) :
    0 < ⟪x 3 - x 5, x 6 - x 2⟫ := by
  have hs := sp4_s_pos F hd
  have hz35 := b1tx2_z35 hd hT
  have hx2e4 : ⟪x 2 - x 6, x 4 - x 0⟫ < 0 := by
    refine lt_of_le_of_ne ?_ lx2
    by_contra hcon
    have hcon := not_le.mp hcon
    apply hnH
    refine ⟨2, by simp, 6, by simp, Or.inr ⟨?_, hcon⟩⟩
    rw [inner_sub_left]; linarith [hT.1, hT.2]
  rw [hz35]; nlinarith

theorem b1tx2fc5_tie5 (hT : Q45TieLocusB1 x) (a : Fin 7) (h : ⟪x a - x 0, x 6 - x 2⟫ ≠ 0) :
    ⟪x a - x 5, x 6 - x 2⟫ ≠ 0 := by
  have : x a - x 5 = (x a - x 0) - (x 5 - x 0) := by abel
  rw [this, inner_sub_left, b1tx2_e5 hT, sub_zero]; exact h

/-- The gate: vertex 1 is not a local depth maximum along `u0 = x6 - x2` (`z1 < z0`, `z1 < z2` or `z3 < z2`). -/
def b1tx2Z1D (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ < 0 ∨ ⟪x 1 - x 2, x 6 - x 2⟫ < 0 ∨ ⟪x 3 - x 2, x 6 - x 2⟫ < 0

/-- Foot of the far vertex `w` off the chord `[2, 1]` (view D). -/
def b1tx2fc5FootD {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7) : Prop :=
  ⟪F.N 5, cross (x 1 - x 2) (x w - x 2)⟫ ≠ 0 ∨ ⟪x w - x 2, x 1 - x 2⟫ < 0 ∨
    ⟪x w - x 1, x 2 - x 1⟫ < 0

/-- Foot of the far vertex `w` off the chord `[6, 1]` (view C). -/
def b1tx2fc5FootC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7) : Prop :=
  ⟪F.N 5, cross (x 1 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 1 - x 6⟫ < 0 ∨
    ⟪x w - x 1, x 6 - x 1⟫ < 0

/-- The special-position letters of the facet-126 views C, D (spec 9.5). -/
def B1TX2FC5Let {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 6 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 1, x 6 - x 2⟫ ≠ 0 ∧
  ⟪x 2 - x 0, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 3, x 6 - x 2⟫ ≠ 0 ∧ ⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 ∧
  (∃ w ∈ ({0, 3, 5} : Finset (Fin 7)),
    ∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m)) ∧
  (∀ w ∈ ({0, 3, 5} : Finset (Fin 7)),
    (∀ m ∈ ({0, 3, 5} : Finset (Fin 7)), m ≠ w → F.f 5 (x w) < F.f 5 (x m)) →
      (b1tx2Z1D x → b1tx2fc5FootD F w) ∧ (¬ b1tx2Z1D x → b1tx2fc5FootC F w)) ∧
  (F.f 3 (x 2) < F.f 3 (x 6) ∨ (b1tx2Z1D x ∧ F.f 3 (x 1) < F.f 3 (x 6)) ∨
    (¬ b1tx2Z1D x ∧ F.f 3 (x 6) < F.f 3 (x 1)))

def b1tx2fc5RimD : ZMod 5 → Fin 7 := ![2, 1, 0, 5, 3]
def b1tx2fc5TnD : ZMod 5 → Fin 9 := ![0, 0, 2, 6, 6]
def b1tx2fc5TpD : ZMod 5 → Fin 9 := ![1, 1, 3, 3, 7]
def b1tx2fc5SpD : ZMod 5 → Fin 9 := ![6, 5, 1, 2, 3]
def b1tx2fc5RimC : ZMod 5 → Fin 7 := ![6, 1, 0, 5, 3]
def b1tx2fc5TnC : ZMod 5 → Fin 9 := ![1, 0, 2, 6, 7]
def b1tx2fc5TpC : ZMod 5 → Fin 9 := ![1, 1, 3, 3, 8]
def b1tx2fc5SpC : ZMod 5 → Fin 9 := ![4, 5, 1, 2, 6]

set_option synthInstance.maxSize 1024 in
theorem b1tx2fc5_certD : Minimality.T24.Mer.RimCert 5 b1tx2fc5RimD 0 b1tx2fc5TnD b1tx2fc5TpD
    b1tx2fc5SpD := by decide

set_option synthInstance.maxSize 1024 in
theorem b1tx2fc5_certC : Minimality.T24.Mer.RimCert 5 b1tx2fc5RimC 0 b1tx2fc5TnC b1tx2fc5TpC
    b1tx2fc5SpC := by decide

/-- **S6** (spec 9.4): on `<x2 - x6, e4> = 0` the view `u0 = x6 - x2` is `k * N3` (positive `k`). -/
theorem b1tx2fc5_S6 (F : S0xFac 9 s0x_S24 x) (hT : Q45TieLocusB1 x)
    (h6 : ⟪x 2 - x 6, x 4 - x 0⟫ = 0) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    ∃ k : ℝ, 0 < k ∧ ∀ y : ℝ³, ⟪y - x 0, x 6 - x 2⟫ = k * F.f 3 y := by
  have n32 := F.neg 3 2 (by decide)
  have n36 := F.neg 3 6 (by decide)
  have hsh := b1tx2_shadow F hT
  have e4 : ⟪x 4 - x 0, x 6 - x 2⟫ = 0 := by
    have h := h6
    rw [real_inner_comm] at h
    have : x 6 - x 2 = -(x 2 - x 6) := by abel
    rw [this, inner_neg_right]; linarith
  have hsh' : ⟪x 6 - x 0, x 6 - x 2⟫ =
      (F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ := by rw [hsh, e4]; ring
  have hq : ⟪x 2 - x 0, x 6 - x 2⟫ - ⟪x 6 - x 0, x 6 - x 2⟫ = -⟪x 6 - x 2, x 6 - x 2⟫ := by
    rw [← inner_sub_left, ← inner_neg_left]; congr 1; abel
  have hne : x 6 - x 2 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hu := real_inner_self_pos.mpr hne
  have hm2 : F.f 3 (x 6) / F.f 3 (x 2) ≤ 1 := by rw [div_le_one_of_neg n32]; exact hX2
  have hqneg : ⟪x 2 - x 0, x 6 - x 2⟫ < 0 := by
    have : (1 - F.f 3 (x 6) / F.f 3 (x 2)) * ⟪x 2 - x 0, x 6 - x 2⟫ = -⟪x 6 - x 2, x 6 - x 2⟫ := by
      rw [sub_mul, one_mul, ← hsh']; exact hq
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.mpr hm2) hc]
  refine ⟨⟪x 2 - x 0, x 6 - x 2⟫ / F.f 3 (x 2), div_pos_of_neg_of_neg hqneg n32, fun y => ?_⟩
  obtain ⟨a, b, d, hy⟩ := b1tx2_span F (y - x 0)
  have lhs : ⟪y - x 0, x 6 - x 2⟫ = a * ⟪x 2 - x 0, x 6 - x 2⟫ + b * ⟪x 6 - x 0, x 6 - x 2⟫ +
      d * ⟪x 4 - x 0, x 6 - x 2⟫ := by
    rw [hy]; simp only [inner_add_left, real_inner_smul_left]
  have rhs : F.f 3 y = a * F.f 3 (x 2) + b * F.f 3 (x 6) := by
    have := congrArg (fun v => ⟪F.N 3, v⟫) hy
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 3 0 (by decide),
      F.zero 3 4 (by decide)] at this
    have h3 := (F.hN 3 y (x 0)).symm
    rw [F.zero 3 0 (by decide), sub_zero] at h3
    linarith
  have hne2 : F.f 3 (x 2) ≠ 0 := n32.ne
  rw [lhs, rhs, hsh', e4]
  field_simp
  ring


set_option maxHeartbeats 1000000 in
/-- View D (`lam = -mu`, rim `2 1 0 5 3`, chord `2 -> 1`, middle `6`) under the gate `Z1D`. -/
theorem b1tx2fc5_viewD (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2FC5Let F)
    (hG : b1tx2Z1D x) : FaceChordView F 5 := by
  obtain ⟨l10, l13, l16, l63, l60, l21, l20, l23, lx2, hex, hfoot, hS3⟩ := hL
  have hA35 := b1tx2fc5_hA35 F hd hnH hT lx2
  have h1c := b1tx2fc5_h1c F hnH hT
  have l25 := b1tx2fc5_tie5 hT 2 l20
  have l15 := b1tx2fc5_tie5 hT 1 l10
  have fN7 := b1tx2fc5_N7 F
  obtain ⟨_, _, _, _, _, _, _, _, _, fN7a, _, _⟩ := b1tx2_facets' F hX2
  have hS3' : 0 < (-1) * (F.f 3 (x 1) - F.f 3 (x 6)) ∨ F.f 3 (x 2) < F.f 3 (x 6) := by
    rcases hS3 with h | ⟨_, h⟩ | ⟨h, _⟩
    · exact Or.inr h
    · exact Or.inl (by linarith)
    · exact absurd hG h
  have hev := b1tx2fc5_ev F (-1) hX2 hS3' hA35
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 5 from by
    filter_upwards [hev, b1tx2fc5_ev_pair x (-1) 1 0 l10, b1tx2fc5_ev_pair x (-1) 1 3 l13,
      b1tx2fc5_ev_pair x (-1) 2 1 l21, b1tx2fc5_ev_pair x (-1) 2 0 l20,
      b1tx2fc5_ev_pair x (-1) 2 3 l23, b1tx2fc5_ev_pair x (-1) 1 5 l15,
      b1tx2fc5_ev_pair x (-1) 2 5 l25] with μ hq p10 p13 p21 p20 p23 p15 p25
    obtain ⟨⟨hμ0, hμ1⟩, hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN8, hz35⟩ := hq
    set u := b1tx2fc5U x ((-1) * μ) with hu
    have hN7 : 0 < ⟪F.N 7, u⟫ := by
      rw [hu, b1tx2fc5_inner', fN7a]; nlinarith
    have hz50 : ⟪x 0, u⟫ < ⟪x 5, u⟫ := by
      have := b1tx2fc5_z50 hT ((-1) * μ)
      rw [inner_sub_left] at this
      nlinarith
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      rw [inner_sub_left] at hz35; linarith
    have n10 := b1tx2fc5_ne l10 p10.1 p10.2
    have n13 := b1tx2fc5_ne l13 p13.1 p13.2
    have n21 := b1tx2fc5_ne l21 p21.1 p21.2
    have n20 := b1tx2fc5_ne l20 p20.1 p20.2
    have n23 := b1tx2fc5_ne l23 p23.1 p23.2
    have n15 := b1tx2fc5_ne l15 p15.1 p15.2
    have n25 := b1tx2fc5_ne l25 p25.1 p25.2
    have hZ : ⟪x 1, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 2, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 2, u⟫ := by
      rcases hG with h | h | h
      · exact Or.inl (p10.1 h)
      · refine Or.inr (Or.inl (p21.2 ?_))
        have : ⟪x 2 - x 1, x 6 - x 2⟫ = -⟪x 1 - x 2, x 6 - x 2⟫ := by
          rw [← inner_neg_left, neg_sub]
        linarith
      · refine Or.inr (Or.inr (p23.2 ?_))
        have : ⟪x 2 - x 3, x 6 - x 2⟫ = -⟪x 3 - x 2, x 6 - x 2⟫ := by
          rw [← inner_neg_left, neg_sub]
        linarith
    have r0 : b1tx2fc5RimD 0 = 2 := rfl
    have r1 : b1tx2fc5RimD 1 = 1 := rfl
    have r2 : b1tx2fc5RimD 2 = 0 := rfl
    have r3 : b1tx2fc5RimD 3 = 5 := rfl
    have r4 : b1tx2fc5RimD 4 = 3 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2fc5RimD i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n21 |
        exact absurd hij.symm n21 | exact absurd hij n20 | exact absurd hij.symm n20 |
        exact absurd hij n23 | exact absurd hij.symm n23 | exact absurd hij n15 |
        exact absurd hij.symm n15 | exact absurd hij n25 | exact absurd hij.symm n25
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2fc5RimD i)) u := by
      refine Or.inl (b1tx2fc5_su5D _ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact hz50
      · exact hz35'
      · exact n21
      · exact n10
      · exact n23.symm
      · exact hZ
    have hcr : cross u (x (b1tx2fc5RimD (0 + 1)) - x (b1tx2fc5RimD 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 7 1 2 1 (by decide) (by decide) (by decide)
        (by decide) (mul_pos hN7 hN1)
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 5 u b1tx2fc5RimD 0 b1tx2fc5TnD
      b1tx2fc5TpD b1tx2fc5SpD b1tx2fc5_certD hN5 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN6, hN7⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ / (1 + μ), 1 / (1 + μ), div_pos hμ0 (by linarith),
            (div_lt_one (by linarith)).mpr (by linarith), by positivity, b1tx2fc5_midD μ hμ0⟩
    · obtain ⟨w0, hw0, hmin⟩ := hex
      have hft := (hfoot w0 hw0 hmin).1 hG
      simp only [mem_insert, mem_singleton] at hw0
      rcases hw0 with rfl | rfl | rfl
      · refine ⟨2, by rw [r2]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 3 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r2]; exact hft
      · refine ⟨4, by rw [r4]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r4]; exact hft
      · refine ⟨3, by rw [r3]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 3 (by simp) (by decide)
        · rw [a01, r0, r1, r3]; exact hft).exists
  exact hfin

set_option maxHeartbeats 1000000 in
/-- View C (`lam = mu`, rim `6 1 0 5 3`, chord `6 -> 1`, middle `2`) off the gate `Z1D`. -/
theorem b1tx2fc5_viewC (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2FC5Let F)
    (hG : ¬ b1tx2Z1D x) : FaceChordView F 5 := by
  obtain ⟨l10, l13, l16, l63, l60, l21, l20, l23, lx2, hex, hfoot, hS3⟩ := hL
  have hA35 := b1tx2fc5_hA35 F hd hnH hT lx2
  have h1c := b1tx2fc5_h1c F hnH hT
  have hZ1 := b1tx2_Z1w F hd hs1 hnH hT hX2
  have l65 := b1tx2fc5_tie5 hT 6 l60
  have l15 := b1tx2fc5_tie5 hT 1 l10
  have fN7 := b1tx2fc5_N7 F
  obtain ⟨_, _, _, _, _, _, _, _, _, fN7a, _, _⟩ := b1tx2_facets' F hX2
  have hG' : 0 ≤ ⟪x 1 - x 0, x 6 - x 2⟫ := by
    unfold b1tx2Z1D at hG; push Not at hG; exact hG.1
  have hS3' : 0 < 1 * (F.f 3 (x 1) - F.f 3 (x 6)) ∨ F.f 3 (x 2) < F.f 3 (x 6) := by
    rcases hS3 with h | ⟨h, _⟩ | ⟨_, h⟩
    · exact Or.inr h
    · exact absurd h hG
    · exact Or.inl (by linarith)
  have hev := b1tx2fc5_ev F 1 hX2 hS3' hA35
  have hA30' : 0 < ⟪x 3 - x 0, x 6 - x 2⟫ := by
    have : x 3 - x 0 = (x 3 - x 5) + (x 5 - x 0) := by abel
    rw [this, inner_add_left, b1tx2_e5 hT]; linarith
  have hA30 := hA30'.ne'
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 5 from by
    filter_upwards [hev, b1tx2fc5_ev_pair x 1 1 0 l10, b1tx2fc5_ev_pair x 1 1 3 l13,
      b1tx2fc5_ev_pair x 1 1 6 l16, b1tx2fc5_ev_pair x 1 6 3 l63,
      b1tx2fc5_ev_pair x 1 6 0 l60,
      b1tx2fc5_ev_pair x 1 1 5 l15, b1tx2fc5_ev_pair x 1 6 5 l65,
      b1tx2fc5_ev_pair x 1 3 0 hA30] with μ hq p10 p13 p16 p63 p60 p15
      p65 p30
    obtain ⟨⟨hμ0, hμ1⟩, hN0, hN1, hN2, hN3, hN4, hN5, hN6, hN8, hz35⟩ := hq
    set u := b1tx2fc5U x (1 * μ) with hu
    have hN7 : ⟪F.N 7, u⟫ < 0 := by
      rw [hu, b1tx2fc5_inner', fN7a]; nlinarith
    have hz50 : ⟪x 5, u⟫ < ⟪x 0, u⟫ := by
      have := b1tx2fc5_z50 hT (1 * μ)
      rw [inner_sub_left] at this
      nlinarith
    have hz35' : ⟪x 5, u⟫ < ⟪x 3, u⟫ := by
      rw [inner_sub_left] at hz35; linarith
    have n10 := b1tx2fc5_ne l10 p10.1 p10.2
    have n13 := b1tx2fc5_ne l13 p13.1 p13.2
    have n16 := b1tx2fc5_ne l16 p16.1 p16.2
    have n63 := b1tx2fc5_ne l63 p63.1 p63.2
    have n60 := b1tx2fc5_ne l60 p60.1 p60.2
    have n15 := b1tx2fc5_ne l15 p15.1 p15.2
    have n65 := b1tx2fc5_ne l65 p65.1 p65.2
    have z03 : ⟪x 0, u⟫ < ⟪x 3, u⟫ := p30.2 hA30'
    have z01 : ⟪x 0, u⟫ < ⟪x 1, u⟫ := p10.2 (lt_of_le_of_ne hG' (Ne.symm l10))
    have hZ : ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
      rcases hZ1 with h | h | h
      · exact absurd h (not_lt.mpr hG')
      · exact Or.inl (p16.1 h)
      · refine Or.inr (p63.2 ?_)
        rw [← neg_sub, inner_neg_left]; linarith
    have r0 : b1tx2fc5RimC 0 = 6 := rfl
    have r1 : b1tx2fc5RimC 1 = 1 := rfl
    have r2 : b1tx2fc5RimC 2 = 0 := rfl
    have r3 : b1tx2fc5RimC 3 = 5 := rfl
    have r4 : b1tx2fc5RimC 4 = 3 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2fc5RimC i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n15 |
        exact absurd hij.symm n15 | exact absurd hij n65 | exact absurd hij.symm n65
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2fc5RimC i)) u := by
      refine Or.inl (b1tx2fc5_su5C _ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact hz50
      · exact hz35'
      · exact z01
      · exact n16.symm
      · exact n63.symm
      · exact hZ
    have hcr : cross u (x (b1tx2fc5RimC (0 + 1)) - x (b1tx2fc5RimC 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 7 0 6 1 (by decide) (by decide) (by decide)
        (by decide) (mul_pos_of_neg_of_neg hN7 hN0)
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 5 u b1tx2fc5RimC 0 b1tx2fc5TnC
      b1tx2fc5TpC b1tx2fc5SpC b1tx2fc5_certC hN5 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN7, hN8⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2fc5_midC μ⟩
    · obtain ⟨w0, hw0, hmin⟩ := hex
      have hft := (hfoot w0 hw0 hmin).2 hG
      simp only [mem_insert, mem_singleton] at hw0
      rcases hw0 with rfl | rfl | rfl
      · refine ⟨2, by rw [r2]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 3 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r2]; exact hft
      · refine ⟨4, by rw [r4]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 5 (by simp) (by decide)
        · rw [a01, r0, r1, r4]; exact hft
      · refine ⟨3, by rw [r3]; decide, fun m hm hmS => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd hmS (by decide) | exact absurd rfl hm |
            exact hmin 0 (by simp) (by decide) | exact hmin 3 (by simp) (by decide)
        · rw [a01, r0, r1, r3]; exact hft).exists
  exact hfin

/-- **B1TX2-FC5**: the facet-`126` face chord views C and D close the `X2` side of `B1T` under
`B1TX2FC5Let` (D on the gate `Z1D`, C off it). -/
theorem b1tx2fc5_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2FC5Let F) :
    FaceChordView F 5 := by
  by_cases hG : b1tx2Z1D x
  · exact b1tx2fc5_viewD F hd hnH hT hX2 hL hG
  · exact b1tx2fc5_viewC F hd hs1 hnH hT hX2 hL hG


/-! ### Section 8.4: weakened tie letters, the slide `z63`, the `e4` tie -/

theorem b1tx2_d (x : Fin 7 → ℝ³) (a b : Fin 7) (μ : ℝ) :
    ⟪x a, b1tx2U x μ⟫ - ⟪x b, b1tx2U x μ⟫ =
      ⟪x a - x b, x 6 - x 2⟫ + μ * ⟪x a - x b, x 3 - x 6⟫ := by
  rw [← inner_sub_left, b1tx2_inner]

/-- Spec 8.4: `<x6 - x3, u_mu> = <x6 - x3, u0> - mu |x3 - x6|^2`. -/
theorem b1tx2_z63_slide (x : Fin 7 → ℝ³) (μ : ℝ) :
    ⟪x 6 - x 3, b1tx2U x μ⟫ = ⟪x 6 - x 3, x 6 - x 2⟫ - μ * ⟪x 3 - x 6, x 3 - x 6⟫ := by
  have h2 : ⟪x 6 - x 3, x 3 - x 6⟫ = -⟪x 3 - x 6, x 3 - x 6⟫ := by
    rw [← inner_neg_left, neg_sub]
  rw [b1tx2_inner, h2]; ring

theorem b1tx2_ev_ne_pair (x : Fin 7 → ℝ³) (a b : Fin 7)
    (h : ⟪x a - x b, x 6 - x 2⟫ ≠ 0 ∨ ⟪x a - x b, x 3 - x 6⟫ ≠ 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ⟪x a, b1tx2U x μ⟫ ≠ ⟪x b, b1tx2U x μ⟫ := by
  by_cases hA : ⟪x a - x b, x 6 - x 2⟫ = 0
  · have hB := h.resolve_left (not_not.mpr hA)
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    intro heq
    have := b1tx2_d x a b μ
    rw [heq, hA, sub_self, zero_add] at this
    exact mul_ne_zero (ne_of_gt hμ) hB this.symm
  · filter_upwards [b1tx2_ev_pair x a b hA] with μ hμ
    exact b1tx2fc5_ne hA hμ.1 hμ.2

theorem b1tx2_ev_imp_neg (x : Fin 7 → ℝ³) (a b : Fin 7) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      ⟪x a - x b, x 6 - x 2⟫ < 0 → ⟪x a, b1tx2U x μ⟫ < ⟪x b, b1tx2U x μ⟫ := by
  by_cases h : ⟪x a - x b, x 6 - x 2⟫ < 0
  · filter_upwards [b1tx2_ev_neg (B := ⟪x a - x b, x 3 - x 6⟫) h] with μ hμ _
    linarith [b1tx2_d x a b μ]
  · exact Filter.Eventually.of_forall fun μ h' => absurd h' h

theorem b1tx2_ev_neg_w {A B : ℝ} (hA : A ≤ 0) (hB : B < 0) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), A + μ * B < 0 := by
  filter_upwards [b1tx2_ev_pos_w (A := -A) (B := -B) (by linarith) (by linarith)] with μ hμ
  linarith

/-- `z6 ≠ z3` along the slide with no letter (spec 8.4). -/
theorem b1tx2_ev_ne63 (F : S0xFac 9 s0x_S24 x) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ⟪x 6, b1tx2U x μ⟫ ≠ ⟪x 3, b1tx2U x μ⟫ := by
  by_cases hA : ⟪x 6 - x 3, x 6 - x 2⟫ = 0
  · have hne : x 3 - x 6 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
    have hpos := real_inner_self_pos.mpr hne
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    intro heq
    have h1 := b1tx2_z63_slide x μ
    rw [inner_sub_left, heq, sub_self, hA] at h1
    have : 0 < μ * ⟪x 3 - x 6, x 3 - x 6⟫ := mul_pos hμ hpos
    linarith
  · exact b1tx2_ev_ne_pair x 6 3 (Or.inl hA)

/-- Rim `6 3 5 0 1` with the unique maximum at `5`. -/
theorem b1tx2_su5P5 (z : ZMod 5 → ℝ) (h12 : z 1 < z 2) (h32 : z 3 < z 2) (h01 : z 0 < z 1)
    (h43 : z 4 < z 3) (h04 : z 0 ≠ z 4) : StrictUnimodal z := by
  have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have e00 : (0 : ZMod 5) - 1 = 4 := by decide
  have e10 : (1 : ZMod 5) - 1 = 0 := by decide
  have e20 : (2 : ZMod 5) - 1 = 1 := by decide
  have e30 : (3 : ZMod 5) - 1 = 2 := by decide
  have e40 : (4 : ZMod 5) - 1 = 3 := by decide
  have f00 : (0 : ZMod 5) + 1 = 1 := by decide
  have f10 : (1 : ZMod 5) + 1 = 2 := by decide
  have f20 : (2 : ZMod 5) + 1 = 3 := by decide
  have f30 : (3 : ZMod 5) + 1 = 4 := by decide
  have f40 : (4 : ZMod 5) + 1 = 0 := by decide
  refine ⟨?_, ?_⟩
  · intro i
    rcases c5 i with rfl | rfl | rfl | rfl | rfl
    · rw [f00]; exact h01.ne
    · rw [f10]; exact h12.ne
    · rw [f20]; exact h32.ne'
    · rw [f30]; exact h43.ne'
    · rw [f40]; exact h04.symm
  · have : (univ.filter fun i : ZMod 5 => z (i - 1) < z i ∧ z (i + 1) < z i) = {2} := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases c5 i with rfl | rfl | rfl | rfl | rfl
        · simp only [e00, f00] at h; linarith [h.2]
        · simp only [e10, f10] at h; linarith [h.2]
        · rfl
        · simp only [e30, f30] at h; linarith [h.2]
        · simp only [e40, f40] at h; linarith [h.1]
      · rw [h, e20, f20]; exact ⟨h12, h32⟩
    rw [this]; rfl


/-- Spec 8.4: the tie letters weakened to `A ≠ 0 ∨ B ≠ 0` (first-order germ along the slide), the
`z6 = z3` letter dropped, the `e4` tie replaced by the `S6` alternatives.  `(1,5)` and `(6,5)` are
separate germ letters (`z5 - z0 = mu <e5, x3 - x6>` is not a multiple of the `(a,0)` germs). -/
def B1TX2Let'' {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 1 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 1 - x 0, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 1 - x 3, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 1 - x 3, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 1 - x 6, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 1 - x 6, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 6 - x 0, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 0, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 1 - x 5, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 1 - x 5, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 6 - x 5, x 6 - x 2⟫ ≠ 0 ∨ ⟪x 6 - x 5, x 3 - x 6⟫ ≠ 0) ∧
  (⟪x 2 - x 6, x 4 - x 0⟫ ≠ 0 ∨ 0 < ⟪x 3 - x 5, x 3 - x 6⟫ ∨
    (⟪x 3 - x 5, x 3 - x 6⟫ < 0 ∧ ⟪x 3 - x 0, x 3 - x 6⟫ ≠ 0)) ∧
  F.f 7 (x 0) ≠ F.f 7 (x 1) ∧
  (∀ w ∈ ({0, 1} : Finset (Fin 7)),
    (∀ m ∈ ({0, 1, 5} : Finset (Fin 7)), m ≠ w → F.f 7 (x w) < F.f 7 (x m)) →
      ⟪F.N 7, cross (x 3 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 3 - x 6⟫ < 0 ∨
        ⟪x w - x 3, x 6 - x 3⟫ < 0)

theorem b1tx2Let''_of_Let' {F : S0xFac 9 s0x_S24 x} (hT : Q45TieLocusB1 x) (h : B1TX2Let' F) :
    B1TX2Let'' F := by
  obtain ⟨l10, l13, l16, _, l60, lx2, hf01, hfoot⟩ := h
  exact ⟨Or.inl l10, Or.inl l13, Or.inl l16, Or.inl l60, Or.inl (b1tx2fc5_tie5 hT 1 l10),
    Or.inl (b1tx2fc5_tie5 hT 6 l60), Or.inl lx2, hf01, hfoot⟩

set_option maxHeartbeats 2000000 in
/-- **B1TX2 with the weakened letters** (`FC7`, spec 8.4). -/
theorem b1tx2_faceChordView'' (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hL : B1TX2Let'' F) :
    FaceChordView F 7 := by
  obtain ⟨a10, a13, a16, a60, a15, a65, lx2, hf01, hfoot⟩ := hL
  have hs := sp4_s_pos F hd
  have hZ1 := b1tx2_Z1w F hd hs1 hnH hT hX2
  have hH3c := b1tx2_H3c F hnH hT
  have hf50 := b1tx2_f50 F hd hs1
  have hz35 := b1tx2_z35 hd hT
  obtain ⟨fN0, fN1, fN2, fN3, fN3b, fN4, fN5, fN5b, fN6, fN7, fN7b, fN8⟩ := b1tx2_facets' F hX2
  -- the three cases for `z3 - z5`
  have hcase : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ⟪x 5, b1tx2U x μ⟫ < ⟪x 3, b1tx2U x μ⟫ ∨
      (⟪x 3, b1tx2U x μ⟫ < ⟪x 5, b1tx2U x μ⟫ ∧ ⟪x 6, b1tx2U x μ⟫ < ⟪x 3, b1tx2U x μ⟫ ∧
        ⟪x 1, b1tx2U x μ⟫ < ⟪x 0, b1tx2U x μ⟫ ∧ ⟪x 0, b1tx2U x μ⟫ ≠ ⟪x 3, b1tx2U x μ⟫) := by
    by_cases he : ⟪x 2 - x 6, x 4 - x 0⟫ = 0
    · have hA35 : ⟪x 3 - x 5, x 6 - x 2⟫ = 0 := by rw [hz35, he]; ring
      rcases lx2 with h | h | ⟨hB, h30⟩
      · exact absurd he h
      · filter_upwards [b1tx2_ev_pos_w hA35.ge h] with μ hμ
        left; linarith [b1tx2_d x 3 5 μ]
      · obtain ⟨k, hk, hkk⟩ := b1tx2fc5_S6 F hT he hX2
        have n3 := F.neg 3 6 (by decide)
        have n31 := F.neg 3 1 (by decide)
        have z3 := F.zero 3 3 (by decide)
        have hA63 : ⟪x 6 - x 3, x 6 - x 2⟫ < 0 := by
          have : x 6 - x 3 = (x 6 - x 0) - (x 3 - x 0) := by abel
          rw [this, inner_sub_left, hkk, hkk]; nlinarith
        have hA10 : ⟪x 1 - x 0, x 6 - x 2⟫ < 0 := by rw [hkk]; nlinarith
        filter_upwards [b1tx2_ev_neg_w hA35.le hB, b1tx2_ev_imp_neg x 6 3, b1tx2_ev_imp_neg x 1 0,
          b1tx2_ev_ne_pair x 3 0 (Or.inr h30)] with μ h53 e63 e10 n30
        right
        exact ⟨by linarith [b1tx2_d x 3 5 μ, hA35], e63 hA63, e10 hA10, n30.symm⟩
    · have hx2e4 : ⟪x 2 - x 6, x 4 - x 0⟫ < 0 := by
        refine lt_of_le_of_ne ?_ he
        by_contra hcon
        have hcon := not_le.mp hcon
        apply hnH
        refine ⟨2, by simp, 6, by simp, Or.inr ⟨?_, hcon⟩⟩
        rw [inner_sub_left]; linarith [hT.1, hT.2]
      have hA35 : 0 < ⟪x 3 - x 5, x 6 - x 2⟫ := by rw [hz35]; nlinarith
      filter_upwards [b1tx2_ev_pos (B := ⟪x 3 - x 5, x 3 - x 6⟫) hA35] with μ hμ
      left; linarith [b1tx2_d x 3 5 μ]
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), μ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have eN0 := b1tx2_ev_neg (B := ⟪F.N 0, x 3 - x 6⟫) fN0
  have eN1 := b1tx2_ev_pos (B := ⟪F.N 1, x 3 - x 6⟫) fN1
  have eN2 := b1tx2_ev_neg (B := ⟪F.N 2, x 3 - x 6⟫) fN2
  have eN3 := b1tx2_ev_pos_w (B := ⟪F.N 3, x 3 - x 6⟫) fN3 fN3b
  have eN4 := b1tx2_ev_pos (B := ⟪F.N 4, x 3 - x 6⟫) fN4
  have eN6 := b1tx2_ev_neg (B := ⟪F.N 6, x 3 - x 6⟫) fN6
  have eN8 := b1tx2_ev_pos (B := ⟪F.N 8, x 3 - x 6⟫) fN8
  obtain ⟨_, hfin⟩ := (show ∀ᶠ μ in 𝓝[>] (0 : ℝ), FaceChordView F 7 from by
    filter_upwards [hev, hcase, b1tx2_ev_ne63 F, b1tx2_ev_ne_pair x 6 0 a60,
      b1tx2_ev_ne_pair x 1 0 a10, b1tx2_ev_ne_pair x 1 3 a13, b1tx2_ev_ne_pair x 1 6 a16,
      b1tx2_ev_ne_pair x 6 5 a65, b1tx2_ev_ne_pair x 1 5 a15, b1tx2_ev_imp_neg x 1 0,
      b1tx2_ev_imp_neg x 1 6, b1tx2_ev_imp_neg x 3 6, eN0, eN1, eN2, eN3, eN4, eN6, eN8] with μ hμ hP
      n63 n60 n10 n13 n16 n65 n15 i10 i16 i36 q0 q1 q2 q3 q4 q6 q8
    obtain ⟨hμ0, hμ1⟩ := hμ
    set u := b1tx2U x μ with hu
    have iN : ∀ (n : ℝ³), ⟪n, u⟫ = ⟪n, x 6 - x 2⟫ + μ * ⟪n, x 3 - x 6⟫ := fun n => b1tx2_inner x μ n
    have hN0 : ⟪F.N 0, u⟫ < 0 := by rw [iN]; exact q0
    have hN1 : 0 < ⟪F.N 1, u⟫ := by rw [iN]; exact q1
    have hN2 : ⟪F.N 2, u⟫ < 0 := by rw [iN]; exact q2
    have hN3 : 0 < ⟪F.N 3, u⟫ := by rw [iN]; exact q3
    have hN4 : 0 < ⟪F.N 4, u⟫ := by rw [iN]; exact q4
    have hN5 : ⟪F.N 5, u⟫ < 0 := by rw [iN, fN5]; nlinarith
    have hN6 : ⟪F.N 6, u⟫ < 0 := by rw [iN]; exact q6
    have hN7 : ⟪F.N 7, u⟫ = 0 := by rw [iN, fN7, fN7b]; ring
    have hN8 : 0 < ⟪F.N 8, u⟫ := by rw [iN]; exact q8
    have hz50 : ⟪x 0, u⟫ < ⟪x 5, u⟫ := by
      have := b1tx2_z50 hT μ
      rw [inner_sub_left] at this
      nlinarith
    have n35 : ⟪x 5, u⟫ ≠ ⟪x 3, u⟫ := by
      rcases hP with h | ⟨h, _⟩
      · exact h.ne
      · exact h.ne'
    have n03 : ⟪x 0, u⟫ ≠ ⟪x 3, u⟫ := by
      rcases hP with h | ⟨_, _, _, h⟩
      · intro heq; linarith
      · exact h
    have hZ : ⟪x 1, u⟫ < ⟪x 0, u⟫ ∨ ⟪x 1, u⟫ < ⟪x 6, u⟫ ∨ ⟪x 3, u⟫ < ⟪x 6, u⟫ := by
      rcases hZ1 with h | h | h
      · exact Or.inl (i10 h)
      · exact Or.inr (Or.inl (i16 h))
      · exact Or.inr (Or.inr (by
          have := i36 h
          have h' : ⟪x 3, u⟫ < ⟪x 6, u⟫ := this
          exact h'))
    have r0 : b1tx2Rim 0 = 6 := rfl
    have r1 : b1tx2Rim 1 = 3 := rfl
    have r2 : b1tx2Rim 2 = 5 := rfl
    have r3 : b1tx2Rim 3 = 0 := rfl
    have r4 : b1tx2Rim 4 = 1 := rfl
    have a01 : (0 : ZMod 5) + 1 = 1 := rfl
    have c5 : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
    have hinj : Function.Injective fun i : ZMod 5 => ⟪x (b1tx2Rim i), u⟫ := by
      intro i j hij
      simp only at hij
      rcases c5 i with rfl | rfl | rfl | rfl | rfl <;> rcases c5 j with rfl | rfl | rfl | rfl | rfl
      all_goals simp only [r0, r1, r2, r3, r4] at hij
      all_goals first | rfl | (exfalso; linarith) | exact absurd hij n63 | exact absurd hij.symm n63 |
        exact absurd hij n60 | exact absurd hij.symm n60 | exact absurd hij n65 |
        exact absurd hij.symm n65 | exact absurd hij n10 | exact absurd hij.symm n10 |
        exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n16 |
        exact absurd hij.symm n16 | exact absurd hij n15 | exact absurd hij.symm n15 |
        exact absurd hij n35 | exact absurd hij.symm n35 | exact absurd hij n03 |
        exact absurd hij.symm n03
    have hz : UniOrSep (fun i : ZMod 5 => x (b1tx2Rim i)) u := by
      rcases hP with h | ⟨h53, h63, h10, _⟩
      · refine Or.inl (b1tx2_su5w _ ?_ ?_ ?_ ?_ ?_ ?_)
        · exact hz50
        · exact h
        · exact n63
        · exact n16.symm
        · exact n10.symm
        · exact hZ
      · refine Or.inl (b1tx2_su5P5 _ ?_ ?_ ?_ ?_ ?_)
        · exact h53
        · exact hz50
        · exact h63
        · exact h10
        · exact n16.symm
    have hcr : cross u (x (b1tx2Rim (0 + 1)) - x (b1tx2Rim 0)) ≠ 0 := by
      rw [a01, r0, r1]
      exact cross_ne_zero_of_facet_signs F u 1 3 6 3 (by decide) (by decide) (by decide)
        (by decide) (mul_pos hN1 hN3)
    refine faceChordView_of_rimCert_cr (k := 5) (by norm_num) F 7 u b1tx2Rim 0 b1tx2Tn b1tx2Tp
      b1tx2Sp b1tx2_cert hN7 ?_ hcr ?_ hinj hz ?_
    · intro i hi
      rcases c5 i with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact ⟨hN6, hN3⟩
      · exact ⟨hN2, hN3⟩
      · exact ⟨hN0, hN1⟩
      · exact ⟨hN5, hN1⟩
    · intro q hq hqr
      rw [a01, r0, r1]
      fin_cases q <;> first
        | exact absurd hq (by decide)
        | exact absurd rfl (hqr 0)
        | exact absurd rfl (hqr 1)
        | exact ⟨μ, -1, hμ0, hμ1, by norm_num, b1tx2_mid μ⟩
    · rcases lt_or_gt_of_ne hf01 with hf | hf
      · refine ⟨3, by rw [r3]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf50 | exact hf
        · rw [a01, r0, r1, r3]
          refine hfoot 0 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact absurd rfl hne
          · exact hf
          · exact hf50
      · refine ⟨4, by rw [r4]; decide, fun m hm hmT => ?_, ?_⟩
        · fin_cases m <;> first | exact absurd rfl hm | exact absurd hmT (by decide) | exact hf.trans hf50 | exact hf
        · rw [a01, r0, r1, r4]
          refine hfoot 1 (by simp) (fun m hm hne => ?_)
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact hf
          · exact absurd rfl hne
          · exact hf.trans hf50).exists
  exact hfin


/-! ### Dispatch of the X2 leftovers -/

/-- The leftover after both views: a point of `B1TX2Left` where neither the weakened letters of `FC7`
(`B1TX2Let''`) nor the letters of `FC5` hold.  Unfolded, `¬ B1TX2Let''` says: one of the germs
`(1,0) (1,3) (1,6) (6,0) (1,5) (6,5)` vanishes identically (`A = B = 0`), or `e4 = 0` with `B6 = 0` (or
`B6 < 0` and `B30 = 0`), or `f7(x0) = f7(x1)`, or the foot of the far vertex on the chord `36` fails;
`¬ B1TX2FC5Let` says: a `u0` tie of the list `(1,0) (1,3) (1,6) (6,3) (6,0) (2,1) (2,0) (2,3)`, or
`e4 = 0`, or an `f5` tie among `0, 3, 5`, or a foot failure of the gated view, or the `S3` corner. -/
def B1TX2Leftover {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  B1TX2Left F ∧ ¬ B1TX2Let'' F ∧ ¬ B1TX2FC5Let F

/-- Dispatch of `B1TX2Left` (spec 9.5): the ties `d1..d5` and `e4` (`d6`) go to the view `FC7` with
the weakened germ letters (`b1tx2_faceChordView''`, `d3`: no letter at all for `z6 = z3`), `d7` (`f7(x0) =
f7(x1)`, strata S7, S8, S9) and `d8` (foot on `36`) go to the facet-126 views `D` / `C`
(`b1tx2fc5_faceChordView`); what no view closes is `B1TX2Leftover`. -/
theorem b1tx2_left_dispatch (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (hX2 : F.f 3 (x 2) ≤ F.f 3 (x 6)) (hl : B1TX2Left F) :
    FaceChordView F 5 ∨ FaceChordView F 7 ∨ B1TX2Leftover F := by
  by_cases h5 : B1TX2FC5Let F
  · exact Or.inl (b1tx2fc5_faceChordView F hd hs1 hnH hT hX2 h5)
  · by_cases h7 : B1TX2Let'' F
    · exact Or.inr (Or.inl (b1tx2_faceChordView'' F hd hs1 hnH hT hX2 h7))
    · exact Or.inr (Or.inr ⟨hl, h7, h5⟩)

/-- X2 side of `ResB1T`: face chord (on facet 236 or 126) or the codimension-2 leftover. -/
theorem resB1T_x2_dispatch2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResB1T x s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hX : F.f 3 (x 2) ≤ F.f 3 (x 6)) :
    Gen.AnyFaceChord F ∨ B1TX2Leftover F := by
  by_cases hL : B1TX2Let'' F
  · exact Or.inl ⟨_, b1tx2_faceChordView'' F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hX hL⟩
  · by_cases h5 : B1TX2FC5Let F
    · exact Or.inl ⟨_, b1tx2fc5_faceChordView F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hX h5⟩
    · exact Or.inr ⟨b1tx2Left_of_not (fun h => hL (b1tx2Let''_of_Let' hR.2.2.2.2 h)), hL, h5⟩

/-- Both sides of `ResB1T`: face chord, the codimension-2 leftover of the `X2` side, or the `X6`
leftover (`B1TLet''` of SPINE6). -/
theorem resB1T_dispatch2 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hR : ResB1T x s)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Gen.AnyFaceChord F ∨ B1TX2Leftover F ∨ (F.f 3 (x 6) < F.f 3 (x 2) ∧ ¬ B1TLet'' F) := by
  rcases le_or_gt (F.f 3 (x 2)) (F.f 3 (x 6)) with hX | hX
  · rcases resB1T_x2_dispatch2 F hR hd hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases hL : B1TLet'' F
    · exact Or.inl ⟨3, sp6_faceChordView F hd hR.2.1 hR.2.2.2.1 hR.2.2.2.2 hX hL⟩
    · exact Or.inr (Or.inr ⟨hX, hL⟩)

end Minimality.T24.OSpec
