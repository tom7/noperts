module

public import MathlibSubset
public import Minimality.Type24OffOB1B1TX2b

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

private theorem b1tx2fc5_inner (x : Fin 7 → ℝ³) (lam : ℝ) (w : ℝ³) :
    ⟪w, b1tx2fc5U x lam⟫ = ⟪w, x 6 - x 2⟫ + lam * ⟪w, x 1 - x 6⟫ := by
  unfold b1tx2fc5U; rw [inner_add_right, real_inner_smul_right]

theorem b1tx2fc5_inner' (x : Fin 7 → ℝ³) (σ μ : ℝ) (w : ℝ³) :
    ⟪w, b1tx2fc5U x (σ * μ)⟫ = ⟪w, x 6 - x 2⟫ + μ * (σ * ⟪w, x 1 - x 6⟫) := by
  rw [b1tx2fc5_inner]; ring

/-- `N5` is perpendicular to `x6 - x2` and `x1 - x6` (facet `126`). -/
private theorem b1tx2fc5_N5 (F : S0xFac 9 s0x_S24 x) :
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
private theorem b1tx2fc5_coef (F : S0xFac 9 s0x_S24 x) :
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

/-- Foot of the far vertex `w` off the chord `[6, 1]` (view C). -/
def b1tx2fc5FootC {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (w : Fin 7) : Prop :=
  ⟪F.N 5, cross (x 1 - x 6) (x w - x 6)⟫ ≠ 0 ∨ ⟪x w - x 6, x 1 - x 6⟫ < 0 ∨
    ⟪x w - x 1, x 6 - x 1⟫ < 0

def b1tx2fc5RimC : ZMod 5 → Fin 7 := ![6, 1, 0, 5, 3]
def b1tx2fc5TnC : ZMod 5 → Fin 9 := ![1, 0, 2, 6, 7]
def b1tx2fc5TpC : ZMod 5 → Fin 9 := ![1, 1, 3, 3, 8]
def b1tx2fc5SpC : ZMod 5 → Fin 9 := ![4, 5, 1, 2, 6]

set_option synthInstance.maxSize 1024 in
theorem b1tx2fc5_certC : Minimality.T24.Mer.RimCert 5 b1tx2fc5RimC 0 b1tx2fc5TnC b1tx2fc5TpC
    b1tx2fc5SpC := by decide

/-! ### Section 8.4: weakened tie letters, the slide `z63`, the `e4` tie -/

/-! ### Dispatch of the X2 leftovers -/

end Minimality.T24.OSpec
