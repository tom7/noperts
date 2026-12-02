module

public import Minimality.Type24OB1U2

/-!
# Type 24 on `OB1`: the `w₄` ties of the U side close on `0536.t7_32_62` (Carbon A101 Thm 1.1)
(nopert229 notes/OB1-ASSEMBLY.md, section OB1U3)

- **Both crowns of the `0536` rim `(z₀, z₆, z₃, z₅)` at `w₄` are refuted with ties allowed.**  The Lemma-M identity
  `s (z₄ - z₃) = (1 - s)(z₃ - z₅) + (s + t - 1)(z₀ - z₅)` (Identity L3, at any view) refutes the weak crown
  `{0, 3} ≥ {6, 5}` at `w₄` when `C164K ≤ 0` unless `z₀ = z₃ = z₅` there (`ob1u3_not_crown03_w4`); the identity
  `D (z₀ - z₅) = s (h₀ - h₄)(z₆ - z₃) + N (z₅ - z₃) + s ⟪kv, w₄⟫` refutes the weak crown `{6, 5} ≥ {0, 3}` always
  (`ob1u3_not_crown65_w4`; the strict-partial version is `ob1u_not_crown65`).
- **Rising germ at `w₄`** (`ob1u3_not_wallE_of_germ4`, generic 4-rim walls at an interior point): with both crowns
  refuted, every adjacent pair distinct at `w₄` or broken at `E₁ = x₆ - x₂` gives `¬ WallE 0536.t7_32_62`
  (`ob1u3_not_wallE_c0536t7_w4`).  So `OB1UTieWW` reduces to `OB1UTieWR`: a *persistent* adjacent tie (tied at `w₄`
  and at `E₁`, so on the whole line of `[E₀, E₁]`) or the codimension-4 point `z₀ = z₃ = z₅` at `w₄` with
  `z₀ = z₄ = z₆` at `v = x₄ - x₃` (`ob1u3_tieWW_of_R`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone
open Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## A rising germ at an interior point of a 4-rim wall -/

/-- An adjacent rim pair `(a, b)` at the germ point `p` towards `E1`: distinct at `p`, or tied at `p` and distinct
at `E1`. -/
def Ob1u3PairGerm (a b p E1 : ℝ³) : Prop :=
  ⟪a, p⟫ ≠ ⟪b, p⟫ ∨ (⟪a, p⟫ = ⟪b, p⟫ ∧ ⟪a, E1⟫ ≠ ⟪b, E1⟫)

private lemma ob1u3_mk_nc {a b c d p : ℝ³} (h : ¬ (max ⟪a, p⟫ ⟪b, p⟫ ≤ min ⟪c, p⟫ ⟪d, p⟫)) :
    ∃ n : ℝ³, 0 < ⟪n, p⟫ ∧ (n = a - c ∨ n = b - c ∨ n = a - d ∨ n = b - d) := by
  by_cases h1 : ⟪c, p⟫ < ⟪a, p⟫
  · exact ⟨a - c, by rw [inner_sub_left]; linarith, Or.inl rfl⟩
  by_cases h2 : ⟪c, p⟫ < ⟪b, p⟫
  · exact ⟨b - c, by rw [inner_sub_left]; linarith, Or.inr (Or.inl rfl)⟩
  by_cases h3 : ⟪d, p⟫ < ⟪a, p⟫
  · exact ⟨a - d, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inl rfl))⟩
  by_cases h4 : ⟪d, p⟫ < ⟪b, p⟫
  · exact ⟨b - d, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  exact absurd (max_le (le_min (not_lt.1 h1) (not_lt.1 h3)) (le_min (not_lt.1 h2) (not_lt.1 h4))) h

private lemma ob1u3_mk_pair {a b p E1 : ℝ³} (h : Ob1u3PairGerm a b p E1) :
    ∃ n : ℝ³, (0 < ⟪n, p⟫ ∨ (⟪n, p⟫ = 0 ∧ 0 < ⟪n, E1⟫)) ∧ (n = a - b ∨ n = b - a) := by
  rcases h with h | ⟨heq, h1⟩
  · rcases lt_or_gt_of_ne h with h' | h'
    · exact ⟨b - a, Or.inl (by rw [inner_sub_left]; linarith), Or.inr rfl⟩
    · exact ⟨a - b, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
  · rcases lt_or_gt_of_ne h1 with h' | h'
    · exact ⟨b - a, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inr rfl⟩
    · exact ⟨a - b, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩, Or.inl rfl⟩

/-- **Rising germ at an interior point of a 4-rim wall** (generalizes Hydrogen HK's `E₀` tie germ): at
`p = (1 - m) E₀ + m E₁` (`0 ≤ m < 1`), if every facet form is positive or vanishes at `p` and is positive at `E₁`,
every adjacent rim pair is distinct at `p` or broken at `E₁`, and neither weak opposite-pair crown holds at `p`,
then `¬ WallE`. -/
theorem ob1u3_not_wallE_of_germ4 {F : S0xFac 9 s0x_S24 x} {c : Cell24}
    {W : CellWall F c} {s : ℝ} (hc4 : c.k = 4) {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) {p : ℝ³}
    (hp : p = (1 - m) • W.E0 + m • W.E1)
    (hfac : ∀ i, 0 < ⟪W.fac i, p⟫ ∨ (⟪W.fac i, p⟫ = 0 ∧ 0 < ⟪W.fac i, W.E1⟫))
    (h01 : Ob1u3PairGerm (x (c.r 0)) (x (c.r 1)) p W.E1) (h12 : Ob1u3PairGerm (x (c.r 1)) (x (c.r 2)) p W.E1)
    (h23 : Ob1u3PairGerm (x (c.r 2)) (x (c.r 3)) p W.E1) (h30 : Ob1u3PairGerm (x (c.r 3)) (x (c.r 0)) p W.E1)
    (hnc02 : ¬ (max ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫ ≤ min ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫))
    (hnc13 : ¬ (max ⟪x (c.r 0), p⟫ ⟪x (c.r 2), p⟫ ≤ min ⟪x (c.r 1), p⟫ ⟪x (c.r 3), p⟫)) :
    ¬ WallE F c W s := by
  rcases c with ⟨k, hk, r, U, inj, cyc⟩
  dsimp only at *
  subst hc4
  subst hp
  obtain ⟨n01, hn01, h01_eq⟩ := ob1u3_mk_pair h01
  obtain ⟨n12, hn12, h12_eq⟩ := ob1u3_mk_pair h12
  obtain ⟨n23, hn23, h23_eq⟩ := ob1u3_mk_pair h23
  obtain ⟨n30, hn30, h30_eq⟩ := ob1u3_mk_pair h30
  obtain ⟨nc02, hnc02_g, hc02_eq⟩ := ob1u3_mk_nc hnc02
  obtain ⟨nc13, hnc13_g, hc13_eq⟩ := ob1u3_mk_nc hnc13
  let g : Fin W.n ⊕ Fin 6 → ℝ³ := Sum.elim W.fac ![n01, n12, n23, n30, nc02, nc13]
  have hgerm : ∀ i, 0 < ⟪g i, (1 - m) • W.E0 + m • W.E1⟫ ∨
      (⟪g i, (1 - m) • W.E0 + m • W.E1⟫ = 0 ∧ 0 < ⟪g i, W.E1⟫) := by
    intro k
    rcases k with i | j
    · exact hfac i
    · fin_cases j
      · exact hn01
      · exact hn12
      · exact hn23
      · exact hn30
      · exact Or.inl hnc02_g
      · exact Or.inl hnc13_g
  obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff g W.E0 W.E1).1 (segLet_of_germ_rise g W.E0 W.E1 hm0 hm1 hgerm)
  set w0 := (1 - l) • W.E0 + l • W.E1
  have hne_of : ∀ {a b n : ℝ³}, 0 < ⟪n, w0⟫ → (n = a - b ∨ n = b - a) → ⟪a, w0⟫ ≠ ⟪b, w0⟫ := by
    intro a b n hn h_eq heq
    rcases h_eq with rfl | rfl <;> rw [inner_sub_left, heq, sub_self] at hn <;> exact lt_irrefl 0 hn
  have h01' := hne_of (hall (Sum.inr 0)) h01_eq
  have h12' := hne_of (hall (Sum.inr 1)) h12_eq
  have h23' := hne_of (hall (Sum.inr 2)) h23_eq
  have h30' := hne_of (hall (Sum.inr 3)) h30_eq
  have hnc02' : ¬ (max ⟪x (r 1), w0⟫ ⟪x (r 3), w0⟫ ≤ min ⟪x (r 0), w0⟫ ⟪x (r 2), w0⟫) := by
    have hpos : 0 < ⟪nc02, w0⟫ := hall (Sum.inr 4)
    intro hle
    rcases hc02_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  have hnc13' : ¬ (max ⟪x (r 0), w0⟫ ⟪x (r 2), w0⟫ ≤ min ⟪x (r 1), w0⟫ ⟪x (r 3), w0⟫) := by
    have hpos : 0 < ⟪nc13, w0⟫ := hall (Sum.inr 5)
    intro hle
    rcases hc13_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (r i)) w0 h01' h12' h23' h30' hnc02' hnc13'
  intro hW
  refine hW.1 i0 L ((segLet_iff _ W.E0 W.E1).2 ⟨l, hl0, hl1, fun i => ?_⟩)
  rcases i with i | j
  · exact hall (Sum.inl i)
  · exact hr j

/-! ## `0536.t7_32_62` at `w₄` -/

/-- The facet forms of `0536.t7_32_62` at `w₄`: `-φ₁, φ₃ > 0`, `φ₄ = 0` rising to `E₁` (U branch, `φ₄(E₀) < 0`). -/
theorem ob1u3_fac_c0536t7_w4 (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ∀ i, 0 < ⟪(wall_cell0536_t7_32_62 F).fac i, a2w4 x F⟫ ∨
      (⟪(wall_cell0536_t7_32_62 F).fac i, a2w4 x F⟫ = 0 ∧ 0 < ⟪(wall_cell0536_t7_32_62 F).fac i, x 6 - x 2⟫) := by
  have hc : 0 < oblX0 x 3 / oblX2 x 3 :=
    div_pos ((M4.type24OfFac F).X0_pos (by decide)) (by linarith)
  have hp := a236Seg_lU F hb3
  have hl4 : 0 < ⟪F.N 4, a236Seg x (lU x)⟫ := by
    rw [hp, real_inner_smul_right]; exact mul_pos hc (a2u_N4 F hb3)
  have hl1 : ⟪F.N 1, a236Seg x (lU x)⟫ ≤ 0 := by
    rw [hp, real_inner_smul_right, a2u_N1 F, mul_zero]
  have hl3 : 0 ≤ ⟪F.N 3, a236Seg x (lU x)⟫ := by
    rw [hp, real_inner_smul_right]; exact (mul_pos hc hN3).le
  set l := lU x
  have h41 := a236_N4_E1 F
  have h30 := a236_N3_E0 F
  have h10 : ⟪F.N 1, x 3 - x 2⟫ < 0 := by
    have := neg_N1_E0_pos F hb3; rw [inner_neg_left] at this; linarith
  rw [inner_a236Seg] at hl4 hl1 hl3
  set m := faceV3L4 F with hm
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  have hm0 : 0 < m := div_pos_of_neg_of_neg h4 hd
  have h4w : (1 - m) * ⟪F.N 4, x 3 - x 2⟫ + m * ⟪F.N 4, x 6 - x 2⟫ = 0 := by
    have hne : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ ≠ 0 := hd.ne
    rw [hm, faceV3L4]; field_simp; ring
  have hml : m < l := by nlinarith
  have hl0 : 0 < l := hm0.trans hml
  have e1 : l * ((1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫) =
      (l - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ((1 - l) * ⟪F.N 1, x 3 - x 2⟫ + l * ⟪F.N 1, x 6 - x 2⟫) := by ring
  have e3 : l * ((1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫) =
      (l - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ((1 - l) * ⟪F.N 3, x 3 - x 2⟫ + l * ⟪F.N 3, x 6 - x 2⟫) := by ring
  have h1w : (1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫ < 0 := by
    have : l * ((1 - m) * ⟪F.N 1, x 3 - x 2⟫ + m * ⟪F.N 1, x 6 - x 2⟫) < 0 := by
      rw [e1]; nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hml) h10, mul_nonpos_of_nonneg_of_nonpos hm0.le hl1]
    by_contra hc; push Not at hc; nlinarith [mul_nonneg hl0.le hc]
  have h3w : 0 < (1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫ := by
    have : 0 < l * ((1 - m) * ⟪F.N 3, x 3 - x 2⟫ + m * ⟪F.N 3, x 6 - x 2⟫) := by
      rw [e3]; nlinarith [mul_pos (sub_pos.2 hml) h30, mul_nonneg hm0.le hl3]
    by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos hl0.le hc]
  intro i
  dsimp only [wall_cell0536_t7_32_62, cellWallOf]
  fin_cases i
  · left; change 0 < ⟪-F.N 1, a236Seg x m⟫; rw [inner_neg_left, inner_a236Seg]; linarith
  · left; change 0 < ⟪F.N 3, a236Seg x m⟫; rw [inner_a236Seg]; exact h3w
  · right; change ⟪F.N 4, a236Seg x m⟫ = 0 ∧ 0 < ⟪F.N 4, x 6 - x 2⟫
    rw [inner_a236Seg]; exact ⟨h4w, h41⟩

/-- `0 ≤ faceV3L4 < 1` on `φ₄(E₀) < 0`. -/
theorem ob1u3_faceV3L4_mem (F : S0xFac 9 s0x_S24 x) (h4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    0 ≤ faceV3L4 F ∧ faceV3L4 F < 1 := by
  have h41 := a236_N4_E1 F
  have hd : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, x 6 - x 2⟫ < 0 := by linarith
  exact ⟨(div_pos_of_neg_of_neg h4 hd).le, (div_lt_one_of_neg hd).2 (by linarith)⟩

/-- **Identity L3 (Carbon A101 Lemma 1.0) at any view `w`:** with `x₃ - x₀ = s (x₄ - x₀) + t (x₅ - x₀)`,
`(1 - s)(z₃ - z₅) + (s + t - 1)(z₀ - z₅) = s (z₄ - z₃)`. -/
theorem ob1u3_identityL3 {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (w : ℝ³) :
    (1 - s) * (⟪x 3, w⟫ - ⟪x 5, w⟫) + (s + t - 1) * (⟪x 0, w⟫ - ⟪x 5, w⟫) = s * (⟪x 4, w⟫ - ⟪x 3, w⟫) := by
  have hid : s • (x 4 - x 3) = (1 - s) • (x 3 - x 5) + (s + t - 1) • (x 0 - x 5) := by
    have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
    rw [this]; module
  have hz := congrArg (fun y => ⟪y, w⟫) hid
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at hz
  linarith

/-- `C164K = κ (z₄ - z₃)(w₄)` with `κ > 0`. -/
theorem ob1u3_K_eq (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ∃ κ : ℝ, 0 < κ ∧ C164K x = κ * (⟪x 4, a2w4 x F⟫ - ⟪x 3, a2w4 x F⟫) := by
  obtain ⟨κ, hκ, hk⟩ := ob1u_kv_eq_smul_w4 F hC hf4
  refine ⟨κ, hκ, ?_⟩
  rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left]

/-- **The weak crown `{0, 3} ≥ {6, 5}` at `w₄` fails** when `C164K ≤ 0`, unless `z₀ = z₃ = z₅` at `w₄`
(Identity L3; `s < 1` is `P2b`). -/
theorem ob1u3_not_crown03_w4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hK : C164K x ≤ 0)
    (hT : ¬ (⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫)) :
    ¬ (max ⟪x 6, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫ ≤ min ⟪x 0, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫) := by
  intro hc
  obtain ⟨s, t, hs, hs1, _, hst, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ob1u3_K_eq F hC hf4
  have L3 := ob1u3_identityL3 hdec (a2w4 x F)
  have h50 : ⟪x 5, a2w4 x F⟫ ≤ ⟪x 0, a2w4 x F⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_left _ _))
  have h53 : ⟪x 5, a2w4 x F⟫ ≤ ⟪x 3, a2w4 x F⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_right _ _))
  have hd : ⟪x 4, a2w4 x F⟫ - ⟪x 3, a2w4 x F⟫ ≤ 0 := by
    by_contra h; push Not at h; nlinarith [mul_pos hκ h]
  have p1 := mul_nonneg (sub_pos.mpr hs1).le (sub_nonneg.mpr h53)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ s + t - 1) (sub_nonneg.mpr h50)
  have p3 := mul_nonpos_of_nonneg_of_nonpos hs.le hd
  have e1 : (1 - s) * (⟪x 3, a2w4 x F⟫ - ⟪x 5, a2w4 x F⟫) = 0 := by linarith
  have e2 : (s + t - 1) * (⟪x 0, a2w4 x F⟫ - ⟪x 5, a2w4 x F⟫) = 0 := by linarith
  refine hT ⟨?_, ?_⟩
  · have := (mul_eq_zero.mp e1).resolve_left (by linarith); linarith
  · have := (mul_eq_zero.mp e2).resolve_left (by linarith); linarith

/-- **The weak crown `{6, 5} ≥ {0, 3}` at `w₄` never holds** on a U side with the end shape and `φ₄(E₀) < 0`
(identity `D (x₀ - x₅) = s (h₀ - h₄)(x₆ - x₃) + N (x₅ - x₃) + s kv`). -/
theorem ob1u3_not_crown65_w4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hN3 : 0 < ⟪F.N 3, a2u x⟫) :
    ¬ (max ⟪x 0, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ≤ min ⟪x 6, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫) := by
  intro hc
  have h05 : ⟪x 0, a2w4 x F⟫ ≤ ⟪x 5, a2w4 x F⟫ := le_trans (le_max_left _ _) (hc.trans (min_le_right _ _))
  have h36 : ⟪x 3, a2w4 x F⟫ ≤ ⟪x 6, a2w4 x F⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_left _ _))
  have h35 : ⟪x 3, a2w4 x F⟫ ≤ ⟪x 5, a2w4 x F⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_right _ _))
  have T := type24OfFac F
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ob1u_kv_eq_smul_w4 F hC hf4
  have hh0 : 0 < h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
  have hh4 : 0 < h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
  have hh5 : 0 < h236 x 5 := h236_pos_of_fac F (v := 5) (by decide)
  have h40 : h236 x 4 < h236 x 0 := h236_lt_of_phi3u F hN3
  have hD : t * h236 x 5 = (t + s - 1) * h236 x 0 - s * h236 x 4 := by
    have e := Minimality.T24.OSpec.dw_aff F hdec 7
    rw [ob1u_f7_eq F 3, ob1u_f7_eq F 0, ob1u_f7_eq F 4, ob1u_f7_eq F 5, (h236_vals T).2.2.2.2] at e
    have hf1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
    have : F.f 7 (x 1) * (t * h236 x 5 - ((t + s - 1) * h236 x 0 - s * h236 x 4)) = 0 := by
      linear_combination -e
    linarith [(mul_eq_zero.mp this).resolve_left hf1.ne]
  have hid : ((t + s - 1) * h236 x 0 - s * h236 x 4) • (x 0 - x 5) -
      (s * (h236 x 0 - h236 x 4)) • (x 6 - x 3) - ((1 - s) * h236 x 0 + s * h236 x 4) • (x 5 - x 3) -
      s • ob1uKv x = 0 := by
    have h3 : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
    rw [h3, ob1uKv]; module
  have hz := congrArg (fun y => ⟪y, a2w4 x F⟫) hid
  simp only [inner_sub_left, real_inner_smul_left, inner_zero_left] at hz
  have hkw : 0 < ⟪ob1uKv x, a2w4 x F⟫ := by
    have hkv0 : ob1uKv x ≠ 0 := by
      intro h0'
      have h2 : ⟪F.N 3, ob1uKv x⟫ = 0 := by rw [h0', inner_zero_right]
      rw [ob1uKv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 3 (x 4) (x 6),
        ← F.hN 3 (x 0) (x 6), F.zero 3 0 (by decide), F.zero 3 4 (by decide)] at h2
      have b := F.neg 3 6 (by decide)
      nlinarith
    have hw0 : a2w4 x F ≠ 0 := by intro h; exact hkv0 (by rw [hk, h, smul_zero])
    rw [hk, real_inner_smul_left]
    exact mul_pos hκ (real_inner_self_pos.mpr hw0)
  have p1 := mul_nonpos_of_nonneg_of_nonpos
    (by rw [← hD]; exact (mul_pos ht hh5).le : (0 : ℝ) ≤ (t + s - 1) * h236 x 0 - s * h236 x 4)
    (sub_nonpos.mpr h05)
  have p2 := mul_nonneg (mul_pos hs (sub_pos.mpr h40)).le (sub_nonneg.mpr h36)
  have p3 := mul_nonneg (by nlinarith : (0 : ℝ) ≤ (1 - s) * h236 x 0 + s * h236 x 4) (sub_nonneg.mpr h35)
  have p4 := mul_pos hs hkw
  linarith

/-- **Carbon A101 Thm 1.1 (`0536.t7_32_62` at a `w₄` tie, rising towards `E₁`):** on a U residue side with the end
shape, `φ₄(E₀) < 0`, `C164K ≤ 0` and not `z₀ = z₃ = z₅` at `w₄`, if every adjacent pair of the rim `(0, 6, 3, 5)` is
distinct at `w₄` or broken at `E₁ = x₆ - x₂`, then `0536.t7_32_62` certifies. -/
theorem ob1u3_not_wallE_c0536t7_w4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hu : OB1URes x F)
    (hP : C164EndShape x) (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hK : C164K x ≤ 0)
    (hT : ¬ (⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫))
    (h06 : Ob1u3PairGerm (x 0) (x 6) (a2w4 x F) (x 6 - x 2))
    (h63 : Ob1u3PairGerm (x 6) (x 3) (a2w4 x F) (x 6 - x 2))
    (h35 : Ob1u3PairGerm (x 3) (x 5) (a2w4 x F) (x 6 - x 2))
    (h50 : Ob1u3PairGerm (x 5) (x 0) (a2w4 x F) (x 6 - x 2)) :
    ¬ WallE_cell0536_t7_32_62 x F := by
  obtain ⟨hm0, hm1⟩ := ob1u3_faceV3L4_mem F hf4
  exact ob1u3_not_wallE_of_germ4 (W := wall_cell0536_t7_32_62 F) rfl hm0 hm1 rfl
    (ob1u3_fac_c0536t7_w4 F hu.1 hu.2.1 hf4) h06 h63 h35 h50
    (ob1u3_not_crown03_w4 F hC hP hf4 hK hT) (ob1u3_not_crown65_w4 F hC hP hf4 hu.2.1)

/-! ## `OB1UTieWW` up to persistent ties -/

/-- A *persistent* adjacent tie of the rim `(0, 6, 3, 5)`: tied at `w₄` and at `E₁ = x₆ - x₂` (so on the whole line
of `[E₀, E₁]`; codimension 2). -/
def Ob1u3PersistTie (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (⟪x 0, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∧ ⟪x 0, x 6 - x 2⟫ = ⟪x 6, x 6 - x 2⟫) ∨
  (⟪x 6, a2w4 x F⟫ = ⟪x 3, a2w4 x F⟫ ∧ ⟪x 6, x 6 - x 2⟫ = ⟪x 3, x 6 - x 2⟫) ∨
  (⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 3, x 6 - x 2⟫ = ⟪x 5, x 6 - x 2⟫) ∨
  (⟪x 5, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∧ ⟪x 5, x 6 - x 2⟫ = ⟪x 0, x 6 - x 2⟫)

/-- The codimension-4 point of the `w₄` ties: `z₀ = z₃ = z₅` at `w₄` (then `C164K = 0`, `w₄ ∥` the normal of `0345`)
and `z₀ = z₄ = z₆` at `v = x₄ - x₃`. -/
def Ob1u3TriplePt (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧
    ⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ ∧ ⟪x 4, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫

/-- **[OPEN] What is left of `OB1UTieWW`:** a persistent tie or the triple point (no sampled instance). -/
def OB1UTieWR : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → ⟪F.N 4, x 3 - x 2⟫ < 0 → C164K x ≤ 0 → (Ob1u3PersistTie x F ∨ Ob1u3TriplePt x F) →
    ¬ C164Crown06 x ∨ OB1CloseWallsX x F

private lemma ob1u3_pairGerm_of {a b p E1 : ℝ³} (h : ¬ (⟪a, p⟫ = ⟪b, p⟫ ∧ ⟪a, E1⟫ = ⟪b, E1⟫)) :
    Ob1u3PairGerm a b p E1 := by
  by_cases h1 : ⟪a, p⟫ = ⟪b, p⟫
  · exact Or.inr ⟨h1, fun h2 => h ⟨h1, h2⟩⟩
  · exact Or.inl h1

/-- **`OB1UTieWW` from `OB1UTieWR`** (Carbon A101 Thm 1.1 + the `K = 0` correction): off the persistent ties and the
triple point, `0536.t7_32_62` certifies at the `w₄` germ, or `Crown_06` fails at `v`. -/
theorem ob1u3_tieWW_of_R (hR : OB1UTieWR) : OB1UTieWW := by
  intro x F hC hO hA hu hE hf4 _ hK
  by_cases hPT : Ob1u3PersistTie x F
  · exact hR x F hC hO hA hu hE hf4 hK (Or.inl hPT)
  by_cases hT : ⟪x 3, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫ ∧ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫
  · by_cases hc : C164Crown06 x
    · -- `K = 0` from Identity L3, then `C164K_identity` forces `z₀ = z₄ = z₆` at `v`
      obtain ⟨s, t, hs, _, _, _, hdec⟩ := ob1u_decomp F hE
      obtain ⟨κ, hκ, hk⟩ := ob1u3_K_eq F hC hf4
      have L3 := ob1u3_identityL3 hdec (a2w4 x F)
      have hs43 : s * (⟪x 4, a2w4 x F⟫ - ⟪x 3, a2w4 x F⟫) = 0 := by rw [← L3, hT.1, hT.2]; ring
      have h43 : ⟪x 4, a2w4 x F⟫ - ⟪x 3, a2w4 x F⟫ = 0 := (mul_eq_zero.mp hs43).resolve_left hs.ne'
      have hK0 : C164K x = 0 := by rw [hk, h43, mul_zero]
      have hid := C164K_identity x
      have hh4 : 0 < h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
      have h40 : h236 x 4 < h236 x 0 := h236_lt_of_phi3u F hu.2.1
      have c0 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 0, x 4 - x 3⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_left _ _))
      have c6 : ⟪x 4, x 4 - x 3⟫ ≤ ⟪x 6, x 4 - x 3⟫ := le_trans (le_max_right _ _) (hc.trans (min_le_right _ _))
      have q1 := mul_nonpos_of_nonneg_of_nonpos hh4.le (sub_nonpos.mpr c0)
      have q2 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr h40).le (sub_nonpos.mpr c6)
      have e1 : h236 x 4 * (⟪x 4, x 4 - x 3⟫ - ⟪x 0, x 4 - x 3⟫) = 0 := by linarith
      have e2 : (h236 x 0 - h236 x 4) * (⟪x 4, x 4 - x 3⟫ - ⟪x 6, x 4 - x 3⟫) = 0 := by linarith
      have z0 := (mul_eq_zero.mp e1).resolve_left hh4.ne'
      have z6 := (mul_eq_zero.mp e2).resolve_left (sub_pos.mpr h40).ne'
      exact hR x F hC hO hA hu hE hf4 hK (Or.inr ⟨hT.1, hT.2, by linarith, by linarith⟩)
    · exact Or.inl hc
  · simp only [Ob1u3PersistTie, not_or] at hPT
    obtain ⟨p06, p63, p35, p50⟩ := hPT
    exact Or.inr (Or.inr (ob1u3_not_wallE_c0536t7_w4 F hC hu hE hf4 hK hT (ob1u3_pairGerm_of p06)
      (ob1u3_pairGerm_of p63) (ob1u3_pairGerm_of p35) (ob1u3_pairGerm_of p50)))

/-! ## `P.t5_21_61` endpoint identities (Carbon A101 Thm 2.1, checked) -/

/-- `c₅ ⟪N₃, w_{P5,L}⟫ = (1 - a₅)(-f₃(x₂))` with `w_{P5,L} = ω₅ e₂ + e₆` (the `025` cut of `P.t5_21_61`). -/
theorem ob1u3_P5L_N3 (F : S0xFac 9 s0x_S24 x) :
    oblX6 x 5 * ⟪F.N 3, omega5 x • (x 2 - x 1) + (x 6 - x 1)⟫ = (1 - oblX0 x 5) * (-F.f 3 (x 2)) := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hw : oblX6 x 5 * omega5 x = oblX0 x 5 + oblX2 x 5 - 1 := by unfold omega5; field_simp
  rw [inner_add_right, real_inner_smul_right, ← F.hN 3 (x 2) (x 1), ← F.hN 3 (x 6) (x 1)]
  have e := fac_eval F 3 5
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e
  linear_combination (F.f 3 (x 2) - F.f 3 (x 1)) * hw - e

/-- `b₄ ⟪N₃, w_{P5,R}⟫ = (1 - a₄)(-f₃(x₆))` with `w_{P5,R} = e₂ + ω₄ e₆` (the `046` cut of `P.t5_21_61`). -/
theorem ob1u3_P5R_N3 (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 3, (x 2 - x 1) + omega4 x • (x 6 - x 1)⟫ = (1 - oblX0 x 4) * (-F.f 3 (x 6)) := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hw : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  rw [inner_add_right, real_inner_smul_right, ← F.hN 3 (x 2) (x 1), ← F.hN 3 (x 6) (x 1)]
  have e := fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e
  linear_combination (F.f 3 (x 6) - F.f 3 (x 1)) * hw - e

/-- `b₄ ⟪N₈, w_{P5,R}⟫ = a₄ (-f₈(x₀)) > 0` (facet `346` at the `046` cut; unconditional). -/
theorem ob1u3_P5R_N8 (F : S0xFac 9 s0x_S24 x) :
    oblX2 x 4 * ⟪F.N 8, (x 2 - x 1) + omega4 x • (x 6 - x 1)⟫ = oblX0 x 4 * (-F.f 8 (x 0)) := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hw : oblX2 x 4 * omega4 x = oblX0 x 4 + oblX6 x 4 - 1 := by unfold omega4; field_simp
  rw [inner_add_right, real_inner_smul_right, ← F.hN 8 (x 2) (x 1), ← F.hN 8 (x 6) (x 1)]
  have e := fac_eval F 8 4
  rw [F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at e
  rw [F.zero 8 6 (by decide)]
  linear_combination (0 - F.f 8 (x 1)) * hw - e

theorem ob1u3_P5R_N8_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, (x 2 - x 1) + omega4 x • (x 6 - x 1)⟫ := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have ha4 : 0 < oblX0 x 4 := T.X0_pos (v := 4) (by decide)
  have h := ob1u3_P5R_N8 F
  have hf : 0 < -F.f 8 (x 0) := neg_pos.mpr (F.neg 8 0 (by decide))
  by_contra hc; push Not at hc; nlinarith [mul_pos ha4 hf, mul_nonpos_of_nonneg_of_nonpos hb4.le hc]

/-! ## `OB1UMinusW`: the shape split (Carbon A101 Sec 2.1: `P2b` is redundant) -/

/-- The converse of `negN2_pos_of_P2b`: `-φ₂(x₄ - x₃) > 0` gives the coordinate `P2b` sign. -/
theorem ob1u3_P2b_of_negN2 (F : S0xFac 9 s0x_S24 x) (h : 0 < ⟪-F.N 2, x 4 - x 3⟫) :
    (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3) := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e52 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e52
  have heq5 := T.eq5
  have h61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
    have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
      linear_combination -e52 + F.f 2 (x 1) * heq5
    exact mul_left_cancel₀ hc5.ne' hmul
  have e42 := fac_eval F 2 4
  have e32 := fac_eval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e42 e32
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  rw [inner_neg_left, ← F.hN 2 (x 4) (x 3)] at h
  have heq : F.f 2 (x 4) - F.f 2 (x 3) =
      (omega5 x * (oblX6 x 4 - oblX6 x 3) - (oblX0 x 4 - oblX0 x 3) - (oblX2 x 4 - oblX2 x 3)) * F.f 2 (x 1) := by
    linear_combination e42 - e32 + (oblX6 x 4 - oblX6 x 3) * h61
  by_contra hc; push Not at hc
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith :
    omega5 x * (oblX6 x 4 - oblX6 x 3) - (oblX0 x 4 - oblX0 x 3) - (oblX2 x 4 - oblX2 x 3) ≤ 0) hf1.le]

/-- **Shape split (A101 Sec 2.1):** off the `c0164` end shape, `c₃ ≥ c₄` (branch B1) or `c₃ < c₄` with `a₃ ≥ a₄`
(branch B2): `c₃ < c₄` already gives `P2b` (`c0164_shared_f2_pos`), so `P2b` never fails alone. -/
theorem ob1u3_offShape_split (F : S0xFac 9 s0x_S24 x) (h : ¬ C164EndShape x) :
    oblX6 x 4 ≤ oblX6 x 3 ∨ (oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 4 ≤ oblX0 x 3) := by
  by_cases hc : oblX6 x 3 < oblX6 x 4
  · right
    refine ⟨hc, ?_⟩
    by_contra ha; push Not at ha
    obtain ⟨s, t, _, ht, _, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
    exact h ⟨hc, ha, ob1u3_P2b_of_negN2 F (c0164_shared_f2_pos F ht hdec hc)⟩
  · exact Or.inl (not_lt.mp hc)

/-- **[OPEN] Branch B1 of `OB1UMinusW`** (`c₃ ≥ c₄`). -/
def OB1UMinusB1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    oblX6 x 4 ≤ oblX6 x 3 → OB1CloseWallsX x F

/-- **[OPEN] Branch B2 of `OB1UMinusW`** (`c₃ < c₄`, `a₃ ≥ a₄`; `P2b`, `s < 1` hold there). -/
def OB1UMinusB2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    oblX6 x 3 < oblX6 x 4 → oblX0 x 4 ≤ oblX0 x 3 → OB1CloseWallsX x F

theorem ob1u3_minusW_of_B (h1 : OB1UMinusB1) (h2 : OB1UMinusB2) : OB1UMinusW := by
  intro x F hC hO hA hu hE
  rcases ob1u3_offShape_split F hE with h | ⟨hc, ha⟩
  · exact h1 x F hC hO hA hu h
  · exact h2 x F hC hO hA hu hc ha

/-! ## The chain with the remaining open U Props -/

/-- **The chain:** `OB1UF4R → OB1UTieWR → OB1UMinusB1 → OB1UMinusB2 → OB1UCross → OB1EEOpenEmpty → OB1VEClose →
OpenOB1` (`OB1UTieWW` is discharged up to `OB1UTieWR`, `OB1UMinusW` split by shape). -/
theorem openOB1_of_partsAll2 (hR : OB1UF4R) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hX : OB1UCross) (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsR hR (ob1u3_tieWW_of_R hW) (ob1u3_minusW_of_B hM1 hM2) hX hEE hVE

/-- The same chain with the E/E split (`OB1EEKey`, `OB1EEKeyGerm`). -/
theorem openOB1_of_partsAll2' (hR : OB1UF4R) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hX : OB1UCross) (hK : OB1EEKey) (hG : OB1EEKeyGerm) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsAll2 hR hW hM1 hM2 hX (ob1EEOpenEmpty_of_key hK hG) hVE

/-! ## `OB1UF4R`: on `φ₄(E₀) > 0` without ties at `E₀` only two crowns remain -/

/-- All adjacent pairs of the two `E₀` rims `(0, 6, 3, 5)` and `(0, 5, 2, 6)` are distinct at `E₀ = x₃ - x₂`. -/
def Ob1u3E0Dist (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫ ∧
    ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 0, x 3 - x 2⟫ ∧
    ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫ ∧ ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫

/-- The two `E₀` crowns: `{5, 6}` strictly below or strictly above all of `{0, 2, 3}` at `E₀`. -/
def Ob1u3E0Crown (x : Fin 7 → ℝ³) : Prop :=
  (⟪x 5, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ < ⟪x 2, x 3 - x 2⟫ ∧
      ⟪x 5, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫ ∧ ⟪x 6, x 3 - x 2⟫ < ⟪x 0, x 3 - x 2⟫ ∧
      ⟪x 6, x 3 - x 2⟫ < ⟪x 2, x 3 - x 2⟫ ∧ ⟪x 6, x 3 - x 2⟫ < ⟪x 3, x 3 - x 2⟫) ∨
  (⟪x 0, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 2, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∧
      ⟪x 3, x 3 - x 2⟫ < ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧
      ⟪x 2, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 3, x 3 - x 2⟫ < ⟪x 6, x 3 - x 2⟫)

/-- **The two-crown step:** a U residue side with `φ₄(E₀) > 0` and no adjacent tie of the two `E₀` rims has
`{5, 6}` below or above all of `{0, 2, 3}` at `E₀` (the mixed crown pairs contradict on the pair `(0, 5)`). -/
theorem ob1u3_E0crown_of_res (F : S0xFac 9 s0x_S24 x) (hu : OB1URes x F) (h4 : 0 < ⟪F.N 4, x 3 - x 2⟫)
    (hD : Ob1u3E0Dist x) : Ob1u3E0Crown x := by
  obtain ⟨_, h1, h2⟩ := hu.2.2.1
  obtain ⟨d06, d63, d35, d50, d52, d26⟩ := hD
  have r1 : ¬ CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ ⟪x 3, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ :=
    fun h => h1 ⟨h4.le, h⟩
  have r2 : ¬ CpDepthOK ⟪x 0, x 3 - x 2⟫ ⟪x 5, x 3 - x 2⟫ ⟪x 2, x 3 - x 2⟫ ⟪x 6, x 3 - x 2⟫ :=
    fun h => h2 ⟨ob1u2_negN2_E0_pos F, h4, h⟩
  set z0 := ⟪x 0, x 3 - x 2⟫
  set z2 := ⟪x 2, x 3 - x 2⟫
  set z3 := ⟪x 3, x 3 - x 2⟫
  set z5 := ⟪x 5, x 3 - x 2⟫
  set z6 := ⟪x 6, x 3 - x 2⟫
  have c1 : (z0 < z6 ∧ z3 < z6 ∧ z3 < z5 ∧ z0 < z5) ∨ (z6 < z0 ∧ z6 < z3 ∧ z5 < z3 ∧ z5 < z0) := by
    by_contra hc
    exact r1 ⟨d06.symm, d63.symm, d35.symm, d50.symm, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  have c2 : (z0 < z5 ∧ z2 < z5 ∧ z2 < z6 ∧ z0 < z6) ∨ (z5 < z0 ∧ z5 < z2 ∧ z6 < z2 ∧ z6 < z0) := by
    by_contra hc
    exact r2 ⟨d50, d52.symm, d26.symm, d06, fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
  rcases c1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> rcases c2 with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · exact Or.inr ⟨a4, b2, a3, a1, b3, a2⟩
  · exact absurd (a4.trans b1) (lt_irrefl _)
  · exact absurd (a4.trans b1) (lt_irrefl _)
  · exact Or.inl ⟨a4, b2, a3, a1, b3, a2⟩

/-- **[OPEN] The two `E₀` crowns on `φ₄(E₀) > 0`** (gates-level candidate: 0 occurrences on about 57000 kept
`φ₄(E₀) ≥ 0` gate samples without any residue letter, nopert229 notes OB1U3). -/
def OB1UF4Crown : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → 0 < ⟪F.N 4, x 3 - x 2⟫ → Ob1u3E0Crown x → ¬ C164Crown06 x ∨ OB1CloseWallsX x F

/-- **[OPEN] `E₀` ties off the HK configuration, and the boundary `φ₄(E₀) = 0`.**  The conclusion allows the sym24 twin
(the `(0,6)` persistent tie closes only there: nopert229 notes RISK-OFFOB1-1201, P06 CHECK). -/
def OB1UF4TieX : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → 0 ≤ ⟪F.N 4, x 3 - x 2⟫ → ¬ F4TieHK x F →
    (⟪F.N 4, x 3 - x 2⟫ = 0 ∨ ¬ Ob1u3E0Dist x) →
    ¬ C164Crown06 x ∨ OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F)

theorem ob1u3_F4R_of (hC : OB1UF4Crown) (hT : OB1UF4TieX) : OB1UF4R := by
  intro x F hCb hO hA hu hE hf4 hk
  by_cases h0 : ⟪F.N 4, x 3 - x 2⟫ = 0
  · exact hT x F hCb hO hA hu hE hf4 hk (Or.inl h0)
  by_cases hD : Ob1u3E0Dist x
  · exact (hC x F hCb hO hA hu hE (lt_of_le_of_ne hf4 (Ne.symm h0)) (ob1u3_E0crown_of_res F hu
      (lt_of_le_of_ne hf4 (Ne.symm h0)) hD)).imp_right Or.inl
  · exact hT x F hCb hO hA hu hE hf4 hk (Or.inr hD)

/-- **The chain with the `φ₄(E₀) ≥ 0` split:** `OB1UF4Crown → OB1UF4TieX → OB1UTieWR → OB1UMinusB1 → OB1UMinusB2 →
OB1UCross → OB1EEOpenEmpty → OB1VEClose → OpenOB1`. -/
theorem openOB1_of_partsAll3 (hC : OB1UF4Crown) (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1)
    (hM2 : OB1UMinusB2) (hX : OB1UCross) (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsAll2 (ob1u3_F4R_of hC hT) hW hM1 hM2 hX hEE hVE

end Minimality.T24.Cell
