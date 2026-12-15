module

public import Minimality.Type24SAT.Geo.Top
public import Minimality.EdgeViewLink

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Minimality.X1ExtremeNoRim

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.H24.SAT Minimality.T24.SAT

/-- Every vector `v : ℝ³` decomposes in the basis `{x 0 - x 1, x 2 - x 1, x 6 - x 1}`
of edges incident to `x 1`, with coefficients determined by `F.N 5`, `F.N 1`, `F.N 0`. -/
theorem x1_basis_decomp {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : ℝ³) :
    ∃ a b c : ℝ,
      v = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) ∧
      ⟪F.N 5, v⟫ = a * ⟪F.N 5, x 0 - x 1⟫ ∧
      ⟪F.N 1, v⟫ = b * ⟪F.N 1, x 2 - x 1⟫ ∧
      ⟪F.N 0, v⟫ = c * ⟪F.N 0, x 6 - x 1⟫ := by
  have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have n52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
  have n56 : ⟪F.N 5, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_zero]
  have n12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have n10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero]
  have n16 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero]
  have n06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have n00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
  have n02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
  let a : ℝ := ⟪F.N 5, v⟫ / ⟪F.N 5, x 0 - x 1⟫
  let b : ℝ := ⟪F.N 1, v⟫ / ⟪F.N 1, x 2 - x 1⟫
  let c : ℝ := ⟪F.N 0, v⟫ / ⟪F.N 0, x 6 - x 1⟫
  let r : ℝ³ := v - (a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1))
  have hr5 : ⟪F.N 5, r⟫ = 0 := by
    simp only [r]
    rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, n52, n56, mul_zero, add_zero]
    have hne : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := n50.ne
    simp only [a]; field_simp; ring
  have hr1 : ⟪F.N 1, r⟫ = 0 := by
    simp only [r]
    rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, n10, n16, mul_zero, zero_add, mul_zero, add_zero]
    have hne : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := n12.ne
    simp only [b]; field_simp; ring
  have hr0 : ⟪F.N 0, r⟫ = 0 := by
    simp only [r]
    rw [inner_sub_right, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, n00, n02, mul_zero, zero_add, mul_zero, zero_add]
    have hne : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := n06.ne
    simp only [c]; field_simp; ring
  let u : Fin 3 → ℝ³ := ![F.N 5, F.N 1, F.N 0]
  have hli : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hsum : f 0 • F.N 5 + f 1 • F.N 1 + f 2 • F.N 0 = 0 := by
      simpa [u, Fin.sum_univ_three, add_assoc] using hf
    fin_cases i
    · have h := congrArg (fun z => ⟪z, x 0 - x 1⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, n10, n00, mul_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right n50.ne
    · have h := congrArg (fun z => ⟪z, x 2 - x 1⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, n52, n02, mul_zero, zero_add, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right n12.ne
    · have h := congrArg (fun z => ⟪z, x 6 - x 1⟫) hsum
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left, n56, n16, mul_zero, zero_add] at h
      exact (mul_eq_zero.1 h).resolve_right n06.ne
  have htop : Submodule.span ℝ (Set.range u) = ⊤ :=
    LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp)
  have hmem : r ∈ Submodule.span ℝ (Set.range u) := by rw [htop]; trivial
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
  have hrep : r = c' 0 • F.N 5 + c' 1 • F.N 1 + c' 2 • F.N 0 := by
    simpa [u, Fin.sum_univ_three, add_assoc] using hc'.symm
  have hrr : ⟪r, r⟫ = 0 := by
    nth_rw 1 [hrep]
    simp only [inner_add_left, real_inner_smul_left, hr5, hr1, hr0, mul_zero, add_zero]
  have hrzero : r = 0 := inner_self_eq_zero.1 hrr
  have hv : v = a • (x 0 - x 1) + b • (x 2 - x 1) + c • (x 6 - x 1) := sub_eq_zero.1 hrzero
  refine ⟨a, b, c, hv, ?_, ?_, ?_⟩
  · have hne : ⟪F.N 5, x 0 - x 1⟫ ≠ 0 := n50.ne; simp [a, hne]
  · have hne : ⟪F.N 1, x 2 - x 1⟫ ≠ 0 := n12.ne; simp [b, hne]
  · have hne : ⟪F.N 0, x 6 - x 1⟫ ≠ 0 := n06.ne; simp [c, hne]

/-- Under OB1 (`g01, g02, g12 ≤ 0` among edges at `x 1`), if `x 1` is strictly highest
among `{x 0, x 2, x 6}`, then all three facets at `x 1` (`0, 1, 5`) face strictly up. -/
theorem x1_highest_same_side {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : ℝ³)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hv0 : ⟪x 0, v⟫ < ⟪x 1, v⟫)
    (hv2 : ⟪x 2, v⟫ < ⟪x 1, v⟫)
    (hv6 : ⟪x 6, v⟫ < ⟪x 1, v⟫) :
    0 < ⟪F.N 0, v⟫ ∧ 0 < ⟪F.N 1, v⟫ ∧ 0 < ⟪F.N 5, v⟫ := by
  obtain ⟨a, b, c, hv, hN5, hN1, hN0⟩ := x1_basis_decomp F v
  have d0 : ⟪x 0 - x 1, v⟫ < 0 := by rw [inner_sub_left]; linarith
  have d2 : ⟪x 2 - x 1, v⟫ < 0 := by rw [inner_sub_left]; linarith
  have d6 : ⟪x 6 - x 1, v⟫ < 0 := by rw [inner_sub_left]; linarith
  have hinj := Minimality.H24.SAT.inj_of_fac F
  have g00 : 0 < ⟪x 0 - x 1, x 0 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have g11 : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have g22 : 0 < ⟪x 6 - x 1, x 6 - x 1⟫ := real_inner_self_pos.2 (sub_ne_zero.2 (hinj.ne (by decide)))
  have e0 : ⟪x 0 - x 1, v⟫ = ⟪x 0 - x 1, x 0 - x 1⟫ * a + ⟪x 0 - x 1, x 2 - x 1⟫ * b + ⟪x 0 - x 1, x 6 - x 1⟫ * c := by
    conv_lhs => rw [hv]
    simp only [inner_add_right, real_inner_smul_right]; ring
  have e2 : ⟪x 2 - x 1, v⟫ = ⟪x 0 - x 1, x 2 - x 1⟫ * a + ⟪x 2 - x 1, x 2 - x 1⟫ * b + ⟪x 2 - x 1, x 6 - x 1⟫ * c := by
    conv_lhs => rw [hv]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (x 2 - x 1) (x 0 - x 1)]; ring
  have e6 : ⟪x 6 - x 1, v⟫ = ⟪x 0 - x 1, x 6 - x 1⟫ * a + ⟪x 2 - x 1, x 6 - x 1⟫ * b + ⟪x 6 - x 1, x 6 - x 1⟫ * c := by
    conv_lhs => rw [hv]
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm (x 6 - x 1) (x 0 - x 1),
      real_inner_comm (x 6 - x 1) (x 2 - x 1)]; ring
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, inner_zero_right] at d0
    exact d0.false
  have hvv : 0 < ⟪v, v⟫ := real_inner_self_pos.2 hv_ne
  have evv : ⟪v, v⟫ = a * ⟪x 0 - x 1, v⟫ + b * ⟪x 2 - x 1, v⟫ + c * ⟪x 6 - x 1, v⟫ := by
    nth_rw 1 [hv]
    simp only [inner_add_left, real_inner_smul_left]
  have h_not_all_nonneg : ¬ (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) := by
    rintro ⟨ha, hb, hc⟩
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha d0.le,
               mul_nonpos_of_nonneg_of_nonpos hb d2.le,
               mul_nonpos_of_nonneg_of_nonpos hc d6.le]
  -- Helper: cannot have one variable < 0 and the other two >= 0
  have no_two_nonneg_bc : ∀ (ha : a ≤ 0) (hb : 0 ≤ b) (hc : 0 ≤ c), b = 0 ∧ c = 0 := by
    intro ha hb hc
    by_contra hbc
    let w := b • (x 2 - x 1) + c • (x 6 - x 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : ⟪F.N 1, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n16 : ⟪F.N 1, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 1 6 (by decide), F.zero 1 1 (by decide), sub_zero]
      have n12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n16, mul_zero, add_zero] at h1
      have hb0 : b = 0 := (mul_eq_zero.1 h1).resolve_right n12.ne
      have h0 : ⟪F.N 0, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n02 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
      have n06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n02, mul_zero, zero_add] at h0
      have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right n06.ne
      exact hbc ⟨hb0, hc0⟩
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw_ne
    have eww : ⟪w, w⟫ = b * ⟪x 2 - x 1, v⟫ + c * ⟪x 6 - x 1, v⟫
        - a * (b * ⟪x 0 - x 1, x 2 - x 1⟫ + c * ⟪x 0 - x 1, x 6 - x 1⟫) := by
      have hwv : w = v - a • (x 0 - x 1) := by simp [w, hv]; abel
      rw [congrArg (⟪w, ·⟫) hwv, inner_sub_right, real_inner_smul_right]
      simp only [w, inner_add_left, real_inner_smul_left,
        real_inner_comm (x 2 - x 1) (x 0 - x 1), real_inner_comm (x 6 - x 1) (x 0 - x 1)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb d2.le,
               mul_nonpos_of_nonneg_of_nonpos hc d6.le,
               mul_nonneg_of_nonpos_of_nonpos ha (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hb h01) (mul_nonpos_of_nonneg_of_nonpos hc h02))]
  have no_two_nonneg_ac : ∀ (hb : b ≤ 0) (ha : 0 ≤ a) (hc : 0 ≤ c), a = 0 ∧ c = 0 := by
    intro hb ha hc
    by_contra hac
    let w := a • (x 0 - x 1) + c • (x 6 - x 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h5 : ⟪F.N 5, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n56 : ⟪F.N 5, x 6 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 6 (by decide), F.zero 5 1 (by decide), sub_zero]
      have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n56, mul_zero, add_zero] at h5
      have ha0 : a = 0 := (mul_eq_zero.1 h5).resolve_right n50.ne
      have h0 : ⟪F.N 0, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n00 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
      have n06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n00, mul_zero, zero_add] at h0
      have hc0 : c = 0 := (mul_eq_zero.1 h0).resolve_right n06.ne
      exact hac ⟨ha0, hc0⟩
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw_ne
    have eww : ⟪w, w⟫ = a * ⟪x 0 - x 1, v⟫ + c * ⟪x 6 - x 1, v⟫
        - b * (a * ⟪x 0 - x 1, x 2 - x 1⟫ + c * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      have hwv : w = v - b • (x 2 - x 1) := by simp [w, hv]; abel
      rw [congrArg (⟪w, ·⟫) hwv, inner_sub_right, real_inner_smul_right]
      simp only [w, inner_add_left, real_inner_smul_left,
        real_inner_comm (x 6 - x 1) (x 2 - x 1)]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha d0.le,
               mul_nonpos_of_nonneg_of_nonpos hc d6.le,
               mul_nonneg_of_nonpos_of_nonpos hb (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h01) (mul_nonpos_of_nonneg_of_nonpos hc h12))]
  have no_two_nonneg_ab : ∀ (hc : c ≤ 0) (ha : 0 ≤ a) (hb : 0 ≤ b), a = 0 ∧ b = 0 := by
    intro hc ha hb
    by_contra hab
    let w := a • (x 0 - x 1) + b • (x 2 - x 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h5 : ⟪F.N 5, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n52 : ⟪F.N 5, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 5 2 (by decide), F.zero 5 1 (by decide), sub_zero]
      have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n52, mul_zero, add_zero] at h5
      have ha0 : a = 0 := (mul_eq_zero.1 h5).resolve_right n50.ne
      have h1 : ⟪F.N 1, w⟫ = 0 := by rw [hw0, inner_zero_right]
      have n10 : ⟪F.N 1, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 1 0 (by decide), F.zero 1 1 (by decide), sub_zero]
      have n12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
      simp only [w, inner_add_right, real_inner_smul_right, n10, mul_zero, zero_add] at h1
      have hb0 : b = 0 := (mul_eq_zero.1 h1).resolve_right n12.ne
      exact hab ⟨ha0, hb0⟩
    have hww : 0 < ⟪w, w⟫ := real_inner_self_pos.2 hw_ne
    have eww : ⟪w, w⟫ = a * ⟪x 0 - x 1, v⟫ + b * ⟪x 2 - x 1, v⟫
        - c * (a * ⟪x 0 - x 1, x 6 - x 1⟫ + b * ⟪x 2 - x 1, x 6 - x 1⟫) := by
      have hwv : w = v - c • (x 6 - x 1) := by simp [w, hv]
      rw [congrArg (⟪w, ·⟫) hwv, inner_sub_right, real_inner_smul_right]
      simp only [w, inner_add_left, real_inner_smul_left]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha d0.le,
               mul_nonpos_of_nonneg_of_nonpos hb d2.le,
               mul_nonneg_of_nonpos_of_nonpos hc (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h02) (mul_nonpos_of_nonneg_of_nonpos hb h12))]
  have ha_le : a ≤ 0 := by
    by_contra ha_gt
    push Not at ha_gt
    rcases le_or_gt 0 b with hb | hb <;> rcases le_or_gt 0 c with hc | hc
    · exact h_not_all_nonneg ⟨ha_gt.le, hb, hc⟩
    · obtain ⟨ha0, _⟩ := no_two_nonneg_ab hc.le ha_gt.le hb; linarith
    · obtain ⟨ha0, _⟩ := no_two_nonneg_ac hb.le ha_gt.le hc; linarith
    · have p0 := mul_pos g00 ha_gt
      have p1 := mul_nonneg_of_nonpos_of_nonpos h01 hb.le
      have p2 := mul_nonneg_of_nonpos_of_nonpos h02 hc.le
      linarith
  have hb_le : b ≤ 0 := by
    by_contra hb_gt
    push Not at hb_gt
    rcases le_or_gt 0 c with hc | hc
    · obtain ⟨hb0, _⟩ := no_two_nonneg_bc ha_le hb_gt.le hc; linarith
    · have p0 := mul_nonneg_of_nonpos_of_nonpos h01 ha_le
      have p1 := mul_pos g11 hb_gt
      have p2 := mul_nonneg_of_nonpos_of_nonpos h12 hc.le
      linarith
  have hc_le : c ≤ 0 := by
    by_contra hc_gt
    push Not at hc_gt
    have p0 := mul_nonneg_of_nonpos_of_nonpos h02 ha_le
    have p1 := mul_nonneg_of_nonpos_of_nonpos h12 hb_le
    have p2 := mul_pos g22 hc_gt
    linarith
  have ha_lt : a < 0 := lt_of_le_of_ne ha_le fun ha0 => by
    subst ha0
    have p1 := mul_nonneg_of_nonpos_of_nonpos h01 hb_le
    have p2 := mul_nonneg_of_nonpos_of_nonpos h02 hc_le
    linarith
  have hb_lt : b < 0 := lt_of_le_of_ne hb_le fun hb0 => by
    subst hb0
    have p0 := mul_nonneg_of_nonpos_of_nonpos h01 ha_le
    have p2 := mul_nonneg_of_nonpos_of_nonpos h12 hc_le
    linarith
  have hc_lt : c < 0 := lt_of_le_of_ne hc_le fun hc0 => by
    subst hc0
    have p0 := mul_nonneg_of_nonpos_of_nonpos h02 ha_le
    have p1 := mul_nonneg_of_nonpos_of_nonpos h12 hb_le
    linarith
  have n50 : ⟪F.N 5, x 0 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 5 1 (by decide), sub_zero]; exact F.neg 5 0 (by decide)
  have n12 : ⟪F.N 1, x 2 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 1 1 (by decide), sub_zero]; exact F.neg 1 2 (by decide)
  have n06 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [hN0]; exact mul_pos_of_neg_of_neg hc_lt n06
  · rw [hN1]; exact mul_pos_of_neg_of_neg hb_lt n12
  · rw [hN5]; exact mul_pos_of_neg_of_neg ha_lt n50

/-- Under OB1, if `x 1` is strictly lowest among `{x 0, x 2, x 6}`, then all three facets
at `x 1` (`0, 1, 5`) face strictly down. -/
theorem x1_lowest_same_side {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : ℝ³)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hv0 : ⟪x 1, v⟫ < ⟪x 0, v⟫)
    (hv2 : ⟪x 1, v⟫ < ⟪x 2, v⟫)
    (hv6 : ⟪x 1, v⟫ < ⟪x 6, v⟫) :
    ⟪F.N 0, v⟫ < 0 ∧ ⟪F.N 1, v⟫ < 0 ∧ ⟪F.N 5, v⟫ < 0 := by
  have h := x1_highest_same_side F (-v) h01 h02 h12
    (by simp only [inner_neg_right]; linarith)
    (by simp only [inner_neg_right]; linarith)
    (by simp only [inner_neg_right]; linarith)
  simp only [inner_neg_right, neg_pos] at h
  exact h

/-- Combined wrapper: under OB1, if `x 1` is strictly highest or strictly lowest among all
vertices `k ≠ 1`, then the three facets `{0, 1, 5}` at `x 1` all face the same way
(so `x 1` is not on the rim). -/
theorem x1_extreme_not_on_rim {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (v : ℝ³)
    (h01 : ⟪x 0 - x 1, x 2 - x 1⟫ ≤ 0)
    (h02 : ⟪x 0 - x 1, x 6 - x 1⟫ ≤ 0)
    (h12 : ⟪x 2 - x 1, x 6 - x 1⟫ ≤ 0)
    (hext : (∀ k : Fin 7, k ≠ 1 → ⟪x k, v⟫ < ⟪x 1, v⟫) ∨
            (∀ k : Fin 7, k ≠ 1 → ⟪x 1, v⟫ < ⟪x k, v⟫)) :
    (0 < ⟪F.N 0, v⟫ ∧ 0 < ⟪F.N 1, v⟫ ∧ 0 < ⟪F.N 5, v⟫) ∨
    (⟪F.N 0, v⟫ < 0 ∧ ⟪F.N 1, v⟫ < 0 ∧ ⟪F.N 5, v⟫ < 0) := by
  rcases hext with hhi | hlo
  · left
    exact x1_highest_same_side F v h01 h02 h12
      (hhi 0 (by decide)) (hhi 2 (by decide)) (hhi 6 (by decide))
  · right
    exact x1_lowest_same_side F v h01 h02 h12
      (hlo 0 (by decide)) (hlo 2 (by decide)) (hlo 6 (by decide))


end Minimality.X1ExtremeNoRim
