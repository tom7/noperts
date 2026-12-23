module

public import Minimality.Type29.ChamberOtherFive

@[expose] public section

/-! Shape inequalities giving the 012 × 1456 facings and four-rim crossing. -/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality.GenQuad Minimality.H21 Minimality.H29K1 Minimality.H29S Minimality.NF29

namespace Minimality.H29

variable {x : Fin 7 → ℝ³}

local macro "qFacing " N:term:max f:ident : tactic =>
  `(tactic| (
    rw [chamberQView, crossingDirection015023 $N, inner_neg_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right,
      ← ($f $N).hN (x 4) (x 1), ← ($f $N).hN (x 5) (x 1)]
    dsimp only [$f:ident, Face16.ofPoly, chamberQAxis4, chamberQAxis5,
      NF29.P4, NF29.P5, NF29.DG5, NF29.D02, NF29.dG]
    nf29_simp $N
    simp only [det3c, NF29.D]))

theorem chamberQAxis5_pos_of_axis4_nonneg (N : NF29 x) (h4 : 0 ≤ chamberQAxis4 N) :
    0 < chamberQAxis5 N := by
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  by_cases hs : 1 ≤ N.s
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs) hP5.le) (mul_pos N.ht hP4)
  have he : N.s * chamberQAxis5 N + (N.s - 1) * chamberQAxis4 N =
      (N.s + N.t - 1) * N.P4 := by
    unfold chamberQAxis5 chamberQAxis4
    ring
  have hprod := mul_pos (sub_pos.mpr N.hst) hP4
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hs)) h4
  exact pos_of_mul_pos_right (by linarith only [he, hprod, hn]) N.hs.le

theorem chamberQ_projected24 (N : NF29 x) (h5 : 0 ≤ chamberQAxis5 N) :
    N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 < 0 := by
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have he : N.t * (N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5) =
      N.b2 * chamberQAxis5 N -
        N.P5 * (N.b2 * N.s + (1 - N.h2 - N.a2) * N.t - N.b2) := by
    unfold chamberQAxis5
    ring
  apply neg_of_mul_neg_right ?_ N.ht.le
  rw [he]
  exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg N.hb2.le h5).trans_lt (mul_pos hP5 N.d234))

/-- Four facet facings follow from the strict height order. -/
theorem chamberQ_base_facings (N : NF29 x) (h02 : N.h0 < N.h2) :
    (∀ i ∈ ({1, 2, 3} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N i, chamberQView N⟫) ∧
    ⟪(s0x_fac29 N.facets).N 4, chamberQView N⟫ < 0 := by
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have hD2 : 0 < N.D ^ 2 := sq_pos_of_ne_zero N.hD
  have hf1 : ⟪N.f015.N, chamberQView N⟫ = N.h0 * N.P4 * N.D ^ 2 := by
    qFacing N f015; ring
  have hf2 : ⟪N.f023.N, chamberQView N⟫ = (N.h2 - N.h0) * N.D02 * N.D ^ 2 := by
    qFacing N f023; ring
  have hf3 : ⟪N.f035.N, chamberQView N⟫ =
      (N.h0 * N.DG5 - N.a0 * (N.h2 - N.h0)) * N.D ^ 2 := by
    qFacing N f035; ring
  have hf4 : ⟪N.f124.N, chamberQView N⟫ = -(N.h2 * N.P5) * N.D ^ 2 := by
    qFacing N f124; ring
  have hDG5 : 0 < N.DG5 := by exact N.hDG5
  constructor
  · intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · change 0 < ⟪N.f015.N, chamberQView N⟫
      rw [hf1]
      exact mul_pos (mul_pos N.hh0 hP4) hD2
    · change 0 < ⟪N.f023.N, chamberQView N⟫
      rw [hf2]
      exact mul_pos (mul_pos (sub_pos.mpr h02) N.hDD) hD2
    · change 0 < ⟪N.f035.N, chamberQView N⟫
      rw [hf3]
      exact mul_pos (sub_pos.mpr ((mul_neg_of_neg_of_pos N.ha0 (sub_pos.mpr h02)).trans (mul_pos N.hh0 hDG5))) hD2
  · change ⟪N.f124.N, chamberQView N⟫ < 0
    rw [hf4]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos N.hh2 hP5)) hD2

theorem chamberQ_facing234 (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 6, chamberQView N⟫ =
      (N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5) * N.D ^ 2 := by
  change ⟪N.f234.N, chamberQView N⟫ = _
  qFacing N f234; ring

theorem chamberQ_facing346 (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 7, chamberQView N⟫ = -chamberQAxis5 N * N.D ^ 2 := by
  change ⟪N.f346.N, chamberQView N⟫ = _
  qFacing N f346; ring

/-- Facings common to the positive second-axis chambers. -/
theorem chamberQ_common_facings (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N) :
    (∀ i ∈ ({1, 2, 3} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N i, chamberQView N⟫) ∧
    (∀ i ∈ ({4, 6, 7} : Finset (Fin 9)), ⟪(s0x_fac29 N.facets).N i, chamberQView N⟫ < 0) := by
  obtain ⟨hu, h4⟩ := chamberQ_base_facings N h02
  refine ⟨hu, fun i hi => ?_⟩
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact h4
  · rw [chamberQ_facing234]
    exact mul_neg_of_neg_of_pos (chamberQ_projected24 N h5.le) (sq_pos_of_ne_zero N.hD)
  · rw [chamberQ_facing346]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos h5) (sq_pos_of_ne_zero N.hD)

theorem chamberQ_facing356 (N : NF29 x) :
    ⟪(s0x_fac29 N.facets).N 8, chamberQView N⟫ = -chamberQAxis4 N * N.D ^ 2 := by
  change ⟪N.f356.N, chamberQView N⟫ = _
  qFacing N f356; ring

/-- In the lower-height K1a chamber, the 25 diagonal is in front of 13. -/
theorem chamberQ_front25 (N : NF29 x) (ha : N.a2 < 0) (h02 : N.h0 ≤ N.h2) :
    FrontOf (x 2) (x 5) (x 1) (x 3) (chamberQView N) := by
  let d := N.P4 + N.h2 * N.D02
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hD02 : 0 < N.D02 := N.hDD
  have hd : 0 < d := add_pos hP4 (mul_pos N.hh2 hD02)
  have hDG5 : 0 < N.DG5 := N.hDG5
  have hid : d - N.P4 * N.h2 = N.h2 * N.DG5 - N.a2 * (N.h2 - N.h0) := by
    simp only [d, NF29.P4, NF29.DG5, NF29.dG]
    ring
  have hm : N.P4 * N.h2 ≤ d := sub_nonneg.mp (hid.symm ▸
    sub_nonneg_of_le (le_trans (mul_nonpos_of_nonpos_of_nonneg ha.le (sub_nonneg.mpr h02))
      (mul_pos N.hh2 hDG5).le))
  refine ⟨N.P4 / d, 1 - N.P4 * N.h2 / d, -N.a2 / d, (div_pos hP4 hd).le, ?_, ?_, ?_,
    div_pos (neg_pos.mpr ha) hd, ?_⟩
  · exact (div_le_one hd).2 (le_add_of_nonneg_right (mul_pos N.hh2 hD02).le)
  · exact sub_nonneg.mpr ((div_le_one hd).2 hm)
  · exact sub_le_self _ (div_pos (mul_pos hP4 N.hh2) hd).le
  rw [chamberQView, crossingDirection015023 N]
  nf29_simp N
  ext
  simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  field_simp [ne_of_gt hd]
  dsimp [d, NF29.P4, NF29.P5, NF29.D02]
  ring

/-- The crossing on 13 is in front of 24 whenever the 234 facing
is nonpositive. -/
theorem chamberQ_front13_of_facing (N : NF29 x)
    (hf : N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5 ≤ 0) :
    FrontOf (x 1) (x 3) (x 2) (x 4) (chamberQView N) := by
  let d := N.P5 + N.h2 * N.D02
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have hD02 : 0 < N.D02 := N.hDD
  have hd : 0 < d := add_pos hP5 (mul_pos N.hh2 hD02)
  have hid : d - N.P5 * N.h2 = -(N.b2 * N.P4 + (N.a2 + N.h2 - 1) * N.P5) := by
    simp only [d, NF29.P4, NF29.P5, NF29.D02]
    ring
  have hm : N.P5 * N.h2 ≤ d := sub_nonneg.mp (hid.symm ▸ (neg_nonneg.mpr hf))
  refine ⟨1 - N.P5 * N.h2 / d, N.P5 / d, -N.b2 / d, ?_, ?_, (div_pos hP5 hd).le, ?_,
    div_pos (neg_pos.mpr N.hb2) hd, ?_⟩
  · exact sub_nonneg.mpr ((div_le_one hd).2 hm)
  · exact sub_le_self _ (div_pos (mul_pos hP5 N.hh2) hd).le
  · exact (div_le_one hd).2 (le_add_of_nonneg_right (mul_pos N.hh2 hD02).le)
  rw [chamberQView, crossingDirection015023 N]
  nf29_simp N
  ext
  simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  field_simp [ne_of_gt hd]
  dsimp [d, NF29.P4, NF29.P5, NF29.D02]
  ring

theorem chamberQ_front13 (N : NF29 x) (h5 : 0 ≤ chamberQAxis5 N) :
    FrontOf (x 1) (x 3) (x 2) (x 4) (chamberQView N) :=
  chamberQ_front13_of_facing N (chamberQ_projected24 N h5).le

/-- At the cap height, vertex 5 lies in front of the projected segment 16. -/
theorem chamberQ_front_vertex5 (N : NF29 x) (h4 : chamberQAxis4 N ≤ 0) :
    ∀ i, FrontOf (x i) (x 5) (x 1) (x 6) (chamberQView N) := by
  let a := N.s * N.P5 + N.t * N.P4
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have ha : 0 < a := add_pos (mul_pos N.hs hP5) (mul_pos N.ht hP4)
  have hPa : N.P4 ≤ a := by unfold a; unfold chamberQAxis4 at h4; nlinarith only [h4]
  intro i
  refine ⟨0, 1 - N.P4 / a, N.s / a, le_rfl, zero_le_one,
    sub_nonneg.mpr ((div_le_one ha).2 hPa), sub_le_self _ (div_pos hP4 ha).le, div_pos N.hs ha, ?_⟩
  simp only [zero_smul, sub_zero, one_smul, zero_add]
  rw [chamberQView, crossingDirection015023 N]
  nf29_simp N
  ext
  simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  field_simp [ne_of_gt ha]
  dsimp [a]
  ring

/-- At the cap height, segment 16 lies in front of vertex 4. -/
theorem chamberQ_front_vertex4 (N : NF29 x) (h5 : 0 ≤ chamberQAxis5 N) :
    ∀ i, FrontOf (x 1) (x 6) (x i) (x 4) (chamberQView N) := by
  let a := N.s * N.P5 + N.t * N.P4
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have ha : 0 < a := add_pos (mul_pos N.hs hP5) (mul_pos N.ht hP4)
  have hPa : N.P5 ≤ a := by unfold a; unfold chamberQAxis5 at h5; nlinarith only [h5]
  intro i
  refine ⟨1 - N.P5 / a, 0, N.t / a, sub_nonneg.mpr ((div_le_one ha).2 hPa),
    sub_le_self _ (div_pos hP5 ha).le, le_rfl, zero_le_one, div_pos N.ht ha, ?_⟩
  simp only [zero_smul, sub_zero, one_smul, zero_add]
  rw [chamberQView, crossingDirection015023 N]
  nf29_simp N
  ext
  simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul]
  field_simp [ne_of_gt ha]
  dsimp [a]
  ring

private noncomputable def capQ (N : NF29 x) : ℝ := N.s * N.P5 + N.t * N.P4

private theorem capQ_pos (N : NF29 x) : 0 < capQ N :=
  add_pos (mul_pos N.hs (by simpa [NF29.P5, mul_comm] using N.hF4))
    (mul_pos N.ht (by simpa [NF29.P4, mul_comm] using N.hF5))

/-- Facets 023 and 346 supply a supporting normal perpendicular to the
view. It forces the projected crossing of 26 with 13 above vertex 3. -/
private theorem chamberQ_cross26 (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N) :
    let A := capQ N
    let d := A + N.h2 * N.D02
    let u₀ := A / d
    let u₁ := N.h2 * A / d
    let shift := (N.s * N.b2 - N.t * N.a2) / d
    0 < u₀ ∧ u₀ < 1 ∧ 0 < u₁ ∧ u₁ < 1 ∧
      u₀ • x 2 + (1 - u₀) • x 6 = (1 - u₁) • x 1 + u₁ • x 3 + shift • chamberQView N := by
  dsimp only
  let A := capQ N
  let d := A + N.h2 * N.D02
  let u₀ := A / d
  let u₁ := N.h2 * A / d
  let shift := (N.s * N.b2 - N.t * N.a2) / d
  have hD : 0 < N.D02 := N.hDD
  have hA := capQ_pos N
  have hd : 0 < d := add_pos hA (mul_pos N.hh2 hD)
  have hu₀ : 0 < u₀ := div_pos hA hd
  have hu₀' : u₀ < 1 := (div_lt_one hd).2 (lt_add_of_pos_right _ (mul_pos N.hh2 hD))
  have hu₁ : 0 < u₁ := div_pos (mul_pos N.hh2 hA) hd
  have he : u₀ • x 2 + (1 - u₀) • x 6 = (1 - u₁) • x 1 + u₁ • x 3 + shift • chamberQView N := by
    rw [chamberQView, crossingDirection015023 N]
    nf29_simp N
    ext
    simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
      smul_eq_mul, u₀, u₁, shift]
    field_simp [ne_of_gt hd]
    dsimp [d, A, capQ, NF29.P4, NF29.P5, NF29.D02]
    ring
  let F := s0x_fac29 N.facets
  obtain ⟨hu, hl⟩ := chamberQ_common_facings N h02 h5
  let q := chamberQView N
  let a := -⟪F.N 7, q⟫
  let b := ⟪F.N 2, q⟫
  have ha : 0 < a := neg_pos.mpr (hl 7 (by decide))
  have hb : 0 < b := hu 2 (by decide)
  let n := a • F.N 2 + b • F.N 7
  have hq : ⟪n, q⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp only [a, b]
    ring
  have hsupported (i : Fin 7) (hi : i ∈ ({1, 2, 6} : Finset (Fin 7))) :
      ⟪n, x i - x 3⟫ < 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      ← F.hN 2, ← F.hN 7, F.zero 2 3 (by decide), F.zero 7 3 (by decide), sub_zero, sub_zero]
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact add_neg (mul_neg_of_pos_of_neg ha (F.neg 2 1 (by decide)))
        (mul_neg_of_pos_of_neg hb (F.neg 7 1 (by decide)))
    · rw [F.zero 2 2 (by decide), mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hb (F.neg 7 2 (by decide))
    · rw [F.zero 7 6 (by decide), mul_zero, add_zero]
      exact mul_neg_of_pos_of_neg ha (F.neg 2 6 (by decide))
  have he' : u₀ • (x 2 - x 3) + (1 - u₀) • (x 6 - x 3) = (1 - u₁) • (x 1 - x 3) + shift • q := by
    calc
      _ = (u₀ • x 2 + (1 - u₀) • x 6) - x 3 := by module
      _ = _ := by rw [he]; change _ = (1 - u₁) • (x 1 - x 3) + shift • chamberQView N; module
  have hdepth := congrArg (fun z : ℝ³ => ⟪n, z⟫) he'
  simp only [inner_add_right, real_inner_smul_right, hq, mul_zero, add_zero] at hdepth
  have hp : (1 - u₁) * ⟪n, x 1 - x 3⟫ < 0 := by
    rw [← hdepth]
    exact add_neg (mul_neg_of_pos_of_neg hu₀ (hsupported 2 (by decide)))
      (mul_neg_of_pos_of_neg (sub_pos.mpr hu₀') (hsupported 6 (by decide)))
  have hu₁' : u₁ < 1 := sub_pos.mp (pos_of_mul_neg_left hp (hsupported 1 (by decide)).le)
  exact ⟨hu₀, hu₀', hu₁, hu₁', he⟩

private theorem chamberQ_projected26 (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N) :
    (N.h2 - 1) * capQ N < N.h2 * N.D02 := by
  have hd : 0 < capQ N + N.h2 * N.D02 := add_pos (capQ_pos N) (mul_pos N.hh2 N.hDD)
  have h := (div_lt_one hd).1 (chamberQ_cross26 N h02 h5).2.2.2.1
  linarith only [h]

/-- The sign of the displacement at the crossing of 26 and 13
determines which diagonal is in front. -/
theorem chamberQ_front26_or13 (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N)
    (h : N.s * N.b2 ≠ N.t * N.a2) :
    FrontOf (x 2) (x 6) (x 1) (x 3) (chamberQView N) ∨
      FrontOf (x 1) (x 3) (x 2) (x 6) (chamberQView N) := by
  let A := capQ N
  let d := A + N.h2 * N.D02
  let u₀ := A / d
  let u₁ := N.h2 * A / d
  let shift := (N.s * N.b2 - N.t * N.a2) / d
  have hd : 0 < d := add_pos (capQ_pos N) (mul_pos N.hh2 N.hDD)
  have hcross := chamberQ_cross26 N h02 h5
  change 0 < u₀ ∧ u₀ < 1 ∧ 0 < u₁ ∧ u₁ < 1 ∧
    u₀ • x 2 + (1 - u₀) • x 6 = (1 - u₁) • x 1 + u₁ • x 3 + shift • chamberQView N at hcross
  obtain ⟨hu₀, hu₀', hu₁, hu₁', he⟩ := hcross
  have hshift : shift ≠ 0 := div_ne_zero (sub_ne_zero.mpr h) hd.ne'
  rcases lt_or_gt_of_ne hshift with hn | hp
  · right
    refine ⟨1 - u₁, u₀, -shift, sub_nonneg.mpr hu₁'.le, sub_le_self _ hu₁.le, hu₀.le, hu₀'.le,
      neg_pos.mpr hn, ?_⟩
    rw [he]
    module
  · left
    refine ⟨u₀, 1 - u₁, shift, hu₀.le, hu₀'.le, sub_nonneg.mpr hu₁'.le, sub_le_self _ hu₁.le, hp, ?_⟩
    simpa only [sub_sub_cancel] using he

private theorem chamberQ_capCross (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N)
    (j : Fin 7) (c₁ c₂ : ℝ) (hj : x j = nfP N.o N.E₁ N.E₂ N.E₃ c₁ c₂ 0)
    (hw : 0 ≤ N.P5 * c₁ + N.P4 * c₂) (hwa : N.P5 * c₁ + N.P4 * c₂ < capQ N) :
    ∃ u v shift : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      u • x 2 + (1 - u) • x 6 = v • x 3 + (1 - v) • x j + shift • chamberQView N := by
  let A := capQ N
  let W := N.P5 * c₁ + N.P4 * c₂
  let d := A + N.h2 * N.D02 - N.h2 * W
  let u := (A - W) / d
  let v := N.h2 * (A - W) / d
  let shift := (u * N.b2 + (1 - u) * N.t - (1 - v) * c₂) / N.P5
  have hD : 0 < N.D02 := N.hDD
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  have hAW : 0 < A - W := sub_pos.mpr hwa
  have hc := chamberQ_projected26 N h02 h5
  change (N.h2 - 1) * A < N.h2 * N.D02 at hc
  have hdu : N.h2 * (A - W) < d := by dsimp only [d]; linarith only [hc]
  have hd := (mul_pos N.hh2 hAW).trans hdu
  refine ⟨u, v, shift, div_pos hAW hd, ?_, div_pos (mul_pos N.hh2 hAW) hd,
    (div_lt_one hd).2 hdu, ?_⟩
  · apply (div_lt_one hd).2
    change A - W < d
    dsimp only [d]
    rcases le_or_gt 1 N.h2 with hh | hh
    · have hmul := mul_le_mul_of_nonneg_left hwa.le (sub_nonneg.mpr hh)
      change (N.h2 - 1) * W ≤ (N.h2 - 1) * A at hmul
      linarith only [hmul, hc]
    · have hmul := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.le) hw
      change (N.h2 - 1) * W ≤ 0 at hmul
      have hpos := mul_pos N.hh2 hD
      linarith only [hmul, hpos]
  rw [chamberQView, crossingDirection015023 N, hj]
  nf29_simp N
  ext
  simp only [nfP, nfV, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply,
    smul_eq_mul, shift, u, v]
  field_simp [ne_of_gt hd, ne_of_gt hP5]
  dsimp [d, A, W, capQ, NF29.P4, NF29.P5, NF29.D02]
  ring

/-- The last crossing of rim 12365 is oriented by the facing of facet 356. -/
theorem chamberQ_front35 (N : NF29 x) (h02 : N.h0 < N.h2)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) :
    FrontOf (x 3) (x 5) (x 2) (x 6) (chamberQView N) := by
  have hP4 : 0 < N.P4 := by simpa [NF29.P4, mul_comm] using N.hF5
  obtain ⟨u, v, shift, hu, hu', hv, hv', he⟩ :=
    chamberQ_capCross N h02 h5 5 0 1 N.x5 (by simpa using hP4.le) (by
      unfold chamberQAxis4 at h4
      unfold capQ
      nlinarith only [h4])
  let F := s0x_fac29 N.facets
  have hFacing : 0 < ⟪F.N 8, chamberQView N⟫ := by
    rw [chamberQ_facing356]
    exact mul_pos (neg_pos.mpr h4) (sq_pos_of_ne_zero N.hD)
  have he' : u • (x 2 - x 3) + (1 - u) • (x 6 - x 3) =
      (1 - v) • (x 5 - x 3) + shift • chamberQView N := by
    calc
      _ = (u • x 2 + (1 - u) • x 6) - x 3 := by module
      _ = _ := by rw [he]; module
  have ht := congrArg (fun z : ℝ³ => ⟪F.N 8, z⟫) he'
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 8,
    F.zero 8 3 (by decide), F.zero 8 5 (by decide), F.zero 8 6 (by decide), sub_zero,
    mul_zero, add_zero, zero_add] at ht
  have hprod : shift * ⟪F.N 8, chamberQView N⟫ < 0 := ht ▸
    mul_neg_of_pos_of_neg hu (F.neg 8 2 (by decide))
  have hshift : shift < 0 := neg_of_mul_neg_left hprod hFacing.le
  refine ⟨v, u, -shift, hv.le, hv'.le, hu.le, hu'.le, neg_pos.mpr hshift, ?_⟩
  rw [he]
  module

/-- The last crossing of rim 12364 is oriented by the facing of facet 346. -/
theorem chamberQ_front26 (N : NF29 x) (h02 : N.h0 < N.h2) (h5 : 0 < chamberQAxis5 N) :
    FrontOf (x 2) (x 6) (x 3) (x 4) (chamberQView N) := by
  have hP5 : 0 < N.P5 := by simpa [NF29.P5, mul_comm] using N.hF4
  obtain ⟨u, v, shift, hu, hu', hv, hv', he⟩ :=
    chamberQ_capCross N h02 h5 4 1 0 N.x4 (by simpa using hP5.le) (by
      unfold chamberQAxis5 at h5
      unfold capQ
      nlinarith only [h5])
  let F := s0x_fac29 N.facets
  have hFacing : ⟪F.N 7, chamberQView N⟫ < 0 := (chamberQ_common_facings N h02 h5).2 7 (by decide)
  have he' : u • (x 2 - x 3) + (1 - u) • (x 6 - x 3) =
      (1 - v) • (x 4 - x 3) + shift • chamberQView N := by
    calc
      _ = (u • x 2 + (1 - u) • x 6) - x 3 := by module
      _ = _ := by rw [he]; module
  have ht := congrArg (fun z : ℝ³ => ⟪F.N 7, z⟫) he'
  simp only [inner_add_right, real_inner_smul_right, ← F.hN 7,
    F.zero 7 3 (by decide), F.zero 7 4 (by decide), F.zero 7 6 (by decide), sub_zero,
    mul_zero, add_zero, zero_add] at ht
  have hprod : shift * ⟪F.N 7, chamberQView N⟫ < 0 := ht ▸
    mul_neg_of_pos_of_neg hu (F.neg 7 2 (by decide))
  have hshift : 0 < shift := pos_of_mul_neg_left hprod hFacing.le
  exact ⟨u, v, shift, hu.le, hu'.le, hv.le, hv'.le, hshift, he⟩

/-- Once the first quartet is handled, all remaining crossings and
facet facings follow from the mixed transverse ray and the height order. -/
private theorem chamberQFiveCells_of_quartet (N : NF29 x) (ha : N.a2 < 0) (h02 : N.h0 < N.h2)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) (h26 : ChamberQuartet1236 N) :
    ChamberQFiveCell N ∧ ChamberQOtherCell N := by
  obtain ⟨hu, hl⟩ := chamberQ_common_facings N h02 h5
  have hu' : ∀ i ∈ ({1, 2, 3, 8} : Finset (Fin 9)), 0 < ⟪(s0x_fac29 N.facets).N i, chamberQView N⟫ := by
    intro i hi
    by_cases h : i = 8
    · subst i
      rw [chamberQ_facing356]
      exact mul_pos (neg_pos.mpr h4) (sq_pos_of_ne_zero N.hD)
    · apply hu i
      simp only [mem_insert, mem_singleton] at hi ⊢
      tauto
  refine ⟨⟨hu', hl, h26, chamberQ_front25 N ha h02.le, chamberQ_front_vertex5 N h4.le 2,
    chamberQ_front_vertex5 N h4.le 3, chamberQ_front35 N h02 h4 h5⟩,
    ⟨hu', hl, h26, chamberQ_front13 N h5.le, chamberQ_front_vertex4 N h5.le 2,
    chamberQ_front_vertex4 N h5.le 3, chamberQ_front26 N h02 h5⟩⟩

/-- On the noncoplanar side of 1236, one of the two diagonals is in front. -/
theorem chamberQFiveCells_of_shape (N : NF29 x) (ha : N.a2 < 0) (h02 : N.h0 < N.h2)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) (hcross : N.s * N.b2 ≠ N.t * N.a2) :
    ChamberQFiveCell N ∧ ChamberQOtherCell N :=
  chamberQFiveCells_of_quartet N ha h02 h4 h5 (Or.inl (chamberQ_front26_or13 N h02 h5 hcross))

/-- At the coplanar wall, the two diagonals share a point strictly inside
both segments. -/
theorem chamberQ_cross26_of_coplanar (N : NF29 x) (h02 : N.h0 < N.h2)
    (h5 : 0 < chamberQAxis5 N) (hcross : N.s * N.b2 = N.t * N.a2) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧
      u • x 2 + (1 - u) • x 6 = v • x 1 + (1 - v) • x 3 := by
  let A := capQ N
  let d := A + N.h2 * N.D02
  let u := A / d
  let w := N.h2 * A / d
  have ht := chamberQ_cross26 N h02 h5
  change 0 < u ∧ u < 1 ∧ 0 < w ∧ w < 1 ∧
    u • x 2 + (1 - u) • x 6 =
      (1 - w) • x 1 + w • x 3 + ((N.s * N.b2 - N.t * N.a2) / d) • chamberQView N at ht
  obtain ⟨hu, hu', hw, hw', he⟩ := ht
  rw [hcross, sub_self, zero_div, zero_smul, add_zero] at he
  refine ⟨u, 1 - w, hu, hu', sub_pos.mpr hw', sub_lt_self _ hw, ?_⟩
  rw [he]
  module

/-- At a genuine segment intersection, both peak clauses hold unless
the four leading depths coincide. -/
theorem chamberQ_crossing_clauses {p q r s v tilt w : ℝ³}
    (h : ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      a • p + (1 - a) • q = b • r + (1 - b) • s)
    (hne : ¬ (⟪p, v⟫ = ⟪q, v⟫ ∧ ⟪p, v⟫ = ⟪r, v⟫ ∧ ⟪p, v⟫ = ⟪s, v⟫)) :
    LexClause p q r s v tilt w ∧ LexClause r s p q v tilt w := by
  obtain ⟨a, b, ha, ha', hb, hb', he⟩ := h
  have ht := congrArg (fun z : ℝ³ => ⟪z, v⟫) he
  simp only [inner_add_left, real_inner_smul_left] at ht
  have collapse {P Q R S c d : ℝ} (hc : 0 < c) (hc' : c < 1) (hd : 0 < d) (hd' : d < 1)
      (he : c * P + (1 - c) * Q = d * R + (1 - d) * S)
      (hPR : P ≤ R) (hPS : P ≤ S) (hQR : Q ≤ R) (hQS : Q ≤ S) :
      P = Q ∧ P = R ∧ P = S := by
    let M := max P Q
    have hP : 0 ≤ M - P := sub_nonneg.mpr (le_max_left _ _)
    have hQ : 0 ≤ M - Q := sub_nonneg.mpr (le_max_right _ _)
    have hR : 0 ≤ R - M := sub_nonneg.mpr (max_le hPR hQR)
    have hS : 0 ≤ S - M := sub_nonneg.mpr (max_le hPS hQS)
    have hp := mul_nonneg hc.le hP
    have hq := mul_nonneg (sub_nonneg.mpr hc'.le) hQ
    have hr := mul_nonneg hd.le hR
    have hs := mul_nonneg (sub_nonneg.mpr hd'.le) hS
    have hzero : c * (M - P) + (1 - c) * (M - Q) + d * (R - M) + (1 - d) * (S - M) = 0 := by
      linarith only [he]
    have hp' := sub_eq_zero.mp ((mul_eq_zero.mp (show c * (M - P) = 0 by
      linarith only [hp, hq, hr, hs, hzero])).resolve_left hc.ne')
    have hq' := sub_eq_zero.mp ((mul_eq_zero.mp (show (1 - c) * (M - Q) = 0 by
      linarith only [hp, hq, hr, hs, hzero])).resolve_left (sub_pos.mpr hc').ne')
    have hr' := sub_eq_zero.mp ((mul_eq_zero.mp (show d * (R - M) = 0 by
      linarith only [hp, hq, hr, hs, hzero])).resolve_left hd.ne')
    have hs' := sub_eq_zero.mp ((mul_eq_zero.mp (show (1 - d) * (S - M) = 0 by
      linarith only [hp, hq, hr, hs, hzero])).resolve_left (sub_pos.mpr hd').ne')
    exact ⟨hp'.symm.trans hq', hp'.symm.trans hr'.symm, hp'.symm.trans hs'.symm⟩
  constructor <;> apply lexClause_of_notM
  · rintro ⟨hPR, hPS, hQR, hQS⟩
    exact hne (collapse ha ha' hb hb' ht hPR hPS hQR hQS)
  · rintro ⟨hRP, hRQ, hSP, hSQ⟩
    obtain ⟨hRS, hRP, hRQ⟩ := collapse hb hb' ha ha' ht.symm hRP hRQ hSP hSQ
    exact hne ⟨hRP.symm.trans hRQ, hRP.symm, hRP.symm.trans hRS⟩

/-- On the coplanar side of 1236, the exact diagonal intersection
supplies both depth clauses as soon as the four leading depths differ. -/
theorem chamberQFiveCells_of_coplanar (N : NF29 x) (ha : N.a2 < 0) (h02 : N.h0 < N.h2)
    (h4 : chamberQAxis4 N < 0) (h5 : 0 < chamberQAxis5 N) (hcross : N.s * N.b2 = N.t * N.a2)
    (hne : ¬ (⟪x 2, chamberQView N⟫ = ⟪x 6, chamberQView N⟫ ∧
      ⟪x 2, chamberQView N⟫ = ⟪x 1, chamberQView N⟫ ∧
      ⟪x 2, chamberQView N⟫ = ⟪x 3, chamberQView N⟫)) :
    ChamberQFiveCell N ∧ ChamberQOtherCell N :=
  chamberQFiveCells_of_quartet N ha h02 h4 h5 (Or.inr (fun _ _ =>
    chamberQ_crossing_clauses (chamberQ_cross26_of_coplanar N h02 h5 hcross) hne))

/-- The axial cancellation covers the nonnegative first-axis side of
the lower-height K1a chamber, including the facet 356 wall. -/
theorem lexAny_of_chamber_nonneg_axis4 (N : NF29 x) (hOB : OB6 x)
    (hc : GramCutoffCell N) (hf : FrontOf (x 1) (x 2) (x 0) (x 4) (N.u015_023 x))
    (ha : N.a2 < 0) (h02 : N.h0 < N.h2) (hs : ChamberAxialSigns N)
    (h4 : 0 ≤ chamberQAxis4 N) : LexAny29 (s0x_fac29 N.facets) := by
  have h5 := chamberQAxis5_pos_of_axis4_nonneg N h4
  obtain ⟨hu, hd⟩ := chamberQ_common_facings N h02 h5
  have h8 : ⟪(s0x_fac29 N.facets).N 8, chamberQView N⟫ ≤ 0 := by
    rw [chamberQ_facing356 N]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h4) (sq_nonneg _)
  exact lexAny_of_chamberAxialWeakCover N hOB hc hf
    ⟨hu, hd, h8, chamberQ_front25 N ha h02.le⟩ ⟨hs, h4, h5.le⟩

end Minimality.H29
