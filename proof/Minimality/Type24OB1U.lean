module

public import Minimality.Type24OB1Fix
public import Minimality.RimFromSigns
public import Minimality.Type24OffOB1DW2
public import Minimality.Type24C3One

/-!
# Type 24 on `OB1`: the U-side `C164K` mechanism at `w₄`
(nopert229 notes/OB1-ASSEMBLY.md, section OB1U)

On a U residue side with `φ₄(E₀) < 0` the `C164K` view `kv = h₀ (x₄ - x₆) - h₄ (x₀ - x₆)` is a positive multiple of
`w₄` (both lie in the planes of `236` and `046`): `ob1u_kv_eq_smul_w4`.  So `C164K = κ (z₄ - z₃)(w₄)`, and two exact
vector identities from the Lemma-M decomposition `x₃ - x₀ = s (x₄ - x₀) + t (x₅ - x₀)` (`s < 1` is `P2b`) settle the
two crowns of the `0536` rim `(z₀, z₆, z₃, z₅)` at `w₄` that the U residue letter `FaceUCrownE0W` leaves:
- `s (x₄ - x₃) = (1 - s) (x₃ - x₅) + (s + t - 1) (x₀ - x₅)`: the crown `{0, 3}` above `{6, 5}` gives `C164K > 0`
  (`ob1u_K_pos_of_crown03`);
- `D (x₀ - x₅) = s (h₀ - h₄) (x₆ - x₃) + N (x₅ - x₃) + s kv` (`D = t h₅`, `N = (1 - s) h₀ + s h₄`): the crown
  `{6, 5}` above `{0, 3}` is impossible (`ob1u_not_crown65`).
What is left are adjacent ties of the rim at `w₄` (FALSE for `C164K > 0`: exact U residue sides with the tie
`z₃ = z₅` at `w₄` and `C164K ≤ 0`, nopert229 data/hard/holekit/ob1u_tie.lines), the branch `φ₄(E₀) ≥ 0` (never
sampled on the residue) and the shape sign `b₄ < b₃`; `ob1u_not_open` and `ob1OpenEmpty'_of_partsU` replace
`OB1UPlus` (false at the ties) by the three named Props `OB1UB43`, `OB1UF4`, `OB1UTieW`.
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

/-- The `C164K` view `kv = h₀ (x₄ - x₆) - h₄ (x₀ - x₆)` (parallel to `236` and to `046`). -/
noncomputable def ob1uKv (x : Fin 7 → ℝ³) : ℝ³ := h236 x 0 • (x 4 - x 6) - h236 x 4 • (x 0 - x 6)

theorem ob1u_C164K_eq (x : Fin 7 → ℝ³) : C164K x = ⟪ob1uKv x, x 4 - x 3⟫ := rfl

/-- The two `h236` of the tree agree. -/
theorem ob1u_h236_eq (x : Fin 7 → ℝ³) (v : Fin 7) : Minimality.T24.A20.h236 x v = h236 x v := by
  simp only [Minimality.T24.A20.h236, h236]; ring

/-- `f₇ = f₇(x₁) h` (the facet `236` form is a multiple of the height `h236`). -/
theorem ob1u_f7_eq (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 7 (x v) = F.f 7 (x 1) * h236 x v := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ev := fac_eval F 7 v
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
  have h10 : F.f 7 (x 0) = (omega3 x + 1) * F.f 7 (x 1) := by
    have ev7_3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev7_3
    have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by linarith [eq3 F]
    have hmul : oblX0 x 3 * (F.f 7 (x 0) - (omega3 x + 1) * F.f 7 (x 1)) = 0 := by
      linear_combination -ev7_3 + F.f 7 (x 1) * hb3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha3.ne')
  rw [ev, h10]; dsimp only [h236]; ring

/-- The Lemma-M decomposition with `s < 1` (`P2b`). -/
theorem ob1u_decomp (F : S0xFac 9 s0x_S24 x) (hP : C164EndShape x) :
    ∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) := by
  obtain ⟨s, t, hs, ht, hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have h2 := Minimality.T24.OSpec.dw2_f2 F hdec
  have hN := negN2_pos_of_P2b F hP.2.2
  rw [inner_neg_left, ← F.hN 2 (x 4) (x 3)] at hN
  have hf4 : F.f 2 (x 4) < 0 := F.neg 2 4 (by decide)
  refine ⟨s, t, hs, ?_, ht, hst, hdec⟩
  by_contra hn; push Not at hn
  nlinarith

/-- **`kv` is a positive multiple of `w₄`** (when `φ₄(E₀) < 0`). -/
theorem ob1u_kv_eq_smul_w4 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) :
    ∃ κ : ℝ, 0 < κ ∧ ob1uKv x = κ • a2w4 x F := by
  have T := type24OfFac F
  obtain ⟨_, h0, _, h6, h3⟩ := h236_vals T
  have d4 := Minimality.T24.A20.pencil236_decomp F 4
  have d0 := Minimality.T24.A20.pencil236_decomp F 0
  have d3 := Minimality.T24.A20.pencil236_decomp F 3
  rw [ob1u_h236_eq] at d4 d0 d3
  rw [T.oblX0_zero', Type24.oblX6_zero (x := x), h0] at d0
  rw [h3] at d3
  set U := Minimality.T24.A10.u07 x
  set Y := x 1 - x 2
  set l := faceV3L4 F
  have e1 : 0 < ⟪F.N 4, (x 6 - x 2)⟫ := by
    rw [← F.hN 4 (x 6) (x 2), F.zero 4 6 (by decide)]; linarith [F.neg 4 2 (by decide)]
  have hl : l = ⟪F.N 4, x 3 - x 2⟫ / (⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, (x 6 - x 2)⟫) := rfl
  have hden : ⟪F.N 4, x 3 - x 2⟫ - ⟪F.N 4, (x 6 - x 2)⟫ < 0 := by linarith
  have h1l : 0 < 1 - l := by
    rw [hl, one_sub_div hden.ne]; exact div_pos_of_neg_of_neg (by linarith) hden
  have hw0 : ⟪F.N 4, a2w4 x F⟫ = 0 := by
    rw [a2w4, inner_a236Seg]; change (1 - l) * _ + l * _ = 0; rw [hl]; have hd := hden.ne; field_simp; ring
  have hk0 : ⟪F.N 4, ob1uKv x⟫ = 0 := by
    rw [ob1uKv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← F.hN 4 (x 4) (x 6),
      ← F.hN 4 (x 0) (x 6), F.zero 4 4 (by decide), F.zero 4 6 (by decide), F.zero 4 0 (by decide)]
    ring
  set A := (1 + omega3 x) * oblX0 x 4 - h236 x 4
  set C := (1 + omega3 x) * (oblX6 x 4 - 1) + h236 x 4
  set A' := (1 - l) * oblX0 x 3
  set C' := (1 - l) * oblX6 x 3 + l
  have hkv : ob1uKv x = A • U + C • (x 6 - x 2) := by
    have : ob1uKv x = (1 + omega3 x) • ((x 4 - x 2) - (x 6 - x 2)) - h236 x 4 • ((x 0 - x 2) - (x 6 - x 2)) := by
      rw [ob1uKv, h0]; congr 2 <;> abel
    rw [this, d4, d0]; module
  have hw : a2w4 x F = A' • U + C' • (x 6 - x 2) := by
    rw [a2w4, a236Seg, d3]; change (1 - l) • _ + l • (x 6 - x 2) = _; module
  have hA' : 0 < A' := mul_pos h1l (T.X0_pos (v := 3) (by decide))
  have hA : 0 < A := by
    have e4 := T.eq4
    have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
    have : A = oblX2 x 4 * (1 + omega4 x) := by simp only [A, h236]; linear_combination e4
    rw [this]; exact mul_pos hb4 (by linarith [hC.2.1])
  have ik : A * ⟪F.N 4, U⟫ + C * ⟪F.N 4, (x 6 - x 2)⟫ = 0 := by
    rw [← hk0, hkv, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have iw : A' * ⟪F.N 4, U⟫ + C' * ⟪F.N 4, (x 6 - x 2)⟫ = 0 := by
    rw [← hw0, hw, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  refine ⟨A / A', div_pos hA hA', ?_⟩
  have hC' : C = A / A' * C' := by
    field_simp
    have : (C * A' - A * C') * ⟪F.N 4, (x 6 - x 2)⟫ = 0 := by linear_combination A' * ik - A * iw
    linarith [(mul_eq_zero.mp this).resolve_right e1.ne']
  rw [hkv, hw, smul_add, smul_smul, smul_smul, hC', div_mul_cancel₀ A hA'.ne']

/-- **Crown `{0, 3}` over `{6, 5}` at `w₄` gives `C164K > 0`.** -/
theorem ob1u_K_pos_of_crown03 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0)
    (h03 : ⟪x 5, a2w4 x F⟫ < ⟪x 3, a2w4 x F⟫) (h05 : ⟪x 5, a2w4 x F⟫ < ⟪x 0, a2w4 x F⟫) :
    0 < C164K x := by
  obtain ⟨s, t, hs, hs1, _, hst, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ob1u_kv_eq_smul_w4 F hC hf4
  have hid : s • (x 4 - x 3) = (1 - s) • (x 3 - x 5) + (s + t - 1) • (x 0 - x 5) := by
    have : x 3 = x 0 + (s • (x 4 - x 0) + t • (x 5 - x 0)) := by rw [← hdec]; abel
    rw [this]; module
  have hz0 := congrArg (fun y => ⟪y, a2w4 x F⟫) hid
  simp only [inner_add_left, real_inner_smul_left, inner_sub_left] at hz0
  rw [ob1u_C164K_eq, hk, real_inner_smul_left, real_inner_comm, inner_sub_left]
  have : 0 < s * (⟪x 4, a2w4 x F⟫ - ⟪x 3, a2w4 x F⟫) := by
    have p1 := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr h03)
    have p2 := mul_pos (by linarith : (0 : ℝ) < s + t - 1) (sub_pos.mpr h05)
    linarith
  exact mul_pos hκ (pos_of_mul_pos_right this hs.le)

/-- **Crown `{6, 5}` over `{0, 3}` at `w₄` is impossible.** -/
theorem ob1u_not_crown65 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hP : C164EndShape x)
    (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) (hN3 : 0 < ⟪F.N 3, a2u x⟫)
    (h63 : ⟪x 3, a2w4 x F⟫ < ⟪x 6, a2w4 x F⟫) (h53 : ⟪x 3, a2w4 x F⟫ < ⟪x 5, a2w4 x F⟫)
    (h05 : ⟪x 0, a2w4 x F⟫ < ⟪x 5, a2w4 x F⟫) : False := by
  have T := type24OfFac F
  obtain ⟨s, t, hs, hs1, ht, _, hdec⟩ := ob1u_decomp F hP
  obtain ⟨κ, hκ, hk⟩ := ob1u_kv_eq_smul_w4 F hC hf4
  have hh0 : 0 < h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
  have hh4 : 0 < h236 x 4 := h236_pos_of_fac F (v := 4) (by decide)
  have hh5 : 0 < h236 x 5 := h236_pos_of_fac F (v := 5) (by decide)
  have h40 : h236 x 4 < h236 x 0 := h236_lt_of_phi3u F hN3
  -- `t h₅ = D` from the facet-`236` form along the decomposition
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
  have p1 := mul_pos (by rw [← hD]; exact mul_pos ht hh5 : (0 : ℝ) < (t + s - 1) * h236 x 0 - s * h236 x 4)
    (sub_pos.mpr h05)
  have p2 := mul_pos (mul_pos hs (sub_pos.mpr h40)) (sub_pos.mpr h63)
  have p3 := mul_pos (by nlinarith : (0 : ℝ) < (1 - s) * h236 x 0 + s * h236 x 4) (sub_pos.mpr h53)
  have p4 := mul_pos hs hkw
  linarith

/-- Adjacent ties of the `0536` rim `(z₀, z₆, z₃, z₅)` at `w₄`. -/
def OB1UTieAtW4 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6, a2w4 x F⟫ = ⟪x 0, a2w4 x F⟫ ∨ ⟪x 3, a2w4 x F⟫ = ⟪x 6, a2w4 x F⟫ ∨
    ⟪x 5, a2w4 x F⟫ = ⟪x 3, a2w4 x F⟫ ∨ ⟪x 0, a2w4 x F⟫ = ⟪x 5, a2w4 x F⟫

/-- **The `w₄` mechanism:** on a U residue side with the `c0164` end shape and `φ₄(E₀) < 0`, `C164K > 0` or the
`0536` rim has an adjacent tie at `w₄`.  (Only the letter `¬ (φ₄(E₀) < 0 ∧ CpDepthOK … at w₄)` of
`FaceUCrownE0W` and `φ₃(u) > 0` are used.) -/
theorem ob1u_K_pos_or_tie (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hu : OB1URes x F) (hP : C164EndShape x)
    (hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0) : 0 < C164K x ∨ OB1UTieAtW4 x F := by
  have hL : ¬ CpDepthOK ⟪x 0, a2w4 x F⟫ ⟪x 6, a2w4 x F⟫ ⟪x 3, a2w4 x F⟫ ⟪x 5, a2w4 x F⟫ :=
    fun h => hu.2.2.2.1 ⟨hf4, h⟩
  by_cases hT : OB1UTieAtW4 x F
  · exact Or.inr hT
  left
  simp only [OB1UTieAtW4, not_or] at hT
  obtain ⟨t1, t2, t3, t4⟩ := hT
  by_contra hK
  exact hL ⟨t1, t2, t3, t4, fun ⟨_, b, c, d⟩ => ob1u_not_crown65 F hC hP hf4 hu.2.1 b c d,
    fun ⟨_, _, c, d⟩ => hK (ob1u_K_pos_of_crown03 F hC hP hf4 c d)⟩

/-! ## What replaces `OB1UPlus`

`OB1UPlus` (Type24OB1Fix) is FALSE: exact U residue sides with `C164EndShape`, `φ₄(E₀) < 0`, the tie `z₃ = z₅` at
`w₄` and `C164K ≤ 0` (nopert229 data/hard/holekit/ob1u_tie.lines; none of them is open).  The U side step is
therefore split by `ob1u_K_pos_or_tie` into three named Props. -/

/-- **[OPEN] Shape sign `b₄ < b₃`** on a U residue side with the `c0164` end shape (affine; SAMPLED). -/
def OB1UB43 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → OB1URes x F → C164EndShape x → oblX2 x 4 < oblX2 x 3

/-- **[OPEN] The branch `φ₄(E₀) ≥ 0`** of a U residue side with the end shape: `C164K > 0` or the side is not open
(the branch never occurs on the sampled residue). -/
def OB1UF4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → 0 ≤ ⟪F.N 4, x 3 - x 2⟫ → 0 < C164K x ∨ ¬ OB1SideOpen' x F

/-- **[OPEN] Ties at `w₄`:** a U residue side with the end shape, `φ₄(E₀) < 0`, an adjacent tie of the `0536` rim at
`w₄` and `C164K ≤ 0` is not open (EXACT on the 1271 tie points: closed by `B0t2IntHyp`, `P5GermHyp` or
`C164EndHyp'`). -/
def OB1UTieW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → ⟪F.N 4, x 3 - x 2⟫ < 0 → OB1UTieAtW4 x F → C164K x ≤ 0 → ¬ OB1SideOpen' x F

/-- **A U side is never open**, given `OB1UB43`, `OB1UF4`, `OB1UTieW`, `OB1UMinus`, `OB1UTie`. -/
theorem ob1u_not_open (hB : OB1UB43) (hF : OB1UF4) (hW : OB1UTieW) (hM : OB1UMinus) (hT : OB1UTie)
    (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x) (hA : A236E x F) (hu : OB1URes x F) :
    ¬ OB1SideOpen' x F := by
  by_cases hE : C164EndShape x
  · have key : 0 < C164K x ∨ ¬ OB1SideOpen' x F := by
      by_cases hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0
      · rcases ob1u_K_pos_or_tie F hC hu hE hf4 with h | h
        · exact Or.inl h
        · by_cases hK : 0 < C164K x
          · exact Or.inl hK
          · exact Or.inr (hW x F hC hO hA hu hE hf4 h (not_lt.mp hK))
      · exact hF x F hC hO hA hu hE (not_lt.mp hf4)
    rcases key with hK | hno
    · have hS : C164KShape x :=
        ⟨hE.1, hB x F hC hu hE, hE.2.1, hE.2.2, (h236_lt_of_phi3u F hu.2.1).le, hK⟩
      by_cases hD : C164Dist2 x
      · exact fun o => o.2.2.1 (c164EndHyp'_of_C164K F hS hD)
      · exact hT x F hC hO hA hu hS hD
    · exact hno
  · exact hM x F hC hO hA hu hE

/-- **Reduction of `OB1OpenEmpty'` without `OB1UPlus`.** -/
theorem ob1OpenEmpty'_of_partsU (hB : OB1UB43) (hF : OB1UF4) (hW : OB1UTieW) (hM : OB1UMinus) (hT : OB1UTie)
    (hEE : OB1EEOpenEmpty) (hV : OB1VOpenEmpty) : OB1OpenEmpty' := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  rcases r with hE | hu | hv
  · rcases r' with hE' | hu' | hv'
    · exact hEE x F hC hO hA hA' hE hE' o o'
    · exact ob1u_not_open hB hF hW hM hT (Sym.sym24 F) hC' hO' hA' hu' o'
    · exact hV x F hC hO hA hA' (Or.inl hE) (Or.inr (Or.inr hv')) (Or.inr hv') o o'
  · exact ob1u_not_open hB hF hW hM hT F hC hO hA hu o
  · exact hV x F hC hO hA hA' (Or.inr (Or.inr hv)) r' (Or.inl hv) o o'

theorem openOB1_of_partsU (hB : OB1UB43) (hF : OB1UF4) (hW : OB1UTieW) (hM : OB1UMinus) (hT : OB1UTie)
    (hEE : OB1EEOpenEmpty) (hV : OB1VOpenEmpty) : OpenOB1 :=
  openOB1_of_openEmpty' (ob1OpenEmpty'_of_partsU hB hF hW hM hT hEE hV)

end Minimality.T24.Cell
