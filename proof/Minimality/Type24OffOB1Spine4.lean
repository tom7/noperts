module

public import Minimality.Type24OffOB1Spine2
public import Minimality.Type24OffOB1R25z

/-!
# Type 24 off-`OB1`: the `B1T` face chord on the `X6` side (job SPINE4)

nopert229 notes/SPINE-TABLE.md sections SPINE3 and SPINE4.

On the corner tie `B1T` (`s < 1`, `h6hi`, `¬ HlexB1`, `TieB1`, decomposition `x 3 - x 0 = s e4 + t e5`) with the
`X6` letter `f3 (x 6) < f3 (x 2)`, the face chord on `0345` with chord `0-3` holds at
`u = |e5|^2 e4 - <e4, e5> e5` (rim `0 3 6` or `0 3 6 1`, middles `4`, `5`, far vertex `6`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Q45
  Minimality.T24.Mer Minimality.T24.Sym

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- The view `u = |e5|^2 e4 - <e4, e5> e5` (in the plane of `0345`, perpendicular to `e5`). -/
noncomputable def sp4U (x : Fin 7 → ℝ³) : ℝ³ :=
  ⟪x 5 - x 0, x 5 - x 0⟫ • (x 4 - x 0) - ⟪x 4 - x 0, x 5 - x 0⟫ • (x 5 - x 0)

theorem sp4_inner (x : Fin 7 → ℝ³) (w : ℝ³) : ⟪w, sp4U x⟫ =
    ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪w, x 4 - x 0⟫ - ⟪x 4 - x 0, x 5 - x 0⟫ * ⟪w, x 5 - x 0⟫ := by
  unfold sp4U
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]

theorem sp4_cross_ne (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (h4 : 0 < ⟪F.N 4, u⟫) (h8 : 0 < ⟪F.N 8, u⟫) :
    cross u (x 3 - x 0) ≠ 0 := by
  intro h0
  have hh := r25z_cross_cross_eq u (x 3 - x 0) (F.N 4)
  have hh2 := r25z_cross_cross_eq u (x 3 - x 0) (F.N 8)
  have z : cross (0 : ℝ³) (F.N 4) = 0 := by simp [cross]
  rw [h0, z] at hh
  have e4 : ⟪x 3 - x 0, F.N 4⟫ < 0 := by
    rw [real_inner_comm, F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 3 (by decide)]
  have e8 : 0 < ⟪x 3 - x 0, F.N 8⟫ := by
    rw [real_inner_comm, F.inner_sub, F.zero 8 3 (by decide)]; linarith [F.neg 8 0 (by decide)]
  have c4 : ⟪u, F.N 4⟫ = ⟪F.N 4, u⟫ := real_inner_comm _ _
  have c8 : ⟪u, F.N 8⟫ = ⟪F.N 8, u⟫ := real_inner_comm _ _
  rw [c4] at hh
  generalize x 3 - x 0 = e at hh e4 e8
  have := congrArg (fun v => ⟪v, F.N 8⟫) hh
  simp only [inner_zero_left, inner_sub_left, real_inner_smul_left] at this
  rw [c8] at this
  nlinarith [mul_pos h4 e8, mul_pos_of_neg_of_neg e4 (neg_neg_of_pos h8)]

/-- **Engine, rim `0 3 6`**: any view `u` in the plane of `0345` with the facet letters of the rim. -/
theorem sp4_fcv_k3 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hN3 : ⟪F.N 3, u⟫ = 0)
    (hN1 : ⟪F.N 1, u⟫ < 0) (hN7 : ⟪F.N 7, u⟫ < 0) (hN8 : 0 < ⟪F.N 8, u⟫) (hN4 : 0 < ⟪F.N 4, u⟫)
    (hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • u)
    (h03 : ⟪x 0, u⟫ < ⟪x 3, u⟫) (h36 : ⟪x 3, u⟫ < ⟪x 6, u⟫)
    (hfar : ⟪F.N 3, cross (x 3 - x 0) (x 6 - x 0)⟫ ≠ 0) : FaceChordView F 3 := by
  have r0 : r25zRim36 0 = 0 := rfl
  have r1 : r25zRim36 1 = 3 := rfl
  have r2 : r25zRim36 2 = 6 := rfl
  have a01 : (0 : ZMod 3) + 1 = 1 := rfl
  refine faceChordView_of_rimCert_cr (k := 3) (by norm_num) F 3 u r25zRim36 0
    r25zTn36 r25zTp36 r25zSp36 r25z_cert36 hN3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases r25z_zmod3 i with rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN1, hN4⟩
  · rw [a01, r0, r1]; exact sp4_cross_ne F u hN4 hN8
  · intro q hq hqr
    rw [a01, r0, r1]
    exact hmid q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij
    rcases r25z_zmod3 i with rfl | rfl | rfl <;> rcases r25z_zmod3 j with rfl | rfl | rfl
    all_goals simp only [r0, r1, r2] at hij ⊢
    all_goals first | (exfalso; linarith)
  · refine Or.inl (r25z_strictUnimodal_three _ ?_ ?_ ?_)
    · simp only [r0, r1]; exact h03.ne
    · simp only [r1, r2]; exact h36.ne
    · simp only [r2, r0]; exact (h03.trans h36).ne'
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases r25z_zmod3 m with rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
    · rw [r2]; exact hfar


/-- **Engine, rim `0 3 6 1`.** -/
theorem sp4_fcv_k4 (F : S0xFac 9 s0x_S24 x) (u : ℝ³) (hN3 : ⟪F.N 3, u⟫ = 0)
    (hN1 : 0 < ⟪F.N 1, u⟫) (hN0 : ⟪F.N 0, u⟫ < 0) (hN5 : ⟪F.N 5, u⟫ < 0) (hN7 : ⟪F.N 7, u⟫ < 0)
    (hN8 : 0 < ⟪F.N 8, u⟫) (hN4 : 0 < ⟪F.N 4, u⟫)
    (hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • u)
    (h03 : ⟪x 0, u⟫ < ⟪x 3, u⟫) (h36 : ⟪x 3, u⟫ < ⟪x 6, u⟫)
    (h10 : ⟪x 1, u⟫ ≠ ⟪x 0, u⟫) (h13 : ⟪x 1, u⟫ ≠ ⟪x 3, u⟫) (h16 : ⟪x 1, u⟫ ≠ ⟪x 6, u⟫)
    (hf : F.f 3 (x 6) < F.f 3 (x 1))
    (hfar : ⟪F.N 3, cross (x 3 - x 0) (x 6 - x 0)⟫ ≠ 0) : FaceChordView F 3 := by
  have r0 : r25zRim6 0 = 0 := rfl
  have r1 : r25zRim6 1 = 3 := rfl
  have r2 : r25zRim6 2 = 6 := rfl
  have r3 : r25zRim6 3 = 1 := rfl
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  refine faceChordView_of_rimCert_cr (k := 4) (by norm_num) F 3 u r25zRim6 0
    r25zTn6 r25zTp6 r25zSp6 r25z_cert6 hN3 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · exact absurd rfl hi
    · exact ⟨hN7, hN8⟩
    · exact ⟨hN5, hN1⟩
    · exact ⟨hN0, hN1⟩
  · rw [a01, r0, r1]; exact sp4_cross_ne F u hN4 hN8
  · intro q hq hqr
    rw [a01, r0, r1]
    exact hmid q hq (fun h => hqr 0 (by rw [r0]; exact h)) (fun h => hqr 1 (by rw [r1]; exact h))
  · intro i j hij
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl
    all_goals simp only [r0, r1, r2, r3] at hij ⊢
    all_goals first | (exfalso; linarith) | (exfalso; apply h10; linarith) |
      (exfalso; apply h13; linarith) | (exfalso; apply h16; linarith)
  · refine Or.inl (strictUnimodal_four_of_adj _ ?_ ?_ ?_)
    · intro i
      rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [a01, a12, a23, a30, r0, r1, r2, r3]
      · exact h03.ne
      · exact h36.ne
      · exact h16.symm
      · exact h10
    · exact Or.inl (by simp only [r0, r1]; exact h03)
    · exact Or.inr (Or.inr (Or.inl (by simp only [r1, r2]; exact h36)))
  · rw [a01, r0, r1]
    refine ⟨2, by rw [r2]; decide, ?_, Or.inl ?_⟩
    · intro m hm hmT
      rcases zmod4_cases m with rfl | rfl | rfl | rfl
      · exact absurd (by decide) hmT
      · exact absurd (by decide) hmT
      · exact absurd rfl hm
      · rw [r2, r3]; exact hf
    · rw [r2]; exact hfar


/-! ## The derived letters -/

theorem sp4_N_e4 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h4 : 4 ∈ s0x_S24 t) (h0 : 0 ∈ s0x_S24 t) :
    ⟪F.N t, x 4 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero t 4 h4, F.zero t 0 h0, sub_self]

theorem sp4_N_e5 (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h4 : 5 ∈ s0x_S24 t) (h0 : 0 ∈ s0x_S24 t) :
    ⟪F.N t, x 5 - x 0⟫ = 0 := by
  rw [F.inner_sub, F.zero t 5 h4, F.zero t 0 h0, sub_self]

theorem sp4_N3u (F : S0xFac 9 s0x_S24 x) : ⟪F.N 3, sp4U x⟫ = 0 := by
  rw [sp4_inner, sp4_N_e4 F 3 (by decide) (by decide), sp4_N_e5 F 3 (by decide) (by decide)]
  ring

theorem sp4_t_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < t := by
  have h := congrArg (fun v => ⟪F.N 4, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, sp4_N_e4 F 4 (by decide) (by decide), F.inner_sub,
    F.zero 4 0 (by decide)] at h
  have a := F.neg 4 3 (by decide)
  have b := F.neg 4 5 (by decide)
  by_contra hc
  push_neg at hc
  nlinarith

theorem sp4_s_pos (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < s := by
  have h := congrArg (fun v => ⟪F.N 2, v⟫) hd
  simp only [inner_add_right, real_inner_smul_right, sp4_N_e5 F 2 (by decide) (by decide), F.inner_sub,
    F.zero 2 0 (by decide)] at h
  have a := F.neg 2 3 (by decide)
  have b := F.neg 2 4 (by decide)
  by_contra hc
  push_neg at hc
  nlinarith

/-- `c = ⟪e4, e5⟫ > 0` from `¬ HlexB1` and the tie. -/
theorem sp4_c_pos (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) : 0 < ⟪x 4 - x 0, x 5 - x 0⟫ := by
  have h4 : x 4 - x 0 ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have hee : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr h4
  by_contra hc
  push_neg at hc
  apply hnH
  refine ⟨4, by simp, 0, by simp, ?_⟩
  rcases lt_or_eq_of_le hc with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hee⟩

theorem sp4_x6x4 (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪x 6 - x 4, x 5 - x 0⟫ = 0 ∧ 0 ≤ ⟪x 6 - x 4, x 4 - x 0⟫ := by
  have e5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0 := by
    rw [inner_sub_left]; linarith [hT.2]
  refine ⟨e5, ?_⟩
  by_contra hc
  push_neg at hc
  apply hnH
  refine ⟨4, by simp, 6, by simp, Or.inr ⟨?_, ?_⟩⟩
  · rw [← neg_sub, inner_neg_left, e5, neg_zero]
  · rw [← neg_sub, inner_neg_left]; linarith

theorem sp4_P_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪x 5 - x 0, x 5 - x 0⟫ :=
  real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))

theorem sp4_N4u (F : S0xFac 9 s0x_S24 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) : 0 < ⟪F.N 4, sp4U x⟫ := by
  have h5 : ⟪F.N 4, x 5 - x 0⟫ = F.f 4 (x 5) := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; ring
  rw [sp4_inner, sp4_N_e4 F 4 (by decide) (by decide), h5]
  have := F.neg 4 5 (by decide)
  nlinarith

theorem sp4_e5u (x : Fin 7 → ℝ³) : ⟪x 5 - x 0, sp4U x⟫ = 0 := by
  rw [sp4_inner, real_inner_comm (x 5 - x 0) (x 4 - x 0)]; ring

/-- `Γ = ⟪e4, u⟫ > 0`. -/
theorem sp4_gamma_pos (F : S0xFac 9 s0x_S24 x) (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) :
    0 < ⟪x 4 - x 0, sp4U x⟫ := by
  have hP := sp4_P_pos F
  have hu : sp4U x ≠ 0 := by
    intro h0
    have := sp4_N4u F hc
    rw [h0, inner_zero_right] at this
    exact lt_irrefl _ this
  have huu : 0 < ⟪sp4U x, sp4U x⟫ := real_inner_self_pos.mpr hu
  have h1 : ⟪sp4U x, x 5 - x 0⟫ = 0 := by rw [real_inner_comm]; exact sp4_e5u x
  have h2 : ⟪sp4U x, x 4 - x 0⟫ = ⟪x 4 - x 0, sp4U x⟫ := real_inner_comm _ _
  have key : ⟪sp4U x, sp4U x⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 4 - x 0, sp4U x⟫ := by
    rw [sp4_inner x (sp4U x), h1, h2]; ring
  rw [key] at huu
  exact pos_of_mul_pos_right huu hP.le

theorem sp4_z3 {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 0, sp4U x⟫ = s * ⟪x 4 - x 0, sp4U x⟫ := by
  rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left, sp4_e5u]; ring

theorem sp4_z6 (F : S0xFac 9 s0x_S24 x) (hnH : ¬ HlexB1 x) (hT : Q45TieLocusB1 x) :
    ⟪x 4 - x 0, sp4U x⟫ ≤ ⟪x 6 - x 0, sp4U x⟫ := by
  have h := sp4_x6x4 hnH hT
  have hP := sp4_P_pos F
  have e : x 6 - x 0 = (x 6 - x 4) + (x 4 - x 0) := by abel
  have : ⟪x 6 - x 4, sp4U x⟫ = ⟪x 5 - x 0, x 5 - x 0⟫ * ⟪x 6 - x 4, x 4 - x 0⟫ := by
    rw [sp4_inner, h.1]; ring
  rw [e, inner_add_left, this]
  nlinarith [mul_nonneg hP.le h.2]


theorem sp4_mid4 (x0 x3 x4 x5 : ℝ³) (s t c P H : ℝ)
    (hd : x3 - x0 = s • (x4 - x0) + t • (x5 - x0)) (hH : H = s * c + t * P) (hH0 : H ≠ 0) :
    x4 = x0 + (c / H) • (x3 - x0) + (t / H) • (P • (x4 - x0) - c • (x5 - x0)) := by
  rw [hd]
  match_scalars <;> field_simp <;> linarith

theorem sp4_mid5 (x0 x3 x4 x5 : ℝ³) (s t c P H : ℝ)
    (hd : x3 - x0 = s • (x4 - x0) + t • (x5 - x0)) (hH : H = s * c + t * P) (hH0 : H ≠ 0) :
    x5 = x0 + (P / H) • (x3 - x0) + (-s / H) • (P • (x4 - x0) - c • (x5 - x0)) := by
  rw [hd]
  match_scalars <;> field_simp <;> linarith

/-- **`B1TLet`**: the letters of the `B1T` face chord that SPINE4 does not derive.
* `c < H3`, `P < H3` with `c = <e4, e5>`, `P = |e5|^2`, `H3 = <x 3 - x 0, e5>` (the cone arguments at the vertices
  `4` and `5`; the second one uses `X6`): these give the middles `4`, `5` of `03`;
* the foot of `x 6` is off the line `03` (special position otherwise);
* the facet letters of the rim at `u`: `236` down, `346` up, and either rim `0 3 6` (`016` down) or rim `0 3 6 1`
  (`016` up, `012`, `126` down, `f6 < f1`, and the depth of `1` off those of `0`, `3`, `6`). -/
def B1TLet {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 4 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ ∧ ⟪x 5 - x 0, x 5 - x 0⟫ < ⟪x 3 - x 0, x 5 - x 0⟫ ∧
  ⟪F.N 3, cross (x 3 - x 0) (x 6 - x 0)⟫ ≠ 0 ∧ ⟪F.N 7, sp4U x⟫ < 0 ∧ 0 < ⟪F.N 8, sp4U x⟫ ∧
  (⟪F.N 1, sp4U x⟫ < 0 ∨
    (0 < ⟪F.N 1, sp4U x⟫ ∧ ⟪F.N 0, sp4U x⟫ < 0 ∧ ⟪F.N 5, sp4U x⟫ < 0 ∧ F.f 3 (x 6) < F.f 3 (x 1) ∧
      ⟪x 1, sp4U x⟫ ≠ ⟪x 0, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 3, sp4U x⟫ ∧ ⟪x 1, sp4U x⟫ ≠ ⟪x 6, sp4U x⟫))

/-- **SPINE4: on `B1T` with `X6`, the letters `B1TLet` give `FaceChordView F 3`** (chord `0-3` of `0345` at
`u = |e5|^2 e4 - <e4, e5> e5`; the derived letters are `c > 0`, `s, t > 0`, `<N3, u> = 0`, `<N4, u> > 0`, `Γ > 0`,
`z0 < z3 < z4 <= z6`, and the middles from `c < H3`, `P < H3`). -/
theorem sp4_faceChordView (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs1 : s < 1) (hnH : ¬ HlexB1 x)
    (hT : Q45TieLocusB1 x) (_hX6 : F.f 3 (x 6) < F.f 3 (x 2)) (hL : B1TLet F) : FaceChordView F 3 := by
  obtain ⟨hH3c, hH35, hcr, hN7, hN8, hrim⟩ := hL
  have hs := sp4_s_pos F hd
  have ht := sp4_t_pos F hd
  have hc := sp4_c_pos F hnH
  have hP := sp4_P_pos F
  have hG := sp4_gamma_pos F hc
  have hN4 := sp4_N4u F hc
  have hN3 := sp4_N3u F
  have hz3 := sp4_z3 hd
  have hz6 := sp4_z6 F hnH hT
  have hH : ⟪x 3 - x 0, x 5 - x 0⟫ = s * ⟪x 4 - x 0, x 5 - x 0⟫ + t * ⟪x 5 - x 0, x 5 - x 0⟫ := by
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hHpos : 0 < ⟪x 3 - x 0, x 5 - x 0⟫ := hc.trans hH3c
  have i3 : ⟪x 3 - x 0, sp4U x⟫ = ⟪x 3, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have i4 : ⟪x 4 - x 0, sp4U x⟫ = ⟪x 4, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have i6 : ⟪x 6 - x 0, sp4U x⟫ = ⟪x 6, sp4U x⟫ - ⟪x 0, sp4U x⟫ := inner_sub_left _ _ _
  have h03 : ⟪x 0, sp4U x⟫ < ⟪x 3, sp4U x⟫ := by nlinarith
  have h36 : ⟪x 3, sp4U x⟫ < ⟪x 6, sp4U x⟫ := by nlinarith
  have hmid : ∀ q ∈ s0x_S24 3, q ≠ 0 → q ≠ 3 → ∃ s δ : ℝ, 0 < s ∧ s < 1 ∧ δ ≠ 0 ∧
      x q = x 0 + s • (x 3 - x 0) + δ • sp4U x := by
    intro q hq hq0 hq3
    have hq' : q = 4 ∨ q = 5 := by revert q; decide
    rcases hq' with rfl | rfl
    · exact ⟨_, _, div_pos hc hHpos, (div_lt_one hHpos).mpr hH3c, (div_pos ht hHpos).ne',
        sp4_mid4 (x 0) (x 3) (x 4) (x 5) s t _ _ _ hd hH hHpos.ne'⟩
    · exact ⟨_, _, div_pos hP hHpos, (div_lt_one hHpos).mpr hH35,
        (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hHpos).ne,
        sp4_mid5 (x 0) (x 3) (x 4) (x 5) s t _ _ _ hd hH hHpos.ne'⟩
  rcases hrim with hN1 | ⟨hN1, hN0, hN5, hf, h10, h13, h16⟩
  · exact sp4_fcv_k3 F (sp4U x) hN3 hN1 hN7 hN8 hN4 hmid h03 h36 hcr
  · exact sp4_fcv_k4 F (sp4U x) hN3 hN1 hN0 hN5 hN7 hN8 hN4 hmid h03 h36 h10 h13 h16 hf hcr

/-- **`B1TCut`**: the letters `B1TLet` fail on `B1T` with `X6`. -/
def B1TCut {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ s t : ℝ, x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) → s < 1 → ¬ HlexB1 x → Q45TieLocusB1 x →
    F.f 3 (x 6) < F.f 3 (x 2) → ¬ B1TLet F

/-- **On the hole, `B1TCut` holds on both sides** (`F` and, through `π24`, `sym24 F`). -/
theorem b1tCut_of_hole {F : S0xFac 9 s0x_S24 x} (hF : Minimality.T24.Stmt.HoleFull x F) :
    B1TCut F ∧ B1TCut (Sym.sym24 F) := by
  have hA : ¬ Gen.AnyFaceChord F := hF.1.2.2.1
  refine ⟨fun s t hd hs hnH hT hX hL => hA ⟨3, sp4_faceChordView F hd hs hnH hT hX hL⟩, ?_⟩
  intro s t hd hs hnH hT hX hL
  exact hA ⟨_, faceChordView_sym F (sp4_faceChordView (Sym.sym24 F) hd hs hnH hT hX hL)⟩

end Minimality.T24.OSpec
