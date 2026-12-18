module

public import Minimality.LeafB

@[expose] public section

set_option autoImplicit false

/-!
# LeafBUV: Part 11 (`U, V >= 0`) split into named Props (Astra A136)

`Part11_UV` follows from `Part11a_Double`, `Part11b_Walls`, `Part11c_Open`, `Part11d_Single`
(`part11_of`).  All four are stated in one frame over the context `UVCtx` (the `A100.LeafHyp` data with the
mirror-stable form of the `J8'` field, plus `WW <= 0` in both frames, `U, V >= 0` and both `¬Sig36`);
the reflected versions are obtained by `uvctx_mirror` (the `pi24` transport as in `LeafB.pw_mirror`).
-/

namespace Minimality.LeafB

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.TailK2Close Minimality.T24.Corner

variable {x : Fin 7 → ℝ³}

/-! ### scalar names (Astra's `Dg4, Dg5, Ng2, Mg2, P`) -/

/-- `Dg4 = (x4 - C).N = (x4 - x6).(x5 - x0)`. -/
noncomputable def Dg4 (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 6, x 5 - x 0⟫
/-- `Dg5 = (x5 - B).M = (x5 - x2).(x4 - x0)`. -/
noncomputable def Dg5 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 2, x 4 - x 0⟫
/-- `Ng2 = |x5 - x0|^2`. -/
noncomputable def Ng2 (x : Fin 7 → ℝ³) : ℝ := ⟪x 5 - x 0, x 5 - x 0⟫
/-- `Mg2 = |x4 - x0|^2`. -/
noncomputable def Mg2 (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 4 - x 0⟫
/-- `P = M.N = (x4 - x0).(x5 - x0)`. -/
noncomputable def Pg (x : Fin 7 → ℝ³) : ℝ := ⟪x 4 - x 0, x 5 - x 0⟫

theorem D4_pi24 (x : Fin 7 → ℝ³) : Dg4 (x ∘ Sym.pi24) = Dg5 x := by
  simp only [Dg4, Dg5, Function.comp_apply, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6, Sym.pi24_0]
theorem D5_pi24 (x : Fin 7 → ℝ³) : Dg5 (x ∘ Sym.pi24) = Dg4 x := by
  simp only [Dg4, Dg5, Function.comp_apply, Sym.pi24_4, Sym.pi24_5, Sym.pi24_2, Sym.pi24_0]
theorem N2_pi24 (x : Fin 7 → ℝ³) : Ng2 (x ∘ Sym.pi24) = Mg2 x := by
  simp only [Ng2, Mg2, Function.comp_apply, Sym.pi24_5, Sym.pi24_0]
theorem M2_pi24 (x : Fin 7 → ℝ³) : Mg2 (x ∘ Sym.pi24) = Ng2 x := by
  simp only [Ng2, Mg2, Function.comp_apply, Sym.pi24_4, Sym.pi24_0]
theorem PP_pi24 (x : Fin 7 → ℝ³) : Pg (x ∘ Sym.pi24) = Pg x := by
  simp only [Pg, Function.comp_apply, Sym.pi24_4, Sym.pi24_5, Sym.pi24_0]
  exact real_inner_comm _ _

/-! ### the frame-stable leaf context -/

/-- `A100.LeafHyp` with `J8 >= 0`, `J8 (sym24 F) >= 0` replaced by the raw rows `N8.(x2 - x1) >= 0` and
`N6.(x6 - x1) >= 0` (`j8`, `j6`; `J8 F >= 0 <-> j8`, and `J8 (sym24 F) >= 0` gives `j6` as in `PW`), which swap under
the mirror, so the context transports to the `pi24` frame without `sym24 (sym24 F)`. -/
structure LH (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop where
  cr : CoreRestDomain x F s t
  q1 : Yf x 3 1 ≤ 1
  r1 : Yf x 3 2 ≤ 1
  res : U36g.Residue236 F
  p4 : Res236K.P4 x ≤ 0
  p5 : Res236K.P5 x ≤ 0
  j8 : 0 ≤ ⟪F.N 8, x 2 - x 1⟫
  j6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫
  s1 : s < 1
  t1 : t < 1
  oA : ¬ EdgeOrbitMirror.OrientA x s
  oB : ¬ EdgeOrbitMirror.OrientB x t
  pm : oblX0 x 3 ≤ max (oblX0 x 4) (oblX0 x 5)
  p1 : oblX0 x 3 < 1
  tau : A65.tau x ≤ 0

theorem lh_of_leaf {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : A100.LeafHyp x F s t) : LH x F s t := by
  obtain ⟨hCR, hq, hr, hRes, hP4, hP5, hJ, hJ', hs1, ht1, hA, hB, hm, hp, hτ⟩ := h
  have hj8 : 0 ≤ ⟪F.N 8, x 2 - x 1⟫ := by
    have := j6_sym_of_j8 F hJ
    exact this
  exact ⟨hCR, hq, hr, hRes, hP4, hP5, hj8, A95.j6_of_j8mirror F hJ', hs1, ht1, hA, hB, hm, hp, hτ⟩

theorem orientB_of_mirror {t : ℝ} (h : EdgeOrbitMirror.OrientA (x ∘ Sym.pi24) t) :
    EdgeOrbitMirror.OrientB x t := by
  unfold EdgeOrbitMirror.OrientA at h
  rw [EdgeOrbitMirror.VV_pi24] at h
  unfold EdgeOrbitMirror.OrientB
  simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_1, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5,
    Sym.pi24_6, Sym.oblX0_comp_pi24, Sym.oblX6_comp_pi24] at h
  exact h

theorem lh_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : LH x F s t) : LH (x ∘ Sym.pi24) (Sym.sym24 F) t s := by
  obtain ⟨hCR, hq, hr, hRes, hP4, hP5, hJ, hj6, hs1, ht1, hA, hB, hm, hp, hτ⟩ := h
  have hCR' := G13Assembly2.coreRest_mirror hCR (G10DUWire.notRupert_of_coreRest hCR)
  obtain ⟨-, y31, y32⟩ := G13Q.yf_pi24_swapQ F 3 3 rfl
  have o3 : oblX0 (x ∘ Sym.pi24) 3 = oblX0 x 3 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_3]
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_4]
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]
  refine ⟨hCR', by rw [y31]; exact hr, by rw [y32]; exact hq, (A20Mirror.residue236_iff_pi24 F).2 hRes, ?_, ?_, (hj6 : 0 ≤ ⟪F.N 6, x 6 - x 1⟫),
    (hJ : 0 ≤ ⟪F.N 8, x 2 - x 1⟫), ht1, hs1, fun hO => hB (orientB_of_mirror hO), fun hO => hA (orientA_of_mirror hO),
    by rw [o3, o4, o5, max_comm]; exact hm, by rw [o3]; exact hp, by rw [tau_pi24]; exact hτ⟩
  · show Res236K.P4 (x ∘ Sym.pi24) ≤ 0
    have : Res236K.P4 (x ∘ Sym.pi24) = Res236K.P5 x := by
      simp only [Res236K.P4, Res236K.P5, Function.comp_apply, Sym.pi24_4, Sym.pi24_0, Sym.pi24_3,
        Sym.pi24_6]
    rw [this]; exact hP5
  · have : Res236K.P5 (x ∘ Sym.pi24) = Res236K.P4 x := by
      simp only [Res236K.P4, Res236K.P5, Function.comp_apply, Sym.pi24_5, Sym.pi24_0, Sym.pi24_3,
        Sym.pi24_2]
    rw [this]; exact hP4

/-! ### the context and its mirror -/

/-- The common context of Part 11: leaf data, `RecipOK` fails in both frames (`W <= 0`), `U, V >= 0`, both `¬Sig36`. -/
def UVCtx (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  LH x F s t ∧ WW x ≤ 0 ∧ WW (x ∘ Sym.pi24) ≤ 0 ∧ 0 ≤ Uq F ∧ 0 ≤ Vq F ∧
    ¬ A100.Sig36 F ∧ ¬ A100.Sig36 (Sym.sym24 F)

theorem Uq_sym (F : S0xFac 9 s0x_S24 x) : Uq (Sym.sym24 F) = Vq F := rfl
theorem Vq_sym (F : S0xFac 9 s0x_S24 x) : Vq (Sym.sym24 F) = Uq F := rfl

theorem sig36_symsym (F : S0xFac 9 s0x_S24 x) :
    A100.Sig36 (Sym.sym24 (Sym.sym24 F)) ↔ A100.Sig36 F := Iff.rfl

theorem uvctx_mirror {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : UVCtx x F s t) :
    UVCtx (x ∘ Sym.pi24) (Sym.sym24 F) t s := by
  obtain ⟨hL, hW, hW', hU, hV, hS, hS'⟩ := h
  have e : (x ∘ Sym.pi24) ∘ Sym.pi24 = x := by funext i; simp [Function.comp_apply]
  refine ⟨lh_mirror hL, hW', ?_, hV, hU, hS', fun h => hS ?_⟩
  · rw [e]; exact hW
  · exact h

/-! ### the four named Props -/

/-- **(a) Double failure (A136 sec. 1)**: `Dg4 <= 0` and `Dg5 <= 0` is empty (all `w`, walls included). -/
def Part11a_Double : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), UVCtx x F s t → Dg4 x ≤ 0 → Dg5 x ≤ 0 → False

/-- **(b) Walls (A136 sec. 3)**: `U = 0` (so `V > 0`), `Dg4 > 0` and `Ng2 > P` is empty (split view, rim 125346,
secondary `-A`; the `c = r` parallel-edge case via the `EdgePlane` constructor).  The `V = 0` wall is the mirror. -/
def Part11b_Walls : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), UVCtx x F s t → Uq F = 0 → 0 < Dg4 x → Pg x < Ng2 x → False

/-- **(c) Open quadrant (A135 2a / A136 end of sec. 3)**: `U > 0`, `Dg4 > 0`, `Ng2 > P` is excluded by `OrientA`
(`¬OrientA` is a `LeafHyp` field).  The `V > 0` case is the mirror (`OrientB`). -/
def Part11c_Open : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), UVCtx x F s t → 0 < Uq F → 0 < Dg4 x → Pg x < Ng2 x → False

/-- **(d) Single failure (A136 sec. 2, OPEN)**: `Dg4 > 0`, `Dg5 <= 0`, `Ng2 <= P`.  The `Dg5 > 0, Dg4 <= 0, Mg2 <= P` case
is the mirror. -/
def Part11d_Single : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ), UVCtx x F s t → 0 < Dg4 x → Dg5 x ≤ 0 → Ng2 x ≤ Pg x → False

/-! ### assembly -/

theorem gap4 (hb : Part11b_Walls) (hc : Part11c_Open) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h : UVCtx x F s t) (hD : 0 < Dg4 x) : Ng2 x ≤ Pg x := by
  by_contra hN
  rcases h.2.2.2.1.lt_or_eq with hU | hU
  · exact hc x F s t h hU hD (lt_of_not_ge hN)
  · exact hb x F s t h hU.symm hD (lt_of_not_ge hN)

theorem gap5 (hb : Part11b_Walls) (hc : Part11c_Open) {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (h : UVCtx x F s t) (hD : 0 < Dg5 x) : Mg2 x ≤ Pg x := by
  have := gap4 hb hc (uvctx_mirror h) (by rw [D4_pi24]; exact hD)
  rwa [N2_pi24, PP_pi24] at this

theorem ne45 (F : S0xFac 9 s0x_S24 x) : x 4 ≠ x 5 := by
  intro e
  have h1 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have h2 : F.f 4 (x 5) < 0 := F.neg 4 5 (by decide)
  rw [← e] at h2
  linarith

theorem part11_of (ha : Part11a_Double) (hb : Part11b_Walls) (hc : Part11c_Open) (hd : Part11d_Single) :
    Part11_UV := by
  intro x F s t hL hW hW' hU hV hS hS'
  have h : UVCtx x F s t := ⟨lh_of_leaf hL, hW, hW', hU, hV, hS, hS'⟩
  rcases le_or_gt (Dg4 x) 0 with h4 | h4
  · rcases le_or_gt (Dg5 x) 0 with h5 | h5
    · exact ha x F s t h h4 h5
    · -- mirror of the single failure
      have hm := uvctx_mirror h
      refine hd _ _ t s hm ?_ ?_ ?_
      · rw [D4_pi24]; exact h5
      · rw [D5_pi24]; exact h4
      · rw [N2_pi24, PP_pi24]; exact gap5 hb hc h h5
  · rcases le_or_gt (Dg5 x) 0 with h5 | h5
    · exact hd x F s t h h4 h5 (gap4 hb hc h h4)
    · have a := gap4 hb hc h h4
      have b := gap5 hb hc h h5
      apply ne45 F
      have : ⟪x 4 - x 5, x 4 - x 5⟫ = Mg2 x + Ng2 x - 2 * Pg x := by
        have e2 : x 4 - x 5 = (x 4 - x 0) - (x 5 - x 0) := by abel
        rw [e2]
        have c := real_inner_comm (x 4) (x 5)
        have c0 := real_inner_comm (x 0) (x 5)
        have c1 := real_inner_comm (x 0) (x 4)
        simp only [Mg2, Ng2, Pg, inner_sub_left, inner_sub_right]
        linarith
      have h0 : ⟪x 4 - x 5, x 4 - x 5⟫ = 0 := le_antisymm (by linarith) real_inner_self_nonneg
      exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

end Minimality.LeafB
