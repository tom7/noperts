module

public import Minimality.Type24OB1UWire3

/-!
# Type 24 on `OB1`: V/E pairs with the widened V-side closer (nopert229 notes/OB1-ASSEMBLY.md, section OB1VE2)

`OB1VEClose` (Type24OB1V) is FALSE: Hydrogen HL's `hl_p2_x` (Type24CorePieces26, `hl_part2_counterexample`) is a V/E pair
whose V side has neither `P5E2Hyp` (`Rim5OK` fails at `w₂`) nor `C164EndHyp'` (`b₃ < b₄`); `ve2_not_ob1VEClose`.  On
both HL points the V side is closed by `B0t2IntHyp` (the `B0.t2_20_50` interior certificate).  So:

- `OB1VClose2 := P5E2Hyp ∨ C164EndHyp' ∨ B0t2IntHyp ∨ ¬ WallE_cellA0_t2_20_50` (the fourth closer: Carbon A104's
  exact pair `q104_ve`, where the first three fail and `A0.t2_20_50` closes), `ve2_closeWallsX_of_vClose2`;
- `OB1VEClose2` [OPEN, SAMPLED]: on a V/E pair the V side has `OB1VClose2`; `ve2_close2_of_close` (weaker than the old
  Prop);
- `ve2_openEmptyW` and the top theorem `ve2_openOB1_of_parts`: the six Props of `crw_openOB1_of_parts` with
  `OB1VEClose2` in place of `OB1VEClose`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-- **`OB1VEClose` is false** (Hydrogen HL, `hl_p2_x`: the V/E pair hypotheses hold, `Rim5OK` fails at `w₂` and
`b₃ < b₄`). -/
theorem ve2_not_ob1VEClose : ¬ OB1VEClose := by
  intro h
  obtain ⟨hC, hO, hA, hb3, hN3, hV, hb3', hE', hA', -, -, -, -, -, hR, hb34⟩ := hl_part2_counterexample
  rcases (h hl_p2_x hl_p2_F hC hO hA hA').1 ⟨⟨hb3, hN3, hV⟩, ⟨hb3', hE'⟩⟩ with hP | hK
  · exact hR hP.2.2.2.2.2
  · exact absurd hK.2.1 (not_lt.mpr hb34.le)

/-- The widened V side closers: the `P.t5` germ at `w₂`, the tie-tolerant `c0164` bundle, the `B0.t2_20_50` interior
certificate, or `¬ WallE` of `A0.t2_20_50` (the same segment `[x₂ - x₀, x₅ - x₀]` with `-F.N 8`; Carbon A104's pair
`q104_ve`, nopert229 data/hard/holekit/q104_ve.lines, needs it: there the first three fail), or `¬ WallE` of
`0536.t4_40_46` (the non-crown 4-rim `(z₀, z₆, z₃, z₅)` on `[x₄ - x₀, x₄ - x₆]`, `not_wallE_0536_t4_of_non_crown`;
on every sampled V/E pair, notes OB1VE2). -/
def OB1VClose2 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  P5E2Hyp x F ∨ C164EndHyp' x F ∨ B0t2IntHyp x F ∨ ¬ WallE_cellA0_t2_20_50 x F ∨
    ¬ WallE_cell0536_t4_40_46 x F

/-- A side with `B0t2IntHyp` is not open. -/
theorem ve2_not_open'_of_b0t2Int (F : S0xFac 9 s0x_S24 x) (h : B0t2IntHyp x F) : ¬ OB1SideOpen' x F :=
  fun o => o.2.1 h

/-- `OB1VClose2` gives the extended closer set `OB1CloseWallsX` (`CbarIn` only). -/
theorem ve2_closeWallsX_of_vClose2 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : OB1VClose2 x F) :
    OB1CloseWallsX x F := by
  rcases h with h | h | h | h | h
  · exact ob1u2_closeWalls_of_not_open' F hC (not_open'_of_p5E2 F h)
  · exact ob1u2_closeWalls_of_not_open' F hC (not_open'_of_c164End' F h)
  · exact ob1u2_closeWalls_of_not_open' F hC (ve2_not_open'_of_b0t2Int F h)
  · exact Or.inl (by unfold OB1CloseWalls; tauto)
  · exact Or.inl (by unfold OB1CloseWalls; tauto)

theorem ve2_vClose2_of_vClose (F : S0xFac 9 s0x_S24 x) (h : OB1VClose x F) : OB1VClose2 x F := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- **[OPEN] `OB1VEClose2`:** on a V/E pair (`CbarIn`, `OB1`, `A236E` on both sides), the V side has `P5E2Hyp`,
`C164EndHyp'`, `B0t2IntHyp` or `¬ WallE_cellA0_t2_20_50`.  [SAMPLED, notes OB1VE2.] -/
def OB1VEClose2 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1VClose2 x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1VClose2 (x ∘ Sym.pi24) (Sym.sym24 F))

/-- **[OPEN] `OB1VE0536`:** on a V/E pair the V side has the `0536.t4_40_46` closer.  [SAMPLED, notes OB1VE2: on the V
side of every sampled V/E pair.] -/
def OB1VE0536 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → ¬ WallE_cell0536_t4_40_46 x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      ¬ WallE_cell0536_t4_40_46 (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ve2_close2_of_0536 (h : OB1VE0536) : OB1VEClose2 := by
  intro x F hC hO hA hA'
  obtain ⟨h1, h2⟩ := h x F hC hO hA hA'
  exact ⟨fun hv => Or.inr (Or.inr (Or.inr (Or.inr (h1 hv)))),
    fun hv => Or.inr (Or.inr (Or.inr (Or.inr (h2 hv))))⟩

/-- **The `0536.t4_40_46` closer from letters at `E₀ = x₄ - x₀`:** the five facet forms of the wall positive at `E₀`,
`z₅ < z₃ < z₆` there (this kills both crowns of the rim `(0, 6, 3, 5)`) and no tie of `z₀` with its rim neighbours
`z₆, z₅`.  (On every sampled V/E pair the V side has these letters; notes OB1VE2.) -/
theorem ve2_not_wallE_0536t4_of_E0 (F : S0xFac 9 s0x_S24 x)
    (hfac : ∀ i, 0 < ⟪(wall_cell0536_t4_40_46 F).fac i, x 4 - x 0⟫)
    (h53 : ⟪x 5, x 4 - x 0⟫ < ⟪x 3, x 4 - x 0⟫) (h36 : ⟪x 3, x 4 - x 0⟫ < ⟪x 6, x 4 - x 0⟫)
    (h06 : ⟪x 0, x 4 - x 0⟫ ≠ ⟪x 6, x 4 - x 0⟫) (h50 : ⟪x 5, x 4 - x 0⟫ ≠ ⟪x 0, x 4 - x 0⟫) :
    ¬ WallE_cell0536_t4_40_46 x F := by
  have nc1 : ¬ (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ min ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫) := by
    intro h; linarith [le_max_left ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫, min_le_right ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫]
  have nc2 : ¬ (max ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫ ≤ min ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫) := by
    intro h; linarith [le_max_right ⟪x 0, x 4 - x 0⟫ ⟪x 3, x 4 - x 0⟫, min_le_right ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫]
  obtain ⟨i0, L, hr⟩ := rForm4_of_non_crown (fun i => x (cell0536.r i)) (x 4 - x 0)
    h06 h36.ne' h53.ne' h50 nc1 nc2
  exact not_wallE_of_germ_E0 F cell0536 (wall_cell0536_t4_40_46 F) _ (fun i => Or.inl (hfac i))
    (Or.inl ⟨i0, L, fun j => Or.inl (hr j)⟩)

/-- `OB1VEClose2` is weaker than (the false) `OB1VEClose`. -/
theorem ve2_close2_of_close (h : OB1VEClose) : OB1VEClose2 := by
  intro x F hC hO hA hA'
  obtain ⟨h1, h2⟩ := h x F hC hO hA hA'
  exact ⟨fun hv => ve2_vClose2_of_vClose F (h1 hv), fun hv => ve2_vClose2_of_vClose (Sym.sym24 F) (h2 hv)⟩

/-- **`OB1OpenEmptyW` from the open Props** (as `ob1u2_openEmptyW`, with `OB1VEClose2`). -/
theorem ve2_openEmptyW (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose2) : OB1OpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have U1 : OB1URes x F → False := fun hu => (ob1u2_U_closes hF hW hM hX F hC hO hA hu).elim o o'
  have U2 : OB1URes (x ∘ Sym.pi24) (Sym.sym24 F) → False :=
    fun hu => (ob1u2_U_closes hF hW hM hX (Sym.sym24 F) hC' hO' hA' hu).elim o' (fun h => o (ob1u2_close_twin_twin F h))
  have p1 := ob1u2_open'_of_openW F hC o
  have p2 := ob1u2_open'_of_openW (Sym.sym24 F) hC' o'
  obtain ⟨v1, v2⟩ := hVE x F hC hO hA hA'
  rcases r with hE | hu | hv
  · rcases r' with hE' | hu' | hv'
    · exact hEE x F hC hO hA hA' hE hE' p1 p2
    · exact U2 hu'
    · exact o' (ve2_closeWallsX_of_vClose2 (Sym.sym24 F) hC' (v2 ⟨hE, hv'⟩))
  · exact U1 hu
  · rcases ob1v_res_EU (Sym.sym24 F) (ob1v_twin_phi3u_pos F hv.2.1) r' with hE' | hu'
    · exact o (ve2_closeWallsX_of_vClose2 F hC (v1 ⟨hv, hE'⟩))
    · exact U2 hu'

/-- **The `OB1` chain with the widened V/E Prop:** `OpenOB1` from the six named parts of `crw_openOB1_of_parts`, with
`OB1VEClose2` in place of the false `OB1VEClose`. -/
theorem ve2_openOB1_of_parts (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose2) : OpenOB1 :=
  openOB1_of_ob1CloseX (ob1CloseX_of_openEmptyW (ve2_openEmptyW
    (ob1u2_F4W_of_R (ob1u3_F4R_of f4w_ob1UF4Crown hT)) (ob1u3_tieWW_of_R hW) (ob1u3_minusW_of_B hM1 hM2)
    crw_ob1UCross hEE hVE))

/-- The same chain with the single-closer V/E Prop `OB1VE0536`. -/
theorem ve2_openOB1_of_parts0536 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hEE : OB1EEOpenEmpty) (hZ : OB1VE0536) : OpenOB1 :=
  ve2_openOB1_of_parts hT hW hM1 hM2 hEE (ve2_close2_of_0536 hZ)

/-! ## Positive controls: the HL points satisfy `OB1VClose2` -/

/-- `B0t2IntHyp` at Hydrogen's `hl_p2_x` (`l = 1/40`, `rForm` with `i₀ = 5`, `L = 4`). -/
theorem ve2_hl_p2_b0t2Int : B0t2IntHyp hl_p2_x hl_p2_F := by
  refine ⟨1/40, by norm_num, by norm_num, ?_, ?_, ?_, Or.inl ⟨5, 4, fun j => ?_⟩⟩
  · simp [hl_p2_F, t2W, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hl_p2_F, t2W, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hl_p2_F, t2W, hl_p2_N, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · have hcb : ∀ k : ZMod cellB0.k, cellB0.r (k + 1) = (![2, 5, 3, 4, 6, 1] : ZMod 6 → Fin 7) k :=
      fun k => by fin_cases k <;> decide
    dsimp only [rForm]
    rw [hcb]
    fin_cases j <;>
      (split_ifs with h <;>
         first | (exfalso; revert h; decide) |
           (simp [cellB0, cB, t2W, hl_p2_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num))

/-- `B0t2IntHyp` at Hydrogen's `hl_n3_x` (`l = 7/20`, `rForm` with `i₀ = 5`, `L = 4`). -/
theorem ve2_hl_n3_b0t2Int : B0t2IntHyp hl_n3_x hl_n3_F := by
  refine ⟨7/20, by norm_num, by norm_num, ?_, ?_, ?_, Or.inl ⟨5, 4, fun j => ?_⟩⟩
  · simp [hl_n3_F, t2W, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hl_n3_F, t2W, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · simp [hl_n3_F, t2W, hl_n3_N, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  · have hcb : ∀ k : ZMod cellB0.k, cellB0.r (k + 1) = (![2, 5, 3, 4, 6, 1] : ZMod 6 → Fin 7) k :=
      fun k => by fin_cases k <;> decide
    dsimp only [rForm]
    rw [hcb]
    fin_cases j <;>
      (split_ifs with h <;>
         first | (exfalso; revert h; decide) |
           (simp [cellB0, cB, t2W, hl_n3_x, PiLp.inner_apply, Fin.sum_univ_three]; norm_num))

/-- **Positive control (hypotheses satisfiable):** at both HL points the V/E hypotheses of `OB1VEClose2` (first
clause) hold and the V side has `OB1VClose2` (by `B0t2IntHyp`). -/
theorem ve2_hl_control :
    (CbarIn hl_p2_x ∧ H24K.SAT.OB1 hl_p2_x ∧ A236E hl_p2_x hl_p2_F ∧
      A236E (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) ∧ OB1VRes hl_p2_x hl_p2_F ∧
      OB1ERes (hl_p2_x ∘ Sym.pi24) (Sym.sym24 hl_p2_F) ∧ OB1VClose2 hl_p2_x hl_p2_F) ∧
    (CbarIn hl_n3_x ∧ H24K.SAT.OB1 hl_n3_x ∧ A236E hl_n3_x hl_n3_F ∧
      A236E (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) ∧ OB1VRes hl_n3_x hl_n3_F ∧
      OB1ERes (hl_n3_x ∘ Sym.pi24) (Sym.sym24 hl_n3_F) ∧ OB1VClose2 hl_n3_x hl_n3_F) := by
  obtain ⟨hC, hO, hA, hb3, hN3, hV, hb3', hE', hA', -⟩ := hl_part2_counterexample
  obtain ⟨nC, nO, nA, nb3, nN3, nV, nb3', nE', nA', -⟩ := hl_n3_counterexample
  exact ⟨⟨hC, hO, hA, hA', ⟨hb3, hN3, hV⟩, ⟨hb3', hE'⟩, Or.inr (Or.inr (Or.inl ve2_hl_p2_b0t2Int))⟩,
    ⟨nC, nO, nA, nA', ⟨nb3, nN3, nV⟩, ⟨nb3', nE'⟩, Or.inr (Or.inr (Or.inl ve2_hl_n3_b0t2Int))⟩⟩

end Minimality.T24.Cell
