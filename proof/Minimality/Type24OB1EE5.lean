module

public import Minimality.Type24OB1Frontier

/-!
# Type 24 on `OB1`: E/E pairs without `σ < 1` (nopert229 notes/OB1-ASSEMBLY.md, OB1EE5)

`OB1EE4PShapePair` (`0 ≤ σ < 1`, `0 < τ < 1` on the P side of a P/M E/E pair) is FALSE [EXACT, Carbon A106 Thm 1.1,
refereed in nopert229 OB1EE5; data/hard/holekit/q106_ee.lines]: an exact rational E/E pair with `σ = 6/5`, `τ = 19/20`.
It is closed by `P5At3` (P side) and by the wall `A0.t2_20_50` (P side).

What the P side needs from `σ, τ`:
- `P5At3` (rim branch) needs only the shape letters `a₅ < a₃ < a₄` (facets `6`, `8` at `w(l₃)`, `ee4_N6_w3_iff`,
  `ee4_N8_w3_iff`).  With Lemma M (`σ, τ > 0`) they are automatic for `σ ≤ 1` (`ee5_a3_lt_a4`) and `τ ≤ 1`
  (`ee5_a5_lt_a3`).
- `B0EndGermEE` (certificate branch) needs facet `8` positive at `x₅ - x₀`, i.e. `σ < 1` (`ob1eek_N8_t2W_one`): for
  `σ ≥ 1` the end germ is impossible.  For `σ > 1` facet `8` is NEGATIVE at `x₅ - x₀` (`ee5_N8_x5_neg`), which is the
  facet half of the `A0.t2_20_50` closer `not_wallE_A0_of_R3c` (`ee5_not_wallE_A0_of_sigma`); that wall is in
  `OB1CloseWalls`.

So the replacement `OB1EE5PShapePair` asks, on the P side: `σ < 1` or `¬ WallE A0.t2_20_50`, and `a₃ < a₄` when
`σ > 1`, `a₅ < a₃` when `τ > 1`.  It gives the widened pair statement `OB1EE5Close` (`OB1EE2Close` plus the `A0.t2` wall
on either side), which gives the widened E/E Prop `OB1EEOpenEmptyW` (open sides in the weakest sense `OB1SideOpenW`,
which the chain `ve2_openEmptyW` already has at hand), and the frontier `ee5_frontier_openOB1`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The shape letters from Lemma M -/

/-- **`σ ≤ 1` gives `a₃ < a₄`** on a P side (`a₅ < 1 < a₄`, `τ > 0`): `a₃ - a₄ = (σ - 1)(a₄ - 1) + τ (a₅ - 1)`. -/
theorem ee5_a3_lt_a4 (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) {σ τ : ℝ}
    (hσ : σ ≤ 1) (hτ : 0 < τ) (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    oblX0 x 3 < oblX0 x 4 := by
  have h := OSpec.obl3_a F hdec
  have : oblX0 x 3 - oblX0 x 4 = (σ - 1) * (oblX0 x 4 - 1) + τ * (oblX0 x 5 - 1) := by rw [h]; ring
  nlinarith

/-- **`τ ≤ 1` gives `a₅ < a₃`** on a P side (`σ > 0`): `a₃ - a₅ = (1 - τ)(1 - a₅) + σ (a₄ - 1)`. -/
theorem ee5_a5_lt_a3 (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4) {σ τ : ℝ}
    (hσ : 0 < σ) (hτ : τ ≤ 1) (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    oblX0 x 5 < oblX0 x 3 := by
  have h := OSpec.obl3_a F hdec
  have : oblX0 x 3 - oblX0 x 5 = (1 - τ) * (1 - oblX0 x 5) + σ * (oblX0 x 4 - 1) := by rw [h]; ring
  nlinarith

/-! ## `σ > 1`: facet `8` at `x₅ - x₀` and the `A0.t2_20_50` closer -/

/-- **`σ > 1` makes facet `8` negative at `x₅ - x₀`** (`τ > 0`; the `346` endpoint law
`τ ⟪N₈, x₅ - x₀⟫ = (1 - σ)(-f₈(x₀))`). -/
theorem ee5_N8_x5_neg (F : S0xFac 9 s0x_S24 x) {σ τ : ℝ} (hσ : 1 < σ) (hτ : 0 < τ)
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
  obtain ⟨hl, hf⟩ := fac8_x5_x0_of_0345 F hdec
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hτ.le h]

/-- **`A0.t2_20_50` closes a side with `σ > 1`** (`CbarIn`, `a₅ ≤ 1`) given the `A0` rim germ at `x₅ - x₀` (the
G-dependent letter of `not_wallE_A0_of_R3c`). -/
theorem ee5_not_wallE_A0_of_sigma (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 ≤ 1) {σ τ : ℝ}
    (hσ : 1 < σ) (hτ : 0 < τ) (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0))
    (hr : ∃ (i0 : ZMod cellA0.k) (L : ℕ),
      GermAtE1 (rForm (fun i => x (cellA0.r i)) i0 L) (x 2 - x 0) (x 5 - x 0)) :
    ¬ WallE_cellA0_t2_20_50 x F :=
  not_wallE_A0_of_R3c F hC.1 ha5 (ee5_N8_x5_neg F hσ hτ hdec) hr

/-- The `A0.t2_20_50` wall is one of the closer walls. -/
theorem ee5_closeWallsX_of_A0 (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cellA0_t2_20_50 x F) :
    OB1CloseWallsX x F :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-! ## The replacement of `OB1EE4PShapePair` -/

/-- **The P-side letters of OB1EE5**: for the `0345` decomposition `x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)`: `σ < 1` or
the `A0.t2_20_50` wall closes; `a₃ < a₄` if `σ > 1`; `a₅ < a₃` if `τ > 1`. -/
def ee5_PSide (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∀ σ τ : ℝ, x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) →
    (σ < 1 ∨ ¬ WallE_cellA0_t2_20_50 x F) ∧ (1 < σ → oblX0 x 3 < oblX0 x 4) ∧ (1 < τ → oblX0 x 5 < oblX0 x 3)

/-- **The shape letters of a P side with `ee5_PSide`**: `a₅ < a₃ < a₄`, and a decomposition with `τ > 0` and (`σ < 1`
or the `A0.t2_20_50` wall). -/
theorem ee5_shape_of_pSide (F : S0xFac 9 s0x_S24 x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4)
    (h : ee5_PSide x F) :
    oblX0 x 5 < oblX0 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
      ∃ σ τ : ℝ, 0 < τ ∧ x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0) ∧
        (σ < 1 ∨ ¬ WallE_cellA0_t2_20_50 x F) := by
  obtain ⟨σ, τ, hσ, hτ, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  obtain ⟨hA, h34, h53⟩ := h σ τ hdec
  refine ⟨?_, ?_, σ, τ, hτ, hdec, hA⟩
  · rcases le_or_gt τ 1 with t | t
    · exact ee5_a5_lt_a3 F ha5 ha4 hσ t hdec
    · exact h53 t
  · rcases le_or_gt σ 1 with s | s
    · exact ee5_a3_lt_a4 F ha5 ha4 s hτ hdec
    · exact h34 s

/-- **P-side reduction without `σ < 1`:** on a P side (`CbarIn`, `a₅ < 1 < a₄`) with `ee5_PSide`, the rim letters give
`P5At3`, `B0EndGermEE` or the `A0.t2_20_50` wall. -/
theorem ee5_pSide_of_rim (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (ha5 : oblX0 x 5 < 1) (ha4 : 1 < oblX0 x 4)
    (hS : ee5_PSide x F) (hR : ob1ee3_PRim x F) :
    P5At3 x F ∨ B0EndGermEE x F ∨ ¬ WallE_cellA0_t2_20_50 x F := by
  obtain ⟨h53, h34, σ, τ, hτ, hdec, hA⟩ := ee5_shape_of_pSide F ha5 ha4 hS
  rcases hR with h | h
  · have hω := ee4_omega45 hC
    obtain ⟨hl0, hl1, hd, h2, h4⟩ := ob1ee3_P5fac F hC.2.1 hω ha5 ha4
    exact Or.inl ⟨hl0, hl1, hd, h2, h4, (ee4_N6_w3_iff F hC ha5 ha4).2 h53, (ee4_N8_w3_iff F hC ha5 ha4).2 h34, h⟩
  · rcases hA with s | s
    · exact Or.inr (Or.inl (ob1ee3_endGerm_of_cert F ha5.le hτ s hdec h))
    · exact Or.inr (Or.inr s)

/-- **[OPEN, SAMPLED; replaces the FALSE `OB1EE4PShapePair`]** on a P/M E/E pair the P side has `ee5_PSide` (both
orientations).  Evidence (nopert229 OB1EE5): on all 17725 pool P sides `σ, τ < 1` (so `ee5_PSide` holds trivially); on
Carbon's `q106_ee` (`σ = 6/5`) `a₃ < a₄` and `A0.t2_20_50` certifies; fresh pocket adversary in the notes. -/
def OB1EE5PShapePair : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (oblX0 x 5 < 1 → 1 < oblX0 x 4 → ee5_PSide x F) ∧
    (oblX0 x 4 < 1 → 1 < oblX0 x 5 → ee5_PSide (x ∘ Sym.pi24) (Sym.sym24 F))

/-! ## The widened pair statement and the chain -/

/-- **[OPEN, SAMPLED]** `OB1EE2Close` widened by the `A0.t2_20_50` wall on either side. -/
def OB1EE5Close : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1EE2Side x F ∨ ¬ WallE_cellA0_t2_20_50 x F) ∨
      (OB1EE2Side (x ∘ Sym.pi24) (Sym.sym24 F) ∨ ¬ WallE_cellA0_t2_20_50 (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ee5_close_of_ee2Close (h : OB1EE2Close) : OB1EE5Close := fun x F hC hO hA hA' r r' =>
  (h x F hC hO hA hA' r r').imp Or.inl Or.inl

/-- **Class split without `σ < 1`:** `OB1EE3Rest`, `OB1EE5PShapePair` and `OB1EE3PMRim` give `OB1EE5Close`. -/
theorem ob1ee5Close_of_ee5 (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) : OB1EE5Close := by
  intro x F hC hO1 hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  by_cases hP : oblX0 x 5 < 1 ∧ 1 < oblX0 x 4
  · obtain ⟨h5, h4⟩ := hP
    rcases (hR x F hC hO1 hA hA' r r').1 h5 h4 with g | g
    · rcases ee5_pSide_of_rim F hC h5 h4 ((hS x F hC hO1 hA hA' r r').1 h5 h4) g with p | p | p
      · exact Or.inl (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inl (Or.inr p)
    · exact Or.inr (Or.inl (Or.inl g))
  by_cases hM : oblX0 x 4 < 1 ∧ 1 < oblX0 x 5
  · obtain ⟨h4, h5⟩ := hM
    have h5' : oblX0 (x ∘ Sym.pi24) 5 < 1 := by rw [o5]; exact h4
    have h4' : 1 < oblX0 (x ∘ Sym.pi24) 4 := by rw [o4]; exact h5
    rcases (hR x F hC hO1 hA hA' r r').2 h4 h5 with g | g
    · rcases ee5_pSide_of_rim _ hC' h5' h4' ((hS x F hC hO1 hA hA' r r').2 h4 h5) g with p | p | p
      · exact Or.inr (Or.inl (Or.inr (Or.inr p)))
      · exact Or.inr (Or.inl (Or.inr (Or.inl p)))
      · exact Or.inr (Or.inr p)
    · exact Or.inl (Or.inl (Or.inl g))
  exact (hE x F hC hO1 hA hA' r r' hP hM).imp Or.inl Or.inl

/-- **[OPEN] E/E pairs, weakest open sides:** no E/E pair has every extended closer wall failing on both sides
(weaker than `OB1EEOpenEmpty`). -/
def OB1EEOpenEmptyW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpenW x F → OB1SideOpenW (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- A side with `OB1EE2Side` or the `A0.t2_20_50` wall is not open in the weakest sense. -/
theorem ee5_not_openW (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (h : OB1EE2Side x F ∨ ¬ WallE_cellA0_t2_20_50 x F) : ¬ OB1SideOpenW x F := by
  intro o
  rcases h with s | s
  · exact ob1ee2_not_open_of_side F hC s (ob1u2_open'_of_openW F hC o)
  · exact o (ee5_closeWallsX_of_A0 F s)

theorem ob1EEOpenEmptyW_of_ee5Close (h : OB1EE5Close) : OB1EEOpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases h x F hC hO hA hA' r r' with s | s
  · exact ee5_not_openW F hC s o
  · exact ee5_not_openW (Sym.sym24 F) hC' s o'

theorem ee5_openEmptyW_of_openEmpty (h : OB1EEOpenEmpty) : OB1EEOpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  exact h x F hC hO hA hA' r r' (ob1u2_open'_of_openW F hC o)
    (ob1u2_open'_of_openW (Sym.sym24 F) ((Sym.cbarIn_comp_pi24 x).2 hC) o')

/-- **Chain:** `OB1EE3Rest`, `OB1EE5PShapePair`, `OB1EE3PMRim` give `OB1EEOpenEmptyW`. -/
theorem ob1EEOpenEmptyW_of_ee5 (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) : OB1EEOpenEmptyW :=
  ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee5 hE hS hR)

/-- **`OB1OpenEmptyW` from the open Props** (as `ve2_openEmptyW`, with the widened E/E Prop). -/
theorem ee5_openEmptyW (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmptyW) (hVE : OB1VEClose2) : OB1OpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have U1 : OB1URes x F → False := fun hu => (ob1u2_U_closes hF hW hM hX F hC hO hA hu).elim o o'
  have U2 : OB1URes (x ∘ Sym.pi24) (Sym.sym24 F) → False :=
    fun hu => (ob1u2_U_closes hF hW hM hX (Sym.sym24 F) hC' hO' hA' hu).elim o' (fun h => o (ob1u2_close_twin_twin F h))
  obtain ⟨v1, v2⟩ := hVE x F hC hO hA hA'
  rcases r with hE | hu | hv
  · rcases r' with hE' | hu' | hv'
    · exact hEE x F hC hO hA hA' hE hE' o o'
    · exact U2 hu'
    · exact o' (ve2_closeWallsX_of_vClose2 (Sym.sym24 F) hC' (v2 ⟨hE, hv'⟩))
  · exact U1 hu
  · rcases ob1v_res_EU (Sym.sym24 F) (ob1v_twin_phi3u_pos F hv.2.1) r' with hE' | hu'
    · exact o (ve2_closeWallsX_of_vClose2 F hC (v1 ⟨hv, hE'⟩))
    · exact U2 hu'

/-- **The `OB1` chain with the widened E/E Prop** (as `ve2_openOB1_of_parts0536`). -/
theorem ee5_openOB1_of_parts0536 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hEE : OB1EEOpenEmptyW) (hZ : OB1VE0536) : OpenOB1 :=
  openOB1_of_ob1CloseX (ob1CloseX_of_openEmptyW (ee5_openEmptyW
    (ob1u2_F4W_of_R (ob1u3_F4R_of f4w_ob1UF4Crown hT)) (ob1u3_tieWW_of_R hW) (ob1u3_minusW_of_B hM1 hM2)
    crw_ob1UCross hEE (ve2_close2_of_0536 hZ)))

/-- **The OB1 frontier (OB1EE5):** `OpenOB1` from the eight open Props of `frontier_openOB1`, with
`OB1EE5PShapePair` in place of the false `OB1EE4PShapePair`. -/
theorem ee5_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hL : OB1UMLo) (hH : OB1UMHi)
    (hE : OB1EE3Rest) (hS : OB1EE5PShapePair) (hR : OB1EE3PMRim) (hZ : OB1VE0536) : OpenOB1 :=
  ee5_openOB1_of_parts0536 hT hW (um_minusB1 hL hH) (um_minusB2 hL hH) (ob1EEOpenEmptyW_of_ee5 hE hS hR) hZ

end Minimality.T24.Cell
