module

public import Minimality.Type24OB1VE7
public import Minimality.Type24OB1EE8
public import Minimality.Type24T0Interior

/-!
# Type 24 on `OB1`: `OB1VE6Tail` is FALSE; the closer-level V/E Prop `OB1VE8Tail` (nopert229 OB1-ASSEMBLY.md, VE8)

Carbon A113 (`q113_ve_h4_lt_h0`): a V/E pair with `h₄ < h₀`, `h₅ < h₀` and the tie `z₀ = z₅` at `v₃` (an endpoint-tie
escape of `FaceV3Crown`), so the tie conjuncts of `VE6TailLet` fail.  On such a side `0536.t4_40_46` fails at `T` but
`0536.t7_32_62` closes.  Here:

* `ve8_h5_identity`: `(b₅ (h₀ - h₄) - b₄ (h₀ - h₅)) (-f₃(x₁)) = Δ_bc ⟪N₃, a2u x⟫` (the identity of A113 Thm 1.1),
  `ve8_h5_of_h4`: `h₄ < h₀`, `⟪N₃, a2u x⟫ ≤ 0` give `h₅ < h₀` (so the `h₅ ≤ h₀` conjunct of the tail is a theorem);
* `OB1VE8Tail` (open): on the V side of a V/E pair with `h₄ < h₀`, `¬ WallE 0536.t4_40_46` or `¬ WallE 0536.t7_32_62`
  (both closer walls of `OB1CloseWallsX`);
* `ve8_close_of_parts`: `OB1VE4Rim`, `OB1VE4Tie`, `OB1VE8Tail` give `OB1CloseWallsX` on the V side of every V/E pair
  (`h₀ ≤ h₄`: the `ve4` chain; `h₄ < h₀`: the tail), and `ve8_frontier_openOB1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace

@[expose] public section

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.Fibre236
open Minimality.T24.TwoCone

variable {x : Fin 7 → ℝ³}

/-- **A113 Thm 1.1:** `(b₅ (h₀ - h₄) - b₄ (h₀ - h₅)) (-f₃(x₁)) = Δ_bc ⟪N₃, a2u x⟫` (`f₃ = F.f 3` vanishes at `x₀, x₄, x₅`). -/
theorem ve8_h5_identity (F : S0xFac 9 s0x_S24 x) :
    (oblX2 x 5 * (h236 x 0 - h236 x 4) - oblX2 x 4 * (h236 x 0 - h236 x 5)) * (-F.f 3 (x 1)) =
      t0_Delta_bc x * ⟪F.N 3, a2u x⟫ := by
  have T := type24OfFac F
  have e4 := fac_eval F 3 4
  have e5 := fac_eval F 3 5
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e4
  rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)] at e5
  have n0 := F.hN 3 (x 0) (x 1)
  have n6 := F.hN 3 (x 6) (x 1)
  rw [F.zero 3 0 (by decide)] at n0
  have hu : ⟪F.N 3, a2u x⟫ = -F.f 3 (x 1) + omega3 x * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    unfold a2u
    rw [inner_add_right, real_inner_smul_right, ← n6]; linarith
  rw [hu]
  unfold h236
  rw [T.oblX0_zero', Type24.oblX2_zero, Type24.oblX6_zero]
  unfold t0_Delta_bc
  linear_combination (omega3 x) * (oblX2 x 5 * e4 - oblX2 x 4 * e5)

/-- `h₄ < h₀` and `⟪N₃, a2u x⟫ ≤ 0` give `h₅ < h₀`. -/
theorem ve8_h5_of_h4 (F : S0xFac 9 s0x_S24 x) (hN : ⟪F.N 3, a2u x⟫ ≤ 0) (h4 : h236 x 4 < h236 x 0) :
    h236 x 5 < h236 x 0 := by
  have hD := t0_Delta_bc_pos F
  have hid := ve8_h5_identity F
  have hf : 0 < -F.f 3 (x 1) := by linarith [F.neg 3 1 (by decide)]
  have b4 : 0 < oblX2 x 4 := (type24OfFac F).X2_pos (by decide)
  have b5 : 0 < oblX2 x 5 := (type24OfFac F).X2_pos (by decide)
  by_contra hc
  push Not at hc
  have hr : t0_Delta_bc x * ⟪F.N 3, a2u x⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hN
  have : 0 < oblX2 x 5 * (h236 x 0 - h236 x 4) - oblX2 x 4 * (h236 x 0 - h236 x 5) := by nlinarith
  nlinarith [mul_pos this hf]

/-- **[OPEN] `OB1VE8Tail`:** on a V/E pair, a V side with `h₄ < h₀` has the `0536.t4_40_46` closer or the
`0536.t7_32_62` closer.  [`q113_ve_h4_lt_h0` (Carbon A113): `0536.t4` fails at `T` but closes in the interior, `0536.t7`
closes on `(w₄, v₃)` and at both endpoint germs; EXACT referee: notes OB1-ASSEMBLY VE8.] -/
def OB1VE8Tail : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → h236 x 4 < h236 x 0 →
      ¬ WallE_cell0536_t4_40_46 x F ∨ ¬ WallE_cell0536_t7_32_62 x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) →
      h236 (x ∘ Sym.pi24) 4 < h236 (x ∘ Sym.pi24) 0 →
      ¬ WallE_cell0536_t4_40_46 (x ∘ Sym.pi24) (Sym.sym24 F) ∨
        ¬ WallE_cell0536_t7_32_62 (x ∘ Sym.pi24) (Sym.sym24 F))

theorem ve8_closeX_of_not_t4 (F : S0xFac 9 s0x_S24 x) (h : ¬ WallE_cell0536_t4_40_46 x F) : OB1CloseWallsX x F :=
  Or.inl (by unfold OB1CloseWalls; tauto)

theorem ve8_closeX_of_tail (F : S0xFac 9 s0x_S24 x)
    (h : ¬ WallE_cell0536_t4_40_46 x F ∨ ¬ WallE_cell0536_t7_32_62 x F) : OB1CloseWallsX x F :=
  h.elim (ve8_closeX_of_not_t4 F) Or.inr

/-- **`OB1VE8Close`:** on a V/E pair the V side has a closer of `OB1CloseWallsX` (derived below). -/
def OB1VE8Close : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∧ OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1CloseWallsX x F) ∧
    (OB1ERes x F ∧ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F) → OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F))

/-- On a V/E pair: `h₀ ≤ h₄` is the `ve4` chain (`OB1VE4Rim`, `OB1VE4Tie`), `h₄ < h₀` is `OB1VE8Tail`. -/
theorem ve8_close_of_parts (hR : OB1VE4Rim) (hT : OB1VE4Tie) (hL : OB1VE8Tail) : OB1VE8Close := by
  intro x F hC hO hA hA'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨r1, r2⟩ := hR x F hC hO hA hA'
  obtain ⟨t1, t2⟩ := hT x F hC hO hA hA'
  obtain ⟨l1, l2⟩ := hL x F hC hO hA hA'
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hh : h236 x 0 ≤ h236 x 4
    · exact ve8_closeX_of_not_t4 F (ve4_not_wallE_of_pair F hC hO h.2 hh (r1 h) (t1 h))
    · exact ve8_closeX_of_tail F (l1 h (not_le.mp hh))
  · by_cases hh : h236 (x ∘ Sym.pi24) 0 ≤ h236 (x ∘ Sym.pi24) 4
    · exact ve8_closeX_of_not_t4 _ (ve4_not_wallE_0536t4 (Sym.sym24 F) hC'.1 hh
        (ve4_slope_E F hO h.1.1 h.1.2.1) (r2 h) (t2 h))
    · exact ve8_closeX_of_tail _ (l2 h (not_le.mp hh))

/-- `OB1OpenEmptyW` from the open Props, with the V/E part at the level of `OB1CloseWallsX` (as `ee5_openEmptyW`). -/
theorem ve8_openEmptyW (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmptyW) (hVE : OB1VE8Close) : OB1OpenEmptyW := by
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
    · exact o' (v2 ⟨hE, hv'⟩)
  · exact U1 hu
  · rcases ob1v_res_EU (Sym.sym24 F) (ob1v_twin_phi3u_pos F hv.2.1) r' with hE' | hu'
    · exact o (v1 ⟨hv, hE'⟩)
    · exact U2 hu'

/-- **The OB1 frontier (OB1VE8):** the V/E part needs only `OB1VE7LC`, `OB1VE4Tie`, `OB1VE8Tail` (no `OB1VE6Ls`,
`OB1VE7LG`, `OB1VE6Tail`). -/
theorem ve8_frontier_openOB1 (hT : OB1UF4TieX) (hW : OB1UTieWR) (hM1 : OB1UMinusB1) (hM2 : OB1UMinusB2)
    (hE : OB1EE8Rest) (hS : OB1EE7PSigma) (hR : OB1EE6PMRim) (hLC : OB1VE7LC) (hVT : OB1VE4Tie)
    (hVL : OB1VE8Tail) : OpenOB1 :=
  openOB1_of_ob1CloseX (ob1CloseX_of_openEmptyW (ve8_openEmptyW
    (ob1u2_F4W_of_R (ob1u3_F4R_of f4w_ob1UF4Crown hT)) (ob1u3_tieWW_of_R hW) (ob1u3_minusW_of_B hM1 hM2)
    crw_ob1UCross (ob1EEOpenEmptyW_of_ee5Close (ob1ee5Close_of_ee8 hE hS hR))
    (ve8_close_of_parts (ve5_rim_of_B2 (ve7_rimB2_of_LC hLC)) hVT hVL)))

end Minimality.T24.Cell
