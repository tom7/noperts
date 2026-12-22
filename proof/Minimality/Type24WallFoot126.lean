module

public import Minimality.Type24Cell

/-!
# Type 24: the wall line of facet `126` (generic wall lemmas and the pentagon `cellP`)

Formalizes (and referees) L2-L4 of nopert229 notes/TRISTAR-PLAN.md section 4 (background: FABLE-TRI-REPLY.md
section 1).  Corner frame at vertex `1`: `e_a = x 0 - x 1`, `e_b = x 2 - x 1`, `e_c = x 6 - x 1`,
`capView x ca cb cc = ca e_a + cb e_b + cc e_c`, depths `z_v = ⟪x v - x 1, w⟫`.

* Facet values on every cone view (`cap_f0`, `cap_f1`, `cap_f2`, `cap_f4`, `cap_f5`, `cap_f7`).
* **Wall `126`** (facet `5`): the views `capView x η 1 cc`, `η → 0+`.  `wall126_cellAt_eventually` (strict facet
  signs at `v0 = capView x 0 1 cc` except `126`, which vanishes there, give the open cell for small `η > 0`),
  `wall126_lt_eventually` (strict depth comparisons persist), `wall126_q4_lexAny` (generic 4-rim leaf).
  On the line `126` vanishes, `012`, `016` are back, `236` is front, `025` is front iff `cc < 1/ω5`, `046` is front
  iff `cc > ω4`; `0345`, `235`, `346` are hypotheses.  The foot is `r26 = (g_b - G_bc) / (g_c - G_bc)`
  (`wall126_z2_sub_z6`: `z2 - z6 = (g_c - G_bc) (r26 - cc)`).
* **Pentagon `cellP`** (rim `0.4.6.2.5`, the generic part of WF2): `robUni_window5` (a 5-rim with an
  axis pair `1, 2` / `3, 2` ordered and a low vertex `0` below one rim neighbour is `RobUni`), `cellAtP_lexAny`
  (open-cell certificate), `wallP_lexAny` (on the wall line at any `cc` in the window).
* Pruned 11-27 pass 3 (see TOOLBOX-LEAN): L2 = CW2 (`cellAt0264_lexAny`, `cellW2_0526_lexAny`, `cellW2_0264_lexAny`,
  `wallFoot126_above/below`), the window-foot lemmas WF2 / WF0 (`windowFoot126_lexAny(_of_tie)`, `cellAtC_lexAny`,
  `wallC_lexAny`, `windowFoot016_lexAny(_of_tie)`, `windowFoot012_lexAny`), the region Props `CW2Above`, `CW2Below`,
  `WF2At`, `WF0At` with their `_twin` versions and `HoleLeaf` forms.  Kept: the facet-value lemmas, `wall126_*`,
  `robUni_window5`, `robUni_of_rotate`, `cellAtP_lexAny`, `wallP_lexAny`.
* Generic: `robUni_window5`, `robUni_of_rotate` (`RobUni` is rotation invariant).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.RimCell Minimality.T24.HC

namespace Minimality.T24.WallFoot126

variable {x : Fin 7 → ℝ³}

/-! ## Facet values on the cone views -/

/-- `f4 x2 - f4 x1 = ω4 f4 x1` (facet `046` through `x 4`). -/
theorem f4_rel (F : S0xFac 9 s0x_S24 x) : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
  have hb4 : 0 < oblX2 x 4 := (M4.type24OfFac F).X2_pos (v := 4) (by decide)
  have ev := M4.fac_eval F 4 4
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at ev
  have e4 := M4.eq4 F
  have h : oblX2 x 4 * ((F.f 4 (x 2) - F.f 4 (x 1)) - omega4 x * F.f 4 (x 1)) = 0 := by
    linear_combination -ev + F.f 4 (x 1) * e4
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hb4.ne')

theorem omega45_gt_one (hC : CbarIn x) : 1 < omega4 x * omega5 x := by
  refine omega_prod_gt_one hC.2.1 hC.2.2.1 hC.1 ?_
  have h := hC.2.2.2
  unfold Delta24 at h
  linarith [show omega4 x * omega5 x * omega3 x = omega3 x * omega4 x * omega5 x by ring]

/-! ## The wall line of facet `126` -/

private theorem ev_lin {A B : ℝ} (h : 0 < A) : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < A + η * B := by
  have hc : Continuous (fun η : ℝ => A + η * B) := by fun_prop
  have ht : Tendsto (fun η : ℝ => A + η * B) (𝓝 0) (𝓝 A) := by simpa using hc.tendsto 0
  exact nhdsWithin_le_nhds (ht.eventually (lt_mem_nhds h))

/-! ## The foot `r26` -/

/-- The foot of the tie `z2 = z6` on the wall line of `126`: `r26 = (g_b - G_bc) / (g_c - G_bc)`. -/
noncomputable def r26 (x : Fin 7 → ℝ³) : ℝ :=
  (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫) /
    (⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)

/-! ## L2 = CW2: Lemma F4 on wall `126` (cells `0.5.2.6` above the window, `0.2.6.4` below it) -/

/-- Rim `0.2.6.4` (vertices `1, 3, 5` hidden; the `π_24` twin of `0.5.2.6`). -/
def c0264 : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def U0264 : Finset (Fin 9) := {2, 3, 6, 7, 8}
def Dn0264 : Finset (Fin 9) := {0, 1, 4, 5}

theorem cyc0264 : S0xCycUD s0x_S24 c0264 U0264 Dn0264 := by decide

/-! ## L3 = WF2: the window foot on wall `126` (pentagon `0.4.6.2.5`) -/

private theorem zmod5_cases (B : ZMod 5) : B = 0 ∨ B = 1 ∨ B = 2 ∨ B = 3 ∨ B = 4 := by
  revert B; decide

end Minimality.T24.WallFoot126
