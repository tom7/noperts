import Minimality.Cell1LevD
import Minimality.Type24HoleAtlas
import Minimality.RimOrder


set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev

namespace Minimality.Cell1Lev6

variable {x : Fin 7 → ℝ³}

/-- the 6-rim `4-6-1-2-5-3` -/
def rim6 : ZMod 6 → Fin 7 := ![4, 6, 1, 2, 5, 3]

/-- up facets at `u5`: `235, 236, 346`... i.e. indices 5,6,7,8 -/
def U6 : Finset (Fin 9) := {5, 6, 7, 8}

theorem rim6_inj : Function.Injective rim6 := by decide
theorem rim6_cyc : S0xCycUD s0x_S24 rim6 U6 (Finset.univ \ U6) := by decide

/-- `RobUni` of the 6-rim profile `z0 < z1 < z2 < z3`, `z0 < z5 < z4` (increasing then decreasing). -/
theorem robUni6 {z : ZMod 6 → ℝ} (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3)
    (h54 : z 5 < z 4) (h05 : z 0 < z 5) : RobUni z := by
  refine Minimality.GenRev.robUni_of_noAlt ({0} : Finset (ZMod 6)) {3, 4} ?_ ?_ ?_
  · intro v hv
    have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by revert hv; revert v; decide
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl h01
    · exact Or.inl h12
    · exact Or.inl h23
    · exact Or.inr h54
    · exact Or.inr h05
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 5 := by revert hv; revert v; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inr h01
    · exact Or.inr h12
    · exact Or.inr h23
    · exact Or.inl h54
  · intro B b c d hb hbc hcd hd6 ⟨_, h2, _, h4⟩
    have hbd : ((b : ℕ) : ZMod 6) = ((d : ℕ) : ZMod 6) := by
      have e : B + (b : ZMod 6) = B + (d : ZMod 6) := by
        have := (Finset.mem_singleton.1 h2)
        have := (Finset.mem_singleton.1 h4)
        simp_all
      exact add_left_cancel e
    rw [ZMod.natCast_eq_natCast_iff'] at hbd
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbd
    omega

/-- the perturbed view -/
noncomputable def uD (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ := capView x (-1) 1 (eps x - δ)

theorem inner_uD (d : ℝ³) (δ : ℝ) :
    ⟪d, uD x δ⟫ = ⟪d, uV x⟫ - δ * ⟪d, x 6 - x 1⟫ := by
  simp only [uD, uV, capView, inner_add_right, real_inner_smul_right]; ring

theorem ev_neg_d (d : ℝ³) (h : ⟪d, uV x⟫ < 0) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪d, uD x δ⟫ < 0 := by
  have := T24.Belt.ev_neg (⟪d, uV x⟫) (-⟪d, x 6 - x 1⟫) h
  filter_upwards [this] with δ hδ
  rw [inner_uD]; linarith

theorem ev_pos_d (d : ℝ³) (h : 0 < ⟪d, uV x⟫) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪d, uD x δ⟫ := by
  have := ev_neg_d (x := x) (-d) (by rw [inner_neg_left]; linarith)
  filter_upwards [this] with δ hδ
  rw [inner_neg_left] at hδ; linarith

theorem uD_z6 (F : S0xFac 9 s0x_S24 x) {δ : ℝ} (hδ : 0 < δ) :
    ⟪x 6 - x 1, uD x δ⟫ < 0 := by
  rw [inner_uD, z6_uV F]
  have := G22_pos F
  unfold G22 at this
  nlinarith

/-- **Core.**  Strict signs of the nine facets at `uV`, three-cycle depth order at `uV`:
a perturbation toward `-(x6 - x1)` makes the 6-rim `RobUni` in an open cell: contradiction with the hole. -/
theorem lev6_core (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F)
    (hfac : ∀ t : Fin 9, (t ∈ U6 → 0 < ⟪F.N t, uV x⟫) ∧ (t ∉ U6 → ⟪F.N t, uV x⟫ < 0))
    (s4 : ⟪x 4 - x 1, uV x⟫ < 0) (s2 : 0 < ⟪x 2 - x 1, uV x⟫) (s3 : 0 < ⟪x 3 - x 1, uV x⟫)
    (s35 : ⟪x 3 - x 1, uV x⟫ < ⟪x 5 - x 1, uV x⟫) : False := by
  have hz6 := z6_uV F
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : Fin 9,
      (t ∈ U6 → 0 < ⟪F.N t, uD x δ⟫) ∧ (t ∉ U6 → ⟪F.N t, uD x δ⟫ < 0) := by
    refine Filter.eventually_all.2 (fun t => ?_)
    by_cases ht : t ∈ U6
    · filter_upwards [ev_pos_d (x := x) (F.N t) ((hfac t).1 ht)] with δ hδ
      exact ⟨fun _ => hδ, fun h' => absurd ht h'⟩
    · filter_upwards [ev_neg_d (x := x) (F.N t) ((hfac t).2 ht)] with δ hδ
      exact ⟨fun h' => absurd h' ht, fun _ => hδ⟩
  have d46 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x 4 - x 6, uD x δ⟫ < 0 := ev_neg_d _ (by
    have : x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
    rw [this, inner_sub_left, hz6]; linarith)
  have d12 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x 1 - x 2, uD x δ⟫ < 0 := ev_neg_d _ (by
    have : x 1 - x 2 = -(x 2 - x 1) := by abel
    rw [this, inner_neg_left]; linarith)
  have d35 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x 3 - x 5, uD x δ⟫ < 0 := ev_neg_d _ (by
    have : x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) := by abel
    rw [this, inner_sub_left]; linarith)
  have d43 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x 4 - x 3, uD x δ⟫ < 0 := ev_neg_d _ (by
    have : x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) := by abel
    rw [this, inner_sub_left]; linarith)
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4, hδ5, hδ0⟩ :=
    (e1.and (d46.and (d12.and (d35.and (d43.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))).exists
  have hδpos : 0 < δ := hδ0
  have z61 := uD_z6 F hδpos
  -- depth chain
  have hR : RobUni (fun i => ⟪x (rim6 i), uD x δ⟫) := by
    have sub : ∀ a b : Fin 7, ⟪x a - x b, uD x δ⟫ = ⟪x a, uD x δ⟫ - ⟪x b, uD x δ⟫ := by
      intro a b; rw [inner_sub_left]
    refine robUni6 ?_ ?_ ?_ ?_ ?_
    · show ⟪x 4, uD x δ⟫ < ⟪x 6, uD x δ⟫
      have := sub 4 6; linarith
    · show ⟪x 6, uD x δ⟫ < ⟪x 1, uD x δ⟫
      have := sub 6 1; linarith
    · show ⟪x 1, uD x δ⟫ < ⟪x 2, uD x δ⟫
      have := sub 1 2; linarith
    · show ⟪x 3, uD x δ⟫ < ⟪x 5, uD x δ⟫
      have := sub 3 5; linarith
    · show ⟪x 4, uD x δ⟫ < ⟪x 3, uD x δ⟫
      have := sub 4 3; linarith
  have hcell : CellAt F U6 (Finset.univ \ U6) (uD x δ) :=
    ⟨fun t ht => (hδ1 t).1 ht, fun t ht => (hδ1 t).2 (by simpa using ht)⟩
  exact h.2.2.2.1 (T24.Atlas.closedCell_lexAny (by norm_num) F rim6_inj rim6_cyc hcell hcell.cellLe hR)


theorem inner_pos_of_zrow (F : S0xFac 9 s0x_S24 x) {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) :
    (0 < zrow x X Y ↔ 0 < ⟪x v - x 1, uV x⟫) ∧ (zrow x X Y < 0 ↔ ⟪x v - x 1, uV x⟫ < 0) := by
  have e := inner_uV F hu
  have hG := G22_pos F
  constructor
  · constructor
    · exact pos_of_inner F hu
    · intro hp; rw [← e]; exact mul_pos hp hG
  · constructor
    · intro hn; by_contra hc; push Not at hc
      have := mul_nonneg hc hG.le; linarith
    · intro hn; rw [← e]; exact mul_neg_of_neg_of_pos hn hG

theorem hfac_of (F : S0xFac 9 s0x_S24 x) (n0 : ⟪F.N 0, uV x⟫ < 0) (n1 : ⟪F.N 1, uV x⟫ < 0)
    (n2 : ⟪F.N 2, uV x⟫ < 0) (n3 : ⟪F.N 3, uV x⟫ < 0) (n4 : ⟪F.N 4, uV x⟫ < 0)
    (n5 : 0 < ⟪F.N 5, uV x⟫) (n6 : 0 < ⟪F.N 6, uV x⟫) (n7 : 0 < ⟪F.N 7, uV x⟫)
    (n8 : 0 < ⟪F.N 8, uV x⟫) :
    ∀ t : Fin 9, (t ∈ U6 → 0 < ⟪F.N t, uV x⟫) ∧ (t ∉ U6 → ⟪F.N t, uV x⟫ < 0) := by
  intro t
  fin_cases t
  · exact ⟨fun h => absurd h (by decide), fun _ => n0⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n1⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n2⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n3⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n4⟩
  · exact ⟨fun _ => n5, fun h => absurd (by decide) h⟩
  · exact ⟨fun _ => n6, fun h => absurd (by decide) h⟩
  · exact ⟨fun _ => n7, fun h => absurd (by decide) h⟩
  · exact ⟨fun _ => n8, fun h => absurd (by decide) h⟩

/-- **`lev6_fail`.**  On `M3` (`h02 < h12`), at a hole point, with `uV` strictly inside the facing cell
(`235`,`236`,`346` up, the other six down; the `346` sign is the flipped one of `lev16_fail`)
and `z2 > 0`, one of three rows holds: `z4 >= 0`, `z3 <= 0`, `z5 <= z3` (all at `u5`, as `zrow`). -/
theorem lev6_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (hz2 : 0 < zrow x 0 1)
    (k3 : ⟪F.N 3, uV x⟫ < 0) (k4 : ⟪F.N 4, uV x⟫ < 0) (k6 : 0 < ⟪F.N 6, uV x⟫)
    (k8 : 0 < ⟪F.N 8, uV x⟫) :
    0 ≤ zrow x (oblX0 x 4) (oblX2 x 4) ∨ zrow x (oblX0 x 3) (oblX2 x 3) ≤ 0 ∨
      zrow x (oblX0 x 5) (oblX2 x 5) ≤ zrow x (oblX0 x 3) (oblX2 x 3) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hz4, hz3, hz5⟩ := hcon
  have T := T24.M4.type24OfFac F
  have hε := eps_pos F hM3
  have hG := G22_pos F
  obtain ⟨n0, n1, n2, n5, n7⟩ := facets_auto F h hε
  have hu2 : x 2 - x 1 = (0:ℝ) • (x 0 - x 1) + (1:ℝ) • (x 2 - x 1) + (0:ℝ) • (x 6 - x 1) := by module
  have hu3 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [T.rep 3]; module
  have hu4 : x 4 - x 1 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [T.rep 4]; module
  have hu5 : x 5 - x 1 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have s2 := (inner_pos_of_zrow F hu2).1.1 hz2
  have s3 := (inner_pos_of_zrow F hu3).1.1 (by linarith)
  have s4 := (inner_pos_of_zrow F hu4).2.1 hz4
  have e3 := inner_uV F hu3
  have e5 := inner_uV F hu5
  have s35 : ⟪x 3 - x 1, uV x⟫ < ⟪x 5 - x 1, uV x⟫ := by
    by_contra hc; push Not at hc
    have := mul_le_mul_of_nonneg_right hc hG.le
    linarith
  exact lev6_core F h (hfac_of F n0 n1 n2 k3 k4 n5 k6 n7 k8) s4 s2 s3 s35

/-! ### The two discharges of A550 sec. 1 -/

/-- (R1) `z4(u5) >= 0` forces the pure `G`-linear row. -/
theorem R1_lev6 (g22 g00 g11 h01 h02 h12 a b : ℝ) (hg : 0 < g22) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h02n : 0 ≤ h02) (h12n : 0 ≤ h12) (hM : h02 ≤ h12)
    (hz : 0 ≤ g22 * (b * (g11 + h01) - a * (g00 + h01)) - (a * h02 + b * h12) * (h12 - h02)) :
    0 ≤ b * (g11 + h01) - a * (g00 + h01) := by
  have h1 : 0 ≤ (a * h02 + b * h12) * (h12 - h02) :=
    mul_nonneg (by positivity) (sub_nonneg.2 hM)
  have h2 : 0 ≤ g22 * (b * (g11 + h01) - a * (g00 + h01)) := by linarith
  exact nonneg_of_mul_nonneg_right h2 hg

/-- the `Y`-coefficient of `zrow` (it is `zrow 0 1`, the depth of `x2`) -/
noncomputable def Cy (x : Fin 7 → ℝ³) : ℝ := G22 x * (G11 x + h01 x) - h12 x * (h12 x - h02 x)
/-- minus the `X`-coefficient of `zrow` -/
noncomputable def Cx (x : Fin 7 → ℝ³) : ℝ := G22 x * (G00 x + h01 x) + h02 x * (h12 x - h02 x)

theorem Cy_eq_zrow : Cy x = zrow x 0 1 := by unfold Cy zrow; ring

/-- (R3) identity. -/
theorem R3_id (d e p q : ℝ) : zrow x d e - zrow x p q = (e - q) * Cy x - (d - p) * Cx x := by
  unfold zrow Cy Cx; ring

theorem Cx_pos (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x)
    (hM : h02 x ≤ h12 x) : 0 < Cx x := by
  have := G22_pos F
  have := Cell1LevD.G00_pos F
  unfold Cx
  have := mul_pos (G22_pos F) (add_pos_of_pos_of_nonneg (Cell1LevD.G00_pos F) h01n)
  nlinarith [mul_nonneg h02n (sub_nonneg.2 hM)]

theorem Cy_pos (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x)
    (hM3 : h02 x < h12 x) : 0 < Cy x := by
  rw [Cy_eq_zrow]; exact Cell1LevD.row2 F h01n h02n hM3

/-- (R3) `z5 > z3` when `d <= p`, `e >= 1 > q`. -/
theorem R3_lev6 (F : S0xFac 9 s0x_S24 x) (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hM3 : h02 x < h12 x)
    {d e p q : ℝ} (hdp : d ≤ p) (he : 1 ≤ e) (hq : q < 1) :
    zrow x p q < zrow x d e := by
  have h1 := Cy_pos F h01n h02n hM3
  have h2 := Cx_pos F h01n h02n hM3.le
  have := R3_id (x := x) d e p q
  nlinarith [mul_pos (sub_pos.2 (lt_of_lt_of_le hq he)) h1, mul_nonneg (sub_nonneg.2 hdp) h2.le]

/-- **Corollary.**  `lev6_fail` with the shape hypotheses of `lev16_fail_M3` (the `346` row replaced by
its flipped sign); `z2 > 0`, `n3`, `n4`, `n6` discharged from `Cell1LevD`. -/
theorem lev6_fail_M3 (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F) (hM3 : h02 x < h12 x)
    (h01n : 0 ≤ h01 x) (h02n : 0 ≤ h02 x) (hd : oblX0 x 5 ≤ 1)
    (hs : oblX0 x 5 < 1 ∨ 0 < h01 x ∨ 0 < h02 x) (hab : 1 ≤ oblX0 x 4 + oblX2 x 4)
    (h9a : Rows9a x)
    (h235 : oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3) ≤ 0 ∨
      oblX6 x 5 * (oblX0 x 3 * (1 - oblX2 x 5) - oblX0 x 5 * (1 - oblX2 x 3)) ≤
        oblX2 x 5 * (oblX6 x 3 * (oblX0 x 5 + oblX2 x 5 - 1) -
          oblX6 x 5 * (oblX0 x 3 + oblX2 x 3 - 1)))
    (k8 : 0 < ⟪F.N 8, uV x⟫) :
    0 ≤ zrow x (oblX0 x 4) (oblX2 x 4) ∨ zrow x (oblX0 x 3) (oblX2 x 3) ≤ 0 ∨
      zrow x (oblX0 x 5) (oblX2 x 5) ≤ zrow x (oblX0 x 3) (oblX2 x 3) := by
  have hC : T24.CbarIn x := h.1
  have hε := eps_pos F hM3
  have r5 := Cell1LevD.row5 F hC h01n h02n hd hs h9a
  have hE := Cell1LevD.eps_lt F r5
  exact lev6_fail F h hM3 (Cell1LevD.row2 F h01n h02n hM3) (Cell1LevD.n3 F hC hε hE)
    (Cell1LevD.n4 F hE hab) (Cell1LevD.n6 F hε hE h235) k8

end Minimality.Cell1Lev6
