import Minimality.Cell1Lev6
import Minimality.Cell1LevD
import Minimality.Type24HoleAtlas
import Minimality.RimOrder
import Minimality.Cell1Mirror

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Filter
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.HC Minimality.T24 Minimality.Cell1Wire
  Minimality.Cell1E5T Minimality.Cell1E5T6 Minimality.Cell1E9EP Minimality.Cell1Lev

namespace Minimality.Cell1E2S

variable {x : Fin 7 → ℝ³}

/-- the 5-rim `2-5-0-6-3` -/
def rimE2 : ZMod 5 → Fin 7 := ![2, 5, 0, 6, 3]
/-- up facets `0345, 046, 235, 346` -/
def UE2 : Finset (Fin 9) := {3, 4, 6, 8}

theorem rimE2_inj : Function.Injective rimE2 := by decide
theorem rimE2_cyc : S0xCycUD s0x_S24 rimE2 UE2 (Finset.univ \ UE2) := by decide

/-- `RobUni` of a 5-rim with unique minimum at position 0 and maximum among positions 3, 4. -/
theorem robUni5 {z : ZMod 5 → ℝ} (h01 : z 0 < z 1) (h12 : z 1 < z 2) (h23 : z 2 < z 3)
    (h40 : z 0 < z 4) : RobUni z := by
  refine Minimality.GenRev.robUni_of_noAlt ({0} : Finset (ZMod 5)) {3, 4} ?_ ?_ ?_
  · intro v hv
    have : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by revert hv; revert v; decide
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl h01
    · exact Or.inl h12
    · exact Or.inl h23
    · exact Or.inr h40
  · intro v hv
    have : v = 0 ∨ v = 1 ∨ v = 2 := by revert hv; revert v; decide
    rcases this with rfl | rfl | rfl
    · exact Or.inr h01
    · exact Or.inr h12
    · exact Or.inr h23
  · intro B b c d hb hbc hcd hd5 ⟨_, h2, _, h4⟩
    have hbd : ((b : ℕ) : ZMod 5) = ((d : ℕ) : ZMod 5) := by
      have e : B + (b : ZMod 5) = B + (d : ZMod 5) := by
        have := (Finset.mem_singleton.1 h2)
        have := (Finset.mem_singleton.1 h4)
        simp_all
      exact add_left_cancel e
    rw [ZMod.natCast_eq_natCast_iff'] at hbd
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hbd
    omega

/-- the pure-shape base view `(1, 0, 1)` in the frame `(x0 - x1, x2 - x1, x6 - x1)` -/
noncomputable def u0 (x : Fin 7 → ℝ³) : ℝ³ := capView x 1 0 1
/-- the view `(1, δ, 1)` -/
noncomputable def uE2 (x : Fin 7 → ℝ³) (δ : ℝ) : ℝ³ := capView x 1 δ 1

theorem inner_uE (d : ℝ³) (δ : ℝ) : ⟪d, uE2 x δ⟫ = ⟪d, u0 x⟫ + ⟪d, x 2 - x 1⟫ * δ := by
  simp only [uE2, u0, capView, inner_add_right, real_inner_smul_right]; ring

theorem ev_neg_E (d : ℝ³) (h : ⟪d, u0 x⟫ < 0) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪d, uE2 x δ⟫ < 0 := by
  filter_upwards [T24.Belt.ev_neg (⟪d, u0 x⟫) (⟪d, x 2 - x 1⟫) h] with δ hδ
  rw [inner_uE]; exact hδ

theorem ev_pos_E (d : ℝ³) (h : 0 < ⟪d, u0 x⟫) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ⟪d, uE2 x δ⟫ := by
  filter_upwards [ev_neg_E (x := x) (-d) (by rw [inner_neg_left]; linarith)] with δ hδ
  rw [inner_neg_left] at hδ; linarith

theorem ev_lt_E (a b : Fin 7) (h : ⟪x a, u0 x⟫ < ⟪x b, u0 x⟫) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ⟪x a, uE2 x δ⟫ < ⟪x b, uE2 x δ⟫ := by
  filter_upwards [ev_neg_E (x := x) (x a - x b) (by rw [inner_sub_left]; linarith)] with δ hδ
  rw [inner_sub_left] at hδ; linarith

/-- facet values at `u0` -/
theorem n0_u0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 0, u0 x⟫ < 0 := by
  rw [u0, T24.Belt.inner_cap, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  nlinarith [F.neg 0 6 (by decide)]

theorem n1_u0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, u0 x⟫ = 0 := by
  rw [u0, T24.Belt.inner_cap, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

theorem n1_x2 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 1, x 2 - x 1⟫ < 0 := by
  rw [F.inner_sub, F.zero 1 1 (by decide)]
  linarith [F.neg 1 2 (by decide)]

theorem n2_u0 (F : S0xFac 9 s0x_S24 x) (ho5 : 1 < omega5 x) : ⟪F.N 2, u0 x⟫ < 0 := by
  have h1 := F.neg 2 1 (by decide)
  have := f2rel F
  rw [u0, T24.Belt.inner_cap, F.zero 2 0 (by decide), F.zero 2 2 (by decide)]
  nlinarith

theorem n4_u0 (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, u0 x⟫ := by
  rw [u0, T24.Belt.inner_cap, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  nlinarith [F.neg 4 1 (by decide)]

theorem n5_u0 (F : S0xFac 9 s0x_S24 x) : ⟪F.N 5, u0 x⟫ < 0 := by
  rw [u0, T24.Belt.inner_cap, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  nlinarith [F.neg 5 0 (by decide)]

theorem n7_u0 (F : S0xFac 9 s0x_S24 x) (ho3 : 1 < omega3 x) : ⟪F.N 7, u0 x⟫ < 0 := by
  have h1 := F.neg 7 1 (by decide)
  have := T24.Belt.f7_rel F
  rw [u0, T24.Belt.inner_cap, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  nlinarith

theorem hfac_u0 (F : S0xFac 9 s0x_S24 x) (ho5 : 1 < omega5 x) (ho3 : 1 < omega3 x)
    (k3 : 0 < ⟪F.N 3, u0 x⟫) (k6 : 0 < ⟪F.N 6, u0 x⟫) (k8 : 0 < ⟪F.N 8, u0 x⟫) :
    ∀ t : Fin 9, t ≠ 1 → (t ∈ UE2 → 0 < ⟪F.N t, u0 x⟫) ∧ (t ∉ UE2 → ⟪F.N t, u0 x⟫ < 0) := by
  intro t ht
  fin_cases t
  · exact ⟨fun h => absurd h (by decide), fun _ => n0_u0 F⟩
  · exact absurd rfl ht
  · exact ⟨fun h => absurd h (by decide), fun _ => n2_u0 F ho5⟩
  · exact ⟨fun _ => k3, fun h => absurd (by decide) h⟩
  · exact ⟨fun _ => n4_u0 F, fun h => absurd (by decide) h⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n5_u0 F⟩
  · exact ⟨fun _ => k6, fun h => absurd (by decide) h⟩
  · exact ⟨fun h => absurd h (by decide), fun _ => n7_u0 F ho3⟩
  · exact ⟨fun _ => k8, fun h => absurd (by decide) h⟩

/-- **E2S core.**  At the pure-shape view `(1, 0, 1)` the depth chain `z2 < z5 < z0 < z6`, `z2 < z3`
contradicts the hole (`o5 > 1`, `o3 > 1` and the three facets `0345, 235, 346` positive at `(1,0,1)`). -/
theorem e2s_fail (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F)
    (ho5 : 1 < omega5 x) (ho3 : 1 < omega3 x)
    (k3 : 0 < ⟪F.N 3, u0 x⟫) (k6 : 0 < ⟪F.N 6, u0 x⟫) (k8 : 0 < ⟪F.N 8, u0 x⟫) :
    ⟪x 5, u0 x⟫ ≤ ⟪x 2, u0 x⟫ ∨ ⟪x 0, u0 x⟫ ≤ ⟪x 5, u0 x⟫ ∨ ⟪x 6, u0 x⟫ ≤ ⟪x 0, u0 x⟫ ∨
      ⟪x 3, u0 x⟫ ≤ ⟪x 2, u0 x⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c25, c50, c06, c23⟩ := hcon
  have hb := hfac_u0 F ho5 ho3 k3 k6 k8
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ t : Fin 9, t ≠ 1 →
      (t ∈ UE2 → 0 < ⟪F.N t, uE2 x δ⟫) ∧ (t ∉ UE2 → ⟪F.N t, uE2 x δ⟫ < 0) := by
    refine Filter.eventually_all.2 (fun t => ?_)
    by_cases ht1 : t = 1
    · exact Filter.Eventually.of_forall (fun _ h' => absurd ht1 h')
    · by_cases ht : t ∈ UE2
      · filter_upwards [ev_pos_E (x := x) (F.N t) ((hb t ht1).1 ht)] with δ hδ
        exact fun _ => ⟨fun _ => hδ, fun h' => absurd ht h'⟩
      · filter_upwards [ev_neg_E (x := x) (F.N t) ((hb t ht1).2 ht)] with δ hδ
        exact fun _ => ⟨fun h' => absurd h' ht, fun _ => hδ⟩
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4, hδ5, hδ0⟩ :=
    (e1.and ((ev_lt_E 2 5 c25).and ((ev_lt_E 5 0 c50).and ((ev_lt_E 0 6 c06).and
      ((ev_lt_E 2 3 c23).and
        (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>] (0:ℝ))))))).exists
  have hδpos : 0 < δ := hδ0
  have n1 : ⟪F.N 1, uE2 x δ⟫ < 0 := by
    rw [inner_uE, n1_u0 F]
    nlinarith [n1_x2 F]
  have hcell : CellAt F UE2 (Finset.univ \ UE2) (uE2 x δ) := by
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have : t ≠ 1 := by rintro rfl; revert ht; decide
      exact (hδ1 t this).1 ht
    · by_cases ht1 : t = 1
      · subst ht1; exact n1
      · exact (hδ1 t ht1).2 (by simpa using ht)
  have hR : RobUni (fun i => ⟪x (rimE2 i), uE2 x δ⟫) :=
    robUni5 hδ2 hδ3 hδ4 hδ5
  exact h.2.2.2.1 (T24.Atlas.closedCell_lexAny (by norm_num) F rimE2_inj rimE2_cyc hcell
    hcell.cellLe hR)


/-! ### G-form of the four failure rows -/

/-- depth difference `<x v - x 1, u0>` for frame coordinates `(X, Y, Z)` of `x v - x 1`, in `(g, h)` form -/
noncomputable def zG (x : Fin 7 → ℝ³) (X Y Z : ℝ) : ℝ :=
  X * G00 x + Z * G22 x - Y * h01 x - (X + Z) * h02 x - Y * h12 x

theorem inner_u0_eq {v : Fin 7} {X Y Z : ℝ}
    (hu : x v - x 1 = X • (x 0 - x 1) + Y • (x 2 - x 1) + Z • (x 6 - x 1)) :
    ⟪x v, u0 x⟫ - ⟪x 1, u0 x⟫ = zG x X Y Z := by
  rw [← inner_sub_left, u0, depth_of_coords hu, zG]
  ring

theorem e2s_failG (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F)
    (ho5 : 1 < omega5 x) (ho3 : 1 < omega3 x)
    (k3 : 0 < ⟪F.N 3, u0 x⟫) (k6 : 0 < ⟪F.N 6, u0 x⟫) (k8 : 0 < ⟪F.N 8, u0 x⟫) :
    zG x (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) ≤ zG x 0 1 0 ∨
    zG x 1 0 0 ≤ zG x (oblX0 x 5) (oblX2 x 5) (oblX6 x 5) ∨
    zG x 0 0 1 ≤ zG x 1 0 0 ∨
    zG x (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) ≤ zG x 0 1 0 := by
  have T := T24.M4.type24OfFac F
  have h2 := inner_u0_eq (x := x) (v := 2) (X := 0) (Y := 1) (Z := 0) (by module)
  have h0 := inner_u0_eq (x := x) (v := 0) (X := 1) (Y := 0) (Z := 0) (by module)
  have h6 := inner_u0_eq (x := x) (v := 6) (X := 0) (Y := 0) (Z := 1) (by module)
  have h3 := inner_u0_eq (x := x) (v := 3) (X := oblX0 x 3) (Y := oblX2 x 3) (Z := oblX6 x 3) (by rw [T.rep 3]; module)
  have h5 := inner_u0_eq (x := x) (v := 5) (X := oblX0 x 5) (Y := oblX2 x 5) (Z := oblX6 x 5) (by rw [T.rep 5]; module)
  rcases e2s_fail F h ho5 ho3 k3 k6 k8 with c | c | c | c
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; linarith

/-- the explicit rows `E2S_25, E2S_50, E2S_06, E2S_23` of A553 in `(g00,g11,g22,h01,h02,h12)`: -/
theorem zG_rows (x : Fin 7 → ℝ³) (d e f p q r : ℝ) :
    zG x 0 1 0 - zG x d e f = -d * G00 x - f * G22 x + (e - 1) * h01 x + (d + f) * h02 x + (e - 1) * h12 x ∧
    zG x d e f - zG x 1 0 0 = (d - 1) * G00 x + f * G22 x - e * h01 x - (d + f - 1) * h02 x - e * h12 x ∧
    zG x 1 0 0 - zG x 0 0 1 = G00 x - G22 x ∧
    zG x 0 1 0 - zG x p q r = -p * G00 x - r * G22 x - (1 - q) * h01 x + (p + r) * h02 x - (1 - q) * h12 x := by
  unfold zG; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-! ### The leaf `E2S_23_DEAD` -/

/-- **E2S_23_DEAD.**  `a * E2S_23 + (p + r) * L_126_22 = -(a p, 0, a r - (p + r)(b + c - 1), a (1 - q), 0, a (1 - q))`
with `E2S_23 >= 0`, `L_126_22 >= 0`, `a r >= (p + r)(b + c - 1)`, `h01, h12 >= 0`, `q <= 1` is impossible. -/
theorem e2s_23_dead_real (g00 g22 h01 h02 h12 a b c p q r : ℝ) (ha : 0 < a) (hp : 0 < p) (hr : 0 < r)
    (hg00 : 0 < g00) (hg22 : 0 ≤ g22) (hh01 : 0 ≤ h01) (hh12 : 0 ≤ h12) (hq : q ≤ 1)
    (hE : 0 ≤ -p * g00 - r * g22 - (1 - q) * h01 + (p + r) * h02 - (1 - q) * h12)
    (hL : 0 ≤ (b + c - 1) * g22 - a * h02)
    (har : (p + r) * (b + c - 1) ≤ a * r) : False := by
  have hid : a * (-p * g00 - r * g22 - (1 - q) * h01 + (p + r) * h02 - (1 - q) * h12) +
      (p + r) * ((b + c - 1) * g22 - a * h02) =
      -(a * p * g00 + (a * r - (p + r) * (b + c - 1)) * g22 + a * (1 - q) * h01 + a * (1 - q) * h12) := by
    ring
  have h1 : 0 ≤ a * (-p * g00 - r * g22 - (1 - q) * h01 + (p + r) * h02 - (1 - q) * h12) :=
    mul_nonneg ha.le hE
  have hpr : 0 ≤ p + r := by linarith
  have h2 : 0 ≤ (p + r) * ((b + c - 1) * g22 - a * h02) := mul_nonneg hpr hL
  have h3 : 0 ≤ (a * r - (p + r) * (b + c - 1)) * g22 := mul_nonneg (by linarith) hg22
  have h4 : 0 ≤ a * (1 - q) * h01 := mul_nonneg (mul_nonneg ha.le (by linarith)) hh01
  have h5 : 0 ≤ a * (1 - q) * h12 := mul_nonneg (mul_nonneg ha.le (by linarith)) hh12
  have h6 : 0 < a * p * g00 := mul_pos (mul_pos ha hp) hg00
  linarith

/-- instance: `a = p = g00 = g22 = 1`, `b + c - 1 = 0`, `q = r = 0`, `h's = 0` satisfy every hypothesis except
`hE` (which then reads `0 <= -1`), as it must. -/
example : ¬ (0 ≤ -(1:ℝ) * 1 - 0 * 1 - (1 - 0) * 0 + (1 + 0) * 0 - (1 - 0) * 0) := by norm_num

theorem e2s_23_dead (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hq : oblX2 x 3 ≤ 1)
    (hE : 0 ≤ zG x 0 1 0 - zG x (oblX0 x 3) (oblX2 x 3) (oblX6 x 3))
    (hL : 0 ≤ (oblX2 x 4 + oblX6 x 4 - 1) * G22 x - oblX0 x 4 * h02 x)
    (har : (oblX0 x 3 + oblX6 x 3) * (oblX2 x 4 + oblX6 x 4 - 1) ≤ oblX0 x 4 * oblX6 x 3) : False := by
  have T := T24.M4.type24OfFac F
  have hrow := (zG_rows x 0 0 0 (oblX0 x 3) (oblX2 x 3) (oblX6 x 3)).2.2.2
  rw [hrow] at hE
  have hh01 : 0 ≤ h01 x := by simp only [h01]; linarith [hO.1]
  have hh12 : 0 ≤ h12 x := by simp only [h12]; linarith [hO.2.2]
  exact e2s_23_dead_real (G00 x) (G22 x) (h01 x) (h02 x) (h12 x) (oblX0 x 4) (oblX2 x 4) (oblX6 x 4)
    (oblX0 x 3) (oblX2 x 3) (oblX6 x 3) (T.X0_pos (v := 4) (by decide)) (T.X0_pos (v := 3) (by decide))
    (T.X6_pos (v := 3) (by decide)) (Cell1LevD.G00_pos F) (G22_pos F).le hh01 hh12 hq hE hL har

/-! ### The `pi24` mirror (rim `6-4-0-2-3`, view `(1, 1, 0)`) -/

theorem u0_pi24 (x : Fin 7 → ℝ³) : u0 (x ∘ Sym.pi24) = capView x 1 1 0 := by
  simp [u0, capView, Function.comp_apply, Sym.pi24_1, Sym.pi24_2, Sym.pi24_6]

/-- **E2S mirror.**  At the view `(1, 1, 0)` (the `pi24` image of `(1, 0, 1)`), with `omega4 > 1`,
`omega3 > 1` and the facets `0345, 346, 235` positive there, one of `z4 <= z6`, `z0 <= z4`, `z2 <= z0`,
`z3 <= z6` holds. -/
theorem e2s_fail' (F : S0xFac 9 s0x_S24 x) (h : T24.HoleLeaf x F)
    (ho4 : 1 < omega4 x) (ho3 : 1 < omega3 x)
    (k3 : 0 < ⟪F.N 3, capView x 1 1 0⟫) (k6 : 0 < ⟪F.N 8, capView x 1 1 0⟫)
    (k8 : 0 < ⟪F.N 6, capView x 1 1 0⟫) :
    ⟪x 4, capView x 1 1 0⟫ ≤ ⟪x 6, capView x 1 1 0⟫ ∨ ⟪x 0, capView x 1 1 0⟫ ≤ ⟪x 4, capView x 1 1 0⟫ ∨
      ⟪x 2, capView x 1 1 0⟫ ≤ ⟪x 0, capView x 1 1 0⟫ ∨ ⟪x 3, capView x 1 1 0⟫ ≤ ⟪x 6, capView x 1 1 0⟫ := by
  have := e2s_fail (Sym.sym24 F) (Cell1Mirror.holeLeaf_pi24 h)
    (by rwa [Sym.omega5_comp_pi24]) (by rwa [Sym.omega3_comp_pi24])
    (by rw [u0_pi24]; simpa [Sym.sym24_N, Sym.sig24] using k3)
    (by rw [u0_pi24]; simpa [Sym.sym24_N, Sym.sig24] using k6)
    (by rw [u0_pi24]; simpa [Sym.sym24_N, Sym.sig24] using k8)
  rw [u0_pi24] at this
  simpa [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_3, Sym.pi24_5, Sym.pi24_6] using this

end Minimality.Cell1E2S
