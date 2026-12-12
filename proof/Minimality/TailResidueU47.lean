module

public import Minimality.TailLam2Split
public import Minimality.Type24Wall3Cover
public import Minimality.Chamber24
public import Minimality.TailR0Cells

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-!
# S680: the `u47` view on the `046` wall of `0536` (L677b)

`u47 x F = (f₇ x₆ - f₇ x₄) • (x₄ - x₀) + (f₇ x₄ - f₇ x₀) • (x₄ - x₆)` lies in the plane of `046` and has
`⟪N 236, u47⟫ = 0`: it is the `236`-edge-on end of the `046` wall `[x₄ - x₀, x₄ - x₆]` of `0536` (a positive
multiple of `ρ₄ = N046 × N236` of w677).  Strict facings and strict depth comparisons are open along the wall, so a
wall view just inside the end carries a strict `RobUni` sign system of the rim `0.6.3.5` unless the rim depths at
`u47` alternate.  `C0536E` (a hole fact) forbids such a system, so on the hole the `u47` depths alternate (or a
tie / a facing letter fails).
-/

namespace Minimality.TailResidueU47

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.RimCell Minimality.EdgeTilt
  Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.MidTiltFix Minimality.MidTwoView Minimality.MidG0
  Minimality.MidG0Seam Minimality.MidG0SeamR Minimality.T24 Minimality.T24.TailHinge Minimality.Frame
  Minimality.T24.M4 Minimality.MidG0SeamS Minimality.Seam295 Minimality.Seam297
  Minimality.EdgeTieBridge Minimality.EdgeTieBridge.SeamInst Minimality.SeamRoute
  Minimality.SeamRoute2 Minimality.T24.ResidueRows Minimality.TailFlipFacet Minimality.SeamRoute3
  Minimality.SeamRoute4 Minimality.Seam311 Minimality.Seam316 Minimality.T24.A1
  Minimality.Seam321 Minimality.Seam333 Minimality.Seam336 Minimality.SeamRoute5
  Minimality.SeamRoute6 Minimality.Seam341 Minimality.Seam353 Minimality.Seam356
  Minimality.Seam330 Minimality.Seam337 Minimality.Seam358 Minimality.SeamGeCert
  Minimality.SeamGeBase Minimality.SeamView32 Minimality.SeamView32Frame
  Minimality.SeamView32One Minimality.SeamGeView32 Minimality.SeamUniform Minimality.SeamAFull
  Minimality.SeamT1Neg Minimality.SeamT1Pos Minimality.SeamT1NegS
  Minimality.T24.SeamCarve Minimality.T24.Corner Minimality.T24.Stmt Minimality.MidG0SeamT1
  Minimality.MidG0SeamT1B
  Minimality.SeamT1Wire Minimality.TailWire Minimality.T24.ResidueRows Minimality.T24.Z0 Minimality.CoverOB1
  Minimality.TailSplit Minimality.TailK2Wire Minimality.TailClassA Minimality.TailK2Close Minimality.T24.Corner Minimality.TailAssembly Minimality.TailTies Minimality.TailFlipFacet
open Filter Minimality.T24.Cell Minimality.TailLam2Split Minimality.TailR0Cells

variable {x : Fin 7 → ℝ³}

/-! ## Generic: a strict system at the end of a wall segment holds just inside -/

/-- If every form is positive at the point `A • E0 + B • E1` (`A > 0`, `B ≥ 0`) or vanishes there and increases
towards `E1`, then the forms hold strictly at some point of the open segment (`SegLet`). -/
theorem segLet_near {ι : Type*} [Fintype ι] (n : ι → ℝ³) (E0 E1 : ℝ³) {A B : ℝ} (hA : 0 < A)
    (hB : 0 ≤ B)
    (h : ∀ i, 0 < ⟪n i, A • E0 + B • E1⟫ ∨ (⟪n i, A • E0 + B • E1⟫ = 0 ∧ ⟪n i, E0⟫ < ⟪n i, E1⟫)) :
    SegLet n E0 E1 := by
  rw [segLet_iff]
  have hAB : 0 < A + B := by linarith
  set l0 : ℝ := B / (A + B) with hl0
  have hl00 : 0 ≤ l0 := div_nonneg hB hAB.le
  have hl01 : l0 < 1 := by rw [hl0, div_lt_one hAB]; linarith
  have key : ∀ i, ∀ᶠ l in 𝓝[>] l0, 0 < (1 - l) * ⟪n i, E0⟫ + l * ⟪n i, E1⟫ := by
    intro i
    have e : (1 - l0) * ⟪n i, E0⟫ + l0 * ⟪n i, E1⟫ = ⟪n i, A • E0 + B • E1⟫ / (A + B) := by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hl0]
      field_simp
      ring
    rcases h i with hp | ⟨hz, hs⟩
    · have h0 : 0 < (1 - l0) * ⟪n i, E0⟫ + l0 * ⟪n i, E1⟫ := by rw [e]; exact div_pos hp hAB
      have hc : Continuous fun l : ℝ => (1 - l) * ⟪n i, E0⟫ + l * ⟪n i, E1⟫ := by fun_prop
      exact nhdsWithin_le_nhds ((hc.tendsto l0).eventually (lt_mem_nhds h0))
    · have h0 : (1 - l0) * ⟪n i, E0⟫ + l0 * ⟪n i, E1⟫ = 0 := by rw [e, hz, zero_div]
      filter_upwards [self_mem_nhdsWithin] with l hl
      have hl' : l0 < l := hl
      nlinarith [mul_pos (sub_pos.2 hl') (sub_pos.2 hs)]
  have hlt : ∀ᶠ l in 𝓝[>] l0, l < 1 := nhdsWithin_le_nhds (gt_mem_nhds hl01)
  obtain ⟨l, hk, hl1, hgt⟩ :=
    ((eventually_all.2 key).and (hlt.and (self_mem_nhdsWithin (s := Set.Ioi l0) (a := l0)))).exists
  have hgt' : l0 < l := hgt
  refine ⟨l, by linarith, hl1, fun i => ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact hk i

/-! ## Generic: a 4-rim with no strict `RobUni` sign system alternates -/

theorem rForm_inner {k : ℕ} (X : ZMod k → ℝ³) (i0 : ZMod k) (L : ℕ) (j : ZMod k) (w : ℝ³) :
    ⟪rForm X i0 L j, w⟫ =
      if (j - i0).val < L then ⟪X (j + 1), w⟫ - ⟪X j, w⟫ else ⟪X j, w⟫ - ⟪X (j + 1), w⟫ := by
  unfold rForm
  split_ifs <;> simp only [inner_sub_left]

theorem zmod4_cases' (j : ZMod 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide

theorem s680_z01 : (0 : ZMod 4) + 1 = 1 := by decide
theorem s680_z12 : (1 : ZMod 4) + 1 = 2 := by decide
theorem s680_z23 : (2 : ZMod 4) + 1 = 3 := by decide
theorem s680_z30 : (3 : ZMod 4) + 1 = 0 := by decide

macro "sys4_tac" : tactic =>
  `(tactic| (intro j; rcases zmod4_cases' j with hj | hj | hj | hj <;> subst hj <;> rw [rForm_inner] <;>
    (try simp only [s680_z01, s680_z12, s680_z23, s680_z30]) <;> split_ifs with hh <;>
    first | exact absurd hh (by decide) | linarith))

/-- **No strict `RobUni` sign system on a 4-rim with strict consecutive depths ⇒ the depths alternate.** -/
theorem alt4 (X : ZMod 4 → ℝ³) (w : ℝ³) (h : ∀ (i0 : ZMod 4) (L : ℕ), ¬ ∀ j, 0 < ⟪rForm X i0 L j, w⟫)
    (h01 : ⟪X 0, w⟫ ≠ ⟪X 1, w⟫) (h12 : ⟪X 1, w⟫ ≠ ⟪X 2, w⟫) (h23 : ⟪X 2, w⟫ ≠ ⟪X 3, w⟫)
    (h30 : ⟪X 3, w⟫ ≠ ⟪X 0, w⟫) :
    (⟪X 1, w⟫ < ⟪X 0, w⟫ ∧ ⟪X 1, w⟫ < ⟪X 2, w⟫ ∧ ⟪X 3, w⟫ < ⟪X 0, w⟫ ∧ ⟪X 3, w⟫ < ⟪X 2, w⟫) ∨
    (⟪X 0, w⟫ < ⟪X 1, w⟫ ∧ ⟪X 2, w⟫ < ⟪X 1, w⟫ ∧ ⟪X 0, w⟫ < ⟪X 3, w⟫ ∧ ⟪X 2, w⟫ < ⟪X 3, w⟫) := by
  rcases h01.lt_or_gt with a | a <;> rcases h12.lt_or_gt with b | b <;> rcases h23.lt_or_gt with c | c <;>
    rcases h30.lt_or_gt with d | d <;>
    first
    | (left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    | (right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)
    | (exfalso; apply h 0 1; sys4_tac)
    | (exfalso; apply h 0 2; sys4_tac)
    | (exfalso; apply h 0 3; sys4_tac)
    | (exfalso; apply h 1 1; sys4_tac)
    | (exfalso; apply h 1 2; sys4_tac)
    | (exfalso; apply h 1 3; sys4_tac)
    | (exfalso; apply h 2 1; sys4_tac)
    | (exfalso; apply h 2 2; sys4_tac)
    | (exfalso; apply h 2 3; sys4_tac)
    | (exfalso; apply h 3 1; sys4_tac)
    | (exfalso; apply h 3 2; sys4_tac)
    | (exfalso; apply h 3 3; sys4_tac)

/-! ## The `u47` view -/

/-- The `u47` view: the point of the `046` wall line where `236` is edge-on (positive multiple of `ρ₄`). -/
noncomputable def u47 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (F.f 7 (x 6) - F.f 7 (x 4)) • (x 4 - x 0) + (F.f 7 (x 4) - F.f 7 (x 0)) • (x 4 - x 6)

/-- Depth of vertex `i` at `u47`. -/
noncomputable def zu (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (i : Fin 7) : ℝ := ⟪x i, u47 x F⟫

theorem facet_u47 (F : S0xFac 9 s0x_S24 x) (k : Fin 9) :
    ⟪F.N k, u47 x F⟫ = (F.f 7 (x 6) - F.f 7 (x 4)) * (F.f k (x 4) - F.f k (x 0)) +
      (F.f 7 (x 4) - F.f 7 (x 0)) * (F.f k (x 4) - F.f k (x 6)) := by
  rw [u47, inner_add_right, real_inner_smul_right, real_inner_smul_right, F.inner_sub, F.inner_sub]

/-- **`C0536E` at `u47`:** with `f₇ x₀ ≤ f₇ x₄` (so `u47` is a wall point of `[x₄ - x₀, x₄ - x₆)` up to a positive
factor), strict facings of `012, 025, 126, 235` and no consecutive depth tie on the rim `0.6.3.5`, the rim depths
at `u47` alternate. -/
theorem c0536E_u47 {F : S0xFac 9 s0x_S24 x} (hE : C0536E x F) (hB : F.f 7 (x 0) ≤ F.f 7 (x 4))
    (h0 : ⟪F.N 0, u47 x F⟫ < 0) (h2 : ⟪F.N 2, u47 x F⟫ < 0) (h5 : ⟪F.N 5, u47 x F⟫ < 0)
    (h6 : ⟪F.N 6, u47 x F⟫ < 0)
    (t06 : zu x F 0 ≠ zu x F 6) (t63 : zu x F 6 ≠ zu x F 3) (t35 : zu x F 3 ≠ zu x F 5)
    (t50 : zu x F 5 ≠ zu x F 0) :
    (zu x F 6 < zu x F 0 ∧ zu x F 6 < zu x F 3 ∧ zu x F 5 < zu x F 0 ∧ zu x F 5 < zu x F 3) ∨
    (zu x F 0 < zu x F 6 ∧ zu x F 3 < zu x F 6 ∧ zu x F 0 < zu x F 5 ∧ zu x F 3 < zu x F 5) := by
  have hA : 0 < F.f 7 (x 6) - F.f 7 (x 4) := by
    rw [F.zero 7 6 (by decide)]; linarith [F.neg 7 4 (by decide)]
  have h7 : ⟪F.N 7, u47 x F⟫ = 0 := by rw [facet_u47]; ring
  have h7s : ⟪-F.N 7, x 4 - x 0⟫ < ⟪-F.N 7, x 4 - x 6⟫ := by
    rw [inner_neg_left, inner_neg_left, F.inner_sub, F.inner_sub, F.zero 7 6 (by decide)]
    linarith [F.neg 7 0 (by decide)]
  refine alt4 (fun i => x (cell0536.r i)) (u47 x F) ?_ t06 t63 t35 t50
  intro i0 L hpos
  apply hE.1 i0 L
  apply segLet_near _ _ _ hA (sub_nonneg.2 hB)
  rintro (k | j)
  · fin_cases k
    · left; show 0 < ⟪-F.N 0, u47 x F⟫; rw [inner_neg_left]; linarith
    · left; show 0 < ⟪-F.N 2, u47 x F⟫; rw [inner_neg_left]; linarith
    · left; show 0 < ⟪-F.N 5, u47 x F⟫; rw [inner_neg_left]; linarith
    · left; show 0 < ⟪-F.N 6, u47 x F⟫; rw [inner_neg_left]; linarith
    · right
      show ⟪-F.N 7, u47 x F⟫ = 0 ∧ ⟪-F.N 7, x 4 - x 0⟫ < ⟪-F.N 7, x 4 - x 6⟫
      rw [inner_neg_left, h7, neg_zero]
      exact ⟨rfl, h7s⟩
  · exact Or.inl (hpos j)

/-! ## The hole gives the wall-end facts `f₇ x₀ ≤ f₇ x₄` and the `126` facing -/

/-- On the tail part of the hole: `f₇ x₀ ≤ f₇ x₄` (from `L2p ≤ L1p` of `NoCellIneqs9`) and `126` faces away from
`u47` (from `a₄ + c₄ > 1`). -/
theorem u47_wall_facts {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t) (hT : Tail x) :
    F.f 7 (x 0) ≤ F.f 7 (x 4) ∧ ⟪F.N 5, u47 x F⟫ < 0 := by
  have C := tailCtx_of hdom hT
  have H := C.facts
  have hch := chamber24_of_hole hdom
  have hL := hch.noCell.1.2.2.2.2.2.2.1
  obtain ⟨c0, c1, c2⟩ := NoCell24.coords_of_facts H
  simp only [NoCell24.L1p, NoCell24.L2p, NoCell24.cfgY, NoCell24.Cfg.p, NoCell24.Cfg.q,
    NoCell24.Cfg.r] at hL
  have hβ : 0 ≤ frameY x 1 0 2 6 3 0 * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2) -
      (frameY x 1 0 2 6 4 0 - 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1) := by
    rw [c0, c1, c2]; nlinarith [hL]
  have z72 := F.zero 7 2 (by decide)
  have z73 := F.zero 7 3 (by decide)
  have z76 := F.zero 7 6 (by decide)
  have z51 := F.zero 5 1 (by decide)
  have z52 := F.zero 5 2 (by decide)
  have z56 := F.zero 5 6 (by decide)
  have n71 := F.neg 7 1 (by decide)
  have n50 := F.neg 5 0 (by decide)
  have e3 := fac_eval_Yf F 7 3
  have e4 := fac_eval_Yf F 7 4
  have e54 := fac_eval_Yf F 5 4
  simp only [z72, z73, z76] at e3 e4
  simp only [z51, z52, z56] at e54
  have hp := H.p30
  have hb := H.p41
  have hac := C.hA4
  have key : frameY x 1 0 2 6 3 0 * (F.f 7 (x 4) - F.f 7 (x 0)) =
      -F.f 7 (x 1) * (frameY x 1 0 2 6 3 0 * (frameY x 1 0 2 6 4 1 + frameY x 1 0 2 6 4 2) -
      (frameY x 1 0 2 6 4 0 - 1) * (frameY x 1 0 2 6 3 1 + frameY x 1 0 2 6 3 2 - 1)) := by
    linear_combination frameY x 1 0 2 6 3 0 * e4 - (frameY x 1 0 2 6 4 0 - 1) * e3
  have hpos : 0 ≤ frameY x 1 0 2 6 3 0 * (F.f 7 (x 4) - F.f 7 (x 0)) := by
    rw [key]; exact mul_nonneg (by linarith) hβ
  refine ⟨by nlinarith, ?_⟩
  have key5 : ⟪F.N 5, u47 x F⟫ =
      F.f 5 (x 0) * F.f 7 (x 1) * (1 - frameY x 1 0 2 6 4 0 - frameY x 1 0 2 6 4 1 - frameY x 1 0 2 6 4 2) := by
    rw [facet_u47, z76, z56]
    linear_combination F.f 5 (x 0) * e4 - F.f 7 (x 0) * e54
  rw [key5]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg n50 n71) (by linarith)

/-! ## The `u47` letter on the hole and the narrowed residue Prop -/

/-- **The `u47` letter:** the `u47` rim depths have `z₅, z₆ < z₀, z₃` (the exact open side of u47, s681), or the other alternation
`z₀, z₃ < z₅, z₆`, or a consecutive rim tie, or a facing of `012, 025, 235` at `u47` fails (SAMPLED: never). -/
def U47Open (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  (zu x F 5 < zu x F 0 ∧ zu x F 5 < zu x F 3 ∧ zu x F 6 < zu x F 0 ∧ zu x F 6 < zu x F 3) ∨
  (zu x F 0 < zu x F 6 ∧ zu x F 3 < zu x F 6 ∧ zu x F 0 < zu x F 5 ∧ zu x F 3 < zu x F 5) ∨
  zu x F 0 = zu x F 6 ∨ zu x F 6 = zu x F 3 ∨ zu x F 3 = zu x F 5 ∨ zu x F 5 = zu x F 0 ∨
  0 ≤ ⟪F.N 0, u47 x F⟫ ∨ 0 ≤ ⟪F.N 2, u47 x F⟫ ∨ 0 ≤ ⟪F.N 6, u47 x F⟫

/-- **L677b:** every tail point of the core-rest domain satisfies the `u47` letter. -/
theorem u47Open_of_dom {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hdom : CoreRestDomain x F s t) (hT : Tail x) :
    U47Open x F := by
  have hE : C0536E x F := holeLeaf_c0536E hdom.2.1.1
  obtain ⟨hB, h5⟩ := u47_wall_facts hdom hT
  unfold U47Open
  by_cases t1 : zu x F 0 = zu x F 6
  · exact Or.inr (Or.inr (Or.inl t1))
  by_cases t2 : zu x F 6 = zu x F 3
  · exact Or.inr (Or.inr (Or.inr (Or.inl t2)))
  by_cases t3 : zu x F 3 = zu x F 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl t3))))
  by_cases t4 : zu x F 5 = zu x F 0
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl t4)))))
  by_cases f0 : 0 ≤ ⟪F.N 0, u47 x F⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f0))))))
  by_cases f2 : 0 ≤ ⟪F.N 2, u47 x F⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl f2)))))))
  by_cases f6 : 0 ≤ ⟪F.N 6, u47 x F⟫
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr f6)))))))
  rw [not_le] at f0 f2 f6
  rcases c0536E_u47 hE hB f0 f2 h5 f6 t1 t2 t3 t4 with hA | hB'
  · exact Or.inl ⟨hA.2.2.1, hA.2.2.2, hA.1, hA.2.1⟩
  · exact Or.inr (Or.inl hB')

/-- `TailResidueRCoreOpen` with the extra hypothesis `U47Open x F` (main disjunct `z₅, z₆ < min(z₀, z₃)`). -/
def TailResidueRU47 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ClassC x F → ¬ Q45HalfPred F → ¬ CellK2 x →
      0 ≤ LamD (Yf x) → Yf x 3 0 < Yf x 4 0 → Yf x 4 2 ≤ Yf x 3 2 → 0 ≤ Lam2 x →
      U47Open x F → IsRupert (univ.image x)

theorem residueR_of_u47 (h : TailResidueRU47) : TailResidueRCoreOpen := by
  intro x F s t hdom hT hc hq hK hL hp hc2 hL2
  exact h x F s t hdom hT hc hq hK hL hp hc2 hL2 (u47Open_of_dom hdom hT)

end Minimality.TailResidueU47
