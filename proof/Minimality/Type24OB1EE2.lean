module

public import Minimality.Type24OB1EE

/-!
# Type 24 on `OB1`: E/E pairs, closers at explicit views (nopert229 notes/OB1-ASSEMBLY.md, section OB1EE2)

`OB1EEOpenEmpty` (Type24OB1Fix) asks that an E/E hole-form pair is never open on both sides.  The end-germ / key
forms of OB1EE are FALSE (27 exact pairs, OB1EEK).  On every sampled exact E/E pair one side has one of three
closers at an EXPLICIT view (nopert229 census OB1EE2, 0 failures):

- `B0At46`: the `B0.t2_20_50` certificate germ just to the right of the crossing `l₄₆` of `z₄ = z₆` on
  `t2W x l = (1 - l)(x₂ - x₀) + l (x₅ - x₀)` (`l₄₆ = ⟪x₄ - x₆, x₂ - x₀⟫ / ⟪x₄ - x₆, x₂ - x₅⟫`); on the samples
  this is the closer of the `a₅ > 1` side;
- `B0EndGermEE` (OB1EE): the end germ at `l* = min(1, 1 / a₅)`; on the samples the closer of the `a₅ ≤ 1` side;
- `P5At3`: the `P.t5_21_61` germ at the zero `l₃` of facet `3` on `w(l) = (1 - l)(x₂ - x₁) + l (x₆ - x₁)` (the right
  end of the `P.t5` facet window when `a₅ < 1 < a₄`), `Rim5OK` there.

Lean content.
- `ob1ee2_GermR`, `B0GermR` (germ to the right at any `l₀ ∈ (0, 1)`: facets `5, 7, 8 > 0`, every certificate form
  positive or zero and rising along `x₅ - x₂`), `b0t2IntHyp_of_germR`.
- `ob1ee2_l46`, `B0At46`; `ob1ee2_l3`, `ob1ee2_w3`, `P5At3`, `ob1ee2_N3_w3` (`⟪F.N 3, w(l₃)⟫ = 0`),
  `p5GermHyp_of_p5At3`.
- `OB1EE2Side`, `ob1ee2_not_open_of_side`; `OB1EE2Close` [OPEN, SAMPLED] (pair: one side has a closer at its
  explicit view; the open-side hypotheses are NOT assumed, so the hypotheses are jointly satisfiable on the
  samples); `ob1EEOpenEmpty_of_ee2Close : OB1EE2Close → OB1EEOpenEmpty`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace Topology
open Filter Set

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone
open Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## Germs to the right on `t2W` -/

/-- `t2W` is affine: `⟪v, t2W x l⟫ = ⟪v, t2W x l₀⟫ + (l - l₀) ⟪v, x₅ - x₂⟫`. -/
theorem ob1ee2_t2W_affine (x : Fin 7 → ℝ³) (v : ℝ³) (l l0 : ℝ) :
    ⟪v, t2W x l⟫ = ⟪v, t2W x l0⟫ + (l - l0) * ⟪v, x 5 - x 2⟫ := by
  simp only [t2W, inner_add_right, real_inner_smul_right, inner_sub_right]
  ring

/-- A form is positive at `t2W x l₀`, or vanishes there and rises along `x₅ - x₂` (so it is positive just to the
right of `l₀`). -/
def ob1ee2_GermR (x : Fin 7 → ℝ³) (v : ℝ³) (l0 : ℝ) : Prop :=
  0 < ⟪v, t2W x l0⟫ ∨ (⟪v, t2W x l0⟫ = 0 ∧ 0 < ⟪v, x 5 - x 2⟫)

theorem ob1ee2_ev_germR {v : ℝ³} {l0 : ℝ} (h : ob1ee2_GermR x v l0) :
    ∀ᶠ l in 𝓝[>] l0, 0 < ⟪v, t2W x l⟫ := by
  rcases h with h | ⟨h0, hs⟩
  · exact (ob1ee_ev_pos x h).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with l hl
    rw [ob1ee2_t2W_affine x v l l0, h0, zero_add]
    exact mul_pos (sub_pos.mpr hl) hs

/-- The certificate part of `B0t2IntHyp` as a germ to the right of `l₀`. -/
def ob1ee2_B0CertR (x : Fin 7 → ℝ³) (l0 : ℝ) : Prop :=
  (∃ (i0 : ZMod cellB0.k) (L : ℕ),
      ∀ j : ZMod cellB0.k, ob1ee2_GermR x (rForm (fun i => x (cellB0.r i)) i0 L j) l0) ∨
    (∃ (a m : ZMod cellB0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ j, ob1ee2_GermR x (hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j) l0) ∧
      (∀ j, ob1ee2_GermR x (dForm (fun i => x (cellB0.r i)) a m σ j) l0))

theorem ob1ee2_certR_ev {l0 : ℝ} (h : ob1ee2_B0CertR x l0) :
    ∀ᶠ l in 𝓝[>] l0, ob1ee_B0Cert x (t2W x l) := by
  rcases h with ⟨i0, L, hj⟩ | ⟨a, m, σ, h1, h2, h3, hh, hd⟩
  · exact (eventually_all.2 fun j => ob1ee2_ev_germR (hj j)).mono fun l hl => Or.inl ⟨i0, L, hl⟩
  · have e1 := eventually_all.2 fun j => ob1ee2_ev_germR (hh j)
    have e2 := eventually_all.2 fun j => ob1ee2_ev_germR (hd j)
    exact (e1.and e2).mono fun l hl => Or.inr ⟨a, m, σ, h1, h2, h3, hl.1, hl.2⟩

/-- **Germ of `B0.t2_20_50` to the right of `l₀ ∈ (0, 1)`:** facets `5, 7, 8` strict at `t2W x l₀` and the
certificate forms positive or zero-and-rising there. -/
def B0GermR (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (l0 : ℝ) : Prop :=
  0 < l0 ∧ l0 < 1 ∧ 0 < ⟪F.N 5, t2W x l0⟫ ∧ 0 < ⟪F.N 7, t2W x l0⟫ ∧ 0 < ⟪F.N 8, t2W x l0⟫ ∧
    ob1ee2_B0CertR x l0

/-- **Germ lemma (right):** `B0GermR` at any `l₀` gives `B0t2IntHyp`. -/
theorem b0t2IntHyp_of_germR (F : S0xFac 9 s0x_S24 x) {l0 : ℝ} (h : B0GermR x F l0) : B0t2IntHyp x F := by
  obtain ⟨hl0, hl1, h5, h7, h8, hc⟩ := h
  have ev := (((ob1ee_ev_pos x h5).and ((ob1ee_ev_pos x h7).and (ob1ee_ev_pos x h8))).filter_mono
    nhdsWithin_le_nhds).and (ob1ee2_certR_ev hc)
  obtain ⟨l, ⟨⟨h5', h7', h8'⟩, hc'⟩, hlI⟩ := (ev.and (Ioo_mem_nhdsGT hl1)).exists
  exact ⟨l, hl0.trans hlI.1, hlI.2, h5', h7', h8', hc'⟩

/-! ## The explicit views -/

/-- The crossing of `z₄ = z₆` on `t2W`: `⟪x₄ - x₆, t2W x l₄₆⟫ = 0` when the denominator is nonzero. -/
noncomputable def ob1ee2_l46 (x : Fin 7 → ℝ³) : ℝ :=
  ⟪x 4 - x 6, x 2 - x 0⟫ / ⟪x 4 - x 6, x 2 - x 5⟫

/-- **[closer, `a₅ > 1` side on the samples]** the `B0.t2` germ to the right of `l₄₆`. -/
def B0At46 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := B0GermR x F (ob1ee2_l46 x)

theorem ob1ee2_z46_l46 (h : ⟪x 4 - x 6, x 2 - x 5⟫ ≠ 0) : ⟪x 4 - x 6, t2W x (ob1ee2_l46 x)⟫ = 0 := by
  have e : ⟪x 4 - x 6, t2W x (ob1ee2_l46 x)⟫ =
      ⟪x 4 - x 6, x 2 - x 0⟫ - ob1ee2_l46 x * ⟪x 4 - x 6, x 2 - x 5⟫ := by
    simp only [t2W, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [e, ob1ee2_l46, div_mul_cancel₀ _ h, sub_self]

/-- The zero `l₃` of facet `3` on the `P.t5_21_61` segment `w(l) = (1 - l)(x₂ - x₁) + l (x₆ - x₁)`. -/
noncomputable def ob1ee2_l3 (F : S0xFac 9 s0x_S24 x) : ℝ :=
  ⟪F.N 3, x 2 - x 1⟫ / ⟪F.N 3, x 2 - x 6⟫

/-- The view `w(l₃)`. -/
noncomputable def ob1ee2_w3 (F : S0xFac 9 s0x_S24 x) : ℝ³ :=
  (1 - ob1ee2_l3 F) • (x 2 - x 1) + ob1ee2_l3 F • (x 6 - x 1)

/-- **[closer, `a₅ < 1 < a₄` side on the samples]** the `P.t5_21_61` germ at `l₃` (pushed left: facet `3` falls
along `x₆ - x₂`), the four other facets strict and `Rim5OK` on `(z₀, z₄, z₆, z₂, z₅)` at `w(l₃)`. -/
def P5At3 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ob1ee2_l3 F ∧ ob1ee2_l3 F < 1 ∧ 0 < ⟪F.N 3, x 2 - x 6⟫ ∧
    0 < ⟪-F.N 2, ob1ee2_w3 F⟫ ∧ 0 < ⟪-F.N 4, ob1ee2_w3 F⟫ ∧ 0 < ⟪F.N 6, ob1ee2_w3 F⟫ ∧
    0 < ⟪F.N 8, ob1ee2_w3 F⟫ ∧
    Rim5OK ⟪x 0, ob1ee2_w3 F⟫ ⟪x 4, ob1ee2_w3 F⟫ ⟪x 6, ob1ee2_w3 F⟫ ⟪x 2, ob1ee2_w3 F⟫ ⟪x 5, ob1ee2_w3 F⟫

theorem ob1ee2_N3_w3 (F : S0xFac 9 s0x_S24 x) (h : ⟪F.N 3, x 2 - x 6⟫ ≠ 0) : ⟪F.N 3, ob1ee2_w3 F⟫ = 0 := by
  have e : ⟪F.N 3, ob1ee2_w3 F⟫ = ⟪F.N 3, x 2 - x 1⟫ - ob1ee2_l3 F * ⟪F.N 3, x 2 - x 6⟫ := by
    simp only [ob1ee2_w3, inner_add_right, real_inner_smul_right, inner_sub_right]; ring
  rw [e, ob1ee2_l3, div_mul_cancel₀ _ h, sub_self]

/-- **`P5At3` gives the `P.t5` germ bundle** (`l₀ = l₃`, `dir = -(E₁ - E₀)`). -/
theorem p5GermHyp_of_p5At3 (F : S0xFac 9 s0x_S24 x) (h : P5At3 x F) : P5GermHyp x F := by
  obtain ⟨hl0, hl1, hd, h2, h4, h6, h8, hR⟩ := h
  have hz := ob1ee2_N3_w3 F hd.ne'
  have hdir : 0 < ⟪F.N 3, -((x 6 - x 1) - (x 2 - x 1))⟫ := by
    have : -((x 6 - x 1) - (x 2 - x 1)) = x 2 - x 6 := by abel
    rw [this]; exact hd
  refine ⟨ob1ee2_l3 F, -((x 6 - x 1) - (x 2 - x 1)), hl0, hl1, Or.inr rfl, fun i => ?_, hR⟩
  fin_cases i
  · exact Or.inl h2
  · exact Or.inr ⟨hz, hdir⟩
  · exact Or.inl h4
  · exact Or.inl h6
  · exact Or.inl h8

/-! ## The pair statement -/

/-- One side has a closer at its explicit view. -/
def OB1EE2Side (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  B0At46 x F ∨ B0EndGermEE x F ∨ P5At3 x F

/-- A side with `OB1EE2Side` is not open (`CbarIn`). -/
theorem ob1ee2_not_open_of_side (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : OB1EE2Side x F) :
    ¬ OB1SideOpen' x F := by
  intro o
  rcases h with h | h | h
  · exact o.2.1 (b0t2IntHyp_of_germR F h)
  · exact o.2.1 (b0t2IntHyp_of_endGermEE F hC h)
  · exact o.2.2.2.2 (p5GermHyp_of_p5At3 F h)

/-- **[OPEN, SAMPLED: 0 failures on 14551 exact E/E pairs (8842 pool + 5709 fresh adversary), notes OB1EE2]**
On an E/E hole-form pair (`CbarIn`, `OB1`, `A236E` and the E residue on both sides; the open-side hypotheses NOT
assumed) one side has a closer at its explicit view.  On the samples in the sharp form: the `a₅ > 1` side has `B0At46`, or the `a₅ ≤ 1`
side has `B0EndGermEE` or `P5At3`. -/
def OB1EE2Close : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1EE2Side x F ∨ OB1EE2Side (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **Reduction:** `OB1EE2Close → OB1EEOpenEmpty`. -/
theorem ob1EEOpenEmpty_of_ee2Close (h : OB1EE2Close) : OB1EEOpenEmpty := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases h x F hC hO hA hA' r r' with s | s
  · exact ob1ee2_not_open_of_side F hC s o
  · exact ob1ee2_not_open_of_side (Sym.sym24 F) hC' s o'

end Minimality.T24.Cell
