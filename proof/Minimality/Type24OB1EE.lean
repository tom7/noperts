module

public import Minimality.Type24OB1Fix

/-!
# Type 24 on `OB1`: E/E pairs and the end germ of `B0.t2_20_50` (nopert229 notes/OB1-ASSEMBLY.md, section OB1EE)

`OB1EEOpenEmpty` (Type24OB1Fix) asks that an E/E hole-form pair (both `π_24` sides in the residue `FaceE0Crown`,
`b₃ ≤ 1`) is never open on both sides.  On every sampled pair the closer is the `B0.t2_20_50` interior certificate
`B0t2IntHyp` on one side, and (nopert229 census OB1EE) always at the RIGHT END of its facet window, i.e. as a germ at
`l* = min(1, 1 / a₅)` (`a₅ = oblX0 x 5`): at `l* = 1` (the view `x₅ - x₀`) on the side with `a₅ ≤ 1`, at
`l* = 1 / a₅` (the facet-`5` zero) on the side with `a₅ > 1`.

- `b0t2IntHyp_of_germEE`: a germ at any `l₀ ∈ (0, 1]` (facet `5` `≥ 0`, facets `7`, `8` and an `rForm` / apex
  certificate strict at `t2W x l₀`) gives `B0t2IntHyp` (all forms are affine in `l`; the certificate persists on
  `(l₀ - ε, l₀)`, where facet `5` is positive because it is positive at `l = 0`).
- `ob1ee_N5_t2W` : `⟪F.N 5, t2W x l⟫ = (1 - l a₅) (-F.f 5 (x 0))`, `ob1ee_N7_t2W` : `⟪F.N 7, t2W x l⟫ =
  (h₀ - l h₅) (-F.f 7 (x 1))` with `h_v = 1 + ω₃ a_v - b_v - c_v`; so at `l*` facet `5` is `≥ 0` and facet `7` is `> 0`
  on `CbarIn` (`a₅ h₀ - h₅ = a₅ + b₅ + c₅ - 1 > 0`), and the end germ `B0EndGermEE` is just two letters:
  facet `8` at `t2W x l*` and a certificate there (`b0t2IntHyp_of_endGermEE`).
- `OB1EEGerm` [OPEN, SAMPLED: 0 failures]: on an E/E pair (all the hypotheses of `OB1EEOpenEmpty`) one of the two
  sides has the end germ.  It has no existential `l`: point letters at the two explicit views `t2W x l*` per side.
  `ob1EEOpenEmpty_of_germ : OB1EEGerm → OB1EEOpenEmpty`.
- Split of `OB1EEGerm` by the key letters `B0KeyEE` (`z₆ < z₄` at `t2W x l*`, and `z₃ < z₅` there if `a₅ > 1`; on
  every sampled E side the end germ holds IFF they hold): `OB1EEKey` [OPEN, SAMPLED] (pair: one side has the key) and
  `OB1EEKeyGerm` [OPEN, SAMPLED] (side: key ⇒ end germ); `ob1EEGerm_of_key`, `ob1EEOpenEmpty_of_key`.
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

/-- The certificate part of `B0t2IntHyp` at a view `w` (an `rForm` order or an apex system on `cellB0`). -/
def ob1ee_B0Cert (x : Fin 7 → ℝ³) (w : ℝ³) : Prop :=
  (∃ (i0 : ZMod cellB0.k) (L : ℕ),
      ∀ j : ZMod cellB0.k, 0 < ⟪rForm (fun i => x (cellB0.r i)) i0 L j, w⟫) ∨
    (∃ (a m : ZMod cellB0.k) (σ : ℝ), m ≠ a ∧ m ≠ a + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ j, 0 < ⟪hForm (fun i => x (cellB0.r i)) (cellRimScalar cellB0 0 5 5 0 x) a m j, w⟫) ∧
      (∀ j, 0 < ⟪dForm (fun i => x (cellB0.r i)) a m σ j, w⟫))

/-- **Germ of `B0.t2_20_50` at `l₀ ∈ (0, 1]`:** facet `5` non-negative, facets `7`, `8` and a certificate strict. -/
def B0GermEE (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (l0 : ℝ) : Prop :=
  0 < l0 ∧ l0 ≤ 1 ∧ 0 ≤ ⟪F.N 5, t2W x l0⟫ ∧ 0 < ⟪F.N 7, t2W x l0⟫ ∧ 0 < ⟪F.N 8, t2W x l0⟫ ∧
    ob1ee_B0Cert x (t2W x l0)

theorem ob1ee_t2W_continuous (x : Fin 7 → ℝ³) : Continuous (t2W x) := by
  unfold t2W; fun_prop

theorem ob1ee_ev_pos (x : Fin 7 → ℝ³) {v : ℝ³} {l0 : ℝ} (h : 0 < ⟪v, t2W x l0⟫) :
    ∀ᶠ l in 𝓝 l0, 0 < ⟪v, t2W x l⟫ :=
  ((continuous_const.inner (ob1ee_t2W_continuous x)).tendsto l0).eventually (lt_mem_nhds h)

theorem ob1ee_cert_ev {l0 : ℝ} (h : ob1ee_B0Cert x (t2W x l0)) :
    ∀ᶠ l in 𝓝 l0, ob1ee_B0Cert x (t2W x l) := by
  rcases h with ⟨i0, L, hj⟩ | ⟨a, m, σ, h1, h2, h3, hh, hd⟩
  · exact (eventually_all.2 fun j => ob1ee_ev_pos x (hj j)).mono fun l hl => Or.inl ⟨i0, L, hl⟩
  · have e1 := eventually_all.2 fun j => ob1ee_ev_pos x (hh j)
    have e2 := eventually_all.2 fun j => ob1ee_ev_pos x (hd j)
    exact (e1.and e2).mono fun l hl => Or.inr ⟨a, m, σ, h1, h2, h3, hl.1, hl.2⟩

/-- Facet `5` along `t2W`: `⟪F.N 5, t2W x l⟫ = (1 - l a₅) (-F.f 5 (x 0))`. -/
theorem ob1ee_N5_t2W (F : S0xFac 9 s0x_S24 x) (l : ℝ) :
    ⟪F.N 5, t2W x l⟫ = (1 - l * oblX0 x 5) * (-F.f 5 (x 0)) := by
  have e5 := fac_eval F 5 5
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e5
  have h50 : ⟪F.N 5, x 2 - x 0⟫ = -F.f 5 (x 0) := by
    rw [← F.hN 5 (x 2) (x 0), F.zero 5 2 (by decide), zero_sub]
  have h55 : ⟪F.N 5, x 5 - x 0⟫ = F.f 5 (x 5) - F.f 5 (x 0) := (F.hN 5 (x 5) (x 0)).symm
  rw [t2W, inner_add_right, real_inner_smul_right, real_inner_smul_right, h50, h55, e5]
  ring

/-- Facet `7` along `t2W`: `⟪F.N 7, t2W x l⟫ = (h₀ - l h₅) (-F.f 7 (x 1))`, `h₀ = 1 + ω₃`,
`h₅ = 1 + ω₃ a₅ - b₅ - c₅`. -/
theorem ob1ee_N7_t2W (F : S0xFac 9 s0x_S24 x) (l : ℝ) :
    ⟪F.N 7, t2W x l⟫ = ((1 + omega3 x) - l * (1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5)) *
      (-F.f 7 (x 1)) := by
  have e5 := fac_eval F 7 5
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e5
  have h0 := f7_x0_eq F
  have h70 : ⟪F.N 7, x 2 - x 0⟫ = -F.f 7 (x 0) := by
    rw [← F.hN 7 (x 2) (x 0), F.zero 7 2 (by decide), zero_sub]
  have h75 : ⟪F.N 7, x 5 - x 0⟫ = F.f 7 (x 5) - F.f 7 (x 0) := (F.hN 7 (x 5) (x 0)).symm
  rw [t2W, inner_add_right, real_inner_smul_right, real_inner_smul_right, h70, h75, e5, h0]
  ring

/-- **Germ lemma:** a germ of `B0.t2_20_50` at any `l₀ ∈ (0, 1]` gives the interior certificate `B0t2IntHyp`. -/
theorem b0t2IntHyp_of_germEE (F : S0xFac 9 s0x_S24 x) {l0 : ℝ} (h : B0GermEE x F l0) : B0t2IntHyp x F := by
  obtain ⟨hl0, hl1, h5, h7, h8, hc⟩ := h
  have ev := (ob1ee_ev_pos x h7).and ((ob1ee_ev_pos x h8).and (ob1ee_cert_ev hc))
  obtain ⟨l, ⟨h7', h8', hc'⟩, hlI⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hl0)).exists
  have hf : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  rw [ob1ee_N5_t2W] at h5
  have hN5 : 0 < ⟪F.N 5, t2W x l⟫ := by
    rw [ob1ee_N5_t2W]
    have hq : 0 ≤ 1 - l0 * oblX0 x 5 := nonneg_of_mul_nonneg_left h5 hf
    have hp : 0 < 1 - l * oblX0 x 5 := by
      have : l0 * (1 - l * oblX0 x 5) = (l0 - l) + l * (1 - l0 * oblX0 x 5) := by ring
      have hr : 0 < l0 * (1 - l * oblX0 x 5) := by
        rw [this]; exact add_pos_of_pos_of_nonneg (sub_pos.mpr hlI.2) (mul_nonneg hlI.1.le hq)
      exact pos_of_mul_pos_right hr hl0.le
    exact mul_pos hp hf
  exact ⟨l, hlI.1, lt_of_lt_of_le hlI.2 hl1, hN5, h7', h8', hc'⟩

/-- The right end of the facet-`5` window of `B0.t2_20_50`: `l* = 1` if `a₅ ≤ 1`, else `1 / a₅`. -/
noncomputable def ob1ee_lStar (x : Fin 7 → ℝ³) : ℝ :=
  if oblX0 x 5 ≤ 1 then 1 else 1 / oblX0 x 5

/-- **End germ** of `B0.t2_20_50` (at `l*`): facet `8` and a certificate strict at `t2W x l*`. -/
def B0EndGermEE (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 8, t2W x (ob1ee_lStar x)⟫ ∧ ob1ee_B0Cert x (t2W x (ob1ee_lStar x))

theorem ob1ee_lStar_mem (x : Fin 7 → ℝ³) :
    0 < ob1ee_lStar x ∧ ob1ee_lStar x ≤ 1 ∧ 0 ≤ 1 - ob1ee_lStar x * oblX0 x 5 := by
  unfold ob1ee_lStar
  split_ifs with h
  · exact ⟨one_pos, le_rfl, by linarith⟩
  · replace h := not_le.mp h
    have ha : 0 < oblX0 x 5 := by linarith
    refine ⟨one_div_pos.mpr ha, (div_le_one ha).2 h.le, ?_⟩
    rw [one_div, inv_mul_cancel₀ ha.ne']; norm_num

/-- On `CbarIn`, facet `7` is strictly positive at `t2W x l*` (`a₅ h₀ - h₅ = a₅ + b₅ + c₅ - 1 > 0`). -/
theorem ob1ee_N7_lStar_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    0 < ⟪F.N 7, t2W x (ob1ee_lStar x)⟫ := by
  have T := type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have hω3 : 0 < omega3 x := hC.1
  have hω5 : 0 < oblX0 x 5 + oblX2 x 5 - 1 := by
    have := hC.2.2.1; unfold omega5 at this; exact (div_pos_iff_of_pos_right hc5).1 this
  have hf : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  rw [ob1ee_N7_t2W]
  refine mul_pos ?_ hf
  unfold ob1ee_lStar
  split_ifs with h
  · nlinarith
  · replace h := not_le.mp h
    have ha : 0 < oblX0 x 5 := by linarith
    have : (1 + omega3 x) - 1 / oblX0 x 5 * (1 + omega3 x * oblX0 x 5 - oblX2 x 5 - oblX6 x 5) =
        (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) / oblX0 x 5 := by field_simp; ring
    rw [this]; exact div_pos (by linarith) ha

/-- **End-germ closer:** `B0EndGermEE` gives `B0t2IntHyp` on `CbarIn`. -/
theorem b0t2IntHyp_of_endGermEE (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : B0EndGermEE x F) :
    B0t2IntHyp x F := by
  obtain ⟨hl0, hl1, hq⟩ := ob1ee_lStar_mem x
  have hf : 0 < -F.f 5 (x 0) := neg_pos.mpr (F.neg 5 0 (by decide))
  refine b0t2IntHyp_of_germEE F ⟨hl0, hl1, ?_, ob1ee_N7_lStar_pos F hC, h.1, h.2⟩
  rw [ob1ee_N5_t2W]; exact mul_nonneg hq hf.le

/-- **[OPEN, SAMPLED] The E/E end-germ statement:** on an E/E hole-form pair open on both sides (the hypotheses of
`OB1EEOpenEmpty`), one side has the end germ of `B0.t2_20_50`.  No existential: two letters per side at the explicit
view `t2W x l*`. -/
def OB1EEGerm : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) →
    B0EndGermEE x F ∨ B0EndGermEE (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **Reduction:** `OB1EEGerm → OB1EEOpenEmpty`. -/
theorem ob1EEOpenEmpty_of_germ (h : OB1EEGerm) : OB1EEOpenEmpty := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases h x F hC hO hA hA' r r' o o' with g | g
  · exact o.2.1 (b0t2IntHyp_of_endGermEE F hC g)
  · exact o'.2.1 (b0t2IntHyp_of_endGermEE (Sym.sym24 F) hC' g)

/-- **The key letters of the end germ** (nopert229 census OB1EE: on every sampled E side of an E/E pair the end germ
holds IFF these hold): `z₆ < z₄` at `t2W x l*`, and `z₃ < z₅` there when `a₅ > 1`. -/
def B0KeyEE (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 6, t2W x (ob1ee_lStar x)⟫ < ⟪x 4, t2W x (ob1ee_lStar x)⟫ ∧
    (oblX0 x 5 ≤ 1 ∨ ⟪x 3, t2W x (ob1ee_lStar x)⟫ < ⟪x 5, t2W x (ob1ee_lStar x)⟫)

/-- **[OPEN, SAMPLED] Pair part:** on an E/E pair (the hypotheses of `OB1EEOpenEmpty`) one side has the key letters.
Two depth letters per side at explicit views; no closer bundle, no existential. -/
def OB1EEKey : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) →
    B0KeyEE x ∨ B0KeyEE (x ∘ Sym.pi24)

/-- **[OPEN, SAMPLED] Side part:** on one E side, the key letters give the end germ (facet `8` and the rest of the
`rForm` / apex order at `t2W x l*`). -/
def OB1EEKeyGerm : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1ERes x F →
    B0KeyEE x → B0EndGermEE x F

/-- **Split:** `OB1EEKey` and `OB1EEKeyGerm` (applied on the side with the key) give `OB1EEGerm`. -/
theorem ob1EEGerm_of_key (hK : OB1EEKey) (hG : OB1EEKeyGerm) : OB1EEGerm := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  rcases hK x F hC hO hA hA' r r' o o' with k | k
  · exact Or.inl (hG x F hC hO hA r k)
  · exact Or.inr (hG (x ∘ Sym.pi24) (Sym.sym24 F) hC' hO' hA' r' k)

/-- **Reduction:** `OB1EEKey → OB1EEKeyGerm → OB1EEOpenEmpty`. -/
theorem ob1EEOpenEmpty_of_key (hK : OB1EEKey) (hG : OB1EEKeyGerm) : OB1EEOpenEmpty :=
  ob1EEOpenEmpty_of_germ (ob1EEGerm_of_key hK hG)

end Minimality.T24.Cell
