module

public import Minimality.Type24OB1T3
public import Minimality.Type24CorePieces20

/-!
# Type 24 on `OB1`: the tie-tolerant `c0164` closer bundle and the reduction of `OB1OpenEmpty'`
(nopert229 notes/OB1-ASSEMBLY.md, section OB1FIX)

`OB1OpenEmpty` (Type24OB1T3) is FALSE as stated: at the two exact points of nopert229
`data/hard/holekit/fib236_tie.lines` the U side has the tie `z₄ = z₀` at `v = x₄ - x₃`, so the distinctness letter
`⟪x 4, v⟫ ≠ ⟪x 0, v⟫` of `C164EndHyp` fails, although `cell0164.t3_03_43` does certify there (section FIB236).

This file replaces the bundle by the tie-tolerant one of Hydrogen's `not_wallE_c0164t3_of_not_crown06_tieFree`
(Type24CorePieces20): no distinctness at `v`, only *second-level* distinctness of the pairs `(0, 1)`, `(1, 6)`,
`(6, 4)` (at `v` or at `x₀ - x₃`); the pair `(4, 0)` is broken automatically.

- `C164EndHyp'`, `not_wallE_c0164t3_of_c164End'`, `c164EndHyp'_of_c164EndHyp` (the old bundle implies the new one).
- The `C164K` form: `C164KShape` (the four `P2b` shape signs, `h₄ ≤ h₀`, `C164K x > 0`; all `236`-fibre-constant)
  and `C164Dist2` (second-level distinctness); `c164EndHyp'_of_C164K`.  `0 ≤ h₄` is not a hypothesis: it holds on
  every `S0xFac` (`h236_pos_of_fac`).
- `OB1SideOpen'`, `ob1_side_split'`, `OB1OpenEmpty'`, `ob1OpenEmpty'_of_openEmpty`,
  `ob1Close_of_openEmpty'`, `openOB1_of_openEmpty'`.
- Affine facts: `minor34_pos` (`b₃ c₄ > b₄ c₃` on every `S0xFac`) and `h236_lt_of_phi3u` (`φ₃(u) > 0` gives
  `h₄ < h₀`, no `CbarIn`).
- The reduction: `ob1OpenEmpty'_of_parts` : `OB1UPlus → OB1UMinus → OB1UTie → OB1EEOpenEmpty → OB1VOpenEmpty →
  OB1OpenEmpty'` (and `openOB1_of_parts`).  The one-sided statement "U residue ⇒ `C164KShape`" is FALSE (exact U
  residue sides with `c₃ ≥ c₄` or `a₃ ≥ a₄`, closed there by other closers), so the U side is split by the end shape
  `C164EndShape`: `OB1UPlus` (with it, `b₄ < b₃` and `C164K > 0`) [SAMPLED], `OB1UMinus` (without it, the side is not
  open) [SAMPLED], `OB1UTie` (second-level double ties, codimension 2).  `OB1EEOpenEmpty` (E/E pairs, closed by
  `B0t2IntHyp` on the samples) and `OB1VOpenEmpty` (pairs with a V side; never sampled) remain.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone
open Minimality.T24.Fibre236

variable {x : Fin 7 → ℝ³}

/-! ## The tie-tolerant `c0164` bundle -/

/-- Second-level distinctness of the pairs `(0, 1)`, `(1, 6)`, `(6, 4)`: distinct at `v = x₄ - x₃` or at
`x₀ - x₃`.  (A pair fails it only if `x_p - x_q ⊥ x₄ - x₃, x₀ - x₃`: a codimension-2 special position.) -/
def C164Dist2 (x : Fin 7 → ℝ³) : Prop :=
  (⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨ ⟪x 0, x 0 - x 3⟫ ≠ ⟪x 1, x 0 - x 3⟫) ∧
  (⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨ ⟪x 1, x 0 - x 3⟫ ≠ ⟪x 6, x 0 - x 3⟫) ∧
  (⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨ ⟪x 6, x 0 - x 3⟫ ≠ ⟪x 4, x 0 - x 3⟫)

/-- **Tie-tolerant bundle** (hypotheses of `not_wallE_c0164t3_of_not_crown06_tieFree`): the shape signs
`c₃ < c₄`, `b₄ < b₃`, `a₃ < a₄`, `-φ₂(x₄ - x₃) > 0`, not `Crown_06` at `x₄ - x₃`, and `C164Dist2`. -/
def C164EndHyp' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧ 0 < ⟪-F.N 2, x 4 - x 3⟫ ∧
    ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤ min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫) ∧ C164Dist2 x

theorem not_wallE_c0164t3_of_c164End' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : C164EndHyp' x F) :
    ¬ WallE_cell0164_t3_03_43 x F := by
  obtain ⟨h1, h2, h3, h4, h5, h01, h16, h64⟩ := h
  exact not_wallE_c0164t3_of_not_crown06_tieFree F hC h1 h2 h3 h4 h5 h01 h16 h64

/-- The old (tie-free) bundle implies the new one. -/
theorem c164EndHyp'_of_c164EndHyp (F : S0xFac 9 s0x_S24 x) (h : C164EndHyp x F) : C164EndHyp' x F := by
  obtain ⟨h1, h2, h3, h4, h01, h16, h64, _, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h9, Or.inl h01, Or.inl h16, Or.inl h64⟩

/-! ## The `C164K` form -/

/-- `h₄ > 0` (indeed `h_v > 0` for every vertex off the facet `236`) on any `S0xFac`. -/
theorem h236_pos_of_fac (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (hv : v ∉ s0x_S24 7) : 0 < h236 x v := by
  have T := type24OfFac F
  have ha3 : 0 < oblX0 x 3 := T.X0_pos (v := 3) (by decide)
  have ev := fac_eval F 7 v
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev
  have h7_1 : F.f 7 (x 1) < 0 := F.neg 7 1 (by decide)
  have h7_v : F.f 7 (x v) < 0 := F.neg 7 v hv
  have h10 : F.f 7 (x 0) = (omega3 x + 1) * F.f 7 (x 1) := by
    have ev7_3 := fac_eval F 7 3
    rw [F.zero 7 3 (by decide), F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at ev7_3
    have hb3 : oblX2 x 3 = oblX0 x 3 * omega3 x + (1 - oblX6 x 3) := by linarith [eq3 F]
    have hmul : oblX0 x 3 * (F.f 7 (x 0) - (omega3 x + 1) * F.f 7 (x 1)) = 0 := by
      linear_combination -ev7_3 + F.f 7 (x 1) * hb3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha3.ne')
  have hid : F.f 7 (x v) = F.f 7 (x 1) * h236 x v := by
    rw [ev, h10]; dsimp only [h236]; ring
  rw [hid] at h7_v
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos h7_1.le hn]

/-- The `P2b` shape sign `(a₄ - a₃) + (b₄ - b₃) < ω₅ (c₄ - c₃)` is `-φ₂(x₄ - x₃) > 0`. -/
theorem negN2_pos_of_P2b (F : S0xFac 9 s0x_S24 x)
    (h2 : (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)) :
    0 < ⟪-F.N 2, x 4 - x 3⟫ := by
  have T := type24OfFac F
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  have e52 := fac_eval F 2 5
  rw [F.zero 2 5 (by decide), F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e52
  have heq5 := T.eq5
  have h61 : F.f 2 (x 6) - F.f 2 (x 1) = omega5 x * F.f 2 (x 1) := by
    have hmul : oblX6 x 5 * (F.f 2 (x 6) - F.f 2 (x 1)) = oblX6 x 5 * (omega5 x * F.f 2 (x 1)) := by
      linear_combination -e52 + F.f 2 (x 1) * heq5
    exact mul_left_cancel₀ hc5.ne' hmul
  have e42 := fac_eval F 2 4
  have e32 := fac_eval F 2 3
  rw [F.zero 2 0 (by decide), F.zero 2 2 (by decide)] at e42 e32
  have hf1 : F.f 2 (x 1) < 0 := F.neg 2 1 (by decide)
  rw [inner_neg_left, ← F.hN 2 (x 4) (x 3)]
  have heq : F.f 2 (x 4) - F.f 2 (x 3) =
      (omega5 x * (oblX6 x 4 - oblX6 x 3) - (oblX0 x 4 - oblX0 x 3) - (oblX2 x 4 - oblX2 x 3)) * F.f 2 (x 1) := by
    linear_combination e42 - e32 + (oblX6 x 4 - oblX6 x 3) * h61
  rw [heq]; nlinarith

/-- **The `C164K` shape bundle** (every letter `236`-fibre-constant): `c₃ < c₄`, `b₄ < b₃`, `a₃ < a₄`, the `P2b`
sign, `h₄ ≤ h₀` and `C164K x > 0`. -/
def C164KShape (x : Fin 7 → ℝ³) : Prop :=
  oblX6 x 3 < oblX6 x 4 ∧ oblX2 x 4 < oblX2 x 3 ∧ oblX0 x 3 < oblX0 x 4 ∧
    (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3) ∧
    h236 x 4 ≤ h236 x 0 ∧ 0 < C164K x

/-- `C164KShape` and `C164Dist2` give the tie-tolerant bundle (`Crown_06` is excluded by the identity `C164K`). -/
theorem c164EndHyp'_of_C164K (F : S0xFac 9 s0x_S24 x) (hS : C164KShape x) (hD : C164Dist2 x) :
    C164EndHyp' x F := by
  obtain ⟨h1, h2, h3, hP, h40, hK⟩ := hS
  exact ⟨h1, h2, h3, negN2_pos_of_P2b F hP,
    not_crown06_of_C164K_pos x (h236_pos_of_fac F (v := 4) (by decide)).le h40 hK, hD⟩

/-! ## Affine facts on the U branch -/

/-- The minor `b₃ c₄ - b₄ c₃ > 0` on every `S0xFac` (`x₄`, `x₅` lie on opposite sides of the diagonal `03` of the
quadrilateral facet `0345`; via `f₄(x₃) < 0` and the facet-`0345` relation). -/
theorem minor34_pos (F : S0xFac 9 s0x_S24 x) : oblX2 x 4 * oblX6 x 3 < oblX2 x 3 * oblX6 x 4 := by
  have T := type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have h42 : F.f 4 (x 2) - F.f 4 (x 1) = omega4 x * F.f 4 (x 1) := by
    have e4 := fac_eval F 4 4
    rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e4
    have hmul : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1) - omega4 x * F.f 4 (x 1)) = 0 := by
      linear_combination -e4 + F.f 4 (x 1) * T.eq4
    have hsub : F.f 4 (x 2) - F.f 4 (x 1) - omega4 x * F.f 4 (x 1) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hb4.ne'
    linarith
  have hc3 : oblX6 x 3 = 1 + omega3 x * oblX0 x 3 - oblX2 x 3 := by linarith [T.eq3]
  have h43 : F.f 4 (x 3) = ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * F.f 4 (x 1) := by
    have e3 := fac_eval F 4 3
    rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e3
    rw [h42] at e3
    rw [hc3] at e3
    linear_combination e3
  have hM : 0 < (1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3 := by
    have h1 : F.f 4 (x 1) < 0 := F.neg 4 1 (by decide)
    have h3 : F.f 4 (x 3) < 0 := F.neg 4 3 (by decide)
    rw [h43] at h3
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hn h1.le]
  have e33 := fac_eval F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
  have e34 := fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
  have h4eq : oblX0 x 4 = 1 + omega4 x * oblX2 x 4 - oblX6 x 4 := by linarith [T.eq4]
  have hb4_f32 : oblX2 x 4 * F.f 3 (x 2) =
      (1 + omega4 x) * oblX2 x 4 * F.f 3 (x 1) - oblX6 x 4 * F.f 3 (x 6) := by
    rw [h4eq] at e34
    linarith
  have hid : ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * (oblX2 x 4 * F.f 3 (x 1)) =
      (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) * F.f 3 (x 6) := by
    linear_combination -oblX2 x 4 * e33 - oblX2 x 3 * hb4_f32 + oblX2 x 4 * F.f 3 (x 1) * hc3
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hf6 : F.f 3 (x 6) < 0 := F.neg 3 6 (by decide)
  have hL : ((1 + omega4 x) * oblX2 x 3 - (1 + omega3 x) * oblX0 x 3) * (oblX2 x 4 * F.f 3 (x 1)) < 0 :=
    mul_neg_of_pos_of_neg hM (mul_neg_of_pos_of_neg hb4 hf1)
  rw [hid] at hL
  by_contra hn; push Not at hn
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn) hf6.le]

/-- **`h₄ < h₀` from `φ₃(u) > 0`** (no `CbarIn`):
`-f₁ b₃ (h₀ - h₄) = h₀ b₄ (-f₁) + φ₃(u) (b₃ c₄ - b₄ c₃)` with `f = F.f 3`, `f₁ < 0`, `h₀ > 0`,
`b₃ c₄ > b₄ c₃` (`minor34_pos`). -/
theorem h236_lt_of_phi3u (F : S0xFac 9 s0x_S24 x) (hN3 : 0 < ⟪F.N 3, a2u x⟫) : h236 x 4 < h236 x 0 := by
  have T := type24OfFac F
  have hb3 : 0 < oblX2 x 3 := T.X2_pos (v := 3) (by decide)
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (v := 4) (by decide)
  have hh0 : 0 < h236 x 0 := h236_pos_of_fac F (v := 0) (by decide)
  have hm := minor34_pos F
  have hf1 : F.f 3 (x 1) < 0 := F.neg 3 1 (by decide)
  have hc3 : oblX6 x 3 = 1 + omega3 x * oblX0 x 3 - oblX2 x 3 := by linarith [T.eq3]
  have e33 := fac_eval F 3 3
  rw [F.zero 3 3 (by decide), F.zero 3 0 (by decide)] at e33
  have e34 := fac_eval F 3 4
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at e34
  have hphi : ⟪F.N 3, a2u x⟫ = -(1 + omega3 x) * F.f 3 (x 1) + omega3 x * F.f 3 (x 6) := by
    rw [a2u, inner_add_right, real_inner_smul_right, ← F.hN 3 (x 0) (x 1), ← F.hN 3 (x 6) (x 1),
      F.zero 3 0 (by decide)]
    ring
  have hh0e : h236 x 0 = 1 + omega3 x := (h236_vals T).2.1
  have hid : -F.f 3 (x 1) * oblX2 x 3 * (h236 x 0 - h236 x 4) =
      h236 x 0 * oblX2 x 4 * (-F.f 3 (x 1)) +
        ⟪F.N 3, a2u x⟫ * (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) := by
    rw [hphi, hh0e]; simp only [h236]
    linear_combination (omega3 x) * (oblX2 x 3 * e34 - oblX2 x 4 * e33) - F.f 3 (x 1) * oblX2 x 4 * hc3
  have hpos : 0 < h236 x 0 * oblX2 x 4 * (-F.f 3 (x 1)) +
      ⟪F.N 3, a2u x⟫ * (oblX2 x 3 * oblX6 x 4 - oblX2 x 4 * oblX6 x 3) := by
    have := mul_pos (mul_pos hh0 hb4) (neg_pos.mpr hf1)
    have := mul_pos hN3 (sub_pos.mpr hm)
    linarith
  rw [← hid] at hpos
  by_contra hn; push Not at hn
  nlinarith [mul_pos (neg_pos.mpr hf1) hb3]

/-! ## The corrected split and the chain to `OpenOB1` -/

/-- **Open side (corrected):** as `OB1SideOpen`, with the tie-tolerant bundle `C164EndHyp'`. -/
def OB1SideOpen' (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  T1Open x F ∧ ¬ B0t2IntHyp x F ∧ ¬ C164EndHyp' x F ∧ ¬ P7LeftEndHyp x F ∧ ¬ P5GermHyp x F

theorem ob1SideOpen_of_open' (F : S0xFac 9 s0x_S24 x) (h : OB1SideOpen' x F) : OB1SideOpen x F :=
  ⟨h.1, h.2.1, fun hE => h.2.2.1 (c164EndHyp'_of_c164EndHyp F hE), h.2.2.2.1, h.2.2.2.2⟩

/-- **Corrected closer split per side** (`CbarIn` only). -/
theorem ob1_side_split' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    OB1CloseWalls x F ∨ OB1SideOpen' x F := by
  rcases ob1_side_split F hC with h | ⟨hT, hB, _, hL, hP⟩
  · exact Or.inl h
  by_cases hE : C164EndHyp' x F
  · exact Or.inl (Or.inr (Or.inl (not_wallE_c0164t3_of_c164End' F hC hE)))
  exact Or.inr ⟨hT, hB, hE, hL, hP⟩

/-- **[OPEN] `OB1OpenEmpty'`:** `OB1OpenEmpty` with the tie-tolerant bundle.  The two exact `fib236_tie` points that
refute `OB1OpenEmpty` are closed by `C164EndHyp'` on their U side [EXACT, C++]. -/
def OB1OpenEmpty' : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- `OB1OpenEmpty'` is weaker than `OB1OpenEmpty`. -/
theorem ob1OpenEmpty'_of_openEmpty (h : OB1OpenEmpty) : OB1OpenEmpty' :=
  fun x F hC hO hA hA' r r' o o' =>
    h x F hC hO hA hA' r r' (ob1SideOpen_of_open' F o) (ob1SideOpen_of_open' (Sym.sym24 F) o')

theorem ob1Close_of_openEmpty' (h : OB1OpenEmpty') : OB1Close := by
  intro x F hC hO hA hA' r r'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  rcases ob1_side_split' F hC with hc | ho
  · exact Or.inl hc
  rcases ob1_side_split' (Sym.sym24 F) hC' with hc' | ho'
  · exact Or.inr hc'
  exact (h x F hC hO hA hA' r r' ho ho').elim

theorem openOB1_of_openEmpty' (h : OB1OpenEmpty') : OpenOB1 :=
  openOB1_of_ob1Close (ob1Close_of_openEmpty' h)

/-! ## What remains of `OB1OpenEmpty'` -/

/-- The U residue of one side (branch `b₃ > 1`, `φ₃(u) > 0`). -/
def OB1URes (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  1 < oblX2 x 3 ∧ 0 < ⟪F.N 3, a2u x⟫ ∧ FaceUCrownE0W x F

/-- The E residue of one side (branch `b₃ ≤ 1`). -/
def OB1ERes (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  oblX2 x 3 ≤ 1 ∧ FaceE0Crown x F

/-- The V residue of one side (branch `b₃ > 1`, `φ₃(u) ≤ 0`). -/
def OB1VRes (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  1 < oblX2 x 3 ∧ ⟪F.N 3, a2u x⟫ ≤ 0 ∧ FaceV3Crown x F

/-- The `c0164` end shape of a U side: `c₃ < c₄`, `a₃ < a₄` and the `P2b` sign.  It FAILS on some exact U residue
sides (`r22s2_nb49` and 152 perturbed ob1t3 sides, notes OB1FIX), which other closers close. -/
def C164EndShape (x : Fin 7 → ℝ³) : Prop :=
  oblX6 x 3 < oblX6 x 4 ∧ oblX0 x 3 < oblX0 x 4 ∧
    (oblX0 x 4 - oblX0 x 3) + (oblX2 x 4 - oblX2 x 3) < omega5 x * (oblX6 x 4 - oblX6 x 3)

/-- **[OPEN] U-side step, shape branch:** on a U residue side with the `c0164` end shape, `b₄ < b₃` and
`C164K x > 0` (`h₄ ≤ h₀` is proved: `h236_le_of_phi3u`).  [SAMPLED: 0 failures among 142956 perturbed U residue
samples of ustep; one-letter subsets do not suffice for `K > 0`, notes OB1FIX.] -/
def OB1UPlus : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → oblX2 x 4 < oblX2 x 3 ∧ 0 < C164K x

/-- **[OPEN] U-side step, off-shape branch:** a U residue side without the `c0164` end shape is not open (on every
sample one of `P5GermHyp`, `B0t2IntHyp`, `P7LeftEndHyp`, the `P.t7` chord holds). [EXACT per point, 153 points;
SAMPLED as a region claim.] -/
def OB1UMinus : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → ¬ OB1SideOpen' x F

/-- **[OPEN] U-side double ties:** a U side failing `C164Dist2` (some pair of `(0, 1), (1, 6), (6, 4)` tied at
both `x₄ - x₃` and `x₀ - x₃`; codimension 2) is not open. -/
def OB1UTie : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164KShape x → ¬ C164Dist2 x → ¬ OB1SideOpen' x F

/-- **[OPEN] E/E pairs** are not open on both sides (on the samples `B0t2IntHyp` holds on one side). -/
def OB1EEOpenEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- **[OPEN] Pairs with a V side** are not open on both sides (no V side occurs on any sampled hole-form pair). -/
def OB1VOpenEmpty : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    (OB1VRes x F ∨ OB1VRes (x ∘ Sym.pi24) (Sym.sym24 F)) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) → False

/-- A U side is never open, given the three U Props (generic, so also for the twin). -/
theorem not_open'_of_uRes (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (F : S0xFac 9 s0x_S24 x)
    (hC : CbarIn x) (hO : H24K.SAT.OB1 x) (hA : A236E x F) (hu : OB1URes x F) : ¬ OB1SideOpen' x F := by
  by_cases hE : C164EndShape x
  · obtain ⟨hb, hK⟩ := hU x F hC hO hA hu hE
    have hS : C164KShape x := ⟨hE.1, hb, hE.2.1, hE.2.2, (h236_lt_of_phi3u F hu.2.1).le, hK⟩
    by_cases hD : C164Dist2 x
    · exact fun o => o.2.2.1 (c164EndHyp'_of_C164K F hS hD)
    · exact hT x F hC hO hA hu hS hD
  · exact hM x F hC hO hA hu hE

/-- **Reduction of `OB1OpenEmpty'`:** the U step, the U double ties, the E/E pairs and the V pairs. -/
theorem ob1OpenEmpty'_of_parts (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (hEE : OB1EEOpenEmpty)
    (hV : OB1VOpenEmpty) :
    OB1OpenEmpty' := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  rcases r with hE | hu | hv
  · rcases r' with hE' | hu' | hv'
    · exact hEE x F hC hO hA hA' hE hE' o o'
    · exact not_open'_of_uRes hU hM hT (Sym.sym24 F) hC' hO' hA' hu' o'
    · exact hV x F hC hO hA hA' (Or.inl hE) (Or.inr (Or.inr hv')) (Or.inr hv') o o'
  · exact not_open'_of_uRes hU hM hT F hC hO hA hu o
  · exact hV x F hC hO hA hA' (Or.inr (Or.inr hv)) r' (Or.inl hv) o o'

/-- **The chain:** the four remaining Props give `OpenOB1`. -/
theorem openOB1_of_parts (hU : OB1UPlus) (hM : OB1UMinus) (hT : OB1UTie) (hEE : OB1EEOpenEmpty)
    (hV : OB1VOpenEmpty) : OpenOB1 :=
  openOB1_of_openEmpty' (ob1OpenEmpty'_of_parts hU hM hT hEE hV)

end Minimality.T24.Cell
