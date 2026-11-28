module

public import Minimality.Type24OB1EE
public import Minimality.Type24CorePieces21

/-!
# Type 24 on `OB1`: splitting the E/E key Props (nopert229 notes/OB1-ASSEMBLY.md, section OB1EEK)

`OB1EEKey` (one side of an E/E pair has the key letters `B0KeyEE`) and `OB1EEKeyGerm` (key ⇒ end germ of
`B0.t2_20_50`) of `Type24OB1EE` are split along the exact Farkas certificates of nopert229 census OB1EEK (at fixed
shape every depth letter is linear in the Gram matrix; per sampled pair an exact LP names the residue letters that
certify the key):

- **Key, orientation part.**  `ob1eek_KeySide x`: `K1 = (z₆ < z₄ at t2W x l*)` if `a₅ ≤ 1`, `K2 = (z₃ < z₅ there)` if
  `a₅ > 1`.  `OB1EEKeyPK` [OPEN, SAMPLED]: one side of an E/E pair has `ob1eek_KeySide` (in P labels:
  `⟪x₄ - x₆, x₅ - x₀⟫ > 0` or `⟪x₄ - x₃, e₂ + ω₄ e₆⟫ > 0`; certificates: the two `cp_wL` letters `z₀ < z₅` + `OB1`).
  `OB1EEKeyM1` [OPEN, SAMPLED]: if one side has no `B0KeyEE`, every side with `a₅ > 1` has `K1` (the one-sided form
  FAILS on the exact E/E pair `r31s35_nb30_k0_e3e-02`, whose other side has the key).
  `ob1EEKey_of_PK_M1 : OB1EEKeyPK → OB1EEKeyM1 → OB1EEKey`.
- **Germ, rim part.**  `ob1eek_B0Cert_of_rim`: on the rim `(1, 2, 5, 3, 4, 6)` of `cellB0`, `z₁ < z₂`, `z₄ < z₃`,
  `z₆ < z₄`, the ties `z₁ ≠ z₆`, `z₂ ≠ z₅`, `z₃ ≠ z₅` and "`5` is not a local minimum" (`z₂ < z₅ ∨ z₃ < z₅`) give an
  `rForm` certificate (`(i0, L) = (0, 1..3)` or `(5, 2..4)`).  `OB1EEGermRim` [OPEN, SAMPLED]: on an E side with the
  key, facet `8`, `z₁ < z₂`, `z₄ < z₃` and the three non-ties at `t2W x l*`; `OB1EEGermP5` [OPEN, SAMPLED]: on a side
  with `a₅ ≤ 1` and the key, `5` is not a local minimum or a `B0` certificate exists (the apex `(0, 4, -1)` sides).
  On a side with `a₅ > 1` the key letter `K2` is `z₃ < z₅`, so no extra letter is needed there.
  `ob1EEKeyGerm_of_rim : OB1EEGermRim → OB1EEGermP5 → OB1EEKeyGerm`.
- `ob1eek_N8_t2W_one`: facet `8` at `t2W x 1 = x₅ - x₀` is positive iff `σ < 1` in `x₃ - x₀ = σ (x₄ - x₀) +
  τ (x₅ - x₀)` (`τ > 0`), via the `346` endpoint law `fac8_x5_x0_of_0345`.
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

/-! ## Key letters: orientation split -/

/-- The view of the key letters: `t2W x l*`. -/
noncomputable abbrev ob1eek_w (x : Fin 7 → ℝ³) : ℝ³ := t2W x (ob1ee_lStar x)

/-- The orientation key of one side: `K1` (`z₆ < z₄`) if `a₅ ≤ 1`, `K2` (`z₃ < z₅`) if `a₅ > 1`, at `t2W x l*`. -/
def ob1eek_KeySide (x : Fin 7 → ℝ³) : Prop :=
  (oblX0 x 5 ≤ 1 ∧ ⟪x 6, ob1eek_w x⟫ < ⟪x 4, ob1eek_w x⟫) ∨
    (1 < oblX0 x 5 ∧ ⟪x 3, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫)

/-- `ob1eek_KeySide` plus `K1` on a side with `a₅ > 1` is `B0KeyEE`. -/
theorem ob1eek_b0KeyEE_of_keySide (h : ob1eek_KeySide x)
    (h1 : 1 < oblX0 x 5 → ⟪x 6, ob1eek_w x⟫ < ⟪x 4, ob1eek_w x⟫) : B0KeyEE x := by
  rcases h with ⟨ha, hk⟩ | ⟨ha, hk⟩
  · exact ⟨hk, Or.inl ha⟩
  · exact ⟨h1 ha, Or.inr hk⟩

/-- **[OPEN, SAMPLED] Pair part of the orientation key:** on an E/E pair (the hypotheses of `OB1EEKey`) one side has
`ob1eek_KeySide`. -/
def OB1EEKeyPK : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) →
    ob1eek_KeySide x ∨ ob1eek_KeySide (x ∘ Sym.pi24)

/-- **[OPEN, SAMPLED] `K1` on the `a₅ > 1` sides** when the other side has no key (one-sided it fails on a sampled
exact E/E pair). -/
def OB1EEKeyM1 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1ERes x F → OB1ERes (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpen' x F → OB1SideOpen' (x ∘ Sym.pi24) (Sym.sym24 F) →
    (¬ B0KeyEE (x ∘ Sym.pi24) → 1 < oblX0 x 5 → ⟪x 6, ob1eek_w x⟫ < ⟪x 4, ob1eek_w x⟫) ∧
      (¬ B0KeyEE x → 1 < oblX0 (x ∘ Sym.pi24) 5 →
        ⟪(x ∘ Sym.pi24) 6, ob1eek_w (x ∘ Sym.pi24)⟫ < ⟪(x ∘ Sym.pi24) 4, ob1eek_w (x ∘ Sym.pi24)⟫)

/-- **Split of `OB1EEKey`:** `OB1EEKeyPK → OB1EEKeyM1 → OB1EEKey`. -/
theorem ob1EEKey_of_PK_M1 (hP : OB1EEKeyPK) (hM : OB1EEKeyM1) : OB1EEKey := by
  intro x F hC hO hA hA' r r' o o'
  by_cases bx : B0KeyEE x
  · exact Or.inl bx
  by_cases bt : B0KeyEE (x ∘ Sym.pi24)
  · exact Or.inr bt
  obtain ⟨m1, m2⟩ := hM x F hC hO hA hA' r r' o o'
  rcases hP x F hC hO hA hA' r r' o o' with k | k
  · exact (bx (ob1eek_b0KeyEE_of_keySide k (m1 bt))).elim
  · exact (bt (ob1eek_b0KeyEE_of_keySide k (m2 bx))).elim

/-! ## The end germ from rim letters -/

/-- **Unimodal rim `(1, 2, 5, 3, 4, 6)` ⇒ `rForm` certificate** (generic rim `X : ZMod 6 → ℝ³`, depths `zᵢ = ⟪X i, w⟫`):
`z₀ < z₁`, `z₄ < z₃`, `z₅ < z₄`, `z₀ ≠ z₅`, `z₁ ≠ z₂`, `z₃ ≠ z₂` and `z₁ < z₂ ∨ z₃ < z₂` (index `2` is not a local
minimum). -/
theorem ob1eek_rForm6_of_rim {X : ZMod 6 → ℝ³} {w : ℝ³}
    (h01 : ⟪X 0, w⟫ < ⟪X 1, w⟫) (h43 : ⟪X 4, w⟫ < ⟪X 3, w⟫) (h54 : ⟪X 5, w⟫ < ⟪X 4, w⟫)
    (h05 : ⟪X 0, w⟫ ≠ ⟪X 5, w⟫) (h12 : ⟪X 1, w⟫ ≠ ⟪X 2, w⟫) (h32 : ⟪X 3, w⟫ ≠ ⟪X 2, w⟫)
    (h2 : ⟪X 1, w⟫ < ⟪X 2, w⟫ ∨ ⟪X 3, w⟫ < ⟪X 2, w⟫) :
    ∃ (i0 : ZMod 6) (L : ℕ), ∀ j : ZMod 6, 0 < ⟪rForm X i0 L j, w⟫ := by
  rcases lt_or_gt_of_ne h05 with c05 | c05 <;>
  rcases lt_or_gt_of_ne h12 with c12 | c12 <;>
  rcases lt_or_gt_of_ne h32 with c32 | c32
  -- cases (z0 vs z5, z1 vs z2, z3 vs z2): increasing edges {0,1}, {0,1,2}, {0}, -, {5,0,1}, {5,0,1,2}, {5,0}, -
  · refine ⟨0, 2, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 5 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 3, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 5 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨0, 1, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 5 - X 0, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; rcases h2 with h | h <;> linarith
  · refine ⟨5, 3, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 0 - X 5, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨5, 4, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 1, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 2, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 0 - X 5, w⟫; rw [inner_sub_left]; linarith)
  · refine ⟨5, 2, fun j => ?_⟩
    fin_cases j <;> dsimp only <;>
      (simp only [rForm]; split_ifs with hlt <;> try (exfalso; revert hlt; decide)) <;>
      first
        | (change 0 < ⟪X 1 - X 0, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 1 - X 2, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 2 - X 3, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 3 - X 4, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 4 - X 5, w⟫; rw [inner_sub_left]; linarith)
        | (change 0 < ⟪X 0 - X 5, w⟫; rw [inner_sub_left]; linarith)
  · exfalso; rcases h2 with h | h <;> linarith

/-- **`B0` certificate from rim letters** at any view `w` (rim `cellB0.r = (1, 2, 5, 3, 4, 6)`). -/
theorem ob1eek_B0Cert_of_rim {w : ℝ³} (h12 : ⟪x 1, w⟫ < ⟪x 2, w⟫) (h43 : ⟪x 4, w⟫ < ⟪x 3, w⟫)
    (h64 : ⟪x 6, w⟫ < ⟪x 4, w⟫) (h16 : ⟪x 1, w⟫ ≠ ⟪x 6, w⟫) (h25 : ⟪x 2, w⟫ ≠ ⟪x 5, w⟫)
    (h35 : ⟪x 3, w⟫ ≠ ⟪x 5, w⟫) (h5 : ⟪x 2, w⟫ < ⟪x 5, w⟫ ∨ ⟪x 3, w⟫ < ⟪x 5, w⟫) : ob1ee_B0Cert x w :=
  Or.inl (ob1eek_rForm6_of_rim (X := fun i => x (cellB0.r i)) h12 h43 h64 h16 h25 h35 h5)

/-- The rim letters of the end germ at `t2W x l*` (facet `8`, `z₁ < z₂`, `z₄ < z₃` and three non-ties). -/
def ob1eek_RimHyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 8, ob1eek_w x⟫ ∧ ⟪x 1, ob1eek_w x⟫ < ⟪x 2, ob1eek_w x⟫ ∧ ⟪x 4, ob1eek_w x⟫ < ⟪x 3, ob1eek_w x⟫ ∧
    ⟪x 1, ob1eek_w x⟫ ≠ ⟪x 6, ob1eek_w x⟫ ∧ ⟪x 2, ob1eek_w x⟫ ≠ ⟪x 5, ob1eek_w x⟫ ∧
    ⟪x 3, ob1eek_w x⟫ ≠ ⟪x 5, ob1eek_w x⟫

/-- **Rim letters + key ⇒ end germ** when `5` is not a local minimum (automatic for `a₅ > 1`: there `K2` is
`z₃ < z₅`). -/
theorem ob1eek_endGerm_of_rim (F : S0xFac 9 s0x_S24 x) (hR : ob1eek_RimHyp x F) (hK : B0KeyEE x)
    (h5 : 1 < oblX0 x 5 ∨ ⟪x 2, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫ ∨ ⟪x 3, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫) :
    B0EndGermEE x F := by
  obtain ⟨h8, h12, h43, h16, h25, h35⟩ := hR
  obtain ⟨hk1, hk2⟩ := hK
  refine ⟨h8, ob1eek_B0Cert_of_rim h12 h43 hk1 h16 h25 h35 ?_⟩
  rcases h5 with ha | h
  · exact Or.inr (hk2.resolve_left (not_le.mpr ha))
  · exact h

/-- **[OPEN, SAMPLED] Rim letters on a key side:** on an E side (the hypotheses of `OB1EEKeyGerm`) with the key,
facet `8`, `z₁ < z₂`, `z₄ < z₃` and the non-ties `z₁ ≠ z₆`, `z₂ ≠ z₅`, `z₃ ≠ z₅` at `t2W x l*`. -/
def OB1EEGermRim : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1ERes x F →
    B0KeyEE x → ob1eek_RimHyp x F

/-- **[OPEN, SAMPLED] The P-side middle letter:** on an E side with the key and `a₅ ≤ 1`, the rim vertex `5` is not a
local minimum at `x₅ - x₀`, or a `B0` certificate exists there (the apex sides `1 < 6 < 4 < 5 < 3 < 2`). -/
def OB1EEGermP5 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1ERes x F →
    B0KeyEE x → oblX0 x 5 ≤ 1 →
    (⟪x 2, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫ ∨ ⟪x 3, ob1eek_w x⟫ < ⟪x 5, ob1eek_w x⟫) ∨ ob1ee_B0Cert x (ob1eek_w x)

/-- **Split of `OB1EEKeyGerm`:** `OB1EEGermRim → OB1EEGermP5 → OB1EEKeyGerm`. -/
theorem ob1EEKeyGerm_of_rim (hR : OB1EEGermRim) (hP : OB1EEGermP5) : OB1EEKeyGerm := by
  intro x F hC hO hA r hK
  have R := hR x F hC hO hA r hK
  by_cases ha : oblX0 x 5 ≤ 1
  · rcases hP x F hC hO hA r hK ha with h | h
    · exact ob1eek_endGerm_of_rim F R hK (Or.inr h)
    · exact ⟨R.1, h⟩
  · exact ob1eek_endGerm_of_rim F R hK (Or.inl (not_le.mp ha))

/-- **All four split Props give `OB1EEOpenEmpty`.** -/
theorem ob1EEOpenEmpty_of_split (hP : OB1EEKeyPK) (hM : OB1EEKeyM1) (hR : OB1EEGermRim) (h5 : OB1EEGermP5) :
    OB1EEOpenEmpty :=
  ob1EEOpenEmpty_of_key (ob1EEKey_of_PK_M1 hP hM) (ob1EEKeyGerm_of_rim hR h5)

/-! ## Facet `8` at `x₅ - x₀` -/

/-- **Facet `8` at `t2W x 1 = x₅ - x₀`:** with `x₃ - x₀ = σ (x₄ - x₀) + τ (x₅ - x₀)`, `τ > 0`, it is positive iff
`σ < 1` (`346` endpoint law). -/
theorem ob1eek_N8_t2W_one (F : S0xFac 9 s0x_S24 x) {σ τ : ℝ} (hτ : 0 < τ)
    (hdec : x 3 - x 0 = σ • (x 4 - x 0) + τ • (x 5 - x 0)) :
    0 < ⟪F.N 8, t2W x 1⟫ ↔ σ < 1 := by
  obtain ⟨hl, hf⟩ := fac8_x5_x0_of_0345 F hdec
  have ht : t2W x 1 = x 5 - x 0 := by rw [t2W]; simp
  rw [ht]
  constructor
  · intro h
    have : 0 < τ * ⟪F.N 8, x 5 - x 0⟫ := mul_pos hτ h
    rw [hl] at this
    by_contra hs; push Not at hs
    nlinarith
  · intro hs
    have : 0 < τ * ⟪F.N 8, x 5 - x 0⟫ := by rw [hl]; exact mul_pos (by linarith) hf
    exact pos_of_mul_pos_right this hτ.le

/-! ## A rim letter of the P-side germ: `z₁ < z₆` at `x₅ - x₀` -/

/-- **`z₁ < z₆` at `x₅ - x₀` from the `cp_wL` crown letter** (P side, `a₅ ≤ 1`): with `OB1`, `ω₃ > 0` and
`z₀ < z₅` at `cp_wL = e₀ + ω₃ e₆`.  Reason: `⟪x₅ - x₀, e₀⟫ = (a₅ - 1)|e₀|² + b₅ ⟪e₂, e₀⟫ + c₅ ⟪e₆, e₀⟫ ≤ 0`, so the
crown letter `⟪x₅ - x₀, e₀⟫ + ω₃ ⟪x₅ - x₀, e₆⟫ > 0` forces `⟪x₅ - x₀, e₆⟫ > 0` (nopert229 OB1EEK: the certificate of
`z₁ < z₆` on all 85 sampled P sides). -/
theorem ob1eek_z16_of_wL (F : S0xFac 9 s0x_S24 x) (hO : H24K.SAT.OB1 x) (hω3 : 0 < omega3 x)
    (ha5 : oblX0 x 5 ≤ 1) (hWL : ⟪x 0, cp_wL x⟫ < ⟪x 5, cp_wL x⟫) :
    ⟪x 1, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by
  have T := type24OfFac F
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (v := 5) (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (v := 5) (by decide)
  obtain ⟨h02, h06, -⟩ := hO
  have hw : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [T.rep 5]; module
  have he0 : ⟪x 5 - x 0, x 0 - x 1⟫ ≤ 0 := by
    rw [hw, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x 0 - x 1) (x 2 - x 1), real_inner_comm (x 0 - x 1) (x 6 - x 1)]
    have := real_inner_self_nonneg (x := x 0 - x 1)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hb5.le h02, mul_nonpos_of_nonneg_of_nonpos hc5.le h06,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha5) this]
  have hcr : 0 < ⟪x 5 - x 0, cp_wL x⟫ := by rw [inner_sub_left]; linarith
  rw [cp_wL, inner_add_right, real_inner_smul_right] at hcr
  have h6 : 0 < ⟪x 5 - x 0, x 6 - x 1⟫ := by
    by_contra hn; push Not at hn; nlinarith
  rw [real_inner_comm, inner_sub_left] at h6
  linarith

end Minimality.T24.Cell
