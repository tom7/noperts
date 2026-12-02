module

public import Minimality.Type24OB1UWire
public import Minimality.Type24OB1V
public import Minimality.Type24OB1EE
public import Minimality.Type24CorePieces22
public import Minimality.Type24CorePieces25

/-!
# Type 24 on `OB1`: the U side closes by `c0164` up to named Props; one chain for `OpenOB1`
(nopert229 notes/OB1-ASSEMBLY.md, section OB1U2)

- **The extended closer set** `OB1CloseWallsX` (`OB1CloseWalls` or `¬ WallE` of `cell0536.t7_32_62`, one of the 594
  walls) with its own chain `OB1CloseX → OB1ResidueEmpty → OpenOB1` (`ob1ResidueEmpty_of_closeX`,
  `openOB1_of_ob1CloseX`), and the weakest open side `OB1SideOpenW := ¬ OB1CloseWallsX` (counts
  `cell0164.t8_43_63`, `Cp.t7_32_36` and `0536.t7_32_62`, which `OB1SideOpen'` does not).  `ob1u2_open'_of_openW`:
  it implies `OB1SideOpen'`, so every Prop stated with `OB1SideOpen'` hypotheses still applies.
- **Both `c0164` end walls at once** (`ob1u2_c0164_close`): with the four shape signs and `¬ Crown_06` at
  `v = x₄ - x₃`, `cell0164.t3_03_43` or `cell0164.t8_43_63` certifies, or a *cross tie* `C164CrossTie` holds: one
  adjacent pair of the rim `0, 1, 6, 4` is tied at `v` and `x₀ - x₃` (its difference is normal to facet `0345`) and
  another one at `v` and `x₆ - x₃` (normal to facet `346`).  `t8` uses `ob1u2_not_wallE_c0164t8` (Hydrogen HH's
  tie-breaking closer with the pair `(4, 0)` also allowed to tie at `v`); `C164Dist2` is no longer needed.
- **The U side** (`ob1u2_U_closes`): from `OB1UF4W`, `OB1UTieWW`, `OB1UMinusW` (the three open U Props, now concluding
  `¬ Crown_06 ∨ OB1CloseWalls`, resp. `OB1CloseWalls`; implied by the old `OB1UF4`, `OB1UTieW`, `OB1UMinus`) and
  `OB1UCross` (cross ties, codimension 4).  On the branch `φ₄(E₀) > 0` the `E₀` tie `z₅ = z₀` (`F4TieHK`, where
  `C164K > 0` fails: Hydrogen HJ's `ex24`) is closed by Hydrogen HK's `not_wallE_c0536t7_or_Cp_of_z5_eq_z0`
  (`ob1u2_closeX_of_F4TieHK`), leaving `OB1UF4R` (`ob1u2_F4W_of_R`, `openOB1_of_partsR`).  `OB1UB43` (proved, Type24OB1UWire) and `OB1UTie` are gone.
- **The chain** `openOB1_of_partsAll` : `OB1UF4W → OB1UTieWW → OB1UMinusW → OB1UCross → OB1EEOpenEmpty → OB1VEClose →
  OpenOB1` (and `openOB1_of_partsAll'` with `OB1EEKey`, `OB1EEKeyGerm` for the E/E pairs).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace

namespace Minimality.T24.Cell
open Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt

variable {x : Fin 7 → ℝ³}

/-! ## The extended closer set, the weakest open side and the direct chain -/

/-- **Closer walls, extended:** `OB1CloseWalls` or `¬ WallE` of `cell0536.t7_32_62` (also one of the 594 walls; its
germ at `E₀` closes the `FaceU` tie `z₅ = z₀`, Hydrogen HK). -/
def OB1CloseWallsX (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  OB1CloseWalls x F ∨ ¬ WallE_cell0536_t7_32_62 x F


/-- Transport along `π ∘ π = id`: the closer set of the twin of the twin is that of the original. -/
theorem ob1u2_close_twin_twin (F : S0xFac 9 s0x_S24 x)
    (h : OB1CloseWallsX ((x ∘ Sym.pi24) ∘ Sym.pi24) (Sym.sym24 (Sym.sym24 F))) : OB1CloseWallsX x F := by
  have key : ∀ (y : Fin 7 → ℝ³) (hy : y = x) (G : S0xFac 9 s0x_S24 y), (∀ t, G.f t = F.f t) →
      (∀ t, G.N t = F.N t) → OB1CloseWallsX y G → OB1CloseWallsX x F := by
    intro y hy G hf hN hc
    subst hy
    have hG : G = F := by
      cases F with
      | mk f N a b c =>
        cases G with
        | mk f' N' a' b' c' =>
          have h1 : f' = f := funext hf
          have h2 : N' = N := funext hN
          subst h1 h2
          rfl
    rw [← hG]; exact hc
  exact key _ (by funext i; simp [Function.comp, Sym.pi24_pi24]) _
    (fun t => by simp [Sym.sig24_sig24]) (fun t => by simp [Sym.sig24_sig24]) h

/-- **[OPEN] `OB1CloseX`:** `OB1Close` with the extended closer set (weaker than `OB1Close`). -/
def OB1CloseX : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F)

theorem ob1u2_closeX_of_close (h : OB1Close) : OB1CloseX := fun x F hC hO hA hA' r r' =>
  (h x F hC hO hA hA' r r').imp Or.inl Or.inl

theorem ob1ResidueEmpty_of_closeX (h : OB1CloseX) : OB1ResidueEmpty := by
  intro x F hC hO hA hA' hS r r'
  have h12 := (allWallE2S_iff x F).1 hS
  have hK := coreWallE4_of_allWallE2S hS
  rcases h x F hC hO hA hA' r r' with hc | hc
  · rcases hc with hc | hc
    · exact not_ob1CloseWalls F h12.1 hK.1 hc
    · exact hc (wallE_c0536t7_of_allWallE h12.1.1)
  · rcases hc with hc | hc
    · exact not_ob1CloseWalls (Sym.sym24 F) h12.2 hK.2 hc
    · exact hc (wallE_c0536t7_of_allWallE h12.2.1)

theorem openOB1_of_ob1CloseX (h : OB1CloseX) : OpenOB1 :=
  openOB1_of_ob1HoleCore (ob1HoleCore_iff_residueEmpty.2 (ob1ResidueEmpty_of_closeX h))

/-- **Open side (weakest form):** no wall of the extended closer set certifies. -/
def OB1SideOpenW (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop := ¬ OB1CloseWallsX x F

theorem ob1u2_open'_of_openW (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : OB1SideOpenW x F) :
    OB1SideOpen' x F :=
  (ob1_side_split' F hC).resolve_left (fun c => h (Or.inl c))

theorem ob1u2_closeWalls_of_not_open' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (h : ¬ OB1SideOpen' x F) :
    OB1CloseWallsX x F := by
  by_contra h'
  exact h (ob1u2_open'_of_openW F hC h')

/-- **[OPEN] `OB1OpenEmptyW`:** no pair (CbarIn, `OB1`, `A236E` and the residue on both sides) has every extended
closer wall failing on both sides.  Weaker than `OB1OpenEmpty'`. -/
def OB1OpenEmptyW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F →
    A236E (x ∘ Sym.pi24) (Sym.sym24 F) → OB1Residue x F → OB1Residue (x ∘ Sym.pi24) (Sym.sym24 F) →
    OB1SideOpenW x F → OB1SideOpenW (x ∘ Sym.pi24) (Sym.sym24 F) → False

theorem ob1u2_openEmptyW_of_openEmpty' (h : OB1OpenEmpty') : OB1OpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  exact h x F hC hO hA hA' r r' (ob1u2_open'_of_openW F hC o)
    (ob1u2_open'_of_openW (Sym.sym24 F) ((Sym.cbarIn_comp_pi24 x).2 hC) o')

theorem ob1CloseX_of_openEmptyW (h : OB1OpenEmptyW) : OB1CloseX := by
  intro x F hC hO hA hA' r r'
  by_contra hn
  exact h x F hC hO hA hA' r r' (fun c => hn (Or.inl c)) (fun c => hn (Or.inr c))

/-! ## `cell0164.t8_43_63` with the pair `(4, 0)` allowed to tie -/

private lemma ob1u2_mk_pair (E0 E1 a b : ℝ³)
    (hab : ⟪a, E0⟫ ≠ ⟪b, E0⟫ ∨ (⟪a, E0⟫ = ⟪b, E0⟫ ∧ ⟪a, E1⟫ ≠ ⟪b, E1⟫)) :
    ∃ n : ℝ³, (0 < ⟪n, E0⟫ ∨ (⟪n, E0⟫ = 0 ∧ 0 < ⟪n, E1⟫)) ∧ (n = a - b ∨ n = b - a) := by
  rcases hab with hne | ⟨heq, hne1⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b - a, Or.inl (by rw [inner_sub_left]; linarith), Or.inr rfl⟩
    · exact ⟨a - b, Or.inl (by rw [inner_sub_left]; linarith), Or.inl rfl⟩
  · rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · exact ⟨b - a, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
        Or.inr rfl⟩
    · exact ⟨a - b, Or.inr ⟨by rw [inner_sub_left, heq, sub_self], by rw [inner_sub_left]; linarith⟩,
        Or.inl rfl⟩

/-- **`t8_43_63` tie-breaking closer** (Hydrogen HH, Type24CorePieces22, with `(4, 0)` treated like the other
pairs): the four shape signs, `¬ Crown_06` at `v = x₄ - x₃`, and each of the pairs `(0, 1)`, `(1, 6)`, `(4, 0)`
distinct at `v` or tied at `v` and distinct at `x₆ - x₃` (the pair `(6, 4)` is automatic:
`⟪x₆ - x₄, x₆ - x₃⟫ = ‖x₆ - x₄‖²` under a tie at `v`). -/
theorem ob1u2_not_wallE_c0164t8 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (h01 : ⟪x 0, x 4 - x 3⟫ ≠ ⟪x 1, x 4 - x 3⟫ ∨
           (⟪x 0, x 4 - x 3⟫ = ⟪x 1, x 4 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ ≠ ⟪x 1, x 6 - x 3⟫))
    (h16 : ⟪x 1, x 4 - x 3⟫ ≠ ⟪x 6, x 4 - x 3⟫ ∨
           (⟪x 1, x 4 - x 3⟫ = ⟪x 6, x 4 - x 3⟫ ∧ ⟪x 1, x 6 - x 3⟫ ≠ ⟪x 6, x 6 - x 3⟫))
    (h40 : ⟪x 4, x 4 - x 3⟫ ≠ ⟪x 0, x 4 - x 3⟫ ∨
           (⟪x 4, x 4 - x 3⟫ = ⟪x 0, x 4 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ ≠ ⟪x 0, x 6 - x 3⟫))
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t8_43_63 x F := by
  have h64 : ⟪x 6, x 4 - x 3⟫ ≠ ⟪x 4, x 4 - x 3⟫ ∨
      (⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫ ∧ ⟪x 6, x 6 - x 3⟫ ≠ ⟪x 4, x 6 - x 3⟫) := by
    by_cases ht : ⟪x 6, x 4 - x 3⟫ = ⟪x 4, x 4 - x 3⟫
    · refine Or.inr ⟨ht, ?_⟩
      have hx64 : x 6 - x 4 ≠ 0 := by
        intro h0
        have h6' : x 6 = x 4 := sub_eq_zero.mp h0
        have hf := F.neg 1 4 (by decide)
        rw [← h6', F.zero 1 6 (by decide)] at hf
        exact lt_irrefl 0 hf
      have hnorm : 0 < ⟪x 6 - x 4, x 6 - x 4⟫ := by
        rw [real_inner_self_eq_norm_sq]
        exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx64)
      have h43' : ⟪x 6 - x 4, x 4 - x 3⟫ = 0 := by rw [inner_sub_left, ht, sub_self]
      have hsplit : x 6 - x 3 = (x 6 - x 4) + (x 4 - x 3) := by abel
      intro heq
      have h63' : ⟪x 6 - x 4, x 6 - x 3⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
      rw [hsplit, inner_add_right, h43', add_zero] at h63'
      linarith
    · exact Or.inl ht
  set E0 := x 4 - x 3
  set E1 := x 6 - x 3
  have hiff := c0164t8_E0_facet_iff F
  obtain ⟨n01, hn01, h01_eq⟩ := ob1u2_mk_pair E0 E1 (x 0) (x 1) h01
  obtain ⟨n16, hn16, h16_eq⟩ := ob1u2_mk_pair E0 E1 (x 1) (x 6) h16
  obtain ⟨n64, hn64, h64_eq⟩ := ob1u2_mk_pair E0 E1 (x 6) (x 4) h64
  obtain ⟨n40, hn40, h40_eq⟩ := ob1u2_mk_pair E0 E1 (x 4) (x 0) h40
  have hc06_disj : ⟪x 0, E0⟫ < ⟪x 1, E0⟫ ∨ ⟪x 0, E0⟫ < ⟪x 4, E0⟫ ∨
                   ⟪x 6, E0⟫ < ⟪x 1, E0⟫ ∨ ⟪x 6, E0⟫ < ⟪x 4, E0⟫ := by
    by_contra h
    push Not at h
    apply hnc06
    exact le_min (max_le h.1 h.2.1) (max_le h.2.2.1 h.2.2.2)
  obtain ⟨nc06, hnc06_pos, hc06_eq⟩ : ∃ n : ℝ³, 0 < ⟪n, E0⟫ ∧
      (n = x 1 - x 0 ∨ n = x 4 - x 0 ∨ n = x 1 - x 6 ∨ n = x 4 - x 6) := by
    rcases hc06_disj with h | h | h | h
    · exact ⟨x 1 - x 0, by rw [inner_sub_left]; linarith, Or.inl rfl⟩
    · exact ⟨x 4 - x 0, by rw [inner_sub_left]; linarith, Or.inr (Or.inl rfl)⟩
    · exact ⟨x 1 - x 6, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨x 4 - x 6, by rw [inner_sub_left]; linarith, Or.inr (Or.inr (Or.inr rfl))⟩
  let g : Fin 9 → ℝ³ := ![-F.N 0, F.N 1, -F.N 2, -F.N 5, n01, n16, n64, n40, nc06]
  have hgerm : GermAtE0 g E0 E1 := by
    intro i; fin_cases i
    · exact Or.inl (hiff.1.mpr hc34)
    · exact Or.inl (hiff.2.1.mpr hb43)
    · exact Or.inl hf2
    · exact Or.inl (hiff.2.2.mpr ha34)
    · exact hn01
    · exact hn16
    · exact hn64
    · exact hn40
    · exact Or.inl hnc06_pos
  obtain ⟨l, hl0, hl1, hall⟩ := (segLet_iff g E0 E1).1 (segLet_of_germ_E0 g E0 E1 hgerm)
  set w0 := (1 - l) • E0 + l • E1
  have hfac : ∀ i, 0 < ⟪(wall_cell0164_t8_43_63 F).fac i, w0⟫ := by
    intro i; dsimp only [wall_cell0164_t8_43_63, cellWallOf]; fin_cases i
    · exact hall 0
    · exact hall 1
    · exact hall 2
    · exact hall 3
  have hne_of : ∀ {a b n : ℝ³}, 0 < ⟪n, w0⟫ → (n = a - b ∨ n = b - a) → ⟪a, w0⟫ ≠ ⟪b, w0⟫ := by
    intro a b n hn h_eq heq
    rcases h_eq with rfl | rfl <;> rw [inner_sub_left, heq, sub_self] at hn <;> exact lt_irrefl 0 hn
  have h01' := hne_of (hall 4) h01_eq
  have h16' := hne_of (hall 5) h16_eq
  have h64' := hne_of (hall 6) h64_eq
  have h40' := hne_of (hall 7) h40_eq
  have hnc06' : ¬ (max ⟪x 1, w0⟫ ⟪x 4, w0⟫ ≤ min ⟪x 0, w0⟫ ⟪x 6, w0⟫) := by
    have hpos : 0 < ⟪nc06, w0⟫ := hall 8
    intro hle
    rcases hc06_eq with rfl | rfl | rfl | rfl
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_left _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_left _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
    · have := le_trans (le_max_right _ _) (hle.trans (min_le_right _ _))
      rw [inner_sub_left] at hpos; linarith
  exact not_wallE_c0164t8_of_interior_not_crown06 F hC hl0 hl1 hfac h01' h16' h64' h40' hnc06'

/-! ## Both `c0164` end walls: the cross tie is all that is left -/

/-- The pair `(p, q)` is tied at `v = x₄ - x₃` and at `x₀ - x₃` (`x_p - x_q` normal to facet `0345`). -/
def C164TieVW (x : Fin 7 → ℝ³) (p q : Fin 7) : Prop :=
  ⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫ ∧ ⟪x p, x 0 - x 3⟫ = ⟪x q, x 0 - x 3⟫

/-- The pair `(p, q)` is tied at `v = x₄ - x₃` and at `x₆ - x₃` (`x_p - x_q` normal to facet `346`). -/
def C164TieVU (x : Fin 7 → ℝ³) (p q : Fin 7) : Prop :=
  ⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫ ∧ ⟪x p, x 6 - x 3⟫ = ⟪x q, x 6 - x 3⟫

/-- **Cross tie:** a `t3` double tie (pairs `(0, 1)`, `(1, 6)`, `(6, 4)`) and a `t8` double tie (pairs `(0, 1)`,
`(1, 6)`, `(4, 0)`) at once.  Two different pairs (`inner_63_ne_zero_of_doubleTie`), so at least two ties at `v`:
codimension 4. -/
def C164CrossTie (x : Fin 7 → ℝ³) : Prop :=
  (C164TieVW x 0 1 ∨ C164TieVW x 1 6 ∨ C164TieVW x 6 4) ∧
    (C164TieVU x 0 1 ∨ C164TieVU x 1 6 ∨ C164TieVU x 4 0)

theorem ob1u2_tieVW_of_not_dist2 (h : ¬ C164Dist2 x) :
    C164TieVW x 0 1 ∨ C164TieVW x 1 6 ∨ C164TieVW x 6 4 := by
  by_contra hn
  simp only [C164TieVW, not_or, not_and_or] at hn
  obtain ⟨a, b, c⟩ := hn
  exact h ⟨a, b, c⟩

private lemma ob1u2_vu_split {p q : Fin 7} (h : ¬ C164TieVU x p q) :
    ⟪x p, x 4 - x 3⟫ ≠ ⟪x q, x 4 - x 3⟫ ∨
      (⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫ ∧ ⟪x p, x 6 - x 3⟫ ≠ ⟪x q, x 6 - x 3⟫) := by
  by_cases ht : ⟪x p, x 4 - x 3⟫ = ⟪x q, x 4 - x 3⟫
  · exact Or.inr ⟨ht, fun h2 => h ⟨ht, h2⟩⟩
  · exact Or.inl ht

/-- **Both `c0164` end walls:** with the four shape signs and `¬ Crown_06` at `x₄ - x₃`, `cell0164.t3_03_43` or
`cell0164.t8_43_63` certifies, or a cross tie holds. -/
theorem ob1u2_c0164_close (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    ¬ WallE_cell0164_t3_03_43 x F ∨ ¬ WallE_cell0164_t8_43_63 x F ∨ C164CrossTie x := by
  by_cases hD : C164Dist2 x
  · exact Or.inl (not_wallE_c0164t3_of_not_crown06_tieFree F hC hc34 hb43 ha34 hf2 hnc06 hD.1 hD.2.1 hD.2.2)
  by_cases hU : ¬ C164TieVU x 0 1 ∧ ¬ C164TieVU x 1 6 ∧ ¬ C164TieVU x 4 0
  · exact Or.inr (Or.inl (ob1u2_not_wallE_c0164t8 F hC hc34 hb43 ha34 hf2 (ob1u2_vu_split hU.1)
      (ob1u2_vu_split hU.2.1) (ob1u2_vu_split hU.2.2) hnc06))
  refine Or.inr (Or.inr ⟨ob1u2_tieVW_of_not_dist2 hD, ?_⟩)
  by_contra hn
  simp only [not_or] at hn
  exact hU hn

/-- The `c0164` closers as `OB1CloseWalls` (cross ties left as a disjunct). -/
theorem ob1u2_closeWalls_of_c0164 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x)
    (hc34 : oblX6 x 3 < oblX6 x 4) (hb43 : oblX2 x 4 < oblX2 x 3)
    (ha34 : oblX0 x 3 < oblX0 x 4) (hf2 : 0 < ⟪-F.N 2, x 4 - x 3⟫)
    (hnc06 : ¬ (max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤
                min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫)) :
    OB1CloseWallsX x F ∨ C164CrossTie x := by
  rcases ob1u2_c0164_close F hC hc34 hb43 ha34 hf2 hnc06 with h | h | h
  · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr h

/-! ## The U side -/

/-- `Crown_06` at `v = x₄ - x₃`. -/
def C164Crown06 (x : Fin 7 → ℝ³) : Prop :=
  max ⟪x 1, x 4 - x 3⟫ ⟪x 4, x 4 - x 3⟫ ≤ min ⟪x 0, x 4 - x 3⟫ ⟪x 6, x 4 - x 3⟫

/-- **[OPEN] Branch `φ₄(E₀) ≥ 0`** (replaces `OB1UF4`): no `Crown_06` at `v` or some closer wall certifies.  `C164K > 0`
is FALSE there (Hydrogen HJ, `hj_counterexample`; nopert229 notes OB1U2). -/
def OB1UF4W : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → 0 ≤ ⟪F.N 4, x 3 - x 2⟫ → ¬ C164Crown06 x ∨ OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F)

/-- **[OPEN] Ties at `w₄` with `C164K ≤ 0`** (replaces `OB1UTieW`). -/
def OB1UTieWW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → ⟪F.N 4, x 3 - x 2⟫ < 0 → OB1UTieAtW4 x F → C164K x ≤ 0 →
    ¬ C164Crown06 x ∨ OB1CloseWallsX x F

/-- **[OPEN] Off-shape U sides** (replaces `OB1UMinus`). -/
def OB1UMinusW : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    ¬ C164EndShape x → OB1CloseWallsX x F

/-- **[OPEN] Cross ties** (replaces `OB1UTie`; codimension 4, no sampled instance). -/
def OB1UCross : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → ¬ C164Crown06 x → C164CrossTie x → OB1CloseWallsX x F

/-- `-φ₂(E₀) > 0` on every `S0xFac` (`x₃` is off facet `025`). -/
theorem ob1u2_negN2_E0_pos (F : S0xFac 9 s0x_S24 x) : 0 < ⟪-F.N 2, x 3 - x 2⟫ := by
  rw [inner_neg_left, ← F.hN 2 (x 3) (x 2), F.zero 2 2 (by decide), sub_zero]
  exact neg_pos.mpr (F.neg 2 3 (by decide))

/-- The configuration of Hydrogen HK's `FaceU` tie closer at `E₀ = x₃ - x₂`: `φ₄(E₀) > 0`, the tie `z₅ = z₀` at `E₀`
broken at `x₆ - x₂`, and the other adjacent pairs of the rims `(0, 6, 3, 5)`, `(0, 5, 2, 6)` distinct at `E₀`. -/
def F4TieHK (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, x 3 - x 2⟫ ∧ ⟪x 0, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 6, x 3 - x 2⟫ ≠ ⟪x 3, x 3 - x 2⟫ ∧
    ⟪x 3, x 3 - x 2⟫ ≠ ⟪x 5, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ ≠ ⟪x 2, x 3 - x 2⟫ ∧
    ⟪x 2, x 3 - x 2⟫ ≠ ⟪x 6, x 3 - x 2⟫ ∧ ⟪x 5, x 3 - x 2⟫ = ⟪x 0, x 3 - x 2⟫ ∧
    ⟪x 5, x 6 - x 2⟫ ≠ ⟪x 0, x 6 - x 2⟫

/-- **HK closes the `E₀` tie** (`0536.t7_32_62` or `Cp.t7_32_36`), on the branch `b₃ > 1`. -/
theorem ob1u2_closeX_of_F4TieHK (F : S0xFac 9 s0x_S24 x) (hb3 : 1 < oblX2 x 3) (h : F4TieHK x F) :
    OB1CloseWallsX x F := by
  obtain ⟨h4, h06, h63, h35, h52, h26, ht, hE1⟩ := h
  rcases not_wallE_c0536t7_or_Cp_of_z5_eq_z0 F hb3 (ob1u2_negN2_E0_pos F) h4 h06 h63 h35 h52 h26 ht hE1 with h | h
  · exact Or.inr h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))

/-- **[OPEN] Rest of the branch `φ₄(E₀) ≥ 0`:** `OB1UF4W` off the HK configuration.  No sampled instance: every
sampled U residue side with `φ₄(E₀) ≥ 0` has the tie `z₅ = z₀` at `E₀` with `F4TieHK` (nopert229 notes OB1U2). -/
def OB1UF4R : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), CbarIn x → H24K.SAT.OB1 x → A236E x F → OB1URes x F →
    C164EndShape x → 0 ≤ ⟪F.N 4, x 3 - x 2⟫ → ¬ F4TieHK x F → ¬ C164Crown06 x ∨ OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F)

theorem ob1u2_F4W_of_R (h : OB1UF4R) : OB1UF4W := by
  intro x F hC hO hA hu hE hf4
  by_cases hk : F4TieHK x F
  · exact Or.inr (Or.inl (ob1u2_closeX_of_F4TieHK F hu.1 hk))
  · exact h x F hC hO hA hu hE hf4 hk

/-- `C164K > 0` excludes `Crown_06` on a U side (`h₄ ≤ h₀` from `φ₃(u) > 0`). -/
theorem ob1u2_not_crown06_of_K (F : S0xFac 9 s0x_S24 x) (hu : OB1URes x F) (hK : 0 < C164K x) :
    ¬ C164Crown06 x :=
  not_crown06_of_C164K_pos x (h236_pos_of_fac F (v := 4) (by decide)).le (h236_lt_of_phi3u F hu.2.1).le hK

theorem ob1u2_F4W_of_F4 (h : OB1UF4) : OB1UF4W := by
  intro x F hC hO hA hu hE hf4
  rcases h x F hC hO hA hu hE hf4 with hK | hn
  · exact Or.inl (ob1u2_not_crown06_of_K F hu hK)
  · exact Or.inr (Or.inl (ob1u2_closeWalls_of_not_open' F hC hn))

theorem ob1u2_tieWW_of_tieW (h : OB1UTieW) : OB1UTieWW := fun x F hC hO hA hu hE hf4 hT hK =>
  Or.inr (ob1u2_closeWalls_of_not_open' F hC (h x F hC hO hA hu hE hf4 hT hK))

theorem ob1u2_minusW_of_minus (h : OB1UMinus) : OB1UMinusW := fun x F hC hO hA hu hE =>
  ob1u2_closeWalls_of_not_open' F hC (h x F hC hO hA hu hE)

/-- **The U side closes** given the four U Props (generic in `(x, F)`, so also for the twin). -/
theorem ob1u2_U_closes (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : H24K.SAT.OB1 x) (hA : A236E x F) (hu : OB1URes x F) :
    OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F) := by
  by_cases hE : C164EndShape x
  · have key : ¬ C164Crown06 x ∨ OB1CloseWallsX x F ∨ OB1CloseWallsX (x ∘ Sym.pi24) (Sym.sym24 F) := by
      by_cases hf4 : ⟪F.N 4, x 3 - x 2⟫ < 0
      · by_cases hK : 0 < C164K x
        · exact Or.inl (ob1u2_not_crown06_of_K F hu hK)
        · rcases ob1u_K_pos_or_tie F hC hu hE hf4 with h | h
          · exact absurd h hK
          · exact (hW x F hC hO hA hu hE hf4 h (not_lt.mp hK)).imp_right Or.inl
      · exact hF x F hC hO hA hu hE (not_lt.mp hf4)
    rcases key with hnc | hc
    · rcases ob1u2_closeWalls_of_c0164 F hC hE.1 (b4_lt_b3_of_phi3u F hu.2.1) hE.2.1
          (negN2_pos_of_P2b F hE.2.2) hnc with h | h
      · exact Or.inl h
      · exact Or.inl (hX x F hC hO hA hu hE hnc h)
    · exact hc
  · exact Or.inl (hM x F hC hO hA hu hE)

/-! ## One chain for `OpenOB1` -/

/-- **`OB1OpenEmptyW` from the open Props:** the four U Props, the E/E pairs and the V/E pairs. -/
theorem ob1u2_openEmptyW (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OB1OpenEmptyW := by
  intro x F hC hO hA hA' r r' o o'
  have hC' : CbarIn (x ∘ Sym.pi24) := (Sym.cbarIn_comp_pi24 x).2 hC
  have hO' : H24K.SAT.OB1 (x ∘ Sym.pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  have U1 : OB1URes x F → False := fun hu => (ob1u2_U_closes hF hW hM hX F hC hO hA hu).elim o o'
  have U2 : OB1URes (x ∘ Sym.pi24) (Sym.sym24 F) → False :=
    fun hu => (ob1u2_U_closes hF hW hM hX (Sym.sym24 F) hC' hO' hA' hu).elim o' (fun h => o (ob1u2_close_twin_twin F h))
  have p1 := ob1u2_open'_of_openW F hC o
  have p2 := ob1u2_open'_of_openW (Sym.sym24 F) hC' o'
  obtain ⟨v1, v2⟩ := hVE x F hC hO hA hA'
  rcases r with hE | hu | hv
  · rcases r' with hE' | hu' | hv'
    · exact hEE x F hC hO hA hA' hE hE' p1 p2
    · exact U2 hu'
    · exact not_open'_of_vClose (Sym.sym24 F) (v2 ⟨hE, hv'⟩) p2
  · exact U1 hu
  · rcases ob1v_res_EU (Sym.sym24 F) (ob1v_twin_phi3u_pos F hv.2.1) r' with hE' | hu'
    · exact not_open'_of_vClose F (v1 ⟨hv, hE'⟩) p1
    · exact U2 hu'

/-- **The chain:** `OB1UF4W → OB1UTieWW → OB1UMinusW → OB1UCross → OB1EEOpenEmpty → OB1VEClose → OpenOB1`. -/
theorem openOB1_of_partsAll (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_ob1CloseX (ob1CloseX_of_openEmptyW (ob1u2_openEmptyW hF hW hM hX hEE hVE))

/-- **The chain with the E/E split of Type24OB1EE:** `OB1EEKey` and `OB1EEKeyGerm` in place of `OB1EEOpenEmpty`. -/
theorem openOB1_of_partsAll' (hF : OB1UF4W) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hK : OB1EEKey) (hG : OB1EEKeyGerm) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsAll hF hW hM hX (ob1EEOpenEmpty_of_key hK hG) hVE


/-- **The chain with `OB1UF4R`** (the HK `E₀` tie discharged). -/
theorem openOB1_of_partsR (hR : OB1UF4R) (hW : OB1UTieWW) (hM : OB1UMinusW) (hX : OB1UCross)
    (hEE : OB1EEOpenEmpty) (hVE : OB1VEClose) : OpenOB1 :=
  openOB1_of_partsAll (ob1u2_F4W_of_R hR) hW hM hX hEE hVE

end Minimality.T24.Cell
