module

public import Minimality.G13ViewA2
public import Minimality.G13Carbon
public import Minimality.W7Circle
public import Minimality.ChainTails13
public import Minimality.ChainTails3
public import Minimality.ChainAssembly
public import Minimality.Chamber24

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G13Generic: generic (b1, LC012Fail) part of `ChainTailG13_leaf2` via view A
-/

namespace Minimality.G13Generic

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.ChainAssembly Minimality.ChainTails3 Minimality.ChainTails13
  Minimality.ViewA Minimality.G13ViewA Minimality.G13ViewA2 Minimality.G13Carbon Minimality.W7Circle

/-- **Named open Prop (N8b1):** on the box `b1` (`0 < N4.V`, `N7.V < 0`) with `LC012Fail`, `N8.V < 0`
(i.e. the pattern `++--+` of `lc012Fail_iff` does not occur). -/
def G13N8b1 (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  0 < ⟪F.N 4, V012 x⟫ → ⟪F.N 7, V012 x⟫ < 0 → LC012Fail x F → ⟪F.N 8, V012 x⟫ < 0

/-- **Named open Prop (weak NoAlt):** at view A level 0 the 4-cycle `0,2,3,4` is not weakly alternating. -/
def G13WeakNoAlt (x : Fin 7 → ℝ³) : Prop :=
  ¬ (zA x 3 ≤ zA x 2 ∧ zA x 3 ≤ zA x 4 ∧ zA x 0 ≤ zA x 4)

/-- **Named open Prop (no two maxima, hypotheses of A349):** when `-N6` is lex positive at view A,
vertex 4 is not a lex local max, and `z5` is not below both `z2`, `z3` lexicographically. -/
def G13NoTwoMax5Hyp (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  LPA x (-F.N 6) →
    ((¬ LPA x (x 4 - x 5) ∨ ¬ LPA x (x 4 - x 0) ∨ ¬ LPA x (x 4 - x 3)) ∧
     (¬ LPA x (x 2 - x 5) ∨ ¬ LPA x (x 3 - x 5)))

/-- Target 1: on `b1 ∧ LC012Fail`, `c > 1`. -/
theorem c_gt_one_of_b1_fail {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hst : 1 < s + t) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbq : Yf x 4 1 ≤ Yf x 3 1) (hfr : Yf x 5 2 ≤ Yf x 3 2) (hO : OB1 x)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf7 : ⟪F.N 7, V012 x⟫ < 0)
    (hfail : LC012Fail x F) (hN8 : G13N8b1 x F) : 1 < Yf x 4 2 := by
  have hMne : M22_012 x ≠ 0 := by
    obtain ⟨_, _, hM22, _⟩ := v012_pos_of_ob1 F hO
    rw [M22_012_eq]; exact hM22.ne'
  obtain ⟨_, h2, h6⟩ := h012_026 F hMne
  obtain ⟨_, _, _, hmu⟩ := v012_pos_of_ob1 F hO
  have hmu_nn : 0 ≤ mu012 x := by rw [mu012_eq]; exact hmu
  have h8 := hN8 hf4 hf7 hfail
  rw [lc012Fail_iff] at hfail
  simp only at hfail
  rcases hfail with ⟨_, _, _, _, h8', hh⟩ | ⟨_, h4, _⟩ | ⟨_, h4, _⟩ | ⟨_, _, _, _, h8', _⟩ |
    ⟨_, h4, _⟩ | ⟨_, h4, _⟩ | ⟨_, _, _, _, _, hq⟩ | ⟨_, h4, _⟩
  · rcases hh with ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, _, _⟩
    · rw [h6] at hC; rw [h2, h6] at hD; linarith
    · rw [h2] at hA
      exact a341_g1_c_gt_one F ht hx3 hbq hO hf4 h8' hA hB
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact a348_m3_c_gt_one F hs ht hst hx3 hbq hfr hO hf4 h8 hq
  · linarith

/-- Target 2: `G13F2` from `b1`. -/
theorem g13F2_of_b1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hf4 : 0 < ⟪F.N 4, V012 x⟫) :
    G13F2 x := (g13F2_iff F).mp hf4

theorem noAlt_of_weak {x : Fin 7 → ℝ³} (h : G13WeakNoAlt x) : G13NoAlt x :=
  fun ⟨a, b, c⟩ => h ⟨a.le, b.le, c.le⟩

theorem tieNoAlt_of_weak {x : Fin 7 → ℝ³} (h : G13WeakNoAlt x) : G13TieNoAlt x := by
  intro _ ⟨a, b, c⟩
  have key : ∀ i j : Fin 7, LPA x (x i - x j) → zA x j ≤ zA x i := by
    intro i j hl
    have := LPv_nonneg hl
    unfold zA; rw [inner_sub_left] at this; linarith
  exact h ⟨key _ _ a, key _ _ b, key _ _ c⟩

/-- Target 3: the generic part of `ChainTailG13_leaf2`: branch b1 with `LC012Fail x`. -/
theorem g13_generic {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hCR : CoreRestDomain x F s t)
    (hf4 : 0 < ⟪F.N 4, V012 x⟫) (hf7 : ⟪F.N 7, V012 x⟫ < 0)
    (hfail : LC012Fail x F)
    (hN8 : G13N8b1 x F) (hW : G13WeakNoAlt x) (hM : G13NoTwoMax5Hyp x F) :
    IsRupert (univ.image x) := by
  have hC : CbarIn x := cbarIn_of_coreRestDomain hCR
  have hch := chamber24_of_hole hCR
  obtain ⟨hO, _, _, _, hs, ht, hx3, _⟩ := hCR
  have hbq : Yf x 4 1 ≤ Yf x 3 1 := by
    have := hch.noCell.1.2.2.2.1
    have hq := hch.cham.qb
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.q] at this
    simp only [Yf]; linarith
  have hfr : Yf x 5 2 ≤ Yf x 3 2 := by
    have := hch.noCell.1.2.2.2.2.1
    have hq := hch.cham.qc
    simp only [Minimality.NoCell24.cfgY, Minimality.NoCell24.Cfg.r] at this
    simp only [Yf]; linarith
  have hc := c_gt_one_of_b1_fail F hs ht hch.hst hx3 hbq hfr hO hf4 hf7 hfail hN8
  have hF2 := g13F2_of_b1 F hf4
  have h02 : LPA x (x 2 - x 0) := by
    refine Or.inl ?_
    have : ⟪x 0 - x 2, uViewA x⟫ < 0 := hF2
    rw [inner_sub_left] at this ⊢; linarith
  refine g13_viewA_rupert_all' F hC hc hF2 (fun _ => noAlt_of_weak hW) (tieNoAlt_of_weak hW)
    (fun h => a349_noTwoMax5 ht hch.hst hx3 h02 (hM h).1 (hM h).2)

end Minimality.G13Generic
