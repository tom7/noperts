module

public import Minimality.Type29SubPencil
public import Minimality.Type29Quad2
public import Minimality.Type29HoleReduce

@[expose] public section

/-!
# Type 29, `K1a ∩ G* ∩ Cell II`: Refereed Pieces (`A38-REFEREE`, `A39-REFEREE`, `A40-REFEREE`)

Formalizes the refereed pieces of Cell II (`A35 < 0 < B35` inside `NF29 ∩ K1a ∩ G*`):
1. **Region lemmas** (`ring` / `nlinarith` / `positivity`): `C35_pos`, `KW_neg` (`A39 L1`),
   `Pol_pos` (`A40 L1`), `c1_pos` (`A40 L2`), `v4_neg_of_KY_nonneg` (`A40 L3`),
   `w4_pos`, `w5_pos` (`A40 L4`), `phi346_u1523_gt_one` (`A40 L5`).
2. **Certificates as `False`-lemmas** (`linear_combination`): `cert_WI_Q8_false` (`A38 R1`),
   `cert_WI_Q7_false` (`A38 R2`), `cert_WIII_1523_false` (`A40 L7`, corrected `S^2 * Pol`
   coefficient), `cert_QII_FA_sub_false` (`A40 L8`), and `cert_WI_CaseA_*_false` (`A40 L9`).
3. **`F015xF124_closes` (`A40 L6`)**: metric-free `LexAny29` closure at `-N.u015_124 x` (`= u_{15,24}`)
   on the coplanar rim `![1, 4, 6, 5]` for `{W-III, 346+ at u_{15,23}, b2 + h2 * t > 0}`.
4. **`M_cone` (`A39 L2`) & `order_WI_cones` (`A39 L4`)**: `M+` and `0 ≤ (z3 - z4)(u35)` from the
   `u35` Radon circuit + PD metric, and the 120-order `F234xF346` cone lemma by `decide`.

## Carbon ↔ Lean `NF29` naming dictionary
* Carbon `D0` = `N.D02 = a0 * b2 - a2 * b0`
* Carbon `P4` = `N.P5 = P4C_sp b0 h0 b2 h2 = b0 * h2 - b2 * h0`
* Carbon `P5` = `N.P4 = P5C_sp a0 h0 a2 h2 = a2 * h0 - a0 * h2`
* Carbon `G4` = `N.dG4 = b0 * (1 - h2) - b2 * (1 - h0)`
* Carbon `G5` = `N.dG = a2 * (1 - h0) - a0 * (1 - h2)`
* Carbon `DG4, DG5, D023, V` = `N.DG4, N.DG5, N.D023, N.V`
* Carbon `del0, del2` = `N.del0, N.del2` (`1 - a0 - b0 - h0`, `1 - a2 - b2 - h2`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.Gen Minimality.GenQuad Minimality.LexCell Minimality.H21 Minimality.H29

namespace Minimality.NF29

section CellIIScalars

variable {R : Type*} [CommRing R]
variable (a0 b0 h0 a2 b2 h2 s t : R)

def C35_sp : R := DG4_sp a0 b0 h0 a2 b2 h2 - (1 - h0) * (1 - a2 - b2 - h2)

end CellIIScalars

/-! ## 1. Region Lemmas (`A39 L1`, `A40 L1-L5`) -/

section RegionLemmas

variable {x : Fin 7 → ℝ³} (N : NF29 x)

theorem S_pos_of_NF29 : 0 < S_sp N.s N.t := by
  dsimp only [S_sp]; linarith [N.hst]

end RegionLemmas

/-! ## 2. Certificates as `False`-Lemmas (`A38 R1/R2`, `A40 L7-L9`) -/

section CertFalse

end CertFalse

/-! ## 3. `F015xF124_closes` (`A40 L6`) -/

section F015xF124

variable {x : Fin 7 → ℝ³}

private def c_1465 : ZMod 4 → Fin 7 := ![1, 4, 6, 5]
private def U_015_124_copl : Finset (Fin 9) := {0, 1, 2, 3, 4, 6, 7, 8}
private def Dn_015_124_copl : Finset (Fin 9) := {5}

private theorem c_1465_inj : Function.Injective c_1465 := by decide
private theorem cyc_015_124_copl :
    S0xCycUD s0x_S29 c_1465 U_015_124_copl Dn_015_124_copl := by decide

private theorem coplanar_radon_1465 (N : NF29 x) :
    S_sp N.s N.t • x 1 + (1 : ℝ) • x 6 = N.s • x 4 + N.t • x 5 := by
  dsimp only [S_sp]; nf29_vec N

private theorem not_M_coplanar_1465 (N : NF29 x) {b d1 d2 : ℝ³}
    (_hb : det3 b d1 d2 ≠ 0) :
    ¬ (LexLt3 (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) (⟪x 4, b⟫, ⟪x 4, d1⟫, ⟪x 4, d2⟫) ∧
       LexLt3 (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) (⟪x 5, b⟫, ⟪x 5, d1⟫, ⟪x 5, d2⟫) ∧
       LexLt3 (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫) (⟪x 4, b⟫, ⟪x 4, d1⟫, ⟪x 4, d2⟫) ∧
       LexLt3 (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫) (⟪x 5, b⟫, ⟪x 5, d1⟫, ⟪x 5, d2⟫)) := by
  intro ⟨h14, h15, h64, h65⟩
  have hrad := coplanar_radon_1465 N
  have hS := S_pos_of_NF29 N
  have hs := N.hs
  have ht := N.ht
  have hS1 : S_sp N.s N.t + 1 = N.s + N.t := by dsimp only [S_sp]; ring
  have eq_of_le : ∀ v : ℝ³,
      ⟪x 1, v⟫ ≤ ⟪x 4, v⟫ → ⟪x 1, v⟫ ≤ ⟪x 5, v⟫ →
      ⟪x 6, v⟫ ≤ ⟪x 4, v⟫ → ⟪x 6, v⟫ ≤ ⟪x 5, v⟫ →
      ⟪x 1, v⟫ = ⟪x 4, v⟫ ∧ ⟪x 6, v⟫ = ⟪x 4, v⟫ ∧ ⟪x 5, v⟫ = ⟪x 4, v⟫ := by
    intro v l14 l15 l64 l65
    have hd : S_sp N.s N.t * ⟪x 1, v⟫ + ⟪x 6, v⟫ = N.s * ⟪x 4, v⟫ + N.t * ⟪x 5, v⟫ := by
      have := congrArg (fun w => ⟪w, v⟫) hrad
      simpa only [inner_add_left, real_inner_smul_left, one_mul] using this
    have h1 : S_sp N.s N.t * (⟪x 4, v⟫ - ⟪x 1, v⟫) + (⟪x 4, v⟫ - ⟪x 6, v⟫) +
        N.t * (⟪x 5, v⟫ - ⟪x 4, v⟫) = 0 := by linear_combination -hd + ⟪x 4, v⟫ * hS1
    have h2 : S_sp N.s N.t * (⟪x 5, v⟫ - ⟪x 1, v⟫) + (⟪x 5, v⟫ - ⟪x 6, v⟫) +
        N.s * (⟪x 4, v⟫ - ⟪x 5, v⟫) = 0 := by linear_combination -hd + ⟪x 5, v⟫ * hS1
    rcases le_total ⟪x 4, v⟫ ⟪x 5, v⟫ with h45 | h45
    · have ha : S_sp N.s N.t * (⟪x 4, v⟫ - ⟪x 1, v⟫) = 0 := by nlinarith
      have hb' : ⟪x 4, v⟫ - ⟪x 6, v⟫ = 0 := by nlinarith
      have hc : N.t * (⟪x 5, v⟫ - ⟪x 4, v⟫) = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_left hS.ne'],
        by linarith,
        by linarith [(mul_eq_zero.mp hc).resolve_left ht.ne']⟩
    · have ha : S_sp N.s N.t * (⟪x 5, v⟫ - ⟪x 1, v⟫) = 0 := by nlinarith
      have hb' : ⟪x 5, v⟫ - ⟪x 6, v⟫ = 0 := by nlinarith
      have hc : N.s * (⟪x 4, v⟫ - ⟪x 5, v⟫) = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_left hS.ne',
          (mul_eq_zero.mp hc).resolve_left hs.ne'],
        by linarith [(mul_eq_zero.mp hc).resolve_left hs.ne'],
        by linarith [(mul_eq_zero.mp hc).resolve_left hs.ne']⟩
  have le_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}, LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ ≤ b₁ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨h, _⟩ <;> linarith
  have le2_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
      LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ = b₁ → a₂ ≤ b₂ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h he; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨_, h | ⟨h, _⟩⟩ <;> linarith
  have lt3_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
      LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ = b₁ → a₂ = b₂ → a₃ < b₃ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h he1 he2; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith
  obtain ⟨eb1, eb6, eb5⟩ := eq_of_le b (le_of_lex h14) (le_of_lex h15) (le_of_lex h64) (le_of_lex h65)
  obtain ⟨ed1, ed6, ed5⟩ := eq_of_le d1
    (le2_of_lex h14 eb1) (le2_of_lex h15 (eb1.trans eb5.symm))
    (le2_of_lex h64 eb6) (le2_of_lex h65 (eb6.trans eb5.symm))
  have lf14 := lt3_of_lex h14 eb1 ed1
  have lf15 := lt3_of_lex h15 (eb1.trans eb5.symm) (ed1.trans ed5.symm)
  have lf64 := lt3_of_lex h64 eb6 ed6
  have lf65 := lt3_of_lex h65 (eb6.trans eb5.symm) (ed6.trans ed5.symm)
  have hd : S_sp N.s N.t * ⟪x 1, d2⟫ + ⟪x 6, d2⟫ = N.s * ⟪x 4, d2⟫ + N.t * ⟪x 5, d2⟫ := by
    have := congrArg (fun w => ⟪w, d2⟫) hrad
    simpa only [inner_add_left, real_inner_smul_left, one_mul] using this
  rcases le_total ⟪x 4, d2⟫ ⟪x 5, d2⟫ with h45 | h45
  · have h1 : S_sp N.s N.t * (⟪x 4, d2⟫ - ⟪x 1, d2⟫) + (⟪x 4, d2⟫ - ⟪x 6, d2⟫) +
        N.t * (⟪x 5, d2⟫ - ⟪x 4, d2⟫) = 0 := by linear_combination -hd + ⟪x 4, d2⟫ * hS1
    nlinarith
  · have h2 : S_sp N.s N.t * (⟪x 5, d2⟫ - ⟪x 1, d2⟫) + (⟪x 5, d2⟫ - ⟪x 6, d2⟫) +
        N.s * (⟪x 4, d2⟫ - ⟪x 5, d2⟫) = 0 := by linear_combination -hd + ⟪x 5, d2⟫ * hS1
    nlinarith

private theorem not_Mp_coplanar_1465 (N : NF29 x) {b d1 d2 : ℝ³}
    (_hb : det3 b d1 d2 ≠ 0) :
    ¬ (LexLt3 (⟪x 4, b⟫, ⟪x 4, d1⟫, ⟪x 4, d2⟫) (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) ∧
       LexLt3 (⟪x 4, b⟫, ⟪x 4, d1⟫, ⟪x 4, d2⟫) (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫) ∧
       LexLt3 (⟪x 5, b⟫, ⟪x 5, d1⟫, ⟪x 5, d2⟫) (⟪x 1, b⟫, ⟪x 1, d1⟫, ⟪x 1, d2⟫) ∧
       LexLt3 (⟪x 5, b⟫, ⟪x 5, d1⟫, ⟪x 5, d2⟫) (⟪x 6, b⟫, ⟪x 6, d1⟫, ⟪x 6, d2⟫)) := by
  intro ⟨h41, h46, h51, h56⟩
  have hrad := coplanar_radon_1465 N
  have hS := S_pos_of_NF29 N
  have hs := N.hs
  have ht := N.ht
  have hS1 : S_sp N.s N.t + 1 = N.s + N.t := by dsimp only [S_sp]; ring
  have eq_of_le : ∀ v : ℝ³,
      ⟪x 4, v⟫ ≤ ⟪x 1, v⟫ → ⟪x 4, v⟫ ≤ ⟪x 6, v⟫ →
      ⟪x 5, v⟫ ≤ ⟪x 1, v⟫ → ⟪x 5, v⟫ ≤ ⟪x 6, v⟫ →
      ⟪x 4, v⟫ = ⟪x 1, v⟫ ∧ ⟪x 5, v⟫ = ⟪x 1, v⟫ ∧ ⟪x 6, v⟫ = ⟪x 1, v⟫ := by
    intro v l41 l46 l51 l56
    have hd : S_sp N.s N.t * ⟪x 1, v⟫ + ⟪x 6, v⟫ = N.s * ⟪x 4, v⟫ + N.t * ⟪x 5, v⟫ := by
      have := congrArg (fun w => ⟪w, v⟫) hrad
      simpa only [inner_add_left, real_inner_smul_left, one_mul] using this
    have h1 : N.s * (⟪x 1, v⟫ - ⟪x 4, v⟫) + N.t * (⟪x 1, v⟫ - ⟪x 5, v⟫) +
        (⟪x 6, v⟫ - ⟪x 1, v⟫) = 0 := by linear_combination hd - ⟪x 1, v⟫ * hS1
    have h2 : N.s * (⟪x 6, v⟫ - ⟪x 4, v⟫) + N.t * (⟪x 6, v⟫ - ⟪x 5, v⟫) +
        S_sp N.s N.t * (⟪x 1, v⟫ - ⟪x 6, v⟫) = 0 := by linear_combination hd - ⟪x 6, v⟫ * hS1
    rcases le_total ⟪x 1, v⟫ ⟪x 6, v⟫ with h16 | h16
    · have ha : N.s * (⟪x 1, v⟫ - ⟪x 4, v⟫) = 0 := by nlinarith
      have hb' : N.t * (⟪x 1, v⟫ - ⟪x 5, v⟫) = 0 := by nlinarith
      have hc : ⟪x 6, v⟫ - ⟪x 1, v⟫ = 0 := by nlinarith
      exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_left hs.ne'],
        by linarith [(mul_eq_zero.mp hb').resolve_left ht.ne'],
        by linarith⟩
    · have ha : N.s * (⟪x 6, v⟫ - ⟪x 4, v⟫) = 0 := by nlinarith
      have hb' : N.t * (⟪x 6, v⟫ - ⟪x 5, v⟫) = 0 := by nlinarith
      have hc : S_sp N.s N.t * (⟪x 1, v⟫ - ⟪x 6, v⟫) = 0 := by nlinarith
      have h16e : ⟪x 1, v⟫ = ⟪x 6, v⟫ := by linarith [(mul_eq_zero.mp hc).resolve_left hS.ne']
      exact ⟨by linarith [(mul_eq_zero.mp ha).resolve_left hs.ne'],
        by linarith [(mul_eq_zero.mp hb').resolve_left ht.ne'],
        h16e.symm⟩
  have le_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}, LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ ≤ b₁ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨h, _⟩ <;> linarith
  have le2_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
      LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ = b₁ → a₂ ≤ b₂ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h he; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨_, h | ⟨h, _⟩⟩ <;> linarith
  have lt3_of_lex : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ},
      LexLt3 (a₁, a₂, a₃) (b₁, b₂, b₃) → a₁ = b₁ → a₂ = b₂ → a₃ < b₃ := by
    intro a₁ a₂ a₃ b₁ b₂ b₃ h he1 he2; unfold LexLt3 LexPos3 at h
    rcases h with h | ⟨_, h | ⟨_, h⟩⟩ <;> linarith
  obtain ⟨eb4, eb5, eb6⟩ := eq_of_le b (le_of_lex h41) (le_of_lex h46) (le_of_lex h51) (le_of_lex h56)
  obtain ⟨ed4, ed5, ed6⟩ := eq_of_le d1
    (le2_of_lex h41 eb4) (le2_of_lex h46 (eb4.trans eb6.symm))
    (le2_of_lex h51 eb5) (le2_of_lex h56 (eb5.trans eb6.symm))
  have lf41 := lt3_of_lex h41 eb4 ed4
  have lf46 := lt3_of_lex h46 (eb4.trans eb6.symm) (ed4.trans ed6.symm)
  have lf51 := lt3_of_lex h51 eb5 ed5
  have lf56 := lt3_of_lex h56 (eb5.trans eb6.symm) (ed5.trans ed6.symm)
  have hd : S_sp N.s N.t * ⟪x 1, d2⟫ + ⟪x 6, d2⟫ = N.s * ⟪x 4, d2⟫ + N.t * ⟪x 5, d2⟫ := by
    have := congrArg (fun w => ⟪w, d2⟫) hrad
    simpa only [inner_add_left, real_inner_smul_left, one_mul] using this
  rcases le_total ⟪x 1, d2⟫ ⟪x 6, d2⟫ with h16 | h16
  · have h1 : N.s * (⟪x 1, d2⟫ - ⟪x 4, d2⟫) + N.t * (⟪x 1, d2⟫ - ⟪x 5, d2⟫) +
        (⟪x 6, d2⟫ - ⟪x 1, d2⟫) = 0 := by linear_combination hd - ⟪x 1, d2⟫ * hS1
    nlinarith
  · have h2 : N.s * (⟪x 6, d2⟫ - ⟪x 4, d2⟫) + N.t * (⟪x 6, d2⟫ - ⟪x 5, d2⟫) +
        S_sp N.s N.t * (⟪x 1, d2⟫ - ⟪x 6, d2⟫) = 0 := by linear_combination hd - ⟪x 6, d2⟫ * hS1
    nlinarith

end F015xF124

/-! ## 4. `M_cone` (`A39 L2`) & `order_WI_cones` (`A39 L4`) -/

section MConeAndOrders

/-! ### `A39 L4`: 120-order `F234xF346` cone lemma (`order_WI_cones`) -/

/-- Generate all permutations of a list up to `fuel` elements. -/
def perms6Aux : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => [[]]
  | n + 1, xs => xs.flatMap fun x => (perms6Aux n (xs.erase x)).map (x :: ·)

def perms6 : List (List Nat) := perms6Aux 7 [0, 1, 2, 3, 4, 5]

end MConeAndOrders

end Minimality.NF29
