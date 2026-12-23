module

public import Minimality.G10Core1
public import Minimality.W7Line
public import Minimality.W7Mid
public import Minimality.W6Views

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# G10Core2: formalization of Carbon A381 (hand) -- `G1FailN4` replaced by the view `w7(min(t4, t6))`
on circle 236, the [GRAND-MIRACLE-W7] and [MIRACLE-U8-Q-GT-E].

Scratch file (module).
-/

namespace Minimality.G10Core2

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.EdgeOrient24 Minimality.G13ViewA Minimality.G13ViewA2
  Minimality.W7Circle Minimality.W7Mid Minimality.W7Line Minimality.W6Circle
  Minimality.W6Views Minimality.G10DUWire Minimality.G10Core1

open Minimality.RimBridge24

variable {x : Fin 7 → ℝ³}

/-! ### 1. `w6(0) = p * w7(t6)` and `N4 . w6(0) <= 0 <-> t4 <= t6` -/

/-! ### 2. [GRAND-MIRACLE-W7] -/

private theorem det3_rev' (p q : ℝ³) (u v : ℝ³) :
    Minimality.det3 (p - q) u v = -Minimality.det3 (q - p) u v := by
  rw [← neg_sub q p, det3_neg_left]

macro "edgeTac2 " E:term : tactic => `(tactic|
  first
  | linarith [$E]
  | (rw [det3_perm23]; linarith [$E])
  | (rw [det3_rev']; linarith [$E])
  | (rw [det3_rev', det3_perm23]; linarith [$E]))

/-! ### 3. The rim `0-5-3-6` at the lex view `(w7 t, eps (E1 - E2), -(E1 + E2))`, `eps < 0` -/

private theorem r0536_inj : Function.Injective (![0, 5, 3, 6] : ZMod 4 → Fin 7) := by decide

theorem lexdn_le (a b c : ℝ) (h : a < 0 ∨ (a = 0 ∧ b < 0)) : LexPos3 (-a) (-b) (-c) := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl (neg_pos.2 h)
  · exact Or.inr ⟨by rw [h0]; simp, Or.inl (neg_pos.2 h1)⟩

theorem lexup_le (a b c : ℝ) (h : 0 < a ∨ (a = 0 ∧ 0 < b)) : LexPos3 a b c := by
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl h
  · exact Or.inr ⟨h0, Or.inl h1⟩

private theorem v1_inner (F : S0xFac 9 s0x_S24 x) (k : Fin 9) (ε : ℝ) :
    ⟪F.N k, w7v1 x ε⟫ = ε * (F.f k (x 2) - F.f k (x 6)) := by
  rw [w7v1, real_inner_smul_right, F.inner_sub]

private theorem zt_le_of_zlw2_lt {ε t : ℝ} {i j : Fin 7} (h : zlw2 x ε t i < zlw2 x ε t j) :
    zt x t i ≤ zt x t j := by
  by_contra hc; push Not at hc
  exact absurd (zlw2_lt_of_zt_lt ε t hc) (not_lt.2 h.le)

/-- Rim bridge `0-5-3-6` at `w7(t)`, `0 < t <= min(t4, t6)`: facets `025`, `235`, `046` that are edge-on are
tilted by level 1 (`eps < 0`), `236` by level 2.  Hypotheses: `N3 > 0` and `z0 < z5` at `t`; conclusion
Rupert unless the weak pattern II (`z3 <= z5` and `z3 <= z6`). -/
theorem isRupert_rim0536_w7 (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) {ε t : ℝ} (hε : ε < 0)
    (ht0 : 0 < t) (ht4 : t ≤ t4 x) (ht6 : t ≤ t6 x) (hN3 : 0 < ⟪F.N 3, w7 x t⟫)
    (h05 : zt x t 0 < zt x t 5) (hII : ¬ (zt x t 3 ≤ zt x t 5 ∧ zt x t 3 ≤ zt x t 6)) :
    IsRupert (univ.image x) := by
  have ht2 : t ≤ t2 x := le_trans ht4 (t4_le_t2 hC)
  have ht8 : t < t8 x := lt_of_le_of_lt ht6 (t6_lt_t8 F)
  have hN8 : 0 < ⟪F.N 8, w7 x t⟫ := w7_f8_pos F ht8
  have hN1 : ⟪F.N 1, w7 x t⟫ < 0 := w7_f1_neg F ht0
  have hN2 : LexPos3 (-⟪F.N 2, w7 x t⟫) (-⟪F.N 2, w7v1 x ε⟫) (-⟪F.N 2, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · exact lexdn_gen F _ _ _ (w7_f2_neg F hC h)
    · apply lexdn_le; right
      refine ⟨by rw [h]; exact w7_f2_t2 F hC, ?_⟩
      rw [v1_inner, F.zero 2 2 (by decide)]
      have := F.neg 2 6 (by decide)
      nlinarith
  have hN6 : LexPos3 (-⟪F.N 6, w7 x t⟫) (-⟪F.N 6, w7v1 x ε⟫) (-⟪F.N 6, -(w7v2 x)⟫) := by
    rcases lt_or_eq_of_le ht6 with h | h
    · exact lexdn_gen F _ _ _ (w7_f6_neg F h)
    · apply lexdn_le; right
      refine ⟨by rw [w7_f6, h]; ring, ?_⟩
      rw [v1_inner, F.zero 6 2 (by decide)]
      have := F.neg 6 6 (by decide)
      nlinarith
  have hN4 : LexPos3 ⟪F.N 4, w7 x t⟫ ⟪F.N 4, w7v1 x ε⟫ ⟪F.N 4, -(w7v2 x)⟫ := by
    rcases lt_or_eq_of_le ht4 with h | h
    · exact lexup_gen F _ _ _ (w7_f4_pos F hC h)
    · apply lexup_le; right
      refine ⟨by rw [h]; exact w7_f4_t4 F hC, ?_⟩
      rw [v1_inner, F.zero 4 6 (by decide)]
      have := F.neg 4 2 (by decide)
      nlinarith
  refine rimAny F (w7 x t) (w7v1 x ε) (-(w7v2 x)) (w7_ne_zero F hN3) (by decide : 3 ≤ 4)
    ![0, 5, 3, 6] r0536_inj ![2, 6, 7, 1] ![3, 3, 8, 4]
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
    (orientSign x) (orientSign_ne_zero x) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · show (orientSign x) * Minimality.det3 (x 5 - x 0) (F.N 2) (F.N 3) < 0
      edgeTac2 (edge05_23 F)
    · show (orientSign x) * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0
      edgeTac2 (edge35_36 F)
    · show (orientSign x) * Minimality.det3 (x 6 - x 3) (F.N 7) (F.N 8) < 0
      edgeTac2 (edge36_78 F)
    · show (orientSign x) * Minimality.det3 (x 0 - x 6) (F.N 1) (F.N 4) < 0
      edgeTac2 (edge06_14 F)
  · intro i; fin_cases i
    · exact hN2
    · exact hN6
    · exact lexdn_n7n F ε t
    · exact lexdn_gen F _ _ _ hN1
  · intro i; fin_cases i
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN3
    · exact lexup_gen F _ _ _ hN8
    · exact hN4
  · set f : ZMod 4 → Lex (ℝ × Lex (ℝ × ℝ)) :=
      fun i => zlw2 x ε t ((![0, 5, 3, 6] : ZMod 4 → Fin 7) i) with hf
    have hinj : Function.Injective f := fun i j hij => by
      by_contra hne
      exact zlw2_ne F hε.ne t (fun h => hne (r0536_inj h)) hij
    have hn : NoTwoMaxC f := by
      apply noTwoMaxC4
      rintro (⟨a1, a2, a3, a4⟩ | ⟨b1, b2, b3, b4⟩)
      · have a2' : zlw2 x ε t 5 < zlw2 x ε t 0 := a2
        exact absurd (zlw2_lt_of_zt_lt ε t h05) (not_lt.2 a2'.le)
      · have b2' : zlw2 x ε t 3 < zlw2 x ε t 5 := b2
        have b4' : zlw2 x ε t 3 < zlw2 x ε t 6 := b4
        exact hII ⟨zt_le_of_zlw2_lt b2', zt_le_of_zlw2_lt b4'⟩
    obtain ⟨p, hp⟩ := uni_of_noTwoMax (by decide) f hinj hn
    refine ⟨p, fun i hi => ?_⟩
    rcases hp i hi with h | h
    · exact Or.inl ((LPv_iff_lt _ _ _ _ _).mpr h)
    · exact Or.inr ((LPv_iff_lt _ _ _ _ _).mpr h)

/-! ### 4. `t* = min(t4, t6)`, pattern II, and the dispatch -/

/-- `t* = min (t4, t6)`. -/
noncomputable def tstar (x : Fin 7 → ℝ³) : ℝ := min (t4 x) (t6 x)

/-- Weak pattern II at `w7(t*)` (what the lex-tilted rim actually produces; equals `PatII7` without level-0
ties `z3 = z5` or `z3 = z6`). -/
def PatII7w (x : Fin 7 → ℝ³) : Prop :=
  zt x (tstar x) 3 ≤ zt x (tstar x) 5 ∧ zt x (tstar x) 3 ≤ zt x (tstar x) 6

private theorem t6_pos (F : S0xFac 9 s0x_S24 x) (hq : 1 < Yf x 3 1) : 0 < t6 x :=
  div_pos (by linarith) (yf3_0_pos' F)

theorem tstar_pos (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hq : 1 < Yf x 3 1) : 0 < tstar x :=
  lt_min (t4_pos hC) (t6_pos F hq)

theorem tstar_le_o3 (hC : CbarIn x) : tstar x ≤ omega3 x :=
  le_trans (min_le_left _ _) (le_trans (t4_le_t2 hC) (t2_lt_o3 hC).le)

/-! ### 5. `N3 . w7(t4)` in frame coordinates (correction to A381: `N3 > 0` is NOT free for `t4 < t6`) -/

private theorem n3_t4_real {h f2 f6 a b c o3 o4 T : ℝ} (hT : T * (1 + o4) = 1 + o3)
    (ho4 : o4 * b = a + c - 1) (R4 : h = a * h + b * (f2 + h) + c * (f6 + h)) :
    (h + T * (f2 + h) + (o3 - T) * (f6 + h)) * (a + b + c - 1) =
      -f6 * (b + c + o3 * (1 - a)) := by
  linear_combination (((1 + o3) * h + o3 * f6) - (h + T * (f2 + h) + (o3 - T) * (f6 + h))) * ho4
    - (1 + o3) * R4 + b * (f2 - f6) * hT

/-- `N3 . w7(t4) * (a4 + b4 + c4 - 1) = -f3(x6) * (b4 + c4 + o3 (1 - a4))`. -/
theorem n3_w7_t4_mul (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) :
    ⟪F.N 3, w7 x (t4 x)⟫ * (Yf x 4 0 + Yf x 4 1 + Yf x 4 2 - 1) =
      -F.f 3 (x 6) * (Yf x 4 1 + Yf x 4 2 + omega3 x * (1 - Yf x 4 0)) := by
  have h4 : (0 : ℝ) < 1 + omega4 x := by linarith [hC.2.1]
  have hT : t4 x * (1 + omega4 x) = 1 + omega3 x := by unfold t4; field_simp
  have ho4 : omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 := ViewA.omega4_mul_b F
  have hv := congrArg (fun v => ⟪F.N 3, v⟫) (frame_vec F 4)
  simp only [F.inner_sub, inner_add_right, real_inner_smul_right] at hv
  rw [F.zero 3 4 (by decide), F.zero 3 0 (by decide)] at hv
  have hw : ⟪F.N 3, w7 x (t4 x)⟫ =
      (0 - F.f 3 (x 1)) + t4 x * (F.f 3 (x 2) - F.f 3 (x 1)) +
        (omega3 x - t4 x) * (F.f 3 (x 6) - F.f 3 (x 1)) := by
    simp [w7, inner_add_right, real_inner_smul_right, F.inner_sub, F.zero 3 0 (by decide)]
  rw [hw]
  have R4 : (0 - F.f 3 (x 1)) = Yf x 4 0 * (0 - F.f 3 (x 1)) +
      Yf x 4 1 * (F.f 3 (x 2) + (0 - F.f 3 (x 1))) +
      Yf x 4 2 * (F.f 3 (x 6) + (0 - F.f 3 (x 1))) := by linarith [hv]
  have key := n3_t4_real (h := 0 - F.f 3 (x 1)) (f2 := F.f 3 (x 2)) (f6 := F.f 3 (x 6)) hT ho4 R4
  linear_combination key

/-! ### 6. [MIRACLE-U8-Q-GT-E] -/

/-! ### 7. The cell theorems -/

end Minimality.G10Core2
