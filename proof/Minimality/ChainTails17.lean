module

public import Minimality.ChainTails16

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ChainTails17 — G10DU `¬S₂` discharge of `Z4LtZ3OrZ0`, `StrictBoxL1a` (`N₄`), and `Rim02534Closed` (`HT269`)

1. **`Z4LtZ3OrZ0` reduction:**
   - `v012_z3_sub_z4_eq`: from `x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)`,
     `⟪x 3 - x 4, V012 x⟫ = (1 - s - t) * ⟪x 0 - x 4, V012 x⟫ + t * ⟪x 5 - x 4, V012 x⟫`.
   - `z4_lt_z3_or_z0_of_z5_gt_z4`: discharges `Z4LtZ3OrZ0` whenever `1 < s + t`, `0 < t`, and
     `z₄ < z₅`, reducing `Z4LtZ3OrZ0` to `Z4LtZ3WhenZ5Z0LeZ4` (`z₅ ≤ z₄ → z₀ ≤ z₄ → z₄ < z₃`).
2. **`StrictBoxL1a` (`N₄`) discharge:**
   - `v2_v1_pos_smul_x20`: `v₁ = c₁ • (x 2 - x 0)` with `0 < c₁` from `S0xFac 9 s0x_S24 x` alone.
   - `v2_f4_lexPos3_of_le`: `⟪F.N 4, V012 x⟫ ≤ 0` (`BoxL1a`) already implies
     `LexPos3 (-⟪F.N 4, u₀⟫) (-⟪F.N 4, v₁⟫) (-⟪F.N 4, v₂⟫)` (even when `N₄.V012 = 0`),
     shrinking `StrictBoxL1a` to just `⟪F.N 7, V012 x⟫ < 0`.
3. **`Rim02534Closed` (`⟪F.N 6, V012 x⟫ ≤ 0`, `520/520` in C++ for both `det = ±1`):**
   - `lexPos3_x53_or_x35`: `z₅ ≠ z₃` in `LexPos3` from `S0xFac 9 s0x_S24 x` alone.
   - `g10du_not_S2_n6_neg`: assembles `isRupert_of_c012_tie_02_mm_oriented` on `![0, 2, 5, 3, 4]`
     (`det > 0`) and `![0, 4, 3, 5, 2]` (`det < 0`).
-/

namespace Minimality.ChainTails17

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex Minimality.ViewP
  Minimality.RimBridge Minimality.CircleViews2 Minimality.ChainTails14 Minimality.ChainTails15
  Minimality.ChainTails16

/-! ### 1. `Z4LtZ3OrZ0` frame identity & `z₅ > z₄` discharge -/

public theorem v012_z3_sub_z4_eq {x : Fin 7 → ℝ³} {s t : ℝ}
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 3 - x 4, V012 x⟫ =
      (1 - s - t) * ⟪x 0 - x 4, V012 x⟫ + t * ⟪x 5 - x 4, V012 x⟫ := by
  have h1 : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  have h2 : x 5 - x 4 = (x 5 - x 0) - (x 4 - x 0) := by abel
  have h04 : x 0 - x 4 = -(x 4 - x 0) := by abel
  rw [h1, hx3, h2, h04]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, inner_neg_left]
  ring

public theorem z4_lt_z3_or_z0_of_z5_gt_z4 {x : Fin 7 → ℝ³} {s t : ℝ}
    (hst : 1 < s + t) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hz54 : 0 < ⟪x 5 - x 4, V012 x⟫) :
    Z4LtZ3OrZ0 x := by
  by_cases hz40 : ⟪x 4 - x 0, V012 x⟫ < 0
  · exact Or.inr hz40
  · have h04_le : ⟪x 0 - x 4, V012 x⟫ ≤ 0 := by
      rw [show x 0 - x 4 = -(x 4 - x 0) by abel, inner_neg_left]
      linarith [not_lt.mp hz40]
    have h1 : 0 ≤ (1 - s - t) * ⟪x 0 - x 4, V012 x⟫ :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) h04_le
    have h2 : 0 < t * ⟪x 5 - x 4, V012 x⟫ := mul_pos ht hz54
    have h34 : 0 < ⟪x 3 - x 4, V012 x⟫ := by
      rw [v012_z3_sub_z4_eq hx3]; linarith
    refine Or.inl ?_
    rw [show x 4 - x 3 = -(x 3 - x 4) by abel, inner_neg_left]
    linarith

/-- Minimal remaining subcase of `Z4LtZ3OrZ0`: `z₅ ≤ z₄ ∧ z₀ ≤ z₄ → z₄ < z₃`
(`8706/8706` in C++). -/
public def Z4LtZ3WhenZ5Z0LeZ4 (x : Fin 7 → ℝ³) : Prop :=
  ⟪x 5 - x 4, V012 x⟫ ≤ 0 → ⟪x 0 - x 4, V012 x⟫ ≤ 0 → ⟪x 4 - x 3, V012 x⟫ < 0

public theorem z4LtZ3OrZ0_of_when {x : Fin 7 → ℝ³} {s t : ℝ}
    (hst : 1 < s + t) (ht : 0 < t)
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hW : Z4LtZ3WhenZ5Z0LeZ4 x) :
    Z4LtZ3OrZ0 x := by
  by_cases hz54 : 0 < ⟪x 5 - x 4, V012 x⟫
  · exact z4_lt_z3_or_z0_of_z5_gt_z4 hst ht hx3 hz54
  · by_cases hz04 : 0 < ⟪x 0 - x 4, V012 x⟫
    · refine Or.inr ?_
      rw [show x 4 - x 0 = -(x 0 - x 4) by abel, inner_neg_left]; linarith
    · exact Or.inl (hW (not_lt.mp hz54) (not_lt.mp hz04))

/-! ### 2. `StrictBoxL1a` (`N₄`) discharge via `v₁ = c₁ • (x 2 - x 0)` -/

/-- `v₁ = (F.N 0 × (x 2 - x 0)) × F.N 0` is a positive multiple of `x 2 - x 0`. -/
public theorem v2_v1_pos_smul_x20 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0) = c₁ • (x 2 - x 0) := by
  set n := F.N 0
  set d := x 2 - x 0
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 1, d⟫ = F.f 1 (x 2) := by
      dsimp [d]; rw [F.inner_sub, F.zero 1 0 (by decide), sub_zero]
    rw [h0, inner_zero_right] at h1
    linarith [F.neg 1 2 (by decide)]
  have hperp : ⟪n, d⟫ = 0 := by
    dsimp [n, d]; rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 0 (by decide), sub_self]
  have hid : Minimality.cross (Minimality.cross n d) n = ⟪n, n⟫ • d - ⟪n, d⟫ • n := by
    ext k
    simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial]
    fin_cases k <;> dsimp <;> ring
  rw [hperp, zero_smul, sub_zero] at hid
  exact ⟨⟪n, n⟫, nn24 F 0, hid⟩

/-- `⟪F.N 4, V012 x⟫ ≤ 0` (`BoxL1a`) ALREADY gives `LexPos3` for `-⟪F.N 4, ·⟫` at `(u₀, v₁, v₂)`! -/
public theorem v2_f4_lexPos3_of_le {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (hOB : OB1 x)
    (hf4 : ⟪F.N 4, V012 x⟫ ≤ 0) :
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    LexPos3 (-⟪F.N 4, u₀⟫) (-⟪F.N 4, v₁⟫) (-⟪F.N 4, v₂⟫) := by
  intro u₀ v₁ v₂
  obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
  rcases eq_or_lt_of_le hf4 with h4z | h4lt
  · obtain ⟨c₁, hc1, hv1⟩ := v2_v1_pos_smul_x20 F
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · dsimp [u₀]; rw [hu, real_inner_smul_right, h4z, mul_zero, neg_zero]
    · dsimp [v₁]; rw [hv1, real_inner_smul_right, F.inner_sub, F.zero 4 0 (by decide), sub_zero]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hc1 (F.neg 4 2 (by decide)))
  · refine Or.inl ?_
    dsimp [u₀]; rw [hu, real_inner_smul_right]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 h4lt)

/-! ### 3. `Rim02534Closed` (`⟪F.N 6, V012 x⟫ ≤ 0`) assembly on `![0, 2, 5, 3, 4]` -/

/-- `z₅ ≠ z₃` in `LexPos3` at `(u₀, v₁, v₂)` purely from `S0xFac 9 s0x_S24 x`. -/
public theorem lexPos3_x53_or_x35 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
    let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
    let v₂ := -(F.N 0)
    LexPos3 ⟪x 5 - x 3, u₀⟫ ⟪x 5 - x 3, v₁⟫ ⟪x 5 - x 3, v₂⟫ ∨
    LexPos3 ⟪x 3 - x 5, u₀⟫ ⟪x 3 - x 5, v₁⟫ ⟪x 3 - x 5, v₂⟫ := by
  intro u₀ v₁ v₂
  set d := x 5 - x 3
  have hd_ne : d ≠ 0 := by
    intro h0
    have h1 : ⟪F.N 2, d⟫ = -F.f 2 (x 3) := by
      dsimp [d]; rw [F.inner_sub, F.zero 2 5 (by decide), zero_sub]
    rw [h0, inner_zero_right] at h1
    linarith [F.neg 2 3 (by decide)]
  by_cases h0 : ⟪d, u₀⟫ = 0
  · by_cases h1 : ⟪d, v₁⟫ = 0
    · have h0' : ⟪d, Minimality.cross (F.N 0) (x 2 - x 0)⟫ = 0 := by
        dsimp [u₀] at h0; rw [real_inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (orientSign_ne_zero x)
      have hv1_ne : v₁ ≠ 0 := by
        intro hv0
        have hpos := v2_v1_x20_pos F
        rw [show Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0) = v₁ from rfl,
          hv0, inner_zero_right] at hpos
        linarith
      have h2_ne : ⟪d, v₂⟫ ≠ 0 := by
        intro h2
        have hdn0 : ⟪d, F.N 0⟫ = 0 := by
          dsimp [v₂] at h2; rw [inner_neg_right, neg_eq_zero] at h2; exact h2
        obtain ⟨l, hl⟩ := exists_smul_cross (d := d) hv1_ne h0' hdn0
        have h1' : l * ⟪v₁, v₁⟫ = 0 := by
          have := h1; rw [hl, real_inner_smul_left] at this; exact this
        have hl0 : l = 0 := (mul_eq_zero.mp h1').resolve_right (inner_self_ne_zero.mpr hv1_ne)
        rw [hl0, zero_smul] at hl
        exact hd_ne hl
      rcases lt_or_gt_of_ne h2_ne with h2lt | h2gt
      · refine Or.inr (Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩)
        · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left, h0, neg_zero]
        · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left, h1, neg_zero]
        · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left]; exact neg_pos.mpr h2lt
      · exact Or.inl (Or.inr ⟨h0, Or.inr ⟨h1, h2gt⟩⟩)
    · rcases lt_or_gt_of_ne h1 with h1lt | h1gt
      · refine Or.inr (Or.inr ⟨?_, Or.inl ?_⟩)
        · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left, h0, neg_zero]
        · rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left]; exact neg_pos.mpr h1lt
      · exact Or.inl (Or.inr ⟨h0, Or.inl h1gt⟩)
  · rcases lt_or_gt_of_ne h0 with h0lt | h0gt
    · exact Or.inr (Or.inl (by
        rw [show x 3 - x 5 = -(x 5 - x 3) by abel, show x 5 - x 3 = d from rfl, inner_neg_left]
        exact neg_pos.mpr h0lt))
    · exact Or.inl (Or.inl h0gt)

/-- Remaining 4 edge orientations of `0-2-5-3-4` (`2→5, 5→3, 3→4, 4→0`) with `orientSign x`
(`0→2` is already proved in `rim0234_edge0_orient`). -/
public def Rim02534Orient (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) : Prop :=
  orientSign x * Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0 ∧
  orientSign x * Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0 ∧
  orientSign x * Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0 ∧
  orientSign x * Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0

private theorem r02534_a_mem : ∀ i : ZMod 5,
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i) ∧
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈ s0x_S24 ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r02534_b_mem : ∀ i : ZMod 5,
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i) ∧
    (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈ s0x_S24 ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r04352_a_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈ s0x_S24 ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

private theorem r04352_b_mem : ∀ i : ZMod 5,
    (![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) i ∈ s0x_S24 ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i) ∧
    (![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) (i + 1 : ZMod 5) ∈ s0x_S24 ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i) := by
  intro i; fin_cases i <;> decide

/-- Assembles `isRupert_of_c012_tie_02_mm_oriented` on the `N₆.V012 < 0` branch (`0-2-5-3-4`),
handling both `det > 0` (`![0, 2, 5, 3, 4]`) and `det < 0` (`![0, 4, 3, 5, 2]`). -/
public theorem g10du_not_S2_n6_neg {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hOB : OB1 x) (hL1a : BoxL1a x F) (hNotS2 : NotS2_V2 x F)
    (hn6 : ⟪F.N 6, V012 x⟫ < 0) (hO : Rim02534Orient x F)
    (hz52 : 0 < ⟪x 5 - x 2, V012 x⟫) (hZ4 : Z4LtZ3OrZ0 x) :
    IsRupert (univ.image x) := by
  have hE_ne : (frameE x 1 0 2 6).det ≠ 0 := frameE_det_ne_of_fac F
  have h0 := rim0234_edge0_orient F
  obtain ⟨c, hc0, hu⟩ := v2_u0_pos_smul_V012 F hOB
  let u₀ := orientSign x • Minimality.cross (F.N 0) (x 2 - x 0)
  let v₁ := Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)
  let v₂ := -(F.N 0)
  have hu_eq : u₀ = c • V012 x := hu
  have h0_lt_2 : LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫ := by
    have h0z : ⟪x 2 - x 0, u₀⟫ = 0 := by
      rw [hu_eq, real_inner_smul_right, v012_x20_eq_zero x, mul_zero]
    exact Or.inr ⟨h0z, Or.inl (v2_v1_x20_pos F)⟩
  have h53_or := lexPos3_x53_or_x35 F
  have hf4_lex := v2_f4_lexPos3_of_le F hOB hL1a.1.1
  have h0_lex : LexPos3 (-⟪F.N 0, u₀⟫) (-⟪F.N 0, v₁⟫) (-⟪F.N 0, v₂⟫) := by
    have h0u : -⟪F.N 0, u₀⟫ = 0 := by
      rw [hu_eq, real_inner_smul_right, v012_f0_eq_zero F, mul_zero, neg_zero]
    have h0v1 : -⟪F.N 0, v₁⟫ = 0 := by
      dsimp [v₁]
      have h : ⟪F.N 0, Minimality.cross (Minimality.cross (F.N 0) (x 2 - x 0)) (F.N 0)⟫ = 0 := by
        simp only [Minimality.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
      rw [h, neg_zero]
    have h0v2 : 0 < -⟪F.N 0, v₂⟫ := by dsimp [v₂]; rw [inner_neg_right, neg_neg]; exact nn24 F 0
    exact Or.inr ⟨h0u, Or.inr ⟨h0v1, h0v2⟩⟩
  rcases lt_or_gt_of_ne hE_ne with hdet_lt | hdet_gt
  · have hos : orientSign x = -1 := by unfold orientSign; simp [not_lt.mpr hdet_lt.le]
    unfold Rim02534Orient at hO
    rw [hos] at h0 hO
    have hrim_rev : ∀ i : ZMod 5, Minimality.det3
        (x ((![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)) -
         x ((![0, 4, 3, 5, 2] : ZMod 5 → Fin 7) i))
        (F.N ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i))
        (F.N ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i)) < 0 := by
      intro i; fin_cases i
      · change Minimality.det3 (x 4 - x 0) (F.N 4) (F.N 3) < 0
        rw [show x 4 - x 0 = -(x 0 - x 4) by abel]
        have hd : Minimality.det3 (-(x 0 - x 4)) (F.N 4) (F.N 3) =
            -Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO.2.2.2]
      · change Minimality.det3 (x 3 - x 4) (F.N 8) (F.N 3) < 0
        rw [show x 3 - x 4 = -(x 4 - x 3) by abel]
        have hd : Minimality.det3 (-(x 4 - x 3)) (F.N 8) (F.N 3) =
            -Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO.2.2.1]
      · change Minimality.det3 (x 5 - x 3) (F.N 6) (F.N 3) < 0
        rw [show x 5 - x 3 = -(x 3 - x 5) by abel]
        have hd : Minimality.det3 (-(x 3 - x 5)) (F.N 6) (F.N 3) =
            -Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO.2.1]
      · change Minimality.det3 (x 2 - x 5) (F.N 6) (F.N 2) < 0
        rw [show x 2 - x 5 = -(x 5 - x 2) by abel]
        have hd : Minimality.det3 (-(x 5 - x 2)) (F.N 6) (F.N 2) =
            -Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [hO.1]
      · change Minimality.det3 (x 0 - x 2) (F.N 0) (F.N 2) < 0
        rw [show x 0 - x 2 = -(x 2 - x 0) by abel]
        have hd : Minimality.det3 (-(x 2 - x 0)) (F.N 0) (F.N 2) =
            -Minimality.det3 (x 2 - x 0) (F.N 0) (F.N 2) := by
          simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
        rw [hd]; linarith [h0]
    have hfaceA_rev : ∀ i : ZMod 5,
        LexPos3 (-⟪F.N ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i), u₀⟫)
                (-⟪F.N ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i), v₁⟫)
                (-⟪F.N ((![4, 8, 6, 6, 0] : ZMod 5 → Fin 9) i), v₂⟫) := by
      intro i; fin_cases i
      · exact hf4_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn6))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn6))
      · exact h0_lex
    have hfaceB_rev : ∀ i : ZMod 5,
        LexPos3 ⟪F.N ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i), u₀⟫
                ⟪F.N ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i), v₁⟫
                ⟪F.N ((![3, 3, 3, 2, 2] : ZMod 5 → Fin 9) i), v₂⟫ := by
      intro i; fin_cases i
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
    refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 5) ![0, 4, 3, 5, 2]
      (by decide : Function.Injective (![0, 4, 3, 5, 2] : ZMod 5 → Fin 7))
      ![4, 8, 6, 6, 0] ![3, 3, 3, 2, 2] r04352_a_mem r04352_b_mem hrim_rev hfaceA_rev hfaceB_rev ?_
    rcases h53_or with h5_gt_3 | h3_gt_5
    · refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
      · rcases hZ4 with hz43 | hz40
        · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz43)
        · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
          rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz40)
      · refine Or.inr ?_; change LexPos3 ⟪x 5 - x 3, u₀⟫ ⟪x 5 - x 3, v₁⟫ ⟪x 5 - x 3, v₂⟫; exact h5_gt_3
      · exact False.elim (hi rfl)
      · refine Or.inl (Or.inl ?_); change 0 < ⟪x 5 - x 2, u₀⟫
        rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz52
    · refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      · refine Or.inl ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
      · rcases hZ4 with hz43 | hz40
        · refine Or.inr (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz43)
        · refine Or.inl (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
          rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz40)
      · exact False.elim (hi rfl)
      · refine Or.inl ?_; change LexPos3 ⟪x 3 - x 5, u₀⟫ ⟪x 3 - x 5, v₁⟫ ⟪x 3 - x 5, v₂⟫; exact h3_gt_5
      · refine Or.inl (Or.inl ?_); change 0 < ⟪x 5 - x 2, u₀⟫
        rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz52
  · have hos : orientSign x = 1 := by unfold orientSign; simp [hdet_gt]
    unfold Rim02534Orient at hO
    rw [hos, one_mul] at h0 hO
    have hrim : ∀ i : ZMod 5, Minimality.det3
        (x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) (i + 1 : ZMod 5)) -
         x ((![0, 2, 5, 3, 4] : ZMod 5 → Fin 7) i))
        (F.N ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i))
        (F.N ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i)) < 0 := by
      intro i; fin_cases i
      · exact h0
      · change Minimality.det3 (x 5 - x 2) (F.N 6) (F.N 2) < 0; simpa using hO.1
      · change Minimality.det3 (x 3 - x 5) (F.N 6) (F.N 3) < 0; simpa using hO.2.1
      · change Minimality.det3 (x 4 - x 3) (F.N 8) (F.N 3) < 0; simpa using hO.2.2.1
      · change Minimality.det3 (x 0 - x 4) (F.N 4) (F.N 3) < 0; simpa using hO.2.2.2
    have hfaceA : ∀ i : ZMod 5,
        LexPos3 (-⟪F.N ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i), u₀⟫)
                (-⟪F.N ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i), v₁⟫)
                (-⟪F.N ((![0, 6, 6, 8, 4] : ZMod 5 → Fin 9) i), v₂⟫) := by
      intro i; fin_cases i
      · exact h0_lex
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn6))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hn6))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact neg_pos.mpr (mul_neg_of_pos_of_neg hc0 hNotS2.2))
      · exact hf4_lex
    have hfaceB : ∀ i : ZMod 5,
        LexPos3 ⟪F.N ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i), u₀⟫
                ⟪F.N ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i), v₁⟫
                ⟪F.N ((![2, 2, 3, 3, 3] : ZMod 5 → Fin 9) i), v₂⟫ := by
      intro i; fin_cases i
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 (v012_f2_pos F hOB))
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
      · exact Or.inl (by rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hNotS2.1)
    refine isRupert_of_c012_tie_02_mm_oriented F (by decide : 3 ≤ 5) ![0, 2, 5, 3, 4]
      (by decide : Function.Injective (![0, 2, 5, 3, 4] : ZMod 5 → Fin 7))
      ![0, 6, 6, 8, 4] ![2, 2, 3, 3, 3] r02534_a_mem r02534_b_mem hrim hfaceA hfaceB ?_
    rcases h53_or with h5_gt_3 | h3_gt_5
    · refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
      · refine Or.inr (Or.inl ?_); change 0 < ⟪x 5 - x 2, u₀⟫
        rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz52
      · exact False.elim (hi rfl)
      · refine Or.inl ?_; change LexPos3 ⟪x 5 - x 3, u₀⟫ ⟪x 5 - x 3, v₁⟫ ⟪x 5 - x 3, v₂⟫; exact h5_gt_3
      · rcases hZ4 with hz43 | hz40
        · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz43)
        · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
          rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz40)
    · refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      · refine Or.inr ?_; change LexPos3 ⟪x 2 - x 0, u₀⟫ ⟪x 2 - x 0, v₁⟫ ⟪x 2 - x 0, v₂⟫; exact h0_lt_2
      · refine Or.inr (Or.inl ?_); change 0 < ⟪x 5 - x 2, u₀⟫
        rw [hu_eq, real_inner_smul_right]; exact mul_pos hc0 hz52
      · refine Or.inr ?_; change LexPos3 ⟪x 3 - x 5, u₀⟫ ⟪x 3 - x 5, v₁⟫ ⟪x 3 - x 5, v₂⟫; exact h3_gt_5
      · exact False.elim (hi rfl)
      · rcases hZ4 with hz43 | hz40
        · refine Or.inl (Or.inl ?_); change 0 < ⟪x 3 - x 4, u₀⟫
          rw [show x 3 - x 4 = -(x 4 - x 3) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz43)
        · refine Or.inr (Or.inl ?_); change 0 < ⟪x 0 - x 4, u₀⟫
          rw [show x 0 - x 4 = -(x 4 - x 0) by abel, hu_eq, real_inner_smul_right, inner_neg_left]
          exact mul_pos hc0 (neg_pos.mpr hz40)

end Minimality.ChainTails17
