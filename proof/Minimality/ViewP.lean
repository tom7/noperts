module

public import Minimality.ViewA
public import Minimality.Circle012Lex
public import Minimality.Circle236Lex
public import Minimality.Circle236TieLex

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# ViewP — Orientation-corrected `Circle236Lex` / `Circle236TieLex`, exact `uViewP` facings, and `BoxL2`/`BoxR2` (`HT262`)

1. Orientation-corrected instantiations (`orientSign x := if 0 < (frameE x 1 0 2 6).det then 1 else -1`)
   for `c236:flip_f4-e+` (`isRupert_of_c236_flip_f4_mp_oriented`), `c236:tie_26+e+`, and `c012:flip_f7+e-`.
2. Exact facing identities of `uViewP x := (1 + ω₄) • (x 0 - x 1) + (1 + ω₃) • (x 2 - x 1) + (ω₃ ω₄ - 1) • (x 6 - x 1)`:
   - `⟪F.N 7, uViewP x⟫ = 0`, `⟪F.N 4, uViewP x⟫ = 0`
   - `⟪F.N 0, uViewP x⟫ = -(-F.f 0 (x 6)) * (ω₃ * ω₄ - 1)`
   - `⟪F.N 1, uViewP x⟫ = -(-F.f 1 (x 2)) * (1 + ω₃)`
   - `⟪F.N 5, uViewP x⟫ = -(-F.f 5 (x 0)) * (1 + ω₄)`
   - `⟪F.N 2, uViewP x⟫ = -(-F.f 2 (x 1)) * (ω₃ * ω₄ * ω₅ - ω₃ - ω₄ - ω₅ - 2)`
3. Exact `omega3` equivalences for `BoxL2` and `BoxR2` under `OB1 x` and `ChamR x`.
-/

namespace Minimality.ViewP

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H24K.SAT Minimality.H21 Minimality.T24 Minimality.T24.SAT
  Minimality.T24.Sym Minimality.Frame Minimality.T24.TailCerts Minimality.TailK2Close
  Minimality.FootView012 Minimality.FootView012b Minimality.CoverOB1 Minimality.T24.Corner
  Minimality.RimCell Minimality.ChainAssembly Minimality.Circle012Lex
  Minimality.Circle236Lex Minimality.Circle236TieLex

/-- Orientation sign of `frameE x 1 0 2 6`: `+1` if `det > 0`, `-1` if `det < 0`. -/
noncomputable def orientSign (x : Fin 7 → ℝ³) : ℝ :=
  if 0 < (frameE x 1 0 2 6).det then 1 else -1

theorem orientSign_ne_zero (x : Fin 7 → ℝ³) : orientSign x ≠ 0 := by
  unfold orientSign; split_ifs <;> norm_num

/-- Orientation-corrected `c236:flip_f4-e+` instantiation of `isRupert_of_lex3_unimodal`. -/
theorem isRupert_of_c236_flip_f4_mp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (orientSign x • Minimality.cross (F.N 7) (F.N 4)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (F.N 7)))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (orientSign x • Minimality.cross (F.N 7) (F.N 4)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (F.N 7)))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 4)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)⟫)
              (⟪x (r (i - 1)) - x (r i), F.N 7⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (F.N 4)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7)⟫)
              (⟪x (r (i + 1)) - x (r i), F.N 7⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (orientSign x • Minimality.cross (F.N 7) (F.N 4))
    (Minimality.cross (Minimality.cross (F.N 7) (F.N 4)) (F.N 7))
    (F.N 7)
    (smul_ne_zero (orientSign_ne_zero x) (cross_n7_n4_ne_zero F))
    hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

/-- Orientation-corrected `c236:tie_26+e+` instantiation of `isRupert_of_lex3_unimodal`. -/
theorem isRupert_of_c236_tie_26_pp_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (orientSign x • Minimality.cross (F.N 7) (x 6 - x 2)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (F.N 7)))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (orientSign x • Minimality.cross (F.N 7) (x 6 - x 2)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (F.N 7)))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (x 6 - x 2)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))⟫)
              (⟪x (r (i - 1)) - x (r i), F.N 7⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 7) (x 6 - x 2)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2))⟫)
              (⟪x (r (i + 1)) - x (r i), F.N 7⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (orientSign x • Minimality.cross (F.N 7) (x 6 - x 2))
    (Minimality.cross (F.N 7) (Minimality.cross (F.N 7) (x 6 - x 2)))
    (F.N 7)
    (smul_ne_zero (orientSign_ne_zero x) (cross_n7_x62_ne_zero F))
    hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

/-- Orientation-corrected `c012:flip_f7+e-` instantiation of `isRupert_of_lex3_unimodal`. -/
theorem isRupert_of_c012_flip_f7_pm_oriented {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (r : ZMod k → Fin 7)
    (hcyc : ∀ i j : ZMod k, j ≠ i → j ≠ i + 1 →
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (orientSign x • Minimality.cross (F.N 0) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i))
                (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) (-(F.N 0))))
    (hrest : ∀ q : Fin 7, (∀ j : ZMod k, x q ≠ x (r j)) → ∀ i : ZMod k,
      LexPos3 (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (orientSign x • Minimality.cross (F.N 0) (F.N 7)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i))
                (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)))
              (Minimality.det3 (x (r (i + 1)) - x (r i)) (x q - x (r i)) (-(F.N 0))))
    (huni : ∃ p : ZMod k, ∀ i : ZMod k, i ≠ p →
      LexPos3 (⟪x (r (i - 1)) - x (r i), orientSign x • Minimality.cross (F.N 0) (F.N 7)⟫)
              (⟪x (r (i - 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)⟫)
              (⟪x (r (i - 1)) - x (r i), -(F.N 0)⟫) ∨
      LexPos3 (⟪x (r (i + 1)) - x (r i), orientSign x • Minimality.cross (F.N 0) (F.N 7)⟫)
              (⟪x (r (i + 1)) - x (r i),
                Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0)⟫)
              (⟪x (r (i + 1)) - x (r i), -(F.N 0)⟫)) :
    IsRupert (univ.image x) := by
  refine isRupert_of_lex3_unimodal (univ.image x)
    (orientSign x • Minimality.cross (F.N 0) (F.N 7))
    (Minimality.cross (Minimality.cross (F.N 0) (F.N 7)) (F.N 0))
    (-(F.N 0))
    (smul_ne_zero (orientSign_ne_zero x) (cross_n0_n7_ne_zero F))
    hk (fun i => x (r i)) (fun i => mem_image_of_mem x (mem_univ _))
    hcyc ?_ huni
  intro y hy hy' i
  obtain ⟨q, _, rfl⟩ := mem_image.mp hy
  exact hrest q hy' i

/-! ### 2. Exact facing identities of View P in frame coordinates -/

/-- Frame-coordinate base direction of View P (`c236:flip_f4-e+`):
`(1 + ω₄) E₀ + (1 + ω₃) E₁ + (ω₃ ω₄ - 1) E₂`. -/
noncomputable def uViewP (x : Fin 7 → ℝ³) : ℝ³ :=
  (1 + omega4 x) • (x 0 - x 1) + (1 + omega3 x) • (x 2 - x 1) +
    (omega3 x * omega4 x - 1) • (x 6 - x 1)

private theorem f_expand {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (i : Fin 7) :
    F.f t (x i) - F.f t (x 1) =
      Yf x i 0 * (F.f t (x 0) - F.f t (x 1)) +
      Yf x i 1 * (F.f t (x 2) - F.f t (x 1)) +
      Yf x i 2 * (F.f t (x 6) - F.f t (x 1)) := by
  have hE := frameE_det_ne_of_fac F
  have hi := frame_eq x 1 0 2 6 hE i
  have hx : x i - x 1 =
      Yf x i 0 • (x 0 - x 1) + Yf x i 1 • (x 2 - x 1) + Yf x i 2 • (x 6 - x 1) := by
    have h1 := congrArg (· - x 1) hi
    simp only [add_sub_cancel_left] at h1
    rw [h1]
    ext k
    simp [emb, frameE, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Yf]
    ring
  rw [← F.inner_sub t i 1, hx, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub t 0 1, F.inner_sub t 2 1, F.inner_sub t 6 1]

private theorem uP_inner {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) :
    ⟪F.N t, uViewP x⟫ =
      (1 + omega4 x) * (F.f t (x 0) - F.f t (x 1)) +
      (1 + omega3 x) * (F.f t (x 2) - F.f t (x 1)) +
      (omega3 x * omega4 x - 1) * (F.f t (x 6) - F.f t (x 1)) := by
  simp [uViewP, inner_add_right, real_inner_smul_right, F.inner_sub]

private theorem p3_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 3 0 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  rw [show Yf x 3 0 = oblX0 x 3 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X0_pos (v := 3) (by decide)

private theorem f5_pos {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : 0 < Yf x 5 2 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  rw [show Yf x 5 2 = oblX6 x 5 by simp [Yf, hob]]
  exact (Minimality.T24.M4.type24OfFac F).X6_pos (v := 5) (by decide)

private theorem omega3_mul_p {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega3 x * Yf x 3 0 = Yf x 3 1 + Yf x 3 2 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 3
  have hp := (p3_pos F).ne'
  have ho3 : omega3 x = (Yf x 3 1 + Yf x 3 2 - 1) / Yf x 3 0 := by simp [omega3, Yf, hob]
  rw [ho3]; field_simp

private theorem omega5_mul_f {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    omega5 x * Yf x 5 2 = Yf x 5 0 + Yf x 5 1 - 1 := by
  have hE := frameE_det_ne_of_fac F
  have hob := frameY_eq_obl hE 5
  have hf := (f5_pos F).ne'
  have ho5 : omega5 x = (Yf x 5 0 + Yf x 5 1 - 1) / Yf x 5 2 := by simp [omega5, Yf, hob]
  rw [ho5]; field_simp

private theorem f7_01 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 7 (x 0) - F.f 7 (x 1) = -omega3 x * (-F.f 7 (x 1)) := by
  have h3 := f_expand F 7 3
  have h73 : F.f 7 (x 3) = 0 := F.zero 7 3 (by decide)
  have h72 : F.f 7 (x 2) = 0 := F.zero 7 2 (by decide)
  have h76 : F.f 7 (x 6) = 0 := F.zero 7 6 (by decide)
  rw [h73, h72, h76] at h3
  have hp := (p3_pos F).ne'
  have ho3 := omega3_mul_p F
  apply mul_left_cancel₀ hp
  linear_combination -h3 + (-F.f 7 (x 1)) * ho3

private theorem f4_21 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 4 (x 2) - F.f 4 (x 1) = -omega4 x * (-F.f 4 (x 1)) := by
  have h4 := f_expand F 4 4
  have h44 : F.f 4 (x 4) = 0 := F.zero 4 4 (by decide)
  have h40 : F.f 4 (x 0) = 0 := F.zero 4 0 (by decide)
  have h46 : F.f 4 (x 6) = 0 := F.zero 4 6 (by decide)
  rw [h44, h40, h46] at h4
  have hb := (ViewA.b4_pos F).ne'
  have ho4 := ViewA.omega4_mul_b F
  change omega4 x * Yf x 4 1 = Yf x 4 0 + Yf x 4 2 - 1 at ho4
  apply mul_left_cancel₀ hb
  linear_combination -h4 + (-F.f 4 (x 1)) * ho4

private theorem f2_61 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    F.f 2 (x 6) - F.f 2 (x 1) = -omega5 x * (-F.f 2 (x 1)) := by
  have h5 := f_expand F 2 5
  have h25 : F.f 2 (x 5) = 0 := F.zero 2 5 (by decide)
  have h20 : F.f 2 (x 0) = 0 := F.zero 2 0 (by decide)
  have h22 : F.f 2 (x 2) = 0 := F.zero 2 2 (by decide)
  rw [h25, h20, h22] at h5
  have hf := (f5_pos F).ne'
  have ho5 := omega5_mul_f F
  apply mul_left_cancel₀ hf
  linear_combination -h5 + (-F.f 2 (x 1)) * ho5

theorem uViewP_f7_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, uViewP x⟫ = 0 := by
  rw [uP_inner, f7_01 F, F.zero 7 2 (by decide), F.zero 7 6 (by decide)]
  ring

theorem uViewP_f4_zero {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, uViewP x⟫ = 0 := by
  rw [uP_inner, f4_21 F, F.zero 4 0 (by decide), F.zero 4 6 (by decide)]
  ring

theorem uViewP_f0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 0, uViewP x⟫ = -(-F.f 0 (x 6)) * (omega3 x * omega4 x - 1) := by
  rw [uP_inner, F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)]
  ring

theorem uViewP_f1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 1, uViewP x⟫ = -(-F.f 1 (x 2)) * (1 + omega3 x) := by
  rw [uP_inner, F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)]
  ring

theorem uViewP_f5 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 5, uViewP x⟫ = -(-F.f 5 (x 0)) * (1 + omega4 x) := by
  rw [uP_inner, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

theorem uViewP_f2 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 2, uViewP x⟫ =
      -(-F.f 2 (x 1)) * (omega3 x * omega4 x * omega5 x - omega3 x - omega4 x - omega5 x - 2) := by
  rw [uP_inner, F.zero 2 0 (by decide), F.zero 2 2 (by decide), f2_61 F]
  ring

/-! ### 3. Exact `omega3` equivalences for `BoxL2` and `BoxR2` -/

theorem n7_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 7, V012 x⟫ =
      (-F.f 7 (x 1)) * ((Gm x 0 0 - Gm x 0 1) - omega3 x * (Gm x 1 1 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 7 0 1, F.inner_sub 7 2 1, f7_01 F, F.zero 7 2 (by decide)]
  ring

theorem n4_v012_eq {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) :
    ⟪F.N 4, V012 x⟫ =
      (-F.f 4 (x 1)) * ((Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1)) := by
  rw [V012_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub 4 0 1, F.inner_sub 4 2 1, f4_21 F, F.zero 4 0 (by decide)]
  ring

theorem boxL2_iff_omega3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : CbarIn x) :
    BoxL2 x F ↔ omega3 x * (Gm x 1 1 - Gm x 0 1) < Gm x 0 0 - Gm x 0 1 := by
  obtain ⟨hA, hB, _hM22, _hmu⟩ := v012_pos_of_ob1 F hO
  have hk7 : 0 < -F.f 7 (x 1) := neg_pos.mpr (F.neg 7 1 (by decide))
  have hk4 : 0 < -F.f 4 (x 1) := neg_pos.mpr (F.neg 4 1 (by decide))
  constructor
  · intro hL2
    have hpos : 0 < ⟪F.N 7, V012 x⟫ := hL2.2
    rw [n7_v012_eq F] at hpos
    have hdiff := pos_of_mul_pos_right hpos hk7.le
    linarith
  · intro hlt
    refine ⟨?_, ?_⟩
    · rw [n4_v012_eq F]
      have ho3_pos : 0 < omega3 x := hC.1
      have ho4_pos : 0 < omega4 x := hC.2.1
      have ho5_pos : 0 < omega5 x := hC.2.2.1
      have hDelta : 0 ≤ Delta24 x := hC.2.2.2
      have h34 : 1 < omega3 x * omega4 x := by
        dsimp only [Delta24] at hDelta
        nlinarith [mul_pos ho3_pos ho4_pos]
      have hAB : (Gm x 1 1 - Gm x 0 1) - omega4 x * (Gm x 0 0 - Gm x 0 1) ≤ 0 := by
        nlinarith [mul_pos ho4_pos hB]
      exact mul_nonpos_of_nonneg_of_nonpos hk4.le hAB
    · rw [n7_v012_eq F]
      exact mul_pos hk7 (by linarith)

private theorem yf_pi24_swap {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (u v : Fin 7) (huv : (x ∘ pi24) u = x v) :
    Yf (x ∘ pi24) u 0 = Yf x v 0 ∧ Yf (x ∘ pi24) u 1 = Yf x v 2 ∧
      Yf (x ∘ pi24) u 2 = Yf x v 1 := by
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have hu' := frame_eq (x ∘ pi24) 1 0 2 6 hE' u
  have hv := frame_eq x 1 0 2 6 hE v
  have hemb : emb (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) = emb (frameE x 1 0 2 6) (Yf x v) := by
    have h1x : (x ∘ pi24) 1 = x 1 := rfl
    rw [huv, h1x] at hu'
    exact add_left_cancel (hu'.symm.trans hv)
  have hmul : Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) =
      Matrix.mulVec (frameE x 1 0 2 6) (Yf x v) := congrArg WithLp.ofLp hemb
  let z : Fin 3 → ℝ := ![Yf (x ∘ pi24) u 0, Yf (x ∘ pi24) u 2, Yf (x ∘ pi24) u 1]
  have hz : Matrix.mulVec (frameE x 1 0 2 6) z =
      Matrix.mulVec (frameE (x ∘ pi24) 1 0 2 6) (Yf (x ∘ pi24) u) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, frameE, Matrix.of_apply,
      Function.comp_apply, pi24, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have hzu : z = Yf x v := by
    have hu : IsUnit (frameE x 1 0 2 6).det := isUnit_iff_ne_zero.2 hE
    have hinv := congrArg (Matrix.mulVec (frameE x 1 0 2 6)⁻¹) (hz.trans hmul)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec] using hinv
  exact ⟨congrFun hzu 0, congrFun hzu 2, congrFun hzu 1⟩

theorem boxR2_iff_omega3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x)
    (hO : OB1 x) (hC : CbarIn x) :
    BoxR2 x F ↔ omega3 x * (Gm x 2 2 - Gm x 0 2) < Gm x 0 0 - Gm x 0 2 := by
  have hO' : OB1 (x ∘ pi24) := (Minimality.T24.A19.ob1_comp_pi24 x).2 hO
  obtain ⟨_hA', hB', _hM22', _hmu'⟩ := v012_pos_of_ob1 (sym24 F) hO'
  have hE := frameE_det_ne_of_fac F
  have hE' := frameE_det_ne_of_fac (sym24 F)
  have h3 := yf_pi24_swap F 3 3 rfl
  have h4 := yf_pi24_swap F 4 5 rfl
  have ho3 : omega3 (x ∘ pi24) = omega3 x := by
    have hp := frameY_eq_obl hE 3
    have hp' := frameY_eq_obl hE' 3
    have e0 : oblX0 (x ∘ pi24) 3 = oblX0 x 3 := by
      have := h3.1; simp only [Yf, hp, hp'] at this; exact this
    have e1 : oblX2 (x ∘ pi24) 3 = oblX6 x 3 := by
      have := h3.2.1; simp only [Yf, hp, hp'] at this; exact this
    have e2 : oblX6 (x ∘ pi24) 3 = oblX2 x 3 := by
      have := h3.2.2; simp only [Yf, hp, hp'] at this; exact this
    simp only [omega3, e0, e1, e2]; ring
  have ho4 : omega4 (x ∘ pi24) = omega5 x := by
    have hb' := frameY_eq_obl hE' 4
    have hf := frameY_eq_obl hE 5
    have e0 : oblX0 (x ∘ pi24) 4 = oblX0 x 5 := by
      have := h4.1; simp only [Yf, hb', hf] at this; exact this
    have e1 : oblX2 (x ∘ pi24) 4 = oblX6 x 5 := by
      have := h4.2.1; simp only [Yf, hb', hf] at this; exact this
    have e2 : oblX6 (x ∘ pi24) 4 = oblX2 x 5 := by
      have := h4.2.2; simp only [Yf, hb', hf] at this; exact this
    simp only [omega4, omega5, e0, e1, e2]
  have hg00 : Gm (x ∘ pi24) 0 0 = Gm x 0 0 := rfl
  have hg11 : Gm (x ∘ pi24) 1 1 = Gm x 2 2 := rfl
  have hg01 : Gm (x ∘ pi24) 0 1 = Gm x 0 2 := rfl
  have hk7 : 0 < -(sym24 F).f 7 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 7 1 (by decide))
  have hk4 : 0 < -(sym24 F).f 4 ((x ∘ pi24) 1) := neg_pos.mpr ((sym24 F).neg 4 1 (by decide))
  constructor
  · intro hR2
    have hpos : 0 < ⟪(sym24 F).N 7, V012 (x ∘ pi24)⟫ := hR2.2
    rw [n7_v012_eq (sym24 F), ho3, hg00, hg11, hg01] at hpos
    have hdiff := pos_of_mul_pos_right hpos hk7.le
    linarith
  · intro hlt
    refine ⟨?_, ?_⟩
    · rw [n4_v012_eq (sym24 F), ho4, hg00, hg11, hg01]
      have ho3_pos : 0 < omega3 x := hC.1
      have ho4_pos : 0 < omega4 x := hC.2.1
      have ho5_pos : 0 < omega5 x := hC.2.2.1
      have hDelta : 0 ≤ Delta24 x := hC.2.2.2
      have h35 : 1 < omega3 x * omega5 x := by
        dsimp only [Delta24] at hDelta
        nlinarith [mul_pos ho3_pos ho5_pos]
      have hB'' : 0 < Gm x 0 0 - Gm x 0 2 := by simpa [hg00, hg01] using hB'
      have hAB : (Gm x 2 2 - Gm x 0 2) - omega5 x * (Gm x 0 0 - Gm x 0 2) ≤ 0 := by
        nlinarith [mul_pos ho5_pos hB'']
      exact mul_nonpos_of_nonneg_of_nonpos hk4.le hAB
    · rw [n7_v012_eq (sym24 F), ho3, hg00, hg11, hg01]
      exact mul_pos hk7 (by linarith)

end Minimality.ViewP
