module
public import Minimality.A70
public import Minimality.R16Lex
public import Minimality.ChainTails3
public import Minimality.A71


@[expose] public section

set_option autoImplicit false

/-!
# A72: the wall split keys K6 and K5 in general row form (Astra A72 sec. 2b-2e)

Frame `x1 = 0`, `A = x0 - x1`, `B = x2 - x1`, `C = x6 - x1`, `dd = det3 A B C`.
View: `R = -xs A + y B + f C` (`xs, y, f > 0`) on facet 046 (`n4(R) = 0`), then the tilt `-A`
(lex `(R, -A, 0)`), so facet 4 is strictly down.  Base edge `6-1`, determinant rows
`dd * det3 e (x1 - x6) R`.
* K6: rim `1-2-3-4-6`, corner `2`, up facets `5, 7, 8`, down `0,1,2,3,4,6`.
* K5: rim `1-2-5-3-4-6`, corner `5`, up facets `5, 6, 7, 8`, down `0,1,2,3,4`.
-/

namespace Minimality.A72

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.T24.HC
  Minimality.T24.Kenobi Minimality.LexCell Minimality.H24K.SAT Minimality.B17 Minimality.Res236K
open Minimality.TailK2Close Minimality.CoverOB1 Minimality.FootView126 Minimality.T24.TailCerts
  Minimality.T24.Corner Minimality.Frame Minimality.FootView012 Minimality.A635 Minimality.T24.ViewGen
open Minimality.A65 Minimality.A66 Minimality.A70

variable {x : Fin 7 → ℝ³}

def rimK6 : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]
def patK6 : Fin 9 → Bool := fun t => decide (t = 5 ∨ t = 7 ∨ t = 8)

theorem rimK6_inj : Function.Injective rimK6 := by decide
theorem rimK6_pat : S0xCycOK s0x_S24 rimK6 patK6 := by unfold S0xCycOK; decide

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem rowsK6 : ∀ i j : ZMod 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 1 →
    (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) := by
  decide

theorem rowsK5 : ∀ i j : ZMod 6, i ≠ 5 → (j = i ∨ j = i + 1) → j ≠ 2 →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨ (i = 4 ∧ j = 5) := by decide

/-- Automatic determinant rise of the edge `12` against the base `61` (times `dd`). -/
theorem auto_det12 (F : S0xFac 9 s0x_S24 x) {xs y f : ℝ} (hx : 0 < xs) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1)) :
    0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 2 - x 1) (x 1 - x 6) R := by
  have hdd0 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 (det3_e026_ne F)
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hRc : R = (-xs) • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1) := by rw [hR]
  have E61 : x 1 - x 6 = (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  rw [det3_cc hB E61 hRc]
  nlinarith [mul_pos hx hdd0]

/-- Facet `4` strictly down along the tilt `-A`. -/
theorem n4_tiltA (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
  rw [F.inner_sub, F.zero 4 0 (by decide)]
  nlinarith [F.neg 4 1 (by decide)]

/-- Common facet table: up/down signs at `R` from the automatic four and the non-automatic rows. -/
theorem facs (F : S0xFac 9 s0x_S24 x) (pat : Fin 9 → Bool) (R : ℝ³)
    (hp0 : pat 0 = false) (hp1 : pat 1 = false) (hp2 : pat 2 = false) (hp3 : pat 3 = false)
    (hp4 : pat 4 = false) (hp5 : pat 5 = true) (hp7 : pat 7 = true) (hp8 : pat 8 = true)
    (n0 : ⟪F.N 0, R⟫ < 0) (n1 : ⟪F.N 1, R⟫ < 0) (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0)
    (n4 : ⟪F.N 4, R⟫ = 0) (n5 : 0 < ⟪F.N 5, R⟫) (n7 : 0 < ⟪F.N 7, R⟫) (n8 : 0 < ⟪F.N 8, R⟫)
    (n6 : if pat 6 then 0 < ⟪F.N 6, R⟫ else ⟪F.N 6, R⟫ < 0) :
    ∀ t : Fin 9,
      LexPos3 (if pat t then ⟪F.N t, R⟫ else -⟪F.N t, R⟫)
        (if pat t then ⟪F.N t, -(x 0 - x 1)⟫ else -⟪F.N t, -(x 0 - x 1)⟫)
        (if pat t then ⟪F.N t, (0 : ℝ³)⟫ else -⟪F.N t, (0 : ℝ³)⟫) := by
  intro t
  have h4 := n4_tiltA F
  fin_cases t
  · exact Or.inl (by simp [hp0]; linarith)
  · exact Or.inl (by simp [hp1]; linarith)
  · exact Or.inl (by simp [hp2]; linarith)
  · exact Or.inl (by simp [hp3]; linarith)
  · exact Or.inr ⟨by simp [hp4, n4], Or.inl (by rw [inner_neg_right]; simp [hp4]; linarith)⟩
  · exact Or.inl (by simp [hp5]; linarith)
  · by_cases h : pat 6 = true
    · simp only [h, ↓reduceIte] at n6
      exact Or.inl (by show 0 < (if pat 6 then ⟪F.N 6, R⟫ else -⟪F.N 6, R⟫); simp only [h, ↓reduceIte]; linarith)
    · rw [Bool.not_eq_true] at h; simp only [h, Bool.false_eq_true, ↓reduceIte] at n6
      exact Or.inl (by show 0 < (if pat 6 then ⟪F.N 6, R⟫ else -⟪F.N 6, R⟫); simp only [h, Bool.false_eq_true, ↓reduceIte]; linarith)
  · exact Or.inl (by simp [hp7]; linarith)
  · exact Or.inl (by simp [hp8]; linarith)

/-- **K6** (Astra A72 sec. 2c).  Rim `1-2-3-4-6`, base `61`, corner `2`; view `R` on facet `046`,
then the tilt `-A`. -/
theorem splitK6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n4 : ⟪F.N 4, R⟫ = 0)
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n6 : ⟪F.N 6, R⟫ < 0) (n8 : 0 < ⟪F.N 8, R⟫)
    (g23 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 2) (x 1 - x 6) R < 0)
    (g34 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) R < 0)
    (g46 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) R < 0)
    (z1 : 0 < ⟪x 2 - x 1, R⟫) (z3 : 0 < ⟪x 3 - x 2, R⟫) (z4 : 0 < ⟪x 4 - x 2, R⟫)
    (z6 : 0 < ⟪x 6 - x 2, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  have d12 := auto_det12 F hx hR
  have hfac := facs F patK6 R (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) n0 n1 n2 n3 n4 n5 n7 n8 (by simpa [patK6] using n6)
  refine Gen.splitAny_of_lex3 F (by norm_num) rimK6 rimK6_inj patK6 rimK6_pat R (-(x 0 - x 1)) 0 hfac
    4 1 (by decide) (by decide) (-det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rowsK6 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨-1, Or.inl (by simp [rimK6, inner_sub_left] at z1 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * -1 * det3 (x 2 - x 1) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rimK6, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 3 - x 2) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rimK6, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 4 - x 3) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rimK6, inner_sub_left] at z4 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 4 - x 3) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rimK6, inner_sub_left] at z4 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 6 - x 4) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rimK6, inner_sub_left] at z6 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 6 - x 4) (x 1 - x 6) R; linarith)⟩

/-- **K5** (Astra A72 sec. 2d-2e).  Rim `1-2-5-3-4-6`, base `61`, corner `5`. -/
theorem splitK5 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hCR : CoreRestDomain x F s t) {xs y f : ℝ}
    (hx : 0 < xs) (hy : 0 < y) (hf : 0 < f) {R : ℝ³}
    (hR : R = -xs • (x 0 - x 1) + y • (x 2 - x 1) + f • (x 6 - x 1))
    (n4 : ⟪F.N 4, R⟫ = 0)
    (n2 : ⟪F.N 2, R⟫ < 0) (n3 : ⟪F.N 3, R⟫ < 0) (n6 : 0 < ⟪F.N 6, R⟫) (n8 : 0 < ⟪F.N 8, R⟫)
    (g25 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 5 - x 2) (x 1 - x 6) R)
    (g53 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 3 - x 5) (x 1 - x 6) R < 0)
    (g34 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 4 - x 3) (x 1 - x 6) R < 0)
    (g46 : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 6 - x 4) (x 1 - x 6) R < 0)
    (z1 : 0 < ⟪x 5 - x 1, R⟫) (z2 : 0 < ⟪x 5 - x 2, R⟫) (z3 : 0 < ⟪x 3 - x 5, R⟫)
    (z4 : 0 < ⟪x 4 - x 5, R⟫) (z6 : 0 < ⟪x 6 - x 5, R⟫) : Gen.SplitAny F := by
  obtain ⟨n0, n1, n5, n7⟩ := auto_facets F hx hy hf (A581.n7_tilt F (B17Bridge.w_pos hCR)) hR
  have d12 := auto_det12 F hx hR
  have hfac := facs F patU R (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) n0 n1 n2 n3 n4 n5 n7 n8 (by simpa [patU] using n6)
  refine Gen.splitAny_of_lex3 F (by norm_num) rim6 rim6_inj patU rim6_patU R (-(x 0 - x 1)) 0 hfac
    5 2 (by decide) (by decide) (-det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)) ?_
  intro i hi j hj hjc
  rcases rowsK5 i j hi hj hjc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z1 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * -1 * det3 (x 2 - x 1) (x 1 - x 6) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z2 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * -1 * det3 (x 2 - x 1) (x 1 - x 6) R; linarith)⟩
  · exact ⟨-1, Or.inl (by simp [rim6, inner_sub_left] at z2 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * -1 * det3 (x 5 - x 2) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 3 - x 5) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z3 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 4 - x 3) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z4 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 4 - x 3) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z4 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 6 - x 4) (x 1 - x 6) R; linarith)⟩
  · exact ⟨1, Or.inl (by simp [rim6, inner_sub_left] at z6 ⊢; linarith),
      Or.inl (by show 0 < -det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * 1 * det3 (x 6 - x 4) (x 1 - x 6) R; linarith)⟩

end Minimality.A72
