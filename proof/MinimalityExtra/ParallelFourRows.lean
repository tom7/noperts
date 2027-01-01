module

public import MinimalityExtra.FiveRowsTip
public import MinimalityExtra.CappedOctahedron.Statements5

/-!
# Six vertices and a tip with three parallel planes: two views and four rows

`I, J, K = P 0, P 1, P 2` are a basis, `e = c₁ I + c₂ J + c₃ K` with `c₁ + c₂ + c₃ = 1`, and the tip is the origin. The points
`X = a J + (1 - a) K + tx e`, `Y = b I + (1 - b) K + ty e`, `Z = p I + (1 - p) J + tz e` lie over the sides of the triangle `I J K`, so the planes
`J K X`, `I K Y`, `I J Z` are parallel to `e`. The points are numbered `I, J, K, X, Y, Z, T` from `0` to `6`.

The two views `(r, 1 - r, -1)`, for `r = r₀` and `r = r₁`, have the outline `J`, `Z`, `I`, `T`. Together with the outlines `J`, `K`, `Y`, `I` and
`J`, `X`, `K`, `I` next to the view `e`, they give rows whose sum is a negative multiple of `(I - J) (I - J)ᵀ`.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter

namespace MinimalityExtra.TwoRowStar

open MinimalityExtra.TiePair
open MinimalityExtra.LeverPentagon (S)
open MinimalityExtra.EdgeRow (outline_of_sign)

variable {P : Fin 3 → ℝ³}

/-- The determinant of a side, as a polynomial. -/
local macro "sidecalc" : tactic => `(tactic| (simp only [cdet, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceAdd, Pi.zero_apply, zero_add]; ring))

/-- The coordinates of the seven points of a solid with three planes parallel to `(c₁, c₂, c₃)`. -/
noncomputable def parallel (a b p tx ty tz c₁ c₂ c₃ : ℝ) : Fin 7 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![tx * c₁, a + tx * c₂, 1 - a + tx * c₃], ![b + ty * c₁, ty * c₂, 1 - b + ty * c₃],
    ![p + tz * c₁, 1 - p + tz * c₂, tz * c₃], ![0, 0, 0]]

/-- **Three parallel planes: two views and four rows**, for a basis `I, J, K`. -/
theorem four_rows (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (a b p tx ty tz c₁ c₂ c₃ r₀ r₁ : ℝ) (a0 : 0 < a) (a1 : a < 1) (b0 : 0 < b)
    (b1 : b < 1) (p0 : 0 < p) (p1 : p < 1) (tx0 : 0 < tx) (ty0 : 0 < ty) (tz0 : 0 < tz) (c10 : 0 < c₁) (c20 : 0 < c₂) (c30 : 0 < c₃)
    (csum : c₁ + c₂ + c₃ = 1) (IYZ : (1 - p) * ty ≤ (1 - r₁) * tz * (1 - b)) (JXZ : p * tx ≤ r₀ * tz * (1 - a))
    (IX : (1 - p) * tx < tz * (1 - r₁ * (1 - a))) (JY : p * ty < tz * (r₀ * (1 - b) + b)) (r01 : r₀ < r₁)
    (A : ℝ³ ≃ₗ[ℝ] ℝ³) : IsLocallyRupert (univ.image fun i => A (vec P (parallel a b p tx ty tz c₁ c₂ c₃ i))) := by
  have a' : 0 < 1 - a := sub_pos.2 a1
  have b' : 0 < 1 - b := sub_pos.2 b1
  have p' : 0 < 1 - p := sub_pos.2 p1
  obtain rfl : c₃ = 1 - c₁ - c₂ := by linarith
  have cs : c₁ + c₂ + (1 - c₁ - c₂) = 1 := by ring
  have r00 : 0 < r₀ := by
    have h : 0 < r₀ * (tz * (1 - a)) := by
      have := mul_pos p0 tx0
      linarith
    exact pos_of_mul_pos_left h (mul_pos tz0 a').le
  have r11 : r₁ < 1 := by
    have h : 0 < (1 - r₁) * (tz * (1 - b)) := by
      have := mul_pos p' ty0
      linarith
    exact sub_pos.1 (pos_of_mul_pos_left h (mul_pos tz0 b').le)
  have r10 : 0 < r₁ := r00.trans r01
  have r0' : 0 < 1 - r₀ := sub_pos.2 (r01.trans r11)
  have r1' : 0 < 1 - r₁ := sub_pos.2 r11
  have mono : ∀ {k : ℝ}, 0 < k → k * r₀ < k * r₁ := fun k0 => mul_lt_mul_of_pos_left r01 k0
  set E := parallel a b p tx ty tz c₁ c₂ (1 - c₁ - c₂) with hE
  simp only [parallel] at hE
  -- the two views parallel to the plane of `I, J, K`
  have view : ∀ r δ : ℝ, 0 < r → r < 1 → Lex (r * tz * (1 - a) - p * tx) (-(δ * (tz * (1 - a)))) →
      Lex ((1 - r) * tz * (1 - b) - (1 - p) * ty) (δ * (tz * (1 - b))) → p * ty < tz * (r * (1 - b) + b) →
      (1 - p) * tx < tz * (1 - r * (1 - a)) → ∀ i : Fin 4, SideOf E ![r, 1 - r, -1] ![-δ, δ, 0] (![1, 5, 0, 6] i) (![1, 5, 0, 6] (i + 1)) := by
    intro r δ r0 r1 hX hY JY IX
    have r' : 0 < 1 - r := sub_pos.2 r1
    have JZT : 0 < p + tz * (c₁ + (1 - c₁ - c₂) * r) := add_pos p0 (mul_pos tz0 (add_pos c10 (mul_pos c30 r0)))
    have ZIT : 0 < 1 - p + tz * (c₂ + (1 - c₁ - c₂) * (1 - r)) := add_pos p' (mul_pos tz0 (add_pos c20 (mul_pos c30 r')))
    have ITX : 0 < 1 - r + tx * (c₂ + (1 - c₁ - c₂) * (1 - r)) + a * r :=
      add_pos (add_pos r' (mul_pos tx0 (add_pos c20 (mul_pos c30 r')))) (mul_pos a0 r0)
    have ITY : 0 < (1 - r) * (1 - b) + ty * (c₂ + (1 - c₁ - c₂) * (1 - r)) :=
      add_pos (mul_pos r' b') (mul_pos ty0 (add_pos c20 (mul_pos c30 r')))
    have TJX : 0 < r * (1 - a) + tx * (c₁ + (1 - c₁ - c₂) * r) := add_pos (mul_pos r0 a') (mul_pos tx0 (add_pos c10 (mul_pos c30 r0)))
    have TJY : 0 < r + ty * (c₁ + (1 - c₁ - c₂) * r) + b * (1 - r) :=
      add_pos (add_pos r0 (mul_pos ty0 (add_pos c10 (mul_pos c30 r0)))) (mul_pos b0 r')
    have JY' : 0 < tz * (r * (1 - b) + b) - p * ty := sub_pos.2 JY
    have IX' : 0 < tz * (1 - r * (1 - a)) - (1 - p) * tx := sub_pos.2 IX
    have s15 : SideOf E ![r, 1 - r, -1] ![-δ, δ, 0] 1 5 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq tz0 ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos r0 tz0) ?_; rw [hE]; sidecalc
      · refine lex_congr ?_ ?_ hX
        · rw [hE]; sidecalc
        · rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq JY' ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq JZT ?_; rw [hE]; sidecalc
    have s50 : SideOf E ![r, 1 - r, -1] ![-δ, δ, 0] 5 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq tz0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos r' tz0) ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq IX' ?_; rw [hE]; sidecalc
      · refine lex_congr ?_ ?_ hY
        · rw [hE]; sidecalc
        · rw [hE]; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq ZIT ?_; rw [hE]; sidecalc
    have s06 : SideOf E ![r, 1 - r, -1] ![-δ, δ, 0] 0 6 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq r' ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq ITX ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq ITY ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq ZIT ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
    have s61 : SideOf E ![r, 1 - r, -1] ![-δ, δ, 0] 6 1 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq r0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq TJX ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq TJY ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq JZT ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
    intro i
    fin_cases i
    exacts [s15, s50, s06, s61]
  have view1 := view r₁ 1 r10 r11 (Or.inl (by
      have := mono (mul_pos tz0 a')
      linarith))
    ((sub_nonneg.2 IYZ).lt_or_eq.imp id fun h => ⟨h.symm, by rw [one_mul]; exact mul_pos tz0 b'⟩)
    (by
      have := mono (mul_pos tz0 b')
      linarith) IX
  have view0 := view r₀ (-1) r00 (r01.trans r11)
    ((sub_nonneg.2 JXZ).lt_or_eq.imp id fun h => ⟨h.symm, by rw [neg_one_mul, neg_neg]; exact mul_pos tz0 a'⟩)
    (Or.inl (by
      have := mono (mul_pos tz0 b')
      linarith)) JY
    (by
      have := mono (mul_pos tz0 a')
      linarith)
  -- the two outlines next to the view `e`
  have sideY : ∀ i : Fin 4, SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![-1, 2, -1] (![1, 2, 4, 0] i) (![1, 2, 4, 0] (i + 1)) := by
    have s12 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![-1, 2, -1] 1 2 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · exact absurd rfl j2
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq tx0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq b0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq p0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq c10 ?_; rw [hE]; sidecalc
    have s24 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![-1, 2, -1] 2 4 := by
      intro j j1 j2
      fin_cases j
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq (mul_pos two_pos ty0) ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq b0 ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos a0 b0) ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos b0 p') ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos b0 c20) ?_; rw [hE]; sidecalc
    have s40 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![-1, 2, -1] 4 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq b' ?_; rw [hE]; sidecalc
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq (mul_pos two_pos ty0) ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos a0 b') ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos p' b') ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos c20 b') ?_; rw [hE]; sidecalc
    have s01 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![-1, 2, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq a' ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq b' ?_; rw [hE]; sidecalc
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq tz0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq c30 ?_; rw [hE]; sidecalc
    intro i
    fin_cases i
    exacts [s12, s24, s40, s01]
  have sideX : ∀ i : Fin 4, SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![2, -1, -1] (![1, 3, 2, 0] i) (![1, 3, 2, 0] (i + 1)) := by
    have s13 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![2, -1, -1] 1 3 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq a' ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq (mul_pos two_pos tx0) ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq (mul_pos b0 a') ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos p0 a') ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos c10 a') ?_; rw [hE]; sidecalc
    have s32 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![2, -1, -1] 3 2 := by
      intro j j1 j2
      fin_cases j
      · left; refine lt_of_lt_of_eq a0 ?_; rw [hE]; sidecalc
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq (mul_pos two_pos tx0) ?_; rw [hE]; sidecalc
      · exact absurd rfl j2
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq (mul_pos a0 b0) ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos a0 p0) ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq (mul_pos a0 c10) ?_; rw [hE]; sidecalc
    have s20 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![2, -1, -1] 2 0 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · exact absurd rfl j1
      · left; refine lt_of_lt_of_eq a0 ?_; rw [hE]; sidecalc
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq ty0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq p' ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq c20 ?_; rw [hE]; sidecalc
    have s01 : SideOf E ![c₁, c₂, 1 - c₁ - c₂] ![2, -1, -1] 0 1 := by
      intro j j1 j2
      fin_cases j
      · exact absurd rfl j1
      · exact absurd rfl j2
      · left; refine lt_of_lt_of_eq one_pos ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq a' ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq b' ?_; rw [hE]; sidecalc
      · right; constructor
        · rw [hE]; sidecalc
        · refine lt_of_lt_of_eq tz0 ?_; rw [hE]; sidecalc
      · left; refine lt_of_lt_of_eq c30 ?_; rw [hE]; sidecalc
    intro i
    fin_cases i
    exacts [s13, s32, s20, s01]
  have turnJZ : ∀ i : Fin 4, 0 ≤ cdet (E (![1, 5, 0, 6] i)) (E (![1, 5, 0, 6] (i + 1))) (E (![1, 5, 0, 6] (i + 2)))
      ![-p - tz * c₁, p - tz * c₂, -(tz * (1 - c₁ - c₂))] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq (mul_pos tz0 c30).le ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq (mul_pos tz0 c30).le ?_; rw [hE]; sidecalc
    · refine le_of_eq ?_; rw [hE]; sidecalc
  have turnIZ : ∀ i : Fin 4, 0 ≤ cdet (E (![1, 5, 0, 6] i)) (E (![1, 5, 0, 6] (i + 1))) (E (![1, 5, 0, 6] (i + 2)))
      ![1 - p - tz * c₁, p - 1 - tz * c₂, -(tz * (1 - c₁ - c₂))] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; rw [hE]; sidecalc
    · refine le_of_eq ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq (mul_pos tz0 c30).le ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq (mul_pos tz0 c30).le ?_; rw [hE]; sidecalc
  have turnJK : ∀ i : Fin 4, 0 ≤ cdet (E (![1, 2, 4, 0] i)) (E (![1, 2, 4, 0] (i + 1))) (E (![1, 2, 4, 0] (i + 2))) ![0, 1, -1] := by
    intro i
    fin_cases i
    · refine le_of_eq ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq ty0.le ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq ty0.le ?_; rw [hE]; sidecalc
    · refine le_of_eq ?_; rw [hE]; sidecalc
  have turnIJ : ∀ i : Fin 4, 0 ≤ cdet (E (![1, 3, 2, 0] i)) (E (![1, 3, 2, 0] (i + 1))) (E (![1, 3, 2, 0] (i + 2))) ![1, -1, 0] := by
    intro i
    fin_cases i
    · refine le_of_le_of_eq tx0.le ?_; rw [hE]; sidecalc
    · refine le_of_le_of_eq tx0.le ?_; rw [hE]; sidecalc
    · refine le_of_eq ?_; rw [hE]; sidecalc
    · refine le_of_eq ?_; rw [hE]; sidecalc
  -- the sum of the four rows
  set D := (r₁ - r₀) * p * (1 - p) with hDM
  have D0 : 0 < D := mul_pos (mul_pos (sub_pos.2 r01) p0) p'
  set s := (1 - p) * r₁ + p * r₀ with hs
  have s0 : 0 < s := add_pos (mul_pos p' r10) (mul_pos p0 r00)
  have c0 : ∃ i, ![c₁, c₂, 1 - c₁ - c₂] i ≠ 0 := ⟨0, c10.ne'⟩
  have R1 := row_of_coords (P := P) (E := E) (m := 1 - p) hD (r := ![r₁, 1 - r₁, -1]) ⟨2, by simp⟩ ![1, 5, 0, 6] (by decide)
    (by decide) view1 turnJZ p'.le
  have R2 := row_of_coords (P := P) (E := E) (m := p) hD (r := ![r₀, 1 - r₀, -1]) ⟨2, by simp⟩ ![1, 5, 0, 6] (by decide)
    (by decide) view0 turnIZ p0.le
  have R3 := row_of_coords (P := P) (E := E) (m := tz) hD c0 ![1, 2, 4, 0] (by decide) (by decide) sideY turnJK tz0.le
  have R4 := row_of_coords (P := P) (E := E) (m := tz * s) hD c0 ![1, 3, 2, 0] (by decide) (by decide) sideX turnIJ (mul_pos tz0 s0).le
  by_contra hL
  have sum : IsSumOfRows (fun i => vec P (E i)) (D • vec P ![1, -1, 0]) (-vec P ![1, -1, 0]) := by
    refine ⟨4, ![vec P ![r₁, 1 - r₁, -1], vec P ![r₀, 1 - r₀, -1], vec P ![c₁, c₂, 1 - c₁ - c₂], vec P ![c₁, c₂, 1 - c₁ - c₂]],
      ![vec P ((1 - p) • ![-p - tz * c₁, p - tz * c₂, -(tz * (1 - c₁ - c₂))]),
        vec P (p • ![1 - p - tz * c₁, p - 1 - tz * c₂, -(tz * (1 - c₁ - c₂))]), vec P (tz • ![0, 1, -1]),
        vec P ((tz * s) • ![1, -1, 0])], fun j => ?_, fun i j => ?_⟩
    · fin_cases j
      exacts [R1, R2, R3, R4]
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, vec, PiLp.neg_apply, PiLp.add_apply,
        PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, hDM, hs]
      ring
  have h := (sumsOfRowsAreNonnegative 7 (fun i => vec P (E i)) _ _ A hL).1 sum
  have nz : vec P ![1, -1, 0] ≠ 0 := vec_ne hD ⟨0, by simp⟩
  rw [map_smul, map_neg, real_inner_smul_left, inner_neg_right] at h
  have pos : 0 < ⟪A (vec P ![1, -1, 0]), A (vec P ![1, -1, 0])⟫ := real_inner_self_pos.2 (A.map_eq_zero_iff.not.2 nz)
  have := mul_pos D0 pos
  linarith

/-- The hypotheses of `four_rows` hold here. -/
example (hD : det3 (P 0) (P 1) (P 2) ≠ 0) (A : ℝ³ ≃ₗ[ℝ] ℝ³) :
    IsLocallyRupert (univ.image fun i => A (vec P (parallel (1 / 2) (1 / 2) (3 / 4) (1 / 4) (1 / 2) (3 / 4) (1 / 3) (1 / 3) (1 / 3) i))) := by
  refine four_rows hD _ _ _ _ _ _ _ _ _ (1 / 2) (2 / 3) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ A
  all_goals norm_num

end MinimalityExtra.TwoRowStar

namespace MinimalityExtra

open TiePair TwoRowStar

theorem sixTipThreeParallelPlanesTwoViewsLocally :
    SixTipThreeParallelPlanesTwoViewsLocally := by
  intro P a b p tx ty tz c₁ c₂ c₃ r₀ r₁ hP a0 a1 b0 b1 p0 p1 tx0 ty0 tz0 c10 c20 c30 csum IYZ JXZ IX JY r01 e
  have eq : ![P 0, P 1, P 2, a • P 1 + (1 - a) • P 2 + tx • e, b • P 0 + (1 - b) • P 2 + ty • e,
      p • P 0 + (1 - p) • P 1 + tz • e, 0] = fun i => vec P (parallel a b p tx ty tz c₁ c₂ c₃ i) := by
    funext i
    fin_cases i <;> simp [e, parallel, vec] <;> module
  have hD : det3 (P 0) (P 1) (P 2) ≠ 0 :=
    DistortedTriangle.det3_ne_zero_of_distinct hP (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  rw [eq]
  exact four_rows hD a b p tx ty tz c₁ c₂ c₃ r₀ r₁ a0 a1 b0 b1 p0 p1 tx0 ty0 tz0 c10 c20 c30 csum IYZ JXZ IX JY r01
    (LinearEquiv.refl ℝ ℝ³)

end MinimalityExtra
