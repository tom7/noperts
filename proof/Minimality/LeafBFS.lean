module

public import Minimality.LeafBE25
public import Minimality.A81
public import Minimality.A48b

@[expose] public section

set_option autoImplicit false

/-!
# LeafBFS: the finite shift `R_eta = N + eta (B - A)` excludes the single failure on the large-`J` side
(Astra A139 sec. 3a)

View `R_eta = (x5 - x0) + eta (x2 - x0)`, secondary `-A = x1 - x0`, rim 125346; the rows (6) in `eta` imply
`Gen.SplitAny F` (interface `A81.shiftSplitLex`, `xs = beta + eta`, `y = e + eta`), contradicting `LH`.
-/

namespace Minimality.LeafB.FS

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24 Minimality.LexCell Minimality.B17
  Minimality.T24.ViewGen Minimality.T24.HC Minimality.TailK2Close Minimality.CoverOB1
  Minimality.FootView126 Minimality.T24.TailCerts Minimality.T24.Corner Minimality.FootView012
  Minimality.A65 Minimality.A66 Minimality.A70 Minimality.A72 Minimality.A80 Minimality.A81
  Minimality.LeafB Minimality.A48b

variable {x : Fin 7 → ℝ³}

/-- the finite-shift view `R_eta = N + eta (B - A) = (x5 - x0) + eta (x2 - x0)` -/
noncomputable def Reta (x : Fin 7 → ℝ³) (η : ℝ) : ℝ³ := (x 5 - x 0) + η • (x 2 - x 0)

theorem Reta_coord (F : S0xFac 9 s0x_S24 x) (η : ℝ) :
    Reta x η = -(1 - oblX0 x 5 + η) • (x 0 - x 1) + (oblX2 x 5 + η) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := by
  unfold Reta
  rw [show x 5 - x 0 = (x 5 - x 1) - (x 0 - x 1) by abel,
    show x 2 - x 0 = (x 2 - x 1) - (x 0 - x 1) by abel, coord_eq F 5]
  match_scalars <;> ring

theorem inner_Reta (u : ℝ³) (η : ℝ) :
    ⟪u, Reta x η⟫ = ⟪u, x 5 - x 0⟫ + η * ⟪u, x 2 - x 0⟫ := by
  unfold Reta; rw [inner_add_right, real_inner_smul_right]

/-- the ten rows (6) at `eta`, in tree terms: `N = x5 - x0`, `Z = B - A = x2 - x0`,
`beta = 1 - oblX0 x5` (`xs = beta + eta`), and `p, q, r = oblX_{0,2,6} x3`, `a, c = oblX_{0,6} x4`,
`d, e, f = oblX_{0,2,6} x5`. -/
def ShiftRows (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (η : ℝ) : Prop :=
  0 < η ∧
  0 < 1 - oblX0 x 5 + η ∧                                                        -- row 61
  0 < ⟪F.N 6, x 5 - x 0⟫ + η * ⟪F.N 6, x 2 - x 0⟫ ∧                              -- n6
  0 < ⟪F.N 8, x 5 - x 0⟫ + η * ⟪F.N 8, x 2 - x 0⟫ ∧                              -- n8
  0 < (oblX0 x 3 - oblX0 x 5) * oblX6 x 5 + (oblX6 x 3 - oblX6 x 5) * (1 - oblX0 x 5 + η) ∧   -- 53
  0 < (oblX0 x 4 - oblX0 x 3) * oblX6 x 5 + (oblX6 x 4 - oblX6 x 3) * (1 - oblX0 x 5 + η) ∧   -- 34
  -oblX0 x 4 * oblX6 x 5 + (1 - oblX6 x 4) * (1 - oblX0 x 5 + η) < 0 ∧                       -- 46
  0 < ⟪x 4 - x 6, x 5 - x 0⟫ + η * ⟪x 4 - x 6, x 2 - x 0⟫ ∧                      -- D4 + eta (x4 - C).Z
  0 < ⟪x 4 - x 1, x 5 - x 0⟫ + η * ⟪x 4 - x 1, x 2 - x 0⟫ ∧                      -- z4(N) + eta x4.Z
  0 < ⟪x 2 - x 4, x 5 - x 0⟫ + η * ⟪x 2 - x 4, x 2 - x 0⟫ ∧                      -- z2 - z4 + eta (B - x4).Z
  0 < ⟪x 5 - x 4, x 5 - x 0⟫ + η * ⟪x 5 - x 4, x 2 - x 0⟫                         -- N2 - P + eta (N - M).Z

theorem shift_split {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) {η : ℝ}
    (hr : ShiftRows x F η) : Gen.SplitAny F := by
  obtain ⟨hη, hxs, hn6, hn8, hS53, hS34, hS46, hz6, hz1, hz2, hz5⟩ := hr
  have cr := hL.cr
  have Tt := M4.type24OfFac F
  have e0 : 0 < oblX2 x 5 := Tt.X2_pos (v := 5) (by decide)
  have f0 : 0 < oblX6 x 5 := Tt.X6_pos (v := 5) (by decide)
  have hy : 0 < oblX2 x 5 + η := by linarith
  have hR : Reta x η = -(1 - oblX0 x 5 + η) • (x 0 - x 1) + (oblX2 x 5 + η) • (x 2 - x 1) +
      oblX6 x 5 • (x 6 - x 1) := Reta_coord F η
  set xs := 1 - oblX0 x 5 + η with hxsd
  have n2 : LexPos3 (-⟪F.N 2, Reta x η⟫) (-⟪F.N 2, -(x 0 - x 1)⟫) 0 := by
    refine Or.inr ⟨?_, Or.inl ?_⟩
    · rw [Reta]; simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
      rw [F.zero 2 5 (by decide), F.zero 2 2 (by decide), F.zero 2 0 (by decide)]; ring
    · rw [inner_neg_right, F.inner_sub, F.zero 2 0 (by decide)]
      linarith [F.neg 2 1 (by decide)]
  have n3 : ⟪F.N 3, Reta x η⟫ < 0 := by
    rw [Reta]; simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
    rw [F.zero 3 5 (by decide), F.zero 3 0 (by decide)]
    linarith [mul_pos hη (neg_pos.2 (F.neg 3 2 (by decide)))]
  have n4 : ⟪F.N 4, Reta x η⟫ < 0 := by
    rw [Reta]; simp only [inner_add_right, real_inner_smul_right, F.inner_sub]
    rw [F.zero 4 0 (by decide)]
    linarith [mul_pos hη (neg_pos.2 (F.neg 4 2 (by decide))), F.neg 4 5 (by decide)]
  have n6 : 0 < ⟪F.N 6, Reta x η⟫ := by rw [inner_Reta]; exact hn6
  have n8 : 0 < ⟪F.N 8, Reta x η⟫ := by rw [inner_Reta]; exact hn8
  have z6 : 0 < ⟪x 4 - x 6, Reta x η⟫ := by rw [inner_Reta]; exact hz6
  have z1 : 0 < ⟪x 4 - x 1, Reta x η⟫ := by rw [inner_Reta]; exact hz1
  have z2 : 0 < ⟪x 2 - x 4, Reta x η⟫ := by rw [inner_Reta]; exact hz2
  have z5 : 0 < ⟪x 5 - x 4, Reta x η⟫ := by rw [inner_Reta]; exact hz5
  -- determinant rises
  have hB : x 2 - x 1 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have hdd := det3_e026_ne F
  have hdd2 : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) :=
    mul_self_pos.2 hdd
  have hnA : -(x 0 - x 1) = (-1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) := by module
  have E53 : x 3 - x 5 = (oblX0 x 3 - oblX0 x 5) • (x 0 - x 1) + (oblX2 x 3 - oblX2 x 5) • (x 2 - x 1) +
      (oblX6 x 3 - oblX6 x 5) • (x 6 - x 1) := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, coord_eq F 3, coord_eq F 5]; module
  have E34 : x 4 - x 3 = (oblX0 x 4 - oblX0 x 3) • (x 0 - x 1) + (oblX2 x 4 - oblX2 x 3) • (x 2 - x 1) +
      (oblX6 x 4 - oblX6 x 3) • (x 6 - x 1) := by
    rw [show x 4 - x 3 = (x 4 - x 1) - (x 3 - x 1) by abel, coord_eq F 3, coord_eq F 4]; module
  have E46 : x 6 - x 4 = (-oblX0 x 4) • (x 0 - x 1) + (-oblX2 x 4) • (x 2 - x 1) +
      (1 - oblX6 x 4) • (x 6 - x 1) := by
    rw [show x 6 - x 4 = (x 6 - x 1) - (x 4 - x 1) by abel, coord_eq F 4]; module
  set dd := det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) with hdd'
  have ee : ∀ X : ℝ, dd * (X * dd) = X * (dd * dd) := fun X => by ring
  have g53 : 0 < dd * det3 (x 3 - x 5) (x 2 - x 1) (Reta x η) := by
    rw [det3_cc E53 hB hR, ee]
    exact mul_pos (by linarith [hS53]) hdd2
  have g46 : dd * det3 (x 6 - x 4) (x 2 - x 1) (Reta x η) < 0 := by
    rw [det3_cc E46 hB hR, ee]
    exact mul_neg_of_neg_of_pos (by linarith [hS46]) hdd2
  have g34 : LexPos3 (dd * det3 (x 4 - x 3) (x 2 - x 1) (Reta x η))
      (dd * det3 (x 4 - x 3) (x 2 - x 1) (-(x 0 - x 1))) 0 := by
    refine Or.inl ?_
    rw [det3_cc E34 hB hR, ee]
    exact mul_pos (by linarith [hS34]) hdd2
  exact shiftSplitLex F cr hxs hy f0 hR n2 n3 n4 n6 n8 g53 g34 g46 z6 z1 z2 z5

/-- **the finite shift excludes the leaf**: rows (6) at some `eta` contradict `LH`. -/
theorem shift_false {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t) {η : ℝ}
    (hr : ShiftRows x F η) : False :=
  A48b.noSplit_of_dom F hL.cr (shift_split hL hr)

theorem shift_false_ex {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (hL : LH x F s t)
    (h : ∃ η, ShiftRows x F η) : False :=
  let ⟨_, hr⟩ := h; shift_false hL hr

end Minimality.LeafB.FS
