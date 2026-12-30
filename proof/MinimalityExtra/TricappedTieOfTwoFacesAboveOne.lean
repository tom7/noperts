module

public import MinimalityExtra.TricappedTieOfTwoFacesAngle

/-!
# A tie of two faces, with `1 < b k j < d i`

The notation is that of `TricappedTieOfTwoFaces`. If `1 < b k j`, then `interval` in the plane of the base contradicts `angle_nonneg`. So the solid is locally Rupert.
-/

@[expose] public section

open scoped RealInnerProductSpace
open Finset MinimalityExtra Minimality.TricappedViews

namespace Minimality.TieOfTwoFaces

open Minimality.TricappedInterval

variable {x : Fin 7 → ℝ³} {d : Fin 7 → ℝ} {b : Fin 7 → Fin 7 → ℝ} {i j k p q r : Fin 7}

/-- **The faces `0kp` and `ijr` are parallel, and `1 < b k j < d i`.** -/
theorem isLocallyRupert_of_one_lt_ratio (H : Tent x d b i j k p q r) (hx : Function.Injective x) (e : b i j = d i) (e' : d k = 1) (h : b k j < d i) (h1 : 1 < b k j)
    (c2 : b i k ≤ d i) (c3 : b j k ≤ d j) : IsLocallyRupert (univ.image x) := by
  by_contra hN
  obtain ⟨A, B, C, Z, M, hZ⟩ := exists_metric H hx hN e e'
  have jk := H.jk
  have ik := H.ik
  rw [e', mul_one] at jk ik
  have b0 := H.ck.b1
  have b1 := H.ck.b0
  have c := (PathInTheBasePlane.order H hx hN e.le c2 c3).1.2
  have C0 := angle_nonneg H hx hN e e' h (by rwa [real_inner_comm]) M hZ
  set s := 1 / b k j with hs
  have sb : b k j * s = 1 := by rw [hs]; field_simp
  have s0 : 0 < s := by positivity
  have s1 : s < 1 := by rw [hs, div_lt_one b0]; exact h1
  have O := (interval H hx hN (by rw [e']; exact h1) (s := s) (by rw [e', sb]) s1.le
    (le_of_mul_le_mul_left (a := b k j) (by linear_combination d j * sb + jk.le) b0)).2.1
  have E := H.ci.inner (view x i j k (1 - s) s)
  simp only [real_inner_comm _ (view x i j k (1 - s) s)] at E
  have P := mul_nonneg H.ci.D0.le O
  clear_value s
  have m1 : ⟪x j - x 0, x i - x 0⟫ = C + Z := by rw [real_inner_comm]; exact M.ij
  have m2 : ⟪x k - x 0, x i - x 0⟫ = b k i * A + b k j * C := by rw [real_inner_comm]; exact M.ik
  have m3 : ⟪x k - x 0, x j - x 0⟫ = b k i * C + b k j * B := by rw [real_inner_comm]; exact M.jk
  rw [E] at P
  simp only [height_view, M.ii, M.ij, M.ik, M.jj, M.jk, M.kk, m1, m2, m3, e] at P
  have K : 0 < 1 - s + s * b k i := by have := mul_pos s0 b1; linarith
  have T : 0 < (b i k * b k i - d i) * A + (b i k * b k j + d i) * C := by
    have := mul_pos (sub_pos.2 ik) M.A0
    have := mul_nonneg (add_pos (mul_pos H.ci.b1 b0) H.ci.d0).le C0
    linarith
  have := mul_pos K T
  have key : 0 ≤ -((1 - s + s * b k i) * ((b i k * b k i - d i) * A + (b i k * b k j + d i) * C)) := by
    refine P.trans_eq ?_
    have hb : b k j * s - 1 = 0 := by linarith
    linear_combination (-(d i * (B - C)) - b i k * (b k i * C + b k j * B)) * hb
  linarith

end Minimality.TieOfTwoFaces

