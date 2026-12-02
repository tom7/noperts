module

public import Minimality.Type24OffOB1J0RAS1
public import Minimality.Type24OffOB1K0QDefs

/-!
# Type24OffOB1J0RAId

Exact identities on the J0 right-angle tie strata (Carbon A127 items 2, 4, exact-checked in nopert229 notes/RISK-OFFOB1-1201.md A127 CHECK): d3_v2zero_p25_nonpos (D3 at v2 = 0), d4b_one_lt_t (D4b forces t > 1). d3: hv2 makes the inner product of x2-x5 with e5 = x5-x0 vanish, so w25 = -A25 e5 in the pairing. The second right-angle equation of J64RA64w gives <x5-x4,e5> = <x6,e5> - <x0,e5> + ... which hE1 bounds by <x5-x4,e5> >= 0. Hence p25 = -A25 <x5-x4,e5> <= 0. d4b: vm_expand on facet 8 gives <x2-x4,x0-x4> > 0, and on facet 4 gives <x2-x4,x3-x4> > 0. Facet 6 vanishes on x2, x3, x5, and hd gives s f6(x4) = (s+t-1) f6(x0). With j64g_iw24 this turns hN6 into f6(x0)((s+t-1)P - (t-1)Q) = 0, where P and Q are the two positive products. Since f6(x0) < 0 and s+t-1 > 0, t <= 1 is impossible. (workflow lean-batch: sonnet:PROVED).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false


open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}


theorem j0id_w25_eq (hv2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) :
    ⟪x 5 - x 4, w25 x⟫ = -(⟪x 2 - x 5, x 0 - x 3⟫ * ⟪x 5 - x 4, x 5 - x 0⟫) := by
  have h0 : ⟪x 2 - x 5, x 5 - x 0⟫ = 0 := by rw [inner_sub_left]; linarith
  have : ⟪x 5 - x 4, w25 x⟫ = ⟪x 2 - x 5, x 0 - x 3⟫ * ⟪x 5 - x 4, x 0 - x 5⟫ := by
    rw [w25, inner_add_right, real_inner_smul_right, real_inner_smul_right, h0]; ring
  rw [this]
  have : ⟪x 5 - x 4, x 0 - x 5⟫ = -⟪x 5 - x 4, x 5 - x 0⟫ := by
    rw [← inner_neg_right]; congr 1; abel
  rw [this]; ring

theorem j0id_c_le (hRA : J64RA64w x) (hv2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫)
    (hE1 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) : 0 ≤ ⟪x 5 - x 4, x 5 - x 0⟫ := by
  have h := hRA.2.1
  rw [inner_sub_left] at h ⊢
  linarith

theorem d3_v2zero_p25_nonpos (hRA : J64RA64w x)
    (hv2 : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (hA25 : 0 < ⟪x 2 - x 5, x 0 - x 3⟫)
    (hE1 : ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) : ⟪x 5 - x 4, w25 x⟫ ≤ 0 := by
  rw [j0id_w25_eq hv2]
  have := j0id_c_le hRA hv2 hE1
  nlinarith [mul_nonneg hA25.le this]

theorem j0id_pos8 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪x 2 - x 4, x 0 - x 4⟫ := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have e := vm_expand F hc hRA.2.2 hd 8 2
  rw [F.zero 8 4 (by decide), F.zero 8 3 (by decide), F.zero 8 6 (by decide)] at e
  have h2 := F.neg 8 2 (by decide)
  have h0 := F.neg 8 0 (by decide)
  exact pr_div_pos (vm_ABC_pos F).1 (pr_pos _ _ _ h2 h0 (by linarith))

theorem j0id_pos4 (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : 0 < ⟪x 2 - x 4, x 3 - x 4⟫ := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have e := vm_expand F hc hRA.2.2 hd 4 2
  rw [F.zero 4 4 (by decide), F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e
  have h2 := F.neg 4 2 (by decide)
  have h3 := F.neg 4 3 (by decide)
  exact pr_div_pos (vm_ABC_pos F).2.1 (pr_pos _ _ _ h2 h3 (by linarith))

theorem j0id_key (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hN6 : ⟪F.N 6, w24 x⟫ = 0) :
    (s + t - 1) * ⟪x 2 - x 4, x 0 - x 4⟫ = (t - 1) * ⟪x 2 - x 4, x 3 - x 4⟫ := by
  have z2 : F.f 6 (x 2) = 0 := F.zero 6 2 (by decide)
  have z3 : F.f 6 (x 3) = 0 := F.zero 6 3 (by decide)
  have z5 : F.f 6 (x 5) = 0 := F.zero 6 5 (by decide)
  have f0 := F.neg 6 0 (by decide)
  have h1 : F.f 6 (x 3) - F.f 6 (x 0) = s * (F.f 6 (x 4) - F.f 6 (x 0)) + t * (F.f 6 (x 5) - F.f 6 (x 0)) := by
    have e := congrArg (fun w => ⟪F.N 6, w⟫) hd
    simp only [inner_add_right, real_inner_smul_right, F.inner_sub] at e
    exact e
  have hq : ⟪x 2 - x 4, x 3 - x 0⟫ = ⟪x 2 - x 4, x 3 - x 4⟫ - ⟪x 2 - x 4, x 0 - x 4⟫ := by
    rw [← inner_sub_right]; congr 1; abel
  rw [j64g_iw24, F.inner_sub, F.inner_sub, hq, z3] at hN6
  rw [z3, z5] at h1
  have key : F.f 6 (x 0) * ((s + t - 1) * ⟪x 2 - x 4, x 0 - x 4⟫ - (t - 1) * ⟪x 2 - x 4, x 3 - x 4⟫) = 0 := by
    linear_combination s * hN6 + (⟪x 2 - x 4, x 3 - x 4⟫ - ⟪x 2 - x 4, x 0 - x 4⟫) * (-h1)
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h f0.ne
  · linarith

theorem d4b_one_lt_t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hRA : J64RA64w x)
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hs : 0 < s) (ht0 : 0 < t) (hst : 1 < s + t)
    (hN6 : ⟪F.N 6, w24 x⟫ = 0) (hp : 0 < ⟪x 5 - x 4, w24 x⟫) : 1 < t := by
  have k := j0id_key F hd hN6
  have P := j0id_pos8 F hRA hd
  have Q := j0id_pos4 F hRA hd
  by_contra h; push Not at h
  nlinarith [mul_pos (by linarith : (0:ℝ) < s + t - 1) P, mul_nonneg (by linarith : (0:ℝ) ≤ 1 - t) Q.le]

end Minimality.T24.OSpec
