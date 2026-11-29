module

public import Minimality.Type24OffOB1All10

/-!
# Type 24 off-`OB1`: identities of the corner piece `R25bb` behind the zero letters of `OffsA` / `OffsB` (job OFFBB)

nopert229 notes/RESMAP-OFFOB1.md section OFFBB.

`R25bb` (`Type24OffOB1All4.lean`, `J64GL3`) is the double right-angle double tie: `x 6 - x 4` and `x 2 - x 5` are
both normal to the plane of `0 3 4 5` (`offv_bb_par`), with right angles `0 4 3` and `0 5 3`.  So the four facets
`025 046 235 346` are vertical (they contain a vertical edge or are spanned by a quad edge and the normal), and
`046 ⊥ 346`, `025 ⊥ 235`.

The classes `OffsA` / `OffsB` (`Type24OffOB1All9.lean`) carry equality letters, found on `R25bb` samples only:
`⟪N046, w1⟫ = 0` with `3 ~ 4` along `w1 = (x0 - x5) + (x2 - x6)`, and `⟪N025, w2⟫ = 0` with `3 ~ 5` along
`w2 = (x0 - x2) + (x6 - x4)`.  They are identities of the piece: `w1 = (x 0 - x 4) + r (x 6 - x 4)` lies in the
vertical plane of `046` and is normal to `x 3 - x 4` (right angle at `4`); `w2 = (x 0 - x 5) - r (x 6 - x 4)` lies in
the plane of `025` and is normal to `x 3 - x 5` (right angle at `5`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section OFFBB

/-- On the `64` tie the vertical `x 6 - x 4` is normal to every quad difference from `4` and `5`
(`x 3 - x 0 = s e4 + t e5`, `lemmaM_quad_decomp`). -/
theorem offbb_vert (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) :
    ⟪x 3 - x 4, x 6 - x 4⟫ = 0 ∧ ⟪x 3 - x 5, x 6 - x 4⟫ = 0 := by
  obtain ⟨s, t, -, -, -, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have h34 : x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) := by
    rw [show x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) by abel, hdec]; module
  have h35 : x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) := by
    rw [show x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) by abel, hdec]; module
  rw [real_inner_comm] at h4 h5
  constructor
  · rw [h34, inner_add_left, real_inner_smul_left, real_inner_smul_left, h4, h5]; ring
  · rw [h35, inner_add_left, real_inner_smul_left, real_inner_smul_left, h4, h5]; ring

/-- [PROVED] **The `OffsA` zeros are identities of `R25bb`**: `w1 = (x0 - x5) + (x2 - x6)` lies in the plane of
`046` and `3 ~ 4` along `w1`. -/
theorem offbb_offsA_zero (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0) :
    ⟪F.N 4, offsW1 x⟫ = 0 ∧ ⟪x 3, offsW1 x⟫ = ⟪x 4, offsW1 x⟫ := by
  obtain ⟨r, hr⟩ := offv_bb_par F h4 h5 hra hb he
  have v := (offbb_vert F h4 h5).1
  have ew : offsW1 x = (x 0 - x 4) + r • (x 6 - x 4) := by
    rw [← hr]; simp only [offsW1]; abel
  constructor
  · rw [ew, inner_add_right, real_inner_smul_right, F.inner_sub, F.inner_sub,
      F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide)]; ring
  · rw [← sub_eq_zero, ← inner_sub_left, ew, inner_add_right, real_inner_smul_right, v, real_inner_comm, hra]
    ring

/-- [PROVED] **The `OffsB` zeros are identities of `R25bb`**: `w2 = (x0 - x2) + (x6 - x4)` lies in the plane of
`025` and `3 ~ 5` along `w2` (`hr5`: the right angle `0 5 3`). -/
theorem offbb_offsB_zero (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hb : ⟪x 2, x 5 - x 0⟫ = ⟪x 5, x 5 - x 0⟫) (he : ⟪x 2 - x 5, x 4 - x 0⟫ = 0)
    (hr5 : ⟪x 0 - x 5, x 3 - x 5⟫ = 0) :
    ⟪F.N 2, offsW2 x⟫ = 0 ∧ ⟪x 3, offsW2 x⟫ = ⟪x 5, offsW2 x⟫ := by
  obtain ⟨r, hr⟩ := offv_bb_par F h4 h5 hra hb he
  have v := (offbb_vert F h4 h5).2
  have ew : offsW2 x = (x 0 - x 5) - r • (x 6 - x 4) := by
    rw [← hr]; simp only [offsW2]; abel
  have e25 : x 2 - x 5 = (1 + r) • (x 6 - x 4) := by
    rw [add_smul, one_smul, ← hr]; abel
  have hr1 : 1 + r ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at e25
    exact ViewGen.sub_ne_zero_of_ne F (by decide : (2 : Fin 7) ≠ 5) e25
  have n25 : ⟪F.N 2, x 2 - x 5⟫ = 0 := by
    rw [F.inner_sub, F.zero 2 2 (by decide), F.zero 2 5 (by decide), sub_zero]
  have n64 : ⟪F.N 2, x 6 - x 4⟫ = 0 := by
    rw [e25, real_inner_smul_right] at n25
    exact (mul_eq_zero.mp n25).resolve_left hr1
  constructor
  · rw [ew, inner_sub_right, real_inner_smul_right, n64, F.inner_sub, F.zero 2 0 (by decide),
      F.zero 2 5 (by decide)]; ring
  · rw [← sub_eq_zero, ← inner_sub_left, ew, inner_sub_right, real_inner_smul_right, v, real_inner_comm, hr5]
    ring

end OFFBB

end Minimality.T24.OSpec
