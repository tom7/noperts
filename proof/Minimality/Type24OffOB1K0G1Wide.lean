module

public import Minimality.Type24OffOB1Res37

/-!
# Type24OffOB1K0G1Wide

K0 regime G1 widened letters: D36m / D36p with c3 < 1 (facet 0 flips: <N0, x3 - x6> = (c3 - 1) f0(x6)), D03p for t < 1, D23p with b3 < 1 (facet 1 flips, k0g1_D23p_f1), and the V61 view (a134[0,-1,-1], B-C analogue of a134_Wm) in six facet patterns P0-P5.  Rim comparisons are LexLt3 hypotheses (to be discharged as forms in A, B, C by the G1 consumer).  RISK-OFFOB1-1201 K0 G1 WIDENED LETTERS.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 R4 / G1 GAP LETTERS (2026-12-02, scratch spec; nopert229/notes/RISK-OFFOB1-1201.md, last section). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

def k0g1_D36m_c3lt_Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 6, 4]

/-- D36m with the facet-0 sign flipped: c3 < 1 (facet 0 POSITIVE at level 0); the rim is the 5-cycle 0 1 2 6 4,
and unimodality needs z1 < z0 and (z2 < z1 or z2 < z6) in the lex order of the view. -/
theorem k0g1_D36m_c3lt (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbg : 1 < vmBe x + vmGa x) (hn2 : a131nC2 x s < (1 - s) * vmGa x) (hc3 : oblX6 x 3 < 1)
    (h10 : LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 0))
    (h2 : LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 1) ∨
          LexLt3 (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) 6)) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  have hRA' : ⟪x 0 - x 4, x 3 - x 4⟫ = 0 := hRA.2.2
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  have hγ : 0 < vmGa x := vm_gamma_pos F hc hRA' hd
  have hα : 0 < vmAl x := vm_alpha_pos F hc hRA' hd
  have l60 := a133_D36m_l60 F hc hRA' hd hC
  have l04 := a133_D36m_l04 F hc hRA' hd hA
  have f2 := a133_D36m_f2 F hc hRA' hd hn2 hγ
  have f7 := a133_D36m_f7 F hc hRA' hd hbg hα
  have hp0 : 0 < ⟪F.N 0, x 3 - x 6⟫ := by
    rw [a133_D36m_g0]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hc3) (F.neg 0 6 (by decide))
  exact lexAny_of_view F a133_D36m_L (![0, 0, 0] : Fin 3 → ℝ³) k0g1_D36m_c3lt_Rim
    ({0, 2, 3, 6, 7, 8} : Finset (Fin 9)) ({1, 4, 5} : Finset (Fin 9))
    [(0, 0, SignType.pos), (2, 0, SignType.pos), (7, 1, SignType.pos)] ⟨hp0, f2, f7⟩
    [] trivial [] trivial [[(1, 0)], [(2, 1), (2, 6)], [(6, 0)], [(0, 4)]]
    ⟨h10, h2, l60, l04⟩ (by decide)


def k0g1_D36p_c3lt_Rim : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]

/-- D36p with the facet-0 sign flipped: c3 < 1; 5-rim 0 1 2 3 4, unimodal iff z0 < z1 < z2 and z3 < z2. -/
theorem k0g1_D36p_c3lt (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbg : 1 < vmBe x + vmGa x) (hn2 : a131nC2 x s < (1 - s) * vmGa x) (hc3 : oblX6 x 3 < 1)
    (hy : vmC x * vmGa x < vmBe x * vmB x)
    (h01 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 1))
    (h12 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 2))
    (h32 : LexLt3 (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) 2)) :
    Gen.LexAny F := by
  obtain ⟨l40, -, l03⟩ := a133_D36p_lex F hRA hd hy
  have hp0 : 0 < ⟪F.N 0, x 3 - x 6⟫ := by
    have e := a133_D36m_g0 F
    rw [e]
    exact mul_pos_of_neg_of_neg (sub_neg.2 hc3) (F.neg 0 6 (by decide))
  exact lexAny_of_view F a133_D36pL (![0, 0, 0] : Fin 3 → ℝ³) k0g1_D36p_c3lt_Rim
    ({0, 2, 3, 6} : Finset (Fin 9)) ({1, 4, 5, 7, 8} : Finset (Fin 9))
    [(0, 0, SignType.pos), (2, 0, SignType.pos), (7, 1, SignType.neg)]
    ⟨hp0, a133_D36p_f2 F hRA hd hn2, a133_D36p_f7 F hRA hd hbg⟩
    [] trivial [] trivial [[(4, 0)], [(0, 1)], [(1, 2)], [(3, 2)], [(0, 3)]]
    ⟨l40, h01, h12, h32, l03⟩ (by decide)

/-- D03p without t >= 1 and without the second z clause: the 5-rim 2 5 3 4 6 with z2 < z5 < z3 < z4. -/
theorem k0g1_D03p_free (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (ht0 : 0 < t)
    (ha3 : 1 < oblX0 x 3) (hz1 : vmAl x * vmA x < vmB x * vmBe x)
    (h25 : LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 2) (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 5))
    (h53 : LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 5) (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 3))
    (h34 : LexLt3 (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) 4)) :
    Gen.LexAny F := by
  obtain ⟨hA, hB, hC⟩ := vm_ABC_pos F
  obtain ⟨i2A, i2B, i3A, i3B, i5A, i5B, i6A, i6B, i6C⟩ := a133_D03p_ip F hRA hd ht0
  exact lexAny_of_view F a133_D03p_L (![0, 0, 0] : Fin 3 → ℝ³) a133_D03p_Rim
    ({0, 1, 2, 3, 4, 5} : Finset (Fin 9)) ({6, 7, 8} : Finset (Fin 9)) [(5, 0, SignType.pos)]
    (a133_D03p_f5 F ha3) [] trivial [] trivial
    [[(2, 5)], [(5, 3)], [(3, 4)], [(2, 6)], [(6, 4)]]
    ⟨h25, h53, h34, a133_D03p_c26 F hz1 i2A i2B i6A i6B, a133_D03p_c64 F hC i6A i6B i6C⟩ (by decide)

theorem k0g1_D23p_f1 (F : S0xFac 9 s0x_S24 x) (hb3 : oblX2 x 3 < 1) : ⟪F.N 1, x 2 - x 3⟫ < 0 := by
  have T := type24OfFac F
  have hrep := T.rep 3
  have h1 : x 3 - x 1 = oblX0 x 3 • (x 0 - x 1) + oblX2 x 3 • (x 2 - x 1) + oblX6 x 3 • (x 6 - x 1) := by
    rw [hrep]; abel
  have e := congrArg (fun w => ⟪F.N 1, w⟫) h1
  simp only [inner_add_right, real_inner_smul_right] at e
  rw [F.inner_sub 1 3 1, F.inner_sub 1 0 1, F.inner_sub 1 2 1, F.inner_sub 1 6 1] at e
  rw [F.zero 1 1 (by decide), F.zero 1 0 (by decide), F.zero 1 6 (by decide)] at e
  rw [F.inner_sub 1 2 3]
  have f12 : F.f 1 (x 2) < 0 := F.neg 1 2 (by decide)
  nlinarith [mul_pos (sub_pos.2 hb3) (neg_pos.2 f12)]

def k0g1_D23p_Rim : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- D23p view without t > 1 / the disjunction: 5-rim 0 1 6 3 5, z1 < z0 < z5, z6 < z1, z3 < z5, and z6 < z3. -/
theorem k0g1_D23p_free_a (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hb3 : oblX2 x 3 < 1)
    (h10 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 0))
    (h61 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 1))
    (h05 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 5))
    (h35 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 5))
    (h36 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 3)) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  exact lexAny_of_view F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) k0g1_D23p_Rim
    ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, SignType.neg), (4, 0, SignType.neg)]
    ⟨k0g1_D23p_f1 F hb3, a133_D23p_f4 F hc hRA.2.2 hd hbe⟩ [] trivial [] trivial
    [[(1, 0)], [(6, 1)], [(0, 5)], [(3, 5)], [(6, 3)]] ⟨h10, h61, h05, h35, h36⟩ (by decide)

/-- D23p view without t > 1 / the disjunction: 5-rim 0 1 6 3 5, z1 < z0 < z5, z6 < z1, z3 < z5, and z3 < z6. -/
theorem k0g1_D23p_free_b (F : S0xFac 9 s0x_S24 x) (hRA : J64RA64w x) {s t : ℝ}
    (hd : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hbe : 1 < vmBe x) (hb3 : oblX2 x 3 < 1)
    (h10 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 1) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 0))
    (h61 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 6) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 1))
    (h05 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 0) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 5))
    (h35 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 5))
    (h36 : LexLt3 (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 3) (lexZ F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) 6)) :
    Gen.LexAny F := by
  have hc : K0Ch64 x := ⟨hRA.1, hRA.2.1⟩
  exact lexAny_of_view F a133_D23p_L (![0, 0, 0] : Fin 3 → ℝ³) k0g1_D23p_Rim
    ({0, 2, 5, 6, 7} : Finset (Fin 9)) ({1, 3, 4, 8} : Finset (Fin 9))
    [(1, 0, SignType.neg), (4, 0, SignType.neg)]
    ⟨k0g1_D23p_f1 F hb3, a133_D23p_f4 F hc hRA.2.2 hd hbe⟩ [] trivial [] trivial
    [[(1, 0)], [(6, 1)], [(0, 5)], [(3, 5)], [(3, 6)]] ⟨h10, h61, h05, h35, h36⟩ (by decide)

end Minimality.T24.OSpec

open scoped RealInnerProductSpace
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4 Minimality.T24.Sym
  Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer

/-! K0 G1: the view a134[0,-1,-1] = lex(-(e_B/B + e_C/C), x4 - x0, x4 - x3).  Facet 8 = {3, 4, 6} contains x3, x4, x6, so
<N8, vBCm> = 0 exactly (k0g1_V61_f8a); its sign comes from level 1 (k0g1_V61_f8b).  The first landed version (4c63d888) assumed
0 < <N8, vBCm> and was VACUOUS (RISK-OFFOB1-1201 K0 G1 LETTERS, PART 2). -/

namespace Minimality.T24.OSpec
variable {x : Fin 7 → ℝ³}

/-- level-0 vector `-(e_B/B + e_C/C)` of the view (the `a134` family with B in place of A). -/
noncomputable def vBCm (x : Fin 7 → ℝ³) : ℝ³ := (-(1 / vmB x)) • (x 3 - x 4) + (-(1 / vmC x)) • (x 6 - x 4)
noncomputable def vBCmFr (x : Fin 7 → ℝ³) : Fin 3 → ℝ³ := ![vBCm x, 0, 0]

theorem k0g1_V61_f8a (F : S0xFac 9 s0x_S24 x) : ⟪F.N 8, vBCm x⟫ = 0 := by
  have h3 := F.inner_sub 8 3 4
  have h6 := F.inner_sub 8 6 4
  rw [F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at h3
  rw [F.zero 8 6 (by decide), F.zero 8 4 (by decide)] at h6
  simp only [vBCm, inner_add_right, real_inner_smul_right, h3, h6]
  ring

theorem k0g1_V61_f8b (F : S0xFac 9 s0x_S24 x) : 0 < ⟪F.N 8, x 4 - x 0⟫ := by
  have h := F.inner_sub 8 4 0
  rw [F.zero 8 4 (by decide)] at h
  have := F.neg 8 0 (by decide)
  rw [h]; linarith

def k0g1_V61_P0_Rim : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 5]

/-- pattern 0: facet signs -+-++---+, rim 01635, lex >>>><. -/
theorem k0g1_V61_P0 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : 0 < ⟪F.N 1, vBCm x⟫)
    (f2 : ⟪F.N 2, vBCm x⟫ < 0)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : ⟪F.N 6, vBCm x⟫ < 0)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l10 : LexLt3 (lexZ F a134L (vBCmFr x) 1) (lexZ F a134L (vBCmFr x) 0))
    (l61 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 1))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l53 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 3))
    (l50 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P0_Rim ({1, 3, 4, 8} : Finset (Fin 9)) ({0, 2, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.pos), (2, 0, SignType.neg), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.neg), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(1, 0)], [(6, 1)], [(3, 6)], [(5, 3)], [(5, 0)]]
    ⟨l10, l61, l36, l53, l50⟩ (by decide)

def k0g1_V61_P1_Rim : ZMod 6 → Fin 7 := ![0, 1, 6, 3, 5, 2]

/-- pattern 1: facet signs -++++---+, rim 016352, lex >>>>><. -/
theorem k0g1_V61_P1 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : 0 < ⟪F.N 1, vBCm x⟫)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : ⟪F.N 6, vBCm x⟫ < 0)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l10 : LexLt3 (lexZ F a134L (vBCmFr x) 1) (lexZ F a134L (vBCmFr x) 0))
    (l61 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 1))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l53 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 3))
    (l25 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 5))
    (l20 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P1_Rim ({1, 2, 3, 4, 8} : Finset (Fin 9)) ({0, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.pos), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.neg), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(1, 0)], [(6, 1)], [(3, 6)], [(5, 3)], [(2, 5)], [(2, 0)]]
    ⟨l10, l61, l36, l53, l25, l20⟩ (by decide)

def k0g1_V61_P2_Rim : ZMod 4 → Fin 7 := ![0, 6, 3, 5]

/-- pattern 2: facet signs ---++---+, rim 0635, lex >>><. -/
theorem k0g1_V61_P2 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : ⟪F.N 1, vBCm x⟫ < 0)
    (f2 : ⟪F.N 2, vBCm x⟫ < 0)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : ⟪F.N 6, vBCm x⟫ < 0)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l60 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 0))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l53 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 3))
    (l50 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P2_Rim ({3, 4, 8} : Finset (Fin 9)) ({0, 1, 2, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.neg), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.neg), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(6, 0)], [(3, 6)], [(5, 3)], [(5, 0)]]
    ⟨l60, l36, l53, l50⟩ (by decide)

def k0g1_V61_P3_Rim : ZMod 5 → Fin 7 := ![0, 1, 6, 3, 2]

/-- pattern 3: facet signs -++++-+-+, rim 01632, lex >>>><. -/
theorem k0g1_V61_P3 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : 0 < ⟪F.N 1, vBCm x⟫)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : 0 < ⟪F.N 6, vBCm x⟫)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l10 : LexLt3 (lexZ F a134L (vBCmFr x) 1) (lexZ F a134L (vBCmFr x) 0))
    (l61 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 1))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l23 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 3))
    (l20 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P3_Rim ({1, 2, 3, 4, 6, 8} : Finset (Fin 9)) ({0, 5, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.pos), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.pos), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(1, 0)], [(6, 1)], [(3, 6)], [(2, 3)], [(2, 0)]]
    ⟨l10, l61, l36, l23, l20⟩ (by decide)

def k0g1_V61_P4_Rim : ZMod 4 → Fin 7 := ![0, 2, 3, 6]

/-- pattern 4: facet signs --+++-+-+, rim 0236, lex ><<<. -/
theorem k0g1_V61_P4 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : ⟪F.N 1, vBCm x⟫ < 0)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : 0 < ⟪F.N 6, vBCm x⟫)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l20 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 0))
    (l23 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 3))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l60 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P4_Rim ({2, 3, 4, 6, 8} : Finset (Fin 9)) ({0, 1, 5, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.pos), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(2, 0)], [(2, 3)], [(3, 6)], [(6, 0)]]
    ⟨l20, l23, l36, l60⟩ (by decide)

def k0g1_V61_P5_Rim : ZMod 5 → Fin 7 := ![0, 2, 5, 3, 6]

/-- pattern 5: facet signs --+++---+, rim 02536, lex ><<<<. -/
theorem k0g1_V61_P5 (F : S0xFac 9 s0x_S24 x)
    (f0 : ⟪F.N 0, vBCm x⟫ < 0)
    (f1 : ⟪F.N 1, vBCm x⟫ < 0)
    (f2 : 0 < ⟪F.N 2, vBCm x⟫)
    (f3 : 0 < ⟪F.N 3, vBCm x⟫)
    (f4 : 0 < ⟪F.N 4, vBCm x⟫)
    (f5 : ⟪F.N 5, vBCm x⟫ < 0)
    (f6 : ⟪F.N 6, vBCm x⟫ < 0)
    (f7 : ⟪F.N 7, vBCm x⟫ < 0)
    (l20 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 0))
    (l25 : LexLt3 (lexZ F a134L (vBCmFr x) 2) (lexZ F a134L (vBCmFr x) 5))
    (l53 : LexLt3 (lexZ F a134L (vBCmFr x) 5) (lexZ F a134L (vBCmFr x) 3))
    (l36 : LexLt3 (lexZ F a134L (vBCmFr x) 3) (lexZ F a134L (vBCmFr x) 6))
    (l60 : LexLt3 (lexZ F a134L (vBCmFr x) 6) (lexZ F a134L (vBCmFr x) 0)) :
    Gen.LexAny F :=
  lexAny_of_view F a134L (vBCmFr x) k0g1_V61_P5_Rim ({2, 3, 4, 8} : Finset (Fin 9)) ({0, 1, 5, 6, 7} : Finset (Fin 9))
    [(0, 0, SignType.neg), (1, 0, SignType.neg), (2, 0, SignType.pos), (3, 0, SignType.pos), (4, 0, SignType.pos), (5, 0, SignType.neg), (6, 0, SignType.neg), (7, 0, SignType.neg), (8, 0, SignType.zero), (8, 1, SignType.pos)]
    ⟨f0, f1, f2, f3, f4, f5, f6, f7, k0g1_V61_f8a F, k0g1_V61_f8b F⟩ [] trivial [] trivial [[(2, 0)], [(2, 5)], [(5, 3)], [(3, 6)], [(6, 0)]]
    ⟨l20, l25, l53, l36, l60⟩ (by decide)

end Minimality.T24.OSpec
