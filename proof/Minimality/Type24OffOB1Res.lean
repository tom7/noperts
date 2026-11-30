module

public import Minimality.Type24OffOB1
public import Minimality.Q45
public import Minimality.Q45J0Edge
public import Minimality.Q45J0Tilt
public import Minimality.Q45B2View
public import Minimality.Q45W4View

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the branch-tagged Q45 residue (job OSPEC2, nopert229 notes/OPENSPECIAL-STRATEGY.md)

`OpenSpecialW` (Type24OffOB1.lean) asks for `¬ HoleFull` on the walls `a4 = 1`, `a5 = 1` and on all of `Q45Special'`
(a union of loci of ALL dispatcher branches).  Here the Q45 dispatcher (`q45_half_cell_local`) is rerun on the whole
corner `a4, a5 ≥ 1` (no `Q45HalfPred`: each branch's sign `⟪N5, ·⟫ < 0` either holds or puts the point on a wall), with
two observations:

* the corner cells are lex cells (`q45_B1_cell_lex` .. `q45_C2_cell_lex`, via `lexAny_of_closedCell_q4`), so a hole
  point (`¬ LexAny`) never takes a cell exit;
* in a corner branch (`h6hi` / `h2hi`) the failure of the cell condition `Hlex` FORCES the three-vertex tie of that
  branch (`tieB1_of_not_hlex` ..): there the residue is codimension 2 and the S3 / S4 / S2 loci are never reached.

The result `q45_res`: off-`OB1`-free, every point of the corner has `LexAny`, `AnyFaceChord` or lies in `Q45ResW`,
the disjunction of `ResWall` (the walls only in the branches whose sign fails: `K+, s ≤ 1, a5 = 1`; `K-, t ≤ 1,
a4 = 1`; `kJ = 0` on a wall; `a4 = a5 = 1`), four codim-2 corner ties (`ResB1T` ..), the codim-2 pieces `ResBs1`,
`ResCt1`, `ResK0`, and the four face-chord branches `ResJ0a` .. `ResJ0d` with the loci S3 / S4J0 / S2J0.
`OpenSpecialR` is `OpenSpecialW` with `Q45ResW` in place of walls ∨ `Q45Special'`; it is implied by `OpenSpecialW`
(`openSpecialR_of_openSpecialW`) and still closes the hole (`open24_of_split_R`; cell form `Cell.not_hole24_of_cellCoverEmpty_R`).
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-- `kJ · Ω`, the sign that splits the dispatcher into `K+` (`< 0`), `K0` and `K-` (`> 0`). -/
noncomputable def kOm (x : Fin 7 → ℝ³) : ℝ :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1)

/-- The face-chord loci of the `J0` leaves (rim `6 4 5 2`) with the second test direction `e`. -/
def LociJ0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 : Prop) : Prop :=
  F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusJ0 F ∨ S2

/-- Walls, only where the branch sign fails. -/
def ResWall (x : Fin 7 → ℝ³) (s t : ℝ) : Prop :=
  (kOm x < 0 ∧ s ≤ 1 ∧ oblX0 x 5 = 1) ∨ (0 < kOm x ∧ t ≤ 1 ∧ oblX0 x 4 = 1) ∨
    (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1)) ∨
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)

/-- Corner `B1` (`K+`, `s < 1`, `h6hi`) without its cell: the tie `T-B1` (codim 2). -/
def ResB1T (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  kOm x < 0 ∧ s < 1 ∧ max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∧ ¬ HlexB1 x ∧ Q45TieLocusB1 x
/-- `K+`, `s = 1`, `h6hi`: the `Bs1` loci (codim 2). -/
def ResBs1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  kOm x < 0 ∧ s = 1 ∧ max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∧
    (Q45TieLocusBs1 x ∨ F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusBs1 F ∨ Q45S2LocusBs1 x)
/-- `K+`, `s ≤ 1`, not `h6hi`: face chord `q45_Kplus_s_le_one` fails only on its loci (codim 1). -/
def ResJ0a {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  kOm x < 0 ∧ s ≤ 1 ∧ ⟪x 6, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ∧ LociJ0 F (Q45S2LocusJ0_e5 x)
/-- Corner `B2` (`K+`, `1 < s`, `h6hi`) without its cell: the tie `T-B2` (codim 2). -/
def ResB2T (x : Fin 7 → ℝ³) (s : ℝ) : Prop :=
  kOm x < 0 ∧ 1 < s ∧ max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ ∧
    ¬ HlexB2 x ∧ Q45TieLocusB2 x
/-- `K+`, `1 < s`, not `h6hi` (codim 1). -/
def ResJ0b {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  kOm x < 0 ∧ 1 < s ∧ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ∧
    LociJ0 F (Q45S2LocusJ0_e34 x)
/-- `kJ = 0` with the `J0` loci (codim 2). -/
def ResK0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ LociJ0 F (Q45S2LocusJ0_e5 x)
/-- Corner `C1` (`K-`, `t < 1`, `h2hi`) without its cell: the tie `T-C1` (codim 2). -/
def ResC1T (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  0 < kOm x ∧ t < 1 ∧ max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∧ ¬ HlexC1 x ∧ Q45TieLocusC1 x
/-- `K-`, `t = 1`, `h2hi`: the `Ct1` loci (codim 2). -/
def ResCt1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  0 < kOm x ∧ t = 1 ∧ max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∧
    (Q45TieLocusCt1 x ∨ F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusCt1 F ∨ Q45S2LocusCt1 x)
/-- `K-`, `t ≤ 1`, not `h2hi` (codim 1). -/
def ResJ0c {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  0 < kOm x ∧ t ≤ 1 ∧ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ∧ LociJ0 F (Q45S2LocusJ0_e5 x)
/-- Corner `C2` (`K-`, `1 < t`, `h2hi`) without its cell: the tie `T-C2` (codim 2). -/
def ResC2T (x : Fin 7 → ℝ³) (t : ℝ) : Prop :=
  0 < kOm x ∧ 1 < t ∧ max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ≤ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ ∧
    ¬ HlexC2 x ∧ Q45TieLocusC2 x
/-- `K-`, `1 < t`, not `h2hi` (codim 1). -/
def ResJ0d {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  0 < kOm x ∧ 1 < t ∧ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ∧
    LociJ0 F (Q45S2LocusJ0_e35 x)

/-- The residue of the Q45 dispatcher at the decomposition `(s, t)`. -/
def Q45ResST {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWall x s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0a F s ∨ ResB2T x s ∨ ResJ0b F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0c F t ∨ ResC2T x t ∨ ResJ0d F t

/-- The branch-tagged residue (`s, t` = the Lemma M decomposition of `x 3 - x 0`, unique). -/
def Q45ResW {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResST F s t

/-! ### The corner ties are forced -/

theorem tieB1_of_not_hlex (h6hi : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫)
    (hl : ¬ HlexB1 x) : Q45TieLocusB1 x := by
  have h4 : 0 ≤ ⟪x 4 - x 6, x 5 - x 0⟫ := by
    by_contra h; exact hl ⟨4, by decide, 6, by decide, Or.inl (not_le.mp h)⟩
  have h2 : 0 ≤ ⟪x 2 - x 6, x 5 - x 0⟫ := by
    by_contra h; exact hl ⟨2, by decide, 6, by decide, Or.inl (not_le.mp h)⟩
  rw [inner_sub_left] at h4 h2
  have := le_max_left ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫
  have := le_max_right ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫
  exact ⟨by linarith, by linarith⟩

theorem tieB2_of_not_hlex
    (h6hi : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫)
    (hl : ¬ HlexB2 x) : Q45TieLocusB2 x := by
  have h6 : 0 ≤ ⟪x 2 - x 6, x 3 - x 4⟫ := by
    by_contra h; exact hl ⟨2, by decide, 6, by decide, Or.inl (not_le.mp h)⟩
  have h5 : 0 ≤ ⟪x 2 - x 5, x 3 - x 4⟫ := by
    by_contra h; exact hl ⟨2, by decide, 5, by decide, Or.inl (not_le.mp h)⟩
  rw [inner_sub_left] at h6 h5
  have := le_max_right ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫
  have := min_le_left ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
  have := min_le_right ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
  exact ⟨by linarith, by linarith⟩

theorem tieC1_of_not_hlex (h2hi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫)
    (hl : ¬ HlexC1 x) : Q45TieLocusC1 x := by
  have h6 : 0 ≤ ⟪x 6 - x 2, x 4 - x 0⟫ := by
    by_contra h; exact hl ⟨6, by decide, 2, by decide, Or.inl (not_le.mp h)⟩
  have h5 : 0 ≤ ⟪x 5 - x 2, x 4 - x 0⟫ := by
    by_contra h; exact hl ⟨5, by decide, 2, by decide, Or.inl (not_le.mp h)⟩
  rw [inner_sub_left] at h6 h5
  have := le_max_left ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫
  have := le_max_right ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫
  exact ⟨by linarith, by linarith⟩

theorem tieC2_of_not_hlex
    (h2hi : max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ≤ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫)
    (hl : ¬ HlexC2 x) : Q45TieLocusC2 x := by
  have h4 : 0 ≤ ⟪x 6 - x 4, x 3 - x 5⟫ := by
    by_contra h; exact hl ⟨6, by decide, 4, by decide, Or.inl (not_le.mp h)⟩
  have h2 : 0 ≤ ⟪x 6 - x 2, x 3 - x 5⟫ := by
    by_contra h; exact hl ⟨6, by decide, 2, by decide, Or.inl (not_le.mp h)⟩
  rw [inner_sub_left] at h4 h2
  have := le_max_left ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫
  have := min_le_left ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫
  have := min_le_right ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫
  exact ⟨by linarith, by linarith⟩

/-! ### The branch signs on the corner `a4, a5 ≥ 1` -/

private theorem f5_obl (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  rw [Minimality.T24.M4.fac_eval F 5 v, F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)]
  ring

theorem sgn_a (F : S0xFac 9 s0x_S24 x) (v : Fin 7) (h : 1 ≤ oblX0 x v) :
    ⟪F.N 5, x v - x 0⟫ < 0 ∨ oblX0 x v = 1 := by
  rcases h.lt_or_eq with h | h
  · left
    have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
    rw [← F.hN 5 (x v) (x 0), f5_obl F v]; nlinarith
  · exact Or.inr h.symm

/-- `⟪N5, x3 - x4⟫ < 0` for `1 < s` on the corner, unless `a4 = a5 = 1`. -/
theorem sgn_34 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ} (hs : 1 < s)
    (ht : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 5, x 3 - x 4⟫ < 0 ∨ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
  by_cases hw : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1
  · exact Or.inr hw
  left
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have ev := congrArg (fun v => ⟪F.N 5, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at ev
  rw [← F.hN 5 (x 3) (x 0), ← F.hN 5 (x 4) (x 0), ← F.hN 5 (x 5) (x 0), f5_obl F 3, f5_obl F 4,
    f5_obl F 5] at ev
  rw [← F.hN 5 (x 3) (x 4), f5_obl F 3, f5_obl F 4]
  have key : oblX0 x 3 - oblX0 x 4 = (s - 1) * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1) := by
    have := mul_right_cancel₀ h0.ne (by linarith : (oblX0 x 3 - 1) * F.f 5 (x 0) =
      (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * F.f 5 (x 0))
    linarith
  have hpos : 0 < oblX0 x 3 - oblX0 x 4 := by
    rcases h4.lt_or_eq with h4' | h4'
    · rw [key]; nlinarith
    · have h5' : 1 < oblX0 x 5 := lt_of_le_of_ne h5 (fun e => hw ⟨h4'.symm, e.symm⟩)
      rw [key]; nlinarith
  nlinarith

/-- `⟪N5, x3 - x5⟫ < 0` for `1 < t` on the corner, unless `a4 = a5 = 1`. -/
theorem sgn_35 (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ} (hs : 0 < s)
    (ht : 1 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪F.N 5, x 3 - x 5⟫ < 0 ∨ (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
  by_cases hw : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1
  · exact Or.inr hw
  left
  have h0 : F.f 5 (x 0) < 0 := F.neg 5 0 (by decide)
  have ev := congrArg (fun v => ⟪F.N 5, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at ev
  rw [← F.hN 5 (x 3) (x 0), ← F.hN 5 (x 4) (x 0), ← F.hN 5 (x 5) (x 0), f5_obl F 3, f5_obl F 4,
    f5_obl F 5] at ev
  rw [← F.hN 5 (x 3) (x 5), f5_obl F 3, f5_obl F 5]
  have key : oblX0 x 3 - oblX0 x 5 = s * (oblX0 x 4 - 1) + (t - 1) * (oblX0 x 5 - 1) := by
    have := mul_right_cancel₀ h0.ne (by linarith : (oblX0 x 3 - 1) * F.f 5 (x 0) =
      (s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1)) * F.f 5 (x 0))
    linarith
  have hpos : 0 < oblX0 x 3 - oblX0 x 5 := by
    rcases h5.lt_or_eq with h5' | h5'
    · rw [key]; nlinarith
    · have h4' : 1 < oblX0 x 4 := lt_of_le_of_ne h4 (fun e => hw ⟨e.symm, h5'.symm⟩)
      rw [key]; nlinarith
  nlinarith

/-! ### The dispatcher with the branch-tagged residue -/

/-- **Q45 dispatcher on the corner `a4, a5 ≥ 1`, residue form.**  At the decomposition `(s, t)` every point has a
lex cell, a face chord on facet `0345`, or lies in `Q45ResST F s t`.  Same branches and leaves as
`q45_half_cell_local`; no `Q45HalfHyp` (`sgn_a`, `sgn_34`, `sgn_35`), the corner cells as lex cells. -/
theorem q45_res_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ Q45ResST F s t := by
  have h_om := omega_ne_zero F
  have res : Q45ResST F s t → Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ Q45ResST F s t := fun h => Or.inr (Or.inr h)
  have fc : FaceChordView F 3 → Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ Q45ResST F s t :=
    fun h => Or.inr (Or.inl ⟨3, h⟩)
  rcases lt_trichotomy (kOm x) 0 with hk | hk0 | hk
  · -- K+
    have hk' : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) < 0 := hk
    rcases le_or_gt s 1 with hs | hs
    · rcases sgn_a F 5 h5 with ha5 | hw
      · by_cases h6hi : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫
        · rcases lt_or_eq_of_le hs with hs_lt | hs_eq
          · by_cases hlex : HlexB1 x
            · exact Or.inl (q45_B1_cell_lex F ha5 s t hs0 ht hst hdecomp hs_lt hlex)
            · exact res (Or.inr (Or.inl ⟨hk, hs_lt, h6hi, hlex, tieB1_of_not_hlex h6hi hlex⟩))
          · by_cases hL : Q45TieLocusBs1 x ∨ F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusBs1 F ∨ Q45S2LocusBs1 x
            · exact res (Or.inr (Or.inr (Or.inl ⟨hk, hs_eq, h6hi, hL⟩)))
            · simp only [not_or] at hL
              obtain ⟨htie, hs3, hs4, hs2⟩ := hL
              exact fc (q45_Bs1 F ha5 s t ht hdecomp hs_eq h6hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))
        · have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
            lt_of_le_of_lt (min_le_left _ _) (not_le.mp h6hi)
          by_cases hL : LociJ0 F (Q45S2LocusJ0_e5 x)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hs, not_le.mp h6hi, hL⟩))))
          · simp only [LociJ0, not_or] at hL
            obtain ⟨hs3, hs4, hs2⟩ := hL
            exact fc (q45_Kplus_s_le_one F ha5 s t hs0 ht hst hdecomp hk' hs h6lo (not_not.mp hs2) hs3
              (not_not.mp hs4))
      · exact res (Or.inl (Or.inl ⟨hk, hs, hw⟩))
    · rcases sgn_34 F h4 h5 hs ht hdecomp with ha34 | hw
      · by_cases h6hi : max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ ≤ min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫
        · by_cases hlex : HlexB2 x
          · exact Or.inl (q45_B2_cell_lex F ha34 s t ht hdecomp hs hlex)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hs, h6hi, hlex,
              tieB2_of_not_hlex h6hi hlex⟩)))))
        · have h6lo : min ⟪x 6, x 3 - x 4⟫ ⟪x 5, x 3 - x 4⟫ < max ⟪x 4, x 3 - x 4⟫ ⟪x 2, x 3 - x 4⟫ :=
            not_le.mp h6hi
          by_cases hL : LociJ0 F (Q45S2LocusJ0_e34 x)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, hs, h6lo, hL⟩))))))
          · simp only [LociJ0, not_or] at hL
            obtain ⟨hs3, hs4, hs2⟩ := hL
            exact fc (q45_Kplus_s_gt_one F ha34 s t hs0 ht hst hdecomp hk' hs h6lo (not_not.mp hs2) hs3
              (not_not.mp hs4))
      · exact res (Or.inl (Or.inr (Or.inr (Or.inr hw))))
  · -- K0
    have hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 := (mul_eq_zero.mp hk0).resolve_right h_om
    rcases sgn_a F 4 h4 with ha4 | hw4
    · rcases sgn_a F 5 h5 with ha5 | hw5
      · by_cases hL : LociJ0 F (Q45S2LocusJ0_e5 x)
        · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkJ, hL⟩)))))))
        · simp only [LociJ0, not_or] at hL
          obtain ⟨hs3, hs4, hs2⟩ := hL
          exact fc (q45_K0 F ha4 ha5 s t hs0 ht hst hdecomp hkJ (not_not.mp hs2) hs3 (not_not.mp hs4))
      · exact res (Or.inl (Or.inr (Or.inr (Or.inl ⟨hkJ, Or.inr hw5⟩))))
    · exact res (Or.inl (Or.inr (Or.inr (Or.inl ⟨hkJ, Or.inl hw4⟩))))
  · -- K-
    have hk' : 0 < det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := hk
    rcases le_or_gt t 1 with ht1 | ht1
    · rcases sgn_a F 4 h4 with ha4 | hw
      · by_cases h2hi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫
        · rcases lt_or_eq_of_le ht1 with ht_lt | ht_eq
          · by_cases hlex : HlexC1 x
            · exact Or.inl (q45_C1_cell_lex F ha4 s t hs0 ht hst hdecomp ht_lt hlex)
            · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hk, ht_lt, h2hi, hlex, tieC1_of_not_hlex h2hi hlex⟩))))))))
          · by_cases hL : Q45TieLocusCt1 x ∨ F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusCt1 F ∨ Q45S2LocusCt1 x
            · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hk, ht_eq, h2hi, hL⟩)))))))))
            · simp only [not_or] at hL
              obtain ⟨htie, hs3, hs4, hs2⟩ := hL
              exact fc (q45_Ct1 F ha4 s t hs0 hdecomp ht_eq h2hi htie (not_not.mp hs2) hs3 (not_not.mp hs4))
        · have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
            lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2hi)
          by_cases hL : LociJ0 F (Q45S2LocusJ0_e5 x)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨hk, ht1, not_le.mp h2hi, hL⟩))))))))))
          · simp only [LociJ0, not_or] at hL
            obtain ⟨hs3, hs4, hs2⟩ := hL
            have hs2' : ∀ i j : ZMod 4, i ≠ j →
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
                ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
              intro i j hij; exact ((not_not.mp hs2) i j hij).symm
            exact fc (q45_Kminus_t_le_one F ha4 s t hs0 ht hst hdecomp hk' ht1 h2lo hs2' hs3 (not_not.mp hs4))
      · exact res (Or.inl (Or.inr (Or.inl ⟨hk, ht1, hw⟩)))
    · rcases sgn_35 F h4 h5 hs0 ht1 hdecomp with ha35 | hw
      · by_cases h2hi : max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ ≤ min ⟪x 2, x 3 - x 5⟫ ⟪x 4, x 3 - x 5⟫
        · by_cases hlex : HlexC2 x
          · exact Or.inl (q45_C2_cell_lex F ha35 s t hs0 hdecomp ht1 hlex)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hk, ht1, h2hi, hlex, tieC2_of_not_hlex h2hi hlex⟩)))))))))))
        · have h2lo : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
            rw [min_comm]; exact not_le.mp h2hi
          by_cases hL : LociJ0 F (Q45S2LocusJ0_e35 x)
          · exact res (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hk, ht1, not_le.mp h2hi, hL⟩)))))))))))
          · simp only [LociJ0, not_or] at hL
            obtain ⟨hs3, hs4, hs2⟩ := hL
            exact fc (q45_Kminus_t_gt_one F ha35 s t hs0 ht hst hdecomp hk' ht1 h2lo (not_not.mp hs2) hs3
              (not_not.mp hs4))
      · exact res (Or.inl (Or.inr (Or.inr (Or.inr hw))))

/-- **Global form** (`s, t` from `lemmaM_quad_decomp`). -/
theorem q45_res (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ Q45ResW F := by
  obtain ⟨s, t, hs0, ht, hst, hdecomp⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  rcases q45_res_local F h4 h5 s t hs0 ht hst hdecomp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hdecomp, h⟩)

/-! ### The residue lies in the old special set; the new open Prop -/

/-- `Q45ResW` lies in walls ∨ `Q45Special'` (so `OpenSpecialR` is weaker than `OpenSpecialW`). -/
theorem q45ResW_special {F : S0xFac 9 s0x_S24 x} (h : Q45ResW F) :
    (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1) ∨ Q45Special' F := by
  obtain ⟨s, t, -, -, -, -, h⟩ := h
  rcases h with hw | ⟨-, -, -, hl, ht⟩ | ⟨-, -, -, hL⟩ | ⟨-, -, -, hL⟩ | ⟨-, -, -, hl, ht⟩ | ⟨-, -, -, hL⟩ |
      ⟨-, hL⟩ | ⟨-, -, -, hl, ht⟩ | ⟨-, -, -, hL⟩ | ⟨-, -, -, hL⟩ | ⟨-, -, -, hl, ht⟩ | ⟨-, -, -, hL⟩
  · left
    rcases hw with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩ | ⟨h, -⟩
    exacts [Or.inr h, Or.inl h, h, Or.inl h]
  · exact Or.inr (Or.inl ⟨hl, Or.inl ht⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      rcases hL with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hL with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]))))))
  · exact Or.inr (Or.inr (Or.inl ⟨hl, Or.inl ht⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hL with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inl h)))]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hL with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, Or.inl ht⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      rcases hL with h | h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hL with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hl, Or.inl ht⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rcases hL with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr (Or.inr h)))]))))))

/-- [OPEN] **The special piece, branch-tagged**: off `OB1`, on the corner `a4, a5 ≥ 1` with the four frame
brackets, on the Q45 residue `Q45ResW` (walls only where the branch sign fails; codim-2 corner ties; the codim-1
face-chord loci S3 / S4J0 / S2J0 of the `J0` branches), `HoleFull` fails. -/
def OpenSpecialR : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResW F → ¬ HoleFull x F

/-- [PROVED] `OpenSpecialW → OpenSpecialR` (`q45ResW_special`). -/
theorem openSpecialR_of_openSpecialW (h : OpenSpecialW) : OpenSpecialR :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr => h x F hO h4 h5 b1 b2 b3 b4 (q45ResW_special hr)

/-- Every `Hole24` point off `OB1` meets the hypotheses of `OpenSpecialR`. -/
theorem hole24_offOB1_R {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialR) : False := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_res F h4 h5 with hL | hA | hr
  · exact hF.1.2.2.2.1 hL
  · exact hF.1.2.2.1 hA
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + branch-tagged special assemble to `Open24`. -/
theorem open24_of_split_R (h1 : OpenOB1) (h2 : OpenSpecialR) : Open24 := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact h1 x _ hO (holeFull_of_hole24 hH)
  · exact hole24_offOB1_R hH hO h2

/-! ### OSPEC3: the J0 chords on the J0 pieces and on the walls, Rupert form

* J0 pieces.  The four codim-1 `J0` pieces fail their face chord only on `LociJ0` (S3: edge 26 parallel to 0345;
  S4J0: foot of the farther vertex on the chord; S2J0).  The far-pair chord `isRupert_of_j0Chord` (Q45J0Edge.lean)
  needs neither S3 nor S4J0 to fail: it closes every J0 point off the S2 locus whose far segment `[x 6, x 2]`,
  projected along `N3`, misses the chord `[x 4, x 5]` (`J0PairOff`).
* Walls.  On the wall `a5 = 1` of `K+, s ≤ 1` (resp. `a4 = 1` of `K-, t ≤ 1`) the branch sign `⟪N5, e5⟫` vanishes,
  but the J0 views `e5 + ε e4` keep `⟪N5, ·⟫ < 0` when `a4 > 1`: the J0 cores take the weak sign, and the wall is
  left only in the corner sub-branch (`h6hi` / `h2hi`), at `a4 = a5 = 1`, or where the J0 chord fails (`J0Fail`).
Both conclusions are `IsRupert` (the far-pair chord is not a `HoleLeaf` leaf), so the new open Prop `OpenSpecialE`
is in the Rupert form (`HoleFull → IsRupert`); it assembles to `Open24Rupert`, the form the main theorem uses
(`main_sorry_of_open24Rupert`). -/

/-- What is left of a `J0` piece: its S2 locus, or the projected far segment meets the chord. -/
def J0Left {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 : Prop) : Prop := S2 ∨ ¬ J0PairOff F

def ResJ0aE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0a F s ∧ J0Left F (Q45S2LocusJ0_e5 x)
def ResJ0bE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0b F s ∧ J0Left F (Q45S2LocusJ0_e34 x)
def ResJ0cE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0c F t ∧ J0Left F (Q45S2LocusJ0_e5 x)
def ResJ0dE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0d F t ∧ J0Left F (Q45S2LocusJ0_e35 x)

/-- A J0 face chord fails: the S2 locus, or the farther vertex fails (tie S3 or foot on the chord S4J0) and so
does the far pair. -/
def J0Fail {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 : Prop) : Prop :=
  S2 ∨ ((F.f 3 (x 2) = F.f 3 (x 6) ∨ Q45S4LocusJ0 F) ∧ ¬ J0PairOff F)

/-- The walls after the J0 chords (`q45_Kplus_s_le_one_j0` / `q45_Kminus_t_le_one_j0` with a vanishing branch sign):
in the sign-failing branches only the corner sub-branch (`h6hi` / `h2hi`) or a failing J0 chord is left. -/
def ResWallE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (kOm x < 0 ∧ s ≤ 1 ∧ oblX0 x 5 = 1 ∧
      (max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨ J0Fail F (Q45S2LocusJ0_e5 x))) ∨
    (0 < kOm x ∧ t ≤ 1 ∧ oblX0 x 4 = 1 ∧
      (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∨ J0Fail F (Q45S2LocusJ0_e5 x))) ∨
    (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1)) ∨
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)

private theorem n5_zero (F : S0xFac 9 s0x_S24 x) {v : Fin 7} (h : oblX0 x v = 1) : ⟪F.N 5, x v - x 0⟫ = 0 := by
  rw [← F.hN 5 (x v) (x 0), f5_obl F v, h]; ring

/-- `Q45ResST` with the walls shrunk (`ResWallE`) and the four `J0` pieces shrunk to `J0Left`. -/
def Q45ResSTE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallE F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aE F s ∨ ResB2T x s ∨ ResJ0bE F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cE F t ∨ ResC2T x t ∨ ResJ0dE F t

/-- The branch-tagged residue after the far-pair chord. -/
def Q45ResWE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTE F s t

/-- **The J0 chords shrink the J0 pieces and the walls.**  On the corner, a point of `Q45ResST` is Rupert (J0 chord
with the far pair, or with the farther vertex on a wall) or lies in `Q45ResSTE`. -/
theorem q45_resE_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResST F s t) :
    IsRupert (univ.image x) ∨ Q45ResSTE F s t := by
  rcases h with h | h | h | ⟨hk, hs, h6, hL⟩ | h | ⟨hk, hs, h6, hL⟩ | h | h | h | ⟨hk, ht1, h2, hL⟩ | h |
      ⟨hk, ht1, h2, hL⟩
  · rcases h with ⟨hk, hs, hw5⟩ | ⟨hk, ht1, hw4⟩ | h | h
    · by_cases hw4 : oblX0 x 4 = 1
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hw4, hw5⟩))))
      have ha4 := (sgn_a F 4 h4).resolve_right hw4
      by_cases hR : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨ J0Fail F (Q45S2LocusJ0_e5 x)
      · exact Or.inr (Or.inl (Or.inl ⟨hk, hs, hw5, hR⟩))
      simp only [J0Fail, not_or, not_le, not_and, not_not] at hR
      obtain ⟨h6, hs2, hoff⟩ := hR
      obtain ⟨u, ρ, hc, -⟩ := q45_Kplus_s_le_one_j0 F (Or.inr ⟨n5_zero F hw5, ha4⟩) s t hs0 ht hst hdecomp hk hs
        (lt_of_le_of_lt (min_le_left _ _) h6) (not_not.mp hs2)
      refine Or.inl (isRupert_of_j0Chord' F hc ?_)
      by_cases hp : J0PairOff F
      · exact Or.inr hp
      · exact Or.inl (fun h => hp (hoff h))
    · by_cases hw5 : oblX0 x 5 = 1
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hw4, hw5⟩))))
      have ha5 := (sgn_a F 5 h5).resolve_right hw5
      by_cases hR : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∨ J0Fail F (Q45S2LocusJ0_e5 x)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hk, ht1, hw4, hR⟩)))
      simp only [J0Fail, not_or, not_le, not_and, not_not] at hR
      obtain ⟨h2, hs2, hoff⟩ := hR
      have hs2' : ∀ i j : ZMod 4, i ≠ j →
          ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
          ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
        intro i j hij; exact ((not_not.mp hs2) i j hij).symm
      obtain ⟨u, ρ, hc, -⟩ := q45_Kminus_t_le_one_j0 F (Or.inr ⟨n5_zero F hw4, ha5⟩) s t hs0 ht hst hdecomp hk ht1
        (lt_of_le_of_lt (min_le_right _ _) h2) hs2'
      refine Or.inl (isRupert_of_j0Chord' F hc ?_)
      by_cases hp : J0PairOff F
      · exact Or.inr hp
      · exact Or.inl (fun h => hp (hoff h))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · by_cases hE : J0Left F (Q45S2LocusJ0_e5 x)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hk, hs, h6, hL⟩, hE⟩))))
    · simp only [J0Left, not_or, not_not] at hE
      obtain ⟨hs2, hoff⟩ := hE
      have ha5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ ⟪F.N 5, x 4 - x 0⟫ < 0) ∨
          (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
        rcases sgn_a F 5 h5 with h | hw
        · exact Or.inl h
        · by_cases hw4 : oblX0 x 4 = 1
          · exact Or.inr (Or.inr ⟨hw4, hw⟩)
          · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 4 h4).resolve_right hw4⟩)
      rcases ha5 with ha5 | ha5 | hw
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kplus_s_le_one_j0 F (Or.inl ha5) s t hs0 ht hst hdecomp hk hs
          (lt_of_le_of_lt (min_le_left _ _) h6) (not_not.mp hs2)
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kplus_s_le_one_j0 F (Or.inr ha5) s t hs0 ht hst hdecomp hk hs
          (lt_of_le_of_lt (min_le_left _ _) h6) (not_not.mp hs2)
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · by_cases hE : J0Left F (Q45S2LocusJ0_e34 x)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hk, hs, h6, hL⟩, hE⟩))))))
    · simp only [J0Left, not_or, not_not] at hE
      obtain ⟨hs2, hoff⟩ := hE
      rcases sgn_34 F h4 h5 hs ht hdecomp with ha34 | hw
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kplus_s_gt_one_j0 F ha34 s t hs0 ht hst hdecomp hk hs h6 (not_not.mp hs2)
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · by_cases hE : J0Left F (Q45S2LocusJ0_e5 x)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨hk, ht1, h2, hL⟩, hE⟩))))))))))
    · simp only [J0Left, not_or, not_not] at hE
      obtain ⟨hs2, hoff⟩ := hE
      have ha4 : ⟪F.N 5, x 4 - x 0⟫ < 0 ∨ (⟪F.N 5, x 4 - x 0⟫ = 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0) ∨
          (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
        rcases sgn_a F 4 h4 with h | hw
        · exact Or.inl h
        · by_cases hw5 : oblX0 x 5 = 1
          · exact Or.inr (Or.inr ⟨hw, hw5⟩)
          · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 5 h5).resolve_right hw5⟩)
      have hs2' : ∀ i j : ZMod 4, i ≠ j →
          ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
          ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
        intro i j hij; exact ((not_not.mp hs2) i j hij).symm
      rcases ha4 with ha4 | ha4 | hw
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kminus_t_le_one_j0 F (Or.inl ha4) s t hs0 ht hst hdecomp hk ht1
          (lt_of_le_of_lt (min_le_right _ _) h2) hs2'
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kminus_t_le_one_j0 F (Or.inr ha4) s t hs0 ht hst hdecomp hk ht1
          (lt_of_le_of_lt (min_le_right _ _) h2) hs2'
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))))
  · by_cases hE : J0Left F (Q45S2LocusJ0_e35 x)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨⟨hk, ht1, h2, hL⟩, hE⟩)))))))))))
    · simp only [J0Left, not_or, not_not] at hE
      obtain ⟨hs2, hoff⟩ := hE
      rcases sgn_35 F h4 h5 hs0 ht1 hdecomp with ha35 | hw
      · obtain ⟨u, ρ, hc, -⟩ := q45_Kminus_t_gt_one_j0 F ha35 s t hs0 ht hst hdecomp hk ht1
          (by rw [min_comm]; exact h2) (not_not.mp hs2)
        exact Or.inl (isRupert_of_j0Chord F hc hoff)
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))

/-- `Q45ResWE ⊆ Q45ResW`. -/
theorem q45ResWE_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWE F) : Q45ResW F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · left
    rcases h with ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | h | h
    exacts [Or.inl ⟨h1, h2, h3⟩, Or.inr (Or.inl ⟨h1, h2, h3⟩), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr h))]
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h.1))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1))))))))))]

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWE`. -/
theorem q45_resE (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWE F := by
  rcases q45_res F h4 h5 with h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rcases q45_resE_local F h4 h5 s t hs0 ht hst hd h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the J0 chords, Rupert form**: off `OB1`, on the corner with the four frame
brackets, on `Q45ResWE` (as `Q45ResW`, with each codim-1 J0 piece shrunk to its S2 locus or to a far segment
`[x 6, x 2]` whose projection along `N3` meets the chord `[x 4, x 5]`, and the walls shrunk to the corner
sub-branches, `a4 = a5 = 1`, `kJ = 0` and `J0Fail`), a `HoleFull` point is Rupert. -/
def OpenSpecialE : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWE F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR → OpenSpecialE` (`q45ResWE_sub`). -/
theorem openSpecialE_of_openSpecialR (h : OpenSpecialR) : OpenSpecialE :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => (h x F hO h4 h5 b1 b2 b3 b4 (q45ResWE_sub hr) hF).elim

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialE`. -/
theorem hole24_offOB1_E {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialE) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resE F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (far-pair form) assemble to `Open24Rupert` (what the main theorem uses). -/
theorem open24Rupert_of_split_E (h1 : OpenOB1) (h2 : OpenSpecialE) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_E hH hO h2

/-! ### The J0 tilt (job OSPEC4): S4J0 and the opposite-pair S2 locus are lex cells

At a J0 core's view `u` the face `0345` can be tilted off its circle (`Q45J0Tilt.lean`): one middle pops onto the rim
and the tilted view is a lex cell whenever the chord `4 5` is not inside a monotone chain of the rim depths.  On S4J0
the farther vertex's depth lies between `z4` and `z5` (`lexAny_of_j0Chord_s4`); on the S2 locus with no ADJACENT S2
pair (only `4 2` or `6 5` orthogonal to the face plane) the opposite corners are tied at every view of the circle and
the weak cores (`q45_*_j0w`, adjacent rim depths distinct only) give strictly unimodal depths (`lexAny_of_j0_s2opp`).
Off S2 and S4J0 (the S3 crossing part, `¬ J0PairOff`) the weak cores read the lex order of the rim depths at their
base `(B, D)`; unless it is a monotone chain through the chord (`J0MidLex`) the tilt is a lex cell
(`lexAny_of_j0_lexNoMid`).  What is left of the J0 loci: an adjacent S2 pair (`64 52 62`, `Q45S2AdjJ0`), or the S3
crossing part off S2 and S4J0 with a lex monotone chain.  The conclusion `LexAny` is a hole leaf. -/

/-- An adjacent pair of the rim `6 4 5 2` orthogonal to `B` and `D` (the face plane): `64`, `52` or `62`. -/
def Q45S2AdjJ0 (x : Fin 7 → ℝ³) (B D : ℝ³) : Prop :=
  ∃ i : ZMod 4, ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ = 0 ∧
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ = 0

/-- What is left of a `J0` piece after the tilt: an adjacent S2 pair, or (off S2) the projected far segment meets the
chord, the farther vertex's foot is off the chord (the S3 crossing part) and the lex depth order `Mid` at the core's
base is a monotone chain through the chord. -/
def J0LeftT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 S2adj Mid : Prop) : Prop :=
  S2adj ∨ (¬ S2 ∧ ¬ J0PairOff F ∧ ¬ Q45S4LocusJ0 F ∧ Mid)

def ResJ0aT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0a F s ∧ J0LeftT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0))
/-- `ResJ0aT` without the `¬ Q45S4LocusJ0 F` conjunct (which is not `pi24`-symmetric and is never used by the
SpineA5 chain). -/
def ResJ0aW {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0a F s ∧ (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) ∨
    (¬ Q45S2LocusJ0_e5 x ∧ ¬ J0PairOff F ∧ J0MidLex x (x 5 - x 0) (x 4 - x 0)))

theorem ResJ0aT.toW {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s : ℝ} (h : ResJ0aT F s) : ResJ0aW F s :=
  ⟨h.1, h.2.elim Or.inl fun ⟨a, b, _, d⟩ => Or.inr ⟨a, b, d⟩⟩

def ResJ0bT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0b F s ∧ J0LeftT F (Q45S2LocusJ0_e34 x) (Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) (J0MidLex x (x 3 - x 4) (x 4 - x 0))
def ResJ0cT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0c F t ∧ J0LeftT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0))
def ResJ0dT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0d F t ∧ J0LeftT F (Q45S2LocusJ0_e35 x) (Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0)) (J0MidLex x (x 3 - x 5) (x 5 - x 0))

/-- A J0 wall chord fails after the tilt: an adjacent S2 pair, or (off S2) the S3 tie off S4J0 with the far pair
failing and a lex monotone chain `Mid`. -/
def J0FailT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (S2 S2adj Mid : Prop) : Prop :=
  S2adj ∨ (¬ S2 ∧ F.f 3 (x 2) = F.f 3 (x 6) ∧ ¬ Q45S4LocusJ0 F ∧ ¬ J0PairOff F ∧ Mid)

def ResWallT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (kOm x < 0 ∧ s ≤ 1 ∧ oblX0 x 5 = 1 ∧
      (max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨
        J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0)))) ∨
    (0 < kOm x ∧ t ≤ 1 ∧ oblX0 x 4 = 1 ∧
      (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∨
        J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0)))) ∨
    (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1)) ∨
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)

/-- `Q45ResSTE` after the J0 tilt. -/
def Q45ResSTT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallT F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aT F s ∨ ResB2T x s ∨ ResJ0bT F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cT F t ∨ ResC2T x t ∨ ResJ0dT F t

/-- The branch-tagged residue after the J0 tilt. -/
def Q45ResWT {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTT F s t

private theorem s2a_of_not_adj {B D : ℝ³} (h : ¬ Q45S2AdjJ0 x B D) : ∀ i : ZMod 4,
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ ≠ 0 := by
  intro i
  by_contra hc
  simp only [not_or, not_not] at hc
  exact h ⟨i, hc.1, hc.2⟩

private theorem s2a_of_full {B D : ℝ³} (h : ∀ i j : ZMod 4, i ≠ j →
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0) : ∀ i : ZMod 4,
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) (i + 1), D⟫ ≠ 0 :=
  fun i => h i (i + 1) (zmod4_ne_succ i)

/-- An adjacent S2 pair is an S2 pair. -/
private theorem s2_of_adj {B D : ℝ³} (h : Q45S2AdjJ0 x B D) : ¬ ∀ i j : ZMod 4, i ≠ j →
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0 := by
  obtain ⟨i, h1, h2⟩ := h
  intro hall
  rcases hall i (i + 1) (zmod4_ne_succ i) with h | h
  · exact h h1
  · exact h h2

private theorem swapS2 {B D : ℝ³} : (¬ ∀ i j : ZMod 4, i ≠ j →
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0) ↔ (¬ ∀ i j : ZMod 4, i ≠ j →
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, D⟫ ≠ 0 ∨
    ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, B⟫ ≠ 0) := by
  simp only [or_comm]

/-- **The J0 tilt shrinks the J0 pieces and the J0 walls**: a point of `Q45ResSTE` is `LexAny` or in `Q45ResSTT`. -/
theorem q45_resT_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTE F s t) :
    Gen.LexAny F ∨ Q45ResSTT F s t := by
  rcases h with h | h | h | ⟨⟨hk, hs, h6, hL0⟩, hL⟩ | h | ⟨⟨hk, hs, h6, hL0⟩, hL⟩ | h | h | h |
      ⟨⟨hk, ht1, h2, hL0⟩, hL⟩ | h | ⟨⟨hk, ht1, h2, hL0⟩, hL⟩
  · rcases h with ⟨hk, hs, hw5, hR⟩ | ⟨hk, ht1, hw4, hR⟩ | h | h
    · by_cases hT : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨
          J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0))
      · exact Or.inr (Or.inl (Or.inl ⟨hk, hs, hw5, hT⟩))
      have h6 : ¬ (max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) := fun h => hT (Or.inl h)
      have hadj : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) := fun h => hT (Or.inr (Or.inl h))
      by_cases hw4 : oblX0 x 4 = 1
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hw4, hw5⟩))))
      have ha4 := (sgn_a F 4 h4).resolve_right hw4
      have hF := hR.resolve_left h6
      have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
        lt_of_le_of_lt (min_le_left _ _) (not_le.mp h6)
      by_cases hs2 : Q45S2LocusJ0_e5 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kplus_s_le_one_j0w F (Or.inr ⟨n5_zero F hw5, ha4⟩) s t hs0 ht hst
          hdecomp hk hs h6lo (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) hs2)
      · by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kplus_s_le_one_j0 F (Or.inr ⟨n5_zero F hw5, ha4⟩) s t hs0 ht hst hdecomp hk hs
            h6lo (not_not.mp hs2)
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 5 - x 0) (x 4 - x 0) := by
            intro hm
            rcases hF with h | ⟨h34 | h34, hp⟩
            · exact hs2 h
            · exact hT (Or.inr (Or.inr ⟨hs2, h34, hS4, hp, hm⟩))
            · exact hS4 h34
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_le_one_j0w F (Or.inr ⟨n5_zero F hw5, ha4⟩) s t hs0 ht hst hdecomp hk hs
            h6lo (s2a_of_full (not_not.mp hs2))
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
    · by_cases hT : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∨
          J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hk, ht1, hw4, hT⟩)))
      have h2 : ¬ (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫) := fun h => hT (Or.inl h)
      have hadj : ¬ Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0) := fun h => hT (Or.inr (Or.inl h))
      by_cases hw5 : oblX0 x 5 = 1
      · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨hw4, hw5⟩))))
      have ha5 := (sgn_a F 5 h5).resolve_right hw5
      have hF := hR.resolve_left h2
      have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
        lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2)
      by_cases hs2 : Q45S2LocusJ0_e5 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kminus_t_le_one_j0w F (Or.inr ⟨n5_zero F hw4, ha5⟩) s t hs0 ht hst
          hdecomp hk ht1 h2lo (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) (swapS2.mp hs2))
      · have hs2' : ∀ i j : ZMod 4, i ≠ j →
            ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
            ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
          intro i j hij; exact ((not_not.mp hs2) i j hij).symm
        by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kminus_t_le_one_j0 F (Or.inr ⟨n5_zero F hw4, ha5⟩) s t hs0 ht hst hdecomp hk
            ht1 h2lo hs2'
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 4 - x 0) (x 5 - x 0) := by
            intro hm
            rcases hF with h | ⟨h34 | h34, hp⟩
            · exact hs2 h
            · exact hT (Or.inr (Or.inr ⟨hs2, h34, hS4, hp, hm⟩))
            · exact hS4 h34
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_le_one_j0w F (Or.inr ⟨n5_zero F hw4, ha5⟩) s t hs0 ht hst hdecomp hk
            ht1 h2lo (s2a_of_full hs2')
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- J0a
    by_cases hT : J0LeftT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hk, hs, h6, hL0⟩, hT⟩))))
    have hadj : ¬ Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) := fun h => hT (Or.inl h)
    have ha5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ ⟪F.N 5, x 4 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 5 h5 with h | hw
      · exact Or.inl h
      · by_cases hw4 : oblX0 x 4 = 1
        · exact Or.inr (Or.inr ⟨hw4, hw⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 4 h4).resolve_right hw4⟩)
    have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
      lt_of_le_of_lt (min_le_left _ _) h6
    rcases ha5 with ha5 | ha5 | hw
    rotate_left 2
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
    all_goals
      by_cases hs2 : Q45S2LocusJ0_e5 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kplus_s_le_one_j0w F (by first | exact Or.inl ha5 | exact Or.inr ha5)
          s t hs0 ht hst hdecomp hk hs h6lo (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) hs2)
      · by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kplus_s_le_one_j0 F (by first | exact Or.inl ha5 | exact Or.inr ha5)
            s t hs0 ht hst hdecomp hk hs h6lo (not_not.mp hs2)
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 5 - x 0) (x 4 - x 0) := fun hm => hT (Or.inr ⟨hs2, hL.resolve_left hs2, hS4, hm⟩)
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_le_one_j0w F (by first | exact Or.inl ha5 | exact Or.inr ha5)
            s t hs0 ht hst hdecomp hk hs h6lo (s2a_of_full (not_not.mp hs2))
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · -- J0b
    by_cases hT : J0LeftT F (Q45S2LocusJ0_e34 x) (Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0)) (J0MidLex x (x 3 - x 4) (x 4 - x 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hk, hs, h6, hL0⟩, hT⟩))))))
    have hadj : ¬ Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) := fun h => hT (Or.inl h)
    rcases sgn_34 F h4 h5 hs ht hdecomp with ha34 | hw
    · by_cases hs2 : Q45S2LocusJ0_e34 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kplus_s_gt_one_j0w F ha34 s t hs0 ht hst hdecomp hk hs h6
          (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) hs2)
      · by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kplus_s_gt_one_j0 F ha34 s t hs0 ht hst hdecomp hk hs h6 (not_not.mp hs2)
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 3 - x 4) (x 4 - x 0) := fun hm => hT (Or.inr ⟨hs2, hL.resolve_left hs2, hS4, hm⟩)
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_gt_one_j0w F ha34 s t hs0 ht hst hdecomp hk hs h6 (s2a_of_full (not_not.mp hs2))
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · -- J0c
    by_cases hT : J0LeftT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨hk, ht1, h2, hL0⟩, hT⟩))))))))))
    have hadj : ¬ Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0) := fun h => hT (Or.inl h)
    have ha4 : ⟪F.N 5, x 4 - x 0⟫ < 0 ∨ (⟪F.N 5, x 4 - x 0⟫ = 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 4 h4 with h | hw
      · exact Or.inl h
      · by_cases hw5 : oblX0 x 5 = 1
        · exact Or.inr (Or.inr ⟨hw, hw5⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 5 h5).resolve_right hw5⟩)
    have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
      lt_of_le_of_lt (min_le_right _ _) h2
    rcases ha4 with ha4 | ha4 | hw
    rotate_left 2
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))
    all_goals
      by_cases hs2 : Q45S2LocusJ0_e5 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kminus_t_le_one_j0w F (by first | exact Or.inl ha4 | exact Or.inr ha4)
          s t hs0 ht hst hdecomp hk ht1 h2lo (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) (swapS2.mp hs2))
      · have hs2' : ∀ i j : ZMod 4, i ≠ j →
            ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 4 - x 0⟫ ≠ 0 ∨
            ⟪quad (x 6) (x 4) (x 5) (x 2) i - quad (x 6) (x 4) (x 5) (x 2) j, x 5 - x 0⟫ ≠ 0 := by
          intro i j hij; exact ((not_not.mp hs2) i j hij).symm
        by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kminus_t_le_one_j0 F (by first | exact Or.inl ha4 | exact Or.inr ha4)
            s t hs0 ht hst hdecomp hk ht1 h2lo hs2'
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 4 - x 0) (x 5 - x 0) := fun hm => hT (Or.inr ⟨hs2, hL.resolve_left hs2, hS4, hm⟩)
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_le_one_j0w F (by first | exact Or.inl ha4 | exact Or.inr ha4)
            s t hs0 ht hst hdecomp hk ht1 h2lo (s2a_of_full hs2')
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))))
  · -- J0d
    by_cases hT : J0LeftT F (Q45S2LocusJ0_e35 x) (Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0)) (J0MidLex x (x 3 - x 5) (x 5 - x 0))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨⟨hk, ht1, h2, hL0⟩, hT⟩)))))))))))
    have hadj : ¬ Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) := fun h => hT (Or.inl h)
    have h2' : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
      rw [min_comm]; exact h2
    rcases sgn_35 F h4 h5 hs0 ht1 hdecomp with ha35 | hw
    · by_cases hs2 : Q45S2LocusJ0_e35 x
      · obtain ⟨u, ρ, h3, hx, hu, -, -⟩ := q45_Kminus_t_gt_one_j0w F ha35 s t hs0 ht hst hdecomp hk ht1 h2'
          (s2a_of_not_adj hadj)
        exact Or.inl (lexAny_of_j0_s2opp F h3 hx hu (s2a_of_not_adj hadj) hs2)
      · by_cases hS4 : Q45S4LocusJ0 F
        · obtain ⟨u, ρ, hc, hx⟩ := q45_Kminus_t_gt_one_j0 F ha35 s t hs0 ht hst hdecomp hk ht1 h2' (not_not.mp hs2)
          exact Or.inl (lexAny_of_j0Chord_s4 F hc hx hS4)
        · have hnm : ¬ J0MidLex x (x 3 - x 5) (x 5 - x 0) := fun hm => hT (Or.inr ⟨hs2, hL.resolve_left hs2, hS4, hm⟩)
          obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_gt_one_j0w F ha35 s t hs0 ht hst hdecomp hk ht1 h2' (s2a_of_full (not_not.mp hs2))
          exact Or.inl (lexAny_of_j0_lexNoMid F h3 hx hu hlex hnm)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hw))))

/-- `Q45ResWT ⊆ Q45ResWE`. -/
theorem q45ResWT_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWT F) : Q45ResWE F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  have hL : ∀ {S2 Mid : Prop} {B D : ℝ³}, (Q45S2AdjJ0 x B D → S2) → J0LeftT F S2 (Q45S2AdjJ0 x B D) Mid →
      J0Left F S2 :=
    fun hs h => h.imp hs (fun h' => h'.2.1)
  have hW : ∀ {S2 Mid : Prop} {B D : ℝ³}, (Q45S2AdjJ0 x B D → S2) → J0FailT F S2 (Q45S2AdjJ0 x B D) Mid →
      J0Fail F S2 :=
    fun hs h => h.imp hs (fun h' => ⟨Or.inl h'.2.1, h'.2.2.2.1⟩)
  have a5 : Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0) → Q45S2LocusJ0_e5 x := s2_of_adj
  have a4 : Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0) → Q45S2LocusJ0_e5 x := fun h => swapS2.mpr (s2_of_adj h)
  have a34 : Q45S2AdjJ0 x (x 3 - x 4) (x 4 - x 0) → Q45S2LocusJ0_e34 x := s2_of_adj
  have a35 : Q45S2AdjJ0 x (x 3 - x 5) (x 5 - x 0) → Q45S2LocusJ0_e35 x := s2_of_adj
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · left
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h
    exacts [Or.inl ⟨h1, h2, h3, h4.imp id (hW a5)⟩, Or.inr (Or.inl ⟨h1, h2, h3, h4.imp id (hW a4)⟩),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hL a5 h.2⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hL a34 h.2⟩))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hL a4 h.2⟩))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h.1, hL a35 h.2⟩))))))))))]

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWT`. -/
theorem q45_resT (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWT F := by
  rcases q45_resE F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resT_local F h4 h5 s t hs0 ht hst hd h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the J0 tilt, Rupert form**: as `OpenSpecialE` with `Q45ResWT` (the J0 pieces
and J0 walls shrunk to an adjacent S2 pair or, off S2, the S3 crossing part off S4J0 with a lex monotone chain) in
place of `Q45ResWE`. -/
def OpenSpecialT : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWT F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialE → OpenSpecialT` (`q45ResWT_sub`). -/
theorem openSpecialT_of_openSpecialE (h : OpenSpecialE) : OpenSpecialT :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWT_sub hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialT`. -/
theorem hole24_offOB1_T {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialT) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resT F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (tilt form) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_T (h1 : OpenOB1) (h2 : OpenSpecialT) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_T hH hO h2

/-! ### The 3-level lex tilt on all J0 pieces (job OSPEC5)

The weak-weak cores `q45_*_j0ww` (no S2 hypothesis at all) give a view `u = B + ε D` with the J0 facet signs that
reads the `(B, D)` lex order; the tilt by `σ N3` is a lex cell whenever the popped rim is `RobUniLex` in the lex order
`(B, D, σ N3)` (`J0TiltOK`, `lexAny_of_j0TiltLex`).  So every J0 piece and every J0 wall chord keeps only the points
where BOTH tilts fail.  On the adjacent S2 ties (`64 52 62`) the tied pair is separated by `σ (h_i - h_j)`
(`h = ⟪x, N3⟫`), which is how the tilt reaches them; on the S3 lex monotone chain it fails (sampled). -/

def ResJ0aU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0aT F s ∧ ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)
def ResJ0bU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0bT F s ∧ ¬ J0TiltOK F (x 3 - x 4) (x 4 - x 0)
def ResJ0cU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0cT F t ∧ ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0)
def ResJ0dU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0dT F t ∧ ¬ J0TiltOK F (x 3 - x 5) (x 5 - x 0)

/-- `ResWallT` with the J0 wall chords cut down to the failure of both lex tilts. -/
def ResWallU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  (kOm x < 0 ∧ s ≤ 1 ∧ oblX0 x 5 = 1 ∧
      (max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨
        (J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0)) ∧
          ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)))) ∨
    (0 < kOm x ∧ t ≤ 1 ∧ oblX0 x 4 = 1 ∧
      (max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∨
        (J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0)) ∧
          ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0)))) ∨
    (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1)) ∨
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)

/-- `Q45ResSTT` after the 3-level lex tilt. -/
def Q45ResSTU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallU F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aU F s ∨ ResB2T x s ∨ ResJ0bU F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cU F t ∨ ResC2T x t ∨ ResJ0dU F t

/-- The branch-tagged residue after the 3-level lex tilt. -/
def Q45ResWU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTU F s t

/-- **The lex tilt shrinks the J0 pieces and the J0 walls**: a point of `Q45ResSTT` is `LexAny` or in `Q45ResSTU`. -/
theorem q45_resU_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTT F s t) :
    Gen.LexAny F ∨ Q45ResSTU F s t := by
  have both : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 → Q45ResSTU F s t :=
    fun hw => Or.inl (Or.inr (Or.inr (Or.inr hw)))
  rcases h with h | h | h | ⟨hA, hL⟩ | h | ⟨hA, hL⟩ | h | h | h | ⟨hA, hL⟩ | h | ⟨hA, hL⟩
  · rcases h with ⟨hk, hs, hw5, hR⟩ | ⟨hk, ht1, hw4, hR⟩ | h | h
    · by_cases hT : J0TiltOK F (x 5 - x 0) (x 4 - x 0)
      · by_cases h6 : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫
        · exact Or.inr (Or.inl (Or.inl ⟨hk, hs, hw5, Or.inl h6⟩))
        by_cases hw4 : oblX0 x 4 = 1
        · exact Or.inr (both ⟨hw4, hw5⟩)
        have ha4 := (sgn_a F 4 h4).resolve_right hw4
        have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
          lt_of_le_of_lt (min_le_left _ _) (not_le.mp h6)
        obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_le_one_j0ww F (Or.inr ⟨n5_zero F hw5, ha4⟩) s t hs0 ht
          hst hdecomp hk hs h6lo
            (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
        exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
      · exact Or.inr (Or.inl (Or.inl ⟨hk, hs, hw5, hR.imp id fun h => ⟨h, hT⟩⟩))
    · by_cases hT : J0TiltOK F (x 4 - x 0) (x 5 - x 0)
      · by_cases h2 : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hk, ht1, hw4, Or.inl h2⟩)))
        by_cases hw5 : oblX0 x 5 = 1
        · exact Or.inr (both ⟨hw4, hw5⟩)
        have ha5 := (sgn_a F 5 h5).resolve_right hw5
        have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
          lt_of_le_of_lt (min_le_right _ _) (not_le.mp h2)
        obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_le_one_j0ww F (Or.inr ⟨n5_zero F hw4, ha5⟩) s t hs0 ht
          hst hdecomp hk ht1 h2lo
            (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
        exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hk, ht1, hw4, hR.imp id fun h => ⟨h, hT⟩⟩)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (both h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- J0a
    by_cases hT : J0TiltOK F (x 5 - x 0) (x 4 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hA, hL⟩, hT⟩))))
    obtain ⟨hk, hs, h6, -⟩ := hA
    have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
      lt_of_le_of_lt (min_le_left _ _) h6
    have ha5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ ⟪F.N 5, x 4 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 5 h5 with h | hw
      · exact Or.inl h
      · by_cases hw4 : oblX0 x 4 = 1
        · exact Or.inr (Or.inr ⟨hw4, hw⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 4 h4).resolve_right hw4⟩)
    rcases ha5 with ha5 | ha5 | hw
    rotate_left 2
    · exact Or.inr (both hw)
    all_goals
      obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_le_one_j0ww F
        (by first | exact Or.inl ha5 | exact Or.inr ha5) s t hs0 ht hst hdecomp hk hs h6lo
          (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · -- J0b
    by_cases hT : J0TiltOK F (x 3 - x 4) (x 4 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨hA, hL⟩, hT⟩))))))
    obtain ⟨hk, hs, h6, -⟩ := hA
    rcases sgn_34 F h4 h5 hs ht hdecomp with ha34 | hw
    · obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kplus_s_gt_one_j0ww F ha34 s t hs0 ht hst hdecomp hk hs h6
          (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
    · exact Or.inr (both hw)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · -- J0c
    by_cases hT : J0TiltOK F (x 4 - x 0) (x 5 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨hA, hL⟩, hT⟩))))))))))
    obtain ⟨hk, ht1, h2, -⟩ := hA
    have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
      lt_of_le_of_lt (min_le_right _ _) h2
    have ha4 : ⟪F.N 5, x 4 - x 0⟫ < 0 ∨ (⟪F.N 5, x 4 - x 0⟫ = 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 4 h4 with h | hw
      · exact Or.inl h
      · by_cases hw5 : oblX0 x 5 = 1
        · exact Or.inr (Or.inr ⟨hw, hw5⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 5 h5).resolve_right hw5⟩)
    rcases ha4 with ha4 | ha4 | hw
    rotate_left 2
    · exact Or.inr (both hw)
    all_goals
      obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_le_one_j0ww F
        (by first | exact Or.inl ha4 | exact Or.inr ha4) s t hs0 ht hst hdecomp hk ht1 h2lo
          (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))))
  · -- J0d
    by_cases hT : J0TiltOK F (x 3 - x 5) (x 5 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨⟨hA, hL⟩, hT⟩)))))))))))
    obtain ⟨hk, ht1, h2, -⟩ := hA
    have h2' : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
      rw [min_comm]; exact h2
    rcases sgn_35 F h4 h5 hs0 ht1 hdecomp with ha35 | hw
    · obtain ⟨u, ρ, h3, hx, hu, hlex, -⟩ := q45_Kminus_t_gt_one_j0ww F ha35 s t hs0 ht hst hdecomp hk ht1 h2'
          (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
      exact Or.inl (lexAny_of_j0TiltLex F h3 hx.1 hu hlex hT)
    · exact Or.inr (both hw)

/-- `Q45ResWU ⊆ Q45ResWT`. -/
theorem q45ResWU_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWU F) : Q45ResWT F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · left
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | h | h
    exacts [Or.inl ⟨h1, h2, h3, h4.imp id And.left⟩, Or.inr (Or.inl ⟨h1, h2, h3, h4.imp id And.left⟩),
      Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h.1))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1))))))))))]

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWU`. -/
theorem q45_resU (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWU F := by
  rcases q45_resT F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resU_local F h4 h5 s t hs0 ht hst hd h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the 3-level lex tilt, Rupert form**: as `OpenSpecialT` with `Q45ResWU` (every J0
piece and J0 wall chord cut down to the points where both lex tilts `(B, D, ±N3)` fail) in place of `Q45ResWT`. -/
def OpenSpecialU : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWU F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialT → OpenSpecialU` (`q45ResWU_sub`). -/
theorem openSpecialU_of_openSpecialT (h : OpenSpecialT) : OpenSpecialU :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWU_sub hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialU`. -/
theorem hole24_offOB1_U {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialU) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resU F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (lex tilt form) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_U (h1 : OpenOB1) (h2 : OpenSpecialU) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_U hH hO h2

/-! ### The B2 / C2 corner ties at the face-plane view (job OSPEC6)

On the corner ties `T-B2` / `T-C2` the corner cell fails (`z2 = z5 = z6` at `e34`, resp. `z2 = z4 = z6` at `e35`).
The view `bB2 F` in the face plane of `0345`, perpendicular to the edge `3 4` (Q45B2View.lean), with the lex tilt
`(+N3, -e4)` is a lex cell whenever `B2ViewOK F` (facet signs `0 1 4` and `5 7` (two cases), `RobUniLex` of the rim
`0 1 6 3 4` or `0 1 2 3 4`); the C2 tie is its mirror image under `π = (2 6)(4 5)` (`B2ViewOK (Sym.sym24 F)`,
`lexAny_of_b2View_sym`).  So `ResB2T` / `ResC2T` keep only the points where that view fails. -/

/-- `T-B2` where the face-plane view fails. -/
def ResB2V {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop := ResB2T x s ∧ ¬ B2ViewOK F
/-- `T-C2` where the mirrored face-plane view fails. -/
def ResC2V {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop := ResC2T x t ∧ ¬ B2ViewOK (Sym.sym24 F)

/-- `Q45ResSTU` after the face-plane view on the corner ties. -/
def Q45ResSTV {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallU F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aU F s ∨ ResB2V F s ∨ ResJ0bU F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cU F t ∨ ResC2V F t ∨ ResJ0dU F t

/-- The branch-tagged residue after the face-plane view. -/
def Q45ResWV {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTV F s t

/-- **The face-plane view on the corner ties**: a point of `Q45ResSTU` is `LexAny` or in `Q45ResSTV`. -/
theorem q45_resV_local (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Q45ResSTU F s t) :
    Gen.LexAny F ∨ Q45ResSTV F s t := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr ((Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))
  · by_cases hV : B2ViewOK F
    · exact Or.inl (lexAny_of_b2View F hV)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl ⟨h, hV⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))))))))
  · by_cases hV : B2ViewOK (Sym.sym24 F)
    · exact Or.inl (lexAny_of_b2View_sym F hV)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, hV⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))))))

/-- `Q45ResWV ⊆ Q45ResWU`. -/
theorem q45ResWV_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWV F) : Q45ResWU F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ((Or.inl h))
  · exact Or.inr (Or.inr ((Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr ((Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Or.inl h.1)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))))))))

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWV`. -/
theorem q45_resV (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWV F := by
  rcases q45_resU F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resV_local F h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the face-plane view, Rupert form**: as `OpenSpecialU` with `Q45ResWV` (the corner
ties `T-B2`, `T-C2` cut down to the points where the face-plane view `(bB2, N3, -e4)`, resp. its mirror, fails) in
place of `Q45ResWU`. -/
def OpenSpecialV : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWV F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialU → OpenSpecialV` (`q45ResWV_sub`). -/
theorem openSpecialV_of_openSpecialU (h : OpenSpecialU) : OpenSpecialV :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWV_sub hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialV`. -/
theorem hole24_offOB1_V {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialV) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resV F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (face-plane view form) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_V (h1 : OpenOB1) (h2 : OpenSpecialV) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_V hH hO h2

/-! ### The J0 chord with a depth-separated pair on the adjacent S2 ties (job OSPEC7)

On an adjacent S2 pair (`5 2` or `6 4` orthogonal to the face plane of `0345`) the tied rim depths break the
injectivity that `J0Chord` needs, and the lex tilt `J0TiltOK` fails on some of these points.  The slide's
depth-separated branch does not need injective depths: with a `DepthSepAt` pair of the rim `6 4 5 2` at the core's
views `B + ε D` (`J0DSEv`; sampled: the pair `[2, 6]` with corner `4` on the tie `5 2`, corner `5` on the tie `6 4`) and
the far feature off the chord (`J0FarOff`), the J0 chord closes the point (`isRupert_of_j0Tests_ds`; the cores
`q45_*_j0ww` give the rim tests `J0Tests` at a view that also satisfies the eventual `DepthSepAt`).  The conclusion
is `IsRupert`, not `LexAny`. -/

/-- The J0 chord with a depth-separated pair applies at the core base `(B, D)`. -/
def J0DSOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (B D : ℝ³) : Prop := J0DSEv x B D ∧ J0FarOff F

def ResJ0aX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0aU F s ∧ ¬ J0DSOK F (x 5 - x 0) (x 4 - x 0)
def ResJ0bX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop :=
  ResJ0bU F s ∧ ¬ J0DSOK F (x 3 - x 4) (x 4 - x 0)
def ResJ0cX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0cU F t ∧ ¬ J0DSOK F (x 4 - x 0) (x 5 - x 0)
def ResJ0dX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  ResJ0dU F t ∧ ¬ J0DSOK F (x 3 - x 5) (x 5 - x 0)

/-- `Q45ResSTV` after the depth-separated J0 chord. -/
def Q45ResSTX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallU F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aX F s ∨ ResB2V F s ∨ ResJ0bX F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cX F t ∨ ResC2V F t ∨ ResJ0dX F t

/-- The branch-tagged residue after the depth-separated J0 chord. -/
def Q45ResWX {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTX F s t

/-- **The depth-separated J0 chord shrinks the J0 pieces**: a point of `Q45ResSTV` is Rupert or in `Q45ResSTX`. -/
theorem q45_resX_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (s t : ℝ) (hs0 : 0 < s) (ht : 0 < t) (hst : 1 < s + t)
    (hdecomp : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTV F s t) :
    IsRupert (univ.image x) ∨ Q45ResSTX F s t := by
  have both : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 → Q45ResSTX F s t :=
    fun hw => Or.inl (Or.inr (Or.inr (Or.inr hw)))
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · -- J0a
    by_cases hD : J0DSOK F (x 5 - x 0) (x 4 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hD⟩))))
    obtain ⟨⟨⟨hk, hs, h6, -⟩, -⟩, -⟩ := h
    have h6lo : min ⟪x 6, x 5 - x 0⟫ ⟪x 5, x 5 - x 0⟫ < max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ :=
      lt_of_le_of_lt (min_le_left _ _) h6
    have ha5 : ⟪F.N 5, x 5 - x 0⟫ < 0 ∨ (⟪F.N 5, x 5 - x 0⟫ = 0 ∧ ⟪F.N 5, x 4 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 5 h5 with h | hw
      · exact Or.inl h
      · by_cases hw4 : oblX0 x 4 = 1
        · exact Or.inr (Or.inr ⟨hw4, hw⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 4 h4).resolve_right hw4⟩)
    rcases ha5 with ha5 | ha5 | hw
    rotate_left 2
    · exact Or.inr (both hw)
    all_goals
      obtain ⟨u, ρ, -, -, -, -, -, htest, hPu⟩ := q45_Kplus_s_le_one_j0ww F
        (by first | exact Or.inl ha5 | exact Or.inr ha5) s t hs0 ht hst hdecomp hk hs h6lo
        (fun u => ∃ a c : ZMod 4, DepthSepAt (fun i => x (quad 6 4 5 2 i)) u a c) hD.1.eventually
      exact Or.inl (isRupert_of_j0Tests_ds F htest hPu hD.2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · -- J0b
    by_cases hD : J0DSOK F (x 3 - x 4) (x 4 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hD⟩))))))
    obtain ⟨⟨⟨hk, hs, h6, -⟩, -⟩, -⟩ := h
    rcases sgn_34 F h4 h5 hs ht hdecomp with ha34 | hw
    · obtain ⟨u, ρ, -, -, -, -, -, htest, hPu⟩ := q45_Kplus_s_gt_one_j0ww F ha34 s t hs0 ht hst hdecomp hk hs h6
        (fun u => ∃ a c : ZMod 4, DepthSepAt (fun i => x (quad 6 4 5 2 i)) u a c) hD.1.eventually
      exact Or.inl (isRupert_of_j0Tests_ds F htest hPu hD.2)
    · exact Or.inr (both hw)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · -- J0c
    by_cases hD : J0DSOK F (x 4 - x 0) (x 5 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hD⟩))))))))))
    obtain ⟨⟨⟨hk, ht1, h2, -⟩, -⟩, -⟩ := h
    have h2lo : min ⟪x 4, x 4 - x 0⟫ ⟪x 2, x 4 - x 0⟫ < max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ :=
      lt_of_le_of_lt (min_le_right _ _) h2
    have ha4 : ⟪F.N 5, x 4 - x 0⟫ < 0 ∨ (⟪F.N 5, x 4 - x 0⟫ = 0 ∧ ⟪F.N 5, x 5 - x 0⟫ < 0) ∨
        (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1) := by
      rcases sgn_a F 4 h4 with h | hw
      · exact Or.inl h
      · by_cases hw5 : oblX0 x 5 = 1
        · exact Or.inr (Or.inr ⟨hw, hw5⟩)
        · exact Or.inr (Or.inl ⟨n5_zero F hw, (sgn_a F 5 h5).resolve_right hw5⟩)
    rcases ha4 with ha4 | ha4 | hw
    rotate_left 2
    · exact Or.inr (both hw)
    all_goals
      obtain ⟨u, ρ, -, -, -, -, -, htest, hPu⟩ := q45_Kminus_t_le_one_j0ww F
        (by first | exact Or.inl ha4 | exact Or.inr ha4) s t hs0 ht hst hdecomp hk ht1 h2lo
        (fun u => ∃ a c : ZMod 4, DepthSepAt (fun i => x (quad 6 4 5 2 i)) u a c) hD.1.eventually
      exact Or.inl (isRupert_of_j0Tests_ds F htest hPu hD.2)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · -- J0d
    by_cases hD : J0DSOK F (x 3 - x 5) (x 5 - x 0)
    swap
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h, hD⟩))))))))))))
    obtain ⟨⟨⟨hk, ht1, h2, -⟩, -⟩, -⟩ := h
    have h2' : min ⟪x 4, x 3 - x 5⟫ ⟪x 2, x 3 - x 5⟫ < max ⟪x 6, x 3 - x 5⟫ ⟪x 5, x 3 - x 5⟫ := by
      rw [min_comm]; exact h2
    rcases sgn_35 F h4 h5 hs0 ht1 hdecomp with ha35 | hw
    · obtain ⟨u, ρ, -, -, -, -, -, htest, hPu⟩ := q45_Kminus_t_gt_one_j0ww F ha35 s t hs0 ht hst hdecomp hk ht1 h2'
        (fun u => ∃ a c : ZMod 4, DepthSepAt (fun i => x (quad 6 4 5 2 i)) u a c) hD.1.eventually
      exact Or.inl (isRupert_of_j0Tests_ds F htest hPu hD.2)
    · exact Or.inr (both hw)

/-- `Q45ResWX ⊆ Q45ResWV`. -/
theorem q45ResWX_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWX F) : Q45ResWV F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.1)))))))))))

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWX`. -/
theorem q45_resX (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWX F := by
  rcases q45_resV F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resX_local F h4 h5 s t hs0 ht hst hd h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the depth-separated J0 chord, Rupert form**: as `OpenSpecialV` with `Q45ResWX`
(the J0 pieces cut down further to the points where `J0DSOK` fails at the core base) in place of `Q45ResWV`. -/
def OpenSpecialX : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWX F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialV → OpenSpecialX` (`q45ResWX_sub`). -/
theorem openSpecialX_of_openSpecialV (h : OpenSpecialV) : OpenSpecialX :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWX_sub hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialX`. -/
theorem hole24_offOB1_X {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialX) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resX F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (depth-separated J0 chord form) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_X (h1 : OpenOB1) (h2 : OpenSpecialX) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_X hH hO h2

/-! ### The wall view on the walls `a4 = 1`, `a5 = 1` (job OSPEC7)

On the wall `a4 = 1` the corner cell `C1` loses the sign of `126`; the 3-level view `(x 0 - x 4, x 2 - x 6, x 0 - x 5)`
(Q45W4View.lean, rim `0 5 2 6`) decides `126` in its own plane and is a lex cell whenever `W4ViewOK F`; on `a5 = 1`
its mirror `W4ViewOK (Sym.sym24 F)`.  Mechanism of two of its four conditions (`w4_up5_of_wall`, `w4_dn6_of_t`):
`126` is up on the wall `a4 = 1` off the double wall (`a5 > 1`), `235` is down for `t < 1` (the corner
sub-branch `K-`, `t < 1`, `h2hi`).  The walls of `ResWallU` keep the points where both views fail. -/

/-- `126` is up in the wall view on `a4 = 1` off the double wall. -/
theorem w4_up5_of_wall (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h5 : 1 < oblX0 x 5) : W4Up F 5 := by
  have e1 : ⟪F.N 5, x 0 - x 4⟫ = 0 := by
    rw [← neg_sub, inner_neg_right, n5_zero F hw4, neg_zero]
  have e2 : ⟪F.N 5, x 2 - x 6⟫ = 0 := by
    rw [F.inner_sub 5 2 6, F.zero 5 2 (by decide), F.zero 5 6 (by decide)]; ring
  have e3 := (sgn_a F 5 h5.le).resolve_right h5.ne'
  right; refine ⟨e1, Or.inr ⟨e2, ?_⟩⟩
  rw [← neg_sub, inner_neg_right]; linarith

/-- `235` is down in the wall view for `t < 1` (`x 3 - x 0 = s e4 + t e5`, `s > 0`): `x 0` is farther from the edge
line `3 5` of the face `0345` than `x 4`. -/
theorem w4_dn6_of_t (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht1 : t < 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : W4Dn F 6 := by
  have h3 := congrArg (fun v => ⟪F.N 6, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide),
    F.zero 6 5 (by decide)] at h3
  have hA : 0 < -F.f 6 (x 0) := by linarith [F.neg 6 0 (by decide)]
  have hB : 0 < F.f 6 (x 4) - F.f 6 (x 0) := by
    by_contra hB
    push Not at hB
    nlinarith
  left
  rw [F.inner_sub 6 0 4]; linarith

/-- `ResWallU` where both wall views fail. -/
def ResWallY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallU F s t ∧ ¬ W4ViewOK F ∧ ¬ W4ViewOK (Sym.sym24 F)

/-- `Q45ResSTX` after the wall views. -/
def Q45ResSTY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallY F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aX F s ∨ ResB2V F s ∨ ResJ0bX F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cX F t ∨ ResC2V F t ∨ ResJ0dX F t

/-- The branch-tagged residue after the wall views. -/
def Q45ResWY {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTY F s t

/-- **The wall views shrink the walls**: a point of `Q45ResSTX` is `LexAny` or in `Q45ResSTY`. -/
theorem q45_resY_local (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Q45ResSTX F s t) :
    Gen.LexAny F ∨ Q45ResSTY F s t := by
  rcases h with h | h
  · by_cases hA : W4ViewOK F
    · exact Or.inl (lexAny_of_w4View F hA)
    by_cases hB : W4ViewOK (Sym.sym24 F)
    · exact Or.inl (lexAny_of_w4View_sym F hB)
    exact Or.inr (Or.inl ⟨h, hA, hB⟩)
  · exact Or.inr (Or.inr h)

/-- `Q45ResWY ⊆ Q45ResWX`. -/
theorem q45ResWY_sub {F : S0xFac 9 s0x_S24 x} (h : Q45ResWY F) : Q45ResWX F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h
  · exact Or.inl h.1
  · exact Or.inr h

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWY`. -/
theorem q45_resY (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWY F := by
  rcases q45_resX F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resY_local F h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the wall views, Rupert form**: as `OpenSpecialX` with `Q45ResWY` (the walls cut
down to the points where both wall views fail) in place of `Q45ResWX`. -/
def OpenSpecialY : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWY F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialX → OpenSpecialY` (`q45ResWY_sub`). -/
theorem openSpecialY_of_openSpecialX (h : OpenSpecialX) : OpenSpecialY :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWY_sub hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialY`. -/
theorem hole24_offOB1_Y {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialY) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resY F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (wall view form) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_Y (h1 : OpenOB1) (h2 : OpenSpecialY) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_Y hH hO h2


/-! ### The wall view from branch hypotheses (job OSPEC8)

All four conditions of `W4ViewOK` hold in the corner sub-branch `K-, t < 1, h2hi` on `a4 = 1 < a5` off the tie
`T-C1` (`w4ViewOK_of_hi`; mirror `w4ViewOK_sym_of_hi`).  Mechanism: on the wall `x 4 - x 0 = b4 (x 2 - x 1) + c4 (x 6 -
x 1)` (oblique coordinates at `1`), so the facet `236` has `f7(x 4) - f7(x 0) = -(b4 + c4) f7(x 1) > 0`
(`w4_dn7_of_wall`); the facet `046` puts `x 5` below it, `M = b5 c4 - b4 c5 - b4 (a5 - 1) > 0` (`w4_M_pos`), which
forces `f3(x 2) < f3(x 1) < f3(x 6)` for `a5 > 1` (`w4_dn3_of_wall`: the S3 tie never meets the wall `a4 = 1` off the
double wall); and `e4` lies in the cone of `x 5 - x 0, x 6 - x 0, x 6 - x 2` (`w4_cone`, Farkas certificate with
coefficients `L = b4 + c4`, `L (a5 - 1)`, `M`), so with `⟪x 6 - x 2, e4⟫ ≤ 0` (`h2hi`) the vertex `x 0` is strictly
above `x 5` or `x 6` at level 1, while `x 2` is strictly below one of them off the tie (`w4_robUni_of_hi`).
`ResWallZ` / `Q45ResWZ` / `OpenSpecialZ` state the walls with the corner sub-branches cut to `s = 1` / `t = 1`, the
double wall or the corner tie; on the corner they equal `ResWallY` / `Q45ResWY` / `OpenSpecialY`. -/

/-- On the wall `a4 = 1` the facet `046` puts `x 5` below it: `b5 c4 - b4 c5 > b4 (a5 - 1)` (oblique coordinates). -/
theorem w4_M_pos (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) :
    oblX2 x 4 * (oblX0 x 5 - 1) < oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have e44 := M4.fac_eval F 4 4
  have e45 := M4.fac_eval F 4 5
  rw [F.zero 4 0 (by decide), F.zero 4 4 (by decide), F.zero 4 6 (by decide), hw4] at e44
  rw [F.zero 4 0 (by decide), F.zero 4 6 (by decide)] at e45
  have h5 := F.neg 4 5 (by decide)
  have h1 := F.neg 4 1 (by decide)
  -- b4 (G2 - G1) = c4 G1
  have k : oblX2 x 4 * (F.f 4 (x 2) - F.f 4 (x 1)) = oblX6 x 4 * F.f 4 (x 1) := by linarith
  have k2 : oblX2 x 4 * F.f 4 (x 5) =
      F.f 4 (x 1) * (oblX2 x 4 * (1 - oblX0 x 5) + oblX2 x 5 * oblX6 x 4 - oblX6 x 5 * oblX2 x 4) := by
    rw [e45]; linear_combination oblX2 x 5 * k
  have : oblX2 x 4 * F.f 4 (x 5) < 0 := mul_neg_of_pos_of_neg hb4 h5
  have : 0 < oblX2 x 4 * (1 - oblX0 x 5) + oblX2 x 5 * oblX6 x 4 - oblX6 x 5 * oblX2 x 4 := by
    by_contra hc; push Not at hc; nlinarith
  linarith

/-- **`0345` is down in the wall view** on `a4 = 1` off the double wall: `f3(x 2) < f3(x 6)`. -/
theorem w4_dn3_of_wall (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h5 : 1 < oblX0 x 5) : W4Dn F 3 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hM := w4_M_pos F hw4
  have e34 := M4.fac_eval F 3 4
  have e35 := M4.fac_eval F 3 5
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), hw4] at e34
  rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide)] at e35
  have h1 := F.neg 3 1 (by decide)
  set P := F.f 3 (x 2) - F.f 3 (x 1)
  set Q := F.f 3 (x 6) - F.f 3 (x 1)
  have k1 : oblX2 x 4 * P + oblX6 x 4 * Q = 0 := by linarith
  -- D Q = b4 F1 (a5 - 1), D = b4 c5 - b5 c4 < 0
  have k2 : (oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4) * Q =
      oblX2 x 4 * F.f 3 (x 1) * (oblX0 x 5 - 1) := by
    linear_combination (-oblX2 x 4) * e35 - oblX2 x 5 * k1
  have hD : oblX2 x 4 * oblX6 x 5 - oblX2 x 5 * oblX6 x 4 < 0 := by nlinarith
  have hR : oblX2 x 4 * F.f 3 (x 1) * (oblX0 x 5 - 1) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb4 h1) (by linarith)
  have hQ : 0 < Q := by
    by_contra hc; push Not at hc; nlinarith
  have hP : P < 0 := by nlinarith
  have e1 : ⟪F.N 3, x 0 - x 4⟫ = 0 := by
    rw [F.inner_sub 3 0 4, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  right
  refine ⟨by rw [e1, neg_zero], Or.inl ?_⟩
  rw [F.inner_sub 3 2 6]; linarith

/-- **`236` is down in the wall view** on `a4 = 1` (level 1: `f7(x 4) - f7(x 0) = -(b4 + c4) f7(x 1) > 0`). -/
theorem w4_dn7_of_wall (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) : W4Dn F 7 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have e74 := M4.fac_eval F 7 4
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide), hw4] at e74
  have h1 := F.neg 7 1 (by decide)
  left
  rw [F.inner_sub 7 0 4]; nlinarith

/-- **The cone identity of the wall view** (`a4 = 1`): `S |e4|² = L ⟪x5-x0,e4⟫ + L (a5-1) ⟪x6-x0,e4⟫ + M ⟪x6-x2,e4⟫`
with `S = a5 + b5 + c5 - 1`, `L = b4 + c4`, `M = b5 c4 - b4 c5 - b4 (a5 - 1)`: `e4` lies in the cone of
`x5 - x0, x6 - x0, x6 - x2` (Farkas certificate of the above pair of the rim `0 5 2 6`). -/
theorem w4_cone (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (w : ℝ³) :
    (oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1) * ⟪x 4 - x 0, w⟫ =
      (oblX2 x 4 + oblX6 x 4) * ⟪x 5 - x 0, w⟫ + (oblX2 x 4 + oblX6 x 4) * (oblX0 x 5 - 1) * ⟪x 6 - x 0, w⟫ +
        (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 - oblX2 x 4 * (oblX0 x 5 - 1)) * ⟪x 6 - x 2, w⟫ := by
  have T := M4.type24OfFac F
  have r4 := T.rep 4
  have r5 := T.rep 5
  rw [hw4] at r4
  have d4 : x 4 - x 0 = oblX2 x 4 • (x 2 - x 1) + oblX6 x 4 • (x 6 - x 1) := by
    rw [r4]; module
  have d5 : x 5 - x 0 = (oblX0 x 5 - 1) • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + oblX6 x 5 • (x 6 - x 1) := by
    rw [r5]; module
  have d6 : x 6 - x 0 = (x 6 - x 1) - (x 0 - x 1) := by abel
  have d62 : x 6 - x 2 = (x 6 - x 1) - (x 2 - x 1) := by abel
  rw [d4, d5, d6, d62]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  ring

open Minimality.LexCell in
/-- **The rim `0 5 2 6` is `RobUniLex` in the wall view** on `a4 = 1` in the corner sub-branch `h2hi` off the tie
`T-C1`: `x 2` is strictly below `x 5` or `x 6` at level 1 (`h2hi`, not the tie) and `x 0` strictly above `x 5` or
`x 6` at level 1 (`w4_cone`: `e4` is in the cone of `x5 - x0, x6 - x0, x6 - x2`, and `⟪x6 - x2, e4⟫ ≤ 0`). -/
theorem w4_robUni_of_hi (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h5 : 1 ≤ oblX0 x 5)
    (hhi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫) (hnt : ¬ Q45TieLocusC1 x) :
    RobUniLex (w4Z F rimW4) := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hb5 : 0 < oblX2 x 5 := T.X2_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hM := w4_M_pos F hw4
  have hc := w4_cone F hw4 (x 4 - x 0)
  have h65 := le_max_left ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫
  have h55 := le_max_right ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫
  have hne : x 4 ≠ x 0 := by
    intro h; have := F.neg 0 4 (by decide); rw [h, F.zero 0 0 (by decide)] at this; exact lt_irrefl _ this
  have hpos : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
  have h62 : ⟪x 6 - x 2, x 4 - x 0⟫ ≤ 0 := by rw [inner_sub_left]; linarith
  -- the above pair: x 0 strictly above x 5 or x 6 at level 1
  have hup : 0 < ⟪x 5 - x 0, x 4 - x 0⟫ ∨ 0 < ⟪x 6 - x 0, x 4 - x 0⟫ := by
    by_contra hh
    push Not at hh
    obtain ⟨k5, k6⟩ := hh
    have hL : 0 < oblX2 x 4 + oblX6 x 4 := by linarith
    have t1 : (oblX2 x 4 + oblX6 x 4) * ⟪x 5 - x 0, x 4 - x 0⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL.le k5
    have t2 : (oblX2 x 4 + oblX6 x 4) * (oblX0 x 5 - 1) * ⟪x 6 - x 0, x 4 - x 0⟫ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL.le (by linarith)) k6
    have t3 : (oblX2 x 5 * oblX6 x 4 - oblX2 x 4 * oblX6 x 5 - oblX2 x 4 * (oblX0 x 5 - 1)) *
        ⟪x 6 - x 2, x 4 - x 0⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h62
    have hS : 0 < oblX0 x 5 + oblX2 x 5 + oblX6 x 5 - 1 := by linarith
    have := mul_pos hS hpos
    linarith
  -- the below pair: x 2 strictly below x 5 or x 6 at level 1
  have hdn : ⟪x 5, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ ∨ ⟪x 6, x 4 - x 0⟫ < ⟪x 2, x 4 - x 0⟫ := by
    by_contra hh
    push Not at hh
    exact hnt ⟨le_antisymm hh.1 (by linarith), le_antisymm (by linarith) (by linarith)⟩
  have lv : ∀ a b : Fin 7, ⟪x b, x 0 - x 4⟫ - ⟪x a, x 0 - x 4⟫ = ⟪x a, x 4 - x 0⟫ - ⟪x b, x 4 - x 0⟫ := by
    intro a b; rw [← neg_sub (x 4) (x 0), inner_neg_right, inner_neg_right]; ring
  apply robUniLex_four_of_mixed
  · rcases hdn with h | h
    · refine ⟨(2, 1), by decide, Or.inl ?_⟩
      show 0 < ⟪x 5, x 0 - x 4⟫ - ⟪x 2, x 0 - x 4⟫
      rw [lv]; linarith
    · refine ⟨(2, 3), by decide, Or.inl ?_⟩
      show 0 < ⟪x 6, x 0 - x 4⟫ - ⟪x 2, x 0 - x 4⟫
      rw [lv]; linarith
  · rcases hup with h | h
    · refine ⟨(0, 1), by decide, Or.inl ?_⟩
      show 0 < ⟪x 0, x 0 - x 4⟫ - ⟪x 5, x 0 - x 4⟫
      rw [lv, ← inner_sub_left]; linarith [show ⟪x 5 - x 0, x 4 - x 0⟫ = -⟪x 0 - x 5, x 4 - x 0⟫ by
        rw [← inner_neg_left, neg_sub]]
    · refine ⟨(0, 3), by decide, Or.inl ?_⟩
      show 0 < ⟪x 0, x 0 - x 4⟫ - ⟪x 6, x 0 - x 4⟫
      rw [lv, ← inner_sub_left]; linarith [show ⟪x 6 - x 0, x 4 - x 0⟫ = -⟪x 0 - x 6, x 4 - x 0⟫ by
        rw [← inner_neg_left, neg_sub]]

/-- **The wall view from branch hypotheses only**: on `a4 = 1 < a5`, `t < 1`, in the corner sub-branch `h2hi` off
the tie `T-C1`, `W4ViewOK F` holds. -/
theorem w4ViewOK_of_hi (F : S0xFac 9 s0x_S24 x) (hw4 : oblX0 x 4 = 1) (h5 : 1 < oblX0 x 5) {s t : ℝ}
    (hs0 : 0 < s) (ht1 : t < 1) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hhi : max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫) (hnt : ¬ Q45TieLocusC1 x) : W4ViewOK F :=
  ⟨w4_dn3_of_wall F hw4 h5, w4_up5_of_wall F hw4 h5, w4_dn6_of_t F hs0 ht1 hdec, w4_dn7_of_wall F hw4,
    w4_robUni_of_hi F hw4 h5.le hhi hnt⟩

/-- **The mirror form** (`a5 = 1 < a4`, `s < 1`, the corner sub-branch `h6hi` off the tie `T-B1`): `W4ViewOK` of the
mirrored solid (`π = (2 6)(4 5)`), i.e. the view `(x 0 - x 5, x 6 - x 2, x 0 - x 4)` of `x`. -/
theorem w4ViewOK_sym_of_hi (F : S0xFac 9 s0x_S24 x) (hw5 : oblX0 x 5 = 1) (h4 : 1 < oblX0 x 4) {s t : ℝ}
    (ht0 : 0 < t) (hs1 : s < 1) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (hhi : max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫) (hnt : ¬ Q45TieLocusB1 x) :
    W4ViewOK (Sym.sym24 F) := by
  refine w4ViewOK_of_hi (Sym.sym24 F) (s := t) (t := s) ?_ ?_ ht0 hs1 ?_ ?_ ?_
  · rw [Sym.oblX0_comp_pi24]; simpa using hw5
  · rw [Sym.oblX0_comp_pi24]; simpa using h4
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
    rwa [max_comm]
  · simp only [Q45TieLocusC1, Function.comp_apply, Sym.pi24_0, Sym.pi24_2, Sym.pi24_4, Sym.pi24_5, Sym.pi24_6]
    rintro ⟨h1, h2⟩
    exact hnt ⟨h2.symm, h1.symm⟩

/-- `ResWallY` with the corner sub-branches of the walls cut to their exact failure set: on the wall of `K+, s ≤ 1`
(`a5 = 1`) in `h6hi` only `s = 1`, the double wall or the tie `T-B1` stay (`w4ViewOK_sym_of_hi`); on the wall of
`K-, t ≤ 1` (`a4 = 1`) in `h2hi` only `t = 1`, the double wall or `T-C1` (`w4ViewOK_of_hi`).  Both wall views fail. -/
def ResWallZ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ((kOm x < 0 ∧ s ≤ 1 ∧ oblX0 x 5 = 1 ∧
      ((max ⟪x 4, x 5 - x 0⟫ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∧
          (s = 1 ∨ oblX0 x 4 = 1 ∨ Q45TieLocusB1 x)) ∨
        (J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 5 - x 0) (x 4 - x 0)) (J0MidLex x (x 5 - x 0) (x 4 - x 0)) ∧
          ¬ J0TiltOK F (x 5 - x 0) (x 4 - x 0)))) ∨
    (0 < kOm x ∧ t ≤ 1 ∧ oblX0 x 4 = 1 ∧
      ((max ⟪x 6, x 4 - x 0⟫ ⟪x 5, x 4 - x 0⟫ ≤ ⟪x 2, x 4 - x 0⟫ ∧
          (t = 1 ∨ oblX0 x 5 = 1 ∨ Q45TieLocusC1 x)) ∨
        (J0FailT F (Q45S2LocusJ0_e5 x) (Q45S2AdjJ0 x (x 4 - x 0) (x 5 - x 0)) (J0MidLex x (x 4 - x 0) (x 5 - x 0)) ∧
          ¬ J0TiltOK F (x 4 - x 0) (x 5 - x 0)))) ∨
    (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1)) ∨
    (oblX0 x 4 = 1 ∧ oblX0 x 5 = 1)) ∧
  ¬ W4ViewOK F ∧ ¬ W4ViewOK (Sym.sym24 F)

/-- `ResWallY = ResWallZ` on the corner (`a4, a5 ≥ 1`, `s, t > 0`): the corner sub-branches of the walls fail the
wall view only at `s = 1` / `t = 1`, the double wall or the corner tie. -/
theorem resWallZ_of_Y (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : ResWallY F s t) :
    ResWallZ F s t := by
  obtain ⟨hU, hA, hB⟩ := h
  refine ⟨?_, hA, hB⟩
  rcases hU with ⟨hk, hs, hw, hhi | hj⟩ | ⟨hk, ht, hw, hhi | hj⟩ | h | h
  · refine Or.inl ⟨hk, hs, hw, Or.inl ⟨hhi, ?_⟩⟩
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    exact hB (w4ViewOK_sym_of_hi F hw (lt_of_le_of_ne h4 (Ne.symm c2)) ht0 (lt_of_le_of_ne hs c1) hdec hhi c3)
  · exact Or.inl ⟨hk, hs, hw, Or.inr hj⟩
  · refine Or.inr (Or.inl ⟨hk, ht, hw, Or.inl ⟨hhi, ?_⟩⟩)
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2, c3⟩ := hc
    exact hA (w4ViewOK_of_hi F hw (lt_of_le_of_ne h5 (Ne.symm c2)) hs0 (lt_of_le_of_ne ht c1) hdec hhi c3)
  · exact Or.inr (Or.inl ⟨hk, ht, hw, Or.inr hj⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `ResWallZ ⊆ ResWallY`. -/
theorem resWallY_of_Z {F : S0xFac 9 s0x_S24 x} {s t : ℝ} (h : ResWallZ F s t) : ResWallY F s t := by
  obtain ⟨hU, hA, hB⟩ := h
  refine ⟨?_, hA, hB⟩
  rcases hU with ⟨hk, hs, hw, ⟨hhi, -⟩ | hj⟩ | ⟨hk, ht, hw, ⟨hhi, -⟩ | hj⟩ | h | h
  · exact Or.inl ⟨hk, hs, hw, Or.inl hhi⟩
  · exact Or.inl ⟨hk, hs, hw, Or.inr hj⟩
  · exact Or.inr (Or.inl ⟨hk, ht, hw, Or.inl hhi⟩)
  · exact Or.inr (Or.inl ⟨hk, ht, hw, Or.inr hj⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- `Q45ResSTY` with the walls in the explicit form `ResWallZ`. -/
def Q45ResSTZ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallZ F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aX F s ∨ ResB2V F s ∨ ResJ0bX F s ∨ ResK0 F ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cX F t ∨ ResC2V F t ∨ ResJ0dX F t

/-- The branch-tagged residue with the explicit walls. -/
def Q45ResWZ {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTZ F s t

/-- `Q45ResWY = Q45ResWZ` on the corner. -/
theorem q45ResWZ_of_Y (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) (h : Q45ResWY F) :
    Q45ResWZ F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h
  · exact Or.inl (resWallZ_of_Y F h4 h5 hs ht hd h)
  · exact Or.inr h

/-- `Q45ResWZ ⊆ Q45ResWY`. -/
theorem q45ResWY_of_Z {F : S0xFac 9 s0x_S24 x} (h : Q45ResWZ F) : Q45ResWY F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h
  · exact Or.inl (resWallY_of_Z h)
  · exact Or.inr h

/-- [OPEN] **The special piece with explicit walls, Rupert form**: `OpenSpecialY` with `Q45ResWZ` (equivalent on the
corner: `q45ResWZ_of_Y`, `q45ResWY_of_Z`; the wall view is a region lemma in the corner sub-branches). -/
def OpenSpecialZ : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWZ F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialY → OpenSpecialZ`. -/
theorem openSpecialZ_of_openSpecialY (h : OpenSpecialY) : OpenSpecialZ :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWY_of_Z hr) hF

/-- [PROVED] `OpenSpecialZ → OpenSpecialY` (the two are equivalent). -/
theorem openSpecialY_of_openSpecialZ (h : OpenSpecialZ) : OpenSpecialY :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWZ_of_Y F h4 h5 hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialZ`. -/
theorem hole24_offOB1_Z {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialZ) : IsRupert (univ.image x) :=
  hole24_offOB1_Y h hO (openSpecialY_of_openSpecialZ hS)

/-- [PROVED] Generic + special (explicit walls) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_Z (h1 : OpenOB1) (h2 : OpenSpecialZ) : Open24Rupert :=
  open24Rupert_of_split_Y h1 (openSpecialY_of_openSpecialZ h2)


/-! ### The K0 view (job OSPEC9)

On `kJ = 0` (`x 2, x 4, x 5, x 6` coplanar) the 3-level lex view `(x 0 - x 4, x 0 - x 5, N3)` is a lex cell with rim
`2 5 3 4 6` (`235` down) or `2 3 4 6` (`235` up) as soon as its rim is `RobUniLex` (`lexAny_of_k0View`).  Facet
signs: `012 016 025` up and `346` down at level 1, `046` up at level 2 (`-f4(x 5) > 0`), `0345` up at level 3
(`|N3|² > 0`), all automatic; `126` up off the wall `a4 = 1` (`k0_up5`); `235` has `s (f6(x 0) - f6(x 4)) = (1 - t)
f6(x 0)` (`k0_f6`): down for `t ≤ 1`, up for `t > 1`; `236` is down at level 1 when `a4 (t - 1) < t a5`
(`k0_dn7`): `kJ = 0` is `a5 (b4 + c4 - 1) = a4 (b5 + c5 - 1)` in oblique coordinates (`kJ_obl`), so `a5 f7(x 4) =
a4 f7(x 5)`, and `f7(x 3) = 0` gives `(f7(x 0) - f7(x 4)) (s a4 + t a5) = f7(x 0) (t a5 - a4 (t - 1))`.  The mirror
view `(x 0 - x 5, x 0 - x 4, N3)` needs `a5 (s - 1) < s a4`; one of the two always holds (`k0_h7_or`), and on
`kJ = 0 ∩ S3` both do (`k0_a45_of_s3`: `a4 = a5`).  Not derived: the rim's `RobUniLex` (`K0RU`; it fails on about
2.4 % of random `kJ = 0` points of the region, mostly where the angle `0 4 6` is obtuse, `z4 > z6`). -/

section K0
open Minimality.LexCell

/-- Rim `2 5 3 4 6` (facets `012 016 025 0345 046 126` up, `235 236 346` down). -/
def rimK5 : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def UK5 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}
def DnK5 : Finset (Fin 9) := {6, 7, 8}
/-- Rim `2 3 4 6` (facets `012 016 025 0345 046 126 235` up, `236 346` down). -/
def rimK4 : ZMod 4 → Fin 7 := ![2, 3, 4, 6]
def UK4 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6}
def DnK4 : Finset (Fin 9) := {7, 8}

theorem rimK5_cyc : S0xCycUD s0x_S24 rimK5 UK5 DnK5 := by decide
theorem rimK5_inj : Function.Injective rimK5 := by decide
theorem rimK4_cyc : S0xCycUD s0x_S24 rimK4 UK4 DnK4 := by decide
theorem rimK4_inj : Function.Injective rimK4 := by decide

/-- Facet `t` is up in the K0 view `(x 0 - x 4, x 0 - x 5, N3)`. -/
def K0Up {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LexPos3 ⟪F.N t, x 0 - x 4⟫ ⟪F.N t, x 0 - x 5⟫ ⟪F.N t, F.N 3⟫
/-- Facet `t` is down in the K0 view. -/
def K0Dn {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : Fin 9) : Prop :=
  LexPos3 (-⟪F.N t, x 0 - x 4⟫) (-⟪F.N t, x 0 - x 5⟫) (-⟪F.N t, F.N 3⟫)

/-- Lex depth triples of a rim in the K0 view. -/
noncomputable def k0Z {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {k : ℕ} (c : ZMod k → Fin 7) :
    ZMod k → ℝ × ℝ × ℝ :=
  fun i => (⟪x (c i), x 0 - x 4⟫, ⟪x (c i), x 0 - x 5⟫, ⟪x (c i), F.N 3⟫)

/-- **The K0 view condition**: `126` up, `236` down, and `235` down with the rim `2 5 3 4 6` `RobUniLex`, or `235`
up with the rim `2 3 4 6` `RobUniLex` (lex order `(x 0 - x 4, x 0 - x 5, N3)`; the other facet signs are
automatic). -/
def K0ViewOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  K0Up F 5 ∧ K0Dn F 7 ∧ ((K0Dn F 6 ∧ RobUniLex (k0Z F rimK5)) ∨ (K0Up F 6 ∧ RobUniLex (k0Z F rimK4)))

/-- A facet through `0` but not `4` is up (level 1). -/
theorem k0_up_of_mem (F : S0xFac 9 s0x_S24 x) (t : Fin 9) (h0 : (0 : Fin 7) ∈ s0x_S24 t)
    (h4 : (4 : Fin 7) ∉ s0x_S24 t) : K0Up F t := by
  left
  rw [F.inner_sub t 0 4, F.zero t 0 h0]
  linarith [F.neg t 4 h4]

/-- `346` is down (level 1). -/
theorem k0_dn8 (F : S0xFac 9 s0x_S24 x) : K0Dn F 8 := by
  left
  rw [F.inner_sub 8 0 4, F.zero 8 4 (by decide)]
  linarith [F.neg 8 0 (by decide)]

/-- `046` is up (level 2: `-f4(x 5) > 0`). -/
theorem k0_up4 (F : S0xFac 9 s0x_S24 x) : K0Up F 4 := by
  right
  refine ⟨?_, Or.inl ?_⟩
  · rw [F.inner_sub 4 0 4, F.zero 4 0 (by decide), F.zero 4 4 (by decide)]; ring
  · rw [F.inner_sub 4 0 5, F.zero 4 0 (by decide)]
    linarith [F.neg 4 5 (by decide)]

/-- `0345` is up (level 3: `|N3|² > 0`). -/
theorem k0_up3 (F : S0xFac 9 s0x_S24 x) : K0Up F 3 := by
  right
  refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · rw [F.inner_sub 3 0 4, F.zero 3 0 (by decide), F.zero 3 4 (by decide)]; ring
  · rw [F.inner_sub 3 0 5, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
  · exact real_inner_self_pos.mpr (n3_ne_zero F)

/-- **The K0 view is a lex cell** (either rim). -/
theorem lexAny_of_k0View (F : S0xFac 9 s0x_S24 x) (h : K0ViewOK F) : Gen.LexAny F := by
  obtain ⟨h5, h7, ⟨h6, hR⟩ | ⟨h6, hR⟩⟩ := h
  · refine ⟨5, inferInstance, rimK5, UK5, DnK5, x 0 - x 4, x 0 - x 5, F.N 3, by norm_num, rimK5_inj,
      rimK5_cyc, ?_, ?_, hR⟩
    · intro t ht
      simp only [UK5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [k0_up_of_mem F 0 (by decide) (by decide), k0_up_of_mem F 1 (by decide) (by decide),
        k0_up_of_mem F 2 (by decide) (by decide), k0_up3 F, k0_up4 F, h5]
    · intro t ht
      simp only [DnK5, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [h6, h7, k0_dn8 F]
  · refine ⟨4, inferInstance, rimK4, UK4, DnK4, x 0 - x 4, x 0 - x 5, F.N 3, le_refl _, rimK4_inj,
      rimK4_cyc, ?_, ?_, hR⟩
    · intro t ht
      simp only [UK4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [k0_up_of_mem F 0 (by decide) (by decide), k0_up_of_mem F 1 (by decide) (by decide),
        k0_up_of_mem F 2 (by decide) (by decide), k0_up3 F, k0_up4 F, h5, h6]
    · intro t ht
      simp only [DnK4, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [h7, k0_dn8 F]

/-- **The mirror K0 view** (`π = (2 6)(4 5)`): the view `(x 0 - x 5, x 0 - x 4, N3)` of `x`. -/
theorem lexAny_of_k0View_sym (F : S0xFac 9 s0x_S24 x) (h : K0ViewOK (Sym.sym24 F)) : Gen.LexAny F :=
  Sym.lexAny_sym F (lexAny_of_k0View (Sym.sym24 F) h)

/-! ### The facet signs from the K0 branch -/

/-- `126` is up off the wall `a4 = 1` (level 1). -/
theorem k0_up5 (F : S0xFac 9 s0x_S24 x) (h4 : 1 < oblX0 x 4) : K0Up F 5 := by
  have e := (sgn_a F 4 h4.le).resolve_right h4.ne'
  left
  rw [← neg_sub, inner_neg_right]; linarith

/-- `235` at level 1: `s (f6(x 0) - f6(x 4)) = (1 - t) f6(x 0)`, so down for `t < 1`, up for `t > 1`; at `t = 1`
level 2 (`f6(x 0) < 0`) puts it down. -/
theorem k0_f6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    s * ⟪F.N 6, x 0 - x 4⟫ = (1 - t) * F.f 6 (x 0) := by
  have h3 := congrArg (fun v => ⟪F.N 6, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 6 3 0, F.inner_sub 6 4 0, F.inner_sub 6 5 0, F.zero 6 3 (by decide),
    F.zero 6 5 (by decide)] at h3
  rw [F.inner_sub 6 0 4]; linarith

theorem k0_dn6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht1 : t ≤ 1)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : K0Dn F 6 := by
  have e := k0_f6 F hdec
  have h0 := F.neg 6 0 (by decide)
  rcases ht1.lt_or_eq with ht | rfl
  · left
    have : s * ⟪F.N 6, x 0 - x 4⟫ < 0 := by rw [e]; nlinarith
    have : ⟪F.N 6, x 0 - x 4⟫ < 0 := by
      by_contra hc; push Not at hc; nlinarith
    linarith
  · right
    have : ⟪F.N 6, x 0 - x 4⟫ = 0 := by
      have : s * ⟪F.N 6, x 0 - x 4⟫ = 0 := by rw [e]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hs0.ne'
      · exact h
    refine ⟨by rw [this, neg_zero], Or.inl ?_⟩
    rw [F.inner_sub 6 0 5, F.zero 6 5 (by decide)]; linarith

theorem k0_up6 (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (hs0 : 0 < s) (ht1 : 1 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) : K0Up F 6 := by
  have e := k0_f6 F hdec
  have h0 := F.neg 6 0 (by decide)
  left
  have : 0 < s * ⟪F.N 6, x 0 - x 4⟫ := by rw [e]; nlinarith
  by_contra hc; push Not at hc; nlinarith

/-- `kJ = 0` in oblique coordinates: `a5 (b4 + c4 - 1) = a4 (b5 + c5 - 1)` (`x 4`, `x 5` on one plane through the
edge `2 6`). -/
theorem kJ_obl (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) :
    oblX0 x 5 * (oblX2 x 4 + oblX6 x 4 - 1) = oblX0 x 4 * (oblX2 x 5 + oblX6 x 5 - 1) := by
  have T := M4.type24OfFac F
  have r4 := T.rep 4
  have r5 := T.rep 5
  have d5 : x 5 - x 6 = oblX0 x 5 • (x 0 - x 1) + oblX2 x 5 • (x 2 - x 1) + (oblX6 x 5 - 1) • (x 6 - x 1) := by
    have : x 5 - x 6 = (x 5 - x 1) - (x 6 - x 1) := by abel
    rw [this, r5]; module
  have d4 : x 4 - x 6 = oblX0 x 4 • (x 0 - x 1) + oblX2 x 4 • (x 2 - x 1) + (oblX6 x 4 - 1) • (x 6 - x 1) := by
    have : x 4 - x 6 = (x 4 - x 1) - (x 6 - x 1) := by abel
    rw [this, r4]; module
  have d2 : x 2 - x 6 = (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (-1 : ℝ) • (x 6 - x 1) := by module
  have hf := M4.det3_frame x (oblX0 x 5) (oblX2 x 5) (oblX6 x 5 - 1) 0 1 (-1) (oblX0 x 4) (oblX2 x 4)
    (oblX6 x 4 - 1)
  rw [← d5, ← d2, ← d4, hkJ] at hf
  have h1 : (1 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) = x 0 - x 1 := by module
  have h2 : (0 : ℝ) • (x 0 - x 1) + (1 : ℝ) • (x 2 - x 1) + (0 : ℝ) • (x 6 - x 1) = x 2 - x 1 := by module
  have h6 : (0 : ℝ) • (x 0 - x 1) + (0 : ℝ) • (x 2 - x 1) + (1 : ℝ) • (x 6 - x 1) = x 6 - x 1 := by module
  have hO := M4.det3_frame x 1 0 0 0 1 0 0 0 1
  rw [h1, h2, h6] at hO
  have hD : det24 x ≠ 0 := by
    intro h0; apply omega_ne_zero F; rw [hO, h0]; ring
  have := (mul_eq_zero.mp hf.symm).resolve_right hD
  linarith

/-- **`236` is down in the K0 view** on `kJ = 0` when `a4 (t - 1) < t a5` (level 1): with `a5 f7(x 4) = a4 f7(x 5)`
(`kJ_obl`) and `f7(x 3) = 0`, `(f7(x 0) - f7(x 4)) (s a4 + t a5) = f7(x 0) (t a5 - a4 (t - 1))`. -/
theorem k0_dn7 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 0 < oblX0 x 4) (h5 : 0 < oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h7 : oblX0 x 4 * (t - 1) < t * oblX0 x 5) :
    K0Dn F 7 := by
  have hk := kJ_obl F hkJ
  have e74 := M4.fac_eval F 7 4
  have e75 := M4.fac_eval F 7 5
  rw [F.zero 7 2 (by decide), F.zero 7 6 (by decide)] at e74 e75
  have h3 := congrArg (fun v => ⟪F.N 7, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h3
  rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.inner_sub 7 5 0, F.zero 7 3 (by decide)] at h3
  have hQ := F.neg 7 0 (by decide)
  -- a5 f7(x4) = a4 f7(x5)
  have hp : oblX0 x 5 * F.f 7 (x 4) = oblX0 x 4 * F.f 7 (x 5) := by
    rw [e74, e75]; linear_combination (-F.f 7 (x 1)) * hk
  have key : (F.f 7 (x 0) - F.f 7 (x 4)) * (s * oblX0 x 4 + t * oblX0 x 5) =
      F.f 7 (x 0) * (t * oblX0 x 5 - oblX0 x 4 * (t - 1)) := by
    linear_combination oblX0 x 4 * h3 - t * hp
  have hA : 0 < s * oblX0 x 4 + t * oblX0 x 5 := by positivity
  have hneg : (F.f 7 (x 0) - F.f 7 (x 4)) * (s * oblX0 x 4 + t * oblX0 x 5) < 0 := by
    rw [key]; exact mul_neg_of_neg_of_pos hQ (by linarith)
  left
  rw [F.inner_sub 7 0 4]
  by_contra hc; push Not at hc; nlinarith

/-- On `kJ = 0 ∩ S3` (`f3(x 2) = f3(x 6)`) in the corner `a4 ≥ 1`: `a4 = a5` (`x 4 - x 5` is parallel to `126`). -/
theorem k0_a45_of_s3 (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4) : oblX0 x 4 = oblX0 x 5 := by
  have T := M4.type24OfFac F
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hk := kJ_obl F hkJ
  have e34 := M4.fac_eval F 3 4
  have e35 := M4.fac_eval F 3 5
  rw [F.zero 3 0 (by decide), F.zero 3 4 (by decide), hS3] at e34
  rw [F.zero 3 0 (by decide), F.zero 3 5 (by decide), hS3] at e35
  have hG := F.neg 3 6 (by decide)
  have hP := F.neg 3 1 (by decide)
  have hPne : F.f 3 (x 1) ≠ 0 := hP.ne
  have k1 : F.f 3 (x 1) * ((oblX2 x 5 + oblX6 x 5) - (oblX2 x 4 + oblX6 x 4) -
      (oblX0 x 4 * (oblX2 x 5 + oblX6 x 5) - oblX0 x 5 * (oblX2 x 4 + oblX6 x 4))) = 0 := by
    linear_combination (oblX2 x 4 + oblX6 x 4) * e35 - (oblX2 x 5 + oblX6 x 5) * e34
  have E1 := (mul_eq_zero.mp k1).resolve_left hPne
  have hd : (oblX0 x 4 - oblX0 x 5) * (oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1) = 0 := by
    linear_combination (oblX0 x 4 - 1) * hk - oblX0 x 4 * E1
  have hpos : 0 < oblX0 x 4 + oblX2 x 4 + oblX6 x 4 - 1 := by linarith
  have := (mul_eq_zero.mp hd).resolve_right hpos.ne'
  linarith

/-- The rim condition of the K0 view at the decomposition `t`: rim `2 5 3 4 6` for `t ≤ 1`, `2 3 4 6` for `t > 1`. -/
def K0RU {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  (t ≤ 1 → RobUniLex (k0Z F rimK5)) ∧ (1 < t → RobUniLex (k0Z F rimK4))

/-- **The K0 view from branch hypotheses**: on `kJ = 0` off the wall `a4 = 1`, with `a4 (t - 1) < t a5`, the K0 view
holds as soon as its rim is `RobUniLex`. -/
theorem k0ViewOK_of (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h4 : 1 < oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h7 : oblX0 x 4 * (t - 1) < t * oblX0 x 5)
    (hR : K0RU F t) : K0ViewOK F := by
  refine ⟨k0_up5 F h4, k0_dn7 F hkJ (by linarith) (by linarith) hs0 ht0 hdec h7, ?_⟩
  rcases le_or_gt t 1 with ht | ht
  · exact Or.inl ⟨k0_dn6 F hs0 ht hdec, hR.1 ht⟩
  · exact Or.inr ⟨k0_up6 F hs0 ht hdec, hR.2 ht⟩

/-- **The mirror form**: on `kJ = 0` off the wall `a5 = 1`, with `a5 (s - 1) < s a4`, the K0 view of the mirrored
solid (the view `(x 0 - x 5, x 0 - x 4, N3)` of `x`) holds as soon as its rim is `RobUniLex`. -/
theorem k0ViewOK_sym_of (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (h5 : 1 < oblX0 x 5) (h4 : 1 ≤ oblX0 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h7 : oblX0 x 5 * (s - 1) < s * oblX0 x 4)
    (hR : K0RU (Sym.sym24 F) s) : K0ViewOK (Sym.sym24 F) := by
  have o4 : oblX0 (x ∘ Sym.pi24) 4 = oblX0 x 5 := by rw [Sym.oblX0_comp_pi24]; simp
  have o5 : oblX0 (x ∘ Sym.pi24) 5 = oblX0 x 4 := by rw [Sym.oblX0_comp_pi24]; simp
  refine k0ViewOK_of (Sym.sym24 F) (s := t) (t := s) ?_ (by rw [o4]; exact h5) (by rw [o5]; exact h4) ht0 hs0 ?_
    (by rw [o4, o5]; exact h7) hR
  · rw [Reg.q45_det_comp_pi24]; exact hkJ
  · simp only [Function.comp_apply, Sym.pi24_0, Sym.pi24_3, Sym.pi24_4, Sym.pi24_5]
    rw [hdec]; abel

/-- One of the two `236` conditions always holds (`s, t > 0`, `s + t > 1`). -/
theorem k0_h7_or (h4 : 0 < oblX0 x 4) (h5 : 0 < oblX0 x 5) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) : oblX0 x 4 * (t - 1) < t * oblX0 x 5 ∨ oblX0 x 5 * (s - 1) < s * oblX0 x 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, c2⟩ := hc
  have ht1 : 1 < t := by
    by_contra h; push Not at h; nlinarith
  have hs1 : 1 < s := by
    by_contra h; push Not at h; nlinarith
  nlinarith [mul_pos h4 h5, mul_le_mul_of_nonneg_right c1 (by linarith : (0 : ℝ) ≤ s - 1),
    mul_le_mul_of_nonneg_left c2 (by linarith : (0 : ℝ) ≤ t)]

/-- `ResK0` where both K0 views fail, explicit: a wall `a4 = 1` or `a5 = 1`, or for each view its `236` condition
or its rim fails (on `S3` the `236` conditions hold: `k0_a45_of_s3`). -/
def ResK0K {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResK0 F ∧ (oblX0 x 4 = 1 ∨ oblX0 x 5 = 1 ∨
    ((t * oblX0 x 5 ≤ oblX0 x 4 * (t - 1) ∨ ¬ K0RU F t) ∧
      (s * oblX0 x 4 ≤ oblX0 x 5 * (s - 1) ∨ ¬ K0RU (Sym.sym24 F) s)))

/-- **The K0 views cut `ResK0`**: a point of `ResK0` is `LexAny` or in `ResK0K`. -/
theorem resK0K_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ} (hs0 : 0 < s)
    (ht0 : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : ResK0 F) :
    Gen.LexAny F ∨ ResK0K F s t := by
  by_cases hw : oblX0 x 4 = 1 ∨ oblX0 x 5 = 1
  · exact Or.inr ⟨h, hw.elim Or.inl (fun e => Or.inr (Or.inl e))⟩
  push Not at hw
  have h4' : 1 < oblX0 x 4 := lt_of_le_of_ne h4 (Ne.symm hw.1)
  have h5' : 1 < oblX0 x 5 := lt_of_le_of_ne h5 (Ne.symm hw.2)
  by_cases hA : oblX0 x 4 * (t - 1) < t * oblX0 x 5 ∧ K0RU F t
  · exact Or.inl (lexAny_of_k0View F (k0ViewOK_of F h.1 h4' h5 hs0 ht0 hdec hA.1 hA.2))
  by_cases hB : oblX0 x 5 * (s - 1) < s * oblX0 x 4 ∧ K0RU (Sym.sym24 F) s
  · exact Or.inl (lexAny_of_k0View_sym F (k0ViewOK_sym_of F h.1 h5' h4 hs0 ht0 hdec hB.1 hB.2))
  refine Or.inr ⟨h, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
  · by_contra hc; push Not at hc; exact hA ⟨by linarith [hc.1], hc.2⟩
  · by_contra hc; push Not at hc; exact hB ⟨by linarith [hc.1], hc.2⟩

end K0

/-- `Q45ResSTZ` after the K0 views. -/
def Q45ResSTK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallZ F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aX F s ∨ ResB2V F s ∨ ResJ0bX F s ∨ ResK0K F s t ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cX F t ∨ ResC2V F t ∨ ResJ0dX F t

/-- The branch-tagged residue after the K0 views. -/
def Q45ResWK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTK F s t

/-- **The K0 views shrink `ResK0`**: a point of `Q45ResSTZ` is `LexAny` or in `Q45ResSTK`. -/
theorem q45_resK_local (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) {s t : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (h : Q45ResSTZ F s t) :
    Gen.LexAny F ∨ Q45ResSTK F s t := by
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rcases resK0K_of F h4 h5 hs0 ht0 hdec h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

/-- `Q45ResWK ⊆ Q45ResWZ`. -/
theorem q45ResWZ_of_K {F : S0xFac 9 s0x_S24 x} (h : Q45ResWK F) : Q45ResWZ F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWK`. -/
theorem q45_resK (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWK F := by
  rcases q45_resY F h4 h5 with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨s, t, hs0, ht, hst, hd, h⟩ := q45ResWZ_of_Y F h4 h5 h
    rcases q45_resK_local F h4 h5 hs0 ht hd h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the K0 views, Rupert form**: `OpenSpecialZ` with `Q45ResWK` (`ResK0` cut to the
walls and the K0 rim failures, `ResK0K`) in place of `Q45ResWZ`. -/
def OpenSpecialK : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWK F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialZ → OpenSpecialK` (`q45ResWZ_of_K`). -/
theorem openSpecialK_of_openSpecialZ (h : OpenSpecialZ) : OpenSpecialK :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWZ_of_K hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialK`. -/
theorem hole24_offOB1_K {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialK) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resK F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (after the K0 views) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_K (h1 : OpenOB1) (h2 : OpenSpecialK) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_K hH hO h2


/-! ### The face-on J0 view (job OSPEC9)

The J0 residue after OSPEC7 consists of persistent double normals along `N3`: the adjacent S2 ties `64` (`x 6 - x 4`
parallel to `N3`) and `52`.  The view `(N3, bB2, x 0 - x 4)` (face-on to `0345`, then in the face plane perpendicular
to the edge `3 4` into the face, then `-e4`; `bB2` from Q45B2View.lean) is a lex cell for each of four facet patterns
(`J64ViewOK`, `lexAny_of_j64View`); its mirror `(N3, ⟨N6,N3⟩ N3 - |N3|² N6, x 0 - x 5)` takes the `52` ties
(`lexAny_of_j64View_sym`).  On a `64` tie `046` and `346` are edge-on at level 1 (`N4, N8 ⊥ x 6 - x 4`); the other
facet signs at level 1 are dihedral-type signs `⟨N t, N3⟩` (not derived here). -/

section J64
open Minimality.LexCell

/-- Rim `0 1 2 3 4` of the face-on view (facets `012 025 0345 235` up, the rest down). -/
def rimFA : ZMod 5 → Fin 7 := ![0, 1, 2, 3, 4]
def UFA : Finset (Fin 9) := {0, 2, 3, 6}
def DnFA : Finset (Fin 9) := {1, 4, 5, 7, 8}
/-- Rim `0 2 3 4` (facets `025 0345 235` up). -/
def rimFB : ZMod 4 → Fin 7 := ![0, 2, 3, 4]
def UFB : Finset (Fin 9) := {2, 3, 6}
def DnFB : Finset (Fin 9) := {0, 1, 4, 5, 7, 8}
/-- Rim `0 4 3 2 5` (facets `0345 235` up). -/
def rimFC : ZMod 5 → Fin 7 := ![0, 4, 3, 2, 5]
def UFC : Finset (Fin 9) := {3, 6}
def DnFC : Finset (Fin 9) := {0, 1, 2, 4, 5, 7, 8}
/-- Rim `0 4 3 5` (only `0345` up). -/
def rimFD : ZMod 4 → Fin 7 := ![0, 4, 3, 5]
def UFD : Finset (Fin 9) := {3}
def DnFD : Finset (Fin 9) := {0, 1, 2, 4, 5, 6, 7, 8}

theorem rimFA_cyc : S0xCycUD s0x_S24 rimFA UFA DnFA := by decide
theorem rimFA_inj : Function.Injective rimFA := by decide
theorem rimFB_cyc : S0xCycUD s0x_S24 rimFB UFB DnFB := by decide
theorem rimFB_inj : Function.Injective rimFB := by decide
theorem rimFC_cyc : S0xCycUD s0x_S24 rimFC UFC DnFC := by decide
theorem rimFC_inj : Function.Injective rimFC := by decide
theorem rimFD_cyc : S0xCycUD s0x_S24 rimFD UFD DnFD := by decide
theorem rimFD_inj : Function.Injective rimFD := by decide

/-- The face-on lex view `(N3, bB2, x 0 - x 4)` with rim `c`, up facets `U`, down facets `Dn`. -/
def FaceOnCell {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) {k : ℕ} (c : ZMod k → Fin 7) (U Dn : Finset (Fin 9)) :
    Prop :=
  (∀ t ∈ U, LexPos3 ⟪F.N t, F.N 3⟫ ⟪F.N t, bB2 F⟫ ⟪F.N t, x 0 - x 4⟫) ∧
  (∀ t ∈ Dn, LexPos3 (-⟪F.N t, F.N 3⟫) (-⟪F.N t, bB2 F⟫) (-⟪F.N t, x 0 - x 4⟫)) ∧
  RobUniLex (fun i => (⟪x (c i), F.N 3⟫, ⟪x (c i), bB2 F⟫, ⟪x (c i), x 0 - x 4⟫))

theorem lexAny_of_faceOnCell (F : S0xFac 9 s0x_S24 x) {k : ℕ} [NeZero k] (hk : 4 ≤ k) {c : ZMod k → Fin 7}
    (hc : Function.Injective c) {U Dn : Finset (Fin 9)} (hcyc : S0xCycUD s0x_S24 c U Dn)
    (h : FaceOnCell F c U Dn) : Gen.LexAny F :=
  ⟨k, inferInstance, c, U, Dn, F.N 3, bB2 F, x 0 - x 4, hk, hc, hcyc, h.1, h.2.1, h.2.2⟩

/-- **The face-on J0 view condition** (`N3`, then `bB2` in the face plane perpendicular to edge `3 4`, then
`x 0 - x 4`): one of the four facet patterns seen on the J0 double normals (rims `0 1 2 3 4`, `0 2 3 4`,
`0 4 3 2 5`, `0 4 3 5`) with its rim `RobUniLex`. -/
def J64ViewOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  FaceOnCell F rimFA UFA DnFA ∨ FaceOnCell F rimFB UFB DnFB ∨ FaceOnCell F rimFC UFC DnFC ∨
    FaceOnCell F rimFD UFD DnFD

/-- **The face-on J0 view is a lex cell.** -/
theorem lexAny_of_j64View (F : S0xFac 9 s0x_S24 x) (h : J64ViewOK F) : Gen.LexAny F := by
  rcases h with h | h | h | h
  · exact lexAny_of_faceOnCell F (by norm_num) rimFA_inj rimFA_cyc h
  · exact lexAny_of_faceOnCell F le_rfl rimFB_inj rimFB_cyc h
  · exact lexAny_of_faceOnCell F (by norm_num) rimFC_inj rimFC_cyc h
  · exact lexAny_of_faceOnCell F le_rfl rimFD_inj rimFD_cyc h

/-- **The mirror form** (`π = (2 6)(4 5)`): the view `(N3, ⟨N6,N3⟩ N3 - |N3|² N6, x 0 - x 5)` of `x`. -/
theorem lexAny_of_j64View_sym (F : S0xFac 9 s0x_S24 x) (h : J64ViewOK (Sym.sym24 F)) : Gen.LexAny F :=
  Sym.lexAny_sym F (lexAny_of_j64View (Sym.sym24 F) h)

end J64

/-- One of the two face-on J0 views. -/
def JFaceOK {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop := J64ViewOK F ∨ J64ViewOK (Sym.sym24 F)

theorem lexAny_of_jFace (F : S0xFac 9 s0x_S24 x) (h : JFaceOK F) : Gen.LexAny F :=
  h.elim (lexAny_of_j64View F) (lexAny_of_j64View_sym F)

def ResJ0aF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop := ResJ0aX F s ∧ ¬ JFaceOK F
def ResJ0bF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s : ℝ) : Prop := ResJ0bX F s ∧ ¬ JFaceOK F
def ResJ0cF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop := ResJ0cX F t ∧ ¬ JFaceOK F
def ResJ0dF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop := ResJ0dX F t ∧ ¬ JFaceOK F

/-- `Q45ResSTK` after the face-on J0 views. -/
def Q45ResSTF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) (s t : ℝ) : Prop :=
  ResWallZ F s t ∨ ResB1T x s ∨ ResBs1 F s ∨ ResJ0aF F s ∨ ResB2V F s ∨ ResJ0bF F s ∨ ResK0K F s t ∨
    ResC1T x t ∨ ResCt1 F t ∨ ResJ0cF F t ∨ ResC2V F t ∨ ResJ0dF F t

/-- The branch-tagged residue after the face-on J0 views. -/
def Q45ResWF {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ Q45ResSTF F s t

/-- **The face-on J0 views shrink the J0 pieces**: a point of `Q45ResSTK` is `LexAny` or in `Q45ResSTF`. -/
theorem q45_resF_local (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (h : Q45ResSTK F s t) :
    Gen.LexAny F ∨ Q45ResSTF F s t := by
  by_cases hJ : JFaceOK F
  · exact Or.inl (lexAny_of_jFace F hJ)
  right
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hJ⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hJ⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hJ⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hJ⟩))))))))))

/-- `Q45ResWF ⊆ Q45ResWK`. -/
theorem q45ResWK_of_F {F : S0xFac 9 s0x_S24 x} (h : Q45ResWF F) : Q45ResWK F := by
  obtain ⟨s, t, hs, ht, hst, hd, h⟩ := h
  refine ⟨s, t, hs, ht, hst, hd, ?_⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.1)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.1))))))))))

/-- **Global form**: on the corner every point has `LexAny`, `AnyFaceChord`, is Rupert, or lies in `Q45ResWF`. -/
theorem q45_resF (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5) :
    Gen.LexAny F ∨ Gen.AnyFaceChord F ∨ IsRupert (univ.image x) ∨ Q45ResWF F := by
  rcases q45_resK F h4 h5 with h | h | h | ⟨s, t, hs0, ht, hst, hd, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · rcases q45_resF_local F h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr ⟨s, t, hs0, ht, hst, hd, h⟩))

/-- [OPEN] **The special piece after the K0 and face-on J0 views, Rupert form**: `OpenSpecialK` with `Q45ResWF` (the
J0 pieces cut by the face-on views) in place of `Q45ResWK`. -/
def OpenSpecialF : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWF F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialK → OpenSpecialF` (`q45ResWK_of_F`). -/
theorem openSpecialF_of_openSpecialK (h : OpenSpecialK) : OpenSpecialF :=
  fun x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 (q45ResWK_of_F hr) hF

/-- Every `Hole24` point off `OB1` is Rupert, given `OpenSpecialF`. -/
theorem hole24_offOB1_F {F : S0xFac 9 s0x_S24 x} (h : Hole24 x F) (hO : ¬ H24K.SAT.OB1 x)
    (hS : OpenSpecialF) : IsRupert (univ.image x) := by
  obtain ⟨b1, b2, b3⟩ := resid24_frame_signs h.2.2.1 hO
  have b4 := resid24_b1245 h.2.2.1 hO
  obtain ⟨-, h4, h5⟩ := offWall_of_hole24 h hO
  have hF := holeFull_of_hole24 h
  rcases q45_resF F h4 h5 with hL | hA | hR | hr
  · exact (hF.1.2.2.2.1 hL).elim
  · exact (hF.1.2.2.1 hA).elim
  · exact hR
  · exact hS x F hO h4 h5 b1 b2 b3 b4 hr hF

/-- [PROVED] Generic + special (after the face-on J0 views) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_F (h1 : OpenOB1) (h2 : OpenSpecialF) : Open24Rupert := by
  intro x fs hh hH
  by_cases hO : H24K.SAT.OB1 x
  · exact (h1 x _ hO (holeFull_of_hole24 hH)).elim
  · exact hole24_offOB1_F hH hO h2

end Minimality.T24.OSpec
