module

public import Minimality.Type24OffOB1All
public import Minimality.Type24OffOB1IK0R
public import Minimality.Type24OffOB1IJ64J

/-!
# Type 24 off-`OB1`: the combined residue at the newest heads, and its collapse (job COMB)

nopert229 notes/RESMAP-OFFOB1.md section COMB.

`Q45ResWAll2` is `Q45ResWAll` (`Type24OffOB1All.lean`) with the `J64` head `R38` advanced to `R50` (via `R43`, `R46`,
`R48`) and the `K0` head `R42` advanced to `R49` (via `R44`, `R45`, `R47`); `openSpecialAll2_iff_R2U`.

**Collapse.**  In the conjunction the double-wall cut of `R2Z` (`a₄ = 1 → a₅ = 1 → False`) kills whole pieces of the
other lineages:
* `K0`: on the stratum `kJ = 0 ∩ S3` (`det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0`, `F.f 3 (x 2) = F.f 3 (x 6)`) in the
  corner `a₄ ≥ 1` the edge `45` is parallel to `x 2 - x 6`, so `a₄ = a₅` (`k0_a45_of_s3`, proved earlier); `K0S3Res`
  (`R19`) puts the stratum on the tie `⟪x 0 - x 1, x 2 - x 6⟫ = 0`, and `K0Q0Res` (`R47`) puts the tie on `a₄ = 1`.
  So the whole stratum is empty (`comb_k0S3_empty`), and every `K0` conjunct from `R11` on whose premise is
  `kJ = 0 ∩ S3` is vacuous; in particular the `K0V1Rim` / `K0DT` work (`R47`, `R49`) is not needed in the conjunction.
* `J64`: `J64E5DL` (`R38`) and `J64HL` (`R46`) live on `a₄ = a₅ = 1` and are vacuous; the first disjunct of `J64JL`
  (`R50`, the `HLa` piece) is on `a₄ = a₅ = 1` and drops (`J64JL3`); `J64IL` (`R48`) follows from `J64JL3`.
* The spine: `Q45ResWR2U` .. `Q45ResWR2Y` add only double-wall pieces, so `Q45ResWR2Z ↔ Q45ResWR2 ∧ NoWall45`.

`Q45ResWAll3` (below) is the reduced residue; `q45ResWAll2_iff_all3` (corner `a₄ ≥ 1`) and
`openSpecialAll3_iff_R2U`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace Topology
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.M4
open Minimality.T24.HC Minimality.T24.SF Minimality.T24.Stmt Minimality.T24.TwoCone Minimality.T24.Q45

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

/-! ## The combined residue at the newest heads (`Q45ResWAll2`) -/

/-- Conjunction of the six parallel off-`OB1` head residues at the newest heads (`R2Z`, `R33`, `R34`, `R24`, `R50`,
`R49`). -/
def Q45ResWAll2 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR2Z F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧ Q45ResWR50 F ∧ Q45ResWR49 F

/-- [PROVED] On the hole, with the frame signs, every `Q45ResWAll` point lies in `Q45ResWAll2` (the inclusion
chains `R38 → R43 → R46 → R48 → R50` and `R42 → R44 → R45 → R47 → R49`). -/
private theorem q45ResWAll2_of_all {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x) (h4 : 1 ≤ oblX0 x 4)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (h : Q45ResWAll F) (hF : HoleFull x F) : Q45ResWAll2 F := by
  have hC : CbarIn x := hF.1.1
  have hL : ¬ Gen.LexAny F := hF.1.2.2.2.1
  obtain ⟨hR2Z, hR33, hR34, hR24, hR38, hR42⟩ := h
  have hR50 : Q45ResWR50 F :=
    q45ResWR50_of_R48 (q45ResWR48_of_R46 (q45ResWR46_of_R43 (q45ResWR43_of_R38 hR38 hF) hF) hF) hF
  have hR49 : Q45ResWR49 F :=
    q45ResWR49_of_R47 hO b3 b2 hL
      (q45ResWR47_of_R45 h4 b3 b1 hC (q45ResWR45_of_R44 b3 b2 hL (q45ResWR44_of_R42 h4 b3 b1 hC hR42)))
  exact ⟨hR2Z, hR33, hR34, hR24, hR50, hR49⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll2`. -/
private theorem q45ResWAll2_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll2 F :=
  q45ResWAll2_of_all hO h4 b1 b2 b3 (q45ResWAll_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF) hF

/-! ## The collapse letters -/

/-- **No double wall**: `a₄ = a₅ = 1` does not occur (the last conjunct of `Q45ResWR2Z`, `dw_piece_empty`). -/
def NoWall45 (x : Fin 7 → ℝ³) : Prop := oblX0 x 4 = 1 → oblX0 x 5 = 1 → False

/-- **No `K0` stratum**: `kJ = 0 ∩ S3` does not occur (`comb_k0S3_empty`). -/
def NoK0S3 (F : S0xFac 9 s0x_S24 x) : Prop :=
  ¬ (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ F.f 3 (x 2) = F.f 3 (x 6))

/-- `NoWall45` is symmetric under `π = (2 6)(4 5)`. -/
theorem comb_noWall_sym (hw : NoWall45 x) : NoWall45 (x ∘ Sym.pi24) := by
  intro a4 a5
  rw [Sym.oblX0_comp_pi24, Sym.pi24_4] at a4
  rw [Sym.oblX0_comp_pi24, Sym.pi24_5] at a5
  exact hw a5 a4

/-- **The `K0` tie is on the double wall**: on `kJ = 0 ∩ S3` in the corner, `K0Q0Res` (or any residue giving
`a₄ = 1` on the tie) gives `a₄ = a₅ = 1` (`k0_a45_of_s3`). -/
private theorem comb_k0_wall {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0) (hS3 : F.f 3 (x 2) = F.f 3 (x 6))
    (hA : oblX0 x 4 = 1) : oblX0 x 4 = 1 ∧ oblX0 x 5 = 1 :=
  ⟨hA, (k0_a45_of_s3 F hkJ hS3 h4) ▸ hA⟩

/-- [PROVED] **The `K0` tie is empty given `R2Z` and `K0Q0Res`** (task: `K0R0Res` branch `a₄ = 1`). -/
theorem comb_k0_tie_empty {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (hw : NoWall45 x) (hQ : K0Q0Res F) :
    ¬ (det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 ∧ F.f 3 (x 2) = F.f 3 (x 6) ∧
      ⟪x 0 - x 1, x 2 - x 6⟫ = 0) := by
  rintro ⟨hkJ, hS3, h01⟩
  obtain ⟨-, -, hA, -⟩ := hQ hkJ hS3 h01
  obtain ⟨a4, a5⟩ := comb_k0_wall h4 hkJ hS3 hA
  exact hw a4 a5

/-- [PROVED] **The whole `K0` stratum `kJ = 0 ∩ S3` is empty in the conjunction**: `K0S3Res` (`R19`) gives the tie
`⟪x 0 - x 1, x 2 - x 6⟫ = 0`, then `comb_k0_tie_empty`. -/
private theorem comb_k0S3_empty {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (hw : NoWall45 x) (h19 : Q45ResWR19 F)
    (hQ : K0Q0Res F) : NoK0S3 F := by
  rintro ⟨hkJ, hS3⟩
  obtain ⟨-, s, t, -, -, -, -, hK⟩ := h19
  exact comb_k0_tie_empty h4 hw hQ ⟨hkJ, hS3, (hK hkJ hS3).1⟩

/-- **`J64JL` off the double wall**: the second disjunct of `J64JL` (the first is on `a₄ = a₅ = 1`). -/
def J64JL3 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
    oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
    0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
    (1 < oblX0 x 4 ∨ 1 < oblX0 x 5) ∧
      ((⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         ⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∧
         (⟪x 4 - x 0, x 5 - x 0⟫ = 0 ∨ ⟪F.N 7, x 5 - x 0⟫ = 0 ∨
           (⟪x 2, x 5 - x 0⟫ = ⟪x 3, x 5 - x 0⟫ ∧ ⟪x 0, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧
             ⟪x 3, x 5 - x 0⟫ ≤ ⟪x 5, x 5 - x 0⟫))) ∨
       (¬ (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫) ∧
         0 < ⟪x 4 - x 0, x 5 - x 0⟫ ∧ ⟪x 6, x 5 - x 0⟫ = ⟪x 2, x 5 - x 0⟫ ∧
         0 ≤ ⟪x 2 - x 6, x 0 - x 2⟫ ∧ ¬ J64T42Let F))

/-- [PROVED] Off the double wall `J64JL` is `J64JL3`. -/
private theorem comb_j64JL3_of {y : Fin 7 → ℝ³} {G : S0xFac 9 s0x_S24 y} (hw : NoWall45 y) (h : J64JL G) : J64JL3 G := by
  intro h1 h2 h3 h4 h5 b1 b2
  rcases h h1 h2 h3 h4 h5 b1 b2 with ⟨a4, a5, -⟩ | h'
  · exact (hw a4 a5).elim
  · exact h'

/-! ## The reduced combined residue `Q45ResWAll3` -/

/-- [OPEN residue] **The reduced combined off-`OB1` residue** (job COMB; OSADV5 counts on 487353 exact points, of
which 40 are residue points, all with a generic leaf, all `J64GL` ties; nopert229 notes/RESMAP-OFFOB1.md COMB):
* `NoWall45 x` (here; from `R2Z`, DW9 `dw_piece_empty`): `a₄ = a₅ = 1` excluded.  Cuts all of JDW 30000, JDWT01 23220,
  JDWT62 38421, K0A1P 3192, K0A1J 9121, K0DT 3503.
* `NoK0S3 F` (here, `comb_k0S3_empty`): the `K0` stratum `kJ = 0 ∩ S3` is excluded.  0 of the 40 residue points on it.
* `Q45ResWR33 F` (`Type24OffOB1Edge.lean`): `E26` lineage (`E26M28Res`).
* `Q45ResWR34 F` (`Type24OffOB1Edge.lean`): `Bs1` lineage (`Bs1Res4`).
* `Q45ResWR24 F` (`Type24OffOB1IB4.lean`): `B2C` lineage (`¬ T234BrL`, `B2CJRes`, main and mirror).
* `Q45ResWR31 F` (`Type24OffOB1IJ64E.lean`): `J64` lineage up to `J64RightE` (`J64Lt*`, `J64Right`, `J64RL`, `J64E5L`).
* `J64RightG F` (`Type24OffOB1IJ64G.lean`): `J64GL` on both sides, the `5`-valley with `a₄ > 1` or `a₅ > 1`.  All 40
  OSADV5 residue points (JGL25 17 of 23252: `2 ~ 5` along `u0`; JGL26 23 of 36510: `2 < 5`, `2 ~ 6` along `u0`).
* `J64JL3 F ∧ J64JL3 (π24 F)` (here; `J64JL`, `Type24OffOB1IJ64J.lean`, off the wall).
* `Q45ResWR9 F` (`Type24OffOB1K0C.lean`): `K0` lineage up to the peak views (`K0Res2`, `Bs1Res2`, `K0DiagRes`, `K0PeakRes`).
* `K0S3TieRes F`, `K0V61Res F`, `K0E12GRes F` (`Type24OffOB1IK0C/D/E.lean`): the `S3 ∩ ⟪x 0 - x 1, x 2 - x 6⟫ = 0`
  pieces (with `kJ ≠ 0` now).
Dropped as vacuous given the first two letters: `R2U` .. `R2Y` wall pieces, `J64E5DL` (`R38`), `J64HL` (`R46`),
`J64IL` (`R48`, implied by `J64JL3`), and the `K0` conjuncts on `kJ = 0 ∩ S3` (`R11`, `R19`, `R30` .. `R49`). -/
def Q45ResWAll3 (F : S0xFac 9 s0x_S24 x) : Prop :=
  NoWall45 x ∧ NoK0S3 F ∧ Q45ResWR33 F ∧ Q45ResWR34 F ∧ Q45ResWR24 F ∧
    (Q45ResWR31 F ∧ J64RightG F ∧ J64JL3 F ∧ J64JL3 (Sym.sym24 F)) ∧
    (Q45ResWR9 F ∧ K0S3TieRes F ∧ K0V61Res F ∧ K0E12GRes F)

/-- [PROVED] **Collapse**: in the corner `a₄ ≥ 1`, `Q45ResWAll2 ⊆ Q45ResWAll3`. -/
private theorem q45ResWAll3_of_all2 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4) (h : Q45ResWAll2 F) :
    Q45ResWAll3 F := by
  obtain ⟨hR2Z, hR33, hR34, hR24, hR50, hR49⟩ := h
  have hw : NoWall45 x := hR2Z.2
  have hR47 : Q45ResWR47 F := hR49.1
  have hR28 : Q45ResWR28 F := hR47.1.1.1.1.1.1.1.1.1.1.1.1
  have hR26 : Q45ResWR26 F := hR28.1
  have hR22 : Q45ResWR22 F := hR26.1
  have hR19 : Q45ResWR19 F := hR22.1
  have hR43 : Q45ResWR43 F := hR50.1.1.1
  refine ⟨hw, comb_k0S3_empty h4 hw hR19 hR47.2, hR33, hR34, hR24,
    ⟨hR43.1.1, hR43.2, comb_j64JL3_of hw hR50.2.1, comb_j64JL3_of (comb_noWall_sym hw) hR50.2.2⟩,
    ⟨hR19.1.1, hR22.2, hR26.2, hR28.2⟩⟩

/-- [PROVED] Under the frame signs, `¬ OB1 x` and `HoleFull x F`, every `Q45ResWR2U` point lies in `Q45ResWAll3`. -/
theorem q45ResWAll3_of_R2U {F : S0xFac 9 s0x_S24 x} (hO : ¬ H24K.SAT.OB1 x)
    (h4 : 1 ≤ oblX0 x 4) (h5 : 1 ≤ oblX0 x 5)
    (b1 : oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0)
    (b2 : 0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4)
    (b4 : 0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5)
    (hr : Q45ResWR2U F) (hF : HoleFull x F) : Q45ResWAll3 F :=
  q45ResWAll3_of_all2 h4 (q45ResWAll2_of_R2U hO h4 h5 b1 b2 b3 b4 hr hF)

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

end Minimality.T24.Cell
