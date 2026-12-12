module

public import Minimality.OffBandShape
public import Minimality.LamZeroRows
public import Minimality.TailLamPos
public import Minimality.PStarPivot36
public import Minimality.TailK2Close
public import Minimality.TailK2Wire
public import Minimality.TailLam2Neg
public import Minimality.HeadMirrorMid
public import Minimality.Type24CoverOB1

@[expose] public section

/-!
# s567: Carbon A286, the off-band depth facts at view `x 6 - x 3`

Formalizes A286 (`fable160/w567/A286.md`): the four STRICT depth facts
`z0 < z2`, `z4 < z6`, `z5 < z2`, `z0 < z6` (`z i = ⟪x i, x 6 - x 3⟫`) on the off-band half, from
the conv-pair rows `A, C, R1, P36, R6 ≥ 0` (not Rupert), OB1 and positive definiteness.

* Identities (A286 §1-5, all `ring`): `idS1`, `idS2`, `idF06` (remark of §2), `idI2`, `idI3`,
  `idI4a`, `idI4b`, `idOm1` (A286 §6 (2)).
* Rows with no side guards: `R1, P36` at `0 ≤ LamD` (LamZeroRows), `R6` (new: `r6_of_not_rupert_of_Q`),
  `A, C` by the `pi24` mirror (`R1, P36` of `x ∘ pi24`, using `0 ≤ Lam2 x`).
* `sigma542 F < 0`, `sigma ≤ tau`, `⟪N0, x3 - x6⟫ < 0`, `0 ≤ ⟪N2, x6 - x3⟫` are NOT used.
* `z2 ≠ z6` is not a consequence (A286 §6 remark): `OffBandStrict` is reduced to the tie Prop
  `OffBandTie26` (`offBandStrict_of_tie26`).

Satisfiability (A286 §7, P_test): `Y4 = (5/4, 1/8, 3/4)`, `Y5 = (1, 1, 1/8)`, `s = 2`, `t = 5/4`,
`Y3 = (3/2, 3/2, 53/32)`, metric `G = [[8,-1,-1],[-1,2,-1],[-1,-1,2]]`: every hypothesis of the
algebraic lemmas holds strictly there (rows `A = 225/32`, `C = 10359/1024`, `R1 = 225/32`,
`P36 = 11394/1024`, `R6 = 112023/8192`, `K_A = 189/64 > 0`, `LamD = 2394/2048`, `Lam2 = 9/16`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Minimality.OffBandDepths

open scoped RealInnerProductSpace Matrix
open Finset Minimality Minimality.RimCell Minimality.T24 Minimality.T24.ResidueRows
  Minimality.T24.TailCerts Minimality.T24.Sym Minimality.TailSplit Minimality.TailK2Close
  Minimality.TailK2Wire Minimality.TailLam2Split Minimality.TailFlipFacet Minimality.OffBandWlog
  Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame Minimality.H21
  Minimality.T24.TailCerts Minimality.T24.Stmt Minimality.TailWire Minimality.T24.ChamberAssembly
  Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2 Minimality.T24.SAT Minimality.LexCell
  Minimality.MidAssembly Minimality.TailFlipFacet Minimality.TailMirror Minimality.OpenSeven
  Minimality.HeadMirrorMid Minimality.TailAssembly Minimality.T24.M4 Minimality.TailEVT
  Minimality.OffBandView36

/-! ### Pairings and rays -/

/-- `pr G u v = (G u) · v`. -/
def pr (G : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) : ℝ := (G *ᵥ u) ⬝ᵥ v

/-- `rA = (p, W, 0)`. -/
def rA (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, Y 3 1 + Y 3 2 - 1, 0]

/-- `rho1 = (p, 0, W)`. -/
def rho1 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ := ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]

/-- `rho4` in the form of `TailLamPos`. -/
def rho4 (Y : Fin 7 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Y 3 0 * (Y 4 0 + Y 4 1 + Y 4 2 - 1),
    Y 4 1 * (Y 3 0 + (Y 3 1 + Y 3 2 - 1)),
    (Y 3 1 + Y 3 2 - 1) * (Y 4 0 + Y 4 2 - 1) - Y 3 0 * Y 4 1]

/-! ### (1) The identities of A286 (referee: `ring`) -/

section ids
variable {Y : Fin 7 → Fin 3 → ℝ} {p q r a b c d e f : ℝ}
  (hY0 : Y 0 = ![1, 0, 0]) (hY2 : Y 2 = ![0, 1, 0]) (hY6 : Y 6 = ![0, 0, 1])
  (hY3 : Y 3 = ![p, q, r]) (hY4 : Y 4 = ![a, b, c]) (hY5 : Y 5 = ![d, e, f])
  (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i)

macro "idtac" : tactic => `(tactic| (
  simp only [pr, rA, rho1, rho4, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Fin.isValue, *] at *
  try simp only [hs 1 0, hs 2 0, hs 2 1]
  ring))

include hY0 hY2 hY3 hs in
/-- **(S1)** `P1 |rA|² = -p r A + d0 C - r d0 (p G02 + W G12)`. -/
theorem idS1 :
    (p + q - 1) * pr G (rA Y) (rA Y) =
      -p * r * pr G (Y 0 - Y 2) (rA Y) + (p + q + r - 1) * pr G (Y 3 - Y 2) (rA Y)
      - r * (p + q + r - 1) * (p * G 0 2 + (q + r - 1) * G 1 2) := by
  idtac

include hY0 hY6 hY3 hs in
/-- **(S2)** `P2 |rho1|² = -p q R1 + d0 P36 - q d0 (p G01 + W G12)`. -/
theorem idS2 :
    (p + r - 1) * pr G (rho1 Y) (rho1 Y) =
      -p * q * pr G (Y 0 - Y 6) (rho1 Y) + (p + q + r - 1) * pr G (Y 3 - Y 6) (rho1 Y)
      - q * (p + q + r - 1) * (p * G 0 1 + (q + r - 1) * G 1 2) := by
  idtac

include hY0 hY2 hY6 hY3 hs in
/-- **(F06)** (A286 §2 remark): `W P1 (z6 - z0) = q(q-1) A + q C + (r-1) P1 R1 - q d0 (p G02 + W G12)`. -/
theorem idF06 :
    (q + r - 1) * (p + q - 1) * pr G (Y 6 - Y 3) (Y 6 - Y 0) =
      q * (q - 1) * pr G (Y 0 - Y 2) (rA Y) + q * pr G (Y 3 - Y 2) (rA Y)
      + (r - 1) * (p + q - 1) * pr G (Y 0 - Y 6) (rho1 Y)
      - q * (p + q + r - 1) * (p * G 0 2 + (q + r - 1) * G 1 2) := by
  idtac

include hY0 hY6 hY3 hY4 hs in
/-- **(I2)** `d0 (z6 - z4) = R6 + d4 (z6 - z0)`. -/
theorem idI2 :
    (p + q + r - 1) * pr G (Y 6 - Y 3) (Y 6 - Y 4) =
      pr G (Y 3 - Y 6) (rho4 Y) + (a * (q + r - 1) - p * (b + c - 1)) * pr G (Y 6 - Y 3) (Y 6 - Y 0) := by
  idtac

include hY0 hY2 hY6 hY3 hs in
/-- **(I3)** `W P2 (z2 - z0) = q P2 A + (r-1)² R1 + (r-1) P36 - (r-1) d0 (p G01 + W G12)`. -/
theorem idI3 :
    (q + r - 1) * (p + r - 1) * pr G (Y 6 - Y 3) (Y 2 - Y 0) =
      q * (p + r - 1) * pr G (Y 0 - Y 2) (rA Y) + (r - 1) ^ 2 * pr G (Y 0 - Y 6) (rho1 Y)
      + (r - 1) * pr G (Y 3 - Y 6) (rho1 Y)
      - (r - 1) * (p + q + r - 1) * (p * G 0 1 + (q + r - 1) * G 1 2) := by
  idtac

include hY0 hY2 hY6 hY3 hY5 hs in
/-- **(I4a)** with `d5 = d W - p (e + f - 1)`, `hAW' = W (d + e - 1) - f p`, `K_A = P1 q d5 - p hAW'`. -/
theorem idI4a :
    (p + q - 1) * (p + r - 1) * (q + r - 1) * (p + q + r - 1) * pr G (Y 6 - Y 3) (Y 2 - Y 5) =
      (p + r - 1) * ((p + q - 1) * q * (d * (q + r - 1) - p * (e + f - 1))
          - p * ((q + r - 1) * (d + e - 1) - f * p)) * pr G (Y 0 - Y 2) (rA Y)
      + (p + r - 1) * (p + q) * ((q + r - 1) * (d + e - 1) - f * p) * pr G (Y 3 - Y 2) (rA Y)
      + (p + q - 1) * (r - 1) ^ 2 * (d * (q + r - 1) - p * (e + f - 1)) * pr G (Y 0 - Y 6) (rho1 Y)
      + (p + q - 1) * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * (d * (q + r - 1) - p * (e + f - 1)))
          * pr G (Y 3 - Y 6) (rho1 Y)
      - (p + r - 1) * (p + q + r - 1) * ((q + r - 1) * (d + e - 1) - f * p)
          * (p * G 0 2 + (q + r - 1) * G 1 2)
      - (p + q - 1) * (r - 1) * (p + q + r - 1) * (d * (q + r - 1) - p * (e + f - 1))
          * (p * G 0 1 + (q + r - 1) * G 1 2) := by
  idtac

include hY0 hY2 hY6 hY3 hY5 hs in
/-- **(I4b)** (the `K_A < 0` branch; `-K_A` multiplies `|rA|²`). -/
theorem idI4b :
    p * r * (p + r - 1) * (q + r - 1) * (p + q + r - 1) * pr G (Y 6 - Y 3) (Y 2 - Y 5) =
      (p + r - 1) * (-((p + q - 1) * q * (d * (q + r - 1) - p * (e + f - 1))
          - p * ((q + r - 1) * (d + e - 1) - f * p))) * pr G (rA Y) (rA Y)
      + (p + r - 1) * (q * (p + q + r - 1) * (d * (q + r - 1) - p * (e + f - 1))
          + p * (r - 1) * ((q + r - 1) * (d + e - 1) - f * p)) * pr G (Y 3 - Y 2) (rA Y)
      + p * r * (r - 1) ^ 2 * (d * (q + r - 1) - p * (e + f - 1)) * pr G (Y 0 - Y 6) (rho1 Y)
      + p * r * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * (d * (q + r - 1) - p * (e + f - 1)))
          * pr G (Y 3 - Y 6) (rho1 Y)
      - (p + r - 1) * q * r * (p + q + r - 1) * (d * (q + r - 1) - p * (e + f - 1))
          * (p * G 0 2 + (q + r - 1) * G 1 2)
      - p * r * (r - 1) * (p + q + r - 1) * (d * (q + r - 1) - p * (e + f - 1))
          * (p * G 0 1 + (q + r - 1) * G 1 2) := by
  idtac

end ids

/-! ### Metric-free facts (need `hx3`) -/

section facts
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

theorem coords (H : Facts Y s t) :
    Y 3 0 = 1 + s * (Y 4 0 - 1) + t * (Y 5 0 - 1) ∧ Y 3 1 = s * Y 4 1 + t * Y 5 1 ∧
      Y 3 2 = s * Y 4 2 + t * Y 5 2 := by
  have h0 := congrFun H.hx3 0
  have h1 := congrFun H.hx3 1
  have h2 := congrFun H.hx3 2
  simp only [H.hY0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

macro "dtac" H:term : tactic => `(tactic| (
  obtain ⟨hp, hq, hr⟩ := coords $H
  simp only [LamD, aD, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons, Pi.sub_apply, Fin.isValue, ($H).hY0, ($H).hY1, ($H).hY2, ($H).hY6]
  rw [hp, hq, hr]
  ring))

theorem lam_eq (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det = LamD Y := by
  dtac H

theorem xi_eq (H : Facts Y s t) :
    (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) * (Y 3 1 - 1) := by
  dtac H

/-- **(I-Om1)** `d0 Om1 = p s Lam + q W d5`. -/
theorem idOm1 (H : Facts Y s t) :
    (Y 3 0 + Y 3 1 + Y 3 2 - 1) *
      (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det =
      Y 3 0 * s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det +
      Y 3 1 * (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det := by
  dtac H

/-- `q Q = b d0 + t Lam`. -/
theorem idQ (H : Facts Y s t) :
    Y 3 1 * ((Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2))) =
      Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det +
      t * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
  dtac H

/-- `hAW' = s a2 + (q - 1)(-c6)`. -/
theorem hAWm_eq (H : Facts Y s t) :
    (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * Y 3 0 =
      s * (Matrix.of ![Y 4 - Y 0, Y 5 - Y 0, Y 2 - Y 0]).det +
      (Y 3 1 - 1) * (-(Matrix.of ![Y 2 - Y 0, Y 5 - Y 0, Y 6 - Y 0]).det) := by
  dtac H

theorem d4f_eq (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 4 - Y 2]).det =
      Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
  dtac H

theorem d5f_eq (H : Facts Y s t) :
    (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det =
      Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
  dtac H

/-- The guards of the `rho1` rows, from `1 < q` and `0 ≤ LamD` only. -/
theorem guards (H : Facts Y s t) (hq1 : 1 < Y 3 1) (hLD : 0 ≤ LamD Y) :
    0 < Y 3 1 + Y 3 2 - 1 ∧
    0 < (Matrix.of ![Y 5 - Y 0, Y 2 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
    0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
    0 < (Matrix.of ![Y 3 - Y 5, Y 1 - Y 5, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det ∧
    0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)) := by
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith [H.p32]
  have hLam : 0 ≤ (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det := by
    rw [lam_eq H]; exact hLD
  refine ⟨hW, ?_, hLam, ?_, ?_⟩
  · rw [xi_eq H]
    exact add_pos (mul_pos H.hs H.a2) (mul_pos (neg_pos.mpr H.c6) (by linarith))
  · have hid := idOm1 H
    have hd0 : 0 < Y 3 0 + Y 3 1 + Y 3 2 - 1 := by linarith [H.p30, H.p32]
    have h1 : 0 ≤ Y 3 0 * s * (Matrix.of ![Y 5 - Y 0, Y 4 - Y 0, ![Y 3 0, 0, Y 3 1 + Y 3 2 - 1]]).det :=
      mul_nonneg (mul_pos H.p30 H.hs).le hLam
    have h2 : 0 < Y 3 1 * (Y 3 1 + Y 3 2 - 1) * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 5 - Y 2]).det :=
      mul_pos (mul_pos H.p31 hW) H.d5
    by_contra hn
    push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd0.le hn]
  · have hid := idQ H
    have h1 : 0 < Y 4 1 * (Matrix.of ![Y 3 - Y 2, Y 6 - Y 2, Y 0 - Y 2]).det := mul_pos H.p41 H.d0
    have h2 := mul_nonneg H.ht.le hLam
    by_contra hn
    push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos H.p31.le hn]

end facts

/-! ### (3) Rows with no side guards -/

section rows
variable {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ}

/-- **R6** `0 ≤ <Y3 - Y6, rho4>_G` (sibling of `R4`; `sigma36` on `y0536`). -/
theorem r6_of_not_rupert_of_Q (H : Facts Y s t)
    (hw : 0 < Y 3 1 + Y 3 2 - 1)
    (hg : (Matrix.of ![Y 4 - Y 0, Y 6 - Y 0, Y 3 - Y 2]).det < 0)
    (hQ : 0 < (Y 4 0 + Y 4 1 + Y 4 2 - 1) -
      t * ((Y 4 0 - 1) * (Y 5 1 + Y 5 2) - (Y 5 0 - 1) * (Y 4 1 + Y 4 2)))
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ pr (Eᵀ * E) (Y 3 - Y 6) (rho4 Y) := by
  obtain ⟨hy_inj, ⟨_, hq₀⟩, hρ_mem⟩ := TailLamPos.rho4_mem_closure_cellSet H hw hg hQ
  have hσ_mem := PStarPivot36.sigma36_mem_closure_convSet H (y := TailLamPos.y0536 Y) rfl rfl rfl rfl
    hy_inj TailLamPos.hy_mem_image hq₀
  by_contra hlt
  push Not at hlt
  exact hnot (isRupert_of_conv_pair_closure (by norm_num : 3 ≤ 4) E hE (TailLamPos.y0536 Y)
    hy_inj (Finset.univ.image Y) TailLamPos.hy_mem_image hρ_mem hσ_mem hlt)

/-- **R1, P36** at `0 ≤ LamD` (no `Lam > 0`, `t > 1`, `Om1` guards). -/
theorem r1p36 (H : Facts Y s t) (hq1 : 1 < Y 3 1) (hLD : 0 ≤ LamD Y)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : 0 < E.det)
    (hnot : ¬ IsRupert ((Finset.univ.image Y).image (emb E))) :
    0 ≤ pr (Eᵀ * E) (Y 0 - Y 6) (rho1 Y) ∧ 0 ≤ pr (Eᵀ * E) (Y 3 - Y 6) (rho1 Y) := by
  obtain ⟨hw, hXi, hLam, hOm1, _⟩ := guards H hq1 hLD
  exact ⟨LamZeroRows.pstar_ge_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot,
    LamZeroRows.pstar36_ge_of_not_rupert H hw hq1 hXi hLam hOm1 E hE hnot⟩

end rows

/-! ### (2) Signs: the four strict depth facts -/

theorem le0 {k z : ℝ} (hk : 0 < k) (h : k * z ≤ 0) : z ≤ 0 := by
  by_contra hz; push Not at hz; linarith [mul_pos hk hz]

theorem sgn06 {p q r A C R1 X NA Z : ℝ} (hp : 0 < p) (hq : 1 < q) (hr : 1 < r)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hR1 : 0 ≤ R1) (hX : X ≤ 0) (hNA : 0 < NA)
    (hF : (q + r - 1) * (p + q - 1) * Z =
      q * (q - 1) * A + q * C + (r - 1) * (p + q - 1) * R1 - q * (p + q + r - 1) * X)
    (hS1 : (p + q - 1) * NA = -p * r * A + (p + q + r - 1) * C - r * (p + q + r - 1) * X) :
    0 < Z := by
  by_contra hZ
  push Not at hZ
  have hWP : 0 < (q + r - 1) * (p + q - 1) := mul_pos (by linarith) (by linarith)
  have hL := mul_nonpos_of_nonneg_of_nonpos hWP.le hZ
  have t1 : 0 ≤ q * (q - 1) * A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hA
  have t3 : 0 ≤ (r - 1) * (p + q - 1) * R1 := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hR1
  have t2 : 0 ≤ q * C := mul_nonneg (by linarith) hC
  have hd : 0 < q * (p + q + r - 1) := mul_pos (by linarith) (by linarith)
  have t4 : q * (p + q + r - 1) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hX
  have hC0 : C ≤ 0 := le0 (by linarith : (0:ℝ) < q) (by linarith)
  have hX0 : 0 ≤ X := by
    have : -X ≤ 0 := le0 hd (by linarith)
    linarith
  have eC : (p + q + r - 1) * C = 0 := by rw [le_antisymm hC0 hC]; ring
  have eX : r * (p + q + r - 1) * X = 0 := by rw [le_antisymm hX hX0]; ring
  have hpr : 0 ≤ p * r * A := mul_nonneg (mul_pos hp (by linarith)).le hA
  have hP : 0 < (p + q - 1) * NA := mul_pos (by linarith) hNA
  linarith

theorem sgn46 {d0 d4 Z46 R6 Z06 : ℝ} (hd0 : 0 < d0) (hd4 : 0 < d4) (hR6 : 0 ≤ R6) (hZ : 0 < Z06)
    (hI : d0 * Z46 = R6 + d4 * Z06) : 0 < Z46 := by
  by_contra h
  push Not at h
  have := mul_nonpos_of_nonneg_of_nonpos hd0.le h
  linarith [mul_pos hd4 hZ]

theorem sgn02 {p q r A R1 P36 X N1 Z : ℝ} (hp : 0 < p) (hq : 1 < q) (hr : 1 < r)
    (hA : 0 ≤ A) (hR1 : 0 ≤ R1) (hP36 : 0 ≤ P36) (hX : X ≤ 0) (hN1 : 0 < N1)
    (hI : (q + r - 1) * (p + r - 1) * Z =
      q * (p + r - 1) * A + (r - 1) ^ 2 * R1 + (r - 1) * P36 - (r - 1) * (p + q + r - 1) * X)
    (hS2 : (p + r - 1) * N1 = -p * q * R1 + (p + q + r - 1) * P36 - q * (p + q + r - 1) * X) :
    0 < Z := by
  by_contra hZ
  push Not at hZ
  have hWP : 0 < (q + r - 1) * (p + r - 1) := mul_pos (by linarith) (by linarith)
  have hL := mul_nonpos_of_nonneg_of_nonpos hWP.le hZ
  have t1 : 0 ≤ q * (p + r - 1) * A := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hA
  have hr2 : 0 < (r - 1) ^ 2 := pow_pos (by linarith) 2
  have t2 : 0 ≤ (r - 1) ^ 2 * R1 := mul_nonneg hr2.le hR1
  have t3 : 0 ≤ (r - 1) * P36 := mul_nonneg (by linarith) hP36
  have hd : 0 < (r - 1) * (p + q + r - 1) := mul_pos (by linarith) (by linarith)
  have t4 : (r - 1) * (p + q + r - 1) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hX
  have hR0 : R1 ≤ 0 := le0 hr2 (by linarith)
  have hP0 : P36 ≤ 0 := le0 (by linarith : (0:ℝ) < r - 1) (by linarith)
  have hX0 : 0 ≤ X := by
    have : -X ≤ 0 := le0 hd (by linarith)
    linarith
  have e1 : p * q * R1 = 0 := by rw [le_antisymm hR0 hR1]; ring
  have e2 : (p + q + r - 1) * P36 = 0 := by rw [le_antisymm hP0 hP36]; ring
  have e3 : q * (p + q + r - 1) * X = 0 := by rw [le_antisymm hX hX0]; ring
  have hP : 0 < (p + r - 1) * N1 := mul_pos (by linarith) hN1
  linarith

theorem sgn25 {p q r f d5 hAW A C R1 P36 X0 X1 NA N1 Z : ℝ} (hp : 0 < p) (hq : 1 < q) (hr : 1 < r)
    (hf : 0 < f) (hd5 : 0 < d5) (hAWnn : 0 ≤ hAW)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hR1 : 0 ≤ R1) (hP36 : 0 ≤ P36) (hX0 : X0 ≤ 0) (hX1 : X1 ≤ 0)
    (hNA : 0 < NA) (hN1 : 0 < N1)
    (hIa : (p + q - 1) * (p + r - 1) * (q + r - 1) * (p + q + r - 1) * Z =
      (p + r - 1) * ((p + q - 1) * q * d5 - p * hAW) * A + (p + r - 1) * (p + q) * hAW * C
      + (p + q - 1) * (r - 1) ^ 2 * d5 * R1
      + (p + q - 1) * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * d5) * P36
      - (p + r - 1) * (p + q + r - 1) * hAW * X0 - (p + q - 1) * (r - 1) * (p + q + r - 1) * d5 * X1)
    (hIb : p * r * (p + r - 1) * (q + r - 1) * (p + q + r - 1) * Z =
      (p + r - 1) * (-((p + q - 1) * q * d5 - p * hAW)) * NA
      + (p + r - 1) * (q * (p + q + r - 1) * d5 + p * (r - 1) * hAW) * C
      + p * r * (r - 1) ^ 2 * d5 * R1 + p * r * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * d5) * P36
      - (p + r - 1) * q * r * (p + q + r - 1) * d5 * X0 - p * r * (r - 1) * (p + q + r - 1) * d5 * X1)
    (hS2 : (p + r - 1) * N1 = -p * q * R1 + (p + q + r - 1) * P36 - q * (p + q + r - 1) * X1) :
    0 < Z := by
  have hP1 : 0 < p + q - 1 := by linarith
  have hP2 : 0 < p + r - 1 := by linarith
  have hW : 0 < q + r - 1 := by linarith
  have hd0 : 0 < p + q + r - 1 := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hK : 0 ≤ (p + q - 1) * q * d5 - p * hAW
  · by_contra hZ
    push Not at hZ
    have hM : 0 < (p + q - 1) * (p + r - 1) * (q + r - 1) * (p + q + r - 1) :=
      mul_pos (mul_pos (mul_pos hP1 hP2) hW) hd0
    have hL := mul_nonpos_of_nonneg_of_nonpos hM.le hZ
    have t1 : 0 ≤ (p + r - 1) * ((p + q - 1) * q * d5 - p * hAW) * A :=
      mul_nonneg (mul_nonneg hP2.le hK) hA
    have t2 : 0 ≤ (p + r - 1) * (p + q) * hAW * C :=
      mul_nonneg (mul_nonneg (mul_nonneg hP2.le (by linarith)) hAWnn) hC
    have k3 : 0 < (p + q - 1) * (r - 1) ^ 2 * d5 := mul_pos (mul_pos hP1 (pow_pos hr1 2)) hd5
    have t3 : 0 ≤ (p + q - 1) * (r - 1) ^ 2 * d5 * R1 := mul_nonneg k3.le hR1
    have k4 : 0 < (p + q - 1) * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * d5) :=
      mul_pos hP1 (add_pos (mul_pos (mul_pos hP2 hf) hd0) (mul_pos hr1 hd5))
    have t4 : 0 ≤ (p + q - 1) * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * d5) * P36 :=
      mul_nonneg k4.le hP36
    have t5 : (p + r - 1) * (p + q + r - 1) * hAW * X0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_pos hP2 hd0).le hAWnn) hX0
    have k6 : 0 < (p + q - 1) * (r - 1) * (p + q + r - 1) * d5 :=
      mul_pos (mul_pos (mul_pos hP1 hr1) hd0) hd5
    have t6 : (p + q - 1) * (r - 1) * (p + q + r - 1) * d5 * X1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos k6.le hX1
    have hR0 : R1 ≤ 0 := le0 k3 (by linarith)
    have hP0 : P36 ≤ 0 := le0 k4 (by linarith)
    have hXX : 0 ≤ X1 := by
      have : -X1 ≤ 0 := le0 k6 (by linarith)
      linarith
    have e1 : p * q * R1 = 0 := by rw [le_antisymm hR0 hR1]; ring
    have e2 : (p + q + r - 1) * P36 = 0 := by rw [le_antisymm hP0 hP36]; ring
    have e3 : q * (p + q + r - 1) * X1 = 0 := by rw [le_antisymm hX1 hXX]; ring
    have hP : 0 < (p + r - 1) * N1 := mul_pos hP2 hN1
    linarith
  · push Not at hK
    have hM : 0 < p * r * (p + r - 1) * (q + r - 1) * (p + q + r - 1) :=
      mul_pos (mul_pos (mul_pos (mul_pos hp hr0) hP2) hW) hd0
    have t0 : 0 < (p + r - 1) * (-((p + q - 1) * q * d5 - p * hAW)) * NA :=
      mul_pos (mul_pos hP2 (by linarith)) hNA
    have t2 : 0 ≤ (p + r - 1) * (q * (p + q + r - 1) * d5 + p * (r - 1) * hAW) * C :=
      mul_nonneg (mul_nonneg hP2.le (add_nonneg (mul_pos (mul_pos hq0 hd0) hd5).le
        (mul_nonneg (mul_pos hp hr1).le hAWnn))) hC
    have t3 : 0 ≤ p * r * (r - 1) ^ 2 * d5 * R1 :=
      mul_nonneg (mul_pos (mul_pos (mul_pos hp hr0) (pow_pos hr1 2)) hd5).le hR1
    have t4 : 0 ≤ p * r * ((p + r - 1) * f * (p + q + r - 1) + (r - 1) * d5) * P36 :=
      mul_nonneg (mul_pos (mul_pos hp hr0) (add_pos (mul_pos (mul_pos hP2 hf) hd0) (mul_pos hr1 hd5))).le hP36
    have t5 : (p + r - 1) * q * r * (p + q + r - 1) * d5 * X0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos (mul_pos (mul_pos hP2 hq0) hr0) hd0) hd5).le hX0
    have t6 : p * r * (r - 1) * (p + q + r - 1) * d5 * X1 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_pos (mul_pos (mul_pos (mul_pos hp hr0) hr1) hd0) hd5).le hX1
    by_contra hZ
    push Not at hZ
    have := mul_nonpos_of_nonneg_of_nonpos hM.le hZ
    linarith

/-- **Frame form**: rows `A, C, R1, P36, R6 ≥ 0`, OB1, PD, `q, r > 1` give the four strict facts. -/
theorem depths_frame {Y : Fin 7 → Fin 3 → ℝ} {s t : ℝ} (H : Facts Y s t)
    (hq : 1 < Y 3 1) (hr : 1 < Y 3 2)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ i j, G i j = G j i)
    (h01 : G 0 1 ≤ 0) (h02 : G 0 2 ≤ 0) (h12 : G 1 2 ≤ 0)
    (hpd : ∀ w : Fin 3 → ℝ, w ≠ 0 → 0 < pr G w w)
    (hA : 0 ≤ pr G (Y 0 - Y 2) (rA Y)) (hC : 0 ≤ pr G (Y 3 - Y 2) (rA Y))
    (hR1 : 0 ≤ pr G (Y 0 - Y 6) (rho1 Y)) (hP36 : 0 ≤ pr G (Y 3 - Y 6) (rho1 Y))
    (hR6 : 0 ≤ pr G (Y 3 - Y 6) (rho4 Y)) :
    0 < pr G (Y 6 - Y 3) (Y 6 - Y 0) ∧ 0 < pr G (Y 6 - Y 3) (Y 6 - Y 4) ∧
    0 < pr G (Y 6 - Y 3) (Y 2 - Y 0) ∧ 0 < pr G (Y 6 - Y 3) (Y 2 - Y 5) := by
  have hY3 : Y 3 = ![Y 3 0, Y 3 1, Y 3 2] := by funext k; fin_cases k <;> rfl
  have hY4 : Y 4 = ![Y 4 0, Y 4 1, Y 4 2] := by funext k; fin_cases k <;> rfl
  have hY5 : Y 5 = ![Y 5 0, Y 5 1, Y 5 2] := by funext k; fin_cases k <;> rfl
  have hp := H.p30
  have hW : 0 < Y 3 1 + Y 3 2 - 1 := by linarith
  have hX0 : Y 3 0 * G 0 2 + (Y 3 1 + Y 3 2 - 1) * G 1 2 ≤ 0 := by nlinarith
  have hX1 : Y 3 0 * G 0 1 + (Y 3 1 + Y 3 2 - 1) * G 1 2 ≤ 0 := by nlinarith
  have hNA : 0 < pr G (rA Y) (rA Y) := hpd _ (fun h => by
    have := congrFun h 0; simp [rA] at this; linarith)
  have hN1 : 0 < pr G (rho1 Y) (rho1 Y) := hpd _ (fun h => by
    have := congrFun h 0; simp [rho1] at this; linarith)
  have s1 := idS1 H.hY0 H.hY2 hY3 G hs
  have s2 := idS2 H.hY0 H.hY6 hY3 G hs
  have z06 := sgn06 hp hq hr hA hC hR1 hX0 hNA (idF06 H.hY0 H.hY2 H.hY6 hY3 G hs) s1
  have hd4 : 0 < Y 4 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 4 1 + Y 4 2 - 1) := by
    rw [← d4f_eq H]; exact H.d4
  have hd5 : 0 < Y 5 0 * (Y 3 1 + Y 3 2 - 1) - Y 3 0 * (Y 5 1 + Y 5 2 - 1) := by
    rw [← d5f_eq H]; exact H.d5
  have hAWm : 0 ≤ (Y 3 1 + Y 3 2 - 1) * (Y 5 0 + Y 5 1 - 1) - Y 5 2 * Y 3 0 := by
    rw [hAWm_eq H]
    exact (add_pos (mul_pos H.hs H.a2) (mul_pos (by linarith) (neg_pos.mpr H.c6))).le
  refine ⟨z06, ?_, ?_, ?_⟩
  · exact sgn46 (by linarith [H.p32]) hd4 hR6 z06 (idI2 H.hY0 H.hY6 hY3 hY4 G hs)
  · exact sgn02 hp hq hr hA hR1 hP36 hX1 hN1 (idI3 H.hY0 H.hY2 H.hY6 hY3 G hs) s2
  · exact sgn25 hp hq hr H.p52 hd5 hAWm hA hC hR1 hP36 hX0 hX1 hNA hN1
      (idI4a H.hY0 H.hY2 H.hY6 hY3 hY5 G hs) (idI4b H.hY0 H.hY2 H.hY6 hY3 hY5 G hs) s2

/-! ### Bridges: Gram of `x`, the mirror, and depths at `x 6 - x 3` -/

section bridge
variable {x : Fin 7 → ℝ³}

theorem Gm_s (x : Fin 7 → ℝ³) (i j : Fin 3) : Gm x i j = Gm x j i := by
  simp only [Gm, Matrix.of_apply]; exact frameGram_symm x 1 0 2 6 i j

theorem z_eq (hE : (frameE x 1 0 2 6).det ≠ 0) (i j : Fin 7) :
    ⟪x j, x 6 - x 3⟫ - ⟪x i, x 6 - x 3⟫ =
      pr (Gm x) (frameY x 1 0 2 6 6 - frameY x 1 0 2 6 3) (frameY x 1 0 2 6 j - frameY x 1 0 2 6 i) := by
  rw [← inner_sub_left, inner_frameGram x 1 0 2 6 hE j i 6 3]
  simp only [pairG, outerM, pr, Gm, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem pr_mirror (u v : Fin 3 → ℝ) :
    pr (Gm (x ∘ pi24)) (u ∘ TailLam2Neg.sg) (v ∘ TailLam2Neg.sg) = pr (Gm x) u v := by
  have e0 : pi24 0 = 0 := rfl
  have e2 : pi24 2 = 6 := rfl
  have e6 : pi24 6 = 2 := rfl
  have e1 : pi24 1 = 1 := rfl
  have s0 : TailLam2Neg.sg 0 = 0 := by decide
  have s1 : TailLam2Neg.sg 1 = 2 := by decide
  have s2 : TailLam2Neg.sg 2 = 1 := by decide
  simp only [pr, Gm, frameGram, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, e0, e1, e2, e6, s0, s1, s2]
  ring

theorem gram_of_not_rupert (hE : (frameE x 1 0 2 6).det ≠ 0) (hnot : ¬ IsRupert (univ.image x)) :
    ∃ E : Matrix (Fin 3) (Fin 3) ℝ, 0 < E.det ∧ Eᵀ * E = Gm x ∧
      ¬ IsRupert ((Finset.univ.image (frameY x 1 0 2 6)).image (emb E)) := by
  by_contra hcon
  push Not at hcon
  refine hnot (isRupert_of_frame x 1 0 2 6 hE fun E hE1 hE2 => hcon E hE1 ?_)
  rw [hE2, Gm_eq]

end bridge

/-! ### The x-level theorem (general form) and the restated `OffBandStrict` -/

/-- **General form** (A286): on `CoreRestDomain ∩ Tail` with `0 ≤ Lam2`, `0 ≤ LamD`, `g' < 0`:
Rupert, or the four strict depth facts at `u = x 6 - x 3`. -/
theorem offBand4 {x : Fin 7 → ℝ³} {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) :
    IsRupert (univ.image x) ∨
      (⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧
       ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) := by
  by_cases hR : IsRupert (univ.image x)
  · exact Or.inl hR
  right
  have C := tailCtx_of hdom hT
  have H : Facts (frameY x 1 0 2 6) s t := C.facts
  have hE := frameE_det_ne_of_fac F
  rcases mirror_dom' hdom with hR' | ⟨G', _, hdom'⟩
  · exact absurd hR' hR
  have C' := tailCtx_of hdom' hg'
  have H' : Facts (frameY (x ∘ pi24) 1 0 2 6) t s := C'.facts
  have hY' : ∀ i, frameY (x ∘ pi24) 1 0 2 6 i = frameY x 1 0 2 6 (pi24 i) ∘ TailLam2Neg.sg :=
    TailLam2Neg.frameY_pi24 hE
  have hr : 1 < frameY x 1 0 2 6 3 2 := by
    have h := C'.hq1
    rw [hY' 3] at h
    exact h
  -- rows of `x`
  obtain ⟨E, hEp, hG, hnotE⟩ := gram_of_not_rupert hE hR
  obtain ⟨hw, -, -, -, hQ⟩ := guards H C.hq1 hLD
  obtain ⟨hR1, hP36⟩ := r1p36 H C.hq1 hLD E hEp hnotE
  have hR6 := r6_of_not_rupert_of_Q H hw C.hg hQ E hEp hnotE
  rw [hG] at hR1 hP36 hR6
  -- rows of the mirror: `A`, `C`
  have hR'' : ¬ IsRupert (univ.image (x ∘ pi24)) := by rw [image_comp_pi24]; exact hR
  have hE' := frameE_det_ne_of_fac G'
  obtain ⟨E', hEp', hG', hnotE'⟩ := gram_of_not_rupert hE' hR''
  have hLD' : 0 ≤ LamD (Yf (x ∘ pi24)) := by rw [(lam_mirror hE).2]; exact hL
  obtain ⟨hA', hC'⟩ := r1p36 H' C'.hq1 hLD' E' hEp' hnotE'
  rw [hG'] at hA' hC'
  have v1 : frameY (x ∘ pi24) 1 0 2 6 0 - frameY (x ∘ pi24) 1 0 2 6 6 =
      (frameY x 1 0 2 6 0 - frameY x 1 0 2 6 2) ∘ TailLam2Neg.sg := by
    rw [hY' 0, hY' 6]; rfl
  have v2 : frameY (x ∘ pi24) 1 0 2 6 3 - frameY (x ∘ pi24) 1 0 2 6 6 =
      (frameY x 1 0 2 6 3 - frameY x 1 0 2 6 2) ∘ TailLam2Neg.sg := by
    rw [hY' 3, hY' 6]; rfl
  have v3 : rho1 (frameY (x ∘ pi24) 1 0 2 6) = rA (frameY x 1 0 2 6) ∘ TailLam2Neg.sg := by
    have s0 : TailLam2Neg.sg 0 = 0 := by decide
    have s1 : TailLam2Neg.sg 1 = 2 := by decide
    have s2 : TailLam2Neg.sg 2 = 1 := by decide
    funext k
    fin_cases k
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]
    · simp [rho1, rA, hY' 3, Function.comp_apply, s0, s1, s2]; ring
  rw [v1, v3, pr_mirror] at hA'
  rw [v2, v3, pr_mirror] at hC'
  -- frame facts
  have hGo := C.hGo
  obtain ⟨f06, f46, f02, f25⟩ := depths_frame H C.hq1 hr (Gm x) (Gm_s x)
    (by simpa [Gm] using hGo 0 1 (by decide)) (by simpa [Gm] using hGo 0 2 (by decide))
    (by simpa [Gm] using hGo 1 2 (by decide))
    (fun w hw => by simpa [pr] using Gm_pd hE w hw) hA' hC' hR1 hP36 hR6
  have z06 := z_eq hE 0 6
  have z46 := z_eq hE 4 6
  have z02 := z_eq hE 0 2
  have z52 := z_eq hE 5 2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `OffBandStrict` without the tie conjunct `z2 ≠ z6`. -/
def OffBandStrict4 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F < 0 →
      IsRupert (univ.image x) ∨
        (⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ ∧
         ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)

theorem offBandStrict4_proof : OffBandStrict4 :=
  fun _ _ _ _ hdom hT _ hL _ hLD hg' _ _ => offBand4 hdom hT hL hLD hg'

/-- The remaining tie: `z2 = z6` at view `x 6 - x 3` on the strict off-band half. -/
def OffBandTie26 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F < 0 → ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ →
      IsRupert (univ.image x)

theorem offBandStrict_of_tie26 (h : OffBandTie26) : OffBandShape.OffBandStrict := by
  intro x F s t hdom hT hN0 hL hC hLD hg' hst hσ
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨a, b, c, d⟩
  · exact Or.inl hR
  by_cases h26 : ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫
  · exact Or.inl (h x F s t hdom hT hN0 hL hC hLD hg' hst hσ h26)
  · exact Or.inr ⟨a, b, c, d, h26⟩

/-! ### (4) The tie `z2 = z6`: only `z4, z5 ≤ z0` is left -/

instance decNoViol (r : Fin 5 → Fin 5) : Decidable (OffBandView36.NoViol r) :=
  OffBandView36.instDecidableNoViol r

set_option maxRecDepth 100000 in
/-- At the tie `r 1 = r 4` (`z2 = z6`) the rim `0 4 6 2 5` has no weak alternation unless
`z4, z5 ≤ z0`. -/
theorem fin_tie5 : ∀ a b c d e : Fin 5,
    a < b → c < e → d < b → a < e → b = e → (a < c ∨ a < d) →
    OffBandView36.NoViol ![a, b, c, d, e] := by
  decide +kernel

theorem fin_tie (r : Fin 5 → Fin 5)
    (h1 : r 0 < r 1) (h2 : r 2 < r 4) (h3 : r 3 < r 1) (h4 : r 0 < r 4) (h5 : r 1 = r 4)
    (h6 : r 0 < r 2 ∨ r 0 < r 3) : OffBandView36.NoViol r := by
  have hr : r = ![r 0, r 1, r 2, r 3, r 4] := by funext k; fin_cases k <;> rfl
  rw [hr]
  exact fin_tie5 _ _ _ _ _ h1 h2 h3 h4 h5 h6

/-- The residual tie stratum: `z2 = z6` and `z4, z5 ≤ z0` (all other tie points are closed by the
lex cell of `OffBandView36.lexAny_view36`). -/
def OffBandTie26Low : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F < 0 → ⟪x 2, x 6 - x 3⟫ = ⟪x 6, x 6 - x 3⟫ →
      ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ → ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ →
      IsRupert (univ.image x)

theorem offBandTie26_of_low (h : OffBandTie26Low) : OffBandTie26 := by
  intro x F s t hdom hT hN0 hL hC hLD hg' hst hσ h26
  rcases offBand4 hdom hT hL hLD hg' with hR | ⟨h02, h46, h52, h06⟩
  · exact hR
  by_cases hlow : ⟪x 4, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫ ∧ ⟪x 5, x 6 - x 3⟫ ≤ ⟪x 0, x 6 - x 3⟫
  · exact h x F s t hdom hT hN0 hL hC hLD hg' hst hσ h26 hlow.1 hlow.2
  set zf : Fin 5 → ℝ := fun i => ⟪x (OffBandView36.idx552 i), x 6 - x 3⟫ with hzf
  have heq : OffBandView36.rk552 zf 1 = OffBandView36.rk552 zf 4 := by
    have h14 : zf 1 = zf 4 := h26
    apply Fin.ext
    simp only [OffBandView36.rk552]
    rw [h14]
  have hor : OffBandView36.rk552 zf 0 < OffBandView36.rk552 zf 2 ∨
      OffBandView36.rk552 zf 0 < OffBandView36.rk552 zf 3 := by
    rw [not_and_or, not_le, not_le] at hlow
    rcases hlow with h4 | h5
    · exact Or.inl ((OffBandView36.rk552_lt_iff zf 0 2).1 h4)
    · exact Or.inr ((OffBandView36.rk552_lt_iff zf 0 3).1 h5)
  have hnv := fin_tie (OffBandView36.rk552 zf) ((OffBandView36.rk552_lt_iff zf 0 1).1 h02)
    ((OffBandView36.rk552_lt_iff zf 2 4).1 h46) ((OffBandView36.rk552_lt_iff zf 3 1).1 h52)
    ((OffBandView36.rk552_lt_iff zf 0 4).1 h06) heq hor
  exact Gen.lexAny_isRupert F (EdgeViewLink.inj_of_fac24 F)
    (OffBandView36.lexAny_view36 F (OffBandShape.n2u_pos F hg') hnv)

/-- `OffBandStrict` from the residual tie stratum alone. -/
theorem offBandStrict_of_low (h : OffBandTie26Low) : OffBandShape.OffBandStrict :=
  offBandStrict_of_tie26 (offBandTie26_of_low h)

end Minimality.OffBandDepths
