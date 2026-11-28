module

public import Minimality.Type24OffOB1K0C
public import Minimality.Type24OffOB1E26
public import Minimality.Type24ViewGen

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the e26 rims on `kJ = 0 ∩ S3` (job IMPK0)

nopert229 notes/RESMAP-OFFOB1.md section IMPK0.

On `kJ = 0` with the S3 tie `f3(x 2) = f3(x 6)` (the edge `2 6` parallel to the face `0345`) the corner `a4 ≥ 1`
has `a4 = a5` (`k0_a45_of_s3`) and `kJ_obl` becomes `b4 + c4 = b5 + c5` (oblique frame at `1`).  Both edges `2 6`
and `4 5` are then parallel to `d = x 2 - x 6`, which is level 1 of the e26 view `(x 2 - x 6, -N3, x 0 - x 4)` and,
reversed, of its mirror `(x 6 - x 2, -N3, x 0 - x 5)`.  The e26 rim `0 1 6 3 5` (main, `0345` down by S3) and the
mirror rim `0 1 2 3 4` share `0, 1, 3`; the main one takes the lower end `6` of the edge `2 6` and the upper end `5`
of `4 5`, the mirror the other ends.

**`k0s3_rim`**: with `p_v = ⟪x v, d⟫` and `0` not tied with `1` at level 1, one of the two rims is `RobUniLex`.
Six clauses on the `p_v` follow from the frame at `1` and the face decomposition `x 3 - x 0 = s e4 + t e5`
(`ik0_clauses`; `σ = b4 + c4 = b5 + c5`, `A = a4 = a5`, `|d|² = p2 - p6 > 0`):
* `p4 - p0 - (A - 1)(p0 - p1) - σ (p6 - p1) = b4 |d|² > 0` and `p5 - p0 - (A - 1)(p0 - p1) - σ (p2 - p1) =
  -c5 |d|² < 0` (the reps of `4`, `5`);
* `p5 - p4 = (b5 - b4) |d|² > 0` (frame sign `a4 b5 - a5 b4 > 0`) and `p3 - p0 = s (p4 - p0) + t (p5 - p0)`, so
  `5` is above `0` or `3`, `4` below `0` or `3`, and (eliminating `p4`, `p5`) `(p3 - p0) - (s + t)(A - 1)(p0 - p1)
  - (s + t) σ (p6 - p1) > 0`, the same `< 0` with `p2`.
The two-rim CNF checker `cnf2` (choices, Warshall closure on the 7 vertices, `pairsRU` of each rim; the mirror rim
reads the pairs reversed since its level 1 is `-p`) closes both cases `p0 < p1`, `p1 < p0` by `decide`
(`rim2_of_cnf`).  Neither the K0 piece letters (`K0Res2`, `K0DiagRes`, `K0PeakRes`) nor a metric sign is used.

**`lexAny_of_k0P`**: on `kJ = 0 ∩ S3`, `a4 ≥ 1`, the frame sign, a decomposition and `⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0`,
the facets `126`, `236` up in the e26 view and in its mirror give `LexAny` (main or mirror `E26ViewOK`).  Not
derived: those four facet letters (level 2: `⟪N5, N3⟫ < 0`, `⟪N7, N3⟫ < 0`, both views share it); on the sampled
K0 piece `126` never fails and `236` fails on 9 of 1044 points, all closed by `BsCond`.

Residue: `K0E26Res` (on `kJ = 0 ∩ S3`, `a4 > 1` or `a5 > 1`: the level-1 tie of `0` and `1` or a facet letter
fails, and `BsCond` fails), `Q45ResWR11` (= `Q45ResWR9` and `K0E26Res` at a decomposition), **`OpenSpecialR11`**
(equivalent to `OpenSpecialR9`) and its chains.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IK0
open Minimality.LexCell Minimality.T24.ViewGen

/-! ### A CNF certificate for "one of two rims is `RobUniLex`" -/

/-- The main e26 rim `0 1 6 3 5` and the mirror rim `0 1 2 3 4` (vertices of `x`). -/
def rimMl : List ℕ := [0, 1, 6, 3, 5]
def rimWl : List ℕ := [0, 1, 2, 3, 4]

/-- Rim position pairs `(i, j)` whose vertex pair `(c i, c j)` lies in `C`. -/
def posPairs (c : List ℕ) (C : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range 5).flatMap fun i => (List.range 5).map fun j => (i, j)).filter
    fun ij => decide ((c.getD ij.1 0, c.getD ij.2 0) ∈ C)

/-- Rim position pairs `(i, j)` whose REVERSED vertex pair `(c j, c i)` lies in `C`. -/
def posPairsRev (c : List ℕ) (C : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((List.range 5).flatMap fun i => (List.range 5).map fun j => (i, j)).filter
    fun ij => decide ((c.getD ij.2 0, c.getD ij.1 0) ∈ C)

/-- One choice of strict vertex pairs: inconsistent, or the main rim passes, or the mirror rim (reversed) passes. -/
def ru2 (R : List (ℕ × ℕ)) : Bool :=
  (closeW 7 R).any (fun p => p.1 == p.2) || pairsRU 5 (posPairs rimMl (closeW 7 R)) ||
    pairsRU 5 (posPairsRev rimWl (closeW 7 R))

/-- Every choice of one vertex pair per clause passes `ru2`. -/
def cnf2 (cls : List (List (ℕ × ℕ))) : Bool := (choices cls).all ru2

theorem mem_posPairs {c : List ℕ} {C : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : p ∈ posPairs c C) :
    p.1 < 5 ∧ p.2 < 5 ∧ (c.getD p.1 0, c.getD p.2 0) ∈ C := by
  simp only [posPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨i, hi, j, hj, rfl⟩, hm⟩ := h
  exact ⟨hi, hj, hm⟩

theorem mem_posPairsRev {c : List ℕ} {C : List (ℕ × ℕ)} {p : ℕ × ℕ} (h : p ∈ posPairsRev c C) :
    p.1 < 5 ∧ p.2 < 5 ∧ (c.getD p.2 0, c.getD p.1 0) ∈ C := by
  simp only [posPairsRev, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨i, hi, j, hj, rfl⟩, hm⟩ := h
  exact ⟨hi, hj, hm⟩

/-- **Two-rim certificate**: real heights `φ` of the vertices, a main rim whose lex order refines `φ` and a mirror
rim whose lex order refines `-φ`; clauses of strict pairs `φ a < φ b` with `cnf2 = true` give one of the two
`RobUniLex`. -/
theorem rim2_of_cnf (φ : ℕ → ℝ) (zM zW : ZMod 5 → ℝ × ℝ × ℝ)
    (hM : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimMl.getD i 0) < φ (rimMl.getD j 0) → LexLt3 (zM i) (zM j))
    (hW : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimWl.getD j 0) < φ (rimWl.getD i 0) → LexLt3 (zW i) (zW j))
    (cls : List (List (ℕ × ℕ))) (h : CnfP (fun p : ℕ × ℕ => φ p.1 < φ p.2) cls) (hok : cnf2 cls = true) :
    RobUniLex zM ∨ RobUniLex zW := by
  obtain ⟨ch, hch, hall⟩ := exists_choice h.forall
  have hC : ∀ q ∈ closeW 7 ch, φ q.1 < φ q.2 :=
    foldl_wStep_sound (P := fun a b => φ a < φ b) (fun _ _ _ => lt_trans) (List.range 7) ch hall
  have hr := List.all_eq_true.1 hok ch hch
  simp only [ru2, Bool.or_eq_true] at hr
  rcases hr with (hr | hr) | hr
  · obtain ⟨p, hp, hpp⟩ := List.any_eq_true.1 hr
    have := hC p hp
    rw [beq_iff_eq.1 hpp] at this
    exact absurd this (lt_irrefl _)
  · refine Or.inl (robUniLex_of_pairs zM _ (fun p hp => ?_) hr)
    obtain ⟨h1, h2, hm⟩ := mem_posPairs hp
    exact hM p.1 p.2 h1 h2 (hC _ hm)
  · refine Or.inr (robUniLex_of_pairs zW _ (fun p hp => ?_) hr)
    obtain ⟨h1, h2, hm⟩ := mem_posPairsRev hp
    exact hW p.1 p.2 h1 h2 (hC _ hm)

/-- The two certificates (`p0 < p1`, `p1 < p0`; clauses satisfied by the split are dropped). -/
theorem cnf2_k0s3_lt : cnf2 [[(0, 1)], [(0, 5), (3, 5)], [(3, 0), (1, 0), (1, 2)], [(4, 0), (4, 3)],
    [(5, 0), (1, 0), (1, 2)]] = true := by decide

theorem cnf2_k0s3_gt : cnf2 [[(1, 0)], [(0, 3), (0, 1), (6, 1)], [(0, 5), (3, 5)], [(4, 0), (4, 3)],
    [(0, 4), (0, 1), (6, 1)]] = true := by decide

/-! ### The six clauses on `kJ = 0 ∩ S3` -/

/-- The level-1 heights `φ v = ⟪x v, x 2 - x 6⟫` on `kJ = 0 ∩ S3`: the two frame identities, the edge `4 5` and the
face decomposition, as used by the clauses. -/
theorem ik0_ids (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (φ : ℕ → ℝ)
    (hφ : ∀ v : Fin 7, φ v.val = ⟪x v, x 2 - x 6⟫) :
    0 < oblX2 x 4 + oblX6 x 4 ∧ 0 < φ 2 - φ 6 ∧
      0 < φ 4 - φ 0 - (oblX0 x 4 - 1) * (φ 0 - φ 1) - (oblX2 x 4 + oblX6 x 4) * (φ 6 - φ 1) ∧
      φ 5 - φ 0 - (oblX0 x 4 - 1) * (φ 0 - φ 1) - (oblX2 x 4 + oblX6 x 4) * (φ 2 - φ 1) < 0 ∧ 0 < φ 5 - φ 4 ∧
      φ 3 - φ 0 = s * (φ 4 - φ 0) + t * (φ 5 - φ 0) := by
  have T := M4.type24OfFac F
  have hA := k0_a45_of_s3 F hkJ hS3 h4
  have hk := kJ_obl F hkJ
  have hb4 : 0 < oblX2 x 4 := T.X2_pos (by decide)
  have hc4 : 0 < oblX6 x 4 := T.X6_pos (by decide)
  have hc5 : 0 < oblX6 x 5 := T.X6_pos (by decide)
  have hA0 : 0 < oblX0 x 4 := by linarith
  have hσ : oblX2 x 5 + oblX6 x 5 = oblX2 x 4 + oblX6 x 4 := by
    rw [← hA] at hk
    have := mul_left_cancel₀ hA0.ne' hk
    linarith
  have hb54 : 0 < oblX2 x 5 - oblX2 x 4 := by
    rw [← hA] at b3
    have : 0 < oblX0 x 4 * (oblX2 x 5 - oblX2 x 4) := by linarith
    exact pos_of_mul_pos_right this hA0.le
  have g0 : ⟪x 0, x 2 - x 6⟫ = φ 0 := (hφ 0).symm
  have g1 : ⟪x 1, x 2 - x 6⟫ = φ 1 := (hφ 1).symm
  have g2 : ⟪x 2, x 2 - x 6⟫ = φ 2 := (hφ 2).symm
  have g3 : ⟪x 3, x 2 - x 6⟫ = φ 3 := (hφ 3).symm
  have g4 : ⟪x 4, x 2 - x 6⟫ = φ 4 := (hφ 4).symm
  have g5 : ⟪x 5, x 2 - x 6⟫ = φ 5 := (hφ 5).symm
  have g6 : ⟪x 6, x 2 - x 6⟫ = φ 6 := (hφ 6).symm
  have hd : x 2 - x 6 ≠ 0 := sub_ne_zero.2 (fun h => by have := T.inj h; exact absurd this (by decide))
  have hdd : 0 < φ 2 - φ 6 := by
    rw [← g2, ← g6, ← inner_sub_left]; exact real_inner_self_pos.2 hd
  have r4 := rep_inner F 4 (x 2 - x 6)
  have r5 := rep_inner F 5 (x 2 - x 6)
  simp only [inner_sub_left, g0, g1, g2, g4, g5, g6] at r4 r5
  rw [← hA] at r5
  have e3 : φ 3 - φ 0 = s * (φ 4 - φ 0) + t * (φ 5 - φ 0) := by
    have := congrArg (fun v => ⟪v, x 2 - x 6⟫) hdec
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left, g0, g3, g4, g5] at this
    exact this
  refine ⟨by positivity, hdd, ?_, ?_, ?_, e3⟩
  · have : φ 4 - φ 0 - (oblX0 x 4 - 1) * (φ 0 - φ 1) - (oblX2 x 4 + oblX6 x 4) * (φ 6 - φ 1) =
        oblX2 x 4 * (φ 2 - φ 6) := by linear_combination r4
    rw [this]; positivity
  · have : φ 5 - φ 0 - (oblX0 x 4 - 1) * (φ 0 - φ 1) - (oblX2 x 4 + oblX6 x 4) * (φ 2 - φ 1) =
        -(oblX6 x 5 * (φ 2 - φ 6)) := by linear_combination r5 + (φ 2 - φ 1) * hσ
    rw [this]; have := mul_pos hc5 hdd; linarith
  · have : φ 5 - φ 4 = (oblX2 x 5 - oblX2 x 4) * (φ 2 - φ 6) := by
      linear_combination r5 - r4 + (φ 6 - φ 1) * hσ
    rw [this]; positivity

/-! ### The rim lemma -/

theorem rimEB_val : ∀ i : ℕ, i < 5 → (rimEB (i : ZMod 5)).val = rimMl.getD i 0 := by decide

theorem rimEB_pi_val : ∀ i : ℕ, i < 5 → (Sym.pi24 (rimEB (i : ZMod 5))).val = rimWl.getD i 0 := by decide

/-- **One of the two e26 rims is `RobUniLex`** on `kJ = 0 ∩ S3` (corner `a4 ≥ 1`, frame sign `a4 b5 > a5 b4`, a
decomposition), off the level-1 tie of `0` and `1`. -/
theorem k0s3_rim (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) :
    RobUniLex (e26Z F rimEB) ∨ RobUniLex (e26Z (Sym.sym24 F) rimEB) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℝ, ∀ v : Fin 7, φ v.val = ⟪x v, x 2 - x 6⟫ :=
    ⟨fun n => if h : n < 7 then ⟪x ⟨n, h⟩, x 2 - x 6⟫ else 0, fun v => by simp [v.isLt]⟩
  obtain ⟨hσ, hdd, i4, i5, i45, e3⟩ := ik0_ids F hkJ hS3 h4 b3 hdec φ hφ
  set A := oblX0 x 4
  set σ := oblX2 x 4 + oblX6 x 4
  have hA1 : 0 ≤ A - 1 := by linarith
  have hst0 : 0 ≤ s + t := by linarith
  -- the six clauses
  have K2 : φ 0 < φ 5 ∨ φ 3 < φ 5 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2⟩ := hc
    nlinarith [mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ s + t - 1), mul_pos hs0 i45]
  have W2 : φ 4 < φ 0 ∨ φ 4 < φ 3 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2⟩ := hc
    nlinarith [mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ s + t - 1), mul_pos ht0 i45]
  have V1 : φ 5 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    nlinarith [mul_nonneg hA1 (by linarith : (0 : ℝ) ≤ φ 1 - φ 0), mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ φ 1 - φ 2)]
  have V2 : φ 0 < φ 4 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    nlinarith [mul_nonneg hA1 (by linarith : (0 : ℝ) ≤ φ 0 - φ 1), mul_nonneg hσ.le (by linarith : (0 : ℝ) ≤ φ 6 - φ 1)]
  have K1 : φ 0 < φ 3 ∨ φ 0 < φ 1 ∨ φ 6 < φ 1 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    have e : φ 3 - φ 0 = (s + t) * (φ 4 - φ 0) + t * (φ 5 - φ 4) := by linear_combination e3
    nlinarith [mul_pos ht0 i45, mul_pos (by linarith : (0 : ℝ) < s + t) i4,
      mul_nonneg (mul_nonneg hst0 hA1) (by linarith : (0 : ℝ) ≤ φ 0 - φ 1),
      mul_nonneg (mul_nonneg hst0 hσ.le) (by linarith : (0 : ℝ) ≤ φ 6 - φ 1)]
  have W1 : φ 3 < φ 0 ∨ φ 1 < φ 0 ∨ φ 1 < φ 2 := by
    by_contra hc; push Not at hc; obtain ⟨c1, c2, c3⟩ := hc
    have e : φ 3 - φ 0 = (s + t) * (φ 5 - φ 0) - s * (φ 5 - φ 4) := by linear_combination e3
    nlinarith [mul_pos hs0 i45, mul_pos (by linarith : (0 : ℝ) < s + t) (neg_pos.2 i5),
      mul_nonneg (mul_nonneg hst0 hA1) (by linarith : (0 : ℝ) ≤ φ 1 - φ 0),
      mul_nonneg (mul_nonneg hst0 hσ.le) (by linarith : (0 : ℝ) ≤ φ 1 - φ 2)]
  -- the lex links of both rims
  have hM : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimMl.getD i 0) < φ (rimMl.getD j 0) →
      LexLt3 (e26Z F rimEB i) (e26Z F rimEB j) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    simp only [e26Z, e26P, ← hφ, rimEB_val i hi, rimEB_val j hj]
    exact h
  have hW : ∀ i j : ℕ, i < 5 → j < 5 → φ (rimWl.getD j 0) < φ (rimWl.getD i 0) →
      LexLt3 (e26Z (Sym.sym24 F) rimEB i) (e26Z (Sym.sym24 F) rimEB j) := by
    intro i j hi hj h
    apply lexLt3_of_fst
    have n : ∀ v : Fin 7, ⟪x v, x 6 - x 2⟫ = -φ v.val := by
      intro v; rw [← neg_sub, inner_neg_right, hφ]
    simp only [e26Z, e26P, Function.comp_apply, Sym.pi24_2, Sym.pi24_6, n, rimEB_pi_val i hi, rimEB_pi_val j hj]
    linarith
  rcases lt_or_gt_of_ne (show φ 0 ≠ φ 1 by
      intro e; apply h01; rw [inner_sub_left, ← hφ 0, ← hφ 1]; exact sub_eq_zero.2 e) with h | h
  · refine rim2_of_cnf φ _ _ hM hW [[(0, 1)], [(0, 5), (3, 5)], [(3, 0), (1, 0), (1, 2)], [(4, 0), (4, 3)],
      [(5, 0), (1, 0), (1, 2)]] ?_ cnf2_k0s3_lt
    exact ⟨h, K2, W1, W2, V1⟩
  · refine rim2_of_cnf φ _ _ hM hW [[(1, 0)], [(0, 3), (0, 1), (6, 1)], [(0, 5), (3, 5)], [(4, 0), (4, 3)],
      [(0, 4), (0, 1), (6, 1)]] ?_ cnf2_k0s3_gt
    exact ⟨h, K1, K2, W2, V2⟩

/-! ### The closing lemma and the residue -/

/-- **The K0 ∩ S3 piece closes** (`K0E26`): on `kJ = 0 ∩ S3` (corner `a4 ≥ 1`, frame sign, a decomposition), off
the level-1 tie of `0` and `1` along `x 2 - x 6`, the facets `126`, `236` up in the e26 view and in its mirror give
a lex cell (main or mirror `E26ViewOK`, rim `0 1 6 3 5` resp. `0 1 2 3 4`, by `k0s3_rim`).  The K0 piece letters
`K0Res2`, `K0DiagRes`, `K0PeakRes` and `a4 > 1` are not needed. -/
theorem lexAny_of_k0P (F : S0xFac 9 s0x_S24 x) (hkJ : det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0)
    (hS3 : F.f 3 (x 2) = F.f 3 (x 6)) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    (h01 : ⟪x 0 - x 1, x 2 - x 6⟫ ≠ 0) (hU : E26Up F 5 ∧ E26Up F 7)
    (hUs : E26Up (Sym.sym24 F) 5 ∧ E26Up (Sym.sym24 F) 7) : Gen.LexAny F := by
  rcases k0s3_rim F hkJ hS3 h4 b3 hs0 ht0 hst hdec h01 with hR | hR
  · exact lexAny_of_e26View F ⟨hU.1, hU.2, Or.inr ⟨e26_dn3 F hS3.le, hR⟩⟩
  · refine lexAny_of_e26View_sym F ⟨hUs.1, hUs.2, Or.inr ⟨e26_dn3 (Sym.sym24 F) ?_, hR⟩⟩
    have e : Sym.sig24 3 = 3 := by decide
    simp only [Sym.sym24_f, e, Function.comp_apply, Sym.pi24_2, Sym.pi24_6]
    exact hS3.ge

/-- What a residue point satisfies on `kJ = 0 ∩ S3`: the level-1 tie of `0` and `1` along `x 2 - x 6`, or one of the
facet letters `126`, `236` up fails in the e26 view or in its mirror; and the Bs view's conditions fail. -/
def K0E26Res (F : S0xFac 9 s0x_S24 x) (t : ℝ) : Prop :=
  det3 (x 5 - x 6) (x 2 - x 6) (x 4 - x 6) = 0 → F.f 3 (x 2) = F.f 3 (x 6) →
    (⟪x 0 - x 1, x 2 - x 6⟫ = 0 ∨ ¬ (E26Up F 5 ∧ E26Up F 7) ∨ ¬ (E26Up (Sym.sym24 F) 5 ∧ E26Up (Sym.sym24 F) 7)) ∧
      ¬ BsCond F t

/-- **Off the lex cells the K0 ∩ S3 letters fail** (`lexAny_of_k0P`, `bsViewOK_of`). -/
theorem k0E26Res_of (F : S0xFac 9 s0x_S24 x) (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) {s t : ℝ} (hs0 : 0 < s) (ht0 : 0 < t)
    (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hL : ¬ Gen.LexAny F) :
    K0E26Res F t := by
  intro hkJ hS3
  refine ⟨?_, fun hB => hL (lexAny_of_bsView F (bsViewOK_of F hs0 ht0 hdec hB))⟩
  by_contra hc
  simp only [not_or, not_not] at hc
  exact hL (lexAny_of_k0P F hkJ hS3 h4 b3 hs0 ht0 hst hdec hc.1 hc.2.1 hc.2.2)

/-- `Q45ResWR9` with the K0 ∩ S3 letters failing at a decomposition. -/
def Q45ResWR11 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR9 F ∧ ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ 1 < s + t ∧ x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧
    K0E26Res F t

/-- **`Q45ResWR9 ⊆ Q45ResWR11`** off the lex cells, under the corner and the frame sign. -/
theorem q45ResWR11_of_R9 {F : S0xFac 9 s0x_S24 x} (h4 : 1 ≤ oblX0 x 4)
    (b3 : 0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4) (hL : ¬ Gen.LexAny F) (h : Q45ResWR9 F) :
    Q45ResWR11 F := by
  obtain ⟨s, t, hs, ht, hst, hd, -⟩ := h.1.2
  exact ⟨h, s, t, hs, ht, hst, hd, k0E26Res_of F h4 b3 hs ht hst hd hL⟩

/-- [OPEN] **The special piece after IMPK0, Rupert form**: `OpenSpecialR9` with `Q45ResWR11` in place of
`Q45ResWR9` (equivalent to it: `openSpecialR11_iff_R9`). -/
def OpenSpecialR11 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR11 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR11 ↔ OpenSpecialR9` (`q45ResWR11_of_R9` with `¬ LexAny` from `HoleFull`). -/
theorem openSpecialR11_iff_R9 : OpenSpecialR11 ↔ OpenSpecialR9 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR11_of_R9 h4 b3 hF.1.2.2.2.1 hr) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR11 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R11 (h : OpenSpecialR11) : OpenSpecialQU :=
  openSpecialQU_of_R9 (openSpecialR11_iff_R9.1 h)

/-- [PROVED] Generic + special (after IMPK0) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R11 (h1 : OpenOB1) (h2 : OpenSpecialR11) : Open24Rupert :=
  open24Rupert_of_split_R9 h1 (openSpecialR11_iff_R9.1 h2)

end IK0

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR11` (IMPK0). -/
theorem open24Rupert_of_cellCoverEmpty28_R11 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR11) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R9 hN (OSpec.openSpecialR11_iff_R9.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR11`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R11 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR11) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R9 hN (OSpec.openSpecialR11_iff_R9.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR11`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R11 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR11) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R9 hN (OSpec.openSpecialR11_iff_R9.1 hS)

end Minimality.T24.Cell
