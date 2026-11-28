module

public import Minimality.Type24OffOB1IJ64D

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.H21 Minimality.FaceChord Minimality.T24.SAT Minimality.T24.Stmt Minimality.T24.Q45
  Minimality.T24.Reg Minimality.T24.A19

/-!
# Type 24 off `OB1`: the right-angle `64` tie seen along the edge `0 5` (job J64EDGE)

nopert229 notes/RESMAP-OFFOB1.md section J64EDGE.  `J64RightL` (Type24OffOB1IJ64D.lean) left the right-angle `64`
tie (`x 6 - x 4 ⊥ e4, e5`, `x 0 - x 4 ⊥ x 3 - x 4`) where neither `J64RN4` nor `J64RE4` applies.  Here the views
have level 1 along the polytope EDGE `e5 = x 5 - x 0`, so every level-1 facet sign is membership (`012 016 046` down,
`235` up, `025 0345` edge-on) or an identity of the quad decomposition `x 3 - x 0 = s e4 + t e5`:
`126`: `(a5 - 1) f126(x 0)`; `236`: `t ⟪N7, e5⟫ = (s - 1) f236(x 0) - s f236(x 4)`; `346`:
`t ⟪N8, e5⟫ = (s - 1) f346(x 0)`; and the right angle gives `(1 - s) |e4|² = t ⟪e4, e5⟫`, so `s < 1` iff
`c = ⟪e4, e5⟫ > 0`.  Heights along `e5`: `0` at `0`, `c` at `4` and `6` (the tie), `4 < 3` (Gram).

* **`J64E5B`** (`lexAny_of_j64E5B`): `c > 0` and `2` below `6` along `e5`: the view `(e5, x 0 - x 1, x 6 - x 0)`
  (down `012 016 046 126`, rim `0 2 6 4`; letters `0 < 4` and `2 < 6`).  No tie needed.
* **`J64E5A`** (`lexAny_of_j64E5A`): `c > 0`, not the double wall, `2` above `6` along `e5` and `5` not a valley
  (`5` above `2` or above `3`): the view `(e5, x 4 - x 5, -N3)` (up `235 236 346`, rim `2 5 3 4 6`).  The tie of
  `4, 6` at levels 1, 2 is broken by `-N3` at level 3 (`0345` down there: the contradictory level choice that kills
  every `e5` view in the `5`-valley).
* **`J64E5C`** (`lexAny_of_j64E5C`): the `c < 0` twin when `236` is up along `e5`: same view, up `235 236`, rim
  `2 5 3 6`, letter "`5` above `2` or `3`, or `2` below `6`".
* Residue `J64E5L` (all three fail), `J64RightE`, `Q45ResWR31 = Q45ResWR29 ∧ J64RightE F`,
  **`OpenSpecialR31`** `↔ OpenSpecialR29`, chains `_R31`.
-/

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64E
open Minimality.LexCell Minimality.GenRev Minimality.T24.ViewGen

/-- The quad identities behind the `e5` views: `t ⟪N7, e5⟫ = (s - 1) f236(x 0) - s f236(x 4)`,
`t ⟪N8, e5⟫ = (s - 1) f346(x 0)`, and, with the right angle `0 4 3`, `(1 - s) |e4|² = t c`. -/
theorem j64e5_quad (F : S0xFac 9 s0x_S24 x) {s t : ℝ}
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    t * ⟪F.N 7, x 5 - x 0⟫ = (s - 1) * F.f 7 (x 0) - s * F.f 7 (x 4) ∧
    t * ⟪F.N 8, x 5 - x 0⟫ = (s - 1) * F.f 8 (x 0) := by
  have h7 := congrArg (fun v => ⟪F.N 7, v⟫) hdec
  have h8 := congrArg (fun v => ⟪F.N 8, v⟫) hdec
  simp only [inner_add_right, real_inner_smul_right] at h7 h8
  rw [F.inner_sub 7 3 0, F.inner_sub 7 4 0, F.zero 7 3 (by decide)] at h7
  rw [F.inner_sub 8 3 0, F.inner_sub 8 4 0, F.zero 8 3 (by decide), F.zero 8 4 (by decide)] at h8
  constructor <;> linarith

/-- The right-angle identity: `⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s) |e4|² - t c`. -/
theorem j64e5_ra {s t : ℝ} (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    ⟪x 0 - x 4, x 3 - x 4⟫ = (1 - s) * ⟪x 4 - x 0, x 4 - x 0⟫ - t * ⟪x 4 - x 0, x 5 - x 0⟫ := by
  rw [show x 0 - x 4 = -(x 4 - x 0) by abel, j64_d34 hdec, inner_neg_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]; ring

/-- **`4` below `3` along `e5`** at the right angle: `|e4|² ⟪x 3 - x 4, e5⟫ = t (|e4|² |e5|² - c²) > 0`. -/
theorem j64e5_43 (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    ⟪x 4, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
  obtain ⟨s, t, _hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  set u := x 4 - x 0 with hu
  set v := x 5 - x 0 with hv
  have hu0 : u ≠ 0 := ViewGen.sub_ne_zero_of_ne F (by decide)
  have n4u : ⟪F.N 4, u⟫ = 0 := by
    rw [hu, F.inner_sub 4 4 0, F.zero 4 4 (by decide), F.zero 4 0 (by decide)]; ring
  have n4v : ⟪F.N 4, v⟫ ≠ 0 := by
    rw [hv, F.inner_sub 4 5 0, F.zero 4 0 (by decide)]; linarith [F.neg 4 5 (by decide)]
  have hG := Q45.gram_pos u v (F.N 4) hu0 n4u n4v
  have hE0 : 0 < ⟪u, u⟫ := real_inner_self_pos.mpr hu0
  have hR := j64e5_ra hdec
  rw [hra] at hR
  have e : ⟪x 3 - x 4, v⟫ = (s - 1) * ⟪u, v⟫ + t * ⟪v, v⟫ := by
    rw [j64_d34 hdec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have key : ⟪u, u⟫ * ⟪x 3 - x 4, v⟫ = t * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
    rw [e]; linear_combination ⟪u, v⟫ * hR
  have : 0 < ⟪x 3 - x 4, v⟫ := by
    have := mul_pos ht0 hG; rw [← key] at this; exact pos_of_mul_pos_right this hE0.le
  rw [inner_sub_left] at this; linarith

/-- `s < 1` iff `c > 0` at the right angle; here the two signs used: `c > 0 → s < 1`, `c < 0 → 1 < s`. -/
theorem j64e5_s (F : S0xFac 9 s0x_S24 x) {s t : ℝ} (ht0 : 0 < t)
    (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) :
    (0 < ⟪x 4 - x 0, x 5 - x 0⟫ → s < 1) ∧ (⟪x 4 - x 0, x 5 - x 0⟫ < 0 → 1 < s) := by
  have hE0 : 0 < ⟪x 4 - x 0, x 4 - x 0⟫ := real_inner_self_pos.mpr (ViewGen.sub_ne_zero_of_ne F (by decide))
  have hR := j64e5_ra hdec
  rw [hra] at hR
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · by_contra h; push Not at h
    nlinarith [mul_pos ht0 hc, mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) hE0.le]
  · by_contra h; push Not at h
    nlinarith [mul_pos ht0 (by linarith : (0 : ℝ) < -⟪x 4 - x 0, x 5 - x 0⟫),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) hE0.le]

/-- `f126(x v) = a_v f126(x 0)`. -/
theorem j64e5_ev5 (F : S0xFac 9 s0x_S24 x) (v : Fin 7) : F.f 5 (x v) = oblX0 x v * F.f 5 (x 0) := by
  have e := M4.fac_eval F 5 v
  rw [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at e
  rw [e]; ring

def rimE5B : ZMod 4 → Fin 7 := ![0, 2, 6, 4]
def UE5B : Finset (Fin 9) := {2, 3, 6, 7, 8}
def DnE5B : Finset (Fin 9) := {0, 1, 4, 5}

set_option maxHeartbeats 1000000 in
/-- **`J64E5B`: `2` below `6` along `e5` closes the right angle with `c > 0`**: with the right angle `0 4 3`,
`⟪e4, e5⟫ > 0`, `a5 ≥ 1` and `⟪x 2, e5⟫ < ⟪x 6, e5⟫`, the view `(x 5 - x 0, x 0 - x 1, x 6 - x 0)` is a lex cell
(down `012 016 046 126`, rim `0 2 6 4`: `0 < 4` is `c > 0`). -/
theorem lexAny_of_j64E5B (F : S0xFac 9 s0x_S24 x) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ha5 : 1 ≤ oblX0 x 5)
    (hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).1 hc
  obtain ⟨k7, k8⟩ := j64e5_quad F hdec
  have q7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k7]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) < -F.f 7 (x 0)), mul_pos hs0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))]
    exact pos_of_mul_pos_right this ht0.le
  have q8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    exact pos_of_mul_pos_right this ht0.le
  have l5 : LexPos3 (-⟪F.N 5, x 5 - x 0⟫) (-⟪F.N 5, x 0 - x 1⟫) (-⟪F.N 5, x 6 - x 0⟫) := by
    have v5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
      rw [F.inner_sub 5 5 0, j64e5_ev5 F 5]; ring
    rcases ha5.lt_or_eq with h | h
    · left; rw [v5]; nlinarith [F.neg 5 0 (by decide)]
    · right; refine ⟨by rw [v5, ← h]; ring, Or.inl ?_⟩
      rw [F.inner_sub 5 0 1, F.zero 5 1 (by decide)]; linarith [F.neg 5 0 (by decide)]
  have r04 : ⟪x 0, x 5 - x 0⟫ < ⟪x 4, x 5 - x 0⟫ := by
    have := hc; rw [inner_sub_left] at this; linarith
  exact lexAny_of_view F ![.pair 5 0, .pair 0 1, .pair 6 0] 0 rimE5B UE5B DnE5B
    [(7, 0, .pos), (8, 0, .pos)] ⟨q7, q8⟩ [[(0, 4, 0, .neg)], [(2, 6, 0, .neg)]] ⟨r04, hlet⟩
    [(5, false)] l5 [] trivial (by decide)

def rimE5A : ZMod 5 → Fin 7 := ![2, 5, 3, 4, 6]
def UE5A : Finset (Fin 9) := {6, 7, 8}
def DnE5A : Finset (Fin 9) := {0, 1, 2, 3, 4, 5}

/-- `126` is lex-down in the view `(e5, x 4 - x 5, *)` off the double wall (`a5 ≥ 1`, `a4 > 1` or `a5 > 1`). -/
theorem j64e5_l5 (F : S0xFac 9 s0x_S24 x) (ha5 : 1 ≤ oblX0 x 5) (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5) (w : ℝ) :
    LexPos3 (-⟪F.N 5, x 5 - x 0⟫) (-⟪F.N 5, x 4 - x 5⟫) w := by
  have v5 : ⟪F.N 5, x 5 - x 0⟫ = (oblX0 x 5 - 1) * F.f 5 (x 0) := by
    rw [F.inner_sub 5 5 0, j64e5_ev5 F 5]; ring
  have P5 := F.neg 5 0 (by decide)
  rcases ha5.lt_or_eq with h | h
  · left; rw [v5]; nlinarith
  · right; refine ⟨by rw [v5, ← h]; ring, Or.inl ?_⟩
    have h4 : 1 < oblX0 x 4 := ha.resolve_right (by rw [← h]; exact lt_irrefl _)
    rw [F.inner_sub 5 4 5, j64e5_ev5 F 4, j64e5_ev5 F 5, ← h]; nlinarith

set_option maxHeartbeats 1000000 in
/-- **`J64E5A`: the `e5` view off the `5`-valley, `c > 0`**: on the tie with the right angle `0 4 3`,
`⟪e4, e5⟫ > 0`, off the double wall, `2` above `6` and `5` above `2` or `3` along `e5`, the view
`(x 5 - x 0, x 4 - x 5, -N3)` is a lex cell (up `235 236 346`, rim `2 5 3 4 6`; `4 ~ 6` at levels 1, 2 by the tie,
`4 < 6` at level 3). -/
theorem lexAny_of_j64E5A (F : S0xFac 9 s0x_S24 x) (h4 : ⟪x 6 - x 4, x 4 - x 0⟫ = 0)
    (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0) (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0)
    (hc : 0 < ⟪x 4 - x 0, x 5 - x 0⟫) (ha5 : 1 ≤ oblX0 x 5) (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (h62 : ⟪x 6, x 5 - x 0⟫ < ⟪x 2, x 5 - x 0⟫)
    (hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).1 hc
  obtain ⟨k7, k8⟩ := j64e5_quad F hdec
  have q7 : 0 < ⟪F.N 7, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 7, x 5 - x 0⟫ := by
      rw [k7]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 7 0 (by decide)] :
        (0 : ℝ) < -F.f 7 (x 0)), mul_pos hs0 (by linarith [F.neg 7 4 (by decide)] : (0 : ℝ) < -F.f 7 (x 4))]
    exact pos_of_mul_pos_right this ht0.le
  have q8 : 0 < ⟪F.N 8, x 5 - x 0⟫ := by
    have : 0 < t * ⟪F.N 8, x 5 - x 0⟫ := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - s) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    exact pos_of_mul_pos_right this ht0.le
  have r46a : ⟪x 4, x 5 - x 0⟫ = ⟪x 6, x 5 - x 0⟫ := by
    have := h5; rw [inner_sub_left] at this; linarith
  have r46b : ⟪x 4, x 4 - x 5⟫ = ⟪x 6, x 4 - x 5⟫ := by
    have e : ⟪x 6 - x 4, x 4 - x 5⟫ = ⟪x 6 - x 4, x 4 - x 0⟫ - ⟪x 6 - x 4, x 5 - x 0⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    rw [h4, h5, sub_zero, inner_sub_left] at e; linarith
  exact lexAny_of_view F ![.pair 5 0, .pair 4 5, .nrm 3 false] 0 rimE5A UE5A DnE5A
    [(7, 0, .pos), (8, 0, .pos)] ⟨q7, q8⟩
    [[(4, 6, 0, .zero)], [(4, 6, 1, .zero)], [(4, 3, 0, .neg)], [(6, 2, 0, .neg)], [(2, 5, 0, .neg), (3, 5, 0, .neg)]]
    ⟨r46a, r46b, j64e5_43 F hra, h62, hlet⟩
    [(5, false)] (j64e5_l5 F ha5 ha _) [] trivial (by decide)

def rimE5C : ZMod 4 → Fin 7 := ![2, 5, 3, 6]
def UE5C : Finset (Fin 9) := {6, 7}
def DnE5C : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 8}

set_option maxHeartbeats 1000000 in
/-- **`J64E5C`: the `c < 0` twin of `J64E5A`**: on the tie (`x 6 - x 4 ⊥ e5`) with the right angle, `⟪e4, e5⟫ < 0`
(`346` down along `e5`), `236` up along `e5`, off the double wall, and `5` above `2` or `3` or `2` below `6` along
`e5`, the view `(x 5 - x 0, x 4 - x 5, -N3)` is a lex cell (up `235 236`, rim `2 5 3 6`). -/
theorem lexAny_of_j64E5C (F : S0xFac 9 s0x_S24 x) (h5 : ⟪x 6 - x 4, x 5 - x 0⟫ = 0)
    (hra : ⟪x 0 - x 4, x 3 - x 4⟫ = 0) (hc : ⟪x 4 - x 0, x 5 - x 0⟫ < 0) (h236 : 0 < ⟪F.N 7, x 5 - x 0⟫)
    (ha5 : 1 ≤ oblX0 x 5) (ha : 1 < oblX0 x 4 ∨ 1 < oblX0 x 5)
    (hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨
      ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫) : Gen.LexAny F := by
  obtain ⟨s, t, _hs0, ht0, _hst, hdec⟩ := Minimality.T24.RimFromSigns.lemmaM_quad_decomp F
  have hs1 := (j64e5_s F ht0 hdec hra).2 hc
  obtain ⟨_, k8⟩ := j64e5_quad F hdec
  have q8 : ⟪F.N 8, x 5 - x 0⟫ < 0 := by
    have : t * ⟪F.N 8, x 5 - x 0⟫ < 0 := by
      rw [k8]; nlinarith [mul_pos (by linarith : (0 : ℝ) < s - 1) (by linarith [F.neg 8 0 (by decide)] :
        (0 : ℝ) < -F.f 8 (x 0))]
    by_contra h; push Not at h; nlinarith [mul_nonneg ht0.le h]
  have r63 : ⟪x 6, x 5 - x 0⟫ < ⟪x 3, x 5 - x 0⟫ := by
    have := h5; rw [inner_sub_left] at this; linarith [j64e5_43 F hra]
  exact lexAny_of_view F ![.pair 5 0, .pair 4 5, .nrm 3 false] 0 rimE5C UE5C DnE5C
    [(7, 0, .pos), (8, 0, .neg)] ⟨h236, q8⟩
    [[(6, 3, 0, .neg)], [(2, 5, 0, .neg), (3, 5, 0, .neg), (2, 6, 0, .neg)]] ⟨r63, hlet⟩
    [(5, false)] (j64e5_l5 F ha5 ha _) [] trivial (by decide)

end IJ64E

end Minimality.T24.OSpec

namespace Minimality.T24.OSpec

variable {x : Fin 7 → ℝ³}

section IJ64ERes
open Minimality.LexCell

/-- What the three `e5` views leave of the right-angle `64` tie: on the tie with the right angle `0 4 3`,
`J64E5B` fails (`c ≤ 0` or `2` not below `6` along `e5`), `J64E5A` fails (`c ≤ 0`, the double wall, `2` not above
`6`, or the `5`-valley: `5` below-or-level with both `2` and `3`) and `J64E5C` fails (`c ≥ 0`, `236` not up, the
double wall, or the `5`-valley with `2` not below `6`). -/
def J64E5L {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  ⟪x 6 - x 4, x 4 - x 0⟫ = 0 → ⟪x 6 - x 4, x 5 - x 0⟫ = 0 → ⟪x 0 - x 4, x 3 - x 4⟫ = 0 →
    (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∨ ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫) ∧
    (⟪x 4 - x 0, x 5 - x 0⟫ ≤ 0 ∨ (oblX0 x 4 ≤ 1 ∧ oblX0 x 5 ≤ 1) ∨ ⟪x 2, x 5 - x 0⟫ ≤ ⟪x 6, x 5 - x 0⟫ ∨
      (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫)) ∧
    (0 ≤ ⟪x 4 - x 0, x 5 - x 0⟫ ∨ ⟪F.N 7, x 5 - x 0⟫ ≤ 0 ∨ (oblX0 x 4 ≤ 1 ∧ oblX0 x 5 ≤ 1) ∨
      (⟪x 5, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫ ∧ ⟪x 5, x 5 - x 0⟫ ≤ ⟪x 3, x 5 - x 0⟫ ∧
        ⟪x 6, x 5 - x 0⟫ ≤ ⟪x 2, x 5 - x 0⟫))

/-- `¬ (a ≤ 1 ∧ b ≤ 1) → 1 < a ∨ 1 < b`. -/
theorem j64e5_dw {a b : ℝ} (h : ¬ (a ≤ 1 ∧ b ≤ 1)) : 1 < a ∨ 1 < b := by
  rcases not_and_or.mp h with h | h
  · exact Or.inl (not_le.mp h)
  · exact Or.inr (not_le.mp h)

/-- **Without a lex cell the right-angle `64` tie satisfies `J64E5L`** (`lexAny_of_j64E5B / A / C`). -/
theorem j64E5L_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (ha5 : 1 ≤ oblX0 x 5) : J64E5L F := by
  intro h4 h5 hra
  refine ⟨?_, ?_, ?_⟩
  · by_contra hn
    rcases not_or.mp hn with ⟨h1, h2⟩
    exact hL (lexAny_of_j64E5B F hra (not_le.mp h1) ha5 (not_le.mp h2))
  · by_contra hn
    rcases not_or.mp hn with ⟨h1, hn⟩
    rcases not_or.mp hn with ⟨h2, hn⟩
    rcases not_or.mp hn with ⟨h3, h4'⟩
    have hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ := by
      rcases not_and_or.mp h4' with h | h
      · exact Or.inl (not_le.mp h)
      · exact Or.inr (not_le.mp h)
    exact hL (lexAny_of_j64E5A F h4 h5 hra (not_le.mp h1) ha5 (j64e5_dw h2) (not_le.mp h3) hlet)
  · by_contra hn
    rcases not_or.mp hn with ⟨h1, hn⟩
    rcases not_or.mp hn with ⟨h2, hn⟩
    rcases not_or.mp hn with ⟨h3, h4'⟩
    have hlet : ⟪x 2, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨ ⟪x 3, x 5 - x 0⟫ < ⟪x 5, x 5 - x 0⟫ ∨
        ⟪x 2, x 5 - x 0⟫ < ⟪x 6, x 5 - x 0⟫ := by
      by_contra hm
      push Not at hm
      exact h4' ⟨hm.1, hm.2.1, hm.2.2⟩
    exact hL (lexAny_of_j64E5C F h5 hra (not_le.mp h1) (not_le.mp h2) ha5 (j64e5_dw h3) hlet)

/-- The `e5` narrowing on both sides: `J64E5L F` (the `64` tie) and `J64E5L (π24 F)` (the `52` tie with the right
angle `0 5 3`). -/
def J64RightE {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S24 x) : Prop :=
  J64E5L F ∧ J64E5L (Sym.sym24 F)

/-- **Without a lex cell, in the region (`a4, a5 ≥ 1`), `J64RightE F`** (`j64E5L_of` for `F` and `π24 F`). -/
theorem j64RightE_of (F : S0xFac 9 s0x_S24 x) (hL : ¬ Gen.LexAny F) (ha4 : 1 ≤ oblX0 x 4)
    (ha5 : 1 ≤ oblX0 x 5) : J64RightE F :=
  ⟨j64E5L_of F hL ha5, j64E5L_of (Sym.sym24 F) (fun h => hL (Sym.lexAny_sym F h))
    (by rw [Sym.oblX0_comp_pi24, Sym.pi24_5]; exact ha4)⟩

/-- `Q45ResWR29` with the right-angle ties narrowed along the edge `0 5` (`J64RightE`). -/
def Q45ResWR31 (F : S0xFac 9 s0x_S24 x) : Prop :=
  Q45ResWR29 F ∧ J64RightE F

/-- **On the hole in the region, `Q45ResWR29 ⊆ Q45ResWR31`** (`j64RightE_of`). -/
theorem q45ResWR31_of_R29 {F : S0xFac 9 s0x_S24 x} (hr : Q45ResWR29 F) (hF : HoleFull x F)
    (h4a : 1 ≤ oblX0 x 4) (h5a : 1 ≤ oblX0 x 5) : Q45ResWR31 F :=
  ⟨hr, j64RightE_of F hF.1.2.2.2.1 h4a h5a⟩

/-- [OPEN] **The special piece with the right-angle ties narrowed along `e5`, Rupert form**: `OpenSpecialR29`
with `Q45ResWR31` in place of `Q45ResWR29` (equivalent to it: `openSpecialR31_iff_R29`). -/
def OpenSpecialR31 : Prop := ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x), ¬ H24K.SAT.OB1 x →
  1 ≤ oblX0 x 4 → 1 ≤ oblX0 x 5 →
  oblX0 x 4 * oblX6 x 3 - oblX0 x 3 * oblX6 x 4 < 0 →
  0 < oblX0 x 3 * oblX2 x 5 - oblX0 x 5 * oblX2 x 3 →
  0 < oblX0 x 4 * oblX2 x 5 - oblX0 x 5 * oblX2 x 4 →
  0 < oblX0 x 5 * oblX6 x 4 - oblX0 x 4 * oblX6 x 5 →
  Q45ResWR31 F → HoleFull x F → IsRupert (univ.image x)

/-- [PROVED] `OpenSpecialR31 ↔ OpenSpecialR29` (`q45ResWR31_of_R29`; the other direction is
`Q45ResWR31 ⊆ Q45ResWR29`). -/
theorem openSpecialR31_iff_R29 : OpenSpecialR31 ↔ OpenSpecialR29 :=
  ⟨fun h x F hO h4 h5 b1 b2 b3 b4 hr hF =>
      h x F hO h4 h5 b1 b2 b3 b4 (q45ResWR31_of_R29 hr hF h4 h5) hF,
    fun h x F hO h4 h5 b1 b2 b3 b4 hr hF => h x F hO h4 h5 b1 b2 b3 b4 hr.1 hF⟩

/-- [PROVED] `OpenSpecialR31 → OpenSpecialQU`. -/
theorem openSpecialQU_of_R31 (h : OpenSpecialR31) : OpenSpecialQU :=
  openSpecialQU_of_R29 (openSpecialR31_iff_R29.1 h)

/-- [PROVED] Generic + special (right-angle ties narrowed along `e5`) assemble to `Open24Rupert`. -/
theorem open24Rupert_of_split_R31 (h1 : OpenOB1) (h2 : OpenSpecialR31) : Open24Rupert :=
  open24Rupert_of_split_R29 h1 (openSpecialR31_iff_R29.1 h2)

end IJ64ERes

end Minimality.T24.OSpec

namespace Minimality.T24.Cell

/-- [PROVED] Headline chain with `cells28` and `OSpec.OpenSpecialR31` (J64EDGE). -/
theorem open24Rupert_of_cellCoverEmpty28_R31 (hN : CellCoverEmpty cells28) (hS : OSpec.OpenSpecialR31) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmpty28_R29 hN (OSpec.openSpecialR31_iff_R29.1 hS)

/-- [PROVED] The `E4` cell chain with `OSpec.OpenSpecialR31`. -/
theorem open24Rupert_of_cellCoverEmptyE4_28_R31 (hN : CellCoverEmptyE4 cells28) (hS : OSpec.OpenSpecialR31) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE4_28_R29 hN (OSpec.openSpecialR31_iff_R29.1 hS)

/-- [PROVED] The `E10` cell chain with `OSpec.OpenSpecialR31`. -/
theorem open24Rupert_of_cellCoverEmptyE10_28_R31 (hN : CellCoverEmptyE10 cells28) (hS : OSpec.OpenSpecialR31) :
    Open24Rupert :=
  open24Rupert_of_cellCoverEmptyE10_28_R29 hN (OSpec.openSpecialR31_iff_R29.1 hS)

end Minimality.T24.Cell
