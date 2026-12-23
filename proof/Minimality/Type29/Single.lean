module

public import MathlibSubset
public import Minimality.LevelCorner
public import Minimality.SVCCells
public import Minimality.Type29.GA
public import Minimality.Type29.TSAT.TRule

@[expose] public section

/-!
# Type 29: the dominant SIGCHECK29 line pair F012xF015 + F124xF234 (PAIRLEAN29)

On the hole census (hl29 shapes) every closure of this line pair at the level of actual circuit
signs is already a SINGLE-view closure (no Gram coupling needed): the edge view `x 0 - x 1`
(line F012xF015) or the edge view `x 2 - x 4` (line F124xF234), each with one 5-point circuit
that is not facet-forced. Each circuit is stated as a determinant-sign hypothesis (two points on
the same / opposite sides of a plane through three vertices); in the normal form `NF29` they are
`a2 < 0` and `0 < b0`, i.e. the K1a sign pattern.

* `lexAny_e01`: facings `F234 -`, `F356 -` at `x 0 - x 1`, `Sep123_05`, distinct depths of
  `0, 1, 2, 3, 5` at `x 0 - x 1`  =>  `Gen.LexAny`.
* `lexAny_e24`: facings `F015 -`, `F035 -` at `x 2 - x 4`, `Sep013_24`, distinct depths of
  `0, 1, 2, 3, 4` at `x 2 - x 4`  =>  `Gen.LexAny`.
* `lexAny29_K1a_e01`, `lexAny29_K1a_e24`: the same for `s0x_fac29 N.facets` with the circuit
  hypothesis replaced by `N.a2 < 0` resp. `0 < N.b0`, conclusion `LexAny29`.

SINGLE29 (second part of this file): sixteen more single-view cells found by the single-view
census with actual circuit signs over all 36 facet-pair lines (14 edge views + 22 non-edge
lines). Fourteen are edge views, two are non-edge views `lv29 N X Y = cross N_X N_Y`. A
non-facet circuit enters through one hypothesis `PlaneSide x z a b i j` (sign of a product of
two determinants); in `NF29` all but two of them are K1 sign facts (`ps*_pos`, `ps*_neg`).
The two genuine shape conditions are `0 < PlaneSide x 2 5 6 0 1` (cell `e15a`, K1a) and
`PlaneSide x 2 4 6 0 1 < 0` (cell `e14b`, K1b); they stay as hypotheses.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace
open Minimality Minimality.H21 Minimality.SVCC

namespace Minimality.PL29

/-! ### Generic helpers -/

/-- The facets of type 29 separate the vertices, so the vertices are distinct. -/
private theorem inj29 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) : Function.Injective x := by
  intro i j h
  by_contra hne
  have key : ∀ i j : Fin 7, i ≠ j → ∃ t : Fin 9, i ∈ s0x_S29 t ∧ j ∉ s0x_S29 t := by decide
  obtain ⟨t, hi, hj⟩ := key i j hne
  have h1 := F.zero t i hi
  have h2 := F.neg t j hj
  rw [h] at h1; linarith

/-- An affine dependency evaluated on the affine function `det3 u v (· - z)`. -/
private theorem det3_dep_sum {p : ℕ} (y : Fin p → ℝ³) (mu : Fin p → ℝ) (hsum : ∑ i, mu i = 0)
    (hdep : ∑ i, mu i • y i = 0) (u v z : ℝ³) :
    ∑ i, mu i * det3 u v (y i - z) = 0 := by
  have h1 : ∀ i, mu i * det3 u v (y i - z) =
      mu i * ⟪cross u v, y i⟫ - mu i * ⟪cross u v, z⟫ := by
    intro i; simp only [det3, inner_sub_right]; ring
  simp only [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
  have := congrArg (fun w => ⟪cross u v, w⟫) hdep
  simp only [inner_sum, real_inner_smul_right, inner_zero_right] at this
  exact this

/-- Plane relation: all weighted points but `i`, `j` on the plane `det3 u v (· - z) = 0`. -/
private theorem plane_rel {p : ℕ} (y : Fin p → ℝ³) (mu : Fin p → ℝ) (hsum : ∑ i, mu i = 0)
    (hdep : ∑ i, mu i • y i = 0) (u v z : ℝ³) {i j : Fin p} (hij : i ≠ j)
    (hon : ∀ l, l ≠ i → l ≠ j → det3 u v (y l - z) = 0) :
    mu i * det3 u v (y i - z) + mu j * det3 u v (y j - z) = 0 := by
  have h := det3_dep_sum y mu hsum hdep u v z
  rwa [Fintype.sum_eq_add i j hij (fun l hl => by rw [hon l hl.1 hl.2, mul_zero])] at h

private theorem sign_rel_same {a b ga gb : ℝ} (h : a * ga + b * gb = 0) (hg : 0 < ga * gb) :
    SignType.sign a = -SignType.sign b := by
  have hgb : gb ≠ 0 := by rintro rfl; simp at hg
  have hsq : 0 < gb ^ 2 := by positivity
  have e : a * (ga * gb) = -(b * gb ^ 2) := by linear_combination gb * h
  have h1 : SignType.sign (a * (ga * gb)) = SignType.sign a := by
    rw [sign_mul, sign_pos hg, mul_one]
  have h2 : SignType.sign (-(b * gb ^ 2)) = -SignType.sign b := by
    rw [Left.sign_neg, sign_mul, sign_pos hsq, mul_one]
  rw [← h1, e, h2]

private theorem sign_rel_opp {a b ga gb : ℝ} (h : a * ga + b * gb = 0) (hg : ga * gb < 0) :
    SignType.sign a = SignType.sign b := by
  have hgb : gb ≠ 0 := by rintro rfl; simp at hg
  have hsq : 0 < gb ^ 2 := by positivity
  have e : a * (ga * gb) = -(b * gb ^ 2) := by linear_combination gb * h
  have h1 : SignType.sign (a * (ga * gb)) = -SignType.sign a := by
    rw [sign_mul, sign_neg hg]; cases SignType.sign a <;> rfl
  have h2 : SignType.sign (-(b * gb ^ 2)) = -SignType.sign b := by
    rw [Left.sign_neg, sign_mul, sign_pos hsq, mul_one]
  have := h1.symm.trans (e ▸ h2)
  rw [neg_inj] at this
  exact this

private theorem sgn_cases : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a * b = 1 ∨ a * b = -1 := by decide

/-- A nonzero dependency whose signs are `s` up to a common sign gives one with signs `s`. -/
private theorem dep_normalize {p : ℕ} (y : Fin p → ℝ³) (mu : Fin p → ℝ) (hsum : ∑ i, mu i = 0)
    (hdep : ∑ i, mu i • y i = 0) (hne : ∃ i, mu i ≠ 0) (s : Fin p → SignType) (k : Fin p)
    (hk : s k ≠ 0) (hrel : ∀ i, SignType.sign (mu i) = s i * s k * SignType.sign (mu k)) :
    ∃ mu' : Fin p → ℝ, ∑ i, mu' i = 0 ∧ ∑ i, mu' i • y i = 0 ∧
      ∀ i, SignType.sign (mu' i) = s i := by
  obtain ⟨i0, hi0⟩ := hne
  have hσ0 : SignType.sign (mu k) ≠ 0 := by
    intro h0; apply hi0; have := hrel i0; rw [h0, mul_zero] at this
    exact sign_eq_zero_iff.mp this
  rcases sgn_cases _ _ hk hσ0 with hc | hc
  · exact ⟨mu, hsum, hdep, fun i => by rw [hrel i, mul_assoc, hc, mul_one]⟩
  · refine ⟨fun i => -mu i, by rw [Finset.sum_neg_distrib, hsum, neg_zero],
      by simp only [neg_smul, Finset.sum_neg_distrib, hdep, neg_zero], fun i => ?_⟩
    rw [Left.sign_neg, hrel i, mul_assoc, hc]; cases s i <;> rfl

/-! ### The two circuit hypotheses -/

/-- `x 0` and `x 5` strictly on the same side of the plane through `x 1, x 2, x 3`
(circuit `{0,1,2,3,5}` with signs `0 1 3 +`, `2 5 -`; in `NF29`: `a2 < 0`). -/
def Sep123_05 (x : Fin 7 → ℝ³) : Prop :=
  0 < det3 (x 2 - x 1) (x 3 - x 1) (x 0 - x 1) * det3 (x 2 - x 1) (x 3 - x 1) (x 5 - x 1)

/-- `x 2` and `x 4` strictly on opposite sides of the plane through `x 0, x 1, x 3`
(circuit `{0,1,2,3,4}` with signs `0 2 4 +`, `1 3 -`; in `NF29`: `0 < b0`). -/
def Sep013_24 (x : Fin 7 → ℝ³) : Prop :=
  det3 (x 0 - x 1) (x 3 - x 1) (x 2 - x 1) * det3 (x 0 - x 1) (x 3 - x 1) (x 4 - x 1) < 0

def PA : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]
def sA : Fin 5 → SignType := ![1, 1, -1, 1, -1]
def PB : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
def sB : Fin 5 → SignType := ![1, -1, 1, -1, 1]

theorem depA {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) (hS : Sep123_05 x) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (PA i) = 0 ∧
      ∀ i, SignType.sign (mu i) = sA i := by
  have hP : Function.Injective (fun i => x (PA i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, -, hsum, hdep, hne⟩ := exists_dep PA hP Finset.univ (by simp)
  -- facet relations (012: 3|5, 023: 1|5, 035: 1|2)
  have r34 := facet_pair F PA mu hsum hdep 0 (i := 3) (j := 4) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 3 → l ≠ 4 → PA l ∈ s0x_S29 0) l h1 h2))
  have r14 := facet_pair F PA mu hsum hdep 2 (i := 1) (j := 4) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 1 → l ≠ 4 → PA l ∈ s0x_S29 2) l h1 h2))
  have r12 := facet_pair F PA mu hsum hdep 3 (i := 1) (j := 2) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 1 → l ≠ 2 → PA l ∈ s0x_S29 3) l h1 h2))
  -- the plane through 1, 2, 3: 0 and 5 on the same side
  have hpl := plane_rel (fun i => x (PA i)) mu hsum hdep (x 2 - x 1) (x 3 - x 1) (x 1)
    (i := 0) (j := 4) (by decide) (by
      intro l h1 h2
      fin_cases l
      · exact absurd rfl h1
      · show det3 (x 2 - x 1) (x 3 - x 1) (x 1 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · show det3 (x 2 - x 1) (x 3 - x 1) (x 2 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · show det3 (x 2 - x 1) (x 3 - x 1) (x 3 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · exact absurd rfl h2)
  have r04 := sign_rel_same hpl hS
  have e0 : SignType.sign (mu 0) = sA 0 * sA 4 * SignType.sign (mu 4) := by
    rw [r04]; cases SignType.sign (mu 4) <;> rfl
  have e1 : SignType.sign (mu 1) = sA 1 * sA 4 * SignType.sign (mu 4) := by
    rw [r14]; cases SignType.sign (mu 4) <;> rfl
  have e2 : SignType.sign (mu 2) = sA 2 * sA 4 * SignType.sign (mu 4) := by
    rw [← neg_neg (SignType.sign (mu 2)), ← r12, r14]; cases SignType.sign (mu 4) <;> rfl
  have e3 : SignType.sign (mu 3) = sA 3 * sA 4 * SignType.sign (mu 4) := by
    rw [r34]; cases SignType.sign (mu 4) <;> rfl
  have e4 : SignType.sign (mu 4) = sA 4 * sA 4 * SignType.sign (mu 4) := by
    cases SignType.sign (mu 4) <;> rfl
  exact dep_normalize _ mu hsum hdep hne sA 4 (by decide)
    (fun i => by fin_cases i <;> assumption)

theorem depB {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x) (hS : Sep013_24 x) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (PB i) = 0 ∧
      ∀ i, SignType.sign (mu i) = sB i := by
  have hP : Function.Injective (fun i => x (PB i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, -, hsum, hdep, hne⟩ := exists_dep PB hP Finset.univ (by simp)
  -- facet relations (012: 3|4, 234: 0|1, 124: 0|3)
  have r34 := facet_pair F PB mu hsum hdep 0 (i := 3) (j := 4) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 3 → l ≠ 4 → PB l ∈ s0x_S29 0) l h1 h2))
  have r01 := facet_pair F PB mu hsum hdep 6 (i := 0) (j := 1) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 0 → l ≠ 1 → PB l ∈ s0x_S29 6) l h1 h2))
  have r03 := facet_pair F PB mu hsum hdep 4 (i := 0) (j := 3) (by decide) (by decide)
    (by decide) (fun l h1 h2 => Or.inl
      ((by decide : ∀ l : Fin 5, l ≠ 0 → l ≠ 3 → PB l ∈ s0x_S29 4) l h1 h2))
  -- the plane through 0, 1, 3: 2 and 4 on opposite sides
  have hpl := plane_rel (fun i => x (PB i)) mu hsum hdep (x 0 - x 1) (x 3 - x 1) (x 1)
    (i := 2) (j := 4) (by decide) (by
      intro l h1 h2
      fin_cases l
      · show det3 (x 0 - x 1) (x 3 - x 1) (x 0 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · show det3 (x 0 - x 1) (x 3 - x 1) (x 1 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · exact absurd rfl h1
      · show det3 (x 0 - x 1) (x 3 - x 1) (x 3 - x 1) = 0
        simp only [det3_expand, PiLp.sub_apply]; ring
      · exact absurd rfl h2)
  have r24 := sign_rel_opp hpl hS
  have e3 : SignType.sign (mu 3) = sB 3 * sB 4 * SignType.sign (mu 4) := by
    rw [r34]; cases SignType.sign (mu 4) <;> rfl
  have e0 : SignType.sign (mu 0) = sB 0 * sB 4 * SignType.sign (mu 4) := by
    rw [r03, r34]; cases SignType.sign (mu 4) <;> rfl
  have e1 : SignType.sign (mu 1) = sB 1 * sB 4 * SignType.sign (mu 4) := by
    rw [← neg_neg (SignType.sign (mu 1)), ← r01, r03, r34]
    cases SignType.sign (mu 4) <;> rfl
  have e2 : SignType.sign (mu 2) = sB 2 * sB 4 * SignType.sign (mu 4) := by
    rw [r24]; cases SignType.sign (mu 4) <;> rfl
  have e4 : SignType.sign (mu 4) = sB 4 * sB 4 * SignType.sign (mu 4) := by
    cases SignType.sign (mu 4) <;> rfl
  exact dep_normalize _ mu hsum hdep hne sB 4 (by decide)
    (fun i => by fin_cases i <;> assumption)

/-! ### View `x 0 - x 1` (line F012xF015, facings `00++--?--`, F346 free) -/

/-! ### View `x 2 - x 4` (line F124xF234, facings `+-+-0-0-?`, F356 free) -/

/-! ### In the normal form: the circuit hypotheses are the K1a signs -/

theorem sep123_05_of_nf {x : Fin 7 → ℝ³} (N : NF29 x) (ha2 : N.a2 < 0) : Sep123_05 x := by
  have e1 : det3 (x 2 - x 1) (x 3 - x 1) (x 0 - x 1) =
      -(N.a0 * N.b2 - N.a2 * N.b0) * det3 N.E₁ N.E₂ N.E₃ := by
    rw [N.x0, N.x1, N.x2, N.x3]; simp only [nfP_sub, det3_nfV, det3c]; ring
  have e2 : det3 (x 2 - x 1) (x 3 - x 1) (x 5 - x 1) = N.a2 * det3 N.E₁ N.E₂ N.E₃ := by
    rw [N.x1, N.x2, N.x3, N.x5]; simp only [nfP_sub, det3_nfV, det3c]; ring
  have hD := N.hD
  have hD2 : 0 < det3 N.E₁ N.E₂ N.E₃ ^ 2 := by positivity
  unfold Sep123_05
  rw [e1, e2, show -(N.a0 * N.b2 - N.a2 * N.b0) * det3 N.E₁ N.E₂ N.E₃ *
      (N.a2 * det3 N.E₁ N.E₂ N.E₃) =
      (-(N.a0 * N.b2 - N.a2 * N.b0) * N.a2) * det3 N.E₁ N.E₂ N.E₃ ^ 2 by ring]
  exact mul_pos (by nlinarith [N.hDD]) hD2

theorem sep013_24_of_nf {x : Fin 7 → ℝ³} (N : NF29 x) (hb0 : 0 < N.b0) : Sep013_24 x := by
  have e1 : det3 (x 0 - x 1) (x 3 - x 1) (x 2 - x 1) =
      (N.a0 * N.b2 - N.a2 * N.b0) * det3 N.E₁ N.E₂ N.E₃ := by
    rw [N.x0, N.x1, N.x2, N.x3]; simp only [nfP_sub, det3_nfV, det3c]; ring
  have e2 : det3 (x 0 - x 1) (x 3 - x 1) (x 4 - x 1) = -N.b0 * det3 N.E₁ N.E₂ N.E₃ := by
    rw [N.x0, N.x1, N.x3, N.x4]; simp only [nfP_sub, det3_nfV, det3c]; ring
  have hD := N.hD
  have hD2 : 0 < det3 N.E₁ N.E₂ N.E₃ ^ 2 := by positivity
  unfold Sep013_24
  rw [e1, e2, show (N.a0 * N.b2 - N.a2 * N.b0) * det3 N.E₁ N.E₂ N.E₃ *
      (-N.b0 * det3 N.E₁ N.E₂ N.E₃) =
      (-((N.a0 * N.b2 - N.a2 * N.b0) * N.b0)) * det3 N.E₁ N.E₂ N.E₃ ^ 2 by ring]
  have : 0 < (N.a0 * N.b2 - N.a2 * N.b0) * N.b0 := mul_pos N.hDD hb0
  nlinarith

/-! ## SINGLE29: more single-view cells -/

/-- Product of the two plane-side determinants of `x i`, `x j` for the plane `x z, x a, x b`:
positive iff they are strictly on the same side. -/
noncomputable def PlaneSide (x : Fin 7 → ℝ³) (z a b i j : Fin 7) : ℝ :=
  det3 (x a - x z) (x b - x z) (x i - x z) * det3 (x a - x z) (x b - x z) (x j - x z)

/-- Plane relation, with points of weight zero allowed off the plane. -/
private theorem plane_rel0 {p : ℕ} (y : Fin p → ℝ³) (mu : Fin p → ℝ) (hsum : ∑ i, mu i = 0)
    (hdep : ∑ i, mu i • y i = 0) (u v z : ℝ³) {i j : Fin p} (hij : i ≠ j)
    (hon : ∀ l, l ≠ i → l ≠ j → det3 u v (y l - z) = 0 ∨ mu l = 0) :
    mu i * det3 u v (y i - z) + mu j * det3 u v (y j - z) = 0 := by
  have h := det3_dep_sum y mu hsum hdep u v z
  rwa [Fintype.sum_eq_add i j hij (fun l hl => by
    rcases hon l hl.1 hl.2 with h | h
    · rw [h, mul_zero]
    · rw [h, zero_mul])] at h

/-! ### The plane-side hypotheses in the normal form `NF29` -/

section NF
variable {x : Fin 7 → ℝ³}

private theorem ps23501_nf (N : NF29 x) : PlaneSide x 2 3 5 0 1 =
    (N.a2 * (1 - N.b0 - N.h0) - N.a0 * (1 - N.b2 - N.h2)) * N.a2 * det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  unfold PlaneSide; rw [N.x0, N.x1, N.x2, N.x3, N.x5]; simp only [nfP_sub, det3_nfV, det3c]; ring

private theorem ps13402_nf (N : NF29 x) : PlaneSide x 1 3 4 0 2 =
    N.b0 * N.b2 * det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  unfold PlaneSide; rw [N.x0, N.x1, N.x2, N.x3, N.x4]; simp only [nfP_sub, det3_nfV, det3c]; ring

private theorem ps13405_nf (N : NF29 x) : PlaneSide x 1 3 4 0 5 =
    N.b0 * det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  unfold PlaneSide; rw [N.x0, N.x1, N.x3, N.x4, N.x5]; simp only [nfP_sub, det3_nfV, det3c]; ring

private theorem ps23514_nf (N : NF29 x) : PlaneSide x 2 3 5 1 4 =
    -(N.a2 * (1 - N.a2 - N.b2 - N.h2)) * det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  unfold PlaneSide; rw [N.x1, N.x2, N.x3, N.x4, N.x5]; simp only [nfP_sub, det3_nfV, det3c]; ring

private theorem ps24501_nf (N : NF29 x) : PlaneSide x 2 4 5 0 1 =
    -(N.V * N.h2) * det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  unfold PlaneSide NF29.V; rw [N.x0, N.x1, N.x2, N.x4, N.x5]; simp only [nfP_sub, det3_nfV, det3c]
  ring

private theorem nf_D2 (N : NF29 x) : 0 < det3 N.E₁ N.E₂ N.E₃ ^ 2 := by
  have := N.hD; positivity

/-- `[0235] > 0` (vertex 2 below facet 035). -/
private theorem nf_q35 (N : NF29 x) : 0 < N.a2 * (1 - N.b0 - N.h0) - N.a0 * (1 - N.b2 - N.h2) := by
  nlinarith [N.hE35]

theorem ps23501_neg (N : NF29 x) (ha2 : N.a2 < 0) : PlaneSide x 2 3 5 0 1 < 0 := by
  rw [ps23501_nf]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (nf_q35 N) ha2) (nf_D2 N)
theorem ps13402_neg (N : NF29 x) (hb0 : 0 < N.b0) : PlaneSide x 1 3 4 0 2 < 0 := by
  rw [ps13402_nf]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb0 N.hb2) (nf_D2 N)
theorem ps13405_pos (N : NF29 x) (hb0 : 0 < N.b0) : 0 < PlaneSide x 1 3 4 0 5 := by
  rw [ps13405_nf]; exact mul_pos hb0 (nf_D2 N)
theorem ps23514_pos (N : NF29 x) (ha2 : N.a2 < 0) : 0 < PlaneSide x 2 3 5 1 4 := by
  rw [ps23514_nf]
  exact mul_pos (by nlinarith [N.t345_2]) (nf_D2 N)
theorem ps24501_pos (N : NF29 x) (hV : N.V < 0) : 0 < PlaneSide x 2 4 5 0 1 := by
  rw [ps24501_nf]; exact mul_pos (by nlinarith [N.hh2]) (nf_D2 N)

end NF

/-! ### Cell `e05b`: line F015xF035 = edge view (x 0 - x 5), facings +0+0----- (rep K1b_1, census cover 144) -/

/-! ### Cell `e12b`: line F012xF124 = edge view (x 1 - x 2), facings 0+-+0+-++ (rep K1b_1, census cover 134) -/

/-! ### Cell `e02a`: line F012xF023 = edge view (x 0 - x 2), facings 0+0+-+-++ (rep K1aG_32, census cover 135) -/

def e02a_P : Fin 5 → Fin 7 := ![0, 1, 2, 3, 4]
def e02a_s0 : Fin 5 → SignType := ![1, -1, 1, -1, 1]  -- circuit +-+-+00

theorem e02a_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : PlaneSide x 1 3 4 0 2 < 0) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e02a_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e02a_s0 i := by
  have hP : Function.Injective (fun i => x (e02a_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e02a_P hP ({0, 1, 2, 3, 4} : Finset (Fin 5)) (by decide)
  have r0 := facet_pair F e02a_P mu hsum hdep 0 (i := 3) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    )
  have r1 := facet_pair F e02a_P mu hsum hdep 2 (i := 1) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · exact absurd rfl h2
    )
  have r2 := facet_pair F e02a_P mu hsum hdep 4 (i := 0) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · exact absurd rfl h2
    · left; decide
    )
  have r3 := facet_pair F e02a_P mu hsum hdep 6 (i := 0) (j := 1) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r4 := (sign_rel_opp (plane_rel0 (fun i => x (e02a_P i)) mu hsum hdep (x 3 - x 1) (x 4 - x 1) (x 1) (i := 0) (j := 2) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 1 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 3 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 4 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    )) hS0)
  have key : ∀ v0 v1 v2 v3 v4 : SignType, v3 = -v4 → v1 = -v4 → v0 = -v3 → v0 = -v1 → v0 = v2 →
     v0 = e02a_s0 0 * e02a_s0 4 * v4 ∧ v1 = e02a_s0 1 * e02a_s0 4 * v4 ∧ v2 = e02a_s0 2 * e02a_s0 4 * v4 ∧ v3 = e02a_s0 3 * e02a_s0 4 * v4 ∧ v4 = e02a_s0 4 * e02a_s0 4 * v4 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3 r4
  refine dep_normalize _ mu hsum hdep hne e02a_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2

/-! ### Cell `e15a`: line F015xF1456 = edge view (x 1 - x 5), facings +0--+0--- (rep K1aG_115, census cover 78) -/

def e15a_P : Fin 6 → Fin 7 := ![0, 1, 2, 4, 5, 6]
def e15a_s0 : Fin 6 → SignType := ![1, -1, -1, 1, -1, 0]  -- circuit +--0+-0
def e15a_s1 : Fin 6 → SignType := ![1, -1, -1, 0, -1, 1]  -- circuit +--00-+

theorem e15a_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : 0 < PlaneSide x 2 4 5 0 1) :
    ∃ mu : Fin 6 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e15a_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e15a_s0 i := by
  have hP : Function.Injective (fun i => x (e15a_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e15a_P hP ({0, 1, 2, 3, 4} : Finset (Fin 6)) (by decide)
  have r0 := facet_pair F e15a_P mu hsum hdep 0 (i := 3) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )
  have r1 := facet_pair F e15a_P mu hsum hdep 1 (i := 2) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r2 := facet_pair F e15a_P mu hsum hdep 4 (i := 0) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )
  have r3 := facet_pair F e15a_P mu hsum hdep 5 (i := 0) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r4 := (sign_rel_same (plane_rel0 (fun i => x (e15a_P i)) mu hsum hdep (x 4 - x 2) (x 5 - x 2) (x 2) (i := 0) (j := 1) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; show det3 (x 4 - x 2) (x 5 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 4 - x 2) (x 5 - x 2) (x 4 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 4 - x 2) (x 5 - x 2) (x 5 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · right; exact hz _ (by decide)
    )) hS0)
  have key : ∀ v0 v1 v2 v4 v5 : SignType, v4 = -v5 → v2 = -v4 → v0 = -v5 → v0 = -v2 → v0 = -v1 →
     v0 = e15a_s0 0 * e15a_s0 4 * v5 ∧ v1 = e15a_s0 1 * e15a_s0 4 * v5 ∧ v2 = e15a_s0 2 * e15a_s0 4 * v5 ∧ v4 = e15a_s0 3 * e15a_s0 4 * v5 ∧ v5 = e15a_s0 4 * e15a_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3 r4
  refine dep_normalize _ mu hsum hdep hne e15a_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = e15a_s0 5 * e15a_s0 4 * b) _

theorem e15a_dep1 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS1 : 0 < PlaneSide x 2 5 6 0 1) :
    ∃ mu : Fin 6 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e15a_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e15a_s1 i := by
  have hP : Function.Injective (fun i => x (e15a_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e15a_P hP ({0, 1, 2, 4, 5} : Finset (Fin 6)) (by decide)
  have r0 := facet_pair F e15a_P mu hsum hdep 0 (i := 4) (j := 5) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · left; decide
    · right; exact hz _ (by decide)
    · exact absurd rfl h1
    · exact absurd rfl h2
    )
  have r1 := facet_pair F e15a_P mu hsum hdep 1 (i := 2) (j := 5) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · right; exact hz _ (by decide)
    · left; decide
    · exact absurd rfl h2
    )
  have r2 := facet_pair F e15a_P mu hsum hdep 5 (i := 0) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r3 := (sign_rel_same (plane_rel0 (fun i => x (e15a_P i)) mu hsum hdep (x 5 - x 2) (x 6 - x 2) (x 2) (i := 0) (j := 1) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; show det3 (x 5 - x 2) (x 6 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · right; exact hz _ (by decide)
    · left; show det3 (x 5 - x 2) (x 6 - x 2) (x 5 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 5 - x 2) (x 6 - x 2) (x 6 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    )) hS1)
  have key : ∀ v0 v1 v2 v5 v6 : SignType, v5 = -v6 → v2 = -v6 → v0 = -v2 → v0 = -v1 →
     v0 = e15a_s1 0 * e15a_s1 5 * v6 ∧ v1 = e15a_s1 1 * e15a_s1 5 * v6 ∧ v2 = e15a_s1 2 * e15a_s1 5 * v6 ∧ v5 = e15a_s1 4 * e15a_s1 5 * v6 ∧ v6 = e15a_s1 5 * e15a_s1 5 * v6 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 4)) (SignType.sign (mu 5)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne e15a_s1 5 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = e15a_s1 3 * e15a_s1 5 * b) _
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2

/-! ### Cell `e15a2`: line F015xF1456 = edge view (x 1 - x 5), facings +0+-+0++- (rep K1aN_36, census cover 45) -/

def e15a2_P : Fin 6 → Fin 7 := ![0, 1, 3, 4, 5, 6]
def e15a2_s0 : Fin 6 → SignType := ![1, -1, -1, 1, -1, 0]  -- circuit +-0-+-0

theorem e15a2_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : 0 < PlaneSide x 1 3 4 0 5) :
    ∃ mu : Fin 6 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e15a2_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e15a2_s0 i := by
  have hP : Function.Injective (fun i => x (e15a2_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e15a2_P hP ({0, 1, 2, 3, 4} : Finset (Fin 6)) (by decide)
  have r0 := facet_pair F e15a2_P mu hsum hdep 1 (i := 2) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r1 := facet_pair F e15a2_P mu hsum hdep 3 (i := 1) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · right; exact hz _ (by decide)
    )
  have r2 := facet_pair F e15a2_P mu hsum hdep 5 (i := 0) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    · left; decide
    · left; decide
    · left; decide
    )
  have r3 := (sign_rel_same (plane_rel0 (fun i => x (e15a2_P i)) mu hsum hdep (x 3 - x 1) (x 4 - x 1) (x 1) (i := 0) (j := 4) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 1 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 3 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 1) (x 4 - x 1) (x 4 - x 1) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · right; exact hz _ (by decide)
    )) hS0)
  have key : ∀ v0 v1 v3 v4 v5 : SignType, v3 = -v4 → v1 = -v4 → v0 = -v3 → v0 = -v5 →
     v0 = e15a2_s0 0 * e15a2_s0 4 * v5 ∧ v1 = e15a2_s0 1 * e15a2_s0 4 * v5 ∧ v3 = e15a2_s0 2 * e15a2_s0 4 * v5 ∧ v4 = e15a2_s0 3 * e15a2_s0 4 * v5 ∧ v5 = e15a2_s0 4 * e15a2_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne e15a2_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2
  · rw [hz _ (by decide), sign_zero]; exact (by decide : ∀ b : SignType, (0 : SignType) = e15a2_s0 5 * e15a2_s0 4 * b) _

/-! ### Cell `e02b`: line F012xF023 = edge view (x 0 - x 2), facings 0+0+----- (rep K1b_6, census cover 49) -/

/-! ### Cell `e14b`: line F124xF1456 = edge view (x 1 - x 4), facings ++--00--- (rep K1b_25, census cover 29) -/

/-! ### Cell `e14b2`: line F124xF1456 = edge view (x 1 - x 4), facings ++++00--+ (rep K1b_2, census cover 40) -/

/-! ### Cell `e15a3`: line F015xF1456 = edge view (x 1 - x 5), facings +0+-+0+-- (rep K1aN_98, census cover 19) -/

/-! ### Cell `e14b3`: line F124xF1456 = edge view (x 1 - x 4), facings ++++00--- (rep K1b_20, census cover 61) -/

/-! ### Cell `e24a2`: line F124xF234 = edge view (x 2 - x 4), facings ++++0-0-- (rep K1aG_155, census cover 65) -/

def e24a2_P : Fin 5 → Fin 7 := ![1, 2, 3, 4, 5]
def e24a2_s0 : Fin 5 → SignType := ![1, -1, 1, -1, -1]  -- circuit 0+-+--0

theorem e24a2_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : 0 < PlaneSide x 2 3 5 1 4) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e24a2_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e24a2_s0 i := by
  have hP : Function.Injective (fun i => x (e24a2_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e24a2_P hP ({0, 1, 2, 3, 4} : Finset (Fin 5)) (by decide)
  have r0 := facet_pair F e24a2_P mu hsum hdep 4 (i := 2) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · exact absurd rfl h2
    )
  have r1 := facet_pair F e24a2_P mu hsum hdep 5 (i := 1) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    )
  have r2 := facet_pair F e24a2_P mu hsum hdep 6 (i := 0) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h2
    )
  have r3 := (sign_rel_same (plane_rel0 (fun i => x (e24a2_P i)) mu hsum hdep (x 3 - x 2) (x 5 - x 2) (x 2) (i := 0) (j := 3) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 3 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · exact absurd rfl h2
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 5 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    )) hS0)
  have key : ∀ v1 v2 v3 v4 v5 : SignType, v3 = -v5 → v2 = -v3 → v1 = -v5 → v1 = -v4 →
     v1 = e24a2_s0 0 * e24a2_s0 4 * v5 ∧ v2 = e24a2_s0 1 * e24a2_s0 4 * v5 ∧ v3 = e24a2_s0 2 * e24a2_s0 4 * v5 ∧ v4 = e24a2_s0 3 * e24a2_s0 4 * v5 ∧ v5 = e24a2_s0 4 * e24a2_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3
  refine dep_normalize _ mu hsum hdep hne e24a2_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2

/-! ### Cell `e05b2`: line F015xF035 = edge view (x 0 - x 5), facings +0+0+-+-- (rep K1b_42, census cover 13) -/

/-! ### Cell `e03a`: line F023xF035 = edge view (x 0 - x 3), facings ++00----- (rep K1aN_2, census cover 20) -/

def e03a_P : Fin 5 → Fin 7 := ![0, 1, 2, 3, 5]
def e03a_s0 : Fin 5 → SignType := ![1, 1, -1, 1, -1]  -- circuit ++-+0-0

theorem e03a_dep0 {x : Fin 7 → ℝ³} (F : S0xFac 9 s0x_S29 x)
    (hS0 : PlaneSide x 2 3 5 0 1 < 0) :
    ∃ mu : Fin 5 → ℝ, ∑ i, mu i = 0 ∧ ∑ i, mu i • x (e03a_P i) = 0 ∧
      ∀ i, SignType.sign (mu i) = e03a_s0 i := by
  have hP : Function.Injective (fun i => x (e03a_P i)) := (inj29 F).comp (by decide)
  obtain ⟨mu, hz, hsum, hdep, hne⟩ := exists_dep e03a_P hP ({0, 1, 2, 3, 4} : Finset (Fin 5)) (by decide)
  have r0 := facet_pair F e03a_P mu hsum hdep 0 (i := 3) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    )
  have r1 := facet_pair F e03a_P mu hsum hdep 1 (i := 2) (j := 3) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    )
  have r2 := facet_pair F e03a_P mu hsum hdep 2 (i := 1) (j := 4) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · left; decide
    · left; decide
    · exact absurd rfl h2
    )
  have r3 := facet_pair F e03a_P mu hsum hdep 3 (i := 1) (j := 2) (by decide) (by decide) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · left; decide
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; decide
    · left; decide
    )
  have r4 := (sign_rel_opp (plane_rel0 (fun i => x (e03a_P i)) mu hsum hdep (x 3 - x 2) (x 5 - x 2) (x 2) (i := 0) (j := 1) (by decide)
    (by
    intro l h1 h2
    fin_cases l
    · exact absurd rfl h1
    · exact absurd rfl h2
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 2 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 3 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    · left; show det3 (x 3 - x 2) (x 5 - x 2) (x 5 - x 2) = 0
      simp only [det3_expand, PiLp.sub_apply]; ring
    )) hS0)
  have key : ∀ v0 v1 v2 v3 v5 : SignType, v3 = -v5 → v2 = -v3 → v1 = -v5 → v1 = -v2 → v0 = v1 →
     v0 = e03a_s0 0 * e03a_s0 4 * v5 ∧ v1 = e03a_s0 1 * e03a_s0 4 * v5 ∧ v2 = e03a_s0 2 * e03a_s0 4 * v5 ∧ v3 = e03a_s0 3 * e03a_s0 4 * v5 ∧ v5 = e03a_s0 4 * e03a_s0 4 * v5 := by decide
  have hk := key (SignType.sign (mu 0)) (SignType.sign (mu 1)) (SignType.sign (mu 2)) (SignType.sign (mu 3)) (SignType.sign (mu 4)) r0 r1 r2 r3 r4
  refine dep_normalize _ mu hsum hdep hne e03a_s0 4 (by decide) (fun i => ?_)
  fin_cases i
  · exact hk.1
  · exact hk.2.1
  · exact hk.2.2.1
  · exact hk.2.2.2.1
  · exact hk.2.2.2.2

/-! ### Cell `e23b`: line F023xF234 = edge view (x 2 - x 3), facings +-0-+-0-- (rep K1b_2, census cover 31) -/

/-! ### Cell `l1456x234`: line F1456xF234 (non-edge view), facings -----00++ (rep K1aN_104, census cover 49) -/

/-! ### Cell `l035x1456`: line F035xF1456 (non-edge view), facings ---0-0-++ (rep K1aN_58, census cover 48) -/

/-! ### SINGLE29 cells in the normal form `NF29` -/

end Minimality.PL29
