module

public import Minimality.PinchV
public import Minimality.A585
public import Minimality.A5Dom

@[expose] public section

/-!
# PinchV2: A596 shrinks the named inputs of `pinch_Vneg_freeAny`

* `hdet` is `A585.aqbp_pos`;
* `h346` follows from `Q > 0` (`h346_id`, `h346_of_Q`); `Q > 0` is automatic for `c >= 1`, and stays the
  named input `c < 1 -> 0 < Q`;
* depth rows: `0 < z2`, `z6 < z2` (under `j <= X + i + k`), `z0 < 0`, `z4 < z3` are derived;
  the named remainder is `PEDepthRest` (seven rows) plus the metric facts `n2 < 0`, `j <= X + i + k`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Topology Matrix
open Finset Filter

namespace Minimality.PinchV2

open Minimality Minimality.H21 Minimality.T24 Minimality.T24.SAT Minimality.T24.HC Minimality.T24.SF
  Minimality.H24K.SAT Minimality.A5Dom Minimality.PinchV Minimality.T24.Corner Minimality.T24.Kenobi
  Minimality.T24.Sym Minimality.T24.Z0 Minimality.TailK2Close Minimality.CoverOB1

/-! ### Pure algebra -/

theorem h346_id {p q r a b c d e f s t o5 U : ℝ}
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (ho5 : f * o5 = d + e - 1) (hU : (c - r) * U = p - a) :
    (c - r) * ((a * q - b * p) + o5 * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r)))) =
    (1 - s) * (c * o5 - (a + b - 1)) * (a * (1 - r) - p * (1 - c)) := by
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp' hq hr
  linear_combination ((a * (1 - (s * c + t * f)) - (1 + s * (a - 1) + t * (d - 1)) * (1 - c)) -
    ((s * b + t * e) * (1 - c) - b * (1 - (s * c + t * f)))) * hU -
    t * (a * (1 - (s * c + t * f)) - (1 + s * (a - 1) + t * (d - 1)) * (1 - c)) * ho5

theorem h346_of_Q {p q r a b c d e f s t o5 U : ℝ}
    (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hq : q = s * b + t * e) (hr : r = s * c + t * f)
    (ho5 : f * o5 = d + e - 1) (hU : (c - r) * U = p - a) (hrc : r < c) (ht : 0 < t) (hf : 0 < f)
    (hc : 0 < c) (hcf : 0 < c * o5 - (a + b - 1)) (hQ : 0 < a * (1 - r) - p * (1 - c)) :
    0 < (a * q - b * p) + o5 * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r))) := by
  have h1 : 0 < 1 - s := by
    have : s * c < c := by nlinarith [mul_pos ht hf]
    nlinarith
  have e := h346_id hp hq hr ho5 hU
  have : 0 < (c - r) * ((a * q - b * p) + o5 * (a * (1 - r) - p * (1 - c)) +
      U * ((a * (1 - r) - p * (1 - c)) - (q * (1 - c) - b * (1 - r)))) := by
    rw [e]; exact mul_pos (mul_pos h1 hcf) hQ
  exact pos_of_mul_pos_right this (sub_pos.2 hrc).le

/-- Satisfiability: exact instance of the hypotheses of `h346_of_Q`. -/
example : ∃ (p q r a b c d e f s t o5 U : ℝ),
    p - 1 = s * (a - 1) + t * (d - 1) ∧ q = s * b + t * e ∧ r = s * c + t * f ∧ f * o5 = d + e - 1 ∧
    (c - r) * U = p - a ∧ r < c ∧ 0 < t ∧ 0 < f ∧ 0 < c ∧ 0 < c * o5 - (a + b - 1) ∧
    0 < a * (1 - r) - p * (1 - c) :=
  ⟨59/80, 573/400, 51/80, 1/5, 1/20, 7/5, 17/20, 3/2, 9/20, 3/20, 19/20, 3, (59/80 - 1/5) / (7/5 - 51/80),
    by norm_num, by norm_num, by norm_num, by norm_num, by field_simp, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Rosetta identity `(1 - a) Q = (p - a)(a + c - 1) + a t V`. -/
theorem rosetta {p r a c d f s t : ℝ} (hp : p - 1 = s * (a - 1) + t * (d - 1)) (hr : r = s * c + t * f) :
    (1 - a) * (a * (1 - r) - p * (1 - c)) =
      (p - a) * (a + c - 1) + a * t * ((1 - d) * c - (1 - a) * f) := by
  have hp' : p = 1 + s * (a - 1) + t * (d - 1) := by linarith
  subst hp' hr; ring

/-- `Q > 0` automatically for `c >= 1`. -/
theorem Q_pos_of_one_le {p r a c U : ℝ} (ha : 0 < a) (hU : 0 < U) (hc : 1 ≤ c) (hrc : r < c) (hUe : (c - r) * U = p - a) :
    0 < a * (1 - r) - p * (1 - c) := by
  have e : a * (1 - r) - p * (1 - c) = (c - r) * (a + (c - 1) * U) := by
    linear_combination (-(c - 1)) * hUe
  rw [e]
  exact mul_pos (sub_pos.2 hrc) (by nlinarith)

/-- Depth rows at the `025` endpoint, scalar form: five derived, seven named rows. -/
theorem depth_from_rest {p q r a b c d e f s t g X Y i j k n U : ℝ}
    (c3a : p - 1 = s * (a - 1) + t * (d - 1)) (c3b : q = s * b + t * e) (c3c : r = s * c + t * f)
    (ht : 0 < t) (hst : 1 < s + t) (hX : 0 < X) (hPD : k * k < X * Y) (hi : 0 ≤ i)
    (hk : 0 ≤ k) (hU : 0 < U) (hn2 : Y + k < n * (X + k)) (hXIK : j ≤ X + i + k)
    (r42 : ip a b c g X Y i j k (-U) (n + U) 1 < ip 0 1 0 g X Y i j k (-U) (n + U) 1)
    (r45 : ip a b c g X Y i j k (-U) (n + U) 1 < ip d e f g X Y i j k (-U) (n + U) 1)
    (r65 : ip 0 0 1 g X Y i j k (-U) (n + U) 1 < ip d e f g X Y i j k (-U) (n + U) 1)
    (r5p : 0 < ip d e f g X Y i j k (-U) (n + U) 1)
    (r3p : 0 < ip p q r g X Y i j k (-U) (n + U) 1)
    (r63 : ip 0 0 1 g X Y i j k (-U) (n + U) 1 < ip p q r g X Y i j k (-U) (n + U) 1)
    (r04 : ip 1 0 0 g X Y i j k (-U) (n + U) 1 < ip a b c g X Y i j k (-U) (n + U) 1) :
    ∃ T : ℝ, 0 < T ∧ ip a b c g X Y i j k (-U) (n + U) 1 < T ∧
      ip 0 0 1 g X Y i j k (-U) (n + U) 1 < T ∧ T < ip 0 1 0 g X Y i j k (-U) (n + U) 1 ∧
      T < ip d e f g X Y i j k (-U) (n + U) 1 ∧ T < ip p q r g X Y i j k (-U) (n + U) 1 := by
  have e2 : ip 0 1 0 g X Y i j k (-U) (n + U) 1 = (n * X - k) + U * (X + i) := by unfold ip; ring
  have e62 : ip 0 1 0 g X Y i j k (-U) (n + U) 1 - ip 0 0 1 g X Y i j k (-U) (n + U) 1 =
      (n * (X + k) - (Y + k)) + U * (X + i + k - j) := by unfold ip; ring
  have hnX : 0 < n * X - k := by
    have h : 0 < (k + X) * (n * X - k) := by nlinarith [mul_lt_mul_of_pos_left hn2 hX]
    exact pos_of_mul_pos_right h (by linarith)
  have z2p : 0 < ip 0 1 0 g X Y i j k (-U) (n + U) 1 := by
    rw [e2]; nlinarith [mul_pos hU (show 0 < X + i by linarith)]
  have z62 : ip 0 0 1 g X Y i j k (-U) (n + U) 1 < ip 0 1 0 g X Y i j k (-U) (n + U) 1 := by
    nlinarith [mul_nonneg hU.le (show 0 ≤ X + i + k - j by linarith)]
  have z34 := z34_id (g := g) (X := X) (Y := Y) (i := i) (j := j) (k := k) (α := -U) (β := n + U) (γ := 1)
    c3a c3b c3c
  have z43 : ip a b c g X Y i j k (-U) (n + U) 1 < ip p q r g X Y i j k (-U) (n + U) 1 := by
    nlinarith [mul_pos ht (sub_pos.2 r45), mul_pos (show 0 < s + t - 1 by linarith) (sub_pos.2 r04)]
  set z4 := ip a b c g X Y i j k (-U) (n + U) 1
  set z6 := ip 0 0 1 g X Y i j k (-U) (n + U) 1
  set z2 := ip 0 1 0 g X Y i j k (-U) (n + U) 1
  set z5 := ip d e f g X Y i j k (-U) (n + U) 1
  set z3 := ip p q r g X Y i j k (-U) (n + U) 1
  set lo := max 0 (max z4 z6) with hlo
  set hi := min z2 (min z5 z3) with hhi
  have hlh : lo < hi := by
    exact max_lt (lt_min z2p (lt_min r5p r3p))
      (max_lt (lt_min r42 (lt_min r45 z43)) (lt_min z62 (lt_min r65 r63)))
  have l0 : 0 ≤ lo := le_max_left _ _
  have l4 : z4 ≤ lo := le_trans (le_max_left _ _) (le_max_right _ _)
  have l6 : z6 ≤ lo := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 : hi ≤ z2 := min_le_left _ _
  have h5 : hi ≤ z5 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3 : hi ≤ z3 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨(lo + hi) / 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Vector layer -/

variable {x : Fin 7 → ℝ³}

theorem inner_rep (F : S0xFac 9 s0x_S24 x) (l : Fin 7) (α β γ : ℝ) :
    ⟪x l - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      ip (oblX0 x l) (oblX2 x l) (oblX6 x l) ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) α β γ := by
  rw [Minimality.T24.Cell.w2oc_rep F l]
  have c01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  have c02 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, c01, c02, c12]
  unfold ip; ring

theorem inner_rep0 (α β γ : ℝ) :
    ⟪x 0 - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      ip 1 0 0 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) α β γ := by
  simp only [inner_add_right, real_inner_smul_right]
  unfold ip; ring

theorem inner_rep2 (α β γ : ℝ) :
    ⟪x 2 - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      ip 0 1 0 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) α β γ := by
  have c01 := real_inner_comm (x 0 - x 1) (x 2 - x 1)
  simp only [inner_add_right, real_inner_smul_right, c01]
  unfold ip; ring

theorem inner_rep6 (α β γ : ℝ) :
    ⟪x 6 - x 1, α • (x 0 - x 1) + β • (x 2 - x 1) + γ • (x 6 - x 1)⟫ =
      ip 0 0 1 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) α β γ := by
  have c02 := real_inner_comm (x 0 - x 1) (x 6 - x 1)
  have c12 := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  simp only [inner_add_right, real_inner_smul_right, c02, c12]
  unfold ip; ring

/-- Gram facts at vertex `1` of the frame: `g > 0`, `X > 0`, `⟪E1,E2⟫² < X Y`. -/
theorem gram_facts (F : S0xFac 9 s0x_S24 x) :
    0 < ⟪x 0 - x 1, x 0 - x 1⟫ ∧ 0 < ⟪x 2 - x 1, x 2 - x 1⟫ ∧
      ⟪x 2 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫ <
        ⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ := by
  have g00 : Gm x 0 0 = ⟪x 0 - x 1, x 0 - x 1⟫ := by simp [Gm, frameGram]
  have g11 : Gm x 1 1 = ⟪x 2 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g22 : Gm x 2 2 = ⟪x 6 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g01 : Gm x 0 1 = ⟪x 0 - x 1, x 2 - x 1⟫ := by simp [Gm, frameGram]
  have g02 : Gm x 0 2 = ⟪x 0 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have g12 : Gm x 1 2 = ⟪x 2 - x 1, x 6 - x 1⟫ := by simp [Gm, frameGram]
  have q1 := LC126Red.gm_quad F 1 0 0 (by simp)
  have q2 := LC126Red.gm_quad F 0 1 0 (by simp)
  rw [g00, g11, g22, g01, g02, g12] at q1 q2
  have hX : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ := by linarith
  refine ⟨by linarith, hX, ?_⟩
  have q3 := LC126Red.gm_quad F 0 ⟪x 2 - x 1, x 6 - x 1⟫ (-⟪x 2 - x 1, x 2 - x 1⟫)
    (fun h => by have := h.2.2; linarith)
  rw [g00, g11, g22, g01, g02, g12] at q3
  have : 0 < ⟪x 2 - x 1, x 2 - x 1⟫ * (⟪x 2 - x 1, x 2 - x 1⟫ * ⟪x 6 - x 1, x 6 - x 1⟫ -
      ⟪x 2 - x 1, x 6 - x 1⟫ * ⟪x 2 - x 1, x 6 - x 1⟫) := by nlinarith
  have := pos_of_mul_pos_right this hX.le
  linarith

/-- The seven named depth rows at the `025` endpoint (the part of `PEDepth025` not derived). -/
def PEDepthRest (x : Fin 7 → ℝ³) (U n : ℝ) : Prop :=
  ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 2 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  0 < ⟪x 5 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  0 < ⟪x 3 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 3 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ ∧
  ⟪x 0 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ <
    ⟪x 4 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫

theorem pedepth_of_rest (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t)
    (c3a : oblX0 x 3 - 1 = s * (oblX0 x 4 - 1) + t * (oblX0 x 5 - 1))
    (c3b : oblX2 x 3 = s * oblX2 x 4 + t * oblX2 x 5) (c3c : oblX6 x 3 = s * oblX6 x 4 + t * oblX6 x 5)
    {n U : ℝ} (hU : 0 < U)
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hXIK : -⟪x 0 - x 1, x 6 - x 1⟫ ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR : PEDepthRest x U n) : PEDepth025 x U n := by
  obtain ⟨_, hX, hPD⟩ := gram_facts F
  obtain ⟨o1, o2, o3⟩ := hO
  have w : ∀ l : Fin 7, ⟪x l - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ =
      ip (oblX0 x l) (oblX2 x l) (oblX6 x l) ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 := by
    intro l
    have := inner_rep F l (-U) (n + U) 1
    rwa [one_smul] at this
  have w0 : ⟪x 0 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ =
      ip 1 0 0 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 := by
    have := inner_rep0 (x := x) (-U) (n + U) 1
    rwa [one_smul] at this
  have w2e : ⟪x 2 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ =
      ip 0 1 0 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 := by
    have := inner_rep2 (x := x) (-U) (n + U) 1
    rwa [one_smul] at this
  have w6e : ⟪x 6 - x 1, (-U) • (x 0 - x 1) + (n + U) • (x 2 - x 1) + (x 6 - x 1)⟫ =
      ip 0 0 1 ⟪x 0 - x 1, x 0 - x 1⟫ ⟪x 2 - x 1, x 2 - x 1⟫
        ⟪x 6 - x 1, x 6 - x 1⟫ (-⟪x 0 - x 1, x 2 - x 1⟫) (-⟪x 0 - x 1, x 6 - x 1⟫)
        (-⟪x 2 - x 1, x 6 - x 1⟫) (-U) (n + U) 1 := by
    have := inner_rep6 (x := x) (-U) (n + U) 1
    rwa [one_smul] at this
  obtain ⟨r42, r45, r65, r5p, r3p, r63, r04⟩ := hR
  rw [w 4, w2e] at r42
  rw [w 4, w 5] at r45
  rw [w6e, w 5] at r65
  rw [w 5] at r5p
  rw [w 3] at r3p
  rw [w6e, w 3] at r63
  rw [w0, w 4] at r04
  obtain ⟨T, hT, t4, t6, t2, t5, t3⟩ := depth_from_rest c3a c3b c3c ht hst hX (by nlinarith [hPD])
    (by linarith) (by linarith) hU (by linarith) (by linarith) r42 r45 r65 r5p r3p r63 r04
  refine ⟨T, hT, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w 4]; exact t4
  · rw [w6e]; exact t6
  · rw [w2e]; exact t2
  · rw [w 5]; exact t5
  · rw [w 3]; exact t3

/-! ### Main composition with the shrunken inputs -/

/-- `pe_endpoint_freeAny` with `hdet`, `h346` derived: the named inputs are `hQ` (`c < 1 → Q > 0`), the metric
facts `hn2` (`Y + k < n (X + k)`), `hXIK` (`j ≤ X + i + k`) and the seven depth rows `PEDepthRest`. -/
theorem pe_endpoint_freeAny' (F : S0xFac 9 s0x_S24 x) (hC : CbarIn x) (hO : OB1 x)
    {s t : ℝ} (ht : 0 < t) (hst : 1 < s + t) (hdec : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0))
    {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hXIK : -⟪x 0 - x 1, x 6 - x 1⟫ ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR : PEDepthRest x U n) : Gen.FreeAny x := by
  have T := Minimality.T24.M4.type24OfFac F
  have hf0 : 0 < f := hf ▸ T.X6_pos (v := 5) (by decide)
  have hc0 : 0 < c := hc ▸ T.X6_pos (v := 4) (by decide)
  have ha0 : 0 < a := ha ▸ T.X0_pos (v := 4) (by decide)
  obtain ⟨c3a', c3b', c3c'⟩ := Minimality.T24.OSpec.e26L_coords F hdec
  have c3a := c3a'; have c3b := c3b'; have c3c := c3c'
  rw [hp, ha, hd] at c3a; rw [hq, hb, he] at c3b; rw [hr, hc, hf] at c3c
  have hfc := Minimality.A592.pe_f_lt_c ht hc0 hst c3c hrc
  have hpa := Minimality.A592.pe_p_gt_a c3a c3c hst hfc hrc hV hda
  have hcr : 0 < c - r := sub_pos.2 hrc
  have hU : 0 < U := by
    have : 0 < (c - r) * U := by rw [hUe]; linarith
    exact pos_of_mul_pos_right this hcr.le
  have hdet : 0 < a * q - b * p := by
    have := Minimality.A585.aqbp_pos F
    rwa [ha, hq, hb, hp] at this
  have hQ' : 0 < a * (1 - r) - p * (1 - c) := by
    rcases lt_or_ge c 1 with h | h
    · exact hQ h
    · exact Q_pos_of_one_le ha0 hU h hrc hUe
  have ho5 : f * n = d + e - 1 := by
    have q5 := Minimality.T24.M4.eq5 F
    rw [hd, he, hf, hn] at q5; linarith
  have hcf : 0 < c * n - (a + b - 1) := by
    have := T.lt025 (v := 4) (by decide)
    rw [ha, hb, hc, hn] at this; linarith
  have h346 := h346_of_Q c3a c3b c3c ho5 hUe hrc ht hf0 hc0 hcf hQ'
  have hD : PEDepth025 x U n :=
    pedepth_of_rest F hO ht hst c3a' c3b' c3c' hU hn2 hXIK hR
  exact pe_endpoint_freeAny F hC ht hst hdec hp hq hr ha hb hc hd he hf hn hV hrc hda hUe hdet h346 hD

/-- **`V < 0` side, orientation as given**, with the shrunken named inputs. -/
theorem pinch_Vneg_freeAny' {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 x 3 = p) (hq : oblX2 x 3 = q) (hr : oblX6 x 3 = r)
    (ha : oblX0 x 4 = a) (hb : oblX2 x 4 = b) (hc : oblX6 x 4 = c)
    (hd : oblX0 x 5 = d) (he : oblX2 x 5 = e) (hf : oblX6 x 5 = f) (hn : omega5 x = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪x 6 - x 1, x 6 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫ <
      n * (⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫))
    (hXIK : -⟪x 0 - x 1, x 6 - x 1⟫ ≤
      ⟪x 2 - x 1, x 2 - x 1⟫ - ⟪x 0 - x 1, x 2 - x 1⟫ - ⟪x 2 - x 1, x 6 - x 1⟫)
    (hR : PEDepthRest x U n) : False := by
  obtain ⟨hO, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  exact hF (pe_endpoint_freeAny' F hH.1.1 hO ht (by linarith) hx3 hp hq hr ha hb hc hd he hf hn hV hrc hda
    hUe hQ hn2 hXIK hR)

theorem ob1_comp_pi24 (hO : OB1 x) : OB1 (x ∘ Minimality.T24.Sym.pi24) := by
  obtain ⟨h1, h2, h3⟩ := hO
  have c := real_inner_comm (x 2 - x 1) (x 6 - x 1)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Minimality.T24.Sym.pi24] <;> first | exact h1 | exact h2 | (rw [c]; exact h3) | exact h3

/-- **Mirror orientation** with the shrunken named inputs (all in the `x ∘ pi24` frame). -/
theorem pinch_Vneg_freeAny_mir' {F : S0xFac 9 s0x_S24 x} {s t : ℝ}
    (hCR : Minimality.T24.Corner.CoreRestDomain x F s t)
    (G : S0xFac 9 s0x_S24 (x ∘ Minimality.T24.Sym.pi24)) {p q r a b c d e f n U : ℝ}
    (hp : oblX0 (x ∘ Minimality.T24.Sym.pi24) 3 = p) (hq : oblX2 (x ∘ Minimality.T24.Sym.pi24) 3 = q)
    (hr : oblX6 (x ∘ Minimality.T24.Sym.pi24) 3 = r) (ha : oblX0 (x ∘ Minimality.T24.Sym.pi24) 4 = a)
    (hb : oblX2 (x ∘ Minimality.T24.Sym.pi24) 4 = b) (hc : oblX6 (x ∘ Minimality.T24.Sym.pi24) 4 = c)
    (hd : oblX0 (x ∘ Minimality.T24.Sym.pi24) 5 = d) (he : oblX2 (x ∘ Minimality.T24.Sym.pi24) 5 = e)
    (hf : oblX6 (x ∘ Minimality.T24.Sym.pi24) 5 = f) (hn : omega5 (x ∘ Minimality.T24.Sym.pi24) = n)
    (hV : (1 - d) * c - (1 - a) * f < 0) (hrc : r < c) (hda : a < d) (hUe : (c - r) * U = p - a)
    (hQ : c < 1 → 0 < a * (1 - r) - p * (1 - c))
    (hn2 : ⟪(x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ -
        ⟪(x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ <
      n * (⟪(x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ -
        ⟪(x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1⟫))
    (hXIK : -⟪(x ∘ Minimality.T24.Sym.pi24) 0 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ ≤
      ⟪(x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ -
        ⟪(x ∘ Minimality.T24.Sym.pi24) 0 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1⟫ -
        ⟪(x ∘ Minimality.T24.Sym.pi24) 2 - (x ∘ Minimality.T24.Sym.pi24) 1,
        (x ∘ Minimality.T24.Sym.pi24) 6 - (x ∘ Minimality.T24.Sym.pi24) 1⟫)
    (hR : PEDepthRest (x ∘ Minimality.T24.Sym.pi24) U n) : False := by
  obtain ⟨hO, hH, _, hF, hs, ht, hx3, _⟩ := hCR
  have hst := (Minimality.T24.ResidueRows.facts_of_fac F hs ht hx3).hst
  have hC' : CbarIn (x ∘ Minimality.T24.Sym.pi24) := (Minimality.T24.Sym.cbarIn_comp_pi24 x).2 hH.1.1
  have hx3' : (x ∘ Minimality.T24.Sym.pi24) 3 - (x ∘ Minimality.T24.Sym.pi24) 0 =
      t • ((x ∘ Minimality.T24.Sym.pi24) 4 - (x ∘ Minimality.T24.Sym.pi24) 0) +
      s • ((x ∘ Minimality.T24.Sym.pi24) 5 - (x ∘ Minimality.T24.Sym.pi24) 0) := by
    simpa [Minimality.T24.Sym.pi24, add_comm] using hx3
  exact hF (freeAny_of_comp_pi24 (pe_endpoint_freeAny' G hC' (ob1_comp_pi24 hO) hs (by linarith) hx3' hp hq hr
    ha hb hc hd he hf hn hV hrc hda hUe hQ hn2 hXIK hR))

end Minimality.PinchV2
