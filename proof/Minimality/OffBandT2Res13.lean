module

public import Minimality.OffBandT2Res12

@[expose] public section

/-!
# s674: triangle-normal views V234 and V356 on the X = 0 piece of T2 (`OffBandT2Residual12`)

Pinned X = 0 frame: `α = x4 - x0`, `β = x5 - x0`, `u = x5 - x2` with `u ⟂ α, β`, `⟪α, x3 - x4⟫ = 0`,
`⟪β, x3 - x5⟫ = 0` (`X0Pins`), `x4 - x6 = lam u`, `A = |α|²`, `R = |u|²`, `S = s + t - 1`.

* V234: level 0 = `frT = S A u - t R α` (a Euclidean normal of plane 234, i.e. orthogonal to `x3 - x2`, `x4 - x2`),
  level 1 = `x0 - x1`; rim `2 3 4 6`.  Letters: `d S A < t (lam d - 1) R` (facet 126 up) and the facet-236 letter
  `0 < S² A + t (t - lam (t - 1)) R`.
* V356: level 0 = `frS = lam R t (t-1) β - (s-1) S A u` (normal of plane 356), level 1 = `x1 - x0`; rim `2 5 3 6`.
  Letter: `d (s-1) S A < lam t (d-1)(t-1) R` (facet 126 down); the facet-236 letter follows from branch 1.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

open scoped RealInnerProductSpace

namespace Minimality.OffBandT2Res13

open Finset Minimality Minimality.H21 Minimality.T24.SAT Minimality.T24.ViewGen Minimality.T24.ViewCell
  Minimality.LexCell

/-! ## Gram evaluation on the pinned basis -/

section Abs
variable {α β u : ℝ³}

theorem gramPin3 (P1 : ⟪u, α⟫ = 0) (P2 : ⟪u, β⟫ = 0) (p1 q1 r1 p2 q2 r2 : ℝ) :
    ⟪p1 • α + q1 • β + r1 • u, p2 • α + q2 • β + r2 • u⟫ =
      p1 * p2 * ⟪α, α⟫ + (p1 * q2 + q1 * p2) * ⟪α, β⟫ + q1 * q2 * ⟪β, β⟫ + r1 * r2 * ⟪u, u⟫ := by
  have hαu : ⟪α, u⟫ = 0 := by rw [real_inner_comm]; exact P1
  have hβu : ⟪β, u⟫ = 0 := by rw [real_inner_comm]; exact P2
  have hBA : ⟪β, α⟫ = ⟪α, β⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hαu, hβu, P1, P2,
    hBA]
  ring

end Abs

/-! ## The two free level-0 vectors -/

variable {x : Fin 7 → ℝ³}

/-- V234 level 0: `-(t R) α + 0 β + (S A) u`. -/
noncomputable def frT (x : Fin 7 → ℝ³) (s t A R : ℝ) : ℝ³ :=
  (-(t * R)) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0) + ((s + t - 1) * A) • (x 5 - x 2)

/-- V356 level 0: `0 α + (lam R t (t-1)) β - ((s-1) S A) u`. -/
noncomputable def frS (x : Fin 7 → ℝ³) (s t lam A R : ℝ) : ℝ³ :=
  (0 : ℝ) • (x 4 - x 0) + (lam * R * t * (t - 1)) • (x 5 - x 0) + (-((s - 1) * (s + t - 1) * A)) • (x 5 - x 2)

def levT234 : Fin 3 → Lev := ![.free, .pair 0 1, .pair 0 1]
def levS356 : Fin 3 → Lev := ![.free, .pair 1 0, .pair 1 0]

theorem frT_inner (F : S0xFac 9 s0x_S24 x) (s t A R : ℝ) (k : Fin 9) :
    ⟪F.N k, frT x s t A R⟫ = -(t * R) * (F.f k (x 4) - F.f k (x 0)) +
      (s + t - 1) * A * (F.f k (x 5) - F.f k (x 2)) := by
  unfold frT
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub, F.inner_sub, F.inner_sub]
  ring

theorem frS_inner (F : S0xFac 9 s0x_S24 x) (s t lam A R : ℝ) (k : Fin 9) :
    ⟪F.N k, frS x s t lam A R⟫ = lam * R * t * (t - 1) * (F.f k (x 5) - F.f k (x 0)) -
      (s - 1) * (s + t - 1) * A * (F.f k (x 5) - F.f k (x 2)) := by
  unfold frS
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    F.inner_sub, F.inner_sub, F.inner_sub]
  ring

/-! ## View lemmas (cell and rim by `decide`) -/

/-- **V234 view lemma**: facets `012, 016, 025, 0345, 126, 235` up, `236, 346` down, `046` edge-on (up at level 1);
rim `2 3 4 6` with `z2 = z3 = z4 > z6` at level 0 and `2 < 3 < 4` at level 1. -/
theorem lexAny_of_t234 (F : S0xFac 9 s0x_S24 x) (s t A R : ℝ)
    (f0 : 0 < ⟪F.N 0, frT x s t A R⟫) (f1 : 0 < ⟪F.N 1, frT x s t A R⟫) (f2 : 0 < ⟪F.N 2, frT x s t A R⟫)
    (f3 : 0 < ⟪F.N 3, frT x s t A R⟫) (f4 : ⟪F.N 4, frT x s t A R⟫ = 0) (f4' : 0 < ⟪F.N 4, x 0 - x 1⟫)
    (f5 : 0 < ⟪F.N 5, frT x s t A R⟫) (f6 : 0 < ⟪F.N 6, frT x s t A R⟫) (f7 : ⟪F.N 7, frT x s t A R⟫ < 0)
    (f8 : ⟪F.N 8, frT x s t A R⟫ < 0)
    (h23 : ⟪x 2, frT x s t A R⟫ = ⟪x 3, frT x s t A R⟫) (h34 : ⟪x 3, frT x s t A R⟫ = ⟪x 4, frT x s t A R⟫)
    (h24 : ⟪x 2, frT x s t A R⟫ = ⟪x 4, frT x s t A R⟫)
    (h62 : ⟪x 6, frT x s t A R⟫ < ⟪x 2, frT x s t A R⟫) (h63 : ⟪x 6, frT x s t A R⟫ < ⟪x 3, frT x s t A R⟫)
    (h64 : ⟪x 6, frT x s t A R⟫ < ⟪x 4, frT x s t A R⟫)
    (k23 : ⟪x 2, x 0 - x 1⟫ < ⟪x 3, x 0 - x 1⟫) (k34 : ⟪x 3, x 0 - x 1⟫ < ⟪x 4, x 0 - x 1⟫)
    (k24 : ⟪x 2, x 0 - x 1⟫ < ⟪x 4, x 0 - x 1⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levT234 ![frT x s t A R, 0, 0]
    [[[(0, 0, .pos)]], [[(1, 0, .pos)]], [[(2, 0, .pos)]], [[(3, 0, .pos)]], [[(4, 0, .zero)]],
      [[(4, 1, .pos)]], [[(5, 0, .pos)]], [[(6, 0, .pos)]], [[(7, 0, .neg)]], [[(8, 0, .neg)]]]
    ⟨f0, f1, f2, f3, f4, f4', f5, f6, f7, f8⟩
    [[(2, 3, 0, .zero)], [(3, 4, 0, .zero)], [(2, 4, 0, .zero)], [(6, 2, 0, .neg)], [(6, 3, 0, .neg)],
      [(6, 4, 0, .neg)], [(2, 3, 1, .neg)], [(3, 4, 1, .neg)], [(2, 4, 1, .neg)]]
    ⟨h23, h34, h24, h62, h63, h64, k23, k34, k24⟩ [] trivial [] trivial (by decide)

/-- **V356 view lemma**: facets `235, 236` up, the rest down, `025` edge-on (down at level 1);
rim `2 5 3 6` with `z3 = z5 = z6 < z2` at level 0 and `5 < 3 < 6` at level 1. -/
theorem lexAny_of_t356 (F : S0xFac 9 s0x_S24 x) (s t lam A R : ℝ)
    (f0 : ⟪F.N 0, frS x s t lam A R⟫ < 0) (f1 : ⟪F.N 1, frS x s t lam A R⟫ < 0)
    (f2 : ⟪F.N 2, frS x s t lam A R⟫ = 0) (f2' : ⟪F.N 2, x 1 - x 0⟫ < 0)
    (f3 : ⟪F.N 3, frS x s t lam A R⟫ < 0) (f4 : ⟪F.N 4, frS x s t lam A R⟫ < 0)
    (f5 : ⟪F.N 5, frS x s t lam A R⟫ < 0) (f6 : 0 < ⟪F.N 6, frS x s t lam A R⟫)
    (f7 : 0 < ⟪F.N 7, frS x s t lam A R⟫) (f8 : ⟪F.N 8, frS x s t lam A R⟫ < 0)
    (h35 : ⟪x 3, frS x s t lam A R⟫ = ⟪x 5, frS x s t lam A R⟫)
    (h56 : ⟪x 5, frS x s t lam A R⟫ = ⟪x 6, frS x s t lam A R⟫)
    (h36 : ⟪x 3, frS x s t lam A R⟫ = ⟪x 6, frS x s t lam A R⟫)
    (h32 : ⟪x 3, frS x s t lam A R⟫ < ⟪x 2, frS x s t lam A R⟫)
    (h52 : ⟪x 5, frS x s t lam A R⟫ < ⟪x 2, frS x s t lam A R⟫)
    (h62 : ⟪x 6, frS x s t lam A R⟫ < ⟪x 2, frS x s t lam A R⟫)
    (k53 : ⟪x 5, x 1 - x 0⟫ < ⟪x 3, x 1 - x 0⟫) (k36 : ⟪x 3, x 1 - x 0⟫ < ⟪x 6, x 1 - x 0⟫)
    (k56 : ⟪x 5, x 1 - x 0⟫ < ⟪x 6, x 1 - x 0⟫) :
    Gen.LexAny F :=
  lexAny_of_cells F levS356 ![frS x s t lam A R, 0, 0]
    [[[(0, 0, .neg)]], [[(1, 0, .neg)]], [[(2, 0, .zero)]], [[(2, 1, .neg)]], [[(3, 0, .neg)]],
      [[(4, 0, .neg)]], [[(5, 0, .neg)]], [[(6, 0, .pos)]], [[(7, 0, .pos)]], [[(8, 0, .neg)]]]
    ⟨f0, f1, f2, f2', f3, f4, f5, f6, f7, f8⟩
    [[(3, 5, 0, .zero)], [(5, 6, 0, .zero)], [(3, 6, 0, .zero)], [(3, 2, 0, .neg)], [(5, 2, 0, .neg)],
      [(6, 2, 0, .neg)], [(5, 3, 1, .neg)], [(3, 6, 1, .neg)], [(5, 6, 1, .neg)]]
    ⟨h35, h56, h36, h32, h52, h62, k53, k36, k56⟩ [] trivial [] trivial (by decide)

/-! ## Vector forms on the pinned frame -/

section Vec
variable {s t lam d e f : ℝ}

theorem cmp_eq {a b v : ℝ³} (h : ⟪a - b, v⟫ = 0) : ⟪a, v⟫ = ⟪b, v⟫ := by
  rw [inner_sub_left] at h; linarith

theorem cmp_lt {a b v : ℝ³} (h : ⟪a - b, v⟫ < 0) : ⟪a, v⟫ < ⟪b, v⟫ := by
  rw [inner_sub_left] at h; linarith

/-- `W (x0 - x1)` in the basis. -/
theorem v01 (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2)) :
    (d + e + f - 1) • (x 0 - x 1) =
      (-f) • (x 4 - x 0) + (-(e - 1)) • (x 5 - x 0) + (e + lam * f) • (x 5 - x 2) := by
  have : (d + e + f - 1) • (x 0 - x 1) = -((d + e + f - 1) • (x 1 - x 0)) := by
    rw [← smul_neg, neg_sub]
  rw [this, h1]; module

theorem v10 (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2)) :
    (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) + (-(e + lam * f)) • (x 5 - x 2) := by
  rw [h1]; module

theorem v23 (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 2 - x 3 = (-s) • (x 4 - x 0) + (-(t - 1)) • (x 5 - x 0) + (-1 : ℝ) • (x 5 - x 2) := by
  have : x 2 - x 3 = (x 5 - x 0) - (x 5 - x 2) - (x 3 - x 0) := by abel
  rw [this, hx3]; module

theorem v34 (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 4 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
  have : x 3 - x 4 = (x 3 - x 0) - (x 4 - x 0) := by abel
  rw [this, hx3]; module

theorem v62 (h6 : x 4 - x 6 = lam • (x 5 - x 2)) :
    x 6 - x 2 = (1 : ℝ) • (x 4 - x 0) + (-1 : ℝ) • (x 5 - x 0) + (1 - lam) • (x 5 - x 2) := by
  have : x 6 - x 2 = (x 4 - x 0) - (x 4 - x 6) - (x 5 - x 0) + (x 5 - x 2) := by abel
  rw [this, h6]; module

theorem v35 (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 5 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
  have : x 3 - x 5 = (x 3 - x 0) - (x 5 - x 0) := by abel
  rw [this, hx3]; module

theorem v56 (h6 : x 4 - x 6 = lam • (x 5 - x 2)) :
    x 5 - x 6 = (-1 : ℝ) • (x 4 - x 0) + (1 : ℝ) • (x 5 - x 0) + lam • (x 5 - x 2) := by
  have : x 5 - x 6 = (x 5 - x 0) - (x 4 - x 0) + (x 4 - x 6) := by abel
  rw [this, h6]; module

theorem v32 (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 2 = s • (x 4 - x 0) + (t - 1) • (x 5 - x 0) + (1 : ℝ) • (x 5 - x 2) := by
  have : x 3 - x 2 = (x 3 - x 0) - (x 5 - x 0) + (x 5 - x 2) := by abel
  rw [this, hx3]; module

theorem v53 (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 5 - x 3 = (-s) • (x 4 - x 0) + (-(t - 1)) • (x 5 - x 0) + (0 : ℝ) • (x 5 - x 2) := by
  have : x 5 - x 3 = (x 5 - x 0) - (x 3 - x 0) := by abel
  rw [this, hx3]; module

theorem v36 (h6 : x 4 - x 6 = lam • (x 5 - x 2)) (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) :
    x 3 - x 6 = (s - 1) • (x 4 - x 0) + t • (x 5 - x 0) + lam • (x 5 - x 2) := by
  have : x 3 - x 6 = (x 3 - x 0) - (x 4 - x 0) + (x 4 - x 6) := by abel
  rw [this, hx3, h6]; module

end Vec

/-! ## V234 on the pinned family -/

open Minimality.OffBandT2Res8 in
/-- **tri234_core**: V234 closes the pinned X = 0 family when facet 126 is up
(`d S A < t (lam d - 1) R`) and the facet-236 letter `0 < S² A + t (t - lam (t-1)) R` holds. -/
theorem tri234_core (F : S0xFac 9 s0x_S24 x) {s t lam d e f A R : ℝ} (hs : 1 < s) (ht : 1 < t)
    (hl : 0 < lam) (hd : 0 < d) (he : 1 < e) (hf : 0 < f)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (hA : ⟪x 4 - x 0, x 4 - x 0⟫ = A) (hR : ⟪x 5 - x 2, x 5 - x 2⟫ = R)
    (hρ : d * (s + t - 1) * A < t * (lam * d - 1) * R)
    (h7 : 0 < (s + t - 1) ^ 2 * A + t * (t - lam * (t - 1)) * R) : Gen.LexAny F := by
  have n40 : x 4 ≠ x 0 := (fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide)).symm
  have n52 : x 5 ≠ x 2 := (fac_ne F 5 (i := 2) (j := 5) (by decide) (by decide)).symm
  obtain ⟨P3, P4⟩ := pins_abs hx3 hP
  rw [hA] at P3
  have P1 := hP.1
  have P2 := hP.2.1
  have hA0 : 0 < A := hA ▸ real_inner_self_pos.2 (sub_ne_zero.2 n40)
  have hR0 : 0 < R := hR ▸ real_inner_self_pos.2 (sub_ne_zero.2 n52)
  have hW : 0 < d + e + f - 1 := by linarith
  have hS : 0 < s + t - 1 := by linarith
  have hK : 0 < t * R := mul_pos (by linarith) hR0
  have hSA : 0 < (s + t - 1) * A := mul_pos hS hA0
  -- coefficient facts
  have c0 : 0 < t * R * (1 + lam * f) - (s + t - 1) * A * f := by
    have h : 0 < d * (t * R * (1 + lam * f) - (s + t - 1) * A * f) := by
      linarith only [mul_lt_mul_of_pos_left hρ hf, mul_pos hK (add_pos hd hf)]
    exact pos_of_mul_pos_right h hd.le
  have c1 : 0 < t * R * lam - (s + t - 1) * A := by
    have h : 0 < d * (t * R * lam - (s + t - 1) * A) := by
      linarith only [hρ, hK]
    exact pos_of_mul_pos_right h hd.le
  have c5 : 0 < t * R * (lam * d - 1) - d * ((s + t - 1) * A) := by
    linarith only [hρ]
  -- facet signs
  have f0 : 0 < ⟪F.N 0, frT x s t A R⟫ := by
    obtain ⟨-, -, h5, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 0
    simp only [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h5 R6
    have hv : ⟪F.N 0, frT x s t A R⟫ = (t * R * (1 + lam * f) - (s + t - 1) * A * f) * (-F.f 0 (x 6)) := by
      rw [frT_inner, F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
      linear_combination (-(t * R) * lam + (s + t - 1) * A) * h5 - t * R * R6
    rw [hv]; exact mul_pos c0 (neg_pos.2 (F.neg 0 6 (by decide)))
  have f1 : 0 < ⟪F.N 1, frT x s t A R⟫ := by
    obtain ⟨-, -, h5, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 1
    simp only [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h5 R6
    have hv : ⟪F.N 1, frT x s t A R⟫ = (e - 1) * (t * R * lam - (s + t - 1) * A) * (-F.f 1 (x 2)) := by
      rw [frT_inner, F.zero 1 0 (by decide)]
      linear_combination (-(t * R) * lam + (s + t - 1) * A) * h5 - t * R * R6
    rw [hv]; exact mul_pos (mul_pos (by linarith) c1) (neg_pos.2 (F.neg 1 2 (by decide)))
  have f2 : 0 < ⟪F.N 2, frT x s t A R⟫ := by
    obtain ⟨-, -, -, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 2
    simp only [F.zero 2 2 (by decide), F.zero 2 5 (by decide)] at R6
    have hv : ⟪F.N 2, frT x s t A R⟫ = t * R * (-F.f 2 (x 4)) := by
      rw [frT_inner, F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
    rw [hv]; exact mul_pos hK (neg_pos.2 (F.neg 2 4 (by decide)))
  have f3 : 0 < ⟪F.N 3, frT x s t A R⟫ := by
    have hv : ⟪F.N 3, frT x s t A R⟫ = (s + t - 1) * A * (-F.f 3 (x 2)) := by
      rw [frT_inner, F.zero 3 0 (by decide), F.zero 3 4 (by decide), F.zero 3 5 (by decide)]; ring
    rw [hv]; exact mul_pos hSA (neg_pos.2 (F.neg 3 2 (by decide)))
  have f4 : ⟪F.N 4, frT x s t A R⟫ = 0 := by
    obtain ⟨-, -, -, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 4
    rw [F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at R6
    have e52 : F.f 4 (x 5) = F.f 4 (x 2) := by
      have h : lam * (F.f 4 (x 5) - F.f 4 (x 2)) = 0 := by linarith only [R6]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')
    rw [frT_inner, F.zero 4 0 (by decide), F.zero 4 4 (by decide), e52]; ring
  have f4' : 0 < ⟪F.N 4, x 0 - x 1⟫ := by
    rw [F.inner_sub, F.zero 4 0 (by decide)]; linarith [F.neg 4 1 (by decide)]
  have f5 : 0 < ⟪F.N 5, frT x s t A R⟫ := by
    obtain ⟨-, -, h5, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 5
    simp only [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h5 R6
    have hv : ⟪F.N 5, frT x s t A R⟫ =
        (t * R * (lam * d - 1) - d * ((s + t - 1) * A)) * (-F.f 5 (x 0)) := by
      rw [frT_inner, F.zero 5 2 (by decide)]
      linear_combination (-(t * R) * lam + (s + t - 1) * A) * h5 - t * R * R6
    rw [hv]; exact mul_pos c5 (neg_pos.2 (F.neg 5 0 (by decide)))
  have f6 : 0 < ⟪F.N 6, frT x s t A R⟫ := by
    obtain ⟨-, -, -, R6, R3⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 6
    simp only [F.zero 6 2 (by decide), F.zero 6 3 (by decide), F.zero 6 5 (by decide)] at R6 R3
    have hv : s * ⟪F.N 6, frT x s t A R⟫ = t * R * (t - 1) * (-F.f 6 (x 0)) := by
      rw [frT_inner, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]
      linear_combination t * R * R3
    have : 0 < s * ⟪F.N 6, frT x s t A R⟫ := by
      rw [hv]; exact mul_pos (mul_pos hK (by linarith)) (neg_pos.2 (F.neg 6 0 (by decide)))
    exact (pos_iff_pos_of_mul_pos this).1 (by linarith)
  have f7 : ⟪F.N 7, frT x s t A R⟫ < 0 := by
    obtain ⟨-, -, -, R6, R3⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 7
    simp only [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at R6 R3
    have hv : (s + t - 1) * ⟪F.N 7, frT x s t A R⟫ =
        ((s + t - 1) ^ 2 * A + t * (t - lam * (t - 1)) * R) * F.f 7 (x 5) := by
      rw [frT_inner, F.zero 7 2 (by decide)]
      linear_combination (-(t * R * (t - 1))) * R6 + t * R * R3
    have : (s + t - 1) * ⟪F.N 7, frT x s t A R⟫ < 0 := by
      rw [hv]; exact mul_neg_of_pos_of_neg h7 (F.neg 7 5 (by decide))
    exact neg_of_mul_neg_right this hS.le
  have f8 : ⟪F.N 8, frT x s t A R⟫ < 0 := by
    obtain ⟨-, -, -, R6, R3⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 8
    simp only [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at R6 R3
    have e52 : F.f 8 (x 5) = F.f 8 (x 2) := by
      have h : lam * (F.f 8 (x 5) - F.f 8 (x 2)) = 0 := by linarith only [R6]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')
    have hv : ⟪F.N 8, frT x s t A R⟫ = t * R * F.f 8 (x 0) := by
      rw [frT_inner, F.zero 8 4 (by decide), e52]; ring
    rw [hv]; exact mul_neg_of_pos_of_neg hK (F.neg 8 0 (by decide))
  -- level-0 depths
  have hfr : frT x s t A R = (-(t * R)) • (x 4 - x 0) + (0 : ℝ) • (x 5 - x 0) + ((s + t - 1) * A) • (x 5 - x 2) :=
    rfl
  have d23 : ⟪x 2 - x 3, frT x s t A R⟫ = 0 := by
    rw [v23 hx3, hfr, gramPin3 P1 P2, hA, hR]; linear_combination (R * (t - 1)) * P3
  have d34 : ⟪x 3 - x 4, frT x s t A R⟫ = 0 := by
    rw [v34 hx3, hfr, gramPin3 P1 P2, hA, hR]; linear_combination (-(t * R)) * P3
  have d62 : ⟪x 6 - x 2, frT x s t A R⟫ = -(lam * ((s + t - 1) * A) * R) := by
    rw [v62 h6, hfr, gramPin3 P1 P2, hA, hR]; linear_combination R * P3
  have d62n : ⟪x 6 - x 2, frT x s t A R⟫ < 0 := by
    rw [d62]; exact neg_neg_of_pos (mul_pos (mul_pos hl hSA) hR0)
  have h23 := cmp_eq d23
  have h34 := cmp_eq d34
  have h62 := cmp_lt d62n
  -- level-1 depths
  have k23 : ⟪x 2 - x 3, x 0 - x 1⟫ < 0 := by
    have hid : t * (t - 1) * (d + e + f - 1) * ⟪x 2 - x 3, x 0 - x 1⟫ =
        f * (t - 1) * (s + t - 1) * A - t * (t - 1) * (e + lam * f) * R := by
      rw [mul_assoc (t * (t - 1)), ← real_inner_smul_right, v01 h1, v23 hx3, gramPin3 P1 P2, hA, hR]
      linear_combination (t * (t - 1) * (e - 1)) * P4 + (f * (t - 1) ^ 2) * P3
    have hneg : f * (t - 1) * (s + t - 1) * A - t * (t - 1) * (e + lam * f) * R < 0 := by
      have k1 : f * ((s + t - 1) * A) < t * R * (e + lam * f) := by
        have kd : d * (f * ((s + t - 1) * A)) < d * (t * R * (e + lam * f)) := by
          have hde : 0 < d * e := mul_pos hd (zero_lt_one.trans he)
          linarith only [mul_lt_mul_of_pos_left hρ hf, mul_pos hK (add_pos hde hf)]
        exact lt_of_mul_lt_mul_left kd hd.le
      linarith only [mul_lt_mul_of_pos_left k1 (sub_pos.2 ht)]
    have htw : 0 < t * (t - 1) * (d + e + f - 1) := mul_pos (mul_pos (by linarith) (by linarith)) hW
    exact neg_of_mul_neg_right (hid.symm ▸ (hneg)) htw.le
  have k34 : ⟪x 3 - x 4, x 0 - x 1⟫ < 0 := by
    have hid : t * (t - 1) * (d + e + f - 1) * ⟪x 3 - x 4, x 0 - x 1⟫ =
        -((e - 1) * (s - 1) * (s + t - 1) * A) := by
      rw [mul_assoc (t * (t - 1)), ← real_inner_smul_right, v01 h1, v34 hx3, gramPin3 P1 P2, hA, hR]
      linear_combination (-(e - 1) * t ^ 2) * P4 + ((e - 1) * (s + t - 1) - f * t * (t - 1)) * P3
    have hpos : 0 < (e - 1) * (s - 1) * (s + t - 1) * A :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) hS) hA0
    have htw : 0 < t * (t - 1) * (d + e + f - 1) := mul_pos (mul_pos (by linarith) (by linarith)) hW
    exact neg_of_mul_neg_right (hid.symm ▸ (neg_neg_of_pos hpos)) htw.le
  have k23' := cmp_lt k23
  have k34' := cmp_lt k34
  exact lexAny_of_t234 F s t A R f0 f1 f2 f3 f4 f4' f5 f6 f7 f8 h23 h34 (h23.trans h34)
    h62 (by linarith) (by linarith) k23' k34' (k23'.trans k34')

/-! ## V356 on the pinned family -/

open Minimality.OffBandT2Res8 in
/-- **tri356_core**: V356 closes the pinned X = 0 family in branch 1 (`z2 < z6` at `x6 - x3`) when facet 126 is
down (`d (s-1) S A < lam t (d-1)(t-1) R`, which forces `d > 1`). -/
theorem tri356_core (F : S0xFac 9 s0x_S24 x) {s t lam d e f A R : ℝ} (hs : 1 < s) (ht : 1 < t)
    (hl : 0 < lam) (hd0 : 0 < d) (he : 1 < e) (hf : 0 < f)
    (h6 : x 4 - x 6 = lam • (x 5 - x 2))
    (h1 : (d + e + f - 1) • (x 1 - x 0) =
      f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2))
    (hx3 : x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0)) (hP : X0Pins x)
    (hA : ⟪x 4 - x 0, x 4 - x 0⟫ = A) (hR : ⟪x 5 - x 2, x 5 - x 2⟫ = R)
    (hρ : d * ((s - 1) * (s + t - 1) * A) < lam * R * t * (t - 1) * (d - 1))
    (hbr : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) : Gen.LexAny F := by
  have n40 : x 4 ≠ x 0 := (fac_ne F 0 (i := 0) (j := 4) (by decide) (by decide)).symm
  have n52 : x 5 ≠ x 2 := (fac_ne F 5 (i := 2) (j := 5) (by decide) (by decide)).symm
  have hz := z26_ident h6 hx3 hP
  obtain ⟨P3, P4⟩ := pins_abs hx3 hP
  rw [hA] at P3 hz
  rw [hR] at hz
  have P1 := hP.1
  have P2 := hP.2.1
  have hA0 : 0 < A := hA ▸ real_inner_self_pos.2 (sub_ne_zero.2 n40)
  have hR0 : 0 < R := hR ▸ real_inner_self_pos.2 (sub_ne_zero.2 n52)
  have hW : 0 < d + e + f - 1 := by linarith
  have hS : 0 < s + t - 1 := by linarith
  have hN : 0 < (s - 1) * (s + t - 1) * A := mul_pos (mul_pos (by linarith) hS) hA0
  have hM : 0 < lam * R * t * (t - 1) := mul_pos (mul_pos (mul_pos hl hR0) (by linarith)) (by linarith)
  have hd : 1 < d := by
    by_contra hc; push Not at hc
    have k1 : lam * R * t * (t - 1) * (d - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hM.le (by linarith)
    have k2 : 0 < d * ((s - 1) * (s + t - 1) * A) := mul_pos hd0 hN
    linarith only [hρ, k1, k2]
  have hMN : (s - 1) * (s + t - 1) * A < lam * R * t * (t - 1) := by
    have h : d * ((s - 1) * (s + t - 1) * A) < d * (lam * R * t * (t - 1)) := by
      linarith only [hρ, hM]
    exact lt_of_mul_lt_mul_left h hd0.le
  -- branch 1: `lam (1 - lam) R t (t-1) < (s-1) S A`
  have hb1 : t * (t - 1) * lam * (1 - lam) * R < (s - 1) * (s + t - 1) * A := by
    have h26 : ⟪x 2 - x 6, x 6 - x 3⟫ < 0 := by rw [inner_sub_left]; linarith
    have htt : 0 < t * (t - 1) := mul_pos (by linarith) (by linarith)
    linarith only [hz, mul_neg_of_pos_of_neg htt h26]
  have c7 : 0 < (s + t - 1) * ((s - 1) * (s + t - 1) * A) +
      lam * R * t * (t - 1) * (s * lam - s + 1) := by
    rcases le_or_gt lam 1 with hl1 | hl1
    · -- S (N - M (1 - lam)) + M (t - lam (t - 1)) > 0
      have e1 : (s + t - 1) * ((s - 1) * (s + t - 1) * A) + lam * R * t * (t - 1) * (s * lam - s + 1) =
          (s + t - 1) * ((s - 1) * (s + t - 1) * A - t * (t - 1) * lam * (1 - lam) * R) +
            lam * R * t * (t - 1) * (t - lam * (t - 1)) := by ring
      rw [e1]
      have h : 0 < t - lam * (t - 1) := by
        linarith only [mul_le_mul_of_nonneg_right hl1 (sub_nonneg.2 ht.le)]
      exact add_pos (mul_pos hS (sub_pos.2 hb1)) (mul_pos hM h)
    · have h : 0 < s * lam - s + 1 := by
        linarith only [mul_pos (zero_lt_one.trans hs) (sub_pos.2 hl1)]
      exact add_pos (mul_pos hS hN) (mul_pos hM h)
  -- facet signs
  have f0 : ⟪F.N 0, frS x s t lam A R⟫ < 0 := by
    obtain ⟨-, -, h5, -, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 0
    simp only [F.zero 0 0 (by decide), F.zero 0 1 (by decide), F.zero 0 2 (by decide)] at h5
    have hv : ⟪F.N 0, frS x s t lam A R⟫ =
        (lam * R * t * (t - 1) - (s - 1) * (s + t - 1) * A) * f * F.f 0 (x 6) := by
      rw [frS_inner, F.zero 0 0 (by decide), F.zero 0 2 (by decide)]
      linear_combination (lam * R * t * (t - 1) - (s - 1) * (s + t - 1) * A) * h5
    rw [hv]; exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.2 hMN) hf) (F.neg 0 6 (by decide))
  have f1 : ⟪F.N 1, frS x s t lam A R⟫ < 0 := by
    obtain ⟨-, -, h5, -, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 1
    simp only [F.zero 1 0 (by decide), F.zero 1 1 (by decide), F.zero 1 6 (by decide)] at h5
    have hv : ⟪F.N 1, frS x s t lam A R⟫ =
        (lam * R * t * (t - 1) * e - (s - 1) * (s + t - 1) * A * (e - 1)) * F.f 1 (x 2) := by
      rw [frS_inner, F.zero 1 0 (by decide)]
      linear_combination (lam * R * t * (t - 1) - (s - 1) * (s + t - 1) * A) * h5
    rw [hv]
    have : 0 < lam * R * t * (t - 1) * e - (s - 1) * (s + t - 1) * A * (e - 1) := by
      linarith only [hM, mul_pos (sub_pos.2 hMN) (sub_pos.2 he)]
    exact mul_neg_of_pos_of_neg this (F.neg 1 2 (by decide))
  have f2 : ⟪F.N 2, frS x s t lam A R⟫ = 0 := by
    rw [frS_inner, F.zero 2 0 (by decide), F.zero 2 2 (by decide), F.zero 2 5 (by decide)]; ring
  have f2' : ⟪F.N 2, x 1 - x 0⟫ < 0 := by
    rw [F.inner_sub, F.zero 2 0 (by decide)]; linarith [F.neg 2 1 (by decide)]
  have f3 : ⟪F.N 3, frS x s t lam A R⟫ < 0 := by
    have hv : ⟪F.N 3, frS x s t lam A R⟫ = (s - 1) * (s + t - 1) * A * F.f 3 (x 2) := by
      rw [frS_inner, F.zero 3 0 (by decide), F.zero 3 5 (by decide)]; ring
    rw [hv]; exact mul_neg_of_pos_of_neg hN (F.neg 3 2 (by decide))
  have f4 : ⟪F.N 4, frS x s t lam A R⟫ < 0 := by
    obtain ⟨-, -, -, R6, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 4
    rw [F.zero 4 4 (by decide), F.zero 4 6 (by decide)] at R6
    have e52 : F.f 4 (x 5) = F.f 4 (x 2) := by
      have h : lam * (F.f 4 (x 5) - F.f 4 (x 2)) = 0 := by linarith only [R6]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')
    have hv : ⟪F.N 4, frS x s t lam A R⟫ = lam * R * t * (t - 1) * F.f 4 (x 5) := by
      rw [frS_inner, F.zero 4 0 (by decide), e52]; ring
    rw [hv]; exact mul_neg_of_pos_of_neg hM (F.neg 4 5 (by decide))
  have f5 : ⟪F.N 5, frS x s t lam A R⟫ < 0 := by
    obtain ⟨-, -, h5, -, -⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 5
    simp only [F.zero 5 1 (by decide), F.zero 5 2 (by decide), F.zero 5 6 (by decide)] at h5
    have hv : ⟪F.N 5, frS x s t lam A R⟫ =
        (lam * R * t * (t - 1) * (d - 1) - d * ((s - 1) * (s + t - 1) * A)) * (-F.f 5 (x 0)) * (-1) := by
      rw [frS_inner, F.zero 5 2 (by decide)]
      linear_combination (lam * R * t * (t - 1) - (s - 1) * (s + t - 1) * A) * h5
    rw [hv]
    linarith only [mul_pos (sub_pos.2 hρ) (neg_pos.2 (F.neg 5 0 (by decide)))]
  have f6 : 0 < ⟪F.N 6, frS x s t lam A R⟫ := by
    have hv : ⟪F.N 6, frS x s t lam A R⟫ = lam * R * t * (t - 1) * (-F.f 6 (x 0)) := by
      rw [frS_inner, F.zero 6 2 (by decide), F.zero 6 5 (by decide)]; ring
    rw [hv]; exact mul_pos hM (neg_pos.2 (F.neg 6 0 (by decide)))
  have f7 : 0 < ⟪F.N 7, frS x s t lam A R⟫ := by
    obtain ⟨-, -, -, R6, R3⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 7
    simp only [F.zero 7 2 (by decide), F.zero 7 3 (by decide), F.zero 7 6 (by decide)] at R6 R3
    have hv : (s + t - 1) * ⟪F.N 7, frS x s t lam A R⟫ =
        ((s + t - 1) * ((s - 1) * (s + t - 1) * A) + lam * R * t * (t - 1) * (s * lam - s + 1)) *
          (-F.f 7 (x 5)) := by
      rw [frS_inner, F.zero 7 2 (by decide)]
      linear_combination (-(lam * R * t * (t - 1) * s)) * R6 - lam * R * t * (t - 1) * R3
    have : 0 < (s + t - 1) * ⟪F.N 7, frS x s t lam A R⟫ := by
      rw [hv]; exact mul_pos c7 (neg_pos.2 (F.neg 7 5 (by decide)))
    exact (pos_iff_pos_of_mul_pos this).1 hS
  have f8 : ⟪F.N 8, frS x s t lam A R⟫ < 0 := by
    obtain ⟨-, -, -, R6, R3⟩ := OffBandT2X0Final.v5_rel F h6 h1 hx3 8
    simp only [F.zero 8 3 (by decide), F.zero 8 4 (by decide), F.zero 8 6 (by decide)] at R6 R3
    have e52 : F.f 8 (x 5) = F.f 8 (x 2) := by
      have h : lam * (F.f 8 (x 5) - F.f 8 (x 2)) = 0 := by linarith only [R6]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hl.ne')
    have hv : (s + t - 1) * ⟪F.N 8, frS x s t lam A R⟫ =
        lam * R * t * (t - 1) * (s - 1) * F.f 8 (x 5) := by
      rw [frS_inner, e52]
      linear_combination (-(lam * R * t * (t - 1))) * R3 - (lam * R * t * (t - 1) * t) * e52
    have : (s + t - 1) * ⟪F.N 8, frS x s t lam A R⟫ < 0 := by
      rw [hv]; exact mul_neg_of_pos_of_neg (mul_pos hM (by linarith)) (F.neg 8 5 (by decide))
    exact neg_of_mul_neg_right this hS.le
  -- level-0 depths
  have hfr : frS x s t lam A R =
      (0 : ℝ) • (x 4 - x 0) + (lam * R * t * (t - 1)) • (x 5 - x 0) +
        (-((s - 1) * (s + t - 1) * A)) • (x 5 - x 2) := rfl
  have d35 : ⟪x 3 - x 5, frS x s t lam A R⟫ = 0 := by
    rw [v35 hx3, hfr, gramPin3 P1 P2, hA, hR]; linear_combination (lam * R * t * (t - 1)) * P4
  have d56 : ⟪x 5 - x 6, frS x s t lam A R⟫ = 0 := by
    rw [v56 h6, hfr, gramPin3 P1 P2, hA, hR]
    linear_combination (lam * R * t) * P4 - (lam * R * (s + t - 1)) * P3
  have d32 : ⟪x 3 - x 2, frS x s t lam A R⟫ < 0 := by
    have : ⟪x 3 - x 2, frS x s t lam A R⟫ = -((s - 1) * (s + t - 1) * A * R) := by
      rw [v32 hx3, hfr, gramPin3 P1 P2, hA, hR]; linear_combination (lam * R * t * (t - 1)) * P4
    rw [this]; exact neg_neg_of_pos (mul_pos hN hR0)
  have h35 := cmp_eq d35
  have h56 := cmp_eq d56
  have h32 := cmp_lt d32
  -- level-1 depths
  have htw : 0 < t * (t - 1) * (d + e + f - 1) := mul_pos (mul_pos (by linarith) (by linarith)) hW
  have k53 : ⟪x 5 - x 3, x 1 - x 0⟫ < 0 := by
    have hid : t * (t - 1) * (d + e + f - 1) * ⟪x 5 - x 3, x 1 - x 0⟫ =
        -((t - 1) * f * (s + t - 1) * A) := by
      rw [mul_assoc (t * (t - 1)), ← real_inner_smul_right, v10 h1, v53 hx3, gramPin3 P1 P2, hA, hR]
      linear_combination (-(t * (t - 1) * (e - 1))) * P4 - (f * (t - 1) ^ 2) * P3
    have hpos : 0 < (t - 1) * f * (s + t - 1) * A := mul_pos (mul_pos (mul_pos (by linarith) hf) hS) hA0
    exact neg_of_mul_neg_right (hid.symm ▸ (neg_neg_of_pos hpos)) htw.le
  have k36 : ⟪x 3 - x 6, x 1 - x 0⟫ < 0 := by
    have hid : t * (t - 1) * (d + e + f - 1) * ⟪x 3 - x 6, x 1 - x 0⟫ =
        (e - 1) * ((s - 1) * (s + t - 1) * A) - lam * (e + lam * f) * R * t * (t - 1) := by
      rw [mul_assoc (t * (t - 1)), ← real_inner_smul_right, v10 h1, v36 h6 hx3, gramPin3 P1 P2, hA, hR]
      linear_combination (f * t * (t - 1) - (e - 1) * (s + t - 1)) * P3 + ((e - 1) * t ^ 2) * P4
    have hneg : (e - 1) * ((s - 1) * (s + t - 1) * A) < lam * (e + lam * f) * R * t * (t - 1) := by
      -- d (e - 1) N < (e - 1) M (d - 1) <= d (e + lam f) M
      have k1 := mul_lt_mul_of_pos_left hρ (by linarith : (0 : ℝ) < e - 1)
      have k2 : (e - 1) * (d - 1) ≤ d * (e + lam * f) := by
        linarith only [he, hd0, mul_pos hd0 (mul_pos hl hf)]
      have k3 := mul_le_mul_of_nonneg_left k2 hM.le
      have h : d * ((e - 1) * ((s - 1) * (s + t - 1) * A)) <
          d * (lam * (e + lam * f) * R * t * (t - 1)) := by
        linarith only [k1, k3]
      exact lt_of_mul_lt_mul_left h hd0.le
    exact neg_of_mul_neg_right (hid.symm ▸ (sub_neg.2 hneg)) htw.le
  have k53' := cmp_lt k53
  have k36' := cmp_lt k36
  exact lexAny_of_t356 F s t lam A R f0 f1 f2 f2' f3 f4 f5 f6 f7 f8 h35 h56 (h35.trans h56)
    h32 (by linarith) (by linarith) k53' k36' (k53'.trans k36')

/-- The facet-236 letter of V234 holds whenever `lam (t - 1) <= t`. -/
theorem letter7_of_lam {s t lam A R : ℝ} (hs : 1 < s) (ht : 1 < t) (hA : 0 < A) (hR : 0 < R)
    (hl : lam * (t - 1) ≤ t) : 0 < (s + t - 1) ^ 2 * A + t * (t - lam * (t - 1)) * R := by
  have h1 : 0 ≤ t * (t - lam * (t - 1)) * R :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hR.le
  have h2 : 0 < (s + t - 1) ^ 2 * A := mul_pos (pow_pos (by linarith) 2) hA
  linarith

/-! ## Wiring on the `OffBandT2Residual12` hypotheses -/

section Wire
open Finset Minimality Minimality.H21 Minimality.FaceChord Minimality.T24 Minimality.T24.SAT Minimality.T24.Stmt
  Minimality.T24.OSpec Minimality.T24.Q45 Minimality.T24.Reg Minimality.T24.A19 Minimality.T24.M4
  Minimality.T24.Sym Minimality.T24.ViewGen Minimality.LexCell Minimality.T24.Mer Minimality.T24.ViewCell
  Minimality.OffBandT2Res7 Minimality.OffBandT2Res9 Minimality.OffBandT2Res10 Minimality.OffBandWlog
  Minimality.TailSplit Minimality.OffBandT2Res6 Minimality.OffBandT2Res8 Minimality.OffBandT2Res11
open Minimality.T24.TailCerts Minimality.TailK2Close Minimality.TailK2Wire Minimality.TailLam2Split
  Minimality.TailFlipFacet Minimality.CoverOB1 Minimality.HeadMirrorMid Minimality.T24.Corner Minimality.Frame
  Minimality.TailWire Minimality.T24.ChamberAssembly Minimality.EdgeTilt Minimality.MidQuad Minimality.MidQuad2
  Minimality.MidAssembly Minimality.TailMirror Minimality.OpenSeven Minimality.OffBandT2Free
  Minimality.OffBandT2Guards Minimality.OffBandT2Wire
open Minimality.OffBandT2Cert Minimality.OffBandT2Res4 Minimality.OffBandT2Signs Minimality.T24.ResidueRows
  Minimality.OffBandT2Res5 Minimality.OffBandT2G0 Minimality.OffBandT2C1 Minimality.OffBandT2C625
  Minimality.OffBandT2PaLift Minimality.OffBandT2T1 Minimality.OffBandT2Rows Minimality.OffBandT2Assemble

variable {F : S0xFac 9 s0x_S24 x} {s t : ℝ}

/-- The pinned X = 0 data on the `Residual12` hypotheses (`a = lam d`, `d > 0`; no `Q45HalfPred` needed). -/
theorem res12_data (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x) (hLD : 0 ≤ LamD (Yf x))
    (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hNR : ¬ IsRupert (univ.image x)) :
    ∃ lam e f : ℝ, 1 < s ∧ 1 < t ∧ 0 < lam ∧ 0 < frameY x 1 0 2 6 5 0 ∧ 1 < e ∧ 0 < f ∧
      frameY x 1 0 2 6 4 0 = lam * frameY x 1 0 2 6 5 0 ∧ x 4 - x 6 = lam • (x 5 - x 2) ∧
      (frameY x 1 0 2 6 5 0 + e + f - 1) • (x 1 - x 0) =
        f • (x 4 - x 0) + (e - 1) • (x 5 - x 0) - (e + lam * f) • (x 5 - x 2) ∧
      x 3 - x 0 = s • (x 4 - x 0) + t • (x 5 - x 0) ∧ X0Pins x := by
  have hP := OffBandT2X0Final.x0Pins_of_rows' hdom hT hL hLD hg' hst hσ hτ0 hNR
  obtain ⟨hs1, ht1, hl0, hd, he, hf, ha, -, hv, h1⟩ := x0_data hdom hT hg' hσ hτ0
  exact ⟨_, _, _, hs1, ht1, hl0, hd, he, hf, ha, hv, h1, hdom.2.2.2.2.2.2.1, hP⟩

/-- **lexAny_of_tri234** on the `Residual12` hypotheses: `ρ t (a - 1) > d (s + t - 1)` (`ρ = |x5 - x2|² / |x4 - x0|²`)
and the facet-236 letter `0 < d (s+t-1)² |α|² + t (d t - a (t - 1)) |u|²` give `LexAny` at V234. -/
theorem lexAny_of_tri234 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hNR : ¬ IsRupert (univ.image x))
    (hρ : frameY x 1 0 2 6 5 0 * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ <
      t * (frameY x 1 0 2 6 4 0 - 1) * ⟪x 5 - x 2, x 5 - x 2⟫)
    (h7 : 0 < frameY x 1 0 2 6 5 0 * (s + t - 1) ^ 2 * ⟪x 4 - x 0, x 4 - x 0⟫ +
      t * (frameY x 1 0 2 6 5 0 * t - frameY x 1 0 2 6 4 0 * (t - 1)) * ⟪x 5 - x 2, x 5 - x 2⟫) :
    Gen.LexAny F := by
  obtain ⟨lam, e, f, hs1, ht1, hl0, hd0, he, hf, ha, hv, h1, hx3, hP⟩ :=
    res12_data hdom hT hL hLD hg' hst hσ hτ0 hNR
  rw [ha] at hρ h7
  refine tri234_core F hs1 ht1 hl0 hd0 he hf hv h1 hx3 hP rfl rfl hρ ?_
  have e7 : frameY x 1 0 2 6 5 0 * (s + t - 1) ^ 2 * ⟪x 4 - x 0, x 4 - x 0⟫ +
      t * (frameY x 1 0 2 6 5 0 * t - lam * frameY x 1 0 2 6 5 0 * (t - 1)) * ⟪x 5 - x 2, x 5 - x 2⟫ =
      frameY x 1 0 2 6 5 0 * ((s + t - 1) ^ 2 * ⟪x 4 - x 0, x 4 - x 0⟫ +
        t * (t - lam * (t - 1)) * ⟪x 5 - x 2, x 5 - x 2⟫) := by ring
  rw [e7] at h7
  exact (pos_iff_pos_of_mul_pos h7).1 hd0

/-- **lexAny_of_tri356** on the `Residual12` hypotheses with branch 1 (`z2 < z6` at `x6 - x3`):
`ρ a t (d - 1)(t - 1) > d² (s - 1)(s + t - 1)` gives `LexAny` at V356 (no extra letter). -/
theorem lexAny_of_tri356 (hdom : CoreRestDomain x F s t) (hT : Tail x) (hL : 0 ≤ Lam2 x)
    (hLD : 0 ≤ LamD (Yf x)) (hg' : gdet (x ∘ pi24) < 0) (hst : sigma542 F ≤ tau542 F) (hσ : sigma542 F = 0)
    (hτ0 : OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0)
    (hNR : ¬ IsRupert (univ.image x)) (hbr : ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫)
    (hρ : frameY x 1 0 2 6 5 0 ^ 2 * (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ <
      frameY x 1 0 2 6 4 0 * t * (frameY x 1 0 2 6 5 0 - 1) * (t - 1) * ⟪x 5 - x 2, x 5 - x 2⟫) :
    Gen.LexAny F := by
  obtain ⟨lam, e, f, hs1, ht1, hl0, hd0, he, hf, ha, hv, h1, hx3, hP⟩ :=
    res12_data hdom hT hL hLD hg' hst hσ hτ0 hNR
  rw [ha] at hρ
  refine tri356_core F hs1 ht1 hl0 hd0 he hf hv h1 hx3 hP rfl rfl ?_ hbr
  refine lt_of_mul_lt_mul_left ?_ hd0.le
  linear_combination hρ

/-- The off-band tie T2, open only on `tauB = 0 ∧ Q45HalfPred ∧ branch 1 ∧ N_z < 0` with neither V234
(facet 126 up and the facet-236 letter) nor V356 (facet 126 down) applicable. -/
def OffBandT2Residual13 : Prop :=
  ∀ (x : Fin 7 → ℝ³) (F : S0xFac 9 s0x_S24 x) (s t : ℝ),
    CoreRestDomain x F s t → Tail x → ⟪F.N 0, x 3 - x 6⟫ < 0 → 0 ≤ Lam2 x →
      0 ≤ ⟪F.N 2, x 6 - x 3⟫ → 0 ≤ LamD (Yf x) → gdet (x ∘ pi24) < 0 →
      sigma542 F ≤ tau542 F → sigma542 F = 0 → F.f 4 (x 5) ≤ F.f 4 (x 2) →
      ⟪x 0, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 4, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      ⟪x 5, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ → ⟪x 0, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫ →
      OffBandT2Wire.tauB (frameY x 1 0 2 6) s t = 0 → T24.Q45HalfPred F →
      (⟪x 4, x 6 - x 3⟫ < ⟪x 2, x 6 - x 3⟫ ∧ ⟪x 2, x 6 - x 3⟫ < ⟪x 6, x 6 - x 3⟫) →
      Minimality.OffBandT2Res8.NzY (frameY x 1 0 2 6) < 0 →
      ¬ (frameY x 1 0 2 6 5 0 * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ <
          t * (frameY x 1 0 2 6 4 0 - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ ∧
        0 < frameY x 1 0 2 6 5 0 * (s + t - 1) ^ 2 * ⟪x 4 - x 0, x 4 - x 0⟫ +
          t * (frameY x 1 0 2 6 5 0 * t - frameY x 1 0 2 6 4 0 * (t - 1)) * ⟪x 5 - x 2, x 5 - x 2⟫) →
      frameY x 1 0 2 6 4 0 * t * (frameY x 1 0 2 6 5 0 - 1) * (t - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ ≤
        frameY x 1 0 2 6 5 0 ^ 2 * (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ →
      ¬ IsRupert (univ.image x) →
      (CellA5 (shY (frameY x 1 0 2 6)) ∨ CellA8 (shY (frameY x 1 0 2 6)) ∨
          ∃ lam, CertOK9 (shY (frameY x 1 0 2 6)) lam)

theorem residual12_of_residual13 (h : OffBandT2Residual13) : OffBandT2Res12.OffBandT2Residual12 := by
  intro x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hτ hq hpat hNz hNR
  by_cases c1 : frameY x 1 0 2 6 5 0 * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ <
        t * (frameY x 1 0 2 6 4 0 - 1) * ⟪x 5 - x 2, x 5 - x 2⟫ ∧
      0 < frameY x 1 0 2 6 5 0 * (s + t - 1) ^ 2 * ⟪x 4 - x 0, x 4 - x 0⟫ +
        t * (frameY x 1 0 2 6 5 0 * t - frameY x 1 0 2 6 4 0 * (t - 1)) * ⟪x 5 - x 2, x 5 - x 2⟫
  · exact (hNR (T24.EM.isRupert_of_lexAny F
      (lexAny_of_tri234 hdom hT hL hLD hg' hst hσ hτ hNR c1.1 c1.2))).elim
  by_cases c2 : frameY x 1 0 2 6 5 0 ^ 2 * (s - 1) * (s + t - 1) * ⟪x 4 - x 0, x 4 - x 0⟫ <
      frameY x 1 0 2 6 4 0 * t * (frameY x 1 0 2 6 5 0 - 1) * (t - 1) * ⟪x 5 - x 2, x 5 - x 2⟫
  · exact (hNR (T24.EM.isRupert_of_lexAny F
      (lexAny_of_tri356 hdom hT hL hLD hg' hst hσ hτ hNR hpat.2 c2))).elim
  exact h x F s t hdom hT h0 hL hC hLD hg' hst hσ hb h02 h46 h52 h06 hτ hq hpat hNz c1 (not_lt.1 c2) hNR

end Wire

end Minimality.OffBandT2Res13
