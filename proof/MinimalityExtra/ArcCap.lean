module

public import MinimalityExtra
public import MinimalityExtra.RobustCriterion
public import MinimalityExtra.ArcCapPlane
import MinimalityExtra.PassageSymmetry
import MinimalityExtra.RobustNopertsExist

/-!
# The arc of nearly degenerate views of a solid with a three-fold axis

`capSolid x z p₀ p₁ p₂` has the apex `0`, the neighbors `p₀`, `p₁`, `p₂` of the apex, and the three vertices
`x pᵢ + x pⱼ + z pₖ`. If the `pᵢ` have length `1` and the same pairwise product `g`, it has a three-fold axis. The SeptopertM18 is
similar to the one with `x = 64/81`, `z = 22/81`, `g = 0`.

`arc_cap`: near such a solid with `g = 0`, all of these solids with `g ≤ 0` (the angles at the apex are at least right angles)
have no fits, not even with contact, with a small rotation and a view close to the arc `p₂ - t p₀`, `0 ≤ t ≤ z / x`, except the
trivial one. At these views the solid is not rigid to first order. The arc includes its end `t = 0`, the view along the edge
`p₂`.

The work is done in `ArcCapPlane`. Here a fit is translated into the parameters used there.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace Matrix

namespace ArcCap

open Robust

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-! ## Coordinates in the screen -/

/-- The coordinates of `y` in the basis `E`, `F` of the plane. -/
noncomputable def cX (E F y : ℝ²) : ℝ := (y 0 * F 1 - y 1 * F 0) / (E 0 * F 1 - E 1 * F 0)
@[inherit_doc cX] noncomputable def cY (E F y : ℝ²) : ℝ := (E 0 * y 1 - E 1 * y 0) / (E 0 * F 1 - E 1 * F 0)

theorem cX_add (E F y w : ℝ²) : cX E F (y + w) = cX E F y + cX E F w := by simp [cX]; ring
theorem cY_add (E F y w : ℝ²) : cY E F (y + w) = cY E F y + cY E F w := by simp [cY]; ring
theorem cX_smul (E F : ℝ²) (a : ℝ) (y : ℝ²) : cX E F (a • y) = a * cX E F y := by simp [cX]; ring
theorem cY_smul (E F : ℝ²) (a : ℝ) (y : ℝ²) : cY E F (a • y) = a * cY E F y := by simp [cY]; ring
theorem cX_sub (E F y w : ℝ²) : cX E F (y - w) = cX E F y - cX E F w := by simp [cX]; ring
theorem cY_sub (E F y w : ℝ²) : cY E F (y - w) = cY E F y - cY E F w := by simp [cY]; ring

theorem cX_right (E F : ℝ²) : cX E F F = 0 := by simp [cX, mul_comm]
theorem cY_left (E F : ℝ²) : cY E F E = 0 := by simp [cY, mul_comm]

section basis
variable {E F : ℝ²} (hD : E 0 * F 1 - E 1 * F 0 ≠ 0)
include hD

theorem cX_left : cX E F E = 1 := div_self hD
theorem cY_right : cY E F F = 1 := div_self hD

theorem eq_coord (y : ℝ²) : y = cX E F y • E + cY E F y • F := by
  ext i
  fin_cases i <;> simp only [cX, cY, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD] <;> ring
end basis

theorem abs_coord_le {E F y : ℝ²} (hD : 1 / 2 ≤ |E 0 * F 1 - E 1 * F 0|) (hE : ∀ i, |E i| ≤ 1) (hF : ∀ i, |F i| ≤ 1)
    {η : ℝ} (hy : ∀ i, |y i| ≤ η) : |cX E F y| ≤ 4 * η ∧ |cY E F y| ≤ 4 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hy 0)
  have h : ∀ a b c d : ℝ, |a| ≤ η → |b| ≤ 1 → |c| ≤ η → |d| ≤ 1 → |a * b - c * d| ≤ 2 * η := by
    intro a b c d h1 h2 h3 h4
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 h2 (abs_nonneg _) hη
    have := mul_le_mul h3 h4 (abs_nonneg _) hη
    linarith
  have hp : 0 < |E 0 * F 1 - E 1 * F 0| := by linarith only [hD]
  constructor
  · rw [cX, abs_div, div_le_iff₀ hp]
    have := h _ _ _ _ (hy 0) (hF 1) (hy 1) (hF 0)
    nlinarith only [hD, hη, this]
  · rw [cY, abs_div, div_le_iff₀ hp]
    have := h _ _ _ _ (hy 1) (hE 0) (hy 0) (hE 1)
    rw [mul_comm (y 1), mul_comm (y 0)] at this
    nlinarith only [hD, hη, this]

theorem inner2 (a b : ℝ²) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

theorem sh_add_right (M : M₃) (x y : ℝ³) : sh M (x + y) = sh M x + sh M y := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

theorem sh_smul_right (M : M₃) (a : ℝ) (x : ℝ³) : sh M (a • x) = a • sh M x := by
  ext i; fin_cases i <;> simp [sh_eq] <;> ring

theorem sh_zero_right (M : M₃) : sh M 0 = 0 := by
  ext i; fin_cases i <;> simp [sh_eq]

/-- Inner products of shadows, if `U` points in the viewing direction. -/
theorem inner_sh {R : M₃} (hR : R ∈ SO3) {U : ℝ³} (hU : sh R U = 0) (a c : ℝ³) :
    ⟪U, U⟫ * ⟪sh R a, sh R c⟫ = ⟪U, U⟫ * ⟪a, c⟫ - ⟪a, U⟫ * ⟪c, U⟫ := by
  have key : ∀ a c : ℝ³, ⟪a, c⟫ = ⟪sh R a, sh R c⟫ + R.toEuclideanLin a 2 * R.toEuclideanLin c 2 := by
    intro a c
    have h1 : ⟪R.toEuclideanLin a, R.toEuclideanLin c⟫ = ⟪a, c⟫ := by
      rw [← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
    rw [← h1, inner3, inner2]
    simp [sh, proj_xy]
  rw [key U U, key a c, key a U, key c U, hU]
  simp only [inner_zero_right, zero_add]
  ring

theorem abs_sh_le {M : M₃} {δ : ℝ} (hM : ∀ i j, |M i j| < δ) (v : ℝ³) (i : Fin 2) : |sh M v i| ≤ 3 * δ * ‖v‖ := by
  have h : ∀ a b c : ℝ, |a| < δ → |b| < δ → |c| < δ → |a * v 0 + b * v 1 + c * v 2| ≤ 3 * δ * ‖v‖ := by
    intro a b c ha hb hc
    have hδ : 0 ≤ δ := (abs_nonneg _).trans ha.le
    have hv : ∀ j, |v j| ≤ ‖v‖ := fun j => PiLp.norm_apply_le v j
    refine (abs_add_three _ _ _).trans ?_
    simp only [abs_mul]
    have := mul_le_mul ha.le (hv 0) (abs_nonneg _) hδ
    have := mul_le_mul hb.le (hv 1) (abs_nonneg _) hδ
    have := mul_le_mul hc.le (hv 2) (abs_nonneg _) hδ
    linarith
  rw [sh_eq]
  fin_cases i
  · exact h _ _ _ (hM 0 0) (hM 0 1) (hM 0 2)
  · exact h _ _ _ (hM 1 0) (hM 1 1) (hM 1 2)

/-- If the inner points are within `η` of the outer ones, then the offset of a fit is at most `η`. -/
theorem norm_offset_le {ι : Type*} [Finite ι] [Nonempty ι] {v w : ι → ℝ²} {o : ℝ²} {η : ℝ}
    (hd : ∀ i, ‖v i - w i‖ ≤ η) (h : ∀ i, o + v i ∈ convexHull ℝ (Set.range w)) : ‖o‖ ≤ η := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ⟪o, v i⟫
  have h1 : ⟪o, o + v i⟫ ≤ ⟪o, v i⟫ + ‖o‖ * η := by
    refine convexHull_min (t := {y | ⟪o, y⟫ ≤ ⟪o, v i⟫ + ‖o‖ * η}) ?_
      (convex_halfSpace_le (innerSL ℝ o).toLinearMap.isLinear _) (h i)
    rintro _ ⟨j, rfl⟩
    have h2 : ⟪o, w j⟫ = ⟪o, v j⟫ - ⟪o, v j - w j⟫ := by rw [inner_sub_right]; ring
    have h3 := abs_le.1 (abs_real_inner_le_norm o (v j - w j))
    have h4 := mul_le_mul_of_nonneg_left (hd j) (norm_nonneg o)
    simp only [Set.mem_ofPred_eq]
    linarith [hi j]
  rw [inner_add_right, real_inner_self_eq_norm_sq] at h1
  by_contra hcon
  push Not at hcon
  have h5 : 0 < ‖o‖ := ((norm_nonneg _).trans (hd i)).trans_lt hcon
  nlinarith only [h1, hcon, h5]

/-! ## From the motion to a point of the parameter space -/

/-- `|p₂ - t p₀ - b p₁|²`. -/
def sq (g t b : ℝ) : ℝ := 1 + t ^ 2 + b ^ 2 - 2 * t * g - 2 * b * g + 2 * t * b * g

/-- The parameters in `Pt` belong to a motion that need not be small. -/
theorem exists_fit {x z g t b A0 A1 B0 B1 S D O0 O1 : ℝ}
    (hne : ¬ (A0 = 0 ∧ A1 = 0 ∧ B0 = 0 ∧ B1 = 0 ∧ S = 0 ∧ D = 0 ∧ O0 = 0 ∧ O1 = 0))
    (h00 : sq g t b * (sq g (t + D) (b + S) - (g - (t + D) - (b + S) * g) ^ 2) = sq g (t + D) (b + S) *
      ((sq g t b - (g - t - b * g) ^ 2) * (1 + A0) ^ 2
        + 2 * (g * sq g t b - (g - t - b * g) * (g - t * g - b)) * (1 + A0) * A1
        + (sq g t b - (g - t * g - b) ^ 2) * A1 ^ 2))
    (h01 : sq g t b * (g * sq g (t + D) (b + S) - (g - (t + D) - (b + S) * g) * (g - (t + D) * g - (b + S)))
      = sq g (t + D) (b + S) *
      ((sq g t b - (g - t - b * g) ^ 2) * (1 + A0) * B0
        + (g * sq g t b - (g - t - b * g) * (g - t * g - b)) * ((1 + A0) * (1 + B1) + A1 * B0)
        + (sq g t b - (g - t * g - b) ^ 2) * A1 * (1 + B1)))
    (h11 : sq g t b * (sq g (t + D) (b + S) - (g - (t + D) * g - (b + S)) ^ 2) = sq g (t + D) (b + S) *
      ((sq g t b - (g - t - b * g) ^ 2) * B0 ^ 2
        + 2 * (g * sq g t b - (g - t - b * g) * (g - t * g - b)) * B0 * (1 + B1)
        + (sq g t b - (g - t * g - b) ^ 2) * (1 + B1) ^ 2))
    {I : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hI : ∀ m0 m1 A B, I m0 m1 A B = m0 * (O0 + A * (1 + A0) + B * B0) + m1 * (O1 + A * A1 + B * (1 + B1)))
    (hc : ∀ m0 m1 h : ℝ, 0 ≤ h → m0 ≤ h → m1 ≤ h → m0 * t + m1 * b ≤ h →
      m0 * (z + x * t) + m1 * (x + x * b) ≤ h → m0 * (x + x * t) + m1 * (z + x * b) ≤ h →
      m0 * (x + z * t) + m1 * (x + z * b) ≤ h →
      I m0 m1 0 0 ≤ h ∧ I m0 m1 1 0 ≤ h ∧ I m0 m1 0 1 ≤ h ∧ I m0 m1 (t + D) (b + S) ≤ h ∧
      I m0 m1 (z + x * (t + D)) (x + x * (b + S)) ≤ h ∧ I m0 m1 (x + x * (t + D)) (z + x * (b + S)) ≤ h ∧
      I m0 m1 (x + z * (t + D)) (x + z * (b + S)) ≤ h) :
    ∃ p : Pt, Fit p ∧ p.x = x ∧ p.z = z ∧ p.g = g ∧ p.t = t ∧ p.b = b ∧
      p.mu = |A0| + |A1| + |B0| + |B1| + |S| + |D| + |O0| + |O1| := by
  obtain ⟨m, hm⟩ : ∃ m, m = |A0| + |A1| + |B0| + |B1| + |S| + |D| + |O0| + |O1| := ⟨_, rfl⟩
  have a1 := abs_nonneg A0
  have a2 := abs_nonneg A1
  have a3 := abs_nonneg B0
  have a4 := abs_nonneg B1
  have a5 := abs_nonneg S
  have a6 := abs_nonneg D
  have a7 := abs_nonneg O0
  have a8 := abs_nonneg O1
  have hm0 : 0 < m := by
    refine lt_of_le_of_ne (by rw [hm]; positivity) fun h => hne ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine abs_eq_zero.1 ?_ <;> linarith only [hm, a1, a2, a3, a4, a5, a6, a7, a8, h]
  have hs : ∀ y : ℝ, ∃ y', y = m * y' := fun y => ⟨y / m, by field_simp⟩
  have hab : ∀ y : ℝ, |m * y| = m * |y| := fun y => by rw [abs_mul, abs_of_pos hm0]
  obtain ⟨a0, rfl⟩ := hs A0
  obtain ⟨a1, rfl⟩ := hs A1
  obtain ⟨b0, rfl⟩ := hs B0
  obtain ⟨b1, rfl⟩ := hs B1
  obtain ⟨s, rfl⟩ := hs S
  obtain ⟨d, rfl⟩ := hs D
  obtain ⟨o0, rfl⟩ := hs O0
  obtain ⟨o1, rfl⟩ := hs O1
  refine ⟨![x, z, g, t, b, m, a0, a1, b0, b1, s, d, o0, o1], ?_, rfl, rfl, rfl, rfl, rfl, hm⟩
  refine ⟨hm0, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hab] at hm
    refine mul_left_cancel₀ hm0.ne' ?_
    change m * (|a0| + |a1| + |b0| + |b1| + |s| + |d| + |o0| + |o1|) = m * 1
    linarith only [hm]
  · refine (mul_eq_zero.1 (?_ : m * _ = 0)).resolve_left hm0.ne'
    simp only [Pt.G00, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0,
      Pt.t, Pt.b, Pt.g, Pt.mu, Pt.a0, Pt.a1, Pt.s, Pt.d, Matrix.cons_val]
    simp only [sq] at h00
    linear_combination h00
  · refine (mul_eq_zero.1 (?_ : m * _ = 0)).resolve_left hm0.ne'
    simp only [Pt.G01, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u0, Pt.u1,
      Pt.t, Pt.b, Pt.g, Pt.mu, Pt.a0, Pt.a1, Pt.b0, Pt.b1, Pt.s, Pt.d, Matrix.cons_val]
    simp only [sq] at h01
    linear_combination h01
  · refine (mul_eq_zero.1 (?_ : m * _ = 0)).resolve_left hm0.ne'
    simp only [Pt.G11, Pt.K00, Pt.K01, Pt.K11, Pt.Q, Pt.q, Pt.U0, Pt.U1, Pt.u1,
      Pt.t, Pt.b, Pt.g, Pt.mu, Pt.b0, Pt.b1, Pt.s, Pt.d, Matrix.cons_val]
    simp only [sq] at h11
    linear_combination h11
  · intro m0 m1 h h0 h1 h2 h3 h4 h5 h6
    have h7 := hc m0 m1 h h0 h1 h2 h3 h4 h5 h6
    simp only [hI] at h7
    exact h7

/-! ## Solids with a three-fold axis -/

/-- The apex `0`, its neighbors `p₀, p₁, p₂`, and the three vertices `x pᵢ + x pⱼ + z pₖ`. -/
def capSolid (x z : ℝ) (p₀ p₁ p₂ : ℝ³) : Fin 7 → ℝ³ :=
  ![0, p₀, p₁, p₂, z • p₀ + x • p₁ + x • p₂, x • p₀ + z • p₁ + x • p₂, x • p₀ + x • p₁ + z • p₂]

/-- Two rotations with the same shadows of three independent vectors are equal. -/
theorem eq_of_sh_eq {g : ℝ} (hg : -(1 / 10) ≤ g) (hg0 : g ≤ 0) {p₀ p₁ p₂ : ℝ³} (h0 : ⟪p₀, p₀⟫ = 1) (h1 : ⟪p₁, p₁⟫ = 1)
    (h2 : ⟪p₂, p₂⟫ = 1) (h01 : ⟪p₀, p₁⟫ = g) (h02 : ⟪p₀, p₂⟫ = g) (h12 : ⟪p₁, p₂⟫ = g) {R R' : M₃} (hR : R ∈ SO3)
    (hR' : R' ∈ SO3) (e0 : sh R p₀ = sh R' p₀) (e1 : sh R p₁ = sh R' p₁) (e2 : sh R p₂ = sh R' p₂) : R = R' := by
  let N : M₃ := !![p₀ 0, p₁ 0, p₂ 0; p₀ 1, p₁ 1, p₂ 1; p₀ 2, p₁ 2, p₂ 2]
  have hN : N.det ≠ 0 := by
    have h : N.det * N.det = 1 - 3 * g ^ 2 + 2 * g ^ 3 := by
      have h3 : Nᵀ * N = !![1, g, g; g, 1, g; g, g, 1] := by
        rw [inner3] at h0 h1 h2 h01 h02 h12
        ext i j
        fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
      calc N.det * N.det = (Nᵀ * N).det := by rw [Matrix.det_mul, Matrix.det_transpose]
        _ = _ := by rw [h3, Matrix.det_fin_three]; simp; ring
    intro h3
    rw [h3] at h
    nlinarith only [hg, h, mul_nonneg (neg_nonneg.2 hg0) (by linarith only [hg] : 0 ≤ g + 1 / 10), sq_nonneg g]
  have row : ∀ i : Fin 2, ∀ j, R (Fin.castSucc i) j = R' (Fin.castSucc i) j := by
    intro i
    have h3 : (fun j => R (Fin.castSucc i) j - R' (Fin.castSucc i) j) ᵥ* N = 0 := by
      have f0 := congrFun (congrArg WithLp.ofLp e0) i
      have f1 := congrFun (congrArg WithLp.ofLp e1) i
      have f2 := congrFun (congrArg WithLp.ofLp e2) i
      simp only [sh_eq] at f0 f1 f2
      ext j
      fin_cases i <;> fin_cases j <;> simp [N, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at f0 f1 f2 ⊢ <;> linarith
    have h4 := Matrix.eq_zero_of_vecMul_eq_zero hN h3
    intro j
    exact sub_eq_zero.1 (congrFun h4 j)
  have r0 : ∀ j, R 0 j = R' 0 j := row 0
  have r1 : ∀ j, R 1 j = R' 1 j := row 1
  obtain ⟨u0, u1, u2⟩ := RobustExist.row_two hR
  obtain ⟨w0, w1, w2⟩ := RobustExist.row_two hR'
  simp only [r0, r1] at u0 u1 u2
  ext i j
  fin_cases i
  · exact r0 j
  · exact r1 j
  · fin_cases j
    · exact u0.trans w0.symm
    · exact u1.trans w1.symm
    · exact u2.trans w2.symm

/-- The products of the three edges: length `1`, and `g` for any two of them. -/
structure Edges (g : ℝ) (p₀ p₁ p₂ : ℝ³) : Prop where
  h0 : ⟪p₀, p₀⟫ = 1
  h1 : ⟪p₁, p₁⟫ = 1
  h2 : ⟪p₂, p₂⟫ = 1
  h01 : ⟪p₀, p₁⟫ = g
  h02 : ⟪p₀, p₂⟫ = g
  h12 : ⟪p₁, p₂⟫ = g

theorem norm_eq_one {p : ℝ³} (h : ⟪p, p⟫ = 1) : ‖p‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg p]

namespace Edges
variable {g : ℝ} {p₀ p₁ p₂ : ℝ³} (e : Edges g p₀ p₁ p₂)
include e

theorem inner_U (t b : ℝ) : ⟪p₂ - t • p₀ - b • p₁, p₂ - t • p₀ - b • p₁⟫ = sq g t b := by
  have h10 : ⟪p₁, p₀⟫ = g := by rw [real_inner_comm]; exact e.h01
  have h20 : ⟪p₂, p₀⟫ = g := by rw [real_inner_comm]; exact e.h02
  have h21 : ⟪p₂, p₁⟫ = g := by rw [real_inner_comm]; exact e.h12
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, e.h0, e.h1, e.h2, e.h01, e.h02,
    e.h12, h10, h20, h21, sq]
  ring

theorem inner_U0 (t b : ℝ) : ⟪p₀, p₂ - t • p₀ - b • p₁⟫ = g - t - b * g := by
  simp only [inner_sub_right, real_inner_smul_right, e.h0, e.h01, e.h02]; ring

theorem inner_U1 (t b : ℝ) : ⟪p₁, p₂ - t • p₀ - b • p₁⟫ = g - t * g - b := by
  have h10 : ⟪p₁, p₀⟫ = g := by rw [real_inner_comm]; exact e.h01
  simp only [inner_sub_right, real_inner_smul_right, e.h1, h10, e.h12]; ring

/-- The inner products of the shadows of `p₀` and `p₁`. -/
theorem gram {R : M₃} (hR : R ∈ SO3) {t b : ℝ} (hU : sh R (p₂ - t • p₀ - b • p₁) = 0) :
    sq g t b * ⟪sh R p₀, sh R p₀⟫ = sq g t b - (g - t - b * g) ^ 2 ∧
    sq g t b * ⟪sh R p₀, sh R p₁⟫ = g * sq g t b - (g - t - b * g) * (g - t * g - b) ∧
    sq g t b * ⟪sh R p₁, sh R p₁⟫ = sq g t b - (g - t * g - b) ^ 2 := by
  have o00 := inner_sh hR hU p₀ p₀
  have o01 := inner_sh hR hU p₀ p₁
  have o11 := inner_sh hR hU p₁ p₁
  rw [e.inner_U, e.inner_U0, e.h0] at o00
  rw [e.inner_U, e.inner_U0, e.inner_U1, e.h01] at o01
  rw [e.inner_U, e.inner_U1, e.h1] at o11
  exact ⟨by linear_combination o00, by linear_combination o01, by linear_combination o11⟩

end Edges

theorem sq_bounds {g t b : ℝ} (hg : -(1 / 10) ≤ g) (hg0 : g ≤ 0) (ht : |t| ≤ 11 / 10) (hb : |b| ≤ 1 / 10) :
    0 < sq g t b ∧ sq g t b ≤ 5 / 2 := by
  have ht' := abs_le.1 ht
  have hb' := abs_le.1 hb
  have t2 : t ^ 2 ≤ 121 / 100 := by nlinarith only [ht']
  have b2 : b ^ 2 ≤ 1 / 100 := by nlinarith only [hb']
  have hg2 : |g| ≤ 1 / 10 := abs_le.2 ⟨by linarith only [hg], by linarith only [hg0]⟩
  have m1 := abs_le.1 ((abs_mul t g).le.trans (mul_le_mul ht hg2 (abs_nonneg _) (by norm_num)))
  have m2 := abs_le.1 ((abs_mul b g).le.trans (mul_le_mul hb hg2 (abs_nonneg _) (by norm_num)))
  have m3 : |t * b * g| ≤ 11 / 10 * (1 / 10) * (1 / 10) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ht hb (abs_nonneg _) (by norm_num)) hg2 (abs_nonneg _) (by norm_num)
  have m3 := abs_le.1 m3
  have := sq_nonneg t
  have := sq_nonneg b
  unfold sq
  constructor <;> linarith

/-- The shadows of `p₀` and `p₁` are a basis of the plane, with a bound for the determinant. -/
theorem half_le_abs_det {g t b : ℝ} (hg : -(1 / 10) ≤ g) (hg0 : g ≤ 0) (hsq : 0 < sq g t b) (hsq' : sq g t b ≤ 5 / 2)
    {E F : ℝ²} (o00 : sq g t b * ⟪E, E⟫ = sq g t b - (g - t - b * g) ^ 2)
    (o01 : sq g t b * ⟪E, F⟫ = g * sq g t b - (g - t - b * g) * (g - t * g - b))
    (o11 : sq g t b * ⟪F, F⟫ = sq g t b - (g - t * g - b) ^ 2) : 1 / 2 ≤ |E 0 * F 1 - E 1 * F 0| := by
  obtain ⟨D, hD⟩ : ∃ D, D = E 0 * F 1 - E 1 * F 0 := ⟨_, rfl⟩
  have hD2 : D ^ 2 * sq g t b = 1 - 3 * g ^ 2 + 2 * g ^ 3 := by
    refine mul_left_cancel₀ hsq.ne' ?_
    have h3 : D ^ 2 = ⟪E, E⟫ * ⟪F, F⟫ - ⟪E, F⟫ ^ 2 := by rw [hD]; simp only [inner2]; ring
    rw [h3]
    have h4 : sq g t b * ((⟪E, E⟫ * ⟪F, F⟫ - ⟪E, F⟫ ^ 2) * sq g t b)
      = (sq g t b * ⟪E, E⟫) * (sq g t b * ⟪F, F⟫) - (sq g t b * ⟪E, F⟫) ^ 2 := by ring
    rw [h4, o00, o11, o01]
    unfold sq
    ring
  rw [← hD]
  by_contra hcon
  have h3 : D ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith only [hcon, abs_nonneg D]
  have h4 : D ^ 2 * sq g t b ≤ 1 / 4 * (5 / 2) := mul_le_mul h3 hsq' hsq.le (by norm_num)
  have h5 : g ^ 2 ≤ 1 / 100 := by nlinarith only [hg, hg0, hsq', hD2, h3]
  have h6 : -(1 / 100) ≤ g ^ 3 := by nlinarith only [hg, hD2, h4, h5, sq_nonneg g]
  linarith only [hD2, h4, h5, h6]

/-- The shadow of a unit vector lies in the unit disk. -/
theorem abs_sh_le_one {R : M₃} (hR : R ∈ SO3) {p : ℝ³} (hp : ⟪p, p⟫ = 1) (i : Fin 2) : |sh R p i| ≤ 1 := by
  have h1 : ⟪R.toEuclideanLin p, R.toEuclideanLin p⟫ = ⟪p, p⟫ := by
    rw [← inner_transpose, ← MinimalityExtra.tel_mul, transpose_mul_self_of_mem hR]; simp
  rw [hp, inner3] at h1
  refine abs_le_of_sq_le_sq (b := 1) ?_ (by norm_num)
  have := mul_self_nonneg (R.toEuclideanLin p 0)
  have := mul_self_nonneg (R.toEuclideanLin p 1)
  have := mul_self_nonneg (R.toEuclideanLin p 2)
  fin_cases i
  · change (R.toEuclideanLin p 0) ^ 2 ≤ 1 ^ 2; linarith
  · change (R.toEuclideanLin p 1) ^ 2 ≤ 1 ^ 2; linarith

/-- Solving for the change of the view. -/
theorem exists_change {A0 A1 B0 B1 α β δ : ℝ} (hδ : δ ≤ 1 / 1000) (hA0 : |A0| ≤ 12 * δ) (hA1 : |A1| ≤ 12 * δ)
    (hB0 : |B0| ≤ 12 * δ) (hB1 : |B1| ≤ 12 * δ) (hα : |α| ≤ 36 * δ) (hβ : |β| ≤ 36 * δ) :
    ∃ D S : ℝ, α = D * (1 + A0) + S * B0 ∧ β = D * A1 + S * (1 + B1) ∧ |D| ≤ 100 * δ ∧ |S| ≤ 100 * δ := by
  have hδ0 : 0 ≤ δ := by linarith [abs_nonneg A0]
  have bA0 := abs_le.1 hA0
  have bB1 := abs_le.1 hB1
  obtain ⟨Δ, hΔ⟩ : ∃ d, d = (1 + A0) * (1 + B1) - A1 * B0 := ⟨_, rfl⟩
  have hΔ0 : 3 / 4 ≤ Δ := by
    have h3 : 9 / 10 * (9 / 10) ≤ (1 + A0) * (1 + B1) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have h4 : |A1 * B0| ≤ 1 / 10 * (1 / 10) := by
      rw [abs_mul]
      exact mul_le_mul (by linarith) (by linarith) (abs_nonneg _) (by norm_num)
    have h4 := abs_le.1 h4
    rw [hΔ]; linarith
  have hΔp : 0 < Δ := by linarith
  have quot : ∀ a c u w : ℝ, |a| ≤ 36 * δ → |c| ≤ 36 * δ → |u| ≤ 11 / 10 → |w| ≤ 1 / 10 →
      |(a * u - c * w) / Δ| ≤ 100 * δ := by
    intro a c u w ha hc hu hw
    rw [abs_div, abs_of_pos hΔp, div_le_iff₀ hΔp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h3 := mul_le_mul ha hu (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul hc hw (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hΔ0 hδ0
    linarith only [hδ0, h3, h4, h5]
  refine ⟨(α * (1 + B1) - β * B0) / Δ, (β * (1 + A0) - α * A1) / Δ, ?_, ?_,
    quot _ _ _ _ hα hβ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith),
    quot _ _ _ _ hβ hα (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔp.ne', hΔ]; ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔp.ne', hΔ]; ring

theorem norm_capSolid_le {x z : ℝ} (hx0 : 0 < x) (hx : x < 1) (hz0 : 0 < z) (hz : z < 1) {p₀ p₁ p₂ : ℝ³}
    (n0 : ‖p₀‖ = 1) (n1 : ‖p₁‖ = 1) (n2 : ‖p₂‖ = 1) (i : Fin 7) : ‖capSolid x z p₀ p₁ p₂ i‖ ≤ 3 := by
  have key : ∀ a b c : ℝ, 0 < a → a < 1 → 0 < b → b < 1 → 0 < c → c < 1 → ‖a • p₀ + b • p₁ + c • p₂‖ ≤ 3 := by
    intro a b c ha ha' hb hb' hc hc'
    refine norm_add₃_le.trans ?_
    rw [norm_smul, norm_smul, norm_smul, n0, n1, n2, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
    linarith
  fin_cases i
  · simp [capSolid]
  · change ‖p₀‖ ≤ 3; rw [n0]; norm_num
  · change ‖p₁‖ ≤ 3; rw [n1]; norm_num
  · change ‖p₂‖ ≤ 3; rw [n2]; norm_num
  · exact key _ _ _ hz0 hz hx0 hx hx0 hx
  · exact key _ _ _ hx0 hx hz0 hz hx0 hx
  · exact key _ _ _ hx0 hx hx0 hx hz0 hz

theorem norm_le_of_coord {y : ℝ²} {η : ℝ} (h : ∀ i, |y i| ≤ η) : ‖y‖ ≤ 2 * η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (h 0)
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq (b := 2 * η) ?_ (by positivity))
  rw [← real_inner_self_eq_norm_sq, inner2]
  have h4 := sq_le_sq' (abs_le.1 (h 0)).1 (abs_le.1 (h 0)).2
  have h5 := sq_le_sq' (abs_le.1 (h 1)).1 (abs_le.1 (h 1)).2
  have := sq_nonneg η
  linarith

/-- The half-planes of `Fit.cont`. -/
theorem rows_of_shadow {x z t b A0 A1 B0 B1 S D O0 O1 : ℝ} {p₀ p₁ p₂ : ℝ³} {Ri Ro : M₃} {o E F : ℝ²}
    (hD : E 0 * F 1 - E 1 * F 0 ≠ 0) (hE : sh Ro p₀ = E) (hF : sh Ro p₁ = F) (eP : sh Ro p₂ = t • E + b • F)
    (eA : sh Ri p₀ = (1 + A0) • E + A1 • F) (eB : sh Ri p₁ = B0 • E + (1 + B1) • F)
    (eP' : sh Ri p₂ = (t + D) • sh Ri p₀ + (b + S) • sh Ri p₁) (eO : o = O0 • E + O1 • F)
    (hfit : ∀ i, o + sh Ri (capSolid x z p₀ p₁ p₂ i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (capSolid x z p₀ p₁ p₂ j))) {I : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hI : ∀ m0 m1 A B, I m0 m1 A B = m0 * (O0 + A * (1 + A0) + B * B0) + m1 * (O1 + A * A1 + B * (1 + B1))) :
    ∀ m0 m1 h : ℝ, 0 ≤ h → m0 ≤ h → m1 ≤ h → m0 * t + m1 * b ≤ h →
      m0 * (z + x * t) + m1 * (x + x * b) ≤ h → m0 * (x + x * t) + m1 * (z + x * b) ≤ h →
      m0 * (x + z * t) + m1 * (x + z * b) ≤ h →
      I m0 m1 0 0 ≤ h ∧ I m0 m1 1 0 ≤ h ∧ I m0 m1 0 1 ≤ h ∧ I m0 m1 (t + D) (b + S) ≤ h ∧
      I m0 m1 (z + x * (t + D)) (x + x * (b + S)) ≤ h ∧ I m0 m1 (x + x * (t + D)) (z + x * (b + S)) ≤ h ∧
      I m0 m1 (x + z * (t + D)) (x + z * (b + S)) ≤ h := by
  intro m0 m1 h k0 k1 k2 k3 k4 k5 k6
  have hcX : ∀ a b : ℝ, cX E F (a • E + b • F) = a := fun a b => by
    rw [cX_add, cX_smul, cX_smul, cX_left hD, cX_right]; ring
  have hcY : ∀ a b : ℝ, cY E F (a • E + b • F) = b := fun a b => by
    rw [cY_add, cY_smul, cY_smul, cY_left, cY_right hD]; ring
  have outer : ∀ (v : ℝ³) (a a' : ℝ), sh Ro v = a • E + a' • F → m0 * a + m1 * a' ≤ h →
      m0 * cX E F (sh Ro v) + m1 * cY E F (sh Ro v) ≤ h := by
    intro v a a' hv hh
    rw [hv, hcX, hcY]; exact hh
  have hout : ∀ i, m0 * cX E F (o + sh Ri (capSolid x z p₀ p₁ p₂ i))
      + m1 * cY E F (o + sh Ri (capSolid x z p₀ p₁ p₂ i)) ≤ h := by
    intro i
    refine convexHull_min (t := {y | m0 * cX E F y + m1 * cY E F y ≤ h}) ?_ (convex_halfSpace_le
      (f := fun y => m0 * cX E F y + m1 * cY E F y)
      ⟨fun y w => by rw [cX_add, cY_add]; ring, fun a y => by rw [cX_smul, cY_smul, smul_eq_mul]; ring⟩ h) (hfit i)
    rintro _ ⟨j, rfl⟩
    have low : ∀ a a' c : ℝ, sh Ro (a • p₀ + a' • p₁ + c • p₂) = (a + c * t) • E + (a' + c * b) • F := by
      intro a a' c
      rw [sh_add_right, sh_add_right, sh_smul_right, sh_smul_right, sh_smul_right, eP, hE, hF]; module
    fin_cases j
    · exact outer 0 0 0 (by rw [sh_zero_right]; module) (by linarith)
    · exact outer p₀ 1 0 (by rw [hE]; module) (by linarith)
    · exact outer p₁ 0 1 (by rw [hF]; module) (by linarith)
    · exact outer p₂ _ _ eP k3
    · exact outer _ _ _ (low z x x) k4
    · exact outer _ _ _ (low x z x) k5
    · exact outer _ _ _ (low x x z) k6
  have key : ∀ (v : ℝ³) (A B : ℝ), sh Ri v = A • sh Ri p₀ + B • sh Ri p₁ →
      m0 * cX E F (o + sh Ri v) + m1 * cY E F (o + sh Ri v) ≤ h → I m0 m1 A B ≤ h := by
    intro v A B hv hh
    have : o + sh Ri v = (O0 + A * (1 + A0) + B * B0) • E + (O1 + A * A1 + B * (1 + B1)) • F := by
      rw [hv, eA, eB, eO]; module
    rw [this, hcX, hcY] at hh
    rw [hI]; exact hh
  have low : ∀ a a' c : ℝ, sh Ri (a • p₀ + a' • p₁ + c • p₂)
      = (a + c * (t + D)) • sh Ri p₀ + (a' + c * (b + S)) • sh Ri p₁ := by
    intro a a' c
    rw [sh_add_right, sh_add_right, sh_smul_right, sh_smul_right, sh_smul_right, eP']; module
  exact ⟨key 0 _ _ (by rw [sh_zero_right]; module) (hout 0), key p₀ _ _ (by module) (hout 1),
    key p₁ _ _ (by module) (hout 2), key p₂ _ _ eP' (hout 3), key _ _ _ (low z x x) (hout 4),
    key _ _ _ (low x z x) (hout 5), key _ _ _ (low x x z) (hout 6)⟩

/-- A fit that is not trivial gives a point of the parameter space. -/
theorem exists_fit_of_shadow {x z g t b δ : ℝ} (hδ : δ ≤ 1 / 1000) (hx0 : 0 < x) (hx : x < 1) (hz0 : 0 < z) (hz : z < 1)
    (hg : -(1 / 10) ≤ g) (hg0 : g ≤ 0) (ht : |t| ≤ 11 / 10) (hb : |b| ≤ 1 / 10)
    {p₀ p₁ p₂ : ℝ³} (e : Edges g p₀ p₁ p₂) {Ri Ro : M₃} (hRi : Ri ∈ SO3) (hRo : Ro ∈ SO3)
    (hU : sh Ro (p₂ - t • p₀ - b • p₁) = 0) (hd : ∀ i j, |(Ri - Ro) i j| < δ) {o : ℝ²}
    (hfit : ∀ i, o + sh Ri (capSolid x z p₀ p₁ p₂ i) ∈
      convexHull ℝ (Set.range fun j => sh Ro (capSolid x z p₀ p₁ p₂ j))) (hne : ¬ (Ri = Ro ∧ o = 0)) :
    ∃ p : Pt, Fit p ∧ p.x = x ∧ p.z = z ∧ p.g = g ∧ p.t = t ∧ p.b = b ∧ p.mu ≤ 1000 * δ := by
  have hδ0 : 0 < δ := (abs_nonneg _).trans_lt (hd 0 0)
  have n0 := norm_eq_one e.h0
  have n1 := norm_eq_one e.h1
  have n2 := norm_eq_one e.h2
  obtain ⟨o00, o01, o11⟩ := e.gram hRo hU
  have hE1 := abs_sh_le_one hRo e.h0
  have hF1 := abs_sh_le_one hRo e.h1
  obtain ⟨E, hE⟩ : ∃ E, sh Ro p₀ = E := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, sh Ro p₁ = F := ⟨_, rfl⟩
  rw [hE] at o00 o01 hE1
  rw [hF] at o01 o11 hF1
  obtain ⟨s0, s1⟩ := sq_bounds hg hg0 ht hb
  have hD := half_le_abs_det hg hg0 s0 s1 o00 o01 o11
  have hDne : E 0 * F 1 - E 1 * F 0 ≠ 0 := by
    intro h; rw [h, abs_zero] at hD; norm_num at hD
  -- the motion
  have hmove : ∀ v : ℝ³, ∀ i, |(sh Ri v - sh Ro v) i| ≤ 3 * δ * ‖v‖ := by
    intro v i; rw [← sh_sub]; exact abs_sh_le hd v i
  obtain ⟨A0, A1, eA, bA0, bA1⟩ : ∃ A0 A1, sh Ri p₀ = (1 + A0) • E + A1 • F ∧ |A0| ≤ 12 * δ ∧ |A1| ≤ 12 * δ := by
    have h1 := eq_coord hDne (sh Ri p₀ - sh Ro p₀)
    have h2 := abs_coord_le hD hE1 hF1 (hmove p₀)
    rw [n0] at h2
    rw [sub_eq_iff_eq_add] at h1
    refine ⟨cX E F (sh Ri p₀ - sh Ro p₀), cY E F (sh Ri p₀ - sh Ro p₀), h1.trans ?_, by linarith only [h2.1], by linarith only [h2.2]⟩
    nth_rw 3 [hE]
    module
  obtain ⟨B0, B1, eB, bB0, bB1⟩ : ∃ B0 B1, sh Ri p₁ = B0 • E + (1 + B1) • F ∧ |B0| ≤ 12 * δ ∧ |B1| ≤ 12 * δ := by
    have h1 := eq_coord hDne (sh Ri p₁ - sh Ro p₁)
    have h2 := abs_coord_le hD hE1 hF1 (hmove p₁)
    rw [n1] at h2
    rw [sub_eq_iff_eq_add] at h1
    refine ⟨cX E F (sh Ri p₁ - sh Ro p₁), cY E F (sh Ri p₁ - sh Ro p₁), h1.trans ?_, by linarith only [h2.1], by linarith only [h2.2]⟩
    nth_rw 3 [hF]
    module
  obtain ⟨α, β, eC, bα, bβ⟩ : ∃ α β, sh Ri (p₂ - t • p₀ - b • p₁) = α • E + β • F ∧ |α| ≤ 36 * δ ∧ |β| ≤ 36 * δ := by
    have nU : ‖p₂ - t • p₀ - b • p₁‖ ≤ 3 := by
      have h3 := norm_sub_le (p₂ - t • p₀) (b • p₁)
      have h4 := norm_sub_le p₂ (t • p₀)
      rw [norm_smul, n1, Real.norm_eq_abs] at h3
      rw [norm_smul, n0, n2, Real.norm_eq_abs] at h4
      linarith only [hδ, ht, hb, hδ0, h3, h4]
    have h2 := abs_coord_le hD hE1 hF1 (y := sh Ri (p₂ - t • p₀ - b • p₁)) (η := 9 * δ) (by
      intro i
      have h5 := hmove (p₂ - t • p₀ - b • p₁) i
      rw [hU, sub_zero] at h5
      have := mul_le_mul_of_nonneg_left nU (by positivity : 0 ≤ 3 * δ)
      linarith only [h5, this])
    exact ⟨_, _, eq_coord hDne _, by linarith only [h2.1], by linarith only [h2.2]⟩
  obtain ⟨D, S, eα, eβ, bD, bS⟩ := exists_change hδ bA0 bA1 bB0 bB1 bα bβ
  -- the second pose looks along `p₂ - (t + D) p₀ - (b + S) p₁`
  have hU' : sh Ri (p₂ - (t + D) • p₀ - (b + S) • p₁) = 0 := by
    have h3 : p₂ - (t + D) • p₀ - (b + S) • p₁ = (p₂ - t • p₀ - b • p₁) - D • p₀ - S • p₁ := by module
    rw [h3, sh_sub_right, sh_sub_right, sh_smul_right, sh_smul_right, eC, eA, eB, eα, eβ]
    module
  obtain ⟨i00, i01, i11⟩ := e.gram hRi hU'
  rw [eA] at i00
  rw [eA, eB] at i01
  rw [eB] at i11
  have hFE : ⟪F, E⟫ = ⟪E, F⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hFE] at i00 i01 i11
  -- the offset
  have bo : ‖o‖ ≤ 2 * (9 * δ) := by
    refine norm_offset_le (fun i => norm_le_of_coord fun j => (hmove _ j).trans ?_) hfit
    have := mul_le_mul_of_nonneg_left (norm_capSolid_le hx0 hx hz0 hz n0 n1 n2 i) (by positivity : 0 ≤ 3 * δ)
    linarith only [this]
  obtain ⟨O0, O1, eO, bO0, bO1⟩ : ∃ O0 O1, o = O0 • E + O1 • F ∧ |O0| ≤ 72 * δ ∧ |O1| ≤ 72 * δ := by
    have h2 := abs_coord_le hD hE1 hF1 (y := o) (η := 18 * δ) fun i =>
      (PiLp.norm_apply_le o i).trans (bo.trans (by linarith only []))
    exact ⟨_, _, eq_coord hDne _, by linarith only [h2.1], by linarith only [h2.2]⟩
  have eP : sh Ro p₂ = t • E + b • F := by
    rw [sh_sub_right, sh_sub_right, sh_smul_right, sh_smul_right, hE, hF, sub_sub, sub_eq_zero] at hU
    exact hU
  have eP' : sh Ri p₂ = (t + D) • sh Ri p₀ + (b + S) • sh Ri p₁ := by
    rw [sh_sub_right, sh_sub_right, sh_smul_right, sh_smul_right, sub_sub, sub_eq_zero] at hU'
    exact hU'
  have hrows := rows_of_shadow hDne hE hF eP eA eB eP' eO hfit (I := fun m0 m1 A B =>
    m0 * (O0 + A * (1 + A0) + B * B0) + m1 * (O1 + A * A1 + B * (1 + B1))) (fun _ _ _ _ => rfl)
  have hne' : ¬ (A0 = 0 ∧ A1 = 0 ∧ B0 = 0 ∧ B1 = 0 ∧ S = 0 ∧ D = 0 ∧ O0 = 0 ∧ O1 = 0) := by
    rintro ⟨a0, a1, b0, b1, s0, d0, o0, o1⟩
    refine hne ⟨?_, by rw [eO, o0, o1]; module⟩
    have f0 : sh Ri p₀ = sh Ro p₀ := by rw [eA, a0, a1, hE]; module
    have f1 : sh Ri p₁ = sh Ro p₁ := by rw [eB, b0, b1, hF]; module
    refine eq_of_sh_eq hg hg0 e.h0 e.h1 e.h2 e.h01 e.h02 e.h12 hRi hRo f0 f1 ?_
    rw [eP', eP, f0, f1, hE, hF, s0, d0, add_zero, add_zero]
  obtain ⟨p, hp, px, pz, pg, pt, pb, pm⟩ := exists_fit (x := x) (z := z) (g := g) (t := t) (b := b) hne'
    (by linear_combination (-sq g t b) * i00 + sq g (t + D) (b + S) * ((1 + A0) ^ 2 * o00 + 2 * (1 + A0) * A1 * o01
          + A1 ^ 2 * o11))
    (by linear_combination (-sq g t b) * i01 + sq g (t + D) (b + S) * ((1 + A0) * B0 * o00
          + ((1 + A0) * (1 + B1) + A1 * B0) * o01 + A1 * (1 + B1) * o11))
    (by linear_combination (-sq g t b) * i11 + sq g (t + D) (b + S) * (B0 ^ 2 * o00 + 2 * B0 * (1 + B1) * o01
          + (1 + B1) ^ 2 * o11))
    (fun _ _ _ _ => rfl) hrows
  exact ⟨p, hp, px, pz, pg, pt, pb, by rw [pm]; linarith only [hδ0, bA0, bA1, bB0, bB1, bD, bS, bO0, bO1]⟩

/-- **The arc cap.** Take a solid `capSolid x₀ z₀` with a right angle at the apex, with the inequalities below for its shape
(they hold for the SeptopertM18). Then there is a `δ > 0` with the following property. Let `x`, `z` be within `δ` of `x₀`,
`z₀`, and let the angles at the apex be at least right angles and close to it. If a shadow of `capSolid x z` fits into its shadow along
`p₂ - t p₀ - b p₁`, even with contact, where `|b| < δ` and `-δ < t < z₀ / x₀ + δ`, and the two rotations differ by less than `δ` in
each entry, then the two rotations are equal and the offset is zero. -/
theorem arc_cap {x₀ z₀ : ℝ} (hx : 1 / 2 < x₀) (hx1 : x₀ < 1) (hz : 0 < z₀) (hzx : z₀ < x₀ ^ 2)
    (hk : x₀ * (1 - x₀) < z₀ * (x₀ + z₀)) (hS : z₀ ^ 3 < (x₀ ^ 2 + z₀ ^ 2) * (1 - x₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z g t b : ℝ, |x - x₀| < δ → |z - z₀| < δ → -δ < g → g ≤ 0 → -δ < t → t < z₀ / x₀ + δ →
      |b| < δ → ∀ p₀ p₁ p₂ : ℝ³, Edges g p₀ p₁ p₂ → ∀ Ri ∈ SO3, ∀ Ro ∈ SO3, sh Ro (p₂ - t • p₀ - b • p₁) = 0 → (∀ i j, |(Ri - Ro) i j| < δ) →
      ∀ o, (∀ i, o + sh Ri (capSolid x z p₀ p₁ p₂ i) ∈
        convexHull ℝ (Set.range fun j => sh Ro (capSolid x z p₀ p₁ p₂ j))) → Ri = Ro ∧ o = 0 := by
  by_contra hcon
  have hx0 : 0 < x₀ := by linarith
  have hz1 : z₀ < x₀ := by nlinarith only [hx, hx1, hzx]
  have hq : z₀ / x₀ < 1 := (div_lt_one hx0).2 hz1
  obtain ⟨c, hc, hc1, hc2, hc3⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 1000 ∧ c ≤ z₀ ∧ c ≤ 1 - x₀ :=
    ⟨min (1 / 1000) (min z₀ (1 - x₀)), lt_min (by norm_num) (lt_min hz (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have key : ∀ k : ℕ, ∃ p : Pt, Fit p ∧ p.g ≤ 0 ∧ |p.x - x₀| ≤ c / (k + 1) ∧ |p.z - z₀| ≤ c / (k + 1) ∧
      |p.g| ≤ c / (k + 1) ∧ |p.b| ≤ c / (k + 1) ∧ |p.mu| ≤ 1000 * (c / (k + 1)) ∧
      -(c / (k + 1)) ≤ p.t ∧ p.t ≤ z₀ / x₀ + c / (k + 1) := by
    intro k
    have hδ : 0 < c / ((k : ℝ) + 1) := by positivity
    have hδc : c / ((k : ℝ) + 1) ≤ c := div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    by_contra hk'
    refine hcon ⟨c / (k + 1), hδ, ?_⟩
    intro x z g t b ex ez eg eg0 et et1 eb p₀ p₁ p₂ e Ri hRi Ro hRo hU hd o hfit
    by_contra hne
    have ex' := abs_lt.1 ex
    have ez' := abs_lt.1 ez
    obtain ⟨p, hp, px, pz, pg, pt, pb, pm⟩ := exists_fit_of_shadow (hδc.trans hc1) (by linarith only [hx, hc, hc1, hδc, ex'])
      (by linarith only [hc3, hδc, ex'])
      (by linarith only [hc2, hδc, ez']) (by linarith only [hz1, hc3, hδc, ez'])
        (by linarith only [hc, hc1, hδc, eg]) eg0 (abs_le.2 ⟨by linarith only [hc, hc1, hδc, et],
        by linarith only [hq, hc, hc1, hδc, et1]⟩) (by linarith only [hc, hc1, hδc, eb]) e hRi
      hRo hU hd hfit hne
    refine hk' ⟨p, hp, by rw [pg]; exact eg0, by rw [px]; exact ex.le, by rw [pz]; exact ez.le, ?_, by rw [pb]; exact eb.le,
      by rw [abs_of_pos hp.mu_pos]; exact pm, by rw [pt]; exact et.le, by rw [pt]; exact et1.le⟩
    rw [pg, abs_le]
    exact ⟨eg.le, by linarith only [hδ, eg0]⟩
  choose q hq1 hq2 hq3 hq4 hq5 hq6 hq7 hq8 hq9 using key
  have hδc : ∀ k : ℕ, c / ((k : ℝ) + 1) ≤ 1 / 1000 := fun k =>
    (div_le_self hc.le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans hc1
  -- all points lie in a cube
  have hbox : ∀ k, q k ∈ Set.pi Set.univ fun _ : Fin 14 => Set.Icc (-3 : ℝ) 3 := by
    intro k i _
    have e := hδc k
    have n := (hq1 k).norm
    have e3 := abs_le.1 (hq3 k)
    have e4 := abs_le.1 (hq4 k)
    have w : ∀ y : ℝ, |y| ≤ 3 → y ∈ Set.Icc (-3 : ℝ) 3 := fun y hy => abs_le.1 hy
    have a1 := abs_nonneg (q k).a0
    have a2 := abs_nonneg (q k).a1
    have a3 := abs_nonneg (q k).b0
    have a4 := abs_nonneg (q k).b1
    have a5 := abs_nonneg (q k).s
    have a6 := abs_nonneg (q k).d
    have a7 := abs_nonneg (q k).o0
    have a8 := abs_nonneg (q k).o1
    fin_cases i
    · exact ⟨by change -3 ≤ (q k).x; linarith, by change (q k).x ≤ 3; linarith⟩
    · exact ⟨by change -3 ≤ (q k).z; linarith only [hz, hc, hc1, e, e4], by change (q k).z ≤ 3; linarith only [hx1, hz1, hc, hc1, e, e4]⟩
    · exact w (q k).g (by linarith only [hc, hc1, e, hq5 k])
    · exact ⟨by change -3 ≤ (q k).t; linarith only [hc, hc1, e, hq8 k], by change (q k).t ≤ 3; linarith only [hq, hc, hc1, e, hq9 k]⟩
    · exact w (q k).b (by linarith only [hc, hc1, e, hq6 k])
    · exact w (q k).mu (by linarith only [hc, hc1, e, hq7 k])
    · exact w (q k).a0 (by linarith only [hc, hc1, n, a2, a3, a4, a5, a6, a7, a8])
    · exact w (q k).a1 (by linarith only [hc, hc1, n, a1, a3, a4, a5, a6, a7, a8])
    · exact w (q k).b0 (by linarith only [hc, hc1, n, a1, a2, a4, a5, a6, a7, a8])
    · exact w (q k).b1 (by linarith only [hc, hc1, n, a1, a2, a3, a5, a6, a7, a8])
    · exact w (q k).s (by linarith only [hc, hc1, n, a1, a2, a3, a4, a6, a7, a8])
    · exact w (q k).d (by linarith only [hc, hc1, n, a1, a2, a3, a4, a5, a7, a8])
    · exact w (q k).o0 (by linarith only [hc, hc1, n, a1, a2, a3, a4, a5, a6, a8])
    · exact w (q k).o1 (by linarith only [hc, hc1, n, a1, a2, a3, a4, a5, a6, a7])
  obtain ⟨P, φ, hφ, lP⟩ : ∃ P : Pt, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 P) := by
    obtain ⟨P, -, φ, hφ, lP⟩ := (isCompact_univ_pi fun _ : Fin 14 => isCompact_Icc).tendsto_subseq hbox
    exact ⟨P, φ, hφ, lP⟩
  have l0 : Tendsto (fun k : ℕ => c / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    simp only [mul_one_div, mul_zero] at this
    exact this.comp hφ.tendsto_atTop
  have lim : ∀ {F : Pt → ℝ}, Continuous F → Tendsto (fun k => F (q (φ k))) atTop (𝓝 (F P)) := fun hF =>
    (hF.tendsto P).comp lP
  have lim0 : ∀ {F : Pt → ℝ}, Continuous F → ∀ C : ℝ, (∀ k, |F (q k)| ≤ C * (c / ((k : ℝ) + 1))) → F P = 0 := by
    intro F hF C h
    refine tendsto_nhds_unique (lim hF) (squeeze_zero_norm (fun k => h (φ k)) ?_)
    simpa using l0.const_mul C
  have S : Shape P := by
    have ex : P.x = x₀ := by
      have := lim0 (F := fun p => p.x - x₀) (by fun_prop) 1 (fun k => by rw [one_mul]; exact hq3 k)
      linarith only [this]
    have ez : P.z = z₀ := by
      have := lim0 (F := fun p => p.z - z₀) (by fun_prop) 1 (fun k => by rw [one_mul]; exact hq4 k)
      linarith only [this]
    have et : 0 ≤ P.t := by
      have := ge_of_tendsto' ((lim Pt.continuous_t).add l0) (b := 0) fun k => by linarith [hq8 (φ k)]
      simpa using this
    have et1 : P.t ≤ z₀ / x₀ := by
      have := le_of_tendsto' ((lim Pt.continuous_t).sub l0) (b := z₀ / x₀) fun k => by linarith [hq9 (φ k)]
      simpa using this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, et, ?_, ?_, ?_, lim0 Pt.continuous_mu 1000 hq7⟩
    any_goals rw [ex]
    any_goals rw [ez]
    any_goals assumption
    · exact (le_div_iff₀ hx0).1 et1
    · exact lim0 Pt.continuous_b 1 fun k => by rw [one_mul]; exact hq6 k
    · exact lim0 Pt.continuous_g 1 fun k => by rw [one_mul]; exact hq5 k
  exact no_fit (l := Filter.map (q ∘ φ) atTop) lP S (eventually_map.2 (Eventually.of_forall fun k => hq1 (φ k)))
    (eventually_map.2 (Eventually.of_forall fun k => hq2 (φ k)))

/-- The inequalities of `arc_cap` for the shape of the SeptopertM18. -/
theorem shape_m18 : (1 / 2 : ℝ) < 64 / 81 ∧ (64 / 81 : ℝ) < 1 ∧ (0 : ℝ) < 22 / 81 ∧ (22 / 81 : ℝ) < (64 / 81) ^ 2 ∧
    (64 / 81 : ℝ) * (1 - 64 / 81) < 22 / 81 * (64 / 81 + 22 / 81) ∧
    (22 / 81 : ℝ) ^ 3 < ((64 / 81) ^ 2 + (22 / 81) ^ 2) * (1 - 64 / 81) := by norm_num

end ArcCap
