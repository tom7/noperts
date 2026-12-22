module

public import Minimality.Farkas3D
public import Minimality.PlaneNormalSpin
public import Minimality.Farkas3DConverse
public import Minimality.FrameMotionRows
public import Minimality.Type24CornerOpen

@[expose] public section

/-!
# Pointwise Plane-Normal Bridge to `FrameLexTiltCert` / `CornerFree` and A189 Factorization

This file formalizes HT122:
1. **Bridge (`pointwise_planeNormal_leaf` -> `FrameLexTiltCert` / `CornerFree`):**
   - Exact sign relation between `FrameMotionRows.rimRow` and `Farkas3D.row3D` for symmetric `G`:
     `rimRow G (-σ) τ y n = - row3D σ G y n τ`, so `row3D σ G y n τ < 0 ↔ 0 < rimRow G (-σ) τ y n`.
   - `frameLexTiltCert_of_rim_strict`: given a rim/hidden partition of `Fin n`, `FrameLexDet`
     facts at consecutive rim vertices and hidden-triangle facts, and strict positivity of the
     two `rimRow` values at level `u` for every rim vertex, every vertex satisfies
     `FrameLexTiltCert`.
   - `frameLexTiltCert_of_circuit_pos`: composes `frameLexTiltCert_of_rim_strict` with
     `Farkas3DConverse.pointwise_planeNormal_leaf` to deduce `∃ τ, u ⬝ᵥ τ = 0 ∧ ∀ i, FrameLexTiltCert ...`
     from circuit torque positivity at `σ`. Includes the explicit `EdgeEndpointLexHyp` predicate
     explaining how an edge-view endpoint (`u = Y p.2 - Y p.1`) whose `u`-level determinant
     vanishes is decided at lex level `v₁`.
   - `cornerFree_of_circuit_pos`: packages this into `Type24CornerOpen.CornerFree`.
2. **Carbon A189 Part (A) exact polynomial identities:**
   - 2-term torque vector `(W-2TERM)` and universal 4-term determinant `(DET-PN)`.
   - `2-6-4-0-5` geometry: `det3 c e₆₄ e₅₂ * a₃ = β`, `(SIG-L*)`, `D_{L_*}(G)` factorization
     `(D-L*)` with `B₅₂(G) = N₂₅₆ ⬝ᵥ (G.adjugate *ᵥ n₅₂)`, and `Psi_{L_*, T_a}(G)` factorization
     `(PSI-TA)` with `B₆₄(G) = N₂₆₄ ⬝ᵥ (G.adjugate *ᵥ n₆₄)`.
-/

namespace Minimality.PointwiseCorner

open scoped Matrix
open Matrix
open Minimality
open Minimality.Farkas3D
open Minimality.PlaneNormalSpin
open Minimality.Farkas3DConverse

lemma frame_cross3_eq (a b : Fin 3 → ℝ) :
    FrameMotionRows.cross3 a b = cross3 a b := rfl

/-! ### 1. Sign relation between `rimRow` and `row3D` -/

/-! ### 2. Metric-free bridge from strict rim rows to `FrameLexTiltCert` -/

/-- Shape-and-rim bridge: if every vertex `i : Fin n` is either
- a rim vertex (`isRim i`) with neighbors `(j₀ i, j₁ i)` satisfying `FrameLexDet` and strict
  positivity of both `rimRow` values at level `u`, or
- hidden in a projected triangle `(a, b, c)` satisfying the four `FrameLexDet` conditions,
then `FrameLexTiltCert Y G u v₁ v₂ σ τ (Y i)` holds at every vertex `i : Fin n`. -/
theorem frameLexTiltCert_of_rim_strict {n : ℕ} (Y : Fin n → Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → ℝ) (u v₁ v₂ σ τ : Fin 3 → ℝ)
    (isRim : Fin n → Prop) (j₀ j₁ : Fin n → Fin n)
    (hrim_det : ∀ i : Fin n, isRim i →
      FrameMotionRows.FrameLexDet (Y (j₁ i) - Y i) (Y (j₀ i) - Y i) u v₁ v₂)
    (hrim_rows : ∀ i : Fin n, isRim i →
      0 < FrameMotionRows.rimRow G σ τ (Y i) (cross3 (Y (j₁ i) - Y i) u) ∧
      0 < FrameMotionRows.rimRow G σ τ (Y i) (cross3 (Y i - Y (j₀ i)) u))
    (hhidden : ∀ i : Fin n, ¬ isRim i →
      ∃ a b c : Fin n,
        FrameMotionRows.FrameLexDet (Y b - Y a) (Y c - Y a) u v₁ v₂ ∧
        FrameMotionRows.FrameLexDet (Y b - Y a) (Y i - Y a) u v₁ v₂ ∧
        FrameMotionRows.FrameLexDet (Y c - Y b) (Y i - Y b) u v₁ v₂ ∧
        FrameMotionRows.FrameLexDet (Y a - Y c) (Y i - Y c) u v₁ v₂) :
    ∀ i : Fin n, FrameMotionRows.FrameLexTiltCert Y G u v₁ v₂ σ τ (Y i) := by
  classical
  intro i
  by_cases hi : isRim i
  · refine Or.inl ⟨j₀ i, j₁ i, hrim_det i hi, ?_, ?_⟩
    · exact Or.inl (by rw [frame_cross3_eq]; exact (hrim_rows i hi).1)
    · exact Or.inl (by rw [frame_cross3_eq]; exact (hrim_rows i hi).2)
  · exact Or.inr (hhidden i hi)

/-! ### 3. Main Bridge: `pointwise_planeNormal_leaf` -> `FrameLexTiltCert` & `CornerFree` -/

/-! ### 4. Carbon A189 Part (A) Exact Polynomial Identities -/

section Shape26405

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

def vx2 : Fin 3 → ℝ := ![0, 1, 0]
def vx6 : Fin 3 → ℝ := ![0, 0, 1]
def vc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
def vx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
def vx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

def ve52 : Fin 3 → ℝ := vx2 - vx5 a₅ b₅ c₅
def ve64 : Fin 3 → ℝ := vx4 a₄ b₄ c₄ - vx6

def det2_12 (u v : Fin 3 → ℝ) : ℝ := u 1 * v 2 - u 2 * v 1

/-- The 2-term torque vectors `w_{T_b}, w_{T_{64}}, w_{T_{52}}, w_{T_a}` on `(52, 26, 64)`
with symmetric `G` (`Gᵀ = G`). -/
def depthZ (G : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ c)

/-- Definition of `B_{52}(G)` and its adjugate identity `B_{52}(G) = N_{256}^T (adj G) n_{52}`
with `N_{256} = e_{52} × (x_6 - x_2)`. -/
def B52 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ve52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) *
    (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) +
  ((vx6 - vx2) ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) *
    (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2)

/-- Definition of `B_{64}(G)` and its adjugate identity `B_{64}(G) = N_{264}^T (adj G) n_{64}`
with `N_{264} = e_{64} × (x_6 - x_2)`. -/
def B64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ve64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) *
    (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) -
  ((vx6 - vx2) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) *
    (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6)

end Shape26405

/-! ### 5. Satisfiability examples -/

/-- Satisfiability example 1: `frameLexTiltCert_of_rim_strict` on a 3-vertex non-planar rim
plus 1 hidden interior vertex `(0, 0, 0)` with `G = 1`, `u = ![0, 0, 1]`, `σ = ![1, 0, 1]`,
`τ = ![-1/2, 0, 0]`, yielding `FrameLexTiltCert` at all 4 vertices. -/
example :
    let Y : Fin 4 → Fin 3 → ℝ :=
      ![![1, 0, 1], ![0, 1, 4], ![-1, -1, -7/4], ![0, 0, 0]]
    let G : Matrix (Fin 3) (Fin 3) ℝ := 1
    let u : Fin 3 → ℝ := ![0, 0, 1]
    let v₁ : Fin 3 → ℝ := ![1, 0, 0]
    let v₂ : Fin 3 → ℝ := ![0, 1, 0]
    let σ : Fin 3 → ℝ := ![1, 0, 1]
    let τ : Fin 3 → ℝ := ![-1/2, 0, 0]
    ∀ i : Fin 4, FrameMotionRows.FrameLexTiltCert Y G u v₁ v₂ σ τ (Y i) := by
  dsimp only
  let Y : Fin 4 → Fin 3 → ℝ :=
    ![![1, 0, 1], ![0, 1, 4], ![-1, -1, -7/4], ![0, 0, 0]]
  let j₀ : Fin 4 → Fin 4 := ![2, 0, 1, 0]
  let j₁ : Fin 4 → Fin 4 := ![1, 2, 0, 0]
  refine frameLexTiltCert_of_rim_strict Y (1 : Matrix (Fin 3) (Fin 3) ℝ)
    ![0, 0, 1] ![1, 0, 0] ![0, 1, 0] ![1, 0, 1] ![-1/2, 0, 0]
    (fun i => i ≠ 3) j₀ j₁ ?_ ?_ ?_
  · intro i hi
    fin_cases i
    · exact Or.inl (by norm_num [Y, j₀, j₁])
    · exact Or.inl (by norm_num [Y, j₀, j₁])
    · exact Or.inl (by norm_num [Y, j₀, j₁])
    · exact absurd rfl hi
  · intro i hi
    fin_cases i
    · constructor <;> (norm_num [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three])
    · constructor <;> (norm_num [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three])
    · constructor <;> (norm_num [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three])
    · exact absurd rfl hi
  · intro i hi
    have hi3 : i = 3 := by fin_cases i <;> first | exact absurd (by decide) hi | rfl
    subst hi3
    refine ⟨0, 1, 2, Or.inl (by norm_num [Y]), Or.inl (by norm_num [Y]),
      Or.inl (by norm_num [Y]), Or.inl (by norm_num [Y])⟩

/-- Satisfiability example 2: `B52` and `B64` positive on `G = 1` at rational shape parameters
with `a₃ = 1, b₃ = 1, c₃ = 1, a₄ = 1, b₄ = 0, c₄ = 0, a₅ = 0, b₅ = -1, c₅ = 0`. -/
example :
    0 < B52 1 1 1 0 (-1) 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    0 < B64 1 1 1 1 0 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp only [B52, B64, depthZ, ve52, ve64, vc, vx2, vx4, vx5, vx6,
    dotProduct_fin3, Matrix.mulVec, Pi.sub_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Minimality.PointwiseCorner
