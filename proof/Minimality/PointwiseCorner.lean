import Minimality.Farkas3D
import Minimality.PlaneNormalSpin
import Minimality.Farkas3DConverse
import Minimality.FrameMotionRows
import Minimality.Type24CornerOpen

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

private lemma frame_cross3_eq (a b : Fin 3 → ℝ) :
    FrameMotionRows.cross3 a b = cross3 a b := rfl

private lemma frame_rimRow_eq (G : Matrix (Fin 3) (Fin 3) ℝ) (σ τ y n : Fin 3 → ℝ) :
    FrameMotionRows.rimRow G σ τ y n =
      (∑ a : Fin 3, ∑ b : Fin 3, y a * G a b * cross3 σ n b) - n ⬝ᵥ τ := rfl

/-! ### 1. Sign relation between `rimRow` and `row3D` -/

/-- For symmetric `G` (`Gᵀ = G`), `rimRow G (-σ) τ y n = - row3D σ G y n τ`.
In particular, `row3D σ G y n τ < 0 ↔ 0 < rimRow G (-σ) τ y n`. -/
theorem rimRow_neg_sigma_eq_neg_row3D {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (σ τ y n : Fin 3 → ℝ) :
    FrameMotionRows.rimRow G (-σ) τ y n = - row3D σ G y n τ := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [FrameMotionRows.rimRow, FrameMotionRows.cross3, row3D, cross3, dotProduct,
    Matrix.mulVec, Fin.sum_univ_three, Pi.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hG10, hG20, hG21]
  ring

theorem rimRow_pos_iff_row3D_neg {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (σ τ y n : Fin 3 → ℝ) :
    0 < FrameMotionRows.rimRow G (-σ) τ y n ↔ row3D σ G y n τ < 0 := by
  rw [rimRow_neg_sigma_eq_neg_row3D hG]
  constructor <;> intro h <;> linarith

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

def HiddenTrianglesLexHyp {n : ℕ} (Y : Fin n → Fin 3 → ℝ) (u v₁ v₂ : Fin 3 → ℝ)
    (isRim : Fin n → Prop) : Prop :=
  ∀ i : Fin n, ¬ isRim i →
    ∃ a b c : Fin n,
      FrameMotionRows.FrameLexDet (Y b - Y a) (Y c - Y a) u v₁ v₂ ∧
      FrameMotionRows.FrameLexDet (Y b - Y a) (Y i - Y a) u v₁ v₂ ∧
      FrameMotionRows.FrameLexDet (Y c - Y b) (Y i - Y b) u v₁ v₂ ∧
      FrameMotionRows.FrameLexDet (Y a - Y c) (Y i - Y c) u v₁ v₂

/-- Demonstration that for `u = Y p₂ - Y p₁`, if `a = p₁`, then the `u`-component of
`FrameLexDet (Y b - Y a) (Y p₂ - Y a) u v₁ v₂` vanishes identically, so `0 < det3 (Y b - Y p₁) u v₁`
suffices to decide `FrameLexDet` at level `v₁`. -/
theorem edge_endpoint_frameLexDet_at_v1 {n : ℕ} (Y : Fin n → Fin 3 → ℝ)
    (p₁ p₂ b : Fin n) (v₁ v₂ : Fin 3 → ℝ)
    (hv₁ : 0 < Farkas3D.det3 (Y b - Y p₁) (Y p₂ - Y p₁) v₁) :
    FrameMotionRows.FrameLexDet (Y b - Y p₁) (Y p₂ - Y p₁) (Y p₂ - Y p₁) v₁ v₂ := by
  refine Or.inr ⟨?_, Or.inl ?_⟩
  · simp only [Pi.sub_apply]
    ring
  · simp only [Farkas3D.det3_eq] at hv₁
    convert hv₁ using 1
    ring

/-! ### 3. Main Bridge: `pointwise_planeNormal_leaf` -> `FrameLexTiltCert` & `CornerFree` -/

/-- Composing `Farkas3DConverse.pointwise_planeNormal_leaf` with `frameLexTiltCert_of_rim_strict`:
given symmetric `G`, view direction `u ≠ 0`, `m` rim edges `e k` with endpoints `(x_minus k, x_plus k)`
and normals `n k = cross3 (e k) u`, if every circuit torque functional at `σ` is positive, then
there exists `τ` (`u ⬝ᵥ τ = 0`) such that `FrameLexTiltCert Y G u v₁ v₂ (-σ) τ (Y i)` holds at
every vertex `i : Fin n`. -/
theorem frameLexTiltCert_of_circuit_pos {nv m : ℕ} (Y : Fin nv → Fin 3 → ℝ)
    (G : Matrix (Fin 3) (Fin 3) ℝ) (hG : Gᵀ = G)
    (u v₁ v₂ σ : Fin 3 → ℝ) (hu : u ≠ 0)
    (x_minus x_plus n : Fin m → Fin 3 → ℝ)
    (hn_orth : ∀ k : Fin m, u ⬝ᵥ n k = 0)
    (hn_ne : ∀ k : Fin m, n k ≠ 0)
    (htri_torq : ∀ i j l : Fin m,
      0 < Farkas3D.det3 (n j) (n l) u → 0 < Farkas3D.det3 (n l) (n i) u → 0 < Farkas3D.det3 (n i) (n j) u →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      ∀ pl ∈ ({x_minus l, x_plus l} : Set (Fin 3 → ℝ)),
      0 < σ ⬝ᵥ (Farkas3D.det3 (n j) (n l) u • cross3 (G *ᵥ (pi - pl)) (n i) +
                Farkas3D.det3 (n l) (n i) u • cross3 (G *ᵥ (pj - pl)) (n j)))
    (hanti_torq : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      0 < σ ⬝ᵥ cross3 (n i) (G *ᵥ (pj - pi)))
    (isRim : Fin nv → Prop) (j₀ j₁ : Fin nv → Fin nv)
    (hrim_det : ∀ i : Fin nv, isRim i →
      FrameMotionRows.FrameLexDet (Y (j₁ i) - Y i) (Y (j₀ i) - Y i) u v₁ v₂)
    (hrim_match : ∀ i : Fin nv, isRim i →
      (∃ k₁ : Fin m, cross3 (Y (j₁ i) - Y i) u = n k₁ ∧
        (Y i = x_minus k₁ ∨ Y i = x_plus k₁)) ∧
      (∃ k₀ : Fin m, cross3 (Y i - Y (j₀ i)) u = n k₀ ∧
        (Y i = x_minus k₀ ∨ Y i = x_plus k₀)))
    (hhidden : HiddenTrianglesLexHyp Y u v₁ v₂ isRim) :
    ∃ τ : Fin 3 → ℝ, u ⬝ᵥ τ = 0 ∧
      ∀ i : Fin nv, FrameMotionRows.FrameLexTiltCert Y G u v₁ v₂ (-σ) τ (Y i) := by
  obtain ⟨τ, huτ, hrows⟩ :=
    pointwise_planeNormal_leaf u hu n x_minus x_plus σ G hn_orth hn_ne htri_torq hanti_torq
  refine ⟨τ, huτ, frameLexTiltCert_of_rim_strict Y G u v₁ v₂ (-σ) τ isRim j₀ j₁ hrim_det ?_ hhidden⟩
  intro i hi
  obtain ⟨⟨k₁, hk₁_n, hk₁_y⟩, ⟨k₀, hk₀_n, hk₀_y⟩⟩ := hrim_match i hi
  constructor
  · rw [hk₁_n, rimRow_pos_iff_row3D_neg hG]
    rcases hk₁_y with h | h <;> rw [h]
    · exact (hrows k₁).1
    · exact (hrows k₁).2
  · rw [hk₀_n, rimRow_pos_iff_row3D_neg hG]
    rcases hk₀_y with h | h <;> rw [h]
    · exact (hrows k₀).1
    · exact (hrows k₀).2

/-- Packaging `frameLexTiltCert_of_circuit_pos` into `Type24CornerOpen.CornerFree x` for an
edge `p ∈ cornerEdges` with `u = frameY x 1 0 2 6 p.2 - frameY x 1 0 2 6 p.1`. -/
theorem cornerFree_of_circuit_pos {m : ℕ} (x : Fin 7 → ℝ³)
    (p : Fin 7 × Fin 7) (hp : p ∈ T24.Corner.cornerEdges)
    (v₁ v₂ σ : Fin 3 → ℝ)
    (hG : (Matrix.of (CoverOB1.frameGram x 1 0 2 6))ᵀ = Matrix.of (CoverOB1.frameGram x 1 0 2 6))
    (hu : Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1 ≠ 0)
    (x_minus x_plus n : Fin m → Fin 3 → ℝ)
    (hn_orth : ∀ k : Fin m, (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) ⬝ᵥ n k = 0)
    (hn_ne : ∀ k : Fin m, n k ≠ 0)
    (htri_torq : ∀ i j l : Fin m,
      0 < Farkas3D.det3 (n j) (n l) (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) →
      0 < Farkas3D.det3 (n l) (n i) (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) →
      0 < Farkas3D.det3 (n i) (n j) (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      ∀ pl ∈ ({x_minus l, x_plus l} : Set (Fin 3 → ℝ)),
      0 < σ ⬝ᵥ (Farkas3D.det3 (n j) (n l) (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) •
                  cross3 (Matrix.of (CoverOB1.frameGram x 1 0 2 6) *ᵥ (pi - pl)) (n i) +
                Farkas3D.det3 (n l) (n i) (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) •
                  cross3 (Matrix.of (CoverOB1.frameGram x 1 0 2 6) *ᵥ (pj - pl)) (n j)))
    (hanti_torq : ∀ i j : Fin m, ∀ lam : ℝ, 0 < lam → n i + lam • n j = 0 →
      ∀ pi ∈ ({x_minus i, x_plus i} : Set (Fin 3 → ℝ)),
      ∀ pj ∈ ({x_minus j, x_plus j} : Set (Fin 3 → ℝ)),
      0 < σ ⬝ᵥ cross3 (n i) (Matrix.of (CoverOB1.frameGram x 1 0 2 6) *ᵥ (pj - pi)))
    (isRim : Fin 7 → Prop) (j₀ j₁ : Fin 7 → Fin 7)
    (hrim_det : ∀ i : Fin 7, isRim i →
      FrameMotionRows.FrameLexDet
        (Frame.frameY x 1 0 2 6 (j₁ i) - Frame.frameY x 1 0 2 6 i)
        (Frame.frameY x 1 0 2 6 (j₀ i) - Frame.frameY x 1 0 2 6 i)
        (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) v₁ v₂)
    (hrim_match : ∀ i : Fin 7, isRim i →
      (∃ k₁ : Fin m, cross3 (Frame.frameY x 1 0 2 6 (j₁ i) - Frame.frameY x 1 0 2 6 i)
          (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) = n k₁ ∧
        (Frame.frameY x 1 0 2 6 i = x_minus k₁ ∨ Frame.frameY x 1 0 2 6 i = x_plus k₁)) ∧
      (∃ k₀ : Fin m, cross3 (Frame.frameY x 1 0 2 6 i - Frame.frameY x 1 0 2 6 (j₀ i))
          (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) = n k₀ ∧
        (Frame.frameY x 1 0 2 6 i = x_minus k₀ ∨ Frame.frameY x 1 0 2 6 i = x_plus k₀)))
    (hhidden : HiddenTrianglesLexHyp (Frame.frameY x 1 0 2 6)
      (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1) v₁ v₂ isRim) :
    T24.Corner.CornerFree x := by
  obtain ⟨τ, -, hcert⟩ := frameLexTiltCert_of_circuit_pos (Frame.frameY x 1 0 2 6)
    (Matrix.of (CoverOB1.frameGram x 1 0 2 6)) hG
    (Frame.frameY x 1 0 2 6 p.2 - Frame.frameY x 1 0 2 6 p.1)
    v₁ v₂ σ hu x_minus x_plus n hn_orth hn_ne htri_torq hanti_torq
    isRim j₀ j₁ hrim_det hrim_match hhidden
  exact ⟨p, hp, v₁, v₂, -σ, τ, hcert⟩

/-! ### 4. Carbon A189 Part (A) Exact Polynomial Identities -/

/-- General 2-term torque vector `(W-2TERM)` with `n_i = cross3 e_i c`:
if `w₁ • cross3 e₁ c + w₂ • cross3 e₂ c + w₃ • cross3 e₃ c = 0` and `Gᵀ = G`, then
`w₁ • cross3 (G *ᵥ x₁) (cross3 e₁ c) + w₂ • cross3 (G *ᵥ x₂) (cross3 e₂ c) + w₃ • cross3 (G *ᵥ x₃) (cross3 e₃ c)`
equals
`w₂ • (((x₁ - x₂) ⬝ᵥ (G *ᵥ e₂)) • c - ((x₁ - x₂) ⬝ᵥ (G *ᵥ c)) • e₂) +`
`w₃ • (((x₁ - x₃) ⬝ᵥ (G *ᵥ e₃)) • c - ((x₁ - x₃) ⬝ᵥ (G *ᵥ c)) • e₃)`. -/
theorem a189_w_two_term {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G)
    (c e₁ e₂ e₃ x₁ x₂ x₃ : Fin 3 → ℝ) (w₁ w₂ w₃ : ℝ)
    (hdep : w₁ • cross3 e₁ c + w₂ • cross3 e₂ c + w₃ • cross3 e₃ c = 0) :
    w₁ • cross3 (G *ᵥ x₁) (cross3 e₁ c) +
    w₂ • cross3 (G *ᵥ x₂) (cross3 e₂ c) +
    w₃ • cross3 (G *ᵥ x₃) (cross3 e₃ c) =
      w₂ • (((x₁ - x₂) ⬝ᵥ (G *ᵥ e₂)) • c - ((x₁ - x₂) ⬝ᵥ (G *ᵥ c)) • e₂) +
      w₃ • (((x₁ - x₃) ⬝ᵥ (G *ᵥ e₃)) • c - ((x₁ - x₃) ⬝ᵥ (G *ᵥ c)) • e₃) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have h0 := congrFun hdep 0
  have h1 := congrFun hdep 1
  have h2 := congrFun hdep 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    cross3_apply_0, cross3_apply_1, cross3_apply_2] at h0 h1 h2
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
      Matrix.mulVec, Fin.sum_univ_three] <;>
    rw [hG10, hG20, hG21]
  · linear_combination
      (G 0 1 * x₁ 0 + G 1 1 * x₁ 1 + G 1 2 * x₁ 2) * h2 -
      (G 0 2 * x₁ 0 + G 1 2 * x₁ 1 + G 2 2 * x₁ 2) * h1
  · linear_combination
      (G 0 2 * x₁ 0 + G 1 2 * x₁ 1 + G 2 2 * x₁ 2) * h0 -
      (G 0 0 * x₁ 0 + G 0 1 * x₁ 1 + G 0 2 * x₁ 2) * h2
  · linear_combination
      (G 0 0 * x₁ 0 + G 0 1 * x₁ 1 + G 0 2 * x₁ 2) * h1 -
      (G 0 1 * x₁ 0 + G 1 1 * x₁ 1 + G 1 2 * x₁ 2) * h0

/-- Universal determinant formula `(DET-PN)` for `w_k = α_k • c - δ_k`:
`det3 (α₁ • c - δ₁) (α₂ • c - δ₂) (α₃ • c - δ₃) = α₁ det3 c δ₂ δ₃ - α₂ det3 c δ₁ δ₃ + α₃ det3 c δ₁ δ₂ - det3 δ₁ δ₂ δ₃`. -/
theorem a189_det_pn (c δ₁ δ₂ δ₃ : Fin 3 → ℝ) (α₁ α₂ α₃ : ℝ) :
    Farkas3D.det3 (α₁ • c - δ₁) (α₂ • c - δ₂) (α₃ • c - δ₃) =
      α₁ * Farkas3D.det3 c δ₂ δ₃ - α₂ * Farkas3D.det3 c δ₁ δ₃ +
        α₃ * Farkas3D.det3 c δ₁ δ₂ - Farkas3D.det3 δ₁ δ₂ δ₃ := by
  simp only [Farkas3D.det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

section Shape26405

variable (a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ : ℝ)

private def vx2 : Fin 3 → ℝ := ![0, 1, 0]
private def vx6 : Fin 3 → ℝ := ![0, 0, 1]
private def vc : Fin 3 → ℝ := ![a₃, b₃ - 1, c₃]
private def vx4 : Fin 3 → ℝ := ![a₄, b₄, c₄]
private def vx5 : Fin 3 → ℝ := ![a₅, b₅, c₅]

private def ve52 : Fin 3 → ℝ := vx2 - vx5 a₅ b₅ c₅
private def ve26 : Fin 3 → ℝ := vx6 - vx2
private def ve64 : Fin 3 → ℝ := vx4 a₄ b₄ c₄ - vx6

private def vn52 : Fin 3 → ℝ := cross3 (ve52 a₅ b₅ c₅) (vc a₃ b₃ c₃)
private def vn26 : Fin 3 → ℝ := cross3 ve26 (vc a₃ b₃ c₃)
private def vn64 : Fin 3 → ℝ := cross3 (ve64 a₄ b₄ c₄) (vc a₃ b₃ c₃)

private def det2_12 (u v : Fin 3 → ℝ) : ℝ := u 1 * v 2 - u 2 * v 1

private def alpha264 : ℝ := det2_12 (vn26 a₃ b₃ c₃) (vn64 a₃ b₃ c₃ a₄ b₄ c₄)
private def beta264 : ℝ := det2_12 (vn64 a₃ b₃ c₃ a₄ b₄ c₄) (vn52 a₃ b₃ c₃ a₅ b₅ c₅)
private def gamma264 : ℝ := det2_12 (vn52 a₃ b₃ c₃ a₅ b₅ c₅) (vn26 a₃ b₃ c₃)

/-- Key geometric identity of A189 Part (A) §4:
`det3 c e₆₄ e₅₂ * a₃ = β`, where `β = det2_12 n₆₄ n₅₂`. -/
theorem a189_det3_c_e64_e52 :
    Farkas3D.det3 (vc a₃ b₃ c₃) (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) * a₃ =
      beta264 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ := by
  simp only [beta264, det2_12, vn64, vn52, ve64, ve52, vc, vx2, vx4, vx5, vx6,
    Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The 2-term torque vectors `w_{T_b}, w_{T_{64}}, w_{T_{52}}, w_{T_a}` on `(52, 26, 64)`
with symmetric `G` (`Gᵀ = G`). -/
private def depthZ (G : Matrix (Fin 3) (Fin 3) ℝ) (c x : Fin 3 → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ c)

private def wTb (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  alpha264 a₃ b₃ c₃ a₄ b₄ c₄ •
    (((vx6 - vx2) ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) • vc a₃ b₃ c₃ -
     (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) • ve52 a₅ b₅ c₅)

private def wT64 (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G +
  gamma264 a₃ b₃ c₃ a₅ b₅ c₅ •
    ((-(ve64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄))) • vc a₃ b₃ c₃ +
     (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6) • ve64 a₄ b₄ c₄)

private def wT52 (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G +
  alpha264 a₃ b₃ c₃ a₄ b₄ c₄ •
    ((ve52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) • vc a₃ b₃ c₃ +
     (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2) • ve52 a₅ b₅ c₅)

private def wTa (G : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  gamma264 a₃ b₃ c₃ a₅ b₅ c₅ •
    (((vx2 - vx6) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) • vc a₃ b₃ c₃ -
     (depthZ G (vc a₃ b₃ c₃) vx2 - depthZ G (vc a₃ b₃ c₃) vx6) • ve64 a₄ b₄ c₄)

/-- Exact formula `(SIG-L*)` for `σ_{L_*} = (w_{T_{64}} - w_{T_b}) × (w_{T_{52}} - w_{T_b})`. -/
theorem a189_sigma_L_star {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    cross3 (wT64 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G - wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G)
           (wT52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G - wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) =
      (alpha264 a₃ b₃ c₃ a₄ b₄ c₄ * gamma264 a₃ b₃ c₃ a₅ b₅ c₅) •
        (((ve64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) *
          (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2)) •
            vn52 a₃ b₃ c₃ a₅ b₅ c₅ +
         ((ve52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) *
          (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6)) •
            vn64 a₃ b₃ c₃ a₄ b₄ c₄ +
         ((depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6) *
          (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2)) •
            cross3 (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅)) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  have hsub64 : wT64 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G - wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      gamma264 a₃ b₃ c₃ a₅ b₅ c₅ •
        ((-(ve64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄))) • vc a₃ b₃ c₃ +
         (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6) • ve64 a₄ b₄ c₄) := by
    dsimp only [wT64]; exact add_sub_cancel_left _ _
  have hsub52 : wT52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G - wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
      alpha264 a₃ b₃ c₃ a₄ b₄ c₄ •
        ((ve52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) • vc a₃ b₃ c₃ +
         (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2) • ve52 a₅ b₅ c₅) := by
    dsimp only [wT52]; exact add_sub_cancel_left _ _
  rw [hsub64, hsub52]
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [depthZ, vn52, vn64, ve64, ve52, vc, vx2, vx4, vx5, vx6,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3,
      Matrix.mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    rw [hG10, hG20, hG21] <;>
    ring

/-- Definition of `B_{52}(G)` and its adjugate identity `B_{52}(G) = N_{256}^T (adj G) n_{52}`
with `N_{256} = e_{52} × (x_6 - x_2)`. -/
def B52 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ve52 a₅ b₅ c₅ ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) *
    (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) +
  ((vx6 - vx2) ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) *
    (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2)

theorem a189_B52_eq_adjugate {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    B52 a₃ b₃ c₃ a₅ b₅ c₅ G =
      cross3 (ve52 a₅ b₅ c₅) (vx6 - vx2) ⬝ᵥ
        (G.adjugate *ᵥ vn52 a₃ b₃ c₃ a₅ b₅ c₅) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [B52, depthZ, vn52, ve52, vc, vx2, vx5, vx6,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.sum_univ_three]
  rw [hG10, hG20, hG21]
  ring

private lemma det3_eq_cross3_sub (w1 w2 w3 : Fin 3 → ℝ) :
    Farkas3D.det3 w1 w2 w3 = cross3 (w2 - w1) (w3 - w1) ⬝ᵥ w1 := by
  simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
    dotProduct_fin3, Pi.sub_apply]
  ring

private lemma sigmaL_eq_cross3_sub (w1 w2 w3 : Fin 3 → ℝ) :
    sigmaL w1 w2 w3 = cross3 (w2 - w1) (w3 - w1) := by
  ext k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl <;>
    simp only [sigmaL, Pi.add_apply, Pi.sub_apply,
      cross3_apply_0, cross3_apply_1, cross3_apply_2] <;>
    ring

/-- Exact factorization `(D-L*)`:
`D_{L_*}(G) * a₃ = α² * β * γ * (z₄ - z₆) * B₅₂(G)`. -/
theorem a189_D_L_star_factor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    Farkas3D.det3 (wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G)
         (wT64 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G)
         (wT52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) * a₃ =
      (alpha264 a₃ b₃ c₃ a₄ b₄ c₄ ^ 2 *
       beta264 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       gamma264 a₃ b₃ c₃ a₅ b₅ c₅) *
      (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6) *
      B52 a₃ b₃ c₃ a₅ b₅ c₅ G := by
  rw [det3_eq_cross3_sub, a189_sigma_L_star a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG]
  have hn52_c : vn52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ vc a₃ b₃ c₃ = 0 := by
    simp only [vn52, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn64_c : vn64 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ vc a₃ b₃ c₃ = 0 := by
    simp only [vn64, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn52_e52 : vn52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ ve52 a₅ b₅ c₅ = 0 := by
    simp only [vn52, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn64_e52 : vn64 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ ve52 a₅ b₅ c₅ =
      - Farkas3D.det3 (vc a₃ b₃ c₃) (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) := by
    simp only [vn64, Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
      dotProduct_fin3]; ring
  have he_c : cross3 (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) ⬝ᵥ vc a₃ b₃ c₃ =
      Farkas3D.det3 (vc a₃ b₃ c₃) (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) := by
    simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
      dotProduct_fin3]; ring
  have he_e52 : cross3 (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) ⬝ᵥ ve52 a₅ b₅ c₅ = 0 := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  rw [show wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
    alpha264 a₃ b₃ c₃ a₄ b₄ c₄ •
      (((vx6 - vx2) ⬝ᵥ (G *ᵥ ve52 a₅ b₅ c₅)) • vc a₃ b₃ c₃ -
       (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) • ve52 a₅ b₅ c₅) from rfl]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hn52_c, hn64_c, hn52_e52, hn64_e52, he_c, he_e52, mul_zero, sub_zero, zero_sub]
  have hdet := a189_det3_c_e64_e52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  rw [← hdet]
  simp only [B52, sub_dotProduct]
  ring

/-- Definition of `B_{64}(G)` and its adjugate identity `B_{64}(G) = N_{264}^T (adj G) n_{64}`
with `N_{264} = e_{64} × (x_6 - x_2)`. -/
def B64 (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (ve64 a₄ b₄ c₄ ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) *
    (depthZ G (vc a₃ b₃ c₃) vx6 - depthZ G (vc a₃ b₃ c₃) vx2) -
  ((vx6 - vx2) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) *
    (depthZ G (vc a₃ b₃ c₃) (vx4 a₄ b₄ c₄) - depthZ G (vc a₃ b₃ c₃) vx6)

theorem a189_B64_eq_adjugate {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    B64 a₃ b₃ c₃ a₄ b₄ c₄ G =
      cross3 (ve64 a₄ b₄ c₄) (vx6 - vx2) ⬝ᵥ
        (G.adjugate *ᵥ vn64 a₃ b₃ c₃ a₄ b₄ c₄) := by
  have hG10 : G 1 0 = G 0 1 := by simpa using congrFun (congrFun hG 0) 1
  have hG20 : G 2 0 = G 0 2 := by simpa using congrFun (congrFun hG 0) 2
  have hG21 : G 2 1 = G 1 2 := by simpa using congrFun (congrFun hG 1) 2
  simp only [B64, depthZ, vn64, ve64, vc, vx2, vx4, vx6,
    Matrix.adjugate_fin_three, Matrix.mulVec, dotProduct_fin3,
    cross3_apply_0, cross3_apply_1, cross3_apply_2,
    Pi.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.sum_univ_three]
  rw [hG10, hG20, hG21]
  ring

/-- Exact factorization `(PSI-TA)`:
`Psi_{L_*, T_a}(G) * a₃ = α * β * γ² * (z₅ - z₂) * B₆₄(G)`. -/
theorem a189_psi_Ta_factor {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : Gᵀ = G) :
    sigmaL (wTb a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G)
           (wT64 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G)
           (wT52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G) ⬝ᵥ
      wTa a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G * a₃ =
      (alpha264 a₃ b₃ c₃ a₄ b₄ c₄ *
       beta264 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ *
       gamma264 a₃ b₃ c₃ a₅ b₅ c₅ ^ 2) *
      (depthZ G (vc a₃ b₃ c₃) (vx5 a₅ b₅ c₅) - depthZ G (vc a₃ b₃ c₃) vx2) *
      B64 a₃ b₃ c₃ a₄ b₄ c₄ G := by
  rw [sigmaL_eq_cross3_sub, a189_sigma_L_star a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ hG]
  have hn52_c : vn52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ vc a₃ b₃ c₃ = 0 := by
    simp only [vn52, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn64_c : vn64 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ vc a₃ b₃ c₃ = 0 := by
    simp only [vn64, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn64_e64 : vn64 a₃ b₃ c₃ a₄ b₄ c₄ ⬝ᵥ ve64 a₄ b₄ c₄ = 0 := by
    simp only [vn64, cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hn52_e64 : vn52 a₃ b₃ c₃ a₅ b₅ c₅ ⬝ᵥ ve64 a₄ b₄ c₄ =
      Farkas3D.det3 (vc a₃ b₃ c₃) (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) := by
    simp only [vn52, Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
      dotProduct_fin3]; ring
  have he_c : cross3 (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) ⬝ᵥ vc a₃ b₃ c₃ =
      Farkas3D.det3 (vc a₃ b₃ c₃) (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) := by
    simp only [Farkas3D.det3_eq, cross3_apply_0, cross3_apply_1, cross3_apply_2,
      dotProduct_fin3]; ring
  have he_e64 : cross3 (ve64 a₄ b₄ c₄) (ve52 a₅ b₅ c₅) ⬝ᵥ ve64 a₄ b₄ c₄ = 0 := by
    simp only [cross3_apply_0, cross3_apply_1, cross3_apply_2, dotProduct_fin3]; ring
  have hv26_neg : (vx2 - vx6) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄) =
      -((vx6 - vx2) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) := by
    simp only [dotProduct_fin3, Pi.sub_apply]; ring
  rw [show wTa a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅ G =
    gamma264 a₃ b₃ c₃ a₅ b₅ c₅ •
      (((vx2 - vx6) ⬝ᵥ (G *ᵥ ve64 a₄ b₄ c₄)) • vc a₃ b₃ c₃ -
       (depthZ G (vc a₃ b₃ c₃) vx2 - depthZ G (vc a₃ b₃ c₃) vx6) • ve64 a₄ b₄ c₄) from rfl]
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hn52_c, hn64_c, hn64_e64, hn52_e64, he_c, he_e64, hv26_neg, mul_zero, sub_zero, zero_sub]
  have hdet := a189_det3_c_e64_e52 a₃ b₃ c₃ a₄ b₄ c₄ a₅ b₅ c₅
  rw [← hdet]
  simp only [B64, sub_dotProduct]
  ring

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
    · constructor <;> (simp [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three]; norm_num)
    · constructor <;> (simp [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three]; norm_num)
    · constructor <;> (simp [FrameMotionRows.rimRow, FrameMotionRows.cross3, cross3, Y, j₀, j₁, Fin.sum_univ_three]; norm_num)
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

#print axioms Minimality.PointwiseCorner.rimRow_neg_sigma_eq_neg_row3D
#print axioms Minimality.PointwiseCorner.frameLexTiltCert_of_rim_strict
#print axioms Minimality.PointwiseCorner.edge_endpoint_frameLexDet_at_v1
#print axioms Minimality.PointwiseCorner.frameLexTiltCert_of_circuit_pos
#print axioms Minimality.PointwiseCorner.cornerFree_of_circuit_pos
#print axioms Minimality.PointwiseCorner.a189_w_two_term
#print axioms Minimality.PointwiseCorner.a189_det_pn
#print axioms Minimality.PointwiseCorner.a189_det3_c_e64_e52
#print axioms Minimality.PointwiseCorner.a189_sigma_L_star
#print axioms Minimality.PointwiseCorner.a189_B52_eq_adjugate
#print axioms Minimality.PointwiseCorner.a189_D_L_star_factor
#print axioms Minimality.PointwiseCorner.a189_B64_eq_adjugate
#print axioms Minimality.PointwiseCorner.a189_psi_Ta_factor
