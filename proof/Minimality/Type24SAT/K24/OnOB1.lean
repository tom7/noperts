module

public import Minimality.SignCore.Core24
public import Minimality.Type24Wall
public import Minimality.Type24SAT.K24.StrS2
public import Minimality.Type24SAT.K24.CornerOB1

@[expose] public section

/-!
# Type 24 on the obtuse corner `OB1`, with `3` further than `6` from the face `012`

`hasInwardMotion_of_ob1`: if no face angle at the vertex `1` is acute, and `3` is further than `6` from the face `012`, then the solid has an inward
motion.  A sign core shows this (`Minimality.SignCore.Core24`), except for two kinds of solids: those
where `26` is orthogonal to `01` and `03` and parallel to the face `0345`, and `03` also orthogonal to `25` and `46` (`S2.s2_level`), and a part of those with `16` parallel to `235` (`T24.Wall.hasInwardMotion_of_wall`).
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Finset
open Minimality Minimality.SignCore Minimality.H21
namespace Minimality.H24.Obt
open Minimality.H24.SAT (faces exceptions)
open Minimality.T24.SAT (s0x_S24)
open Minimality.H29.SAT (mir mir_sub mir_inner mirFac)
open Minimality.H24K.SAT

variable {x : Fin 7 → ℝ³}

theorem vertices_faces : ∀ t : Fin 9, vertices faces t = s0x_S24 t := by
  intro t; fin_cases t <;> decide +kernel

/-- The facets of the core, as `S0xFac 9 s0x_S24`. -/
def ofCore (G : S0xFac faces.length (vertices faces) x) : S0xFac 9 s0x_S24 x where
  f := G.f
  N := G.N
  hN := G.hN
  zero t i h := G.zero t i ((vertices_faces t).symm ▸ h)
  neg t i h := G.neg t i ((vertices_faces t).symm ▸ h)

theorem isNonneg_iff {r : ℝ} : (0b001 : ℕ).testBit (bit (SignType.sign r)) = false ↔ 0 ≤ r := by
  rw [← sign_nonneg_iff]; cases SignType.sign r <;> decide

theorem isNonpos_iff {r : ℝ} : (0b100 : ℕ).testBit (bit (SignType.sign r)) = false ↔ r ≤ 0 := by
  rw [← sign_nonpos_iff]; cases SignType.sign r <;> decide

/-- That `3` is further than `6` from the face `012` doesn't depend on the choice of the normal. -/
theorem beyond_of_fac {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) (F : S0xFac 9 s0x_S24 x) (h : ⟪F.N 0, x 3 - x 6⟫ < 0) : ⟪N 0, x 3 - x 6⟫ < 0 := by
  have hV : det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) ≠ 0 := (T24.Wall.frame_pos hS).ne'
  obtain ⟨p, q, r, e⟩ := T24.Wall.exists_coords hV (x 3 - x 6)
  have f1 : ⟪F.N 0, x 0 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 0 (by decide), F.zero 0 1 (by decide), sub_zero]
  have f2 : ⟪F.N 0, x 2 - x 1⟫ = 0 := by rw [F.inner_sub, F.zero 0 2 (by decide), F.zero 0 1 (by decide), sub_zero]
  have f3 : ⟪F.N 0, x 6 - x 1⟫ < 0 := by rw [F.inner_sub, F.zero 0 1 (by decide), sub_zero]; exact F.neg 0 6 (by decide)
  have s1 : ⟪N 0, x 0 - x 1⟫ = 0 := hS.inner_eq_zero 0 0 1 (by decide) (by decide)
  have s2 : ⟪N 0, x 2 - x 1⟫ = 0 := hS.inner_eq_zero 0 2 1 (by decide) (by decide)
  have s3 : ⟪N 0, x 6 - x 1⟫ < 0 := hS.inner_neg 0 6 1 (by decide) (by decide)
  rw [e] at h ⊢
  simp only [inner_add_right, real_inner_smul_right] at h ⊢
  rw [f1, f2, mul_zero, mul_zero, zero_add, zero_add] at h
  rw [s1, s2, mul_zero, mul_zero, zero_add, zero_add]
  exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left h f3.le) s3

private theorem exceptions_motion {N : ℕ → ℝ³} (hS : Solid faces (extend x) N) (hO : OB1 x) (hr : ⟪N 0, x 3 - x 6⟫ < 0) :
    ∀ c ∈ exceptions, c.Holds (vec (extend x) N) → HasInwardMotion (univ.image x) := by
  obtain ⟨o1, o2, o3⟩ := hO
  obtain ⟨G, hG⟩ := hS.exists_facets (by decide +kernel)
  have hF (t : Fin 9) : (ofCore G).N t = N t := hG t
  have v (a b : Fin 7) : vec (extend x) N (8 * a + b) = x a - x b := vec_extend a b
  have n (t : Fin 9) : vec (extend x) N (64 + t) = N t := by
    have h : ¬ 64 + (t : ℕ) < 64 := by omega
    rw [vec, ite_eq_right h, Nat.add_sub_cancel_left]
  have e01 := v 0 1; have e12 := v 1 2; have e16 := v 1 6; have e04 := v 0 4; have e35 := v 3 5; have e05 := v 0 5; have e34 := v 3 4
  have e26 := v 2 6; have e03 := v 0 3; have e25 := v 2 5; have e46 := v 4 6; have e23 := v 2 3; have e36 := v 3 6
  have e02 := v 0 2; have e06 := v 0 6; have e24 := v 2 4
  have n0 := n 0; have n1 := n 1; have n2 := n 2; have n3 := n 3; have n4 := n 4; have n5 := n 5; have n6 := n 6; have n7 := n 7; have n8 := n 8
  norm_num at e01 e12 e16 e04 e35 e05 e34 e26 e03 e25 e46 e23 e36 e02 e06 e24 n0 n1 n2 n3 n4 n5 n6 n7 n8
  have s (i j : Fin 7) : x i - x j = -(x j - x i) := (neg_sub _ _).symm
  simp only [exceptions, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Condition.Holds,
    isZero_iff, isNeg_iff, isPos_iff, isNonneg_iff, isNonpos_iff, Key.val, e01, e12, e16, e04, e35, e05, e34, e26, e03, e25, e46, e23, e36, e02, e06, e24,
    n0, n1, n2, n3, n4, n5, n6, n7, n8]
  have e {i j k l : Fin 7} (h : ⟪x i - x j, x k - x l⟫ = 0) : ⟪x j - x i, x l - x k⟫ = 0 := by rw [s j i, s l k, inner_neg_neg, h]
  have c {i j : Fin 7} {t : ℕ} : ⟪x i - x j, N t⟫ = ⟪N t, x i - x j⟫ := real_inner_comm _ _
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [s 1 2, inner_neg_right] at h; linarith
  · rw [s 1 6, inner_neg_right] at h; linarith
  · rw [s 1 2, s 1 6, inner_neg_neg] at h; linarith
  · obtain ⟨h01, h25, h26, h46, h12, hD⟩ := h
    exact S2.s2_level (ofCore G) (e h25) (e h26) (e h46) (by rw [hF, s 6 2, inner_neg_right, real_inner_comm, neg_eq_zero]; exact hD) (e h01)
      (by rw [hF, real_inner_comm]; exact h12)
  · rw [c] at h; exact absurd hr (not_lt.2 h)
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
    exact T24.Wall.hasInwardMotion_of_wall rfl hS h1 h2 h5 h12 h9 h8 h4 h11 h10 h14 h13 h3 h7 h17 h16 h6 h15 h18

/-- The facets show which faces the solid has. -/
theorem realizesFaces_of_fac (F : S0xFac 9 s0x_S24 x) : RealizesFaces x (sevenTypeFaces 23) := by
  have h : ∀ f ∈ sevenTypeFaces 23, ∃ t : Fin 9, s0x_S24 t = f := by decide +kernel
  intro f hf
  obtain ⟨t, rfl⟩ := h f hf
  have e (v : ℝ³) : (AffineMap.const ℝ ℝ³ (F.f t 0) + (innerₛₗ ℝ (F.N t)).toAffineMap) v = F.f t v := by
    have := F.hN t v 0
    rw [sub_zero] at this
    show F.f t 0 + ⟪F.N t, v⟫ = _
    linarith
  exact ⟨_, fun i => ⟨fun hi => (e _).trans (F.zero t i hi), fun hi => (e _).trans_lt (F.neg t i hi)⟩⟩

/-- **Type 24 on `OB1`**, `3` further than `6` from the face `012`: an inward motion. -/
theorem hasInwardMotion_of_ob1 (F : S0xFac 9 s0x_S24 x) (hO : OB1 x) (hr : ⟪F.N 0, x 3 - x 6⟫ < 0) :
    HasInwardMotion (univ.image x) := by
  refine H24.SAT.hasInwardMotion_of_exceptions (fun {y N} hy hS => ?_) (realizesFaces_of_fac F)
  rcases hy with rfl | rfl
  · exact exceptions_motion hS hO (beyond_of_fac hS F hr)
  · have e : ∀ (t : Fin 9) (i j : Fin 7), ⟪(mirFac F).N t, mir (x i) - mir (x j)⟫ = ⟪F.N t, x i - x j⟫ := fun t i j => by
      rw [← mir_sub]; exact mir_inner _ _
    refine exceptions_motion hS ?_ (beyond_of_fac hS (mirFac F) ((e 0 3 6).trans_lt hr))
    unfold OB1
    simp only [← mir_sub, mir_inner]
    exact hO

end Minimality.H24.Obt

