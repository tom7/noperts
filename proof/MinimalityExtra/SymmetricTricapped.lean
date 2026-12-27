module

public import MinimalityExtra.ThirdTurn
public import MinimalityExtra.MirrorSolid
import Mathlib.Analysis.Convex.Combination
import MinimalityExtra.SymmetryLimit

/-!
# A symmetric tetrahedron with three capped faces

The hub is `0`, the base is `1 2 3`, and the caps are `4` on `012`, `5` on `023`, `6` on `013`. The
pairs that are not edges are `45`, `46`, `56`, `34`, `15`, `26`. A symmetry maps them to each other. So it fixes
`0` and permutes `1, 2, 3`. A transposition is a mirror with three vertices in it, and a 3-cycle is a third
turn. In both cases two caps are swapped or permuted, and the segment between two caps runs through the
interior.
-/

@[expose] public section

namespace MinimalityExtra.SymmetricTricapped

open scoped RealInnerProductSpace
open Finset Equiv Minimality

/-- The points with labels in `f` are a face. -/
def Face (x : Fin 7 → ℝ³) (f : Finset (Fin 7)) : Prop :=
  ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, ∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)

/-- Some supporting plane, not one that contains all points, contains `x i` and `x j`. -/
def Edge (x : Fin 7 → ℝ³) (i j : Fin 7) : Prop :=
  ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, (∀ k, φ (x k) ≤ 0) ∧ φ (x i) = 0 ∧ φ (x j) = 0 ∧ ∃ k, φ (x k) < 0

theorem aff4 (φ : ℝ³ →ᵃ[ℝ] ℝ) {a b c d : ℝ} (h : a + b + c + d = 1) (p q r s : ℝ³) :
    φ (a • p + b • q + c • r + d • s) = a * φ p + b * φ q + c * φ r + d * φ s := by
  have e : ∀ y, φ y = φ.linear y + φ 0 := fun y => congrFun φ.decomp y
  rw [e (a • p + b • q + c • r + d • s), e p, e q, e r, e s]
  simp only [map_add, map_smul, smul_eq_mul]
  linear_combination -(φ 0) * h

variable {x : Fin 7 → ℝ³}

theorem Face.vertex {f₁ f₂ f₃ : Finset (Fin 7)} (h₁ : Face x f₁) (h₂ : Face x f₂) (h₃ : Face x f₃)
    {i : Fin 7} (hi : i ∈ f₁ ∧ i ∈ f₂ ∧ i ∈ f₃) (hj : ∀ j, j ≠ i → j ∉ f₁ ∨ j ∉ f₂ ∨ j ∉ f₃) :
    ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x i) = 0 ∧ ∀ j, j ≠ i → φ (x j) < 0 := by
  obtain ⟨φ₁, h₁⟩ := h₁
  obtain ⟨φ₂, h₂⟩ := h₂
  obtain ⟨φ₃, h₃⟩ := h₃
  have le : ∀ {f : Finset (Fin 7)} {φ : ℝ³ →ᵃ[ℝ] ℝ},
      (∀ i, (i ∈ f → φ (x i) = 0) ∧ (i ∉ f → φ (x i) < 0)) → ∀ j, φ (x j) ≤ 0 := by
    intro f φ h j
    by_cases hj : j ∈ f
    exacts [((h j).1 hj).le, ((h j).2 hj).le]
  refine ⟨φ₁ + φ₂ + φ₃, ?_, fun j h => ?_⟩
  · simp only [FunLike.coe_add, Pi.add_apply, (h₁ i).1 hi.1, (h₂ i).1 hi.2.1, (h₃ i).1 hi.2.2, add_zero]
  · simp only [FunLike.coe_add, Pi.add_apply]
    have l₁ := le h₁ j
    have l₂ := le h₂ j
    have l₃ := le h₃ j
    rcases hj j h with t | t | t
    · linarith [(h₁ j).2 t]
    · linarith [(h₂ j).2 t]
    · linarith [(h₃ j).2 t]

theorem convexIndependent_of_vertex
    (h : ∀ i, ∃ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x i) = 0 ∧ ∀ j, j ≠ i → φ (x j) < 0) : ConvexIndependent ℝ x := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨φ, h0, h1⟩ := h i
  have : convexHull ℝ (x '' (s \ {i})) ⊆ φ ⁻¹' Set.Iio 0 := by
    refine convexHull_min ?_ ((convex_Iio 0).affine_preimage φ)
    rintro _ ⟨j, hj, rfl⟩
    exact h1 j hj.2
  have := this hi
  rw [Set.mem_preimage, h0] at this
  exact lt_irrefl _ this

/-- Barycentric coordinates of all points in the tetrahedron `0123`. -/
theorem exists_coord (h123 : Face x {1, 2, 3}) (h014 : Face x {0, 1, 4}) (h124 : Face x {1, 2, 4})
    (y : ℝ³) : ∃ a b c d : ℝ, a + b + c + d = 1 ∧ y = a • x 0 + b • x 1 + c • x 2 + d • x 3 := by
  obtain ⟨φ, hφ⟩ := h123
  obtain ⟨ψ, hψ⟩ := h014
  obtain ⟨χ, hχ⟩ := h124
  have li : LinearIndependent ℝ ![x 1 - x 0, x 2 - x 0, x 3 - x 0] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have key : ∀ θ : ℝ³ →ᵃ[ℝ] ℝ, g 0 * (θ (x 1) - θ (x 0)) + g 1 * (θ (x 2) - θ (x 0)) +
        g 2 * (θ (x 3) - θ (x 0)) = 0 := by
      intro θ
      have e : ∀ a b : ℝ³, θ a - θ b = θ.linear (a - b) := fun a b => (θ.linear_apply_vsub a b).symm
      rw [e, e, e, ← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_smul,
        ← map_add, ← map_add, hg, map_zero]
    have k1 := key φ
    have k2 := key χ
    have k3 := key ψ
    rw [(hφ 1).1 (by decide), (hφ 2).1 (by decide), (hφ 3).1 (by decide)] at k1
    rw [(hχ 1).1 (by decide), (hχ 2).1 (by decide)] at k2
    rw [(hψ 0).1 (by decide), (hψ 1).1 (by decide)] at k3
    have n1 := (hφ 0).2 (by decide)
    have n2 := (hχ 3).2 (by decide)
    have n3 := (hψ 2).2 (by decide)
    have s : g 0 + g 1 + g 2 = 0 := by
      have : (g 0 + g 1 + g 2) * φ (x 0) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right n1.ne
    have g2 : g 2 = 0 := by
      have : g 2 * χ (x 3) = 0 := by linear_combination k2 + χ (x 0) * s
      exact (mul_eq_zero.1 this).resolve_right n2.ne
    have g1 : g 1 = 0 := by
      have : g 1 * ψ (x 2) = 0 := by rw [g2] at k3; linarith
      exact (mul_eq_zero.1 this).resolve_right n3.ne
    intro i
    fin_cases i
    · change g 0 = 0; linarith
    · exact g1
    · exact g2
  have hs := li.span_eq_top_of_card_eq_finrank (by simp)
  have : y - x 0 ∈ Submodule.span ℝ (Set.range ![x 1 - x 0, x 2 - x 0, x 3 - x 0]) := by
    rw [hs]; trivial
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw
  refine ⟨1 - w 0 - w 1 - w 2, w 0, w 1, w 2, by ring, ?_⟩
  rw [← sub_add_cancel y (x 0), ← hw]
  module

/-- The signs of the coordinates `a, b, c, d` of a cap. The first is for the hub, the last for the vertex
opposite to the cap. The other arguments are the values of the functionals of four faces. -/
theorem cap_signs {a b c d f0 g1 g2 h1 h2 k0 k1 : ℝ} (e1 : a * f0 < 0) (hf : f0 < 0)
    (e2 : c * g1 + d * g2 = 0) (hg1 : g1 < 0) (hg2 : g2 < 0)
    (e3 : b * h1 + d * h2 = 0) (hh1 : h1 < 0) (hh2 : h2 < 0)
    (e4 : a * k0 + d * k1 = 0) (hk0 : k0 < 0) (hk1 : k1 < 0) : 0 < a ∧ 0 < b ∧ 0 < c ∧ d < 0 := by
  have ha : 0 < a := by by_contra h; nlinarith only [e1, hf, h]
  have hd : d < 0 := by by_contra h; nlinarith only [e4, hk1, h, mul_pos_of_neg_of_neg (neg_lt_zero.2 ha) hk0]
  have hc : 0 < c := by by_contra h; nlinarith only [e2, hg1, h, mul_pos_of_neg_of_neg hd hg2]
  have hb : 0 < b := by by_contra h; nlinarith only [e3, hh1, h, mul_pos_of_neg_of_neg hd hh2]
  exact ⟨ha, hb, hc, hd⟩

/-- Two caps, with coordinates `a, p, q, r` and `a', p', q', r'`, on no common supporting plane. -/
theorem two_caps {a p q r a' p' q' r' u v f0 f1 f2 f3 : ℝ} (ha : 0 < a) (hp : p < 0) (hq : 0 < q)
    (hr : 0 < r) (ha' : 0 < a') (hq' : q' < 0) (hr' : 0 < r') (hu : u < 0)
    (e : p * u + q * v = 0) (e' : p' * u + q' * v < 0) (h0 : f0 ≤ 0) (h1 : f1 ≤ 0) (h2 : f2 ≤ 0)
    (h3 : f3 ≤ 0) (z : a * f0 + p * f1 + q * f2 + r * f3 = 0)
    (z' : a' * f0 + p' * f1 + q' * f2 + r' * f3 = 0) : f0 = 0 ∧ f1 = 0 ∧ f2 = 0 ∧ f3 = 0 := by
  have d : 0 < q * p' - p * q' := by
    have : (q * p' - p * q') * u < 0 := by
      have := mul_neg_of_pos_of_neg hq e'
      linear_combination this - q' * e
    by_contra h
    linarith only [this, mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) hu.le]
  have hpq : 0 < p * q' := mul_pos_of_neg_of_neg hp hq'
  have hs : 0 < p' * q + p * q' := by linarith
  have ht : 0 < -(2 * p * q) := by linarith only [mul_pos_of_neg_of_neg hp (neg_lt_zero.2 hq)]
  have c0 : 0 < (p' * q + p * q') * a + -(2 * p * q) * a' := by positivity
  have c3 : 0 < (p' * q + p * q') * r + -(2 * p * q) * r' := by positivity
  have c1 : 0 < -p * (q * p' - p * q') := mul_pos (neg_pos.2 hp) d
  have c2 : 0 < q * (q * p' - p * q') := mul_pos hq d
  have s : ((p' * q + p * q') * a + -(2 * p * q) * a') * f0 + (-p * (q * p' - p * q')) * f1 +
      (q * (q * p' - p * q')) * f2 + ((p' * q + p * q') * r + -(2 * p * q) * r') * f3 = 0 := by
    linear_combination (p' * q + p * q') * z + -(2 * p * q) * z'
  have t0 := mul_nonpos_of_nonneg_of_nonpos c0.le h0
  have t1 := mul_nonpos_of_nonneg_of_nonpos c1.le h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos c2.le h2
  have t3 := mul_nonpos_of_nonneg_of_nonpos c3.le h3
  exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left c0.ne', (mul_eq_zero.1 (by linarith)).resolve_left c1.ne',
    (mul_eq_zero.1 (by linarith)).resolve_left c2.ne', (mul_eq_zero.1 (by linarith)).resolve_left c3.ne'⟩

/-- The pairs that are not edges. -/
def N (i j : Fin 7) : Prop :=
  (i, j) ∈ ([(4, 5), (5, 4), (4, 6), (6, 4), (5, 6), (6, 5), (3, 4), (4, 3), (1, 5), (5, 1), (2, 6),
    (6, 2)] : List (Fin 7 × Fin 7))

instance : DecidableRel N := fun i j => by unfold N; infer_instance

/-- The faces. -/
abbrev fs : List (Finset (Fin 7)) :=
  [{0, 1, 4}, {0, 1, 6}, {0, 2, 4}, {0, 2, 5}, {0, 3, 5}, {0, 3, 6}, {1, 2, 3}, {1, 2, 4}, {1, 3, 6},
    {2, 3, 5}]

theorem Edge.symm {i j : Fin 7} (h : Edge x i j) : Edge x j i := by
  obtain ⟨φ, h, h1, h2, h3⟩ := h
  exact ⟨φ, h, h2, h1, h3⟩

theorem edge_of_not_N (H : ∀ f ∈ fs, Face x f) {i j : Fin 7} (h : ¬ N i j) : Edge x i j := by
  have key : ∀ i j : Fin 7, ¬ N i j → ∃ f ∈ fs, i ∈ f ∧ j ∈ f ∧ ∃ k, k ∉ f := by decide
  obtain ⟨f, hf, hi, hj, k, hk⟩ := key i j h
  obtain ⟨φ, hφ⟩ := H f hf
  refine ⟨φ, fun l => ?_, (hφ i).1 hi, (hφ j).1 hj, k, (hφ k).2 hk⟩
  by_cases hl : l ∈ f
  exacts [((hφ l).1 hl).le, ((hφ l).2 hl).le]

theorem not_edge_of_N (H : ∀ f ∈ fs, Face x f) {i j : Fin 7} (h : N i j) : ¬ Edge x i j := by
  have C := exists_coord (H {1, 2, 3} (by decide)) (H {0, 1, 4} (by decide)) (H {1, 2, 4} (by decide))
  obtain ⟨a, b, c, d, s4, e4⟩ := C (x 4)
  obtain ⟨a', b', c', d', s5, e5⟩ := C (x 5)
  obtain ⟨a'', b'', c'', d'', s6, e6⟩ := C (x 6)
  have v4 : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 4) = a * φ (x 0) + b * φ (x 1) + c * φ (x 2) + d * φ (x 3) :=
    fun φ => by rw [← aff4 φ s4, ← e4]
  have v5 : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 5) = a' * φ (x 0) + b' * φ (x 1) + c' * φ (x 2) + d' * φ (x 3) :=
    fun φ => by rw [← aff4 φ s5, ← e5]
  have v6 : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ,
      φ (x 6) = a'' * φ (x 0) + b'' * φ (x 1) + c'' * φ (x 2) + d'' * φ (x 3) :=
    fun φ => by rw [← aff4 φ s6, ← e6]
  obtain ⟨A, hA⟩ := H {1, 2, 3} (by decide)
  obtain ⟨f014, h014⟩ := H {0, 1, 4} (by decide)
  obtain ⟨f016, h016⟩ := H {0, 1, 6} (by decide)
  obtain ⟨f024, h024⟩ := H {0, 2, 4} (by decide)
  obtain ⟨f025, h025⟩ := H {0, 2, 5} (by decide)
  obtain ⟨f035, h035⟩ := H {0, 3, 5} (by decide)
  obtain ⟨f036, h036⟩ := H {0, 3, 6} (by decide)
  obtain ⟨f124, h124⟩ := H {1, 2, 4} (by decide)
  obtain ⟨f136, h136⟩ := H {1, 3, 6} (by decide)
  obtain ⟨f235, h235⟩ := H {2, 3, 5} (by decide)
  have A1 := (hA 1).1 (by decide)
  have A2 := (hA 2).1 (by decide)
  have A3 := (hA 3).1 (by decide)
  have A0 := (hA 0).2 (by decide)
  obtain ⟨p1, p2, p3, p4⟩ : 0 < a ∧ 0 < b ∧ 0 < c ∧ d < 0 := by
    have q0 := (hA 4).2 (by decide)
    have q1 := (h014 4).1 (by decide)
    have q2 := (h024 4).1 (by decide)
    have q3 := (h124 4).1 (by decide)
    rw [v4, A1, A2, A3] at q0
    rw [v4, (h014 0).1 (by decide), (h014 1).1 (by decide)] at q1
    rw [v4, (h024 0).1 (by decide), (h024 2).1 (by decide)] at q2
    rw [v4, (h124 1).1 (by decide), (h124 2).1 (by decide)] at q3
    exact cap_signs (by linarith) A0 (by linarith) ((h014 2).2 (by decide)) ((h014 3).2 (by decide))
      (by linarith) ((h024 1).2 (by decide)) ((h024 3).2 (by decide))
      (by linarith) ((h124 0).2 (by decide)) ((h124 3).2 (by decide))
  obtain ⟨q1, q2, q3, q4⟩ : 0 < a' ∧ 0 < c' ∧ 0 < d' ∧ b' < 0 := by
    have q0 := (hA 5).2 (by decide)
    have q1 := (h025 5).1 (by decide)
    have q2 := (h035 5).1 (by decide)
    have q3 := (h235 5).1 (by decide)
    rw [v5, A1, A2, A3] at q0
    rw [v5, (h025 0).1 (by decide), (h025 2).1 (by decide)] at q1
    rw [v5, (h035 0).1 (by decide), (h035 3).1 (by decide)] at q2
    rw [v5, (h235 2).1 (by decide), (h235 3).1 (by decide)] at q3
    exact cap_signs (by linarith) A0 (by linarith) ((h025 3).2 (by decide)) ((h025 1).2 (by decide))
      (by linarith) ((h035 2).2 (by decide)) ((h035 1).2 (by decide))
      (by linarith) ((h235 0).2 (by decide)) ((h235 1).2 (by decide))
  obtain ⟨r1, r2, r3, r4⟩ : 0 < a'' ∧ 0 < b'' ∧ 0 < d'' ∧ c'' < 0 := by
    have q0 := (hA 6).2 (by decide)
    have q1 := (h016 6).1 (by decide)
    have q2 := (h036 6).1 (by decide)
    have q3 := (h136 6).1 (by decide)
    rw [v6, A1, A2, A3] at q0
    rw [v6, (h016 0).1 (by decide), (h016 1).1 (by decide)] at q1
    rw [v6, (h036 0).1 (by decide), (h036 3).1 (by decide)] at q2
    rw [v6, (h136 1).1 (by decide), (h136 3).1 (by decide)] at q3
    exact cap_signs (by linarith) A0 (by linarith) ((h016 3).2 (by decide)) ((h016 2).2 (by decide))
      (by linarith) ((h036 1).2 (by decide)) ((h036 2).2 (by decide))
      (by linarith) ((h136 0).2 (by decide)) ((h136 2).2 (by decide))
  -- a plane through the hub and the base contains everything
  have base : ∀ φ : ℝ³ →ᵃ[ℝ] ℝ, φ (x 0) = 0 → φ (x 1) = 0 → φ (x 2) = 0 → φ (x 3) = 0 →
      ¬ ∃ k, φ (x k) < 0 := by
    rintro φ h0 h1 h2 h3 ⟨k, hk⟩
    have w4 := v4 φ
    have w5 := v5 φ
    have w6 := v6 φ
    rw [h0, h1, h2, h3] at w4 w5 w6
    fin_cases k <;> simp at hk <;> linarith
  -- a cap and the opposite vertex
  have opp : ∀ {a b c f0 f1 f2 : ℝ}, 0 < a → 0 < b → 0 < c → f0 ≤ 0 → f1 ≤ 0 → f2 ≤ 0 →
      a * f0 + b * f1 + c * f2 = 0 → f0 = 0 ∧ f1 = 0 ∧ f2 = 0 := by
    intro a b c f0 f1 f2 ha hb hc h0 h1 h2 h
    have t0 := mul_nonpos_of_nonneg_of_nonpos ha.le h0
    have t1 := mul_nonpos_of_nonneg_of_nonpos hb.le h1
    have t2 := mul_nonpos_of_nonneg_of_nonpos hc.le h2
    exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left ha.ne',
      (mul_eq_zero.1 (by linarith)).resolve_left hb.ne', (mul_eq_zero.1 (by linarith)).resolve_left hc.ne'⟩
  have n34 : ¬ Edge x 3 4 := by
    rintro ⟨φ, le, h3, h4, hk⟩
    rw [v4, h3] at h4
    obtain ⟨h0, h1, h2⟩ := opp p1 p2 p3 (le 0) (le 1) (le 2) (by linarith)
    exact base φ h0 h1 h2 h3 hk
  have n15 : ¬ Edge x 1 5 := by
    rintro ⟨φ, le, h1, h5, hk⟩
    rw [v5, h1] at h5
    obtain ⟨h0, h2, h3⟩ := opp q1 q2 q3 (le 0) (le 2) (le 3) (by linarith)
    exact base φ h0 h1 h2 h3 hk
  have n26 : ¬ Edge x 2 6 := by
    rintro ⟨φ, le, h2, h6, hk⟩
    rw [v6, h2] at h6
    obtain ⟨h0, h1, h3⟩ := opp r1 r2 r3 (le 0) (le 1) (le 3) (by linarith)
    exact base φ h0 h1 h2 h3 hk
  -- two caps
  have n56 : ¬ Edge x 5 6 := by
    rintro ⟨φ, le, h5, h6, hk⟩
    have k5 := (h035 5).1 (by decide)
    have k6 := (h035 6).2 (by decide)
    rw [v5, (h035 0).1 (by decide), (h035 3).1 (by decide)] at k5
    rw [v6, (h035 0).1 (by decide), (h035 3).1 (by decide)] at k6
    rw [v5] at h5
    rw [v6] at h6
    obtain ⟨h0, h1, h2, h3⟩ := two_caps (u := f035 (x 1)) (v := f035 (x 2)) q1 q4 q2 q3 r1 r4 r3
      ((h035 1).2 (by decide)) (by linarith) (by linarith) (le 0) (le 1) (le 2) (le 3) h5 h6
    exact base φ h0 h1 h2 h3 hk
  have n46 : ¬ Edge x 4 6 := by
    rintro ⟨φ, le, h5, h6, hk⟩
    have k5 := (h014 4).1 (by decide)
    have k6 := (h014 6).2 (by decide)
    rw [v4, (h014 0).1 (by decide), (h014 1).1 (by decide)] at k5
    rw [v6, (h014 0).1 (by decide), (h014 1).1 (by decide)] at k6
    rw [v4] at h5
    rw [v6] at h6
    obtain ⟨h0, h3, h2, h1⟩ := two_caps (p' := d'') (u := f014 (x 3)) (v := f014 (x 2)) p1 p4 p3 p2 r1 r4 r2
      ((h014 3).2 (by decide)) (by linarith) (by linarith) (le 0) (le 3) (le 2) (le 1)
      (by linarith) (by linarith)
    exact base φ h0 h1 h2 h3 hk
  have n45 : ¬ Edge x 4 5 := by
    rintro ⟨φ, le, h5, h6, hk⟩
    have k5 := (h024 4).1 (by decide)
    have k6 := (h024 5).2 (by decide)
    rw [v4, (h024 0).1 (by decide), (h024 2).1 (by decide)] at k5
    rw [v5, (h024 0).1 (by decide), (h024 2).1 (by decide)] at k6
    rw [v4] at h5
    rw [v5] at h6
    obtain ⟨h0, h3, h1, h2⟩ := two_caps (p' := d') (u := f024 (x 3)) (v := f024 (x 1)) p1 p4 p2 p3 q1 q4 q2
      ((h024 3).2 (by decide)) (by linarith) (by linarith) (le 0) (le 3) (le 1) (le 2)
      (by linarith) (by linarith)
    exact base φ h0 h1 h2 h3 hk
  have key : ∀ i j, N i j → (i = 3 ∧ j = 4 ∨ i = 1 ∧ j = 5 ∨ i = 2 ∧ j = 6 ∨ i = 5 ∧ j = 6 ∨
      i = 4 ∧ j = 6 ∨ i = 4 ∧ j = 5) ∨ (j = 3 ∧ i = 4 ∨ j = 1 ∧ i = 5 ∨ j = 2 ∧ i = 6 ∨ j = 5 ∧ i = 6 ∨
      j = 4 ∧ i = 6 ∨ j = 4 ∧ i = 5) := by decide
  rcases key i j h with t | t <;>
    rcases t with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [n34, n15, n26, n56, n46, n45, fun h => n34 h.symm, fun h => n15 h.symm, fun h => n26 h.symm,
    fun h => n56 h.symm, fun h => n46 h.symm, fun h => n45 h.symm]

/-- The segment between two vertices that are not joined by an edge runs through the interior. -/
theorem midpoint_mem_interior (hne : (interior (convexHull ℝ (Set.range x))).Nonempty) {i j : Fin 7}
    (h : ¬ Edge x i j) : midpoint ℝ (x i) (x j) ∈ interior (convexHull ℝ (Set.range x)) := by
  by_contra hm
  have hc := convex_convexHull ℝ (Set.range x)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hm
  have le : ∀ y ∈ convexHull ℝ (Set.range x), f y ≤ f (midpoint ℝ (x i) (x j)) := by
    intro y hy
    have h1 : y ∈ closure (interior (convexHull ℝ (Set.range x))) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure hy
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) h1
  have le' : ∀ k, f (x k) ≤ f (midpoint ℝ (x i) (x j)) := fun k =>
    le _ (subset_convexHull ℝ _ ⟨k, rfl⟩)
  have e : f (midpoint ℝ (x i) (x j)) = (1 / 2) * f (x i) + (1 / 2) * f (x j) := by
    rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul]; norm_num; ring
  have li := le' i
  have lj := le' j
  apply h
  refine ⟨f.toLinearMap.toAffineMap - AffineMap.const ℝ ℝ³ (f (midpoint ℝ (x i) (x j))), ?_, ?_, ?_, ?_⟩
  · intro k; simpa using le' k
  · simp only [FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply,
      ContinuousLinearMap.coe_coe]
    linarith
  · simp only [FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply,
      ContinuousLinearMap.coe_coe]
    linarith
  · by_contra hk
    push Not at hk
    obtain ⟨p, hp⟩ := hne
    have ge : convexHull ℝ (Set.range x) ⊆ {y | f (midpoint ℝ (x i) (x j)) ≤ f y} := by
      refine convexHull_min ?_ (convex_halfSpace_ge f.toLinearMap.isLinear _)
      rintro _ ⟨k, rfl⟩
      have := hk k
      simp only [FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, AffineMap.const_apply,
        ContinuousLinearMap.coe_coe] at this
      simpa using this
    exact absurd (hf p hp) (not_lt.2 (ge (interior_subset hp)))

theorem interior_nonempty (H : ∀ f ∈ fs, Face x f) :
    (interior (convexHull ℝ (Set.range x))).Nonempty := by
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top, eq_top_iff]
  intro y _
  obtain ⟨a, b, c, d, s, rfl⟩ := exists_coord (H {1, 2, 3} (by decide)) (H {0, 1, 4} (by decide))
    (H {1, 2, 4} (by decide)) y
  have m : ∀ i, x i ∈ affineSpan ℝ (Set.range x) := fun i => subset_affineSpan ℝ _ ⟨i, rfl⟩
  have t1 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem b (m 1) (m 0) (m 0)
  have t2 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem c (m 2) (m 0) t1
  have t3 := (affineSpan ℝ (Set.range x)).smul_vsub_vadd_mem d (m 3) (m 0) t2
  convert t3 using 1
  simp only [vsub_eq_sub, vadd_eq_add]
  rw [show a = 1 - b - c - d by linarith]
  module

/-- The symmetries of the list of pairs that are not edges. -/
theorem symmetries {s : Fin 7 → Fin 7} (hs : Function.Injective s) (h : ∀ i j, N i j → N (s i) (s j)) :
    s 0 = 0 ∧
    ((s 1 = 1 ∧ s 2 = 2 ∧ s 3 = 3 ∧ s 4 = 4 ∧ s 5 = 5 ∧ s 6 = 6) ∨
     (s 1 = 2 ∧ s 2 = 1 ∧ s 3 = 3 ∧ s 4 = 4 ∧ s 5 = 6 ∧ s 6 = 5) ∨
     (s 1 = 3 ∧ s 2 = 2 ∧ s 3 = 1 ∧ s 4 = 5 ∧ s 5 = 4 ∧ s 6 = 6) ∨
     (s 1 = 1 ∧ s 2 = 3 ∧ s 3 = 2 ∧ s 4 = 6 ∧ s 5 = 5 ∧ s 6 = 4) ∨
     (s 1 = 2 ∧ s 2 = 3 ∧ s 3 = 1 ∧ s 4 = 5 ∧ s 5 = 6 ∧ s 6 = 4) ∨
     (s 1 = 3 ∧ s 2 = 1 ∧ s 3 = 2 ∧ s 4 = 6 ∧ s 5 = 4 ∧ s 6 = 5)) := by
  have T : ∀ a b c : Fin 7, N a b → N b c → N a c →
      (a = 4 ∧ b = 5 ∧ c = 6) ∨ (a = 4 ∧ b = 6 ∧ c = 5) ∨ (a = 5 ∧ b = 4 ∧ c = 6) ∨
      (a = 6 ∧ b = 5 ∧ c = 4) ∨ (a = 5 ∧ b = 6 ∧ c = 4) ∨ (a = 6 ∧ b = 4 ∧ c = 5) := by decide
  have p4 : ∀ d : Fin 7, N d 4 → d ≠ 5 → d ≠ 6 → d = 3 := by decide
  have p5 : ∀ d : Fin 7, N d 5 → d ≠ 4 → d ≠ 6 → d = 1 := by decide
  have p6 : ∀ d : Fin 7, N d 6 → d ≠ 4 → d ≠ 5 → d = 2 := by decide
  have p0 : ∀ d : Fin 7, d ≠ 1 → d ≠ 2 → d ≠ 3 → d ≠ 4 → d ≠ 5 → d ≠ 6 → d = 0 := by
    intro d; fin_cases d <;> simp
  have ne : ∀ i j : Fin 7, i ≠ j → s i ≠ s j := fun i j h => hs.ne h
  have n34 := h 3 4 (by decide)
  have n15 := h 1 5 (by decide)
  have n26 := h 2 6 (by decide)
  have d35 := ne 3 5 (by decide)
  have d36 := ne 3 6 (by decide)
  have d14 := ne 1 4 (by decide)
  have d16 := ne 1 6 (by decide)
  have d24 := ne 2 4 (by decide)
  have d25 := ne 2 5 (by decide)
  have e1 := ne 0 1 (by decide)
  have e2 := ne 0 2 (by decide)
  have e3 := ne 0 3 (by decide)
  have e4 := ne 0 4 (by decide)
  have e5 := ne 0 5 (by decide)
  have e6 := ne 0 6 (by decide)
  rcases T _ _ _ (h 4 5 (by decide)) (h 5 6 (by decide)) (h 4 6 (by decide)) with
    ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ | ⟨a4, a5, a6⟩ <;>
    rw [a4] at n34 d14 d24 e4 <;> rw [a5] at n15 d35 d25 e5 <;> rw [a6] at n26 d36 d16 e6
  · have a3 := p4 _ n34 d35 d36
    have a1 := p5 _ n15 d14 d16
    have a2 := p6 _ n26 d24 d25
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e1 e2 e3 e4 e5 e6, by simp [a1, a2, a3, a4, a5, a6]⟩
  · have a3 := p4 _ n34 d36 d35
    have a1 := p6 _ n15 d14 d16
    have a2 := p5 _ n26 d24 d25
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e2 e1 e3 e4 e6 e5, by simp [a1, a2, a3, a4, a5, a6]⟩
  · have a3 := p5 _ n34 d35 d36
    have a1 := p4 _ n15 d14 d16
    have a2 := p6 _ n26 d25 d24
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e3 e2 e1 e5 e4 e6, by simp [a1, a2, a3, a4, a5, a6]⟩
  · have a3 := p6 _ n34 d36 d35
    have a1 := p5 _ n15 d16 d14
    have a2 := p4 _ n26 d25 d24
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e1 e3 e2 e6 e5 e4, by simp [a1, a2, a3, a4, a5, a6]⟩
  · have a3 := p5 _ n34 d36 d35
    have a1 := p6 _ n15 d16 d14
    have a2 := p4 _ n26 d24 d25
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e3 e1 e2 e6 e4 e5, by simp [a1, a2, a3, a4, a5, a6]⟩
  · have a3 := p6 _ n34 d35 d36
    have a1 := p4 _ n15 d16 d14
    have a2 := p5 _ n26 d25 d24
    rw [a1] at e1; rw [a2] at e2; rw [a3] at e3
    exact ⟨p0 _ e2 e3 e1 e5 e6 e4, by simp [a1, a2, a3, a4, a5, a6]⟩

/-- A vector perpendicular to `a` and `b` is a multiple of `a × b`. -/
theorem smul_eq_of_perp {a b n : ℝ³} (h1 : ⟪n, a⟫ = 0) (h2 : ⟪n, b⟫ = 0) :
    ⟪cross a b, cross a b⟫ • n = ⟪n, cross a b⟫ • cross a b := by
  have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e] at h1 h2
  have c0 : cross a b 0 = a 1 * b 2 - a 2 * b 1 := by simp [cross]
  have c1 : cross a b 1 = a 2 * b 0 - a 0 * b 2 := by simp [cross]
  have c2 : cross a b 2 = a 0 * b 1 - a 1 * b 0 := by simp [cross]
  ext i
  fin_cases i <;> simp only [e, c0, c1, c2, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk]
  · linear_combination ((b 1 * (a 0 * b 1 - a 1 * b 0) - b 2 * (a 2 * b 0 - a 0 * b 2))) * h1 +
      ((a 2 * (a 2 * b 0 - a 0 * b 2) - a 1 * (a 0 * b 1 - a 1 * b 0))) * h2
  · linear_combination ((b 2 * (a 1 * b 2 - a 2 * b 1) - b 0 * (a 0 * b 1 - a 1 * b 0))) * h1 +
      ((a 0 * (a 0 * b 1 - a 1 * b 0) - a 2 * (a 1 * b 2 - a 2 * b 1))) * h2
  · linear_combination ((b 0 * (a 2 * b 0 - a 0 * b 2) - b 1 * (a 1 * b 2 - a 2 * b 1))) * h1 +
      ((a 1 * (a 1 * b 2 - a 2 * b 1) - a 0 * (a 2 * b 0 - a 0 * b 2))) * h2

theorem cross_ne_zero (hx : ConvexIndependent ℝ x) : cross (x 1 - x 0) (x 2 - x 0) ≠ 0 := by
  intro h
  have ext := ThirdTurn.ne_combo hx
  have h01 : x 1 - x 0 ≠ 0 := fun h => absurd (hx.injective (sub_eq_zero.1 h)) (by decide)
  have hp := real_inner_self_pos.2 h01
  obtain ⟨t, ht⟩ : ∃ t : ℝ, x 2 - x 0 = t • (x 1 - x 0) := by
    refine ⟨⟪x 1 - x 0, x 2 - x 0⟫ / ⟪x 1 - x 0, x 1 - x 0⟫, ?_⟩
    generalize x 1 - x 0 = a at *
    generalize x 2 - x 0 = b at *
    have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have c0 : a 1 * b 2 - a 2 * b 1 = 0 := by have := congrArg (fun z : ℝ³ => z 0) h; simpa [cross] using this
    have c1 : a 2 * b 0 - a 0 * b 2 = 0 := by have := congrArg (fun z : ℝ³ => z 1) h; simpa [cross] using this
    have c2 : a 0 * b 1 - a 1 * b 0 = 0 := by have := congrArg (fun z : ℝ³ => z 2) h; simpa [cross] using this
    have k : ⟪a, a⟫ • b = ⟪a, b⟫ • a := by
      ext i
      fin_cases i <;> simp only [e, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination a 2 * c1 - a 1 * c2
      · linear_combination a 0 * c2 - a 2 * c0
      · linear_combination a 1 * c0 - a 0 * c1
    rw [div_eq_inv_mul, mul_smul, ← k, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have e2 : x 2 = (1 - t) • x 0 + t • x 1 := by
    rw [← sub_add_cancel (x 2) (x 0), ht]; module
  rcases lt_or_ge t 0 with h0 | h0
  · refine ext 0 1 2 2 2 (by decide) (by decide) (by decide) (by decide) (-t / (1 - t)) (1 / (1 - t)) 0 0
      (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith)) le_rfl le_rfl ?_ ?_
    · field_simp [show 1 - t ≠ 0 by linarith]; ring
    · have : 1 - t ≠ 0 := by linarith
      rw [e2]; match_scalars <;> field_simp <;> ring
  rcases le_or_gt t 1 with h1 | h1
  · exact ext 2 0 1 1 1 (by decide) (by decide) (by decide) (by decide) (1 - t) t 0 0 (by linarith) h0
      le_rfl le_rfl (by ring) (by rw [e2]; module)
  · refine ext 1 0 2 2 2 (by decide) (by decide) (by decide) (by decide) (1 - 1 / t) (1 / t) 0 0
      (by rw [sub_nonneg, div_le_one (by linarith)]; exact h1.le) (by positivity) le_rfl le_rfl (by ring) ?_
    have : t ≠ 0 := by linarith
    rw [e2]; match_scalars <;> field_simp <;> ring

/-- An isometry that fixes `x 0, x 1, x 2` and swaps `x 3, x 4` and `x 5, x 6` is a mirror. -/
theorem isLocallyRupert_of_swap (hx : ConvexIndependent ℝ x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) (g0 : g (x 0) = x 0)
    (g1 : g (x 1) = x 1) (g2 : g (x 2) = x 2) (g3 : g (x 3) = x 4) (g5 : g (x 5) = x 6)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x))) :
    IsLocallyRupert (univ.image x) := by
  have key : ∀ p q r : ℝ³, g p = p → g q = r → ⟪q - r, p⟫ = (⟪q, q⟫ - ⟪r, r⟫) / 2 := by
    intro p q r hp hq
    have h1 : ‖r - p‖ = ‖q - p‖ := by
      have := g.dist_map q p
      rwa [hp, hq, dist_eq_norm, dist_eq_norm] at this
    have h2 : ⟪r - p, r - p⟫ = ⟪q - p, q - p⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1]
    simp only [inner_sub_left, inner_sub_right] at h2 ⊢
    rw [real_inner_comm r p, real_inner_comm q p] at h2
    linarith
  have hc := cross_ne_zero hx
  have hcp := real_inner_self_pos.2 hc
  obtain ⟨a, ha⟩ : ∃ a, a = x 3 - x 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = x 5 - x 6 := ⟨_, rfl⟩
  have a0 : a ≠ 0 := fun h => absurd (hx.injective (sub_eq_zero.1 (ha ▸ h))) (by decide)
  have b0 : b ≠ 0 := fun h => absurd (hx.injective (sub_eq_zero.1 (hb ▸ h))) (by decide)
  have k0 := key _ _ _ g0 g3
  have k1 := key _ _ _ g1 g3
  have k2 := key _ _ _ g2 g3
  have l0 := key _ _ _ g0 g5
  have l1 := key _ _ _ g1 g5
  have l2 := key _ _ _ g2 g5
  rw [← ha] at k0 k1 k2
  rw [← hb] at l0 l1 l2
  have pa := smul_eq_of_perp (n := a) (a := x 1 - x 0) (b := x 2 - x 0)
    (by rw [inner_sub_right, k0, k1, sub_self]) (by rw [inner_sub_right, k0, k2, sub_self])
  have pb := smul_eq_of_perp (n := b) (a := x 1 - x 0) (b := x 2 - x 0)
    (by rw [inner_sub_right, l0, l1, sub_self]) (by rw [inner_sub_right, l0, l2, sub_self])
  generalize cross (x 1 - x 0) (x 2 - x 0) = c at *
  have sa : ⟪a, c⟫ ≠ 0 := by
    intro h
    rw [h, zero_smul] at pa
    exact a0 ((smul_eq_zero.1 pa).resolve_left hcp.ne')
  obtain ⟨t, ht⟩ : ∃ t : ℝ, b = t • a := by
    refine ⟨⟪b, c⟫ / ⟪a, c⟫, ?_⟩
    have e : ⟪c, c⟫ • b = ⟪c, c⟫ • ((⟪b, c⟫ / ⟪a, c⟫) • a) := by
      rw [smul_comm, pa, pb, smul_smul, div_mul_cancel₀ _ sa]
    exact smul_right_injective _ hcp.ne' e
  have t0 : t ≠ 0 := by rintro rfl; exact b0 (by rw [ht, zero_smul])
  have ap := real_inner_self_pos.2 a0
  obtain ⟨r, hr⟩ : ∃ r, r = ‖a‖⁻¹ := ⟨_, rfl⟩
  have hra : r * r * ⟪a, a⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hr]
    have : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 a0
    field_simp
  have in3 : ⟪a, x 3⟫ - ⟪a, x 0⟫ = ⟪a, a⟫ / 2 := by
    rw [k0, ha]
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (x 3) (x 4)]
    ring
  have in5 : ⟪a, x 5⟫ - ⟪a, x 0⟫ = t * ⟪a, a⟫ / 2 := by
    have h : ⟪b, x 5⟫ - ⟪b, x 0⟫ = ⟪b, b⟫ / 2 := by
      rw [l0, hb]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm (x 5) (x 6)]
      ring
    rw [ht] at h
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real] at h
    apply mul_left_cancel₀ t0
    linarith only [h]
  refine MirrorThree.mirrorWithThreeVerticesIsLocallyRupert x (r • a) (r * ⟪a, x 0⟫) hx ?_ ?_ ?_ ?_ ?_ ?_ hm
  · rw [norm_smul, hr, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 a0)]
  · rw [real_inner_smul_left]
  · rw [real_inner_smul_left, k1, k0]
  · rw [real_inner_smul_left, k2, k0]
  · have : (2 * (⟪r • a, x 3⟫ - r * ⟪a, x 0⟫)) • r • a = a := by
      rw [smul_smul, real_inner_smul_left,
        show 2 * (r * ⟪a, x 3⟫ - r * ⟪a, x 0⟫) * r = r * r * ⟪a, a⟫ by
          linear_combination 2 * r * r * in3, hra, one_smul]
    rw [this, ha, sub_sub_cancel]
  · have : (2 * (⟪r • a, x 5⟫ - r * ⟪a, x 0⟫)) • r • a = b := by
      rw [smul_smul, real_inner_smul_left,
        show 2 * (r * ⟪a, x 5⟫ - r * ⟪a, x 0⟫) * r = t * (r * r * ⟪a, a⟫) by
          linear_combination 2 * r * r * in5, hra, mul_one, ht]
    rw [this, hb, sub_sub_cancel]

theorem isLocallyRupert_of_isometry (H : ∀ f ∈ fs, Face x f) (hinj : Function.Injective x)
    (g : ℝ³ →ᵃⁱ[ℝ] ℝ³) (hg : ∀ i, ∃ j, g (x i) = x j) (hne : ∃ i, g (x i) ≠ x i) :
    IsLocallyRupert (univ.image x) := by
  have hx : ConvexIndependent ℝ x := by
    apply convexIndependent_of_vertex
    have V := fun f₁ f₂ f₃ (h₁ : f₁ ∈ fs) (h₂ : f₂ ∈ fs) (h₃ : f₃ ∈ fs) (i : Fin 7) =>
      (H f₁ h₁).vertex (H f₂ h₂) (H f₃ h₃) (i := i)
    intro i
    fin_cases i
    · exact V {0, 1, 4} {0, 2, 5} {0, 3, 6} (by decide) (by decide) (by decide) 0 (by decide) (by decide)
    · exact V {1, 2, 3} {0, 1, 4} {1, 3, 6} (by decide) (by decide) (by decide) 1 (by decide) (by decide)
    · exact V {1, 2, 3} {0, 2, 4} {2, 3, 5} (by decide) (by decide) (by decide) 2 (by decide) (by decide)
    · exact V {1, 2, 3} {0, 3, 5} {1, 3, 6} (by decide) (by decide) (by decide) 3 (by decide) (by decide)
    · exact V {0, 1, 4} {0, 2, 4} {1, 2, 4} (by decide) (by decide) (by decide) 4 (by decide) (by decide)
    · exact V {0, 2, 5} {0, 3, 5} {2, 3, 5} (by decide) (by decide) (by decide) 5 (by decide) (by decide)
    · exact V {0, 1, 6} {0, 3, 6} {1, 3, 6} (by decide) (by decide) (by decide) 6 (by decide) (by decide)
  choose s hs using hg
  have sinj : Function.Injective s := by
    intro i j h
    apply hinj
    apply g.injective
    rw [hs, hs, h]
  have hN : ∀ i j, N i j → N (s i) (s j) := by
    intro i j h
    by_contra h'
    obtain ⟨φ, h1, h2, h3, k, hk⟩ := edge_of_not_N H h'
    obtain ⟨l, rfl⟩ := (Finite.injective_iff_surjective.1 sinj) k
    refine not_edge_of_N H h ⟨φ.comp g.toAffineMap, fun k => ?_, ?_, ?_, l, ?_⟩ <;>
      simpa [hs] using by first | exact h1 _ | assumption
  have I : ∀ i j, N i j → midpoint ℝ (x i) (x j) ∈ interior (convexHull ℝ (Set.range x)) :=
    fun i j h => midpoint_mem_interior (interior_nonempty H) (not_edge_of_N H h)
  -- renumber the vertices
  have R : ∀ t : Perm (Fin 7), Set.range (x ∘ t) = Set.range x ∧ univ.image (x ∘ t) = univ.image x :=
    fun t => ⟨t.surjective.range_comp x, by rw [← image_image, image_univ_equiv]⟩
  have M : ∀ t : Perm (Fin 7), s (t 0) = t 0 → s (t 1) = t 1 → s (t 2) = t 2 → s (t 3) = t 4 →
      s (t 5) = t 6 → N (t 5) (t 6) → IsLocallyRupert (univ.image x) := by
    intro t h0 h1 h2 h3 h5 hn
    rw [← (R t).2]
    refine isLocallyRupert_of_swap (hx.comp_embedding t.toEmbedding) g ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hs _).trans (congrArg x h0)
    · exact (hs _).trans (congrArg x h1)
    · exact (hs _).trans (congrArg x h2)
    · exact (hs _).trans (congrArg x h3)
    · exact (hs _).trans (congrArg x h5)
    · change midpoint ℝ (x (t 5)) (x (t 6)) ∈ interior (convexHull ℝ (Set.range (x ∘ t)))
      rw [(R t).1]; exact I _ _ hn
  obtain ⟨s0, h | h | h | h | h | h⟩ := symmetries sinj hN <;> obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h
  · obtain ⟨i, hi⟩ := hne
    refine absurd ?_ hi
    rw [hs]
    fin_cases i
    exacts [congrArg x s0, congrArg x s1, congrArg x s2, congrArg x s3, congrArg x s4, congrArg x s5,
      congrArg x s6]
  · -- `1 2`, `5 6`
    obtain ⟨t, t0, t1, t2, t3, t4, t5, t6⟩ : ∃ t : Perm (Fin 7), t 0 = 0 ∧ t 1 = 3 ∧ t 2 = 4 ∧ t 3 = 1 ∧
        t 4 = 2 ∧ t 5 = 5 ∧ t 6 = 6 := ⟨swap 1 3 * swap 2 4, by decide⟩
    refine M t ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [t0, t1, t2, t3, t4, t5, t6] <;>
      first | assumption | decide
  · -- `1 3`, `4 5`
    obtain ⟨t, t0, t1, t2, t3, t4, t5, t6⟩ : ∃ t : Perm (Fin 7), t 0 = 0 ∧ t 1 = 2 ∧ t 2 = 6 ∧ t 3 = 1 ∧
        t 4 = 3 ∧ t 5 = 4 ∧ t 6 = 5 := ⟨swap 1 2 * swap 2 6 * swap 6 5 * swap 5 4 * swap 4 3, by decide⟩
    refine M t ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [t0, t1, t2, t3, t4, t5, t6] <;>
      first | assumption | decide
  · -- `2 3`, `4 6`
    obtain ⟨t, t0, t1, t2, t3, t4, t5, t6⟩ : ∃ t : Perm (Fin 7), t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 5 ∧ t 3 = 2 ∧
        t 4 = 3 ∧ t 5 = 4 ∧ t 6 = 6 := ⟨swap 2 5 * swap 3 5 * swap 4 5, by decide⟩
    refine M t ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [t0, t1, t2, t3, t4, t5, t6] <;>
      first | assumption | decide
  · -- `1 2 3`, `4 5 6`
    have e : ∀ {i j}, s i = j → g (x i) = x j := fun h => (hs _).trans (congrArg x h)
    exact (ThirdTurn.hasInwardMotion_of_thirdTurn hx g (e s0) (e s1) (e s2) (e s3) (e s4) (e s5) (e s6)
      (I 5 6 (by decide))).isLocallyRupert
  · -- `1 3 2`, `4 6 5`
    obtain ⟨t, t0, t1, t2, t3, t4, t5, t6⟩ : ∃ t : Perm (Fin 7), t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 3 ∧ t 3 = 2 ∧
        t 4 = 4 ∧ t 5 = 6 ∧ t 6 = 5 := ⟨swap 2 3 * swap 5 6, by decide⟩
    have e : ∀ {i j}, s (t i) = t j → g ((x ∘ t) i) = (x ∘ t) j := fun h => (hs _).trans (congrArg x h)
    rw [← (R t).2]
    refine (ThirdTurn.hasInwardMotion_of_thirdTurn (hx.comp_embedding t.toEmbedding) g (e ?_) (e ?_) (e ?_)
      (e ?_) (e ?_) (e ?_) (e ?_) ?_).isLocallyRupert
    iterate 7 simp only [t0, t1, t2, t3, t4, t5, t6]; assumption
    change midpoint ℝ (x (t 5)) (x (t 6)) ∈ interior (convexHull ℝ (Set.range (x ∘ t)))
    rw [(R t).1, t5, t6]
    exact I _ _ (by decide)

/-- A tetrahedron with three capped faces that is not locally Rupert has no symmetry. -/
theorem isLocallyRupert_of_symmetric (V : Finset ℝ³) (hV : IsTricappedTetrahedron V) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (hg : ∀ v ∈ V, g v ∈ V) (hne : ∃ v ∈ V, g v ≠ v) : IsLocallyRupert V := by
  obtain ⟨x, hinj, rfl, H⟩ := hV
  refine isLocallyRupert_of_isometry H hinj g (fun i => ?_) ?_
  · obtain ⟨j, -, hj⟩ := mem_image.1 (hg _ (mem_image_of_mem x (mem_univ i)))
    exact ⟨j, hj.symm⟩
  · obtain ⟨v, hv, h⟩ := hne
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    exact ⟨i, h⟩

theorem _root_.MinimalityExtra.symmetricTricappedTetrahedronIsLocallyRupert :
    MinimalityExtra.SymmetricTricappedTetrahedronIsLocallyRupert :=
  fun V g hV hg hne => isLocallyRupert_of_symmetric V hV g hg hne

end MinimalityExtra.SymmetricTricapped
