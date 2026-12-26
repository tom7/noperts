module

public import Compact.FieldTree
public import Compact.Leaf

@[expose] public section

/-!
# Charts over a number field that are given by a few coordinates

The view and the quaternion of a chart are fixed vectors times coordinates such as the distance from a curve, and in each chart these coordinates are polynomials in its variables. Here are
their values and the lemmas to use such a chart. `CompactSnubCube/Tie.lean` is an example.
-/

namespace Compact.Field

open Compact.Local
open scoped Matrix

/-- A monomial times an integer. -/
structure Mono where
  c : ℤ
  e : Deg

/-- The monomial times `a₀ + a₁ θ`. -/
def Mono.times (m : Mono) (a0 a1 : ℤ) : FTerm := ⟨m.e, (m.c * a0, m.c * a1, 0)⟩

/-- The value. -/
noncomputable def Mono.val (m : Mono) (x : V5 ℝ) : ℝ := m.c * mon x m.e

/-- A sum of monomials times `a₀ + a₁ θ`. -/
def times (l : List Mono) (a0 a1 : ℤ) : List FTerm := l.map (Mono.times · a0 a1)
/-- The value of a sum of monomials. -/
noncomputable def sumR (l : List Mono) (x : V5 ℝ) : ℝ := (l.map (Mono.val · x)).sum

/-- The degrees and the sizes of a chart. -/
structure Dims where
  (dn du dr : Deg)
  br : ℕ
  (den B : V5 ℕ)
  E : ℕ

/-! ### Values -/

variable {θ : ℝ}

theorem evR_times (x : V5 ℝ) (a0 a1 : ℤ) : ∀ l : List Mono, evR θ x (times l a0 a1) = sumR l x * (a0 + a1 * θ)
  | [] => by simp [times, sumR, evR]
  | m :: l => by
    have := evR_times x a0 a1 l
    simp only [times, sumR, List.map_cons, evR, List.sum_cons] at this ⊢
    rw [this]
    simp [Mono.times, Mono.val, Elt.val]; ring

theorem evR_append (x : V5 ℝ) (l' : List FTerm) : ∀ l : List FTerm, evR θ x (l ++ l') = evR θ x l + evR θ x l'
  | [] => by simp [evR]
  | m :: l => by rw [List.cons_append, evR, evR, evR_append x l' l, add_assoc]

/-- View and quaternion can be multiplied by numbers. -/
theorem passage_scale {J : Type*} {V : J → Fin 3 → ℝ} {n u : Fin 3 → ℝ} {q c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : Passage V n q u) : Passage V (c • n) (k * q) (k • u) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨k ^ 2 • τ, fun d hd hd0 i => ?_⟩
  have hd' : d ⬝ᵥ n = 0 := by rw [dotProduct_smul, smul_eq_mul] at hd; exact (mul_eq_zero.mp hd).resolve_left hc
  obtain ⟨j, hj⟩ := hτ d hd' hd0 i
  refine ⟨j, ?_⟩
  have e1 : turn (k * q) (k • u) (V i) = k ^ 2 • turn q u (V i) := by
    funext j
    simp only [turn, smul_dotProduct, dotProduct_smul, map_smul, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : qsq (k * q) (k • u) = k ^ 2 * qsq q u := by simp only [qsq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  simp only [e1, e2, dotProduct_smul, smul_eq_mul, ← mul_add, mul_assoc]
  exact mul_lt_mul_of_pos_left hj (by positivity)

/-! ### How to use a chart -/

theorem in_box {den : V5 ℕ} {lo hi : V5 ℤ} {x : V5 ℝ} (h0 : (lo.x0 : ℝ) ≤ den.x0 * x.x0 ∧ (den.x0 : ℝ) * x.x0 ≤ hi.x0) (h1 : (lo.x1 : ℝ) ≤ den.x1 * x.x1 ∧ (den.x1 : ℝ) * x.x1 ≤ hi.x1)
    (h2 : (lo.x2 : ℝ) ≤ den.x2 * x.x2 ∧ (den.x2 : ℝ) * x.x2 ≤ hi.x2) (h3 : (lo.x3 : ℝ) ≤ den.x3 * x.x3 ∧ (den.x3 : ℝ) * x.x3 ≤ hi.x3)
    (h4 : (lo.x4 : ℝ) ≤ den.x4 * x.x4 ∧ (den.x4 : ℝ) * x.x4 ≤ hi.x4) : In den lo hi x := by
  intro i; fin_cases i <;> assumption

/-- The conditions for a point of a chart: numbers, the box, and the values of the coordinates. -/
macro "chart_side" : tactic => `(tactic| first
  | decide
  | (show (0 : ℝ) < 16 * _; linarith)
  | (refine in_box ?_ ?_ ?_ ?_ ?_ <;> push_cast <;> constructor <;> linarith)
  | (simp only [Mono.val, sumR, mon, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring))

/-- Some numbers are `r` times numbers in `[-1, 1]`, one of which is 1 or -1. -/
theorem polar {ι : Type*} [Finite ι] [Nonempty ι] (A : ι → ℝ) {m : ℝ} (h : ∀ i, |A i| ≤ m) :
    ∃ (r : ℝ) (c : ι → ℝ), 0 ≤ r ∧ r ≤ m ∧ (∀ i, A i = r * c i ∧ (-1 ≤ c i ∧ c i ≤ 1) ∧ (0 ≤ A i → 0 ≤ c i)) ∧ ∃ i, c i = 1 ∨ c i = -1 := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |A i|
  rcases (abs_nonneg (A i)).eq_or_lt with h0 | h0
  · refine ⟨0, fun _ => 1, le_rfl, h0.trans_le (h i), fun j => ⟨?_, by norm_num, fun _ => zero_le_one⟩, i, .inl rfl⟩
    rw [zero_mul]; exact abs_nonpos_iff.mp ((hi j).trans h0.ge)
  · refine ⟨|A i|, fun j => A j / |A i|, h0.le, h i, fun j => ⟨by field_simp, abs_le.mp ?_, fun h => div_nonneg h h0.le⟩, i, ?_⟩
    · rw [abs_div, abs_abs]; exact (div_le_one h0).mpr (hi j)
    · rcases abs_cases (A i) with ⟨e, _⟩ | ⟨e, _⟩
      · left; show A i / |A i| = 1; rw [e, div_self (by rw [← e]; exact h0.ne')]
      · right; show A i / |A i| = -1; rw [e, div_neg, div_self (by intro h; simp [h] at h0)]

end Compact.Field

end
