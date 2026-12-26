module

public import MathlibSubset
public import MinimalityExtra.DoubleDescription
public import MinimalityExtra.FamilyCubeBounds

/-!
# Cones that are given by linear forms

`forms K` is the set of the linear forms in the list `K`, for `DoubleDescription`.  `digits p K` is the number whose binary digits say which forms of `K` have
the property `p`.
-/

@[expose] public section

namespace NearSept.Cube

/-- The displacement as a real vector. -/
def V6.vec (v : V6) : Fin 6 → ℝ := ![v.a, v.b, v.c, v.d, v.e, v.f]

theorem V6.form_vec (h v : V6) : h.form v.vec = (h.dot v : ℤ) := by
  rw [form_apply]; simp [vec, dot]

theorem V6.form_neg (h : V6) (x : Fin 6 → ℝ) : h.neg.form x = -h.form x := by
  rw [form_apply, form_apply]; simp only [neg]; push_cast; ring

end NearSept.Cube

namespace NearSept.Within
open DoubleDescription NearSept.Cube
attribute [local instance] Classical.propDecidable

/-- The rows as a set of forms. -/
noncomputable def forms (K : List V6) : Finset ((Fin 6 → ℝ) →ₗ[ℝ] ℝ) := (K.map V6.form).toFinset

theorem mem_forms {K : List V6} {f : (Fin 6 → ℝ) →ₗ[ℝ] ℝ} : f ∈ forms K ↔ ∃ h ∈ K, h.form = f := by simp [forms]

theorem forms_cons (a : V6) (K : List V6) : forms (a :: K) = insert a.form (forms K) := by simp [forms]

theorem sat_forms {K : List V6} {x : Fin 6 → ℝ} : Sat (forms K) x ↔ ∀ h ∈ K, 0 ≤ h.form x := by
  simp [Sat, mem_forms]

theorem has_cons {K : List V6} {a : V6} {x : Fin 6 → ℝ} (h : ∀ h ∈ K, 0 ≤ h.form x) (ha : 0 ≤ a.form x) :
    ∀ h ∈ a :: K, 0 ≤ h.form x := List.forall_mem_cons.mpr ⟨ha, h⟩

theorem below_forms {K : List V6} {u v : V6} :
    Below (forms K) u.vec v.vec ↔ ∀ h ∈ K, h.dot u = 0 → h.dot v = 0 := by
  simp [Below, mem_forms, V6.form_vec]

/-- The number whose binary digits say which rows have the property `p`. -/
def digits (p : V6 → Bool) : List V6 → ℕ
  | [] => 0
  | h :: K => Nat.bit (p h) (digits p K)

theorem digits_inj {p q : V6 → Bool} : ∀ {K}, digits p K = digits q K ↔ ∀ h ∈ K, p h = q h
  | [] => by simp [digits]
  | h :: K => by
    rw [digits, digits, List.forall_mem_cons, ← digits_inj (K := K), Nat.bit_val, Nat.bit_val]
    cases p h <;> cases q h <;> simp <;> omega

end NearSept.Within
