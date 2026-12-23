module

public import Duopyramid.DuopyramidStatic

/-! Only independent supports have to be checked. Uniqueness applies
to the entire affine system, including points outside the simplices. -/
@[expose] public section
namespace TriangularDuopyramid.Packed.Static

noncomputable section

def Inside (s : ℕ) (x : Point) :=
  x.x = 1 ∧ 0 ≤ x.y ∧ x.y ≤ 1 ∧ 0 ≤ x.z ∧ x.z ≤ 1 ∧ 0 ≤ x.t ∧ x.t ≤ 1 ∧
  (digit s 6 = digit s 7 → x.z ≤ x.y) ∧ (digit s 7 = digit s 8 → x.t ≤ x.z)

/-- An independent projected system has this property because both
the original axis discrepancy and all multiples project to zero. -/
def Rigid (s : ℕ) (x : Point) :=
  ∀ (y : Point) (c : ℝ), y.x = 1 →
    (atPoint (box s) y).axis = ((atPoint (box s) x).axis.map fun a => c*a) → y = x

def normalize (p : Linear) : Point := ⟨1,(p.b:ℝ)/p.a,(p.c:ℝ)/p.a,(p.d:ℝ)/p.a⟩

theorem normalized {s : ℕ} {p : Linear} (hp : 0 < p.a) (h : Inside s (normalize p)) :
    admissible s p := by
  have A : (0 : ℝ) < p.a := by exact_mod_cast hp
  simp only [Inside,normalize,le_div_iff₀ A,div_le_iff₀ A,div_mul_cancel₀ _ A.ne',
    zero_mul,one_mul] at h
  unfold admissible
  exact_mod_cast h.2

theorem static_point {s : ℕ} {x : Point} (ix : Inside s x) (r : Rigid s x)
    (h : Special s) :
    ∃ p : Linear, 0 < p.a ∧ x = normalize p ∧ annihilates s p ∧ classified s p := by
  obtain ⟨p,k,dep|stationary⟩ := h
  · obtain ⟨h0,ne⟩ := dep
    let y : Point := ⟨x.x,x.y+p.b,x.z+p.c,x.t+p.d⟩
    have eq (v : Linear) (e : applyZ v p = 0) : value y v = 1*value x v := by
      unfold applyZ at e
      rw [h0] at e
      have a := congrArg (Int.cast (R := ℝ)) e
      push_cast at a
      unfold y value
      linarith only [a]
    have same : y = x := r y 1 ix.1 (by
      simp only [atPoint,Four.map,eq _ k.1,eq _ k.2.1,eq _ k.2.2.1,eq _ k.2.2.2])
    have b := congrArg Point.y same
    have c := congrArg Point.z same
    have d := congrArg Point.t same
    simp [y] at b c d
    tauto
  · obtain ⟨hp,cl⟩ := stationary
    have A : (0 : ℝ) < p.a := by exact_mod_cast hp
    have eq (v : Linear) (e : applyZ v p = 0) :
        value (normalize p) v = 0 := by
      have a := congrArg (Int.cast (R := ℝ)) e
      unfold applyZ at a
      push_cast at a
      simp only [value,normalize]
      field_simp
      linarith only [a]
    have same : normalize p = x := r _ 0 rfl (by
      simp only [atPoint,Four.map,zero_mul,eq _ k.1,eq _ k.2.1,eq _ k.2.2.1,eq _ k.2.2.2])
    exact ⟨p,hp,same.symm,k,cl (normalized hp (same.symm ▸ ix))⟩

end
end TriangularDuopyramid.Packed.Static
