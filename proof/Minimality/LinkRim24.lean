module

public import Minimality.Type24Circle

@[expose] public section

/-!
# Type 24 link edges 06: rim determinants and transversality (nopert229 report LINKRIM24).
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
open scoped RealInnerProductSpace

namespace Minimality
namespace Link24R

open Finset

/-- The determinant part of `EdgeRim` (everything but depth injectivity and `NoHDNAt`). -/
def EdgeRimDet (x : Fin 7 → ℝ³) (u : ℝ³) (d : Fin 7) (h : ℝ) (k : ℕ) [NeZero k]
    (r : ZMod k → Fin 7) : Prop :=
  3 ≤ k ∧ h ≠ 0 ∧ x d = x (r 0) - h • u ∧
    (∀ i j, j ≠ i → j ≠ i + 1 → 0 < det3 (x (r (i + 1)) - x (r i)) (x (r j) - x (r i)) u) ∧
    (∀ v, v ≠ d → (∀ j, v ≠ r j) → ∀ i,
      0 < det3 (x (r (i + 1)) - x (r i)) (x v - x (r i)) u)

theorem det3_shift (a b c u : ℝ³) (s1 s2 s3 : ℝ) :
    det3 ((a + s1 • u) - (b + s2 • u)) ((c + s3 • u) - (b + s2 • u)) u = det3 (a - b) (c - b) u := by
  simp only [det3_expand, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Transfer from the end `q` to the end `p` of the link edge: `x p = x q - u`. -/
theorem EdgeRimDet.transfer {k : ℕ} [NeZero k] {x : Fin 7 → ℝ³} {p q : Fin 7}
    {r6 r0 : ZMod k → Fin 7}
    (hr : ∀ i, i ≠ 0 → r0 i = r6 i) (h0 : r0 0 = p) (h6 : r6 0 = q)
    (h : EdgeRimDet x (x q - x p) p 1 k r6) : EdgeRimDet x (x q - x p) q (-1) k r0 := by
  obtain ⟨hk, -, -, hc, hrest⟩ := h
  have hs : ∀ i, ∃ s : ℝ, x (r0 i) = x (r6 i) + s • (x q - x p) := by
    intro i
    by_cases hi : i = 0
    · subst hi; rw [h0, h6]; exact ⟨-1, by module⟩
    · exact ⟨0, by rw [hr i hi]; simp⟩
  refine ⟨hk, by norm_num, ?_, ?_, ?_⟩
  · rw [h0]; module
  · intro i j hj1 hj2
    obtain ⟨s1, e1⟩ := hs (i + 1)
    obtain ⟨s2, e2⟩ := hs i
    obtain ⟨s3, e3⟩ := hs j
    rw [e1, e2, e3, det3_shift]
    exact hc i j hj1 hj2
  · intro v hv hvr i
    have hv0 : v ≠ p := by have := hvr 0; rwa [h0] at this
    have hv6 : ∀ j, v ≠ r6 j := by
      intro j
      by_cases hj : j = 0
      · subst hj; rw [h6]; exact hv
      · rw [← hr j hj]; exact hvr j
    obtain ⟨s1, e1⟩ := hs (i + 1)
    obtain ⟨s2, e2⟩ := hs i
    have : det3 (x (r0 (i + 1)) - x (r0 i)) (x v - x (r0 i)) (x q - x p) =
        det3 ((x (r6 (i + 1)) + s1 • (x q - x p)) - (x (r6 i) + s2 • (x q - x p)))
          ((x v + (0:ℝ) • (x q - x p)) - (x (r6 i) + s2 • (x q - x p))) (x q - x p) := by
      rw [e1, e2]; simp
    rw [this, det3_shift]
    exact hrest v hv0 hv6 i

/-! ### The covering triangle `026` (Lemma T for the link triangle) -/

end Link24R
end Minimality
