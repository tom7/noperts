module

public import MinimalityExtra.TriakisNearViews
public import MinimalityExtra.ThreefoldFits
public import MinimalityExtra.TriakisTetrahedronFits

/-!
# The triakis tetrahedron `a = 11/20` has no fit near the trivial poses, outside a cone of views

`near_fit`: Let a shadow of the solid fit into a shadow of the solid, even with contact. Suppose that the view lies in the chamber and not in the region
`InCap` around the mirror normal, and that the relative rotation has the Cayley vector `w` with `|w| ≤ 1 / 200`. Then `w = 0`. The certificates are
checked in the kernel.
-/

@[expose] public section

namespace MinimalityExtra.TriakisNear

open Noperts Noperts.Pipeline NearCover ThreefoldFits TriakisTetrahedron TriakisTetrahedron.Model

/-- The vertices of the solid. -/
def poly : Polyhedron (Fin 8) ℝ³ := ⟨fun i => toR3 (vertices i)⟩

theorem scaled : Scaled poly.v 40 pts := by
  refine ⟨by norm_num, rfl, fun i => ?_⟩
  fin_cases i <;> simp [poly, vertices, toR3, pts] <;> norm_num

theorem rows_mid : rowsMidOk dat.R dat.tab pts [] = true := by decide +kernel

theorem inCap_of_cone {v : Fin 3 → ℝ} (h : Cone (1, 0, 1) capG (v 0, v 1, v 2)) : InCap v := by
  obtain ⟨-, h⟩ := h
  simp only [capG, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot] at h
  push_cast at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a : |v 0 - v 2| ≤ (v 0 + v 2) / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b : |v 1| ≤ (v 0 + v 2) / 32 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨by linarith, by linarith⟩

/-- **No fit near the trivial poses**, for the views of the chamber outside the cone around the mirror normal. -/
theorem near_fit : NearFitHolds := by
  intro q hfit hdom hcap w hR hw
  obtain ⟨d1, d2, d3⟩ := hdom
  have hc := chamber _ (view_ne q) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, NearCover.rdot]
    push_cast
    exact ⟨by linarith, by linarith, by linarith⟩)
  rcases hc with h | h
  · exact eq_zero_of_noFit (P := poly) scaled rows_mid hfit h hR (by show ((200 : ℕ) : ℝ) ^ 2 * _ ≤ 1; push_cast; linarith)
  · exact absurd (inCap_of_cone h) hcap

end MinimalityExtra.TriakisNear
