module

public import CompactSnubCube.Cert
public import CompactSnubCube.Exact
public import CompactSnubCube.Tube

@[expose] public section

/-!
# The snub cube

A combination of the three lists in `Solid.lean` is exactly Wikipedia's snub cube, times a number (`Exact.lean`). Its box is covered (`Cert.lean`), except for a region near the poses
where two different shadows touch, and there `Tube.lean` proves that there is no passage. So the snub cube is a nopert, and so are all solids that are similar to it.
-/

namespace CompactSnubCube

open Compact Noperts Noperts.Pipeline SnubCube

variable {t : ℝ}

theorem region_noPassage (ht : t ^ 3 = t ^ 2 + t + 1) : ∀ R ∈ regions, ∀ (p q : ℝ) (w : Fin 3 → ℝ), InRegion R p q w → ¬ Passage (V t) ![1, p, q] 1 w := by
  intro R hR p q w h ⟨τ, hp⟩
  obtain rfl := List.mem_singleton.mp hR
  simp only [InRegion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  push_cast at h
  obtain ⟨⟨v1, v2, v3, v4⟩, ⟨r1, r2⟩, m1, m2⟩ := h
  have r : ∀ {x : ℝ}, |64 * x| ≤ 1 → |x| ≤ 1 / 64 := fun {x} h => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h; linarith
  have e : w = ![w 0, w 1, w 2] := by funext i; fin_cases i <;> rfl
  refine tube_noPassage ht (p := p) (q := q) (by linarith) (by linarith) (by linarith) (by linarith) (r (by simpa using r1)) (r (by simpa using r2)) (by linarith) (by linarith) ?_
  rw [← e]
  exact ⟨τ, fun d hd hd0 i => let ⟨j, hj⟩ := hp d hd hd0 (i.cast rfl); ⟨j.cast rfl, hj⟩⟩

/-- Wikipedia's snub cube is a nopert. -/
theorem isNopert_snubCube : IsNopert snubCube := by
  have ht := tribonacci_cube
  have : Nonempty (Fin solid.pts.length) := ⟨⟨0, by decide⟩⟩
  refine isNopert_of_smul_image _ tribonacci_pos.ne' (verts_eq ▸ ⟨not_coplanar ht, ?_⟩)
  exact not_isRupert_of_noPassage cube_reduces acts (fun R hR p q w _ _ h => region_noPassage ht R hR p q w h) (fun c hc => by obtain rfl : c = 0 := Nat.lt_one_iff.mp hc; exact covered (between ht))

/-- **Every snub cube is a nopert.** `IsSnubCube` covers all sizes and positions, and both mirror images. -/
theorem isNopert (V : Finset ℝ³) (hV : IsSnubCube V) : IsNopert V := by
  obtain ⟨c, s, M, hs, hM, rfl⟩ := hV
  exact isNopert_image isNopert_snubCube c hs.ne' hM

end CompactSnubCube

end

/-- info: 'CompactSnubCube.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSnubCube.isNopert
