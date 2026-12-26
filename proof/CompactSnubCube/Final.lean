module

public import CompactSnubCube.Cert
public import CompactSnubCube.Exact
public import CompactSnubCube.Tube

@[expose] public section

/-!
# The snub cube

The snub cube is one of the solids `curveSolid w`: the one with `w = t²`, divided by `t` (`Exact.lean`). For `w` near `t²`, such a solid is a combination of the three lists in `Solid.lean`.
Their box is covered (`Cert.lean`), except for a region near the poses where two different shadows touch, and there `Tube.lean` proves that there is no passage. So these solids are noperts,
and so are all solids that are similar to the snub cube. `Curve.lean` has more about the other ones.
-/

namespace CompactSnubCube

open Compact Noperts Noperts.Pipeline SnubCube
open Compact.Field (Elt)

variable {x w : ℝ}

theorem region_noPassage (hw : Near x w) : ∀ R ∈ regions, ∀ (p q : ℝ) (u : Fin 3 → ℝ), InRegion R p q u → ¬ Passage (V x w) ![1, p, q] 1 u := by
  intro R hR p q u h ⟨τ, hp⟩
  obtain rfl := List.mem_singleton.mp hR
  simp only [InRegion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  push_cast at h
  obtain ⟨⟨v1, v2, v3, v4⟩, ⟨r1, r2⟩, m1, m2⟩ := h
  have r : ∀ {x : ℝ}, |64 * x| ≤ 1 → |x| ≤ 1 / 64 := fun {x} h => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)] at h; linarith
  have e : u = ![u 0, u 1, u 2] := by funext i; fin_cases i <;> rfl
  refine tube_noPassage hw (p := p) (q := q) (by linarith) (by linarith) (by linarith) (by linarith) (r (by simpa using r1)) (r (by simpa using r2)) (by linarith) (by linarith) ?_
  rw [← e]
  exact ⟨τ, fun d hd hd0 i => let ⟨j, hj⟩ := hp d hd hd0 (i.cast rfl); ⟨j.cast rfl, hj⟩⟩

/-- The interval for `w`. It contains `t² ≈ 3.382975768`. -/
noncomputable def Interval : Set ℝ := Set.Icc (338297551 / 10 ^ 8) (33829773 / 10 ^ 7)

theorem Interval.near (h : w ∈ Interval) : Near ((w + 1) / (w - 1)) w := by
  have h1 : 338297551 / 10 ^ 8 ≤ w := h.1
  refine ⟨?_, h1, h.2⟩
  have : w - 1 ≠ 0 := by intro h; linarith
  field_simp
  ring

/-- **The solids of the curve are noperts.** -/
theorem isNopert_curveSolid (h : w ∈ Interval) : IsNopert (curveSolid w) := by
  have hw := Interval.near h
  have : Nonempty (Fin solid.pts.length) := ⟨⟨0, by decide⟩⟩
  refine verts_eq w ▸ ⟨not_coplanar hw, ?_⟩
  exact not_isRupert_of_noPassage cube_reduces acts (fun R hR p q u _ _ h => region_noPassage hw R hR p q u h)
    (fun c hc => by obtain rfl : c = 0 := Nat.lt_one_iff.mp hc; exact covered (between hw))

/-- `t²` is inside of the interval, more than `10⁻⁶` below its upper end. -/
theorem tribonacci_mem {w : ℝ} (h1 : tribonacci ^ 2 - 1 / 4000000 ≤ w) (h2 : w ≤ tribonacci ^ 2 + 3 / 2000000) : w ∈ Interval := by
  obtain ⟨l, u⟩ := sq_bounds
  exact ⟨by linarith, by linarith⟩

/-- Wikipedia's snub cube is a nopert. -/
theorem isNopert_snubCube : IsNopert snubCube :=
  isNopert_of_smul_image _ tribonacci_pos.ne' (curveSolid_tribonacci ▸ isNopert_curveSolid (tribonacci_mem (by linarith) (by linarith)))

/-- **Every snub cube is a nopert.** `IsSnubCube` covers all sizes and positions, and both mirror images. -/
theorem isNopert (V : Finset ℝ³) (hV : IsSnubCube V) : IsNopert V := by
  obtain ⟨c, s, M, hs, hM, rfl⟩ := hV
  exact isNopert_image isNopert_snubCube c hs.ne' hM

end CompactSnubCube

end

/-- info: 'CompactSnubCube.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSnubCube.isNopert
