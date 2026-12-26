module

public import Compact.Similar
public import CompactSnubDodecahedron.Cert
public import CompactSnubDodecahedron.Exact
public import SnubDodecahedron.Definition

@[expose] public section

/-!
# The snub dodecahedron

A combination of the six lists in `Solid.lean` is exactly Wikipedia's snub dodecahedron. Its box is covered (`Cert.lean`), so it is a nopert, and so are all solids that are similar to it.
-/

namespace CompactSnubDodecahedron

open Compact Noperts.Pipeline.WikipediaSnub SnubDodecahedron
open scoped Matrix

/-- The weights of the six lists. -/
def weights : List Num :=
  [⟨-606215, 0, -606215, 0, -3729779, 3123564⟩, ⟨-1587092, 0, -1587092, 0, 1587092, 1161810⟩, ⟨-1682755, 0, -1682755, 4335994, 1682755, -3365510⟩,
   ⟨642756, 0, 4978750, -4335994, -642756, 1285512⟩, ⟨-1784183, 4335994, -1784183, 0, 1784183, -3568366⟩, ⟨5017492, -4335994, 681498, 0, -681498, 1362996⟩]

/-- The combination of the lists is this multiple of the snub dodecahedron. -/
def factor : ℤ := 13007982

theorem isExact : solid.IsExact weights factor := by
  constructor <;> decide +kernel

/-- Wikipedia's point `snubP`. -/
def point : Vec := (⟨1, 1, -1, -1, 0, 0⟩, ⟨-1, -2, 0, 1, 0, 2⟩, ⟨0, 0, 1, 0, 0, 0⟩)

theorem val_point : WithLp.toLp 2 point.val = snubP := by
  ext i
  fin_cases i <;> simp [point, Vec.val, Num.val, snubP, Num.golden_eq.symm]
  · linear_combination (snubXiW - 1) * golden_sq
  · linear_combination (golden + 1) * golden_sq

/-- The vertices are the images of this point under the 60 rotations. -/
theorem orbit : (∀ g < 60, ∃ v ∈ solid.exact weights factor, point.turn g = v.smul 20) ∧ ∀ v ∈ solid.exact weights factor, ∃ g < 60, point.turn g = v.smul 20 := by
  constructor <;> decide +kernel

/-- The vertices are the images of the point `point`, also with other values in place of `1`, `ξ` and `ξ ^ 2`. -/
theorem verts_eval (t : Fin 3 → ℝ) :
    verts (solid.evalVert weights factor t) = (Finset.range 60).image fun g => (wiki g).toEuclideanLin (WithLp.toLp 2 (point.eval t)) := by
  have e : ∀ g < 60, ∀ v : Vec, point.turn g = v.smul 20 → (wiki g).toEuclideanLin (WithLp.toLp 2 (point.eval t)) = WithLp.toLp 2 (v.eval t) := fun g hg v h => by
    rw [← Vec.turn_eq_eval t hg h]; rfl
  ext x
  simp only [verts, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv, h⟩ := Solid.mem_evalVert.mp ⟨j, rfl⟩
    obtain ⟨g, hg, h'⟩ := orbit.2 v hv
    exact ⟨g, hg, by rw [e g hg v h', h]⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨v, hv, h⟩ := orbit.1 g hg
    obtain ⟨j, hj⟩ := Solid.mem_evalVert.mpr ⟨v, hv, rfl⟩
    exact ⟨j, by rw [e g hg v h, hj]⟩

theorem verts_eq : verts (solid.realVert weights factor) = snubDodecahedron := by
  rw [Solid.realVert, verts_eval, Vec.eval_powers, val_point]; rfl

/-- **Every snub dodecahedron is a nopert.** `IsSnubDodecahedron` covers all sizes and positions, and both mirror images. -/
theorem isNopert (V : Finset ℝ³) (hV : IsSnubDodecahedron V) : IsNopert V := by
  obtain ⟨c, s, M, hs, hM, rfl⟩ := hV
  exact isNopert_image (verts_eq ▸ isExact.isNopert (covered isExact.between)) c hs.ne' hM

/-- Wikipedia's vertices are themselves a snub dodecahedron. -/
theorem isSnubDodecahedron_snubDodecahedron : IsSnubDodecahedron snubDodecahedron :=
  ⟨0, 1, 1, one_pos, one_mem _, by ext v; simp⟩

/-- The mirror image of Wikipedia's snub dodecahedron is a snub dodecahedron too, so `isNopert` covers it. -/
theorem isSnubDodecahedron_mirror : IsSnubDodecahedron (snubDodecahedron.image fun x => -x) :=
  ⟨0, 1, -1, one_pos, by rw [Matrix.mem_orthogonalGroup_iff']; simp, by congr 1; funext x; simp⟩

/-- Wikipedia's snub dodecahedron is a nopert. -/
theorem isNopert_snubDodecahedron : IsNopert snubDodecahedron :=
  isNopert _ isSnubDodecahedron_snubDodecahedron

end CompactSnubDodecahedron

end

/-- info: 'CompactSnubDodecahedron.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactSnubDodecahedron.isNopert
