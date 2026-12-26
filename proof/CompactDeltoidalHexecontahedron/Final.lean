module

public import Compact.IcosahedralFull
public import Compact.Similar
public import CompactDeltoidalHexecontahedron.Cert
public import CompactDeltoidalHexecontahedron.Exact
public import CompactDeltoidalHexecontahedron.Ties
public import CompactDeltoidalHexecontahedron.TilesOk

@[expose] public section

/-!
# The deltoidal hexecontahedron

A combination of the two lists in `Solid.lean` is exactly McCooey's solid, times a number and in a mirror (`Exact.lean`). Its box is covered (`Cert.lean`), except for the poses near those where
two different shadows touch, and there no pose is a passage (`Ties.lean`). So it is a nopert, and so are all solids that are similar to it.
-/

namespace CompactDeltoidalHexecontahedron

open Compact Compact.Field Noperts DeltoidalHexecontahedron DeltoidalHexecontahedron.DH
open scoped Matrix

local notation "φ" => Compact.golden

theorem mirrorY_axis {N W1 W2 h a1 a2 a3 : ℝ} (H : axis.NoPassage N W1 (-W2) h (-a1) (-a2) a3) : axis.NoPassage N W1 W2 h a1 a2 a3 := fun hp => H (by
  have hp := mirrorY.passage hp
  have e1 : mirrorY.mat *ᵥ axis.view N W1 W2 = axis.view N W1 (-W2) := by
    funext i; fin_cases i <;> simp [mirrorY, Move.mat, Frame.view, axis, Vec.val, Gold.val, Pt.val, Elt.val, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have e2 : ((mirrorY.e : ℤ) : ℝ) • mirrorY.mat *ᵥ axis.rot a1 a2 a3 = axis.rot (-a1) (-a2) a3 := by
    funext i; fin_cases i <;> simp [mirrorY, Move.mat, Frame.rot, axis, Vec.val, Gold.val, Pt.val, Elt.val]
  rwa [e1, e2] at hp)

/-- The region around the view `(1, 0, 0)`: the first one in `regions`. -/
def axisRegion : Region := ⟨[(1, -16, 0), (1, 0, -16)], [(16, 0, 0, 1), (0, 16, 0, 1), (0, 0, 16, 1)], []⟩

theorem axis_noPassage {p q : ℝ} {w : Fin 3 → ℝ} (hd : Symmetry.icosaFull.View p q) (hc : Cell Symmetry.icosaFull.rad Symmetry.icosaFull.walls ![1, p, q] 1 w) (h : InRegion axisRegion p q w) :
    ¬ Passage vert ![1, p, q] 1 w := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [axisRegion, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2
  push_cast at h1 h2
  obtain ⟨p1, q1⟩ := h1
  have r : ∀ {x : ℝ}, |16 * x| ≤ 1 → |x| ≤ 1 / 16 := fun {x} h => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h; linarith
  have w0 := r (by simpa using h2.1)
  have w1 := r (by simpa using h2.2.1)
  have w2 := r (by simpa using h2.2.2)
  have p0 : 0 ≤ p := by simpa [Symmetry.icosaFull] using hd.low_p
  have q0 : 0 ≤ q := by simpa [Symmetry.icosaFull] using hd.low_q
  have g := golden_lower
  have gp : 0 < φ + 2 := by linarith
  have hW : 5 * p / (φ + 2) ≤ 3 / 32 := by rw [div_le_iff₀ gp]; linarith
  have key := axis_unit (W1 := q) (W2 := 5 * p / (φ + 2)) (a1 := -w 0) (a2 := -w 2) (a3 := -w 1) (by rw [abs_of_nonneg q0]; linarith) (by positivity) hW (by rw [abs_neg]; linarith)
    (by rw [abs_neg]; linarith) (by rw [abs_neg]; linarith) q0 (by
      have m := hc _ (by simp [Symmetry.icosaFull] : Wall.flip 0 (34, 0, 0) 34 ∈ Symmetry.icosaFull.walls)
      have e : axis.view 1 q (5 * p / (φ + 2)) = ![1, -p, q] := by
        funext i; fin_cases i <;> simp [Frame.view, axis, Pt.val, Elt.val] <;> field_simp
        ring
      have e' : axis.rot (-w 0) (-w 2) (-w 1) = ![-w 0, w 1, -w 2] := by
        funext i; fin_cases i <;> simp [Frame.rot, axis, Pt.val, Elt.val]
      unfold MirrorX
      rw [e, e']
      simp [Wall.Holds, Symmetry.icosaFull, vec, Field.gR, Pt.val, Elt.val, dotProduct, Fin.sum_univ_three, crossProduct] at m ⊢
      nlinarith [m])
  have := mirrorY_axis (N := 1) (W1 := q) (W2 := -(5 * p / (φ + 2))) (h := 1) (a1 := w 0) (a2 := w 2) (a3 := -w 1) (by rwa [neg_neg])
  have e : axis.view 1 q (-(5 * p / (φ + 2))) = ![1, p, q] := by
    funext i; fin_cases i <;> simp [Frame.view, axis, Pt.val, Elt.val] <;> field_simp
    ring
  have e' : axis.rot (w 0) (w 2) (-w 1) = w := by
    funext i; fin_cases i <;> simp [Frame.rot, axis, Pt.val, Elt.val]
  rwa [Frame.NoPassage, e, e'] at this

theorem region_noPassage : ∀ R ∈ regions, ∀ (p q : ℝ) (w : Fin 3 → ℝ), Symmetry.icosaFull.View p q → Cell Symmetry.icosaFull.rad Symmetry.icosaFull.walls ![1, p, q] 1 w →
    InRegion R p q w → ¬ Passage V ![1, p, q] 1 w := by
  intro R hR p q w hd hc h hp
  have hp : Passage vert ![1, p, q] 1 w := by
    obtain ⟨τ, hp⟩ := hp
    exact ⟨τ, fun d hd hd0 i => let ⟨j, hj⟩ := hp d hd hd0 (i.cast (by decide +kernel)); ⟨j.cast (by decide +kernel), hj⟩⟩
  rcases List.mem_cons.mp hR with rfl | hR
  · exact axis_noPassage hd hc h hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hR
    obtain ⟨N, W1, W2, k, a1, a2, a3, H | H, hn⟩ := Tile.sound (List.all_eq_true.mp tiles_ok t ht) h
    · exact hn (cap_noPassage H) hp
    · exact hn (tube_noPassage H) hp

theorem isNopert_verts : IsNopert (verts V) := by
  have : Nonempty (Fin solid.pts.length) := ⟨⟨0, by decide +kernel⟩⟩
  exact ⟨isIcosahedral.1.2, not_isRupert_of_noPassage (icosaFull_reduces isIcosahedral.1.1 isIcosahedral.2) (acts_symmetries V) region_noPassage fun c hc => by
    obtain rfl := Nat.lt_one_iff.mp hc; exact covered between⟩

theorem swap_mem : swap ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Every deltoidal hexecontahedron is a nopert.** `IsDeltoidalHexecontahedron` covers all sizes and positions. -/
theorem isNopert : ∀ V : Finset ℝ³, IsDeltoidalHexecontahedron V → IsNopert V := by
  rintro U ⟨c, s, M, hs, hM, h⟩
  have hf := factor_pos
  have hw : swap * swap = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [swap, Matrix.mul_apply, Fin.sum_univ_three]
  have e : U = (verts V).image fun v => c + (s / factor) • (M * swap).toEuclideanLin v := by
    have l : ∀ y : ℝ³, c + (s / factor) • (M * swap).toEuclideanLin (factor • swap.toEuclideanLin y) = c + s • M.toEuclideanLin y := fun y => by
      have : (M * swap).toEuclideanLin (swap.toEuclideanLin y) = M.toEuclideanLin y := by
        ext i; simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc, hw, Matrix.mul_one]
      rw [map_smul, smul_smul, div_mul_cancel₀ _ hf.ne', this]
    rw [← Finset.coe_inj, h, Finset.coe_image]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, mem_verts.mpr ⟨y, hy, rfl⟩, l y⟩
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := mem_verts.mp hv
      exact ⟨y, hy, (l y).symm⟩
  rw [e]
  exact isNopert_image isNopert_verts c (by positivity) (mul_mem hM swap_mem)

/-- McCooey's deltoidal hexecontahedron is a nopert. -/
theorem isNopert_mcCooey : IsNopert mcCooey := isNopert mcCooey isDeltoidalHexecontahedron_mcCooey

end CompactDeltoidalHexecontahedron

end

/-- info: 'CompactDeltoidalHexecontahedron.isNopert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompactDeltoidalHexecontahedron.isNopert
