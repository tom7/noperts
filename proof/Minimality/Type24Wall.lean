module

public import Minimality.SignCore.Main
public import Minimality.SplitLeaf

@[expose] public section

/-!
# Type 24: the solids of the wall

This is about the solids of type 24 with an obtuse corner at vertex `1` and vertex `3` further from the face `012` than vertex `6` (`r > 1`), for which

* the edge `16` is parallel to the face `235` (they are on the wall), and
* vertex `4` is higher than vertex `2` in the direction `N 4 × 12`, where `N 4` is the normal of the face `046`.  This is the direction parallel to that
  face in which the edge `12` is level.

The sign core `Minimality.H24.SAT.core` shows that the other solids with `r > 1` have an inward motion, apart from one family
with many right angles (`S2.s2_level`).  That includes the rest of the wall: there either a view of the core applies, or the signs contradict each other, so that
there is no such solid.  So `hasInwardMotion_of_wall` isn't a theorem about all solids with these two properties: it assumes 13 more signs, those that
the last case of the core leaves.  Here the reason for the motion is one view.

In the frame `A = 01`, `B = 21`, `C = 61` with origin `x 1`, the directions parallel to the face `046` that aren't along `N 4 × N 5` are
`Z z = -A + z B + (1 + l z) C`.  The one along `N 4 × 12` has `⟪B, Z z⟫ = 0`, for a number `z = zB > 0`.  We look along `Z z` with `z` a little
larger than `zB`, but smaller than the `L` at which the direction is parallel to the face `235`.  From there

* the faces `126`, `236`, `346` are on the front and the others on the back, so the outline is `1 2 3 4 6` (`hasInwardMotion_of_view`; the face `046`
  itself is seen edge-on, and a small turn puts it on the back);
* `1` is on one side of `2` in the direction of the view, and `3`, `4`, `6` are on the other.  `2` is where the outline changes from rising to falling across
  the edge `61`.

Why `3` and `6` are above `2`: let `w = (q + r - 1) / p`, where `x 3 - x 1 = p A + q B + r C`.  The plane `236` meets the planes `016` and `012` in lines along
`P = A + w C` and `P' = A + w B`.  In the direction of the view `P` rises and `P'` falls, and `w (x 3 - x 2) = r P - (1 - q) P'`, `w (x 6 - x 2) = P - P'`.

So the outline splits along `61`, around the vertex `2`, and this gives the motion (`Split.split_tope_rupert`).  `hasInwardMotion_of_wall` derives the signs that
the view needs from the signs of the solid.
-/

set_option autoImplicit false
open scoped RealInnerProductSpace
open Minimality Minimality.SignCore

namespace Minimality.SignCore

/-- The facets of a solid, as functions. -/
theorem Solid.exists_facets {F : List Face} (hF : WellFormed F) {y : Fin 7 → ℝ³} {N : ℕ → ℝ³} (hS : Solid F (extend y) N) :
    ∃ G : H21.S0xFac F.length (vertices F) y, ∀ t, G.N t = N t := by
  have hv (t : Fin F.length) : ∃ a : Fin 7, (face F t).has a = true := by
    obtain ⟨-, a, ha, -, -, h, -⟩ := hF.1 t t.isLt; exact ⟨⟨a, ha⟩, h⟩
  choose a ha using hv
  refine ⟨⟨fun t v => ⟪N t, v - y (a t)⟫, fun t => N t, fun t u v => ?_, fun t i hi => ?_, fun t i hi => ?_⟩, fun t => rfl⟩
  · rw [← inner_sub_right]; congr 1; abel
  · exact hS.inner_eq_zero t i (a t) (mem_vertices.1 hi) (ha t)
  · exact hS.inner_neg t i (a t) (by rw [mem_vertices, Bool.not_eq_true] at hi; exact hi) (ha t)

end Minimality.SignCore

namespace Minimality.T24.Wall

/-- The faces. -/
def faces : List Face :=
  [⟨0b0000111, 0o0000210⟩, ⟨0b1000011, 0o0000012⟩, ⟨0b0100101, 0o0200100⟩, ⟨0b0111001, 0o0021003⟩, ⟨0b1010001, 0o2010000⟩, ⟨0b1000110, 0o0000120⟩, ⟨0b0101100, 0o0201000⟩, ⟨0b1001100, 0o0001200⟩, ⟨0b1011000, 0o0012000⟩]

theorem wellFormed_faces : WellFormed faces := by decide +kernel

/-- The outline of the view. -/
def rim : ZMod 5 → Fin 7 := ![1, 2, 3, 4, 6]

/-- The faces on its front. -/
def front : Fin faces.length → Bool := fun t => t.val == 5 || t.val == 7 || t.val == 8

/-- A determinant in a frame. -/
theorem det3_frame (A B C : ℝ³) (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℝ) :
    det3 (a0 • A + a1 • B + a2 • C) (b0 • A + b1 • B + b2 • C) (c0 • A + c1 • B + c2 • C) =
      (a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) * det3 A B C := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- **The view along `Z = -A + z B + (1 + l z) C`**, which is parallel to the face `046`.  The outline is `12346`.  The front moves inward by a split
along the edge `61`, around the vertex `2`: the other vertices are all higher than `2` or all lower, as their edge rises or falls across `61`. -/
theorem hasInwardMotion_of_view {y : Fin 7 → ℝ³} {N : ℕ → ℝ³} (hS : Solid faces (extend y) N) {A B C Z : ℝ³} {p q r a b c z l : ℝ}
    (hV : 0 < det3 A B C) (hB : y 2 - y 1 = B) (hC : y 6 - y 1 = C)
    (h3 : y 3 - y 1 = p • A + q • B + r • C) (h4 : y 4 - y 1 = a • A + b • B + c • C)
    (hZ : Z = (-1 : ℝ) • A + z • B + (1 + l * z) • C)
    (f0 : ⟪N 0, Z⟫ < 0) (f1 : ⟪N 1, Z⟫ < 0) (f2 : ⟪N 2, Z⟫ < 0) (f3 : ⟪N 3, Z⟫ < 0) (f4 : ⟪N 4, Z⟫ = 0) (f4' : 0 < ⟪N 4, A⟫)
    (f5 : 0 < ⟪N 5, Z⟫) (f6 : ⟪N 6, Z⟫ < 0) (f7 : 0 < ⟪N 7, Z⟫) (f8 : 0 < ⟪N 8, Z⟫)
    (d1 : 0 < ⟪y 2 - y 1, Z⟫) (d3 : 0 < ⟪y 3 - y 2, Z⟫) (d4 : 0 < ⟪y 4 - y 2, Z⟫) (d6 : 0 < ⟪y 6 - y 2, Z⟫)
    (k3 : p * z + q < 1) (k4 : 0 < (p - a) * z + (q - b)) (k6 : 0 < a * z + b) : HasInwardMotion (Finset.univ.image y) := by
  obtain ⟨G, hG⟩ := hS.exists_facets wellFormed_faces
  have rise (u : ℝ³) (u0 u1 u2 : ℝ) (h : u = u0 • A + u1 • B + u2 • C) : det3 u (y 1 - y 6) Z = (u0 * z + u1) * det3 A B C := by
    rw [h, hZ, show y 1 - y 6 = (0 : ℝ) • A + (0 : ℝ) • B + (-1 : ℝ) • C by rw [← neg_sub, hC]; module, det3_frame]; ring
  have r1 : det3 (y 2 - y 1) (y 1 - y 6) Z = det3 A B C := by rw [rise _ 0 1 0 (by rw [hB]; module)]; ring
  have r3 : det3 (y 3 - y 2) (y 1 - y 6) Z = (p * z + (q - 1)) * det3 A B C :=
    rise _ p (q - 1) r (by rw [show y 3 - y 2 = (y 3 - y 1) - (y 2 - y 1) by abel, h3, hB]; module)
  have r4 : det3 (y 4 - y 3) (y 1 - y 6) Z = ((a - p) * z + (b - q)) * det3 A B C :=
    rise _ (a - p) (b - q) (c - r) (by rw [show y 4 - y 3 = (y 4 - y 1) - (y 3 - y 1) by abel, h3, h4]; module)
  have r6 : det3 (y 6 - y 4) (y 1 - y 6) Z = (-a * z + -b) * det3 A B C :=
    rise _ (-a) (-b) (1 - c) (by rw [show y 6 - y 4 = (y 6 - y 1) - (y 4 - y 1) by abel, h4, hC]; module)
  have k3' := mul_neg_of_neg_of_pos (by linarith : p * z + (q - 1) < 0) hV
  have k4' := mul_pos k4 hV
  have k6' := mul_pos k6 hV
  refine Split.split_tope_rupert (k := 5) (c := rim) (pat := front) (u := Z) G hS.injective ?_ (-A) (by decide) (by norm_num) (by decide +kernel)
    ?_ 4 1 (-1) (by decide) (by decide) ?_
  · refine Split.noBetween_of_fac G fun i j hij => ?_
    obtain ⟨t, ht, h1, h2⟩ := wellFormed_faces.2 i i.isLt j j.isLt fun h => hij (Fin.ext h).symm
    exact ⟨⟨t, ht⟩, mem_vertices.2 h1, by rw [mem_vertices, Bool.not_eq_true]; exact h2⟩
  · intro t
    rw [hG]
    refine ⟨fun h => .inl ?_, fun h => ?_⟩
    · fin_cases t <;> first | exact absurd h (by decide) | assumption
    · fin_cases t <;> first
        | exact absurd h (by decide)
        | exact .inl (neg_pos.2 (by assumption))
        | exact .inr ⟨neg_eq_zero.2 f4, by rw [inner_neg_right, neg_neg]; exact f4'⟩
  · have rows : ∀ i j : Fin 5, i ≠ 4 → (j = i ∨ j = i + 1) → j ≠ 1 →
        (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) := by decide
    have hd (u v w : ℝ³) : Split.det3 u v w = det3 u v w := by simp only [Split.det3, det3_expand]
    intro i j h1 h2 h3
    rcases rows i j h1 h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hd]
    · show 0 < -1 * (⟪y 1 - y 2, Z⟫ * det3 (y 2 - y 1) (y 1 - y 6) Z)
      rw [r1, ← neg_sub, inner_neg_left]; linarith [mul_pos d1 hV]
    · show 0 < -1 * (⟪y 3 - y 2, Z⟫ * det3 (y 3 - y 2) (y 1 - y 6) Z)
      rw [r3]; linarith [mul_neg_of_pos_of_neg d3 k3']
    · show 0 < -1 * (⟪y 3 - y 2, Z⟫ * det3 (y 4 - y 3) (y 1 - y 6) Z)
      rw [r4]; linarith [mul_pos d3 k4']
    · show 0 < -1 * (⟪y 4 - y 2, Z⟫ * det3 (y 4 - y 3) (y 1 - y 6) Z)
      rw [r4]; linarith [mul_pos d4 k4']
    · show 0 < -1 * (⟪y 4 - y 2, Z⟫ * det3 (y 6 - y 4) (y 1 - y 6) Z)
      rw [r6]; linarith [mul_pos d4 k6']
    · show 0 < -1 * (⟪y 6 - y 2, Z⟫ * det3 (y 6 - y 4) (y 1 - y 6) Z)
      rw [r6]; linarith [mul_pos d6 k6']

/-! ### Vectors in a frame -/

/-- The inner product in a frame: `g`, `X`, `Y` are the squares of the vectors, and `-i`, `-j`, `-k` their inner products. -/
def Gq (g i j k X Y a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  g * a0 * b0 - i * (a0 * b1 + a1 * b0) - j * (a0 * b2 + a2 * b0) - k * (a1 * b2 + a2 * b1) + X * a1 * b1 + Y * a2 * b2

/-- `Gq` is the inner product in the frame `A`, `B`, `C`. -/
theorem inner_frame (A B C : ℝ³) (a0 a1 a2 b0 b1 b2 : ℝ) :
    ⟪a0 • A + a1 • B + a2 • C, b0 • A + b1 • B + b2 • C⟫ =
      Gq ⟪A, A⟫ (-⟪A, B⟫) (-⟪A, C⟫) (-⟪B, C⟫) ⟪B, B⟫ ⟪C, C⟫ a0 a1 a2 b0 b1 b2 := by
  simp only [Gq, inner_coords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The coordinates in a frame. -/
theorem exists_coords {A B C : ℝ³} (h : det3 A B C ≠ 0) (v : ℝ³) : ∃ p q r : ℝ, v = p • A + q • B + r • C := by
  refine ⟨det3 v B C / det3 A B C, det3 A v C / det3 A B C, det3 A B v / det3 A B C, ext_coords ?_ ?_ ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;> simp only [det3_expand] <;> ring

/-- A vector in a plane, in terms of two others. -/
theorem exists_plane {m n v N : ℝ³} (hN : N ≠ 0) (hm : ⟪N, m⟫ = 0) (hn : ⟪N, n⟫ = 0) (hv : ⟪N, v⟫ = 0) (h : det3 m n N ≠ 0) :
    v = (det3 v n N / det3 m n N) • m + (det3 m v N / det3 m n N) • n := by
  have h0 : det3 m n v = 0 := by
    have e : det3 m n v * ⟪N, N⟫ = det3 m n N * ⟪N, v⟫ - det3 v n N * ⟪N, m⟫ - det3 m v N * ⟪N, n⟫ := by
      simp only [det3_expand, inner_coords]; ring
    rw [hm, hn, hv] at e
    have : det3 m n v * ⟪N, N⟫ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (real_inner_self_pos.2 hN).ne'
  have k (i : Fin 3) : det3 m n N * v i = det3 v n N * m i + det3 m v N * n i + 0 * N i := by
    rw [← h0]; simp only [det3_expand]; fin_cases i <;> simp <;> ring
  refine ext_coords ?_ ?_ ?_ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp <;>
    first | linarith [k 0] | linarith [k 1] | linarith [k 2]

/-- A linear function that is positive at the left end of an interval is positive at some point inside. -/
theorem exists_between_pos {V0 V1 a b : ℝ} (hab : a < b) (hV : 0 < V0 + V1 * a) : ∃ z, a < z ∧ z < b ∧ 0 < V0 + V1 * z := by
  have hc : Continuous fun z : ℝ => V0 + V1 * z := by fun_prop
  have h1 : ∀ᶠ z in nhdsWithin a (Set.Ioi a), 0 < V0 + V1 * z :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds ((hc.tendsto a).eventually (lt_mem_nhds hV))
  obtain ⟨z, hz, hz1, hz2⟩ := (h1.and (Ioo_mem_nhdsGT hab)).exists
  exact ⟨z, hz1, hz2, hz⟩

/-! ### The solids of the wall -/

/-- The frame `01`, `21`, `61` has the orientation of the faces. -/
theorem frame_pos {x N : ℕ → ℝ³} (hS : Solid faces x N) : 0 < det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) := by
  have h1 := hS.turn (t := 0) (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
  rw [show (face faces 0).turn 0 1 2 = 1 by decide, sign_eq_one_iff] at h1
  have e : det3 (x 0 - x 1) (x 0 - x 2) (N 0) * ⟪N 0, x 1 - x 6⟫ = ⟪N 0, N 0⟫ * det3 (x 0 - x 1) (x 2 - x 1) (x 6 - x 1) -
      det3 (x 0 - x 1) (N 0) (x 1 - x 6) * ⟪N 0, x 0 - x 2⟫ - det3 (N 0) (x 0 - x 2) (x 1 - x 6) * ⟪N 0, x 0 - x 1⟫ := by
    simp only [det3_expand, inner_coords, PiLp.sub_apply]; ring
  rw [hS.plane (t := 0) (a := 0) (b := 2) (by decide) (by decide), hS.plane (t := 0) (a := 0) (b := 1) (by decide) (by decide), mul_zero, mul_zero, sub_zero, sub_zero] at e
  have h2 := mul_pos h1 (hS.above (t := 0) (a := 1) (b := 6) (by decide) (by decide) (by decide))
  rw [e] at h2
  exact (pos_iff_pos_of_mul_pos h2).1 (real_inner_self_pos.2 (hS.normal_ne (by decide)))

set_option maxHeartbeats 4000000 in
/-- **The solids of the wall** (`hw`) with the vertex `4` higher than `2` in the direction `N 4 × 12` (`hcB`) have an inward motion.  The obtuse corner is `o1`, `o2`
and a part of `hik`, and `hr` is `r > 1`.  The other hypotheses are the signs that the last case of the core leaves. -/
theorem hasInwardMotion_of_wall {y : Fin 7 → ℝ³} {x N : ℕ → ℝ³} (hx : x = extend y) (hS : Solid faces x N)
    (o1 : 0 ≤ ⟪x 0 - x 1, x 1 - x 2⟫) (o2 : 0 ≤ ⟪x 0 - x 1, x 1 - x 6⟫) (hik : ⟪x 0 - x 6, x 1 - x 2⟫ < 0)
    (hr : ⟪x 3 - x 6, N 0⟫ < 0) (hq : ⟪x 2 - x 3, N 1⟫ < 0) (hw : ⟪x 1 - x 6, N 6⟫ = 0)
    (ha : ⟪x 0 - x 4, N 5⟫ < 0) (hpd : 0 < ⟪x 3 - x 5, N 5⟫) (hbe : ⟪x 3 - x 5, N 1⟫ < 0)
    (ht : det3 (x 0 - x 4) (x 3 - x 5) (N 3) < 0) (h2 : ⟪x 3 - x 6, N 2⟫ < 0) (hJI : ⟪x 0 - x 2, N 8⟫ ≤ 0) (hl : 0 < ⟪x 1 - x 2, N 4⟫)
    (hm2 : 0 ≤ det3 (x 0 - x 6) (N 1) (N 7)) (hPM : 0 < det3 (x 0 - x 4) (N 1) (N 7)) (hBu : ⟪x 1 - x 2, x 3 - x 5⟫ < 0)
    (hMP : 0 ≤ det3 (x 0 - x 4) (N 0) (N 7)) (hcB : 0 < det3 (x 1 - x 2) (x 2 - x 4) (N 4)) : HasInwardMotion (Finset.univ.image y) := by
  -- the frame
  obtain ⟨A, hA⟩ : ∃ A, A = x 0 - x 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = x 2 - x 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = x 6 - x 1 := ⟨_, rfl⟩
  have z (t a b : ℕ) (h1 : (face faces t).has a = true) (h2 : (face faces t).has b = true) : ⟪N t, x a - x b⟫ = 0 := hS.plane h1 h2
  have s (t a b : ℕ) (h1 : (face faces t).has a = true) (h2 : (face faces t).has b = false) (h3 : b < 7) : 0 < ⟪N t, x a - x b⟫ :=
    hS.above h1 h2 h3
  have hV : 0 < det3 A B C := by rw [hA, hB, hC]; exact frame_pos hS
  obtain ⟨p, q, r, h3⟩ := exists_coords hV.ne' (x 3 - x 1)
  obtain ⟨a, b, c, h4⟩ := exists_coords hV.ne' (x 4 - x 1)
  obtain ⟨d, e, f, h5⟩ := exists_coords hV.ne' (x 5 - x 1)
  -- the values of the normals
  have n (t v w : ℕ) : ⟪N t, x v - x w⟫ = ⟪N t, x v - x 1⟫ - ⟪N t, x w - x 1⟫ := by rw [← inner_sub_right]; congr 1; abel
  have n1 (t : ℕ) : ⟪N t, x 1 - x 1⟫ = 0 := by rw [sub_self, inner_zero_right]
  have n3 (t : ℕ) : ⟪N t, x 3 - x 1⟫ = p * ⟪N t, A⟫ + q * ⟪N t, B⟫ + r * ⟪N t, C⟫ := by
    rw [h3]; simp only [inner_add_right, real_inner_smul_right]
  have n4 (t : ℕ) : ⟪N t, x 4 - x 1⟫ = a * ⟪N t, A⟫ + b * ⟪N t, B⟫ + c * ⟪N t, C⟫ := by
    rw [h4]; simp only [inner_add_right, real_inner_smul_right]
  have n5 (t : ℕ) : ⟪N t, x 5 - x 1⟫ = d * ⟪N t, A⟫ + e * ⟪N t, B⟫ + f * ⟪N t, C⟫ := by
    rw [h5]; simp only [inner_add_right, real_inner_smul_right]
  -- the Gram matrix, up to signs
  obtain ⟨g, hg⟩ : ∃ v, v = ⟪A, A⟫ := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ v, v = ⟪B, B⟫ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ v, v = ⟪C, C⟫ := ⟨_, rfl⟩
  obtain ⟨i, hi⟩ : ∃ v, v = -⟪A, B⟫ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ v, v = -⟪A, C⟫ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ v, v = -⟪B, C⟫ := ⟨_, rfl⟩
  have dA (u : ℝ³) (u0 u1 u2 : ℝ) (h : u = u0 • A + u1 • B + u2 • C) : ⟪u, A⟫ = u0 * g - u1 * i - u2 * j := by
    rw [h, hg, hi, hj, real_inner_comm B A, real_inner_comm C A]; simp only [inner_add_left, real_inner_smul_left]; ring
  have dB (u : ℝ³) (u0 u1 u2 : ℝ) (h : u = u0 • A + u1 • B + u2 • C) : ⟪u, B⟫ = -(u0 * i) + u1 * X - u2 * k := by
    rw [h, hX, hi, hk, real_inner_comm C B]; simp only [inner_add_left, real_inner_smul_left]; ring
  have dC (u : ℝ³) (u0 u1 u2 : ℝ) (h : u = u0 • A + u1 • B + u2 • C) : ⟪u, C⟫ = -(u0 * j) - u1 * k + u2 * Y := by
    rw [h, hY, hj, hk]; simp only [inner_add_left, real_inner_smul_left]; ring
  -- the values of the normals on the frame
  have h1C : ⟪N 0, C⟫ < 0 := by
    have := s 0 1 6 (by decide) (by decide) (by decide); rw [n, n1, ← hC] at this; linarith
  have h0A : ⟪N 0, A⟫ = 0 := by rw [hA]; exact z 0 0 1 (by decide) (by decide)
  have h0B : ⟪N 0, B⟫ = 0 := by rw [hB]; exact z 0 2 1 (by decide) (by decide)
  have n0 (t : ℕ) (v : ℕ) (hv : (face faces t).has v = true) (h1 : (face faces t).has 1 = false) : 0 < ⟪N t, x v - x 1⟫ :=
    s t v 1 hv h1 (by decide)
  have h1A : ⟪N 1, A⟫ = 0 := by rw [hA]; exact z 1 0 1 (by decide) (by decide)
  have h1C' : ⟪N 1, C⟫ = 0 := by rw [hC]; exact z 1 6 1 (by decide) (by decide)
  have h1B : ⟪N 1, B⟫ < 0 := by
    have := s 1 1 2 (by decide) (by decide) (by decide); rw [n, n1, ← hB] at this; linarith
  have h5B : ⟪N 5, B⟫ = 0 := by rw [hB]; exact z 5 2 1 (by decide) (by decide)
  have h5C : ⟪N 5, C⟫ = 0 := by rw [hC]; exact z 5 6 1 (by decide) (by decide)
  have h5A : ⟪N 5, A⟫ < 0 := by
    have := s 5 1 0 (by decide) (by decide) (by decide); rw [n, n1, ← hA] at this; linarith
  -- `x 3`, `x 4` and `x 5` are on the positive sides of the faces at `x 1`
  have pos0 (v : ℕ) (hv : (face faces 0).has v = false) (hv7 : v < 7) : ⟪N 0, x v - x 1⟫ < 0 := by
    have := s 0 1 v (by decide) hv hv7; rw [n, n1] at this; linarith
  have pos1 (v : ℕ) (hv : (face faces 1).has v = false) (hv7 : v < 7) : ⟪N 1, x v - x 1⟫ < 0 := by
    have := s 1 1 v (by decide) hv hv7; rw [n, n1] at this; linarith
  have pos5 (v : ℕ) (hv : (face faces 5).has v = false) (hv7 : v < 7) : ⟪N 5, x v - x 1⟫ < 0 := by
    have := s 5 1 v (by decide) hv hv7; rw [n, n1] at this; linarith
  have divn {u v : ℝ} (hv : v < 0) (h : u * v < 0) : 0 < u := by
    by_contra hc; push Not at hc; linarith [mul_nonneg_of_nonpos_of_nonpos hc hv.le]
  have hp0 : 0 < p := divn h5A (by have := pos5 3 (by decide) (by decide); rw [n3, h5B, h5C] at this; linarith)
  have ha0 : 0 < a := divn h5A (by have := pos5 4 (by decide) (by decide); rw [n4, h5B, h5C] at this; linarith)
  have hd0 : 0 < d := divn h5A (by have := pos5 5 (by decide) (by decide); rw [n5, h5B, h5C] at this; linarith)
  have hq0 : 0 < q := divn h1B (by have := pos1 3 (by decide) (by decide); rw [n3, h1A, h1C'] at this; linarith)
  have hb0 : 0 < b := divn h1B (by have := pos1 4 (by decide) (by decide); rw [n4, h1A, h1C'] at this; linarith)
  have he0 : 0 < e := divn h1B (by have := pos1 5 (by decide) (by decide); rw [n5, h1A, h1C'] at this; linarith)
  have hc0 : 0 < c := divn h1C (by have := pos0 4 (by decide) (by decide); rw [n4, h0A, h0B] at this; linarith)
  have hf0 : 0 < f := divn h1C (by have := pos0 5 (by decide) (by decide); rw [n5, h0A, h0B] at this; linarith)
  have hr1 : 1 < r := by
    rw [real_inner_comm, n, n3, h0A, h0B, ← hC] at hr
    have := divn (u := r - 1) h1C (by linarith); linarith
  have hq1 : q < 1 := by
    rw [real_inner_comm, n, n3, h1A, h1C', ← hB] at hq
    have := divn (u := 1 - q) h1B (by linarith); linarith
  have ha1 : a < 1 := by
    rw [real_inner_comm, n, n4, h5B, h5C, ← hA] at ha
    have := divn (u := 1 - a) h5A (by linarith); linarith
  have hpd' : p < d := by
    rw [real_inner_comm, n, n3, n5, h5B, h5C] at hpd
    have := divn (u := d - p) h5A (by linarith); linarith
  have hbe' : e < q := by
    rw [real_inner_comm, n, n3, n5, h1A, h1C'] at hbe
    have := divn (u := q - e) h1B (by linarith); linarith
  -- the face 025
  have h2B : 0 < ⟪N 2, B⟫ := by rw [hB]; exact n0 2 2 (by decide) (by decide)
  have h2A : ⟪N 2, A⟫ = ⟪N 2, B⟫ := by
    have := z 2 0 2 (by decide) (by decide); rw [n, ← hA, ← hB] at this; linarith only [this]
  obtain ⟨m, hm⟩ : ∃ m, m = -⟪N 2, C⟫ / ⟪N 2, B⟫ := ⟨_, rfl⟩
  have h2C : ⟪N 2, C⟫ = -m * ⟪N 2, B⟫ := by rw [hm]; field_simp
  have hfm : f * m = d + e - 1 := by
    have := z 2 5 2 (by decide) (by decide); rw [n, n5, ← hB, h2A, h2C] at this
    exact mul_right_cancel₀ h2B.ne' (by linarith only [this])
  have hpm : p + q < m * (r - 1) := by
    rw [real_inner_comm, n, n3, h2A, h2C, ← hC, h2C] at h2
    exact lt_of_mul_lt_mul_right (by linarith) h2B.le
  have hm0 : 0 < m := (pos_iff_pos_of_mul_pos ((add_pos hp0 hq0).trans hpm)).2 (by linarith)
  -- the face 0345
  have h3n (v : ℕ) (hv : (face faces 3).has v = true) : ⟪N 3, x v - x 0⟫ = 0 := z 3 v 0 hv (by decide)
  have hD3 : det3 (x 4 - x 0) (x 5 - x 0) (N 3) < 0 := by
    have h1 := hS.turn (t := 3) (a := 0) (b := 4) (c := 5) (by decide) (by decide) (by decide)
    rw [show (face faces 3).turn 0 4 5 = -1 by decide, sign_eq_neg_one_iff] at h1
    have e : det3 (x 4 - x 0) (x 5 - x 0) (N 3) = det3 (x 0 - x 4) (x 0 - x 5) (N 3) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e]; exact h1
  have hx3 := exists_plane (hS.normal_ne (t := 3) (by decide)) (h3n 4 (by decide)) (h3n 5 (by decide)) (h3n 3 (by decide)) hD3.ne
  have hs3 : det3 (x 3 - x 0) (x 5 - x 0) (N 3) < 0 := by
    have h1 := hS.turn (t := 3) (a := 0) (b := 3) (c := 5) (by decide) (by decide) (by decide)
    rw [show (face faces 3).turn 0 3 5 = -1 by decide, sign_eq_neg_one_iff] at h1
    have e : det3 (x 3 - x 0) (x 5 - x 0) (N 3) = det3 (x 0 - x 3) (x 0 - x 5) (N 3) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    rw [e]; exact h1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = det3 (x 3 - x 0) (x 5 - x 0) (N 3) / det3 (x 4 - x 0) (x 5 - x 0) (N 3) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = det3 (x 4 - x 0) (x 3 - x 0) (N 3) / det3 (x 4 - x 0) (x 5 - x 0) (N 3) := ⟨_, rfl⟩
  rw [← hσ, ← hτ] at hx3
  have hσ0 : 0 < σ := by rw [hσ]; exact div_pos_of_neg_of_neg hs3 hD3
  have hτ1 : τ < 1 := by
    rw [hτ, div_lt_one_of_neg hD3]
    have e : det3 (x 0 - x 4) (x 3 - x 5) (N 3) = det3 (x 4 - x 0) (x 5 - x 0) (N 3) - det3 (x 4 - x 0) (x 3 - x 0) (N 3) := by
      simp only [det3_expand, PiLp.sub_apply]; ring
    linarith only [ht, e]
  have hcoords : p - 1 = σ * (a - 1) + τ * (d - 1) ∧ q = σ * b + τ * e ∧ r = σ * c + τ * f := by
    have h (t : ℕ) : p * ⟪N t, A⟫ + q * ⟪N t, B⟫ + r * ⟪N t, C⟫ - ⟪N t, A⟫ =
        σ * (a * ⟪N t, A⟫ + b * ⟪N t, B⟫ + c * ⟪N t, C⟫ - ⟪N t, A⟫) +
          τ * (d * ⟪N t, A⟫ + e * ⟪N t, B⟫ + f * ⟪N t, C⟫ - ⟪N t, A⟫) := by
      have := congrArg (fun v => ⟪N t, v⟫) hx3
      simp only [inner_add_right, real_inner_smul_right] at this
      rwa [n, n t 4 0, n t 5 0, n3, n4, n5, ← hA] at this
    have t0 := h 0; have t1 := h 1; have t5 := h 5
    rw [h0A, h0B] at t0; rw [h1A, h1C'] at t1; rw [h5B, h5C] at t5
    exact ⟨mul_right_cancel₀ h5A.ne (by linarith only [t5]), mul_right_cancel₀ h1B.ne (by linarith only [t1]), mul_right_cancel₀ h1C.ne
      (by linarith only [t0])⟩
  -- the face 046
  have h4A : 0 < ⟪N 4, A⟫ := by rw [hA]; exact n0 4 0 (by decide) (by decide)
  have h4C : ⟪N 4, C⟫ = ⟪N 4, A⟫ := by
    have := z 4 6 0 (by decide) (by decide); rw [n, ← hA, ← hC] at this; linarith only [this]
  obtain ⟨l, hl'⟩ : ∃ l, l = -⟪N 4, B⟫ / ⟪N 4, A⟫ := ⟨_, rfl⟩
  have h4B : ⟪N 4, B⟫ = -l * ⟪N 4, A⟫ := by rw [hl']; field_simp
  have hl0 : 0 < l := by
    rw [real_inner_comm, n, n1, ← hB, h4B] at hl
    exact (pos_iff_pos_of_mul_pos (by linarith only [hl] : 0 < l * ⟪N 4, A⟫)).2 h4A
  have hlb : l * b = a + c - 1 := by
    have := z 4 4 0 (by decide) (by decide); rw [n, n4, ← hA, h4B, h4C] at this
    exact mul_right_cancel₀ h4A.ne' (by linarith only [this])
  have h4u : (d - p) + l * (q - e) < r - f := by
    have h1 := s 4 0 5 (by decide) (by decide) (by decide)
    have h2 := congrArg (fun v => ⟪N 4, v⟫) hx3
    simp only [inner_add_right, real_inner_smul_right] at h2
    rw [z 4 4 0 (by decide) (by decide), n, n 4 5 0, n3, n5, ← hA, h4B, h4C] at h2
    rw [n, n5, ← hA, h4B, h4C] at h1
    have h3 := mul_pos (sub_pos.2 hτ1) h1
    exact lt_of_mul_lt_mul_right (by linarith only [h2, h3]) h4A.le
  -- the face 235; the edge 16 is parallel to it
  have h6B : 0 < ⟪N 6, B⟫ := by rw [hB]; exact n0 6 2 (by decide) (by decide)
  have h6C : ⟪N 6, C⟫ = 0 := by rw [real_inner_comm, n, n1, ← hC] at hw; linarith only [hw]
  obtain ⟨L, hL'⟩ : ∃ L, L = ⟪N 6, A⟫ / ⟪N 6, B⟫ := ⟨_, rfl⟩
  have h6A : ⟪N 6, A⟫ = L * ⟪N 6, B⟫ := by rw [hL']; field_simp
  have E3 : L * p = 1 - q := by
    have := z 6 3 2 (by decide) (by decide); rw [n, n3, ← hB, h6A, h6C] at this
    exact mul_right_cancel₀ h6B.ne' (by linarith only [this])
  have E5 : L * d = 1 - e := by
    have := z 6 5 2 (by decide) (by decide); rw [n, n5, ← hB, h6A, h6C] at this
    exact mul_right_cancel₀ h6B.ne' (by linarith only [this])
  have S4 : L * a + b < 1 := by
    have := s 6 2 4 (by decide) (by decide) (by decide); rw [n, n4, ← hB, h6A, h6C] at this
    exact lt_of_mul_lt_mul_right (by linarith only [this]) h6B.le
  have hL0 : 0 < L := (pos_iff_pos_of_mul_pos (by linarith only [hq1, E3] : 0 < L * p)).2 hp0
  -- the face 236
  have h7B : 0 < ⟪N 7, B⟫ := by rw [hB]; exact n0 7 2 (by decide) (by decide)
  have h7C : ⟪N 7, C⟫ = ⟪N 7, B⟫ := by
    have := z 7 6 2 (by decide) (by decide); rw [n, ← hB, ← hC] at this; linarith only [this]
  obtain ⟨w, hw'⟩ : ∃ w, w = -⟪N 7, A⟫ / ⟪N 7, B⟫ := ⟨_, rfl⟩
  have h7A : ⟪N 7, A⟫ = -w * ⟪N 7, B⟫ := by rw [hw']; field_simp
  have hwp : w * p = q + r - 1 := by
    have := z 7 3 2 (by decide) (by decide); rw [n, n3, ← hB, h7A, h7C] at this
    exact mul_right_cancel₀ h7B.ne' (by linarith only [this])
  have h7 : b + c - 1 < w * a := by
    have := s 7 2 4 (by decide) (by decide) (by decide); rw [n, n4, ← hB, h7A, h7C] at this
    exact lt_of_mul_lt_mul_right (by linarith only [this]) h7B.le
  -- the face 346
  have h8C : 0 < ⟪N 8, C⟫ := by rw [hC]; exact n0 8 6 (by decide) (by decide)
  obtain ⟨I, hI'⟩ : ∃ I, I = ⟪N 8, A⟫ / ⟪N 8, C⟫ := ⟨_, rfl⟩
  have h8A : ⟪N 8, A⟫ = I * ⟪N 8, C⟫ := by rw [hI']; field_simp
  obtain ⟨J, hJ'⟩ : ∃ J, J = ⟪N 8, B⟫ / ⟪N 8, C⟫ := ⟨_, rfl⟩
  have h8B : ⟪N 8, B⟫ = J * ⟪N 8, C⟫ := by rw [hJ']; field_simp
  have e8a : I * p + J * q = 1 - r := by
    have := z 8 3 6 (by decide) (by decide); rw [n, n3, ← hC, h8A, h8B] at this
    exact mul_right_cancel₀ h8C.ne' (by linarith only [this])
  have e8b : I * a + J * b = 1 - c := by
    have := z 8 4 6 (by decide) (by decide); rw [n, n4, ← hC, h8A, h8B] at this
    exact mul_right_cancel₀ h8C.ne' (by linarith only [this])
  have hJ1 : J < 1 := by
    have := s 8 6 2 (by decide) (by decide) (by decide); rw [n, ← hB, ← hC, h8B] at this
    exact lt_of_mul_lt_mul_right (by linarith only [this]) h8C.le
  have hJI' : I ≤ J := by
    rw [real_inner_comm, n, ← hA, ← hB, h8A, h8B] at hJI
    exact le_of_mul_le_mul_right (by linarith only [hJI]) h8C
  -- the Gram matrix is positive
  have hX0 : 0 < X := by
    rw [hX]; refine real_inner_self_pos.2 fun h => hV.ne' ?_; rw [h]; simp [det3_expand]
  have hS0 : 0 < X * Y - k ^ 2 := by
    have e : X * Y - k ^ 2 = ⟪cross B C, cross B C⟫ := by
      rw [hX, hY, hk]; simp only [inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
    rw [e]; refine real_inner_self_pos.2 fun h => hV.ne' ?_
    have : det3 A B C = ⟪A, cross B C⟫ := by
      simp only [det3_expand, inner_coords, cross_apply_zero, cross_apply_one, cross_apply_two]; ring
    rw [this, h, inner_zero_right]
  have hD0 : 0 < g * (X * Y - k ^ 2) - Y * i ^ 2 - 2 * i * j * k - X * j ^ 2 := by
    have e : g * (X * Y - k ^ 2) - Y * i ^ 2 - 2 * i * j * k - X * j ^ 2 = det3 A B C * det3 A B C := by
      rw [det3_mul_det3, hg, hX, hY, hi, hj, hk, real_inner_comm A B, real_inner_comm A C, real_inner_comm B C]; ring
    rw [e]; exact mul_pos hV hV
  have hi0 : 0 ≤ i := by
    have e : ⟪x 0 - x 1, x 1 - x 2⟫ = -⟪A, B⟫ := by rw [hA, hB, ← inner_neg_right]; congr 1; abel
    rw [hi, ← e]; exact o1
  have hj0 : 0 ≤ j := by
    have e : ⟪x 0 - x 1, x 1 - x 6⟫ = -⟪A, C⟫ := by rw [hA, hC, ← inner_neg_right]; congr 1; abel
    rw [hj, ← e]; exact o2
  have hik' : i < k := by
    have e : ⟪x 0 - x 6, x 1 - x 2⟫ = -⟪A, B⟫ - -⟪B, C⟫ := by
      rw [show x 0 - x 6 = A - C by rw [hA, hC]; abel, show x 1 - x 2 = -B by rw [hB]; abel, inner_neg_right, inner_sub_left,
        real_inner_comm B C]; ring
    rw [e] at hik; linarith only [hik, hi, hk]
  -- the edges in the frame
  have c02 : x 0 - x 2 = (1 : ℝ) • A + (-1 : ℝ) • B + (0 : ℝ) • C := by rw [hA, hB]; module
  have c26 : x 2 - x 6 = (0 : ℝ) • A + (1 : ℝ) • B + (-1 : ℝ) • C := by rw [hB, hC]; module
  have c06 : x 0 - x 6 = (1 : ℝ) • A + (0 : ℝ) • B + (-1 : ℝ) • C := by rw [hA, hC]; module
  have c12 : x 1 - x 2 = (0 : ℝ) • A + (-1 : ℝ) • B + (0 : ℝ) • C := by rw [hB]; module
  have c23 : x 2 - x 3 = (-p) • A + (1 - q) • B + (-r) • C := by
    rw [show x 2 - x 3 = B - (x 3 - x 1) by rw [hB]; abel, h3]; module
  have c24 : x 2 - x 4 = (-a) • A + (1 - b) • B + (-c) • C := by
    rw [show x 2 - x 4 = B - (x 4 - x 1) by rw [hB]; abel, h4]; module
  have c25 : x 2 - x 5 = (-d) • A + (1 - e) • B + (-f) • C := by
    rw [show x 2 - x 5 = B - (x 5 - x 1) by rw [hB]; abel, h5]; module
  have c04 : x 0 - x 4 = (1 - a) • A + (-b) • B + (-c) • C := by
    rw [show x 0 - x 4 = A - (x 4 - x 1) by rw [hA]; abel, h4]; module
  have c05 : x 0 - x 5 = (1 - d) • A + (-e) • B + (-f) • C := by
    rw [show x 0 - x 5 = A - (x 5 - x 1) by rw [hA]; abel, h5]; module
  have c35 : x 3 - x 5 = (p - d) • A + (q - e) • B + (r - f) • C := by
    rw [show x 3 - x 5 = (x 3 - x 1) - (x 5 - x 1) by abel, h3, h5]; module
  -- the determinants, times that of the frame
  have hNA := neg_pos.2 h1C
  have hNB := neg_pos.2 h1B
  have hNF := neg_pos.2 h5A
  have nonneg {D φ v : ℝ} (hφ : 0 < φ) (hD : 0 ≤ D) (h : D * det3 A B C = φ * v) : 0 ≤ v :=
    (mul_nonneg_iff_of_pos_left hφ).1 (h ▸ mul_nonneg hD hV.le)
  have nonpos {D φ v : ℝ} (hφ : 0 < φ) (hD : D ≤ 0) (h : D * det3 A B C = φ * v) : v ≤ 0 :=
    neg_nonneg.1 (nonneg (v := -v) hφ (neg_nonneg.2 hD) (by linarith only [h]))
  have k3 : 0 ≤ w * (Y + j) - (g + j) := nonneg (mul_pos hNB h7B) hm2 (by
    rw [det3_mul_det3, dA _ _ _ _ c06, dB _ _ _ _ c06, dC _ _ _ _ c06, h1A, h1C', h7A, h7C]; ring)
  have k5 : 0 < Gq g i j k X Y (a - 1) b c 1 0 w := by
    have h := mul_pos hPM hV
    have e1 : det3 (x 0 - x 4) (N 1) (N 7) * det3 A B C = -⟪N 1, B⟫ * ⟪N 7, B⟫ * Gq g i j k X Y (a - 1) b c 1 0 w := by
      rw [det3_mul_det3, dA _ _ _ _ c04, dB _ _ _ _ c04, dC _ _ _ _ c04, h1A, h1C', h7A, h7C]; unfold Gq; ring
    rw [e1] at h
    exact (pos_iff_pos_of_mul_pos h).1 (mul_pos hNB h7B)
  have k7 : 0 < Gq g i j k X Y 0 1 0 (p - d) (q - e) (r - f) := by
    have e1 : ⟪x 1 - x 2, x 3 - x 5⟫ = -⟪x 3 - x 5, B⟫ := by
      rw [real_inner_comm, show x 1 - x 2 = -B by rw [hB]; abel, inner_neg_right]
    rw [e1, dB _ _ _ _ c35] at hBu; unfold Gq; linarith only [hBu]
  have hw0 : 0 < w := (pos_iff_pos_of_mul_pos (by linarith only [he0, hr1, hbe', hwp] : 0 < w * p)).2 hp0
  have hk0 : 0 < k := by linarith only [hi0, hik']
  have hL1 : L < 1 := by
    have : 0 < (1 - L) * d := by linarith only [hfm, E5, mul_pos hf0 hm0]
    linarith only [(pos_iff_pos_of_mul_pos this).2 hd0]
  -- the view along `Z z`, for a `z` between the zero `xB` of `⟪B, Z z⟫` and `L`
  have hbp : b * p < a * q := by
    have k1 : (a * q - b * p) * (1 - J) = p * (w * a - b - c + 1) := by linear_combination (-a) * hwp - a * e8a + p * e8b
    have : 0 < (a * q - b * p) * (1 - J) := by rw [k1]; exact mul_pos hp0 (by linarith only [h7])
    linarith only [(pos_iff_pos_of_mul_pos this).2 (sub_pos.2 hJ1)]
  have hbL : 0 < b - (1 - a) * L := by
    have e : (b - (1 - a) * L) * σ = (1 - τ) * (1 - L) := by
      linear_combination -(L * hcoords.1) - hcoords.2.1 + E3 - τ * E5
    exact (pos_iff_pos_of_mul_pos (e ▸ mul_pos (sub_pos.2 hτ1) (sub_pos.2 hL1))).2 hσ0
  have hXl : k - i < L * (X - l * k) := by
    have h1 : 0 < (d - p) * (i + L * X - (1 + l * L) * k) := by
      have huL : q - e = L * (d - p) := by linear_combination E3 - E5
      unfold Gq at k7; rw [huL] at k7 h4u
      linarith only [k7, mul_pos hk0 (sub_pos.2 h4u)]
    linarith only [(pos_iff_pos_of_mul_pos h1).1 (sub_pos.2 hpd')]
  have hXl0 : 0 < X - l * k := (pos_iff_pos_of_mul_pos ((sub_pos.2 hik').trans hXl)).1 hL0
  obtain ⟨z, hz1, hzL, hVz⟩ : ∃ z, (k - i) / (X - l * k) < z ∧ z < L ∧ 0 < Gq g i j k X Y a (b - 1) c (-1) z (1 + l * z) := by
    have h1 : 0 < Gq g i j k X Y a (b - 1) c (-(X - l * k)) (k - i) (X - l * i) := by
      have h := mul_pos hcB hV
      have e1 : det3 (x 1 - x 2) (x 2 - x 4) (N 4) * det3 A B C =
          ⟪N 4, A⟫ * Gq g i j k X Y a (b - 1) c (-(X - l * k)) (k - i) (X - l * i) := by
        rw [det3_mul_det3, dA _ _ _ _ c12, dB _ _ _ _ c12, dC _ _ _ _ c12, dA _ _ _ _ c24, dB _ _ _ _ c24, dC _ _ _ _ c24, h4B, h4C]
        unfold Gq; ring
      rw [e1] at h; exact (pos_iff_pos_of_mul_pos h).1 h4A
    obtain ⟨z, h2, h3, h4⟩ := exists_between_pos (V0 := Gq g i j k X Y a (b - 1) c (-1) 0 1) (V1 := Gq g i j k X Y a (b - 1) c 0 1 l)
      ((div_lt_iff₀ hXl0).2 hXl) (by
        have e : (Gq g i j k X Y a (b - 1) c (-1) 0 1 + Gq g i j k X Y a (b - 1) c 0 1 l * ((k - i) / (X - l * k))) * (X - l * k) =
            Gq g i j k X Y a (b - 1) c (-(X - l * k)) (k - i) (X - l * i) := by
          rw [add_mul, mul_assoc, div_mul_cancel₀ _ hXl0.ne']; unfold Gq; ring
        exact (pos_iff_pos_of_mul_pos (e ▸ h1)).2 hXl0)
    exact ⟨z, h2, h3, by unfold Gq at h4 ⊢; linarith only [h4]⟩
  have hBz : 0 < i + z * X - (1 + l * z) * k := by have := (div_lt_iff₀ hXl0).1 hz1; linarith only [this]
  have hz0 : 0 < z := lt_trans (div_pos (sub_pos.2 hik') hXl0) hz1
  have hβ : 0 < b - z * (1 - a) := by linarith only [hbL, mul_lt_mul_of_pos_right hzL (sub_pos.2 ha1)]
  have hlz : 0 < 1 + l * z := by linarith only [S4, hbL, hzL, hz0, mul_pos hl0 hz0]
  -- `P = A + w C` is positive on `Z z`, and `P' = A + w B` negative
  have hg0 : 0 < g := by
    rw [hg]; refine real_inner_self_pos.2 fun h => hV.ne' ?_; rw [h]; simp [det3_expand]
  have hPZ : 0 < Gq g i j k X Y 1 0 w (-1) z (1 + l * z) := by
    have e : b * Gq g i j k X Y 1 0 w (-1) z (1 + l * z) =
        z * Gq g i j k X Y (a - 1) b c 1 0 w + (b - z * (1 - a)) * (w * (Y + j) - (g + j)) := by
      unfold Gq; linear_combination (z * (w * Y - j)) * hlb
    exact (pos_iff_pos_of_mul_pos (e ▸ add_pos_of_pos_of_nonneg (mul_pos hz0 k5) (mul_nonneg hβ.le k3))).1 hb0
  have hPZ' : Gq g i j k X Y 1 w 0 (-1) z (1 + l * z) < 0 := by
    have h1 : Gq g i j k X Y (a - 1) b c 1 w 0 ≤ 0 := neg_nonneg.1 (nonneg (mul_pos hNA h7B) hMP (by
      rw [det3_mul_det3, dA _ _ _ _ c04, dB _ _ _ _ c04, dC _ _ _ _ c04, h0A, h0B, h7A, h7C]; unfold Gq; ring))
    have e : b * -Gq g i j k X Y 1 w 0 (-1) z (1 + l * z) =
        z * -Gq g i j k X Y (a - 1) b c 1 w 0 + (b - z * (1 - a)) * (g + j + w * (k - i)) := by
      unfold Gq; linear_combination (z * (j + w * k)) * hlb
    have h2 := add_pos_of_nonneg_of_pos (mul_nonneg hz0.le (neg_nonneg.2 h1)) (mul_pos hβ
      (by linarith only [hj0, hg0, mul_pos hw0 (sub_pos.2 hik')] : 0 < g + j + w * (k - i)))
    linarith only [(pos_iff_pos_of_mul_pos (e ▸ h2)).1 hb0]
  have hI0 : I < 0 := by
    by_contra h; push Not at h
    linarith only [hr1, e8a, mul_nonneg h hp0.le, mul_nonneg (h.trans hJI') hq0.le]
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (-1 : ℝ) • A + z • B + (1 + l * z) • C := ⟨_, rfl⟩
  have nZ (t : ℕ) : ⟪N t, Z⟫ = -⟪N t, A⟫ + z * ⟪N t, B⟫ + (1 + l * z) * ⟪N t, C⟫ := by
    rw [hZ]; simp only [inner_add_right, real_inner_smul_right]; ring
  have dZ (u : ℝ³) (u0 u1 u2 : ℝ) (h : u = u0 • A + u1 • B + u2 • C) : ⟪u, Z⟫ = Gq g i j k X Y u0 u1 u2 (-1) z (1 + l * z) := by
    rw [h, hZ, inner_frame, ← hg, ← hX, ← hY, ← hi, ← hj, ← hk]
  have ex (i : Fin 7) : x i = y i := by rw [hx]; exact extend_fin y i
  have e1 := ex 1; have e2 := ex 2; have e3 := ex 3; have e4 := ex 4; have e6 := ex 6
  norm_num at e1 e2 e3 e4 e6
  have hqb : 0 < L * (p - a) + (q - b) := by linarith only [E3, S4]
  refine hasInwardMotion_of_view (hx ▸ hS) hV (by rw [hB, e1, e2]) (by rw [hC, e1, e6]) (by rw [← e3, ← e1, h3]) (by rw [← e4, ← e1, h4]) hZ
    ?_ ?_ ?_ ?_ ?_ h4A ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [nZ, h0A, h0B]; linarith only [mul_neg_of_pos_of_neg hlz h1C]
  · rw [nZ, h1A, h1C']; linarith only [mul_neg_of_pos_of_neg hz0 h1B]
  · rw [nZ, h2A, h2C]; linarith [mul_pos (mul_pos hlz hm0) h2B, mul_pos (by linarith only [S4, hbL, hzL] : 0 < 1 - z) h2B]
  · have h30 : ⟪N 3, x 4 - x 0⟫ = 0 := h3n 4 (by decide)
    have h36 := s 3 0 6 (by decide) (by decide) (by decide)
    rw [n, n4, ← hA] at h30
    rw [n, ← hA, ← hC] at h36
    have e : b * ⟪N 3, Z⟫ = -((b - z * (1 - a)) * (⟪N 3, A⟫ - ⟪N 3, C⟫)) := by
      rw [nZ]; linear_combination z * h30 + z * ⟪N 3, C⟫ * hlb
    have := mul_pos hβ h36
    exact neg_of_mul_neg_right (by linarith only [e, this] : b * ⟪N 3, Z⟫ < 0) hb0.le
  · rw [nZ, h4B, h4C]; ring
  · rw [nZ, h5B, h5C]; linarith only [h5A]
  · rw [nZ, h6A, h6C]; linarith only [mul_pos (sub_pos.2 hzL) h6B]
  · rw [nZ, h7A, h7C]; linarith [mul_pos (by linarith only [hw0, hz0, hlz] : 0 < w + z + (1 + l * z)) h7B]
  · rw [nZ, h8A, h8B]
    have : 0 < -I + z * J + (1 + l * z) := by
      rcases le_or_gt 0 J with h | h
      · linarith only [hlz, hI0, mul_nonneg hz0.le h]
      · linarith [mul_pos (by linarith only [S4, hbL, hzL] : 0 < 1 - z) (neg_pos.2 h)]
    linarith only [mul_pos this h8C]
  · rw [← e2, ← e1, dZ _ 0 1 0 (by rw [hB]; module)]; unfold Gq; linarith only [hBz]
  · rw [← e3, ← e2, dZ _ p (q - 1) r (by rw [← neg_sub, c23]; module)]
    have e : w * Gq g i j k X Y p (q - 1) r (-1) z (1 + l * z) = r * Gq g i j k X Y 1 0 w (-1) z (1 + l * z) +
        (1 - q) * -Gq g i j k X Y 1 w 0 (-1) z (1 + l * z) := by
      unfold Gq; linear_combination (-g - z * i - (1 + l * z) * j) * hwp
    exact (pos_iff_pos_of_mul_pos (e ▸ add_pos (mul_pos (by linarith only [hr1, S4, hbL, hzL, hz0]) hPZ) (mul_pos (sub_pos.2 hq1)
      (neg_pos.2 hPZ')))).1 hw0
  · rw [← e4, ← e2, dZ _ a (b - 1) c (by rw [← neg_sub, c24]; module)]; exact hVz
  · rw [← e6, ← e2, dZ _ 0 (-1) 1 (by rw [← neg_sub, c26]; module)]
    have e : w * Gq g i j k X Y 0 (-1) 1 (-1) z (1 + l * z) = Gq g i j k X Y 1 0 w (-1) z (1 + l * z) +
        -Gq g i j k X Y 1 w 0 (-1) z (1 + l * z) := by unfold Gq; ring
    exact (pos_iff_pos_of_mul_pos (e ▸ add_pos hPZ (neg_pos.2 hPZ'))).1 hw0
  · linarith only [E3, mul_lt_mul_of_pos_right hzL hp0]
  · rcases le_or_gt a p with h | h
    · have : 0 < q - b := by
        have h1 : a * b < a * q := by linarith only [hbp, mul_le_mul_of_nonneg_left h hb0.le]
        linarith only [lt_of_mul_lt_mul_left h1 ha0.le]
      linarith only [this, mul_nonneg (sub_nonneg.2 h) hz0.le]
    · linarith only [E3, S4, mul_pos (sub_pos.2 h) (sub_pos.2 hzL)]
  · linarith only [hz0, hβ]

end Minimality.T24.Wall
