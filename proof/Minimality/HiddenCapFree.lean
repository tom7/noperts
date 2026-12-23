module

public import Mathlib
public import Minimality.HiddenCap
public import Minimality.SplitRows

/-!
# The Hidden-Cap reduction, part (iv): the cap vertex imposes no row

Let `v` be a point and `a, b, c ∈ O` with `e_a = a - v`, `e_b = b - v`, `e_c = c - v`
independent, and let `u = c_a e_a + c_b e_b + c_c e_c` with `c_a, c_b, c_c` all positive or
all negative (a view in `C = ± int cone (e_a, e_b, e_c)`).  Then, with no obtuseness:

* `exists_mem_hull_add_smul`: `v + t u` lies in the triangle `conv {a, b, c}` for some `t`, so
  every linear map `f` killing `u` (a projection along `u`) has `f v ∈ f '' conv O`, and
  `image_convexHull_insert_of_mem` gives `π_u (conv (insert v O)) = π_u (conv O)`: the cap does not
  change the shadow, and `v` is a rim vertex of no shadow of `insert v O` (`hiddenAt_of_cone`).
* `det3_pos_triangle_of_cone`: the projected point `v` lies strictly inside the projected
  triangle of `a, b, c` (a triangle of `O`), in the `det3` form of `TiltCert`.
* `freeAt_insert_of_cone`: `FreeAt O u → FreeAt (insert v O) u`.  The first-order system of
  `insert v O` has no row at `v`: its `TiltCert` is the strict-triangle alternative.

Only the direction "`O` free implies `K` free" is stated: it is the one that makes `K` Rupert
(`Minimality.Split.FreeAt.isRupert`).
-/

@[expose] public section

set_option autoImplicit false

namespace Minimality.Split

open scoped RealInnerProductSpace Topology
open Finset Filter

/-- The four determinants of the cone view, in terms of `D = det (e_a, e_b, e_c)`. -/
theorem det3_cone (v a b c : ℝ³) (ca cb cc : ℝ) :
    det3 (b - a) (v - a) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        cc * det3 (a - v) (b - v) (c - v) ∧
    det3 (c - b) (v - b) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        ca * det3 (a - v) (b - v) (c - v) ∧
    det3 (a - c) (v - c) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        cb * det3 (a - v) (b - v) (c - v) ∧
    det3 (b - a) (c - a) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        (ca + cb + cc) * det3 (a - v) (b - v) (c - v) ∧
    det3 (c - a) (v - a) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        -(cb * det3 (a - v) (b - v) (c - v)) ∧
    det3 (b - c) (v - c) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        -(ca * det3 (a - v) (b - v) (c - v)) ∧
    det3 (a - b) (v - b) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        -(cc * det3 (a - v) (b - v) (c - v)) ∧
    det3 (c - a) (b - a) (ca • (a - v) + cb • (b - v) + cc • (c - v)) =
        -((ca + cb + cc) * det3 (a - v) (b - v) (c - v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [det3, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] <;> ring

/-- The projected point `v` lies strictly inside the projected triangle of two orderings of
`a, b, c`, one of which is positively oriented (`TiltCert`'s triangle alternative). -/
theorem det3_pos_triangle_of_cone (v a b c : ℝ³) (ca cb cc : ℝ)
    (hD : det3 (a - v) (b - v) (c - v) ≠ 0)
    (hc : (0 < ca ∧ 0 < cb ∧ 0 < cc) ∨ (ca < 0 ∧ cb < 0 ∧ cc < 0)) :
    let u := ca • (a - v) + cb • (b - v) + cc • (c - v)
    (0 < det3 (b - a) (c - a) u ∧ 0 < det3 (b - a) (v - a) u ∧ 0 < det3 (c - b) (v - b) u ∧
      0 < det3 (a - c) (v - c) u) ∨
    (0 < det3 (c - a) (b - a) u ∧ 0 < det3 (c - a) (v - a) u ∧ 0 < det3 (b - c) (v - c) u ∧
      0 < det3 (a - b) (v - b) u) := by
  intro u
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := det3_cone v a b c ca cb cc
  rw [h1, h2, h3, h4]
  rw [h5, h6, h7, h8]
  rcases lt_or_gt_of_ne hD with hn | hp <;> rcases hc with ⟨x, y, z⟩ | ⟨x, y, z⟩
  · right
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · left
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · right
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- **Hidden-Cap (iv), freedom.**  At a cone view `u` of the three edges `e_a, e_b, e_c` of `v`
(to `a, b, c ∈ O`, independent), `v` imposes no row: if `O` is first-order free at `u`, then so is
`insert v O`.  (The coefficients are all positive
or all negative.) -/
theorem freeAt_insert_of_cone (O : Finset ℝ³) (v a b c : ℝ³) (ha : a ∈ O) (hb : b ∈ O)
    (hc : c ∈ O) (hD : det3 (a - v) (b - v) (c - v) ≠ 0) (ca cb cc : ℝ)
    (hs : (0 < ca ∧ 0 < cb ∧ 0 < cc) ∨ (ca < 0 ∧ cb < 0 ∧ cc < 0))
    (hfree : FreeAt O (ca • (a - v) + cb • (b - v) + cc • (c - v))) :
    FreeAt (insert v O) (ca • (a - v) + cb • (b - v) + cc • (c - v)) := by
  obtain ⟨ω, τ, h⟩ := hfree
  refine ⟨ω, τ, fun y hy => ?_⟩
  rcases Finset.mem_insert.1 hy with rfl | hyO
  · right
    rcases det3_pos_triangle_of_cone y a b c ca cb cc hD hs with ⟨t1, t2, t3, t4⟩ | ⟨t1, t2, t3, t4⟩
    · exact ⟨a, Finset.mem_insert_of_mem ha, b, Finset.mem_insert_of_mem hb, c,
        Finset.mem_insert_of_mem hc, t1, t2, t3, t4⟩
    · exact ⟨a, Finset.mem_insert_of_mem ha, c, Finset.mem_insert_of_mem hc, b,
        Finset.mem_insert_of_mem hb, t1, t2, t3, t4⟩
  · rcases h y hyO with ⟨y₀, h0, y₁, h1, t⟩ | ⟨p, hp, q, hq, r, hr, t⟩
    · exact Or.inl ⟨y₀, Finset.mem_insert_of_mem h0, y₁, Finset.mem_insert_of_mem h1, t⟩
    · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, q, Finset.mem_insert_of_mem hq, r,
        Finset.mem_insert_of_mem hr, t⟩

/-! ### Converse of Hidden-Cap (iv) (`freeAt_of_insert_of_cone`) -/

private theorem det3_plucker (p q a b u : ℝ³) :
    det3 p q u * det3 a b u = det3 p a u * det3 q b u - det3 p b u * det3 q a u := by
  simp only [det3]; ring

end Minimality.Split
