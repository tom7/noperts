module

public import Minimality.Thm73
public import Minimality.FaceFive
import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

/-!
# The view along an edge between two quadrilaterals (Theorems B and B′)

Tools for Theorems B and B′ (types 02 and 05:
the view along an edge shared by two quadrilaterals, tilted into the dihedral
wedge `W` or into `-W`).

This first part is about cyclic sequences only: local maxima and minima
alternate, so a cyclic sequence of distinct reals with a unique local minimum
is unimodal (`isCyclicUnimodal_of_localMin_unique`).  The proofs bound the
local minima of the cycle seen in `W` and the local maxima of the cycle seen
in `-W`, and this converts the first bound into unimodality.
-/

namespace Minimality

open Finset Filter Topology
open scoped RealInnerProductSpace

/-- A window whose ends descend into it contains a strict local minimum. -/
private theorem exists_localMin_window {k : ℕ} (z : ZMod k → ℝ) (hz : Function.Injective z)
    (B : ZMod k) (L : ℕ) (hL : L < k) (h2 : 2 ≤ L)
    (h0 : z (B + (1 : ℕ)) < z B) (h1 : z (B + (L - 1 : ℕ)) < z (B + L)) :
    ∃ p : ℕ, 0 < p ∧ p < L ∧ z (B + p) < z (B + p - 1) ∧ z (B + p) < z (B + p + 1) := by
  obtain ⟨u, hu, hmin⟩ := (Finset.Ioo 0 L).exists_min_image (fun q : ℕ => z (B + q))
    ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
  rw [Finset.mem_Ioo] at hu
  have hu1 := hmin 1 (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
  have huL := hmin (L - 1) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)
  obtain ⟨p, hp0, hpL, hp1, hp2⟩ := exists_localMax_window (fun i => -z i)
    (fun a b h => hz (neg_injective h)) B L hL u hu.1 hu.2
    (by show -z B < -z (B + (u : ZMod k)); linarith only [h0, hu1])
    (by show -z (B + (L : ZMod k)) < -z (B + (u : ZMod k)); linarith only [h1, huL])
  exact ⟨p, hp0, hpL, by simpa using hp1, by simpa using hp2⟩

/-- At most one local minimum forces at most one local maximum: between two
local maxima (either way round the cycle) there is a local minimum. -/
private theorem localMax_unique_of_localMin_unique {k : ℕ} [NeZero k] (z : ZMod k → ℝ)
    (hz : Function.Injective z)
    (hmin : ∀ a b : ZMod k, z a < z (a - 1) → z a < z (a + 1) →
      z b < z (b - 1) → z b < z (b + 1) → a = b)
    (a b : ZMod k) (ha1 : z (a - 1) < z a) (ha2 : z (a + 1) < z a)
    (hb1 : z (b - 1) < z b) (hb2 : z (b + 1) < z b) : a = b := by
  by_contra hab
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  set d : ℕ := (b - a).val with hd
  have hdk : d < k := ZMod.val_lt (b - a)
  have hbd : b = a + (d : ZMod k) := by rw [hd, ZMod.natCast_zmod_val]; ring
  have hd0 : d ≠ 0 := by
    intro h0; apply hab; rw [hbd, h0]; simp
  -- neither arc between them is a single step
  have hd1 : d ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at hbd
    rw [hbd, add_sub_cancel_right] at hb1
    linarith only [ha2, hb1]
  have hba : a = b + ((k - d : ℕ) : ZMod k) := by
    rw [hbd, add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hdk.le, ZMod.natCast_self, add_zero]
  have hd1' : k - d ≠ 1 := by
    intro h1
    rw [h1, Nat.cast_one] at hba
    rw [hba, add_sub_cancel_right] at ha1
    linarith only [ha1, hb2]
  -- a local minimum strictly inside each arc
  obtain ⟨p, hp0, hpd, hp1, hp2⟩ := exists_localMin_window z hz a d hdk (by omega)
    (by rw [Nat.cast_one]; exact ha2)
    (by rw [Nat.cast_sub (by omega), Nat.cast_one, ← add_sub_assoc, ← hbd]; exact hb1)
  obtain ⟨q, hq0, hqd, hq1, hq2⟩ := exists_localMin_window z hz b (k - d) (by omega) (by omega)
    (by rw [Nat.cast_one]; exact hb2)
    (by rw [Nat.cast_sub (by omega), Nat.cast_one, ← add_sub_assoc, ← hba]; exact ha1)
  have heq := hmin _ _ hp1 hp2 hq1 hq2
  rw [hbd, add_assoc, ← Nat.cast_add] at heq
  exact zmod_add_ne (k := k) (a := p) (b := d + q) (by omega) (by omega) (by omega) a heq

/-- A cyclic sequence of distinct reals (at least two terms) with at most one
local minimum is unimodal. -/
theorem isCyclicUnimodal_of_localMin_unique {k : ℕ} [NeZero k] (hk : 2 ≤ k) (z : ZMod k → ℝ)
    (hz : Function.Injective z)
    (hmin : ∀ a b : ZMod k, z a < z (a - 1) → z a < z (a + 1) →
      z b < z (b - 1) → z b < z (b + 1) → a = b) : IsCyclicUnimodal z := by
  classical
  refine ⟨hz, Finset.card_eq_one.mpr ?_⟩
  -- the global maximum is a local maximum
  obtain ⟨m, -, hm⟩ := (Finset.univ : Finset (ZMod k)).exists_max_image z ⟨0, Finset.mem_univ _⟩
  have hne : ∀ c : ZMod k, c ≠ 0 → m + c ≠ m := fun c hc h => hc (by simpa using h)
  have h1 : (1 : ZMod k) ≠ 0 := by
    have : Fact (1 < k) := ⟨by omega⟩
    exact one_ne_zero
  have hmax1 : z (m - 1) < z m := lt_of_le_of_ne (hm _ (Finset.mem_univ _)) fun h =>
    (hne (-1) (neg_ne_zero.mpr h1)) (by rw [← sub_eq_add_neg]; exact hz h)
  have hmax2 : z (m + 1) < z m := lt_of_le_of_ne (hm _ (Finset.mem_univ _)) fun h =>
    (hne 1 h1) (hz h)
  refine ⟨m, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hmax1, hmax2], fun b hb => ?_⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  exact localMax_unique_of_localMin_unique z hz hmin b m hb.1 hb.2 hmax1 hmax2

/-! ### The real-number facts behind Theorem B

A plane through a vertex `b` (depth `zb`) and points at oblique coordinates
`(T1, 0)` and `(0, T2)` (depths `x`, `y`) gives the depth `c` of a point at
`(S, U)` by `T1 T2 (c - zb) = S T2 (x - zb) + U T1 (y - zb)`; this is (Q3)
or (Q4) of the argument with denominators cleared. -/

/-! ### The cycle core of Theorem B (type 02)

Labels as in §4: the edge 34 (`z3 < z4`), the quads 0134 and 3456 seen edge-on
with oblique coordinates `t0, t1` (on the first ray) and `t5, t6` (on the
second), vertex 2 at `(s2, u2)`; (Q3) and (Q4) with denominators cleared. The
far vertices are `A ∈ {0, 1}` and `B ∈ {5, 6}`. In `W` the cycle is
`(U2 reversed, U1, 2)` and in `-W` it is `(L2 reversed, L1, 2)`; each theorem
below says: the `W` cycle has a unique local minimum, or the `-W` cycle has a
unique local maximum. Indices are `Fin k` (definitionally `ZMod k`). -/

/-! ### The frame: the edge vertical, oblique coordinates in the shadow

The view is `ez`; the shadow of a point is `O + a r1 + b r2` in oblique
coordinates on the two rays `r1`, `r2` (with `cross2 r1 r2 > 0`), and its depth
is `z`. The tilt is `v = α r1 + β r2` (horizontal). Then the determinant tests
of Lemma 8.0 are explicit polynomials in `(a, b, z)`. -/

/-- The point with oblique shadow coordinates `(a, b)` and depth `z`. -/
noncomputable def oblPt (O r1 r2 : ℝ²) (a b z : ℝ) : ℝ³ :=
  !₂[O 0 + a * r1 0 + b * r2 0, O 1 + a * r1 1 + b * r2 1, z]

/-- **The determinant tests in oblique coordinates.** -/
theorem tiltSign_obl (O r1 r2 : ℝ²) (hρ : 0 < cross2 r1 r2) (α β : ℝ)
    {ap bp zp aq bq zq ay by' zy : ℝ}
    (h : 0 < (aq - ap) * (by' - bp) - (bq - bp) * (ay - ap) ∨
      ((aq - ap) * (by' - bp) - (bq - bp) * (ay - ap) = 0 ∧
        0 < (zq - zp) * ((ay - ap) * β - (by' - bp) * α) -
          (zy - zp) * ((aq - ap) * β - (bq - bp) * α))) :
    TiltSign (oblPt O r1 r2 aq bq zq - oblPt O r1 r2 ap bp zp)
      (oblPt O r1 r2 ay by' zy - oblPt O r1 r2 ap bp zp) ez (oblPt 0 r1 r2 α β 0) := by
  have e0 : det3 (oblPt O r1 r2 aq bq zq - oblPt O r1 r2 ap bp zp)
      (oblPt O r1 r2 ay by' zy - oblPt O r1 r2 ap bp zp) ez =
      ((aq - ap) * (by' - bp) - (bq - bp) * (ay - ap)) * cross2 r1 r2 := by
    rw [det3_ez]; simp [oblPt, cross2]; ring
  have e1 : det3 (oblPt O r1 r2 aq bq zq - oblPt O r1 r2 ap bp zp)
      (oblPt O r1 r2 ay by' zy - oblPt O r1 r2 ap bp zp) (oblPt 0 r1 r2 α β 0) =
      ((zq - zp) * ((ay - ap) * β - (by' - bp) * α) -
          (zy - zp) * ((aq - ap) * β - (bq - bp) * α)) * cross2 r1 r2 := by
    rw [det3_gen]; simp [oblPt, cross2]; ring
  unfold TiltSign
  rw [e0, e1]
  rcases h with h | ⟨h0, h1⟩
  · exact Or.inl (mul_pos h hρ)
  · exact Or.inr ⟨by rw [h0, zero_mul], mul_pos h1 hρ⟩

/-! The six kinds of determinant test along the cycles of Theorem B. `D` below
is the hypothesis of `tiltSign_obl`. -/

/-- The disjunction of `tiltSign_obl`. -/
def TiltOK (ap bp zp aq bq zq ay by' zy α β : ℝ) : Prop :=
  0 < (aq - ap) * (by' - bp) - (bq - bp) * (ay - ap) ∨
    ((aq - ap) * (by' - bp) - (bq - bp) * (ay - ap) = 0 ∧
      0 < (zq - zp) * ((ay - ap) * β - (by' - bp) * α) -
        (zy - zp) * ((aq - ap) * β - (bq - bp) * α))

/-- Side 1 (`b = 0`), outward, the test point off the quad's plane. -/
theorem tiltOK_side1_off {ap aq zp zq ay by' zy α β : ℝ} (hpq : ap < aq) (hy : 0 < by') :
    TiltOK ap 0 zp aq 0 zq ay by' zy α β :=
  Or.inl (by linarith only [mul_pos (sub_pos.mpr hpq) hy])

/-- Side 1, the test point on the quad (`b = 0`): the sign of `β` and the
orientation of `(p, q, y)` in the `(a, z)`-plane. -/
theorem tiltOK_side1_on {ap aq zp zq ay zy α β : ℝ}
    (h : (0 < β ∧ (aq - ap) * (zy - zp) - (zq - zp) * (ay - ap) < 0) ∨
      (β < 0 ∧ 0 < (aq - ap) * (zy - zp) - (zq - zp) * (ay - ap))) :
    TiltOK ap 0 zp aq 0 zq ay 0 zy α β := by
  right; refine ⟨by ring, ?_⟩
  rcases h with ⟨hb, hc⟩ | ⟨hb, hc⟩
  · linarith only [mul_pos hb (neg_pos.mpr hc)]
  · linarith only [mul_pos (neg_pos.mpr hb) hc]

/-- Side 2 (`a = 0`), inward (`b` decreasing), the test point off the quad. -/
theorem tiltOK_side2_off {bp bq zp zq ay by' zy α β : ℝ} (hpq : bq < bp) (hy : 0 < ay) :
    TiltOK 0 bp zp 0 bq zq ay by' zy α β :=
  Or.inl (by linarith only [mul_pos (sub_pos.mpr hpq) hy])

/-- Side 2, the test point on the quad (`a = 0`). -/
theorem tiltOK_side2_on {bp bq zp zq by' zy α β : ℝ}
    (h : (0 < α ∧ 0 < (bq - bp) * (zy - zp) - (zq - zp) * (by' - bp)) ∨
      (α < 0 ∧ (bq - bp) * (zy - zp) - (zq - zp) * (by' - bp) < 0)) :
    TiltOK 0 bp zp 0 bq zq 0 by' zy α β := by
  right; refine ⟨by ring, ?_⟩
  rcases h with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · linarith only [mul_pos ha hc]
  · linarith only [mul_pos (neg_pos.mpr ha) (neg_pos.mpr hc)]

/-- A cyclic sequence of distinct reals (at least two terms) with at most one
local maximum is unimodal. -/
theorem isCyclicUnimodal_of_localMax_unique {k : ℕ} [NeZero k] (hk : 2 ≤ k) (z : ZMod k → ℝ)
    (hz : Function.Injective z)
    (hmax : ∀ a b : ZMod k, z (a - 1) < z a → z (a + 1) < z a →
      z (b - 1) < z b → z (b + 1) < z b → a = b) : IsCyclicUnimodal z := by
  have h := isCyclicUnimodal_of_localMin_unique hk (fun i => -z i)
    (fun a b e => hz (neg_injective e))
    (fun a b h1 h2 h3 h4 => hmax a b (by linarith only [h1]) (by linarith only [h2]) (by linarith only [h3]) (by linarith only [h4]))
  refine ⟨hz, ?_⟩
  -- the local maxima of `z` are the local minima of `-z`
  obtain ⟨-, hc⟩ := h
  classical
  have hmin : (Finset.univ.filter fun i : ZMod k => -z i < -z (i - 1) ∧ -z i < -z (i + 1)).card
      = 1 := by
    -- `-z` has a unique local minimum as well (alternation, applied to `z`)
    refine Finset.card_eq_one.mpr ?_
    obtain ⟨m, -, hm⟩ := (Finset.univ : Finset (ZMod k)).exists_max_image z ⟨0, Finset.mem_univ _⟩
    have h1 : (1 : ZMod k) ≠ 0 := by
      have : Fact (1 < k) := ⟨by omega⟩
      exact one_ne_zero
    have hne : ∀ c : ZMod k, c ≠ 0 → m + c ≠ m := fun c hc h => hc (by simpa using h)
    have hmax1 : z (m - 1) < z m := lt_of_le_of_ne (hm _ (Finset.mem_univ _)) fun h =>
      (hne (-1) (neg_ne_zero.mpr h1)) (by rw [← sub_eq_add_neg]; exact hz h)
    have hmax2 : z (m + 1) < z m := lt_of_le_of_ne (hm _ (Finset.mem_univ _)) fun h =>
      (hne 1 h1) (hz h)
    refine ⟨m, Finset.eq_singleton_iff_unique_mem.mpr ⟨by simp [hmax1, hmax2], fun b hb => ?_⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_lt_neg_iff] at hb
    exact hmax b m hb.1 hb.2 hmax1 hmax2
  simpa only [neg_lt_neg_iff] using hmin

/-! ### The frame theorem for type 02, one shape and wedge at a time

The cycle is listed counterclockwise (`cross2 r1 r2 > 0`); in `W` the tilt is
`r1 + r2`, in `-W` it is `-(r1 + r2)`. Each test of Lemma 8.0 is one of the six
kinds above. -/

/-! ### From the facets to the frame

An affine function in oblique coordinates is `K + α a + β b + γ z`. -/

private theorem affine_obl (f : ℝ³ →ᵃ[ℝ] ℝ) (O r1 r2 : ℝ²) :
    ∃ K α β γ : ℝ, ∀ a b z : ℝ, f (oblPt O r1 r2 a b z) = K + α * a + β * b + γ * z := by
  set N : ℝ³ := (InnerProductSpace.toDual ℝ ℝ³).symm (LinearMap.toContinuousLinearMap f.linear)
    with hN
  have hNf : ∀ x, f x = ⟪N, x⟫ + f 0 := fun x => by
    rw [hN, InnerProductSpace.toDual_symm_apply]
    have := f.map_vadd 0 x
    simpa using this
  refine ⟨N 0 * O 0 + N 1 * O 1 + f 0, N 0 * r1 0 + N 1 * r1 1, N 0 * r2 0 + N 1 * r2 1, N 2,
    fun a b z => ?_⟩
  rw [hNf]; simp [oblPt, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Every affine function on `ℝ³` in coordinates. -/
theorem affine_xyz (f : ℝ³ →ᵃ[ℝ] ℝ) :
    ∃ K α β γ : ℝ, ∀ p : ℝ³, f p = K + α * p 0 + β * p 1 + γ * p 2 := by
  obtain ⟨K, α, β, γ, h⟩ := affine_obl f 0 !₂[1, 0] !₂[0, 1]
  refine ⟨K, α, β, γ, fun p => ?_⟩
  have : p = oblPt 0 !₂[1, 0] !₂[0, 1] (p 0) (p 1) (p 2) := by
    ext i; fin_cases i <;> simp [oblPt]
  rw [this, h]; simp [oblPt]

/-- Cramer's rule in the plane. -/
theorem cramer2 (u r1 r2 : ℝ²) (hρ : cross2 r1 r2 ≠ 0) :
    u 0 = cross2 u r2 / cross2 r1 r2 * r1 0 + cross2 r1 u / cross2 r1 r2 * r2 0 ∧
    u 1 = cross2 u r2 / cross2 r1 r2 * r1 1 + cross2 r1 u / cross2 r1 r2 * r2 1 := by
  have k0 : cross2 u r2 * r1 0 + cross2 r1 u * r2 0 = u 0 * cross2 r1 r2 := by unfold cross2; ring
  have k1 : cross2 u r2 * r1 1 + cross2 r1 u * r2 1 = u 1 * cross2 r1 r2 := by unfold cross2; ring
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, k0, mul_div_assoc, div_self hρ, mul_one]
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, k1, mul_div_assoc, div_self hρ, mul_one]

/-! ### The cycle core of Theorem B′ (type 05, view along edge 12)

Labels as in §5: the edge 12 (`z1 < z2`), the quads 1032 and 6512 seen edge-on
(`t0, t3` on the first ray, `t5, t6` on the second), vertex 4 at `(s4, u4)`.
(P) is the plane of 0145 through 1; at the top vertex 2 there is no second
plane, only the concave upper sheet over the triangles 234 and 246 (C), used
on a chord from `(T1, 0)` to `(0, T2)` beyond which 4 lies, in cleared form:
`(s4 T2 + u4 T1 - T1 T2) z2 + T1 T2 z4 ≥ s4 T2 zy1 + u4 T1 zy2`. -/

end Minimality
