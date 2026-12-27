module

public import MinimalityExtra
public import Mathlib.Analysis.Convex.Join
public import Minimality.L8T3
public import Minimality.OctaTools

@[expose] public section

/-!
# The acute corner theorem

Proofs of `QuadrilateralCornerIsLocallyRupert`, `AcuteCornerIsLocallyRupert` and `TriangularCornerIsLocallyRupert` of
`MinimalityExtra.lean`.

Take the corner `c` as origin and `p - c`, `r - c`, `u` as a frame, where `u` is the view, and write
`q - c = a (p - c) + b (r - c) + g u`. The view is tilted from `u` to `u + ε (c - q)`. Then the test of an edge
of the rim against a vertex is a 3 by 3 determinant of coordinates (`tiltSign_coord`). It is positive at
`u`, or zero there and positive to first order in `ε`. The depths at `u` satisfy `NonAlt`, which is an open
condition, so the tilted view is unimodal (`hasInwardMotion_of_quad`).

`hasInwardMotion_of_quad` does not ask that `cq` passes above `pr`. If it does, then `c` and `q` are not both
below `p` and `r` (`exists_lower_of_crossing`).
-/

open scoped RealInnerProductSpace Topology
open Finset Minimality

namespace Minimality.AcuteCorner

/-! ### Determinants in the frame `p`, `r`, `u` -/

theorem det3_swap (a b c : ℝ³) : det3 a b c = -det3 b a c := by
  simp only [det3_expand]; ring

/-- `det3` in coordinates. -/
theorem det3_coord (p r u : ℝ³) (e1 e2 e3 w1 w2 w3 g1 g2 g3 : ℝ) :
    det3 (e1 • p + e2 • r + e3 • u) (w1 • p + w2 • r + w3 • u) (g1 • p + g2 • r + g3 • u) =
      (e1 * (w2 * g3 - w3 * g2) - e2 * (w1 * g3 - w3 * g1) + e3 * (w1 * g2 - w2 * g1)) * det3 p r u := by
  simp only [det3_expand, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- The test of an edge `e` and a point at `w`, for the view `u` tilted away from `a p + b r + g u`. -/
theorem tiltSign_coord {p r u e w v : ℝ³} (hD : 0 < det3 p r u) (e1 e2 e3 w1 w2 w3 a b g : ℝ)
    (he : e = e1 • p + e2 • r + e3 • u) (hw : w = w1 • p + w2 • r + w3 • u)
    (hv : v = -(a • p + b • r + g • u))
    (h : 0 < e1 * w2 - e2 * w1 ∨
      e1 * w2 - e2 * w1 = 0 ∧ 0 < b * (e1 * w3 - e3 * w1) - a * (e2 * w3 - e3 * w2)) :
    TiltSign e w u v := by
  have h1 : det3 e w u = (e1 * w2 - e2 * w1) * det3 p r u := by
    rw [he, hw]
    have := det3_coord p r u e1 e2 e3 w1 w2 w3 0 0 1
    simp only [zero_smul, zero_add, one_smul] at this
    rw [this]; ring
  have h2 : det3 e w v = (b * (e1 * w3 - e3 * w1) - a * (e2 * w3 - e3 * w2) -
      g * (e1 * w2 - e2 * w1)) * det3 p r u := by
    rw [he, hw, hv, show -(a • p + b • r + g • u) = (-a) • p + (-b) • r + (-g) • u by module, det3_coord]
    ring
  rw [TiltSign, h1, h2]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (mul_pos h hD)
  · exact Or.inr ⟨by rw [h, zero_mul], mul_pos (by rw [h]; linarith) hD⟩

/-- A point of the relative interior can be moved a little away from any point of the set. -/
theorem exists_pos_add_smul_sub_mem {s : Set ℝ³} {x y : ℝ³} (hx : x ∈ intrinsicInterior ℝ s)
    (hy : y ∈ s) : ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ s := by
  obtain ⟨x, hx', rfl⟩ := mem_intrinsicInterior.mp hx
  have hA : ∀ ε : ℝ, (x : ℝ³) + ε • ((x : ℝ³) - y) ∈ affineSpan ℝ s := fun ε => by
    have := AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ ε (AffineSubspace.vsub_mem_direction x.2 (subset_affineSpan ℝ s hy))) x.2
    simpa [vadd_eq_add, vsub_eq_sub, add_comm] using this
  let γ : ℝ → affineSpan ℝ s := fun ε => ⟨(x : ℝ³) + ε • ((x : ℝ³) - y), hA ε⟩
  have hγ : Continuous γ := by apply Continuous.subtype_mk; fun_prop
  have hγ0 : γ 0 = x := by ext; simp [γ]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), γ ε ∈ interior ((↑) ⁻¹' s : Set (affineSpan ℝ s)) :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact isOpen_interior.mem_nhds hx')
  obtain ⟨ε, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨ε, h2, (interior_subset h1 : γ ε ∈ ((↑) ⁻¹' s : Set (affineSpan ℝ s)))⟩

/-- Weights for a point of the hull of four points. -/
theorem weights4 {c p q r x : ℝ³} (hx : x ∈ convexHull ℝ {c, p, q, r}) :
    ∃ m₀ m₁ m₂ m₃ : ℝ, 0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ m₃ ∧ m₀ + m₁ + m₂ + m₃ = 1 ∧
      x = m₀ • c + m₁ • p + m₂ • q + m₃ • r := by
  rw [convexHull_insert (by simp), convexHull_insert (by simp), convexHull_pair] at hx
  simp only [convexJoin_singleton_left, Set.mem_iUnion₂] at hx
  obtain ⟨y, ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', rfl⟩⟩,
    ⟨a'', b'', ha'', hb'', hab'', rfl⟩⟩ := hx
  refine ⟨a'', b'' * a', b'' * (b' * a), b'' * (b' * b), ha'', by positivity, by positivity,
    by positivity, ?_, by module⟩
  linear_combination hab'' + b'' * hab' + b'' * b' * hab

/-- Positive weights for a point of the relative interior. -/
theorem pos_weights4 {c p q r x : ℝ³} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) :
    ∃ m₀ m₁ m₂ m₃ : ℝ, 0 < m₀ ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 < m₃ ∧ m₀ + m₁ + m₂ + m₃ = 1 ∧
      x = m₀ • c + m₁ • p + m₂ • q + m₃ • r := by
  have hconv := convex_convexHull ℝ ({c, p, q, r} : Set ℝ³)
  have hs := subset_convexHull ℝ ({c, p, q, r} : Set ℝ³)
  have hy : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • c + (1 / 2 : ℝ) • p) + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • r) ∈
      convexHull ℝ ({c, p, q, r} : Set ℝ³) :=
    hconv (hconv (hs (by simp)) (hs (by simp)) (by norm_num) (by norm_num) (by norm_num))
      (hconv (hs (by simp)) (hs (by simp)) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ε, hε, hz⟩ := exists_pos_add_smul_sub_mem hx hy
  obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e⟩ := weights4 hz
  have hε1 : (1 + ε) ≠ 0 := by positivity
  refine ⟨(m₀ + ε / 4) / (1 + ε), (m₁ + ε / 4) / (1 + ε), (m₂ + ε / 4) / (1 + ε), (m₃ + ε / 4) / (1 + ε),
    by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
  · field_simp; linarith only [hm]
  · have e' : (1 + ε) • x = (m₀ + ε / 4) • c + (m₁ + ε / 4) • p + (m₂ + ε / 4) • q + (m₃ + ε / 4) • r := by
      linear_combination (norm := module) e
    rw [← inv_smul_smul₀ hε1 x, e']
    module

/-! ### The quadrilateral -/

/-- `v` is under the shadow `c p q r` along `u`, and stays there if the view is tilted away from `q`: With
the weights `m` of its projection, `v` is strictly inside, or above the sides at `c`, or below the sides at `q`. -/
def Hidden (c p q r u v : ℝ³) : Prop :=
  ∃ m₀ m₁ m₂ m₃ t : ℝ, 0 ≤ m₀ ∧ 0 ≤ m₁ ∧ 0 ≤ m₂ ∧ 0 ≤ m₃ ∧ m₀ + m₁ + m₂ + m₃ = 1 ∧
    v + t • u = m₀ • c + m₁ • p + m₂ • q + m₃ • r ∧ (0 < m₂ ∨ 0 < m₃ ∨ t < 0) ∧
    (0 < m₀ ∨ 0 < m₃ ∨ 0 < t) ∧ (0 < m₀ ∨ 0 < m₁ ∨ 0 < t) ∧ (0 < m₁ ∨ 0 < m₂ ∨ t < 0)

theorem Hidden.swap {c p q r u v : ℝ³} (h : Hidden c p q r u v) : Hidden c r q p u v := by
  obtain ⟨m₀, m₁, m₂, m₃, t, h0, h1, h2, h3, hm, e, a1, a2, a3, a4⟩ := h
  exact ⟨m₀, m₃, m₂, m₁, t, h0, h3, h2, h1, by linarith, by rw [e]; abel, by clear * - a1 a2 a3 a4; tauto, by tauto, by tauto,
    by tauto⟩

/-- The three positions allowed in `AcuteCornerIsLocallyRupert`. -/
theorem hidden_of_position {c p q r u v : ℝ³}
    (h : (∃ t : ℝ, v + t • u ∈ intrinsicInterior ℝ (convexHull ℝ {c, p, q, r})) ∨
      (∃ t : ℝ, 0 < t ∧ v - t • u ∈ {c} ∪ openSegment ℝ c p ∪ openSegment ℝ c r) ∨
      (∃ t : ℝ, 0 < t ∧ v + t • u ∈ {q} ∪ openSegment ℝ p q ∪ openSegment ℝ q r)) :
    Hidden c p q r u v := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht, (ht' | ⟨a, b, ha, hb, hab, e⟩) | ⟨a, b, ha, hb, hab, e⟩⟩ |
    ⟨t, ht, (ht' | ⟨a, b, ha, hb, hab, e⟩) | ⟨a, b, ha, hb, hab, e⟩⟩
  · obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e⟩ := pos_weights4 ht
    exact ⟨m₀, m₁, m₂, m₃, t, h0.le, h1.le, h2.le, h3.le, hm, e, .inl h2, .inl h0, .inl h0, .inl h1⟩
  · have e : v - t • u = c := ht'
    exact ⟨1, 0, 0, 0, -t, by simp, by simp, by simp, by simp, by simp,
      by linear_combination (norm := module) e, by simp [ht], by simp, by simp, by simp [ht]⟩
  · exact ⟨a, b, 0, 0, -t, ha.le, hb.le, by simp, by simp, by linarith,
      by linear_combination (norm := module) -e, by simp [ht], by simp [ha], by simp [ha], by simp [hb]⟩
  · exact ⟨a, 0, 0, b, -t, ha.le, by simp, by simp, hb.le, by linarith,
      by linear_combination (norm := module) -e, by simp [hb], by simp [ha], by simp [ha], by simp [ht]⟩
  · have e : v + t • u = q := ht'
    exact ⟨0, 0, 1, 0, t, by simp, by simp, by simp, by simp, by simp,
      by linear_combination (norm := module) e, by simp, by simp [ht], by simp [ht], by simp⟩
  · exact ⟨0, a, b, 0, t, by simp, ha.le, hb.le, by simp, by linarith,
      by linear_combination (norm := module) -e, by simp [hb], by simp [ht], by simp [ha], by simp [ha]⟩
  · exact ⟨0, 0, a, b, t, by simp, by simp, ha.le, hb.le, by linarith,
      by linear_combination (norm := module) -e, by simp [ha], by simp [hb], by simp [ht], by simp [ha]⟩

/-- The depths do not alternate around a 4-cycle: `z 0` and `z 2` are not both above (or level with) `z 1` and `z 3`,
and not both below. -/
def NonAlt (z : ZMod 4 → ℝ) : Prop :=
  (z 0 < z 1 ∨ z 0 < z 3 ∨ z 2 < z 1 ∨ z 2 < z 3) ∧ (z 1 < z 0 ∨ z 3 < z 0 ∨ z 1 < z 2 ∨ z 3 < z 2)

theorem NonAlt.isCyclicUnimodal {z : ZMod 4 → ℝ} (hinj : Function.Injective z) (h : NonAlt z) :
    IsCyclicUnimodal z := by
  refine ⟨hinj, ?_⟩
  have a0 : ((0 : ZMod 4) - 1) = 3 := by decide
  have a1 : ((1 : ZMod 4) - 1) = 0 := by decide
  have a2 : ((2 : ZMod 4) - 1) = 1 := by decide
  have a3 : ((3 : ZMod 4) - 1) = 2 := by decide
  have b0 : ((0 : ZMod 4) + 1) = 1 := by decide
  have b1 : ((1 : ZMod 4) + 1) = 2 := by decide
  have b2 : ((2 : ZMod 4) + 1) = 3 := by decide
  have b3 : ((3 : ZMod 4) + 1) = 0 := by decide
  rw [Finset.card_filter]
  change ∑ i ∈ ({0, 1, 2, 3} : Finset (ZMod 4)), _ = 1
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [a0, a1, a2, a3, b0, b1, b2, b3]
  obtain ⟨h1, h2⟩ := h
  rcases (hinj.ne (by decide : (0 : ZMod 4) ≠ 1)).lt_or_gt with e0 | e0 <;>
  rcases (hinj.ne (by decide : (1 : ZMod 4) ≠ 2)).lt_or_gt with e1 | e1 <;>
  rcases (hinj.ne (by decide : (2 : ZMod 4) ≠ 3)).lt_or_gt with e2 | e2 <;>
  rcases (hinj.ne (by decide : (3 : ZMod 4) ≠ 0)).lt_or_gt with e3 | e3 <;>
  first
  | (exfalso; linarith)
  | (exfalso; rcases h1 with h1 | h1 | h1 | h1 <;> linarith)
  | (exfalso; rcases h2 with h2 | h2 | h2 | h2 <;> linarith)
  | simp [e0, e1, e2, e3, e0.not_gt, e1.not_gt, e2.not_gt, e3.not_gt]

theorem isOpen_nonAlt : IsOpen {z | NonAlt z} := by
  have h : ∀ i j : ZMod 4, IsOpen {z : ZMod 4 → ℝ | z i < z j} := fun i j =>
    isOpen_lt (continuous_apply i) (continuous_apply j)
  exact ((h 0 1).union ((h 0 3).union ((h 2 1).union (h 2 3)))).inter
    ((h 1 0).union ((h 3 0).union ((h 1 2).union (h 3 2))))

theorem NonAlt.smul {z : ZMod 4 → ℝ} {s : ℝ} (hs : 0 < s) (h : NonAlt z) : NonAlt fun i => s * z i := by
  simpa only [NonAlt, mul_lt_mul_iff_right₀ hs] using h

/-- If the segment `cq` passes above `pr` (by `T`), and `c`, `q` are not both above or level with `p` and `r`,
then one of `p`, `r` is lower than one of `c`, `q`. -/
theorem exists_lower_of_crossing {l' l m' m T c p q r : ℝ} (hl' : 0 < l') (hl : 0 < l) (hll : l' + l = 1)
    (hm' : 0 < m') (hm : 0 < m) (hmm : m' + m = 1) (hT : 0 ≤ T)
    (e : l' * c + l * q = m' * p + m * r + T) (h : c < p ∨ c < r ∨ q < p ∨ q < r) :
    p < c ∨ r < c ∨ p < q ∨ r < q := by
  by_contra hn
  simp only [not_or, not_lt] at hn
  obtain ⟨n1, n2, n3, n4⟩ := hn
  have zero : ∀ {s x : ℝ}, 0 < s → 0 ≤ s * x → s * x ≤ 0 → x = 0 := fun hs h0 h1 =>
    (mul_eq_zero.1 (le_antisymm h1 h0)).resolve_left hs.ne'
  obtain rfl : l' = 1 - l := by linarith
  obtain rfl : m' = 1 - m := by linarith
  rcases le_total c q with hcq | hcq
  · have k1 := mul_nonneg hm'.le (sub_nonneg.2 n3)
    have k2 := mul_nonneg hm.le (sub_nonneg.2 n4)
    have k3 := mul_nonneg hl'.le (sub_nonneg.2 hcq)
    have z1 := zero hm' k1 (by linarith)
    have z2 := zero hm k2 (by linarith)
    have z3 := zero hl' k3 (by linarith)
    rcases h with h | h | h | h <;> linarith
  · have k1 := mul_nonneg hm'.le (sub_nonneg.2 n1)
    have k2 := mul_nonneg hm.le (sub_nonneg.2 n2)
    have k3 := mul_nonneg hl.le (sub_nonneg.2 hcq)
    have z1 := zero hm' k1 (by linarith)
    have z2 := zero hm k2 (by linarith)
    have z3 := zero hl k3 (by linarith)
    rcases h with h | h | h | h <;> linarith

/-- The theorem for a positively oriented corner, in coordinates. The last two conditions say that `c` and
`q` are not both above `p` and `r`, and not both below. -/
theorem hasInwardMotion_of_quad {V : Finset ℝ³} {c p q r u : ℝ³} {a b g : ℝ} (hc : c ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (hr : r ∈ V) (hD : 0 < det3 (p - c) (r - c) u)
    (e : q - c = a • (p - c) + b • (r - c) + g • u) (ha : 0 < a) (hb : 0 < b) (hab : 1 < a + b)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r → Hidden c p q r u v)
    (h1 : ⟪c, u⟫ < ⟪p, u⟫ ∨ ⟪c, u⟫ < ⟪r, u⟫ ∨ ⟪q, u⟫ < ⟪p, u⟫ ∨ ⟪q, u⟫ < ⟪r, u⟫)
    (h2 : ⟪p, u⟫ < ⟪c, u⟫ ∨ ⟪r, u⟫ < ⟪c, u⟫ ∨ ⟪p, u⟫ < ⟪q, u⟫ ∨ ⟪r, u⟫ < ⟪q, u⟫) : HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp [det3] at hD
  set P := p - c with hP
  set R := r - c with hR
  have ep : p = c + P := by simp [hP]
  have er : r = c + R := by simp [hR]
  have eq' : q = c + (a • P + b • R + g • u) := by rw [← e]; abel
  have T := @tiltSign_coord P R u
  -- the four edges, tested at a point with coordinates `x`, `y`, `z`
  have E0 : ∀ (v : ℝ³) (x y z : ℝ), v - c = x • P + y • R + z • u → (0 < y ∨ y = 0 ∧ 0 < z) →
      TiltSign (p - c) (v - c) u (c - q) := fun v x y z hv h =>
    T hD 1 0 0 x y z a b g (by rw [hP]; module) hv (by rw [eq']; abel)
      (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith only [mul_pos hb h.2]⟩)
  have E3 : ∀ (v : ℝ³) (x y z : ℝ), v - c = x • P + y • R + z • u → (0 < x ∨ x = 0 ∧ 0 < z) →
      TiltSign (c - r) (v - r) u (c - q) := fun v x y z hv h =>
    T hD 0 (-1) 0 x (y - 1) z a b g (by rw [er]; module)
      (by rw [er]; linear_combination (norm := module) hv) (by rw [eq']; abel)
      (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith only [mul_pos ha h.2]⟩)
  have E1 : ∀ (v : ℝ³) (x y z : ℝ), v - c = x • P + y • R + z • u →
      (0 < (a - 1) * y - b * (x - 1) ∨ (a - 1) * y - b * (x - 1) = 0 ∧
        0 < b * ((a - 1) * z - g * (x - 1)) - a * (b * z - g * y)) →
      TiltSign (q - p) (v - p) u (c - q) := fun v x y z hv h =>
    T hD (a - 1) b g (x - 1) y z a b g (by rw [ep, eq']; module)
      (by rw [ep]; linear_combination (norm := module) hv) (by rw [eq']; abel) h
  have E2 : ∀ (v : ℝ³) (x y z : ℝ), v - c = x • P + y • R + z • u →
      (0 < -a * (y - b) - (1 - b) * (x - a) ∨ -a * (y - b) - (1 - b) * (x - a) = 0 ∧
        0 < b * (-a * (z - g) - -g * (x - a)) - a * ((1 - b) * (z - g) - -g * (y - b))) →
      TiltSign (r - q) (v - q) u (c - q) := fun v x y z hv h =>
    T hD (-a) (1 - b) (-g) (x - a) (y - b) (z - g) a b g (by rw [er, eq']; module)
      (by rw [eq']; linear_combination (norm := module) hv) (by rw [eq']; abel) h
  have cc : c - c = (0 : ℝ) • P + (0 : ℝ) • R + (0 : ℝ) • u := by module
  have cp : p - c = (1 : ℝ) • P + (0 : ℝ) • R + (0 : ℝ) • u := by rw [← hP]; module
  have cr : r - c = (0 : ℝ) • P + (1 : ℝ) • R + (0 : ℝ) • u := by rw [← hR]; module
  refine hasInwardMotion_of_tilted_unimodal V u (c - q) hu (k := 4) (by norm_num) ![c, p, q, r] ?_ ?_ ?_
    NonAlt isOpen_nonAlt (fun z s hs h => h.smul hs) ⟨h1, h2⟩ (fun z hz h => h.isCyclicUnimodal hz)
  · intro i; fin_cases i <;> assumption
  · intro i j hi hj
    have hcase : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 1 →
        (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨
          (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by decide
    rcases hcase i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact E0 q _ _ _ e (.inl hb)
    · exact E0 r _ _ _ cr (.inl one_pos)
    · exact E1 r _ _ _ cr (.inl (by linarith))
    · exact E1 c _ _ _ cc (.inl (by linarith))
    · exact E2 c _ _ _ cc (.inl (by linarith only [ha]))
    · exact E2 p _ _ _ cp (.inl (by linarith only [hab]))
    · exact E3 p _ _ _ cp (.inl one_pos)
    · exact E3 q _ _ _ e (.inl ha)
  · intro v hv hne i
    obtain ⟨m₀, m₁, m₂, m₃, t, k0, k1, k2, k3, hm, ev, a1, a2, a3, a4⟩ :=
      hV v hv (hne 0) (hne 1) (hne 2) (hne 3)
    have co : v - c = (m₁ + m₂ * a) • P + (m₃ + m₂ * b) • R + (m₂ * g - t) • u := by
      have : v = m₀ • c + m₁ • p + m₂ • q + m₃ • r - t • u := by rw [← ev]; abel
      rw [this, ep, er, eq']
      have hm' : m₀ = 1 - m₁ - m₂ - m₃ := by linarith
      rw [hm']; module
    have all : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    have i2a := mul_nonneg k2 ha.le
    have i2b := mul_nonneg k2 hb.le
    have i0a := mul_nonneg k0 ha.le
    have i0b := mul_nonneg k0 hb.le
    have hs : 0 < a + b - 1 := by linarith
    have i1 := mul_nonneg k1 hs.le
    have i3 := mul_nonneg k3 hs.le
    rcases all with rfl | rfl | rfl | rfl
    · refine E0 v _ _ _ co ?_
      rcases lt_or_eq_of_le (add_nonneg k3 i2b) with h | h
      · exact .inl h
      · have z3 : m₃ = 0 := by linarith
        have z2 : m₂ = 0 := (mul_eq_zero.1 (by linarith : m₂ * b = 0)).resolve_right hb.ne'
        simp only [z2, z3, lt_irrefl, false_or] at a1
        exact .inr ⟨h.symm, by rw [z2]; linarith⟩
    · refine E1 v _ _ _ co ?_
      have key : (a - 1) * (m₃ + m₂ * b) - b * (m₁ + m₂ * a - 1) = m₀ * b + m₃ * (a + b - 1) := by
        linear_combination -b * hm
      rw [key]
      rcases lt_or_eq_of_le (add_nonneg i0b i3) with h | h
      · exact .inl h
      · have z0 : m₀ = 0 := (mul_eq_zero.1 (by linarith : m₀ * b = 0)).resolve_right hb.ne'
        have z3 : m₃ = 0 := (mul_eq_zero.1 (by linarith : m₃ * (a + b - 1) = 0)).resolve_right hs.ne'
        simp only [z0, z3, lt_irrefl, false_or] at a2
        refine .inr ⟨h.symm, ?_⟩
        have : m₁ = 1 - m₂ := by linarith
        rw [z3, this]
        linarith only [mul_pos a2 hb]
    · refine E2 v _ _ _ co ?_
      have key : -a * (m₃ + m₂ * b - b) - (1 - b) * (m₁ + m₂ * a - a) = m₀ * a + m₁ * (a + b - 1) := by
        linear_combination -a * hm
      rw [key]
      rcases lt_or_eq_of_le (add_nonneg i0a i1) with h | h
      · exact .inl h
      · have z0 : m₀ = 0 := (mul_eq_zero.1 (by linarith : m₀ * a = 0)).resolve_right ha.ne'
        have z1 : m₁ = 0 := (mul_eq_zero.1 (by linarith : m₁ * (a + b - 1) = 0)).resolve_right hs.ne'
        simp only [z0, z1, lt_irrefl, false_or] at a3
        refine .inr ⟨h.symm, ?_⟩
        have : m₃ = 1 - m₂ := by linarith
        rw [z1, this]
        linarith only [mul_pos a3 ha]
    · refine E3 v _ _ _ co ?_
      rcases lt_or_eq_of_le (add_nonneg k1 i2a) with h | h
      · exact .inl h
      · have z1 : m₁ = 0 := by linarith
        have z2 : m₂ = 0 := (mul_eq_zero.1 (by linarith : m₂ * a = 0)).resolve_right ha.ne'
        simp only [z1, z2, lt_irrefl, false_or] at a4
        exact .inr ⟨h.symm, by rw [z2]; linarith⟩

/-- If the diagonals `cq` and `pr` cross in the shadow along `u`, then `q` has these coordinates. -/
theorem coord_of_crossing {c p q r u : ℝ³} {l' l t m' m : ℝ} (hl' : 0 < l') (hl : 0 < l) (hll : l' + l = 1)
    (hmm : m' + m = 1) (e : m' • p + m • r = l' • c + l • q - t • u) :
    q - c = (m' / l) • (p - c) + (m / l) • (r - c) + (t / l) • u ∧ 1 < m' / l + m / l := by
  have e' : l • (q - c) = m' • (p - c) + m • (r - c) + t • u := by
    rw [show l' = 1 - l by linarith, show m' = 1 - m by linarith] at e
    rw [show m' = 1 - m by linarith]
    linear_combination (norm := module) -e
  refine ⟨?_, by rw [← add_div, hmm, one_lt_div hl]; linarith⟩
  rw [← inv_smul_smul₀ hl.ne' (q - c), e']; module

/-- The heights at the crossing. -/
theorem height_of_crossing {c p q r u : ℝ³} {l' l t m' m : ℝ} (e : m' • p + m • r = l' • c + l • q - t • u)
    (w : ℝ³) : l' * ⟪c, w⟫ + l * ⟪q, w⟫ = m' * ⟪p, w⟫ + m * ⟪r, w⟫ + t * ⟪u, w⟫ := by
  have := congrArg (fun y => ⟪y, w⟫) e
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left] at this
  linarith

/-- The theorem for a corner that spans space. -/
theorem hasInwardMotion_of_quadCorner {V : Finset ℝ³} {c p q r u : ℝ³} (hc : c ∈ V) (hp : p ∈ V)
    (hq : q ∈ V) (hr : r ∈ V) (hD : det3 (p - c) (r - c) u ≠ 0)
    (hx : ∃ y ∈ openSegment ℝ c q, ∃ t : ℝ, 0 ≤ t ∧ y - t • u ∈ openSegment ℝ p r)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ q → v ≠ r → Hidden c p q r u v)
    (h1 : ⟪c, u⟫ < ⟪p, u⟫ ∨ ⟪c, u⟫ < ⟪r, u⟫ ∨ ⟪q, u⟫ < ⟪p, u⟫ ∨ ⟪q, u⟫ < ⟪r, u⟫) : HasInwardMotion V := by
  obtain ⟨_, ⟨l', l, hl', hl, hll, rfl⟩, t, ht, m', m, hm', hm, hmm, e⟩ := hx
  obtain ⟨eq', hab⟩ := coord_of_crossing hl' hl hll hmm e
  have h2 := exists_lower_of_crossing hl' hl hll hm' hm hmm
    (mul_nonneg ht (real_inner_self_nonneg (x := u))) (height_of_crossing e u) h1
  rcases lt_or_gt_of_ne hD with hD | hD
  · refine hasInwardMotion_of_quad (a := m / l) (b := m' / l) (g := t / l) hc hr hq hp ?_ ?_
      (by positivity) (by positivity) (by linarith only [hab])
      (fun v hv v1 v2 v3 v4 => (hV v hv v1 v4 v3 v2).swap) (by clear * - h1 h2; tauto) (by clear * - h1 h2; tauto)
    · linarith [det3_swap (r - c) (p - c) u]
    · rw [eq']; abel
  · exact hasInwardMotion_of_quad hc hp hq hr hD eq' (by positivity) (by positivity) hab hV h1 h2

/-- Four points that span space have a nonzero determinant. -/
theorem det3_ne_zero_of_affineIndependent {c p r d : ℝ³} (h : AffineIndependent ℝ ![c, p, r, d]) :
    det3 (p - c) (r - c) (d - c) ≠ 0 := by
  intro h0
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)).1 h
  have h3 : LinearIndependent ℝ ![p - c, r - c, d - c] := by
    have := hli.comp (fun i : Fin 3 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {x : Fin 4 // x ≠ 0}))
      (fun i j hij => by simpa using hij)
    convert this using 1
    ext i : 1; fin_cases i <;> rfl
  have h4 := h3.map' (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
    (LinearMap.ker_eq_bot.2 (EuclideanSpace.equiv (Fin 3) ℝ).injective)
  have h5 := (Matrix.linearIndependent_row_iff_isUnit
    (A := Matrix.of ((EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap ∘ ![p - c, r - c, d - c]))).1 h4
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h5
  refine h5 ?_
  rw [← h0, det3_expand, Matrix.det_fin_three]
  simp; ring

/-! ### The triangle -/

/-- The rim `c p r` along `u`, tilted away from the middle of `pr`. -/
theorem hasInwardMotion_of_triangle {V : Finset ℝ³} {c p r u : ℝ³} (hc : c ∈ V) (hp : p ∈ V) (hr : r ∈ V)
    (hD : 0 < det3 (p - c) (r - c) u)
    (hV : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ r → ∃ x y z : ℝ, v - c = x • (p - c) + y • (r - c) + z • u ∧
      (0 < y ∨ y = 0 ∧ 0 < z) ∧ (0 < x ∨ x = 0 ∧ 0 < z) ∧ (x + y < 1 ∨ x + y = 1 ∧ z < 0)) :
    HasInwardMotion V := by
  have hu : u ≠ 0 := by rintro rfl; simp [det3] at hD
  set P := p - c with hP
  set R := r - c with hR
  have ep : p = c + P := by simp [hP]
  have er : r = c + R := by simp [hR]
  have T := @tiltSign_coord P R u
  have ev : -(P + R) = -((1 : ℝ) • P + (1 : ℝ) • R + (0 : ℝ) • u) := by module
  have E : ∀ (v : ℝ³) (x y z : ℝ), v - c = x • P + y • R + z • u →
      ((0 < y ∨ y = 0 ∧ 0 < z) → TiltSign (p - c) (v - c) u (-(P + R))) ∧
      ((x + y < 1 ∨ x + y = 1 ∧ z < 0) → TiltSign (r - p) (v - p) u (-(P + R))) ∧
      ((0 < x ∨ x = 0 ∧ 0 < z) → TiltSign (c - r) (v - r) u (-(P + R))) := by
    intro v x y z hv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact T hD 1 0 0 x y z 1 1 0 (by rw [hP]; module) hv ev
        (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact T hD (-1) 1 0 (x - 1) y z 1 1 0 (by rw [ep, er]; module)
        (by rw [ep]; linear_combination (norm := module) hv) ev
        (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
    · exact T hD 0 (-1) 0 x (y - 1) z 1 1 0 (by rw [er]; module)
        (by rw [er]; linear_combination (norm := module) hv) ev
        (h.imp (fun h => by linarith) fun h => ⟨by linarith [h.1], by linarith [h.2]⟩)
  refine hasInwardMotion_of_tilted_unimodal V u (-(P + R)) hu (k := 3) le_rfl ![c, p, r] ?_ ?_ ?_
    (fun _ => True) (by simp) (fun _ _ _ _ => trivial) trivial
    (fun z hz _ => isCyclicUnimodal_three hz)
  · intro i; fin_cases i <;> assumption
  · intro i j hi hj
    have hcase : ∀ i j : ZMod 3, j ≠ i → j ≠ i + 1 →
        (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by decide
    rcases hcase i j hi hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (E r 0 1 0 (by rw [← hR]; module)).1 (.inl one_pos)
    · exact (E c 0 0 0 (by module)).2.1 (.inl (by norm_num))
    · exact (E p 1 0 0 (by rw [← hP]; module)).2.2 (.inl one_pos)
  · intro v hv hne i
    obtain ⟨x, y, z, e, h1, h2, h3⟩ := hV v hv (hne 0) (hne 1) (hne 2)
    have all : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases all with rfl | rfl | rfl
    exacts [(E v x y z e).1 h1, (E v x y z e).2.1 h3, (E v x y z e).2.2 h2]

end Minimality.AcuteCorner

namespace MinimalityExtra

open Minimality.AcuteCorner

theorem quadrilateralCornerIsLocallyRupert : QuadrilateralCornerIsLocallyRupert := by
  intro V c d p q r hc hp hq hr hi hx hV h
  refine (hasInwardMotion_of_quadCorner hc hp hq hr (det3_ne_zero_of_affineIndependent hi) hx
    (fun v hv v1 v2 v3 v4 => hidden_of_position (hV v hv v1 v2 v3 v4)) ?_).isLocallyRupert
  simp only [min_lt_iff, lt_max_iff] at h
  rcases h with (h | h) | h | h
  exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr h))]

/-- An acute angle at `c` says that `p` or `r` is higher than `c`. -/
theorem acuteCornerIsLocallyRupert : AcuteCornerIsLocallyRupert := by
  intro V c d p q r hc hp hq hr hi hx hV h
  refine quadrilateralCornerIsLocallyRupert V c d p q r hc hp hq hr hi hx hV ?_
  simp only [inner_sub_left, sub_pos] at h
  exact (min_le_left _ _).trans_lt (lt_max_iff.2 h)

theorem triangularCornerIsLocallyRupert : TriangularCornerIsLocallyRupert := by
  intro V c d p r hc hp hr hi hV
  have hD := det3_ne_zero_of_affineIndependent hi
  have key : ∀ v ∈ V, v ≠ c → v ≠ p → v ≠ r → ∃ x y z : ℝ,
      v - c = x • (p - c) + y • (r - c) + z • (d - c) ∧
      (0 < y ∨ y = 0 ∧ 0 < z) ∧ (0 < x ∨ x = 0 ∧ 0 < z) ∧ (x + y < 1 ∨ x + y = 1 ∧ z < 0) := by
    intro v hv v1 v2 v3
    rcases hV v hv v1 v2 v3 with ⟨t, ht⟩ |
      ⟨t, ht, (ht' | ⟨a, b, ha, hb, hab, e⟩) | ⟨a, b, ha, hb, hab, e⟩⟩ | ⟨t, ht, a, b, ha, hb, hab, e⟩
    · rw [show ({c, p, r} : Set ℝ³) = {c, p, r, r} by simp] at ht
      obtain ⟨m₀, m₁, m₂, m₃, h0, h1, h2, h3, hm, e⟩ := pos_weights4 ht
      refine ⟨m₁, m₂ + m₃, -t, ?_, .inl (by linarith), .inl h1, .inl (by linarith)⟩
      have : m₀ = 1 - m₁ - m₂ - m₃ := by linarith
      rw [this] at e
      linear_combination (norm := module) e
    · have e : v - t • (d - c) = c := ht'
      exact ⟨0, 0, t, by linear_combination (norm := module) e, .inr ⟨rfl, ht⟩, .inr ⟨rfl, ht⟩,
        .inl (by norm_num)⟩
    · refine ⟨b, 0, t, ?_, .inr ⟨rfl, ht⟩, .inl hb, .inl (by linarith)⟩
      rw [show a = 1 - b by linarith] at e
      linear_combination (norm := module) -e
    · refine ⟨0, b, t, ?_, .inl hb, .inr ⟨rfl, ht⟩, .inl (by linarith)⟩
      rw [show a = 1 - b by linarith] at e
      linear_combination (norm := module) -e
    · refine ⟨a, b, -t, ?_, .inl hb, .inl ha, .inr ⟨hab, by linarith⟩⟩
      rw [show a = 1 - b by linarith] at e ⊢
      linear_combination (norm := module) -e
  rcases lt_or_gt_of_ne hD with hD | hD
  · refine (hasInwardMotion_of_triangle hc hr hp (u := d - c) ?_ fun v hv v1 v2 v3 => ?_).isLocallyRupert
    · linarith [det3_swap (r - c) (p - c) (d - c)]
    · obtain ⟨x, y, z, e, h1, h2, h3⟩ := key v hv v1 v3 v2
      exact ⟨y, x, z, by rw [e]; abel, h2, h1, by rwa [add_comm y x]⟩
  · exact (hasInwardMotion_of_triangle hc hp hr hD key).isLocallyRupert

end MinimalityExtra

end
