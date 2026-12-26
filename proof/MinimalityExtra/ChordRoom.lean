module

public import Minimality.Tilt
public import Minimality.L8T3
public import Minimality.ZModLemmas
public import Minimality.OctaTools

/-!
# Room at the midpoint of a chord

Take two points `S`, `R` of a plane and two chords perpendicular to the plane, with the midpoints `A`, `B` in the plane. The
segments `AB` and `SR` cross. These six points can be opened by a small motion, and the view can be chosen such that `B` is
well inside the shadow. The distance from `B` to the rim of the shadow has an explicit lower bound. So points close to `B` can
be added to the solid, and it is still locally Rupert.

Look almost along the chords. In a view `e - g`, with `g` in the plane, the picture is the projection to the plane that moves a
point at the height `z` by `z • g`. Let `R` be at least as far from the line `AB` as `S`.

* If `S` is not very close to the line, tilt along `AB`. The rim has the four corners `B - b e`, `S`, `A + a e`, `R`.
* If `S` is very close to the line, tilt also toward `R`. The rim is `B - b e`, `A - a e`, `A + a e`, `R`, and in some cases
  `S` is a fifth corner, between the ends of the chord at `A`.

In each case only the corner `A + a e` is higher than its neighbors.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Filter Minimality

namespace MinimalityExtra.ChordRoom

/-! ### A view with room at a point -/

/-- The point with the coordinates `d` in the frame `v`, `R`, `e` at `B`. -/
noncomputable def pt (B v R e : ℝ³) (d : ℝ × ℝ × ℝ) : ℝ³ := B + (d.1 • v + d.2.1 • R + d.2.2 • e)

/-- The picture of a point in the plane of `v` and `R`, in the view `e - α v - β R`. -/
def sh (α β : ℝ) (d : ℝ × ℝ × ℝ) : ℝ × ℝ := (d.1 + d.2.2 * α, d.2.1 + d.2.2 * β)

/-- Twice the area of the triangle `p q r`, positive if it turns to the left. -/
def turn (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem det3_pt (B v R e : ℝ³) (α β : ℝ) (p q r : ℝ × ℝ × ℝ) :
    Minimality.det3 (pt B v R e q - pt B v R e p) (pt B v R e r - pt B v R e p) (e - α • v - β • R) =
      Minimality.det3 v R e * turn (sh α β p) (sh α β q) (sh α β r) := by
  simp only [Minimality.det3_expand, pt, sh, turn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem abs_det3_le_norms (a b c : ℝ³) : |Minimality.det3 a b c| ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
  have h : ‖Minimality.cross a b‖ ≤ ‖a‖ * ‖b‖ := by
    refine (abs_le_of_sq_le_sq' (?_ : _ ^ 2 ≤ _ ^ 2) (by positivity)).2
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith only [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- If all corners except `t` have a higher neighbor, then there is one hill. -/
theorem isCyclicUnimodal_of_higher_neighbor {k : ℕ} [NeZero k] (hk : 2 ≤ k) {z : ZMod k → ℝ}
    (hinj : Function.Injective z) (t : ZMod k) (h : ∀ i, i ≠ t → z i < z (i + 1) ∨ z i < z (i - 1)) :
    IsCyclicUnimodal z := by
  have key : ∀ i, z (i - 1) < z i ∧ z (i + 1) < z i → i = t := fun i hi => by
    by_contra hne
    rcases h i hne with h | h <;> linarith [hi.1, hi.2]
  exact isCyclicUnimodal_of_atMostOne hk hinj fun i j hi hj => (key i hi).trans (key j hj).symm

/-- **A view with one hill and room at `B`.** Let `C` be the corners of the rim in the view `u = e - α v - β R`, all but one
with a higher neighbor. Every other point is either strictly inside the picture, or closer to `B` than `c`, where `c` is less
than the distance of `B` from the sides. Then there is a small motion that opens the solid. -/
theorem hasInwardMotion_of_room {k : ℕ} [NeZero k] (hk : 3 ≤ k) {K : Finset ℝ³} {B v R e u : ℝ³} {α β c κ : ℝ}
    (hu : u = e - α • v - β • R) (hu0 : u ≠ 0) (hJ : 0 < Minimality.det3 v R e) (C : ZMod k → ℝ × ℝ × ℝ) (t : ZMod k)
    (hC : ∀ i, pt B v R e (C i) ∈ K)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 → 0 < turn (sh α β (C i)) (sh α β (C (i + 1))) (sh α β (C j)))
    (hpeak : ∀ i, i ≠ t → ⟪pt B v R e (C i), u⟫ < ⟪pt B v R e (C (i + 1)), u⟫ ∨
      ⟪pt B v R e (C i), u⟫ < ⟪pt B v R e (C (i - 1)), u⟫)
    (hlen : ∀ i, ‖pt B v R e (C (i + 1)) - pt B v R e (C i)‖ ≤ 1)
    (hκ : c * ‖u‖ ≤ Minimality.det3 v R e * κ) (hroom : ∀ i, κ ≤ turn (sh α β (C i)) (sh α β (C (i + 1))) (0, 0))
    (hrest : ∀ p ∈ K, (∀ i, p ≠ pt B v R e (C i)) →
      (∃ d, p = pt B v R e d ∧ ∀ i, 0 < turn (sh α β (C i)) (sh α β (C (i + 1))) (sh α β d)) ∨ ‖p - B‖ < c) :
    HasInwardMotion K := by
  have hB : B = pt B v R e (0, 0, 0) := by simp [pt]
  have hsB : sh α β (0, 0, 0) = (0, 0) := by simp [sh]
  refine hasInwardMotion_of_tilted_unimodal' K u 0 hu0 hk (fun i => pt B v R e (C i)) hC (fun i j h1 h2 => Or.inl ?_)
    (fun p hp hne i => Or.inl ?_) (fun z => ∀ i, i ≠ t → z i < z (i + 1) ∨ z i < z (i - 1)) ?_ ?_ ?_
    (fun z hz h => isCyclicUnimodal_of_higher_neighbor (by omega) hz t h)
  · rw [hu, det3_pt]; exact mul_pos hJ (hcyc i j h1 h2)
  · rcases hrest p hp hne with ⟨d, rfl, hd⟩ | hlt
    · rw [hu, det3_pt]; exact mul_pos hJ (hd i)
    · set s := pt B v R e (C (i + 1)) - pt B v R e (C i) with hs
      have h1 : Minimality.det3 s (p - pt B v R e (C i)) u =
          Minimality.det3 s (B - pt B v R e (C i)) u + Minimality.det3 s (p - B) u := by
        simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
      have h2 : Minimality.det3 s (B - pt B v R e (C i)) u =
          Minimality.det3 v R e * turn (sh α β (C i)) (sh α β (C (i + 1))) (0, 0) := by
        conv_lhs => rw [show B - pt B v R e (C i) = pt B v R e (0, 0, 0) - pt B v R e (C i) by rw [← hB]]
        rw [hs, hu, det3_pt, hsB]
      have h3 := (abs_le.1 (abs_det3_le_norms s (p - B) u)).1
      have h4 : ‖s‖ * ‖p - B‖ * ‖u‖ < c * ‖u‖ := by
        refine mul_lt_mul_of_pos_right (lt_of_le_of_lt ?_ hlt) (norm_pos_iff.2 hu0)
        exact mul_le_of_le_one_left (norm_nonneg _) (hlen i)
      have h5 := mul_le_mul_of_nonneg_left (hroom i) hJ.le
      rw [h1, h2]; linarith
  · simp only [Set.ofPred_forall, Set.ofPred_or]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ => ?_
    have hc : ∀ j : ZMod k, Continuous fun z : ZMod k → ℝ => z j := fun j => continuous_apply j
    exact (isOpen_lt (hc i) (hc (i + 1))).union (isOpen_lt (hc i) (hc (i - 1)))
  · intro z r hr h i hi
    exact (h i hi).imp (fun h => mul_lt_mul_of_pos_left h hr) fun h => mul_lt_mul_of_pos_left h hr
  · exact Eventually.of_forall fun ε => by simpa using hpeak

/-! ### The six points -/

/-- The coordinates of the six points `S = l v - n R`, `R`, `A ± a e = v ± a e`, `B ± b e`. -/
def Six (a b l n : ℝ) (d : ℝ × ℝ × ℝ) : Prop :=
  d = (l, -n, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, a) ∨ d = (1, 0, -a) ∨ d = (0, 0, b) ∨ d = (0, 0, -b)

/-- The six points, with diameter at most 1, and other points of `K` close to `B`. The segments from `B` to `v` and from
`S` to `R` cross, and `S` is not farther from the line `AB` than `R`. -/
structure Data (K : Finset ℝ³) (B v R e : ℝ³) (a b l n m c w : ℝ) : Prop where
  mem : ∀ d, Six a b l n d → pt B v R e d ∈ K
  len : ∀ d d', Six a b l n d → Six a b l n d' → ‖pt B v R e d - pt B v R e d'‖ ≤ 1
  near : ∀ p ∈ K, (∃ d, Six a b l n d ∧ p = pt B v R e d) ∨ ‖p - B‖ < c
  ee : ⟪e, e⟫ = 1
  ve : ⟪v, e⟫ = 0
  Re : ⟪R, e⟫ = 0
  v1 : ‖v‖ ≤ 1
  R1 : ‖R‖ ≤ 1
  S1 : ‖l • v - n • R‖ ≤ 1
  m0 : 0 < m
  m1 : m ≤ 1 / 2
  ma : m ≤ a
  mb : m ≤ b
  a1 : a ≤ 1 / 2
  b1 : b ≤ 1 / 2
  l0 : 0 < l
  n0 : 0 < n
  n1 : n ≤ 1
  ln : l < 1 + n
  w0 : 0 < w
  c1 : c ≤ m ^ 4 * w ^ 2 / 600

variable {K : Finset ℝ³} {B v R e : ℝ³} {a b l n m c w : ℝ}

theorem inner_pt (D : Data K B v R e a b l n m c w) (α β x y z : ℝ) :
    ⟪pt B v R e (x, y, z), e - α • v - β • R⟫ = ⟪B, e - α • v - β • R⟫ + z -
      ⟪x • v + y • R, α • v + β • R⟫ := by
  have h1 := D.ee
  have h2 := D.ve
  have h3 := D.Re
  have h2' : ⟪e, v⟫ = 0 := by rw [real_inner_comm]; exact h2
  have h3' : ⟪e, R⟫ = 0 := by rw [real_inner_comm]; exact h3
  simp only [pt, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right, h1, h2, h3,
    h2', h3']
  ring

/-- What all three views `e - τ v - τ σ R` with `τ = m / 8` have in common: the length of the view direction, and the depths. -/
theorem view_facts (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ Minimality.det3 v R e) {σ : ℝ} (h0 : 0 ≤ σ)
    (h1 : σ ≤ 1) : e - (m / 8) • v - (m / 8 * σ) • R ≠ 0 ∧
      c * ‖e - (m / 8) • v - (m / 8 * σ) • R‖ ≤ Minimality.det3 v R e * (m ^ 4 / 256) ∧
      ∀ q : ℝ³, ‖q‖ ≤ 1 → |⟪q, (m / 8) • v + (m / 8 * σ) • R⟫| ≤ m / 4 := by
  have hm := D.m0
  set g := (m / 8) • v + (m / 8 * σ) • R with hg
  have hu : e - (m / 8) • v - (m / 8 * σ) • R = e - g := by rw [hg]; abel
  have hgn : ‖g‖ ≤ m / 4 := by
    have a1 : ‖(m / 8) • v‖ ≤ m / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) D.v1
    have a2 : ‖(m / 8 * σ) • R‖ ≤ m / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) h1).trans D.R1)
    linarith [norm_add_le ((m / 8) • v) ((m / 8 * σ) • R)]
  have heg : ⟪e, g⟫ = 0 := by
    rw [hg, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, D.ve, real_inner_comm, D.Re]
    ring
  have hsq : ‖e - g‖ ^ 2 = 1 + ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, heg, ← real_inner_self_eq_norm_sq e, D.ee]; ring
  have hle : ‖e - g‖ ≤ 1.01 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [hsq]
    nlinarith only [hm, hgn, norm_nonneg g, D.m1]
  rw [hu]
  refine ⟨fun h => ?_, ?_, fun q hq => ?_⟩
  · rw [h, norm_zero] at hsq
    linarith only [hsq, sq_nonneg ‖g‖]
  · have hw := D.w0
    have h3 : c * ‖e - g‖ ≤ m ^ 4 * w ^ 2 / 600 * 1.01 :=
      (mul_le_mul_of_nonneg_right D.c1 (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have h4 : w ^ 2 / 2 * (m ^ 4 / 256) ≤ Minimality.det3 v R e * (m ^ 4 / 256) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    have h5 : 0 < m ^ 4 * w ^ 2 := by positivity
    linarith only [h3, h4, h5]
  · refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hgn

theorem depth_facts (D : Data K B v R e a b l n m c w) {α β : ℝ}
    (h : ∀ q : ℝ³, ‖q‖ ≤ 1 → |⟪q, α • v + β • R⟫| ≤ m / 4) : ∃ D0 : ℝ, ∃ f : ℝ × ℝ × ℝ → ℝ,
      (∀ d, ⟪pt B v R e d, e - α • v - β • R⟫ = f d) ∧ f (0, 0, -b) = D0 - b ∧ f (1, 0, -a) < D0 - m / 2 ∧
      D0 + m / 2 < f (1, 0, a) ∧ |f (l, -n, 0) - D0| ≤ m / 4 ∧ |f (0, 1, 0) - D0| ≤ m / 4 := by
  have hm := D.m0
  have hv := abs_le.1 (h v D.v1)
  have hR := h R D.R1
  have hS := h _ D.S1
  refine ⟨⟪B, e - α • v - β • R⟫, _, fun d => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [inner_pt D]; simp; ring
  · rw [inner_pt D]; simp only [one_smul, zero_smul, add_zero]; linarith only [hm, D.ma, hv.1]
  · rw [inner_pt D]; simp only [one_smul, zero_smul, add_zero]; linarith only [hm, D.ma, hv.2]
  · rw [inner_pt D, show l • v + -n • R = l • v - n • R by rw [neg_smul, sub_eq_add_neg]]
    rw [show ∀ x y : ℝ, x + 0 - y - x = -y by intros; ring, abs_neg]; exact hS
  · rw [inner_pt D, zero_smul, one_smul, zero_add]
    rw [show ∀ x y : ℝ, x + 0 - y - x = -y by intros; ring, abs_neg]; exact hR

/-- The numbers `p = a τ` and `q = b τ`. -/
theorem size_facts (D : Data K B v R e a b l n m c w) :
    ∃ p q : ℝ, a * (m / 8) = p ∧ b * (m / 8) = q ∧ m ^ 2 / 8 ≤ p ∧ m ^ 2 / 8 ≤ q ∧ p ≤ 1 / 32 ∧ q ≤ 1 / 32 := by
  have := D.m0
  have := D.m1
  exact ⟨_, _, rfl, rfl, by nlinarith [D.ma], by nlinarith [D.mb], by nlinarith [D.a1, D.ma], by nlinarith [D.b1, D.mb]⟩

theorem mem_Six {d : ℝ × ℝ × ℝ} (h : d = (l, -n, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, a) ∨ d = (1, 0, -a) ∨ d = (0, 0, b) ∨
    d = (0, 0, -b)) : Six a b l n d := h

/-- The turns of the rim and the room at `B` in the first case, `g = τ v`. -/
theorem turns_far {p q l n κ : ℝ} (hp0 : 0 < p) (hq0 : 0 < q) (p1 : p ≤ 1 / 32) (q1 : q ≤ 1 / 32) (hl : 0 < l) (hn0 : 0 < n)
    (hn1 : n ≤ 1) (hln : l < 1 + n) (κ1 : κ ≤ n * q) :
    0 < turn (-q, 0) (l, -n) (1 + p, 0) ∧
      0 < turn (-q, 0) (l, -n) (0, 1) ∧
      0 < turn (-q, 0) (l, -n) (1 - p, 0) ∧
      0 < turn (-q, 0) (l, -n) (q, 0) ∧
      κ ≤ turn (-q, 0) (l, -n) (0, 0) ∧
      0 < turn (l, -n) (1 + p, 0) (-q, 0) ∧
      0 < turn (l, -n) (1 + p, 0) (0, 1) ∧
      0 < turn (l, -n) (1 + p, 0) (1 - p, 0) ∧
      0 < turn (l, -n) (1 + p, 0) (q, 0) ∧
      κ ≤ turn (l, -n) (1 + p, 0) (0, 0) ∧
      0 < turn (1 + p, 0) (0, 1) (-q, 0) ∧
      0 < turn (1 + p, 0) (0, 1) (l, -n) ∧
      0 < turn (1 + p, 0) (0, 1) (1 - p, 0) ∧
      0 < turn (1 + p, 0) (0, 1) (q, 0) ∧
      κ ≤ turn (1 + p, 0) (0, 1) (0, 0) ∧
      0 < turn (0, 1) (-q, 0) (l, -n) ∧
      0 < turn (0, 1) (-q, 0) (1 + p, 0) ∧
      0 < turn (0, 1) (-q, 0) (1 - p, 0) ∧
      0 < turn (0, 1) (-q, 0) (q, 0) ∧
      κ ≤ turn (0, 1) (-q, 0) (0, 0) := by
  have κ2 : n * q ≤ q := mul_le_of_le_one_left hq0.le hn1
  have κ0 : 0 < n * q := by positivity
  have κ3 : 0 < n * p := by positivity
  have κ4 : 0 < q * l := by positivity
  have κ5 : n * q ≤ n := mul_le_of_le_one_right hn0.le (by linarith)
  have κ6 : n * p ≤ n * (1 / 32) := mul_le_mul_of_nonneg_left p1 hn0.le
  simp only [turn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [κ0, κ3, κ6, hq0, hl, κ1, hp0,
    hln, κ5, p1, q1, κ2]

/-- The turns of the rim and the room at `B` in the second case, `g = τ (v + R)`. -/
theorem turns_hidden {p q l n κ : ℝ} (np : 4 * n < p) (nq : 4 * n < q) (p1 : p ≤ 1 / 32) (q1 : q ≤ 1 / 32) (hl : 0 < l)
    (hn0 : 0 < n) (hnl : n < 1 - l) (kp : κ ≤ p / 8) (kq : κ ≤ q / 8) :
    0 < turn (-q, -q) (1 - p, -p) (1 + p, p) ∧
      0 < turn (-q, -q) (1 - p, -p) (0, 1) ∧
      0 < turn (-q, -q) (1 - p, -p) (l, -n) ∧
      0 < turn (-q, -q) (1 - p, -p) (q, q) ∧
      κ ≤ turn (-q, -q) (1 - p, -p) (0, 0) ∧
      0 < turn (1 - p, -p) (1 + p, p) (-q, -q) ∧
      0 < turn (1 - p, -p) (1 + p, p) (0, 1) ∧
      0 < turn (1 - p, -p) (1 + p, p) (l, -n) ∧
      0 < turn (1 - p, -p) (1 + p, p) (q, q) ∧
      κ ≤ turn (1 - p, -p) (1 + p, p) (0, 0) ∧
      0 < turn (1 + p, p) (0, 1) (-q, -q) ∧
      0 < turn (1 + p, p) (0, 1) (1 - p, -p) ∧
      0 < turn (1 + p, p) (0, 1) (l, -n) ∧
      0 < turn (1 + p, p) (0, 1) (q, q) ∧
      κ ≤ turn (1 + p, p) (0, 1) (0, 0) ∧
      0 < turn (0, 1) (-q, -q) (1 - p, -p) ∧
      0 < turn (0, 1) (-q, -q) (1 + p, p) ∧
      0 < turn (0, 1) (-q, -q) (l, -n) ∧
      0 < turn (0, 1) (-q, -q) (q, q) ∧
      κ ≤ turn (0, 1) (-q, -q) (0, 0) := by
  have hp0 : 0 < p := by linarith only [np, hn0]
  have hq0 : 0 < q := by linarith only [nq, hn0]
  have κ1 : 0 < n * p := by positivity
  have κ2 : 0 < n * q := by positivity
  have κ3 : 0 < p * l := by positivity
  have κe : 0 < p * (1 - l - n) := mul_pos hp0 (by linarith)
  have κ4 : 0 < q * l := by positivity
  have κ5 : 0 < p * q := by positivity
  have κ6 : n * p ≤ n * (1 / 32) := mul_le_mul_of_nonneg_left p1 hn0.le
  have κ7 : n * q ≤ n * (1 / 32) := mul_le_mul_of_nonneg_left q1 hn0.le
  have κ8 : p * q ≤ p * (1 / 32) := mul_le_mul_of_nonneg_left q1 hp0.le
  have κ9 : p * q ≤ (1 / 32) * q := mul_le_mul_of_nonneg_right p1 hq0.le
  have κa : p * l ≤ p := mul_le_of_le_one_right hp0.le (by linarith only [hnl, κ1, κ6])
  have κb : q * l ≤ q := mul_le_of_le_one_right hq0.le (by linarith only [hnl, κ1, κ6])
  have κc : 4 * n * l ≤ p * l := mul_le_mul_of_nonneg_right np.le hl.le
  have κd : 4 * n * (1 - l) ≤ q * (1 - l) := mul_le_mul_of_nonneg_right nq.le (by linarith only [hnl, κ1, κ6])
  simp only [turn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The turns of the rim and the room at `B` in the third case, `g = τ (v + R / 2)`. -/
theorem turns_corner {p q s n κ : ℝ} (np : 4 * n < p) (nq : 4 * n < q) (p1 : p ≤ 1 / 32) (q1 : q ≤ 1 / 32) (hs0 : -n ≤ s)
    (hs1 : s < n) (hn0 : 0 < n) (kp : κ ≤ p / 8) (kq : κ ≤ q / 8) :
    0 < turn (-q, -(q / 2)) (1 - p, -(p / 2)) (1 + s, -n) ∧
      0 < turn (-q, -(q / 2)) (1 - p, -(p / 2)) (1 + p, p / 2) ∧
      0 < turn (-q, -(q / 2)) (1 - p, -(p / 2)) (0, 1) ∧
      0 < turn (-q, -(q / 2)) (1 - p, -(p / 2)) (q, q / 2) ∧
      κ ≤ turn (-q, -(q / 2)) (1 - p, -(p / 2)) (0, 0) ∧
      0 < turn (1 - p, -(p / 2)) (1 + s, -n) (-q, -(q / 2)) ∧
      0 < turn (1 - p, -(p / 2)) (1 + s, -n) (1 + p, p / 2) ∧
      0 < turn (1 - p, -(p / 2)) (1 + s, -n) (0, 1) ∧
      0 < turn (1 - p, -(p / 2)) (1 + s, -n) (q, q / 2) ∧
      κ ≤ turn (1 - p, -(p / 2)) (1 + s, -n) (0, 0) ∧
      0 < turn (1 + s, -n) (1 + p, p / 2) (-q, -(q / 2)) ∧
      0 < turn (1 + s, -n) (1 + p, p / 2) (1 - p, -(p / 2)) ∧
      0 < turn (1 + s, -n) (1 + p, p / 2) (0, 1) ∧
      0 < turn (1 + s, -n) (1 + p, p / 2) (q, q / 2) ∧
      κ ≤ turn (1 + s, -n) (1 + p, p / 2) (0, 0) ∧
      0 < turn (1 + p, p / 2) (0, 1) (-q, -(q / 2)) ∧
      0 < turn (1 + p, p / 2) (0, 1) (1 - p, -(p / 2)) ∧
      0 < turn (1 + p, p / 2) (0, 1) (1 + s, -n) ∧
      0 < turn (1 + p, p / 2) (0, 1) (q, q / 2) ∧
      κ ≤ turn (1 + p, p / 2) (0, 1) (0, 0) ∧
      0 < turn (0, 1) (-q, -(q / 2)) (1 - p, -(p / 2)) ∧
      0 < turn (0, 1) (-q, -(q / 2)) (1 + s, -n) ∧
      0 < turn (0, 1) (-q, -(q / 2)) (1 + p, p / 2) ∧
      0 < turn (0, 1) (-q, -(q / 2)) (q, q / 2) ∧
      κ ≤ turn (0, 1) (-q, -(q / 2)) (0, 0) := by
  have hp0 : 0 < p := by linarith only [np, hn0]
  have hq0 : 0 < q := by linarith only [nq, hn0]
  have κ1 : 0 < n * p := by positivity
  have κ2 : 0 < n * q := by positivity
  have κ5 : 0 < p * q := by positivity
  have κ6 : n * p ≤ n * (1 / 32) := mul_le_mul_of_nonneg_left p1 hn0.le
  have κ7 : n * q ≤ n * (1 / 32) := mul_le_mul_of_nonneg_left q1 hn0.le
  have κ8 : p * q ≤ p * (1 / 32) := mul_le_mul_of_nonneg_left q1 hp0.le
  have κ9 : p * q ≤ (1 / 32) * q := mul_le_mul_of_nonneg_right p1 hq0.le
  have κa : p * s ≤ p * n := mul_le_mul_of_nonneg_left (by linarith only [hs1]) hp0.le
  have κb : q * s ≤ q * n := mul_le_mul_of_nonneg_left (by linarith only [hs1]) hq0.le
  have κc : -(p * n) ≤ p * s := by nlinarith only [np, hs0, hs1]
  have κd : -(q * n) ≤ q * s := by nlinarith only [nq, hs0, hs1]
  have κe : n * n ≤ n * (1 / 128) := mul_le_mul_of_nonneg_left (by linarith only [np, p1]) hn0.le
  have κf : n * s ≤ n * n := mul_le_mul_of_nonneg_left (by linarith only [hs1]) hn0.le
  have κg : -(n * n) ≤ n * s := by nlinarith only [hs0, hs1]
  have κh : p * p ≤ p * (1 / 32) := mul_le_mul_of_nonneg_left p1 hp0.le
  have κi : q * q ≤ q * (1 / 32) := mul_le_mul_of_nonneg_left q1 hq0.le
  have κj : 0 < p * p := by positivity
  have κk : 0 < q * q := by positivity
  simp only [turn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `S` is not very close to the line `AB`. -/
theorem motion_far (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ Minimality.det3 v R e) (hn : m ^ 2 / 32 ≤ n) :
    HasInwardMotion K := by
  have hJ0 : 0 < Minimality.det3 v R e := lt_of_lt_of_le (by have := D.w0; positivity) hJ
  have hm := D.m0
  obtain ⟨u0, hκ, hg⟩ := view_facts D hJ (σ := 0) le_rfl zero_le_one
  obtain ⟨D0, f, hf, f1, f2, f3, f4, f5⟩ := depth_facts D hg
  obtain ⟨p, q, hp, hq, p0, q0, p1, q1⟩ := size_facts D
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) p0
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) q0
  have hl := D.l0
  have hn0 := D.n0
  have hln := D.ln
  have hmb := D.mb
  rw [abs_le] at f4 f5
  have κ1 : m ^ 4 / 256 ≤ n * q := by linarith only [mul_le_mul hn q0 (by positivity) hn0.le]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19⟩ := turns_far hp0 hq0 p1 q1 hl hn0 D.n1 hln κ1
  obtain ⟨C, c0, c1, c2, c3⟩ : ∃ C : ZMod 4 → ℝ × ℝ × ℝ, C 0 = (0, 0, -b) ∧ C 1 = (l, -n, 0) ∧ C 2 = (1, 0, a) ∧
      C 3 = (0, 1, 0) := ⟨![(0, 0, -b), (l, -n, 0), (1, 0, a), (0, 1, 0)], rfl, rfl, rfl, rfl⟩
  have s1 : sh (m / 8) (m / 8 * 0) (0, 0, -b) = (-q, 0) := by simp [sh, hq]
  have s2 : sh (m / 8) (m / 8 * 0) (l, -n, 0) = (l, -n) := by simp [sh]
  have s3 : sh (m / 8) (m / 8 * 0) (1, 0, a) = (1 + p, 0) := by simp [sh, hp]
  have s4 : sh (m / 8) (m / 8 * 0) (0, 1, 0) = (0, 1) := by simp [sh]
  have s5 : sh (m / 8) (m / 8 * 0) (1, 0, -a) = (1 - p, 0) := by simp [sh, hp, sub_eq_add_neg]
  have s6 : sh (m / 8) (m / 8 * 0) (0, 0, b) = (q, 0) := by simp [sh, hq]
  obtain ⟨a0, a1, a2, a3⟩ := zmod4_add_one
  have hS : ∀ i, Six a b l n (C i) := fun i => by
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [c0, c1, c2, c3, Six] <;> tauto
  refine hasInwardMotion_of_room (by norm_num) rfl u0 hJ0 C 2 (fun i => D.mem _ (hS i)) (fun i j h1 h2 => ?_)
    (fun i hi => ?_) (fun i => D.len _ _ (hS _) (hS _)) hκ (fun i => ?_) fun x hx hne => ?_
  · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s2, s3, s4]; assumption)
  · simp only [hf]
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · left; rw [a0, c0, c1]; linarith only [hm, f1, f4, hmb]
    · left; rw [a1, c1, c2]; linarith only [hm, f3, f4]
    · exact absurd rfl hi
    · right; rw [show (3 : ZMod 4) - 1 = 2 by decide, c3, c2]; linarith only [hm, f3, f5]
  · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s2, s3, s4]; assumption)
  · refine (D.near x hx).imp_left ?_
    rintro ⟨d, hd, rfl⟩
    refine ⟨d, rfl, fun i => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by rw [c1]) (hne 1)
    · exact absurd (by rw [c3]) (hne 3)
    · exact absurd (by rw [c2]) (hne 2)
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s2, s3, s4, s5]; assumption)
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s2, s3, s4, s6]; assumption)
    · exact absurd (by rw [c0]) (hne 0)

/-- `S` is very close to the line `AB`, and hidden after the tilt. -/
theorem motion_hidden (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ Minimality.det3 v R e) (hn : n < m ^ 2 / 32)
    (hnl : n < 1 - l) : HasInwardMotion K := by
  have hJ0 : 0 < Minimality.det3 v R e := lt_of_lt_of_le (by have := D.w0; positivity) hJ
  have hm := D.m0
  obtain ⟨u0, hκ, hg⟩ := view_facts D hJ (σ := 1) zero_le_one le_rfl
  obtain ⟨D0, f, hf, f1, f2, f3, f4, f5⟩ := depth_facts D hg
  obtain ⟨p, q, hp, hq, p0, q0, p1, q1⟩ := size_facts D
  have hl := D.l0
  have hn0 := D.n0
  have hmb := D.mb
  have hp0 : 0 < p := by linarith only [hn, p0, hn0]
  have hq0 : 0 < q := by linarith only [hn, q0, hn0]
  have np : 4 * n < p := by linarith only [hn, p0]
  have nq : 4 * n < q := by linarith only [hn, q0]
  rw [abs_le] at f4 f5
  have κ0 : m ^ 4 / 256 ≤ m ^ 2 / 64 := by nlinarith only [p0, p1]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19⟩ := turns_hidden (κ :=
    m ^ 4 / 256) np nq p1 q1 hl hn0 hnl (by linarith only [p0, κ0]) (by linarith only [q0, κ0])
  obtain ⟨C, c0, c1, c2, c3⟩ : ∃ C : ZMod 4 → ℝ × ℝ × ℝ, C 0 = (0, 0, -b) ∧ C 1 = (1, 0, -a) ∧ C 2 = (1, 0, a) ∧
      C 3 = (0, 1, 0) := ⟨![(0, 0, -b), (1, 0, -a), (1, 0, a), (0, 1, 0)], rfl, rfl, rfl, rfl⟩
  have s1 : sh (m / 8) (m / 8 * 1) (0, 0, -b) = (-q, -q) := by simp [sh, hq]
  have s2 : sh (m / 8) (m / 8 * 1) (l, -n, 0) = (l, -n) := by simp [sh]
  have s3 : sh (m / 8) (m / 8 * 1) (1, 0, a) = (1 + p, p) := by simp [sh, hp]
  have s4 : sh (m / 8) (m / 8 * 1) (0, 1, 0) = (0, 1) := by simp [sh]
  have s5 : sh (m / 8) (m / 8 * 1) (1, 0, -a) = (1 - p, -p) := by simp [sh, hp, sub_eq_add_neg]
  have s6 : sh (m / 8) (m / 8 * 1) (0, 0, b) = (q, q) := by simp [sh, hq]
  obtain ⟨a0, a1, a2, a3⟩ := zmod4_add_one
  have hS : ∀ i, Six a b l n (C i) := fun i => by
    rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> simp only [c0, c1, c2, c3, Six] <;> tauto
  refine hasInwardMotion_of_room (by norm_num) rfl u0 hJ0 C 2 (fun i => D.mem _ (hS i)) (fun i j h1 h2 => ?_)
    (fun i hi => ?_) (fun i => D.len _ _ (hS _) (hS _)) hκ (fun i => ?_) fun x hx hne => ?_
  · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> rcases zmod4_cases j with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s3, s4, s5]; assumption)
  · simp only [hf]
    rcases zmod4_cases i with rfl | rfl | rfl | rfl
    · right; rw [show (0 : ZMod 4) - 1 = 3 by decide, c0, c3]; linarith only [hm, f1, f5, hmb]
    · left; rw [a1, c1, c2]; linarith only [hm, f2, f3]
    · exact absurd rfl hi
    · right; rw [show (3 : ZMod 4) - 1 = 2 by decide, c3, c2]; linarith only [hm, f3, f5]
  · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
      (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s3, s4, s5]; assumption)
  · refine (D.near x hx).imp_left ?_
    rintro ⟨d, hd, rfl⟩
    refine ⟨d, rfl, fun i => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s2, s3, s4, s5]; assumption)
    · exact absurd (by rw [c3]) (hne 3)
    · exact absurd (by rw [c2]) (hne 2)
    · exact absurd (by rw [c1]) (hne 1)
    · rcases zmod4_cases i with rfl | rfl | rfl | rfl <;>
        (simp only [a0, a1, a2, a3, c0, c1, c2, c3, s1, s3, s4, s5, s6]; assumption)
    · exact absurd (by rw [c0]) (hne 0)

/-- `S` is very close to `A`. -/
theorem motion_corner (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ Minimality.det3 v R e) (hn : n < m ^ 2 / 32)
    (hnl : 1 - l ≤ n) : HasInwardMotion K := by
  have hJ0 : 0 < Minimality.det3 v R e := lt_of_lt_of_le (by have := D.w0; positivity) hJ
  have hm := D.m0
  obtain ⟨u0, hκ, hg⟩ := view_facts D hJ (σ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨D0, f, hf, f1, f2, f3, f4, f5⟩ := depth_facts D hg
  obtain ⟨p, q, hp, hq, p0, q0, p1, q1⟩ := size_facts D
  have hln := D.ln
  have hn0 := D.n0
  have hmb := D.mb
  have hp0 : 0 < p := by linarith only [hn, p0, hn0]
  have hq0 : 0 < q := by linarith only [hn, q0, hn0]
  have np : 4 * n < p := by linarith only [hn, p0]
  have nq : 4 * n < q := by linarith only [hn, q0]
  rw [abs_le] at f4 f5
  have κ0 : m ^ 4 / 256 ≤ m ^ 2 / 64 := by nlinarith only [p0, p1]
  obtain ⟨s, rfl⟩ : ∃ s, l = 1 + s := ⟨l - 1, by ring⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24⟩ :=
    turns_corner (κ := m ^ 4 / 256) (s := s) np nq p1 q1 (by linarith only [hnl]) (by linarith only [hln]) hn0
    (by linarith only [p0, κ0]) (by linarith only [q0, κ0])
  obtain ⟨C, c0, c1, c2, c3, c4⟩ : ∃ C : ZMod 5 → ℝ × ℝ × ℝ, C 0 = (0, 0, -b) ∧ C 1 = (1, 0, -a) ∧
      C 2 = (1 + s, -n, 0) ∧ C 3 = (1, 0, a) ∧ C 4 = (0, 1, 0) :=
    ⟨![(0, 0, -b), (1, 0, -a), (1 + s, -n, 0), (1, 0, a), (0, 1, 0)], rfl, rfl, rfl, rfl, rfl⟩
  have s1 : sh (m / 8) (m / 8 * (1 / 2)) (0, 0, -b) = (-q, -(q / 2)) := by
    rw [← hq]; ext <;> simp only [sh] <;> ring
  have s2 : sh (m / 8) (m / 8 * (1 / 2)) (1 + s, -n, 0) = (1 + s, -n) := by simp [sh]
  have s3 : sh (m / 8) (m / 8 * (1 / 2)) (1, 0, a) = (1 + p, p / 2) := by
    simp only [sh, ← hp, Prod.mk.injEq, true_and]; ring
  have s4 : sh (m / 8) (m / 8 * (1 / 2)) (0, 1, 0) = (0, 1) := by simp [sh]
  have s5 : sh (m / 8) (m / 8 * (1 / 2)) (1, 0, -a) = (1 - p, -(p / 2)) := by
    rw [← hp]; ext <;> simp only [sh] <;> ring
  have s6 : sh (m / 8) (m / 8 * (1 / 2)) (0, 0, b) = (q, q / 2) := by
    rw [← hq]; ext <;> simp only [sh] <;> ring
  obtain ⟨a0, a1, a2, a3, a4⟩ := zmod5_add_one
  have hS : ∀ i, Six a b (1 + s) n (C i) := fun i => by
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp only [c0, c1, c2, c3, c4, Six] <;> tauto
  refine hasInwardMotion_of_room (by norm_num) rfl u0 hJ0 C 3 (fun i => D.mem _ (hS i)) (fun i j h1 h2 => ?_)
    (fun i hi => ?_) (fun i => D.len _ _ (hS _) (hS _)) hκ (fun i => ?_) fun x hx hne => ?_
  · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;> rcases zmod5_cases j with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl h1
      | exact absurd (by decide) h2
      | (simp only [a0, a1, a2, a3, a4, c0, c1, c2, c3, c4, s1, s2, s3, s4, s5]; assumption)
  · simp only [hf]
    rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl
    · right; rw [show (0 : ZMod 5) - 1 = 4 by decide, c0, c4]; linarith only [hm, f1, f5, hmb]
    · left; rw [a1, c1, c2]; linarith only [hm, f2, f4]
    · left; rw [a2, c2, c3]; linarith only [hm, f3, f4]
    · exact absurd rfl hi
    · right; rw [show (4 : ZMod 5) - 1 = 3 by decide, c4, c3]; linarith only [hm, f3, f5]
  · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [a0, a1, a2, a3, a4, c0, c1, c2, c3, c4, s1, s2, s3, s4, s5]; assumption)
  · refine (D.near x hx).imp_left ?_
    rintro ⟨d, hd, rfl⟩
    refine ⟨d, rfl, fun i => ?_⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by rw [c2]) (hne 2)
    · exact absurd (by rw [c4]) (hne 4)
    · exact absurd (by rw [c3]) (hne 3)
    · exact absurd (by rw [c1]) (hne 1)
    · rcases zmod5_cases i with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [a0, a1, a2, a3, a4, c0, c1, c2, c3, c4, s1, s2, s3, s4, s5, s6]; assumption)
    · exact absurd (by rw [c0]) (hne 0)

theorem motion_pos (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ Minimality.det3 v R e) : HasInwardMotion K := by
  rcases le_or_gt (m ^ 2 / 32) n with h | h
  · exact motion_far D hJ h
  · rcases lt_or_ge n (1 - l) with h' | h'
    · exact motion_hidden D hJ h h'
    · exact motion_corner D hJ h h'

theorem Data.flip (D : Data K B v R e a b l n m c w) : Data K B v R (-e) a b l n m c w := by
  have key : ∀ x y z : ℝ, pt B v R (-e) (x, y, z) = pt B v R e (x, y, -z) := fun x y z => by simp [pt]
  have six : ∀ x y z : ℝ, Six a b l n (x, y, z) → Six a b l n (x, y, -z) := by
    rintro x y z h
    simp only [Six, Prod.mk.injEq] at h ⊢
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp [h1, h2, h3]
  exact { D with
    mem := fun ⟨x, y, z⟩ h => by rw [key]; exact D.mem _ (six _ _ _ h)
    len := fun ⟨x, y, z⟩ ⟨x', y', z'⟩ h h' => by rw [key, key]; exact D.len _ _ (six _ _ _ h) (six _ _ _ h')
    near := fun p hp => (D.near p hp).imp_left (by
      rintro ⟨⟨x, y, z⟩, h, rfl⟩
      exact ⟨(x, y, -z), six _ _ _ h, by rw [key, neg_neg]⟩)
    ee := by rw [inner_neg_neg]; exact D.ee
    ve := by rw [inner_neg_right, D.ve, neg_zero]
    Re := by rw [inner_neg_right, D.Re, neg_zero] }

theorem motion (D : Data K B v R e a b l n m c w) (hJ : w ^ 2 / 2 ≤ |Minimality.det3 v R e|) : HasInwardMotion K := by
  rcases le_total 0 (Minimality.det3 v R e) with h | h
  · rw [abs_of_nonneg h] at hJ; exact motion_pos D hJ
  · rw [abs_of_nonpos h] at hJ
    refine motion_pos D.flip (hJ.trans_eq ?_)
    simp only [Minimality.det3_expand, PiLp.neg_apply]; ring

/-! ### The width -/

theorem norm_cross_of_inner_eq_zero {e d : ℝ³} (he : ‖e‖ = 1) (h : ⟪e, d⟫ = 0) : ‖Minimality.cross e d‖ = ‖d‖ := by
  have h1 : ‖Minimality.cross e d‖ ^ 2 = ‖e‖ ^ 2 * ‖d‖ ^ 2 - ⟪e, d⟫ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [he, h] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

theorem exists_ne_zero_inner_eq_zero (e : ℝ³) : ∃ h : ℝ³, h ≠ 0 ∧ ⟪e, h⟫ = 0 := by
  by_cases h0 : e 0 = 0
  · refine ⟨!₂[1, 0, 0], fun h => ?_, ?_⟩
    · have := congrArg (fun x : ℝ³ => x 0) h; simp at this
    · simp [PiLp.inner_apply, Fin.sum_univ_three, h0]
  · refine ⟨!₂[-e 1, e 0, 0], fun h => ?_, ?_⟩
    · have := congrArg (fun x : ℝ³ => x 1) h; simp at this; exact h0 this
    · simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- Four points `0`, `v`, `R`, `S` of the plane orthogonal to `e`, such that the segments from `0` to `v` and from `S` to `R`
cross. If the width of the four points is at least `w` in each direction of the plane, then `v` is at least as long as
`w`, and the triangle `0`, `v`, `R` has at least the area `w ^ 2 / 4`, if `R` is at least as far from the line as `S`. -/
theorem area_ge {e v R S : ℝ³} {l n s r w : ℝ} (he : ‖e‖ = 1) (hv : ⟪e, v⟫ = 0) (hR : ⟪e, R⟫ = 0) (hS : ⟪e, S⟫ = 0)
    (hw : 0 < w) (hs0 : 0 < s) (hs1 : s < 1) (hcross : (1 - r) • S + r • R = s • v) (hSv : S = l • v - n • R) (n0 : 0 < n)
    (n1 : n ≤ 1)
    (spread : ∀ (h : ℝ³) (lo hi : ℝ), ⟪e, h⟫ = 0 → lo ≤ 0 → 0 ≤ hi → (lo ≤ ⟪h, v⟫ ∧ ⟪h, v⟫ ≤ hi) →
      (lo ≤ ⟪h, R⟫ ∧ ⟪h, R⟫ ≤ hi) → (lo ≤ ⟪h, S⟫ ∧ ⟪h, S⟫ ≤ hi) → w * ‖h‖ ≤ hi - lo) :
    w ^ 2 / 2 ≤ |Minimality.det3 v R e| := by
  have hcr : ∀ d : ℝ³, ⟪e, Minimality.cross e d⟫ = 0 := fun d => by
    simp only [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcv : ⟪Minimality.cross e v, v⟫ = 0 := by
    change Minimality.det3 e v v = 0
    simp only [Minimality.det3_expand]; ring
  -- a direction in which `S` and `R` have the same value
  have same : ∀ h : ℝ³, ⟪e, h⟫ = 0 → ⟪h, S⟫ = ⟪h, R⟫ → w * ‖h‖ ≤ ‖v‖ * ‖h‖ := fun h he' hSR => by
    have h1 : ⟪h, R⟫ = s * ⟪h, v⟫ := by
      have := congrArg (fun x => ⟪h, x⟫) hcross
      simp only [inner_add_right, real_inner_smul_right, hSR] at this
      linarith
    have h2 := abs_real_inner_le_norm h v
    rcases le_total 0 ⟪h, v⟫ with h3 | h3
    · have h4 : 0 ≤ ⟪h, R⟫ ∧ ⟪h, R⟫ ≤ ⟪h, v⟫ := by
        rw [h1]; exact ⟨by positivity, mul_le_of_le_one_left h3 hs1.le⟩
      have := spread h 0 ⟪h, v⟫ he' le_rfl h3 ⟨h3, le_rfl⟩ h4 (hSR ▸ h4)
      rw [abs_of_nonneg h3] at h2; linarith
    · have h4 : ⟪h, v⟫ ≤ ⟪h, R⟫ ∧ ⟪h, R⟫ ≤ 0 := by
        rw [h1]; constructor <;> nlinarith only [hs1, h3, hs0]
      have := spread h ⟪h, v⟫ 0 he' h3 le_rfl ⟨le_rfl, h3⟩ h4 (hSR ▸ h4)
      rw [abs_of_nonpos h3] at h2; linarith
  have hvw : w ≤ ‖v‖ := by
    by_cases hSR : S = R
    · obtain ⟨h, h0, h1⟩ := exists_ne_zero_inner_eq_zero e
      exact le_of_mul_le_mul_right (same h h1 (by rw [hSR])) (norm_pos_iff.2 h0)
    · have h1 : ‖Minimality.cross e (R - S)‖ = ‖R - S‖ :=
        norm_cross_of_inner_eq_zero he (by rw [inner_sub_right, hR, hS, sub_zero])
      refine le_of_mul_le_mul_right (same _ (hcr (R - S)) ?_) (h1 ▸ norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hSR)))
      rw [← sub_eq_zero, ← inner_sub_right]
      change Minimality.det3 e (R - S) (S - R) = 0
      simp only [Minimality.det3_expand, PiLp.sub_apply]; ring
  have hJ : ⟪Minimality.cross e v, R⟫ = Minimality.det3 v R e := by
    change Minimality.det3 e v R = _
    simp only [Minimality.det3_expand]; ring
  have hJS : ⟪Minimality.cross e v, S⟫ = -(n * Minimality.det3 v R e) := by
    rw [hSv, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hcv, hJ]; ring
  have h5 : |-(n * Minimality.det3 v R e)| ≤ |Minimality.det3 v R e| := by
    rw [abs_neg, abs_mul, abs_of_pos n0]; exact mul_le_of_le_one_left (abs_nonneg _) n1
  have h6 := spread _ (-|Minimality.det3 v R e|) |Minimality.det3 v R e| (hcr v) (by simp) (abs_nonneg _)
    (by rw [hcv]; simp) (by rw [hJ]; exact abs_le.1 le_rfl) (by rw [hJS]; exact abs_le.1 h5)
  rw [norm_cross_of_inner_eq_zero he hv] at h6
  nlinarith only [hw, hvw, h6]

/-- The theorem, if `S` is not farther from the line `AB` than `R`. -/
theorem hasInwardMotion_of_ratio {K : Finset ℝ³} {A B S R e : ℝ³} {a b w s r : ℝ} (he : ‖e‖ = 1) (ha : 0 < a)
    (hb : 0 < b) (hw : 0 < w) (hA : ⟪e, A - B⟫ = 0) (hS : ⟪e, S - B⟫ = 0) (hR : ⟪e, R - B⟫ = 0) (hs0 : 0 < s) (hs1 : s < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) (hcross : (1 - r) • (S - B) + r • (R - B) = s • (A - B)) {O : Finset ℝ³}
    (hO : ∀ p, p ∈ O ↔ p = S ∨ p = R ∨ p = A + a • e ∨ p = A - a • e ∨ p = B + b • e ∨ p = B - b • e)
    (hdiam : ∀ p ∈ O, ∀ q ∈ O, dist p q ≤ 1)
    (hwidth : ∀ n : ℝ³, ‖n‖ = 1 → ⟪e, n⟫ = 0 → ∃ p ∈ O, ∃ q ∈ O, w ≤ ⟪n, p - q⟫) (hOK : O ⊆ K)
    (hK : ∀ p ∈ K, p ∈ O ∨ dist p B < min a b ^ 4 * w ^ 2 / 600) : HasInwardMotion K := by
  have hr2 : 0 < 1 - r := by linarith
  have hS' : S - B = (s / (1 - r)) • (A - B) - (r / (1 - r)) • (R - B) := by
    have : S - B = (1 - r)⁻¹ • ((1 - r) • (S - B)) := by rw [smul_smul, inv_mul_cancel₀ hr2.ne', one_smul]
    rw [this, eq_sub_of_add_eq hcross, smul_sub, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]
  have n0 : 0 < r / (1 - r) := by positivity
  have n1 : r / (1 - r) ≤ 1 := by rw [div_le_one hr2]; linarith
  have coord : ∀ p, p ∈ O ↔ ∃ d, Six a b (s / (1 - r)) (r / (1 - r)) d ∧ p = pt B (A - B) (R - B) e d := by
    have e1 : pt B (A - B) (R - B) e (s / (1 - r), -(r / (1 - r)), 0) = S := by
      simp only [pt, neg_smul, zero_smul, add_zero, ← sub_eq_add_neg]
      rw [← hS']; abel
    have e2 : pt B (A - B) (R - B) e (0, 1, 0) = R := by simp [pt]
    have e3 : ∀ z, pt B (A - B) (R - B) e (1, 0, z) = A + z • e := fun z => by simp [pt, ← add_assoc]
    have e4 : ∀ z, pt B (A - B) (R - B) e (0, 0, z) = B + z • e := fun z => by simp [pt]
    intro p
    rw [hO]
    simp only [Six, or_and_right, exists_or, exists_eq_left, e1, e2, e3, e4, neg_smul, ← sub_eq_add_neg]
  -- a point of the plane is not farther from a point of the plane than from one over it
  have hle : ∀ x : ℝ³, ⟪e, x⟫ = 0 → ∀ z : ℝ, ‖x‖ ≤ ‖x + z • e‖ := fun x hx z => by
    refine (abs_le_of_sq_le_sq' (?_ : _ ^ 2 ≤ _ ^ 2) (norm_nonneg _)).2
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, hx]
    linarith only [sq_nonneg ‖z • e‖]
  have mS : S ∈ O := (hO _).2 (by simp)
  have mR : R ∈ O := (hO _).2 (by simp)
  have mA : A + a • e ∈ O := (hO _).2 (by simp)
  have mA' : A - a • e ∈ O := (hO _).2 (by simp)
  have mB : B + b • e ∈ O := (hO _).2 (by simp)
  have mB' : B - b • e ∈ O := (hO _).2 (by simp)
  have half : ∀ (X : ℝ³) (z : ℝ), 0 < z → dist (X + z • e) (X - z • e) ≤ 1 → z ≤ 1 / 2 := fun X z hz h => by
    rw [dist_eq_norm, show X + z • e - (X - z • e) = (2 * z) • e by module, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h
    linarith only [h]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hv1 : ‖A - B‖ ≤ 1 := by
    refine (hle _ hA (a - b)).trans ?_
    have := hdiam _ mA _ mB
    rwa [dist_eq_norm, show A + a • e - (B + b • e) = A - B + (a - b) • e by module] at this
  have h1 : ∀ X, X ∈ O → ⟪e, X - B⟫ = 0 → ‖X - B‖ ≤ 1 := fun X hX h0 => by
    refine (hle _ h0 (-b)).trans ?_
    have := hdiam _ hX _ mB
    rwa [dist_eq_norm, show X - (B + b • e) = X - B + (-b) • e by module] at this
  have D : Data K B (A - B) (R - B) e a b (s / (1 - r)) (r / (1 - r)) (min a b) (min a b ^ 4 * w ^ 2 / 600) w :=
    { mem := fun d hd => hOK ((coord _).2 ⟨d, hd, rfl⟩)
      len := fun d d' hd hd' => by
        rw [← dist_eq_norm]; exact hdiam _ ((coord _).2 ⟨d, hd, rfl⟩) _ ((coord _).2 ⟨d', hd', rfl⟩)
      near := fun p hp => (hK p hp).imp (coord p).1 fun h => by rwa [dist_eq_norm] at h
      ee := hee
      ve := by rw [real_inner_comm]; exact hA
      Re := by rw [real_inner_comm]; exact hR
      v1 := hv1
      R1 := h1 R mR hR
      S1 := by rw [← hS']; exact h1 S mS hS
      m0 := lt_min ha hb
      m1 := (min_le_left _ _).trans (half A a ha (hdiam _ mA _ mA'))
      ma := min_le_left _ _
      mb := min_le_right _ _
      a1 := half A a ha (hdiam _ mA _ mA')
      b1 := half B b hb (hdiam _ mB _ mB')
      l0 := by positivity
      n0 := n0
      n1 := n1
      ln := by rw [← sub_pos, show 1 + r / (1 - r) - s / (1 - r) = (1 - s) / (1 - r) by field_simp; ring]
               exact div_pos (by linarith only [hs1]) hr2
      w0 := hw
      c1 := le_rfl }
  refine motion D (area_ge he hA hR hS hw hs0 hs1 hcross hS' n0 n1 fun h lo hi h0 h1 h2 h3 h4 h5 => ?_)
  rcases eq_or_ne h 0 with rfl | hne
  · rw [norm_zero, mul_zero]; linarith only [h1, h2]
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hne
  obtain ⟨p, hp, q, hq, hpq⟩ := hwidth (‖h‖⁻¹ • h) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rw [real_inner_smul_right, h0, mul_zero])
  have hhe : ⟪h, e⟫ = 0 := by rw [real_inner_comm]; exact h0
  have val : ∀ p ∈ O, lo ≤ ⟪h, p - B⟫ ∧ ⟪h, p - B⟫ ≤ hi := fun p hp => by
    have shift : ∀ (X : ℝ³) (z : ℝ), ⟪h, X + z • e - B⟫ = ⟪h, X - B⟫ := fun X z => by
      rw [show X + z • e - B = X - B + z • e by abel, inner_add_right, real_inner_smul_right, hhe, mul_zero, add_zero]
    have shift' : ∀ (X : ℝ³) (z : ℝ), ⟪h, X - z • e - B⟫ = ⟪h, X - B⟫ := fun X z => by
      rw [show X - z • e - B = X + (-z) • e - B by module, shift]
    rcases (hO p).1 hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h5
    · exact h4
    · rw [shift]; exact h3
    · rw [shift']; exact h3
    · rw [shift, sub_self, inner_zero_right]; exact ⟨h1, h2⟩
    · rw [shift', sub_self, inner_zero_right]; exact ⟨h1, h2⟩
  have h6 : w * ‖h‖ ≤ ⟪h, p - q⟫ := by
    rwa [real_inner_smul_left, inv_mul_eq_div, le_div_iff₀ hn] at hpq
  rw [show p - q = p - B - (q - B) by abel, inner_sub_right] at h6
  linarith only [h6, (val p hp).2, (val q hq).1]

/-- **Room at the midpoint of a chord.** Let `O` be two points `S`, `R` of a plane and the ends of two chords perpendicular to
the plane, with midpoints `A`, `B` in the plane and half lengths `a`, `b`. The segments `AB` and `SR` cross. Let `O` have
diameter at most 1, and width at least `w` in each direction of the plane. Then `O` with any number of points added, all
closer to `B` than `min a b ^ 4 * w ^ 2 / 600`, has a small motion that opens it. -/
theorem hasInwardMotion_of_close_to_chord_midpoint {K : Finset ℝ³} {A B S R e : ℝ³} {a b w : ℝ} (he : ‖e‖ = 1)
    (ha : 0 < a) (hb : 0 < b) (hw : 0 < w) (hA : ⟪e, A - B⟫ = 0) (hS : ⟪e, S - B⟫ = 0) (hR : ⟪e, R - B⟫ = 0)
    (hcross : (openSegment ℝ A B ∩ openSegment ℝ S R).Nonempty) {O : Finset ℝ³}
    (hO : (O : Set ℝ³) = {S, R, A + a • e, A - a • e, B + b • e, B - b • e})
    (hdiam : ∀ p ∈ O, ∀ q ∈ O, dist p q ≤ 1)
    (hwidth : ∀ n : ℝ³, ‖n‖ = 1 → ⟪e, n⟫ = 0 → ∃ p ∈ O, ∃ q ∈ O, w ≤ ⟪n, p - q⟫) (hOK : O ⊆ K)
    (hK : ∀ p ∈ K, p ∈ O ∨ dist p B < min a b ^ 4 * w ^ 2 / 600) : HasInwardMotion K := by
  have hO' : ∀ p, p ∈ O ↔ p = S ∨ p = R ∨ p = A + a • e ∨ p = A - a • e ∨ p = B + b • e ∨ p = B - b • e := fun p => by
    rw [← Finset.mem_coe, hO]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨x, ⟨s, s', hs, hs', hss, h1⟩, ⟨r', r, hr', hr, hrr, h2⟩⟩ := hcross
  obtain rfl : s' = 1 - s := by linarith only [hss]
  obtain rfl : r' = 1 - r := by linarith only [hrr]
  have key : (1 - r) • (S - B) + r • (R - B) = s • (A - B) := by
    have : (1 - r) • S + r • R = s • A + (1 - s) • B := h2.trans h1.symm
    rw [show (1 - r) • (S - B) + r • (R - B) = (1 - r) • S + r • R - B by module, this]
    module
  rcases le_total r (1 / 2) with h | h
  · exact hasInwardMotion_of_ratio he ha hb hw hA hS hR hs (by linarith) hr h key hO' hdiam hwidth hOK hK
  · refine hasInwardMotion_of_ratio (r := 1 - r) he ha hb hw hA hR hS hs (by linarith) hr' (by linarith) ?_
      (fun p => (hO' p).trans or_left_comm) hdiam hwidth hOK hK
    rw [sub_sub_cancel, add_comm]; exact key

end MinimalityExtra.ChordRoom
