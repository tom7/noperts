module

public import MinimalityExtra.MirrorSection

/-!
# Type 34 with a mirror: the view along the edge between the two chords

The coordinates are those of `MirrorSection`. `angles_of_edgeView`: Let `a > b`, and look along the edge from `(b, B)` to `(a, A)`. If this view does not open the solid, then
`⟪A - S, A - B⟫ > 0` and `⟪R - A, A - B⟫ < 0`.

Why: The images of the four ends of the chords are on the line `A B`. It separates `R` from `S` and `T`, and `T` is inside. So the shadow has at most four corners, `R` and `S` are
opposite, and there is a second peak only if `R` and `S` are both higher, or both lower, than the other two. They cannot both be higher, since the pentagon is convex at `A`.
-/

@[expose] public section

namespace MinimalityExtra.MirrorSection

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.EdgeViewPlane
open MinimalityExtra.ChordWalls (dot)

variable {L a b : ℝ} {B A R : ℝ × ℝ}

/-! ## The points are in general position -/

/-- The heights of the seven points over the mirror. -/
def hts (a b : ℝ) : Fin 7 → ℝ := ![0, 0, 0, b, -b, a, -a]

/-- The seven points `T`, `S`, `R`, `B`, `B`, `A`, `A` of the mirror plane. -/
def pts (L : ℝ) (B A R : ℝ × ℝ) : Fin 7 → ℝ × ℝ := ![(0, 0), (0, L), R, B, B, A, A]

theorem orient_of_line {x0 x1 x2 : ℝ} {p0 p1 p2 : ℝ × ℝ} (h : Minimality.cross (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) = 0) :
    orient p0 p1 p2 = 0 ∧ (x1 - x0) * (p2.1 - p0.1) = (x2 - x0) * (p1.1 - p0.1) ∧ (x1 - x0) * (p2.2 - p0.2) = (x2 - x0) * (p1.2 - p0.2) := by
  have k : ∀ w, Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) w = 0 := fun w => by
    rw [Minimality.EdgeViewFan.det3_eq, h, inner_zero_left]
  have k0 := k (pt 1 (0, 0))
  have k1 := k (pt 0 (0, 1))
  have k2 := k (pt 0 (1, 0))
  rw [det3_pt] at k0 k1 k2
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at k0 k1 k2
  refine ⟨by linarith only [k0], by linarith, by linarith⟩

/-- The corners of the pentagon, in this order. -/
def crn (T B R A S : ℝ × ℝ) : Fin 5 → ℝ × ℝ := ![T, B, R, A, S]

theorem orient_crn {T B R A S : ℝ × ℝ} (h : Pentagon T B R A S) (i j k : Fin 5) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    orient (crn T B R A S i) (crn T B R A S j) (crn T B R A S k) ≠ 0 := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h012 h013 h014 h023 h024 h034 h123 h124 h134 h234
  intro e
  fin_cases i <;> fin_cases j <;> try exact absurd rfl h1
  all_goals fin_cases k <;> first | exact absurd rfl h2 | exact absurd rfl h3 | (simp [crn, orient, det2] at e; linarith)

theorem crn_injective {T B R A S : ℝ × ℝ} (h : Pentagon T B R A S) : Function.Injective (crn T B R A S) := by
  intro i j e
  by_contra hij
  obtain ⟨k, hk⟩ : ∃ k : Fin 5, k ≠ i ∧ k ≠ j := (by decide : ∀ i j : Fin 5, ∃ k, k ≠ i ∧ k ≠ j) i j
  refine orient_crn h i j k hij hk.1.symm hk.2.symm ?_
  rw [e]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring

/-- The corner under each of the seven points. -/
def cl : Fin 7 → Fin 5 := ![0, 4, 2, 1, 1, 3, 3]

theorem pts_eq (L : ℝ) (B A R : ℝ × ℝ) (i : Fin 7) : pts L B A R i = crn (0, 0) B R A (0, L) (cl i) := by fin_cases i <;> rfl

theorem hts_ne (ha : 0 < a) (hb : 0 < b) (i j : Fin 7) (hij : i ≠ j) (h : cl i = cl j) : hts a b i - hts a b j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact absurd h (by decide) | (simp only [hts]; simp; intro h; linarith)

theorem not_on_line (h : Section L a b B A R) (i j k : Fin 7) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    Minimality.cross (pt (hts a b j) (pts L B A R j) - pt (hts a b i) (pts L B A R i))
      (pt (hts a b k) (pts L B A R k) - pt (hts a b i) (pts L B A R i)) ≠ 0 := by
  intro h0
  obtain ⟨e0, e1, e2⟩ := orient_of_line h0
  rw [pts_eq, pts_eq, pts_eq] at e0 e1 e2
  have two : ¬ (cl i = cl j ∧ cl i = cl k) := (by decide : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → ¬ (cl i = cl j ∧ cl i = cl k)) i j k h1 h2 h3
  have z : ∀ {s t t' : ℝ}, s ≠ 0 → s * (t - t') = 0 → t = t' := fun hs h => sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hs)
  by_cases c1 : cl i = cl j
  · have hs := hts_ne h.ha h.hb j i h1.symm c1.symm
    rw [← c1, sub_self, mul_zero] at e1 e2
    exact two ⟨c1, (crn_injective h.pent (Prod.ext (z hs e1) (z hs e2))).symm⟩
  by_cases c2 : cl i = cl k
  · have hs := hts_ne h.ha h.hb k i h2.symm c2.symm
    rw [← c2, sub_self, mul_zero] at e1 e2
    exact c1 (crn_injective h.pent (Prod.ext (z hs e1.symm) (z hs e2.symm))).symm
  by_cases c3 : cl j = cl k
  · have hs := hts_ne h.ha h.hb j k h3 c3
    rw [← c3] at e1 e2
    exact c1 (crn_injective h.pent (Prod.ext (z hs (by linear_combination e1)) (z hs (by linear_combination e2)))).symm
  exact orient_crn h.pent _ _ _ c1 c2 c3 e0

theorem pts_injective (h : Section L a b B A R) : Function.Injective fun i => pt (hts a b i) (pts L B A R i) := by
  intro i j e
  by_contra hij
  obtain ⟨k, hk⟩ : ∃ k : Fin 7, k ≠ i ∧ k ≠ j := by
    revert i j; intro i j _ _; exact (by decide : ∀ i j : Fin 7, ∃ k, k ≠ i ∧ k ≠ j) i j
  refine not_on_line h i j k hij hk.1.symm hk.2.symm ?_
  have e' : pt (hts a b i) (pts L B A R i) = pt (hts a b j) (pts L B A R j) := e
  rw [e', sub_self]; ext l; fin_cases l <;> simp [Minimality.cross]

theorem eq_of_vanish {x y z p q : ℝ × ℝ} (h : 0 < orient x y z) (hx : orient p q x = 0) (hy : orient p q y = 0) (hz : orient p q z = 0) : p = q := by
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at h hx hy hz
  have e1 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.1 - p.1) = 0 := by
    linear_combination (y.1 - x.1) * (hz - hx) - (z.1 - x.1) * (hy - hx)
  have e2 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.2 - p.2) = 0 := by
    linear_combination (y.2 - x.2) * (hz - hx) - (z.2 - x.2) * (hy - hx)
  have g1 := (mul_eq_zero.1 e1).resolve_left h.ne'
  have g2 := (mul_eq_zero.1 e2).resolve_left h.ne'
  ext <;> linarith

/-- A point inside a triangle is not on the boundary of the shadow. -/
theorem not_weak_of_triangle {x y z p q : ℝ × ℝ} (h1 : 0 < orient x y p) (h2 : 0 < orient y z p) (h3 : 0 < orient z x p)
    (hx : 0 ≤ orient p q x) (hy : 0 ≤ orient p q y) (hz : 0 ≤ orient p q z) : p = q := by
  have k : orient y z p * orient p q x + orient z x p * orient p q y + orient x y p * orient p q z = 0 := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have s : 0 < orient x y z := by
    have : orient x y z = orient x y p + orient y z p + orient z x p := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    linarith
  have k1 := mul_nonneg h2.le hx
  have k2 := mul_nonneg h3.le hy
  have k3 := mul_nonneg h1.le hz
  have z0 : ∀ {s t : ℝ}, 0 < s → s * t = 0 → t = 0 := fun hs h => (mul_eq_zero.1 h).resolve_left hs.ne'
  exact eq_of_vanish s (z0 h2 (by linarith)) (z0 h3 (by linarith)) (z0 h1 (by linarith))

/-- A point inside a segment with other points strictly on both sides is not on the boundary of the shadow. -/
theorem not_weak_of_segment {x y z z' p q : ℝ × ℝ} {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (hp : p = (1 - s) • x + s • y) (h1 : 0 < orient x y z)
    (h2 : orient x y z' < 0) (hx : 0 ≤ orient p q x) (hy : 0 ≤ orient p q y) (hz : 0 ≤ orient p q z) (hz' : 0 ≤ orient p q z') : p = q := by
  have k : (1 - s) * orient p q x + s * orient p q y = 0 := by
    rw [hp]; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have k1 := mul_nonneg (sub_nonneg.2 s1.le) hx
  have k2 := mul_nonneg s0.le hy
  have zx : orient p q x = 0 := (mul_eq_zero.1 (by linarith : (1 - s) * orient p q x = 0)).resolve_left (sub_pos.2 s1).ne'
  have zy : orient p q y = 0 := (mul_eq_zero.1 (by linarith : s * orient p q y = 0)).resolve_left s0.ne'
  have c : orient x y z * orient p q z' = orient y z z' * orient p q x + orient z x z' * orient p q y + orient x y z' * orient p q z := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  rw [zx, zy] at c
  have k3 := mul_nonneg h1.le hz'
  have k4 := mul_nonneg (neg_nonneg.2 h2.le) hz
  exact eq_of_vanish h1 zx zy ((mul_eq_zero.1 (by linarith : -orient x y z' * orient p q z = 0)).resolve_left (neg_pos.2 h2).ne')

/-- **A shadow with two opposite corners `S` and `R`.** The points `1`, `2`, `0` are `S`, `R`, `T`. All other points are seen on the segment from `p` to `q`, which
separates `R` from `S` and `T`, and `T` is inside the triangle `p q S`. -/
theorem opposite {h : Fin 7 → ℝ} {P Y : Fin 7 → ℝ × ℝ} {g : ℝ × ℝ} {D : Fin 7 → ℝ} (hY : ∀ i, Y i = P i - h i • g)
    (hD : ∀ i, D i = h i + g.1 * (P i).1 + g.2 * (P i).2)
    (hcol : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Minimality.cross (pt (h j) (P j) - pt (h i) (P i)) (pt (h k) (P k) - pt (h i) (P i)) ≠ 0)
    (hinj : Function.Injective fun i => pt (h i) (P i)) (m m' p q k : Fin 7) (hm : m ≠ m') (hmm : Y m = Y m') (h2 : (2 : Fin 7) ≠ m')
    (cov : ∀ i, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = m' ∨ i = k ∨ i = p ∨ i = q) (hpq : p ≠ q)
    (hR : orient (Y p) (Y q) (Y 2) < 0) (hS : 0 < orient (Y p) (Y q) (Y 1)) (hs : ∀ i, i ≠ 2 → 0 ≤ orient (Y p) (Y q) (Y i))
    (t1 : 0 < orient (Y p) (Y q) (Y 0)) (t2 : 0 < orient (Y q) (Y 1) (Y 0)) (t3 : 0 < orient (Y 1) (Y p) (Y 0))
    {s : ℝ} (s0 : 0 < s) (s1 : s < 1) (hk : Y k = (1 - s) • Y p + s • Y q)
    (hT0 : ∀ j, j ≠ 0 → Y 0 ≠ Y j) (hk0 : ∀ j, j ≠ k → j ≠ m' → Y k ≠ Y j)
    (hN : ¬ HasInwardMotion (Finset.univ.image fun i => pt (h i) (P i))) :
    (D p ≤ D 1 ∧ D q ≤ D 1 ∧ D p ≤ D 2 ∧ D q ≤ D 2) ∨ (D 1 ≤ D p ∧ D 1 ≤ D q ∧ D 2 ≤ D p ∧ D 2 ≤ D q) := by
  obtain ⟨x, y, z, x2, y2, z2, xm, ym, zm, xy, yz, xz, vis, o1, o2, o3, o4, hh⟩ := fan_plane (n := 7) (by norm_num) (D := D) (κ := 1) one_pos hY
    (fun i => by rw [hD, one_mul]) hcol hinj hm hmm h2 (d := Y q - Y p)
    (fun i hi => Or.inl (by
      have a := hs i hi
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at a hR ⊢; linarith)) ⟨p, q, 1, hS.ne'⟩ hN
  have hid : ∀ i, (∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ n, 0 ≤ orient (Y i) (Y j) (Y n)) → i ≠ 0 ∧ i ≠ k := by
    rintro i ⟨j, ji, jm, hj⟩
    constructor
    · rintro rfl
      exact hT0 j ji (not_weak_of_triangle t1 t2 t3 (hj p) (hj q) (hj 1))
    · rintro rfl
      exact hk0 j ji jm (not_weak_of_segment s0 s1 hk hS hR (hj p) (hj q) (hj 1) (hj 2))
  have three : ∀ i, i ≠ 2 → i ≠ m' → (∃ j, j ≠ i ∧ j ≠ m' ∧ ∀ n, 0 ≤ orient (Y i) (Y j) (Y n)) → i = 1 ∨ i = p ∨ i = q := by
    intro i i2 im hi
    obtain ⟨i0, ik⟩ := hid i hi
    rcases cov i with h | h | h | h | h | h | h
    · exact absurd h i0
    · exact Or.inl h
    · exact absurd h i2
    · exact absurd h im
    · exact absurd h ik
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hx := three x x2 xm (vis x (Or.inl rfl))
  have hy := three y y2 ym (vis y (Or.inr (Or.inl rfl)))
  have hz := three z z2 zm (vis z (Or.inr (Or.inr rfl)))
  have r1 : orient (Y 2) (Y p) (Y q) < 0 := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at hR ⊢; linarith
  have r2 : orient (Y 1) (Y q) (Y p) < 0 := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at hS ⊢; linarith
  have r3 : orient (Y q) (Y p) (Y 1) < 0 := by simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at hS ⊢; linarith
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    first
    | exact absurd rfl xy
    | exact absurd rfl yz
    | exact absurd rfl xz
    | exact absurd o1 (not_le.2 r1)
    | exact absurd o2 (not_le.2 r1)
    | exact absurd o3 (not_le.2 r1)
    | exact absurd o4 (not_le.2 r2)
    | exact absurd o4 (not_le.2 r3)
    | (rcases hh with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
       · exact Or.inl ⟨c3, c1, c4, c2⟩
       · exact Or.inr ⟨c3, c1, c4, c2⟩)

/-! ## The view along the edge

Here `A = B + (a - b) g`. -/

/-- The images; `m = B - b g` is the image of `(b, B)` and of `(a, A)`. -/
def imBA (L a b : ℝ) (B R g : ℝ × ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), R, (B.1 - b * g.1, B.2 - b * g.2), (B.1 + b * g.1, B.2 + b * g.2), (B.1 - b * g.1, B.2 - b * g.2),
    (B.1 + (2 * a - b) * g.1, B.2 + (2 * a - b) * g.2)]

/-- The heights. -/
def htBA (L a b : ℝ) (B A R g : ℝ × ℝ) : Fin 7 → ℝ :=
  ![0, L * g.2, dot R g, b + dot B g, -b + dot B g, a + dot A g, -a + dot A g]

set_option maxHeartbeats 1000000 in
/-- **The view along the edge from `(b, B)` to `(a, A)`.** The condition `HB` says that `(a, A)` is on the inner side of the plane through `T`, `S` and `(b, B)`. -/
theorem angles_of_edgeView (h : Section L a b B A R) (HB : a * B.1 < b * A.1) (hab : b < a)
    (hN : ¬ HasInwardMotion (Finset.univ.image fun i => pt (hts a b i) (pts L B A R i))) :
    0 < dot (A - (0, L)) (A - B) ∧ dot (R - A) (A - B) < 0 := by
  have d0 := sub_pos.2 hab
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ × ℝ, A.1 = B.1 + (a - b) * g.1 ∧ A.2 = B.2 + (a - b) * g.2 :=
    ⟨((A.1 - B.1) / (a - b), (A.2 - B.2) / (a - b)), by field_simp; ring, by field_simp; ring⟩
  have hR := h
  obtain ⟨hL, ha, hb, hp⟩ := h
  have h013 := hp.h013
  have h014 := hp.h014
  have h123 := hp.h123
  have h134 := hp.h134
  have h234 := hp.h234
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub, mul_zero] at h013 h014 h123 h134 h234
  have yB : 0 < B.1 := pos_of_mul_pos_left h014 hL.le
  rw [g1, g2] at h013 h123 h134 h234
  have q4 : 0 < b * g.1 - B.1 := by
    refine pos_of_mul_pos_right (a := a - b) ?_ d0.le
    rw [g1] at HB; linarith
  have p1 : 0 < g.1 := pos_of_mul_pos_right (by linarith : 0 < b * g.1) hb.le
  have q1 : 0 < B.1 * g.2 - B.2 * g.1 := pos_of_mul_pos_right (by linarith : 0 < (a - b) * (B.1 * g.2 - B.2 * g.1)) d0.le
  have q2 : 0 < (R.1 - B.1) * g.2 - (R.2 - B.2) * g.1 :=
    pos_of_mul_pos_right (by linarith : 0 < (a - b) * ((R.1 - B.1) * g.2 - (R.2 - B.2) * g.1)) d0.le
  have q3 : 0 < g.1 * (L - B.2) + g.2 * B.1 := pos_of_mul_pos_right (by linarith : 0 < (a - b) * (g.1 * (L - B.2) + g.2 * B.1)) d0.le
  have w1 := mul_pos ha q1
  have w2 := mul_pos ha q2
  have w3 := mul_pos ha q3
  have w4 := mul_pos hL q4
  have w5 : 0 < 2 * a - b := by linarith
  have w6 := mul_pos hL (mul_pos w5 p1)
  have w7 := mul_pos hL yB
  have main : ∀ m m' : Fin 7, m = 5 ∧ m' = 3 →
      (htBA L a b B A R g m ≤ L * g.2 ∧ -a + dot A g ≤ L * g.2 ∧ htBA L a b B A R g m ≤ dot R g ∧ -a + dot A g ≤ dot R g) ∨
      (L * g.2 ≤ htBA L a b B A R g m ∧ L * g.2 ≤ -a + dot A g ∧ dot R g ≤ htBA L a b B A R g m ∧ dot R g ≤ -a + dot A g) := by
    intro m m' hm
    have Ym : imBA L a b B R g m = (B.1 - b * g.1, B.2 - b * g.2) := by rw [hm.1]; rfl
    have Ym' : imBA L a b B R g m' = (B.1 - b * g.1, B.2 - b * g.2) := by rw [hm.2]; rfl
    refine opposite (h := hts a b) (P := pts L B A R) (Y := imBA L a b B R g) (g := g) (D := htBA L a b B A R g) ?_ ?_ (not_on_line hR) (pts_injective hR)
      m m' m 6 4 ?_ (by rw [Ym, Ym']) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (s := b / a) (div_pos hb ha) ((div_lt_one ha).2 hab) ?_ ?_ ?_ hN
    · intro i; fin_cases i <;> ext <;> simp [imBA, pts, hts, g1, g2] <;> ring
    · intro i; fin_cases i <;> simp [htBA, pts, hts, dot] <;> ring
    · rcases hm with ⟨rfl, rfl⟩; decide
    · rcases hm with ⟨rfl, rfl⟩; decide
    · rcases hm with ⟨rfl, rfl⟩; decide
    · rcases hm with ⟨rfl, rfl⟩; decide
    · rw [Ym]; simp [imBA, orient, det2]; linarith
    · rw [Ym]; simp [imBA, orient, det2]; linarith
    · intro i hi; rw [Ym]; fin_cases i <;> simp [imBA, orient, det2] at hi ⊢ <;> linarith
    · rw [Ym]; simp [imBA, orient, det2]; linarith
    · simp [imBA, orient, det2]; linarith
    · rw [Ym]; simp [imBA, orient, det2]; linarith
    · rw [Ym]; ext <;> simp [imBA] <;> field_simp <;> ring
    · intro j j0 e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      fin_cases j <;> simp [imBA] at e1 e2 j0
      · linarith
      · rw [← e1, ← e2] at q2; linarith
      · linarith
      · linarith only [yB, q4, e1]
      · linarith
      · nlinarith only [hab, yB, q4, p1, e1]
    · intro j j4 jm e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have bg := mul_pos hb p1
      have ag := mul_pos (sub_pos.2 hab) p1
      fin_cases j <;> simp [imBA] at e1 e2 j4
      · linarith
      · linarith
      · rw [← e1, ← e2] at q2; linarith
      · linarith
      · linarith
      · rcases e1 with e1 | e1 <;> linarith
  have r2 := main 5 3 ⟨rfl, rfl⟩
  have v5 : htBA L a b B A R g 5 = a + dot A g := rfl
  rw [v5] at r2
  have e1 : ∀ P Q : ℝ × ℝ, dot (P - Q) (A - B) = (a - b) * (dot P g - dot Q g) := fun P Q => by
    simp only [dot, Prod.fst_sub, Prod.snd_sub, g1, g2]; ring
  have e2 : dot (0, L) g = L * g.2 := by simp [dot]
  rw [e1, e1, e2]
  rcases r2 with ⟨f1, f2, f3, f4⟩ | ⟨f1, f2, f3, f4⟩
  · -- `R - A` and `S - A` would both point forward along `B A`
    exfalso
    have k1 := mul_pos (by linarith : 0 < L * g.2 - dot A g) q2
    have k2 := mul_pos (by linarith : 0 < dot R g - dot A g) q3
    have k3 := mul_pos (by linarith only [mul_pos p1 p1, mul_self_nonneg g.2] : 0 < g.1 ^ 2 + g.2 ^ 2) h234
    have id : (g.1 ^ 2 + g.2 ^ 2) * ((B.1 + (a - b) * g.1 - R.1) * (L - R.2) - (B.2 + (a - b) * g.2 - R.2) * (0 - R.1)) =
        -((L * g.2 - dot A g) * ((R.1 - B.1) * g.2 - (R.2 - B.2) * g.1) + (dot R g - dot A g) * (g.1 * (L - B.2) + g.2 * B.1)) := by
      simp only [dot, g1, g2]; ring
    linarith
  · exact ⟨mul_pos d0 (by linarith), mul_neg_of_pos_of_neg d0 (by linarith)⟩

/-! ## The chord away from the tip is the longer one -/

theorem image_pts (L a b : ℝ) (B A R : ℝ × ℝ) :
    (Finset.univ.image fun i => pt (hts a b i) (pts L B A R i)) = mirrorSolid (0, 0) (0, L) R B A b a := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, mirrorSolid, Finset.mem_insert, Finset.mem_singleton]
  simp [hts, pts, eq_comm]

/-- **The coordinate version of the theorem.** The chord over `A` is at least as long as the chord over `B`. -/
theorem isLocallyRupert_of_le (h : Section L a b B A R) (HB : a * B.1 < b * A.1) (hab : b ≤ a) :
    IsLocallyRupert (mirrorSolid (0, 0) (0, L) R B A b a) := by
  by_contra hN
  have hP : EitherPentagon (0, 0) (0, L) A R B := by
    obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h.pent
    refine Or.inr ?_
    constructor <;> rw [orient_refl] <;> simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at * <;> linarith
  have ne := (ChordWalls.chordWalls_of_mirrorSolid hP h.hb.ne' h.ha.ne' hN).1
  rw [abs_of_pos h.ha, abs_of_pos h.hb] at ne
  have hz := not_locallyRupert_mid hP h.hb.ne' h.ha.ne' hN
  simp only [sub_zero, zero_mul, zero_add] at hz
  have hz' : B.2 ≤ A.2 := by
    by_contra hc
    exact absurd (mul_pos h.hL (sub_pos.2 (not_le.1 hc))) (not_lt.2 hz)
  obtain ⟨k1, k2⟩ := angles_of_edgeView h HB (lt_of_le_of_ne hab ne.symm) fun hM => hN (by rw [← image_pts]; exact hM.isLocallyRupert)
  exact hN (isLocallyRupert_of_angles h hz' k1 k2)

/-- The conditions can be satisfied. -/
example : Section 2 2 (3 / 2) (1, 0) (3, 2) (4, 1) ∧ (2 : ℝ) * 1 < 3 / 2 * 3 ∧ (3 / 2 : ℝ) ≤ 2 := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_⟩, by norm_num, by norm_num⟩
  constructor <;> norm_num [orient, det2]

end MinimalityExtra.MirrorSection
