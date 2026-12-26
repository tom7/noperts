module

public import MinimalityExtra.EdgeViewPlane
public import MinimalityExtra.ParallelChords

/-!
# Type 34 with a mirror: the view along `T B₁` if the angle `S T B₁` is not acute

The mirror is `x = 0`. The points `T = (0, 0)`, `S = (0, L)`, `R` lie in it, and the two chords are `(±b, B)` and `(±a, A)`. The pentagon `T B R A S` is convex.

`edgeTB`: Let the lines `T B` and `S A` meet on the side of `R`. If the angle at `T` between `S` and `(b, B)` is not acute, and that between `(b, B)` and `(-b, B)` is acute,
then the view along the edge from `T` to `(b, B)` opens the solid.

Why: `(a, A)` is hidden in this view. The outline is `T`, `(-b, B)`, `R`, `(-a, A)`, `S`, or a part of it, and `S` is at most as high as `T`, which is lower than `(-b, B)`. So a second valley could only
be `R` or `(-a, A)`. The point `R` is not lower than both of its neighbors, since the lines `T B` and `S A` would meet on the other side.
-/

@[expose] public section

namespace MinimalityExtra.ObtuseTip

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.SliceMirror MinimalityExtra.EdgeViewPlane
open MinimalityExtra.ChordWalls (dot)

variable {L a b l : ℝ} {B A R : ℝ × ℝ}

/-- The heights of the seven points over the mirror. -/
def hts (a b : ℝ) : Fin 7 → ℝ := ![0, 0, 0, b, -b, a, -a]

/-- The seven points `T`, `S`, `R`, `B`, `B`, `A`, `A` of the mirror plane. -/
def pts (L : ℝ) (B A R : ℝ × ℝ) : Fin 7 → ℝ × ℝ := ![(0, 0), (0, L), R, B, B, A, A]

/-! ## The points are in general position -/

theorem orient_of_line {x0 x1 x2 : ℝ} {p0 p1 p2 : ℝ × ℝ} (h : Minimality.cross (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) = 0) :
    orient p0 p1 p2 = 0 ∧ (x1 - x0) * (p2.1 - p0.1) = (x2 - x0) * (p1.1 - p0.1) ∧ (x1 - x0) * (p2.2 - p0.2) = (x2 - x0) * (p1.2 - p0.2) := by
  have k : ∀ w, Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) w = 0 := fun w => by
    rw [Minimality.EdgeViewFan.det3_eq, h, inner_zero_left]
  have k0 := k (pt 1 (0, 0))
  have k1 := k (pt 0 (0, 1))
  have k2 := k (pt 0 (1, 0))
  rw [det3_pt] at k0 k1 k2
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at k0 k1 k2
  refine ⟨by linarith, by linarith, by linarith⟩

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

theorem not_on_line (ha : 0 < a) (hb : 0 < b) (h : Pentagon (0, 0) B R A (0, L)) (i j k : Fin 7) (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) :
    Minimality.cross (pt (hts a b j) (pts L B A R j) - pt (hts a b i) (pts L B A R i))
      (pt (hts a b k) (pts L B A R k) - pt (hts a b i) (pts L B A R i)) ≠ 0 := by
  intro h0
  obtain ⟨e0, e1, e2⟩ := orient_of_line h0
  rw [pts_eq, pts_eq, pts_eq] at e0 e1 e2
  have two : ¬ (cl i = cl j ∧ cl i = cl k) := (by decide : ∀ i j k : Fin 7, i ≠ j → i ≠ k → j ≠ k → ¬ (cl i = cl j ∧ cl i = cl k)) i j k h1 h2 h3
  have z : ∀ {s t t' : ℝ}, s ≠ 0 → s * (t - t') = 0 → t = t' := fun hs h => sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hs)
  by_cases c1 : cl i = cl j
  · have hs := hts_ne ha hb j i h1.symm c1.symm
    rw [← c1, sub_self, mul_zero] at e1 e2
    exact two ⟨c1, (crn_injective h (Prod.ext (z hs e1) (z hs e2))).symm⟩
  by_cases c2 : cl i = cl k
  · have hs := hts_ne ha hb k i h2.symm c2.symm
    rw [← c2, sub_self, mul_zero] at e1 e2
    exact c1 (crn_injective h (Prod.ext (z hs e1.symm) (z hs e2.symm))).symm
  by_cases c3 : cl j = cl k
  · have hs := hts_ne ha hb j k h3 c3
    rw [← c3] at e1 e2
    exact c1 (crn_injective h (Prod.ext (z hs (by linear_combination e1)) (z hs (by linear_combination e2)))).symm
  exact orient_crn h _ _ _ c1 c2 c3 e0

theorem pts_injective (ha : 0 < a) (hb : 0 < b) (h : Pentagon (0, 0) B R A (0, L)) :
    Function.Injective fun i => pt (hts a b i) (pts L B A R i) := by
  intro i j e
  by_contra hij
  obtain ⟨k, hk⟩ : ∃ k : Fin 7, k ≠ i ∧ k ≠ j := by
    revert i j; intro i j _ _; exact (by decide : ∀ i j : Fin 7, ∃ k, k ≠ i ∧ k ≠ j) i j
  refine not_on_line ha hb h i j k hij hk.1.symm hk.2.symm ?_
  have e' : pt (hts a b i) (pts L B A R i) = pt (hts a b j) (pts L B A R j) := e
  rw [e', sub_self]; ext l; fin_cases l <;> simp [Minimality.cross]

/-! ## Inner points -/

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
  have zx := z0 h2 (by linarith : orient y z p * orient p q x = 0)
  have zy := z0 h3 (by linarith : orient z x p * orient p q y = 0)
  have zz := z0 h1 (by linarith : orient x y p * orient p q z = 0)
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub] at s zx zy zz
  have e1 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.1 - p.1) = 0 := by
    linear_combination (y.1 - x.1) * (zz - zx) - (z.1 - x.1) * (zy - zx)
  have e2 : ((y.1 - x.1) * (z.2 - x.2) - (y.2 - x.2) * (z.1 - x.1)) * (q.2 - p.2) = 0 := by
    linear_combination (y.2 - x.2) * (zz - zx) - (z.2 - x.2) * (zy - zx)
  have g1 := (mul_eq_zero.1 e1).resolve_left s.ne'
  have g2 := (mul_eq_zero.1 e2).resolve_left s.ne'
  ext <;> linarith

/-! ## The view along `T B₁`

Here `a = l b`. The images of `(-b, B)`, `(a, A)`, `(-a, A)` are `2 B`, `A - l B`, `A + l B`. -/

/-- The images. -/
def im (L l : ℝ) (B A R : ℝ × ℝ) : Fin 7 → ℝ × ℝ :=
  ![(0, 0), (0, L), R, (0, 0), (2 * B.1, 2 * B.2), (A.1 - l * B.1, A.2 - l * B.2), (A.1 + l * B.1, A.2 + l * B.2)]

/-- The heights, times `b`. -/
def ht (L l b : ℝ) (B A R : ℝ × ℝ) : Fin 7 → ℝ :=
  ![0, L * B.2, dot R B, b ^ 2 + dot B B, dot B B - b ^ 2, dot A B + l * b ^ 2, dot A B - l * b ^ 2]

/-- What is used of the pentagon: `T B R A S` is convex, `(a, A)` is on the inner side of the face `T S B₁`, and the lines `T B` and `S A` meet on the side of `R`. -/
structure Signs (L l : ℝ) (B A R : ℝ × ℝ) : Prop where
  hL : 0 < L
  hl : 0 < l
  yB : 0 < B.1
  yA : 0 < A.1
  yR : 0 < R.1
  yAB : l * B.1 < A.1
  BR : 0 < B.1 * R.2 - B.2 * R.1
  BA : 0 < B.1 * A.2 - B.2 * A.1
  RA : 0 < R.1 * A.2 - R.2 * A.1
  BRA : 0 < (R.1 - B.1) * (A.2 - B.2) - (R.2 - B.2) * (A.1 - B.1)
  RAS : 0 < (A.1 - R.1) * (L - R.2) + (A.2 - R.2) * R.1
  meet : B.1 * (A.2 - L) - B.2 * A.1 < 0

theorem signs (hL : 0 < L) (ha : 0 < l * b) (hb : 0 < b) (HB : l * b * B.1 < b * A.1) (h : Pentagon (0, 0) B R A (0, L))
    (hm : det2 B (A - (0, L)) < 0) : Signs L l B A R := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := h
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_mul, mul_zero] at *
  refine ⟨hL, pos_of_mul_pos_left ha hb.le, pos_of_mul_pos_left h014 hL.le, pos_of_mul_pos_left h034 hL.le, pos_of_mul_pos_left h024 hL.le,
    lt_of_mul_lt_mul_left (by linarith : b * (l * B.1) < b * A.1) hb.le, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- `(a, A)` is hidden. -/
theorem hidden_A (h : Signs L l B A R) : ¬ ∃ j, j ≠ 5 ∧ j ≠ 3 ∧ ∀ k, 0 ≤ orient (im L l B A R 5) (im L l B A R j) (im L l B A R k) := by
  rintro ⟨j, j5, j3, hj⟩
  obtain ⟨hL, hl, yB, yA, yR, yAB, BR, BA, RA, BRA, RAS, meet⟩ := h
  have lB := mul_pos hl yB
  have g1 := mul_pos hl BA
  have g2 := mul_pos hl (neg_pos.2 meet)
  have g3 := mul_pos hL yA
  have g4 := mul_pos hL lB
  have g5 := mul_pos hL (sub_pos.2 yAB)
  have ne : im L l B A R 5 ≠ im L l B A R j := by
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    fin_cases j <;> simp [im] at e1 e2 j5 j3
    · linarith
    · linarith
    · rw [← e1, ← e2] at BRA; linarith
    · have x1 : A.1 = (l + 2) * B.1 := by linarith
      have x2 : A.2 = (l + 2) * B.2 := by linarith
      rw [x1, x2] at BA; linarith
    · linarith
  refine ne (not_weak_of_quad (a := im L l B A R 0) (b := im L l B A R 4) (c := im L l B A R 6) (e := im L l B A R 1)
      ?_ ?_ ?_ ?_ ?_ ?_ (hj 0) (hj 4) (hj 6) (hj 1)) <;> simp only [im, orient, det2] <;> simp <;> linarith

/-- If `R` is seen, then it comes before `(-a, A)` on the way around `T`. -/
theorem before (h : Signs L l B A R) (hR : ∃ j, j ≠ 2 ∧ j ≠ 3 ∧ ∀ k, 0 ≤ orient (im L l B A R 2) (im L l B A R j) (im L l B A R k)) :
    (A.1 + l * B.1) * R.2 - (A.2 + l * B.2) * R.1 < 0 := by
  obtain ⟨j, j2, j3, hj⟩ := hR
  obtain ⟨hL, hl, yB, yA, yR, yAB, BR, BA, RA, BRA, RAS, meet⟩ := h
  have lB := mul_pos hl yB
  have g1 := mul_pos hl BA
  have g2 := mul_pos hl (neg_pos.2 meet)
  have g3 := mul_pos hL yA
  have g4 := mul_pos hL lB
  have g6 := mul_pos hL yR
  have ne : im L l B A R 2 ≠ im L l B A R j := by
    intro e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    fin_cases j <;> simp [im] at e1 e2 j2 j3
    · linarith
    · linarith
    · rw [e1, e2] at BR; linarith
    · rw [e1, e2] at BRA; linarith
    · rw [e1, e2] at RAS; linarith
  -- the side from `(-a, A)` to `S`
  set O := -(A.1 + l * B.1) * (R.2 - (A.2 + l * B.2)) - (L - (A.2 + l * B.2)) * (R.1 - (A.1 + l * B.1)) with hO
  have O0 : 0 < O := by
    refine pos_of_mul_pos_right (a := A.1) ?_ yA.le
    have e : A.1 * O = (A.1 + l * B.1) * ((A.1 - R.1) * (L - R.2) + (A.2 - R.2) * R.1) + l * R.1 * -(B.1 * (A.2 - L) - B.2 * A.1) := by rw [hO]; ring
    rw [e]
    exact add_pos (mul_pos (by linarith) RAS) (mul_pos (mul_pos hl yR) (by linarith))
  set E := (A.1 + l * B.1 - 2 * B.1) * (L - 2 * B.2) + (A.2 + l * B.2 - 2 * B.2) * (2 * B.1) with hE
  set V := (A.1 + l * B.1 - 2 * B.1) * (R.2 - 2 * B.2) - (A.2 + l * B.2 - 2 * B.2) * (R.1 - 2 * B.1) with hV
  rcases le_or_gt E 0 with e0 | e0
  · -- `R` is in the triangle of `T`, `(-b, B)`, `S`
    have g7 : 0 < -(2 * B.1) * (R.2 - 2 * B.2) - (L - 2 * B.2) * (R.1 - 2 * B.1) := by
      refine pos_of_mul_pos_right (a := A.1 + l * B.1) ?_ (by linarith only [yAB, lB])
      have e : (A.1 + l * B.1) * (-(2 * B.1) * (R.2 - 2 * B.2) - (L - 2 * B.2) * (R.1 - 2 * B.1)) = 2 * B.1 * O + -E * R.1 := by rw [hO, hE]; ring
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith only [yB]) O0) (mul_nonneg (by linarith) yR.le)
    refine absurd (not_weak_of_triangle (x := im L l B A R 0) (y := im L l B A R 4) (z := im L l B A R 1) ?_ ?_ ?_ (hj 0) (hj 4) (hj 1)) ne <;>
      simp only [im, orient, det2] <;> simp <;> linarith
  rcases lt_or_ge 0 V with v0 | v0
  · refine absurd (not_weak_of_quad (a := im L l B A R 0) (b := im L l B A R 4) (c := im L l B A R 6) (e := im L l B A R 1)
      ?_ ?_ ?_ ?_ ?_ ?_ (hj 0) (hj 4) (hj 6) (hj 1)) ne <;> simp only [im, orient, det2] <;> simp <;> linarith
  · have e : E * -((A.1 + l * B.1) * R.2 - (A.2 + l * B.2) * R.1) = O * (2 * (B.1 * A.2 - B.2 * A.1)) + -V * (L * (A.1 + l * B.1)) := by
      rw [hO, hE, hV]; ring
    have : 0 < E * -((A.1 + l * B.1) * R.2 - (A.2 + l * B.2) * R.1) := by
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos O0 (by linarith)) (mul_nonneg (by linarith only [v0]) (mul_nonneg hL.le (by linarith)))
    linarith only [pos_of_mul_pos_right this e0.le]

/-- `R` is not at most as high as both of its neighbors. -/
theorem not_low (h : Signs L l B A R) (hb : 0 < b) (h1 : ht L l b B A R 2 ≤ ht L l b B A R 4) (h2 : ht L l b B A R 2 ≤ ht L l b B A R 6) : False := by
  obtain ⟨hL, hl, yB, yA, yR, yAB, BR, BA, RA, BRA, RAS, meet⟩ := h
  have b2 : 0 < b ^ 2 := by positivity
  have lb2 := mul_pos hl b2
  simp only [ht, dot] at h1 h2
  simp at h1 h2
  have m1 : (R.1 - A.1) * B.1 + (R.2 - A.2) * B.2 < 0 := by linarith
  have r1 : (R.1 - B.1) * B.1 + (R.2 - B.2) * B.2 < 0 := by linarith
  have BB : 0 < B.1 * B.1 + B.2 * B.2 := add_pos_of_pos_of_nonneg (mul_pos yB yB) (mul_self_nonneg _)
  -- `R - A` points to the left of `B`
  have g : 0 < B.1 * (R.2 - A.2) - B.2 * (R.1 - A.1) := by
    refine pos_of_mul_pos_right (a := -((R.1 - B.1) * B.1 + (R.2 - B.2) * B.2)) ?_ (by linarith)
    have e : -((R.1 - B.1) * B.1 + (R.2 - B.2) * B.2) * (B.1 * (R.2 - A.2) - B.2 * (R.1 - A.1)) =
        (B.1 * B.1 + B.2 * B.2) * ((R.1 - B.1) * (A.2 - B.2) - (R.2 - B.2) * (A.1 - B.1)) +
          -((R.1 - A.1) * B.1 + (R.2 - A.2) * B.2) * (B.1 * R.2 - B.2 * R.1) := by ring
    rw [e]
    exact add_pos (mul_pos BB BRA) (mul_pos (by linarith) BR)
  have p1 := mul_pos (neg_pos.2 meet) RA
  have p2 := mul_pos BA RAS
  have p3 := mul_pos g (mul_pos hL yA)
  have e : -(B.1 * (A.2 - L) - B.2 * A.1) * (R.1 * A.2 - R.2 * A.1) + (B.1 * A.2 - B.2 * A.1) * ((A.1 - R.1) * (L - R.2) + (A.2 - R.2) * R.1) +
      (B.1 * (R.2 - A.2) - B.2 * (R.1 - A.1)) * (L * A.1) = 0 := by ring
  linarith

/-- **The view along `T B₁`.** -/
theorem edgeTB (hL : 0 < L) (ha : 0 < l * b) (hb : 0 < b) (HB : l * b * B.1 < b * A.1) (hp : Pentagon (0, 0) B R A (0, L))
    (hm : det2 B (A - (0, L)) < 0) (hz : B.2 ≤ 0) (hB : b ^ 2 < dot B B) :
    HasInwardMotion (Finset.univ.image fun i => pt (hts (l * b) b i) (pts L B A R i)) := by
  by_contra hN
  have hS := signs hL ha hb HB hp hm
  have hA := hidden_A hS
  have hR := before hS
  have hlow := not_low hS hb
  obtain ⟨-, hl, yB, yA, yR, yAB, BR, BA, RA, BRA, RAS, meet⟩ := hS
  have b2 : 0 < b ^ 2 := by positivity
  have lB := mul_pos hl yB
  have g1 := mul_pos hl BA
  have g3 := mul_pos hL yA
  have g4 := mul_pos hL lB
  have g6 := mul_pos hL yR
  have g7 := mul_pos hL yB
  -- all points are ahead of `T` in one direction
  have pos : ∀ y z : ℝ, 0 < y → 0 ≤ B.1 * z - B.2 * y → 0 < z + (1 - B.2) / B.1 * y := by
    intro y z hy h
    refine pos_of_mul_pos_right (a := B.1) ?_ yB.le
    have e : B.1 * (z + (1 - B.2) / B.1 * y) = (B.1 * z - B.2 * y) + y := by field_simp; ring
    rw [e]; linarith only [hy, h]
  obtain ⟨x, y, z, x0, y0, z0, x3, y3, z3, xy, yz, xz, vis, o1, o2, o3, -, hh⟩ := fan_plane (n := 7) (by norm_num) (h := hts (l * b) b) (P := pts L B A R)
    (Y := im L l B A R) (g := (B.1 / b, B.2 / b)) (d := (1, -((1 - B.2) / B.1))) (D := ht L l b B A R) hb
    (by
      intro i
      fin_cases i <;> ext <;> simp [im, pts, hts] <;> field_simp <;> ring)
    (by
      intro i
      fin_cases i <;> simp [ht, pts, hts, dot] <;> field_simp <;> ring)
    (not_on_line ha hb hp) (pts_injective ha hb hp) (m := 0) (m' := 3) (t := 0) (by decide) (by simp [im]) (by decide)
    (by
      intro i hi
      fin_cases i
      · exact absurd rfl hi
      · left; simp [im, det2]; exact hL
      · left; have := pos R.1 R.2 yR BR.le; simp [im, det2]; linarith
      · right; exact ⟨rfl, rfl⟩
      · left; have := pos (2 * B.1) (2 * B.2) (by linarith) (by linarith); simp [im, det2]; linarith
      · left; have := pos (A.1 - l * B.1) (A.2 - l * B.2) (by linarith) (by linarith); simp [im, det2]; linarith only [this]
      · left; have := pos (A.1 + l * B.1) (A.2 + l * B.2) (by linarith) (by linarith); simp [im, det2]; linarith only [this])
    ⟨0, 4, 1, by simp [im, orient, det2]; exact ⟨yB.ne', hL.ne'⟩⟩ hN
  have cs : ∀ i : Fin 7, i ≠ 0 → i ≠ 3 → (∃ j, j ≠ i ∧ j ≠ 3 ∧ ∀ k, 0 ≤ orient (im L l B A R i) (im L l B A R j) (im L l B A R k)) →
      i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by
    intro i i0 i3 hi
    fin_cases i <;> simp at i0 i3 ⊢
    exact hA hi
  have vx := vis x (Or.inl rfl)
  have vy := vis y (Or.inr (Or.inl rfl))
  have vz := vis z (Or.inr (Or.inr rfl))
  have s12 : ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 1) (im L l B A R 2) := by simp [im, orient, det2]; linarith only [g6]
  have s14 : ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 1) (im L l B A R 4) := by simp [im, orient, det2]; linarith
  have s16 : ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 1) (im L l B A R 6) := by simp [im, orient, det2]; linarith
  have s24 : ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 2) (im L l B A R 4) := by simp [im, orient, det2]; linarith
  have s64 : ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 6) (im L l B A R 4) := by simp [im, orient, det2]; linarith
  have s62 : (∃ j, j ≠ 2 ∧ j ≠ 3 ∧ ∀ k, 0 ≤ orient (im L l B A R 2) (im L l B A R j) (im L l B A R k)) →
      ¬ 0 ≤ orient (im L l B A R 0) (im L l B A R 6) (im L l B A R 2) := fun h => by
    have := hR h; simp [im, orient, det2]; linarith
  -- the heights
  have d0 : ht L l b B A R 0 = 0 := rfl
  have d1 : ht L l b B A R 1 = L * B.2 := rfl
  have d4 : 0 < ht L l b B A R 4 := by simp [ht]; linarith
  -- if `S` is as high as `T`, then `R` and `(-a, A)` are higher
  have tie : 0 ≤ ht L l b B A R 1 → ht L l b B A R 1 = 0 ∧ 0 < ht L l b B A R 2 ∧ 0 < ht L l b B A R 6 := by
    intro h
    rw [d1] at h
    have z0 : B.2 = 0 := le_antisymm hz (by by_contra hc; push Not at hc; linarith [mul_neg_of_pos_of_neg hL hc])
    simp only [dot, z0] at hB
    refine ⟨by rw [d1, z0, mul_zero], ?_, ?_⟩
    · simp [ht, dot, z0]; exact mul_pos yR yB
    · simp [ht, dot, z0]
      have := mul_lt_mul_of_pos_right yAB yB
      have := mul_lt_mul_of_pos_left hB hl
      linarith
  rcases cs x x0 x3 vx with rfl | rfl | rfl | rfl <;> rcases cs y y0 y3 vy with rfl | rfl | rfl | rfl <;>
    rcases cs z z0 z3 vz with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl xy
    | exact absurd rfl yz
    | exact absurd rfl xz
    | exact absurd o1 s12
    | exact absurd o1 s14
    | exact absurd o1 s16
    | exact absurd o2 s12
    | exact absurd o2 s14
    | exact absurd o2 s16
    | exact absurd o1 s24
    | exact absurd o1 s64
    | exact absurd o2 s24
    | exact absurd o2 s64
    | exact absurd o1 (s62 vy)
    | exact absurd o2 (s62 vz)
    | (rcases hh with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩ <;> rw [d0] at c2 c4 <;>
       first
       | linarith only [d4, c2]
       | exact hlow (by linarith) (by linarith)
       | (obtain ⟨t1, t2, t3⟩ := tie (by linarith only [c4]); linarith))

/-! ## The solid -/

theorem image_pts : (Finset.univ.image fun i => pt (hts a b i) (pts L B A R i)) = mirrorSolid (0, 0) (0, L) R B A b a := by
  ext y
  simp only [mirrorSolid, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, IsEmpty.exists_iff,
    or_false, hts, pts, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one, eq_comm (b := y)]

/-- **The angle `S T B₁` is not acute, and `B₁ T B₂` is acute**, in coordinates. -/
theorem isLocallyRupert_coords (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (HB : a * B.1 < b * A.1) (hp : Pentagon (0, 0) B R A (0, L)) (hz : B.2 ≤ 0)
    (hB : b ^ 2 < dot B B) : IsLocallyRupert (mirrorSolid (0, 0) (0, L) R B A b a) := by
  have e : det2 (B - (0, 0)) (A - (0, L)) = det2 B (A - (0, L)) := by simp [det2]
  rcases lt_trichotomy (det2 B (A - (0, L))) 0 with h | h | h
  · have el : a = a / b * b := by field_simp
    rw [← image_pts]
    rw [el] at ha HB ⊢
    exact (edgeTB hL ha hb HB hp h hz hB).isLocallyRupert
  · exact ParallelChords.parallel hp ha hb (by rw [e, h])
  · exact ParallelChords.trapezoid hp ha hb (by rw [e]; exact h)

/-- The conditions can be satisfied. -/
example : (1 : ℝ) * (2 : ℝ) < 1 * 3 ∧ Pentagon (0, 0) (2, -1) (4, 1) (3, 2) (0, 3) ∧ det2 (2, -1) ((3, 2) - (0, 3)) = 1 ∧ (1 : ℝ) ^ 2 < dot (2, -1) (2, -1) := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · constructor <;> norm_num [orient, det2]
  · norm_num [det2]
  · norm_num [dot]

/-- An example for `edgeTB`. -/
example : Pentagon (0, 0) (2, -1 / 10) (4, 1) (3, 2) (0, 3) ∧ det2 (2, -1 / 10) ((3, 2) - (0, 3)) < 0 ∧ (1 : ℝ) ^ 2 < dot (2, -1 / 10) (2, -1 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> norm_num [orient, det2]
  · norm_num [det2]
  · norm_num [dot]

end MinimalityExtra.ObtuseTip
