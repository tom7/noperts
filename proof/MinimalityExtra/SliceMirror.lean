module

public import MinimalityExtra.LexView
public import Minimality.OctaTools
public import Minimality.FirstOrder

/-!
# Two locally Rupert lemmas for seven points with a mirror

The seven points are three points of the plane `x = 0` (the mirror) and two chords perpendicular to
it, `(±b, pB)` and `(±a, pA)`. All conditions are signs on the plane picture `T, B0, A0, pB, pA`.

* `isLocallyRupert_of_chords` / `isLocallyRupert_mirror`: look along the mirror normal and tilt
  inside the mirror plane. If there is a direction `d` with `⟪B0 - T, d⟫ > 0` in two corner cones of
  the pentagon `T, B0, pA, A0, pB`, the solid is locally Rupert, whatever the chord lengths.
* `isLocallyRupert_mirror_hidden`: look from near the mirror normal, so that `T` and one end of each
  chord fall inside the shadow. The outline is then always a convex quadrilateral with one hill.
-/

@[expose] public section

namespace MinimalityExtra.SliceMirror

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.LexView

/-- Determinant of two vectors of the plane. -/
def det2 (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

/-- Orientation of three points of the plane: positive if they turn left. -/
def orient (a b c : ℝ × ℝ) : ℝ := det2 (b - a) (c - a)

/-- The point with height `x` over the point `p` of the plane `x = 0`. -/
noncomputable def pt (x : ℝ) (p : ℝ × ℝ) : ℝ³ := !₂[x, p.1, p.2]

theorem det3_pt (x0 x1 x2 u : ℝ) (p0 p1 p2 w : ℝ × ℝ) :
    Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) (pt u w) =
      u * orient p0 p1 p2 + (x1 - x0) * det2 (p2 - p0) w - (x2 - x0) * det2 (p1 - p0) w := by
  simp only [Minimality.det3_expand, pt, orient, det2, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Prod.fst_sub, Prod.snd_sub]
  ring

theorem inner_pt (x0 x1 u : ℝ) (p0 p1 w : ℝ × ℝ) :
    ⟪pt x1 p1 - pt x0 p0, pt u w⟫ = (x1 - x0) * u + (p1.1 - p0.1) * w.1 + (p1.2 - p0.2) * w.2 := by
  simp only [pt, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

theorem pt_ne_zero (w : ℝ × ℝ) : pt 1 w ≠ 0 := by
  intro h
  have := congrArg (fun v : ℝ³ => v 0) h
  simp [pt] at this

/-! ## View along the mirror normal -/

/-- The pentagon `T, B0, pA, A0, pB` is strictly convex, in this order, turning left. -/
structure Pentagon (T B0 pA A0 pB : ℝ × ℝ) : Prop where
  h012 : 0 < orient T B0 pA
  h013 : 0 < orient T B0 A0
  h014 : 0 < orient T B0 pB
  h023 : 0 < orient T pA A0
  h024 : 0 < orient T pA pB
  h034 : 0 < orient T A0 pB
  h123 : 0 < orient B0 pA A0
  h124 : 0 < orient B0 pA pB
  h134 : 0 < orient B0 A0 pB
  h234 : 0 < orient pA A0 pB

/-- `d` points strictly into the corner of the pentagon at `pA`, strictly out of the corner at `pB`
(into the opposite cone), and `B0` is further along `d` than `T`. -/
structure Tilt (T B0 pA A0 pB d : ℝ × ℝ) : Prop where
  inA1 : 0 < det2 (pA - B0) d
  inA2 : 0 < det2 (A0 - pA) d
  outB1 : det2 (pB - A0) d < 0
  outB2 : 0 < det2 (pB - T) d
  rise : 0 < (B0.1 - T.1) * d.1 + (B0.2 - T.2) * d.2

open Classical in
/-- Three points of a plane and two chords perpendicular to it, `[β₂, β₁]` over `pB` and
`[α₁, α₂]` over `pA`, with `β₁ > 0 > α₁`. No symmetry is needed. -/
theorem isLocallyRupert_of_chords {T B0 pA A0 pB d : ℝ × ℝ} {β₁ β₂ α₁ α₂ : ℝ}
    (hP : Pentagon T B0 pA A0 pB) (hd : Tilt T B0 pA A0 pB d)
    (hβ : 0 < β₁) (hβ' : β₂ < β₁) (hα : α₁ < 0) (hα' : α₁ < α₂) :
    IsLocallyRupert ({pt 0 T, pt 0 B0, pt 0 A0, pt β₁ pB, pt β₂ pB, pt α₁ pA, pt α₂ pA} :
      Finset ℝ³) := by
  refine HasInwardMotion.isLocallyRupert ?_
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  have c : ∀ p q r : ℝ × ℝ, orient p q r = orient q r p := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have z : ∀ p q : ℝ × ℝ, orient p q p = 0 ∧ orient p q q = 0 := by
    intro p q; constructor <;> (simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring)
  have lex : ∀ x0 x1 x2 : ℝ, ∀ p0 p1 p2 : ℝ × ℝ,
      (0 < orient p0 p1 p2 ∨ (orient p0 p1 p2 = 0 ∧
        0 < (x1 - x0) * det2 (p2 - p0) (-d) - (x2 - x0) * det2 (p1 - p0) (-d))) →
      LexPos3 (Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) (pt 1 0))
        (Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) (pt 0 (-d))) 0 := by
    intro x0 x1 x2 p0 p1 p2 h
    have e0 : ∀ p : ℝ × ℝ, det2 p 0 = 0 := by intro p; simp [det2]
    simp only [LexPos3, det3_pt, e0, one_mul, mul_zero, add_zero, sub_zero, zero_mul, zero_add]
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl h'⟩
  have dep : ∀ x0 x1 : ℝ, ∀ p0 p1 : ℝ × ℝ,
      (0 < x1 - x0 ∨ (x1 - x0 = 0 ∧ 0 < (p0.1 - p1.1) * d.1 + (p0.2 - p1.2) * d.2)) →
      LexPos3 (⟪pt x1 p1 - pt x0 p0, pt 1 0⟫) (⟪pt x1 p1 - pt x0 p0, pt 0 (-d)⟫) 0 := by
    intro x0 x1 p0 p1 h
    simp only [LexPos3, inner_pt, Prod.fst_zero, Prod.snd_zero, Prod.fst_neg, Prod.snd_neg,
      mul_one, mul_zero, add_zero]
    rcases h with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Or.inl (by linarith)⟩
  -- the outline, turning left: `T, B0, A1, A0, B1`
  let r : ZMod 5 → ℝ³ := ![pt 0 T, pt 0 B0, pt α₁ pA, pt 0 A0, pt β₁ pB]
  refine hasInwardMotion_of_lexView _ (pt 1 0) (pt 0 (-d)) 0 (pt_ne_zero 0) (k := 5) (by norm_num) r
    ?_ ?_ ?_ ?_
  · intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · intro i j hj hj'
    have e : ∀ v : ℝ³, Minimality.det3 (r (i + 1) - r i) (r j - r i) 0 = 0 := by
      intro v; rw [Minimality.det3_expand]; simp
    rw [e 0]
    have fin : ∀ i j : ZMod 5, j ≠ i → j ≠ i + 1 →
        LexPos3 (Minimality.det3 (r (i + 1) - r i) (r j - r i) (pt 1 0))
          (Minimality.det3 (r (i + 1) - r i) (r j - r i) (pt 0 (-d))) 0 := by
      intro i j hj hj'
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
        refine lex _ _ _ _ _ _ (Or.inl ?_) <;>
        first | assumption | (rwa [c]) | (rwa [c, c])
    exact fin i j hj hj'
  · intro y hy hne i
    have e : Minimality.det3 (r (i + 1) - r i) (y - r i) 0 = 0 := by
      rw [Minimality.det3_expand]; simp
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl (hne 0)
    · exact absurd rfl (hne 1)
    · exact absurd rfl (hne 3)
    · exact absurd rfl (hne 4)
    · -- the lower end of the chord over `pB`
      fin_cases i <;> refine lex _ _ _ _ _ _ ?_
      · exact Or.inl h014
      · exact Or.inl h124
      · exact Or.inl h234
      · refine Or.inr ⟨(z _ _).2, ?_⟩
        have e : (β₁ - 0) * det2 (pB - A0) (-d) - (β₂ - 0) * det2 (pB - A0) (-d) =
            (β₁ - β₂) * -det2 (pB - A0) d := by
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
        exact lt_of_lt_of_eq (mul_pos (sub_pos.2 hβ') (neg_pos.2 d3)) e.symm
      · refine Or.inr ⟨(z _ _).1, ?_⟩
        have e : (0 - β₁) * det2 (pB - pB) (-d) - (β₂ - β₁) * det2 (T - pB) (-d) =
            (β₁ - β₂) * det2 (pB - T) d := by
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
        exact lt_of_lt_of_eq (mul_pos (sub_pos.2 hβ') d4) e.symm
    · exact absurd rfl (hne 2)
    · -- the upper end of the chord over `pA`
      fin_cases i <;> refine lex _ _ _ _ _ _ ?_
      · exact Or.inl h012
      · refine Or.inr ⟨(z _ _).2, ?_⟩
        have e : (α₁ - 0) * det2 (pA - B0) (-d) - (α₂ - 0) * det2 (pA - B0) (-d) =
            (α₂ - α₁) * det2 (pA - B0) d := by
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
        exact lt_of_lt_of_eq (mul_pos (sub_pos.2 hα') d1) e.symm
      · refine Or.inr ⟨(z _ _).1, ?_⟩
        have e : (0 - α₁) * det2 (pA - pA) (-d) - (α₂ - α₁) * det2 (A0 - pA) (-d) =
            (α₂ - α₁) * det2 (A0 - pA) d := by
          simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
        exact lt_of_lt_of_eq (mul_pos (sub_pos.2 hα') d2) e.symm
      · exact Or.inl (by rwa [c, c])
      · exact Or.inl (by rwa [c])
  · refine ⟨4, fun i hi => ?_⟩
    fin_cases i
    · simp only [inner_zero_right]; exact Or.inl (dep 0 β₁ T pB (Or.inl (by linarith)))
    · simp only [inner_zero_right]; exact Or.inl (dep 0 0 B0 T (Or.inr ⟨by ring, d5⟩))
    · simp only [inner_zero_right]; exact Or.inl (dep α₁ 0 pA B0 (Or.inl (by linarith)))
    · simp only [inner_zero_right]; exact Or.inr (dep 0 β₁ A0 pB (Or.inl (by linarith)))
    · exact absurd rfl hi

open Classical in
/-- **Lemma U1.** The mirror-symmetric case: the chords are `(±b, pB)` and `(±a, pA)`. -/
theorem isLocallyRupert_mirror {T B0 pA A0 pB d : ℝ × ℝ} {a b : ℝ}
    (hP : Pentagon T B0 pA A0 pB) (hd : Tilt T B0 pA A0 pB d) (ha : 0 < a) (hb : 0 < b) :
    IsLocallyRupert ({pt 0 T, pt 0 B0, pt 0 A0, pt b pB, pt (-b) pB, pt (-a) pA, pt a pA} :
      Finset ℝ³) :=
  isLocallyRupert_of_chords hP hd hb (by linarith) (by linarith) (by linarith)

/-- The hypotheses of Lemma U1 are satisfiable. -/
example : Pentagon (0, 10) (-3, 1) (-4, -3) (0, -8) (3, 1) ∧
    Tilt (0, 10) (-3, 1) (-4, -3) (0, -8) (3, 1) (2, -2) := by
  constructor <;> constructor <;> norm_num [orient, det2]

/-! ## Views near the mirror normal that hide `T` -/

/-- `P` is strictly inside the convex quadrilateral `B0, pB, A0, pA` (turning left). -/
structure InQuad (B0 pB A0 pA P : ℝ × ℝ) : Prop where
  s1 : 0 < orient B0 pB P
  s2 : 0 < orient pB A0 P
  s3 : 0 < orient A0 pA P
  s4 : 0 < orient pA B0 P

/-- A linear function that is positive at `pB` and `pA`, and not negative at `B0` and `A0` with
one of the two positive, is positive inside the quadrilateral. -/
theorem pos_of_inQuad {B0 pB A0 pA P e f : ℝ × ℝ}
    (q1 : 0 < orient B0 pB A0) (q3 : 0 < orient A0 pA B0) (hP : InQuad B0 pB A0 pA P)
    (l0 : 0 ≤ orient e f B0) (l2 : 0 ≤ orient e f A0) (l02 : 0 < orient e f B0 + orient e f A0)
    (l1 : 0 < orient e f pB) (l3 : 0 < orient e f pA) : 0 < orient e f P := by
  obtain ⟨s1, s2, s3, s4⟩ := hP
  have i1 : orient B0 pB A0 * orient e f P =
      orient pB A0 P * orient e f B0 - orient B0 A0 P * orient e f pB +
        orient B0 pB P * orient e f A0 := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have i2 : orient A0 pA B0 * orient e f P =
      orient A0 pA P * orient e f B0 + orient pA B0 P * orient e f A0 +
        orient B0 A0 P * orient e f pA := by
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have pos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < x * orient e f B0 + y * orient e f A0 := by
    intro x y hx hy
    rcases lt_or_eq_of_le l0 with h | h
    · have := mul_pos hx h
      have := mul_nonneg hy.le l2
      linarith
    · have := mul_pos hy (show 0 < orient e f A0 by linarith)
      rw [← h]; linarith
  rcases le_or_gt (orient B0 A0 P) 0 with h | h
  · refine (mul_pos_iff_of_pos_left q1).1 ?_
    rw [i1]
    have := pos _ _ s2 s1
    have := mul_nonneg (neg_nonneg.2 h) l1.le
    nlinarith
  · refine (mul_pos_iff_of_pos_left q3).1 ?_
    rw [i2]
    have := pos _ _ s3 s4
    have := mul_pos h l3
    linarith

/-- `y` is strictly left of the four sides of `q0, q1, q2, q3`. -/
def LeftOfAll (q0 q1 q2 q3 y : ℝ × ℝ) : Prop :=
  0 < orient q0 q1 y ∧ 0 < orient q1 q2 y ∧ 0 < orient q2 q3 y ∧ 0 < orient q3 q0 y

/-- The picture along `(1, -g/b)`: the quadrilateral `B0, pB+g, A0, pA-(a/b)g` is strictly convex
and turns left, and the images `pB-g`, `pA+(a/b)g` of the other chord ends are inside it. -/
theorem outline {B0 pB A0 pA g : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (q1 : 0 < orient B0 pB A0) (q2 : 0 < orient pB A0 pA) (q3 : 0 < orient A0 pA B0)
    (q4 : 0 < orient pA B0 pB) (h1 : InQuad B0 pB A0 pA (pB - g))
    (h2 : InQuad B0 pB A0 pA (pA + ρ • g)) :
    (0 < orient B0 (pB + g) A0 ∧ 0 < orient (pB + g) A0 (pA - ρ • g) ∧
      0 < orient A0 (pA - ρ • g) B0 ∧ 0 < orient (pA - ρ • g) B0 (pB + g)) ∧
    LeftOfAll B0 (pB + g) A0 (pA - ρ • g) (pB - g) ∧
    LeftOfAll B0 (pB + g) A0 (pA - ρ • g) (pA + ρ • g) := by
  -- the signs of `g` in the two corner cones
  have d1 : 0 < det2 g (pB - B0) := by
    have : det2 g (pB - B0) = orient B0 pB (pB - g) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    exact this ▸ h1.s1
  have d2 : 0 < det2 g (A0 - pB) := by
    have : det2 g (A0 - pB) = orient pB A0 (pB - g) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    exact this ▸ h1.s2
  have d3 : 0 < det2 g (pA - B0) := by
    have : ρ * det2 g (pA - B0) = orient pA B0 (pA + ρ • g) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    exact (mul_pos_iff_of_pos_left hρ).1 (this ▸ h2.s4)
  have d4 : 0 < det2 g (A0 - pA) := by
    have : ρ * det2 g (A0 - pA) = orient A0 pA (pA + ρ • g) := by
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    exact (mul_pos_iff_of_pos_left hρ).1 (this ▸ h2.s3)
  have r1 := mul_pos hρ d1
  have r2 := mul_pos hρ d2
  have r3 := mul_pos hρ d3
  have r4 := mul_pos hρ d4
  have ex : ∀ p q r : ℝ × ℝ, orient p q r =
      (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]
  -- the four turns
  have t1 : 0 < orient B0 (pB + g) A0 := by
    have : orient B0 (pB + g) A0 = orient B0 pB A0 + det2 g (pB - B0) + det2 g (A0 - pB) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; linarith
  have t3 : 0 < orient A0 (pA - ρ • g) B0 := by
    have : orient A0 (pA - ρ • g) B0 =
        orient A0 pA B0 + ρ * det2 g (pA - B0) + ρ * det2 g (A0 - pA) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]; linarith
  have t4 : 0 < orient (pA - ρ • g) B0 (pB + g) := by
    have : orient (pA - ρ • g) B0 (pB + g) =
        orient pA B0 pB + det2 g (pA - B0) + ρ * det2 g (pB - B0) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; linarith
  have t2 : 0 < orient (pB + g) A0 (pA - ρ • g) := by
    have : orient (pB + g) A0 (pA - ρ • g) =
        orient pB A0 pA + det2 g (A0 - pA) + ρ * det2 g (A0 - pB) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; linarith
  have z : ∀ p q : ℝ × ℝ, orient p q p = 0 ∧ orient p q q = 0 := by
    intro p q; constructor <;> (simp only [ex]; ring)
  have c : ∀ p q r : ℝ × ℝ, orient p q r = orient q r p := by
    intro p q r; simp only [ex]; ring
  -- the two far sides see `pB` and `pA`
  have B3 : 0 < orient A0 (pA - ρ • g) pB := by
    have : orient A0 (pA - ρ • g) pB = orient A0 pA pB + ρ * det2 g (A0 - pB) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have q : orient A0 pA pB = orient pB A0 pA := by simp only [ex]; ring
    rw [this, q]; linarith
  have B4 : 0 < orient (pA - ρ • g) B0 pB := by
    have : orient (pA - ρ • g) B0 pB = orient pA B0 pB + ρ * det2 g (pB - B0) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]; linarith
  have A3 : 0 < orient A0 (pA - ρ • g) pA := by
    have : orient A0 (pA - ρ • g) pA = ρ * det2 g (A0 - pA) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]; exact r4
  have A4 : 0 < orient (pA - ρ • g) B0 pA := by
    have : orient (pA - ρ • g) B0 pA = ρ * det2 g (pA - B0) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]; exact r3
  -- the two near sides see `pA` and `pB`
  have B1 : 0 < orient B0 (pB + g) pB := by
    have : orient B0 (pB + g) pB = det2 g (pB - B0) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact d1
  have B2 : 0 < orient (pB + g) A0 pB := by
    have : orient (pB + g) A0 pB = det2 g (A0 - pB) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; exact d2
  have A1 : 0 < orient B0 (pB + g) pA := by
    have : orient B0 (pB + g) pA = orient pA B0 pB + det2 g (pA - B0) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; linarith
  have A2 : 0 < orient (pB + g) A0 pA := by
    have : orient (pB + g) A0 pA = orient pB A0 pA + det2 g (A0 - pA) := by
      simp only [ex, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; linarith
  have e01 := z B0 (pB + g)
  have e12 := z (pB + g) A0
  have e23 := z A0 (pA - ρ • g)
  have e30 := z (pA - ρ • g) B0
  have u1 : 0 < orient B0 (pB + g) (pB - g) := by
    have : orient B0 (pB + g) (pB - g) = 2 * orient B0 (pB + g) pB := by
      simp only [ex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; linarith
  have u2 : 0 < orient (pB + g) A0 (pB - g) := by
    have : orient (pB + g) A0 (pB - g) = 2 * orient (pB + g) A0 pB := by
      simp only [ex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
    rw [this]; linarith
  have v3 : 0 < orient A0 (pA - ρ • g) (pA + ρ • g) := by
    have : orient A0 (pA - ρ • g) (pA + ρ • g) = 2 * orient A0 (pA - ρ • g) pA := by
      simp only [ex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; linarith
  have v4 : 0 < orient (pA - ρ • g) B0 (pA + ρ • g) := by
    have : orient (pA - ρ • g) B0 (pA + ρ • g) = 2 * orient (pA - ρ • g) B0 pA := by
      simp only [ex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]; ring
    rw [this]; linarith
  have t3' : 0 < orient A0 (pA - ρ • g) B0 := t3
  have t2' : 0 < orient A0 (pA - ρ • g) (pB + g) := lt_of_lt_of_eq t2 (c _ _ _)
  have t4' : 0 < orient (pA - ρ • g) B0 (pB + g) := t4
  have w3 : 0 < orient A0 (pA - ρ • g) (pB - g) :=
    pos_of_inQuad q1 q3 h1 t3'.le (z _ _).1.ge (by rw [(z _ _).1]; linarith) B3 A3
  have w4 : 0 < orient (pA - ρ • g) B0 (pB - g) := by
    have t30 : 0 < orient (pA - ρ • g) B0 A0 := by rw [c, c]; exact t3
    exact pos_of_inQuad q1 q3 h1 (z _ _).2.ge t30.le (by rw [(z _ _).2]; linarith) B4 A4
  have w1 : 0 < orient B0 (pB + g) (pA + ρ • g) :=
    pos_of_inQuad q1 q3 h2 (z _ _).1.ge t1.le (by rw [(z _ _).1]; linarith) B1 A1
  have w2 : 0 < orient (pB + g) A0 (pA + ρ • g) := by
    have t10 : 0 < orient (pB + g) A0 B0 := by rw [← c]; exact t1
    exact pos_of_inQuad q1 q3 h2 t10.le (z _ _).2.ge (by rw [(z _ _).2]; linarith) B2 A2
  exact ⟨⟨t1, t2, t3, t4⟩, ⟨u1, u2, w3, w4⟩, ⟨w1, w2, v3, v4⟩⟩

open Classical in
/-- **Lemma MN.** `B0, pB, A0, pA` strictly convex, turning left. Along `(1, -g/b)` the chord ends
`(-b, pB)`, `(a, pA)` fall inside that quadrilateral, `T` falls inside the outline
`B0, pB+g, A0, pA-(a/b)g`, the end `(b, pB)` is above `B0` and `A0`, and the end `(-a, pA)` is below
one of them. -/
theorem isLocallyRupert_mirror_hidden {T B0 pB A0 pA g : ℝ × ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (q1 : 0 < orient B0 pB A0) (q2 : 0 < orient pB A0 pA) (q3 : 0 < orient A0 pA B0)
    (q4 : 0 < orient pA B0 pB) (h1 : InQuad B0 pB A0 pA (pB - g))
    (h2 : InQuad B0 pB A0 pA (pA + (a / b) • g))
    (hT : LeftOfAll B0 (pB + g) A0 (pA - (a / b) • g) T)
    (z1 : (pB.1 - B0.1) * g.1 + (pB.2 - B0.2) * g.2 < b ^ 2)
    (z2 : (pB.1 - A0.1) * g.1 + (pB.2 - A0.2) * g.2 < b ^ 2)
    (z3 : (B0.1 - pA.1) * g.1 + (B0.2 - pA.2) * g.2 < a * b ∨
      (A0.1 - pA.1) * g.1 + (A0.2 - pA.2) * g.2 < a * b) :
    IsLocallyRupert ({pt 0 T, pt 0 B0, pt 0 A0, pt b pB, pt (-b) pB, pt (-a) pA, pt a pA} :
      Finset ℝ³) := by
  refine HasInwardMotion.isLocallyRupert ?_
  set ρ := a / b with hρdef
  have hρ : 0 < ρ := div_pos ha hb
  obtain ⟨⟨t1, t2, t3, t4⟩, hB, hA⟩ := outline hρ q1 q2 q3 q4 h1 h2
  let w : ℝ × ℝ := (-b⁻¹) • g
  -- the picture along `(1, w)`
  have view : ∀ x0 x1 x2 : ℝ, ∀ p0 p1 p2 : ℝ × ℝ,
      Minimality.det3 (pt x1 p1 - pt x0 p0) (pt x2 p2 - pt x0 p0) (pt 1 w) =
        orient (p0 - x0 • w) (p1 - x1 • w) (p2 - x2 • w) := by
    intro x0 x1 x2 p0 p1 p2
    rw [det3_pt]
    simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have m0 : ∀ p : ℝ × ℝ, p - (0 : ℝ) • w = p := by intro p; simp
  have move : ∀ (p : ℝ × ℝ) (x k : ℝ), x = -(k * b) → p - x • w = p - k • g := by
    intro p x k h
    have e : x • w = k • g := by
      simp only [w, smul_smul, h]
      rw [neg_mul_neg, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
    rw [e]
  have mb : pB - b • w = pB + g := by
    rw [move pB b (-1) (by ring), neg_one_smul, sub_neg_eq_add]
  have mb' : pB - (-b) • w = pB - g := by
    rw [move pB (-b) 1 (by ring), one_smul]
  have ma : pA - (-a) • w = pA - ρ • g := by
    rw [move pA (-a) ρ (by rw [hρdef, div_mul_cancel₀ _ hb.ne'])]
  have ma' : pA - a • w = pA + ρ • g := by
    rw [move pA a (-ρ) (by rw [hρdef, neg_mul, neg_neg, div_mul_cancel₀ _ hb.ne']), neg_smul, sub_neg_eq_add]
  have lex : ∀ x : ℝ, 0 < x → LexPos3 x (0 : ℝ) 0 := fun x h => Or.inl h
  -- depths along `(1, w)`, multiplied by `b`
  have dep : ∀ x0 x1 : ℝ, ∀ p0 p1 : ℝ × ℝ,
      (p1.1 - p0.1) * g.1 + (p1.2 - p0.2) * g.2 < (x1 - x0) * b →
      0 < ⟪pt x1 p1 - pt x0 p0, pt 1 w⟫ := by
    intro x0 x1 p0 p1 h
    have e : ⟪pt x1 p1 - pt x0 p0, pt 1 w⟫ =
        ((x1 - x0) * b - ((p1.1 - p0.1) * g.1 + (p1.2 - p0.2) * g.2)) / b := by
      rw [inner_pt]
      simp only [w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
    rw [e]; exact div_pos (by linarith) hb
  -- the outline: `B0, B1, A0, A1`
  let r : ZMod 4 → ℝ³ := ![pt 0 B0, pt b pB, pt 0 A0, pt (-a) pA]
  have e0 : ∀ u v : ℝ³, Minimality.det3 u v 0 = 0 := by
    intro u v; rw [Minimality.det3_expand]; simp
  refine hasInwardMotion_of_lexView _ (pt 1 w) 0 0 (pt_ne_zero w) (k := 4) (by norm_num) r
    ?_ ?_ ?_ ?_
  · intro i
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · intro i j hj hj'
    rw [e0]
    refine lex _ ?_
    have c : ∀ p q s : ℝ × ℝ, orient p q s = orient q s p := by
      intro p q s; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj') <;>
      refine lt_of_lt_of_eq ?_ (view _ _ _ _ _ _).symm <;> simp only [m0, mb, ma] <;>
      first | assumption | (rwa [c]) | (rwa [c, c])
  · intro y hy hne i
    rw [e0]
    refine lex _ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := hT
      fin_cases i <;> refine lt_of_lt_of_eq ?_ (view _ _ _ _ _ _).symm <;> simp only [m0, mb, ma]
      exacts [a1, a2, a3, a4]
    · exact absurd rfl (hne 0)
    · exact absurd rfl (hne 2)
    · exact absurd rfl (hne 1)
    · obtain ⟨a1, a2, a3, a4⟩ := hB
      fin_cases i <;> refine lt_of_lt_of_eq ?_ (view _ _ _ _ _ _).symm <;>
        simp only [m0, mb, ma, mb']
      exacts [a1, a2, a3, a4]
    · exact absurd rfl (hne 3)
    · obtain ⟨a1, a2, a3, a4⟩ := hA
      fin_cases i <;> refine lt_of_lt_of_eq ?_ (view _ _ _ _ _ _).symm <;>
        simp only [m0, mb, ma, ma']
      exacts [a1, a2, a3, a4]
  · have h10 : 0 < ⟪pt b pB - pt 0 B0, pt 1 w⟫ := dep _ _ _ _ (by linarith only [z1])
    have h12 : 0 < ⟪pt b pB - pt 0 A0, pt 1 w⟫ := dep _ _ _ _ (by linarith only [z2])
    refine ⟨1, fun i hi => ?_⟩
    fin_cases i
    · simp only [inner_zero_right]; exact Or.inr (lex _ h10)
    · exact absurd rfl hi
    · simp only [inner_zero_right]; exact Or.inl (lex _ h12)
    · simp only [inner_zero_right]
      rcases z3 with z3 | z3
      · have h : 0 < ⟪pt 0 B0 - pt (-a) pA, pt 1 w⟫ := dep _ _ _ _ (by linarith only [z3])
        exact Or.inr (lex _ h)
      · have h : 0 < ⟪pt 0 A0 - pt (-a) pA, pt 1 w⟫ := dep _ _ _ _ (by linarith only [z3])
        exact Or.inl (lex _ h)

/-- A point strictly inside the triangle `B0, pB+g, pB-g` is inside the outline. -/
theorem leftOfAll_of_triangle {B0 pB A0 pA g : ℝ × ℝ} {ρ l0 l1 l2 : ℝ} (hρ : 0 < ρ)
    (q1 : 0 < orient B0 pB A0) (q2 : 0 < orient pB A0 pA) (q3 : 0 < orient A0 pA B0)
    (q4 : 0 < orient pA B0 pB) (h1 : InQuad B0 pB A0 pA (pB - g))
    (h2 : InQuad B0 pB A0 pA (pA + ρ • g))
    (h0 : 0 < l0) (h1' : 0 < l1) (h2' : 0 < l2) (hs : l0 + l1 + l2 = 1) :
    LeftOfAll B0 (pB + g) A0 (pA - ρ • g) (l0 • B0 + l1 • (pB + g) + l2 • (pB - g)) := by
  obtain ⟨⟨t1, t2, t3, t4⟩, ⟨u1, u2, u3, u4⟩, -⟩ := outline hρ q1 q2 q3 q4 h1 h2
  have lin : ∀ e f x y z : ℝ × ℝ, orient e f (l0 • x + l1 • y + l2 • z) =
      l0 * orient e f x + l1 * orient e f y + l2 * orient e f z := by
    intro e f x y z
    have hl : l0 = 1 - l1 - l2 := by linarith
    simp only [hl, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have z : ∀ p q : ℝ × ℝ, orient p q p = 0 ∧ orient p q q = 0 := by
    intro p q; constructor <;> (simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring)
  have c : ∀ p q r : ℝ × ℝ, orient p q r = orient q r p := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have s3 : 0 < orient A0 (pA - ρ • g) (pB + g) := lt_of_lt_of_eq t2 (c _ _ _)
  have s4 : 0 < orient (pA - ρ • g) B0 (pB + g) := t4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lin]
  · rw [(z _ _).1, (z _ _).2]; linarith only [mul_pos h2' u1]
  · have t1' : 0 < orient (pB + g) A0 B0 := by rw [← c]; exact t1
    rw [(z _ _).1]; linarith only [mul_pos h2' u2, mul_pos h0 t1']
  · linarith only [mul_pos h2' u3, mul_pos h0 t3, mul_pos h1' s3]
  · rw [(z _ _).2]; linarith only [mul_pos h2' u4, mul_pos h1' s4]

/-- The hypotheses of Lemma MN are satisfiable, with `T` outside the quadrilateral `B0, pB, A0, pA`. -/
example : let B0 : ℝ × ℝ := (0, -1); let pB : ℝ × ℝ := (1, 0); let A0 : ℝ × ℝ := (0, 1)
    let pA : ℝ × ℝ := (-1, 0); let g : ℝ × ℝ := (1 / 10, 0); let T : ℝ × ℝ := (97 / 100, -1 / 10)
    (0 < orient B0 pB A0 ∧ 0 < orient pB A0 pA ∧ 0 < orient A0 pA B0 ∧ 0 < orient pA B0 pB) ∧
    InQuad B0 pB A0 pA (pB - g) ∧ InQuad B0 pB A0 pA (pA + ((1 : ℝ) / 1) • g) ∧
    LeftOfAll B0 (pB + g) A0 (pA - ((1 : ℝ) / 1) • g) T ∧ orient B0 pB T < 0 ∧
    (pB.1 - B0.1) * g.1 + (pB.2 - B0.2) * g.2 < 1 ^ 2 ∧
    (pB.1 - A0.1) * g.1 + (pB.2 - A0.2) * g.2 < 1 ^ 2 ∧
    (B0.1 - pA.1) * g.1 + (B0.2 - pA.2) * g.2 < 1 * 1 := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [orient, det2]

end MinimalityExtra.SliceMirror
