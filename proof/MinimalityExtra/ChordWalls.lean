module

public import MinimalityExtra.SliceMirrorType34

/-!
# Three points in a plane and two chords perpendicular to it: two metric walls

The solid is the hull of three points `T`, `S`, `R` of the plane `x = 0` and two chords perpendicular
to this plane, from `-b₁` to `b₂` over the point `B` and from `-a₁` to `a₂` over the point `A`. The
five plane points are a strictly convex pentagon `T, S, A, R, B`. Let `v = A - B`.

Look along `(1, -v/k)`. In this view the two chords are on one line, and the outer ends are the
lower end `L` over `B` and the upper end `H` over `A`. For `k` in a suitable interval the outline is
`T, S, H, R, L`, perhaps without `T` or without `S`, and it has one hill. Such a `k` exists if the
lengths of the chords do not differ much (`isLocallyRupert_of_chordWalls`).
-/

@[expose] public section

namespace MinimalityExtra.ChordWalls

open scoped RealInnerProductSpace
open Minimality hiding pt
open MinimalityExtra.LexView MinimalityExtra.SliceMirror Simplicial
  MinimalityExtra.ThreefoldNormalForm

/-! ## Outlines with four or five corners -/

/-- Seen along `u`, the points `p`, `q`, `r` turn left if this is positive. -/
noncomputable def turn (u p q r : ℝ³) : ℝ := Minimality.det3 (q - p) (r - p) u

theorem turn_cyc (u p q r : ℝ³) : turn u p q r = turn u q r p := by
  simp only [turn, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem turn_swap (u p q r : ℝ³) : turn u q p r = -turn u p q r := by
  simp only [turn, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem turn_left (u p q : ℝ³) : turn u p q p = 0 := by
  simp only [turn, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem turn_right (u p q : ℝ³) : turn u p q q = 0 := by
  simp only [turn, Minimality.det3_expand, PiLp.sub_apply]; ring

theorem turn_rot {u p q r : ℝ³} (h : 0 < turn u p q r) : 0 < turn u q r p := by rwa [← turn_cyc]

theorem turn_rot' {u p q r : ℝ³} (h : 0 < turn u p q r) : 0 < turn u r p q := by rwa [turn_cyc]

/-- The shadow of `y` along `u` is strictly between the shadows of `L` and `H`. -/
def Between (u L H y : ℝ³) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ p q, turn u p q y = (1 - τ) * turn u p q L + τ * turn u p q H

theorem Between.pos {u L H y p q : ℝ³} (h : Between u L H y) (hL : 0 ≤ turn u p q L)
    (hH : 0 ≤ turn u p q H) (hLH : 0 < turn u p q L + turn u p q H) : 0 < turn u p q y := by
  obtain ⟨τ, h0, h1, e⟩ := h
  rw [e]
  rcases hL.eq_or_lt with h | h
  · rw [← h, zero_add] at hLH
    have := mul_pos h0 hLH
    rw [← h]; linarith
  · have := mul_pos (sub_pos.2 h1) h
    have := mul_nonneg h0.le hH
    linarith

/-- A side that ends in `H`. -/
theorem Between.endH {u L H y p : ℝ³} (h : Between u L H y) (hp : 0 < turn u p H L) :
    0 < turn u p H y :=
  h.pos hp.le (turn_right _ _ _).ge (by rw [turn_right, add_zero]; exact hp)

/-- A side that starts in `H`. -/
theorem Between.startH {u L H y q : ℝ³} (h : Between u L H y) (hq : 0 < turn u H q L) :
    0 < turn u H q y :=
  h.pos hq.le (turn_left _ _ _).ge (by rw [turn_left, add_zero]; exact hq)

/-- A side that ends in `L`. -/
theorem Between.endL {u L H y p : ℝ³} (h : Between u L H y) (hp : 0 < turn u H p L) :
    0 < turn u p L y := by
  have e : 0 < turn u p L H := by rw [← turn_cyc]; exact hp
  exact h.pos (turn_right _ _ _).ge e.le (by rw [turn_right, zero_add]; exact e)

/-- A side that starts in `L`. -/
theorem Between.startL {u L H y q : ℝ³} (h : Between u L H y) (hq : 0 < turn u q H L) :
    0 < turn u L q y := by
  have e : 0 < turn u L q H := by rw [turn_cyc]; exact hq
  exact h.pos (turn_left _ _ _).ge e.le (by rw [turn_left, zero_add]; exact e)

/-- Strictly convex quadrilateral outline `P, H, R, L`, with the other points strictly inside.
Both `L` and `H` have a strictly comparable neighbor. Then there is one hill. -/
theorem hasInwardMotion_of_quadrilateral {V : Finset ℝ³} {u P H R L : ℝ³} (hu : u ≠ 0)
    (hV : P ∈ V ∧ H ∈ V ∧ R ∈ V ∧ L ∈ V)
    (h1 : 0 < turn u P H R) (h2 : 0 < turn u P H L) (h3 : 0 < turn u P R L) (h4 : 0 < turn u H R L)
    (hin : ∀ y ∈ V, y = P ∨ y = H ∨ y = R ∨ y = L ∨ Between u L H y ∨
      (0 < turn u P H y ∧ 0 < turn u H R y ∧ 0 < turn u R L y ∧ 0 < turn u L P y))
    (dL : ⟪P, u⟫ < ⟪L, u⟫ ∨ ⟪R, u⟫ < ⟪L, u⟫) (dH : ⟪H, u⟫ < ⟪P, u⟫ ∨ ⟪H, u⟫ < ⟪R, u⟫)
    (nP : ⟪L, u⟫ ≠ ⟪P, u⟫) (nR : ⟪L, u⟫ ≠ ⟪R, u⟫) : HasInwardMotion V := by
  let r : ZMod 4 → ℝ³ := ![P, H, R, L]
  have lt : ∀ {x y : ℝ³}, ⟪x, u⟫ < ⟪y, u⟫ →
      LexPos3 (⟪y - x, u⟫) (⟪y - x, (0 : ℝ³)⟫) (⟪y - x, (0 : ℝ³)⟫) := by
    intro x y h; left; rw [inner_sub_left]; linarith
  refine hasInwardMotion_of_lexView V u 0 0 hu (k := 4) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [hV.1, hV.2.1, hV.2.2.1, hV.2.2.2]
  · intro i j hj hj'
    left
    change 0 < turn u (r i) (r (i + 1)) (r j)
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    exacts [h1, h2, turn_rot h1, h4, turn_rot h3, turn_rot h4, turn_rot' h2, turn_rot' h3]
  · intro y hy hne i
    left
    change 0 < turn u (r i) (r (i + 1)) y
    rcases hin y hy with h | h | h | h | h | ⟨g1, g2, g3, g4⟩
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · exact absurd h (hne 2)
    · exact absurd h (hne 3)
    · fin_cases i
      · exact h.endH h2
      · exact h.startH h4
      · exact h.endL h4
      · exact h.startL h2
    · fin_cases i
      exacts [g1, g2, g3, g4]
  · rcases lt_or_gt_of_ne nP with p | p
    · have hr : ⟪R, u⟫ < ⟪L, u⟫ := dL.resolve_left (not_lt.2 p.le)
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · exact dH.imp lt lt
      · exact Or.inr (lt hr)
      · exact Or.inr (lt p)
    · rcases lt_or_gt_of_ne nR with q | q
      · refine ⟨2, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (lt p)
        · exact dH.imp lt lt
        · exact absurd rfl hi
        · exact Or.inl (lt q)
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (lt p)
        · exact dH.imp lt lt
        · exact Or.inr (lt q)
        · exact absurd rfl hi

/-- Strictly convex pentagon outline `T, S, H, R, L`, with the other points strictly inside. -/
theorem hasInwardMotion_of_pentagon {V : Finset ℝ³} {u T S H R L : ℝ³} (hu : u ≠ 0)
    (hV : T ∈ V ∧ S ∈ V ∧ H ∈ V ∧ R ∈ V ∧ L ∈ V) (hTS : T ≠ S)
    (h1 : 0 < turn u T S H) (h2 : 0 < turn u T S R) (h3 : 0 < turn u T S L) (h4 : 0 < turn u T H R)
    (h5 : 0 < turn u T H L) (h6 : 0 < turn u T R L) (h7 : 0 < turn u S H R) (h8 : 0 < turn u S H L)
    (h9 : 0 < turn u S R L) (h10 : 0 < turn u H R L)
    (hin : ∀ y ∈ V, y = T ∨ y = S ∨ y = H ∨ y = R ∨ y = L ∨ Between u L H y)
    (dL : ⟪T, u⟫ < ⟪L, u⟫ ∨ ⟪R, u⟫ < ⟪L, u⟫) (dH : ⟪H, u⟫ < ⟪S, u⟫ ∨ ⟪H, u⟫ < ⟪R, u⟫)
    (dS : ⟪T, u⟫ < ⟪L, u⟫ → ⟪S, u⟫ < ⟪T, u⟫ ∨ ⟪S, u⟫ < ⟪H, u⟫)
    (nT : ⟪L, u⟫ ≠ ⟪T, u⟫) (nR : ⟪L, u⟫ ≠ ⟪R, u⟫) : HasInwardMotion V := by
  let r : ZMod 5 → ℝ³ := ![T, S, H, R, L]
  have lt : ∀ {x y : ℝ³}, ⟪x, u⟫ < ⟪y, u⟫ →
      LexPos3 (⟪y - x, u⟫) (⟪y - x, T - S⟫) (⟪y - x, (0 : ℝ³)⟫) := by
    intro x y h; left; rw [inner_sub_left]; linarith
  refine hasInwardMotion_of_lexView V u (T - S) 0 hu (k := 5) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2]
  · intro i j hj hj'
    left
    change 0 < turn u (r i) (r (i + 1)) (r j)
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    exacts [h1, h2, h3, turn_rot h1, h7, h8, turn_rot h4, turn_rot h7, h10, turn_rot h6, turn_rot h9,
      turn_rot h10, turn_rot' h3, turn_rot' h5, turn_rot' h6]
  · intro y hy hne i
    left
    change 0 < turn u (r i) (r (i + 1)) y
    rcases hin y hy with h | h | h | h | h | h
    · exact absurd h (hne 0)
    · exact absurd h (hne 1)
    · exact absurd h (hne 2)
    · exact absurd h (hne 3)
    · exact absurd h (hne 4)
    · fin_cases i
      · exact h.pos h3.le h1.le (add_pos h3 h1)
      · exact h.endH h8
      · exact h.startH h10
      · exact h.endL h10
      · exact h.startL h5
  · rcases lt_or_gt_of_ne nT with p | p
    · have hr : ⟪R, u⟫ < ⟪L, u⟫ := dL.resolve_left (not_lt.2 p.le)
      rcases le_or_gt ⟪S, u⟫ ⟪T, u⟫ with q | q
      · refine ⟨0, fun i hi => ?_⟩
        fin_cases i
        · exact absurd rfl hi
        · left
          rcases q.lt_or_eq with q | q
          · exact lt q
          · refine Or.inr ⟨?_, Or.inl (real_inner_self_pos.2 (sub_ne_zero.2 hTS))⟩
            change ⟪T - S, u⟫ = 0
            rw [inner_sub_left, q, sub_self]
        · exact dH.imp lt lt
        · exact Or.inr (lt hr)
        · exact Or.inr (lt p)
      · refine ⟨1, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inr (lt q)
        · exact absurd rfl hi
        · exact dH.imp lt lt
        · exact Or.inr (lt hr)
        · exact Or.inr (lt p)
    · rcases lt_or_gt_of_ne nR with q | q
      · refine ⟨3, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (lt p)
        · exact (dS p).imp lt lt
        · exact dH.imp lt lt
        · exact absurd rfl hi
        · exact Or.inl (lt q)
      · refine ⟨4, fun i hi => ?_⟩
        fin_cases i
        · exact Or.inl (lt p)
        · exact (dS p).imp lt lt
        · exact dH.imp lt lt
        · exact Or.inr (lt q)
        · exact absurd rfl hi

/-! ## The view along the diagonal -/

/-- Inner product of the plane. -/
def dot (p q : ℝ × ℝ) : ℝ := p.1 * q.1 + p.2 * q.2

/-- The shadow of `pt x p` along `(1, -c v)` on the plane `x = 0`. -/
def sh (c : ℝ) (v : ℝ × ℝ) (x : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := p + (x * c) • v

theorem turn_pt (c x0 x1 x2 : ℝ) (v p0 p1 p2 : ℝ × ℝ) :
    turn (pt 1 (-c • v)) (pt x0 p0) (pt x1 p1) (pt x2 p2) =
      orient (sh c v x0 p0) (sh c v x1 p1) (sh c v x2 p2) := by
  rw [turn, det3_pt]
  simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem inner_pt_view (c x : ℝ) (v p : ℝ × ℝ) : ⟪pt x p, pt 1 (-c • v)⟫ = x - c * dot v p := by
  simp only [pt, dot, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The affine dependence of four points of the plane, for a linear function. -/
theorem dot_dependence (v p q r s : ℝ × ℝ) :
    orient q r s * dot v p - orient p r s * dot v q + orient p q s * dot v r -
      orient p q r * dot v s = 0 := by
  simp only [orient, det2, dot, Prod.fst_sub, Prod.snd_sub]; ring

/-- The affine dependence of four points of the plane, for the constant function. -/
theorem sum_dependence (p q r s : ℝ × ℝ) :
    orient q r s - orient p r s + orient p q s - orient p q r = 0 := by
  simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring

/-- A weighted mean of three numbers of which one is less than `m`, and none is greater. -/
theorem mean_lt {W w1 w2 w3 t s r l m : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hW : W = w1 + w2 + w3) (e : W * t = w1 * s + w2 * r + w3 * l) (hs : s ≤ m) (hr : r ≤ m)
    (hl : l < m) : t < m := by
  have h1 := mul_nonneg hw1.le (sub_nonneg.2 hs)
  have h2 := mul_nonneg hw2.le (sub_nonneg.2 hr)
  have h3 := mul_pos hw3 (sub_pos.2 hl)
  have hW0 : 0 < W := by rw [hW]; positivity
  have : 0 < W * (m - t) := by rw [mul_sub, e, hW]; linarith
  linarith [(mul_pos_iff_of_pos_left hW0).1 this]

/-- Two weighted means, the first of larger numbers. -/
theorem means_ne {w1 w2 w3 w4 t h s l : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hw4 : 0 < w4) (hW : w1 + w2 = w3 + w4) (e : w1 * t + w2 * h = w3 * s + w4 * l)
    (h1 : s ≤ t) (h2 : s ≤ h) (h3 : l < t) (h4 : l < h) : False := by
  have hx : ∃ x, x ≤ t ∧ x ≤ h ∧ s ≤ x ∧ l < x :=
    ⟨min t h, min_le_left _ _, min_le_right _ _, le_min h1 h2, lt_min h3 h4⟩
  obtain ⟨x, x1, x2, x3, x4⟩ := hx
  have g1 := mul_nonneg hw1.le (sub_nonneg.2 x1)
  have g2 := mul_nonneg hw2.le (sub_nonneg.2 x2)
  have g3 := mul_nonneg hw3.le (sub_nonneg.2 x3)
  have g4 := mul_pos hw4 (sub_pos.2 x4)
  have : (w1 + w2) * x = (w3 + w4) * x := by rw [hW]
  linarith only [e, g1, g2, g3, g4, this]

/-- What we need of the picture along the diagonal `BA` of a pentagon. The point `H` is on the line
`BA` beyond `A`, and `L` is on this line beyond `B`. -/
structure Picture (T S H R L : ℝ × ℝ) : Prop where
  h1 : 0 < orient T S R
  h2 : 0 < orient T H R
  h3 : 0 < orient T H L
  h4 : 0 < orient T R L
  h5 : 0 < orient S H R
  h6 : 0 < orient S H L
  h7 : 0 < orient S R L
  h8 : 0 < orient H R L
  h9 : 0 < orient T S L ∨ 0 < orient T S H

theorem picture {T S A R B : ℝ × ℝ} (hP : Pentagon T S A R B) {c x y : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hy : 0 < y) : Picture T S (sh c (A - B) y A) R (sh c (A - B) (-x) B) := by
  obtain ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩ := hP
  refine ⟨h013, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : orient T (sh c (A - B) y A) R =
        orient T A R + y * c * (orient T A R + orient T R B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient T (sh c (A - B) y A) (sh c (A - B) (-x) B) =
        (1 + x * c + y * c) * orient T A B := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient T R (sh c (A - B) (-x) B) =
        orient T R B + x * c * (orient T A R + orient T R B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient S (sh c (A - B) y A) R =
        orient S A R + y * c * (orient S A R + orient S R B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient S (sh c (A - B) y A) (sh c (A - B) (-x) B) =
        (1 + x * c + y * c) * orient S A B := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient S R (sh c (A - B) (-x) B) =
        orient S R B + x * c * (orient S A R + orient S R B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient (sh c (A - B) y A) R (sh c (A - B) (-x) B) =
        (1 + x * c + y * c) * orient A R B := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e]; positivity
  · have e : orient T S (sh c (A - B) (-x) B) =
        orient T S B - x * c * (orient T S A - orient T S B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have e' : orient T S (sh c (A - B) y A) =
        orient T S A + y * c * (orient T S A - orient T S B) := by
      simp only [sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e, e']
    rcases le_total (orient T S A) (orient T S B) with h | h
    · left
      have := mul_nonneg (mul_pos hx hc).le (sub_nonneg.2 h)
      linarith
    · right
      have := mul_nonneg (mul_pos hy hc).le (sub_nonneg.2 h)
      linarith

/-- An inner chord end is between the two outer ones. -/
theorem between_pt {c x y z q : ℝ} {v B : ℝ × ℝ} (h1 : -x * c < z * c + q)
    (h2 : z * c + q < 1 + y * c) :
    Between (pt 1 (-c • v)) (pt (-x) B) (pt y (B + v)) (pt z (B + q • v)) := by
  have hW : 0 < 1 + y * c + x * c := by linarith
  refine ⟨(z * c + q + x * c) / (1 + y * c + x * c), div_pos (by linarith) hW,
    (div_lt_one hW).2 (by linarith), fun P Q => ?_⟩
  have e : 1 - (z * c + q + x * c) / (1 + y * c + x * c) =
      (1 + y * c - z * c - q) / (1 + y * c + x * c) := by
    rw [eq_div_iff hW.ne', sub_mul, div_mul_cancel₀ _ hW.ne']; ring
  rw [e, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hW.ne']
  simp only [turn, Minimality.det3_expand, PiLp.sub_apply, pt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-! ## The two walls -/

open Classical in
/-- The solid: three points of the plane `x = 0`, the chord `[-b₁, b₂]` over `B` and the chord
`[-a₁, a₂]` over `A`. -/
noncomputable def chordSolid (T S R B A : ℝ × ℝ) (b₁ b₂ a₁ a₂ : ℝ) : Finset ℝ³ :=
  {pt 0 T, pt 0 S, pt 0 R, pt (-b₁) B, pt b₂ B, pt (-a₁) A, pt a₂ A}

/-- The view with a given `k`. The last five hypotheses exclude finitely many `k`. -/
theorem isLocallyRupert_of_view {T S A R B : ℝ × ℝ} {b₁ b₂ a₁ a₂ k : ℝ} (hP : Pentagon T S A R B)
    (hb : 0 < b₁) (ha : 0 < a₂) (hb' : -b₁ < b₂) (ha' : -a₂ < a₁) (hk : 0 < k)
    (hk1 : b₂ - a₂ < k) (hk2 : a₁ - b₁ < k)
    (hL : b₁ * k < dot (A - B) (T - B) ∨ b₁ * k < dot (A - B) (R - B))
    (hH : dot (A - B) (S - B) < dot (A - B) (A - B) - a₂ * k ∨
      dot (A - B) (R - B) < dot (A - B) (A - B) - a₂ * k)
    (n1 : b₁ * k ≠ dot (A - B) (T - B)) (n2 : b₁ * k ≠ dot (A - B) (S - B))
    (n3 : b₁ * k ≠ dot (A - B) (R - B))
    (n4 : k * orient T S B ≠ b₁ * (orient T S A - orient T S B))
    (n5 : k * orient T S A ≠ -(a₂ * (orient T S A - orient T S B))) :
    IsLocallyRupert (chordSolid T S R B A b₁ b₂ a₁ a₂) := by
  classical
  refine HasInwardMotion.isLocallyRupert ?_
  set v := A - B with hv
  set c := k⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hk
  have hck : k * c = 1 := mul_inv_cancel₀ hk.ne'
  have pic := picture hP hc hb ha
  rw [← hv] at pic
  set H := sh c v a₂ A with hHdef
  set L := sh c v (-b₁) B with hLdef
  have s0 : ∀ p : ℝ × ℝ, sh c v 0 p = p := by intro p; simp [sh]
  have hD : 0 ≤ dot v v := by simp only [dot]; linarith only [mul_self_nonneg v.1, mul_self_nonneg v.2]
  have dsub : ∀ p q : ℝ × ℝ, dot v (p - q) = dot v p - dot v q := by
    intro p q; simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring
  have dA : dot v A = dot v B + dot v v := by
    have : dot v v = dot v (A - B) := by rw [← hv]
    rw [this, dsub]; ring
  have dHv : dot v H = dot v A + a₂ * c * dot v v := by
    simp only [hHdef, sh, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  have dLv : dot v L = dot v B - b₁ * c * dot v v := by
    simp only [hLdef, sh, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  rw [dsub T, dsub R] at hL
  rw [dsub S, dsub R] at hH
  rw [dsub] at n1 n2 n3
  -- multiply by `c`
  have cb : ∀ {p : ℝ × ℝ}, b₁ * k < dot v p - dot v B → b₁ + c * dot v B < c * dot v p := by
    intro p h
    have := mul_lt_mul_of_pos_left h hc
    have e : c * (b₁ * k) = b₁ := by linear_combination b₁ * hck
    rw [e] at this; linarith
  have ca : ∀ {p : ℝ × ℝ}, dot v p - dot v B < dot v v - a₂ * k →
      c * dot v p < c * dot v A - a₂ := by
    intro p h
    have := mul_lt_mul_of_pos_left h hc
    have e : c * (dot v v - a₂ * k) = c * dot v v - a₂ := by linear_combination -a₂ * hck
    rw [e] at this; rw [dA]; linarith
  have cn : ∀ {p : ℝ × ℝ}, b₁ * k ≠ dot v p - dot v B → -b₁ - c * dot v B ≠ 0 - c * dot v p := by
    intro p h h'
    apply h
    have : c * dot v p = b₁ + c * dot v B := by linarith
    linear_combination -k * this + (dot v p - dot v B) * hck
  replace hL := hL.imp cb cb
  replace hH := hH.imp ca ca
  replace n1 := cn n1
  replace n2 := cn n2
  replace n3 := cn n3
  have l0 : c * dot v L < b₁ + c * dot v B := by
    rw [dLv]
    have : 0 ≤ c * (b₁ * c * dot v v) := by positivity
    linarith
  have h0 : c * dot v A - a₂ < c * dot v H := by
    rw [dHv]
    have : 0 ≤ c * (a₂ * c * dot v v) := by positivity
    linarith
  have lh : c * dot v L < c * dot v H := by
    refine mul_lt_mul_of_pos_left ?_ hc
    have hv0 : 0 < dot v v := by
      rcases hD.eq_or_lt with h | h
      · exfalso
        have e1 : v.1 = 0 := by simp only [dot] at h; nlinarith only [h, mul_self_nonneg v.2]
        have e2 : v.2 = 0 := by simp only [dot] at h; nlinarith only [h, mul_self_nonneg v.1]
        have : orient T A B = 0 := by
          have a1 : A.1 = B.1 := by simpa [hv, sub_eq_zero] using e1
          have a2 : A.2 = B.2 := by simpa [hv, sub_eq_zero] using e2
          simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, a1, a2]; ring
        exact hP.h024.ne' this
      · exact h
    rw [dLv, dHv, dA]
    have : 0 < b₁ * c * dot v v := by positivity
    have : 0 < a₂ * c * dot v v := by positivity
    linarith
  have eL : orient T S L = orient T S B - b₁ * c * (orient T S A - orient T S B) := by
    simp only [hLdef, hv, sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have eH : orient T S H = orient T S A + a₂ * c * (orient T S A - orient T S B) := by
    simp only [hHdef, hv, sh, orient, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have nL : orient T S L ≠ 0 := by
    intro h; rw [eL] at h; apply n4
    linear_combination k * h + b₁ * (orient T S A - orient T S B) * hck
  have nH : orient T S H ≠ 0 := by
    intro h; rw [eH] at h; apply n5
    linear_combination k * h - a₂ * (orient T S A - orient T S B) * hck
  -- the solid
  have hu : pt 1 (-c • v) ≠ 0 := pt_ne_zero _
  have mem : ∀ y ∈ chordSolid T S R B A b₁ b₂ a₁ a₂, y = pt 0 T ∨ y = pt 0 S ∨ y = pt a₂ A ∨
      y = pt 0 R ∨ y = pt (-b₁) B ∨ Between (pt 1 (-c • v)) (pt (-b₁) B) (pt a₂ A) y := by
    have eA : A = B + v := by rw [hv]; abel
    have b1 : Between (pt 1 (-c • v)) (pt (-b₁) B) (pt a₂ A) (pt b₂ B) := by
      have := between_pt (c := c) (x := b₁) (y := a₂) (z := b₂) (q := 0) (v := v) (B := B)
        (by nlinarith only [hb', hc]) (by nlinarith only [hb, ha, hb', hk, hk1, hck])
      rwa [zero_smul, add_zero, ← eA] at this
    have b2 : Between (pt 1 (-c • v)) (pt (-b₁) B) (pt a₂ A) (pt (-a₁) A) := by
      have := between_pt (c := c) (x := b₁) (y := a₂) (z := -a₁) (q := 1) (v := v) (B := B)
        (by nlinarith only [hb, ha, ha', hk, hk2, hck]) (by nlinarith only [ha', hc])
      rwa [one_smul, ← eA] at this
    intro y hy
    simp only [chordSolid, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b1))))
    · rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b2))))
    · exact Or.inr (Or.inr (Or.inl h))
  have mT : pt 0 T ∈ chordSolid T S R B A b₁ b₂ a₁ a₂ := by simp [chordSolid]
  have mS : pt 0 S ∈ chordSolid T S R B A b₁ b₂ a₁ a₂ := by simp [chordSolid]
  have mR : pt 0 R ∈ chordSolid T S R B A b₁ b₂ a₁ a₂ := by simp [chordSolid]
  have mL : pt (-b₁) B ∈ chordSolid T S R B A b₁ b₂ a₁ a₂ := by simp [chordSolid]
  have mH : pt a₂ A ∈ chordSolid T S R B A b₁ b₂ a₁ a₂ := by simp [chordSolid]
  have cyc : ∀ p q r : ℝ × ℝ, orient p q r = orient q r p := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  have swp : ∀ p q r : ℝ × ℝ, orient p r q = -orient p q r := by
    intro p q r; simp only [orient, det2, Prod.fst_sub, Prod.snd_sub]; ring
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := pic
  have tn : ∀ {x0 x1 x2 : ℝ} {q0 q1 q2 : ℝ × ℝ},
      0 < orient (sh c v x0 q0) (sh c v x1 q1) (sh c v x2 q2) →
      0 < turn (pt 1 (-c • v)) (pt x0 q0) (pt x1 q1) (pt x2 q2) := by
    intro x0 x1 x2 q0 q1 q2 h; rwa [turn_pt]
  rcases lt_or_gt_of_ne nL with fL | fL
  · -- `T` is hidden
    have fH : 0 < orient T S H := p9.resolve_left (not_lt.2 fL.le)
    refine hasInwardMotion_of_quadrilateral (P := pt 0 S) (H := pt a₂ A) (R := pt 0 R) (L := pt (-b₁) B) hu
      ⟨mS, mH, mR, mL⟩ (tn (by simpa only [s0] using p5)) (tn (by simpa only [s0] using p6))
      (tn (by simpa only [s0] using p7)) (tn (by simpa only [s0] using p8)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rcases mem y hy with h | h | h | h | h | h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        rw [h]
        refine ⟨tn ?_, tn ?_, tn ?_, tn ?_⟩ <;> simp only [s0]
        · rw [← cyc]; exact fH
        · rw [← cyc]; exact p2
        · rw [← cyc]; exact p4
        · rw [cyc, cyc, swp]; exact neg_pos.2 fL
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · simp only [inner_pt_view]
      by_contra hcon
      push Not at hcon
      obtain ⟨g1, g2⟩ := hcon
      have := mean_lt (W := orient S R L) (t := c * dot v T) (s := c * dot v S) (r := c * dot v R)
        (l := c * dot v L) (m := b₁ + c * dot v B) p4 (neg_pos.2 fL) p1
        (by linear_combination sum_dependence T S R L)
        (by linear_combination c * dot_dependence v T S R L) (by linarith) (by linarith) l0
      rcases hL with h | h <;> linarith
    · simp only [inner_pt_view]
      exact hH.imp (fun h => by linarith) (fun h => by linarith)
    · simpa only [inner_pt_view] using n2
    · simpa only [inner_pt_view] using n3
  rcases lt_or_gt_of_ne nH with fH | fH
  · -- `S` is hidden
    refine hasInwardMotion_of_quadrilateral (P := pt 0 T) (H := pt a₂ A) (R := pt 0 R) (L := pt (-b₁) B) hu
      ⟨mT, mH, mR, mL⟩ (tn (by simpa only [s0] using p2)) (tn (by simpa only [s0] using p3))
      (tn (by simpa only [s0] using p4)) (tn (by simpa only [s0] using p8)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      rcases mem y hy with h | h | h | h | h | h
      · exact Or.inl h
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        rw [h]
        refine ⟨tn ?_, tn ?_, tn ?_, tn ?_⟩ <;> simp only [s0]
        · rw [swp]; exact neg_pos.2 fH
        · rw [← cyc]; exact p5
        · rw [← cyc]; exact p7
        · rw [cyc]; exact fL
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · simp only [inner_pt_view]
      exact hL.imp (fun h => by linarith) (fun h => by linarith)
    · simp only [inner_pt_view]
      by_contra hcon
      push Not at hcon
      obtain ⟨g1, g2⟩ := hcon
      have := mean_lt (W := orient T H R) (t := -(c * dot v S)) (s := -(c * dot v T))
        (r := -(c * dot v R)) (l := -(c * dot v H)) (m := -(c * dot v A - a₂)) p5 (neg_pos.2 fH) p1
        (by linear_combination -sum_dependence T S H R)
        (by linear_combination c * dot_dependence v T S H R) (by linarith) (by linarith)
        (by linarith)
      rcases hH with h | h <;> linarith
    · simpa only [inner_pt_view] using n1
    · simpa only [inner_pt_view] using n3
  · -- all five
    have hTS : pt 0 T ≠ pt 0 S := by
      intro h
      have e1 : T.1 = S.1 := by simpa [pt] using congrArg (fun v : ℝ³ => v 1) h
      have e2 : T.2 = S.2 := by simpa [pt] using congrArg (fun v : ℝ³ => v 2) h
      refine p1.ne' ?_
      simp only [orient, det2, Prod.fst_sub, Prod.snd_sub, e1, e2]; ring
    refine hasInwardMotion_of_pentagon (T := pt 0 T) (S := pt 0 S) (H := pt a₂ A) (R := pt 0 R)
      (L := pt (-b₁) B) hu ⟨mT, mS, mH, mR, mL⟩ hTS (tn (by simpa only [s0] using fH))
      (tn (by simpa only [s0] using p1)) (tn (by simpa only [s0] using fL))
      (tn (by simpa only [s0] using p2)) (tn (by simpa only [s0] using p3))
      (tn (by simpa only [s0] using p4)) (tn (by simpa only [s0] using p5))
      (tn (by simpa only [s0] using p6)) (tn (by simpa only [s0] using p7))
      (tn (by simpa only [s0] using p8)) mem ?_ ?_ ?_ ?_ ?_
    · simp only [inner_pt_view]
      exact hL.imp (fun h => by linarith) (fun h => by linarith)
    · simp only [inner_pt_view]
      exact hH.imp (fun h => by linarith) (fun h => by linarith)
    · simp only [inner_pt_view]
      intro g
      by_contra hcon
      push Not at hcon
      obtain ⟨g1, g2⟩ := hcon
      exact means_ne (t := c * dot v T) (h := c * dot v H) (s := c * dot v S) (l := c * dot v L)
        p6 fL p3 fH (by linear_combination sum_dependence T S H L)
        (by linear_combination c * dot_dependence v T S H L) (by linarith) (by linarith)
        (by linarith) lh
    · simpa only [inner_pt_view] using n1
    · simpa only [inner_pt_view] using n3

/-- **The two walls, in coordinates.** `T, S, A, R, B` is a strictly convex pentagon in the plane
`x = 0`, and `v = A - B`. If `d ≥ 0` is at least `b₂ - a₂` and `a₁ - b₁`, one of `T`, `R` is farther
than `b₁ d` from `B` in the sense of `⟪v, · - B⟫`, and one of `S`, `R` is less than `|v|² - a₂ d`,
then the solid is locally Rupert. -/
theorem isLocallyRupert_of_chordWalls {T S A R B : ℝ × ℝ} {b₁ b₂ a₁ a₂ d : ℝ}
    (hP : Pentagon T S A R B) (hb : 0 < b₁) (ha : 0 < a₂) (hb' : -b₁ < b₂) (ha' : -a₂ < a₁)
    (hd : 0 ≤ d) (hd1 : b₂ - a₂ ≤ d) (hd2 : a₁ - b₁ ≤ d)
    (hL : b₁ * d < dot (A - B) (T - B) ∨ b₁ * d < dot (A - B) (R - B))
    (hH : dot (A - B) (S - B) < dot (A - B) (A - B) - a₂ * d ∨
      dot (A - B) (R - B) < dot (A - B) (A - B) - a₂ * d) :
    IsLocallyRupert (chordSolid T S R B A b₁ b₂ a₁ a₂) := by
  classical
  obtain ⟨m, hm, hmk⟩ : ∃ m, d < m ∧ ∀ k, k < m →
      b₁ * k < dot (A - B) (T - B) ∨ b₁ * k < dot (A - B) (R - B) := by
    rcases hL with h | h
    · exact ⟨_, (lt_div_iff₀' hb).2 h, fun k hk => Or.inl ((lt_div_iff₀' hb).1 hk)⟩
    · exact ⟨_, (lt_div_iff₀' hb).2 h, fun k hk => Or.inr ((lt_div_iff₀' hb).1 hk)⟩
  obtain ⟨m', hm', hmk'⟩ : ∃ m, d < m ∧ ∀ k, k < m →
      dot (A - B) (S - B) < dot (A - B) (A - B) - a₂ * k ∨
      dot (A - B) (R - B) < dot (A - B) (A - B) - a₂ * k := by
    rcases hH with h | h
    · exact ⟨_, (lt_div_iff₀' ha).2 (lt_sub_comm.1 h),
        fun k hk => Or.inl (lt_sub_comm.1 ((lt_div_iff₀' ha).1 hk))⟩
    · exact ⟨_, (lt_div_iff₀' ha).2 (lt_sub_comm.1 h),
        fun k hk => Or.inr (lt_sub_comm.1 ((lt_div_iff₀' ha).1 hk))⟩
  have fA := hP.h012
  have fB := hP.h014
  obtain ⟨k, hk, hkF⟩ := (Set.Ioo_infinite (lt_min hm hm')).exists_notMem_finset
    {dot (A - B) (T - B) / b₁, dot (A - B) (S - B) / b₁, dot (A - B) (R - B) / b₁,
      b₁ * (orient T S A - orient T S B) / orient T S B,
      -(a₂ * (orient T S A - orient T S B)) / orient T S A}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkF
  obtain ⟨f1, f2, f3, f4, f5⟩ := hkF
  have h1 := hk.1
  exact isLocallyRupert_of_view hP hb ha hb' ha' (hd.trans_lt h1) (hd1.trans_lt h1)
    (hd2.trans_lt h1) (hmk k (hk.2.trans_le (min_le_left _ _)))
    (hmk' k (hk.2.trans_le (min_le_right _ _)))
    (fun h => f1 ((eq_div_iff hb.ne').2 (by linarith)))
    (fun h => f2 ((eq_div_iff hb.ne').2 (by linarith)))
    (fun h => f3 ((eq_div_iff hb.ne').2 (by linarith)))
    (fun h => f4 ((eq_div_iff fB.ne').2 h)) (fun h => f5 ((eq_div_iff fA.ne').2 h))

/-- The hypotheses of the theorem are satisfiable, with `d > 0`. -/
example : Pentagon (-1, -2) (1, -2) (2, 0) (0, 2) (-2, 0) ∧
    (1 : ℝ) * 1 < dot ((2, 0) - (-2, 0)) ((-1, -2) - (-2, 0)) ∧
    dot ((2, 0) - (-2, 0)) ((1, -2) - (-2, 0)) < dot ((2, 0) - (-2, 0)) ((2, 0) - (-2, 0)) - 2 * 1 ∧
    (1 : ℝ) - 2 ≤ 1 ∧ (2 : ℝ) - 1 ≤ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num [orient, det2]
  all_goals norm_num [dot]

end MinimalityExtra.ChordWalls
