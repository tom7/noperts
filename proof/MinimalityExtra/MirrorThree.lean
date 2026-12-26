module

public import MinimalityExtra.LexView

/-!
# Solids with a mirror: the views

Points `a`, `b`, `c` in the mirror plane and two mirror pairs, over the points `q` and `p` of that
plane. The shadow along the normal is the quadrilateral `q a b c`, with `p` inside. If its angle at
`a` or `c` is acute, a view close to the normal has one hill. Otherwise one of four views inside the
mirror plane does: perpendicular to `ab` or `bc`, or along one of them.
-/

@[expose] public section

namespace MinimalityExtra.MirrorThree

open scoped RealInnerProductSpace Topology
open Filter MinimalityExtra.LexView

/-- The point with the given coordinates. The mirror is the plane where the first one is `0`. -/
noncomputable abbrev P (a b c : ℝ) : ℝ³ := !₂[a, b, c]

theorem det3_P (a b c a' b' c' d e f g h i : ℝ) :
    Minimality.det3 (P a b c - P a' b' c') (P d e f - P a' b' c') (P g h i) =
      ((b - b') * (f - c') - (c - c') * (e - b')) * g +
      ((c - c') * (d - a') - (a - a') * (f - c')) * h +
      ((a - a') * (e - b') - (b - b') * (d - a')) * i := by
  simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem inner_P (a b c a' b' c' d e f : ℝ) :
    ⟪P a b c - P a' b' c', P d e f⟫ = (a - a') * d + (b - b') * e + (c - c') * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- In the view `(u, v, w)`, taken lexicographically, `m` is to the left of the line from `a` to
`b`. -/
def Left (u v w a b m : ℝ³) : Prop :=
  LexPos3 (Minimality.det3 (b - a) (m - a) u) (Minimality.det3 (b - a) (m - a) v)
    (Minimality.det3 (b - a) (m - a) w)

/-- In the view `(u, v, w)`, taken lexicographically, `b` is higher than `a`. -/
def Up (u v w a b : ℝ³) : Prop := LexPos3 ⟪b - a, u⟫ ⟪b - a, v⟫ ⟪b - a, w⟫

theorem hasInwardMotion_tri {V : Finset ℝ³} {u v w a b c : ℝ³} (hu : u ≠ 0) (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (h : Left u v w a b c ∧ Left u v w b c a ∧ Left u v w c a b)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c →
      Left u v w a b y ∧ Left u v w b c y ∧ Left u v w c a y)
    (h1 : Up u v w b a) (h2 : Up u v w c a ∨ Up u v w c b) : Minimality.HasInwardMotion V := by
  obtain ⟨e1, e2, e3⟩ := h
  refine hasInwardMotion_of_lexView V u v w hu (k := 3) (by norm_num)
    (![a, b, c] : Fin 3 → ℝ³) ?_ ?_ ?_ ⟨(0 : Fin 3), ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hj | exact absurd rfl hj' | exact e1 | exact e2 | exact e3
  · intro y hy hn i
    obtain ⟨r1, r2, r3⟩ := hr y hy (hn (0 : Fin 3)) (hn (1 : Fin 3)) (hn (2 : Fin 3))
    fin_cases i
    exacts [r1, r2, r3]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl h1
    · exact h2.symm

theorem hasInwardMotion_quad {V : Finset ℝ³} {u v w a b c d : ℝ³} (hu : u ≠ 0) (ha : a ∈ V) (hb : b ∈ V)
    (hc : c ∈ V) (hd : d ∈ V) (h1 : Left u v w a b c ∧ Left u v w a b d)
    (h2 : Left u v w b c d ∧ Left u v w b c a) (h3 : Left u v w c d a ∧ Left u v w c d b)
    (h4 : Left u v w d a b ∧ Left u v w d a c)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c → y ≠ d →
      Left u v w a b y ∧ Left u v w b c y ∧ Left u v w c d y ∧ Left u v w d a y)
    (k1 : Up u v w b a) (k2 : Up u v w c b) (k3 : Up u v w d a) : Minimality.HasInwardMotion V := by
  obtain ⟨e1, e2⟩ := h1
  obtain ⟨e3, e4⟩ := h2
  obtain ⟨e5, e6⟩ := h3
  obtain ⟨e7, e8⟩ := h4
  refine hasInwardMotion_of_lexView V u v w hu (k := 4) (by norm_num)
    (![a, b, c, d] : Fin 4 → ℝ³) ?_ ?_ ?_ ⟨(0 : Fin 4), ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hj | exact absurd rfl hj' | exact e1 | exact e2 | exact e3 | exact e4
        | exact e5 | exact e6 | exact e7 | exact e8
  · intro y hy hn i
    obtain ⟨r1, r2, r3, r4⟩ :=
      hr y hy (hn (0 : Fin 4)) (hn (1 : Fin 4)) (hn (2 : Fin 4)) (hn (3 : Fin 4))
    fin_cases i
    exacts [r1, r2, r3, r4]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl k1
    · exact Or.inl k2
    · exact Or.inr k3

theorem hasInwardMotion_pent {V : Finset ℝ³} {u v w a b c d e : ℝ³} (hu : u ≠ 0) (ha : a ∈ V)
    (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (h1 : Left u v w a b c ∧ Left u v w a b d ∧ Left u v w a b e)
    (h2 : Left u v w b c d ∧ Left u v w b c e ∧ Left u v w b c a)
    (h3 : Left u v w c d e ∧ Left u v w c d a ∧ Left u v w c d b)
    (h4 : Left u v w d e a ∧ Left u v w d e b ∧ Left u v w d e c)
    (h5 : Left u v w e a b ∧ Left u v w e a c ∧ Left u v w e a d)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ e →
      Left u v w a b y ∧ Left u v w b c y ∧ Left u v w c d y ∧ Left u v w d e y ∧
        Left u v w e a y)
    (k1 : Up u v w b a) (k2 : Up u v w c b) (k3 : Up u v w d e) (k4 : Up u v w e a) :
    Minimality.HasInwardMotion V := by
  obtain ⟨e1, e2, e3⟩ := h1
  obtain ⟨f1, f2, f3⟩ := h2
  obtain ⟨g1, g2, g3⟩ := h3
  obtain ⟨i1, i2, i3⟩ := h4
  obtain ⟨j1, j2, j3⟩ := h5
  refine hasInwardMotion_of_lexView V u v w hu (k := 5) (by norm_num)
    (![a, b, c, d, e] : Fin 5 → ℝ³) ?_ ?_ ?_ ⟨(0 : Fin 5), ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hj | exact absurd rfl hj' | exact e1 | exact e2 | exact e3 | exact f1
        | exact f2 | exact f3 | exact g1 | exact g2 | exact g3 | exact i1 | exact i2 | exact i3
        | exact j1 | exact j2 | exact j3
  · intro y hy hn i
    obtain ⟨r1, r2, r3, r4, r5⟩ := hr y hy (hn (0 : Fin 5)) (hn (1 : Fin 5)) (hn (2 : Fin 5))
      (hn (3 : Fin 5)) (hn (4 : Fin 5))
    fin_cases i
    exacts [r1, r2, r3, r4, r5]
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · exact Or.inl k1
    · exact Or.inl k2
    · exact Or.inr k3
    · exact Or.inr k4

/-- Twice the signed area of a triangle in the mirror plane. -/
def ar (a1 a2 b1 b2 c1 c2 : ℝ) : ℝ := (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)

/-- The normal form. The solid is `a, b, c` in the mirror plane and the pairs `(±X, q)`, `(±Y, p)`.
In the mirror plane, `q, a, b, c` is a convex quadrilateral in this order, counterclockwise if
`ε = 1` (`q` may lie on the segment `ca`), and `p` is strictly inside. -/
structure Conf (V : Finset ℝ³) (ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y : ℝ) : Prop where
  hε : ε = 1 ∨ ε = -1
  hX : 0 < X
  hY : 0 < Y
  ma : P 0 a1 a2 ∈ V
  mb : P 0 b1 b2 ∈ V
  mc : P 0 c1 c2 ∈ V
  mq : P X q1 q2 ∈ V
  mq' : P (-X) q1 q2 ∈ V
  mp : P Y p1 p2 ∈ V
  mp' : P (-Y) p1 p2 ∈ V
  cover : ∀ y ∈ V, y = P 0 a1 a2 ∨ y = P 0 b1 b2 ∨ y = P 0 c1 c2 ∨ y = P X q1 q2 ∨
    y = P (-X) q1 q2 ∨ y = P Y p1 p2 ∨ y = P (-Y) p1 p2
  abc : 0 < ε * ar a1 a2 b1 b2 c1 c2
  cqa : 0 ≤ ε * ar c1 c2 q1 q2 a1 a2
  qab : 0 < ε * ar q1 q2 a1 a2 b1 b2
  bcq : 0 < ε * ar b1 b2 c1 c2 q1 q2
  qap : 0 < ε * ar q1 q2 a1 a2 p1 p2
  abp : 0 < ε * ar a1 a2 b1 b2 p1 p2
  bcp : 0 < ε * ar b1 b2 c1 c2 p1 p2
  cqp : 0 < ε * ar c1 c2 q1 q2 p1 p2
  hz : ¬ (X * (b1 - p1) - Y * (b1 - q1) = 0 ∧ X * (b2 - p2) - Y * (b2 - q2) = 0)

variable {V : Finset ℝ³} {ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y : ℝ}

theorem Conf.swap (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y) :
    Conf V (-ε) c1 c2 b1 b2 a1 a2 q1 q2 p1 p2 X Y := by
  obtain ⟨hε, hX, hY, ma, mb, mc, mq, mq', mp, mp', cover, abc, cqa, qab, bcq, qap, abp, bcp, cqp,
    hz⟩ := h
  simp only [ar] at *
  refine ⟨by rcases hε with h | h <;> simp [h], hX, hY, mc, mb, ma, mq, mq', mp, mp',
    fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hz⟩
  · rcases cover y hy with h | h | h | h | h | h | h <;> simp [h]
  all_goals simp only [ar]; linarith

/-- An acute angle at `a`: look along the normal of the mirror, tilted so that one point over `q`
comes out and the other goes in. -/
theorem Conf.hasInwardMotion_acute (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y)
    (hA : 0 < (a1 - b1) * (a1 - q1) + (a2 - b2) * (a2 - q2)) : Minimality.HasInwardMotion V := by
  obtain ⟨hε, hX, hY, ma, mb, mc, mq, mq', mp, mp', cover, abc, cqa, qab, bcq, qap, abp, bcp, cqp,
    hz⟩ := h
  simp only [ar] at *
  have hqab := mul_pos hX qab
  have hbcq := mul_pos hX bcq
  have hcqa := mul_nonneg hX.le cqa
  have hu : P ε 0 0 ≠ 0 := fun h => by
    have := congrArg (fun z : ℝ³ => z 0) h
    rcases hε with h | h <;> simp [h] at this
  have m3 : P (ε * X) q1 q2 ∈ V := by rcases hε with h | h <;> simpa [h]
  have m4 : ∀ y ∈ V, y ≠ P (ε * X) q1 q2 → y ≠ P 0 a1 a2 → y ≠ P 0 b1 b2 → y ≠ P 0 c1 c2 →
      y = P (-(ε * X)) q1 q2 ∨ ∃ s, y = P s p1 p2 := by
    intro y hy n1 n2 n3 n4
    rcases cover y hy with h | h | h | h | h | h | h
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd h n4
    · rcases hε with e | e
      · exact absurd (by simpa [e] using h) n1
      · exact Or.inl (by simpa [e] using h)
    · rcases hε with e | e
      · exact Or.inl (by simpa [e] using h)
      · exact absurd (by simpa [e] using h) n1
    · exact Or.inr ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  refine hasInwardMotion_quad (u := P ε 0 0) (v := P 0 (a1 - q1) (a2 - q2)) (w := P 0 (b1 - q1) (b2 - q2))
    hu m3 ma mb mc ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ ?_ ?_ ?_
  · left; rw [det3_P]; linarith
  · rcases cqa.lt_or_eq with h | h
    · left; rw [det3_P]; linarith
    · right; simp only [det3_P]
      refine ⟨by linarith, Or.inr ⟨by linear_combination (-X) * h, by linarith⟩⟩
  · left; rw [det3_P]; linarith
  · left; rw [det3_P]; linarith
  · left; rw [det3_P]; linarith
  · left; rw [det3_P]; linarith
  · rcases cqa.lt_or_eq with h | h
    · left; rw [det3_P]; linarith
    · right; simp only [det3_P]
      refine ⟨by linarith, Or.inr ⟨by linear_combination (-X) * h, by linarith⟩⟩
  · left; rw [det3_P]; linarith
  · intro y hy n1 n2 n3 n4
    rcases m4 y hy n1 n2 n3 n4 with rfl | ⟨s, rfl⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · right; simp only [det3_P]
        exact ⟨by ring, Or.inr ⟨by ring, by linarith⟩⟩
      · left; rw [det3_P]; linarith
      · left; rw [det3_P]; linarith
      · right; simp only [det3_P]
        refine ⟨by ring, ?_⟩
        rcases hcqa.lt_or_eq with h | h
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> · left; rw [det3_P]; linarith
  · left; rw [inner_P]; rcases hε with e | e <;> simp [e, hX]
  · right; simp only [inner_P]; exact ⟨by ring, Or.inl (by linarith)⟩
  · left; rw [inner_P]; rcases hε with e | e <;> simp [e, hX]

/-- In a view inside the mirror plane, `(x, z)` with `z` measured along `τ` is the picture. -/
theorem left_iff (hε : ε = 1 ∨ ε = -1) {t1 t2 s x1 x2 s' y1 y2 s'' z1 z2 : ℝ}
    (h : 0 < (s' - s) * ((t1 * z1 + t2 * z2) - (t1 * x1 + t2 * x2)) -
      (s'' - s) * ((t1 * y1 + t2 * y2) - (t1 * x1 + t2 * x2))) :
    Left (P 0 (ε * t2) (-(ε * t1))) 0 0 (P (-(ε * s)) x1 x2) (P (-(ε * s')) y1 y2)
      (P (-(ε * s'')) z1 z2) := by
  left; rw [det3_P]
  rcases hε with rfl | rfl <;> linarith

/-- Views inside the mirror plane. `τ` is the direction up in the picture: `b` is at the top, `q` at
the bottom, and `b`, `p`, `q` have decreasing depth. -/
theorem Conf.hasInwardMotion_view (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y) {t1 t2 : ℝ}
    (hba : 0 < t1 * (b1 - a1) + t2 * (b2 - a2)) (hbc : 0 < t1 * (b1 - c1) + t2 * (b2 - c2))
    (haq : 0 < t1 * (a1 - q1) + t2 * (a2 - q2)) (hcq : 0 < t1 * (c1 - q1) + t2 * (c2 - q2))
    (dbp : 0 < ε * ((b1 - p1) * t2 - (b2 - p2) * t1))
    (dpq : 0 < ε * ((p1 - q1) * t2 - (p2 - q2) * t1))
    (hne : X * (t1 * (b1 - p1) + t2 * (b2 - p2)) - Y * (t1 * (b1 - q1) + t2 * (b2 - q2)) ≠ 0) :
    Minimality.HasInwardMotion V := by
  obtain ⟨hε, hX, hY, ma, mb, mc, mq, mq', mp, mp', cover, abc, cqa, qab, bcq, qap, abp, bcp, cqp,
    hz⟩ := h
  simp only [ar] at *
  have hbp : 0 < t1 * (b1 - p1) + t2 * (b2 - p2) := by
    have e1 := mul_pos hba bcp
    have e2 := mul_pos hbc abp
    refine pos_of_mul_pos_left (b := ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) ?_ abc.le
    linarith
  have hpq : 0 < t1 * (p1 - q1) + t2 * (p2 - q2) := by
    have e1 := mul_pos haq bcq
    have e2 := mul_pos hcq qab
    have hbq : 0 < t1 * (b1 - q1) + t2 * (b2 - q2) := by linarith only [hba, haq]
    have hD : 0 < ε * ((q1 - c1) * (a2 - c2) - (q2 - c2) * (a1 - c1)) :=
      pos_of_mul_pos_right (a := t1 * (b1 - q1) + t2 * (b2 - q2)) (by linarith) hbq.le
    have e3 := mul_pos haq cqp
    have e4 := mul_pos hcq qap
    refine pos_of_mul_pos_left (b := ε * ((q1 - c1) * (a2 - c2) - (q2 - c2) * (a1 - c1))) ?_ hD.le
    linarith
  have hu : P 0 (ε * t2) (-(ε * t1)) ≠ 0 := fun h => by
    have h1 := congrArg (fun z : ℝ³ => z 1) h
    have h2 := congrArg (fun z : ℝ³ => z 2) h
    simp only [Matrix.cons_val_one, Matrix.cons_val, PiLp.zero_apply] at h1 h2
    rcases hε with rfl | rfl
    · have : t1 = 0 := by linarith only [h2]
      have : t2 = 0 := by linarith only [h1]
      subst_vars; simp at hba
    · have : t1 = 0 := by linarith only [h2]
      have : t2 = 0 := by linarith only [h1]
      subst_vars; simp at hba
  have na : P 0 a1 a2 = P (-(ε * 0)) a1 a2 := by simp
  have nb : P 0 b1 b2 = P (-(ε * 0)) b1 b2 := by simp
  have nc : P 0 c1 c2 = P (-(ε * 0)) c1 c2 := by simp
  have m3 : P (-(ε * X)) q1 q2 ∈ V := by rcases hε with h | h <;> simpa [h]
  have m4 : P (-(ε * -X)) q1 q2 ∈ V := by rcases hε with h | h <;> simpa [h]
  have m5 : P (-(ε * Y)) p1 p2 ∈ V := by rcases hε with h | h <;> simpa [h]
  have m6 : P (-(ε * -Y)) p1 p2 ∈ V := by rcases hε with h | h <;> simpa [h]
  have cov : ∀ y ∈ V, y ≠ P (-(ε * 0)) b1 b2 → y ≠ P (-(ε * X)) q1 q2 → y ≠ P (-(ε * -X)) q1 q2 →
      y = P (-(ε * 0)) a1 a2 ∨ y = P (-(ε * 0)) c1 c2 ∨ y = P (-(ε * Y)) p1 p2 ∨
        y = P (-(ε * -Y)) p1 p2 := by
    intro y hy n1 n2 n3
    rcases cover y hy with h | h | h | h | h | h | h
    · exact Or.inl (h.trans na)
    · exact absurd (h.trans nb) n1
    · exact Or.inr (Or.inl (h.trans nc))
    · rcases hε with e | e
      · exact absurd (by simpa [e] using h) n3
      · exact absurd (by simpa [e] using h) n2
    · rcases hε with e | e
      · exact absurd (by simpa [e] using h) n2
      · exact absurd (by simpa [e] using h) n3
    · rcases hε with e | e <;> simp [e, h]
    · rcases hε with e | e <;> simp [e, h]
  rw [nb] at mb
  have X1 := mul_pos hX hbp
  have X2 := mul_pos hX hpq
  have X3 := mul_pos hX hba
  have X4 := mul_pos hX hbc
  have X5 := mul_pos hX haq
  have X6 := mul_pos hX hcq
  have Y1 := mul_pos hY hbp
  have Y2 := mul_pos hY hpq
  have Y3 := mul_pos hY hba
  have Y4 := mul_pos hY hbc
  have Y5 := mul_pos hY haq
  have Y6 := mul_pos hY hcq
  have dbq : 0 < ε * ((b1 - q1) * t2 - (b2 - q2) * t1) := by linarith only [dbp, dpq]
  rcases lt_or_gt_of_ne hne with hD | hD
  · have hbq : 0 < t1 * (b1 - q1) + t2 * (b2 - q2) := by linarith
    have Ka : 0 < Y * (t1 * (a1 - q1) + t2 * (a2 - q2)) - X * (t1 * (a1 - p1) + t2 * (a2 - p2)) := by
      refine pos_of_mul_pos_left (b := t1 * (b1 - q1) + t2 * (b2 - q2)) ?_ hbq.le
      have := mul_pos (sub_pos.2 hD) haq
      have := mul_pos X2 hba
      linarith
    have Kc : 0 < Y * (t1 * (c1 - q1) + t2 * (c2 - q2)) - X * (t1 * (c1 - p1) + t2 * (c2 - p2)) := by
      refine pos_of_mul_pos_left (b := t1 * (b1 - q1) + t2 * (b2 - q2)) ?_ hbq.le
      have := mul_pos (sub_pos.2 hD) hcq
      have := mul_pos X2 hbc
      linarith
    refine hasInwardMotion_pent (v := 0) (w := 0) hu mb m6 m4 m3 m5 ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ ?_ ?_ ?_ ?_
    iterate 15 exact left_iff hε (by linarith only [hD, X1, Y1, Y2, X2])
    · intro y hy n1 n2 n3 n4 n5
      rcases cov y hy n1 n4 n3 with rfl | rfl | h | h
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact left_iff hε (by linarith only [Y3, Ka, X5])
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact left_iff hε (by linarith only [Y4, Kc, X6])
      · exact absurd h n5
      · exact absurd h n2
    all_goals left; rw [inner_P]; linarith only [dbp, dpq]
  · refine hasInwardMotion_tri (v := 0) (w := 0) hu mb m4 m3 ⟨?_, ?_, ?_⟩ ?_ ?_ (Or.inl ?_)
    iterate 3 exact left_iff hε (by linarith only [X2, Y1, Y2, hD])
    · intro y hy n1 n2 n3
      rcases cov y hy n1 n3 n2 with rfl | rfl | rfl | rfl <;>
        · refine ⟨?_, ?_, ?_⟩ <;> exact left_iff hε (by linarith only [X3, X5, X4, X6, Y1, Y2, hD, X2])
    all_goals left; rw [inner_P]; linarith only [dbp, dpq]

/-- A direction `(t1, t2)` that satisfies some of the conditions of `hasInwardMotion_view` only weakly can be
moved a little toward `b - q`. -/
theorem Conf.hasInwardMotion_weakView (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y) {t1 t2 : ℝ}
    (ha : 0 ≤ (b1 - a1) * (a1 - q1) + (b2 - a2) * (a2 - q2))
    (hc : 0 ≤ (b1 - c1) * (c1 - q1) + (b2 - c2) * (c2 - q2))
    (hba : 0 ≤ t1 * (b1 - a1) + t2 * (b2 - a2)) (hbc : 0 ≤ t1 * (b1 - c1) + t2 * (b2 - c2))
    (haq : 0 ≤ t1 * (a1 - q1) + t2 * (a2 - q2)) (hcq : 0 ≤ t1 * (c1 - q1) + t2 * (c2 - q2))
    (dbp : 0 < ε * ((b1 - p1) * t2 - (b2 - p2) * t1))
    (dpq : 0 < ε * ((p1 - q1) * t2 - (p2 - q2) * t1)) : Minimality.HasInwardMotion V := by
  have sq : ∀ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) → 0 < x * x + y * y := by
    rintro x y (h | h)
    · linarith only [mul_self_pos.2 h, mul_self_nonneg y]
    · linarith only [mul_self_pos.2 h, mul_self_nonneg x]
  have ne : ∀ x y z w : ℝ, 0 < ε * (x * w - y * z) → 0 < x * x + y * y := by
    intro x y z w h
    apply sq
    by_contra hc
    push Not at hc
    simp [hc.1, hc.2] at h
  have abc := h.abc; have qab := h.qab; have bcq := h.bcq
  simp only [ar] at abc qab bcq
  have s1 : 0 < (b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) := ne _ _ _ _ abc
  have s2 : 0 < (a1 - q1) * (a1 - q1) + (a2 - q2) * (a2 - q2) := ne _ _ _ _ qab
  have s3 : 0 < (b1 - c1) * (b1 - c1) + (b2 - c2) * (b2 - c2) := by
    have := ne _ _ _ _ bcq; linarith
  have s4 : 0 < (c1 - q1) * (c1 - q1) + (c2 - q2) * (c2 - q2) := by
    refine ne (c1 - q1) (c2 - q2) (c1 - b1) (c2 - b2) ?_; linarith
  have ev : ∀ x y : ℝ, 0 ≤ x → 0 < y → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < x + δ * y := by
    intro x y hx hy
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact add_pos_of_nonneg_of_pos hx (mul_pos hδ hy)
  have ev' : ∀ x y : ℝ, x ≠ 0 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), x + δ * y ≠ 0 := by
    intro x y hx
    have hc : Continuous fun δ : ℝ => x + δ * y := by fun_prop
    exact (hc.continuousAt.eventually_ne (by simpa using hx)).filter_mono nhdsWithin_le_nhds
  have ev'' : ∀ x y : ℝ, 0 < x → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < x + δ * y := by
    intro x y hx
    have hc : Continuous fun δ : ℝ => x + δ * y := by fun_prop
    exact (hc.continuousAt.eventually (lt_mem_nhds (by simpa using hx))).filter_mono
      nhdsWithin_le_nhds
  have hne : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (X * (t1 * (b1 - p1) + t2 * (b2 - p2)) - Y * (t1 * (b1 - q1) + t2 * (b2 - q2))) +
        δ * (X * ((b1 - q1) * (b1 - p1) + (b2 - q2) * (b2 - p2)) -
          Y * ((b1 - q1) * (b1 - q1) + (b2 - q2) * (b2 - q2))) ≠ 0 := by
    by_cases h0 : X * (t1 * (b1 - p1) + t2 * (b2 - p2)) - Y * (t1 * (b1 - q1) + t2 * (b2 - q2)) = 0
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [h0, zero_add]
      refine mul_ne_zero (ne_of_gt hδ) fun h1 => h.hz ?_
      have hw : (b1 - q1) * t2 - (b2 - q2) * t1 ≠ 0 := by
        intro hw
        have : ε * ((b1 - q1) * t2 - (b2 - q2) * t1) > 0 := by linarith
        rw [hw, mul_zero] at this
        exact lt_irrefl _ this
      constructor
      · refine (mul_eq_zero.1 ?_).resolve_right hw
        linear_combination t2 * h1 - (b2 - q2) * h0
      · refine (mul_eq_zero.1 ?_).resolve_right hw
        linear_combination (b1 - q1) * h0 - t1 * h1
    · exact ev' _ _ h0
  obtain ⟨δ, h1, h2, h3, h4, h5, h6, h7⟩ :=
    ((ev _ ((b1 - q1) * (b1 - a1) + (b2 - q2) * (b2 - a2)) hba (by linarith)).and
    ((ev _ ((b1 - q1) * (b1 - c1) + (b2 - q2) * (b2 - c2)) hbc (by linarith)).and
    ((ev _ ((b1 - q1) * (a1 - q1) + (b2 - q2) * (a2 - q2)) haq (by linarith)).and
    ((ev _ ((b1 - q1) * (c1 - q1) + (b2 - q2) * (c2 - q2)) hcq (by linarith)).and
    ((ev'' _ (ε * ((b1 - p1) * (b2 - q2) - (b2 - p2) * (b1 - q1))) dbp).and
    ((ev'' _ (ε * ((p1 - q1) * (b2 - q2) - (p2 - q2) * (b1 - q1))) dpq).and hne)))))).exists
  refine h.hasInwardMotion_view (t1 := t1 + δ * (b1 - q1)) (t2 := t2 + δ * (b2 - q2))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) ?_
  intro h0
  exact h7 (by linarith only [h0])

/-- No acute angle at `a` or `c`, none obtuse at `b`: look perpendicular to `ab`. -/
theorem Conf.hasInwardMotion_side (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y)
    (ha : 0 ≤ (b1 - a1) * (a1 - q1) + (b2 - a2) * (a2 - q2))
    (hc : 0 ≤ (b1 - c1) * (c1 - q1) + (b2 - c2) * (c2 - q2))
    (hb : 0 ≤ (b1 - a1) * (b1 - c1) + (b2 - a2) * (b2 - c2))
    (hp : 0 < ε * ((p1 - q1) * (b2 - a2) - (p2 - q2) * (b1 - a1))) : Minimality.HasInwardMotion V := by
  have abc := h.abc; have bcq := h.bcq; have abp := h.abp
  simp only [ar] at abc bcq abp
  refine h.hasInwardMotion_weakView ha hc (t1 := b1 - a1) (t2 := b2 - a2) ?_ hb ha ?_ (by linarith) hp
  · linarith only [mul_self_nonneg (b1 - a1), mul_self_nonneg (b2 - a2)]
  · by_contra hn
    push Not at hn
    -- `E = b - a`, `F = b - c`, `G = c - q`
    have key1 : 0 ≤ ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) *
        ((b1 - c1) * (c1 - q1) + (b2 - c2) * (c2 - q2)) :=
      mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) hc
    have key2 := mul_nonneg hb (neg_nonneg.2 hn.le)
    have e2 : 0 < ε * ε := by rcases h.hε with e | e <;> simp [e]
    have key3 : ε * ((b1 - a1) * (c2 - q2) - (b2 - a2) * (c1 - q1)) ≤ 0 := by
      by_contra h3
      push Not at h3
      have := mul_pos h3 abc
      rcases h.hε with e | e <;> subst e <;> linarith
    have key4 := mul_nonneg hb (neg_nonneg.2 key3)
    have key5 := mul_pos abc (neg_pos.2 hn)
    have key6 : 0 ≤ ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2)) *
        (ε * ((c1 - b1) * (q2 - b2) - (c2 - b2) * (q1 - b1))) :=
      mul_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) bcq.le
    linarith

/-- No acute angle at `a` or `c`, an obtuse one at `b`: look along `bc`. -/
theorem Conf.hasInwardMotion_along (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y)
    (ha : 0 ≤ (b1 - a1) * (a1 - q1) + (b2 - a2) * (a2 - q2))
    (hc : 0 ≤ (b1 - c1) * (c1 - q1) + (b2 - c2) * (c2 - q2))
    (hb : (b1 - a1) * (b1 - c1) + (b2 - a2) * (b2 - c2) < 0)
    (hp : 0 < (b1 - p1) * (b1 - c1) + (b2 - p2) * (b2 - c2)) : Minimality.HasInwardMotion V := by
  have abc := h.abc; have bcq := h.bcq; have qab := h.qab; have cqa := h.cqa
  have cqp := h.cqp; have qap := h.qap
  simp only [ar] at abc bcq qab cqa cqp qap
  have hF : 0 ≤ (b1 - c1) * (b1 - c1) + (b2 - c2) * (b2 - c2) :=
    add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h1 : 0 < (a1 - q1) * (b1 - c1) + (a2 - q2) * (b2 - c2) := by linarith
  have e2 : ε * ε = 1 := by rcases h.hε with e | e <;> simp [e]
  have h2 : 0 < ε * ((c2 - b2) * (a1 - q1) - (c1 - b1) * (a2 - q2)) := by
    by_contra h3
    push Not at h3
    have k1 := mul_nonneg abc.le (neg_nonneg.2 h3)
    have k2 := mul_pos h1 (neg_pos.2 hb)
    have k3 := mul_nonneg hF ha
    have k4 : ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) *
        -(ε * ((c2 - b2) * (a1 - q1) - (c1 - b1) * (a2 - q2))) =
        -(((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) *
          ((c2 - b2) * (a1 - q1) - (c1 - b1) * (a2 - q2))) := by
      linear_combination (-(((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) *
          ((c2 - b2) * (a1 - q1) - (c1 - b1) * (a2 - q2)))) * e2
    linarith
  have h3 : 0 < (p1 - q1) * (b1 - c1) + (p2 - q2) * (b2 - c2) := by
    have k1 := mul_pos h1 cqp
    have k2 := mul_nonneg hc qap.le
    have k3 : 0 < ((p1 - q1) * (b1 - c1) + (p2 - q2) * (b2 - c2)) *
        (ε * ((q1 - c1) * (a2 - c2) - (q2 - c2) * (a1 - c1))) := by linarith
    exact pos_of_mul_pos_left k3 cqa
  refine h.hasInwardMotion_weakView ha hc (t1 := ε * (c2 - b2)) (t2 := -(ε * (c1 - b1)))
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ ?_
  · have : ε * ((b1 - p1) * -(ε * (c1 - b1)) - (b2 - p2) * (ε * (c2 - b2))) =
        (b1 - p1) * (b1 - c1) + (b2 - p2) * (b2 - c2) := by
      linear_combination ((b1 - p1) * (b1 - c1) + (b2 - p2) * (b2 - c2)) * e2
    rw [this]; exact hp
  · have : ε * ((p1 - q1) * -(ε * (c1 - b1)) - (p2 - q2) * (ε * (c2 - b2))) =
        (p1 - q1) * (b1 - c1) + (p2 - q2) * (b2 - c2) := by
      linear_combination ((p1 - q1) * (b1 - c1) + (p2 - q2) * (b2 - c2)) * e2
    rw [this]; exact h3

theorem Conf.hasInwardMotion (h : Conf V ε a1 a2 b1 b2 c1 c2 q1 q2 p1 p2 X Y) : Minimality.HasInwardMotion V := by
  by_cases ha : 0 < (a1 - b1) * (a1 - q1) + (a2 - b2) * (a2 - q2)
  · exact h.hasInwardMotion_acute ha
  by_cases hc : 0 < (c1 - b1) * (c1 - q1) + (c2 - b2) * (c2 - q2)
  · exact h.swap.hasInwardMotion_acute hc
  push Not at ha hc
  have abc := h.abc; have qap := h.qap; have cqp := h.cqp; have abp := h.abp; have bcp := h.bcp
  simp only [ar] at abc qap cqp abp bcp
  by_cases hb : 0 ≤ (b1 - a1) * (b1 - c1) + (b2 - a2) * (b2 - c2)
  · by_cases hp : 0 < ε * ((p1 - q1) * (b2 - a2) - (p2 - q2) * (b1 - a1))
    · exact h.hasInwardMotion_side (by linarith) (by linarith) hb hp
    · push Not at hp
      exact h.swap.hasInwardMotion_side (by linarith) (by linarith) (by linarith) (by linarith)
  · push Not at hb
    by_cases hp : 0 < (b1 - p1) * (b1 - c1) + (b2 - p2) * (b2 - c2)
    · exact h.hasInwardMotion_along (by linarith) (by linarith) hb hp
    · push Not at hp
      refine h.swap.hasInwardMotion_along (by linarith) (by linarith) (by linarith) ?_
      by_contra hp'
      push Not at hp'
      -- `p - b` is a positive combination of `a - b` and `c - b`
      have hA : 0 ≤ (b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2) :=
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have hT : 0 < (ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) *
          (ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) := mul_pos abc abc
      have k1 := mul_nonneg (neg_nonneg.2 hp) hA
      have k2 := mul_nonneg (neg_nonneg.2 hp') (neg_nonneg.2 hb.le)
      have k3 := mul_pos bcp abc
      have k4 := mul_pos abp abc
      have k5 : 0 < ε * ((c1 - b1) * (p2 - b2) - (c2 - b2) * (p1 - b1)) *
          (ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) := k3
      have e2 : ε * ε = 1 := by rcases h.hε with e | e <;> simp [e]
      have k6 : ε * ((c1 - b1) * (p2 - b2) - (c2 - b2) * (p1 - b1)) *
          (ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) =
          ((c1 - b1) * (p2 - b2) - (c2 - b2) * (p1 - b1)) *
          ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) := by
        linear_combination (((c1 - b1) * (p2 - b2) - (c2 - b2) * (p1 - b1)) *
          ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) * e2
      have k7 : ε * ((b1 - a1) * (p2 - a2) - (b2 - a2) * (p1 - a1)) *
          (ε * ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) =
          ((b1 - a1) * (p2 - a2) - (b2 - a2) * (p1 - a1)) *
          ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1)) := by
        linear_combination (((b1 - a1) * (p2 - a2) - (b2 - a2) * (p1 - a1)) *
          ((b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1))) * e2
      rw [k6] at k3
      rw [k7] at k4
      linarith only [k1, k2, k4]

end MinimalityExtra.MirrorThree
