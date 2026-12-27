module

public import MinimalityExtra.ThirdTurn
public import MinimalityExtra.QuadrilateralShadow

/-!
# Solids with a half-turn: views perpendicular to the axis, and the view through an edge

A solid with a half-turn about the axis `n` and one vertex `v = h n` on the axis has its other vertices in pairs. We
consider three pairs: the lowest one, `±c`, at the height `0`, and `±p + zp n`, `±q + zq n`.

`hasInwardMotion_horizontal`: Look along a direction perpendicular to the axis such that `c` or `p` appears in full
length. If the pair `q` is hidden, the view has one hill. The rim is `v, p, c, c', p'` or `v, c, c'`, and the depths are
odd under the half-turn, so the points on one side of the axis are at least as high as those on the other side.

`hasInwardMotion_throughEdge`: The view along the common direction of the plane through the axis and `t` and the plane
through `d`, `d'`, `m`. The point `d` is over the side `d' m`, and a tilt moves it inside.
-/

@[expose] public section

open scoped RealInnerProductSpace Topology
open Finset Minimality MinimalityExtra.LexView MinimalityExtra.MirrorThree MinimalityExtra.ThirdTurn

namespace MinimalityExtra.HalfTurn

/-- A view with the shadow `a b c d e`, in either orientation. All corners but one have a higher neighbor. -/
theorem hasInwardMotion_penta {V : Finset ℝ³} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {u v w a b c d e : ℝ³}
    (hu : u ≠ 0) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (h1 : SL δ u v w a b c ∧ SL δ u v w a b d ∧ SL δ u v w a b e)
    (h2 : SL δ u v w b c d ∧ SL δ u v w b c e ∧ SL δ u v w b c a)
    (h3 : SL δ u v w c d e ∧ SL δ u v w c d a ∧ SL δ u v w c d b)
    (h4 : SL δ u v w d e a ∧ SL δ u v w d e b ∧ SL δ u v w d e c)
    (h5 : SL δ u v w e a b ∧ SL δ u v w e a c ∧ SL δ u v w e a d)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c → y ≠ d → y ≠ e →
      SL δ u v w a b y ∧ SL δ u v w b c y ∧ SL δ u v w c d y ∧ SL δ u v w d e y ∧ SL δ u v w e a y)
    (k1 : Up u v w a e) (k2 : Up u v w b a) (k3 : Up u v w c d) (k4 : Up u v w d e ∨ Up u v w e d) :
    HasInwardMotion V := by
  rcases hδ with rfl | rfl
  · refine hasInwardMotion_of_lexView V u v w hu (k := 5) (by norm_num)
      (![a, b, c, d, e] : Fin 5 → ℝ³) ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> assumption
    · intro i j hj hj'
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hj | exact absurd rfl hj'
          | exact h1.1.left | exact h1.2.1.left | exact h1.2.2.left
          | exact h2.1.left | exact h2.2.1.left | exact h2.2.2.left
          | exact h3.1.left | exact h3.2.1.left | exact h3.2.2.left
          | exact h4.1.left | exact h4.2.1.left | exact h4.2.2.left
          | exact h5.1.left | exact h5.2.1.left | exact h5.2.2.left
    · intro y hy hn i
      obtain ⟨r1, r2, r3, r4, r5⟩ := hr y hy (hn (0 : Fin 5)) (hn (1 : Fin 5)) (hn (2 : Fin 5))
        (hn (3 : Fin 5)) (hn (4 : Fin 5))
      fin_cases i
      exacts [r1.left, r2.left, r3.left, r4.left, r5.left]
    · rcases k4 with k4 | k4
      · refine ⟨(4 : Fin 5), fun i hi => ?_⟩
        fin_cases i
        exacts [Or.inl k1, Or.inl k2, Or.inr k3, Or.inr k4, absurd rfl hi]
      · refine ⟨(3 : Fin 5), fun i hi => ?_⟩
        fin_cases i
        exacts [Or.inl k1, Or.inl k2, Or.inr k3, absurd rfl hi, Or.inl k4]
  · refine hasInwardMotion_of_lexView V u v w hu (k := 5) (by norm_num)
      (![a, e, d, c, b] : Fin 5 → ℝ³) ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> assumption
    · intro i j hj hj'
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hj | exact absurd rfl hj'
          | exact h1.1.right | exact h1.2.1.right | exact h1.2.2.right
          | exact h2.1.right | exact h2.2.1.right | exact h2.2.2.right
          | exact h3.1.right | exact h3.2.1.right | exact h3.2.2.right
          | exact h4.1.right | exact h4.2.1.right | exact h4.2.2.right
          | exact h5.1.right | exact h5.2.1.right | exact h5.2.2.right
    · intro y hy hn i
      obtain ⟨r1, r2, r3, r4, r5⟩ := hr y hy (hn (0 : Fin 5)) (hn (4 : Fin 5)) (hn (3 : Fin 5))
        (hn (2 : Fin 5)) (hn (1 : Fin 5))
      fin_cases i
      exacts [r5.right, r4.right, r3.right, r2.right, r1.right]
    · rcases k4 with k4 | k4
      · refine ⟨(1 : Fin 5), fun i hi => ?_⟩
        fin_cases i
        exacts [Or.inr k1, absurd rfl hi, Or.inl k4, Or.inl k3, Or.inr k2]
      · refine ⟨(2 : Fin 5), fun i hi => ?_⟩
        fin_cases i
        exacts [Or.inr k1, Or.inr k4, absurd rfl hi, Or.inl k3, Or.inr k2]

/-- A point left of the axis: the pair `q` is hidden behind the pentagon. -/
theorem hidden_penta {C β η h zp zq : ℝ} (hz : 0 < zp) (hzh : zp < h) (hq : 0 < zq) (hqh : zq < h)
    (hE : 0 ≤ β * h - C * (h - zp))
    (H : (zq ≤ zp ∧ η * zp < C * (zp - zq) + β * zq) ∨ (zp ≤ zq ∧ η * (h - zp) < β * (h - zq)) ∨
      η * h < C * (h - zq)) :
    0 < β * (h - zq) - (h - zp) * η ∧ 0 < zp * (β - η) - (β - C) * (zp - zq) := by
  have hk : 0 < h - zp := sub_pos.2 hzh
  have hh : 0 < h := hz.trans hzh
  rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2
  · refine ⟨pos_of_mul_pos_right (?_ : 0 < zp * _) hz.le, by linarith⟩
    linarith only [mul_lt_mul_of_pos_right h2 hk, mul_nonneg hE (sub_nonneg.2 h1)]
  · refine ⟨by linarith, pos_of_mul_pos_right (?_ : 0 < (h - zp) * _) hk.le⟩
    linarith only [mul_lt_mul_of_pos_right h2 hz, mul_nonneg hE (sub_nonneg.2 h1)]
  · constructor
    · refine pos_of_mul_pos_right (?_ : 0 < h * _) hh.le
      linarith only [mul_lt_mul_of_pos_right h2 hk, mul_nonneg hE (sub_pos.2 hqh).le]
    · refine pos_of_mul_pos_right (?_ : 0 < h * _) hh.le
      linarith only [mul_lt_mul_of_pos_right h2 hz, mul_nonneg hE hq.le]

/-- The same for the triangle `v c c'`. -/
theorem hidden_tri {C β η h zp zq : ℝ} (hz : 0 < zp) (hzh : zp < h) (hq : 0 < zq) (hqh : zq < h)
    (hE : β * h - C * (h - zp) ≤ 0)
    (H : (zq ≤ zp ∧ η * zp < C * (zp - zq) + β * zq) ∨ (zp ≤ zq ∧ η * (h - zp) < β * (h - zq)) ∨
      η * h < C * (h - zq)) : η * h < C * (h - zq) := by
  have hk : 0 < h - zp := sub_pos.2 hzh
  have hh : 0 < h := hz.trans hzh
  rcases H with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h2
  · refine lt_of_mul_lt_mul_left ?_ hz.le
    linarith only [mul_lt_mul_of_pos_right h2 hh, mul_nonneg (neg_nonneg.2 hE) hq.le]
  · refine lt_of_mul_lt_mul_left ?_ hk.le
    linarith only [mul_lt_mul_of_pos_right h2 hh, mul_nonneg (neg_nonneg.2 hE) (sub_pos.2 hqh).le]
  · exact h2

section Frame

variable {e₁ e₂ e₃ : ℝ³}

/-- **A horizontal view in coordinates.** The first coordinate is the depth, the third one the height. -/
theorem hasInwardMotion_coord {V : Finset ℝ³} (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : e₃ ≠ 0)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) {δ₁ δ₂ ξ C β η h zp zq : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hC : 0 < C) (hβ : 0 ≤ β) (hη : 0 ≤ η) (hz : 0 < zp) (hzh : zp < h)
    (hq : 0 < zq) (hqh : zq < h) (hne : β * h = C * (h - zp) → δ₂ * h ≠ δ₁ * (h - zp))
    (H : (zq ≤ zp ∧ η * zp < C * (zp - zq) + β * zq) ∨ (zp ≤ zq ∧ η * (h - zp) < β * (h - zq)) ∨
      η * h < C * (h - zq))
    (mv : Q 0 e₁ e₂ e₃ 0 0 h ∈ V) (mc : Q 0 e₁ e₂ e₃ δ₁ C 0 ∈ V) (mc' : Q 0 e₁ e₂ e₃ (-δ₁) (-C) 0 ∈ V)
    (mp : Q 0 e₁ e₂ e₃ δ₂ β zp ∈ V) (mp' : Q 0 e₁ e₂ e₃ (-δ₂) (-β) zp ∈ V)
    (hV : ∀ y ∈ V, y = Q 0 e₁ e₂ e₃ 0 0 h ∨ y = Q 0 e₁ e₂ e₃ δ₁ C 0 ∨ y = Q 0 e₁ e₂ e₃ (-δ₁) (-C) 0 ∨
      y = Q 0 e₁ e₂ e₃ δ₂ β zp ∨ y = Q 0 e₁ e₂ e₃ (-δ₂) (-β) zp ∨ y = Q 0 e₁ e₂ e₃ ξ η zq ∨
      y = Q 0 e₁ e₂ e₃ (-ξ) (-η) zq) : HasInwardMotion V := by
  have hD := det3_ne_zero h1 h2 h3 h12 h13 h23
  have U : ∀ {X Y Z X' Y' Z' : ℝ}, LexPos3 (X' - X) (Y' - Y) (-(Z' - Z)) →
      Up e₁ e₂ (-e₃) (Q 0 e₁ e₂ e₃ X Y Z) (Q 0 e₁ e₂ e₃ X' Y' Z') := up h1 h2 h3 h12 h13 h23
  have hk : 0 < h - zp := sub_pos.2 hzh
  have hh : 0 < h := hz.trans hzh
  have L1 : ∀ {a b c : ℝ}, 0 ≤ a → 0 < b → LexPos3 a b c := fun ha hb => by
    rcases ha.lt_or_eq with ha | ha
    exacts [Or.inl ha, Or.inr ⟨ha.symm, Or.inl hb⟩]
  have key : (0 < β * h - C * (h - zp) ∨ (β * h - C * (h - zp) = 0 ∧ 0 < δ₁ * (h - zp) - δ₂ * h)) ∨
      (0 < -(β * h - C * (h - zp)) ∨ (-(β * h - C * (h - zp)) = 0 ∧ 0 < -(δ₁ * (h - zp) - δ₂ * h))) := by
    rcases lt_trichotomy (β * h - C * (h - zp)) 0 with e | e | e
    · exact Or.inr (Or.inl (by linarith))
    · rcases lt_or_gt_of_ne (hne (by linarith)) with e' | e'
      · exact Or.inl (Or.inr ⟨e, by linarith⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inl e)
  rcases key with key | key
  · -- the pentagon
    have hE : 0 ≤ β * h - C * (h - zp) := by rcases key with e | e; exacts [e.le, e.1.ge]
    obtain ⟨q1, q2⟩ := hidden_penta hz hzh hq hqh hE H
    have hβ' : 0 < β := by
      have := mul_pos hC hk
      exact pos_of_mul_pos_left (by linarith : 0 < β * h) hh.le
    have p1 := mul_pos hβ' hk
    have p2 := mul_pos hβ' hz
    have p3 := mul_pos hC hk
    have p4 := mul_pos hC hz
    have p5 := mul_pos hβ' hh
    have p6 := mul_pos hC hh
    have p7 := mul_nonneg hη hk.le
    have p8 := mul_nonneg hη hz.le
    have p9 := mul_pos hC hq
    refine hasInwardMotion_penta frameSign_or h1 mv mp' mc' mc mp ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩
      ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩ ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩ ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩
      ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩ ?_ (U (L1 (by linarith) (by linarith)))
      (U (L1 (by linarith) (by linarith))) (U (L1 (by linarith) (by linarith))) ?_
    · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
    · left; linarith
    · left; linarith
    · left; linarith
    · left; linarith
    · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
    · intro y hy n1 n2 n3 n4 n5
      rcases hV y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl n1
      · exact absurd rfl n4
      · exact absurd rfl n3
      · exact absurd rfl n5
      · exact absurd rfl n2
      all_goals
        refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_),
          sl hD (Or.inl ?_)⟩ <;> linarith
    · -- `c` and `p`
      rcases lt_trichotomy δ₁ δ₂ with e | e | e
      · exact Or.inl (U (Or.inl (by linarith)))
      · rcases lt_trichotomy C β with e' | e' | e'
        · exact Or.inl (U (Or.inr ⟨by linarith, Or.inl (by linarith)⟩))
        · exact Or.inr (U (Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith⟩⟩))
        · exact Or.inr (U (Or.inr ⟨by linarith, Or.inl (by linarith)⟩))
      · exact Or.inr (U (Or.inl (by linarith)))
  · -- the triangle
    have hE : β * h - C * (h - zp) ≤ 0 := by rcases key with e | e <;> linarith [e]
    have q1 := hidden_tri hz hzh hq hqh hE H
    have p3 := mul_pos hC hk
    have p4 := mul_pos hC hz
    have p5 := mul_nonneg hβ hh.le
    have p6 := mul_pos hC hh
    have p7 := mul_nonneg hη hh.le
    have p9 := mul_pos hC hq
    refine ThirdTurn.hasInwardMotion_tri frameSign_or h1 mc mv mc' ⟨sl hD ?_, sl hD ?_, sl hD ?_⟩ ?_
      (U (L1 (by linarith) (by linarith))) (U (L1 (by linarith) (by linarith)))
    · left; linarith
    · left; linarith
    · left; linarith
    · intro y hy n1 n2 n3
      rcases hV y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl n2
      · exact absurd rfl n1
      · exact absurd rfl n3
      · refine ⟨sl hD ?_, sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩
        · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
        · linarith
        · linarith
      · refine ⟨sl hD (Or.inl ?_), sl hD ?_, sl hD (Or.inl ?_)⟩
        · linarith
        · exact key.imp (fun e => by linarith) fun e => ⟨by linarith [e.1], Or.inl (by linarith [e.2])⟩
        · linarith
      all_goals
        refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ <;> linarith

theorem eq_zero_of_inner {a b c r : ℝ³} (hD : Minimality.det3 a b c ≠ 0) (ha : ⟪a, r⟫ = 0)
    (hb : ⟪b, r⟫ = 0) (hc : ⟪c, r⟫ = 0) : r = 0 := by
  have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
  rw [e] at ha hb hc
  rw [Minimality.det3_expand] at hD
  ext i
  refine mul_left_cancel₀ hD ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.zero_apply, mul_zero]
  · linear_combination (b 1 * c 2 - b 2 * c 1) * ha + (c 1 * a 2 - c 2 * a 1) * hb + (a 1 * b 2 - a 2 * b 1) * hc
  · linear_combination (b 2 * c 0 - b 0 * c 2) * ha + (c 2 * a 0 - c 0 * a 2) * hb + (a 2 * b 0 - a 0 * b 2) * hc
  · linear_combination (b 0 * c 1 - b 1 * c 0) * ha + (c 0 * a 1 - c 1 * a 0) * hb + (a 0 * b 1 - a 1 * b 0) * hc

/-- Coordinates in an orthogonal frame. -/
theorem eq_Q (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : ⟪e₃, e₃⟫ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0)
    (h23 : ⟪e₂, e₃⟫ = 0) {w : ℝ³} (hw : ⟪w, e₃⟫ = 0) (z : ℝ) :
    w + z • e₃ = Q 0 e₁ e₂ e₃ (⟪w, e₁⟫ / ⟪e₁, e₁⟫) (⟪w, e₂⟫ / ⟪e₂, e₂⟫) z := by
  have h3' : e₃ ≠ 0 := by rintro rfl; simp at h3
  have p1 := (real_inner_self_pos.2 h1).ne'
  have p2 := (real_inner_self_pos.2 h2).ne'
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  rw [← sub_eq_zero]
  refine eq_zero_of_inner (det3_ne_zero h1 h2 h3' h12 h13 h23) ?_ ?_ ?_ <;>
    simp only [Q, inner_sub_right, inner_add_right, inner_smul_right, inner_zero_right, h12, h13, h23, h21, h31,
      h32, h3, real_inner_comm w, hw]
  · rw [real_inner_comm e₁ w]; field_simp; ring
  · rw [real_inner_comm e₂ w]; field_simp; ring
  · ring

end Frame

/-- **Horizontal views.** The screen direction `s` is that of `c` or that of `p`. The hypothesis `H` says that the pair `q` is
strictly inside the shadow of the other points: under the line `p c`, under the line `v p`, or under the line `v c`. -/
theorem hasInwardMotion_horizontal {V : Finset ℝ³} {n c p q s : ℝ³} {h zp zq : ℝ} (hn : ⟪n, n⟫ = 1)
    (hc : ⟪c, n⟫ = 0) (hp : ⟪p, n⟫ = 0) (hq : ⟪q, n⟫ = 0) (hs : s = c ∨ s = p) (hcs : 0 < ⟪c, s⟫)
    (hps : 0 ≤ ⟪p, s⟫) (hqs : 0 ≤ ⟪q, s⟫) (hz : 0 < zp) (hzh : zp < h) (hzq : 0 < zq) (hqh : zq < h)
    (hne : h • p ≠ (h - zp) • c)
    (H : (zq ≤ zp ∧ ⟪q, s⟫ * zp < ⟪c, s⟫ * (zp - zq) + ⟪p, s⟫ * zq) ∨
      (zp ≤ zq ∧ ⟪q, s⟫ * (h - zp) < ⟪p, s⟫ * (h - zq)) ∨ ⟪q, s⟫ * h < ⟪c, s⟫ * (h - zq))
    (hV : V = {h • n, c, -c, p + zp • n, -p + zp • n, q + zq • n, -q + zq • n}) : HasInwardMotion V := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hcs
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hsn : ⟪s, n⟫ = 0 := by rcases hs with rfl | rfl <;> assumption
  have hns : ⟪n, s⟫ = 0 := by rw [real_inner_comm]; exact hsn
  -- the direction of the view
  obtain ⟨u, hu0, hus, hun, hcu, hpu⟩ : ∃ u : ℝ³, u ≠ 0 ∧ ⟪u, s⟫ = 0 ∧ ⟪u, n⟫ = 0 ∧ 0 ≤ ⟪c, u⟫ ∧ 0 ≤ ⟪p, u⟫ := by
    have k1 : ⟪Minimality.cross n s, n⟫ = 0 := by
      simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have k2 : ⟪Minimality.cross n s, s⟫ = 0 := by
      simp [Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    have k3 : ⟪Minimality.cross n s, Minimality.cross n s⟫ = ⟪n, n⟫ * ⟪s, s⟫ - ⟪n, s⟫ ^ 2 := by
      have e : ∀ u v : ℝ³, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
        intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
      simp only [e]
      simp [Minimality.cross]; ring
    have k0 : Minimality.cross n s ≠ 0 := by
      intro h0
      rw [h0, hn, hns, inner_zero_left] at k3
      have := real_inner_self_pos.2 hs0
      linarith
    have k4 : ⟪s, Minimality.cross n s⟫ = 0 := by rw [real_inner_comm]; exact k2
    have k5 : 0 ≤ ⟪c, Minimality.cross n s⟫ ∧ 0 ≤ ⟪p, Minimality.cross n s⟫ ∨
        ⟪c, Minimality.cross n s⟫ ≤ 0 ∧ ⟪p, Minimality.cross n s⟫ ≤ 0 := by
      rcases hs with rfl | rfl
      · rcases le_total 0 ⟪p, Minimality.cross n s⟫ with h | h
        exacts [Or.inl ⟨k4.ge, h⟩, Or.inr ⟨k4.le, h⟩]
      · rcases le_total 0 ⟪c, Minimality.cross n s⟫ with h | h
        exacts [Or.inl ⟨h, k4.ge⟩, Or.inr ⟨h, k4.le⟩]
    rcases k5 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, k0, k2, k1, h1, h2⟩
    · refine ⟨-Minimality.cross n s, neg_ne_zero.2 k0, ?_, ?_, ?_, ?_⟩ <;>
        simp only [inner_neg_left, inner_neg_right] <;> linarith
  have pu := real_inner_self_pos.2 hu0
  have ps := real_inner_self_pos.2 hs0
  have E : ∀ {w : ℝ³}, ⟪w, n⟫ = 0 → ∀ z : ℝ, w + z • n = Q 0 u s n (⟪w, u⟫ / ⟪u, u⟫) (⟪w, s⟫ / ⟪s, s⟫) z :=
    fun hw z => eq_Q hu0 hs0 hn hus hun hsn hw z
  have E' : ∀ {w : ℝ³}, ⟪w, n⟫ = 0 → ∀ z : ℝ,
      -w + z • n = Q 0 u s n (-(⟪w, u⟫ / ⟪u, u⟫)) (-(⟪w, s⟫ / ⟪s, s⟫)) z := fun {w} hw z => by
    rw [E (w := -w) (by rw [inner_neg_left, hw, neg_zero]) z, inner_neg_left, inner_neg_left, neg_div, neg_div]
  have ev : h • n = Q 0 u s n 0 0 h := by simp [Q]
  have ec : c = Q 0 u s n (⟪c, u⟫ / ⟪u, u⟫) (⟪c, s⟫ / ⟪s, s⟫) 0 := by rw [← E hc]; simp
  have ec' : -c = Q 0 u s n (-(⟪c, u⟫ / ⟪u, u⟫)) (-(⟪c, s⟫ / ⟪s, s⟫)) 0 := by rw [← E' hc]; simp
  have hV' : ∀ y, y ∈ V ↔ y = h • n ∨ y = c ∨ y = -c ∨ y = p + zp • n ∨ y = -p + zp • n ∨ y = q + zq • n ∨
      y = -q + zq • n := by intro y; rw [hV]; simp
  have D : ∀ {a b : ℝ}, a < b → a / ⟪s, s⟫ < b / ⟪s, s⟫ := fun hab => div_lt_div_of_pos_right hab ps
  refine hasInwardMotion_coord (V := V) hu0 hs0 hn0 hus hun hsn (ξ := ⟪q, u⟫ / ⟪u, u⟫) (η := ⟪q, s⟫ / ⟪s, s⟫)
    (div_nonneg hcu pu.le) (div_nonneg hpu pu.le) (div_pos hcs ps) (div_nonneg hps ps.le) (div_nonneg hqs ps.le)
    hz hzh hzq hqh ?_ ?_ (ev ▸ (hV' _).2 (by simp)) (ec ▸ (hV' _).2 (by simp)) (ec' ▸ (hV' _).2 (by simp))
    (E hp _ ▸ (hV' _).2 (by simp)) (E' hp _ ▸ (hV' _).2 (by simp)) fun y hy => ?_
  · intro e1 e2
    apply hne
    have a1 := E hp 0
    have a2 := E hc 0
    simp only [zero_smul, add_zero] at a1 a2
    rw [a1, a2]
    simp only [Q, zero_smul, add_zero, zero_add, smul_add, smul_smul]
    rw [mul_comm h, mul_comm h, e1, e2, mul_comm (h - zp), mul_comm (h - zp)]
  · refine H.imp (fun e => ⟨e.1, ?_⟩) (Or.imp (fun e => ⟨e.1, ?_⟩) fun e => ?_)
    · convert D e.2 using 1 <;> ring
    · convert D e.2 using 1 <;> ring
    · convert D e using 1 <;> ring
  · rw [← ev, ← ec, ← ec', ← E hp, ← E' hp, ← E hq, ← E' hq]
    exact (hV' y).1 hy

/-! ## The view through an edge -/

theorem tiltSign_neg {e₁ e₂ n : ℝ³} {w : ℝ} (hD : Minimality.det3 e₁ e₂ n < 0) : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ,
      ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y) < 0 ∨
      ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y) = 0 ∧
        (Y' - Y) * (X'' - X) - (X' - X) * (Y'' - Y) < 0)) →
      TiltSign (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z) (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z)
        (e₁ + (-w) • n) (-n) := by
  have hu : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (e₁ + (-w) • n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 1 0 (-w)
    rw [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have hv : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (-n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * (X'' - X) - (X' - X) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 0 0 (-1)
    rw [zero_smul, zero_smul, add_zero, zero_add, neg_one_smul] at this
    rw [this]; ring
  intro X Y Z X' Y' Z' X'' Y'' Z'' h
  unfold TiltSign
  rw [hu, hv]
  exact h.imp (mul_pos_of_neg_of_neg hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos_of_neg_of_neg hD h.2⟩

theorem tiltSign_pos {e₁ e₂ n : ℝ³} {w : ℝ} (hD : 0 < Minimality.det3 e₁ e₂ n) : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ,
      (0 < (Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y) ∨
      ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y) = 0 ∧
        0 < (Y' - Y) * (X'' - X) - (X' - X) * (Y'' - Y))) →
      TiltSign (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z) (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z)
        (e₁ + (-w) • n) (-n) := by
  have hu : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (e₁ + (-w) • n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 1 0 (-w)
    rw [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have hv : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (-n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * (X'' - X) - (X' - X) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 0 0 (-1)
    rw [zero_smul, zero_smul, add_zero, zero_add, neg_one_smul] at this
    rw [this]; ring
  intro X Y Z X' Y' Z' X'' Y'' Z'' h
  unfold TiltSign
  rw [hu, hv]
  exact h.imp (mul_pos hD) fun h => ⟨by rw [h.1, mul_zero], mul_pos hD h.2⟩

theorem hasInwardMotion_throughEdge_neg {V : Finset ℝ³} {e₁ e₂ n : ℝ³} (hD : Minimality.det3 e₁ e₂ n < 0)
    {x y mu ta w X₀ Z₀ X₁ Z₁ : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hmu : 0 < mu) (hw : w * x = mu * y)
    (hH : mu < Z₀ + w * X₀) (h1 : 0 < Z₁ + w * X₁)
    (h10 : Z₁ + w * X₁ < Z₀ + w * X₀ ∨ (Z₁ + w * X₁ = Z₀ + w * X₀ ∧ X₁ < X₀))
    (ht : 0 < ta - w) (htH : ta - w < Z₀ + w * X₀)
    (m0 : Q 0 e₁ e₂ n X₀ 0 Z₀ ∈ V) (md' : Q 0 e₁ e₂ n (-x) (-y) 0 ∈ V)
    (mm : Q 0 e₁ e₂ n 0 1 mu ∈ V) (mm' : Q 0 e₁ e₂ n 0 (-1) mu ∈ V)
    (hV : ∀ z ∈ V, z = Q 0 e₁ e₂ n X₀ 0 Z₀ ∨ z = Q 0 e₁ e₂ n X₁ 0 Z₁ ∨ z = Q 0 e₁ e₂ n x y 0 ∨
      z = Q 0 e₁ e₂ n (-x) (-y) 0 ∨ z = Q 0 e₁ e₂ n 0 1 mu ∨ z = Q 0 e₁ e₂ n 0 (-1) mu ∨
      z = Q 0 e₁ e₂ n (-1) 0 ta)
    (hN : AcuteCorner.NonAlt fun i => ⟪(![Q 0 e₁ e₂ n X₀ 0 Z₀, Q 0 e₁ e₂ n 0 (-1) mu, Q 0 e₁ e₂ n (-x) (-y) 0,
      Q 0 e₁ e₂ n 0 1 mu] : ZMod 4 → ℝ³) i, e₁ + (-w) • n⟫) : HasInwardMotion V := by
  have hu : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (e₁ + (-w) • n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 1 0 (-w)
    rw [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have hHm : 0 < Z₀ + w * X₀ - mu := by linarith
  have q1 := mul_pos hx hy
  have q2 := mul_pos hmu hy
  have q3 : 0 < (1 - y) * (Z₀ + w * X₀) := mul_pos (by linarith) (hmu.trans hH)
  have q4 : 0 < (1 - y) * (Z₁ + w * X₁) := mul_pos (by linarith) h1
  have q5 : 0 < (1 - y) * (ta - w) := mul_pos (by linarith) ht
  have q6 : 0 < y * (Z₁ + w * X₁) := mul_pos hy h1
  have q7 : 0 < y * (ta - w) := mul_pos hy ht
  have q8 : 0 < y * (Z₀ + w * X₀ - mu) := mul_pos hy hHm
  have q9 : 0 < (1 - y) * mu := mul_pos (by linarith) hmu
  have a1 : 0 < ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) + y) / 2 := by
    have := hmu.trans hH; positivity
  have a2 : 0 < ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) - y) / 2 := by
    refine half_pos (sub_pos.2 ((lt_div_iff₀ hHm).2 ?_)); linarith
  have a3 : 1 < (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) := (one_lt_div hHm).2 (by linarith)
  have ev : ∀ {z : ℝ → ZMod 4 → ℝ}, Continuous z → AcuteCorner.NonAlt (z 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), AcuteCorner.NonAlt (z ε) := fun hz h => QuadrilateralShadow.eventually_nonAlt hz h
  have T := tiltSign_neg (w := w) hD
  refine QuadrilateralShadow.hasInwardMotion_of_tilt (u := e₁ + (-w) • n) (w := -n) m0 mm md' mm' ?_
    (a := ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) - y) / 2)
    (b := ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) + y) / 2)
    (g := (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) * X₀ - x - X₀) ?_ a2 a1 (by linarith only [a3]) ?_ ?_
  · rw [hu]; exact mul_pos_of_neg_of_neg hD (by linarith)
  · have e : (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) * (Z₀ + w * X₀ - mu) = Z₀ + w * X₀ + mu * y :=
      div_mul_cancel₀ _ hHm.ne'
    generalize (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) = ρ at e
    simp only [Q]
    match_scalars
    · ring
    · ring
    · linear_combination e - hw
  · intro z hz n1 n2 n3 n4
    rcases hV z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n1
    · refine ⟨T _ _ _ _ _ _ _ _ _ ?_, T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_),
        T _ _ _ _ _ _ _ _ _ ?_⟩
      · exact h10.imp (fun h => by linarith only [h]) fun h => ⟨by linarith only [h.1], by linarith [h.2]⟩
      · linarith
      · linarith
      · exact h10.imp (fun h => by linarith) fun h => ⟨by linarith only [h.1], by linarith [h.2]⟩
    · refine ⟨T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inr ⟨?_, ?_⟩),
        T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_)⟩ <;> linarith only [hw, q3, hx, q2, q8]
    · exact absurd rfl n3
    · exact absurd rfl n2
    · exact absurd rfl n4
    · refine ⟨T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_),
        T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_)⟩ <;> linarith only [htH, hw, q5, q7, q2]
  · refine ev (z := fun ε i => ⟪(![Q 0 e₁ e₂ n X₀ 0 Z₀, Q 0 e₁ e₂ n 0 1 mu, Q 0 e₁ e₂ n (-x) (-y) 0,
      Q 0 e₁ e₂ n 0 (-1) mu] : ZMod 4 → ℝ³) i, e₁ + (-w) • n + ε • (-n)⟫) (by fun_prop) ?_
    simp only [zero_smul, add_zero]
    rw [QuadrilateralShadow.nonAlt_iff] at hN ⊢
    clear * - hN; tauto

theorem hasInwardMotion_throughEdge_pos {V : Finset ℝ³} {e₁ e₂ n : ℝ³} (hD : 0 < Minimality.det3 e₁ e₂ n)
    {x y mu ta w X₀ Z₀ X₁ Z₁ : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hmu : 0 < mu) (hw : w * x = mu * y)
    (hH : mu < Z₀ + w * X₀) (h1 : 0 < Z₁ + w * X₁)
    (h10 : Z₁ + w * X₁ < Z₀ + w * X₀ ∨ (Z₁ + w * X₁ = Z₀ + w * X₀ ∧ X₁ < X₀))
    (ht : 0 < ta - w) (htH : ta - w < Z₀ + w * X₀)
    (m0 : Q 0 e₁ e₂ n X₀ 0 Z₀ ∈ V) (md' : Q 0 e₁ e₂ n (-x) (-y) 0 ∈ V)
    (mm : Q 0 e₁ e₂ n 0 1 mu ∈ V) (mm' : Q 0 e₁ e₂ n 0 (-1) mu ∈ V)
    (hV : ∀ z ∈ V, z = Q 0 e₁ e₂ n X₀ 0 Z₀ ∨ z = Q 0 e₁ e₂ n X₁ 0 Z₁ ∨ z = Q 0 e₁ e₂ n x y 0 ∨
      z = Q 0 e₁ e₂ n (-x) (-y) 0 ∨ z = Q 0 e₁ e₂ n 0 1 mu ∨ z = Q 0 e₁ e₂ n 0 (-1) mu ∨
      z = Q 0 e₁ e₂ n (-1) 0 ta)
    (hN : AcuteCorner.NonAlt fun i => ⟪(![Q 0 e₁ e₂ n X₀ 0 Z₀, Q 0 e₁ e₂ n 0 (-1) mu, Q 0 e₁ e₂ n (-x) (-y) 0,
      Q 0 e₁ e₂ n 0 1 mu] : ZMod 4 → ℝ³) i, e₁ + (-w) • n⟫) : HasInwardMotion V := by
  have hu : ∀ X Y Z X' Y' Z' X'' Y'' Z'' : ℝ, Minimality.det3 (Q 0 e₁ e₂ n X' Y' Z' - Q 0 e₁ e₂ n X Y Z)
      (Q 0 e₁ e₂ n X'' Y'' Z'' - Q 0 e₁ e₂ n X Y Z) (e₁ + (-w) • n) = Minimality.det3 e₁ e₂ n *
        ((Y' - Y) * ((Z'' - Z) + w * (X'' - X)) - ((Z' - Z) + w * (X' - X)) * (Y'' - Y)) := by
    intro X Y Z X' Y' Z' X'' Y'' Z''
    have := det3_Q (c := 0) (e₁ := e₁) (e₂ := e₂) (e₃ := n) X Y Z X' Y' Z' X'' Y'' Z'' 1 0 (-w)
    rw [one_smul, zero_smul, add_zero] at this
    rw [this]; ring
  have hHm : 0 < Z₀ + w * X₀ - mu := by linarith
  have q1 := mul_pos hx hy
  have q2 := mul_pos hmu hy
  have q3 : 0 < (1 - y) * (Z₀ + w * X₀) := mul_pos (by linarith) (hmu.trans hH)
  have q4 : 0 < (1 - y) * (Z₁ + w * X₁) := mul_pos (by linarith) h1
  have q5 : 0 < (1 - y) * (ta - w) := mul_pos (by linarith) ht
  have q6 : 0 < y * (Z₁ + w * X₁) := mul_pos hy h1
  have q7 : 0 < y * (ta - w) := mul_pos hy ht
  have q8 : 0 < y * (Z₀ + w * X₀ - mu) := mul_pos hy hHm
  have q9 : 0 < (1 - y) * mu := mul_pos (by linarith) hmu
  have a1 : 0 < ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) + y) / 2 := by
    have := hmu.trans hH; positivity
  have a2 : 0 < ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) - y) / 2 := by
    refine half_pos (sub_pos.2 ((lt_div_iff₀ hHm).2 ?_)); linarith
  have a3 : 1 < (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) := (one_lt_div hHm).2 (by linarith)
  have ev : ∀ {z : ℝ → ZMod 4 → ℝ}, Continuous z → AcuteCorner.NonAlt (z 0) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), AcuteCorner.NonAlt (z ε) := fun hz h => QuadrilateralShadow.eventually_nonAlt hz h
  have T := tiltSign_pos (w := w) hD
  refine QuadrilateralShadow.hasInwardMotion_of_tilt (u := e₁ + (-w) • n) (w := -n) m0 mm' md' mm ?_
    (a := ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) + y) / 2)
    (b := ((Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) - y) / 2)
    (g := (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) * X₀ - x - X₀) ?_ a1 a2 (by linarith only [a3]) ?_ ?_
  · rw [hu]; exact mul_pos hD (by linarith)
  · have e : (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) * (Z₀ + w * X₀ - mu) = Z₀ + w * X₀ + mu * y :=
      div_mul_cancel₀ _ hHm.ne'
    generalize (Z₀ + w * X₀ + mu * y) / (Z₀ + w * X₀ - mu) = ρ at e
    simp only [Q]
    match_scalars
    · ring
    · ring
    · linear_combination e - hw
  · intro z hz n1 n2 n3 n4
    rcases hV z hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl n1
    · refine ⟨T _ _ _ _ _ _ _ _ _ ?_, T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_),
        T _ _ _ _ _ _ _ _ _ ?_⟩
      · exact h10.imp (fun h => by linarith only [h]) fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩
      · linarith only [hw, q2, q4]
      · linarith
      · exact h10.imp (fun h => by linarith only [h]) fun h => ⟨by linarith only [h.1], by linarith only [h.2]⟩
    · refine ⟨T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_),
        T _ _ _ _ _ _ _ _ _ (.inr ⟨?_, ?_⟩), T _ _ _ _ _ _ _ _ _ (.inl ?_)⟩ <;> linarith only [hw, q3, q8, q2, hx]
    · exact absurd rfl n3
    · exact absurd rfl n4
    · exact absurd rfl n2
    · refine ⟨T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_),
        T _ _ _ _ _ _ _ _ _ (.inl ?_), T _ _ _ _ _ _ _ _ _ (.inl ?_)⟩ <;> linarith only [htH, hw, q2, q5, q7]
  · refine ev (z := fun ε i => ⟪(![Q 0 e₁ e₂ n X₀ 0 Z₀, Q 0 e₁ e₂ n 0 (-1) mu, Q 0 e₁ e₂ n (-x) (-y) 0,
      Q 0 e₁ e₂ n 0 1 mu] : ZMod 4 → ℝ³) i, e₁ + (-w) • n + ε • (-n)⟫) (by fun_prop) ?_
    simpa only [zero_smul, add_zero] using hN

/-- **The view along `e₁ - w n`** with `w x = mu y`, `y < 1`. The shadow is the quadrilateral `top, m', d', m`. The top is one of the
points `v = h n` and `t = e₁ + ta n`, and the other one of these two is inside. If both have the same shadow, `t` is the top. -/
theorem hasInwardMotion_throughEdge {V : Finset ℝ³} {e₁ e₂ n : ℝ³} (hD : Minimality.det3 e₁ e₂ n ≠ 0)
    {x y mu ta w X₀ Z₀ X₁ Z₁ : ℝ} (hx : 0 < x) (hy : 0 < y) (hy1 : y < 1) (hmu : 0 < mu) (hw : w * x = mu * y)
    (hH : mu < Z₀ + w * X₀) (h1 : 0 < Z₁ + w * X₁)
    (h10 : Z₁ + w * X₁ < Z₀ + w * X₀ ∨ (Z₁ + w * X₁ = Z₀ + w * X₀ ∧ X₁ < X₀))
    (ht : 0 < ta - w) (htH : ta - w < Z₀ + w * X₀)
    (m0 : Q 0 e₁ e₂ n X₀ 0 Z₀ ∈ V) (md' : Q 0 e₁ e₂ n (-x) (-y) 0 ∈ V)
    (mm : Q 0 e₁ e₂ n 0 1 mu ∈ V) (mm' : Q 0 e₁ e₂ n 0 (-1) mu ∈ V)
    (hV : ∀ z ∈ V, z = Q 0 e₁ e₂ n X₀ 0 Z₀ ∨ z = Q 0 e₁ e₂ n X₁ 0 Z₁ ∨ z = Q 0 e₁ e₂ n x y 0 ∨
      z = Q 0 e₁ e₂ n (-x) (-y) 0 ∨ z = Q 0 e₁ e₂ n 0 1 mu ∨ z = Q 0 e₁ e₂ n 0 (-1) mu ∨
      z = Q 0 e₁ e₂ n (-1) 0 ta)
    (hN : AcuteCorner.NonAlt fun i => ⟪(![Q 0 e₁ e₂ n X₀ 0 Z₀, Q 0 e₁ e₂ n 0 (-1) mu, Q 0 e₁ e₂ n (-x) (-y) 0,
      Q 0 e₁ e₂ n 0 1 mu] : ZMod 4 → ℝ³) i, e₁ + (-w) • n⟫) : HasInwardMotion V := by
  rcases lt_or_gt_of_ne hD with hD | hD
  · exact hasInwardMotion_throughEdge_neg hD hx hy hy1 hmu hw hH h1 h10 ht htH m0 md' mm mm' hV hN
  · exact hasInwardMotion_throughEdge_pos hD hx hy hy1 hmu hw hH h1 h10 ht htH m0 md' mm mm' hV hN

end MinimalityExtra.HalfTurn
