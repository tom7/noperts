module

public import MinimalityExtra.MirrorThree
public import Mathlib.Analysis.Convex.Independent
public import MinimalityExtra
import MinimalityExtra.SymmetryLimit

/-!
# Solids with seven vertices and a third-turn symmetry

One vertex `v` is on the axis, and the others form two triangles `a₁ a₂ a₃` and `b₁ b₂ b₃` around it.
Suppose a side of the triangle `b` runs through the interior. Look along the side `b₂ b₃`: This
direction is perpendicular to the axis, `v` and `b₁` have the same depth, and `b₂`, `b₃` are hidden.
The shadow has a side of the triangle `a` at the bottom, and (with a small tilt that hides the third
point of that triangle) both of its ends are deeper than `v` and `b₁`. So the view has one hill.
-/

@[expose] public section

namespace MinimalityExtra.ThirdTurn

open scoped RealInnerProductSpace
open Finset Equiv Minimality MinimalityExtra.LexView MinimalityExtra.MirrorThree

/-- `Left`, or its mirror image if `δ = -1`. -/
def SL (δ : ℝ) (u v w a b m : ℝ³) : Prop :=
  LexView.LexPos3 (δ * Minimality.det3 (b - a) (m - a) u) (δ * Minimality.det3 (b - a) (m - a) v)
    (δ * Minimality.det3 (b - a) (m - a) w)

theorem det3_swap (a b m u : ℝ³) :
    Minimality.det3 (a - b) (m - b) u = -1 * Minimality.det3 (b - a) (m - a) u := by
  simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem SL.left {u v w a b m : ℝ³} (h : SL 1 u v w a b m) : Left u v w a b m := by
  simpa [SL, Left] using h

theorem SL.right {u v w a b m : ℝ³} (h : SL (-1) u v w a b m) : Left u v w b a m := by
  simpa only [SL, Left, det3_swap a b m] using h

/-- A view with the shadow `a b c`, in either orientation, and the peak `a`. -/
theorem hasInwardMotion_tri {V : Finset ℝ³} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {u v w a b c : ℝ³}
    (hu : u ≠ 0) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (h : SL δ u v w a b c ∧ SL δ u v w b c a ∧ SL δ u v w c a b)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c →
      SL δ u v w a b y ∧ SL δ u v w b c y ∧ SL δ u v w c a y)
    (h1 : Up u v w b a) (h2 : Up u v w c a) : Minimality.HasInwardMotion V := by
  obtain ⟨e1, e2, e3⟩ := h
  rcases hδ with rfl | rfl
  · exact MirrorThree.hasInwardMotion_tri hu ha hb hc ⟨e1.left, e2.left, e3.left⟩
      (fun y hy n1 n2 n3 => ⟨(hr y hy n1 n2 n3).1.left, (hr y hy n1 n2 n3).2.1.left,
        (hr y hy n1 n2 n3).2.2.left⟩) h1 (Or.inl h2)
  · exact MirrorThree.hasInwardMotion_tri hu ha hc hb ⟨e3.right, e2.right, e1.right⟩
      (fun y hy n1 n2 n3 => ⟨(hr y hy n1 n3 n2).2.2.right, (hr y hy n1 n3 n2).2.1.right,
        (hr y hy n1 n3 n2).1.right⟩) h2 (Or.inl h1)

/-- A view with the shadow `a b c d`, in either orientation, and the peak `a`. -/
theorem hasInwardMotion_quad {V : Finset ℝ³} {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) {u v w a b c d : ℝ³}
    (hu : u ≠ 0) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (h1 : SL δ u v w a b c ∧ SL δ u v w a b d) (h2 : SL δ u v w b c d ∧ SL δ u v w b c a)
    (h3 : SL δ u v w c d a ∧ SL δ u v w c d b) (h4 : SL δ u v w d a b ∧ SL δ u v w d a c)
    (hr : ∀ y ∈ V, y ≠ a → y ≠ b → y ≠ c → y ≠ d →
      SL δ u v w a b y ∧ SL δ u v w b c y ∧ SL δ u v w c d y ∧ SL δ u v w d a y)
    (k1 : Up u v w b a) (k2 : Up u v w c b) (k3 : Up u v w d a) :
    Minimality.HasInwardMotion V := by
  rcases hδ with rfl | rfl
  · refine MirrorThree.hasInwardMotion_quad hu ha hb hc hd ⟨h1.1.left, h1.2.left⟩
      ⟨h2.1.left, h2.2.left⟩ ⟨h3.1.left, h3.2.left⟩ ⟨h4.1.left, h4.2.left⟩ ?_ k1 k2 k3
    intro y hy n1 n2 n3 n4
    obtain ⟨r1, r2, r3, r4⟩ := hr y hy n1 n2 n3 n4
    exact ⟨r1.left, r2.left, r3.left, r4.left⟩
  · refine hasInwardMotion_of_lexView V u v w hu (k := 4) (by norm_num)
      (![a, d, c, b] : Fin 4 → ℝ³) ?_ ?_ ?_ ⟨(0 : Fin 4), ?_⟩
    · intro i; fin_cases i <;> assumption
    · intro i j hj hj'
      fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hj | exact absurd rfl hj' | exact h1.1.right | exact h1.2.right
          | exact h2.1.right | exact h2.2.right | exact h3.1.right | exact h3.2.right
          | exact h4.1.right | exact h4.2.right
    · intro y hy hn i
      obtain ⟨r1, r2, r3, r4⟩ :=
        hr y hy (hn (0 : Fin 4)) (hn (3 : Fin 4)) (hn (2 : Fin 4)) (hn (1 : Fin 4))
      fin_cases i
      exacts [r4.right, r3.right, r2.right, r1.right]
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · exact Or.inl k3
      · exact Or.inr k2
      · exact Or.inr k1

/-- The point with coordinates `X, Y, Z` in the frame `c; e₁, e₂, e₃`. -/
noncomputable def Q (c e₁ e₂ e₃ : ℝ³) (X Y Z : ℝ) : ℝ³ := c + X • e₁ + Y • e₂ + Z • e₃

section Frame

variable {c e₁ e₂ e₃ : ℝ³}

theorem det3_Q (X Y Z X' Y' Z' X'' Y'' Z'' p q r : ℝ) :
    Minimality.det3 (Q c e₁ e₂ e₃ X' Y' Z' - Q c e₁ e₂ e₃ X Y Z)
      (Q c e₁ e₂ e₃ X'' Y'' Z'' - Q c e₁ e₂ e₃ X Y Z) (p • e₁ + q • e₂ + r • e₃) =
    Minimality.det3 e₁ e₂ e₃ *
      (p * ((Y' - Y) * (Z'' - Z) - (Z' - Z) * (Y'' - Y)) +
        q * ((Z' - Z) * (X'' - X) - (X' - X) * (Z'' - Z)) +
        r * ((X' - X) * (Y'' - Y) - (Y' - Y) * (X'' - X))) := by
  simp [Q, Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The orientation of the frame. -/
noncomputable def frameSign (e₁ e₂ e₃ : ℝ³) : ℝ := if 0 < Minimality.det3 e₁ e₂ e₃ then 1 else -1

theorem frameSign_or : frameSign e₁ e₂ e₃ = 1 ∨ frameSign e₁ e₂ e₃ = -1 := by unfold frameSign; split_ifs <;> simp

theorem frameSign_pos (h : Minimality.det3 e₁ e₂ e₃ ≠ 0) :
    0 < frameSign e₁ e₂ e₃ * Minimality.det3 e₁ e₂ e₃ := by
  unfold frameSign
  split_ifs with h1
  · simpa using h1
  · have := lt_of_le_of_ne (not_lt.1 h1) h
    linarith

theorem lexPos3_mul {K a b c : ℝ} (hK : 0 < K) (h : LexView.LexPos3 a b c) :
    LexView.LexPos3 (K * a) (K * b) (K * c) := by
  rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact Or.inl (mul_pos hK h)
  · exact Or.inr ⟨by simp [h], Or.inl (mul_pos hK h')⟩
  · exact Or.inr ⟨by simp [h], Or.inr ⟨by simp [h'], mul_pos hK h''⟩⟩

theorem sl (hD : Minimality.det3 e₁ e₂ e₃ ≠ 0) {X Y Z X' Y' Z' X'' Y'' Z'' : ℝ}
    (h : LexView.LexPos3 ((Y' - Y) * (Z'' - Z) - (Z' - Z) * (Y'' - Y))
      ((Z' - Z) * (X'' - X) - (X' - X) * (Z'' - Z))
      (-((X' - X) * (Y'' - Y) - (Y' - Y) * (X'' - X)))) :
    SL (frameSign e₁ e₂ e₃) e₁ e₂ (-e₃) (Q c e₁ e₂ e₃ X Y Z) (Q c e₁ e₂ e₃ X' Y' Z')
      (Q c e₁ e₂ e₃ X'' Y'' Z'') := by
  have h1 := det3_Q (c := c) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) X Y Z X' Y' Z' X'' Y'' Z'' 1 0 0
  have h2 := det3_Q (c := c) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) X Y Z X' Y' Z' X'' Y'' Z'' 0 1 0
  have h3 := det3_Q (c := c) (e₁ := e₁) (e₂ := e₂) (e₃ := e₃) X Y Z X' Y' Z' X'' Y'' Z'' 0 0 (-1)
  simp only [one_smul, zero_smul, add_zero, zero_add, neg_smul] at h1 h2 h3
  have := lexPos3_mul (frameSign_pos hD) h
  unfold SL
  rw [h1, h2, h3]
  convert this using 1 <;> ring

theorem inner_Q (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (X Y Z X' Y' Z' : ℝ) :
    ⟪Q c e₁ e₂ e₃ X' Y' Z' - Q c e₁ e₂ e₃ X Y Z, e₁⟫ = ⟪e₁, e₁⟫ * (X' - X) ∧
    ⟪Q c e₁ e₂ e₃ X' Y' Z' - Q c e₁ e₂ e₃ X Y Z, e₂⟫ = ⟪e₂, e₂⟫ * (Y' - Y) ∧
    ⟪Q c e₁ e₂ e₃ X' Y' Z' - Q c e₁ e₂ e₃ X Y Z, -e₃⟫ = ⟪e₃, e₃⟫ * (-(Z' - Z)) := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Q, inner_sub_left, inner_add_left, inner_smul_left, inner_neg_right, h12, h13, h23,
      h21, h31, h32, RCLike.conj_to_real] <;> ring

theorem up (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : e₃ ≠ 0) (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0)
    (h23 : ⟪e₂, e₃⟫ = 0) {X Y Z X' Y' Z' : ℝ} (h : LexView.LexPos3 (X' - X) (Y' - Y) (-(Z' - Z))) :
    Up e₁ e₂ (-e₃) (Q c e₁ e₂ e₃ X Y Z) (Q c e₁ e₂ e₃ X' Y' Z') := by
  obtain ⟨i1, i2, i3⟩ := inner_Q (c := c) h12 h13 h23 X Y Z X' Y' Z'
  have p1 := real_inner_self_pos.2 h1
  have p2 := real_inner_self_pos.2 h2
  have p3 := real_inner_self_pos.2 h3
  unfold Up
  rw [i1, i2, i3]
  rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
  · exact Or.inl (mul_pos p1 h)
  · exact Or.inr ⟨by simp [h], Or.inl (mul_pos p2 h')⟩
  · exact Or.inr ⟨by simp [h], Or.inr ⟨by simp [h'], mul_pos p3 h''⟩⟩

theorem det3_ne_zero (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : e₃ ≠ 0) (h12 : ⟪e₁, e₂⟫ = 0)
    (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) : Minimality.det3 e₁ e₂ e₃ ≠ 0 := by
  have key : Minimality.det3 e₁ e₂ e₃ ^ 2 = ⟪e₁, e₁⟫ * ⟪e₂, e₂⟫ * ⟪e₃, e₃⟫
      + 2 * ⟪e₁, e₂⟫ * ⟪e₂, e₃⟫ * ⟪e₁, e₃⟫ - ⟪e₁, e₁⟫ * ⟪e₂, e₃⟫ ^ 2 - ⟪e₂, e₂⟫ * ⟪e₁, e₃⟫ ^ 2
      - ⟪e₃, e₃⟫ * ⟪e₁, e₂⟫ ^ 2 := by
    have e : ∀ a b : ℝ³, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
      intro a b; simp [PiLp.inner_apply, Fin.sum_univ_three]; ring
    have d : Minimality.det3 e₁ e₂ e₃ = (e₁ 1 * e₂ 2 - e₁ 2 * e₂ 1) * e₃ 0 +
        (e₁ 2 * e₂ 0 - e₁ 0 * e₂ 2) * e₃ 1 + (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) * e₃ 2 := by
      simp [Minimality.det3, Minimality.cross, PiLp.inner_apply, Fin.sum_univ_three]; ring
    simp only [e, d]
    ring
  intro h
  rw [h, h12, h13, h23] at key
  have := mul_pos (mul_pos (real_inner_self_pos.2 h1) (real_inner_self_pos.2 h2))
    (real_inner_self_pos.2 h3)
  linarith

/-- **The view along `b₂ b₃`**, in coordinates. The triangle `b` is at height `0`, the vertex on the
axis is at height `1`, and the triangle `a` is at height `-k`. -/
theorem hasInwardMotion_view {V : Finset ℝ³} (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0) (h3 : e₃ ≠ 0)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) {α β k : ℝ} (hk : 0 < k)
    (hα : α ≤ 0) (hαβ : β < α) (hβ : 2 * β + (1 + k) < 0)
    (m1 : Q c e₁ e₂ e₃ α β (-k) ∈ V)
    (m2 : Q c e₁ e₂ e₃ ((β - α) / 2) (-(3 * α + β) / 2) (-k) ∈ V)
    (n1 : Q c e₁ e₂ e₃ 0 1 0 ∈ V) (mv : Q c e₁ e₂ e₃ 0 0 1 ∈ V)
    (hV : ∀ y ∈ V, y = Q c e₁ e₂ e₃ α β (-k) ∨
      y = Q c e₁ e₂ e₃ ((β - α) / 2) (-(3 * α + β) / 2) (-k) ∨
      y = Q c e₁ e₂ e₃ (-(α + β) / 2) ((3 * α - β) / 2) (-k) ∨
      y = Q c e₁ e₂ e₃ 0 1 0 ∨ y = Q c e₁ e₂ e₃ (1 / 2) (-1 / 2) 0 ∨
      y = Q c e₁ e₂ e₃ (-1 / 2) (-1 / 2) 0 ∨ y = Q c e₁ e₂ e₃ 0 0 1) :
    Minimality.HasInwardMotion V := by
  have hD := det3_ne_zero h1 h2 h3 h12 h13 h23
  have U : ∀ {X Y Z X' Y' Z' : ℝ}, LexView.LexPos3 (X' - X) (Y' - Y) (-(Z' - Z)) →
      Up e₁ e₂ (-e₃) (Q c e₁ e₂ e₃ X Y Z) (Q c e₁ e₂ e₃ X' Y' Z') := up h1 h2 h3 h12 h13 h23
  have hβ0 : β < 0 := by linarith
  -- the third point of the triangle `a`, against the lines on the right
  have hM : ∀ {X Y Z : ℝ}, 0 < Z + k →
      LexView.LexPos3 ((Y - (-(3 * α + β) / 2)) * (-k - -k) - (Z - -k) * ((3 * α - β) / 2 - (-(3 * α + β) / 2)))
        ((Z - -k) * (-(α + β) / 2 - (β - α) / 2) - (X - (β - α) / 2) * (-k - -k))
        (-((X - (β - α) / 2) * ((3 * α - β) / 2 - (-(3 * α + β) / 2)) -
          (Y - (-(3 * α + β) / 2)) * (-(α + β) / 2 - (β - α) / 2))) := by
    intro X Y Z hZ
    rcases hα.lt_or_eq with h | h
    · left; linarith only [mul_pos hZ (neg_pos.2 h)]
    · refine Or.inr ⟨by rw [h]; ring, Or.inl ?_⟩
      rw [h]; linarith only [mul_pos hZ (neg_pos.2 hβ0)]
  rcases lt_or_ge 0 ((1 - (-(3 * α + β) / 2)) * (1 - -k) - (0 - -k) * (0 - (-(3 * α + β) / 2)))
    with t | t
  · -- `b₁` is a corner of the shadow
    refine hasInwardMotion_quad frameSign_or h1 n1 mv m1 m2 ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩
      ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩
      ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ ?_ (U ?_) (U ?_) (U ?_)
    · linarith only [hk, hβ]
    · linarith only [t]
    · nlinarith only [hk, hα, hαβ, hβ]
    · linarith only [hk, hβ]
    · nlinarith only [hk, hα, hαβ]
    · nlinarith only [hk, hα, hαβ, hβ]
    · linarith only [t]
    · nlinarith only [hk, hα, hαβ]
    · intro y hy q1 q2 q3 q4
      rcases hV y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl q3
      · exact absurd rfl q4
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inr ⟨by ring, Or.inr ⟨by ring, ?_⟩⟩),
          sl hD (hM (by linarith))⟩
        · linarith only [hα, t]
        · nlinarith only [hk, hαβ]
        · nlinarith only [hα, mul_pos (neg_pos.2 hβ0) (neg_pos.2 hβ0)]
      · exact absurd rfl q1
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ <;>
          nlinarith
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ <;>
          nlinarith
      · exact absurd rfl q2
    · exact Or.inr ⟨by ring, Or.inl (by norm_num)⟩
    · rcases hα.lt_or_eq with h | h
      · left; linarith
      · exact Or.inr ⟨by rw [h]; ring, Or.inl (by linarith)⟩
    · left; linarith
  · -- `b₁` is hidden
    refine hasInwardMotion_tri frameSign_or h1 mv m1 m2 ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_),
      sl hD (Or.inl ?_)⟩ ?_ (U ?_) (U ?_)
    · nlinarith
    · nlinarith only [hk, hα, hαβ, t]
    · nlinarith
    · intro y hy q2 q3 q4
      rcases hV y hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl q3
      · exact absurd rfl q4
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inr ⟨by ring, Or.inr ⟨by ring, ?_⟩⟩),
          sl hD (hM (by linarith))⟩
        · nlinarith only [hk, hαβ]
        · nlinarith only [hα, mul_pos (neg_pos.2 hβ0) (neg_pos.2 hβ0)]
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD ?_⟩
        · linarith only [hk, hαβ, t]
        · nlinarith only [hk, hα, hαβ]
        · rcases t.lt_or_eq with t | t
          · left; linarith only [t]
          · refine Or.inr ⟨by nlinarith, Or.inl ?_⟩
            linarith only [hαβ]
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ <;> nlinarith
      · refine ⟨sl hD (Or.inl ?_), sl hD (Or.inl ?_), sl hD (Or.inl ?_)⟩ <;> nlinarith
      · exact absurd rfl q2
    · rcases hα.lt_or_eq with h | h
      · left; linarith
      · exact Or.inr ⟨by rw [h]; ring, Or.inl (by linarith)⟩
    · left; linarith

end Frame

/-- No vertex is a convex combination of four others. -/
theorem ne_combo {x : Fin 7 → ℝ³} (hx : ConvexIndependent ℝ x) :
    ∀ i j k l m : Fin 7, j ≠ i → k ≠ i → l ≠ i → m ≠ i → ∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b →
      0 ≤ c → 0 ≤ d → a + b + c + d = 1 → x i ≠ a • x j + b • x k + c • x l + d • x m := by
  intro i j k l m hj hk hl hm' a b c' d ha hb hc' hd hs e
  apply convexIndependent_iff_notMem_convexHull_sdiff.1 hx i Set.univ
  have mem : ∀ t : Fin 7, t ≠ i → x t ∈ convexHull ℝ (x '' (Set.univ \ {i})) := fun t ht =>
    subset_convexHull ℝ _ ⟨t, ⟨Set.mem_univ _, ht⟩, rfl⟩
  have := (convex_convexHull ℝ (x '' (Set.univ \ {i}))).sum_mem (t := (univ : Finset (Fin 4)))
    (w := ![a, b, c', d]) (z := ![x j, x k, x l, x m])
    (by intro t _; fin_cases t <;> assumption) (by simpa [Fin.sum_univ_four] using hs)
    (by intro t _; fin_cases t
        exacts [mem j hj, mem k hk, mem l hl, mem m hm'])
  rw [e]
  simpa [Fin.sum_univ_four] using this

/-- The solid in coordinates. The frame `c; e₁, e₂, e₃` is orthogonal, with `e₃` on the axis. -/
structure Frame (x : Fin 7 → ℝ³) (c e₁ e₂ e₃ : ℝ³) (α β k : ℝ) : Prop where
  h1 : e₁ ≠ 0
  h2 : e₂ ≠ 0
  h3 : e₃ ≠ 0
  h12 : ⟪e₁, e₂⟫ = 0
  h13 : ⟪e₁, e₃⟫ = 0
  h23 : ⟪e₂, e₃⟫ = 0
  x0 : x 0 = Q c e₁ e₂ e₃ 0 0 1
  x1 : x 1 = Q c e₁ e₂ e₃ α β (-k)
  x2 : x 2 = Q c e₁ e₂ e₃ ((β - α) / 2) (-(3 * α + β) / 2) (-k)
  x3 : x 3 = Q c e₁ e₂ e₃ (-(α + β) / 2) ((3 * α - β) / 2) (-k)
  x4 : x 4 = Q c e₁ e₂ e₃ 0 1 0
  x5 : x 5 = Q c e₁ e₂ e₃ (1 / 2) (-1 / 2) 0
  x6 : x 6 = Q c e₁ e₂ e₃ (-1 / 2) (-1 / 2) 0
  b2 : β ≤ -(3 * α + β) / 2
  b3 : β ≤ (3 * α - β) / 2

/-- The solid: a rotation (or any isometry) `g` fixes `x 0` and permutes `x 1, x 2, x 3` and
`x 4, x 5, x 6` cyclically. Here `x 1` is the point of its triangle that is farthest from `x 4`, measured
in the direction from the middle of `x 5, x 6` to `x 4`. -/
theorem exists_frame {x : Fin 7 → ℝ³} (hx : ConvexIndependent ℝ x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (g0 : g (x 0) = x 0) (g1 : g (x 1) = x 2) (g2 : g (x 2) = x 3)
    (g4 : g (x 4) = x 5) (g5 : g (x 5) = x 6) (g6 : g (x 6) = x 4)
    (l2 : ⟪x 1, (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x 2, (2 : ℝ) • x 4 - x 5 - x 6⟫)
    (l3 : ⟪x 1, (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x 3, (2 : ℝ) • x 4 - x 5 - x 6⟫) :
    ∃ c e₁ e₂ e₃ α β k, Frame x c e₁ e₂ e₃ α β k := by
  have hL : ∀ a b : ℝ³, g.linearIsometry (a - b) = g a - g b := fun a b => by
    simpa using g.map_vsub a b
  have hLi : ∀ a b : ℝ³, ⟪g.linearIsometry a, g.linearIsometry b⟫ = ⟪a, b⟫ :=
    g.linearIsometry.inner_map_map
  have ext := ne_combo hx
  -- the frame
  obtain ⟨p, hp⟩ : ∃ p, p = x 4 - x 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = x 5 - x 0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = x 6 - x 0 := ⟨_, rfl⟩
  have Lp : g.linearIsometry p = q := by rw [hp, hL, g4, g0, hq]
  have Lq : g.linearIsometry q = r := by rw [hq, hL, g5, g0, hr]
  have Lr : g.linearIsometry r = p := by rw [hr, hL, g6, g0, hp]
  have qq : ⟪q, q⟫ = ⟪p, p⟫ := by rw [← Lp, hLi]
  have rr : ⟪r, r⟫ = ⟪p, p⟫ := by rw [← Lq, hLi, qq]
  have qr : ⟪q, r⟫ = ⟪p, q⟫ := by rw [← hLi p q, Lp, Lq]
  have rp : ⟪r, p⟫ = ⟪p, q⟫ := by rw [← qr, ← hLi q r, Lq, Lr]
  have qp : ⟪q, p⟫ = ⟪p, q⟫ := real_inner_comm _ _
  have rq : ⟪r, q⟫ = ⟪p, q⟫ := by rw [real_inner_comm, qr]
  have pr : ⟪p, r⟫ = ⟪p, q⟫ := by rw [real_inner_comm, rp]
  obtain ⟨e₁, he1⟩ : ∃ e, e = q - r := ⟨_, rfl⟩
  obtain ⟨e₂, he2⟩ : ∃ e, e = (1 / 3 : ℝ) • ((2 : ℝ) • p - q - r) := ⟨_, rfl⟩
  obtain ⟨e₃, he3⟩ : ∃ e, e = -((1 / 3 : ℝ) • (p + q + r)) := ⟨_, rfl⟩
  have h12 : ⟪e₁, e₂⟫ = 0 := by
    rw [he1, he2]
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, qq, rr, qr, rp, qp, rq]; ring
  have h13 : ⟪e₁, e₃⟫ = 0 := by
    rw [he1, he3]
    simp only [inner_sub_left, inner_add_right, inner_neg_right, inner_smul_right, qq, rr, qr, rp, qp, rq]
    ring
  have h23 : ⟪e₂, e₃⟫ = 0 := by
    rw [he2, he3]
    simp only [inner_sub_left, inner_add_right, inner_neg_right, inner_smul_right, inner_smul_left, qq, rr,
      qr, rp, qp, rq, pr, RCLike.conj_to_real]
    ring
  have h1 : e₁ ≠ 0 := by
    intro h
    have : x 5 = x 6 := by
      have : q = r := sub_eq_zero.1 (he1 ▸ h)
      rw [hq, hr] at this
      exact sub_left_injective this
    exact absurd (hx.injective this) (by decide)
  have h2 : e₂ ≠ 0 := by
    intro h
    have a1 := real_inner_self_pos.2 h1
    have a2 : ⟪e₂, e₂⟫ = 0 := by rw [h, inner_zero_left]
    rw [he1] at a1
    rw [he2] at a2
    simp only [inner_sub_left, inner_sub_right, inner_smul_right, inner_smul_left, qq, rr, qr, rp, qp, rq,
      pr, RCLike.conj_to_real] at a1 a2
    linarith
  have h3 : e₃ ≠ 0 := by
    intro h
    refine ext 0 4 5 6 6 (by decide) (by decide) (by decide) (by decide) (1 / 3) (1 / 3) (1 / 3) 0
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) ?_
    have e : x 0 = x 0 - e₃ := by rw [h, sub_zero]
    rw [e, he3, hp, hq, hr]
    module
  have L1 : g.linearIsometry e₁ = (-(1 / 2) : ℝ) • e₁ + (-(3 / 2) : ℝ) • e₂ := by
    rw [he1, map_sub, Lq, Lr, he2]; module
  have L2 : g.linearIsometry e₂ = (1 / 2 : ℝ) • e₁ + (-(1 / 2) : ℝ) • e₂ := by
    rw [he2, map_smul, map_sub, map_sub, map_smul, Lp, Lq, Lr, he1]; module
  have L3 : g.linearIsometry e₃ = e₃ := by
    rw [he3, map_neg, map_smul, map_add, map_add, Lp, Lq, Lr]; module
  -- coordinates
  obtain ⟨α, β, z, hz⟩ : ∃ α β z : ℝ, x 1 - x 0 = α • e₁ + β • e₂ + z • e₃ := by
    have li : LinearIndependent ℝ ![e₁, e₂, e₃] := by
      apply linearIndependent_of_ne_zero_of_inner_eq_zero
      · intro i; fin_cases i <;> assumption
      · intro i j hij
        have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
        have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h13
        have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    have hs := li.span_eq_top_of_card_eq_finrank (by simp)
    have : x 1 - x 0 ∈ Submodule.span ℝ (Set.range ![e₁, e₂, e₃]) := by rw [hs]; trivial
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
    exact ⟨w 0, w 1, w 2, by rw [← hw]; simp [Fin.sum_univ_three]⟩
  obtain ⟨k, hk⟩ : ∃ k, k = -(1 + z) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = x 0 - e₃ := ⟨_, rfl⟩
  have x0 : x 0 = Q c e₁ e₂ e₃ 0 0 1 := by rw [hc]; unfold Q; module
  have x1 : x 1 = Q c e₁ e₂ e₃ α β (-k) := by
    rw [← sub_add_cancel (x 1) (x 0), hz, hc, hk]; unfold Q; module
  have x2 : x 2 = Q c e₁ e₂ e₃ ((β - α) / 2) (-(3 * α + β) / 2) (-k) := by
    rw [← sub_add_cancel (x 2) (x 0), ← g1, ← g0, ← hL, g0, hz, map_add, map_add, map_smul, map_smul,
      map_smul, L1, L2, L3, hc, hk]
    unfold Q; module
  have x3 : x 3 = Q c e₁ e₂ e₃ (-(α + β) / 2) ((3 * α - β) / 2) (-k) := by
    have e : x 2 - x 0 = ((β - α) / 2) • e₁ + (-(3 * α + β) / 2) • e₂ + z • e₃ := by
      rw [x2, x0, hk]; unfold Q; module
    rw [← sub_add_cancel (x 3) (x 0), ← g2, ← g0, ← hL, g0, e, map_add, map_add, map_smul, map_smul,
      map_smul, L1, L2, L3, hc, hk]
    unfold Q; module
  have x4 : x 4 = Q c e₁ e₂ e₃ 0 1 0 := by
    rw [← sub_add_cancel (x 4) (x 0), ← hp, hc, he2, he3]; unfold Q; module
  have x5 : x 5 = Q c e₁ e₂ e₃ (1 / 2) (-1 / 2) 0 := by
    rw [← sub_add_cancel (x 5) (x 0), ← hq, hc, he1, he2, he3]; unfold Q; module
  have x6 : x 6 = Q c e₁ e₂ e₃ (-1 / 2) (-1 / 2) 0 := by
    rw [← sub_add_cancel (x 6) (x 0), ← hr, hc, he1, he2, he3]; unfold Q; module
  -- the inequalities
  have he : (2 : ℝ) • x 4 - x 5 - x 6 = (3 : ℝ) • e₂ := by rw [he2, hp, hq, hr]; module
  have hE := real_inner_self_pos.2 h2
  have i2 := (inner_Q (c := c) h12 h13 h23 α β (-k) ((β - α) / 2) (-(3 * α + β) / 2) (-k)).2.1
  have i3 := (inner_Q (c := c) h12 h13 h23 α β (-k) (-(α + β) / 2) ((3 * α - β) / 2) (-k)).2.1
  rw [he, inner_smul_right, inner_smul_right] at l2 l3
  rw [← x1, ← x2, inner_sub_left] at i2
  rw [← x1, ← x3, inner_sub_left] at i3
  have b2 : β ≤ -(3 * α + β) / 2 := by
    by_contra h
    linarith only [l2, i2, mul_pos hE (sub_pos.2 (not_le.1 h))]
  have b3 : β ≤ (3 * α - β) / 2 := by
    by_contra h
    linarith only [l3, i3, mul_pos hE (sub_pos.2 (not_le.1 h))]
  exact ⟨c, e₁, e₂, e₃, α, β, k, h1, h2, h3, h12, h13, h23, x0, x1, x2, x3, x4, x5, x6, b2, b3⟩

/-- The middle of `x 5, x 6` is strictly inside the shadow. -/
theorem Frame.ins {x : Fin 7 → ℝ³} {c e₁ e₂ e₃ : ℝ³} {α β k : ℝ} (F : Frame x c e₁ e₂ e₃ α β k)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x))) :
     ∀ s t m : ℝ, (s ≠ 0 ∨ t ≠ 0) → s * 0 + t ≤ m → s * β - t * k ≤ m →
    s * (-(3 * α + β) / 2) - t * k ≤ m → s * ((3 * α - β) / 2) - t * k ≤ m → s ≤ m →
    -s / 2 ≤ m → -s / 2 < m := by
  obtain ⟨h1, h2, h3, h12, h13, h23, x0, x1, x2, x3, x4, x5, x6, b2, b3⟩ := F
  intro s t m hst c0 c1 c2 c3 c4 c5
  obtain ⟨u, hu⟩ : ∃ u, u = (s / ⟪e₂, e₂⟫) • e₂ + (t / ⟪e₃, e₃⟫) • e₃ := ⟨_, rfl⟩
  have hE3 := real_inner_self_pos.2 h3
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have h31 : ⟪e₃, e₁⟫ = 0 := by rw [real_inner_comm]; exact h13
  have h32 : ⟪e₃, e₂⟫ = 0 := by rw [real_inner_comm]; exact h23
  have val : ∀ X Y Z : ℝ, ⟪u, Q c e₁ e₂ e₃ X Y Z⟫ = ⟪u, c⟫ + s * Y + t * Z := by
    intro X Y Z
    have a1 : ⟪u, e₁⟫ = 0 := by
      rw [hu, inner_add_left, inner_smul_left, inner_smul_left, h21, h31]; simp
    have a2 : ⟪u, e₂⟫ = s := by
      rw [hu, inner_add_left, inner_smul_left, inner_smul_left, h32]
      simp only [RCLike.conj_to_real]; field_simp; ring
    have a3 : ⟪u, e₃⟫ = t := by
      rw [hu, inner_add_left, inner_smul_left, inner_smul_left, h23]
      simp only [RCLike.conj_to_real]; field_simp; ring
    unfold Q
    rw [inner_add_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, a1, a2, a3]
    ring
  have hu0 : u ≠ 0 := by
    intro h
    have v1 := val 0 1 0
    have v2 := val 0 0 1
    rw [h, inner_zero_left, inner_zero_left] at v1 v2
    rcases hst with h | h
    · exact h (by linarith only [v1])
    · exact h (by linarith only [v2])
  have all : ∀ i, ⟪u, x i⟫ ≤ ⟪u, c⟫ + m := by
    have y0 : ⟪u, x 0⟫ ≤ ⟪u, c⟫ + m := by rw [x0, val]; linarith only [c0]
    have y1 : ⟪u, x 1⟫ ≤ ⟪u, c⟫ + m := by rw [x1, val]; linarith only [c1]
    have y2 : ⟪u, x 2⟫ ≤ ⟪u, c⟫ + m := by rw [x2, val]; linarith only [c2]
    have y3 : ⟪u, x 3⟫ ≤ ⟪u, c⟫ + m := by rw [x3, val]; linarith only [c3]
    have y4 : ⟪u, x 4⟫ ≤ ⟪u, c⟫ + m := by rw [x4, val]; linarith only [c4]
    have y5 : ⟪u, x 5⟫ ≤ ⟪u, c⟫ + m := by rw [x5, val]; linarith only [c5]
    have y6 : ⟪u, x 6⟫ ≤ ⟪u, c⟫ + m := by rw [x6, val]; linarith only [c5]
    intro i
    fin_cases i
    exacts [y0, y1, y2, y3, y4, y5, y6]
  have key := SymLim.lt_of_mem_interior hm (innerSL ℝ u) u
    (by simpa using real_inner_self_pos.2 hu0) (m := ⟪u, c⟫ + m)
    (SymLim.hull_le _ fun i => by rw [innerSL_apply_apply]; exact all i)
  rw [innerSL_apply_apply, midpoint_eq_smul_add, inner_smul_right, inner_add_right, x5, x6, val, val]
    at key
  norm_num at key
  linarith only [key]

/-- The solid: a rotation (or any isometry) `g` fixes `x 0` and permutes `x 1, x 2, x 3` and
`x 4, x 5, x 6` cyclically. Here `x 1` is the point of its triangle that is farthest from `x 4`, measured
in the direction from the middle of `x 5, x 6` to `x 4`. -/
theorem hasInwardMotion_of_min {x : Fin 7 → ℝ³} (hx : ConvexIndependent ℝ x) (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (g0 : g (x 0) = x 0) (g1 : g (x 1) = x 2) (g2 : g (x 2) = x 3)
    (g4 : g (x 4) = x 5) (g5 : g (x 5) = x 6) (g6 : g (x 6) = x 4)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x)))
    (l2 : ⟪x 1, (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x 2, (2 : ℝ) • x 4 - x 5 - x 6⟫)
    (l3 : ⟪x 1, (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x 3, (2 : ℝ) • x 4 - x 5 - x 6⟫) :
    Minimality.HasInwardMotion (univ.image x) := by
  obtain ⟨c, e₁, e₂, e₃, α, β, k, F⟩ := exists_frame hx g g0 g1 g2 g4 g5 g6 l2 l3
  have ins := F.ins hm
  have ext := ne_combo hx
  obtain ⟨h1, h2, h3, h12, h13, h23, x0, x1, x2, x3, x4, x5, x6, b2, b3⟩ := F
  have hk0 : 0 < k := by
    by_contra h
    have := ins 0 (-1) 0 (Or.inr (by norm_num)) (by norm_num) (by linarith only [h]) (by linarith only [h]) (by linarith)
      le_rfl (by norm_num)
    norm_num at this
  have hβ : 2 * β + (1 + k) < 0 := by
    by_contra h
    have := ins (-(1 + k)) (-β) ((1 + k) / 2) (Or.inl (by linarith)) (by linarith only [h]) (by linarith only [h])
      (by nlinarith only [b2, hk0, h]) (by nlinarith only [b3, hk0, h]) (by linarith) (by linarith)
    linarith
  have hβ0 : β < 0 := by linarith
  -- a point of the triangle `b` is not in the hull of `v` and the triangle `a`
  have hμ : 0 ≤ 1 / (1 + k) - 1 / (2 * (-β)) := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hμ0 : 0 ≤ 1 / (2 * (-β)) := by apply one_div_nonneg.2; linarith
  have hμ1 : 0 ≤ 1 - 1 / (1 + k) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith only [hk0]
  have hkk : (1 + k) ≠ 0 := by linarith
  have hββ : β ≠ 0 := hβ0.ne
  have n1 : β ≠ α := by
    intro h
    refine ext 6 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
      (1 / (2 * (-β)) + (1 / (1 + k) - 1 / (2 * (-β))) / 3) ((1 / (1 + k) - 1 / (2 * (-β))) / 3)
      ((1 / (1 + k) - 1 / (2 * (-β))) / 3) (1 - 1 / (1 + k)) (by positivity) (by positivity)
      (by positivity) hμ1 (by ring) ?_
    rw [x6, x1, x2, x3, x0, ← h]
    unfold Q
    match_scalars <;> field_simp <;> ring
  have n2 : β ≠ -α := by
    intro h
    refine ext 5 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
      (1 / (2 * (-β)) + (1 / (1 + k) - 1 / (2 * (-β))) / 3) ((1 / (1 + k) - 1 / (2 * (-β))) / 3)
      ((1 / (1 + k) - 1 / (2 * (-β))) / 3) (1 - 1 / (1 + k)) (by positivity) (by positivity)
      (by positivity) hμ1 (by ring) ?_
    have h' : α = -β := by linarith only [b2, h]
    rw [x5, x1, x2, x3, x0, h']
    unfold Q
    match_scalars <;> field_simp <;> ring
  have mem : ∀ i, x i ∈ univ.image x := fun i => mem_image_of_mem x (mem_univ i)
  rcases le_total α 0 with hα | hα
  · refine hasInwardMotion_view (c := c) h1 h2 h3 h12 h13 h23 hk0 hα
      (lt_of_le_of_ne (by linarith) n1) hβ (x1 ▸ mem 1) (x2 ▸ mem 2) (x4 ▸ mem 4) (x0 ▸ mem 0) ?_
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    rw [← x0, ← x1, ← x2, ← x3, ← x4, ← x5, ← x6]
    fin_cases i <;> simp
  · -- the mirror image: look along the same line from the other end
    have neg : ∀ X Y Z : ℝ, Q c e₁ e₂ e₃ X Y Z = Q c (-e₁) e₂ e₃ (-X) Y Z := by
      intro X Y Z; unfold Q; module
    have x1' : x 1 = Q c (-e₁) e₂ e₃ (-α) β (-k) := by rw [x1, neg]
    have x3' : x 3 = Q c (-e₁) e₂ e₃ ((β - -α) / 2) (-(3 * -α + β) / 2) (-k) := by
      rw [x3, neg]; congr 1 <;> ring
    have x2' : x 2 = Q c (-e₁) e₂ e₃ (-(-α + β) / 2) ((3 * -α - β) / 2) (-k) := by
      rw [x2, neg]; congr 1 <;> ring
    have x4' : x 4 = Q c (-e₁) e₂ e₃ 0 1 0 := by rw [x4, neg, neg_zero]
    have x0' : x 0 = Q c (-e₁) e₂ e₃ 0 0 1 := by rw [x0, neg, neg_zero]
    have x6' : x 6 = Q c (-e₁) e₂ e₃ (1 / 2) (-1 / 2) 0 := by rw [x6, neg]; congr 1; norm_num
    have x5' : x 5 = Q c (-e₁) e₂ e₃ (-1 / 2) (-1 / 2) 0 := by rw [x5, neg]; congr 1; norm_num
    refine hasInwardMotion_view (c := c) (neg_ne_zero.2 h1) h2 h3 (by rw [inner_neg_left, h12, neg_zero])
      (by rw [inner_neg_left, h13, neg_zero]) h23 hk0 (α := -α) (by linarith only [hα])
      (lt_of_le_of_ne (by linarith only [b2]) n2) hβ (x1' ▸ mem 1) (x3' ▸ mem 3) (x4' ▸ mem 4) (x0' ▸ mem 0) ?_
    intro y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    rw [← x0', ← x1', ← x2', ← x3', ← x4', ← x5', ← x6']
    fin_cases i <;> simp

/-- An isometry `g` fixes the vertex `x 0` of a solid with 7 vertices and permutes `x 1, x 2, x 3` and
`x 4, x 5, x 6` cyclically. If the segment from `x 5` to `x 6` runs through the interior, the solid
has a first-order passage. -/
theorem hasInwardMotion_of_thirdTurn {x : Fin 7 → ℝ³} (hx : ConvexIndependent ℝ x)
    (g : ℝ³ →ᵃⁱ[ℝ] ℝ³)
    (g0 : g (x 0) = x 0) (g1 : g (x 1) = x 2) (g2 : g (x 2) = x 3) (g3 : g (x 3) = x 1)
    (g4 : g (x 4) = x 5) (g5 : g (x 5) = x 6) (g6 : g (x 6) = x 4)
    (hm : midpoint ℝ (x 5) (x 6) ∈ interior (convexHull ℝ (Set.range x))) :
    Minimality.HasInwardMotion (univ.image x) := by
  -- renumber `x 1, x 2, x 3`
  have key : ∀ s : Equiv.Perm (Fin 7), s 0 = 0 ∧ s 4 = 4 ∧ s 5 = 5 ∧ s 6 = 6 →
      g (x (s 1)) = x (s 2) → g (x (s 2)) = x (s 3) →
      ⟪x (s 1), (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x (s 2), (2 : ℝ) • x 4 - x 5 - x 6⟫ →
      ⟪x (s 1), (2 : ℝ) • x 4 - x 5 - x 6⟫ ≤ ⟪x (s 3), (2 : ℝ) • x 4 - x 5 - x 6⟫ →
      Minimality.HasInwardMotion (univ.image x) := by
    rintro s ⟨s0, s4, s5, s6⟩ t1 t2 l2 l3
    have hr : Set.range (x ∘ s) = Set.range x := s.surjective.range_comp x
    have hi : univ.image (x ∘ s) = univ.image x := by
      rw [← image_image, image_univ_equiv]
    rw [← hi]
    refine hasInwardMotion_of_min (hx.comp_embedding s.toEmbedding) g ?_ t1 t2 ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Function.comp_apply, s0, s4, s5, s6]
    all_goals try assumption
    rw [show (x ∘ s) = x ∘ s from rfl, hr]; exact hm
  obtain ⟨s, hs, s1, s2, s3⟩ : ∃ s : Equiv.Perm (Fin 7), (s 0 = 0 ∧ s 4 = 4 ∧ s 5 = 5 ∧ s 6 = 6) ∧
      s 1 = 2 ∧ s 2 = 3 ∧ s 3 = 1 := ⟨swap 1 3 * swap 1 2, by decide⟩
  obtain ⟨t, ht, t1, t2, t3⟩ : ∃ s : Equiv.Perm (Fin 7), (s 0 = 0 ∧ s 4 = 4 ∧ s 5 = 5 ∧ s 6 = 6) ∧
      s 1 = 3 ∧ s 2 = 1 ∧ s 3 = 2 := ⟨swap 1 2 * swap 1 3, by decide⟩
  have k1 := key 1 ⟨rfl, rfl, rfl, rfl⟩ g1 g2
  have k2 := key s hs
  have k3 := key t ht
  rw [s1, s2, s3] at k2
  rw [t1, t2, t3] at k3
  simp only [Perm.one_apply] at k1
  generalize ⟪x 1, (2 : ℝ) • x 4 - x 5 - x 6⟫ = A at *
  generalize ⟪x 2, (2 : ℝ) • x 4 - x 5 - x 6⟫ = B at *
  generalize ⟪x 3, (2 : ℝ) • x 4 - x 5 - x 6⟫ = C at *
  rcases le_total A B with u | u
  · rcases le_total A C with v | v
    · exact k1 u v
    · exact k3 g3 g1 v (v.trans u)
  · rcases le_total B C with v | v
    · exact k2 g2 g3 v u
    · exact k3 g3 g1 (v.trans u) v

theorem _root_.MinimalityExtra.thirdTurnIsLocallyRupert : MinimalityExtra.ThirdTurnIsLocallyRupert :=
  fun _ g hx g0 g1 g2 g3 g4 g5 g6 hm =>
    (ThirdTurn.hasInwardMotion_of_thirdTurn hx g g0 g1 g2 g3 g4 g5 g6 hm).isLocallyRupert

end MinimalityExtra.ThirdTurn
