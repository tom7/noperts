module

public import MinimalityExtra.LexView
public import MinimalityExtra.ThreefoldNormalForm

/-!
# Two chords perpendicular to a plane: the view along a line of the plane

The solid is the hull of finitely many points `F` of a plane and of two chords perpendicular to this
plane, over the points `B` and `A`. Let `e` be a direction in the plane such that all other points are
on one side of the line through `B` along `e`, or on this line and ahead of `B`. (For example
`e = X - B`, if the ends of the chord over `B` and the point `X` are a face.) Let `f` be
perpendicular to `e`, in the plane, to this side. The *height* of a point `q` is `⟪f, q - B⟫`, and its
*depth* is `⟪e, q - B⟫`.

Look along `e`, and tilt the view by an infinitely small amount toward `-f`. All points of `F` are then
on the axis of the picture, and the two chords are perpendicular to the axis. So the outline has three,
four or five corners, and we can read off when it has one hill. The conditions are inequalities between
the heights, the depths and the lengths of the chords (`isLocallyRupert_of_high_chord`,
`isLocallyRupert_of_triangle`, `isLocallyRupert_of_pentagon`, `isLocallyRupert_of_one_end`).
-/

@[expose] public section

namespace MinimalityExtra.AltitudeWall

open scoped RealInnerProductSpace
open Minimality MinimalityExtra.LexView MinimalityExtra.ThreefoldNormalForm

/-! ## Coordinates -/

theorem gram (a b c n f e : ℝ³) :
    Minimality.det3 a b c * Minimality.det3 n f e =
      ⟪n, a⟫ * (⟪f, b⟫ * ⟪e, c⟫ - ⟪e, b⟫ * ⟪f, c⟫) - ⟪f, a⟫ * (⟪n, b⟫ * ⟪e, c⟫ - ⟪e, b⟫ * ⟪n, c⟫) +
        ⟪e, a⟫ * (⟪n, b⟫ * ⟪f, c⟫ - ⟪f, b⟫ * ⟪n, c⟫) := by
  simp only [Minimality.det3_expand, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    conj_trivial]
  ring

/-- Position across the plane, height, and depth. -/
noncomputable def crd (n f e B p : ℝ³) : ℝ × ℝ × ℝ := (⟪n, p - B⟫, ⟪f, p - B⟫, ⟪e, p - B⟫)

/-- The turn from `p` over `q` to `r` in the picture. -/
def tT (p q r : ℝ × ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2.1 - p.2.1) - (q.2.1 - p.2.1) * (r.1 - p.1)

/-- The change of this turn under the tilt. -/
def tS (p q r : ℝ × ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2.2 - p.2.2) - (q.2.2 - p.2.2) * (r.1 - p.1)

/-- After the tilt, `p`, `q`, `r` turn left. -/
def Left (p q r : ℝ × ℝ × ℝ) : Prop := 0 < tT p q r ∨ tT p q r = 0 ∧ 0 < tS p q r

/-- After the tilt, `q` is deeper than `p`. The sign of `σ` breaks the last ties. -/
def Deeper (σ : ℝ) (p q : ℝ × ℝ × ℝ) : Prop :=
  p.2.2 < q.2.2 ∨ p.2.2 = q.2.2 ∧ (q.2.1 < p.2.1 ∨ q.2.1 = p.2.1 ∧ 0 < σ * (q.1 - p.1))

theorem Left.rot {p q r : ℝ × ℝ × ℝ} (h : Left p q r) : Left q r p := by
  have e1 : tT q r p = tT p q r := by simp only [tT]; ring
  have e2 : tS q r p = tS p q r := by simp only [tS]; ring
  rw [Left, e1, e2]; exact h

theorem left_of {p q r : ℝ × ℝ × ℝ} {T S : ℝ} (hT : tT p q r = T) (hS : tS p q r = S)
    (h : 0 < T ∨ T = 0 ∧ 0 < S) : Left p q r := by rw [Left, hT, hS]; exact h

theorem left_pos {p q r : ℝ × ℝ × ℝ} {T : ℝ} (hT : tT p q r = T) (h : 0 < T) : Left p q r :=
  Or.inl (hT ▸ h)

theorem lexPos_left {n f e B p q r : ℝ³} (σ : ℝ) (hef : ⟪e, f⟫ = 0) (hen : ⟪e, n⟫ = 0)
    (hfn : ⟪f, n⟫ = 0) (hD : 0 < Minimality.det3 n f e)
    (h : Left (crd n f e B p) (crd n f e B q) (crd n f e B r)) :
    LexPos3 (Minimality.det3 (q - p) (r - p) e) (Minimality.det3 (q - p) (r - p) (-f))
      (Minimality.det3 (q - p) (r - p) (σ • n)) := by
  have he : 0 < ⟪e, e⟫ := real_inner_self_pos.2 fun h => by simp [h, Minimality.det3_expand] at hD
  have hf : 0 < ⟪f, f⟫ := real_inner_self_pos.2 fun h => by simp [h, Minimality.det3_expand] at hD
  have s : ∀ v x y : ℝ³, ⟪v, x - y⟫ = ⟪v, x - B⟫ - ⟪v, y - B⟫ := by
    intro v x y; rw [← inner_sub_right]; congr 1; abel
  have e1 : Minimality.det3 (q - p) (r - p) e * Minimality.det3 n f e =
      ⟪e, e⟫ * tT (crd n f e B p) (crd n f e B q) (crd n f e B r) := by
    rw [gram, real_inner_comm e f, real_inner_comm e n, hef, hen]
    simp only [tT, crd, s _ q p, s _ r p]; ring
  have e2 : Minimality.det3 (q - p) (r - p) (-f) * Minimality.det3 n f e =
      ⟪f, f⟫ * tS (crd n f e B p) (crd n f e B q) (crd n f e B r) := by
    rw [gram, inner_neg_right, inner_neg_right, inner_neg_right, real_inner_comm f n, hef, hfn]
    simp only [tS, crd, s _ q p, s _ r p]; ring
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl ((mul_pos_iff_of_pos_right hD).1 (e1 ▸ mul_pos he h))
  · refine Or.inr ⟨?_, Or.inl ((mul_pos_iff_of_pos_right hD).1 (e2 ▸ mul_pos hf h'))⟩
    rw [h, mul_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_right hD.ne'

theorem lexPos_deeper {n f e B p q : ℝ³} {σ : ℝ}
    (h : Deeper σ (crd n f e B p) (crd n f e B q)) :
    LexPos3 ⟪q - p, e⟫ ⟪q - p, -f⟫ ⟪q - p, σ • n⟫ := by
  have s : ∀ v : ℝ³, ⟪q - p, v⟫ = ⟪v, q - B⟫ - ⟪v, p - B⟫ := by
    intro v; rw [real_inner_comm, ← inner_sub_right]; congr 1; abel
  rw [inner_neg_right, inner_smul_right, s, s, s]
  rcases h with h | ⟨h, h | ⟨h', h''⟩⟩ <;> simp only [crd] at *
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, Or.inl (by linarith)⟩
  · exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, h''⟩⟩

/-- A view with one hill, in terms of the coordinates. -/
theorem hasInwardMotion_of_crd {V : Finset ℝ³} {n f e B : ℝ³} (σ : ℝ) (hef : ⟪e, f⟫ = 0)
    (hen : ⟪e, n⟫ = 0) (hfn : ⟪f, n⟫ = 0) (hD : 0 < Minimality.det3 n f e) {k : ℕ} [NeZero k]
    (hk : 3 ≤ k) (r : ZMod k → ℝ³) (hrV : ∀ i, r i ∈ V)
    (hcyc : ∀ i j, j ≠ i → j ≠ i + 1 →
      Left (crd n f e B (r i)) (crd n f e B (r (i + 1))) (crd n f e B (r j)))
    (hrest : ∀ y ∈ V, (∀ j, y ≠ r j) → ∀ i,
      Left (crd n f e B (r i)) (crd n f e B (r (i + 1))) (crd n f e B y))
    (huni : ∃ p, ∀ i, i ≠ p → Deeper σ (crd n f e B (r i)) (crd n f e B (r (i - 1))) ∨
      Deeper σ (crd n f e B (r i)) (crd n f e B (r (i + 1)))) : HasInwardMotion V := by
  have he : e ≠ 0 := fun h => by simp [h, Minimality.det3_expand] at hD
  refine hasInwardMotion_of_lexView V e (-f) (σ • n) he hk r hrV
    (fun i j h1 h2 => lexPos_left σ hef hen hfn hD (hcyc i j h1 h2))
    (fun y hy h i => lexPos_left σ hef hen hfn hD (hrest y hy h i)) ?_
  obtain ⟨p, hp⟩ := huni
  exact ⟨p, fun i hi => (hp i hi).imp lexPos_deeper lexPos_deeper⟩

/-! ## The picture -/

/-- The point with height `k` and depth `m` is lower than the one with `k'` and `m'`. If the heights are
equal, the tilt decides. -/
def Low (k m k' m' : ℝ) : Prop := k < k' ∨ k = k' ∧ m < m'

theorem Low.le {k m k' m' : ℝ} (h : Low k m k' m') : k ≤ k' := h.elim le_of_lt fun h => h.1.le

theorem Low.mul {k m k' m' c : ℝ} (h : Low k m k' m') (hc : 0 < c) :
    0 < c * (k' - k) ∨ c * (k' - k) = 0 ∧ 0 < c * (m' - m) :=
  h.imp (fun h => mul_pos hc (sub_pos.2 h))
    fun h => ⟨by rw [h.1, sub_self, mul_zero], mul_pos hc (sub_pos.2 h.2)⟩

/-- An end of the chord over `A`, at the distance `a` from the plane, is strictly inside the side from the
end of the chord over `B` (at the distance `b`) to the highest point `Y`. -/
def Inside (a b kA mA kY mY : ℝ) : Prop :=
  a * kY < b * (kY - kA) ∨ a * kY = b * (kY - kA) ∧ mA * kY < mY * kA

/-- It is strictly outside. -/
def Outside (a b kA mA kY mY : ℝ) : Prop :=
  b * (kY - kA) < a * kY ∨ b * (kY - kA) = a * kY ∧ mY * kA < mA * kY

theorem Inside.turn {a b kA mA kY mY : ℝ} (h : Inside a b kA mA kY mY) (hb : 0 < b) (hY : 0 < kY) :
    0 < b * (kY - kA) - a * kY ∨
      b * (kY - kA) - a * kY = 0 ∧ 0 < b * (mY - mA) - a * mY := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (sub_pos.2 h)
  · refine Or.inr ⟨by rw [h, sub_self], (mul_pos_iff_of_pos_left hY).1 ?_⟩
    have e : kY * (b * (mY - mA) - a * mY) = b * (mY * kA - mA * kY) := by
      linear_combination -mY * h
    rw [e]; exact mul_pos hb (sub_pos.2 h')

theorem Outside.turn {a b kA mA kY mY : ℝ} (h : Outside a b kA mA kY mY) (hb : 0 < b) (hY : 0 < kY) :
    0 < a * kY - b * (kY - kA) ∨
      a * kY - b * (kY - kA) = 0 ∧ 0 < a * mY - b * (mY - mA) := by
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl (sub_pos.2 h)
  · refine Or.inr ⟨by rw [h, sub_self], (mul_pos_iff_of_pos_left hY).1 ?_⟩
    have e : kY * (a * mY - b * (mY - mA)) = b * (mA * kY - mY * kA) := by
      linear_combination -mY * h
    rw [e]; exact mul_pos hb (sub_pos.2 h')

/-- The points on the axis below `Y` are then inside the side to the end of the chord over `A`. -/
theorem Outside.turn_low {a b kA mA kY mY k m : ℝ} (h : Outside a b kA mA kY mY) (hb : 0 < b)
    (hA : 0 < kA) (hY : 0 < kY) (hk : 0 ≤ k) (hl : Low k m kY mY) :
    0 < a * k - b * (k - kA) ∨ a * k - b * (k - kA) = 0 ∧ 0 < a * m - b * (m - mA) := by
  rcases hl with hl | ⟨rfl, hl⟩
  · left
    refine (mul_pos_iff_of_pos_left hY).1 ?_
    have e : kY * (a * k - b * (k - kA)) = k * (a * kY - b * (kY - kA)) + b * kA * (kY - k) := by ring
    have h0 : 0 ≤ a * kY - b * (kY - kA) := by rcases h with h | h <;> linarith [h]
    rw [e]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hk h0) (mul_pos (mul_pos hb hA) (sub_pos.2 hl))
  · refine Outside.turn (h.imp id fun h => ⟨h.1, ?_⟩) hb hY
    exact (mul_lt_mul_of_pos_right hl hA).trans h.2

/-! ## The solid -/

open Classical in
/-- Points `F` and two chords in the direction `n`, over `B` and over `A`. -/
noncomputable def solid (F : Finset ℝ³) (B A n : ℝ³) (b₁ b₂ a₁ a₂ : ℝ) : Finset ℝ³ :=
  F ∪ {B - b₁ • n, B + b₂ • n, A - a₁ • n, A + a₂ • n}

/-- The hypotheses of all theorems of this file. -/
structure Setup (F : Finset ℝ³) (B A n f e : ℝ³) (b₁ b₂ a₁ a₂ : ℝ) : Prop where
  hn : ‖n‖ = 1
  he : e ≠ 0
  hf : f ≠ 0
  hef : ⟪e, f⟫ = 0
  hen : ⟪e, n⟫ = 0
  hfn : ⟪f, n⟫ = 0
  hb₁ : 0 < b₁
  hb₂ : 0 < b₂
  ha₁ : 0 < a₁
  ha₂ : 0 < a₂
  hA : ⟪n, A - B⟫ = 0
  hF : ∀ q ∈ F, ⟪n, q - B⟫ = 0
  hkA : 0 < ⟪f, A - B⟫
  hkF : ∀ q ∈ F, Low 0 0 ⟪f, q - B⟫ ⟪e, q - B⟫

variable {F : Finset ℝ³} {B A n f e Y : ℝ³} {b₁ b₂ a₁ a₂ : ℝ}

theorem Setup.flip (h : Setup F B A n f e b₁ b₂ a₁ a₂) : Setup F B A (-n) f e b₂ b₁ a₂ a₁ where
  hn := by rw [norm_neg, h.hn]
  he := h.he
  hf := h.hf
  hef := h.hef
  hen := by rw [inner_neg_right, h.hen, neg_zero]
  hfn := by rw [inner_neg_right, h.hfn, neg_zero]
  hb₁ := h.hb₂
  hb₂ := h.hb₁
  ha₁ := h.ha₂
  ha₂ := h.ha₁
  hA := by rw [inner_neg_left, h.hA, neg_zero]
  hF := fun q hq => by rw [inner_neg_left, h.hF q hq, neg_zero]
  hkA := h.hkA
  hkF := h.hkF

theorem solid_flip : solid F B A (-n) b₂ b₁ a₂ a₁ = solid F B A n b₁ b₂ a₁ a₂ := by
  ext y
  simp only [solid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, smul_neg,
    sub_neg_eq_add, ← sub_eq_add_neg]
  tauto

theorem Setup.det_ne (h : Setup F B A n f e b₁ b₂ a₁ a₂) : Minimality.det3 n f e ≠ 0 := by
  intro h0
  have g := gram n f e n f e
  have hn0 : 0 < ⟪n, n⟫ := by rw [real_inner_self_eq_norm_sq, h.hn]; norm_num
  have := mul_pos (mul_pos hn0 (real_inner_self_pos.2 h.hf)) (real_inner_self_pos.2 h.he)
  rw [h0, h.hef, h.hen, h.hfn] at g
  linarith

/-- It is enough to treat one orientation. -/
theorem Setup.det_flip (h : Setup F B A n f e b₁ b₂ a₁ a₂) :
    0 < Minimality.det3 n f e ∨ 0 < Minimality.det3 (-n) f e := by
  have : Minimality.det3 (-n) f e = -Minimality.det3 n f e := by
    simp only [Minimality.det3_expand, PiLp.neg_apply]; ring
  rw [this, neg_pos]
  exact (lt_or_gt_of_ne h.det_ne).symm

/-- A point of the plane is determined by its height and depth. -/
theorem Setup.eq_of (h : Setup F B A n f e b₁ b₂ a₁ a₂) {p q : ℝ³}
    (hp : ⟪n, p - B⟫ = 0) (hq : ⟪n, q - B⟫ = 0)
    (h1 : ⟪f, p - B⟫ = ⟪f, q - B⟫) (h2 : ⟪e, p - B⟫ = ⟪e, q - B⟫) : p = q := by
  have s : ∀ v : ℝ³, ⟪v, p - B⟫ = ⟪v, q - B⟫ → ⟪v, p - q⟫ = 0 := by
    intro v h; rw [← sub_sub_sub_cancel_right p q B, inner_sub_right, h, sub_self]
  have k0 := s n (by rw [hp, hq])
  have k1 := s f h1
  have k2 := s e h2
  rw [← sub_eq_zero]
  generalize p - q = w at k0 k1 k2
  have hD := h.det_ne
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at k0 k1 k2
  rw [Minimality.det3_expand] at hD
  ext i
  refine (mul_eq_zero.1 (?_ : _ * w i = 0)).resolve_left hD
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (f 1 * e 2 - f 2 * e 1) * k0 + (e 1 * n 2 - e 2 * n 1) * k1 +
      (n 1 * f 2 - n 2 * f 1) * k2
  · linear_combination (f 2 * e 0 - f 0 * e 2) * k0 + (e 2 * n 0 - e 0 * n 2) * k1 +
      (n 2 * f 0 - n 0 * f 2) * k2
  · linear_combination (f 0 * e 1 - f 1 * e 0) * k0 + (e 0 * n 1 - e 1 * n 0) * k1 +
      (n 0 * f 1 - n 1 * f 0) * k2

theorem Setup.crd_chord (h : Setup F B A n f e b₁ b₂ a₁ a₂) {C : ℝ³} (hC : ⟪n, C - B⟫ = 0) (x : ℝ) :
    crd n f e B (C + x • n) = (x, ⟪f, C - B⟫, ⟪e, C - B⟫) := by
  have : C + x • n - B = (C - B) + x • n := by abel
  simp only [crd, this, inner_add_right, inner_smul_right, hC, h.hen, h.hfn,
    real_inner_self_eq_norm_sq, h.hn]
  norm_num

theorem Setup.crd_F (h : Setup F B A n f e b₁ b₂ a₁ a₂) {q : ℝ³} (hq : q ∈ F) :
    crd n f e B q = (0, ⟪f, q - B⟫, ⟪e, q - B⟫) := by rw [crd, h.hF q hq]

theorem Setup.crds (h : Setup F B A n f e b₁ b₂ a₁ a₂) :
    crd n f e B (B - b₁ • n) = (-b₁, 0, 0) ∧ crd n f e B (B + b₂ • n) = (b₂, 0, 0) ∧
      crd n f e B (A - a₁ • n) = (-a₁, ⟪f, A - B⟫, ⟪e, A - B⟫) ∧
      crd n f e B (A + a₂ • n) = (a₂, ⟪f, A - B⟫, ⟪e, A - B⟫) := by
  have b := h.crd_chord (C := B) (by rw [sub_self, inner_zero_right])
  simp only [sub_self, inner_zero_right] at b
  refine ⟨?_, b _, ?_, h.crd_chord h.hA _⟩
  · rw [sub_eq_add_neg, ← neg_smul]; exact b _
  · rw [sub_eq_add_neg, ← neg_smul]; exact h.crd_chord h.hA _

theorem mem_solid {y : ℝ³} : y ∈ solid F B A n b₁ b₂ a₁ a₂ ↔
    y ∈ F ∨ y = B - b₁ • n ∨ y = B + b₂ • n ∨ y = A - a₁ • n ∨ y = A + a₂ • n := by
  simp only [solid, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem Setup.lt_of_inside (h : Setup F B A n f e b₁ b₂ a₁ a₂) (hY : Y ∈ F) {mA mY : ℝ}
    (h1 : Inside a₁ b₁ ⟪f, A - B⟫ mA ⟪f, Y - B⟫ mY) : ⟪f, A - B⟫ < ⟪f, Y - B⟫ := by
  have h0 := mul_nonneg h.ha₁.le (h.hkF Y hY).le
  by_contra g
  have g1 := mul_nonneg h.hb₁.le (sub_nonneg.2 (not_lt.1 g))
  have g2 := mul_pos h.ha₁ h.hkA
  have hkA := h.hkA
  rcases h1 with h1 | ⟨h1, -⟩
  · linarith
  · have e0 : a₁ * ⟪f, Y - B⟫ = 0 := by linarith
    have e1 : b₁ * (⟪f, A - B⟫ - ⟪f, Y - B⟫) = 0 := by linarith
    have e2 := (mul_eq_zero.1 e0).resolve_left h.ha₁.ne'
    have e3 := (mul_eq_zero.1 e1).resolve_left h.hb₁.ne'
    linarith

local macro "turn_ring" : tactic => `(tactic| (simp only [tT, tS]; ring))

/-- **The chord over `A` is higher than all points.** Then the outline is a quadrilateral, and the solid is
locally Rupert. -/
theorem isLocallyRupert_of_high_chord (h : Setup F B A n f e b₁ b₂ a₁ a₂)
    (hl : ∀ q ∈ F, Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, A - B⟫ ⟪e, A - B⟫) :
    IsLocallyRupert (solid F B A n b₁ b₂ a₁ a₂) := by
  wlog hD : 0 < Minimality.det3 n f e generalizing n b₁ b₂ a₁ a₂
  · rw [← solid_flip]; exact this h.flip (h.det_flip.resolve_left hD)
  refine HasInwardMotion.isLocallyRupert ?_
  obtain ⟨c1, c2, c3, c4⟩ := h.crds
  have hb₁ := h.hb₁
  have hb₂ := h.hb₂
  have ha₁ := h.ha₁
  have ha₂ := h.ha₂
  have hkA := h.hkA
  have hkF := h.hkF
  set kA := ⟪f, A - B⟫
  set mA := ⟪e, A - B⟫
  let r : ZMod 4 → ℝ³ := ![B - b₁ • n, B + b₂ • n, A + a₂ • n, A - a₁ • n]
  have l1 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 2)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
    rw [c1, c2, c4]
    exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
  have l2 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c1, c2, c3]
    exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
  have l3 : Left (crd n f e B (r 0)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c1, c4, c3]
    exact left_pos (T := (a₁ + a₂) * kA) (by turn_ring) (by positivity)
  have l4 : Left (crd n f e B (r 1)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c2, c4, c3]
    exact left_pos (T := (a₁ + a₂) * kA) (by turn_ring) (by positivity)
  refine hasInwardMotion_of_crd (B := B) 1 h.hef h.hen h.hfn hD (k := 4) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; rw [mem_solid]
    fin_cases i
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    exacts [l1, l2, l1.rot, l4, l3.rot, l4.rot, l2.rot.rot, l3.rot.rot]
  · intro y hy hne i
    rcases mem_solid.1 hy with hq | hq | hq | hq | hq
    · have hk := hkF y hq
      have hl := hl y hq
      have hk0 := hk.le
      have hl0 := hl.le
      have side : ∀ a b : ℝ, 0 < a → 0 < b →
          0 < a * ⟪f, y - B⟫ + b * (kA - ⟪f, y - B⟫) := by
        intro a b ha hb
        rcases hl0.lt_or_eq with g | g
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hk0) (mul_pos hb (sub_pos.2 g))
        · rw [g, sub_self, mul_zero, add_zero]; exact mul_pos ha hkA
      fin_cases i
      · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
        rw [c1, c2, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hk.mul (add_pos hb₁ hb₂))
      · change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) _
        rw [c2, c4, h.crd_F hq]
        exact left_pos (by turn_ring) (side a₂ b₂ ha₂ hb₂)
      · change Left (crd n f e B (A + a₂ • n)) (crd n f e B (A - a₁ • n)) _
        rw [c4, c3, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hl.mul (add_pos ha₁ ha₂))
      · change Left (crd n f e B (A - a₁ • n)) (crd n f e B (B - b₁ • n)) _
        rw [c3, c1, h.crd_F hq]
        exact left_pos (by turn_ring) (side a₁ b₁ ha₁ hb₁)
    · exact absurd hq (hne 0)
    · exact absurd hq (hne 1)
    · exact absurd hq (hne 3)
    · exact absurd hq (hne 2)
  · have d1 : Deeper 1 (crd n f e B (r 0)) (crd n f e B (r 1)) := by
      change Deeper 1 (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n))
      rw [c1, c2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
    have d2 : Deeper 1 (crd n f e B (r 3)) (crd n f e B (r 2)) := by
      change Deeper 1 (crd n f e B (A - a₁ • n)) (crd n f e B (A + a₂ • n))
      rw [c3, c4]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
    rcases lt_or_ge 0 mA with g | g
    · have d3 : Deeper 1 (crd n f e B (r 1)) (crd n f e B (r 2)) := by
        change Deeper 1 (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
        rw [c2, c4]; exact Or.inl g
      refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d1, Or.inr d3, absurd rfl hi, Or.inl d2]
    · have d3 : Deeper 1 (crd n f e B (r 2)) (crd n f e B (r 1)) := by
        change Deeper 1 (crd n f e B (A + a₂ • n)) (crd n f e B (B + b₂ • n))
        rw [c2, c4]
        exact g.lt_or_eq.imp id fun g => ⟨g, Or.inl hkA⟩
      refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d1, absurd rfl hi, Or.inl d3, Or.inl d2]

/-- **The chord over `A` is hidden behind the triangle** of the chord over `B` and the highest point `Y`.
Then the solid is locally Rupert. -/
theorem isLocallyRupert_of_triangle (h : Setup F B A n f e b₁ b₂ a₁ a₂) (hY : Y ∈ F)
    (hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h1 : Inside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h2 : Inside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫) :
    IsLocallyRupert (solid F B A n b₁ b₂ a₁ a₂) := by
  wlog hD : 0 < Minimality.det3 n f e generalizing n b₁ b₂ a₁ a₂
  · rw [← solid_flip]; exact this h.flip h2 h1 (h.det_flip.resolve_left hD)
  refine HasInwardMotion.isLocallyRupert ?_
  have hAY := h.lt_of_inside hY h1
  obtain ⟨c1, c2, c3, c4⟩ := h.crds
  have cY := h.crd_F hY
  have hb₁ := h.hb₁
  have hb₂ := h.hb₂
  have ha₁ := h.ha₁
  have ha₂ := h.ha₂
  have hkA := h.hkA
  have hkF := h.hkF
  have hkY0 := (hkF Y hY).le
  set kA := ⟪f, A - B⟫
  set mA := ⟪e, A - B⟫
  set kY := ⟪f, Y - B⟫
  set mY := ⟪e, Y - B⟫
  have hkY : 0 < kY := hkA.trans hAY
  have hd := sub_pos.2 hAY
  let r : ZMod 3 → ℝ³ := ![B - b₁ • n, B + b₂ • n, Y]
  have l1 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 2)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B Y)
    rw [c1, c2, cY]
    exact left_pos (T := (b₁ + b₂) * kY) (by turn_ring) (by positivity)
  refine hasInwardMotion_of_crd (B := B) 1 h.hef h.hen h.hfn hD (k := 3) le_rfl r ?_ ?_ ?_ ?_
  · intro i; rw [mem_solid]
    fin_cases i
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inl hY]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    exacts [l1, l1.rot, l1.rot.rot]
  · intro y hy hne i
    rcases mem_solid.1 hy with hq | hq | hq | hq | hq
    · have hk := hkF y hq
      have hl := hl y hq (hne 2)
      fin_cases i
      · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
        rw [c1, c2, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hk.mul (add_pos hb₁ hb₂))
      · change Left (crd n f e B (B + b₂ • n)) (crd n f e B Y) _
        rw [c2, cY, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hl.mul hb₂)
      · change Left (crd n f e B Y) (crd n f e B (B - b₁ • n)) _
        rw [cY, c1, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hl.mul hb₁)
    · exact absurd hq (hne 0)
    · exact absurd hq (hne 1)
    · rw [hq]
      fin_cases i
      · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
        rw [c1, c2, c3]
        exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
      · change Left (crd n f e B (B + b₂ • n)) (crd n f e B Y) _
        rw [c2, cY, c3]
        exact left_pos (T := b₂ * (kY - kA) + a₁ * kY) (by turn_ring) (by positivity)
      · change Left (crd n f e B Y) (crd n f e B (B - b₁ • n)) _
        rw [cY, c1, c3]
        exact left_of (by turn_ring) (by turn_ring) (h1.turn hb₁ hkY)
    · rw [hq]
      fin_cases i
      · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
        rw [c1, c2, c4]
        exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
      · change Left (crd n f e B (B + b₂ • n)) (crd n f e B Y) _
        rw [c2, cY, c4]
        exact left_of (by turn_ring) (by turn_ring) (h2.turn hb₂ hkY)
      · change Left (crd n f e B Y) (crd n f e B (B - b₁ • n)) _
        rw [cY, c1, c4]
        exact left_pos (T := b₁ * (kY - kA) + a₂ * kY) (by turn_ring) (by positivity)
  · have d1 : Deeper 1 (crd n f e B (r 0)) (crd n f e B (r 1)) := by
      change Deeper 1 (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n))
      rw [c1, c2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
    rcases lt_or_ge 0 mY with g | g
    · have d3 : Deeper 1 (crd n f e B (r 1)) (crd n f e B (r 2)) := by
        change Deeper 1 (crd n f e B (B + b₂ • n)) (crd n f e B Y)
        rw [c2, cY]; exact Or.inl g
      refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d1, Or.inr d3, absurd rfl hi]
    · have d3 : Deeper 1 (crd n f e B (r 2)) (crd n f e B (r 1)) := by
        change Deeper 1 (crd n f e B Y) (crd n f e B (B + b₂ • n))
        rw [c2, cY]
        exact g.lt_or_eq.imp id fun g => ⟨g, Or.inl hkY⟩
      refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d1, absurd rfl hi, Or.inl d3]

/-- **Pentagon.** Both ends of the chord over `A` are outside the triangle of the chord over `B` and the
highest point `Y`, and the depth of `A` is between those of `B` and `Y`. Then the solid is locally
Rupert. -/
theorem isLocallyRupert_of_pentagon (h : Setup F B A n f e b₁ b₂ a₁ a₂) (hY : Y ∈ F)
    (hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (hAY : Low ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h1 : Outside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h2 : Outside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (hm : 0 < ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ < ⟪e, Y - B⟫ ∨ ⟪e, Y - B⟫ ≤ ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ ≤ 0) :
    IsLocallyRupert (solid F B A n b₁ b₂ a₁ a₂) := by
  wlog hD : 0 < Minimality.det3 n f e generalizing n b₁ b₂ a₁ a₂
  · rw [← solid_flip]; exact this h.flip h2 h1 (h.det_flip.resolve_left hD)
  refine HasInwardMotion.isLocallyRupert ?_
  obtain ⟨c1, c2, c3, c4⟩ := h.crds
  have cY := h.crd_F hY
  have hb₁ := h.hb₁
  have hb₂ := h.hb₂
  have ha₁ := h.ha₁
  have ha₂ := h.ha₂
  have hkA := h.hkA
  have hkF := h.hkF
  set kA := ⟪f, A - B⟫
  set mA := ⟪e, A - B⟫
  set kY := ⟪f, Y - B⟫
  set mY := ⟪e, Y - B⟫
  have hkY : 0 < kY := hkA.trans_le hAY.le
  have hd := sub_nonneg.2 hAY.le
  let r : ZMod 5 → ℝ³ := ![B - b₁ • n, B + b₂ • n, A + a₂ • n, Y, A - a₁ • n]
  have l012 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 2)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
    rw [c1, c2, c4]
    exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
  have l013 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B Y)
    rw [c1, c2, cY]
    exact left_pos (T := (b₁ + b₂) * kY) (by turn_ring) (by positivity)
  have l014 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c1, c2, c3]
    exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
  have l023 : Left (crd n f e B (r 0)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B Y)
    rw [c1, c4, cY]
    exact left_pos (T := b₁ * (kY - kA) + a₂ * kY) (by turn_ring) (by positivity)
  have l024 : Left (crd n f e B (r 0)) (crd n f e B (r 2)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c1, c4, c3]
    exact left_pos (T := (a₁ + a₂) * kA) (by turn_ring) (by positivity)
  have l034 : Left (crd n f e B (r 0)) (crd n f e B (r 3)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B Y) (crd n f e B (A - a₁ • n))
    rw [c1, cY, c3]
    exact left_of (by turn_ring) (by turn_ring) (h1.turn hb₁ hkY)
  have l123 : Left (crd n f e B (r 1)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B Y)
    rw [c2, c4, cY]
    exact left_of (by turn_ring) (by turn_ring) (h2.turn hb₂ hkY)
  have l124 : Left (crd n f e B (r 1)) (crd n f e B (r 2)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B (A - a₁ • n))
    rw [c2, c4, c3]
    exact left_pos (T := (a₁ + a₂) * kA) (by turn_ring) (by positivity)
  have l134 : Left (crd n f e B (r 1)) (crd n f e B (r 3)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (B + b₂ • n)) (crd n f e B Y) (crd n f e B (A - a₁ • n))
    rw [c2, cY, c3]
    exact left_pos (T := b₂ * (kY - kA) + a₁ * kY) (by turn_ring) (by positivity)
  have l234 : Left (crd n f e B (r 2)) (crd n f e B (r 3)) (crd n f e B (r 4)) := by
    change Left (crd n f e B (A + a₂ • n)) (crd n f e B Y) (crd n f e B (A - a₁ • n))
    rw [c4, cY, c3]
    exact left_of (by turn_ring) (by turn_ring) (hAY.mul (add_pos ha₁ ha₂))
  refine hasInwardMotion_of_crd (B := B) 1 h.hef h.hen h.hfn hD (k := 5) (by norm_num) r ?_ ?_ ?_ ?_
  · intro i; rw [mem_solid]
    fin_cases i
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inr rfl))),
      Or.inl hY, Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
  · intro i j hj hj'
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
    exacts [l012, l013, l014, l012.rot, l123, l124, l023.rot, l123.rot, l234, l034.rot, l134.rot,
      l234.rot, l014.rot.rot, l024.rot.rot, l034.rot.rot]
  · intro y hy hne i
    rcases mem_solid.1 hy with hq | hq | hq | hq | hq
    · have hk := hkF y hq
      have hl := hl y hq (hne 3)
      fin_cases i
      · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
        rw [c1, c2, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hk.mul (add_pos hb₁ hb₂))
      · change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) _
        rw [c2, c4, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (h2.turn_low hb₂ hkA hkY hk.le hl)
      · change Left (crd n f e B (A + a₂ • n)) (crd n f e B Y) _
        rw [c4, cY, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hl.mul ha₂)
      · change Left (crd n f e B Y) (crd n f e B (A - a₁ • n)) _
        rw [cY, c3, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (hl.mul ha₁)
      · change Left (crd n f e B (A - a₁ • n)) (crd n f e B (B - b₁ • n)) _
        rw [c3, c1, h.crd_F hq]
        exact left_of (by turn_ring) (by turn_ring) (h1.turn_low hb₁ hkA hkY hk.le hl)
    · exact absurd hq (hne 0)
    · exact absurd hq (hne 1)
    · exact absurd hq (hne 4)
    · exact absurd hq (hne 2)
  · rcases hm with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · have d0 : Deeper 1 (crd n f e B (r 0)) (crd n f e B (r 4)) := by
        change Deeper 1 (crd n f e B (B - b₁ • n)) (crd n f e B (A - a₁ • n))
        rw [c1, c3]; exact Or.inl g1
      have d1 : Deeper 1 (crd n f e B (r 1)) (crd n f e B (r 2)) := by
        change Deeper 1 (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
        rw [c2, c4]; exact Or.inl g1
      have d2 : Deeper 1 (crd n f e B (r 2)) (crd n f e B (r 3)) := by
        change Deeper 1 (crd n f e B (A + a₂ • n)) (crd n f e B Y)
        rw [c4, cY]; exact Or.inl g2
      have d4 : Deeper 1 (crd n f e B (r 4)) (crd n f e B (r 3)) := by
        change Deeper 1 (crd n f e B (A - a₁ • n)) (crd n f e B Y)
        rw [c3, cY]; exact Or.inl g2
      refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inl d0, Or.inr d1, Or.inr d2, absurd rfl hi, Or.inl d4]
    · have hAY' : kA < kY := hAY.resolve_right fun g => absurd g.2 (not_lt.2 g1)
      have d0 : Deeper 1 (crd n f e B (r 0)) (crd n f e B (r 1)) := by
        change Deeper 1 (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n))
        rw [c1, c2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
      have d2 : Deeper 1 (crd n f e B (r 2)) (crd n f e B (r 1)) := by
        change Deeper 1 (crd n f e B (A + a₂ • n)) (crd n f e B (B + b₂ • n))
        rw [c4, c2]; exact g2.lt_or_eq.imp id fun g => ⟨g, Or.inl hkA⟩
      have d3 : Deeper 1 (crd n f e B (r 3)) (crd n f e B (r 2)) := by
        change Deeper 1 (crd n f e B Y) (crd n f e B (A + a₂ • n))
        rw [cY, c4]; exact g1.lt_or_eq.imp id fun g => ⟨g, Or.inl hAY'⟩
      have d4 : Deeper 1 (crd n f e B (r 4)) (crd n f e B (r 0)) := by
        change Deeper 1 (crd n f e B (A - a₁ • n)) (crd n f e B (B - b₁ • n))
        rw [c3, c1]; exact g2.lt_or_eq.imp id fun g => ⟨g, Or.inl hkA⟩
      refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d0, absurd rfl hi, Or.inl d2, Or.inl d3, Or.inr d4]

/-- One end, in one of the two positions and one orientation. -/
theorem hasInwardMotion_of_one_end (h : Setup F B A n f e b₁ b₂ a₁ a₂) (hY : Y ∈ F)
    (hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h1 : Inside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h2 : Outside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (hD : 0 < Minimality.det3 n f e) : HasInwardMotion (solid F B A n b₁ b₂ a₁ a₂) := by
  have hAY := h.lt_of_inside hY h1
  obtain ⟨c1, c2, c3, c4⟩ := h.crds
  have cY := h.crd_F hY
  have hb₁ := h.hb₁
  have hb₂ := h.hb₂
  have ha₁ := h.ha₁
  have ha₂ := h.ha₂
  have hkA := h.hkA
  have hkF := h.hkF
  set kA := ⟪f, A - B⟫
  set mA := ⟪e, A - B⟫
  set kY := ⟪f, Y - B⟫
  set mY := ⟪e, Y - B⟫
  have hkY : 0 < kY := hkA.trans hAY
  have hd := sub_pos.2 hAY
  let r : ZMod 4 → ℝ³ := ![B - b₁ • n, B + b₂ • n, A + a₂ • n, Y]
  have l012 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 2)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
    rw [c1, c2, c4]
    exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
  have l013 : Left (crd n f e B (r 0)) (crd n f e B (r 1)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) (crd n f e B Y)
    rw [c1, c2, cY]
    exact left_pos (T := (b₁ + b₂) * kY) (by turn_ring) (by positivity)
  have l023 : Left (crd n f e B (r 0)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B - b₁ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B Y)
    rw [c1, c4, cY]
    exact left_pos (T := b₁ * (kY - kA) + a₂ * kY) (by turn_ring) (by positivity)
  have l123 : Left (crd n f e B (r 1)) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
    change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) (crd n f e B Y)
    rw [c2, c4, cY]
    exact left_of (by turn_ring) (by turn_ring) (h2.turn hb₂ hkY)
  have main : ∀ σ : ℝ, (∃ p, ∀ i, i ≠ p →
      Deeper σ (crd n f e B (r i)) (crd n f e B (r (i - 1))) ∨
        Deeper σ (crd n f e B (r i)) (crd n f e B (r (i + 1)))) →
      HasInwardMotion (solid F B A n b₁ b₂ a₁ a₂) := by
    intro σ huni
    refine hasInwardMotion_of_crd (B := B) σ h.hef h.hen h.hfn hD (k := 4) (by norm_num) r
      ?_ ?_ ?_ huni
    · intro i; rw [mem_solid]
      fin_cases i
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr (Or.inr rfl))), Or.inl hY]
    · intro i j hj hj'
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hj) <;> (try exact absurd rfl hj')
      exacts [l012, l013, l012.rot, l123, l023.rot, l123.rot, l013.rot.rot, l023.rot.rot]
    · intro y hy hne i
      rcases mem_solid.1 hy with hq | hq | hq | hq | hq
      · have hk := hkF y hq
        have hl := hl y hq (hne 3)
        fin_cases i
        · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
          rw [c1, c2, h.crd_F hq]
          exact left_of (by turn_ring) (by turn_ring) (hk.mul (add_pos hb₁ hb₂))
        · change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) _
          rw [c2, c4, h.crd_F hq]
          exact left_of (by turn_ring) (by turn_ring) (h2.turn_low hb₂ hkA hkY hk.le hl)
        · change Left (crd n f e B (A + a₂ • n)) (crd n f e B Y) _
          rw [c4, cY, h.crd_F hq]
          exact left_of (by turn_ring) (by turn_ring) (hl.mul ha₂)
        · change Left (crd n f e B Y) (crd n f e B (B - b₁ • n)) _
          rw [cY, c1, h.crd_F hq]
          exact left_of (by turn_ring) (by turn_ring) (hl.mul hb₁)
      · exact absurd hq (hne 0)
      · exact absurd hq (hne 1)
      · rw [hq]
        fin_cases i
        · change Left (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n)) _
          rw [c1, c2, c3]
          exact left_pos (T := (b₁ + b₂) * kA) (by turn_ring) (by positivity)
        · change Left (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n)) _
          rw [c2, c4, c3]
          exact left_pos (T := (a₁ + a₂) * kA) (by turn_ring) (by positivity)
        · change Left (crd n f e B (A + a₂ • n)) (crd n f e B Y) _
          rw [c4, cY, c3]
          exact left_pos (T := (a₁ + a₂) * (kY - kA)) (by turn_ring) (by positivity)
        · change Left (crd n f e B Y) (crd n f e B (B - b₁ • n)) _
          rw [cY, c1, c3]
          exact left_of (by turn_ring) (by turn_ring) (h1.turn hb₁ hkY)
      · exact absurd hq (hne 2)
  rcases lt_or_ge mA mY with g | g
  · -- `Y` is deeper than `A`; let the lower end over `B` be the deeper one
    refine main (-1) ?_
    have d1 : Deeper (-1) (crd n f e B (r 1)) (crd n f e B (r 0)) := by
      change Deeper (-1) (crd n f e B (B + b₂ • n)) (crd n f e B (B - b₁ • n))
      rw [c1, c2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
    have d2 : Deeper (-1) (crd n f e B (r 2)) (crd n f e B (r 3)) := by
      change Deeper (-1) (crd n f e B (A + a₂ • n)) (crd n f e B Y)
      rw [c4, cY]; exact Or.inl g
    rcases lt_or_ge 0 mY with g' | g'
    · have d0 : Deeper (-1) (crd n f e B (r 0)) (crd n f e B (r 3)) := by
        change Deeper (-1) (crd n f e B (B - b₁ • n)) (crd n f e B Y)
        rw [c1, cY]; exact Or.inl g'
      refine ⟨3, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inl d0, Or.inl d1, Or.inr d2, absurd rfl hi]
    · have d3 : Deeper (-1) (crd n f e B (r 3)) (crd n f e B (r 0)) := by
        change Deeper (-1) (crd n f e B Y) (crd n f e B (B - b₁ • n))
        rw [c1, cY]; exact g'.lt_or_eq.imp id fun g => ⟨g, Or.inl hkY⟩
      refine ⟨0, fun i hi => ?_⟩
      fin_cases i
      exacts [absurd rfl hi, Or.inl d1, Or.inr d2, Or.inr d3]
  · refine main 1 ?_
    have d0 : Deeper 1 (crd n f e B (r 0)) (crd n f e B (r 1)) := by
      change Deeper 1 (crd n f e B (B - b₁ • n)) (crd n f e B (B + b₂ • n))
      rw [c1, c2]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, by simp only; linarith⟩⟩
    have d3 : Deeper 1 (crd n f e B (r 3)) (crd n f e B (r 2)) := by
      change Deeper 1 (crd n f e B Y) (crd n f e B (A + a₂ • n))
      rw [c4, cY]; exact g.lt_or_eq.imp id fun g => ⟨g, Or.inl hAY⟩
    rcases lt_or_ge 0 mA with g' | g'
    · have d1 : Deeper 1 (crd n f e B (r 1)) (crd n f e B (r 2)) := by
        change Deeper 1 (crd n f e B (B + b₂ • n)) (crd n f e B (A + a₂ • n))
        rw [c2, c4]; exact Or.inl g'
      refine ⟨2, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d0, Or.inr d1, absurd rfl hi, Or.inl d3]
    · have d2 : Deeper 1 (crd n f e B (r 2)) (crd n f e B (r 1)) := by
        change Deeper 1 (crd n f e B (A + a₂ • n)) (crd n f e B (B + b₂ • n))
        rw [c2, c4]; exact g'.lt_or_eq.imp id fun g => ⟨g, Or.inl hkA⟩
      refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      exacts [Or.inr d0, absurd rfl hi, Or.inl d2, Or.inl d3]

theorem Setup.neg (h : Setup F B A n f e b₁ b₂ a₁ a₂) : Setup F B A (-n) f e b₁ b₂ a₁ a₂ where
  __ := h.flip
  hb₁ := h.hb₁
  hb₂ := h.hb₂
  ha₁ := h.ha₁
  ha₂ := h.ha₂

/-- The reflection in the plane turns the two chords over. -/
theorem Setup.isLocallyRupert_neg (h : Setup F B A n f e b₁ b₂ a₁ a₂)
    (hR : IsLocallyRupert (solid F B A (-n) b₁ b₂ a₁ a₂)) :
    IsLocallyRupert (solid F B A n b₁ b₂ a₁ a₂) := by
  classical
  let Φ : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := (Submodule.span ℝ {n})ᗮ.reflection
  have h1 : Φ n = -n := Submodule.reflection_orthogonalComplement_singleton_eq_neg n
  have h2 : ∀ w, ⟪n, w⟫ = 0 → Φ w = w := fun w hw =>
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 hw)
  have h3 : ∀ C, ⟪n, C - B⟫ = 0 → ∀ x : ℝ, B - Φ B + (1 : ℝ) • Φ (C + x • -n) = C + x • n := by
    intro C hC x
    have := h2 _ hC
    rw [map_sub] at this
    rw [map_add, map_smul, map_neg, h1, neg_neg, sub_eq_iff_eq_add.1 this]
    module
  have h4 : ∀ C, ⟪n, C - B⟫ = 0 → B - Φ B + (1 : ℝ) • Φ C = C := by
    intro C hC; simpa using h3 C hC 0
  have h5 : ∀ C, ⟪n, C - B⟫ = 0 → ∀ x : ℝ, B - Φ B + (1 : ℝ) • Φ (C - x • -n) = C - x • n := by
    intro C hC x
    have := h3 C hC (-x)
    rwa [neg_smul, neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have hB : ⟪n, B - B⟫ = 0 := by rw [sub_self, inner_zero_right]
  have := isLocallyRupert_image_isometry Φ (r := 1) one_ne_zero (B - Φ B) hR
  rw [solid, Finset.image_union, Finset.image_congr (g := id) fun q hq => h4 q (h.hF q hq),
    Finset.image_id] at this
  simp only [Finset.image_insert, Finset.image_singleton, h3 B hB, h5 B hB, h3 A h.hA,
    h5 A h.hA] at this
  exact this

/-- **One end.** One end of the chord over `A` is outside the triangle of the chord over `B` and the highest
point `Y`, and the other end is inside. Then the outline is a quadrilateral, and the solid is locally
Rupert. (This cannot happen if the plane is a mirror of the solid.) -/
theorem isLocallyRupert_of_one_end (h : Setup F B A n f e b₁ b₂ a₁ a₂) (hY : Y ∈ F)
    (hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫)
    (h1 : Inside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ ∧
        Outside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ ∨
      Outside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ ∧
        Inside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫) :
    IsLocallyRupert (solid F B A n b₁ b₂ a₁ a₂) := by
  wlog hi : Inside a₁ b₁ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ ∧
      Outside a₂ b₂ ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ generalizing n b₁ b₂ a₁ a₂
  · have g := (h1.resolve_left hi).symm
    rw [← solid_flip]; exact this h.flip (Or.inl g) g
  rcases h.det_flip with hD | hD
  · exact (hasInwardMotion_of_one_end h hY hl hi.1 hi.2 hD).isLocallyRupert
  · exact h.isLocallyRupert_neg (hasInwardMotion_of_one_end h.neg hY hl hi.1 hi.2 hD).isLocallyRupert

/-! ## Chords with their middle in the plane -/

/-- **The altitude wall, direct form.** The highest point `Y` (of several, the deepest) and `A` satisfy one of
two inequalities. -/
theorem isLocallyRupert_of_altitudes {a b : ℝ} (h : Setup F B A n f e b b a a) (hY : Y ∈ F)
    (hmax : ∀ q ∈ F, ⟪f, q - B⟫ ≤ ⟪f, Y - B⟫ ∧
      (⟪f, q - B⟫ = ⟪f, Y - B⟫ → ⟪e, q - B⟫ ≤ ⟪e, Y - B⟫))
    (hc : a * ⟪f, Y - B⟫ < b * (⟪f, Y - B⟫ - ⟪f, A - B⟫) ∨
      ⟪f, A - B⟫ < ⟪f, Y - B⟫ ∧ b * (⟪f, Y - B⟫ - ⟪f, A - B⟫) < a * ⟪f, Y - B⟫ ∧
        (0 < ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ < ⟪e, Y - B⟫ ∨
          ⟪e, Y - B⟫ ≤ ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ ≤ 0)) :
    IsLocallyRupert (solid F B A n b b a a) := by
  have hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ := by
    intro q hq hqY
    rcases (hmax q hq).1.lt_or_eq with g | g
    · exact Or.inl g
    · exact Or.inr ⟨g, lt_of_le_of_ne ((hmax q hq).2 g) fun g' =>
        hqY (h.eq_of (h.hF q hq) (h.hF Y hY) g g')⟩
  rcases hc with g | ⟨g1, g2, g3⟩
  · exact isLocallyRupert_of_triangle h hY hl (Or.inl g) (Or.inl g)
  · exact isLocallyRupert_of_pentagon h hY hl (Or.inl g1) (Or.inl g2) (Or.inl g2) g3

/-- **The altitude wall.** If the solid is not locally Rupert, then the highest point `Y` of the plane is at
least as high as `A`, the chord over `A` is not hidden behind the triangle of the other chord and `Y`,
and, if it is not on the sides of this triangle either, the depth of `A` is not between those of `B` and
`Y`. -/
theorem altitudeWall {a b : ℝ} (h : Setup F B A n f e b b a a) (hAF : A ∉ F)
    (hN : ¬ IsLocallyRupert (solid F B A n b b a a)) :
    ∃ Y ∈ F, (∀ q ∈ F, ⟪f, q - B⟫ ≤ ⟪f, Y - B⟫) ∧ ⟪f, A - B⟫ ≤ ⟪f, Y - B⟫ ∧
      b * (⟪f, Y - B⟫ - ⟪f, A - B⟫) ≤ a * ⟪f, Y - B⟫ ∧
      (b * (⟪f, Y - B⟫ - ⟪f, A - B⟫) < a * ⟪f, Y - B⟫ →
        ¬ (0 < ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ < ⟪e, Y - B⟫) ∧
          ¬ (⟪e, Y - B⟫ ≤ ⟪e, A - B⟫ ∧ ⟪e, A - B⟫ ≤ 0)) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact absurd (isLocallyRupert_of_high_chord h fun q hq => absurd hq (Finset.notMem_empty q)) hN
  obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image F (fun q => toLex (⟪f, q - B⟫, ⟪e, q - B⟫)) hne
  have hl : ∀ q ∈ F, q ≠ Y → Low ⟪f, q - B⟫ ⟪e, q - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ := by
    intro q hq hqY
    rcases Prod.Lex.toLex_le_toLex.1 (hmax q hq) with g | ⟨g, g'⟩
    · exact Or.inl g
    · exact Or.inr ⟨g, lt_of_le_of_ne g' fun g' => hqY (h.eq_of (h.hF q hq) (h.hF Y hY) g g')⟩
  have hle : ∀ q ∈ F, ⟪f, q - B⟫ ≤ ⟪f, Y - B⟫ := by
    intro q hq
    by_cases g : q = Y
    · rw [g]
    · exact (hl q hq g).le
  have hAY : Low ⟪f, A - B⟫ ⟪e, A - B⟫ ⟪f, Y - B⟫ ⟪e, Y - B⟫ := by
    by_contra g
    refine hN (isLocallyRupert_of_high_chord h fun q hq => ?_)
    have hYA : Low ⟪f, Y - B⟫ ⟪e, Y - B⟫ ⟪f, A - B⟫ ⟪e, A - B⟫ := by
      rw [Low, not_or, not_and, not_lt, not_lt] at g
      rcases g.1.lt_or_eq with g1 | g1
      · exact Or.inl g1
      · refine Or.inr ⟨g1, lt_of_le_of_ne (g.2 g1.symm) fun g2 => hAF ?_⟩
        rwa [← h.eq_of (h.hF Y hY) h.hA g1 g2]
    by_cases g : q = Y
    · rw [g]; exact hYA
    · rcases hl q hq g with g1 | ⟨g1, g2⟩
      · exact Or.inl (g1.trans_le hYA.le)
      · rw [g1]; exact hYA.imp id fun g3 => ⟨g3.1, g2.trans g3.2⟩
  refine ⟨Y, hY, hle, hAY.le, ?_, fun g => ?_⟩
  · by_contra g
    have g := not_le.1 g
    exact hN (isLocallyRupert_of_triangle h hY hl (Or.inl g) (Or.inl g))
  · rw [← not_or]
    exact fun g' => hN (isLocallyRupert_of_pentagon h hY hl hAY (Or.inl g) (Or.inl g) g')

end MinimalityExtra.AltitudeWall
